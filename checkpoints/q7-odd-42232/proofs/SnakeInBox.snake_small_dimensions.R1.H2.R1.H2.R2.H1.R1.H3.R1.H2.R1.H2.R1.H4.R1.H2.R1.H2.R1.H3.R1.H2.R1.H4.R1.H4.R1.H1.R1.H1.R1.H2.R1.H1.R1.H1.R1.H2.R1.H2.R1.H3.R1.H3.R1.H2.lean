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
private def s2178986 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 131952670539816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 252227970163572744) (lf 128107132035271) (lf 17114652847)) (node (node (lf 1302663) (lf 136355548954736) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 132505178595529) (lf 141304358969569)) (node (lf 252215324504653832) (lf 8120639513) (lf 6241869901) (lf 3195211)) (node (lf 12819112095) (lf 4228358193) (lf 136904835915977) (lf 14362001415))) (node (node (node (lf 1122437) (lf 117660227125306) (lf 1122437) (lf 1122437)) (lf 58827026571307) (lf 58829979639883) (lf 17248952497)) (node (lf 1204243) (lf 450611) (lf 6241804309) (lf 3293443)) (node (lf 32437539397651) (lf 105016045559963) (lf 52232909938767) (lf 3342701)) (node (lf 3422855203) (lf 13624713411) (lf 58830449360938) (lf 17046757502))) (node (node (node (lf 79791760605864921497911300) (lf 138551887888456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053944579064430763) (lf 7315529805) (lf 16711884985)) (node (lf 1946361877) (lf 32989107224596) (lf 14497276054) (lf 3293455)) (node (lf 1286173) (lf 499741) (lf 1153045214162190496) (lf 12482723845)) (node (lf 95119098552483) (lf 47833655337027) (lf 7584194637) (lf 1835153))) (node (node (node (lf 1286277) (lf 139652607492186) (lf 1286277) (lf 1286277)) (lf 12685025453) (lf 5302214727) (lf 141304224522429)) (node (lf 84022336846697872777953286) (lf 104465886920854) (lf 1117015867454455960) (lf 3326247)) (node (lf 14832345237) (lf 8523341879) (lf 7248560164) (lf 16644087928)) (node (lf 100616656707747) (lf 118211393151171) (lf 1135039063399170220) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 102266795671606) (lf 1204359) (lf 1204359)) (lf 128105521160359) (lf 128107132035269) (lf 1144046262452601006)) (node (node (lf 1695903) (lf 139654620758136) (lf 1695903) (lf 1695903)) (lf 1564847) (lf 132506252353737) (lf 141303956250849)) (node (lf 119307817394327) (lf 136901614182553) (lf 8389369885) (lf 3178833)) (node (lf 855771900802187414) (lf 34088887451696) (lf 136905372803241) (lf 1835143))) (node (node (node (lf 1105927) (lf 128655343566906) (lf 1105927) (lf 1105927)) (lf 10994736881380318609451) (lf 120410416455883) (lf 811091)) (node (lf 1812127763) (lf 3959873587) (lf 6174687252) (lf 3211529)) (node (lf 10404224882845128286226) (lf 855787295844155546) (lf 69825364451359) (lf 3219847)) (node (lf 3615787041520735256611) (lf 4899512387) (lf 129758144315562) (lf 11275477032))) (node (node (node (lf 7379454313395251101828) (lf 126458199326806) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3020251173) (lf 14027432139) (lf 2072701)) (node (lf 86321931657363) (lf 279253966913945638) (lf 123709622509769) (lf 3227927)) (node (lf 6241394717) (lf 8389107757) (lf 811075) (lf 14362386518)) (node (lf 94569275629700) (lf 56630687899719) (lf 8389501005) (lf 15704662122))) (node (node (node (lf 1679533) (lf 16644833400) (lf 1679533) (lf 1679533)) (lf 8707709976289488486564) (lf 1712335) (lf 1153060608667254972)) (node (lf 118209782161559) (lf 3825655833) (lf 51133398278171) (lf 3260715)) (node (lf 2214846491) (lf 69823216705583) (lf 1892455) (lf 17046741118)) (node (lf 127005875314855) (lf 7896134315035445444742) (lf 16175161519) (lf 128653061865496)))) (node (node (node (node (lf 1597587) (lf 15033876534) (lf 1597587) (lf 1597587)) (lf 101716705222793) (lf 128107668906121) (lf 7584186448)) (node (lf 139273) (lf 7583703085) (lf 745555) (lf 1157563659344281824)) (node (lf 119309428072601) (lf 1531963) (lf 123709890977949) (lf 3277149)) (node (lf 10625473221738958618640) (lf 32989107322912) (lf 1117024664621465768) (lf 15704580202))) (node (node (node (lf 581639) (lf 139650460008506) (lf 581639) (lf 581639)) (lf 129204227498147) (lf 129207314800843) (lf 2072825)) (node (lf 10403094675) (lf 3959840787) (lf 1761367) (lf 3244301)) (node (lf 120407060603027) (lf 499771) (lf 12913288357382577569822) (lf 139269)) (node (lf 1351717) (lf 565315) (lf 62129722712141) (lf 12483436602))) (node (node (node (lf 237573) (lf 138552827412566) (lf 237573) (lf 237573)) (lf 7315267629) (lf 14832771277) (lf 8389361724)) (node (lf 30238247673875) (lf 105015777091751) (lf 119311441666201) (lf 3277083)) (node (lf 10805813403) (lf 138551150084252) (lf 6913024035) (lf 1835141)) (node (lf 30239724216359) (lf 98530627489893313900199942) (lf 132507057873101) (lf 16644186232))) (node (node (node (lf 647185) (lf 131956831289446) (lf 647185) (lf 647185)) (lf 4228259887) (lf 1712209) (lf 8523595838)) (node (lf 118209782210711) (lf 8120639543) (lf 414381199000682522) (lf 3162431)) (node (lf 4228112411) (lf 140200551866551) (lf 6912786470) (lf 1187975)) (node (lf 127005875364007) (lf 8486466157489704943750) (lf 17114734799) (lf 139648178307096)))) (node (node (node (node (lf 73733) (lf 136351656640566) (lf 73733) (lf 73733)) (lf 8560118005452542083208) (lf 8560262138234951729288) (lf 16175177961)) (node (lf 1187977) (lf 132503030849705) (lf 5839151171) (lf 3219847)) (node (lf 7969822186296669536392) (lf 279256166205636650) (lf 139103322218653) (lf 3318163)) (node (lf 1008894837821505680) (lf 5570617411) (lf 59380809351242) (lf 16644104312))) (node (node (node (lf 1630343) (lf 126457259802696) (lf 1630343) (lf 1630343)) (lf 129205167055019) (lf 5167996997) (lf 17249018073)) (node (lf 1677893651) (lf 32989107339300) (lf 51682885648454) (lf 3162383)) (node (lf 120409073901723) (lf 4094124061) (lf 1153045214430691536) (lf 10201636888)) (node (lf 3020234789) (lf 918844288368394372) (lf 7315742765) (lf 14362484822))) (node (node (node (lf 9887797121271134814212) (lf 128657491050586) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686315) (lf 8707854109071898132676) (lf 17249050845)) (node (lf 47832447000599) (lf 104465954168998) (lf 136904298930329) (lf 3162407)) (node (lf 10805813397) (lf 4228341791) (lf 7315677221) (lf 15704563818)) (node (lf 56628540203047) (lf 127007083520195) (lf 139104396091597) (lf 17046839422))) (node (node (node (lf 9961593105864873607174) (lf 131957099724906) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 12396576851988690042896) (lf 17181958334)) (node (lf 1253401) (lf 991289) (lf 120960977551514) (lf 3211591)) (node (lf 6375858207) (lf 140200551833759) (lf 127558852591782) (lf 12482723847)) (node (lf 26940786663461) (lf 40136872591368) (lf 15772475567) (lf 119858042454056))))) (node (node (node (node (node (lf 1204357) (lf 136350717116456) (lf 1204357) (lf 1204357)) (lf 128104447402149) (lf 114912455614601) (lf 1144046262452797646)) (node (node (lf 1433735) (lf 138554572243056) (lf 1433735) (lf 1433735)) (lf 1433771) (lf 132506252353743) (lf 141304358904033)) (node (lf 252219172996694024) (lf 101717107875993) (lf 8389369947) (lf 3244363)) (node (lf 10671579287) (lf 4228358177) (lf 136904835915945) (lf 14362402902))) (node (node (node (lf 1220741) (lf 119859250413626) (lf 1220741) (lf 1220741)) (lf 58827831894059) (lf 58829979607107) (lf 141303419347177)) (node (lf 1543675923) (lf 483379) (lf 5570600981) (lf 3326211)) (node (lf 50031738724379) (lf 105015911211163) (lf 69825364451415) (lf 3285391)) (node (lf 2886000675) (lf 13624729795) (lf 15906726091) (lf 10200743953))) (node (node (node (lf 110512261243017) (lf 139651399532616) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064422562) (lf 6241755205) (lf 141303956185305)) (node (lf 1946361877) (lf 1499191) (lf 118761685827734) (lf 3326223)) (node (lf 1946378261) (lf 1024061) (lf 9445746396616225063072) (lf 12483338298)) (node (lf 774711505958748292) (lf 56629748359235) (lf 7584194605) (lf 15435874321))) (node (node (node (lf 1417349) (lf 15436873830) (lf 1417349) (lf 1417349)) (lf 12684992677) (lf 6375989323) (lf 16980484317)) (node (lf 84023517438318590189256710) (lf 1515577) (lf 1794139) (lf 3162411)) (node (lf 14832607389) (lf 8523341871) (lf 6577225764) (lf 16912449541)) (node (lf 127004935774371) (lf 127007486173379) (lf 16175161575) (lf 119856968712216)))) (node (node (node (node (lf 1335431) (lf 109963377180726) (lf 1335431) (lf 1335431)) (lf 101716705222821) (lf 128107668906181) (lf 1144046262184165550)) (node (node (lf 1695919) (lf 139654889193596) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 8855378520966094717072) (lf 1157564759124410608)) (node (lf 119309428007063) (lf 136351858475176) (lf 12839492372788972978204) (lf 3211601)) (node (lf 1318945) (lf 34088887451680) (lf 132506789159081) (lf 15435874311))) (node (node (node (lf 73735) (lf 131953878499386) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 120410282221763) (lf 811059)) (node (lf 5570256915) (lf 3691405347) (lf 5503483924) (lf 3227913)) (node (lf 10404368998033204142098) (lf 103366643761306) (lf 69825364418639) (lf 1105925)) (node (lf 11476967587) (lf 4899512387) (lf 1941613) (lf 12214255633))) (node (node (node (lf 237585) (lf 128657222615126) (lf 237585) (lf 237585)) (lf 7315234859) (lf 13758980293) (lf 68726792364093)) (node (lf 85771907383428) (lf 279253966913945622) (lf 136904298930391) (lf 3277079)) (node (lf 4093878293) (lf 139100906021037) (lf 811043) (lf 14630469637)) (node (lf 1368103) (lf 47834057990211) (lf 8389500973) (lf 16107044881))) (node (node (node (lf 918828892453732484) (lf 16913268860) (lf 918828892453732484) (lf 918828892453732484)) (lf 1433647) (lf 13893198023) (lf 2089087)) (node (lf 100615985488019) (lf 8120639543) (lf 423388948615282762) (lf 3309867)) (node (lf 2214846487) (lf 96114251522628260181950494) (lf 6913015878) (lf 139271)) (node (lf 100617059360931) (lf 8486430125394151096454) (lf 17114734823) (lf 131951596797976)))) (node (node (node (node (lf 1597603) (lf 126456051843126) (lf 1597603) (lf 1597603)) (lf 6789194545579406164104) (lf 8560262142083443769540) (lf 7584186416)) (node (lf 270353) (lf 7583703081) (lf 680003) (lf 3162371)) (node (lf 6789122479188201341064) (lf 33539064487979) (lf 139103053766861) (lf 3342685)) (node (lf 123705863954585) (lf 1597507) (lf 1117020816129196200) (lf 16107044871))) (node (node (node (lf 1122439) (lf 117661166649416) (lf 1122439) (lf 1122439)) (lf 129205167038635) (lf 129207314768067) (lf 2064632)) (node (lf 10403111059) (lf 4094058533) (lf 52232641470535) (lf 3260685)) (node (lf 120409073885339) (lf 4094124077) (lf 141302345474265) (lf 1187845)) (node (lf 2751766563) (lf 5167980613) (lf 62129722712109) (lf 13422362641))) (node (node (node (lf 630789) (lf 139652339056726) (lf 630789) (lf 630789)) (lf 4094009381) (lf 14832738501) (lf 68726725247036)) (node (lf 47830433718291) (lf 105015777091735) (lf 136903762043033) (lf 3211553)) (node (lf 10537361557) (lf 1564735) (lf 7181459523) (lf 15435874309)) (node (lf 56628003282983) (lf 98531217785703672605851654) (lf 132507057873069) (lf 16912449553))) (node (node (node (lf 385055) (lf 136354877866086) (lf 385055) (lf 385055)) (lf 3154468903) (lf 62127843434573) (lf 8523595838)) (node (lf 6715326495144419672198) (lf 66524279136297) (lf 121510733373595) (lf 3309887)) (node (lf 6375596059) (lf 140200551866543) (lf 56631426072614) (lf 10201653272)) (node (lf 6715398561535624495238) (lf 1646665) (lf 17114734767) (lf 102265856147496)))) (node (node (node (node (lf 172037) (lf 138550679928886) (lf 172037) (lf 172037)) (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 17248952553)) (node (lf 1319057) (lf 132503030833321) (lf 5839151123) (lf 3227907)) (node (lf 7969822190145161576584) (lf 279256166205636634) (lf 1008927827197264028) (lf 3342687)) (node (lf 1335331) (lf 6644392003) (lf 59380809351210) (lf 16912449543))) (node (node (node (lf 1122313) (lf 128656283091016) (lf 1122313) (lf 1122313)) (lf 129205167022243) (lf 7315497035) (lf 17249018041)) (node (lf 1677893651) (lf 32989107339284) (lf 51682885648406) (lf 3211535)) (node (lf 120409073868947) (lf 8389107771) (lf 1013430876934635680) (lf 11275378728)) (node (lf 3020234789) (lf 112163408068740) (lf 68726792478797) (lf 14630469649))) (node (node (node (lf 1286289) (lf 131956025983066) (lf 1286289) (lf 1286289)) (lf 11611234469) (lf 1695823) (lf 17249050813)) (node (lf 47830836371475) (lf 104465954168982) (lf 136903761928345) (lf 3211559)) (node (lf 12684894365) (lf 8523341883) (lf 6644342821) (lf 16107044869)) (node (lf 88858040197222780681601030) (lf 118211393167559) (lf 139104396091565) (lf 100065759117336))) (node (node (node (lf 1302673) (lf 136355146301546) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 12396716465226540220432) (lf 141304359002353)) (node (lf 18143619768341) (lf 8120639529) (lf 120960977551514) (lf 3227975)) (node (lf 3468267126628559306774) (lf 860289795624386718) (lf 136905372803303) (lf 12483354682)) (node (lf 26940786663433) (lf 43985364631560) (lf 17114685647) (lf 15033761832))))) (node (node (node (node (node (lf 1335429) (lf 138549740404776) (lf 1335429) (lf 1335429)) (lf 101716705222823) (lf 128107668906183) (lf 1144046262452797614)) (node (node (lf 1695879) (lf 139654083887216) (lf 1695879) (lf 1695879)) (lf 12819226791) (lf 123709085556937) (lf 141304224751841)) (node (lf 252219172996677640) (lf 136901614297257) (lf 6241869853) (lf 3293515)) (node (lf 12819095707) (lf 4228325425) (lf 128108608430249) (lf 14630838362))) (node (node (node (lf 1351813) (lf 15033909306) (lf 1351813) (lf 1351813)) (lf 10994520702001000833058) (lf 12175256455500821782594) (lf 132507057856721)) (node (lf 1812111379) (lf 417827) (lf 6241689621) (lf 3350935)) (node (lf 50031738740763) (lf 104466222637226) (lf 52232909938719) (lf 3252619)) (node (lf 3422871587) (lf 111063963566275) (lf 130307900137643) (lf 10201735192))) (node (node (node (lf 6198790635083801870468) (lf 119861129461846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 7315497029) (lf 141303956185273)) (node (lf 204821) (lf 34638307680279) (lf 118761685827734) (lf 3162391)) (node (lf 6241361947) (lf 8389107757) (lf 843875) (lf 13422862408)) (node (lf 92370051022980) (lf 47834058006599) (lf 68727060930637) (lf 15436226662))) (node (node (node (lf 1417373) (lf 15705309290) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 6375989319) (lf 16980484285)) (node (lf 100615985504407) (lf 466999) (lf 52233044189259) (lf 3195179)) (node (lf 8117414157133615939732) (lf 8523341855) (lf 59380205125668) (lf 16912523388)) (node (lf 100617059377319) (lf 127008023044291) (lf 17114734827) (lf 15033630744)))) (node (node (node (node (lf 1597575) (lf 117659958689846) (lf 1597575) (lf 1597575)) (lf 128104984289445) (lf 128106595131529) (lf 1144042963649282222)) (node (lf 927837191354318982) (lf 7583703087) (lf 8855446076609906966672) (lf 1157564759124345056)) (node (lf 119309428007061) (lf 136351858475160) (lf 123709890977997) (lf 3244369)) (node (lf 2214846489) (lf 34088887386144) (lf 136904835670185) (lf 15436144742))) (node (node (node (lf 188423) (lf 136351925076026) (lf 188423) (lf 188423)) (lf 129204361732267) (lf 129207314784459) (lf 679987)) (node (lf 3025491222364862709779) (lf 3691405331) (lf 50583038361620) (lf 3178765)) (node (lf 10404369013426366930962) (lf 104466155389082) (lf 69825364418591) (lf 1089543)) (node (lf 11476983971) (lf 5167947843) (lf 7584194667) (lf 12215001142))) (node (node (node (lf 368657) (lf 131955757547606) (lf 368657) (lf 368657)) (lf 3288703013) (lf 14832738507) (lf 8389492828)) (node (lf 85772108734596) (lf 252231819058266134) (lf 123709622509721) (lf 3162395)) (node (lf 6241361941) (lf 139100906021021) (lf 7181492323) (lf 14630821978)) (node (lf 30239321546787) (lf 56630687883331) (lf 110016824881924623630434348) (lf 16107315312))) (node (node (node (lf 253969) (lf 17047486590) (lf 253969) (lf 253969)) (lf 3288719403) (lf 1695947) (lf 1040478)) (node (lf 118208171532435) (lf 3825655849) (lf 3468402267056396386330) (lf 3244337)) (node (lf 4228128799) (lf 105015911309487) (lf 6913015846) (lf 1187847)) (node (lf 127005338427555) (lf 8486466154191170060422) (lf 16175128783) (lf 136349643374616)))) (node (node (node (node (lf 873787397950718084) (lf 128655075131446) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123428) (lf 7969930299079227113608) (lf 7583957040)) (node (lf 401425) (lf 91882494582086001678942224) (lf 679955) (lf 3187075)) (node (lf 7969714099905612644488) (lf 34638576115755) (lf 139103053766813) (lf 3162463)) (node (lf 123705863938201) (lf 4765294659) (lf 1925227) (lf 16107233392))) (node (node (node (lf 1237127) (lf 119860189937736) (lf 1237127) (lf 1237127)) (lf 102816082649251) (lf 1053955576194228418) (lf 2039929)) (node (lf 84672462880915) (lf 3422855189) (lf 52232641470487) (lf 3293453)) (node (lf 102815008776339) (lf 4094124061) (lf 141302345474209) (lf 1089553)) (node (lf 3020202019) (lf 598085) (lf 8389501035) (lf 13422960712))) (node (node (node (lf 630813) (lf 15034171482) (lf 630813) (lf 630813)) (lf 7315234853) (lf 15906480325) (lf 68726725247036)) (node (lf 30238650343447) (lf 101717107859607) (lf 136904298930377) (lf 3244321)) (node (lf 12684861595) (lf 4228341815) (lf 7181459491) (lf 15436128358)) (node (lf 56628540153895) (lf 98531217821735768226848774) (lf 139104127639757) (lf 16912621692))) (node (node (node (lf 647199) (lf 138553901154406) (lf 647199) (lf 647199)) (lf 4228243499) (lf 62127843434569) (lf 8523595838)) (node (lf 7895918115861830975622) (lf 466985) (lf 14765744330) (lf 3350935)) (node (lf 4228112407) (lf 140200551866527) (lf 15638257831) (lf 11275395112)) (node (lf 8486285992611741450374) (lf 44535120453701) (lf 17114685671) (lf 109962437656616)))) (node (node (node (node (lf 303109) (lf 139650191573046) (lf 303109) (lf 303109)) (lf 8560118009301034107016) (lf 8560262142083443753096) (lf 16175145169)) (node (lf 1450129) (lf 797232803100295312) (lf 6107586627) (lf 3252619)) (node (lf 7969822190145161560200) (lf 270248416591036442) (lf 1135028616763637916) (lf 3178861)) (node (lf 2617548835) (lf 3615931174303144902723) (lf 486447590205374506) (lf 16912539772))) (node (node (node (lf 79790579942186610048679940) (lf 131954818023496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 837765199746654370) (lf 5436448837) (lf 16712016089)) (node (lf 1946329107) (lf 30789681315860) (lf 47834259308566) (lf 3244303)) (node (lf 837756402579759250) (lf 68723570860077) (lf 1153045214430691488) (lf 12214255621)) (node (lf 335909) (lf 112163609419908) (lf 68726792478765) (lf 14630920282))) (node (node (node (lf 1417361) (lf 136354072559706) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 5436465223) (lf 141304224653533)) (node (lf 47832446984211) (lf 101167352037526) (lf 1117015867454570648) (lf 3227943)) (node (lf 14832378013) (lf 4228309039) (lf 7315431461) (lf 16107217008)) (node (lf 88859811084653856798556166) (lf 127007486189767) (lf 1135039063399416012) (lf 102264782405656))) (node (node (node (lf 1433745) (lf 138554169589866) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 114912858317001) (lf 141304359002337)) (node (lf 18143619768329) (lf 8120639513) (lf 14698496154) (lf 3342663)) (node (lf 10805829787) (lf 1144019321196232862) (lf 132506789404873) (lf 13422362631)) (node (lf 252227970163589156) (lf 43985364615176) (lf 17114685615) (lf 126455112319016))))) (node (node (node (node (node (lf 1597573) (lf 139649252048936) (lf 1597573) (lf 1597573)) (lf 128104984289447) (lf 128106595147913) (lf 1080992568866095278)) (node (node (lf 1433759) (lf 138555109113976) (lf 1433759) (lf 1433759)) (lf 1433767) (lf 132506252353741) (lf 141304224686305)) (node (lf 101715631349911) (lf 136901614297241) (lf 8389369933) (lf 3342667)) (node (lf 12819095703) (lf 4094042145) (lf 136905372803273) (lf 1835015))) (node (node (node (lf 1613957) (lf 126456320278586) (lf 1613957) (lf 1613957)) (lf 10994736874783114616866) (lf 12175328519692063703115) (lf 9445818463007429755056)) (node (lf 3422724115) (lf 417811) (lf 6174687300) (lf 3178761)) (node (lf 50031738707987) (lf 104466222637210) (lf 69825364451407) (lf 3187075)) (node (lf 6644129827) (lf 1613893) (lf 15772246187) (lf 11274616849))) (node (node (node (lf 7379382255801213173892) (lf 15034138710) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703019) (lf 7315628109) (lf 1153058409375531192)) (node (lf 237589) (lf 30239992635415) (lf 14430027926) (lf 3211543)) (node (lf 2214830101) (lf 8389107741) (lf 876643) (lf 14362001413)) (node (lf 94569074278532) (lf 56630151028807) (lf 68727060930605) (lf 15704342545))) (node (node (node (lf 1679517) (lf 16107962480) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 14027448523) (lf 16980353213)) (node (lf 118208171548823) (lf 3825655849) (lf 52233044189211) (lf 3244331)) (node (lf 1302559) (lf 69823216705591) (lf 7248314404) (lf 17046683653)) (node (lf 127005338443943) (lf 127008023109831) (lf 16175161551) (lf 126454038577176)))) (node (node (node (node (lf 1335443) (lf 119858981978166) (lf 1335443) (lf 1335443)) (lf 128105521160357) (lf 128107668971721) (lf 1974385)) (node (lf 1187857) (lf 3288703017) (lf 712787) (lf 1157564758855909600)) (node (lf 101715631349897) (lf 136351858360472) (lf 139103322218715) (lf 3342673)) (node (lf 2214830105) (lf 34088618950688) (lf 1117024664621465800) (lf 15704342535))) (node (node (node (lf 319495) (lf 138550948364346) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 120410416439491) (lf 6577340466)) (node (lf 10134659219) (lf 3959840803) (lf 6174572564) (lf 3195149)) (node (lf 120407194837147) (lf 1548349) (lf 12913148743045081579550) (lf 1106053)) (node (lf 93469629776035) (lf 5167947843) (lf 68727060930667) (lf 12482723857))) (node (node (node (lf 630801) (lf 136353804124246) (lf 630801) (lf 630801)) (lf 4094042157) (lf 14027432133) (lf 8389492796)) (node (lf 1237015) (lf 279253966913847318) (lf 136903762043081) (lf 3244315)) (node (lf 6241624093) (lf 103916332482716) (lf 6913024067) (lf 1835013)) (node (lf 56627600613411) (lf 56630687948871) (lf 139104396091627) (lf 16643981329))) (node (node (node (lf 385041) (lf 128658296356966) (lf 385041) (lf 385041)) (lf 3288719399) (lf 1695943) (lf 1040446)) (node (lf 118209782145171) (lf 3825655833) (lf 423388948615282714) (lf 3260721)) (node (lf 6375612447) (lf 105015911309471) (lf 56631426072614) (lf 1105937)) (node (lf 127005875298467) (lf 8486466157489772093574) (lf 16175128751) (lf 138548666662936)))) (node (node (node (node (lf 1089541) (lf 131953610063926) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 62129655382064)) (node (lf 663569) (lf 97318524526761) (lf 6107619411) (lf 3195139)) (node (lf 7969822190145161576596) (lf 2287666513556575436826) (lf 139103322218701) (lf 3211615)) (node (lf 725166411895472272) (lf 5033730115) (lf 59930565173291) (lf 16643981319))) (node (node (node (lf 1368199) (lf 15034024008) (lf 1368199) (lf 1368199)) (lf 129204361715875) (lf 1679437) (lf 17249018089)) (node (lf 1220629) (lf 4093943829) (lf 52232641372183) (lf 3326221)) (node (lf 120407194820755) (lf 8389107771) (lf 141302345375905) (lf 1187973)) (node (lf 303139) (lf 630853) (lf 7315742797) (lf 14362001425))) (node (node (node (lf 630829) (lf 126458467762266) (lf 630829) (lf 630829)) (lf 7315365933) (lf 15906611405) (lf 68726725247036)) (node (lf 47830836387863) (lf 105015642742935) (lf 123709622395033) (lf 3277089)) (node (lf 14832345243) (lf 4228341807) (lf 7315677253) (lf 15704342533)) (node (lf 56628540137507) (lf 118210990497987) (lf 139104127639725) (lf 17046683665))) (node (node (node (lf 647215) (lf 139653412798566) (lf 647215) (lf 647215)) (lf 4228243495) (lf 62127843418185) (lf 17249067199)) (node (lf 7896026205551422750854) (lf 466969) (lf 14765744282) (lf 3162439)) (node (lf 6375596055) (lf 140200551833775) (lf 15503777959) (lf 12214919222)) (node (lf 1384489) (lf 43985364631620) (lf 15772475599) (lf 117659019165736)))) (node (node (node (node (lf 565253) (lf 109963645616186) (lf 565253) (lf 565253)) (lf 1400875) (lf 1663051) (lf 16175145137)) (node (lf 1712273) (lf 1080961229026328720) (lf 6241804357) (lf 3260675)) (node (lf 1269787) (lf 279255615845777434) (lf 1135030266232406172) (lf 3244397)) (node (lf 2885984291) (lf 13356277955) (lf 59380809154602) (lf 17046683655))) (node (node (node (lf 79791760533807327459983364) (lf 136352864600136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1053937981860438178) (lf 6241787981) (lf 16712016057)) (node (lf 172051) (lf 32988704571412) (lf 14497276102) (lf 3260687)) (node (lf 981871590655615122) (lf 499757) (lf 1153045214430625952) (lf 12214902838)) (node (lf 368677) (lf 1630279) (lf 8389533805) (lf 1835025))) (node (node (node (lf 1679505) (lf 138553095848026) (lf 1679505) (lf 1679505)) (lf 11879686309) (lf 6376005711) (lf 141304224653501)) (node (lf 47832447049751) (lf 855785096552431766) (lf 1117012018962432152) (lf 3309863)) (node (lf 12684861589) (lf 4228309023) (lf 7248560196) (lf 16643981317)) (node (lf 96218610196643) (lf 127008023060679) (lf 1135039063399415980) (lf 109961363914776))) (node (node (node (lf 1695889) (lf 139653681234026) (lf 1695889) (lf 1695889)) (lf 1450159) (lf 123709085573321) (lf 141304358969585)) (node (lf 252219172996694036) (lf 8120639529) (lf 1810525) (lf 3162443)) (node (lf 10805829783) (lf 1144019320927797406) (lf 132506789404841) (lf 13422878792)) (node (lf 252224121671548936) (lf 128106595147973) (lf 17114652879) (lf 128654135607336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2446c3030235 0x1ca435d488f8d76 0x224600080790d2e 0xe92449c1d703b2) (w 0xed441b4895885e 0x22661ef84be912f 0x16fc44dc3430c9d 0x227e1b3866e913b)) (q (w 0x1aa450c43109e9 0x1c222eac5d70baa 0x1ab2451c6ff0e4e 0x229602c86930e4e) (w 0x22a606388a78002 0x2455c4330b51 0x1a5405f88ad8d26 0x16434c86ae915f))) (q (q (w 0x175235dc6bb0d5f 0x144c03548b1869a 0x40df88a49167 0x22d634b8000914b) (w 0xb2a45bc1d50591 0x4ec27b48b981b2 0x37c06e88929177 0x22fe2a385a0917b)) (q (w 0x226a460c2890119 0x16d42cc48c38b6a 0x160c2bc48c58a8e 0x16b42cd48c783c6) (w 0x11bc04648c98a8e 0x11bc46048cb8c02 0x1a5c2a480009183 0x124431748cd8d32)))) (q (q (q (w 0x23462a28560919f 0xae2469c3b50ac5 0x1ba246ac2a30676 0x12aa374c6d10e46) (w 0x1c9437d48d78922 0x23661ef85788df7 0xaf246dc3cf0ad5 0x1b7246ec01d0036)) (q (w 0x15142b148df8e4a 0x238e00f801d11c3 0x235a472c30505b9 0x194246bc01f0036) (w 0x123c25548e7866e 0x23ae00f801b11d3 0x1b32476c5bf11a1 0x176c03546cd8e4e))) (q (q (w 0x23c626484c091df 0x232479c3bf0ad5 0x15142b648f5850a 0x23e62a2856e91ef) (w 0x23ba47dc5450ad5 0x238c3a948ef8bb2 0x23fe2df864c91fb 0x13f2480c62d0955)) (q (w 0xcec18d49038276 0x1e435286c2920b 0x1c52361c71b0d4b 0x117c33647158e4e) (w 0x6c15082bc920f 0x16fc3274909803a 0x15aa486c3371217 0x24462a6890f8792))))) (q (q (q (q (w 0xb72489c3610ce1 0xd8433749158396 0x24662da8756922f 0x242248dc3db0989) (w 0x18a4469490985d6 0x18042ff808c923b 0x150248fc7330e56 0x1454459492189ae)) (q (w 0x2cc28a813c9167 0x248e27e84f5098e 0x211a492c4530775 0x20ca493c4cf09aa) (w 0x249e49388370996 0xeea494c1e90435 0x1bfa495c3a10896 0xed42af46ff8e4e))) (q (q (w 0x24be2d7864c925b 0x151c498c5b51259 0x24d606282ba9267 0x1942499c9330f91) (w 0x94c45349378686 0x18bc2b086550342 0xedc1d880c30176 0x151c2da84a70952)) (q (w 0x135c3dc87a5091e 0x147c49987b50992 0x23c02f805b09fe 0x1f243ea876d0e66) (w 0x24e62da864c9267 0x14fa49dc3c90971 0x22b249ec09f0136 0xd4c19248ad8d2a)))) (q (q (q (w 0x13d420f88c4927f 0x193428187bd1283 0x24cc3e487d50b6a 0x250e06284a89267) (w 0x6f44694945891e 0x15f42bf87b50f52 0x1ab63568058928f 0x157c34985b70d2a)) (q (w 0x31c0db81bf0002 0xae424a84930946 0x1a4e2a3862f0576 0x19e234ac1e905c1) (w 0x252e49989498cb6 0xdc43d682a10d25 0x1db4399808f1296 0x17402d834f0f92))) (q (q (w 0x18c43e882f9065e 0x1f4306494b9266 0x1ed24a5c94b00fe 0x7a410b83b50b0a) (w 0x6f415a87a90956 0x18b404e80990362 0x189a4a6c2a10f5a 0x15842d687cd128e)) (q (w 0x1994349894b129a 0x274047832f0cb6 0x151c3b68733013e 0x18c43e882f90f92) (w 0x1a1c3e0465b9266 0x16b43e689470c4e 0x27c04e85610b56 0xc943d846938a8e)))))) (q (q (q (q (q (w 0x1eb4164835306aa 0x72c0f181e9047e 0x24b24a3c07d00ba 0x1f343da894b8b5a) (w 0x251c10b857f0b0a 0x6c40de894d0f52 0x151c04e80990d26 0x18c43e882f90f92)) (q (w 0x66c0fb81da8d27 0x42c11f86dd061e 0xb8416c83250d3a 0x1e43d687b10d7a) (w 0x5e41a9836106b6 0x19bc0e5827708ca 0x1742b6856b0cda 0x151c3b6808f00fa))) (q (q (w 0x196c34987c50f92 0x19e202ec9330c62 0x24cc3e0869d8cfa 0x19e236ec05d0fb2) (w 0x162c20b49478cf6 0x16b41d387b50f9a 0x264468856311a6 0xc324a6c547013e)) (q (w 0x181a085c10b05a6 0x1ee41e487b50b16 0x85c03f807d098e 0x1f141df894d0362) (w 0x1f24499865b0d26 0x42c04e81cb0132 0xefc4a681b10426 0x2642b6856b0396)))) (q (q (q (w 0x1f143e48547013a 0x24cc318865b0d26 0xcc415c410b8dba 0x19e236ec2f90546) (w 0x1b743d8894d86e2 0x19ec2b681d50f5a 0x6f446885ad0f9a 0x42c3d4494f8a8e)) (q (w 0x1f1402e87d9129e 0x18c43e8865b0d26 0x131a02ec7c91266 0xcc41c5410b819e) (w 0x1a4e06288e88cb7 0x16842cd843b0849 0x1ea615082ca8b43 0x12f2474c0bb0201))) (q (q (w 0x9341c4493381b2 0x1e24a8c253129f 0xec445a46bb8d76 0x1ca434b46998d32) (w 0x22d600086db0d2f 0x3060c780c101fd 0x151c4a9c5ad0abd 0x255e154862e92ab)) (q (w 0x157a4acc5b50c9d 0x256e2a385b7076e 0x25762498495114d 0xb2a4afc2b10c5d) (w 0x16d432a496186aa 0x258e15482ca8cab 0x13d24b2c43509f9 0x151c2b04967886a))))) (q (q (q (q (w 0x25ae0f7857892d3 0x12a24b6c48f0c5d 0x123c253496f891e 0x25ce1da84a692e3) (w 0x12ea4bac2930c25 0x151c4a5497781b2 0x25ee24784ba92f3 0xaf24bec3b50f69)) (q (w 0x6f4470497f837a 0x260e19786509303 0xc6a4c2c48f1275 0x75c2b649878662) (w 0x6f415c49898a8a 0x26360ea856c9317 0x157a4c7c0c50579 0x6f42b149918b56))) (q (q (w 0x26560de88d09327 0x15aa4cbc2a10571 0x16fc3e649998a9a 0x267627f86509337) (w 0x1ed24cfc5bf0abd 0x4ec4b249a1882a 0x3143d249a38022 0x269426b897c934b)) (q (w 0x125c27f896f094e 0x12f24bec7c10f7a 0x23fc3e649a58792 0x1af635e8078934f) (w 0x26a616588bd0591 0x25a24d5c5f500b9 0xf2447d49ad8b5a 0x26c61ad866e935f)))) (q (q (q (w 0x13243da849112e5 0x13fc3e0897d0f72 0x19f42a0497d8f7a 0x4fc05984c09367) (w 0x16c1ad87b1064e 0xf9425f49b580f6 0x26d61a989b4936f 0x1f224dcc5230cd9)) (q (w 0x18ba3e4c5b50bc6 0x26d433749bb8a8a 0x19843ec89b90f72 0x146c28e85411366) (w 0x16c02f87bd12fa 0x1f0202dc09f0136 0x146e02d805f8a1e 0xfda28ec3530cdd))) (q (q (w 0x23fc3ea497d876a 0x15142df892c9367 0xf9407984c6936b 0x2cc4b249bd8022) (w 0xefc08549bf8022 0x270627f89368217 0xa4c1c749c38faa 0x16c02f89c2938b)) (q (w 0x270e27f864c80bf 0x267a4e3c48f12e5 0xf244d049c98a8a 0x268604f8099077e) (w 0xb824e5c4ff11cd 0xa8c15c49cd86e2 0x16fc3e487cc939f 0x146c3ea84ff0c9a))))))) (q (q (q (q (q (q (w 0x1f261d084348a37 0x18ba35cc7270d71 0x151c43749d18546 0xde433c49d38a8a) (w 0xa8c150880893ab 0x23d601b88f493af 0xb224ecc3b51069 0x277615489db86aa)) (q (w 0x20a24efc5451259 0x1a41a749e1866e 0x117425c49e380ce 0x145c28c806a93cb) (w 0x279e1b788c08a33 0xb624f4c1ef05c1 0x1c9c37b49eb83d2 0x177403485de8def))) (q (q (w 0x177e0a883268bbb 0xc924f6c21f1191 0x10c20e49ef8476 0x10c26d811a93e3) (w 0x27d60d581c693e7 0x2c605881530195 0x27de2c684db0c8d 0xb224fcc2390649)) (q (w 0x24fdc27104de 0x16bc32746978d2e 0x27fe314855e93fb 0x148c500c4970971) (w 0x16438c86b49407 0x28160a682ba8d6b 0xc9235cc6b900f1 0x174c0354a078466)))) (q (q (q (w 0x169427d4a098ba2 0x282e021811c8b4b 0x22e2506c4c9097d 0x11a43134a0f85d2) (w 0x284e03483509423 0xa7a50ac1630a3e 0x9c4954a1784b2 0x112e22587c89257)) (q (w 0x70a058c0230161 0x940e241c3804a 0x71e01281c6838b 0xee21dec0270779) (w 0x9c1dd43b9804e 0x7d601b81f48777 0x7220ccc09b0331 0x27414f41c9804a))) (q (q (w 0x33601180cc853f 0x7ca07bc03501ed 0xd407a41f3806e 0x3ce01a80f281eb) (w 0x11a3e4c0391181 0xcc02240478066 0x65e04d8196808b 0x32a14ec09d0539)) (q (w 0x27c24540cb8046 0x123604f848c8917 0xfaa024c0330091 0xe41f743eb8072) (w 0xfb601c83ec87df 0xfc21f4c03907d1 0x9c49243f18072 0x27604e8a169183))))) (q (q (q (q (w 0x102492c25b13e9 0x25c23d40418032 0xf600c803c88f7 0x11e200cc019007d) (w 0xc41e9403f812e 0xf5601883d487a7 0x76a1e8c03107a1 0xbc0ee41db805e)) (q (w 0x38601680e083bb 0xa520c8c0930321 0xb40714295812a 0x11e601c88ca81c7) (w 0x279a465c30913e5 0xc244fb49e78072 0x30617b80c093e7 0x224a4dec00d1379))) (q (q (w 0xb445e4893805e 0x1a6e34d8000917b 0x234fc69f0001 0x1a8c00046a18d42) (w 0x1a8e35980588003 0x162358c6b100b1 0x1afc03c40598d6e 0x1e636080788d67)) (q (w 0x1b6235bc7270d89 0x1c9c37146bf8e4e 0x1b1639386f08d83 0x1c0236cc7290dc9) (w 0x1c9435546e38e52 0x1b2639286c88d57 0x1bba34dc7250d35 0x1c8c34f46e58e46)))) (q (q (q (w 0x1a8e39186a28d3f 0x1c12359c7230d65 0x1c6435046ef8e32 0x1e638c80788d43) (w 0x2370c6f50dc1 0x1bd402c40018dea 0xd601a801480b3 0x52042c0850029)) (q (w 0xa400a46f18e56 0xce01980148053 0x5201bc0370029 0x20400a40398072) (w 0x20e04180148103 0x5237ac76f0029 0x1e1400a47018ee2 0x1c663bd80148e0b))) (q (q (w 0x52391c7750029 0x1dcc00a47258f1a 0x1ca63bf80148e4f 0x52395c7910029) (w 0x1e6400a476f8f42 0x1dce3c480148ee3 0x523bac79d0029 0x1e0c00a47778eee)) (q (w 0x563ca80148ef7 0x232004c0090119 0x34046400b8016 0x236397808c801b) (w 0xf2020c02b0081 0xac00c403d8056 0x10604880408033 0x6201ec0910079)))))) (q (q (q (q (q (w 0x8402340198122 0x1160108044808f 0x272024c0210091 0x94492409d84f2) (w 0x1bc600b86f084f3 0xca014c72d0051 0x1cd437a40338042 0x1c0639b87008deb)) (q (w 0x1c12046c7370119 0x1d0c38c47058e9a 0x1c8e39d87228e33 0x1c9a392c7550e49) (w 0x1d1439447278e72 0x1cae3ac872a8e53 0x1dc2397c7690edd 0x1d443b9474d8ec2))) (q (q (w 0x1d963b287748edf 0x1dea3b8c73f0eed 0x1d7400a47738e92 0x1dd60dd88d0802b) (w 0xaa41aa82ed116d 0x70e12d81c28eef 0xe2212dc4330749 0x262a3bdc35505da)) (q (w 0x1e0e151877f85ea 0x203a0d5c1ab0385 0x1220e1c7e301b2 0x16d443c40498132) (w 0x151c2af47858b7e 0x274c2da855e8f13 0x1e463c4887e8f1b 0x1e443cac5b510fd)))) (q (q (q (w 0x1e661ad86708f23 0x130a3cec54d0ad9 0x6ba3d0c039006a 0x2052492c283050e) (w 0xaa416449f58b6a 0x285e198878293ef 0x18bc50cc5451091 0x28761db84a69437)) (q (w 0x34004800b0e09 0x17d441447bd8f7a 0x287e2a28547104e 0x229a510c3551039) (w 0x33c16d4a23824e 0x289e2a3862e944b 0x18ba514c46f07d1 0x1bfc3564a2b8a9a))) (q (q (w 0x28be1498614945b 0xae2518c1d50f39 0x3a416d4a338372 0x28de1498388946b) (w 0x28e60e981cf1121 0x154c24ec49d0c5d 0x28f607484c09477 0x28fe3e1878b0d75)) (q (w 0x1c862e680590e41 0x290624984951159 0x290e31484a30ac5 0x140450e4a45857a) (w 0x29260de8566948f 0x166a4e7c1bd139d 0x2401b4a4b8b6e 0x31c15d4a4d801a))))) (q (q (q (q (w 0x29461518339149f 0x89a529c5471095 0x159a374c12b0dd2 0xeb42534a55876a) (w 0x2fc25443ad8926 0x47c18d4a57892a 0x19a427b832f14b3 0x29041db86ac94b7)) (q (w 0x129a52ec4a9095e 0x13da48ec3b5123a 0x151c43d4a5f823e 0x24404a820094c3) (w 0x29961da84aa94c7 0x299e0f783e71499 0x7fa534c48f10a5 0x22b435581cf0032))) (q (q (w 0x31c05f86ad0d62 0x124c24a869683ff 0x29b650b87fa94d7 0xfe2466c54b1199) (w 0x30c0824a6f876a 0x29ce0db8a6a94e3 0x191a53ac52b0cd9 0x28f253bc4db0b02)) (q (w 0xbec4e74a7989a6 0x165e2cb8226939f 0x1d32484c9090e79 0x2c3914a7b8016) (w 0x29fe1d983fc94fb 0x1dd2540c5cb0c9d 0x92c18c47758b96 0xaf2541c33d0c9e)))) (q (q (q (w 0xce45024a858366 0x152422388a68673 0xa8c19c4a058a96 0x2a1e0ea89f68673) (w 0x1b5a544c1eb05b1 0x16c43084a8b8d66 0x33c1654a8d88ee 0x2a463608226951f)) (q (w 0xee2549c46b0869 0x22621dcc39f07fe 0x1be41e84a95899e 0x123c25c4a9794d6) (w 0x69e0d385969533 0x21da2cbca8b0321 0xd644484a8b8a8a 0x73c2b64a9b86ae))) (q (q (w 0x171c32741cf8aa2 0x226219ec33d0b8f 0xcc451b48998992 0xecc28084a6953b) (w 0xedc2e08a48953f 0x22be45786ac9543 0x2a8e01f80590e1d 0x2a96018802d0979)) (q (w 0x14fa553c3b307ed 0x6f45314aa98a1e 0x27c02f853e94c7 0x25430a4aab8136) (w 0x11944be4aad812e 0x1c2401f4aaf920e 0x2ace0de89ac9563 0x2992297c6c30a5d)))))))) (q (q (q (q (q (q (q (w 0xbdc49a46c3818a 0x2ade1468388956b 0x2ae60cf8249044d 0x19b2277c49109dd) (w 0xff43d94abb8a4e 0xd255ec0970122 0xaea55fc00b001a 0x862560c0b9054e)) (q (w 0x12f2561c1e9060a 0xb32562c4990782 0x223a563c2cb04ee 0x2b2e2328ac982f2) (w 0x23da566c18301e5 0xfd42af4acf84ee 0xfd62a285bf0c22 0xfa568c6af1595))) (q (q (w 0x1c242af8465087a 0x16fc55686110d72 0x19bc56781790a8a 0x19b423283f50062) (w 0x2b3e0188ad087eb 0xfd62a283f50ad5 0x2b462a582a50c5d 0x2292540c3491501)) (q (w 0x113403548a5836e 0x2b4e27b84fd02c6 0x1f0400580090edd 0x2b5e1b8832495ab) (w 0x158456cc62b0571 0xd1421f8aa295b7 0x2b76327864d068e 0xb2c563835f0d71)))) (q (q (q (w 0x9cc0d1822495bf 0xc9c12e832c95c3 0x2b96244854295c7 0x106a573c39f07e1) (w 0x3142554ae98912 0x3fe1c180fe95d7 0xe0e1e683cf1121 0x24ca576c5870839)) (q (w 0x6fc4b449338792 0x65c0c0867895df 0x2bce0c2837a95e3 0x229a57ac5bf0029) (w 0x31c57bc3b70762 0x16244c5872295f3 0x2bee00380050006 0x1a4a57ec5231225))) (q (q (w 0xfd43924aff876a 0x2c0e28388a69603 0x12aa3bdc2930ef5 0x2c0400a4b058c52) (w 0x1c944c087229603 0x14001857b0b12 0x9ec14f4b07800e 0x840128219043a)) (q (w 0xed43a24b0980c6 0x15242a588ac9617 0x2c3e0c5838a961b 0x1582588c18b0225) (w 0xf7c3aa4b13837a 0x2c5e244841c962b 0xaf24b4c1bd12d1 0x156c2554b19894a))))) (q (q (q (q (w 0x2c7624f862e9637 0xae258fc3610591 0x193a590c1bf067e 0xa343094b238676) (w 0x53c0a5896e964b 0x5240a3896e964f 0x25c2594cb270716 0x1852595c43d087e)) (q (w 0x12442544b2d851a 0x2cc617e8934965f 0x402599c32f0cd1 0x169c19641018082) (w 0x2cde09c84f6966b 0x2cd609c8b3509f9 0x19321cbc3970849 0x2bfc3a24b398a0e))) (q (q (w 0x136426a87490e4e 0x1c00280030996 0x2cf622385669677 0x1244255855b0c5d) (w 0x1224264841c967f 0x171a5a0c0270042 0x29409445c78692 0x2d16221864c9687)) (q (w 0x2d1e35380c50031 0x1aba4cec32f1339 0x16045804b498372 0x1c00280030b0e) (w 0xa8417289349603 0x18c43b283430e7e 0x2d2e0018005000e 0x2325a6c3431269)))) (q (q (q (w 0x24dc3b24b4f88d2 0x2d4e34b8aca96a3 0x13241df8a6f0e89 0xe3c07e84c1098e) (w 0x72c3b982130516 0xb2c16480cf01b2 0x3e41868021004a 0x1d4415e81bd0e76)) (q (w 0x1c00280031696 0x1cfc15080c505ca 0xd8434e876881fb 0x1cfc3a880fd06a6) (w 0x2d2e562869681fb 0xa8407e8b4d0ec9 0xc003800505ca 0x5fc07b40fd8e7e))) (q (q (w 0x840018119023a 0x184400a4b558046 0x1ca42c2841d0912 0x1ab401e8b2b07fa) (w 0x2fc34b88ad0d52 0x15642558755018e 0xc2ad85450a92 0x840038005002e)) (q (w 0x3f439a872d004e 0x6dc0df81f7091e 0x842c58b1696af 0x2d5c3174b17804e) (w 0x2d5e39f82a1091e 0x25c42b38a050ac5 0x281639a872d002e 0x161439281d711f1)))))) (q (q (q (q (q (w 0xc20a841d077e 0x9c0108007000a 0x85c13f829e96b3 0x72c0eb87550b0a) (w 0x11c459682290352 0x2c5c00a85ad16b2 0x1c0028003004a 0x1cfc15080630042)) (q (w 0x152c2b08b0b0a96 0x1ad435886eb0d36 0x2fc50283b70762 0xaf436e833f0682) (w 0x1cb400b8b570572 0x1cfc15082e50e6a 0x1c00280030e9a 0x1ce42588b550616))) (q (q (w 0xc9c38c41a981fa 0x60c165818706aa 0x1400180cf01ee 0x12c415082e5000e) (w 0x17ec11f42298e7e 0x196a185c283011a 0x29fa32dc2e506aa 0x12e253fc6af1656)) (q (w 0xf2585c52b078a 0xfdc1fc843f1692 0x5c1d483c112e2 0xf453f43c18e6a) (w 0xf0434b81b3036a 0x2fc39a872d002e 0x28120d9c2bb0572 0xecc25580bf056e)))) (q (q (q (w 0x5c0d9833f0d5e 0x293a0d9c48f0e6a 0x6d415c43c18682 0xea43588697067e) (w 0x117c06e83f70766 0x1ae41e284b9097a 0x5c0d986a70d56 0x1d1424787350e5a)) (q (w 0x1ce40d484d70782 0x1cfc17282a101fa 0x12e422f897c836b 0x1cb40da888f078a) (w 0x135c3a2848f0e6a 0x6d607e87390352 0xfde1af80df0595 0x6ca502c2a105ca))) (q (q (w 0x64436986d50d56 0x6d41ae89fb071e 0x135c3a283c1140a 0x1ce415082e50352) (w 0xcaa0d4c73f01fa 0x18c43b241b3847e 0x1aae0e882c8836b 0x24da36ac6310351)) (q (w 0x2c3c08a49fb8a06 0x8c0108229149f 0x1cfc1b0834305ca 0x1d941a880fd0e72) (w 0x136403180610daa 0xc07e87390352 0x14f2114c007000a 0x62c36ac93709fe))))) (q (q (q (q (w 0x136439f82e50716 0x1da434080fd0e72 0x29fe1a181a90452 0x29fc58bc3530cf1) (w 0x1c00280030eca 0x6a411487690d02 0x4620d4c1a90c62 0xb940118021151e)) (q (w 0x6a43b984cd0542 0x1ce40018007000a 0x1f22114c73f01fa 0x8408a84c50326) (w 0x1cde26687370046 0x41c0738b4f0a81 0x2c5c14482290e6e 0x1dcc266867d0cf2))) (q (q (w 0xc00380050352 0xdfa114c0fd0e72 0x133426047378512 0x140d4877314ff) (w 0x3f439c8003000e 0x2a3e15082e5151e 0x1cfc114876906c2 0xb2c0678a4e8453)) (q (w 0xb94011802106c2 0x1dcc266873f0542 0xd0c07e87390352 0x1400382290eca) (w 0x2a3c39f4a4f8006 0x64c0738114951f 0x2c5e26680230042 0xd5438c830b0649)))) (q (q (q (w 0x1c002800306a6 0x2c5c547873f00c6 0x6a43b980fd0e72 0x1da40018007000a) (w 0x1841148351149e 0x11942b540fd80c6 0x8a611c832c8353 0x1a42185c2e512c1)) (q (w 0x3f43a8473f8bca 0x293e05f80ac81fb 0x253e19f894f0571 0x28ca547c3730649) (w 0x140c3284a33867e 0x2d260c5853e962f 0x2c161da8b051259 0xff41fc845d08f5))) (q (q (w 0x2d5624a862e969f 0x13243a842ad855a 0x2d66137838896af 0x2d6e0d2819d0571) (w 0xc3a5acc27716b1 0x3f416c82e101d2 0x2d7e153862e96bb 0x29fa5b0c28503e9)) (q (w 0x186c33c4a7f81d2 0x2d9613e829e96c7 0x2d9e0b6816f0ce1 0x7a44f58b650425) (w 0x2dae24784bc96d3 0xd4c16b8b110719 0xe3607e80230042 0x2c4607484cd0985))))))) (q (q (q (q (q (q (w 0x94561c5831585 0x6d25b6c0fd0042 0x163400a8745136a 0x145b687250b12) (w 0x1caa5b6c0070006 0x23444d85b50bce 0x1ce431880e50eca 0xc00380fd05ee)) (q (w 0x2db40f28b09000a 0x1d8417182d905b6 0x1c8a5b7c0fd05f2 0xc0038b6f05ea) (w 0x13640cc4b6f800a 0xb5c08981190302 0x1cec39c8b6d0432 0x945b782f505ee))) (q (q (w 0x3f403080230042 0x8e17182f90ec2 0x1d2416bc48f1349 0x3f416d80cf01d2) (w 0x269629186708ec3 0x3f25b6c3650d75 0x227400a4b6f929a 0x2cec3238afb16e3)) (q (w 0x1a045b787430546 0x1400180070686 0x2274583875c95f7 0x1d4459d83b50c8e) (w 0x13545808646960f 0x140018b070e52 0x1d4457d8769000e 0x1a245b84afb8046)))) (q (q (q (w 0x14001800715f6 0x1400181b50ea2 0x945b441b5800e 0x2bee07e80630042) (w 0x84c580c1cb11ed 0x18c010802516ca 0x143078afb0e4a 0xb62031c0070006)) (q (w 0x2bec39280631602 0x1c002800301fa 0x17dc04640638c1e 0x72c16c836f06da) (w 0x285c0fe872b0e32 0x16440de82931566 0x3f430780630e46 0x1c0028003036a))) (q (q (w 0x28cc45740638046 0x152422384ab0782 0x2924314862b0a96 0x5c1da88d3123a) (w 0x24760de87350e5a 0xaf451980c503fd 0x6f439a872d002e 0x7fc128820095f7)) (q (w 0x1cb400b80c5168e 0xec41db81bd0e6a 0xcfc1a086b083ff 0x22b434d81ff0582) (w 0xec457d82a7054a 0x1c944ca88e1076e 0x6f448e87290afa 0x1c00280170006))))) (q (q (q (q (w 0x1ab2583c7350e5a 0x29042238b3b8782 0x5c25584af0c5a 0xfe25a3c7350e5a) (w 0x1aa4456803d0786 0x1cb400b86af0d5a 0x1a9c01e43f98e6a 0x111c1d683fd115a)) (q (w 0x31406383f90882 0x9540db8b47017e 0xed42a2855f11a6 0x162c2bf87450e4a) (w 0x18c3ae8b070e76 0x14001872d002e 0x232031c023000e 0x11b421a43ad81ca))) (q (q (w 0x2c1e29184ba87f3 0x12f447c80cf1229 0x12243a8491581fa 0x2da60138021082e) (w 0x7c41ee836f0119 0x33c3aa82db05ba 0x2da41df84bd122a 0x2da6247806301fa)) (q (w 0x7a439283c91229 0x1d1448e873b0432 0x3f4010848f16d2 0x1c01280630046) (w 0x1d825b4c0050006 0x31415b8739071a 0x234c0db81bf168e 0x1c941458545125a)))) (q (q (q (w 0x1cec10c81e9043a 0x8401283b5123a 0x14001802301fa 0x2321c6c063000e) (w 0x1d8607e836f06da 0xe343948b410ea1 0x140018b690ee6 0x245248ec063000e)) (q (w 0xf743a48725091e 0x120420b83bf07b6 0x1400180270042 0xe22240c063000e) (w 0x273c39d821d0516 0x8c010802506a6 0xcc403181b50e9a 0x1d0c0028003000e))) (q (q (w 0x7941d68738804b 0x285c15d873b018a 0x120401282db05b2 0x8c07e838d0e52) (w 0xc00383310546 0x6d648e8743000a 0xf7416d87610049 0x23ec25e8755019e)) (q (w 0x9624780fd077e 0x8420b8471145d 0x2c543b943ad804e 0xeb41df802511f6) (w 0x6d400a8b090e46 0x1c002800300c6 0x18e5ab8418804b 0x96012838d0e89)))))) (q (q (q (q (q (w 0xa9c0dac2a51159 0x158a1c6c72d002e 0x234a1d5c3ab0a92 0xeb60de897f0c56) (w 0x13da1eec497160d 0xa1c0fa4481827a 0x1d0e1fa801483eb 0x1ab23a2c0f105c1)) (q (w 0x11143a4c3b1071a 0x12fa48ac735002e 0x25fe2a2891d91e6 0xaf412b83411229) (w 0x6f44ca88e10582 0x7fc1c68afa960f 0xe3a0ffc4450762 0x7f20fdc10303f6))) (q (q (w 0x7fa147c28f0376 0x6f458388e111a6 0x1c8c2a280231626 0x7fe00380050006) (w 0x2bee06b852512f5 0x131a583c0cf05c1 0x6fc1604b0987d6 0x34c0804b15867e)) (q (w 0x1ab435788ad0d52 0x40639a872d002e 0x1ab4020818f0209 0xed41d8838d0d4e) (w 0x5c31684ab076e 0x142a1c6c0c50e6a 0xedc3518711167e 0x157a59fc735002e)))) (q (q (q (w 0x6dc52e8b3f168e 0x151439a872d002e 0x2c541c683c1169a 0x1c9c01181f7018a) (w 0x3f401281ff0606 0xaf40018007000a 0x1c9c0628b15071a 0xc0ff81f70606)) (q (w 0x8c07e8007000a 0x2d1c4ff41ff804a 0xf7c031472d8956 0x1ca408085850ee6) (w 0x1cb41db83b50762 0xe3415e83c1036e 0x8400380050006 0x8c39d80c5004e))) (q (q (w 0x1d22010c1ff0eaa 0x18b41a084ab076e 0x1cd400b82bd0582 0x8c01081bd002f) (w 0x3140118b15018a 0x9e0c180f48043 0x18e14985e30eb9 0x1d5455985f50e55)) (q (w 0x1ce4181872303fe 0x1407e80250042 0x1d72080c003000e 0x7fc3aa81010bd6) (w 0xa3e0e5828e8203 0xe36080866d0ed1 0x2d74063828f1229 0x158c1c685230ee6))))) (q (q (q (q (w 0xb0415c862b1626 0xc0c39181bd065e 0xc1c08087690046 0x3f401280210e72) (w 0xc00380050e0a 0x72c03181fc8203 0xc9c09f80e505c2 0x7fc3aa80610202)) (q (w 0x1d3401186dd0e32 0xc0c39181bd060e 0x3f401280210e72 0x1860018007000a) (w 0x4e40c481930ea1 0x6f436e871901ca 0xc1c3a683030e46 0x1c0018005004a))) (q (q (w 0x23407e80210e72 0x1d5403085f70bf2 0x17dc3b0406183fe 0x1c640ff875500c2) (w 0x6f4183874d0dba 0x8439c83030e46 0x1c00280fd004a 0x245431740618006)) (q (w 0x158c00b8a43018e 0x1d642a38b130b72 0xc0c39181bd00c2 0x8c01280210e72) (w 0x3f400380050006 0x1606283ac8007 0x1e0db82a50579 0xa8c3b889cd0e31)))) (q (q (q (w 0xc01b80350542 0x8658a86ac802f 0x12ea011c1d30ad9 0x2d4a012c4bd08ca) (w 0xec4452406184ee 0xd0c32b4063876e 0x3f61b28672811b 0x24fc33741018a5a)) (q (w 0x7fe22f8ac883fb 0x4f2147c2eb132d 0x55c194438d82aa 0xc458467382c6) (w 0x175600185d48e0b 0x22ca035c00300d5 0xc477472d8006 0x1ce60018a088e6b))) (q (q (w 0xe228cc0030a31 0xc3d040398006 0xde00180368e77 0xd2042c0030109) (w 0xc04040358006 0x20e00180828103 0x299a3a4c0031499 0xc55f47518006)) (q (w 0xe0018ad28eab 0xb223acc2910d75 0x26ea3aec2a105ca 0x2439347618542) (w 0x1c9e3d2800b001a 0x1a6a3b4c55915b1 0x159a156c2ad0556 0x206a3d0c01f003a))))))))) (q (q (q (q (q (q (q (q (w 0x1dc2452c82f13b6 0x1eb40058009001a 0x22ce157862e9163 0x115e22b816300d5) (w 0x9540d082a7114d 0xea425282c10576 0x23be2ac862e8753 0x16a248ac2710cdd)) (q (w 0x2d8416d493f8476 0x16b42cc4a0985ba 0x1e436f81da9487 0x106c573841c949b) (w 0x299e1528a8494bb 0x27c04d851b0a75 0x4ec27d451b8f82 0x2a16281864c89f7))) (q (q (w 0xcaa55fc5b50ac1 0x82416d4ac98276 0x53c15d420985c2 0x24d4062890095a7) (w 0x26c29d4b3f85fa 0x143c02d4b41813e 0x2d1e33687d880b7 0xe2c594828d0b2d)) (q (w 0x165e3b6808f0712 0x7f25abc41f09e9 0x1ec409d87010476 0x13dc27a84331362) (w 0x16c3ec8b4100ba 0x1ed424886c280bb 0x1ee426684c90f4a 0x26c29d8b470a46)))) (q (q (q (w 0x1ef402d87d9013e 0x1f403d807f00ba 0x1ee02d893c80bb 0x41203ec2930721) (w 0x1a5c0a486a90082 0x1c1d88063037a 0x3144a284ab0582 0x1ed426b87a501a6)) (q (w 0x123c3b6808f0e66 0x7f621984f480ff 0x22e203fc07f0181 0x2c6c4c7470186c2) (w 0xb0403f80628f63 0x2b040628b3f07e6 0x23c39987a509be 0xbe419784b10eda))) (q (q (w 0x26c02d809f0a76 0x1a143e8867d00ba 0x3845a5407f80f6 0x1af425586c9017e) (w 0xd841da8ad1111e 0x135c2cb87b506c6 0xcbc17c807f01f2 0x23c399848f00ba)) (q (w 0x1f34295852d0eda 0x1a1c5a3853b0fb2 0x27c34287d10cfa 0x1fe03d809b00b6) (w 0xed402e832f167d 0x13343d284c90f6a 0x27c29d807f0f72 0x1f4433e809b00b6))))) (q (q (q (q (w 0x184202dc07b0d0a 0x14241d4405d88be 0x2cfc49b889b0766 0x1db404787330686) (w 0x26c29d84c90f6a 0x1ee402d87d5013e 0x1ee3d2830100be 0x1ec3e884cb0a75)) (q (w 0x27c04d87b900be 0x269a03fc9b900f7 0x1f5403f87d90d06 0x16c4d9407f80b6) (w 0x2d9c1b2817a8753 0x19ba0bdc0d70a5a 0x29d4447859786c6 0x4b40bd876d011e))) (q (q (w 0x95c35186af0da2 0x194432688e7088a 0x12a405d80c3094e 0xea43e686830fb2) (w 0x16c3ea808f0e66 0x1fc03d848f0f4a 0xd8c1b2888e80ff 0x2ee337876d011e)) (q (w 0x2d343d240c38d5e 0x12ea096c05b0faa 0x1aba0bdc0d70a5a 0x142404787331502) (w 0x16c3ea807f0a0e 0x2cb205dc7d90176 0x23c385888f007e 0x271402043a98eda)))) (q (q (q (w 0x63425d810302f2 0x1abc35483a901ae 0x14ec26f83f30b8e 0x1ccc05d86830f9a) (w 0x12c404f809b011e 0x141c28484ff091e 0x1f543d2863500fe 0x41205dc07b00b6)) (q (w 0x1044858387018a 0xdaa082c3f30526 0xd0c1c482c30546 0x1abc37986a9020a) (w 0x14ec2e384df0d6a 0x29d43ec86830f9a 0x4b405d807500ee 0x27c04d808f0e66))) (q (q (w 0x141c28484ff0962 0x1f543d2863500fe 0x14c205dc07b00b6 0xd7c082c6a50e36) (w 0x23c1c4835d06c2 0xd7c1c5412d8eda 0x1c6c48b8531031a 0x1ccc096825100b2)) (q (w 0x16c3ea864f011e 0x4b606c802512ee 0xb3c0c681fb03b9 0x1b7c3578acf111e) (w 0x1ab456f82ab0d6a 0x636047876d0e66 0x1cc1ae866f0a61 0x18ac15683cd031a)))))) (q (q (q (q (q (w 0x1ab4358871b15be 0x94096834500b2 0x1eb406c8977097a 0x1db404787330176) (w 0x142403d848f0f4a 0x1f5403f85070a06 0x1ee3d2830100b6 0x16c3ea86891335)) (q (w 0x1f4402d87d51136 0xa84380407b80f6 0x1ec555407f85de 0x135c4e387b480f7) (w 0x2dc06781148177 0x2644d0896f097a 0x17c29d40998136 0x133402fc09f0136))) (q (q (w 0x1ec05d80d98f72 0x146c04c87c48177 0x123c4b883a70176 0x1ed204cc07b01b2) (w 0x27c29d84d7136a 0x1f3404d809909fe 0x16c3ea807b0d06 0x26ac29d40bb9556)) (q (w 0x26c04c84ff013e 0x1d6204cc0bb0f8a 0xecc253409b851a 0x2a04061409f8a0e) (w 0x1f5453a808f0e66 0x1ee404c87d900b6 0x23e03d805f099a 0x2661a385090ca1)))) (q (q (q (w 0x123c04c809f011d 0x133426b87b90f6a 0x16c3ea807b00be 0x125c291893a80b7) (w 0xd0c15082ba80bf 0x23e0a4838a80f7 0x263204fc3a307d5 0x170c35640bb8a8a)) (q (w 0x94412b83908187 0x2bb4573841a81b3 0x52607a8a08825b 0x1f020c6c39f0775) (w 0x27fc253405b80b6 0xb3e1508a0e83f7 0x76a177c5450abd 0x6742b04387916a))) (q (q (w 0x34445643a98a96 0x9c414a40d18d5a 0x2652138c38b0722 0xd544b143b38b7e) (w 0x146e47984148977 0xb62379c3430575 0xb944cb470186e2 0x1d22399c3430e37)) (q (w 0x16c47a47498016 0x200c0f488728eb3 0x206c31888188edb 0x9e05980268f4b) (w 0x2c004800d0e49 0x2cc56647ad80b6 0x27e235809e8f6b 0x2b2a0d3c24b034d))))) (q (q (q (q (w 0x25c0ff424b8062 0x1ee617a8a3283ff 0x28fa3e0c5471485 0xc045a647c58ea6) (w 0x1f460178a388f9b 0x18a1c1c0310705 0xbd451b4063803a 0xab631582ac8fab)) (q (w 0x180e301808b0c09 0x1e32302c5b915dd 0x16c3a4478d8b2a 0x1f6607884c08e93) (w 0x1f2245ac2870e91 0x130425f88f3830e 0x1a0433c805b0996 0x106c22783ba91eb))) (q (q (w 0x243b244198832 0x24ee02d800b001a 0x19e249ec2a10c5d 0x285c40249638d02) (w 0x243c42049779196 0x1fba4bbc54512ee 0x275c17289771172 0x6041ba87a5105e)) (q (w 0x214431a8379030e 0x25de1a9863111ea 0x210426a858d0825 0x157c40283a7076a) (w 0x21f444185ad132a 0x24ec2fd85f108d2 0x258c14489770f92 0x16c31888750a8a)))) (q (q (q (w 0x26361ed84be92ef 0x1d824cbc2890c0d 0x79416c4761891e 0x55c229851e9337) (w 0x268649584fd09ea 0x112623384490919 0x22a24d3c2350649 0x21aa4d5c493036e)) (q (w 0x219a4bbc63112ee 0x13d427f897711fe 0x271628188549367 0x1d5602d80090ea9) (w 0x27fe4bb89c5126d 0x282602d88f30cf1 0xc94519c0b30279 0x1a4226835109ee))) (q (q (w 0x17f4141843500ce 0x16fc4154a398eaa 0x290e32688e7147f 0x13dc2d384ff065a) (w 0x28e404381830c0e 0xe8c23589770cee 0x130450489ff1366 0x147a4d9c631097e)) (q (w 0x55c09e49ff80ca 0x1fca51cc4fd09ea 0xecc4134aab837a 0x10d2565c82b0fe6) (w 0x13542094acd889a 0x98c1924ae78b0e 0x2cb626584be95df 0x14e25a0c4cf013d))))))) (q (q (q (q (q (q (w 0x282a5a3c63d0c6e 0x8440224a0b8612 0x4b6096821180b6 0x2025a5c1870169) (w 0x123c4ab4b4d81da 0x2d8610f826896bb 0x2d0a5b3c58b0c4d 0x5ce27884eb02e6)) (q (w 0x1ab45ac81a31521 0xc6422381450b5e 0x2c8c19e89f70636 0x13c619b82a911ce) (w 0x195a23bc477154d 0x289a32bc347011e 0x61427b49f78552 0x2a9e099832a9523))) (q (q (w 0x3d2519c1831465 0x21c04583e90022 0x2da607782e09687 0x2b246cc58511b1) (w 0x1abc34b80bd0242 0x2f609784f6815b 0x16c216806b0a22 0x2dbe28884f68243)) (q (w 0xd545b8c2f11351 0x24006871896e7 0x8f238cc05b0016 0xc9211ec5a90506) (w 0x28ca5bac3730506 0x131c27a8b7782ae 0x2dee2368b7989fa 0x16c16e88f30af1)))) (q (q (q (w 0x16c0068a7c91e7 0x1cb421684f894fb 0xd341a5832100d6 0x10ac27a4b7d80b6) (w 0x2dfe02d806b0e5a 0x12fc26384d101e5 0xdd43e484be9703 0x122a5c1c05b0cf2)) (q (w 0x114629e854108a2 0x2212278c2f109e1 0x16d44ef4b8586c2 0x1abc15287b8970f) (w 0x3453d47b98d2e 0x1a0c33c4a7b80b6 0x2e2e17b8ac09713 0x2afa5c6c3031469))) (q (q (w 0x95c15c4abf8a8e 0x1ac25c7c1bf11a2 0xaf42b1814b088a 0x4cc035414b8572) (w 0x16c19283270466 0x1c1602d87049723 0x1aa2eac05b0ba9 0x16c3e4406b80b6)) (q (w 0x11e02d80468f93 0x11e2022c05b0089 0x16c396447980b6 0x1cd602d87348e5b) (w 0x146239cc05b0e71 0x16c4f3451980b6 0x3602d800c93cf 0x2a004c05b0011))))) (q (q (q (q (w 0x16c3a8400b80b6 0xe02d80028ea3 0x2202dc05b08ad 0x2c7a22bc5e70bd2) (w 0x73617682ab039a 0x1aa155c3611019 0xc62176c34d0696 0x8dc0054b1f86b6)) (q (w 0x2e5619b89fc9727 0x15e2278c35509e1 0x16b44254a299452 0xc0417887da972f) (w 0x281e1a58a069733 0x13d4099842d00d5 0x18043aa4b9b89ee 0x97c14f4b9d8bfe))) (q (q (w 0x297a5cfc21b0432 0x297e473831b09fe 0x1dca5d0c6910cf1 0x1dce00680090016) (w 0x2a5d1c15b032d 0x2401c4ba58bfe 0x8f25d3c3e507ce 0x15dc263423d8866)) (q (w 0x3bc2634ba981e2 0x29c60c78a709757 0x2eb6004800d0e5d 0xe2a5d7c8b50af1) (w 0x3c45ce4bb18686 0x2ece1f28038973b 0xb825dac0e505bd 0x32075c37901d6)))) (q (q (q (w 0x1f225dbc37706f2 0x1334262867906f2 0x4e43d64bb981d2 0x1c8c54e80149777) (w 0xde438c8ba50012 0xbe41a9837106ee 0x1c8e2ff8679176e 0x2e744f48bb3098d)) (q (w 0x15dc5b44a9d8cee 0xde45d34ba59756 0x3c5d58ba506ee 0x2a742f58722974b) (w 0x16bc4ba4723974a 0xbfe17f8a36953b 0x1d52091c1231445 0x12fc26083e701ce))) (q (q (w 0x248624489209447 0x25c425384911089 0x179c2f48754946f 0x12bc4d584a6974b) (w 0xed44ad88d314ae 0x2eae0058bac9357 0x2eb643a850310ad 0x2ef60c180b301ed)) (q (w 0x1aa449c8930591 0x255443e4bbf869a 0x1e1444d4bc19106 0x2f1623684f49787) (w 0x13d245bc2a1116d 0x25544254bc79256 0x151c2b14bc9909a 0x21e44b488009797)))))) (q (q (q (q (q (w 0x2f3e5598804979b 0x20125e8c88310fa 0x158a5e9c8751302 0x1a0c29c4bd58362) (w 0x1e463c8888a97af 0x158c3c681bd0ffd 0xffc25f4bd993a6 0x123c41043ff8816)) (q (w 0x2f76247884c97b7 0x46408d81590195 0x2416151890482b3 0x2f7e5e087850abd) (w 0x2a5f0c3f51055 0x2f525f1c37906ee 0x2cc43ee4bd593a6 0x25544424be5905a))) (q (q (w 0x16b44414be790fe 0x2a5f4c78510fa 0x6ba5f5c37306ea 0xa161428bed846a) (w 0x21f443a891110a1 0x1e544ca4bef9082 0xef25f8c80710ee 0x2202204c409089e)) (q (w 0x252c420444f87ea 0x193a4a5c87d1106 0x254c4414bf38f0a 0x274c5ef495390fa) (w 0x2fd62478a2a97bf 0x21d440d88510552 0x28ca5fbc82f10fa 0xb9440c4bf982aa)))) (q (q (q (w 0x2f0c4354bfb85f2 0x2ff600480149787 0x1f52002c2f50009 0x16d44b44bff8686) (w 0x300605980f492d3 0x21da601c3e10071 0x30164298843135e 0x472603c08b06f5)) (q (w 0x2fd2169c11505a6 0xa8c4c34bf58546 0x20bc4d8888a930f 0x20b44d888889813) (w 0x12fc26987b49817 0x113c4394c0d898e 0xaea227c889110e 0x2b52607c8310546))) (q (q (w 0x61409e4c11801a 0x19344a94c1382ae 0x304c27e495397d2 0x25c44284c138022) (w 0x24ac60988c0982b 0x2fa43264c13978e 0x61422584fc982f 0x1ddc402444b8112)) (q (w 0x3066417881b10ea 0x306e2628a3309f9 0x206c43a8a871009 0x2d40404a87905e) (w 0x209260ec187030a 0x2a744404c1f94da 0x6bc0414c219006 0x30965ed84a69847))))) (q (q (q (q (w 0x14440354c2794da 0x20542d788169853 0x30b60c387549857 0x182a617c32309f9) (w 0x8cc618c5a90862 0x23045e34c338512 0x30de16787ee986b 0x222a61cc7c9097d)) (q (w 0x324cfc885133e 0x30ee1b983750be2 0x22ac5ea861f04d1 0x1444191832100d6) (w 0xe841d389a109fa 0xef42be8c13186a 0x9a2191cbc708a6 0x2f56140827d17aa))) (q (q (w 0x32c169830f0291 0x4c008836f0332 0x30ec5ea84bf06fe 0xe7c1d3844b0696) (w 0x15f4206840b186a 0x143c22983bd0b16 0x304c5e3872d0a2a 0x8cc2d440cb8646)) (q (w 0xc8c39680cb0293 0x30d41d08c13178e 0x6664e989528197 0x12fc169c9711791) (w 0xe7c27f83a70647 0xef420580cb186a 0x16a2065cbc708a6 0x21aa206c3a1185e)))) (q (q (q (w 0x32a225cbe90c9a 0x32e6098c35081a 0x6620d9c36d0365 0xef42c385810c62) (w 0x2f1c22984ff074e 0x304c61a840d0196 0x194449c89e08197 0x1d243aa82e08333)) (q (w 0xbcc1aa8a86881b 0x20bc44388051036 0x2a1e004813c92a7 0x1d525e4c35b1051) (w 0xb6c16c803503d6 0x304e2f1859297ab 0x22c2098c13109ed 0xcec18e4c2f8176))) (q (q (w 0x30f61b088089877 0x300261fc17d032d 0x79416c82e10606 0x31061ad88249803) (w 0x202206cc010819 0x21c3054c43826e 0x311e0e081ae988b 0x8b404181df035d)) (q (w 0x2c3a18baa83bf 0x267a3a1c93b0f5a 0x243a1499f9516 0x28fe51f889a8e87) (w 0xd2545c2830b51 0xaa440c40af815e 0x12ac0a684a69893 0x31361aa88169897)))))))) (q (q (q (q (q (q (q (w 0xc7418d8275044d 0xc361868212844f 0xc7645a8c230c15 0x1312611c8a11889) (w 0xc725fcc4f717f2 0x26c44124b939726 0x313e0c184f8988b 0x20c2628c35b104d)) (q (w 0x26c44154a219442 0x31561ad881e98a7 0x27842d788e71055 0x1ff262bc6510c9a) (w 0x228430547fd942e 0xecc4034c599516 0x316e0f882d88767 0x20c04280810e85))) (q (q (w 0x317e62780f498bb 0xe2a545ca8b0c15 0x2a630c81506c2 0x4e427c4bed97da) (w 0x31961b0881898c7 0x1fdc4258a311019 0x165c35d4c679092 0x2c0f58bec98d3)) (q (w 0x2496492800a98d7 0x1ffa636c23b0659 0x27f203ec87900fa 0x31c64388c6f8686) (w 0x205a639c3611025 0x2143044c75970a 0x6f44024c778106 0x2fb40f6800a98f3)))) (q (q (q (w 0x31ee1978bf283db 0x304e2be857f1825 0x219263ec3611029 0x8ac1924c7f8b6a) (w 0x320e1a1898a9903 0x21f2642c283047d 0x29243ff4c878a8e 0x2fa444d4c898f12)) (q (w 0x32364ba88049917 0x309a62fc30718bd 0x21aa647c4ff074e 0x1ddc4054c918332) (w 0x324e40f87f51072 0x1caa64ac5810779 0xf2441d4c97925e 0x12fa2b8c79d0ae2))) (q (q (w 0x326e33c8c998a66 0x309660a88e71849 0x12fa64ec35b1441 0x114c1de840b0772) (w 0x2f6460a4c9f978e 0x1ac0a484ff074e 0x327c49589a10a22 0x2f1c22983bd0b16)) (q (w 0x24ac1d3814917be 0x114c4d0851100d6 0x306c6124bdf978e 0xee427f83a717be) (w 0x144449583bd0816 0x2f7e5e384531342 0x6744b88a97094d 0x23dc471856b005e))))) (q (q (q (q (w 0x116c4e988630ac6 0xe9c192822b001a 0xef41f984ff0196 0x5241a5850f0726) (w 0x2f7c27e81390e5a 0x24ac5e384530776 0xe9c2c58c268727 0xef42058c1b09fe)) (q (w 0x14541c9850f0772 0x24ac5e3845317be 0x2a5c54582d2952f 0xe4c60d813d0112) (w 0x102c1dc84ff074e 0x13f428a8011077a 0x2f1c22983bb17be 0x25c442443939256))) (q (q (w 0xe4c32c8678952f 0xe4e5e38bdf0196 0x26f625f84cd1379 0x14440358149182d) (w 0x15f425f89a1182a 0xe9c49583bd0816 0x114c1dc839309fe 0x15f41694bdf978e)) (q (w 0x131c27f83a7077a 0xe8427e81571466 0x1502612c4530772 0xef44d0840b0d16) (w 0x5f46128c130812 0xe8427e8157027a 0x114c5ef8c350022 0xc8a0abc393178e)))) (q (q (q (w 0xef40a4840b0afa 0x13fc1d383b91256 0x55c396839308a6 0x131c6474323978e) (w 0x14541d084fd1466 0x143c1918c35073e 0x55c22983bd0b0a 0x13f20abc393178e)) (q (w 0xb4a191c00d0272 0x17d45b183bd07fe 0x13fc06583a702ae 0x32541c98bc708a6) (w 0x32e5e384530726 0x8ac01c83e10645 0x55e27e813b045e 0xd42179c2f3116d))) (q (q (w 0x1a44ff43a184c6 0xf86217800c8773 0xffe00687551611 0x131a204c5e9166a) (w 0x1474204440b813e 0x143461444098bce 0x22de14489f8885f 0x14f24fcc00914f5)) (q (w 0xc9a207c53f081e 0x147a4ffcae30006 0x10bc0b18b09889a 0x22ec571832709fa) (w 0x13fc5ab4b358276 0x4cc215806a978f 0xe925efc4f709ea 0xa1c3054c1387ae)))))) (q (q (q (q (q (w 0x24fc11d81af0862 0xe942378a8a984b 0xdb40054c278866 0xbcc53e4c2986de) (w 0xbce45887ad14f6 0x28b253dcc651111 0xe6c2a684250f86 0x1f421cdc59f0b36)) (q (w 0xa8c18c459f82f2 0x6b40fa4a2d8676 0x2e4c2188a38835b 0x2e4e07780f1006a) (w 0x101626384050981 0x7ac6184b939726 0x15aa0d6c1f5035a 0x107c2cc41f58a9e))) (q (q (w 0x21e261ac4f51863 0xe2632c8710f3a 0x2502647c0ef07ae 0x22fa4a0c93909fe) (w 0x1b8c1ca8ae1084a 0x92c2b185b70db2 0x11940bc852e992b 0x2c4c0de8c94993f)) (q (w 0x9dc2328a6306b6 0x1c0ed4c958c0a 0x256c35686df018e 0x1e9c35c807906c2) (w 0x11940178605192a 0x138c471827702f2 0x19b44cc82f913a6 0x14e264ac79d0cde)))) (q (q (q (w 0x65a650c4890992 0x32960be8ca382a2 0x14fc4ff8ca789ae 0x143c34384890a72) (w 0x209c337835310c6 0x18cc2c98c950ffa 0x1f445358b5e992b 0x19bc23281790496)) (q (w 0x73c2b5856d0cda 0x6f42b183b10046 0x1d5c43787ff0fa3 0x274c64a87c70f1e) (w 0x12cc1cc83d096bf 0x53c567439988ca 0x165c33782530886 0x1e3449c89591332))) (q (q (w 0x69431744b3957e 0x1b7c37d81db0732 0xd8c0bc80790d7a 0x2664337891708ca) (w 0x118c1cb4c9591ee 0x32ae09984f69953 0x32b61db850712e1 0x32be1db85c90abd)) (q (w 0x1abc2848b270ca1 0x1312658c52d111e 0x2645b644c5819e 0xe9c4c8839296db) (w 0x264621684588727 0x56c26b8c3f09ed 0x1224334840f0a72 0x30fe2e7850f0d0e))))) (q (q (q (q (w 0x14ba659c72d1735 0xbec5314cb59962 0xbc2328cb494c7 0x238c0bc88f70ad6) (w 0x19bc2a28caf0b2e 0xc4017856e996b 0x238c53187d0996f 0xbba65cc545196e)) (q (w 0x19425a2c5c9168a 0x1162047c347011e 0x17462e8842d0a1a 0x305465dc4470abd) (w 0x74c47b4cbd876e 0x193427f8b9a83a7 0x13040788ba4997f 0x2a0465a4cc18992))) (q (q (w 0x20143d384e3196b 0x141c54b4cb99972 0x165c6584a97876e 0x1f0c424852b152e) (w 0x2a5e54087530f16 0x3304658cc730cdd 0x32e443a8863152e 0x1f4254bcb5f0b26)) (q (w 0x1efc2a28cb711c6 0x281c65947d1987e 0x30fc3e887fa9973 0xd4c65c8c508fa3) (w 0x22dc5dd832a9973 0x32cc119834b0bce 0x30fc3e888629777 0x19b45af8593152e)))) (q (q (q (w 0x2a5e06281908fa3 0x2d7e5c88a07177d 0x29f25dfc45d0ad5 0x2541c74a7d8012) (w 0x1e644124c3f8126 0x304e2198c129987 0x27e2662c9b11059 0xb62663c36f06da)) (q (w 0x1c6c40c4cc98396 0x33361b18b6c9997 0x32bc3ba8ccf8cde 0x332c660884f0a56) (w 0x1f3c3cb875f0686 0x200c0de88870a8a 0xa9c4544ccb90d2 0x164c665866c99a3))) (q (q (w 0x21ea665c7d110e6 0x1f4466588871282 0x13dc09c81969283 0x19a429c815b09ae) (w 0x143c34384890a7e 0x25042c988691997 0x334e3e88cc50fa2 0x20b266ac42f1735)) (q (w 0x32ac6624cd79646 0x176c39687350fa2 0x1d923e8c94119a6 0x17423b2c6f5196a) (w 0x234c39445d1890e 0x9a456481b10382 0xff24c1c9831283 0x1ab4669c03d0882))))))) (q (q (q (q (q (q (w 0x7ec1e08b310d4e 0x129c197862d1482 0xed44a082f9036e 0x1e6c3e9884111a6) (w 0x260c12281f70ec6 0x336611988ab09fe 0x336e0e08b01035d 0x22ac66c88bb0eca)) (q (w 0x151427182330536 0x33663e8858b19aa 0x13fc25386291305 0x32c24c1c2331156) (w 0x22ec3928c4703c2 0x8cc14d88ab1306 0x335441c8875076a 0x260e3e8858b19b2))) (q (q (w 0x218c1198cdb0edd 0x32c61dc81fd1176 0xc8a66cc42d0b51 0x336e21985e70bd2) (w 0x58e09981630655 0x58e0b18cd90a3d 0x2d2e59a8b4b0011 0x13fc27e843116a2)) (q (w 0x1dba5a8c1610266 0x147c21684fd0276 0x58c11d823916a2 0x260c6588b9b19b6) (w 0x10b449f41638fa2 0x21d44ef8840927f 0x260c2d58cbe9307 0x162c0b185ab0ba6)))) (q (q (q (w 0xf41fe41638fa2 0x17340628cd296a3 0x7ec38f86a7095e 0x1254249869b1482) (w 0xed446984a7036e 0x1e6c43a88410a8a 0x13fc4e084938ec6 0x1f442c581f70c1e)) (q (w 0x32d238fc2450b2a 0x115a4e0c7250dea 0x314222bc4f7026e 0x311c0e5866f11ee) (w 0x138c22b89c10462 0x8c4134445783fa 0x1d9439249c18382 0x58c22b87d08ecb))) (q (q (w 0x26c441744578e3e 0x137a22bc16308ae 0x4c11e471f832a 0x179c2f4800a847b) (w 0x138c3b280bd1963 0x1744217806b0262 0x32d205ec23d0196 0x2f427188630f7e)) (q (w 0x173205ec16308ae 0x18bc52084470e3a 0x95415181b70926 0x20bc2a288d31306) (w 0x1d8c3cd88751082 0x162c0fb860f017a 0x2f60b185950fa2 0x14fc098c15109ed))))) (q (q (q (q (w 0x218a11ec42f02c7 0x8f611e883713be 0x8f222bc3371049 0x188c2d587d10b16) (w 0x2f439c85d30c4a 0xed415b84ae817b 0x24e4328883b11a6 0x1c2c01e8b4e847b)) (q (w 0x142459f86af0d52 0x1f1c3ab883b076a 0x124e2da85c90c96 0x327a2e6c2b31639) (w 0x29ac62545d184ee 0x9dc0ce8acf0496 0x1ecc25988388c47 0x12ce2da87a1125a))) (q (q (w 0x20ec4968a810925 0x188a11ec23d0966 0x234c1da895b0b72 0x260c3ce89990cde) (w 0x1f4c43a887d1082 0x183c11e87630f36 0x274c3e8858b03ee 0x9242b040bd817a)) (q (w 0x76c1b38ae10b72 0x1b8c46f85a10346 0xf0c0bc86bd0db2 0x19bc13b84650496) (w 0x2b8a11ec79d1332 0x187409c853f0302 0x21a43a68cb10c36 0x92666d84ff1176)))) (q (q (q (w 0x12bc25380c712b9 0x3354124893686cf 0x331405e888710d2 0xed43c64249817a) (w 0x92443d88870927 0x1f442c580bd107e 0x314433840bd8cda 0x12ce15a84aa8493)) (q (w 0x6dc3568a410c5e 0xf241fd46238132 0xf2604b80910f6e 0xfee27a809f097d) (w 0x172c2b082530c9d 0x131c2048a3284a7 0x7f427b83eb02aa 0x143c34388a10cd2))) (q (q (w 0x8cc4a044098b9e 0x336c659834b0536 0x1efc297464b8b9e 0x23dc0bc827708ca) (w 0x138c204866f0ad6 0x19c62a28cb70962 0x1026338840910c5 0x17a429f817d150d)) (q (w 0x192c27b81550c3a 0x143c34386690bce 0x211a338c5cf0b16 0x209238ec837135e) (w 0xa8c41047398546 0x19c42c5871c8ecb 0x32e433747a18a8a 0x10262c584090f42)))))) (q (q (q (q (q (w 0x1e8619882f90711 0x102605e84090fa1 0x24e63178a730ac5 0x19c466185450c95) (w 0x922325c58b0a8a 0x2f43e8864b1776 0xbb433442498812 0x192e3548b508813)) (q (w 0xed455e823d10c9 0x250641b86a9996e 0x1d4c41c89ab10dd 0x19b24c1c7c30f16) (w 0x16824a0c9831282 0x138c4a0498395c2 0x1cb4287824503ee 0x32524a0c9d309fe))) (q (q (w 0x29ce41d87b30efa 0x31841e48cb70479 0x424266820917f6 0x14fc29c818b032e) (w 0xcbc1768321090e 0x1cd427b86690272 0x29cc27186871956 0x2af21e4c1f70b16)) (q (w 0x1aa211ec23d076a 0x7dc2718a730792 0x9244a089d30b16 0x19b405e87d10b16) (w 0x10a449287248793 0xbb427a8bdf0272 0x1a1c334834b0006 0x24b42d588631176)))) (q (q (q (w 0xf2441c88d30362 0x2f4124894113a6 0x19ba1e4c7d10b16 0x162c1e486a998aa) (w 0x92c2b547258fa2 0xa8c52d893906d2 0x1d5c3c787c70d0e 0x19b42d5882910ca)) (q (w 0x25044e983b5125a 0xf243e8858b017a 0x19b205ec7250492 0x2f42718cb7047a) (w 0x162c4e981f70e4a 0x19ba05ec2490fa2 0xf2405e823d98a2 0x926522862e817b))) (q (q (w 0xc9a0b1c50f02c5 0x2a9c09983698502 0x18940b187348793 0xcaa0b1c50f0cd2) (w 0x179c2f48bab0272 0x2b22312c42f0466 0x32c45d5872f0472 0x13f40b08b088e4b)) (q (w 0x61c11d872f016a 0x1f4609c83270656 0x1c9439784311205 0x189466d87d11962) (w 0x222c3ca864c8c4b 0x239c31288308e4b 0x189644584ff0e4a 0x27bc19581851961))))) (q (q (q (q (w 0x22ec0fe872f0476 0x684112859a8fa3 0x1e4424f8a2b0ac2 0x222c43f87950a8a) (w 0x162c4968842893f 0x127a3c8c88b0f2a 0x1e442a288070046 0x1f5c28386ad0d82)) (q (w 0x222c18885450ece 0x53c1a288770e4a 0x1c9444587950c9e 0x14fc4364023817a) (w 0x18943e88022893f 0xf341ce4023817a 0xabc21388ad0762 0x29a44b688db0562))) (q (q (w 0x1ddc40e8cc110a6 0x1d9c271858b100e 0x189637f85450f3e 0x210c1da862311a5) (w 0x264356886d0c4a 0x15143cf87670fae 0x1e5419b895910ee 0x20c459185cb0b92)) (q (w 0x8c2e4c0bd1116 0x188e4ce888a8047 0x18741968181093d 0x8ec65881390c36) (w 0x21fc0fe88bb0e5e 0x188c445832f12b2 0x8e05e80230b92 0x2f4436868702c5)))) (q (q (q (w 0x6c449241638046 0x210c09c842911a6 0x121c665800308b2 0x22ec39782ed0bb2) (w 0xd341a58b7f0e5a 0x1764065854510da 0x8c05e887705da 0x12844d5400382c6)) (q (w 0x1d9c3eb887f0c5e 0xd3641882a30f3e 0x210c1a6867110d9 0xaec4038b8f0b16) (w 0x222417c82a3139e 0x58c0018831065e 0x2f443b85450046 0x29044af88ac8007))) (q (q (w 0x214205ec6ad0047 0x14e20b1c84d07ea 0x24721a6c50d090a 0x17262a2849f8992) (w 0x2832311c9b10fb9 0x189626485390802 0x23dc33785d10cd9 0x32dc49b87d311f6)) (q (w 0x1746258854509c6 0x18bc3e982a519a1 0x25bc65b8545126e 0x25c400f83b70762) (w 0x9142e88163091e 0x17462a284ff085e 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,9372063014658829500635),(2,4899282969),(3,3758383124),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,1148524568480202803),(12,145140366901257),(16,117268608659935207436189700),(17,117571651816631147593515012),(18,47834259382294),(19,117658147291287),(20,106663500726279),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,145138219417609),(31,1513254010252525640),(32,145140367032329),(34,11275534473),(35,13423018121),(36,13423149193),(44,15089778950057228369924),(45,130306960498860),(46,62129655504975),(47,572013783632502857),(48,15786022664454862465661105825210482692),(49,2545817330752501710854),(53,13691617436),(60,14942214005766452543494),(61,68723235282964),(62,72544183009767262094032928),(63,69824827285529),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,8389492828),(71,68723637944349),(76,1024029),(77,2292105426830165765949484571869188),(78,16107577515),(79,126457461932231),(86,4382208056756622260210364262167456519399981060),(87,106663500767381),(88,1269909),(93,6912663593),(94,16284584574921015434999984814550990852),(96,1946361878),(97,117269973957713831009583108),(101,129758010237125),(102,10470228117),(104,103456806790571995650018920843906654453764),(108,59927142178848),(112,10256632915856673923090),(113,10256777031044749778962),(117,1148518521434792083),(121,819742003801809042),(122,963857191877664914),(123,963870386419851410),(126,8523595807),(127,2324564503652676583444),(128,8523538463),(130,311989605208896916046913601542),(133,14428987415),(144,8670983144969795371167),(145,15121510078609214046209153087049875460),(150,2776770847971051732626157993881245964991602840),(152,120960977215645),(164,1062978718233223341),(165,8032104103595374541881882808811524),(171,66196621633689181108936875),(172,7969822186296669520008),(177,9298239994716450775126),(185,698225990808482368784529850389),(189,572004986935042073),(198,13691838661),(200,1297054836638056472),(203,88521290514584),(204,128655343722588),(211,1342132618984276011),(212,56631426277455),(213,11476992165),(214,5152326321881675633140641303953575),(217,579413671530262612657850040474),(218,14351864154960192126980),(225,8043600154838470156311),(226,11275640994),(227,11544076450),(228,11544101029),(230,69822679687203),(231,6912548899),(233,6912598057),(237,10846928735012546469922),(238,10847144907794660253730),(239,71031550027285117208395922),(246,8523323606392395554974),(249,819750800968704162),(250,6912786499),(253,7248511044),(254,129207382008003),(255,14462675240287337824262),(260,1049443179064270998),(264,101716705083529),(275,737844302162181460226912567322),(276,1058450378587496602),(286,126456320483430),(292,53879828267044),(293,14462675234789779685392),(297,8389410861),(301,1058466322244468931),(312,91882494631631095138156576),(316,1400997),(322,860290344910356643),(327,66524480462884),(330,11216124826914795126824),(334,97318457409704),(335,131953275027628),(341,963870384338944063),(342,14647012062340782800900),(359,47832917008409),(361,1080992567791419460),(363,56630687899670),(374,139101912670395),(375,7248601156),(377,5030607096390080648780309433827390),(383,544997681480040489),(389,32439284416534),(390,614073272104356195530674733192),(398,5152326320067216830405896492531858),(401,8080601756871784095918),(412,51131250573341),(414,68727060521005),(422,9445746396066469224649),(435,227803939328038019636633059332),(436,846779546028302490),(449,2089303612203088261587729672962052),(451,1338772745269375909803418336673796),(454,851282594758877330),(457,1049465171712974946),(459,12175256455500821782597),(460,1468225710895726663),(461,38217495643999897842437320533487091716),(464,138551150026908),(468,7248076835),(469,4899495972),(470,40135932846100),(473,9371702663459472547943),(476,138553499295917),(477,13691822274),(478,13691846853),(480,3758506013),(484,986391685037940893),(488,12027664488512367419458),(489,12027736546106405347394),(490,12027736550504854519879),(494,69825095983126),(496,986399931912011934),(500,963883583378350274),(501,1035941177416278210),(502,1035945575462789314),(503,1035945575865450695),(504,1035945575865442498),(506,69827377897575),(507,391843957598208031),(508,128656552321218),(509,8486493186235435770056),(511,8486470661089399259294),(514,128107534688406),(516,9445872506202152861883),(517,1035946125419937942),(518,64685132263725575039074459),(519,9445782428162291474592),(524,8560262138234951712904),(535,123709890977964),(548,131956429430987),(549,1135039063198007388),(551,9372081032906099441784),(552,77380107905920325006196896),(555,123157785583677),(571,62127574949958),(572,140203236319390),(573,1513271052884099148),(576,8117553783015782711442),(581,1080978823360118984),(582,1080987069898670284),(585,126452226678857),(590,53882177216562),(591,1013428127148073058),(601,45084540559397),(605,32439351566358),(610,118761685827607),(631,51683221266458),(632,37783396483962196598063108),(637,990912328102273171),(652,139103322218668),(653,65289669010055924976246882),(654,1564799),(663,235235811468354868127023104006),(696,1053952270880399398),(715,1040431),(719,17115737467781734501344177469438164996),(720,99740328162840927497895978),(722,8744815157811736830106),(739,8389533741),(740,123709488177255),(742,441403895404011557),(744,76171182086308445482377319),(746,139104127639708),(750,138554573168874),(751,855787295844081821),(769,139654084772070),(770,876589),(785,102264782970904),(786,9445782428162291589321),(805,14462607681895216250904),(810,68726658138172),(811,563009331210420253),(813,3959873568),(825,995399983804268701),(841,5839028249),(842,1040435979809530006),(843,14499438098204019703812),(844,14499451609002901815300),(845,14647012050793696116740),(846,140204712927422),(847,14794586003383372529668),(848,14942159955973048942596),(849,14794631044877875544068),(850,15089787958356128956422),(852,109963646066760),(853,2287648496959042740265),(854,14315015698961427202052),(855,14499483139698522718212),(856,14610163604140780027908),(857,14794640053176776130566),(858,14942204997467551956996),(859,3186967),(860,14351918195407746891782),(861,1582216129875072045039775274549252),(862,14610172612439680614406),(863,3186983),(865,5503524889),(866,3187007),(868,3252503),(870,3186971),(874,1153045214161797245),(876,3219755),(878,8120655908),(880,3350823),(881,3219787),(882,3285297),(884,17614096474918247351157474233877225490),(887,3318091),(888,106663500726277),(889,68723235242004),(890,106663500726289),(891,3187015),(893,3252551),(895,3187019),(896,1148520721666203814),(898,1139541013624758459),(906,3187039),(908,927843789497942074),(909,4026982436),(910,123159665246311),(911,74961702828338958436671645),(912,2515296122368746694291070814126084),(913,9408879927315576193145),(915,927837191354384408),(916,900826588974825544),(917,1053948976305422442),(918,139103053766828),(919,1144020968852832382),(921,8389058596),(922,139104396091548),(923,139650796011678),(924,15033909299),(925,972895730032459922),(927,9482775010346799030496),(929,628949711139081997844359790750),(930,968378385771577503),(932,113261375971486),(934,1116999371088609400),(936,69823399079013472785457310),(938,113261375897751),(940,113262516822174),(942,4161200166),(944,6912925751),(946,117660227125299),(948,59930027982904),(950,9150409311109021220904),(951,123158322757778),(952,873798394140835894),(953,963883581633183830),(954,68726389317673),(957,508939747201572905),(959,4026941481),(961,4027015209),(962,131957099831405),(964,7248633924),(966,126452226678852),(970,1144042956669296749),(972,8523595835),(974,7181492262),(976,66524614713392),(978,100063880609846),(980,34088619008022),(982,1035941175671111782),(984,3652824652553616826388),(986,100065961246871),(988,7971175161069866637179166232985604),(990,981897980142665818),(992,7584178250),(994,569483248557709473859642834972),(996,13356228766),(998,68727597318169),(1002,62126568210473),(1004,118761685704863),(1022,126455112319035),(1094,65288746528717261354745992),(1095,14462598659850004201478),(1096,1582191371073917402547305542893572),(1097,140209296483178105209543627164724060356612),(1098,986402131136774339),(1099,15034024005),(1100,127008694264009),(1101,1024108),(1102,1024113),(1103,8523309111),(1104,129207382008015),(1105,2761035),(1106,76169189644240363620548646),(1107,1541626551262151142884897198227460),(1108,1541626551262151111359699806633988),(1109,1062978719374139562),(1110,14351864145614343290884),(1111,1541626551262151142886546465669124),(1112,927841590474686518),(1113,53881573171235),(1114,13825794206),(1115,129205234262191),(1116,3210012722792375926809),(1117,120960977428627),(1118,2089303614319446410256819423412228),(1119,7181254698),(1120,14832672962),(1121,1024107),(1122,8389484618),(1123,1121523314097201315),(1124,7584178218),(1125,9187383865151929393302),(1126,1769969080590188548),(1127,6577414194),(1128,7248601124),(1129,6577266724),(1130,68723436617764),(1131,745477),(1132,1040449724912836774),(1133,56631426211919),(1134,3758505989),(1135,3252519),(1136,6912770084),(1137,843781),(1138,1121496923871953046),(1139,8389361723),(1140,252215324504645640),(1141,712709),(1142,68727060881444),(1143,59928887050277),(1144,123709488177302),(1145,8560329686730864517286),(1146,140204444491991),(1147,843814),(1148,6912786470),(1149,843846),(1150,1884165),(1151,8389533788),(1152,4563820564),(1154,68723637968922),(1155,8523489359),(1156,12214804485),(1157,8389533756),(1158,8389533755),(1159,56631426211913),(1160,58830785011785),(1161,8523595831),(1162,8523227183),(1163,1040439),(1164,128651249950725),(1165,972895730905194646),(1166,118761685049442),(1167,140203235983365),(1168,9445818456958035034265),(1169,76472638732914563931914398),(1171,136903760986184),(1172,70126220762173494508462216),(1173,1663173),(1174,7248560201),(1175,68727060914268),(1176,68726658187337),(1177,3800421137436625002521),(1178,32989107339289),(1179,1024092),(1181,1135020367473262716),(1182,6577340471),(1183,8707921669113622519971),(1185,6174687257),(1186,6174728217),(1187,140204713058494),(1188,140204712640701),(1189,9298240005716466172002),(1190,140754602647735),(1191,34088618967085),(1192,34088618926117),(1193,76171477256712379035877500),(1194,7584178244),(1195,53881573171255),(1196,8389484604),(1197,876621),(1198,205521017735412419855581757444),(1200,265743168031834134),(1201,140204444491966),(1202,8634062628077853753498),(1203,8634067138824441004226),(1204,8389484585),(1205,1044962120432017571),(1206,6577381426),(1207,6174728212),(1208,6174728260),(1209,6174687305),(1210,7584186409),(1211,140204444532860),(1212,7584178249),(1213,6308945942),(1214,5369307206),(1215,14497276007),(1216,6912770089),(1217,54836699249138458365485565087070912551),(1218,56631157776457),(1219,4161232922),(1220,6912663587),(1221,32989107339305),(1222,118761685901513),(1223,30789681315865),(1224,71335294317890093301997764),(1225,6577225769),(1226,7248601129),(1227,1080992568866095295),(1228,7181492294),(1229,855785096552505513),(1231,9372081028507380990020),(1232,138553499279557),(1233,8634062628077853696147),(1234,69825095983166),(1235,855787295844196515),(1236,140210792108072183817460617516317384163332),(1238,7584178212),(1239,6912925769),(1240,1040443),(1241,77078208559971686684491991),(1242,68727060881481),(1243,127008090284227),(1244,8523571287),(1245,6912884786),(1246,69823768085960788761034910),(1247,8634062628077853401235),(1248,71335294173751263377039523),(1249,14832083052),(1250,123159933067357),(1251,6174728265),(1252,68727060881476),(1253,14832083003),(1254,1148520721598955670),(1256,6577340475),(1257,15705358435),(1258,140754602614943),(1259,12483739699),(1260,119860189937733),(1261,265743168031834150),(1262,32439351566374),(1263,7248601161),(1264,1053944575775555645),(1265,13758865594),(1266,423386199232225359),(1267,109414226288823),(1268,1040435979809480854),(1269,1040435979876753577),(1270,11476541547),(1271,1058450378654703779),(1272,70125667467947571225632921),(1273,1153058407294771353),(1274,1053942376752324662),(1275,58829375496247),(1276,1117005968963780728),(1277,1024091),(1278,68727060914236),(1279,120409275457690),(1280,51683154124870),(1281,69825095983174),(1282,5838921759),(1283,1139539911093215405),(1284,140754602746007),(1285,75263602169766953224446100),(1286,123709488177350),(1287,391847256133091353),(1288,9445818463007429746864),(1289,138552223965340),(1290,138553499295933),(1291,483369),(1292,126458199302230),(1293,1035945567811420210),(1294,6174687309),(1295,140200215601210),(1296,1144016572148334655),(1297,1040450275608215705),(1298,104465954168855),(1299,7181320242),(1300,8560329699376322068646),(1301,58830784970802),(1302,68723637968938),(1303,7583957033),(1304,58830784749609),(1305,102265051635863),(1306,968378385838825625),(1307,119861129478212),(1308,986399381552087186),(1309,58829979541554),(1310,118761685704857),(1311,131953878605882),(1312,1751945887061426180),(1313,131953878605916),(1315,6107578445),(1316,7248314409),(1317,58830449385514),(1318,1582161660513195954890786157494278),(1319,369322658980085779),(1320,3959881757),(1321,128657222557782),(1322,7248355364),(1323,753683),(1324,698092031129903154),(1326,574473699433001613256558190728),(1327,8080236888327092396082),(1328,136355146301539),(1329,8120508433),(1330,5503524884),(1331,30789077327892),(1332,139652339056723),(1333,1769960285570908164),(1334,15033761851),(1335,4899520520),(1336,30788271939592),(1338,8523538511),(1339,9445854489053589078169),(1340,136903627563161),(1341,1144050657008746559),(1342,927837192025522216),(1343,123709488029849),(1344,1024045),(1345,562984042241605677),(1346,8389492827),(1347,7600896323567142273179),(1348,855785096552505507),(1349,76775645045663053291045066),(1350,62129588248649),(1351,1148521271623278762),(1352,120960977461407),(1353,1053954476615459010),(1354,136904701567177),(1355,1297054836638056469),(1356,6308945990),(1357,1582191376212774491127563522457604),(1358,68727060914217),(1359,50033282621513),(1360,7583932457),(1361,200569863221943472370722406404),(1362,5839142919),(1363,986391685037899933),(1364,9445872500154771832992),(1365,102265856147493),(1366,925713),(1367,69825364353097),(1368,1747441190875791432),(1369,7584178217),(1370,4026941465),(1371,508940846780317743),(1372,1342130966160039973),(1373,8523571279),(1375,8389484580),(1376,32989107134483),(1377,9187518980837935972488),(1378,47833655304214),(1379,252231819058339862),(1380,986391685037899923),(1381,8855473085560736686138),(1382,1053963822665654466),(1384,671779),(1385,418865555026714644),(1386,1008919579249197214),(1387,1148521271623344298),(1388,54429852565540),(1389,59377654890532),(1390,37782916724511538575179780),(1391,963140926683791400864667795462),(1393,104466155413658),(1394,77380144799410672119652512),(1395,75264524615078472987492548),(1396,72846340934460285912662152),(1397,5503483929),(1398,75264524574546076341141640),(1399,855786745148817573),(1400,1153061703145193624),(1401,860289795624386715),(1402,8855310942778535420013),(1403,170849024859902946555495235588),(1404,170849024859871421358103642116),(1405,50033617788953),(1406,69825095983159),(1407,5839069209),(1408,1368167),(1409,20771073861653834743662077317350473732),(1410,7248355348),(1411,104465886920727),(1413,572004986935435337),(1414,1751954682080706564),(1415,88514847277112),(1416,1013428126947401881),(1417,7248560169),(1418,3758465044),(1419,8389353532),(1420,418872702255120420),(1421,54431328804884),(1423,571990141984718890),(1424,3758506029),(1425,8389492795),(1426,7584186415),(1427,5838970909),(1428,47832917016605),(1429,5839134797),(1430,136904298913990),(1431,6174760980),(1432,66524480421913),(1433,1153060608667254845),(1434,1135027515372822675),(1435,120960977428639),(1436,8389492813),(1437,117268608659947303674707972),(1438,51132458631204),(1439,66525017374745),(1440,9187514495933093601479),(1441,7896107292886314451095),(1442,8389451853),(1443,1121524415421186256),(1444,1153045214430625825),(1445,623987976089356386662974914707),(1446,968380583385489559),(1449,15786022664454862723915522857144205316),(1450,6577078291),(1451,14765744203),(1452,32989107314727),(1453,32989107249187),(1454,53881908715575),(1455,9335110967619680190651),(1456,8707709976289488437291),(1457,140203907686590),(1458,131954214576300),(1459,77380144848943669944123561),(1460,968378385771577491),(1461,5839044630),(1462,21104029927427613984739874387536166916),(1463,123709756252314),(1464,164713781164942721221524460351161785958404),(1465,164713781164942721221413779886719528648708),(1466,140200350539951),(1467,121508518387863),(1468,986406529451737274),(1469,986406529787281594),(1470,9335110967618807767227),(1472,7933005284084074922130),(1473,1153061706836664507),(1474,1144046254264148023),(1475,68726658228297),(1476,140203907621054),(1477,4026736659),(1478,968378385771602073),(1479,56628607336493),(1480,8670956115124821655739),(1481,2832521350336431987038130358911697800259887268),(1482,68727060914235),(1483,1053959968133062742),(1484,100065759666233),(1485,1058466873409495212),(1486,1148544913002389655),(1487,72544109294885952004866184),(1488,9408974521053518495934),(1489,103914654646424),(1490,132506923024535),(1491,8523364145386782736542),(1492,1040449723704860831),(1493,1144027566728003710),(1494,1135033564565127261),(1495,1044962120969011358),(1496,68723637944352),(1497,1040449724778561682),(1498,7010591510957521100953),(1499,1148531167764930743),(1500,9445881507353757933721),(1502,117659959255191),(1503,56631426162767),(1504,1135039063197188164),(1505,138554573144288),(1506,14765744335),(1507,14697603147),(1508,1053944575909773375),(1509,7181205540),(1510,1080992564704575596),(1511,1134999473396523115),(1512,1135039063197548668),(1513,1135033561209864260),(1514,62266837902639098355761298),(1515,9408924968811891458256),(1516,1053968767917203524),(1517,117660227100730),(1518,131955757547603),(1519,990912327632511148),(1520,8855274894738653503546),(1521,1148531167496429731),(1522,9150422813657539231794),(1523,1144046262451945540),(1524,138554573144173),(1525,1148531167496462499),(1526,7600900822769125843102),(1527,9298212981920618840188),(1528,9371999958212369432701),(1529,131957099831356),(1530,58830785011771),(1531,76170960747893708599771260),(1532,66499000725604619693564090),(1533,16644489273),(1534,72543150109230114912059504),(1535,68727060545577),(1536,64684541936385620895318171),(1537,968387732694122642),(1538,1144040763552235646),(1539,932350138709885086),(1540,139654889685116),(1541,139654621249656),(1542,1121514518004285595),(1543,9371783728248402673684),(1544,123159128162462),(1545,8670956121172873871555),(1546,1135024762163789892),(1547,1135039063197196380),(1548,9298194943330705801340),(1549,66196658585725773689602204),(1550,873803341943267476),(1551,15033909416),(1552,9150666016837872844907),(1553,76775645041156704213622943),(1554,5152326321881675633140641572356259),(1555,628946084214071732561113546947),(1556,927846539149631651),(1557,8855491097757337100342),(1558,113262516879511),(1559,7600878309168632356905),(1560,111607678853218),(1561,5152326321881675633140641840980141),(1562,990912321793384546),(1563,9297843628468534231095),(1564,118761685770398),(1565,562982392370118682),(1566,837769594772381754),(1567,4161208337),(1568,123157785600063),(1569,986394981894971547),(1570,15033909375),(1571,779216205366214819),(1572,1116992771199557683),(1573,5503483933),(1574,1080963973643755579),(1575,990912328102043799),(1576,1035930177400258623),(1577,131953878622320),(1578,900822188578897983),(1579,1080992565912641628),(1580,628946084214071732561180844234),(1581,1040435979876753583),(1582,76776087785532469634416786),(1583,5050864751123136243077158024700050),(1585,990912328102273183),(1586,1080992568865325094),(1587,8634112172070324731990),(1588,2576059161281104684444008994357252),(1589,7600900832114974679198),(1590,1058450378587398298),(1591,8389533803),(1592,1080990362795597926),(1593,1035927978377003071),(1594,1144046258962169919),(1595,9372026982010902036626),(1596,138549740404773),(1597,131957100355709),(1598,1053942376886517823),(1599,128657893859437),(1600,855787295844196525),(1601,68723235242025),(1602,128654404575394),(1603,138554169589859),(1604,128654135623748),(1605,138554573144189),(1606,1134999473396523116),(1607,7933005284633897877655),(1608,1135035763991724124),(1609,8486403096098664415304),(1610,2576130969965625060016827349991430),(1611,70729318513819818398720092),(1612,1157548814125162694),(1613,9408852909018494582974),(1614,1144016572147818555),(1616,9445818456959310553289),(1617,88521290506392),(1618,10805797016),(1619,1013429226660176027),(1620,12175278980096028401733),(1622,8389320781),(1623,8389410893),(1625,1139539913039372460),(1627,6913015815),(1629,53882311516228),(1630,1135024762163839053),(1634,136351925133432),(1635,9150512907099087233144),(1636,104465954168871),(1638,2576175528250441160245465306939396),(1639,314474551788383920246786932740),(1642,1058469622188564652),(1643,1116994970558857324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2178986,get4 s2178986 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2178986 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1892338c401097d 0xc2c785d10d16 0x2db417c8bb08c4b 0x2d142cb82530f96) (w 0x151465b88e307ea 0x1a5c1b1824a84a7 0xa9c337866d079a 0x94c3e988fb15a2)) (q (w 0x32dc471848f0c5e 0x18940b1854511b6 0x163c2e8840f0316 0x92e001868b089e) (w 0x92c438889d10e9 0xfd4433424b8006 0xc125886310d6 0x94e17587a88497))) (q (q (w 0x18bc13b81a51499 0x1c4c28542778cde 0x158a2e8c059089f 0x17343264625856a) (w 0x15144cf88ed0c9e 0x221444585bf10ee 0x19ba125c0030496 0x325433645cd98fa)) (q (w 0x1e4c43888790d17 0x12144c846c18f96 0x10a421583f08e4b 0x13cc1958c448eef) (w 0x175c13c82630b52 0x1e46125850f0e5a 0x175c2898c3316bd 0xa8c58f47d18e5a)))) (q (q (q (w 0x11b430548ed8662 0x175c04e82970b52 0x143c3e88c44813b 0x1aa14bc0030496) (w 0x5455389c1127e 0x20ac2d58ac91156 0x9e410686dd11a2 0x274134420d8362)) (q (w 0x10b4415806b0466 0x240e2ea8c591362 0x314c492c0651735 0x836438820d1206) (w 0x158c1d889890d35 0x20242a288d10296 0x2ab44d88779104e 0x2fec4eb80a111ba))) (q (q (w 0x9140e082d90106 0x182c03588b70512 0x22ac62c88a1085a 0x2dba050c1b10baa) (w 0x2840ca811d02a6 0x10c13c8203041e 0xa5c106858f09ae 0x28600185910496)) (q (w 0x8cc11688ed0e31 0x308c04e8269043e 0x228462c842d00d6 0x22341bf414b8baa) (w 0x19c1e48b910eaa 0x2bc11b831c82a7 0x46c08e87550192 0x26c448b8808815f))))) (q (q (q (q (w 0x54c05783030193 0x32c61388a11846 0x52c0ca84d70086 0x15141c9851a815f) (w 0x10c30884710237 0xc2c784d70b22 0x2dc52c816482a7 0xbe419882a30576)) (q (w 0x54c0b2cc51104e 0x65405785ab124a 0x164410680a10296 0xa5c12580030b1e) (w 0x4cc2d28aa68143 0x52e1b08252815f 0x1ae40ed83d101b6 0x1ab435f86f7115a))) (q (q (w 0x10f41d4845d072a 0x23dc47d824d04de 0x2ab43098611196e 0x15142b0801d05de) (w 0x163c1f9859103ee 0xcc458740db8006 0x3144413816505f2 0x5040578c5301b6)) (q (w 0x1a3c33485ab0baa 0xa5c12580030142 0x1c941768c528143 0x314c21682ec81b7) (w 0x92c001866518b2 0x94a0b2c0a1052e 0x236c1e68361117a 0xc0c4d888211012)))) (q (q (q (w 0x72c1df821317f2 0x238c55688f711f6 0x80e2a2826104c6 0x33c4d8814b1011) (w 0x57c08e81150606 0x8f4101834f032a 0x92c065872505da 0x28414b85910086)) (q (w 0xc2c784d702ca 0x52e050824b0cca 0x10b40b2c2ed1889 0x28414b824b18b2) (w 0x28433280030296 0x22dc66240a18496 0xc4508c2313f2 0x33120a5c24b0a1e))) (q (q (w 0xc12586690fa2 0x14540578cc48407 0x52c34782030baa 0x52e00180a10496) (w 0x13ec20083a50e99 0x144c216893f1322 0x1c14106c0cb05da 0x163c050814b198a)) (q (w 0x2ef2050c24b0006 0x2c408e81150606 0xefc29b84f7097e 0x143c02188fb0236) (w 0x16442c784d70496 0x16b461a41158006 0x19a4360811510de 0x163c1f9859103ee)))))) (q (q (q (q (q (w 0x143c00180a113a6 0x54c36041158496 0x7dc1f980a113a6 0x16ac001858f0b22) (w 0x1c2437f8396823b 0x10f422f803f0b32 0x52e4aa86110cda 0x4542d5811d10de)) (q (w 0x2844e986c109c6 0x16440fb858f07e6 0x27b419241158006 0x84e2d68864823b) (w 0x2ab4116c68b10c9 0x1b041f988f7005e 0x12a211bc1f707e6 0x18c06383c10c5a))) (q (q (w 0x16b452b89550ac2 0x1f0c3c5886f05f2 0x1b0433484ff046e 0x8b2126c1f707e6) (w 0x23dc308802f012e 0x1a3c12685ab07e6 0x274c360824b022a 0x7dc2c783f30142)) (q (w 0x45443180030b22 0x12141768828805f 0x54c2d6811b1362 0x274c36080430496) (w 0x16440fb83f30142 0xc2c784d7005e 0x21bc2d6814a805f 0x274c36084e3005e)))) (q (q (q (w 0x7dc2c783f30142 0x8da017c0030b22 0x16442c780a113a6 0xbc4318003005e) (w 0x11643bb8414805f 0x12141a6865f0196 0x29fc4f6832505da 0x19bc416835314f6)) (q (w 0x92c28784d71362 0x21ec2c785910086 0xc01788810142 0x212017c02f10d2) (w 0x123427e8c1b0276 0x23ec08d83bf0892 0x27445af88248143 0x211c337848f06a6))) (q (q (w 0x46e5ab87c0822b 0x144c04e89c10141 0x304c28785150e5a 0x311c050414b8196) (w 0x1cb4289814b04ba 0x92c2878b010a2a 0x16442c780cb1826 0x101c25f40a18006)) (q (w 0x286001858f0142 0x16445c9809d0619 0x163c0658c130e5a 0x72c001824b0fa2) (w 0x1e44050841111ee 0x27601780030b1e 0x452050c2331591 0x2742a2850f0a26))))) (q (q (q (q (w 0x19c429d409d8496 0x132461184f71946 0x1014059838c822b 0x10b461182ed09ee) (w 0x454347866918b2 0x163c125809d005e 0x30cc659414b8006 0x30401041539722)) (q (w 0x31413586b90886 0x4044a28693096e 0x26c423288210e32 0x23ec55682fd0cda) (w 0x308c0a9862318a6 0x151465b88e31142 0x236c15082768043 0x20845ed8be50202))) (q (q (w 0x36c47b8aad1362 0x32dc010832f05da 0x59433440218a8a 0x2a2a010c0210d1e) (w 0x84216899108fa 0xbc065809d0296 0x163c2c881f70496 0x143c43140218006)) (q (w 0x27408a8862813b 0x163c125802f0042 0x22843d640db8006 0xbb45c882891522) (w 0x27442ad898e8297 0x123c0a588270546 0x212443187250d26 0x1f9c17e809d01b6)))) (q (q (q (w 0x92c001858f0042 0x1fa2010c0cb005e 0x1be41cc409d8d16 0x250c0038a6b0cda) (w 0x2d4a06dc2fd018a 0x295c1d483b104e6 0x2554464866d0cde 0x23dc06d87e90b5a)) (q (w 0x238c5568cb711f6 0xf0403140db90ce 0x26b452b89550c5a 0x1f9c43782fd1286) (w 0x36c3e1878b10e2 0x163c1f984ff0a1e 0x844e9802f0496 0xb0c13b40db8006))) (q (q (w 0x5ec3c787c70b9a 0x283442588db091e 0x1fa447d88f7077e 0x52e1f986c10236) (w 0xec433680610cdd 0xbf45ad8ac1167e 0x32dc47d88f7013a 0x18636088e3155a)) (q (w 0x18204ec3f30d81 0xfcc0a5868f1666 0x21c408d886e80c3 0x844e980db00c2) (w 0xc2c881f70b1e 0x2a8a010c02f0496 0x113c52b406188ba 0x6fc1db806300b2))))))) (q (q (q (q (q (q (w 0x1e4c46882ef01b7 0x192427187cb0eb6 0x6fc21e80608297 0xbbc556861111f6) (w 0x52c030c8e311a2 0x16ac2ea814107e6 0xc2c7824b0042 0x2762a2809c8297)) (q (w 0x596178835f1351 0x1ae40ed83d1054e 0x1c2435f86f7115a 0x9bc22e803f072a) (w 0x32dc47d88f7036e 0x234417786130c22 0x184025805100aa 0x16ac0fb809d0a8a))) (q (q (w 0x16441f980210296 0x157a028c0030b1e 0x1ec2030c56101b6 0x31403086290c56) (w 0x16ac32484e305fa 0x1f9c3a9878b0f86 0x8401785d50282 0x7fa030c24b00a2)) (q (w 0x241c48a83970dc6 0x1f04336866f087a 0x21bc2af86110c26 0x1e2c438806113a6) (w 0x138c01085ab00a2 0x274441640218006 0x308c4fc828916be 0x454427848f1142)))) (q (q (q (w 0xbc2c780cb0e4a 0x8443980030a8a 0x3312017c24b0a1e 0xbc028c5d71966) (w 0x3312017c0210496 0x163c3478203041a 0xbc00180210496 0x2344031855e805f)) (q (w 0x145438280ae80c3 0x1514030409d8baa 0x92c028802e80c3 0x107c3e0402f8042) (w 0x143c08d887a80a3 0x36e31683c0815f 0x220401780af10d1 0x8601080030496))) (q (q (w 0x32c39282ed02a5 0x5ac0c8402f8a1e 0x207432d830b015f 0x142c4b8885314fe) (w 0x1abc02c86d30e26 0x2fc03080630b82 0x1b745288b8f181e 0xbc41882a30662)) (q (w 0x1f5c32484e301f2 0x21dc17c879f0ece 0xcc46074115910a 0x1fc401780c51062) (w 0x2d52017c2f9022a 0x17540a08061054e 0x92c2c7802f0b56 0xc444879f0fae))))) (q (q (q (q (w 0xbe01088770a8a 0x1ae40ed8a0507a1 0xfc38486bf0dee 0x184c4cc828d08ba) (w 0x18440db83b70762 0xfcc2b0895511ee 0x16b42a2879f0fae 0x16440fb802f10fe)) (q (w 0x21dc00188850b1e 0x2fc03140038042 0x84001886c805f 0x29042ae84aa8007) (w 0x17043568007057a 0x23dc13786128043 0x2edc1bc8ad4822b 0x52e2f280028237))) (q (q (w 0x54e00680090edd 0x2c8a0ffc4050815 0x21ac101c82518fe 0x1a0c116c14b041b) (w 0x324211bc0030cf6 0x12942b1424b89fe 0x6140ff84fc849b 0xde449d41ff830e)) (q (w 0x9765b185f304a7 0x17c42f984c907fd 0x9be33c81ff1872 0x14fc004871f0279) (w 0x18742f9818517ae 0x66427f85f116c6 0x52c11b822d04de 0x66427f84f70006)))) (q (q (q (w 0x26bc42842778296 0xc2e43a82979082 0x8dc116826f04ee 0x4c4578426f8006) (w 0x12242078bd709ae 0x254c2f8825c8263 0x162c09884ff0332 0x52c001822d04de)) (q (w 0x7fc1ff4131846e 0x8b62f88b630be6 0x13d454883e10869 0x18642f9866913c6) (w 0x259212ec5f116c6 0x1b72137ca87001a 0x90c33382690362 0x61427e84350026))) (q (q (w 0x1454289872d04de 0x176c2f88b630be6 0x1ca2121c25d0e5a 0x343b9826f935e) (w 0x9de3d6800b0012 0x123c4e8430d8be6 0x2d8c2f98c2c869b 0x20921a7c4050be2)) (q (w 0x4c40a5861f0486 0x972121c003046e 0x8dc09882430a1e 0x3052098c14b0006) (w 0x166a0a5c841076a 0x16d41978325043e 0xd3c116423792b2 0xdd42f8830c845b)))))) (q (q (q (q (q (w 0xc116813116c6 0x17c400482f28487 0xd4c1b9837106ea 0x90c2c5800316c6) (w 0xabc05e41318262 0x20a45ae8814817b 0x17c44fc42439096 0xbce1bc837704bb)) (q (w 0x213c24789571059 0x206411688730a8a 0x2d8c098800305e6 0xdd412e42f38006) (w 0x4c400182f306e6 0x13f2098c00316c6 0x6041bd425d889a 0xc360bb810485e7))) (q (q (w 0x5460be8151150d 0x5f61ba8b350101 0xa1a7c94510a1 0x2d7440d43998bf6) (w 0x1a421e4c82f10a2 0xf6c50644018262 0x104627f8198880f 0x1056327859913c1)) (q (w 0x274c20884f5083e 0x4c41cc841197d2 0x11263708706887b 0xb0c1cb81a303b6) (w 0x232408a8cbd0f82 0x21f41e48bc10f3a 0x101c21e888310ea 0xe644e98be90802)))) (q (q (q (w 0x7dc2c784e308b6 0x27021ccc1310b22 0x81e0e081af040e 0x10f65ee8957102d) (w 0x113e004800b15e9 0x11f627b81830809 0x121638c844f1645 0x2a42246c90d0879)) (q (w 0x123451f44b789fe 0x10bc627448d8a8a 0xd40d785a70462 0xb6410480eb041e) (w 0x72c1df825b090a 0x151447b83930ad6 0x19dc2e4848d0bfa 0xe64098858f0b22))) (q (q (w 0x209a107c0030802 0x1042118c871121a 0x83e0988231041e 0x2dca1c9c49f10e9) (w 0x274441743998552 0x214424788750a8a 0x1004098858f0726 0x83e10788750a8a)) (q (w 0x10143e48b7b0ea9 0x13d21c9c28903fe 0x10062368be91386 0xf3445e44118bf6) (w 0x19e41448252893f 0xf3c1e6839884a7 0x76c22483968a37 0x4541d485990586))))) (q (q (q (q (w 0x21f45e08b790792 0x116c2fd846d17d2 0xefc47b888309c6 0x19e21cbc5450ad6) (w 0xde424243a98726 0x112633c8289176e 0xea4224848d0461 0x4c42c7820f0822)) (q (w 0x94c1e442318006 0x15141d48cbd072e 0x7dc107823110ea 0x4c400185910b1e) (w 0x8c62a68598841f 0x26fc27e844d09ed 0x11bc5bd43978166 0x12162a689d08893))) (q (q (w 0x1236217812109e9 0x20a229bc6d30321 0x209c40f88211222 0x172626680f28b4b) (w 0x173604480870c0d 0x11bc23683a50109 0xc641458b608bab 0x1b7419887a10362)) (q (w 0xec405e460b8546 0x182e3058824817b 0x208430cc54512d9 0xd54458461f904e) (w 0x19c62218cba8cbf 0xe2c13681690dd1 0xd4c305468b8712 0x196433186670cf2)))) (q (q (q (w 0x182e10780030e5a 0x1a3e54881830411 0xe3417086770cd1 0x1a3c45a80090eaa) (w 0x1c6423e861e871b 0x1ac103808088fb 0x261a097c12f026e 0x252409742078cbe)) (q (w 0x275c23e82071522 0x10b42d185a7071a 0x13dc0fe84f5023e 0x4c42c7820f0c16) (w 0x4be00185fd0bf6 0x17ec2fe815109ed 0x4bc33e850f081e 0x83c09880030b1e))) (q (q (w 0x54636e8718825f 0x4be098812f0b21 0x23dc52b83b1070d 0x26b408a81fb036e) (w 0x209c41588290b5a 0x90a103c7410ef2 0x224603424393a6 0x90c3e0843c870f)) (q (w 0x2052121c82513a6 0xf5c21a438d85e2 0x28cc05980671702 0x26b443340b3880a) (w 0x9fc13481b110ca 0x197433086070506 0xea639683a90892 0xaea207cbdd13a1)))))))) (q (q (q (q (q (q (q (w 0x274417c83310946 0xb4c10389d30546 0x83c00184ff0752 0x16440fb858f025e) (w 0x219a103c2c30262 0xea620f88650f82 0x4bc103847d89ea 0x2cc12142078262)) (q (w 0x13dc27a841f08da 0x17342c782070c16 0x19e2059c131025e 0x81e27a846d132e) (w 0x81a121c9d70c5d 0x21e2103c50f0cfa 0x12164388bdd090a 0x83c09782070165))) (q (q (w 0xba059c1310006 0x1a74434402f818e 0x163c05980030726 0x25b442740038262) (w 0x20b41518003025f 0x83c05988730a8a 0x13d45bb84fc8007 0x4c622489968167)) (q (w 0x19e2107c9311071 0x2b444741318262 0x26241e781d9117a 0xedc1d8856b0ada) (w 0xaa42a2848f0abe 0xe4e4878c92815b 0x274c437820f10e9 0x161c6338393041f)))) (q (q (q (w 0x9ba1c9c9d30b12 0x2edc3d687730012 0x161c1c9837917c6 0x17cc2f8822d0cf2) (w 0x243a116c0030cfe 0x27c059426f93a6 0x132c1c9c4c1097e 0x163e1da8bd88947)) (q (w 0x212a2c8c6a91085 0x9be2c8849304de 0xa5a249c9af1081 0x8b42c384a304de) (w 0xc2c3820f0006 0x8b44368c45041f 0x162460f420f841e 0x15144e8422d8006))) (q (q (w 0x1e0c3fb426f891e 0x162419b826f0b23 0x29d42838cce8c17 0x207c1da8775094e) (w 0x20843f98bdb0ef2 0x162430587410f5e 0xc2c3822d0946 0x2142305c86b045b)) (q (w 0x20bc30584a3069a 0x8b400185450b0e 0x83c2f2886d045b 0x128c53489d08c17) (w 0x151441885870c16 0xc10785e5045a 0x8b63fe8826841f 0x83e10780030b12))))) (q (q (q (q (w 0x210a305cbe11061 0x207a30fc3f5136a 0x210a32ec821135e 0xfd4436465f876a) (w 0xa241ff468f90ce 0x19e409881ff0bf6 0x2ff20ffc3930c86 0x190c09846c18016)) (q (w 0x1fba374c0030726 0x277c41e434f869e 0x1be662988848def 0x1be460483f50765) (w 0x20f237fc20f0767 0x2132382c55f076a 0xa5c305861f04de 0x1bfc2c6863d0726))) (q (q (w 0x2092137c20f0006 0x187e4358867121a 0x17f42fd837907fd 0x1ba41c986430cf2) (w 0xddc54443938006 0x28243aa873b0c8a 0x3c425f83db07ae 0xe4c20284cf01de)) (q (w 0x103c41543938006 0x243432e440f8a8a 0x190e14b840f881e 0x19164158a171001) (w 0x19144868bff0fe5 0x26542fd8be88cbb 0x163432e880504a6 0x258c34083530c86)))) (q (q (q (w 0xc10783930c3e 0x83c207439384de 0xd4c32e4297852e 0x2b2c4868644881f) (w 0x229230fc0030b1a 0x201440d82e703aa 0xc14b858d0c3e 0xa5e1c989d7041e)) (q (w 0x219a0ffc1ff0005 0x3064565861f921a 0x133c25f8a090d02 0xa5c0ff858d080a) (w 0x83c001826f0726 0x9be2fd825283ff 0x21c214bca9d1095 0x209c1078393921a))) (q (q (w 0x219a0ffc1ff10ea 0x25e441b420f8d0a 0xc31881fe880b 0x1fdc559884a8007) (w 0x191637b887083ff 0x1fec4328a311021 0x20944d8886c8cbb 0x21ac34788628dd3)) (q (w 0x19c22684808d1f 0x240068a3907f2 0x179410189768903 0xde43b942038dd2) (w 0x61c20584fc8def 0x102e26783ff030a 0x80c37fc89d10cd 0xaa4507420390d6)))))) (q (q (q (q (q (w 0xdec25b88e68e27 0x1fc225bc9630be6 0x1c7e19b89351362 0x1c7c17289b11039) (w 0x191c26c89d7096e 0xd5438944b78d12 0x80c00184b68e27 0xddc1bc8480896f)) (q (w 0x1c964b185e50be2 0x1f8238fc2a30e3d 0x1c7c17b87df135e 0x1d3411e88768e9b) (w 0x136426584d50e4a 0x8f600186890c8e 0x214c3f889331039 0x12da3a6ca691086))) (q (q (w 0x1f7211ec203047a 0x132c41084d90d26 0x191c26a881f076a 0x80c001823d0d12) (w 0x12de4eb8618847b 0xed42f2878d1095 0x1dd4337874c8eeb 0x12dc493880d06aa)) (q (w 0x1d3610184d509b2 0x4b431385d30c19 0x10bc0cb8089010e 0x12242a0853902ba) (w 0xe7c460412d8d12 0x14e40878aed0836 0x1dde34484891242 0x17c40c085f30ee5)))) (q (q (q (w 0x1224096854112c6 0x19bc42947838d12 0xc3c188330eea 0x16423bac80d06aa) (w 0x12dc19b87750612 0x1646101823d0e9a 0x22e43f383090459 0x204c42483550552)) (q (w 0x8b611e82e30b22 0x17c40c085f30e31 0x1224096854112c6 0x1f74499881f09aa) (w 0x208441386890006 0x275c64187f28b23 0x2f6c40485910612 0x80c11e82e3045a))) (q (q (w 0xb8c392871e845b 0x8f411683070406 0x1354392812c8b23 0x1fcc3ee8005103e) (w 0x8b418283070b22 0x8b6101823d0006 0x14e40ae817f032d 0x12242c8c7770a82)) (q (w 0x8b426584c10946 0x8f410186890006 0x1f74002881e845b 0x2434426423d8fe6) (w 0x258a25bc22d096e 0x191c18283b3081e 0x103e11682030006 0x1c7e59185bf0df1))))) (q (q (q (q (w 0x1c7a392c3050765 0x8b425b840f0d02 0x8b41c9820309aa 0x12dc1168642896f) (w 0x1f7225bc22d0726 0x13fc56589450612 0x182c34086470a7a 0x135420782f3104e)) (q (w 0x1a0414489af103e 0x209c305882112c6 0x8b41018003096e 0x103e4e584f685e7) (w 0x1c941d989f30f6a 0x8b4001864711ea 0xbcc10184cb0982 0x2214626866e896f))) (q (q (w 0x328c27b4643921a 0x311c201842f0a76 0x9f414083b30436 0x1cec3a18bd503d6) (w 0x29e439280ef01e2 0xc25b86810c86 0xf6c26584c1045a 0xbcc1018b2d07ae)) (q (w 0x80c251822d0726 0x1a04504427d85e6 0x130413e88270c16 0xbcc1168b2d0996) (w 0x8b64bb82038406 0x135432387770259 0x8b4604412d8d12 0x164432342038406)))) (q (q (q (w 0x21d2116c6890912 0xc24323427d91f6 0xbce01f86148503 0x282a140c4d90501) (w 0x17cc205439389b6 0x218a1d9c6790be2 0x123c42343d78cba 0x130464784be8807)) (q (w 0x2d0426344a3899e 0x274c31744b78982 0x80e318820289b7 0x1c622c8c9d312d9) (w 0x2541c8460b86f2 0x99c02d46438126 0x10e621c8ca880b7 0x1d4232ec3111939))) (q (q (w 0xbec533471f83e2 0x1cee2448ae68e4b 0x293a3a6c2a31875 0x342274495892a) (w 0x1d4647a89b2889f 0x30023a1c00d0e85 0xf944de4775810e 0x1e0e09d8b4a8eef)) (q (w 0x8204bc09715b9 0x37444940218b86 0x12523c6c2cb01be 0x6fc4684495854e) (w 0x31c25447918b86 0x1ec61ac89868f3f 0x80c41682a3025d 0x4be10188730a8a))))))) (q (q (q (q (q (q (w 0x1f4626b81930a79 0x12a452b82451151 0x1823fec4ff085e 0xbdc3ed488d94ae) (w 0x1c9c2fe87e88fb7 0x3400587289127 0x128415d48a98012 0x238e55a87f0917b)) (q (w 0x226a476c4d515c9 0x256c21249038b56 0xdd40a944258f82 0x8ec040415397d6) (w 0x4c11f49158866 0x5843c18915086a 0x28541dc851f0656 0x4e427b84fd089a))) (q (q (w 0x230c4324915810e 0x30442f488c390d6 0x18c431a812f122a 0x24842f388c29243) (w 0xbc15c49218c62 0x21ac49086fe924b 0x248621983228dff 0x4e4636808702fa)) (q (w 0x1bfa493c37502fb 0xdd433c46ff8c62 0x24d6099832c9263 0x80208ccbbd0231) (w 0x1a9c35680190372 0x6e61e681f48033 0x22c20facae3047d 0x8063a48755139a)))) (q (q (q (w 0x5f249cc5f11275 0x24fe2fe800b17d6 0x219c4328ab30ff5 0x252664688829283) (w 0xab24a9c371046d 0x18c434749578762 0xbb421684fa8d1f 0x99c1a844fb8cc2)) (q (w 0xdb41b7874292bf 0x26263da84fc92cb 0x264640a85ad102d 0x266a3d4c2e50f51) (w 0x1014433499786da 0x2f3c441440590ca 0x13f456684f69337 0x267e1988ab4933b))) (q (q (w 0x26224d4c9171021 0x26ae25f84c1013e 0x21924d9c1b1042d 0x26f64358837170e) (w 0xffa4dfc8d31081 0x300a1ffc5e7122a 0x13f41b787590276 0x131c25b82db03c2)) (q (w 0x26f225bc30511ca 0xc144cb863107fe 0x26f643186ff0d1e 0x18c437f85e907fd) (w 0x29044ad8b3a87ff 0x92431781d7037e 0xd8415082e50592 0x206c3e9879b10fa))))) (q (q (q (q (w 0x22f432849c18ec6 0xa841a182e50c5e 0x274c4e088111397 0x204c4e588749383) (w 0x18c41ff89d31382 0x13f24dec9bd0d1e 0x26f443649c1981a 0x272e0788754937b)) (q (w 0xc1425b8997131a 0x24543aa44b7899e 0x27362f4898d0982 0x1bfc4de84b71351) (w 0xed45e949bd90da 0xa844c549cf9082 0x1fd405d880a93db 0x9fc14e40bb9072))) (q (q (w 0x18c44614a058c4e 0xcaa1ffc68f07fe 0x2bbc0e4436986d2 0x24546148c6b04f2) (w 0x18c426784a3131a 0x9e61ff86ff137a 0x26f434789cd07ad 0x18c437f83ff099e)) (q (w 0x131a13cc20304f2 0x1aea01ac039006a 0xf5e3ab878f0f8e 0x24521ffc46d1381) (w 0x5f42e6468f8112 0x102a0bec08906ea 0xdcc1b887c907fe 0x1d440be86390cf2)))) (q (q (q (w 0x30e433c417d8c62 0x5f4347867f0766 0x1bfc13c82030c62 0x2b8c21784f682fb) (w 0xece09c836f04f3 0x102e04380891241 0x4e459a8c6d0101 0xb9415d46398816)) (q (w 0x16c195467f8542 0x9a35dcc330466 0x17541f746ff860e 0x7f428683bd04b6) (w 0x16c0a4475198ba 0x16e21981fd085e 0x1cbe3b889170e5d 0x168c45b82631849))) (q (q (w 0x22845cd87510016 0x1faa2d1c8bb09ea 0x2122490c7e707ea 0x27bc3a8416382c6) (w 0x30124dec42f0142 0x20324e0c3530cde 0x1d6416d49cd891e 0x1c9a3acc30511ca)) (q (w 0x1dcc5d588b100fe 0x8ac5ef808280ff 0x13da504c8bb046a 0x2142505c53f194a) (w 0x4cc1d04a0f986e 0x22d41968325042e 0x28c6043808b0506 0x291653e8c2f0f59)))))) (q (q (q (q (q (w 0x1c9c53e80051151 0x124e24988749153 0x282e50584d90a71 0x201c1a182e513d9) (w 0x16d463e49ed903a 0x20e42b88832949b 0x319c4d78c728ae3 0x24d41d04a4f8cde)) (q (w 0x29665f689358356 0x2cd4045805b0106 0x299e638886e94b7 0x2012539c361141d) (w 0x201a543c875132a 0x29cc40d4a89932a 0xb3c3f84a739116 0x3352545c853103a))) (q (q (w 0x1aec2464a9d9866 0x12361bf8139166e 0x1cda35dc54d0b35 0x2a8e286842d18c6) (w 0x58e0b189451241 0x10c44de895f0b51 0x10bc11985111382 0xe8402d831c9243)) (q (w 0x24844b289bd166a 0x168c288842f0466 0xc760be86310766 0x10bc49088b5188d) (w 0x18e43a885a30476 0x2b240ef49bd966a 0x1784132826704b6 0x123454e83bd0472)))) (q (q (q (w 0x29620efc9bd1546 0x168c4f78921116a 0x168e59a86390ea2 0x96c1428ac90e5d) (w 0x8e42f0826504ce 0x2a8c2468a9d077a 0x7f20efc1df0b46 0x77c1f683ef1242)) (q (w 0x322c0be8631063a 0x9a0efc6310616 0xb6c45085350726 0x1634182840d0c8e) (w 0x1bfc16c426789aa 0x2a1c2d581ad05c2 0x77c4ff80b104ce 0x6b6318817d0766))) (q (q (w 0x163420d8043069d 0x30cc3e485ab150e 0x11fc45084ff085e 0x77c26a81ad12ca) (w 0x6b60be86310766 0x8e419288b514b5 0x257c0a442398e86 0x10c4286842f1722)) (q (w 0x2c413382391142 0xecc0ef89ff0266 0x221211cc17d0c62 0x10c0b188771392) (w 0x1634209841b074e 0x19bc544887682c7 0x30cc3e485ab02c6 0x11fc45084ff085e))))) (q (q (q (q (w 0x6b411c835312ca 0x77c26a86310766 0xc240ac416382fa 0x14345cd41598086) (w 0x309462e41ad80d2 0x2e4402d895f0742 0x6b44ff8b350266 0x16c144848c80b7)) (q (w 0x180c318817d02c6 0x77e44e888a82c7 0xc144cb4239910a 0x1cec18388a884cf) (w 0xfc41dd875905ba 0xecc00687550e92 0x2a2a142c17d0bd2 0xc761a9830b8cde))) (q (q (w 0xd3e2f3807f0c72 0xa0634485890501 0x27b4522851d0c71 0x1cec1a78281139e) (w 0x22ac2f4892b07e2 0x335411985d30292 0x5f42f381ad050a 0x1d620a4c1630c62)) (q (w 0x9c16d42858eaa 0x11b427e434f93fe 0x7841de85d48727 0x9c29f88e50a1a) (w 0x120c1c9813b194a 0x99c140812d050a 0xecc0b186890b12 0x147417041e182fa)))) (q (q (q (w 0x1d545d5874907db 0x274c63c89be87e3 0x104c2c785708827 0xc1c16c81cb0c62) (w 0x5f41d983f106da 0xda0f0c1e10292 0x13cc0f583bd074a 0x150429e82e1090e)) (q (w 0xd3c65280270c82 0x58c34483ef03c2 0xfc41b68b3513fe 0x786318817d0766) (w 0x52a096c5870259 0x1a2450584ff126e 0x4b40f086310906 0x28c20a5c17d02c6))) (q (q (w 0x99450841e18532 0x10bc320829b043a 0x1fc2418a0b0a82 0x27fc09c8ca503c2) (w 0xa042c486890c62 0x4b41408047063a 0x1fe0a5817d02c6 0x273c5f88a4f0175)) (q (w 0x524096814b00fe 0x1fe0b1863102fa 0x9f205dc2670509 0x16c1978be90ca6) (w 0x55c27f83bf064a 0x27c26583fb085e 0x4e43e48631165a 0x1fc596809f09fa))))))))) (q (q (q (q (q (q (q (q (w 0x15ac43a412d82fa 0x4b45d289d3126e 0x13fc1df84c10c62 0x13f409c84cb07f6) (w 0x5f403f8b2d013e 0x6ac49a8324825b 0x12dc0788c2918d6 0x27fa0a4c6310946)) (q (w 0x180a0a5c139030e 0x524318873700b6 0x4b44c684c10296 0x16e03f817d0996) (w 0x4b402d85870459 0x5f403f84cb0982 0x7543ae405b8406 0xd4c10087ad14fa))) (q (q (w 0x1c9a03fc37506e6 0xd4c1008773059e 0x1f6a096c37506e6 0xdcc13b414985ca) (w 0x258c47a841106ea 0x25dc318817d0406 0x564096414b80b6 0xdcc3aa800900fe)) (q (w 0x13fc60b407f86ea 0x1fc23f85fb0a72 0x1a0447a814b09aa 0x18c40be820312c6) (w 0x29f203fc05b12ee 0x1cac14085b5132a 0x3400487ad025a 0x1fc2f885e517d6)))) (q (q (q (w 0x80c1b9837512ee 0x5f402d88f512c6 0xfa401b857880b7 0x52e2378578825b) (w 0x160c1f488c70259 0x55e1098866825b 0x2a0b1c5f91821 0x18e40b141ab8bf2)) (q (w 0x79c2bc41e180b6 0xa1c30441eb8b06 0xe45d742038af2 0x18e42fc800d0016) (w 0x7845e14213966a 0x11b462f41e18c62 0x8b60f789e905b2 0x210c40380050fe1))) (q (q (w 0x2241f084f484cb 0x8b44d442678116 0x22ec042886d00b6 0x112a116c1e104ce) (w 0x18c411684ff0bee 0x7b20f0c1e100b6 0xd45c8822d8742 0x13d445d81fd085a)) (q (w 0x99e27b81330272 0x2ecc25f863d0405 0x282419283a103da 0x4cc09c82670c12) (w 0x11b445d84f70c62 0x2c01a426789ea 0x18e42fc8277801a 0x32143394285966a))))) (q (q (q (q (w 0x2ecc1d2844d0a3e 0x1822167c3b918ee 0xa141678a15134e 0x18c459a89a104ce) (w 0x25aa142c05b03c2 0xb3c26980f30c7a 0xf9c2fb84bf098e 0x2cd44d082850112)) (q (w 0x16c0f082670c62 0x99e1f1889483c3 0xa1602d8c771342 0x8fc09c8a150651) (w 0x15ec2bc85ef116a 0xb3e31883b900b6 0x4e45d783a30071 0x15e218ec4f509ee))) (q (q (w 0xc8a01bc0370072 0xc7416783a30bde 0x16c2bd8213006e 0x27fa167c631166a) (w 0x17bc00583298272 0x16c2f6805b059e 0xa2430441e183c2 0xd3e3e48bae859f)) (q (w 0x78402d83b38d1e 0x2040b143e18c62 0x147c14481610f06 0x13f427b844d0866) (w 0x58602d863103c2 0x16c0b0813902c5 0x6aa0b0c1e1059e 0x584318805b122a)))) (q (q (q (w 0x1a41dc896682c7 0x16c48a81ed0392 0x160c0b081630026 0x586318805b07c2) (w 0x6ca0b1c25d1345 0x4ec45d83b9142a 0x2241bf85f7050a 0x7840b086310116)) (q (w 0x8bc19541b380b6 0x160c2fb894084bb 0x16c1bf81ef0296 0x584045808903c2) (w 0x15ec1d941618366 0x58431881e100b6 0x58602d81610bda 0x22ea0d9c0671425))) (q (q (w 0x18e20b1c13b02c6 0xd3c10941e186de 0x1d7440e41e183c2 0x201a0f7c1cb0cde) (w 0xa1633788850faa 0x7bc2bc83e91196 0x60405080cd065e 0x2043c18353030e)) (q (w 0x784043840b0c72 0x5843188cd500ca 0x17e400641e180b6 0x7be1a78b35006e) (w 0x3340f084d30981 0x18e40408783030e 0x1940f780870816 0x584318805b19aa)))))) (q (q (q (q (q (w 0x18dc26c854083c3 0x2043c18181019a 0x18c4043840b0c72 0x52032ccd500ca) (w 0x3453e844f12ea 0x22066c5f91276 0x122c03280cd0bf2 0x160c0b08631035a)) (q (w 0x19602d81e10b02 0x98c0d781e30509 0xd3c09c832b065e 0x16c66a821306a6) (w 0x19411d81610c62 0x6b631c81aa819b 0x18f422881810355 0x160431881ad0c6e))) (q (q (w 0x58402d8065019a 0x20ec55987f480cb 0xa1463a81ff138e 0x6ae3288bd0819b) (w 0x17740e28269065e 0x6b6115827b03ce 0x28c410a8309008d 0xc1c5a141c584fe)) (q (w 0x71406682e105b2 0x13fc192832f0742 0x18c4217822b0a22 0x21c1a781ad02c2) (w 0xf6427f842f0646 0x2ecc01c831d0746 0x18c402d820302c6 0x1d22066c06502c2)))) (q (q (q (w 0x6b616c8c5b0272 0x160c5a384ff0355 0x6cc245832f00ca 0x16c2c081610c62) (w 0xb3c0d689fe8357 0x7161b48608835b 0x71405881191949 0x18f431f8451035a)) (q (w 0x12403281610c6e 0x6ac02d85810b06 0x2ecc59640b1819a 0x16c0b180b1019b) (w 0x8b2058c16100ca 0x13d427e85110272 0xc9400981b3086a 0x2c11a8631069e))) (q (q (w 0x466009899d0272 0x2d1c27f864d17a1 0x16040e480690916 0x4e40f681190b06) (w 0x19402d8be9133a 0x2c400981610c62 0x7cc140830a80cb 0x27fc2bc835306de)) (q (w 0x3419181390746 0x58c01b80cd0bde 0x1942bd81610bc6 0x4e44ce40b180b6) (w 0x2c400985ef0016 0x19602d80650bc6 0x7a4021865114e5 0x2c41a18a728163))))) (q (q (q (q (w 0xef426a841b02b2 0x13fc0f480f703d2 0x3de60b8bd08163 0xf8c1d284690162) (w 0x143409d8085019a 0x11b427a84fd09fe 0x1942fb80890296 0x2c60b0863100b6)) (q (w 0x22ec07bc4ff01ed 0x31dc02d85830c62 0x2c42ee80cb04ce 0x16c03285f70c62) (w 0x32e1f38b2c8163 0x11b40f180f709e9 0x2c42fb86310296 0x3da058c05b00ca))) (q (q (w 0x2c42c186310bee 0x2d1a07bc06500b6 0x2c407b84f508ce 0x1942f6806502c2) (w 0x25e4421406580b6 0xda058c88510fe 0x7d419640378012 0x46647f886a81ef)) (q (w 0x3da0acc3611035 0x1cb450a4161810e 0x2fac00680368357 0x258c02d85ff06e6) (w 0x25d453e403780ca 0x542d780370b06 0x24ec00680090e56 0x17fc318837317d6)))) (q (q (q (w 0x19402d85f512c6 0x16c2ff8064806f 0x6ce4bc8840835b 0x19430081ad1821) (w 0x16c2f5803700b6 0xdd40b0403780ca 0xdd419441618272 0xde0328037035b)) (q (w 0xc142bc87c913d5 0x2eba0e2c58303d2 0x27aa0e4c46d0746 0x7a418281e191e6) (w 0x7be2fd8c1083db 0x7ce004800d0029 0xce004800d0065 0x28ca0fac3430cfd))) (q (q (w 0x2cc21a899d00ce 0x21ec2da888683ff 0x84e2d686108407 0x8ae44187c110f9) (w 0x8ac5f988c513c1 0x19e42f586908457 0x4de09b899c845b 0x1d4c3e184f110e9)) (q (w 0x99e3488130846b 0x204a134cbe90c9d 0x8d64388827046a 0x220a142c92713f1) (w 0xcec415430b8426 0x4e4571431d9106 0x2824547432386ea 0xe861b98c8086d3))))))) (q (q (q (q (q (q (w 0x19c21580810279 0x11ac1d1899c80cf 0x40c3d1413d89fa 0xe962a389d08207) (w 0x109410988a3007d 0xec44ad886311b6 0x21944e9884712aa 0x127c3ce43b390ce)) (q (w 0xa8c26d43bd91b6 0x10f441543e1904e 0x21d41de881a87c7 0x218c28d8810877b) (w 0x161420b43e98062 0x240058c9687df 0xfee19986ae87e3 0xccc1c48247062d))) (q (q (w 0xda41d0872c848f 0xcce0dc8398862f 0x12c420283f30765 0x17f430084e30733) (w 0x2dac46d830c8743 0x20941f485450972 0x2a9447588630f7e 0x17cc1d0430d891e)) (q (w 0xece15484da8743 0x15ba1e4cc870791 0x2e821f4c4bd058e 0x198423e441186e6) (w 0x17f42f98679062e 0xc5e2f9841106e6 0xb2a208c3a1108d 0x2042085c9990216)))) (q (q (q (w 0x105e412841386aa 0x26641df80511245 0x1044300808710c6 0x17f44338865062e) (w 0x180413344118be6 0xc5c1d08411108e 0xc5e19b8a5e84cf 0xc5a133c5f304cd)) (q (w 0x17f413343a18552 0x99c300805a84cf 0x10461da883e84cf 0x13dc27f889705a5) (w 0x17ac1338c110272 0x11c41f742d38bfe 0x25d430883a714fa 0x1cac00a85ad12aa))) (q (q (w 0x11e4006800b0066 0x99c19483ef8bfe 0xb4c2ff81630bd6 0xca62f5840485a7) (w 0x25b220dc65909e9 0x78c0a544258542 0xdd45f581f2887b 0x17fc00483ee83e7)) (q (w 0xdd42f582670652 0xe9439542d385a6 0x340058719091e 0x1e02194c7730012) (w 0xb6018802d16d6 0x1ae445680dd0049 0x25b44a880bc8897 0x151c4d6895512b6))))) (q (q (q (q (w 0x2f659488eb187e 0x151c46483150c5d 0x9218ac847091e 0xc54432444d81c2) (w 0xb405e8846862b 0xb4c412831510ca 0x17ac433886905f2 0x138c3078398817b)) (q (w 0x153421242d3817a 0xe664318811062b 0x184c3088b2b0135 0x184a227caad11d6) (w 0x211a233c2910b66 0x17c43d642d385a6 0x11c6438867b1262 0x15cc16483cd0559))) (q (q (w 0xe6605e839888f3 0x19ec49885f10ee5 0x75c4ad895c88fb 0xd544ed89d1129e) (w 0xa841e0847d1042 0x213442482f10a9a 0x1d1c3db8781101a 0xb4c05e82670732)) (q (w 0x205415085908733 0x21a405e83991096 0xc4c17f81da8733 0x1b6c38385a10446) (w 0xac415786970002 0x18bc15882af1536 0x11c424783e08003 0x251c303422384ce)))) (q (q (q (w 0x274438c42b186e2 0xac4303894706f2 0x88c2a68267091e 0x88c2f888668447) (w 0x2f605e839905a6 0x2f8c5db80090e55 0x21e44a385f106f2 0x251c2f886f68447)) (q (w 0xb4c11180bd109a 0x184205ec39904ce 0x13c440a4223812e 0x2f605e88c28563) (w 0xb4e09c8375064d 0x2b1a189cc870c5d 0x1ab434d844b01ba 0xaa418943998d62))) (q (q (w 0x151c21243e1905e 0xfc600683f08897 0x3042238c79d10f9 0x13ec050447d84ce) (w 0x4e463680811966 0x99c33c8c110816 0x2f42fd826702a6 0x18e413381ee8143)) (q (w 0x11f2050c0a1017a 0x2f42fd80a106ea 0x17ec31c82008143 0x91a0a9c2c306e2) (w 0x1a7c1cc86d10256 0x7be15482cb01ba 0xaa417881d90591 0x218c4128417061a)))))) (q (q (q (q (q (w 0x2044271866b0142 0x13fc1d384a6848f 0x91a164c1fd04b6 0x218a123c0bd0bea) (w 0x23a434b430d8bea 0x14c420c87170076 0xb8c4bd84dd0fca 0xb8416c80cf01ca)) (q (w 0x3ac164876f0336 0x15ac46d81cb077e 0x1c742a288f702ce 0xc33584e31822) (w 0x23ac18681b9091e 0x91c2fa80a1005a 0x99c08d80bd04ce 0x2f42fd8847048e))) (q (q (w 0x28639f86788077 0x21a205ec925094d 0x3401a403b8076 0x2672072c37517d6) (w 0x9dc09c81610026 0x3ae01d826702c6 0x22ac07289ef0069 0x175c119834b1592)) (q (w 0x2413b40e59966 0x204420b82ca8237 0x60c32c84f682c3 0x19e408d83e5098e) (w 0x99c01d89470c0e 0x2094209898682c7 0x3ac0b1899d023e 0x27a45b48bb282c7)))) (q (q (q (w 0x58c5ce8ba9098e 0xec08d89470c0e 0x4f4263416384ce 0x8b20cdc187030a) (w 0x99c08d819b02c6 0x274c2b5422d8076 0x8b41df8863048f 0x60c12584f6845b)) (q (w 0x3ac0b1822d098e 0xec133811b0336 0x218a0b1c5f501d7 0x58c116c3bf11f6) (w 0x2e644eb81608497 0x92c26380cf01ce 0xec13380e50236 0x8b426340e581d6))) (q (q (w 0x46c07280f102c3 0x396133803b02c6 0x394050818702c1 0x3ac133803b0236) (w 0x3962ff80a182c6 0x284075c5f10809 0x584268898c82c3 0x26aa0b0c0a10076)) (q (w 0x1ed41c9416389c2 0x5840b183db098e 0x58607280a10076 0xdc433c846d0835) (w 0x106a0b0c1610142 0x3940b081310752 0x17ec050803b0be2 0x6ac56440e58142))))) (q (q (q (q (w 0x21445d83b9047e 0x11bc050413184ce 0x3c5c080ea82c3 0x28404488950262) (w 0xec0b080e51342 0x1a42075c0a10bf6 0x3ac1b886790be2 0x282072c0e50142)) (q (w 0x21a4072803b0892 0x10d2050c6310077 0x267451c800900ce 0xdc10640678012) (w 0x286050803b01cb 0x8aa075c58303d9 0x17d40504131883e 0xc7201dc03b00b6))) (q (q (w 0x275c189864f113a 0x2032050c48f17d2 0x2134428816189e2 0x58e3a387b71042) (w 0x27f427f832f06d1 0x1d40b241ab925e 0x25b42a785510732 0xab456f4165891e)) (q (w 0xef401f87090e1a 0x6e446d82f112b6 0x220c185827d12f2 0x274c3e9887d10ea) (w 0x31ec5ba41ed91d6 0x8dc40a41ed83da 0x274c01681ed1036 0x19f4300868306e6)))) (q (q (q (w 0x6ac42841ed8076 0x1a0c0f6884d1096 0x25a0f6c03b0cfa 0x24442d7861111b6) (w 0x20a204bc54d07c6 0x25c3e3887909e2 0x30ac591409791d6 0x2fdc11a80971012)) (q (w 0x19f434181ed02c6 0x221a04bc6010076 0x1a0c440867d0356 0x335c04b887b0076) (w 0x21ec44388810b5e 0xec33e8683012e 0x25ec2cf82fe812f 0x12541e783cd08e2))) (q (q (w 0x220c402854d0ad6 0x21443b1887d10ea 0xa9458141638fa6 0x28ac32a80990f96) (w 0x73c1c141ed8356 0x1f1c03e87ff02de 0x25ec24a83cd03da 0x12f401888eb14ce)) (q (w 0x1fda03ec26b091e 0x58c03e884d052e 0x21ec610888680fb 0x1dd41a8824500fa) (w 0xb8c067811f0266 0x1c04170832d065e 0x180433e868315ae 0x25c143828306ee)))))))) (q (q (q (q (q (q (w 0x2fd443a407d8076 0x25e428887d105e 0x22ba0b1c4851055 0xaec2e3854f0aa2) (w 0x274432784470a12 0x123c49b82a305f2 0x20a442589e110de 0x31bc3ab878f0f8e)) (q (w 0x1f4097809702c6 0xec33e86830c02 0x131c2e484be80fb 0x266443a40978076) (w 0x25c1df81ab10fa 0x21c03e8373166a 0x4be01d867d0c02 0xefc097899910e1))) (q (q (w 0x1f41b98b35012e 0x1a0c33e8601010e 0x91c437412f8076 0x2cd404b83bf025e) (w 0x19f404383730c02 0x6ca097c07d0076 0x21f401d81639132 0x5bc085887482df)) (q (w 0x220c154835505e2 0x42e43e882f1036 0x5be41583a1102d 0x153420a8bc718ad) (w 0x5ba0f6c5af046a 0x20a20b7c82b189a 0x7b43ab87c70562 0x4bc085860102de)))) (q (q (q (w 0x1f401d867d0d06 0x12fc26481b28217 0x21d42a6856b077e 0x4be01d887d1106) (w 0xa0c56b832f17e6 0x19f403e810b0c02 0x28e20d9c03b0d06 0xa1c5b481b30262)) (q (w 0x1a0c043810b06ee 0x1f603e803b0cfa 0xec27b813d1931 0x22040d5887a8217) (w 0x19f403e88870d06 0x22042d78cd70076 0x19f403e887b110e 0x8c203ec03b0d06))) (q (q (w 0x6ae2d7892f178e 0x19e20d9c2890cf1 0x1f40d941ed86ee 0x206c150831280fb) (w 0xec33e8851091e 0x321c20f859c8457 0x10bc10f84f917d2 0x24ec09c8323065a)) (q (w 0x21f434183710bfe 0x25a116c03b0cfa 0x4e409d893b07ce 0x1f4116822b0216) (w 0x206a115c03b0cfa 0xc4a116c48f07c2 0x20bc1518851091e 0x8ac0b1803b0cfa))))) (q (q (q (q (w 0x1a0c33e888310fa 0x1c0c4c141638076 0x123c31782ad0dce 0x15342b683cd079e) (w 0x73c2d887fc8457 0x41c40289490a76 0x11a407a830309ae 0x2cd430385cd05c2)) (q (w 0x8ac40d83710e02 0x1f4c01d84e30622 0x123c5f7879b0ec6 0x119c428856b079a) (w 0x21d42a6856d0396 0x20e7c88310fa 0x15b40e7882f0666 0x123c2b583cf079a))) (q (q (w 0x1d8c3e984e310a2 0x21f443a854d0f36 0x326c27a40019106 0x73e1b8846d08de) (w 0x19f40b1812f0001 0x4be03e803b0d06 0xfbc39589790e51 0x7cc45d8beb001a)) (q (w 0x19e4287807d1262 0x58e01d85eb0bfe 0x19e40f9c50f1521 0x58c24042318076) (w 0x58e118807d0bfe 0x8d601d850f1789 0xa841e783cd16e1 0x1bd437880290ad6)))) (q (q (q (w 0x1dcc006800b0402 0x22ec4e982350f5a 0x19e41a9850f00fa 0x8d60b182310076) (w 0x8d410385f10651 0x8c403e803b02c6 0x13d4236875482c7 0x8c43e48163098e)) (q (w 0x1f401d850f0cf2 0x94c1ba822c82c7 0x21442ff86791276 0x24e211ac001045b) (w 0x4bc0b182351262 0x24e4000423580fa 0x8b411a8bf713aa 0x603e812f02c6))) (q (q (w 0x13f426683710f69 0x11b461c8449098e 0x19e40cd811b0f92 0x1f401d812f0002) (w 0xcbc33b811c8003 0x1cac00a85af0c9e 0x1a0c004800d0016 0xcbc169411d8076)) (q (w 0x6b408e412f93fa 0x8aa08ec00100fa 0x1cac2a6856b0b8e 0x1eb400a86f10052) (w 0x24006800b0402 0x289a0b1c3110ee6 0x305a0d6c78912ae 0x31bc426422b8c92)))))) (q (q (q (q (q (w 0x8d62ff811c845b 0x19dc192821f0735 0xd1c475892f0a0e 0x138c2e3864f065e) (w 0x16bc08e845b046a 0xc5443842378002 0x14c211fc03b0d06 0x254c40b424782ee)) (q (w 0x21c42a68001047e 0x8d401d8683046e 0x401d8683045a 0x8de1e683e8845b) (w 0x1ac40b282ad0c56 0x2ce211fc099091e 0x5dc16b424b8b8a 0x264111844f130a))) (q (q (w 0x261412382d682ef 0x19245f481768447 0x21e43c7875708b6 0x21bc425803b0d06) (w 0x408e8235045a 0x1744f28610823b 0x8b6637800082ef 0x8d6415833717e5)) (q (w 0x47401d8683045a 0x2c395422d8002 0x2fca123c00d0012 0x408e822d13c2) (w 0xea08ec03b0d06 0x1a0c11541cf839e 0x11ac27a84ff0002 0x46c09d81cf012e)))) (q (q (q (w 0xec03e810b0272 0x4c427a422b823a 0x46c0c184c10a66 0xec34186490bfe) (w 0x6ac41341318216 0x4c411a85af1646 0x1f4115803b0d06 0x20ea098c11d0002)) (q (w 0x21bc04b83db136a 0x4e408d85ff039e 0x1a0c43c810b0276 0x278413440978076) (w 0x1a0c08e8131012e 0x4324807d0076 0x171c0d686b0812f 0xfc417886570a0e))) (q (q (w 0x1bd401480150b5e 0x17ac48f8353091e 0x80400680090016 0x24c42ff86790ee6) (w 0x47630781628217 0x47449784ff1789 0x47627189310216 0x11e41e682c70979)) (q (w 0x1ac2098c48f055a 0x1ac20b1c5bb0b7a 0x193c32683450a0e 0xab20b1c09902c6) (w 0xa44b68163046e 0x153424786f50de2 0x80400680090016 0x4c20d6c7ad0ee6))))) (q (q (w 0xab41e684bd058a 0x28ac2a682f102c6 0x21345ee8871102e 0x17c43e587930eb6) (w 0x42c4a68931035a 0x1f40008097023a 0x274c657823e8217 0xbc43e3878f0eae)) (w 0x11d90de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9408956498957017514105),(1,128108541468858),(2,4899282969),(3,3758383124),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,1148524568480202803),(12,64469099436978589752428320864226902020),(16,2292182173068009245929932561891332),(17,117571651816631147593515012),(18,47834259382294),(19,117658147291287),(20,106663500726279),(22,1753095),(23,310768716663095302),(25,927837191622869129),(26,118210520432786),(27,16711901371),(28,109414427410578),(29,17114595547),(30,145138219417609),(31,1513254010252525640),(32,145140367032329),(34,11275534473),(35,13423018121),(36,13423149193),(40,13624025195),(44,15089778950057228369924),(45,16711991515),(46,62129655504975),(47,572013783632502857),(48,3984960606077253189638),(49,2545817330752501710854),(50,139654688628923),(51,579422134675114228562410094750),(53,13691617436),(60,14942214005766452543494),(61,68723235282964),(62,1148554260126589103),(63,136905305669851),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,8389492828),(71,68723637944349),(75,9482775008146836119673),(76,1024029),(77,2292105426830165765949484571869188),(78,1139541013625004219),(79,126457461932231),(80,9298240005715527123031),(86,17946667246704940927090568478844829700),(87,1297054836503805975),(88,1144046262452551806),(89,120410080755863),(93,9187406393047214530718),(94,227805752421673588392999387142),(96,1946361878),(97,117269973957713831009583108),(100,12483739775),(101,1121523315909517519),(102,9187519003930767147154),(104,103456806790571995650018920843906654453764),(108,59927142178848),(109,5570494493),(112,10256632915856673923090),(113,10256777031044749778962),(114,1135044011000332507),(117,136904701305001),(121,819742003801809042),(122,963857191877664914),(123,8633932013241286017178),(126,8523595807),(127,2324564503652676583444),(128,8523538463),(129,5608062417580499017736),(130,311989605208896916046913601542),(133,631424382070422679682143953003),(138,62129655570479),(140,138553498411100),(141,118211325837470),(142,579425456232416822092590669868),(144,8670983144969795371167),(145,15121510078609214046209153087049875460),(150,616563962926336436769712840850),(151,77077101516597444553351275),(152,65965028621678170439064740957182279684),(155,8634062628077182378131),(158,128657558921370),(164,12215058489),(165,127558852665510),(168,7600896323567141986340),(169,77078319217912081007698094),(171,131957100642413),(172,1135007170179334207),(176,4340886303139153833121815329898500),(177,1783494179096231940),(178,1349335295303170182666604485469482619911585796),(183,8855423545965775134832),(185,698225990808482368784529850389),(187,508966137359908943),(189,572004986935042073),(190,136904634532059),(198,13691838661),(200,1297054836638056472),(203,88521290514584),(204,128655343722588),(205,1053962723757908127),(211,1342132618984276011),(212,56631426277455),(213,986357045455052903),(217,17181958319),(218,14351864154960192126980),(220,6912925763),(225,8043600154838470156311),(226,1121523313090568350),(227,11544076450),(228,1044962120767660190),(230,69822679687203),(233,6912598057),(237,10846928735012546469922),(238,10847144907794660253730),(239,139654889193585),(240,8560329682882506596518),(245,1121523314097250473),(246,140754602614959),(247,551763503331696666231862595080482921357836643246140342276),(249,1139534415481266335),(250,8389058580),(253,7248511044),(254,129207382008003),(255,8634062628077182599319),(257,1135043461243666541),(259,77078356133926475786887387),(260,1049443179064270998),(262,138554170409146),(263,1157564209167204464),(264,101716705083529),(265,7584178256),(273,105785658259706873075318857),(275,737844302162181460226912567322),(276,1058450378587496602),(280,1153061709319725215),(284,139654890127486),(286,900822191331016762),(287,170161290123209092298879539368449800192004),(289,102266795999314),(291,1053955574180593770),(292,53879828267044),(293,8389533773),(294,53882311180309),(301,1058466322244468931),(302,846779545894019226),(306,1144024267790418046),(311,9445881522198507085948),(312,91882494631631095138156576),(316,1013430325433819290),(320,1121528813467279513),(322,5172638445673047561988331200168056),(327,66524480462884),(330,11216124826914795126824),(334,97318457409704),(335,131953275027628),(341,963870384338944063),(359,1144046262452601023),(374,139101912670395),(375,7248601156),(377,12396720967176765898800),(383,544997681480040489),(395,986357042032107570),(412,51131250573341),(414,68727060521005),(422,6577381435),(423,1044962120968954014),(435,227803939328038019636633059332),(449,2089303612203088261587729672962052),(451,113812272791734),(454,1053942376483864633),(459,1053962723153600659),(460,65108619976677221860663165035908726302504646808223748),(466,7181320251),(469,4899495972),(470,40135932846100),(473,1053968762145300535),(477,13691822274),(480,3758506013),(484,9298212973122646622332),(488,12027664488512367419458),(489,12027736546106405347394),(490,12027736550504854519879),(491,579387977797812130688010534940),(494,69825095983126),(501,1035941177416278210),(502,100616455241855),(506,69827377897575),(507,391843957598208031),(508,128656552321218),(509,118779765956988535008526340),(511,9187464955237143986358),(512,9298240005717741920381),(513,15034138707),(515,123709488226505),(516,9445872506202152861883),(518,64685132263725575039074459),(519,120406859030587),(520,136352864600133),(530,6577381431),(540,1486240109874995269),(542,1044962121035882659),(549,7181361207),(550,688320959004869893176219074578),(551,34156139292689245996810246),(552,77380107905920325006196896),(555,123157785583677),(563,7584178221),(571,62127574949958),(573,1513271052884099148),(576,8634062628076645630110),(585,1135033563357347927),(590,53882177216562),(601,45084540559397),(605,32439351566358),(610,118761685827607),(621,128658296160306),(631,51683221266458),(632,37783396483962196598063108),(652,139103322218668),(663,235235811468354868127023104006),(667,1765429197884588056),(715,1040431),(722,8634112172071532838970),(739,8389533741),(742,131957100691615),(744,307037240588836579333829165060),(751,855787295844081821),(770,876589),(773,77076621919280773914279994),(780,6912925746),(783,131956428742715),(785,102264782970904),(786,53880633581589),(801,4026990609),(802,1080990367828803692),(805,14462607681895216250904),(813,3959873568),(814,139650191056955),(815,139651399532613),(824,6577430605),(837,144294678647088453969743795054987790475282),(841,5839028249),(842,1040435979809530006),(843,14499438098204019703812),(844,14499451609002901815300),(845,14647012050793696116740),(846,140204712927422),(847,14794586003383372529668),(848,14942159955973048942596),(849,14794631044877875544068),(850,15089787958356128956422),(852,109963646066760),(853,2287648496959042740265),(854,14315015698961427202052),(855,14499483139698522718212),(857,14794640053176776130566),(858,14942204997467551956996),(859,3186967),(860,14351918195407746891782),(861,59380809392170),(862,14610172612439680614406),(863,3186983),(864,8855365003568129228912),(865,5503524889),(866,3187007),(868,3252503),(870,3186971),(874,1153045214161797245),(876,3219755),(878,8120655908),(880,3350823),(881,3219787),(882,3285297),(884,17047486650),(887,3318091),(888,106663500726277),(889,68723235242004),(890,106663500726289),(892,139654084378736),(893,3252551),(898,1080973869248774242),(905,47832715681817),(906,3187039),(908,927843789497942074),(909,4026982436),(911,8523364145387386757278),(912,2515296122368746694291070814126084),(913,9408879927315576193145),(914,66523205230612),(921,8389058596),(922,139104396091548),(924,15033909299),(930,968378385771577503),(932,113261375971486),(934,68723436503066),(938,113261375897751),(944,6912925751),(946,117660227125299),(948,59930027982904),(950,9150409311109021220904),(952,873798394140835894),(953,963883581633183830),(955,8523409190180558913694),(957,508939747201572905),(959,4026941481),(962,131957099831405),(966,17115575208504905251154860536659836932),(968,7584145453),(970,1144042956669296749),(972,8523595835),(974,7181492262),(975,6174687261),(976,66524614713392),(978,100063880609846),(980,4161200150),(982,1035941175671111782),(984,3959676954),(986,100065961246871),(988,7971175161069866637179166232985604),(990,981897980142665818),(994,569483248557709473859642834972),(996,13356228766),(998,68727597318169),(1000,9445746396615218028697),(1004,118761685704863),(1094,3984960641262296367110),(1095,14462598659850004201478),(1096,1582191371073917402547305542893572),(1097,9408767305986729656344),(1100,127008694264009),(1101,1024108),(1102,1024113),(1103,8523309111),(1106,76169189644240363620548646),(1107,1541626551262151142884897198227460),(1110,14351864145614343290884),(1112,927841590474686518),(1113,53881573171235),(1115,129205234262191),(1116,3210012722792375926809),(1118,418880399104999474),(1119,7181254698),(1120,14832672962),(1124,7584178218),(1126,1769969080590188548),(1127,6577414194),(1128,7248601124),(1129,6577266724),(1130,68723436617764),(1131,745477),(1132,1040449724912836774),(1133,56631426211919),(1134,3758505989),(1135,3252519),(1136,6912770084),(1137,1143997876692025394),(1139,8389361723),(1141,712709),(1142,77380440019376194557911200),(1143,59928887050277),(1144,123709488177302),(1146,140204444491991),(1147,843814),(1148,6912786470),(1149,843846),(1150,1884165),(1152,4563820564),(1153,1941629),(1154,68723637968922),(1155,8523489359),(1156,12214804485),(1157,8389533756),(1158,8389533755),(1159,56631426211913),(1160,58830785011785),(1161,8523595831),(1163,1040439),(1164,128651249950725),(1165,972895730905194646),(1166,118761685049442),(1171,77078319217912082282799263),(1172,70126220762173494508462216),(1174,7248560201),(1175,68727060914268),(1176,140754602647711),(1177,3800421137436625002521),(1179,1024092),(1181,1135020367473262716),(1182,6577340471),(1183,77078319217912082282799267),(1185,6174687257),(1186,6174728217),(1187,140204713058494),(1189,9298240005716466172002),(1190,140754602647735),(1191,34088618967085),(1194,7584178244),(1196,8389484604),(1197,876621),(1200,265743168031834134),(1201,140204444491966),(1204,8389484585),(1205,1044962120432017571),(1206,6577381426),(1207,6174728212),(1208,6174728260),(1209,6174687305),(1210,7584186409),(1211,140204444532860),(1212,7584178249),(1213,6308945942),(1214,5369307206),(1215,14497276007),(1216,6912770089),(1218,56631157776457),(1219,4161232922),(1220,986399381283602583),(1221,32989107339305),(1222,118761685901513),(1223,30789681315865),(1224,1080992565644075062),(1225,6577225769),(1226,7248601129),(1228,7181492294),(1229,1135039058768003179),(1231,3959832601),(1232,138553499279557),(1234,69825095983166),(1236,15033876607),(1238,7584178212),(1239,6912925769),(1240,1040443),(1241,8560081976655522889765),(1243,127008090284227),(1244,8523571287),(1245,6912884786),(1247,1135017065582444580),(1249,14832083052),(1250,123159933067357),(1253,968387181864665239),(1254,117659958665270),(1256,6577340475),(1257,15705358435),(1258,140754602614943),(1259,12483739699),(1260,119860189937733),(1261,265743168031834150),(1262,32439351566374),(1263,7248601161),(1265,13758865594),(1267,109414226288823),(1268,1040435979809480854),(1269,1040435979876753577),(1272,70125667467947571225632921),(1273,1153058407294771353),(1274,1053942376752324662),(1275,58829375496247),(1276,1117005968963780728),(1277,1024091),(1278,68727060914236),(1280,51683154124870),(1281,69825095983174),(1282,77380144848956864553386152),(1283,1139539911093215405),(1286,123709488177350),(1287,9298122867041077018679),(1291,483369),(1292,126458199302230),(1293,1035945567811420210),(1294,6174687309),(1295,140200215601210),(1296,1144016572148334655),(1297,1040450275608215705),(1298,104465954168855),(1299,7181320242),(1300,8560329699376322068646),(1301,58830784970802),(1302,68723637968938),(1303,7583957033),(1306,968378385838825625),(1307,119861129478212),(1308,986399381552087186),(1309,58829979541554),(1310,118761685704857),(1311,131953878605882),(1312,1751945887061426180),(1313,131953878605916),(1315,6107578445),(1316,7248314409),(1317,58830449385514),(1318,8633895951455629451327),(1320,3959881757),(1321,128657222557782),(1322,7248355364),(1323,753683),(1326,574473699433001613256558190728),(1328,136355146301539),(1329,8120508433),(1330,5503524884),(1332,139652339056723),(1333,1769960285570908164),(1334,15033761851),(1335,4899520520),(1336,30788271939592),(1337,9372081014210508816508),(1338,8523538511),(1339,9445854489053589078169),(1340,136903627563161),(1341,1144050657008746559),(1342,927837192025522216),(1343,123709488029849),(1344,1024045),(1345,562984042241605677),(1346,8389492827),(1350,62129588248649),(1353,1053954476615459010),(1354,136904701567177),(1355,1297054836638056469),(1356,6308945990),(1359,50033282621513),(1360,7583932457),(1362,5839142919),(1364,9445872500154771832992),(1365,102265856147493),(1366,925713),(1367,69825364353097),(1368,1747441190875791432),(1369,7584178217),(1370,4026941465),(1371,508940846780317743),(1372,1342130966160039973),(1373,8523571279),(1375,8389484580),(1376,32989107134483),(1377,9187518980837935972488),(1378,47833655304214),(1384,671779),(1385,418865555026714644),(1388,54429852565540),(1389,59377654890532),(1393,104466155413658),(1396,72846340934460285912662152),(1397,5503483929),(1398,75264524574546076341141640),(1400,1153061703145193624),(1401,860289795624386715),(1403,170849024859902946555495235588),(1404,170849024859871421358103642116),(1405,50033617788953),(1406,69825095983159),(1407,5839069209),(1408,1368167),(1410,7248355348),(1411,104465886920727),(1413,572004986935435337),(1414,1751954682080706564),(1416,1013428126947401881),(1417,7248560169),(1418,3758465044),(1419,8389353532),(1420,418872702255120420),(1421,54431328804884),(1424,3758506029),(1425,8389492795),(1426,7584186415),(1427,5838970909),(1428,47832917016605),(1429,5839134797),(1431,6174760980),(1432,66524480421913),(1433,1153060608667254845),(1438,51132458631204),(1439,66525017374745),(1442,8389451853),(1444,1153045214430625825),(1446,968380583385489559),(1452,32989107314727),(1458,131954214576300),(1459,77380144848943669944123561),(1470,9335110967618807767227),(1473,1153061706836664507),(1474,1144046254264148023),(1476,140203907621054),(1477,4026736659),(1478,968378385771602073),(1479,56628607336493),(1482,68727060914235),(1483,1053959968133062742),(1486,1148544913002389655),(1487,72544109294885952004866184),(1489,103914654646424),(1491,8523364145386782736542),(1493,1144027566728003710),(1494,1135033564565127261),(1497,1040449724778561682),(1498,7010591510957521100953),(1499,1148531167764930743),(1500,9445881507353757933721),(1503,56631426162767),(1508,1053944575909773375),(1509,7181205540),(1510,1080992564704575596),(1517,117660227100730),(1518,131955757547603),(1521,1148531167496429731),(1523,1144046262451945540),(1524,138554573144173),(1533,16644489273),(1540,139654889685116),(1541,139654621249656),(1550,873803341943267476),(1558,113262516879511),(1560,111607678853218),(1563,9297843628468534231095),(1564,118761685770398),(1566,837769594772381754),(1567,4161208337),(1568,123157785600063),(1569,986394981894971547),(1570,15033909375),(1571,779216205366214819),(1572,1116992771199557683),(1573,5503483933),(1574,1080963973643755579),(1577,131953878622320),(1578,900822188578897983),(1581,1040435979876753583),(1586,1080992568865325094),(1588,2576059161281104684444008994357252),(1593,1035927978377003071),(1594,1144046258962169919),(1596,138549740404773),(1598,1053942376886517823),(1599,128657893859437),(1600,855787295844196525),(1603,138554169589859),(1604,128654135623748),(1605,138554573144189),(1616,9445818456959310553289),(1618,10805797016),(1619,1013429226660176027),(1622,8389320781),(1627,6913015815),(1635,9150512907099087233144),(1636,104465954168871),(1638,2576175528250441160245465306939396),(1643,1116994970558857324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2178986 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b6178824b047d 0x21e42e3811d1095 0x253440a80010be2 0x1f449882470bfe) (w 0x2622085c10b012e 0x30e423684c7099a 0x42c33c811b0f92 0x1f401d8931129a)) (q (w 0x1924050410b812e 0x2edc5f180668143 0x19e42f580a113aa 0x1f400080970216) (w 0x21344ea816080cf 0x1d1c3db87731042 0x25c03e85eb00ce 0x209a033c0010216))) (q (q (w 0x4c451540a18766 0x30fc0b180a10a9a 0x123c17888eb154a 0x20244fa8b228143) (w 0x28633c83530142 0x20341548355062d 0x1202050c0a11042 0x19c050811d93aa)) (q (w 0x4085809700fa 0x5942f5886e80cf 0x23c4738a830a0e 0xe34278835510f2) (w 0xaa43e3878f0eae 0x91c41489d5102a 0x25c03e80671096 0x46a033c0010216)))) (q (q (q (w 0x1f403386790336 0x17c42004067812e 0x603380010c92 0x1a0c440812f10f5) (w 0x19f4443807d13f2 0x16bc66b80010076 0x19f444386831102 0x19e000887b0076)) (q (w 0x21ec2f58b951101 0x24c44168231110e 0x403e89f900ce 0x25c5158872812f) (w 0xaa4427848f10f6 0x24c441689d51032 0x403e89f900ce 0x25c0cd8678812f))) (q (q (w 0x403e89f900ce 0x17fc0d5887280cf 0x17fc103803a80fb 0x25c03e8886812f) (w 0x443d80670c1e 0x1f42f8888080fb 0x6b2000c0670002 0x131c3b980678b8e)) (q (w 0x1bc401480150072 0x243d688b10dea 0x249c49d800d0eaa 0x562fe85f5127e) (w 0x2014c90d1011 0x111c4b840398bea 0x6e40f7807d888a 0xe0c54c810500ba))))) (q (q (q (q (w 0x7640eb80df01ba 0xaa459488a50596 0x20bc247835505e2 0x21443e987630f36) (w 0x209a04bc81b10ea 0x1de43d7882100ce 0x2a434540678e82 0x23c18c831b0346)) (q (w 0xd5419e89db12c2 0x2861788067066e 0xa405082a900cd 0xa62ca866b012e) (w 0x132429981fd07d5 0x19e01d84c1098e 0x28617884bb105d 0x4840768c470069))) (q (q (w 0x1fcc2fe85a70e32 0x33c16681cb03aa 0xbc401d80b30866 0xa403388270542) (w 0x1a0c33e801509c6 0x33c17884bb0076 0x19f400a802900ce 0xd6271803b0d06)) (q (w 0x1d52054c183081d 0x206c40480a90bfa 0x138c0148067006a 0xec341867d002a) (w 0x2a0c2838164806b 0x220a047c08f11ce 0x5401c803502de 0xec33e86830002)))) (q (q (q (w 0xe62fe8152806b 0x1dc146822305e5 0x1b1438a870b06d6 0x92c04c86ad0d5e) (w 0x17f438c81670b8e 0x1de3d787410cd6 0x25ea054c0a30de5 0x22b405480250a62)) (q (w 0x18bc35685510e2a 0x1de43a0866b0496 0x2ca438c81670f5e 0xbca054c1b90b8e) (w 0x243c357809b0e16 0x2a4315824b11b6 0x59c2e382f91652 0x2f6c413871900ee))) (q (q (w 0x1de43d7882f1042 0x17f42fa82c30e82 0x72c583897a80ef 0x138c46d856d020a) (w 0x2a61bc81670cd6 0x2a41ab828d0f41 0xec33e879b0fa6 0x21d4428893b0a8a)) (q (w 0xe403b85fd0bea 0x2434271803b0cfa 0x19f401c84e300ee 0x2ce01d8001006a) (w 0x17f42fa89cb00cd 0x401a80b300cf 0x3b600686c08167 0x18ac2b68b590151)))))) (q (q (q (q (q (w 0xcdc07682f90c32 0x220c3e5879310e2 0x19c059884d1056 0xd401c85f50bfa) (w 0xec33e86830002 0x27c201ac0010bf6 0x2df4334403988fe 0x7cc01d4067813a)) (q (w 0xa2c181821c813b 0xbfc1c481b114fa 0xbe4598889302a2 0xdec01980170662) (w 0x27438c80090016 0x19e41a980670006 0x143c0d985f503fa 0x27407685950076))) (q (q (w 0xe2f281b30cf2 0xc2fe81530029 0x132404f40338c1e 0x19e26084c709fa) (w 0x19e40d980cf15e6 0x9bc40d80970142 0xec2fa866b09c6 0xa44868076812f)) (q (w 0xcc04b85f509c6 0x61403340298006 0x19e40d9811b030e 0x17d401480338076) (w 0x52014c001006a 0xc2fe81530bca 0xa42f28882802b 0xe00080350006)))) (q (q (q (w 0x313415482f1011d 0x2134438882b102e 0x17943e587930eb6 0x562fa80150066) (w 0x17f44ea85e501d9 0x19c00a800280cf 0x17ec00080350052 0x17f414240038002)) (q (w 0x2b200ac0030002 0x1f3c3cb875f0b7e 0x22042e388731102 0x242c440402982ce) (w 0x221c3418035866e 0xec33e8015105a 0xa444340158006 0xde404e882d1032))) (q (q (w 0x17f42f289f906ea 0x17d4019884f0cf2 0x17ec00180150002 0x23d41e440018002) (w 0x16c01b85f50c62 0x13f2001c03b0002 0x20a441585af1862 0x287c02d85eb0bea)) (q (w 0x24b200ac001006e 0x2fa459140298a8e 0x18045798003002a 0xdc31885eb12c6) (w 0xec000805b0bea 0x180401b85f5023a 0xec340805b0bfe 0x5ac16540018002))))) (q (q (q (q (w 0x18c255400382da 0x18c40fa888a802b 0x207418487f1018a 0x22744424033860a) (w 0x222c43686890077 0x19e01986470c62 0xbf415380b90579 0x1244247884480ef)) (q (w 0x25e53484aa811f 0xa9c45683410d59 0x2763178ad10582 0x21aa050c2a1119d) (w 0xe541e840a9938a 0x2ce0f488d8815b 0x30a05cc6311115 0x23ec41340c38b82))) (q (q (w 0x41626584c081db 0x2812085c361101d 0xed4420411b890e 0x4860e18844823b) (w 0x4be42f85b510b1 0x30f2098c7951115 0x23a0a8ca210cba 0x31520a9ca690002)) (q (w 0xcd41fd4161876a 0x596210859882c7 0x14e42a0815d032d 0x5b652e808902bb) (w 0x87c05b81af1839 0xa8c0d883190576 0xb441a986dd0662 0x18b417e82ba82df)))) (q (q (q (w 0x12642a9862e830f 0x13542c38ae88337 0x6ae1da89808347 0x6b62fa8547048d) (w 0x9c20d8c259042d 0xb843b8418f831e 0x1d24337835306c2 0x3400580090eaa)) (q (w 0x6b42a287ac8387 0x43de84910c5e 0x2400b81c31756 0x70c5d5800d0016) (w 0x2e2d6883a8013 0xdfa006c3b50fbd 0x285c3fc40178116 0x70e1bc8008835b))) (q (q (w 0x73e40e89b91019 0x220eac5fb0011 0x75e1bb83790bfe 0x137a0ecc52310bd) (w 0x7be29f853d0912 0x7ce2f785ed0011 0x22010c14f0041 0x20604080850106)) (q (w 0x131c26083df09c1 0x17dc2fc80088107 0x7040d88c46810b 0x7062a7849c8363) (w 0x220fac23b0655 0x17fc33c837506e6 0x806568869a83fb 0xcac192818506fd))))))) (q (q (q (q (q (q (w 0x81e15a84ac830b 0x1aba10ec36d0451 0x5a111c697075e 0x2efc30840178112) (w 0x6040bf82e08453 0xb040a78af68457 0xbf4003855d00ee 0x18b4010422d818a)) (q (w 0x170c11684ab167e 0x272010c0c505fa 0xaf422283b10c5a 0x15144ca8563162a) (w 0x2bda04ec2f5037a 0x1c16082a70682 0x22116cb15057a 0x14e2118c5e70bd2))) (q (q (w 0x28a211ac61d0c36 0x60c07b42378026 0x274207bc9e705c2 0x151c07b883102a6) (w 0xc0c5da40f790fe 0x4c2f180f68477 0x15e41f281f30bde 0x78207bc57f03d2)) (q (w 0x5ba0f0c1e90afe 0x4f4430416f85c6 0x279c0b78830827b 0x15fc2bc814b069e) (w 0x784182888903d2 0x125c09e40f781ee 0x3c40c18853097a 0x33c2bc83bf03e6)))) (q (q (q (w 0x178c0f480f705c2 0x275400440f78afe 0x150a09ec5fb0bfa 0x14a421c416f89ae) (w 0x89437586ef00f2 0x1de403c418388c6 0xa8c41840798f5e 0x2d605a808083c3)) (q (w 0x70a11fc35b1045 0x70e2f889470be6 0x91e04480870c19 0x20d2125c10905bd) (w 0x604228425392f2 0x9a61b0838884cf 0x722135c3750011 0x11b430483f9010e))) (q (q (w 0x2fa4327886a8393 0x421581c884df 0x9c60a8866e8393 0x13544f4827780ce) (w 0x4032812d01ea 0x16c2c18081087a 0x3cc182821a81eb 0x132c46c84c1008e)) (q (w 0x2040f1858301ea 0x115c43540f380b6 0xb3c04380f304de 0x20421e860904fe) (w 0x18c42c1800100ca 0x21c30440f380b6 0x16c00081c50112 0x18240448a3881eb))))) (q (q (q (q (w 0x160c0e4800100ca 0x324058412d80b6 0x19409681eb07b2 0x402d80f301ea) (w 0x44044813681e7 0x245d383fe8023 0x392008c00f0022 0x32c1cb40e58c62)) (q (w 0x39426584c10197 0x1fc2079c0f300b6 0xbdc37940f58c46 0x3d41e489d7018a) (w 0x19431880f301d6 0x21b2079c05b0002 0x160c000806709aa 0x3ac06440f580b6))) (q (q (w 0x3d402d800100ca 0x4b6349885281eb 0x54433787f10cbe 0x8dc12f81c6826f) (w 0xc140f48ac31252 0x19407a8047026e 0x3d602d85830002 0x191c09bc4cb0419)) (q (w 0x3d42c186310c42 0x3cc000806500b6 0x2ecc09b84be838b 0x403286310022) (w 0x78c0f3801180b6 0x4de02d80f501d6 0x132c26080cb0199 0x1302065c05b01ca)))) (q (q (q (w 0x4032864103fe 0x86c0658013087a 0x4dc02d80f50b06 0x4dc0d74013808e) (w 0x4032829b0482 0x71410580f30532 0x4c14c80110026 0x16c07a80eb01e6)) (q (w 0x4602d80f5152a 0x21b4408889f1049 0x9da009c00100ca 0x4032801309b2) (w 0x3ac008805b0b06 0x18c4441401180b6 0x22145c2866e8027 0x29e4066c8170197))) (q (q (w 0x39447a886681cb 0x19242fa8c8a81cb 0x205c06580f38026 0x216c0328c528197) (w 0x220c253850300cb 0x2f7441e83b50c62 0x394065830714ee 0x32e10780f3110a)) (q (w 0x32c44189fb00c9 0x4a032c0f3110a 0x1fc42d40cb8a06 0x4a03fc0650196) (w 0x246a009c07f126e 0x148c155407f8992 0xdd41b981d48197 0x752079c96301cb)))))) (q (q (q (q (q (w 0x222a07ac5fd06f2 0x4c3f5413782b2 0x149406f897a82b3 0x6be2488a9e81bf) (w 0x71644581370cdd 0x71e3f18b170fdd 0x202007c00f027d 0x3bc040413b8276)) (q (w 0x20609a808081df 0x592033c00100cd 0x151411441358a9a 0x5961728268827f) (w 0x15842af81b70445 0x1b7c0ee41c9919a 0x2bdc127801883ab 0x19f409e41e7961a))) (q (q (w 0x3b61df80ec827b 0x7ae314862d0491 0x7fe15380bf0579 0x1da2105c2b50c5d) (w 0x158c5e5872104ae 0x2c4a106c2fb1492 0xb0457b862b04ae 0x83e17d8725057a)) (q (w 0x94415c81b50031 0x2b4457b401984ae 0x1d043d787790032 0xec41da81ff03d6) (w 0x152c0f38ad88033 0x83c06280190ac2 0x1ebc3bc820d076a 0x6617d81ff0e82)))) (q (q (q (w 0x6d63188a3f105d 0x79e3188937105d 0x8f426a84890a71 0x1364323420d8d12) (w 0x1a242bd820d060e 0x16c07584ff104a 0x18c441785031046 0x6d60f381b51012)) (q (w 0x19e41bc85f10e31 0x26b20f3c8090be6 0x1de44b8896f005e 0x836414882b0f5e) (w 0x14041c78afb0135 0x2bc43ee81410602 0x14fc29c818b09ae 0x11a42d2820d09fe))) (q (q (w 0xde438c845b0bfe 0x1de433c835301ea 0x209440487410f5e 0x20ac00088230962) (w 0x7b40da882d03ce 0xa9c34c418b9012 0x79e35783c11896 0x170c19f81bf15b5)) (q (w 0x72405f84aa83db 0x79c02a85c1076e 0x2b442cb8101111e 0x1de40f3c1ed14ea) (w 0x2f6c41887410f5e 0x20b441582f90962 0x31a2106c1b50316 0x76c47c420f968a))))) (q (q (q (q (w 0x1ebc03c83830dbe 0x18bc15385970e82 0x236c2a2810115a2 0x62c418848f0a8a) (w 0xec406387b880f3 0x223c222809d03fe 0x15140e989950ac6 0x1d043d787791556)) (q (w 0x151446d810103ee 0x62c41882f900f2 0x6203cc1b5105a 0x111406384a5126e) (w 0xb0456c8b130ac6 0x2bdc59e84a68447 0x2f6c0ff8ad10032 0x88c1a1833f0682))) (q (q (w 0x1ebc3bc87f31556 0x2aa200cc4b10e82 0x148c40f88230912 0x151c54c88d30c66) (w 0x7ba111c8311052 0x19bc28781610fa2 0x148c15a88230956 0x2f6c3198a9912da)) (q (w 0xefc2a3822b0446 0x15e4414814b0e32 0x7a42f1857f0bde 0x183c25888250032) (w 0x62c418820d05f2 0x209c40481b5105a 0xf4c25e401980f2 0x170c0dd8a5480f3)))) (q (q (q (w 0x5863388a1c8297 0x19e20ddca7f0fb9 0x83630085ff0c16 0x209c111c54d119d) (w 0x208c0e185eb13ae 0x155406842298002 0x133446783c10fba 0xb2c51d818108a2)) (q (w 0x20244eb838706f6 0x208c3a087af0ef2 0x34617c83530002 0xa941538505114d) (w 0xf0c24888cf1286 0x209c3ee854d1332 0x2a34068820d1772 0x1de4114882b08ce))) (q (q (w 0x208c41487410f5e 0x6cc34e881f0002 0x124412140d18cfa 0x83600088230367) (w 0x1f244108a0d01a1 0x83416183790316 0x18c4416867d0cf2 0x2b42068c8290a8e)) (q (w 0x258a0c5c1b703d6 0x9c441840f581ea 0x140c411800103d7 0x83416181b4841b) (w 0x20bc49b8631105e 0x140c52141b58c62 0x83600086831046 0x1ebc3bc8a811999)))))))) (q (q (q (q (q (q (q (w 0x32b453a866f0e82 0x8a410688308453 0x83641088250032 0x2094404813d01a1) (w 0x123c17c81e68453 0x79c343882a83cf 0x1d043d787790032 0x20c441281b5105a)) (q (w 0x83441780198452 0xb0c0f541e79042 0x10942a388290bea 0x295c57c41eb9042) (w 0x2c62106c96f094e 0x7ac0f342298ab6 0x79c44c882483cf 0x3b607684be83cf))) (q (q (w 0x7ae41284c903ce 0x8de0da86490c65 0x15145ed893d0031 0x7ac41081e7104e) (w 0x3f200cc237105e 0x61c0dd40fd8a52 0x12ac2578bdb029e 0xed4063882d1012)) (q (w 0x53e0da8019103e 0xbac1508ad3095d 0x53c41241bb818e 0x6440f83b50376) (w 0xf20a7c1b5105a 0x110425783fd018a 0x290435386ad088e 0x24b40de81bf036e)))) (q (q (q (w 0xf61da86290ac6 0x10fc0e48a490c95 0x158a0ddc057088e 0x1ab458681e78416) (w 0x209c2f1882a83d7 0x159c41485450b86 0xed40df860511a6 0x6ec0f58019103e)) (q (w 0x129c57584ab017e 0x207c0a783b5007a 0x1d043d787790032 0x53e0d4866c8033) (w 0x1ab406181bf0acd 0x7ae14d8b668353 0x212a105c50312e5 0x83c43742378b6a))) (q (q (w 0x83e2da85cb0f8e 0x9e211ec5b510dd 0x3c40f942418272 0x4bc1208bc88493) (w 0x19bc4dc8c7f06a6 0x17ac09881f30b6a 0xfb2120c6490f0a 0x90411b80f10aee)) (q (w 0x1e142f5813103e6 0x3c4263424f8c92 0x1e140f98241046e 0x29343374237849e) (w 0x8dc3c285eb0262 0x8f611e82378c92 0x83a120c48916cd 0x274c11e8cb71232))))) (q (q (q (q (w 0x8dc02d420f846e 0x93c4fd812e849f 0x114c29c424f8c92 0xd943374251890e) (w 0x274c04c814f041e 0x662107c23d046e 0x17c400485031262 0x409786830be6)) (q (w 0x1e14324820f0262 0x8440b6412f98fe 0x122426a86270c8e 0x9ac33c41318b0e) (w 0x66634081fc82db 0x277a107c63110a1 0xed451b4211849e 0x211426a88330a06))) (q (q (w 0x83a11bc4cb0002 0x285c0da420f8996 0x93e06287e2847b 0x20ec3f489331029) (w 0x2114488885884af 0x9a63248bad0a06 0x2a12108c2111091 0x441d88350b5e)) (q (w 0x21ba135c4d501e6 0x9ac134892f04ae 0x1364335815306e2 0x132c4b180f30002) (w 0x20ca12bc4d50332 0x132c07982570422 0x20f2079c4d50332 0x3cc4268871135e)))) (q (q (q (w 0x17c40cc84d50996 0x258c1ba83730012 0x83c318849281e7 0x3ce0cc80f309aa) (w 0x54c07985450485 0x1f9a107c4cb0cd6 0x1364107883915fe 0x2c8c4a5420f89aa)) (q (w 0x17c45f489d3036a 0x2407a80f309aa 0x258c107837706f2 0x1d944cf420f8c62) (w 0x6d410784d90fc2 0x22e2107c4cb01e6 0x1fba108c9d706a6 0x3425385030c62))) (q (q (w 0x135426c80010fc6 0x3633584cb02a6 0x202c407820b0f49 0x19ac0a980010c6a) (w 0x132c11b88508417 0x341748210846f 0x132c318820b046e 0x75c079896309aa)) (q (w 0x30b2006c20f12c6 0x60436a40f38512 0x3d42fa837b12ee 0x258c144800d0d02) (w 0x23d40a984da81eb 0x3d40da82a30cd6 0x30dc4f9899a8417 0x18d43d2885110fa)))))) (q (q (q (q (q (w 0x23d4340808d0c62 0x14f427f863117d2 0x17fc004818106f2 0x1a0407a820b0bd6) (w 0x258c1448353001a 0x57444e8012811b 0x25dc004847f0be2 0xa24046819906ea)) (q (w 0x4e006868112c6 0x4bc0c089c30a79 0x1a042f885e50012 0x99a046c289001a) (w 0x227432240f58112 0x3d400485fb025e 0x1a0433c8289011a 0x2364bb8013001a))) (q (q (w 0x17fc4b180f50011 0x1a0404685eb0c02 0x6d2006c013001a 0x7f2009ca6d006e) (w 0x2aec35c408d8cfa 0x161449440f581fa 0xdc30f81b48333 0x178c00841fd938a)) (q (w 0x4c4e2817d03fa 0x130a009c4cb138a 0x34c44840ef81de 0x9441dd40d381ae) (w 0x1140d1841d073e 0x1224344858709aa 0x35e0878540808b 0x1a24323848915da)))) (q (q (q (w 0x5f602284d50b0e 0x23041cf80d70345 0x1a2432380450912 0x35e0be84d50b0e) (w 0x23b4087818d0345 0x161c344864701ae 0x1160be804509aa 0x11403484551409)) (q (w 0x161c344848902fa 0xdbc1b68008808b 0x18c411c40d7864a 0x183c01d410f808a) (w 0x1364132403b8172 0x197c4c040b9821e 0x5f643b810f100e 0x99418387331039))) (q (q (w 0x191c08786311116 0x2e40be81bd0af6 0x201c01d88850d12 0x32c085403b90da) (w 0x1f6205cc66d0cde 0xb840f88009099a 0x2bdc25340cb81d2 0x22ca087c62d054a)) (q (w 0xc0c013417d8a96 0x636075805a804f 0x1dac39885490401 0x1d320d1c2a30c5e) (w 0x1b3c373812b034e 0x1bc036804b0346 0x68e151862f1646 0x68c05f8559057d))))) (q (q (q (q (w 0xcec2818b230c5e 0xbac3d541a38546 0x12843db82bb14fe 0x2cc43d181a3091e) (w 0x68e3df833b0546 0x1e9c075865b0f55 0xcec15182bf037a 0x1920fec05b0126)) (q (w 0x1e9a032c281121a 0x3143d18065142e 0x68c3e7805b03fa 0x239c28187bf0f76) (w 0x227455a815880cb 0x71a0acc2a30676 0x19240d688550502 0x178c02d41a38676))) (q (q (w 0xa8c55a8b170346 0x226c0ac812f0676 0x68e039812a82b3 0xce2c480330c8d) (w 0x22420d6cb1710c1 0x4ba0e3c7970ebe 0xd20fecb230bca 0x2ae201ac1fd02b2)) (q (w 0xa8c18d874d04ea 0x2c5c42d42018676 0x83e55c8a2c8417 0x23ba108c07306b2) (w 0x294108812b09d2 0x1bac10589fd0402 0x95435186b50da2 0x237446a82bb0672)))) (q (q (q (w 0x1944223803505f2 0xa8c00081fd1646 0x69a01ac0650676 0x5c451689050346) (w 0x128405f862f0256 0xcec3288b230546 0x1bac11385030132 0x2b4435186b50da2)) (q (w 0x6c03282a31502 0x19440a68b23088e 0x165419d82bf0676 0x12841518b23025e) (w 0xa8c19d82bf0ca2 0x45c26b80488133 0x22f431740498226 0xcec3288b230ab2))) (q (q (w 0x83a089c2a30132 0x2ac095807302e2 0x1b441518959044e 0x7435a86eb0d46) (w 0xcec328844700ca 0x13a404c8b2304aa 0x67c0a285590c5e 0xa8c1ad8a2d120a)) (q (w 0x2c8c19d86510132 0x222417c8112803b 0x7601a8159003a 0xd602d858300cd) (w 0x21b401d86890065 0x1fc4265812c8067 0x77c44282810066 0xec32f886d0c62))))))) (q (q (q (q (q (q (w 0x135401a81ac8067 0x21b4318888b0686 0x1f2a019c0330076 0x18c43e74035955a) (w 0xd0c17a86428077 0x19e31887d280cb 0x1f4a039c4ff0cd1 0x190a032c63100ca)) (q (w 0x33c08140998686 0x19453187ce8157 0xb6401382e080cb 0x7a458087c4804f) (w 0x12c02780650f4e 0x1b4037804d00e2 0xb8418180aa8207 0x1e9c048809305b2))) (q (q (w 0xe3c1a9810300ca 0x24617c80950126 0xd4c1b08b890fad 0xbe404a8093071e) (w 0x5b2048c0910f56 0x1a0c049c5f30be2 0x1efc0488034812b 0x2ae0c985428123)) (q (w 0x190a01dc0910075 0xec3e9834305ca 0x1943d380eb0f56 0x1f2a081c0910f9e) (w 0xfd43e9411387ea 0x162431881178f96 0x3426587d70c8e 0x1f1403287a70f7e)))) (q (q (q (w 0x1c4025804f0206 0x1f3c036806f009a 0x45c3eb412d8122 0x1f1400686850d12) (w 0x1c4025804f0206 0x1f3c036806f009a 0x45e3df812d0122 0x19c08b82e30131)) (q (w 0x1f5a033c0910f9e 0x2443e7800d15fa 0x44a04cc0670f6e 0x1eac18286470d12) (w 0x1f1403287a70132 0x1c4025804f0206 0x1f4c036806f009a 0x1f3c00687d70076))) (q (q (w 0x162401a403b8122 0x2443e780650f4e 0x26143d940358076 0x1f5c291803509aa) (w 0x1edc04887cf001a 0x13c08187c500ce 0x1bc02680710096 0x16a01ac7bf00da)) (q (w 0x1eec04887cf0206 0x4143464035806a 0x18c426980e70c8e 0x2e401b80c88077) (w 0x17dc004803b0097 0x214201dc0330bc6 0x227442f881b15fa 0x160c184803a809b))))) (q (q (q (q (w 0xee07585f50bf2 0xd0c05a80b70575 0xdc62189d710d6 0x462027cb4d0292) (w 0xa7c4d940658152 0xd0c0f181b10572 0xdc02789d710d6 0x11c0a485f900ca)) (q (w 0x18c40668583152a 0x2e7a027c0eb0bea 0x5fc0f184510c76 0x13c2658105169a) (w 0x2a5400480470bc6 0x17e42c183e507ce 0x283c40d40678076 0x1b60da815102b2))) (q (q (w 0x33403680370099 0xec03385e30066 0xee31885f501d6 0x3ac2fa804b0065) (w 0x13c4d0825a8097 0x12fc26584d300ca 0x3342fb80090096 0x3ac2fc803b0bc6)) (q (w 0x214201dc6310bea 0x18c442e404b83b2 0x22406b8184809b 0x151465b404f810e) (w 0xb6258802c80cb 0xc444c8a6f0ef9 0x1e04032878b0056 0x20b2015c787005a)))) (q (q (q (w 0x321c4df402d9892 0x112032cabf0063 0xd435640678502 0x1be01a86ae80db) (w 0x1a8a02cc03500b1 0xd43594071806a 0xd435240918056 0xac35c40998056)) (q (w 0xd435e40b7806a 0xd444740b98056 0xac45640cd8056 0x40e015869a81cf) (w 0x1a7a082c02b0d2d 0xac35041138056 0x46601588cc822f 0x29aa096c02b1481))) (q (q (w 0xd41c1412f8056 0xac01a8062828b 0x5260158b0c80c7 0x48e01580350245) (w 0x5b601a802b06cd 0x5c601a802b0a5d 0x18601a802b00c1 0xba0c9c0350ba1)) (q (w 0x8a017c0350056 0xd404d40238056 0xd4390409b8056 0x69e01a878c8347) (w 0x2f20d6c02b089d 0xe6205ec0350056 0x520d8c02b006a 0x2bda00ac0350056)))))) (q (q (q (q (q (w 0x8b20ecc02b006a 0x2720efc0350056 0x223204ec02b006a 0x30a0f1c02b006a) (w 0xd401040c3806a 0xd40b140218056 0xac01a818282c7 0xd401581c88307)) (q (w 0xd4015820c8393 0xac01a80f483fb 0x6a601a81a881eb 0x34e015803501a5) (w 0x6ee01580350375 0xf601580350079 0xae01a802b021d 0x1b201ac035038d))) (q (q (w 0x39434e410f81ce 0x71e47b887681cb 0x2d2100c0b71561 0x176433440b585aa) (w 0x2e446f81da8417 0x18c449b885e841b 0x84648b880e841f 0x216c1408aff0fc5)) (q (w 0x34019885f07ea 0x4c2113c20f0152 0x12c411388351206 0x216c34482810ad2) (w 0x34019885f07ea 0x842098c20f0152 0x21140098647060a 0x216c2c486890262)))) (q (q (q (w 0x34019885f07ea 0x842009c20f0152 0x2a4006803301d6 0x1340098857041e) (w 0x18d402640138c6a 0x4c4b487f8809b 0x2a6026885910be 0x215c02281ab1069)) (q (w 0x215444e885b0bc6 0x217c05480130ff2 0x8fc3374013809a 0x86412f821a809b) (w 0x4c60e081a68153 0x43a08bc11703a9 0x332087c0bf018e 0x3443541a78db2))) (q (q (w 0x6ae44c805a801b 0x16601f80590e1d 0x15140e0c8cf0025 0x206c150887500b6) (w 0x334550806e83ab 0x14a4293833f0682 0xa4c48986ab02ca 0x4dc01885e31106)) (q (w 0x6f411e80370026 0x206c3b182a105ce 0xc60ea800d1116 0xa840088c870381) (w 0x75401888050076 0xdc11e40119036 0xc6008818d100a 0x124408e8aeb0fdd))))) (q (q (q (q (w 0x29e401dc0310026 0x222c43a805f10a2 0x3401880131082 0x4de00880eb0022) (w 0x4dc43e8c7900c9 0x43c17a83ac80cb 0x158c1d5814b0a96 0x4743b188831542)) (q (w 0x21d208ec841100a 0x214402589850bc6 0xc4420800d1116 0x31e408e8a7900ca) (w 0x46008803b026e 0x3400989b91115 0x34604403190a2 0x272018c031006e))) (q (q (w 0x1e4455083b1021e 0x21d456888e10077 0x6ac00984910ec6 0x31e444188050062) (w 0xc40088a950022 0x19600681c48097 0xa8c417898d0175 0x3ac43a87d91376)) (q (w 0x4c248804b00ca 0x4401884cf0356 0x24f440d403190d6 0x21d42a28045060a) (w 0x191c02d80130922 0x4434484d50b0e 0x29ca025c86b0062 0x19c0228a9501d6)))) (q (q (q (w 0x44018804b10d6 0x5640da400d801a 0xc649e88108023 0x11605281430251) (w 0x4401b89fb0025 0xde034811a8023 0x3ba025c0a30595 0xf7c2be896b136e)) (q (w 0x196037853680b7 0x216202dc4c900b5 0x19e2d585cf0052 0xa94073834900d9) (w 0x3144c780770582 0x8a4317406985fa 0xbf425484ab0566 0x6840734077818a))) (q (q (w 0x1b403b82bb1582 0x142428382fd0b8e 0x12ac1d880c50952 0x4c42e80c50e96) (w 0x1dc1d8806880ef 0x12a428485070e96 0x4c42e80c50956 0x18bc2ac864e80d3)) (q (w 0xd7c001838a80ef 0x3ae0bc897a8177 0x38c14a86e50d95 0x2bc08986d681df) (w 0x1c4c0ce80dd028e 0x66c4ee84bb0cb6 0x17940e18859101e 0x1b743a5879910c2))))))))) (q (q (q (q (q (q (q (q (w 0xbe415183310576 0x7442f801310ba 0x12d44e840af9046 0x215c42c84bb0a9a) (w 0x70c2f585e5101e 0x217c009885d05f2 0x2182089c823003a 0x1360578113009a)) (q (w 0x217c32d81c3101d 0x7442f40af803a 0x3ec07741138386 0xe245ac81f90146) (w 0xaec4ee84bb129e 0xd5402680bb0dba 0xbe40578113101e 0xa8c188801310ba))) (q (q (w 0x2182026c85b0662 0x84a026c04d1362 0x1b44038809108e6 0x294136868b0256) (w 0xc644c3819f02d2 0xe244a786dd0e96 0xa8c15d8147009a 0x4c42e82f90716)) (q (w 0x674106404d8662 0x218434e8854814b 0x217c0268353047e 0x253200ec311003a) (w 0x236c052404d8cfa 0x211442b85450ada 0x93c1818b8d13d6 0x2172052c2c30ff2)))) (q (q (q (w 0x5b2057c01305f2 0x9141da818b12b6 0x3be3a584ff0a32 0x217a089c49b0c5d) (w 0x51c032411b913a 0xaec05d843701f6 0xa8419782ed0716 0x72436940658f52)) (q (w 0x2ec07d80a30322 0x1ea4150838b0576 0x1c6c25080768147 0x2174178893700f6) (w 0x1de1a182a10026 0x7f40f581cd0ff1 0x14e427f85190cc6 0x2114047812109ae))) (q (q (w 0x1ea44a780cf11e2 0xbc4161874b0912 0x1a1c150801310ba 0x208c04a886106c2) (w 0x1cc253407b803a 0xf044a7803d00ca 0x1ec41a8067076a 0x1a1c04a886106c2)) (q (w 0x74411807710be 0x2174178885b0e96 0x2182032c2a10026 0x203c42d81c30cde) (w 0x2764255407380ca 0x3340ae812f0992 0x1de3a5845b0906 0xed40778b33167d))))) (q (q (q (q (w 0x1a1c009885d00ce 0x13240ae406790b6 0x19c41a807b8912 0x1dc3de85e910b2) (w 0x1c3f1836506c6 0x21840398a7f049e 0x19440786870386 0x7a442b406790b6)) (q (w 0x72c1df830f11f2 0x3c417084c705b6 0xd4c0098a7f00ce 0x19e032880f00e6) (w 0xec403680d30181 0x25143498b150886 0x1de3a587e3049e 0x1b408182a70781))) (q (q (w 0x2c5425584430762 0x1f440f9409592de 0x28dc41a885709fe 0x12f41d88ac5079a) (w 0x25405f80e10206 0x2dc364807701f2 0x23c53a8ad10172 0xd8c1b28067108a)) (q (w 0x70c430874b00e6 0x194407885b0d0e 0x158c0df819280cb 0x2c540c94067894e) (w 0x2bc0324073894a 0x1894255406590be 0x18bc15381d900ef 0x1b43b4818b025a)))) (q (q (q (w 0x193c28485070b96 0xd0c057874b126e 0x306485806580ca 0xe042df861300c9) (w 0x6a2060c0650182 0x185c05b8b2b00e6 0x1d2c1b1836502ee 0x21140328b27011e)) (q (w 0x13fc33485ab0702 0x34e19780c110be 0x34c070c67910c1 0x80430b40d386a6) (w 0xd941da83b702ee 0x16ac33c886106c6 0x217c1a9808f0cd2 0x25c41c0832f0182))) (q (q (w 0x34e422806501a6 0x281c10f88c910b1 0x194430823f064a 0x3be28c867906a6) (w 0x217c1a9832f01a6 0xd4c07740d38182 0x252077c0c110be 0x2b6c0db81bd014a)) (q (w 0x2960bb80b70172 0x2184085836306ca 0x3bc33486790b56 0x21141a9808f0e96) (w 0x34c060885f00ca 0x23c3a580a481df 0x77a052c065108a 0x3e662580c70aba)))))) (q (q (q (q (q (w 0x25bc52b802b0179 0x1da407c806700e6 0xbb421b81ed014a 0x42c1b18365047e) (w 0x21141a9808f0e96 0x34c060885f00ca 0x2bc1a980e101de 0x1bc59586168057)) (q (w 0x2940668b270702 0x23c3a581ed02ee 0x19442280af06a6 0x21841b283630216) (w 0x1132033c02b0cfa 0x1b1c066894514ae 0x170407c806f0326 0x23c3a5806703da))) (q (q (w 0x19240328845015e 0x21841b2836306c2 0x3aa015c02b0cfa 0xac08d406782ea) (w 0x2274032402b80ca 0x2cac2e0861080e7 0x7f2052c065108a 0x1d2c0f6819315a2)) (q (w 0x21145948073011e 0x217417c802b00ca 0x64a015c0a50026 0x12ac25380bf0376) (w 0xf61da803d15d6 0x23e43082c30421 0x1f8c12780ff1661 0xbe401580cf01d2)))) (q (q (q (w 0xf2052c01310ba 0x1d2c01ec2f903da 0x4c42e883500ca 0x31c3168a64815f) (w 0x2bc05ec2f90782 0x1cc009885d106a 0x18ac052866e80e7 0x203c039886111e2)) (q (w 0x132448e802b011e 0xaa047c02b00e6 0x215a039c0731132 0x1a2039c073011e) (w 0x29fc3f1824f030e 0xac026885f0686 0x2174032801d1046 0x94a034c0730026))) (q (q (w 0x19f442c8b830992 0xac3e6885f01ca 0x19400e882300e6 0x203c150801310ba) (w 0x1f2426287a8811f 0x39434e85cd06a6 0x23c3f184cd0236 0xac3078069101e)) (q (w 0x19400e882300e6 0x1f8c2668a2280cb 0x194300802b011e 0x2e7434a406980e6) (w 0x19403483710e46 0xac00e882300e6 0x4e42a801310ba 0x18ba00ec2a70205))))) (q (q (q (q (w 0x15140db802b825a 0x19612a83c100da 0x12a034c6291635 0x20438f404b814e) (w 0xb844f4810d016a 0x131c1f289e7146a 0x1e72039c0e9147a 0x2060fb830f1992)) (q (w 0x158c082839511f5 0xbe45c781bf054e 0xa9c089408f8a8a 0xbe459040a5828a) (w 0x61423680d6814f 0x2222057c8b70b52 0x6d441640338066 0x107c1d38458816b))) (q (q (w 0x34e0d382248183 0x3631880110019 0x20f2000c0010025 0x34434400b8016) (w 0x38600686328023 0x15a415081311435 0x15242a581b081d7 0x3ee006859281df)) (q (w 0x1fb207fc00d10e5 0x34427410b801a 0x44e006883e821b 0x206208dc00d1101) (w 0x3443d411d801a 0x4ae006875e8243 0xc3a097c00d1005 0x343b64131801a)))) (q (q (q (w 0x50e0068c0a826f 0x331a0a3c00d14f5 0x34101414b801a 0x576006841082b3) (w 0x29820b2c00d03dd 0x3401a4169801a 0x20e0068082806b 0x2fea016c00d0059)) (q (w 0x340404175801a 0x3a418182dc801b 0x2a45b289ea8103 0x4a054c1e90332) (w 0x13d4009418589f2 0x10c2c280a8830f 0x2a60c08ba28087 0x3fa0c6c2f90065))) (q (q (w 0x2424095419985f2 0xe626b80388337 0x43a0cfc01f03b1 0xbe40f6401b8036) (w 0x68600f81de821f 0x3ba0d3c4430375 0x10b400940ef8c56 0x6c621980128357)) (q (w 0x4a0dac4290025 0x143c00941bb8862 0x71628980128383 0x4a09cc1390025) (w 0x145400941338266 0x4ee09d80128393 0x3a009c4f70025 0x7c01d400f89c6))))))) (q (q (q (q (q (q (w 0xee02981a6803f 0xdf2029c62901dd 0x19a400982db0642 0x120c29f81950e6a) (w 0x1852077c1c10012 0x46a0cac6130882 0x48a0d3c1210b5a 0x48e31784ef055e)) (q (w 0x48e091842309d5 0x1b42ae812d0955 0xbdc1e0898f000e 0xbb419241cd818a) (w 0x75621b8a4b043e 0x24f2069c27501a5 0x766248811d02d2 0x2a4a0efc1b70e35))) (q (q (w 0x77c01541ed8746 0xf04150812b00da 0x16e43438669065e 0x5a40d381c10b6e) (w 0x16ac0ba82a102b2 0x4840ec811d0022 0x5760ae84a68057 0x70424884ff00b6)) (q (w 0x13fc03d815c83bf 0x29fc0e084910d0e 0x5640e181df048e 0x13ba0f7c02b0022) (w 0xac0a58ae3023e 0x7e409180b483f3 0x16dc2dc80330a46 0x5a40e181c10a32)))) (q (q (q (w 0x44090812b02b2 0x43424784ff0056 0x70c0ac412383de 0x3a403d41ef8056) (w 0x22fa03dc08900fe 0xd9401a80d30846 0xa9c152867506c6 0x91422d862f0f32)) (q (w 0x42a03fc54d0922 0x12440898a7f0d86 0x148c086868700f6 0xcc0e0851900fe) (w 0x56407f812103de 0x17b4008802b0246 0x444125407b8246 0x1fe29f85391746))) (q (q (w 0xa74043828903e2 0x1a1c03d86690056 0x1a52091c5ab0022 0x2429f817f0302) (w 0x17b401581230532 0x48e008868700f6 0x7cc2ba822b0a7d 0x1a1c01581230c4e)) (q (w 0x48e2d5807b0022 0xb840f881890011 0x124002810a8303 0x15a409b81e905a2) (w 0xb8c4c5812e800b 0x62655a810a8093 0xb7402481ef8606 0x12240898181000a))))) (q (q (q (q (w 0xa8c0f740058546 0x12407989ea8093 0x1243bf812e8093 0x57c05a82a3000a) (w 0x1ac176815502b6 0xac1978123090e 0x4434386690bda 0x11a002c5ab00f6)) (q (w 0x15fc10a82170606 0x285c09781370482 0xd2c1318261016a 0x19a40158569000a) (w 0x1ec2d580110d0e 0x41c0b7400582b2 0x1a1c17082d90262 0xa6413d80478912))) (q (q (w 0xa1c02340498512 0x1a1c14480490482 0xbb450b80b4808f 0x1a1c09780fb006e) (w 0x2d41518ab48093 0x2044b6810c81e7 0x2d415180f30216 0x121c03f40818a9a)) (q (w 0xcbc04082ed0296 0x16ac34380870cd2 0x484023804903ca 0x1ec343866901fe) (w 0xac00881590b56 0x70c3064049800a 0x140ac80490056 0x17e02f81128093)))) (q (q (q (w 0x29fc26b80ef021a 0x14e45d181090222 0x70c01986870a7e 0x124241808b0112) (w 0x16ac0ac86870cd2 0x3fc03d802b0022 0x4ec0094005800a 0x316c4e582da8057)) (q (w 0x13fc59781c08093 0x1fe0e0818680f7 0x1e62040ca2507b9 0x140d340878a46) (w 0x2260998184800b 0x4a045c1bb030d 0xa408940ef8266 0x277a014c0050242))) (q (q (w 0x3ce0898595000a 0x4bc2ca80051329 0x1a1c079848903d6 0x35a079c5190bb6) (w 0x12242f6862704b2 0x124427f815d0afa 0x145c17680ff0382 0x41e28c85db0d0e)) (q (w 0x5a4083893d0239 0x3cc0e084910b2a 0x16540b4862e820f 0x41c0e08491005a) (w 0x77c043810c805b 0x2d407980ff0382 0x44a016c02d020e 0x5240f3408793be)))))) (q (q (q (q (q (w 0x12ac625806d017e 0x17043ab80010922 0xbbc43b40f38b86 0x4264d88820820f) (w 0x3a088c9a910d9 0x3e117825d009e 0x2802027c9b9108d 0x210c42983c50a42)) (q (w 0xd6c41541239576 0x2d241c54137910a 0x566620886c82ab 0x61a0adc0d31191) (w 0x3c1928017086a 0x3e03582ed045e 0x8c200bc3030085 0x6ac0c280438272))) (q (q (w 0x57e099832682bb 0x2ada0b7cad10149 0x4943d8418186ae 0x76152801c824b) (w 0x19bc02e817902b5 0x24b441d405d8cda 0x6fc0db870500ba 0xad4532415b8ac2)) (q (w 0x18bc00588d302f3 0x5ec085400b82b6 0x2c06d819282b7 0x18140c5895b02da) (w 0x21e43ad83b50a8e 0xc4432482f9107a 0x2e2a3800a81b7 0x221406d849110f2)))) (q (q (q (w 0x6dc02e40db8622 0x61a0bdc561037e 0x14606d81c100a2 0xc4402884910015) (w 0xfc517400b8162 0x1bc2cb80cc80a3 0xf40d780fd1576 0x1d5c32480bd021e)) (q (w 0x2c06d883b10fe 0xa637c800b8052 0xa405889790d51 0x5ac4bd40298016) (w 0xc06640b18a4a 0x7441c7847502c6 0xaa41498a2f0ef6 0x19ba001c2f113ba))) (q (q (w 0xa443f80db9792 0x57c035400b8016 0x1c44285843705da 0x25c44dc8c4b0122) (w 0x19244268bdd1616 0x2c4457587ea8053 0x6bc23d897d077e 0x19b20afc3b50922)) (q (w 0x264387815f02e2 0x2abc336415f8962 0x20f41da802902be 0xd9463a8363140e) (w 0x314c005866f06a6 0xac09981f48053 0x6ac0d882ed00d6 0x185a015c1c100fe))))) (q (q (q (q (w 0x291a0afc03f0136 0x30c0af416b8922 0x61609c801282bf 0x69e2fc85f70012) (w 0x16430a41ab8382 0x6b404d85c300b3 0x6c606181ac835f 0x74653a8c4b016e)) (q (w 0x2dc04d80c30c25 0x5ac3368c4b0a4e 0xac0efc49111ae 0x7420f2ca07076a) (w 0x1a520e8c3b5091e 0x24065813101e2 0x32e2fc85f70092 0xec40af801d0781))) (q (q (w 0x77c0b582f90e1e 0x149c05c8099016e 0xac33681e511ae 0xd4c1b28363140e) (w 0xd6c014800b0032 0x2c40c840298cde 0x1b5c46982b70716 0x6a405f80710292)) (q (w 0x5ac0c6810f0d26 0x312c4d788770356 0x1d9c0a98853012e 0x2ea058c65f1086) (w 0x52407188d3056e 0xa840d48aeb0d6e 0x2074178804b0f52 0x312c53284b10ece)))) (q (q (q (w 0x3c653f87f08177 0x124405d81df95d6 0x299205dc1ab02d6 0x1b40ce812d0036) (w 0x170446983c3017a 0x151447d88f70b86 0x210c3b38877020e 0x2ec05841e5910a)) (q (w 0xe42058c65f1086 0x1b5c4698191056e 0x48c03881490136 0x43c34981a9017e) (w 0x19c0d5816b031a 0x54c42980971896 0x2c432f88430ece 0x6740de81dc80e3))) (q (q (w 0x52407188d3059a 0x2bac05f86b70d7e 0xd741af82a10352 0x12c43b3881d05e2) (w 0x12440ef8c4b14ca 0x2c403881ab02d6 0x210c00581e50ad2 0x1c6014865f110a)) (q (w 0x210c3b386490079 0x48c04d403d910a 0xf40b587a1024a 0x22143b381531896) (w 0x238a04dc8310cbe 0x20c453f81e10662 0x33205dc81d0163 0x58c139847501aa)))))))) (q (q (q (q (q (q (w 0xc7c4be84770fe2 0x47c1df84cd0636 0x70400984c70982 0x33c4ee82a90ece) (w 0x2c9206ac2f10976 0x15240a481170186 0x312c0be862f0096 0x5ac248800314ca)) (q (w 0xbc415489dd01aa 0x15a404d80bb0ece 0x20c432f88851086 0x30a001c02900e2) (w 0x6743b38023017a 0x234c47d88f70786 0xc43b81070a8a 0x20c432f88851086))) (q (q (w 0x2da001c02900e2 0xf40b581a90246 0x22143b381531896 0x20c41ab83590cbe) (w 0xc0a880290162 0x26940d5400380e2 0x2c019810d0286 0x26bc07f40238006)) (q (w 0x44c08680230053 0x26e40d540238006 0x8c1ad80b50052 0xcc089800b021a) (w 0x19bc01940238006 0x32c2fb814a8053 0x12e0018028807b 0x4e400482890649)))) (q (q (q (w 0x4c045834b0466 0xd2038c1c10056 0xf1c1e182a5054e 0x3fc2a288fb119e) (w 0x2d4503802b007a 0x51c1b2835b06c6 0x2c011804b06a6 0xe00180330226)) (q (w 0x802005c70902bd 0x1bb40c7402382ee 0x2c5400e82b300c6 0x1a4c06283b10342) (w 0x205c15380170fd6 0x7dc17c842512da 0x1d6c43c8bcd0a8e 0xa3459580228057))) (q (q (w 0x123c30986110202 0xae01583f30047 0x212c4268a5302f5 0x2ca2015c02b006b) (w 0x740cf80b900ce 0x289c01ec3b1054e 0x6fc0db8b250097 0x151c5f3856102ee)) (q (w 0x22140a98853031a 0xae015876710fe 0x1a5437d80cf00f1 0x165c53a83530172) (w 0xec42b483f30cde 0x24f408e81010abe 0x2acc097810d091e 0x484019811b02d2))))) (q (q (q (q (w 0x19ba015c3110056 0x6fc29686bb01a6 0x25b4468866d054a 0x274c43c887114ea) (w 0x12a011c0350046 0x5dc0ce81bf022a 0x6345f388f70ac2 0x22140a9885310ee)) (q (w 0x274c011876710fe 0x8e18883f30056 0x7f407c89b90325 0x21e42dc85b715a2) (w 0xf5a015c8eb091e 0x3e453a85970202 0x123c2d685c30b82 0x1417c802b11d6))) (q (q (w 0xae32480030046 0x221201acb971099 0xd4015887f0b5a 0x1c32011c0030046) (w 0xae056803f0df6 0xa4401ac18b00b9 0x6c15e404b8c26 0x2a841d8862b0a96)) (q (w 0x32240878b13037a 0x12e17c804b0ffe 0x12c0908ab3025d 0x31c0d0404b979a) (w 0x62c0ff8563033e 0x20042dc8547037a 0x165c0c1405d90f2 0xbbc302859b0b32)))) (q (q (q (w 0x21c417c866d0316 0xc444e9811b10f2 0x241c1db820080c7 0x165c1b2861112aa) (w 0x1b8437e40678cde 0x245c1d883d103b6 0x4542af88fb027e 0x21bc2b088f7036e)) (q (w 0x7dc4e984b100ce 0xc441f980630096 0x12e00180231132 0x7dc0a783650419) (w 0x245c337818b0b2e 0x274c438805d18ca 0x734316894280bb 0x862e085c30042))) (q (q (w 0x20540108b110fd1 0x21bc47d8917077e 0xbe447e805d0b5a 0x8c44c804b000a) (w 0x4fc015404b8006 0x226443b86110ad6 0x16b42a38be7076e 0x12c4025887f110a)) (q (w 0x8e00183f30046 0x3244d880170fb9 0x12e4d880b48057 0x314c06d85ad00cd) (w 0xbc15d405d87e6 0xcc45f3856100c7 0x16b42a381e1031a 0x17443f88851062)))))) (q (q (q (q (w 0x5ba011c0030046 0x21c42a2856b0b2e 0x2f744dc81010356 0x176011875b109a) (w 0x18ba033c1a503b5 0xec43088557003a 0x6c402a8c4b007e 0x165c05b80b90e12)) (q (w 0x23ac080848f14ea 0x81a03cc00307e6 0xec41ce856309ca 0x22e248862f003a) (w 0x1bc2ad85010959 0x4641e081ff017e 0x1bf41ea808b0c56 0x2aec06680990172))) (q (q (w 0x43c2b481ab0922 0x6f400f88e08133 0x286447b814f041a 0xd941b080991092) (w 0x19b433785970316 0xfcc03c82f90e8e 0x17602e80230006 0x7fc52b844700c9)) (q (w 0xf042a881ad020a 0x33405c801d0c5e 0x4042478a750b2e 0x10ec21340658372) (w 0x741d8839d0abe 0x123c568862f014a 0x33437180b90a8a 0x26e42cb8a7500f3)))) (q (q (q (w 0xedc17740998202 0x33405b806f0186 0x1660ca805880df 0x3fc09585950131) (w 0x26601189b90356 0x26e086848f02b5 0x17602e80990219 0x1041c28a710055)) (q (w 0xfc51786150fe6 0x1a9c38481b100aa 0x1d042958363016e 0x404336866f1056) (w 0xae08483f31362 0xfe033805500a1 0x165c53a8079104d 0x23ac4d881011372))) (q (q (w 0xc2ca802b0212 0x21da015c05d0046 0x189404b40418ec2 0x1d9c4b68ad1007a) (w 0x25ba01ec85302a6 0x1460d58505018e 0x6dc003824d09d9 0x14c36680e70252)) (q (w 0x30c06e84610796 0x5dc0128a990b86 0x5ac02881af0a42 0xc1f981ab01be) (w 0x10418888850ece 0x8c015885302a6 0xf 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089050),(1,1144053409680990408),(2,15704457325),(3,628950013370514387901092397111),(4,13825851550),(5,960675625517893595250708152324),(6,7010586990311503618089),(7,42208120895223239670095289293634560156),(8,1835128),(9,14765211738),(10,369315512288706578),(11,8855477597407708258457),(12,1523770),(13,342309858516942869),(14,218257487716356),(15,508963387372544034),(16,544997684633870340),(17,1144053409681064161),(18,47834259382294),(19,7896062248093545185435),(20,17046634558),(21,9372085532106673537151),(22,76473450434700244021084267),(23,4630814741),(24,123157516927058),(25,17046683768),(26,38387564223372722176458796),(27,77380144848956865694507176),(28,70125999504837298370191513),(29,3431441215015337787410),(30,628938222137343464532603158572),(31,55833539131187965841617333454448680989),(32,1144040757645729847),(33,1085496715363180634),(34,1270046982769172501),(35,626470506366910834173569065135),(36,8523364149236147355831),(37,12483289208),(38,1148557008301416631),(39,123159664648283),(40,76473229100795160320204829),(41,2008173975300007883874990888812548),(44,34155032420474337278263300),(45,8892371098751414640823),(47,7379269652614107324503),(48,59380540342290),(49,310781363395903525),(50,4685981958110806736900),(51,10846928737761728200743),(52,6644080660),(53,13691617436),(54,1747438439814627332),(55,279805581596250284101269159940),(56,1139539913442025562),(57,1040449723973427353),(59,53881573244979),(61,139103322218516),(62,7315578957),(63,139103322062938),(64,7010591510954903298135),(65,1040454673654546582),(66,15772475550),(67,109959216726119),(68,990902981246558298),(69,14647156199521776091140),(70,1148557008704381115),(71,14499685834118488408068),(72,220457316237342),(73,140754603090107),(74,983041660207197352083364937732),(77,963853891664805919),(78,56627600457732),(79,126457461932231),(80,6577414199),(81,267413789049707686794220503044),(83,8120582189),(84,105016045346968),(85,77379554481080115716677785),(86,12027664488512367419461),(87,9372008968161745920170),(89,1040449724912951465),(90,12483231802),(91,213860246470686),(92,217708537167902),(96,8707854109071897092165),(100,12483739775),(102,215509513912350),(104,9408979016955557527610),(107,927844889882189994),(108,59927142178848),(112,252),(114,1148557008972816571),(117,4340690698335638272637102639734788),(118,1035946675980943418),(119,120958829699162),(120,9371959417570392522776),(121,9408893382034398724164),(122,213863535173678),(123,9372031483960523825278),(125,128108541313192),(126,8523571231),(127,15436021862),(129,1787965338231652356),(130,1769950939722170372),(133,10201530392),(134,14362280022),(135,8121098285),(136,17047486646),(137,13422755912),(139,252559716987521837669936152580),(140,216060678782980),(141,16107110512),(142,12214796342),(144,15704457322),(149,983045),(150,213860581916676),(151,11275272232),(152,12416516248),(153,102814874558554),(154,486447590541058127),(155,1144046259230605375),(157,873801142919979098),(158,1148557008972816567),(162,255041944849009797557095907332),(163,139650191523903),(167,69825901379663),(168,139650460467263),(169,14362329171),(170,77379554481075707871461432),(171,131957100642413),(172,139653010636863),(174,8892389110400473849946),(176,6577340493),(178,77380144799410671985098904),(180,15704457315),(181,745549),(182,3394543220520586067972),(184,3505286745255513014302),(185,698225990808482368784529850389),(186,1491001),(187,508966137359908943),(188,45084876103717),(192,508939747201581103),(194,120958829715546),(195,14765604954),(196,83570937266226),(197,458787),(198,17046683705),(201,37480131907816965250711556),(203,88521290514584),(204,15435874361),(205,1490949),(207,310772565826306066),(208,37936909549588),(209,307042983687591149205452980228),(211,1058472920790556762),(213,9335110974218159218778),(214,4169450597252105224220),(215,279800745893106948966554238980),(217,102266795999323),(218,113813212455002),(221,129206509461594),(224,139103322218586),(225,140204713058487),(226,139103053652058),(227,139653412798502),(228,139103053258842),(231,1144031965310836790),(232,38387564128778437498486788),(233,6912598057),(234,9334908288037752160333),(235,140203236253879),(236,128655075246171),(240,139650460008499),(241,59380540866588),(246,128656552321223),(249,16175128734),(253,7248511044),(255,3758391315),(260,1049443179064270998),(261,9445872508950931939516),(262,23576045938032805247467550),(270,1058448729051619482),(273,58830785044530),(277,100616455331999),(280,16175161502),(282,1085495618402222296),(285,7010586999661312336025),(292,1085494518219202711),(312,139650460467327),(327,66524480462884),(374,139101912670395),(422,6577381435),(466,7181320251),(480,3758506013),(490,12027736550504854519879),(491,579387977797812130688010534940),(507,391843957598208031),(513,15034138707),(515,123709488226505),(516,9445872506202152861883),(518,64685132263725575039074459),(549,7181361207),(601,45084540559397),(631,51683221266458),(652,139103322218668),(715,1040431),(751,855787295844081821),(770,876589),(815,139651399532613),(842,1040435979809530006),(846,140204712927422),(861,59380809392170),(878,8120655908),(884,17047486650),(893,3252551),(922,139104396091548),(924,15033909299),(930,968378385771577503),(955,8523409190180558913694),(957,508939747201572905),(968,7584145453),(972,8523595835),(974,7181492262),(975,6174687261),(986,100065961246871),(1004,118761685704863),(1100,127008694264009),(1127,6577414194),(1129,6577266724),(1131,745477),(1133,56631426211919),(1135,3252519),(1137,1143997876692025394),(1147,843814),(1149,843846),(1150,1884165),(1152,4563820564),(1155,8523489359),(1163,1040439),(1174,7248560201),(1185,6174687257),(1191,34088618967085),(1197,876621),(1206,6577381426),(1208,6174728260),(1210,7584186409),(1214,5369307206),(1215,14497276007),(1216,6912770089),(1219,4161232922),(1224,1080992565644075062),(1225,6577225769),(1226,7248601129),(1228,7181492294),(1236,15033876607),(1239,6912925769),(1240,1040443),(1244,8523571287),(1245,6912884786),(1254,117659958665270),(1257,15705358435),(1259,12483739699),(1262,32439351566374),(1265,13758865594),(1275,58829375496247),(1281,69825095983174),(1283,1139539911093215405),(1291,483369),(1299,7181320242),(1301,58830784970802),(1303,7583957033),(1320,3959881757),(1323,753683),(1330,5503524884),(1338,8523538511),(1343,123709488029849),(1355,1297054836638056469),(1356,6308945990),(1370,4026941465),(1373,8523571279),(1384,671779),(1393,104466155413658),(1397,5503483929),(1410,7248355348),(1417,7248560169),(1418,3758465044),(1428,47832917016605),(1433,1153060608667254845),(1452,32989107314727),(1474,1144046254264148023),(1477,4026736659),(1489,103914654646424),(1560,111607678853218),(1570,15033909375),(1593,1035927978377003071),(1598,1053942376886517823),(1600,855787295844196525),(1616,9445818456959310553289),(1618,10805797016),(1619,1013429226660176027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2178986 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1a5202ac1670109 0x28bc004880706de 0x2a64067845d0bf2 0x6bc22d8521004a) (w 0x6ac028816b00aa 0x22143b3800307e6 0x2d641a08058804b 0x1d9c1f9803d051a)) (q (w 0x214c3c8854511b6 0x20740128877038e 0x54c0118003000e 0x634015888510a6) (w 0x7844b640078056 0x1bc02b800a804b 0x17040d6400b816e 0xfcc528803d835e))) (q (q (w 0x151401240518ece 0x1440b3808510ee 0x20c444288530006 0x96011802b000e) (w 0x2ca4154805312d9 0x20c43b38151103a 0x5c01087f080a3 0x5e01988850ece)) (q (w 0x14e22e845f1531 0x5c43b854511b5 0x1440298a2f100e 0x1d40bb85c30b82) (w 0x214c0a98003004a 0x634003802b110a 0xc44c80078056 0x2b44c08066802f)))) (q (q (q (w 0x151447d88f70c5e 0x237c37d889910e2 0x19bc5c283630172 0xc1f9866d0a52) (w 0x1c03884910962 0x8c0388abb0046 0x9409b866e804b 0xfc3174025910a)) (q (w 0x23dc248800b8016 0x19bc1b08c730a8a 0x2dc38480b911be 0x23f42cb8abb01fa) (w 0x156c57587e68057 0x22c08c81ff14fe 0x124437d84b107aa 0x151400588f6807f))) (q (q (w 0xfcc3368491007e 0x1c2405c88df019a 0x165c55d80fd016e 0x5c01582c311fa) (w 0x1c4001802507e6 0x282005c023000e 0x2074038802b8a8a 0x2c011801710ee)) (q (w 0x250c2828060807f 0xa9c07884910042 0x151424887670c5e 0x5c01f887700e2) (w 0x8c00380250016 0x26c444c80ec8017 0x2c00180070992 0x22644bf88768017))))) (q (q (q (q (w 0xc00384c90016 0x5e53f87e68017 0xa2005c2f90015 0x832012c00b028e) (w 0x3f455d80298b2e 0xb0c47b82a5007f 0x14c00f899280a7 0x12444dd8545054a)) (q (w 0x226407f811b00e2 0x8c00380250096 0xe00580330006 0x28ac15280290f39) (w 0x1e33685270a52 0x151c2b182b512d9 0x20344e68a65076a 0x19bc63e83611016))) (q (q (w 0x2074225887e8017 0x2e005801f90a6 0x73a011c1c10309 0x8c337802586c2) (w 0xc2f785ed0012 0x329c00940298192 0x3aa025c5390a7e 0x2034424849106c2)) (q (w 0x19b429185270e8e 0x1a1c025405382ea 0x704001800b0912 0x2e00f802900a6) (w 0x57200fc0030bc6 0x146433482ed004a 0x1a1c3378353140e 0x2e001800b0b9e)))) (q (q (q (w 0x1a1c0e0815d0811 0x10440e40258b9e 0x2e00f800b10a6 0x15141fb816100a1) (w 0x214c40e8877129e 0x5444eb827102a6 0x2e0ba801f0016 0x14e429f84cd032d)) (q (w 0x4cc09d800f090e 0x70401180130eee 0x233a007c0030d0e 0x12442558563056a) (w 0x202c40a83b50a8e 0x2c00789171132 0x131c26687b4803f 0x328404f8029897e))) (q (q (w 0x1a1c0e0807f0026 0x274063806c8083 0x2c4c05b85b90b6e 0x1c293852903a6) (w 0x205440984910cda 0x1044e989170e7a 0x1e001800b003e 0x207400580a1001d)) (q (w 0x3e003887f0a8e 0x3c020822310ed 0x1c40e887f0542 0x82a003c00b0006) (w 0x7b4014400f93c6 0x70403f8013001e 0x12444fb401f8d0e 0x32440e887f1062)))))) (q (q (q (q (q (w 0x1c0058003003e 0x7e00185e3000f 0xec440581790ac5 0x2e428c801d1942) (w 0xd941b1814f140e 0x1514337862f06a6 0x245c39e88130922 0x1c13880410d0e)) (q (w 0x1e001800b003e 0x1c40e802b10ed 0xc005801f0082 0x7040778734800f) (w 0x7e01181f28017 0xa60f4874503e5 0x8ac571851902c9 0x7a40f9823b004e))) (q (q (w 0x26e43fb40278d0e 0xec400d81a08057 0x16e42db818b0ac6 0x151c01581bd1626) (w 0xac4dc884a8057 0x19bc1a982f9004e 0x17b4024402b803e 0xac0148a7f0262)) (q (w 0x7ca014c66f06a6 0x61a013c02706de 0x15fc0f4857903da 0x26c400c402b8382) (w 0xc00380290033 0x61c0da840c8053 0x121c0aa83530026 0x121c025404185f2)))) (q (q (q (w 0x1a1c005866905da 0x3ec01b404b8382 0x144197804080a3 0x8c33482ed0096) (w 0xa400386870016 0x10600c81c10006 0x704343800b0811 0x14fc243801900a7)) (q (w 0x1040098a7f194a 0x1c00186870382 0x9141d8801a8027 0x13fc28c807b094e) (w 0x1244282879e8083 0x5ac302806c80ab 0x280a02bc0f500aa 0x165c02b4059828a))) (q (q (w 0x1b5c54b405791fa 0xf5c0488b1501b2 0x1540a7859700c2 0x15c437816b054e) (w 0x3f424889d30c5e 0x14643338c8080af 0x1cd433285de80bb 0xdb402e8543008e)) (q (w 0x1a1c24484070012 0xa402b40478fb2 0x11a009c2f90026 0x3a400640298992) (w 0x158c02a819e801b 0x289c15282a70c0a 0x7c0de84910a8e 0x4c07b880710fe))))) (q (q (q (q (w 0x20c200fc003000e 0x3dc403801f142e 0x7e00980070006 0x64c1e080c71201) (w 0x197c46981b702da 0x1d9c324804b1086 0x1da023c003031a 0x62c02bc2a7033e)) (q (w 0x11c2488a2b00aa 0x151c0c6895b0c0a 0x4c00f887710fe 0x2944096806c803f) (w 0x18bc0c5895b0c0a 0x151c3b3818d03c2 0x4c43f801f1062 0x7e00185e30027))) (q (q (w 0x1f9c42483030101 0x541604017802e 0x8d200ac0c51716 0x5c01b805109ae) (w 0xcbc17680150fce 0x15402083530cd2 0x664568816b0cde 0x9424885cf0d0e)) (q (w 0x334568808e802b 0x235c248805500da 0x165c07e8abb016e 0x146433482ed086e) (w 0x1a1c3378353140e 0x6401280150b9e 0xc0038013003e 0x199c11980ae802b)))) (q (q (q (w 0x2ccc15d40178a32 0x78c01782a709fe 0x15142b0855f00c2 0x1b3c20f81728033) (w 0xbb4244801d08b2 0x210c1d383b1094a 0x146446985630cd2 0x9140538b15037e)) (q (w 0x1542a280190346 0x9443b849102d6 0x183c32483110bc6 0x1d9c2e785950d0e) (w 0xc0098015031a 0x6403e81a2803f 0x3dc53f887710a6 0x285c47180a7100e))) (q (q (w 0x20c40f0833114a2 0x1a1c3078649003e 0x1d9c2e78595000e 0x4c00a8003031a) (w 0x9c589812e8027 0x159200ac169000a 0x44a00cc62f0966 0x5402d801f925a)) (q (w 0xc0b48005000e 0x2e8c29f40158026 0x121c4d7810d14fe 0x14c01181130cd2) (w 0x3fc343804b0016 0x33401c809a8017 0x884082858b01ae 0xec40cf812f043e))))))) (q (q (q (q (q (q (w 0x1aec09a82a7074e 0x88c5688019132a 0x44c24881210256 0x504002810d135e) (w 0x8e0b487350cca 0xbb400c80c10b31 0x44c24480230cd2 0x14343810d135e)) (q (w 0x12440b48121005a 0x64014801e8033 0x5a400a80ff0016 0x4840168005000e) (w 0x2e00980330006 0x1c0158a17025d 0x1a1c00780130006 0xcc0018121005a))) (q (q (w 0xe92007c013016a 0x2d4090800f0922 0x1fa007c0130016 0x3fc2a680051862) (w 0x328404340158242 0x543cc8523021a 0x2c05a800f01fe 0xc01680050d0e)) (q (w 0x1600980330242 0xa9433a836300b1 0x434291812b054e 0x2aa005c10b156a) (w 0x8c40b3800b09ae 0xcbc176848700be 0x178c07f86870cd2 0x2e08685cf004a)))) (q (q (q (w 0xc00285cf002d 0xb6c1028626801f 0x2a4115817f0412 0x29fc028853f1746) (w 0x19a417684870052 0x1c007800b0d0e 0xcc00285e30b9e 0x432005c0030026)) (q (w 0x2d407f8545069a 0x3c53f8188801f 0x2c05a82a30662 0x1c00980050bc6) (w 0xd443240038006 0xbe44368867021e 0x1ba400181570622 0xc00840058006))) (q (q (w 0xea002c005000f 0x29c575801b017e 0x18ac2a58549029a 0x7ec4968b050c52) (w 0x7140d3400b876a 0x29d401e814100d6 0x1d3c423804f03a2 0xd4c50383650b2e)) (q (w 0x2cc41b400f8cde 0x25d400587fb0027 0x8403987e48017 0xd84408800f0016) (w 0x1d3c002866f02b2 0x16001886d10ce 0x1bc01f80c70139 0x1e441b2836102e2))))) (q (q (q (q (w 0x19bc0a7866d00ca 0x165c0c5854511ee 0xbe447e886710c6 0x1c001886d000a) (w 0x31c2858970800b 0x1c4400e80950762 0x75404880b9016e 0xa94337835306c6)) (q (w 0x1d3c32482f912da 0x14b429584030a8e 0x25b2003c003108e 0x211c2a380070e72) (w 0x1e00188650006 0x1244be80130261 0x116c483846500e6 0xd8c1b081711022))) (q (q (w 0x12c4337835306ca 0x2e0038003188a 0xd8c0b884651331 0x2c431866f06ca) (w 0xc43280070962 0x1cc1248082800f 0x20444d888250017 0x148c4238005122e)) (q (w 0xb82007c0070006 0x6941a9820d001a 0x1e7433785970396 0x218c08889171456) (w 0x21944238491001e 0x1c29385230a52 0x13ba003c66d0006 0x21b2006c4a9008a)))) (q (q (q (w 0xc00880070006 0x36248800c800f 0xc43680031351 0x6ec0e48088801f) (w 0xdbc119800900d6 0x87417683270656 0x240e2815c8013 0x140038c450086)) (q (w 0xc436800f0006 0x334047806c800f 0x2c431859701ea 0x1d3c2938523108e) (w 0x1542488ad101fa 0x2094336800982d6 0x261c27387988017 0x32005c00b06b6))) (q (q (w 0x40c39c86cf0012 0xbc1d880a70dba 0x295c25484a7033e 0x124456880550016) (w 0x1c002874f01fa 0xc4368003001e 0x205a001c0030022 0x45a002c87913ee)) (q (w 0x6043bd831b024e 0x75c34e40078552 0x2e33d80928013 0x362488a2710f1) (w 0x2054063810f0145 0x34513819b0576 0x36198849113ae 0x16b40798063051d)))))) (q (q (q (q (w 0x275c0068991000a 0xbe419880010922 0x34434e83530bd6 0x1600185f5011a) (w 0xa9c4c880611025 0x124402a862f0542 0x144e980010016 0x44e981b30006)) (q (w 0x2772005c0050006 0x209c1988355000e 0x152c2a485451026 0x275c467854510e2) (w 0x2c2f288fd01ca 0x1400182f90002 0x274c4678000800b 0x13406882a30012))) (q (q (w 0x160018005027a 0x1400181d90001 0x17d44dd80fe800f 0x124408e82a1000e) (w 0x1e0018001000a 0x2d40b482a3119d 0x14003804d027a 0xaf2002c0030002)) (q (w 0x2b442a4801b00d2 0x1e315816b014e 0x124400082f90062 0x2600280030002) (w 0x1c56880570c5d 0x1244433810f00aa 0x1c0e18002800f 0xbe400480030002)))) (w 0x3840028011000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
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
  have u90 := (R u26 Z1269 26)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2178986 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4044,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z977 u52 52) u148 148),Z1831,(R u119 Z2850 119)⟩,⟨⟨(R u71 Z308 71),Z4162,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),Z2043,Z3296⟩,⟨(R (R Z551 u44 44) u140 140),(R u32 Z1394 32),(R u42 Z2334 42),Z3663⟩,⟨(R u71 Z720 71),(R u32 Z1589 32),Z2681,Z3959⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4080,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1008,Z1866,(R u119 Z2894 119)⟩,⟨Z368,(R u57 (R u26 Z1220 26) 57),(R u42 Z2124 42),Z3325⟩,⟨Z586,Z1457,Z2393,Z3817⟩,⟨(R u1 Z800 1),(R u65 Z1673 65),(R (R (R Z2726 u55 55) u61 61) u181 181),Z3978⟩⟩,⟨⟨⟨Z164,Z4111,Z164,Z164⟩,(R Z1054 u69 69),(R u6 Z1921 6),(R u122 Z3094 122)⟩,⟨(R u26 Z433 26),(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3388⟩,⟨Z633,(R u32 (R u26 Z1493 26) 32),(R Z2486 u111 111),Z3911⟩,⟨Z872,Z1748,(R u50 Z2765 50),(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4139,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1097 70),(R u7 Z1971 7),Z3200⟩,⟨Z495,(R (R Z1374 u89 89) u123 123),(R Z2275 u106 106),Z3506⟩,⟨(R u70 Z677 70),(R u32 Z1541 32),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3934⟩,⟨Z926,Z1783,(R Z2805 u114 114),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z986,Z1837,(R u119 Z2856 119)⟩,⟨⟨(R u71 Z312 71),Z4166,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u119 (R u71 Z1156 71) 119),Z2054,Z3307⟩,⟨Z560,Z1421,(R u42 Z2348 42),Z3689⟩,⟨(R Z735 u111 111),(R (R (R u32 Z1609 32) u64 64) u160 160),Z2691,(R Z3964 u48 48)⟩⟩,⟨⟨⟨Z88,Z4085,Z88,Z88⟩,(R Z1028 u5 5),Z1880,(R u57 Z2926 57)⟩,⟨(R u1 Z379 1),(R u57 Z1229 57),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3352⟩,⟨(R Z601 u5 5),(R Z1478 u125 125),Z2398,Z3868⟩,⟨(R Z814 u145 145),(R u42 Z1695 42),(R (R Z2751 u113 113) u125 125),Z3982⟩⟩,⟨⟨⟨Z190,Z4126,Z190,Z190⟩,(R u6 Z1063 6),(R u70 Z1935 70),Z3158⟩,⟨Z448,(R (R Z1344 u59 59) u155 155),Z2254,Z3425⟩,⟨(R u6 Z648 6),(R u26 Z1499 26),(R u57 (R u50 Z2496 50) 57),Z3920⟩,⟨(R (R Z897 u90 90) u114 114),Z1754,(R u50 Z2770 50),Z4006⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4144 u48 48),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1105,(R u119 (R u71 Z1994 71) 119),(R Z3208 u125 125)⟩,⟨Z510,(R u26 Z1378 26),Z2283,Z3522⟩,⟨(R u7 Z688 7),Z1549,Z2594,Z3938⟩,⟨Z933,Z1794,(R u119 Z2836 119),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4069 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,Z994,Z1845,(R (R (R (R Z2880 u52 52) u55 55) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1178 32),(R u57 (R u42 Z2070 42) 57),(R Z3316 u96 96)⟩,⟨Z572,Z1428,Z2359,Z3746⟩,⟨(R Z761 u48 48),(R (R (R u32 Z1613 32) u64 64) u160 160),(R Z2695 u114 114),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4089,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1037,Z1892,(R u122 (R u121 Z2973 121) 122)⟩,⟨(R u65 Z399 65),(R u57 Z1235 57),Z2170,Z3375⟩,⟨Z613,(R u32 (R u26 Z1482 26) 32),(R Z2406 u48 48),Z3899⟩,⟨Z845,(R u50 (R u42 Z1701 42) 50),Z2756,Z3988⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4130,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1073 6),(R u70 Z1946 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z477,Z1353,Z2258,Z3446⟩,⟨(R u70 Z661 70),(R (R Z1533 u90 90) u96 96),(R u57 Z2503 57),(R Z3924 u48 48)⟩,⟨Z903,Z1768,Z2782,Z4010⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4154,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1118 7),Z2011,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z519,(R u32 Z1382 32),(R (R Z2301 u61 61) u173 173),Z3606⟩,⟨(R u7 Z700 7),Z1573,(R (R (R (R Z2619 u52 52) u55 55) u59 59) u179 179),Z3942⟩,⟨Z942,Z1798,(R u119 Z2840 119),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4074,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1001,Z1849,(R u119 Z2886 119)⟩,⟨(R u71 (R u70 Z342 70) 71),Z1196,(R u57 Z2078 57),Z3320⟩,⟨Z577,(R (R Z1450 u61 61) u157 157),Z2371,Z3756⟩,⟨(R Z789 u96 96),(R u1 Z1655 1),(R (R (R Z2721 u55 55) u61 61) u181 181),Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4107,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1045,(R u6 Z1912 6),(R u122 Z3090 122)⟩,⟨(R u26 Z424 26),(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3382⟩,⟨Z622,(R u26 Z1487 26),(R Z2482 u111 111),Z3904⟩,⟨(R u26 Z856 26),(R Z1742 u114 114),(R u50 Z2760 50),Z3996⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4135,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1086 70),Z1952,(R u122 Z3196 122)⟩,⟨Z484,(R (R Z1370 u89 89) u123 123),Z2268,Z3498⟩,⟨(R u70 Z670 70),(R u32 Z1537 32),(R u50 Z2548 50),Z3930⟩,⟨Z916,Z1775,Z2793,Z4014⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4158,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),(R Z2033 u48 48),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨Z527,(R u32 (R u26 Z1388 26) 32),(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨(R u7 Z706 7),Z1579,(R (R Z2644 u113 113) u123 123),Z3951⟩,⟨Z952,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u119 Z2845 119),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,Z981,Z1832,(R u119 Z2853 119)⟩,⟨⟨(R u71 Z309 71),Z4163,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u119 (R u71 Z1152 71) 119),Z2045,Z3298⟩,⟨(R (R Z552 u44 44) u140 140),Z1409,(R u42 Z2335 42),Z3665⟩,⟨(R u71 Z723 71),(R u32 Z1590 32),Z2682,Z3960⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4081,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1019,Z1869,Z2896⟩,⟨(R u1 Z370 1),(R u57 (R u26 Z1223 26) 57),(R u42 Z2126 42),Z3327⟩,⟨Z590,Z1468,Z2394,Z3823⟩,⟨(R u1 Z804 1),(R u65 Z1679 65),(R u119 Z2729 119),Z3979⟩⟩,⟨⟨⟨Z187,Z4112,Z187,Z187⟩,(R Z1056 u69 69),(R u6 Z1923 6),Z3095⟩,⟨(R u42 Z434 42),Z1322,(R (R Z2220 u105 105) u123 123),Z3390⟩,⟨(R u6 Z638 6),(R u32 (R u26 Z1494 26) 32),Z2487,Z3912⟩,⟨(R Z892 u90 90),Z1749,(R u50 Z2766 50),Z4003⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4141 u48 48),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1100 70),(R u7 Z1973 7),(R u122 Z3201 122)⟩,⟨Z496,Z1375,Z2276,Z3517⟩,⟨(R u70 Z679 70),(R u32 Z1543 32),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3935⟩,⟨Z928,Z1784,(R u119 Z2833 119),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,Z988,Z1839,(R u119 Z2857 119)⟩,⟨⟨(R u71 Z313 71),Z4167,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,Z2060,(R Z3312 u96 96)⟩,⟨Z563,(R (R Z1423 u90 90) u96 96),(R Z2353 u48 48),Z3690⟩,⟨Z739,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2692,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4086,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1032,Z1883,(R u57 Z2927 57)⟩,⟨(R u1 Z386 1),(R u57 Z1231 57),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3353⟩,⟨(R Z602 u5 5),(R (R Z1479 u89 89) u125 125),Z2399,Z3896⟩,⟨(R u65 Z824 65),(R u50 Z1696 50),Z2753,Z3985⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4127,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1067 6),(R u70 Z1938 70),Z3178⟩,⟨(R (R Z472 u90 90) u106 106),(R (R Z1345 u59 59) u155 155),Z2255,Z3427⟩,⟨(R u6 Z650 6),Z1516,(R u57 (R u50 Z2497 50) 57),Z3921⟩,⟨Z898,Z1757,(R u50 Z2771 50),Z4007⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4145 u48 48),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1110,(R u71 Z1997 71),Z3211⟩,⟨Z512,(R u26 Z1379 26),(R (R Z2297 u61 61) u173 173),Z3524⟩,⟨(R u7 Z691 7),Z1560,(R (R (R (R Z2615 u52 52) u55 55) u59 59) u179 179),Z3939⟩,⟨Z935,Z1795,(R u119 Z2837 119),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4071,(R u65 Z33 65),(R u65 Z33 65)⟩,Z998,Z1846,(R (R (R (R Z2881 u52 52) u55 55) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1181 32),(R u57 (R u42 Z2072 42) 57),Z3317⟩,⟨Z574,Z1433,Z2363,Z3749⟩,⟨Z772,Z1640,(R Z2697 u114 114),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4103,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1039,Z1895,(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122)⟩,⟨(R u65 Z405 65),(R u26 Z1274 26),Z2181,Z3376⟩,⟨Z616,(R u32 Z1483 32),Z2473,Z3900⟩,⟨(R u26 Z847 26),(R u42 Z1704 42),Z2757,Z3991⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4131,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u6 Z1074 6),(R u70 Z1949 70),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨Z478,Z1354,Z2259,Z3470⟩,⟨(R u70 Z664 70),Z1534,(R u57 Z2505 57),Z3927⟩,⟨Z905,Z1769,Z2783,Z4011⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4155,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1122 7),Z2014,(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191)⟩,⟨Z521,Z1384,Z2311,Z3611⟩,⟨(R u7 Z701 7),Z1575,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3944⟩,⟨Z945,Z1799,(R u119 Z2841 119),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4075,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1002,Z1850,(R u119 Z2890 119)⟩,⟨(R u71 (R u70 Z343 70) 71),Z1202,(R u57 Z2080 57),Z3321⟩,⟨Z578,(R (R Z1451 u61 61) u157 157),(R Z2377 u106 106),Z3757⟩,⟨Z792,(R u1 Z1659 1),(R (R (R Z2722 u55 55) u61 61) u181 181),Z3975⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,Z1048,(R u6 Z1915 6),(R u122 Z3091 122)⟩,⟨(R u42 Z425 42),(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3384⟩,⟨Z625,(R u26 Z1488 26),(R Z2483 u111 111),Z3906⟩,⟨(R u50 Z858 50),(R (R Z1744 u106 106) u114 114),Z2761,Z3997⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4136,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1089 70),Z1958,(R u122 Z3197 122)⟩,⟨Z487,(R (R Z1371 u89 89) u123 123),Z2269,Z3500⟩,⟨(R u70 Z673 70),(R u32 Z1538 32),(R u50 Z2551 50),Z3931⟩,⟨Z919,Z1777,Z2794,Z4017⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4159,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),(R Z2035 u48 48),Z3292⟩,⟨Z528,(R u26 Z1390 26),(R (R Z2327 u105 105) u125 125),Z3645⟩,⟨(R Z709 u143 143),(R Z1581 u96 96),Z2678,Z3952⟩,⟨Z957,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u119 Z2846 119),(R Z4040 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4046,(R u65 Z22 65),(R u65 Z22 65)⟩,Z982,Z1833,(R u119 Z2854 119)⟩,⟨⟨(R u71 Z310 71),Z4164,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1153 71),Z2048,Z3302⟩,⟨(R (R Z553 u44 44) u140 140),Z1410,(R u42 Z2336 42),Z3668⟩,⟨(R u71 Z726 71),(R u32 Z1592 32),Z2683,Z3962⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4082 u48 48),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1025 u5 5),(R Z1874 u5 5),Z2897⟩,⟨(R u1 Z373 1),(R u57 (R u26 Z1225 26) 57),(R u42 Z2135 42),Z3328⟩,⟨Z596,(R (R Z1476 u89 89) u125 125),Z2395,Z3854⟩,⟨(R u1 Z806 1),(R (R Z1687 u105 105) u113 113),Z2736,Z3980⟩⟩,⟨⟨⟨Z188,Z4123,Z188,Z188⟩,Z1057,(R u6 Z1924 6),Z3096⟩,⟨(R u42 (R u26 Z437 26) 42),Z1334,(R (R Z2221 u111 111) u123 123),Z3422⟩,⟨(R u6 Z642 6),(R u32 Z1496 32),(R u57 (R u50 Z2490 50) 57),Z3916⟩,⟨(R (R Z895 u90 90) u114 114),Z1751,Z2767,Z4004⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4142 u48 48),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),(R u7 Z1976 7),(R u122 Z3202 122)⟩,⟨Z506,(R u32 (R u26 Z1376 26) 32),Z2278,Z3519⟩,⟨Z682,(R u32 Z1544 32),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3936⟩,⟨Z929,Z1786,(R u119 Z2834 119),(R Z4024 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4067,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,Z1841,(R u119 Z2858 119)⟩,⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1172 32),Z2061,(R Z3314 u96 96)⟩,⟨Z569,(R (R Z1424 u90 90) u96 96),Z2357,Z3691⟩,⟨(R u32 Z745 32),(R (R (R u32 Z1611 32) u64 64) u160 160),Z2693,Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4087,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1034,Z1886,(R u57 Z2928 57)⟩,⟨(R Z391 u137 137),(R u57 Z1232 57),(R (R (R u42 Z2142 42) u58 58) u170 170),Z3372⟩,⟨(R Z605 u5 5),(R (R Z1480 u89 89) u125 125),Z2401,Z3897⟩,⟨(R u65 Z830 65),(R u42 Z1698 42),(R u50 Z2754 50),Z3986⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4128,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1069 6),(R u70 Z1940 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z473 u90 90) u106 106),(R (R Z1346 u59 59) u155 155),Z2256,Z3441⟩,⟨(R u6 Z651 6),Z1517,(R u57 Z2499 57),Z3922⟩,⟨Z900,Z1760,Z2777,Z4008⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4146 u48 48),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1113 7),(R u119 (R u71 Z2000 71) 119),(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191)⟩,⟨Z513,(R u32 Z1380 32),(R Z2298 u173 173),Z3547⟩,⟨(R u7 Z694 7),Z1571,(R (R (R (R Z2616 u52 52) u55 55) u59 59) u179 179),Z3940⟩,⟨Z937,Z1796,(R u119 Z2838 119),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4072,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z999,Z1847,(R (R (R (R Z2884 u52 52) u55 55) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z318 6) 7),Z1186,(R u57 (R u42 Z2074 42) 57),Z3318⟩,⟨Z575,Z1439,Z2365,Z3750⟩,⟨Z778,(R u1 Z1644 1),Z2700,Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4104,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1041,(R Z1901 u69 69),Z3052⟩,⟨(R (R Z417 u89 89) u105 105),(R u26 Z1277 26),Z2183,Z3378⟩,⟨Z618,(R u32 Z1484 32),Z2477,Z3901⟩,⟨(R u26 Z850 26),(R u50 (R u42 Z1707 42) 50),(R u50 Z2758 50),Z3992⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4132 u48 48),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1076 6),(R u70 Z1950 70),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z480,Z1356,Z2266,Z3471⟩,⟨(R u70 Z667 70),(R u32 Z1535 32),(R u57 Z2506 57),Z3928⟩,⟨Z907,Z1771,Z2787,Z4012⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4156,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1124 7),Z2017,(R (R (R (R Z3237 u55 55) u59 59) u61 61) u191 191)⟩,⟨Z522,(R u32 (R u26 Z1386 26) 32),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3613⟩,⟨(R u7 Z703 7),Z1576,(R u119 Z2627 119),Z3946⟩,⟨Z947,Z1800,(R u119 Z2843 119),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4076,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1003,Z1851,(R u119 Z2891 119)⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1210 u96 96),(R u57 Z2081 57),Z3322⟩,⟨Z579,(R (R Z1453 u61 61) u157 157),(R Z2380 u106 106),Z3810⟩,⟨(R u1 Z795 1),(R Z1661 u161 161),(R (R Z2723 u55 55) u181 181),Z3976⟩⟩,⟨⟨⟨Z162,Z4109,Z162,Z162⟩,(R Z1051 u69 69),(R u6 Z1918 6),(R u122 Z3092 122)⟩,⟨(R u42 Z428 42),(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3385⟩,⟨(R Z627 u69 69),Z1490,(R Z2484 u111 111),Z3909⟩,⟨(R u50 (R u26 Z860 26) 50),(R (R Z1745 u106 106) u114 114),Z2762,Z3998⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4137,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),(R u7 Z1965 7),Z3198⟩,⟨Z490,(R (R Z1372 u89 89) u123 123),(R Z2272 u106 106),Z3501⟩,⟨(R u70 Z674 70),(R u32 Z1539 32),(R u50 Z2560 50),Z3932⟩,⟨Z921,Z1778,(R Z2800 u114 114),Z4018⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4160,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),Z2038,Z3293⟩,⟨Z532,(R u26 Z1391 26),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3651⟩,⟨(R u71 Z714 71),(R Z1584 u96 96),Z2679,Z3955⟩,⟨(R (R Z973 u52 52) u148 148),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u119 Z2847 119),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4047,(R u65 Z23 65),(R u65 Z23 65)⟩,Z984,Z1835,(R u119 Z2855 119)⟩,⟨⟨(R u71 Z311 71),Z4165,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u119 (R u71 Z1155 71) 119),Z2051,Z3304⟩,⟨Z559,Z1411,(R u42 Z2346 42),Z3670⟩,⟨(R u71 Z729 71),(R u32 Z1601 32),Z2690,(R Z3963 u48 48)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4084,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1027 u5 5),(R Z1876 u5 5),Z2911⟩,⟨(R u1 Z376 1),(R u57 (R u26 Z1226 26) 57),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3351⟩,⟨Z599,(R (R Z1477 u89 89) u125 125),Z2396,Z3866⟩,⟨(R u1 Z811 1),Z1693,(R u119 Z2742 119),Z3981⟩⟩,⟨⟨⟨Z189,(R Z4124 u48 48),Z189,Z189⟩,(R u6 Z1060 6),(R u6 Z1925 6),(R Z3103 u123 123)⟩,⟨(R u42 (R u26 Z440 26) 42),Z1336,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3424⟩,⟨(R u6 Z644 6),(R u32 Z1497 32),(R u57 (R u50 Z2493 50) 57),Z3919⟩,⟨(R (R Z896 u90 90) u114 114),Z1752,Z2768,Z4005⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4143 u48 48),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),(R u71 Z1988 71),(R u122 Z3203 122)⟩,⟨Z507,(R u26 Z1377 26),Z2280,Z3521⟩,⟨Z686,Z1547,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3937⟩,⟨Z931,Z1789,(R u119 Z2835 119),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,Z1842,Z2859⟩,⟨Z315,(R u32 Z1174 32),(R u57 (R u42 Z2067 42) 57),(R Z3315 u96 96)⟩,⟨Z570,(R (R Z1427 u90 90) u96 96),Z2358,Z3696⟩,⟨(R u32 Z751 32),(R (R (R u32 Z1612 32) u64 64) u160 160),(R Z2694 u114 114),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4088,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1035,Z1889,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u65 Z396 65),(R u57 Z1234 57),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3373⟩,⟨Z610,Z1481,(R Z2404 u48 48),Z3898⟩,⟨(R (R Z840 u89 89) u113 113),(R u50 Z1699 50),Z2755,Z3987⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4129,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1071 6),(R u70 Z1944 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z474,(R (R Z1347 u59 59) u155 155),Z2257,Z3445⟩,⟨(R u6 Z653 6),(R (R Z1528 u90 90) u96 96),(R u57 Z2502 57),(R Z3923 u48 48)⟩,⟨Z902,Z1763,Z2781,Z4009⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4153,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1116 7),(R u119 (R u71 Z2003 71) 119),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191)⟩,⟨Z516,(R u32 Z1381 32),(R (R Z2299 u61 61) u173 173),Z3548⟩,⟨(R u7 Z695 7),Z1572,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3941⟩,⟨Z939,Z1797,(R u119 Z2839 119),Z4030⟩⟩⟩,⟨⟨⟨⟨Z35,Z4073,Z35,Z35⟩,Z1000,Z1848,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z319 6) 7),Z1190,(R u57 Z2076 57),Z3319⟩,⟨Z576,(R Z1449 u157 157),Z2369,Z3752⟩,⟨(R Z786 u96 96),(R u1 Z1647 1),Z2707,Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4105 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1043,Z1905,(R u122 Z3089 122)⟩,⟨Z421,(R u26 Z1286 26),Z2188,Z3380⟩,⟨Z619,(R u32 Z1485 32),Z2481,Z3902⟩,⟨(R u50 (R u26 Z854 26) 50),(R u50 (R u42 Z1710 42) 50),(R u50 Z2759 50),Z3995⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4134,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),(R u70 Z1951 70),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z481,Z1365,Z2267,Z3472⟩,⟨(R u70 Z668 70),(R u32 Z1536 32),(R u50 Z2547 50),Z3929⟩,⟨Z913,Z1774,Z2788,Z4013⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4157,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1127 7),Z2023,(R u119 Z3246 119)⟩,⟨Z526,(R u32 (R u26 Z1387 26) 32),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3642⟩,⟨(R u7 Z704 7),Z1578,(R u119 Z2639 119),Z3950⟩,⟨Z951,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u119 Z2844 119),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4078,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1004,Z1852,(R u119 Z2892 119)⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1213 u96 96),(R u42 Z2122 42),Z3323⟩,⟨Z580,(R (R Z1454 u61 61) u157 157),(R Z2381 u106 106),Z3813⟩,⟨(R u1 Z798 1),(R u65 Z1670 65),(R (R (R Z2724 u55 55) u61 61) u181 181),Z3977⟩⟩,⟨⟨⟨Z163,Z4110,Z163,Z163⟩,(R Z1053 u69 69),(R u6 Z1920 6),(R u122 Z3093 122)⟩,⟨(R u42 (R u26 Z431 26) 42),(R (R (R u26 Z1294 26) u58 58) u154 154),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3386⟩,⟨(R Z628 u69 69),(R u32 (R u26 Z1492 26) 32),(R Z2485 u111 111),Z3910⟩,⟨(R u50 (R u26 Z863 26) 50),Z1746,(R u50 Z2764 50),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4138,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1095 70),(R u7 Z1967 7),Z3199⟩,⟨Z493,(R Z1373 u123 123),(R Z2273 u106 106),Z3505⟩,⟨(R u70 Z676 70),(R u32 Z1540 32),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3933⟩,⟨Z925,Z1780,(R Z2801 u114 114),Z4020⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4161,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u119 (R u71 Z1146 71) 119),Z2042,Z3295⟩,⟨(R (R Z550 u44 44) u140 140),(R u32 Z1393 32),Z2329,Z3661⟩,⟨(R u71 Z717 71),(R Z1585 u96 96),Z2680,Z3956⟩,⟨(R (R Z975 u52 52) u148 148),Z1828,(R u119 Z2849 119),Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
