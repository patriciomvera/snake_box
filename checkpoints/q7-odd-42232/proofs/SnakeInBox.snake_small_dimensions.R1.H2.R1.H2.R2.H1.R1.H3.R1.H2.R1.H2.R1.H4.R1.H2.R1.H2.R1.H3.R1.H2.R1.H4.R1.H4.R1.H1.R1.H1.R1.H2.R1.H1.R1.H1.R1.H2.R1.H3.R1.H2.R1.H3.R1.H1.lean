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
private def s2307234 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1491096) (lf 286739) (lf 286739)) (lf 8707709976289488486564) (lf 12544200348022960848916) (lf 69826438225983)) (node (node (lf 927837191354318982) (lf 128657222615126) (lf 927837191354318982) (lf 927837191354318982)) (lf 11584834534455803985946) (lf 139103053766861) (lf 3309867)) (node (lf 87421711769747) (lf 1441185969645944864) (lf 1612349146651181094) (lf 3391851)) (node (lf 8338730055520019054755) (lf 5436448837) (lf 69826438324327) (lf 2031749))) (node (node (node (lf 303109) (lf 14362673238) (lf 303109) (lf 303109)) (lf 12819226795) (lf 12617996332616565440534) (lf 141304224751857)) (node (node (lf 3422740499) (lf 131957099724906) (lf 3422740499) (lf 3422740499)) (lf 846779546229620890) (lf 6376054815) (lf 3342661)) (node (lf 4093878293) (lf 5704818755) (lf 13355938164705535279146) (lf 3473779)) (node (lf 819750800901554310) (lf 5436465227) (lf 1080995317913600174) (lf 12483354682))) (node (node (node (lf 1188959098322862084) (lf 2031798) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 483379) (lf 51133398212635) (lf 3514795)) (node (lf 702645114753925252) (lf 139100906021037) (lf 1144036915530088654) (lf 3375445)) (node (lf 4228112411) (lf 56630687883331) (lf 8389501035) (lf 3441023)) (node (lf 10994736874783114616866) (lf 16040714439) (lf 8892402629997261095088) (lf 16912449543))) (node (node (node (lf 918828892453732484) (lf 835656) (lf 918828892453732484) (lf 918828892453732484)) (lf 4093943829) (lf 6241869909) (lf 3293455)) (node (lf 119307280507029) (lf 140200551866551) (lf 811043) (lf 3408225)) (node (lf 88521290514576) (lf 58829979639883) (lf 139104396091597) (lf 12482723845)) (node (lf 7315234859) (lf 5839167571) (lf 2072701) (lf 14362484822)))) (node (node (node (node (lf 1335429) (lf 14362542166) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 121510330671253) (lf 1720444884026638398)) (node (node (lf 401425) (lf 139652339056726) (lf 401425) (lf 401425)) (lf 105016045559979) (lf 1135028616763703500) (lf 3424565)) (node (lf 120409073885339) (lf 6644359235) (lf 16644964585) (lf 3178861)) (node (lf 95119098552483) (lf 14027432139) (lf 69826438324271) (lf 17046741118))) (node (node (node (lf 1351813) (lf 16107503728) (lf 1351813) (lf 1351813)) (lf 16040583343) (lf 122060287959190) (lf 141304157634800)) (node (node (lf 10403094675) (lf 16644964464) (lf 10403094675) (lf 10403094675)) (lf 8389107771) (lf 69825364451415) (lf 3408201)) (node (lf 10537361557) (lf 97926090784102505085681668) (lf 130307900334251) (lf 3187075)) (node (lf 128104984289417) (lf 6375989323) (lf 1657386792662171728) (lf 14228185172))) (node (node (node (lf 368657) (lf 116560715481146) (lf 368657) (lf 368657)) (lf 3959840787) (lf 12765570287955624935450) (lf 3211529)) (node (lf 1252017190627065862) (lf 138551150198940) (lf 1144036915261587614) (lf 3490133)) (node (lf 10805829783) (lf 118211393151171) (lf 7584194637) (lf 1105925)) (node (lf 129204227498147) (lf 5436465225) (lf 811091) (lf 1245201))) (node (node (node (lf 385055) (lf 16912449608) (lf 385055) (lf 385055)) (lf 105015642742935) (lf 51133398294605) (lf 3277079)) (node (lf 972865490711134356) (lf 140200551833759) (lf 7181459523) (lf 3514795)) (node (lf 2886000675) (lf 12175328519692063703115) (lf 1080994218401956012) (lf 14227767301)) (node (lf 7315234853) (lf 6107619411) (lf 1711436585126035516) (lf 1187942)))) (node (node (node (node (lf 1597575) (lf 16107372656) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 120960574849172) (lf 140203773386943)) (node (node (lf 1450129) (lf 16644784218) (lf 1450129) (lf 1450129)) (lf 103916399583387) (lf 1135028616360984732) (lf 3522875)) (node (lf 120409073868947) (lf 13624713411) (lf 1925227) (lf 3408241)) (node (lf 1368103) (lf 14027432133) (lf 132507192090831) (lf 1187975))) (node (node (node (lf 188423) (lf 12483739706) (lf 188423) (lf 188423)) (lf 7583703085) (lf 119311441764505) (lf 3219847)) (node (node (lf 801725406134829203) (lf 17047683198) (lf 801725406134829203) (lf 801725406134829203)) (lf 68723570860077) (lf 69825364418591) (lf 3162443)) (node (lf 14832378013) (lf 954875284410613892) (lf 1071986469458690250) (lf 3416479)) (node (lf 1044931881915957384) (lf 7449862223) (lf 132507192107241) (lf 14630838362))) (node (node (node (lf 1417361) (lf 128655343566906) (lf 1417361) (lf 1417361)) (lf 12550824099) (lf 121510733373595) (lf 3244301)) (node (lf 118208171548823) (lf 4228341791) (lf 193520355475488) (lf 3473751)) (node (lf 12819095707) (lf 44535120453701) (lf 8389501005) (lf 1089553)) (node (lf 129205167055019) (lf 62127843418185) (lf 1859763) (lf 1491089))) (node (node (node (lf 1433745) (lf 14227914836) (lf 1433745) (lf 1433745)) (lf 104465886920854) (lf 8389369941) (lf 3277083)) (node (lf 1269787) (lf 1144019321196232862) (lf 7315677221) (lf 3457381)) (node (lf 11208532131) (lf 129207314784459) (lf 62129856929895) (lf 14630469637)) (node (lf 12684992683) (lf 6107586579) (lf 141304224522429) (lf 16107315312)))) (node (node (node (node (lf 873787397950718084) (lf 1491112) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 1540282755446358086) (lf 140203706269886)) (node (node (lf 1812111379) (lf 16107044966) (lf 1812111379) (lf 1812111379)) (lf 102816351084699) (lf 8523604059) (lf 3547567)) (node (lf 1286173) (lf 15235375299) (lf 59930564976683) (lf 3506545)) (node (lf 100616656707747) (lf 15906480325) (lf 140203773485263) (lf 1376391))) (node (node (node (lf 1237127) (lf 14631223386) (lf 1237127) (lf 1237127)) (lf 132503030849705) (lf 136354006220952) (lf 3350935)) (node (lf 10182981046450943836164) (lf 1024061) (lf 140202699612367) (lf 3342667)) (node (lf 1302559) (lf 56629748359235) (lf 1071985919098699946) (lf 3539325)) (node (lf 58827831877675) (lf 13893198023) (lf 132507057856721) (lf 16107044871))) (node (node (node (lf 1679493) (lf 139650460008506) (lf 1679493) (lf 1679493)) (lf 4094058533) (lf 999920078253801626) (lf 3162383)) (node (lf 118209782210711) (lf 69823216705583) (lf 1859683) (lf 3440987)) (node (lf 14966841503) (lf 1477224663142137864) (lf 132507057873101) (lf 1376261)) (node (lf 1053944578930204834) (lf 132505178595533) (lf 17181909224) (lf 1187912))) (node (node (node (lf 1695879) (lf 138552693194836) (lf 1695879) (lf 1695879)) (lf 33539064422427) (lf 68725718556701) (lf 3309863)) (node (lf 50031738707987) (lf 516145) (lf 195719646969892) (lf 3424615)) (node (lf 12013854883) (lf 981897982156300482) (lf 62129856897103) (lf 15704563818)) (node (lf 15906250925) (lf 46734814781461) (lf 140754468700348) (lf 16912621692))))) (node (node (node (node (node (lf 548899) (lf 12483493946) (lf 548899) (lf 548899)) (lf 1433647) (lf 1531274456545656852) (lf 210015244632158)) (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 11584825526706189451290) (lf 139103053766813) (lf 3440941)) (node (lf 120407194837147) (lf 4765294659) (lf 1612345298024710182) (lf 3441003)) (node (lf 1351717) (lf 7315529805) (lf 61030076833871) (lf 16912449541))) (node (node (node (lf 565253) (lf 14631108698) (lf 565253) (lf 565253)) (lf 16040452267) (lf 122610110881943) (lf 141304291885304)) (node (node (lf 3422773267) (lf 16644915306) (lf 3422773267) (lf 3422773267)) (lf 855786745484361882) (lf 8523604047) (lf 3211591)) (node (lf 6241361941) (lf 5167980613) (lf 13355938164155175485482) (lf 3506547)) (node (lf 128104447402149) (lf 5436465223) (lf 1144046262788145326) (lf 589831))) (node (node (node (lf 684626317392527492) (lf 16912924796) (lf 684626317392527492) (lf 684626317392527492)) (lf 417827) (lf 50033349713947) (lf 3547567)) (node (lf 954848892909928580) (lf 139100906021021) (lf 1004422578034032798) (lf 3391829)) (node (lf 6375596059) (lf 56630687948871) (lf 7315742797) (lf 3473791)) (node (lf 102816082665643) (lf 16040845519) (lf 9445818464107209818288) (lf 16912539772))) (node (node (node (lf 253969) (lf 15704342600) (lf 253969) (lf 253969)) (lf 1387141673934684180) (lf 6241869901) (lf 3326223)) (node (lf 119307280507017) (lf 140200551866543) (lf 7181492323) (lf 3440993)) (node (lf 1335331) (lf 58829979607107) (lf 139104396091565) (lf 12483338298)) (node (lf 4094042157) (lf 6107603027) (lf 208915598770268) (lf 14630469649)))) (node (node (node (node (lf 1597573) (lf 14630977626) (lf 1597573) (lf 1597573)) (lf 3154468903) (lf 120960776315076) (lf 1720444884026638398)) (node (node (lf 663569) (lf 14630568026) (lf 663569) (lf 663569)) (lf 105016045559963) (lf 995415378645057692) (lf 3359035)) (node (lf 102815008776339) (lf 6644392003) (lf 136355549880488) (lf 3342701)) (node (lf 92370051022980) (lf 13758980293) (lf 69826438291535) (lf 139271))) (node (node (node (lf 1613957) (lf 2031784) (lf 1613957) (lf 1613957)) (lf 8781505959783715651750) (lf 118761685827734) (lf 3162371)) (node (node (lf 12013707411) (lf 138554572243056) (lf 12013707411) (lf 12013707411)) (lf 4094124077) (lf 69825364451407) (lf 3424585)) (node (lf 12684861595) (lf 117111747289283) (lf 131407411962059) (lf 3219847)) (node (lf 792726454291169416) (lf 7449731147) (lf 1657386792662171696) (lf 14362001415))) (node (node (node (lf 630801) (lf 117660227125306) (lf 630801) (lf 630801)) (lf 12550856883) (lf 12765570287405265141786) (lf 3227913)) (node (lf 100615582834835) (lf 138551150084252) (lf 6376104017) (lf 3359063)) (node (lf 12819112095) (lf 113263053914246) (lf 7584194605) (lf 1089543)) (node (lf 129205167038635) (lf 62127843434569) (lf 811059) (lf 1245329))) (node (node (node (lf 647199) (lf 17046683720) (lf 647199) (lf 647199)) (lf 104465887019174) (lf 68725718605909) (lf 3162395)) (node (lf 972861642219094152) (lf 860289795624386718) (lf 15772442819) (lf 3375461)) (node (lf 3422871587) (lf 120410416455883) (lf 1135037413930401964) (lf 14228168788)) (node (lf 90673421238059478307651620) (lf 5839151171) (lf 1711436585126035516) (lf 15704342545)))) (node (node (node (node (lf 1335443) (lf 2031768) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 990910679573102740) (lf 140754603065566)) (node (node (lf 1712273) (lf 138553095848026) (lf 1712273) (lf 1712273)) (lf 105015911276715) (lf 1826911) (lf 3350935)) (node (lf 837756402579759250) (lf 15235326147) (lf 61030211084363) (lf 3441009)) (node (lf 56628003266595) (lf 14832771277) (lf 132507192090799) (lf 1245191))) (node (node (node (lf 319495) (lf 1491016) (lf 319495) (lf 319495)) (lf 11216124826914795126800) (lf 136903762043033) (lf 3227907)) (node (node (lf 1220629) (lf 139654889193596) (lf 1220629) (lf 1220629)) (lf 68723570860061) (lf 122610245099727) (lf 3195211)) (node (lf 12684861589) (lf 116561924366468) (lf 1071986469458690218) (lf 3441021)) (node (lf 1044931881915941000) (lf 14027448523) (lf 141303419363561) (lf 835591))) (node (node (node (lf 1679505) (lf 131953878499386) (lf 1679505) (lf 1679505)) (lf 12550824083) (lf 122610245001371) (lf 3260685)) (node (lf 118209782161559) (lf 8523341883) (lf 1585318752055590944) (lf 3490135)) (node (lf 14966579355) (lf 1477224663142154308) (lf 8389500973) (lf 1187973)) (node (lf 129205167022243) (lf 7583965261) (lf 1851570) (lf 12482723857))) (node (node (node (lf 1695889) (lf 128657088397396) (lf 1695889) (lf 1695889)) (lf 855784546461073558) (lf 6241820701) (lf 3440925)) (node (lf 32437673631771) (lf 1144019320927797406) (lf 7315431461) (lf 3506533)) (node (lf 11476967587) (lf 120410416439491) (lf 69826572574827) (lf 14630821978)) (node (lf 15906218155) (lf 102157552558725185994768402) (lf 139104127525053) (lf 2031633)))) (node (node (node (node (lf 1089541) (lf 12483625018) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 1540282755446358038) (lf 141304359002361)) (node (node (lf 3422724115) (lf 2031718) (lf 3422724115) (lf 3422724115)) (lf 855787295844221098) (lf 6376087583) (lf 3391811)) (node (lf 1946378261) (lf 1017924579749298371) (lf 13355938164705535475786) (lf 3359091)) (node (lf 100617059377319) (lf 15906611405) (lf 140203773485231) (lf 1490951))) (node (node (node (lf 1368199) (lf 1491046) (lf 1368199) (lf 1368199)) (lf 132503030833321) (lf 136354006204568) (lf 3416479)) (node (lf 117108257235091) (lf 8389107741) (lf 140202699612319) (lf 3211601)) (node (lf 2214846491) (lf 47834058006599) (lf 1941613) (lf 3359103)) (node (lf 58827831894059) (lf 14966972619) (lf 141303419314385) (lf 16107233392))) (node (node (node (lf 1417373) (lf 14227767368) (lf 1417373) (lf 1417373)) (lf 3422855189) (lf 120960977551514) (lf 3211535)) (node (lf 6715326495144419672198) (lf 69823216705567) (lf 843875) (lf 3490139)) (node (lf 1318945) (lf 1663051) (lf 132507057873069) (lf 1376389)) (node (lf 1417261) (lf 114912791199888) (lf 17181909208) (lf 14227767313))) (node (node (node (lf 1433759) (lf 139652204838996) (lf 1433759) (lf 1433759)) (lf 94902964506261946789871642) (lf 121510733455565) (lf 3162411)) (node (lf 10404224882845128286226) (lf 516129) (lf 1603340847549022244) (lf 3457383)) (node (lf 15235080355) (lf 1053955576194228418) (lf 62129856897071) (lf 16107044869)) (node (lf 12684992677) (lf 1531274456545771588) (lf 1153060608667254972) (lf 17046683665))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1245256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719403) (lf 121510599237829) (lf 210015244632126)) (node (node (lf 139273) (lf 16644751446) (lf 139273) (lf 139273)) (lf 11584834533905444192282) (lf 139103053717709) (lf 3309873)) (node (lf 102814874558611) (lf 5033730115) (lf 1612349146650951718) (lf 3457387)) (node (lf 303139) (lf 6241755205) (lf 61030076833839) (lf 16912523388))) (node (node (node (lf 1122437) (lf 1376358) (lf 1122437) (lf 1122437)) (lf 12819226791) (lf 119311441649815) (lf 141304291885296)) (node (node (lf 5570256915) (lf 138554169589866) (lf 5570256915) (lf 5570256915)) (lf 1548349) (lf 8523603999) (lf 3342663)) (node (lf 6241624093) (lf 5704851525) (lf 131407546245323) (lf 3252619)) (node (lf 128104447402121) (lf 6376005711) (lf 1144045712696787118) (lf 1105992))) (node (node (node (lf 756683911430455428) (lf 17047142526) (lf 756683911430455428) (lf 756683911430455428)) (lf 417811) (lf 12765570287955625001034) (lf 3383707)) (node (lf 954848893111279748) (lf 103916332482716) (lf 1144036915530088606) (lf 3424597)) (node (lf 6375858207) (lf 98530627489893313900199942) (lf 7315742765) (lf 3506559)) (node (lf 129204361732267) (lf 8781650092566125297862) (lf 9445818464106941382832) (lf 17046683655))) (node (node (node (lf 385041) (lf 16107044936) (lf 385041) (lf 385041)) (lf 105015642841239) (lf 8389369947) (lf 3277077)) (node (lf 119307280490633) (lf 140200551866527) (lf 6913024067) (lf 3473761)) (node (lf 2617548835) (lf 12175256455500821782594) (lf 1135039063399416012) (lf 589829)) (node (lf 7315267629) (lf 5704933443) (lf 208915598770236) (lf 14630920282)))) (node (node (node (node (lf 1204359) (lf 1245286) (lf 1204359) (lf 1204359)) (lf 4228243499) (lf 120960776315028) (lf 141304358887647)) (node (node (lf 1187977) (lf 128657491050586) (lf 1187977) (lf 1187977)) (lf 103916399648939) (lf 1135028616763703452) (lf 3391803)) (node (lf 120407194820755) (lf 97322144410151951708749891) (lf 16108036264) (lf 3285391)) (node (lf 94569074278532) (lf 14832738507) (lf 69826438291503) (lf 1187847))) (node (node (node (lf 1105927) (lf 16912810108) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 122060220711062) (lf 3187075)) (node (node (lf 10403111059) (lf 139654083887216) (lf 10403111059) (lf 10403111059)) (lf 4094124061) (lf 69825364451359) (lf 3457353)) (node (lf 14832345243) (lf 112163408068740) (lf 131407411962027) (lf 3375485)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 1657386792661942320) (lf 14362402902))) (node (node (node (lf 9887797121271134814212) (lf 119859250413626) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12282388643) (lf 122610379350219) (lf 3178765)) (node (lf 118207768879251) (lf 1564735) (lf 6376005665) (lf 3408215)) (node (lf 14966595743) (lf 117661100425350) (lf 68727060930637) (lf 1106053)) (node (lf 102816082649251) (lf 7583965263) (lf 679987) (lf 1376273))) (node (node (node (lf 9961593105864873607174) (lf 117661971955796) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 104465887019158) (lf 51133398294557) (lf 3195163)) (node (lf 972865490711134344) (lf 1144019321196298414) (lf 15772442787) (lf 3391845)) (node (lf 3422904355) (lf 129206509478091) (lf 1135039063399170220) (lf 14362001413)) (node (lf 11879686315) (lf 5839151123) (lf 141304224653533) (lf 15704662122)))) (node (node (node (node (lf 1597587) (lf 16912679036) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 1761367) (lf 140754603065534)) (node (node (lf 1204243) (lf 139652607492186) (lf 1204243) (lf 1204243)) (lf 105015911276699) (lf 6376087639) (lf 3408193)) (node (lf 981871590655615122) (lf 13624729795) (lf 61030211084331) (lf 3457393)) (node (lf 1324083581831888902) (lf 15906513101) (lf 140203907735759) (lf 1245319))) (node (node (node (lf 581639) (lf 14228570196) (lf 581639) (lf 581639)) (lf 97318524526761) (lf 136903762026649) (lf 3260675)) (node (lf 5704425491) (lf 499757) (lf 140202699612375) (lf 3244363)) (node (lf 14832345237) (lf 1630279) (lf 1071986469458493610) (lf 3473789)) (node (lf 1400875) (lf 14966989007) (lf 141303419363505) (lf 1106022))) (node (node (node (lf 1286277) (lf 16644522042) (lf 1286277) (lf 1286277)) (lf 837769598262853778) (lf 122060556427466) (lf 3293453)) (node (lf 100615985488019) (lf 8523341871) (lf 193520355377184) (lf 3359067)) (node (lf 12819095703) (lf 1477220814650114056) (lf 110016824881924623630434348) (lf 1245189)) (node (lf 837765199746654370) (lf 7583965257) (lf 141303956185305) (lf 12483436602))) (node (node (node (lf 1302663) (lf 131955623329876) (lf 1302663) (lf 1302663)) (lf 1531963) (lf 8389369933) (lf 3211559)) (node (lf 50031738724379) (lf 4228358193) (lf 195720318304324) (lf 3359079)) (node (lf 15235063971) (lf 129207314800843) (lf 62129856929839) (lf 835589)) (node (lf 11879686309) (lf 1744981) (lf 140754468831452) (lf 2031761)))) (node (node (node (node (lf 73733) (lf 1376328) (lf 73733) (lf 73733)) (lf 16040468655) (lf 1540278906820018198) (lf 141304359002353)) (node (node (lf 5570207763) (lf 16912449638) (lf 5570207763) (lf 5570207763)) (lf 855787295844221082) (lf 6376054863) (lf 3178821)) (node (lf 6241361947) (lf 1613893) (lf 13355938164705535475754) (lf 3391859)) (node (lf 100617059360931) (lf 8707854109071898132676) (lf 1144046262788374734) (lf 1491079))) (node (node (node (lf 1630343) (lf 15704965226) (lf 1630343) (lf 1630343)) (lf 1080961229026328720) (lf 1794139) (lf 3449251)) (node (lf 117108525670547) (lf 8389107757) (lf 140202699579599) (lf 3342673)) (node (lf 2214846487) (lf 56630151028807) (lf 7584194667) (lf 3383707)) (node (lf 58827831861283) (lf 16040714443) (lf 141303419314353) (lf 2031623))) (node (node (node (lf 1679517) (lf 14362001480) (lf 1679517) (lf 1679517)) (lf 499749) (lf 122060489179290) (lf 3244303)) (node (lf 7895918115861830975622) (lf 105015911309487) (lf 876643) (lf 3318163)) (node (lf 270367) (lf 58829979623499) (lf 139104127639757) (lf 1490949)) (node (lf 3288703019) (lf 131955422773392) (lf 16712007896) (lf 14228267092))) (node (node (node (lf 1695903) (lf 119861129461846) (lf 1695903) (lf 1695903)) (lf 11584834534455804051498) (lf 139103053766869) (lf 3195179)) (node (lf 10404368998033204142098) (lf 4228259873) (lf 195720318058532) (lf 3506535)) (node (lf 12013887651) (lf 5167996997) (lf 69826572574799) (lf 16107217008)) (node (lf 15906218149) (lf 1531274456545771540) (lf 139104060407996) (lf 17046839422))))) (node (node (node (node (node (lf 1204357) (lf 14228324436) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 121510599237781) (lf 210015244501054)) (node (node (lf 270353) (lf 138552827412566) (lf 270353) (lf 270353)) (lf 105016045559987) (lf 139103053717661) (lf 3391797)) (node (lf 120407060603027) (lf 5033746499) (lf 136905372803241) (lf 3506539)) (node (lf 368677) (lf 7315628109) (lf 69826438324303) (lf 17046683653))) (node (node (node (lf 1220741) (lf 15704850538) (lf 1220741) (lf 1220741)) (lf 16040452263) (lf 122060287959238) (lf 141304291852528)) (node (node (lf 10134659219) (lf 139653681234026) (lf 10134659219) (lf 10134659219)) (lf 499771) (lf 52232909938767) (lf 3375433)) (node (lf 85837127663781805736280084) (lf 5704884293) (lf 130307900334283) (lf 3449251)) (node (lf 128104447385737) (lf 5302214727) (lf 1974385) (lf 14227767303))) (node (node (node (lf 237585) (lf 12482838586) (lf 237585) (lf 237585)) (lf 3959840803) (lf 12765570287955625000986) (lf 3178761)) (node (lf 1237015) (lf 138551150198956) (lf 1144036915530023070) (lf 3473749)) (node (lf 10805829787) (lf 98531217785703672605851654) (lf 8389533805) (lf 3539327)) (node (lf 102815948431523) (lf 1712209) (lf 9445818463007429755056) (lf 17046757502))) (node (node (node (lf 647185) (lf 2031688) (lf 647185) (lf 647185)) (lf 100617327796375) (lf 6241869853) (lf 3211543)) (node (lf 720660063086346376) (lf 140200551833775) (lf 6913024035) (lf 3490145)) (node (lf 2885984291) (lf 12175328513094859710530) (lf 1135039063399415980) (lf 1089608)) (node (lf 4094009381) (lf 5704933395) (lf 208915598639164) (lf 835601)))) (node (node (node (node (lf 1335431) (lf 15704719466) (lf 1335431) (lf 1335431)) (lf 7449468971) (lf 118761551593620) (lf 141304358756543)) (node (node (lf 1319057) (lf 131956025983066) (lf 1319057) (lf 1319057)) (lf 103916399648923) (lf 1135028616763637916) (lf 3440955)) (node (lf 120409073901723) (lf 13356277955) (lf 16644907176) (lf 3375473)) (node (lf 94569275629700) (lf 15906480331) (lf 140203907735787) (lf 1105937))) (node (node (node (lf 73735) (lf 17047027838) (lf 73735) (lf 73735)) (lf 7583703087) (lf 136903762043093) (lf 3195139)) (node (node (lf 12013756563) (lf 16913465468) (lf 12013756563) (lf 12013756563)) (lf 8389107771) (lf 69825364418639) (lf 3490121)) (node (lf 10805813397) (lf 116561454579844) (lf 129207851638955) (lf 3391869)) (node (lf 1044928033423917192) (lf 7449731143) (lf 1657386792527724592) (lf 14630469639))) (node (node (node (lf 1286289) (lf 12483084346) (lf 1286289) (lf 1286289)) (lf 12282388627) (lf 122610379350171) (lf 3195149)) (node (lf 100615985504407) (lf 4228341807) (lf 193520355475536) (lf 3424599)) (node (lf 10671579287) (lf 117661570228358) (lf 68727060930605) (lf 1187845)) (node (lf 129204361715875) (lf 5436448841) (lf 203416228479026) (lf 1376401))) (node (node (node (lf 1302673) (lf 119860995244116) (lf 1302673) (lf 1302673)) (lf 100617260679318) (lf 6241820749) (lf 3244315)) (node (lf 972865490711117960) (lf 1144019321196298398) (lf 128658095751330) (lf 3424613)) (node (lf 6644129827) (lf 120410282221763) (lf 1957999) (lf 14362386518)) (node (lf 11611234469) (lf 6107586627) (lf 141304224653501) (lf 16107044881)))) (node (node (node (node (lf 1597603) (lf 17046896766) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 52232641470535) (lf 140754602934462)) (node (node (lf 1543675923) (lf 15704342630) (lf 1543675923) (lf 1543675923)) (lf 105015911211163) (lf 6376087631) (lf 3522881)) (node (lf 981886983818403986) (lf 15235342531) (lf 59930565173291) (lf 3482023)) (node (lf 96218610196643) (lf 14832738501) (lf 140203907735727) (lf 1376263))) (node (node (node (lf 1122439) (lf 14362787926) (lf 1122439) (lf 1122439)) (lf 132503030849709) (lf 119311374647448) (lf 3326211)) (node (lf 5704491029) (lf 499741) (lf 122610245099679) (lf 3260747)) (node (lf 14832607389) (lf 47833655337027) (lf 1062978719843958954) (lf 3506557)) (node (lf 58827026571307) (lf 16040730831) (lf 141303419347177) (lf 15704580202))) (node (node (node (lf 1417349) (lf 138550948364346) (lf 1417349) (lf 1417349)) (lf 417813) (lf 122060556427418) (lf 3326221)) (node (lf 118209782145171) (lf 8523341855) (lf 193520221159456) (lf 3391835)) (node (lf 14966579351) (lf 1477224663142154248) (lf 139104396091627) (lf 1245317)) (node (lf 1053937981860438178) (lf 101553901283135817486237712) (lf 140754200363224) (lf 589841))) (node (node (node (lf 1433735) (lf 16644735060) (lf 1433735) (lf 1433735)) (lf 34638710399019) (lf 8389369885) (lf 3227943)) (node (lf 50031738740763) (lf 4228358177) (lf 195720318304292) (lf 3408231)) (node (lf 11476983971) (lf 129207314768067) (lf 69826572574823) (lf 1089638)) (node (lf 12685025453) (lf 51132995624981) (lf 140754468831420) (lf 16912449553)))) (node (node (node (node (lf 172037) (lf 14228455508) (lf 172037) (lf 172037)) (lf 11745452199) (lf 1540282755446259734) (lf 141304358969585)) (node (node (lf 1812127763) (lf 17046683750) (lf 1812127763) (lf 1812127763)) (lf 855787295844155546) (lf 8523604055) (lf 3195205)) (node (lf 2214830101) (lf 4899512387) (lf 109411845445267746617638954) (lf 3424627)) (node (lf 783718705347707014) (lf 1695823) (lf 1144046262788374702) (lf 12482723847))) (node (node (node (lf 1122313) (lf 16107618416) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 51133398278171) (lf 3482023)) (node (lf 117108525703317) (lf 8389107741) (lf 140202699579551) (lf 3277139)) (node (lf 2080595991) (lf 56630687899719) (lf 68727060930667) (lf 3408255)) (node (lf 10994520702001000833058) (lf 14966972615) (lf 9445818464107210014896) (lf 2031751))) (node (node (node (lf 1679533) (lf 14630469704) (lf 1679533) (lf 1679533)) (lf 303125) (lf 1810525) (lf 3260687)) (node (lf 7896026205551422750854) (lf 105015911309471) (lf 811075) (lf 3375457)) (node (lf 270365) (lf 58829174300739) (lf 139104127639725) (lf 1491077)) (node (lf 3020251173) (lf 131955422757008) (lf 140754200363224) (lf 14362001425))) (node (node (node (lf 1695919) (lf 14362132566) (lf 1695919) (lf 1695919)) (lf 11584834534455804051482) (lf 121510733455517) (lf 3244331)) (node (lf 10404369013426501148690) (lf 401441) (lf 1612349146651181126) (lf 3359083)) (node (lf 15235113123) (lf 7315497035) (lf 69826572574767) (lf 2031621)) (node (lf 15906349229) (lf 1531270608053633044) (lf 2089087) (lf 1376408))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22d6089800700c1 0x14c245bc0d30855 0x1cca45cc3130622 0x22f62f188bb8c7a) (w 0x196a45fc65b00d9 0x14036862f0e56 0x230e15c85e49183 0x12e422a48c58a8e)) (q (w 0x182464c375118f 0x13fa465c55f0aba 0x1ca432648cd8dea 0x14467c04d0c56) (w 0x62469c0b711a3 0x14da46ac4eb09da 0x1246bc4eb06ee 0x15c4280462b8c56))) (q (q (w 0x134318864e91b3 0x18232dc65b0c9f 0x14cc29c81ff071e 0x944129801891b7) (w 0x237e16188ca91bb 0x233a470c48100c1 0x2332467c005030e 0x191436048cd8c8a)) (q (w 0x12472c3fb11c7 0x238c36548e78c5e 0x23ae31f86f091d3 0x44422b48ed89ea) (w 0xa740ac845691df 0x23ce09b829c91e3 0x23d617284bf0c31 0x184a47bc7170df5)))) (q (q (q (w 0x23ee2ca88f98c3a 0x23f617282e30101 0x17d247fc1c3053d 0x13742914901871e) (w 0x241630f86129207 0x1bfa483c2290101 0x146c37fc72d0e7a 0x242626e85411186)) (q (w 0x242e26e85410a35 0x243626e853d0a39 0x241a487c1d30a71 0x1ca434e49078782) (w 0x8140df49118d62 0x244e2178428840b 0x18c431784df0009 0x24061c68900922b))) (q (q (w 0x14da48bc3e30b9d 0x4dc247838d0736 0x246e26d84f69233 0x1bd248ec32509f1) (w 0xd0c20c491f8e7a 0x1d02253c3e9094e 0x248e36789218e4e 0xd0c20c83b109fd)) (q (w 0x1abe32086ae924b 0x19da345c6450d15 0x136c27c46778e4a 0x24a619e84fe924f) (w 0x10b2495c4650bcd 0x1cf439d492d896a 0xd6430286a7125f 0x1b0a498c3d50aee))))) (q (q (q (q (w 0x24d635489338e62 0x24de37887170d8d 0x1904364493987fe 0x24f61bb845c9277) (w 0x1bda49fc4990c0d 0x10bc2ed49418c76 0x251621785dc9287 0x100a4a3c7310e5d)) (q (w 0xdd422e494988e2 0x179a4a6c4b31297 0xf841ff494f8552 0x16aa4a8c023003e) (w 0x254e39d86450e1e 0x2556322873b0c0d 0x255e20c83af0c05 0x19b24acc5471235))) (q (q (w 0xec4302466d8e56 0x1ca4335495b8c0e 0x158e2b180608cd7 0x1a1a4aec7310dd9) (w 0x238c39d46878e62 0x179c320873691c7 0x89404046418d92 0x258649786de92bf)) (q (w 0x127c30349638c06 0x92c170829c92cb 0x136c2bb850092cf 0x25ae4a8876892d3) (w 0x13fa4b6c4db0a05 0x25c62bb896f89b6 0x1906238864112a1 0x158a4b9c24b0539)))) (q (q (q (w 0x8449345618ac2 0x24e448e45638046 0x191437584f8924f 0x1baa4bac6050e76) (w 0x162c3014977925e 0x25ee08882a292f3 0xd2a4bec5470bc5 0x74498497f861e)) (q (w 0x1cc437049318046 0x158c3ba49818d86 0x1bd439e86a69307 0x261e1ea84d4930b) (w 0x198a4c4c2af04fd 0x252231cc06d0c72 0x1792331c023003e 0x262e15489498a8e))) (q (q (w 0x138c4c6c33f09fd 0x26462838624931f 0x1d0a4c9c15b01d9 0x15dc37886050c7e) (w 0x1baa4cac7750ac6 0x238c4b24997923e 0x238e21a876912a2 0x1b3a4ccc73d0d95)) (q (w 0x248c20c499b8e4e 0xcfc24f8965133b 0x191439d8964933f 0x268e2c789049343) (w 0x260a4b5c43512d5 0x2696363863f0de2 0x1d544d3c4330bb9 0x26ae497872c9353)))))) (q (q (q (q (q (w 0x1352320c2b90c81 0xf54471849f05f6 0x188430d877b0f0e 0x18ec37086410f06) (w 0x25ac3b487650d86 0x26a43b685dd086a 0xbe44ca46418eaa 0x1e1c2bb83d50b5a)) (q (w 0x1ccc46287830c36 0x1bbc31d863d0e22 0x1d943bd85630dda 0x19043ac85070eea) (w 0x26944a842f98efe 0x10d421987690eda 0x9ba320c7550bb6 0x25ae28188e38322))) (q (q (w 0xbe63bf82f90c81 0x1b1c31f86f109f1 0x1ab638b86ac8c83 0x10aa4cac19904dd) (w 0x120c47049a58862 0x2224217887a91c3 0xf421687ac9353 0xe5c19849ad8072)) (q (w 0x26c64808378935f 0x15824d9c4db1135 0x26d62fc85f7090e 0xb1e164805b058d) (w 0xb26188838b0661 0x2342358c7290d61 0x3d407c836306ba 0x6e40de8447088a)))) (q (q (q (w 0x13d449b83fa936f 0x22f437749b9864a 0xc944dec4f51377 0x270615c85e6937f) (w 0x178a4e1c5c70fe1 0xcfc20c49c58a82 0x18ae316862a938f 0x18b631d872f1185)) (q (w 0x1f9249cc93909e9 0xc9427a49c988aa 0x124c24c89c89397 0x1936326804c9393) (w 0x1fd44e6c4350f95 0x1f6419287dd139f 0x1bb43f684dd09ea 0x274e1f087e093a3))) (q (q (w 0x14ec2e385070fe9 0x2746049809113a2 0x2340d985d50fe9 0xdfc1b249d58122) (w 0x27421bfc5230a3a 0x1c3a4e8c18313aa 0xcfc1ea85a9119a 0x1f7421787e1119b)) (q (w 0x13d43fa87d9064a 0x11f426149d58dda 0x14f42b889d493af 0x1fb426e89d10fe2) (w 0x196e32d806c93a3 0xc8447349d582be 0x1cac31746318c62 0x239e00286750c5f))))) (q (q (q (q (w 0x13744ecc53d09e9 0x1f6419287dc93b7 0x27443f449dd885e 0x277e31085f493a3) (w 0x270a4f0c5410bc9 0x24c048853b0a7a 0x27464e887ce9387 0x13742a1832709e9)) (q (w 0xf941f388d093c7 0x178a4f3c47313cb 0x27ae2a089e988e2 0x13d24f6c3eb0c55) (w 0x160428049ef8646 0x27ce19f850293e3 0x27d6048808d0365 0x16a24fbc3d50b5d))) (q (q (w 0x22ec37749f987aa 0x1fc446c87e89177 0x6ac0d981910a0e 0x27824fdc091011a) (w 0x27ec3e749fd9176 0x274431d86f70fea 0x27463f684dd0306 0x15cc4fdc49f0c05)) (q (w 0x28062c084fe93ff 0x1bac27b4a03867e 0x1a5a502c73b0c8a 0x13bc2e946438c86) (w 0x281e30e85f48d2f 0x24fa504c61d0bed 0xdec22e493f85a6 0x283626e84f69417)))) (q (q (q (w 0x28162b98a050c05 0xff2507ca030fd1 0x127c3fe4a1187c2 0x285621a87f49427) (w 0x1f641f08325124d 0x1f743fa84330fc2 0x137405987cb142a 0x1fe2493c9d10fda)) (q (w 0x270e2a089c30c42 0x124c50ac56f0c25 0x1b2c37a841909fe 0xcfc30f87ed09ba) (w 0x17542d285c2942f 0x1cc038853b1386 0x28663f680930122 0x281250dc9cd0fb9))) (q (q (w 0x180a502c4dd0a7a 0x15bc27f4a1d8ae6 0xfec19287d8943f 0x18fc36383e11443) (w 0x133a511c45f0de2 0x289e1ea8a25892a 0x1f7423e87d90fca 0x1bb431d86e11446)) (q (w 0x15a42fa845f0fe2 0x1bb62ea805100a6 0x286a511c3e107f5 0x1f643f48a1707c2) (w 0x1bb637586450dda 0x1bb43ec891d1435 0x1bb64e887ed09ba 0xf84192847107f5))))))) (q (q (q (q (q (q (w 0x18fc36389cd0fba 0x1fe42a084f70de2 0x1fb426e89d10dda 0x265c50746ed8fb2) (w 0x1fc450c87d909ee 0x1bb43fe849f140a 0x1bb64e887ed09ba 0x180c2b5856f0b81)) (q (w 0x24402980510c42 0x15bc4fd456b8126 0x191439d856b0b8a 0x1fc44e184f70dd6) (w 0x24c048849f140a 0x1fb437689d109ba 0xc941fd456b8ffa 0x14f44e187f08de3))) (q (q (w 0x281619f87d89387 0x1fa42b78a0f89fe 0x24c048861f0b8a 0x1bac32286f50ad6) (w 0x274437689c309ee 0x170a2b5c7ed09ba 0x24c048858f0aae 0x191436f84d08ddb)) (q (w 0x23a41fd46cb8d96 0xf8419f83250832 0x1f844e1c7d911d3 0x1c7250cc7e90fba) (w 0x13ba50dc6cd0e62 0x173a514c013002a 0x286238dc6450e36 0x9fa50cc49308be)))) (q (q (q (w 0x13c2484a2b854e 0x34c0764a2d80a6 0x28c639386f8945f 0x250438e4a338e82) (w 0x28d61ea84ce9283 0x13d251bc91f0d81 0x15dc3f44a398a76 0x191439d86031477)) (q (w 0x180a51eca350dbe 0x18f637c863d0e82 0x1f6251fc5770c05 0x1ff422f8493147a) (w 0xc9451c85c2947b 0x1c426e87d90b4a 0x1444049809100e6 0x191437587f50c42))) (q (q (w 0x16043f445a58e76 0x1fb43fe85a50c06 0x1f544b987d08b4b 0x171c31087f492e7) (w 0x29062ab80930122 0x1fd4521c5070f9d 0x28f43f885a51482 0x169651687dd0926)) (q (w 0x28642d284b50915 0x174a2d2c053009e 0x34c4d24a199452 0x18fc37284ce947b) (w 0xcd450f463f8e2a 0x290630d8942943f 0x13fa487c4ed121d 0x1fd2522c57109c6))))) (q (q (q (q (w 0x12d424785a51482 0x131a520c04f00a6 0x1694039806f08fa 0x23c0468a2e948f) (w 0x29264a386e0945f 0xa72525c4d10bce 0x1f5412584c7089e 0x1cec30382cd05a6)) (q (w 0xae42f3872d0c8a 0x1bc028804f0596 0x1fe4249845f00e6 0x290652087fd148e) (w 0x291e31d872f1381 0x179a526c9ab0c05 0x1cb44e04a4f9356 0x14c2322c73b0c8a))) (q (q (w 0x1cf43874a518b46 0x16a452ac73b14a7 0x290652087d094af 0x132252cc91f0e59) (w 0x296e520807300de 0x1694039806f13ad 0x1cbc2f149d79482 0x266436f4a418c76)) (q (w 0x290c4e685d694bb 0x1fd22d2c5a50fea 0x169652d85a50c3e 0x297e029804f091d) (w 0x1f62530c5470bd5 0x18ec37084cf07aa 0x124c22f894f0e5e 0x275c3fc85a50fe2)))) (q (q (q (w 0x259c227848e8b4b 0x13c16585a50faa 0x296c4eb805300a2 0x23542d045a58fa2) (w 0x1cc03887910ea6 0x275e2a384f48c77 0x17c4028804f0595 0x235c14c845c94b7)) (q (w 0x18ec2e94a6386ee 0x1bfc28e463b8222 0x299e29e84f694cb 0x1f42534c58f0c31) (w 0xa72535c5d30496 0x123c53585d10c76 0x1fd430d861f0c32 0x1694029804f14b6))) (q (q (w 0x296e4e287ec8c77 0x18ee31d82e10fa1 0x1b9a535c53f0bc5 0x1bec27f4a6d8dd2) (w 0x106436886fb8e2e 0x122a538c33f14df 0x273e0278053139e 0x25ba32ec65d00d9)) (q (w 0xb4c3024a73867e 0x237646e81d494eb 0x29de19f83d506a5 0x16b438ac7170e29) (w 0x295c50e4a798e86 0x2b42144a7b8ae6 0x1f54125829d022a 0x1bc02782d30fa2)))))) (q (q (q (q (q (w 0xb4c4b94a7d859a 0x25c43f44973859a 0x181c3a087270df2 0x109c19a87e50932) (w 0x18f44b84a7d94fa 0x2594078897294ff 0x1ba436b8745088e 0x133c37086e70e62)) (q (w 0x1f841f487d907aa 0x273c2d2845f14fa 0x126431087f10be2 0x297c3f2861b0ffa) (w 0x180c490871e8dcf 0x136c2bb89218b9e 0x1b9c4e785da92e7 0x273e12a85d28dcf))) (q (q (w 0xd2c00a8017062e 0x29f647b86d094bf 0xd4a373c6e70fe9 0x272a540c3d5064a) (w 0xa8a4e5c4db0a8e 0x163c52d4a838a5e 0x2a1613385d294b7 0x14cc1bb817d11b9)) (q (w 0x1aaa0bec5d30a62 0x14bc22e46ab8e4e 0x1bee37d874291bb 0x1f843e88a2f0f95) (w 0x2a1e30d85da945f 0x28bc544c4330f95 0x180a517c7e10fea 0x2a2e36986e90e8a)))) (q (q (q (w 0x1242546c7270ddd 0x2a3e0278053139a 0x13d2548c24b0ba5 0x29043884937926e) (w 0x22f43624a418b52 0x2a4e19288bd87f6 0x2a4a362c7270d89 0x92c1394a938a8e)) (q (w 0xc7437784f4952b 0x184c3fe4a978e4e 0x1fe254cc56f0aee 0x275a54dc45f12fa) (w 0x2a6a54ec31d09b6 0x13fc37b87310e5e 0x1fa450287e909b6 0x6442814a9f945e))) (q (q (w 0x29c1378a051543 0x2a742e888d5081e 0x1be42b684db02fa 0x2a6c39987270dde) (w 0x1ff431d861905d6 0x15c42bb8a990fda 0x169c5478a9f0ade 0x1443a9879100a6)) (q (w 0x1fa42d2807100de 0x1b9c51687f9145e 0x1f44166827082fb 0x140c4b280c70322) (w 0x1b3c37c873b083e 0x1ccc39687270e7a 0x1f6429d833f0bc6 0x24c0488a430b82))))) (q (q (q (q (w 0x1ff424f87e909b6 0x241231dc56f120a 0x1d044fd87fd14b6 0x1be439887270e5e) (w 0xcfc31d84ff0dee 0x1fe43f484db0fb2 0x1fc451785a508be 0x239450b417d82fa)) (q (w 0x1fa422f87d9064a 0x11f43ee8a2f07c2 0x270a31dc6e702fa 0x1fa422f87fd093e) (w 0x5f423e87dd145e 0x1bb431d46cf8dce 0x18ee0be86210d9e 0x283a376c61b0c25))) (q (q (w 0x60c48d46ef89b6 0x2a643778a2e8df3 0x1b3c30d85a50fd2 0x169631d87f102fa) (w 0x1bdc39886c31441 0x11f43ee83e10b4a 0x5f4373845f145e 0xd4c49a83fa82fb)) (q (w 0xf5419f85a5864a 0x1b0e17082728c77 0x19a2320c64107f5 0x1b4064865f0e1a) (w 0x1b3e31486128cd3 0x1b9e013802b0821 0x1bbe2e78a1b0831 0x1cee01381330ac1)))) (q (q (q (w 0x235627f899709e9 0x1c82472c31106f5 0x1ca432c48ed91da 0x173c4a084fe8cb3) (w 0x4ac22d4941867e 0x136c26e88969387 0x285e52f842c941f 0x185a50dc7bf0101)) (q (w 0x28b61748a21897e 0x296e3d088310102 0x288604088fd1441 0xe401d86c30f39) (w 0x176252dca5b1442 0x10545174a5f8b62 0xf6c1c985f4945f 0x23b448b45b98b72))) (q (q (w 0x10bc20648ed864a 0x208c476881e951f 0x20c254cca0f103a 0x2a7654c8a9b8482) (w 0x17cc2ab873b151e 0xbac10d85c30a76 0x2a7e3cc80808be7 0x141c2dc85f305ce)) (q (w 0x184c25e84bf096a 0x176430f8a2f0c2a 0x7dc16245b98c3e 0x8fc1208a5a8be7) (w 0x2a8e28385d894b7 0x297c5034aa58c3e 0xb1252fc61f0b72 0x122a553ca5f026e)))))))) (q (q (q (q (q (q (q (w 0x12fc30b81551226 0x2a9c02f87990102 0x28bc2dc85950b2e 0x297c09b8aa50c3e) (w 0x10b418a837a954f 0x2040a8815508ba 0x12d42408617135a 0x187c20a8a5f154e)) (q (w 0x165c2ca858f145e 0xf8c3784a5f8b72 0x9c015840e954f 0x2a72555c9b51553) (w 0x2aac54f8a9d85ce 0x185425a84bd097e 0x175c28385b10c26 0x28242ab853b145e))) (q (q (w 0x1ea254fc61f14be 0x23b63d287b111da 0x12f45078a5b0102 0x2a7430a4aab897e) (w 0x296c54c4a9d8b2e 0x28bc54e8aab11f6 0x297c50485570a76 0x2a6654f842f0c3e)) (q (w 0x23ea476ca0f11d9 0x2a8c54c4a9d897a 0x23b45104a998c3e 0xb8c30a48ed94b6) (w 0x2a644768aab8b2e 0x23b654e861f145e 0x1b2448b86e90e45 0x1ea419283e307f6)))) (q (q (q (w 0x296c51087a50f62 0x282422f8a5f1556 0x28bc476853b0bea 0x1b265078a9d0c3e) (w 0x141c55587991441 0x1b2421785d7153e 0x1b2654e861f145e 0x23f429a80111361)) (q (w 0x282430a85b90512 0x28bc30f85570b1e 0xec4af45b9953a 0x16e62dc86c891db) (w 0x2041748155142d 0x184c4d688fd0b2e 0x10542dc84b50c2e 0x16e654e861f145e))) (q (q (w 0x173a364c351099d 0x136c4dc471d8e3a 0xe561ca83da91fb 0x16a248bc2a910a1) (w 0x257e1ea85710a7e 0x26b602e805f0589 0x26e6243848500c1 0xbb250bc22303ad)) (q (w 0x244a176c2ef00f6 0x182177c15502b2 0x11540ff812b1202 0x11f42fc8a2188ae) (w 0x17402d8568945f 0x159402f856694b7 0x1b432c86468acb 0xa6c09588da8acf))))) (q (q (q (q (w 0x251c3884a5f8546 0x16ac54ec5e51533 0x2ab626d8500953f 0x1bd2557c3e910dd) (w 0x294e2d486f594a6 0x6aa54fc547153d 0x1862558c22d0322 0x124c2134ab3896a)) (q (w 0x2ade0e9829a956b 0x126455cc5810c05 0x2af64d585e49577 0xa6a55fc4650bc5) (w 0x632560c17902ee 0x4a40614ac382e6 0x14f44394ac58152 0x1a7e395869e958f))) (q (q (w 0x1924317c62f0009 0x2a7654e85a89593 0x27ea565c9470d99 0x21ba52bc3d514ae) (w 0x1cbc4a44acd88ca 0x172427a472f8e62 0x13436e86549293 0x11dc15f85e68cab)) (q (w 0x2b462498616959f 0xa6a32cc65900d9 0x156c0304ad38396 0x54c14e4ad58ab2) (w 0x1c06398870095af 0x1c12344c7270d11 0xdd41e247058e2e 0x2b661a885a88e2f)))) (q (q (q (w 0x2b6e2df83b70b8d 0xb2a56ec3750a6d 0x4dc2488adf80be 0x2b8e0f6823c95c3) (w 0x2392164c02b0591 0x9c56248e58716 0x62e014818a958b 0xcca0c6c0290319)) (q (w 0xac19643338056 0xcc60158330865b 0x6820cfc03b033d 0x23c0b041a18076) (w 0x63e014818e82c3 0x31211ec0910479 0xe406f40c5804e 0x37601c80dc81bf))) (q (q (w 0x241a06dc03901b5 0x7741024907807a 0x10e01b8042840b 0x302061c0270185) (w 0x24c1ed40c1804e 0xf7e04983de87b7 0xcba022c0370089 0xf41a5432f8056)) (q (w 0xd3e01e834e8697 0xf721a6c03d0699 0xac4d743dd8126 0x25fe01e897e8057) (w 0x2b8a1cac0930729 0x7bc56149af8122 0xf5e04583d69587 0xca2020c01d0081)))))) (q (q (q (q (q (w 0xd41a343298046 0xd1601a8344868f 0x3220cac0330329 0x7c05c40c98062) (w 0x8ce04482328173 0x2862571c571131d 0x136c46a4a19815e 0x18ce319800491ab)) (q (w 0x1231ac6350009 0x194c02640058c6e 0x1946328804c8c6f 0x1b2026c6570099) (w 0x198403646538cbe 0x49e339812680db 0xc320f5c68303d5 0x1afc1f9430d8d36))) (q (q (w 0x195e39085ce87e7 0x173a32fc71f0b9d 0x1ba436945cf8e46 0x19ce37486da8cc3) (w 0x1b52341c6990d21 0x1cc434646918e7a 0x1a6639886d68d1b 0x1c72186c7310619)) (q (w 0x1c9c32f469b8e62 0x19ee394867a8cbf 0x1aca33ec72b0cf9 0x1c9432546b38e56) (w 0x18ce39286328c97 0x18d235bc70d0d6d 0x1c3431b46358e1a 0x194e38686528c6f)))) (q (q (q (w 0x12036c6dd00d9 0x1a4c02640058d26 0xe601c8018809b 0x6203cc0790031) (w 0xb400c46938e92 0xde01b8018805b 0x6201dc03b0031 0x1d400c403d807a)) (q (w 0x1de03b801880eb 0x6235fc78f0031 0x1ec400c46d38f22 0x1b5e3d080188dab) (w 0x6236dc7990031 0x1e5400c46dd8f6a 0x1c363d280188dd3 0x6238ec7b70031))) (q (q (w 0x1efc00c471f8f8e 0x1c8e3e180188e43 0x62392c79d0031 0x1eb400c47278f52) (w 0x663dd80188e53 0x202006c00d0101 0x44040400f801e 0x2063a680808023)) (q (w 0x106042802f0081 0x112021c0250085 0x85c4d74045804a 0x1cae0148ac2842f) (w 0xb2349c01b0d25 0x9401b402d8e96 0x1afe3a886be806f 0x202369c7530da5))))) (q (q (q (q (w 0x1dcc36a40818ea6 0x1b5e3b186d68dab 0x1b7236dc75b0db5 0x1d5c37446dd8eee) (w 0x1c363b3870c8dd3 0x1c7a38ec7790e39 0x1e04390471f8f12 0x1c8e3c287228e43)) (q (w 0x1c9a392c75f0e49 0x1dbc39447278ed6 0x663be80188e53 0x1cc629881f30a71) (w 0x102a39ec3770635 0xddc1b8844d065a 0x14c4398856c8e93 0x1d4602e81128e9b))) (q (q (w 0x95401c803b04e1 0xc44195874c8ee7 0x1df623286d48ef3 0x102a3c2c0d704d9) (w 0x102a3c7c40f026a 0x623c8c78f091e 0x9523cac4eb09da 0x1123ccc0070012)) (q (w 0x55c06f4045811a 0x1e860ab80dc8f3b 0x13223d2c4eb0ba5 0x13023d4c07900ea) (w 0x1322260c4c500fa 0xf0c2d184c580f6 0x131c03d85a28f5b 0x150445047b18786)))) (q (q (q (w 0x137427a47b58a8e 0x13d23ddc71d0f6f 0x229a3dfca0f0a82 0x54c08947c38f6e) (w 0x26be2b8851a8f8f 0x2b0e41f8a1d1079 0x1f0c572c541114d 0x2b9e16986068f87)) (q (w 0x11944464ae99062 0x27c627189f095d7 0x10aa576c3b507b9 0x752577c03d0072) (w 0x14c2578c5390e62 0x2b542994af395aa 0x119444a4af583a6 0x2be60a9811495ef))) (q (q (w 0x196a57dc5411079 0x297a57ec3d3079a 0x12fc0084a5f83a6 0x11944484aff897a) (w 0x2c0e0e285349603 0x2c1644484951129 0x2c1e24c849f10f9 0x24bc5734b05960a)) (q (w 0x2c2e1f4841a9613 0x2c36437849510d9 0x1ad2587c4db10fd 0x21c2588c3670c66) (w 0xc9c1fd4b1389b6 0x1a9258bc46f162b 0xd1e1a38b19800a 0xd1a58dc035074e))))))) (q (q (q (q (q (q (w 0xfec5088325016a 0x138426f84db006a 0x2c7629d85f4868f 0x2b9a58fc69b0e7d) (w 0xc9440e4b218e7e 0x138458d4b2387f6 0x18cc3374b1b89b6 0x1a6c07d82430cdf)) (q (w 0x106420d8b1b027e 0x2c9e120869a964b 0x2092591c3e11645 0x24ec5914b2989b6) (w 0xf841208b290b9e 0x207c410882308c2 0x3400786d49647 0x206a3f2c7e50022))) (q (q (w 0x21c26a4b239646 0xf541ab4b298116 0x2cb633380c89657 0x1ffc597c4350bb5) (w 0x2cce07c88d09663 0x2cd6319867f0381 0x196a59bc5d104d9 0x20aa59cc2db05b2)) (q (w 0x9d45918b319662 0x2cee39f86029647 0x248627185811241 0x122a59eca5d1469) (w 0x258c51a4b3f826e 0x26dc13e4b418aee 0x133a5a1c68f0db2 0x26041fd4b4594da)))) (q (q (q (w 0x2d26358864c968f 0x2d2e45083d510c5 0xfc41f780f71181 0x2d3e069826c969b) (w 0x118c1e7c3cf099d 0x2d4e1e384ce96a3 0x10c45aac0d30851 0x1f9c3d9865a96af)) (q (w 0x175e21785d68fcf 0x2d661ea85730b51 0x29ee29e83d514f5 0x1c2e2aa804d0e15) (w 0x176a5adc3f10c65 0x2d7e3ff8b5d8866 0x11843784b619056 0x28d440846f187c6))) (q (q (w 0xf3e23783ce96c7 0x2d961f283e70c55 0xd24263807b033d 0x18ba5b3c42b0852) (w 0x193a5b4c8bf013e 0x2c8a5b5c47308de 0x1a0c3a34b2396c2 0x11a62348b1496c3)) (q (w 0xc9c07c83a11621 0x13742238445099e 0x29b41fd84df09c2 0x1d14362865f0d32) (w 0x11841f187410e7e 0x18418889c289bf 0x1b9c2088399065a 0x1f1a4e1c1ff08fa))))) (q (q (q (q (w 0x184480845b0152 0x1b9c51789c30266 0x11f42fc85f503fe 0x9d402782c49203) (w 0x11f42fc85f503fe 0x28be1dd88e49387 0x270e13a89c31201 0x17d2588c8cb0bed)) (q (w 0x207a510c5f91442 0x270e591882d1386 0x2c562a483d30b51 0x2db6008800d0075) (w 0x106c5b5809f1659 0x10cc41083e11422 0xb4c13f87ff0bb6 0x1f34120825f04ba))) (q (q (w 0x1d044cd86c50eb2 0x976301873f0d1a 0x19c431b83cf1039 0x9fc131809901fa) (w 0x1f3412082d3054e 0x1a343a086890eb2 0x9743a28a6d0e7e 0x134212ec603087a)) (q (w 0xf8432f4b6f82be 0x2dbe2398b6e96e3 0x180c3a28a6d04ba 0x209c2ab882884bb) (w 0x14ec0ee81b90b56 0x774169827c83bb 0x76c15588e10bea 0x1d6c3e7824104ba)))) (q (q (q (w 0x1d0c38a873f0d1a 0xf8420d41dd8c06 0x176c219882104bb 0xa9c13f87ff027e) (w 0x77416d82ab8482 0x1d044cd873f0d1a 0xc245b441dd8c06 0x106420d816f075e)) (q (w 0x10cc41083e10cbe 0x83c3ff82ab0bb6 0x266c346827f04fa 0xa9c30387410e7e) (w 0x1f3412081dd05a6 0x14ca0eec7970eb2 0x2082155c4ed0392 0x7760ee849f16be))) (q (q (w 0x13a61f284e90cbd 0x115a5b4c4330ead 0x7744154b7381e2 0x934127871e83bb) (w 0x2dde07e827e96eb 0x20ba5bcc3e11111 0x7764e18b2303ba 0x28fa4e1c17703a9)) (q (w 0xf9c3174b23893e 0x7744164b7b87ca 0x2df624f825c83bb 0xd5248ac4e11229) (w 0xcd41a94b7f864a 0x2e0e0c28b7a9703 0x2e16257899d12f1 0xff2257c4af12ad)))))) (q (q (q (q (q (w 0x2d524abc3e7016a 0x2dc1314b878866 0xff40b38b7a9713 0x19c407e80b704c6) (w 0x1f343cb8653117e 0x1b1421e866312ae 0x83c13f87330d12 0xabc120868b04fa)) (q (w 0x181c25184a50c0a 0x11c44a7872d125e 0x2dee41781dd05a6 0x2e2e1f6809f0835) (w 0x21b25c6c0d301d5 0x2e3e41a8807170e 0x202228bc5170381 0x22125c8c42f086a))) (q (q (w 0x2e4e249849f16ae 0x93c205830f0075 0x9b44d28271049a 0xf2426a49a581a6) (w 0x2e5e2c0889a972b 0x25e04b83ed0835 0x20825ccc8bb0bc9 0x2e6e249849f16ae)) (q (w 0x204a4d2c4311349 0x1c825c9c8411726 0x2cc440f4b9d801e 0x127445f4b3196f6) (w 0x27c07e4b7b828a 0x1e2c002409f827e 0x161b386b9009a 0x12644a789ab0c0d)))) (q (q (q (w 0x208c169878b88ca 0x2b362388acc973f 0x9341278b670ee5 0x1dce069827104da) (w 0x20bc5988b9f03b9 0x2cc6238894e83bb 0x17921c4c38907b5 0x2e7e1588b678aa6)) (q (w 0xac42f281e104f9 0x2e8602083568563 0x1e8a5d1cb6b117d 0x2cae01a802f1656) (w 0x2e9609480a90181 0x116a5d3c19d04d5 0x2e9422d4ba982a6 0x2eb607a84469757))) (q (q (w 0x9345d7c4ed0ba5 0x2ece1df84c69763 0x174a5d6c4671759 0x27c13f4bb5849e) (w 0x2ee626c8500976f 0xcb25d4cba908a9 0x152c2d54bbb861e 0x2efe3e3845a977b)) (q (w 0x264a5e0c4db0cbd 0xfa420d84d5018e 0x2f0e2f684549327 0x2f16069843301d9) (w 0x10625e3c0d504d9 0x2ec436d4bc987c2 0xeec05d88e51032 0x115c206840b0622))))) (q (q (q (q (w 0x9fc078847d08b6 0xa9c169873f0d1a 0x2f2e3ff84350482 0x34c21582ef1765) (w 0x264c4108b570ee6 0x2064022881d07aa 0x1ffc21a8bcb1046 0x1d043a2899b14da)) (q (w 0x20a43ad82750c0e 0x20ac41682d30c42 0x2fc089477383ba 0x10340a780ad174a) (w 0x11f4217891308ae 0x126424f88231042 0x20b413a87730926 0x18bc59647739056))) (q (q (w 0x197c184813f02de 0xf8420c8b8b04ba 0x5824c9c99b0482 0x3ac0768b2d825e) (w 0x2e1c06984b7008a 0x264c41084331032 0x9fc3a087970eb2 0xa9c39f868d04fa)) (q (w 0xb4c30387ff0482 0x2ecc26f88229767 0x1e5c3ac82410c0e 0x2e1c40c44df85a6) (w 0x124c24f88210ffe 0x20ac3b9881f09be 0x1dce4cc86a689bf 0x253a57ec08b15f9)))) (q (q (q (w 0x29242674bb388ca 0x2f362328bcb929e 0x25e25e7c3eb0831 0xcf62c5833d0df6) (w 0x20fc4088b871105 0x1cbe397873e8df7 0x1cba4bcc3d51039 0x15dc412472f855e)) (q (w 0x116a397c72f0c0a 0x60c10080610716 0x2cc05f85bd04c6 0x10d4206840b0bba) (w 0x117c29d80f1036a 0x179413f827d0ffe 0x1a244a3868d129e 0xabc12087410e7e))) (q (q (w 0x2f46411875b0f9e 0x181c3ff8b9b1031 0x1cbc41482c717a2 0x77413a82d30f16) (w 0x77626f85e11056 0x124408c895701f9 0x207c22b845d071a 0x22fc336882301e2)) (q (w 0x18140a1820f0926 0x9fc13e860712b6 0x1a2c49782d30f16 0x253c399872d0d8a) (w 0x1e5c0ee881f08e2 0x137c2f082af0f9a 0x5bc28b41438482 0x137e23e840c83bb))))))))) (q (q (q (q (q (q (q (q (w 0x104228bc4db113d 0xcdc5e7472f8166 0x1e2e1f183fa866f 0x19423b9c77306a5) (w 0xcfc1a9495b8c96 0x2f460a1882e9737 0x115c5e9cba50821 0x2f5e1c5832c97ab)) (q (w 0x29242f14bd98622 0x2e9e1268ba697b7 0xace23b82b30bcd 0x2f7627f85c90831) (w 0xab45c44bdf867e 0x13435e42ad8482 0xd4018841c8d7b 0x2f8626e871a9713))) (q (q (w 0x16b25f1c32513b5 0x16a25f2c08b0112 0x23ac32b4be78e2a 0x276c4bb8a1c97d3) (w 0x28742bb889697d7 0x266c5ef4bed8c06 0x7fc1624bef9462 0x2fce49d85ce97e3)) (q (w 0x1cd25fac6830e71 0x77c0e04be797ce 0x29c0604bf782ce 0x2fee1f1844697f3) (w 0x22c04283590fad 0x10ac1df897e810b 0x3c008803897fb 0x2bc62e88af097ff)))) (q (q (q (w 0x22fa46cc4e311b1 0x36a600c3ad028a 0x1bd42d54c03829e 0x151c108820912d2) (w 0x78c32742098aee 0x17941048c01024a 0x24bc39a86050bc6 0xd4427a86eb11d6)) (q (w 0x151c2d485ab07a2 0x78e01a857709b6 0x494104864f1801 0x179430281e70646) (w 0x246c27a85630bc6 0x1c3c5468947125e 0x136c2a387130e22 0x17921a8c0350aee))) (q (q (w 0x24bc39a860505ea 0x78c2b186eb11d6 0x15dc2a383510b56 0xd46217842683c7) (w 0x2a344e587db0fe6 0x78c5f287df0e26 0xcfc19a85770926 0x1c5456c84f483c7)) (q (w 0x180c3a08743151a 0x15dc26d854703c6 0x151c316873e83c7 0xc0c24f83448c5b) (w 0x132c2f146f5875a 0x1bd427a88eb0e6a 0x2f942d486390d4a 0x8240a284db0a8e))))) (q (q (q (q (w 0xeb40f180350c0a 0x5162bb862d0c06 0xf9c104c2590cbd 0x59434f862f0652) (w 0x105c1044259870a 0xc0c12c86a3068a 0x158c4b485e30bca 0x28c44a3891b09ea)) (q (w 0x5143898711151a 0x151c01a81e3075a 0x15dc316860309b6 0x179417a85aa828b) (w 0x1bdc51889470e26 0x18b4302814509fe 0x5162a384db0aee 0x78e27082430d35))) (q (q (w 0x233a104c2bd16cd 0x90c32f4259830a 0x2fa427a42bd89c2 0xca61be832885eb) (w 0x1c4220bc2e10535 0x5a40df462d92ba 0x7c4151469f8416 0xfa432f46a3853a)) (q (w 0x1ccc54684f48d4b 0x233e084845a8deb 0xb04161839900c1 0x240423e85f90bea) (w 0x1841cc85f495b3 0x2d9e16082c31372 0x2fa61a083431181 0x140a600c98506ad)))) (q (q (q (w 0x301e20e8c0594fa 0x582506c1871419 0x92c1624c09829a 0x15430d85f90ebe) (w 0xeec22d4c0b80ae 0x303e2718a6e981b 0x1a3413e899304fd 0xb4c4b287410e7e)) (q (w 0x6c1258763054e 0x1b9c3b5823f0e96 0x1dbc6058789093e 0x51c60484568037) (w 0x6c3af474b82c2 0x264e38d872c8037 0x2342605c5470031 0x1c32608c3270642))) (q (q (w 0x1ccc36283fb064a 0x2c3b58471129e 0x92c3b18009000e 0xf8400d87230ebe) (w 0x2400386e70ed6 0x28d200dc76f0016 0x10d437446e797b6 0x1244554caa90ec7)) (q (w 0x2402c80070bc2 0x2f6e00d80550016 0x22d4609c3bd08b9 0x1643cc82e90102) (w 0x8a43a9805700aa 0x166376861b0c2e 0xb9414a8c130101 0x1bb430b822900b2)))))) (q (q (q (q (q (w 0x12543c486d50c36 0x240038493093e 0x31c13840598016 0x20634d86cd04ba) (w 0x1d8a36ac8e90eed 0x1d4e00380090016 0x1dac02c86d50ecd 0xf8459e89c680b3)) (q (w 0x117c3a980588dab 0x2c5ed87230036 0x6e3b780070012 0x3bc075814902c1) (w 0x9c012801b0eae 0x17241ff401b80aa 0x52623889c080b3 0x2e323a9cb690035))) (q (q (w 0x1d5c3af8027004a 0x39a00dc7530036 0xa7a0adc0c702b6 0x14ca3a9c15902a6) (w 0xabc2f2475783a2 0x1c00d87208ec7 0x115200dc00b0012 0xc141b2476b8976)) (q (w 0xcfc26d86ee8eef 0xb34078829c8f13 0x1e6624c8607088e 0x13d245ac47d0821) (w 0x12745ca4b1d963a 0x2e36249861296d3 0x2f6e0e882e30545 0x102609c22905e5)))) (q (q (q (w 0x744151495b92b6 0x305e2c78628982b 0x179a60cc3d50b59 0x117c2f14c1b88d6) (w 0x307e112819e983b 0x185a610c2e10c31 0x8f2611c6190b66 0x12e430c4c258436)) (q (w 0xf0c2984c278b32 0x14c2615c4551853 0x582616c3750b22 0x30be13480e70296) (w 0x301a618c4711445 0x6443b783e1067e 0x9b413580c701a6 0x6e26d875f0036))) (q (q (w 0x6ac0d785071849 0x30bc02b80250052 0x15401380250eb6 0x2c37440258ebe) (w 0x1d9a013c009000e 0x2400386dd0036 0x1e0401380250016 0x240038aa88037)) (q (w 0x6c39387210016 0x1e0058009000e 0x261f484950835 0x181a005c61d0c2d) (w 0xb8430a401b8952 0x9e22f8b1c804b 0x238a014c4a90835 0x16043024055818e))))) (q (q (q (q (w 0xa61f4802880af 0x18523adc1450031 0xd2c216475f8b1e 0xfa424a84188ecf) (w 0x230a3c0c33f0edf 0x12a450e48e38e66 0x2c760a780dc9553 0x1b5a612c61d0c29)) (q (w 0x8fc12087250d86 0x30be003803b0072 0x966193832104b1 0x133a619c2b90bd5) (w 0xb5c3044c35893e 0x7bc0ea44b18962 0x30e60958112986f 0x8f261dc42f15dd))) (q (q (w 0x1c61d4c3d83ee 0x30fe25486029877 0x302620c3990659 0x31162088c438266) (w 0xa7a623c57113f1 0x237a624c137025a 0x1c46548df800e 0x236e00388da9197)) (q (w 0x2382030c00700c1 0x1c2b048e1800e 0x26d600389b48ac3 0x26e256ac00715a9) (w 0x1c01e49b9800e 0x2bbe0038aee807b 0x1e201dc0070075 0x1c01c4079800e)))) (q (q (q (w 0x1d600380748073 0x1ea2579c00715e5 0x1c03b47a9800e 0x297e0038a5e80ef) (w 0x2db257ac00715e9 0x1c4d24b6d800e 0x28860038a20934b 0x2ffa588c0071621)) (q (w 0x1c5b34bff800e 0x1e0038ad896cf 0x196a56cc303179d 0x2340d54bcf8462) (w 0x1c4c4fc4c4b8122 0x136c2b785011462 0xb841624c4d8a76 0x2eba627c051009e))) (q (q (w 0x185462781a102f2 0x15a42b685f900e2 0x1754283805100a6 0x141c3f88c4d02fa) (w 0x31360c887e90fb2 0x313e30b87a104e5 0x31461e9846f1869 0x3c008800d0dd1)) (q (w 0x1adc3384c538f96 0x260450846b786ce 0x115a62ac0b716de 0x8427e4c0d981a) (w 0x443924c578046 0x31663e8800f001a 0x15824f7c55113dd 0x316e2fc85f50586))))))) (q (q (q (q (q (q (w 0x245407d82470d35 0x197445f86710c66 0x26408d82150ca6 0x2fec30383ab0282) (w 0x2d6a48ac699088a 0x4dc0304b5b87de 0x10bc2054c5d8736 0x12dc086845698bf)) (q (w 0x318e339874498c3 0x2f72632c24511a1 0x1c925eec91f1332 0x14da633c25104a6) (w 0x307c1364c6983a6 0x22e45eb4c1f84de 0x31b629e851a98d7 0x19e603686790329))) (q (q (w 0x3bc07680a701bd 0xfa458f801a81bf 0x31be1898c40963f 0x230a638c95d0d99) (w 0xcb2639c8eb0e6a 0x11c44df4c758626 0x31e631684f498ef 0x31ee1ea83250b52)) (q (w 0x1f4263ec11108b5 0x1f8463fc42b01ae 0x1f92502c335140a 0x180c249849911de) (w 0x23dc3a18a750faa 0x1b4c51d8a0512e2 0x13b427587fd0fd2 0x14f43fc87ed0c36)))) (q (q (q (w 0x1c403780730a8e 0x1b4a3eac5db02fa 0xdec22b84ed015a 0x12644e483170fca) (w 0x127c3f084270852 0x1bc03980530926 0x186c3fe49c980e2 0x31dc63d87f90aee)) (q (w 0x11c45354a0589b2 0x1f6450287e894d7 0x31fa3eac5db0faa 0x13b427586d30696) (w 0x26fc3f085410fda 0x11c44e487e911d2 0x187c3fc87fd0fb2 0x1cc3ea87f10c42))) (q (q (w 0x1f562ed817d09b2 0x1f543ee8c750815 0xffa3eac17d00a6 0x314192843313a6) (w 0x13c3ec80b30fba 0x1bcc49d87d5139a 0x273663a84109393 0xf541a9833f0fd1)) (q (w 0xc943e584330fc2 0x27343ee86f30d5e 0x14c0be87d51392 0x6c3fe49c98fb2) (w 0x313416687e50e86 0x27d4136845b11ee 0x6845d280a70a06 0x312c21a84110322))))) (q (q (q (q (w 0x13d419287cf0fba 0x1bc039853b0a4e 0x5f42e884d900e2 0x1b4c028818d0faa) (w 0x1fa419f84ed09d6 0x27d624f863c93a7 0x186c3fe8a3b12e2 0x17aa502c17d0bea)) (q (w 0x11dc15f850314b2 0x18cc62586510322 0x61c0c2831f0f9e 0x151c4f7895909ea) (w 0xcfc4e98a050ff2 0x1b4c04a87d918ea 0x14c27684eb031a 0x1e3404180510e9e))) (q (q (w 0x1f843f489c909b2 0x1fb44e88a668107 0x17d42ea81b2857f 0x272c29d87f90f9e) (w 0x27743ec87dd09ea 0x20c3f4818d085e 0x1444e482bf09da 0x5f426c8091011a)) (q (w 0x11c43fc40838faa 0x1d3e54487d4857f 0x14ec2ab82bf11f9 0xafe04980910b82) (w 0x15bc2c78a1314dd 0x15ac1f0833f057e 0x1f5426c874f0fc2 0xafe3f480830fe2)))) (q (q (q (w 0xafa2b5c3e114e1 0x1f6404187f11486 0x27d43fe42bf8fba 0x17042b7858f09fe) (w 0x1dba049c0930122 0x116c37587e51332 0xcfc63a852713a6 0x1fa43ec842f0fc2)) (q (w 0x13b427586d30152 0x5f43ea89cd124e 0x1c403782bf00a6 0x290c049406f80e6) (w 0x1f64493833f00de 0xafc21789cd0fc2 0x14c04187f10fd2 0x14e3ea817d09b2))) (q (q (w 0x22f2037ca3109fd 0x26ec3df40718a7e 0x151c4de40738a82 0x24e35d83d68107) (w 0x10e20bec6bd07ad 0x15442f142bf8176 0x1af62a084f68a4f 0xa82029c0530fe9)) (q (w 0x14f446a46d38222 0xc5c1a5474f8ae2 0xbfe17f89f68f1b 0x16a23eac37708a9) (w 0x12ba1d2c3a50762 0xa8a1d8c999125e 0x8c42d544af82ee 0x8bc5e7454f8a9e)))))) (q (q (q (q (q (w 0xaec23c85e68fb3 0x1f762d1853288f3 0x1f861f484a9138d 0x1d023f4c213117d) (w 0x155c2fa47ed97de 0x1fe618a834a8fe3 0x6cc0d881710319 0xa6614c85d282e3)) (q (w 0x1ff63a0899b04b9 0x174a45ec54b0c99 0x1264301405380a6 0x26ee16b8606924f) (w 0x18124e4c4a31729 0x25241fd49cd949e 0x274651986089293 0x2a824e9c0150181))) (q (q (w 0x84455649dd9462 0x239c0ca42118c0a 0x13840b284f691cf 0xc94238808289c3) (w 0x11c42a38948940b 0x10405a8ac89427 0x290e0cc826a9477 0x2526499895d1291)) (q (w 0x102533c1d30a65 0x10d406145678ace 0x23402780ed01ce 0x13e3fa87cb011e) (w 0x13c13381ab0f9d 0x144126824f031a 0x14c3e88091011a 0x1461f08a92809f)))) (q (q (q (w 0x102a029c4db18ed 0x2e8a046c4f5063a 0x4c060408f8af6 0x92c170826a8123) (w 0x1f2e0ae89d484cf 0xcfc1a98bdd0d4d 0x2df444347cf893e 0x2db23e8c8791166)) (q (w 0x13c47647f5801e 0x275605d80b091db 0x1b72544c0ad1639 0x13c007800d0022) (w 0x2b260568c029543 0x1fe20b9c173186d 0x87c4e14b1d8772 0x7760f081dc9387))) (q (q (w 0xca20f0c24b082d 0x13b46344329860a 0x28062718a00882f 0x31b2185c30b1635) (w 0x1dd43f34b1b89ba 0x1de618987788fcf 0x2fa20a1c5ff0285 0x8412c4b6d806a)) (q (w 0x26fe26d89be84b3 0x1232592cb8b1649 0x167a244c48900ba 0x182246c59d00fe) (w 0x1e122cec04f0252 0x1514506459f849e 0x1efe28887be8f0b 0x2c921a3c3e1068d))))) (q (q (q (q (w 0x13c3fa4a0d9712 0x1c8a592c2270feb 0x13c0078011001a 0x2db65b68418972b) (w 0x168251bca371445 0x1dcc4e34ba38452 0xf8419f832507aa 0x2fa62cd8614979f)) (q (w 0x300e25e85990c25 0xb2a5f4c2e717d1 0x66c1354c378266 0x4b41cb84909897) (w 0x3136164845d08aa 0x234a634c1cd0535 0x2192469c3e5030a 0x136c27a4c6d80a6))) (q (q (w 0x13c0068bfe98ef 0x3206056811298ff 0x1242641c54710a5 0x4b40894c8580b6) (w 0xbaa643c45d08aa 0x264c2f14c8982aa 0x32361c6837a9917 0xc94647c33f11a9)) (q (w 0x324e19f8a009923 0x1d8c64ac9ab15cd 0x32662c088d4992f 0xefc4764c9b867e) (w 0x327e1ad890a993b 0x182a526ca4d1389 0x2352650c69b0e7e 0x11c44de4ca3864a)))) (q (q (q (w 0x26ac3b14ca589ba 0x6d428e4ca794ea 0x20c2e48a929953 0xecc1c44a93864a) (w 0xd0c2a9817c9957 0x179c61a83270242 0x288c50884190bc6 0x1b144cd894714da)) (q (w 0xf843a0873f0e8a 0x486238849f11d2 0x288a0bec1550161 0x184a61ac7330d8a) (w 0x19ec3264cad8b2a 0xc8c1a94caf8d3e 0x54422b43d187a2 0x53c6404cb182b2))) (q (q (w 0x32ce00a80dc9903 0x2c8a65ac0d704e5 0x752591c8f70e86 0x14c429a84ed0442) (w 0x3400886d6996f 0x2ef236bc04f001e 0x88c0ea4bbd8462 0x116a65cc5370a62)) (q (w 0x27444b44cbb88f6 0x28cc5564cbd8aee 0x1dcc20e4cbf8c12 0x1dce0ac8ad6883b) (w 0x320256bc0a701b5 0x24b422a8cc1825a 0x33161de8cc388ba 0x331e02788cb0a65)))))))) (q (q (q (q (q (q (q (w 0x332630a8b2504e5 0x12f40078aff0e41 0x26fa665c04f097e 0x12f40064ccd8a82) (w 0x332e0278ccb097e 0x13c25c84bb1435 0x13c0088b9c9437 0x333e0fd818c973b)) (q (w 0x197235ec4dd0d79 0x103a079c65101e6 0x11ec0304cd18862 0x14d2669c04f08fe) (w 0x13c46f4cd58aae 0x232e02788ca91bf 0x18246dc04f11b5 0x13c4834061809e))) (q (q (w 0x10e0278042920f 0x1582470c04f11c1 0x13c4da4561809e 0x1cee027873a936b) (w 0x26e256ac04f15a9 0x13c57f49b9809e 0x46027801095ff 0x3a006c04f0019)) (q (w 0x13c579400f809e 0x297e0278a5e95e7 0x240257ac04f15e9 0x13c5104901809e) (w 0x2c460278b109443 0x2d9a5ffc04f17fd 0x13c0034b67809e 0x316e0278c5a800f)))) (q (q (q (w 0x1b6a027c04f18b9 0x3262ec4eb09da 0xa6a66bc5910b26 0x5441608cd9838e) (w 0x299266dc11500c2 0x299626e89e10a82 0x2afa66ec61d18b5 0xb044dc4cdf8a8e)) (q (w 0x187466e89b519c3 0x196e1ae865a99c7 0xb0c672c2c100c1 0x73e0e7800e99cf) (w 0x18f62c0863d13e1 0x11841928b471449 0x2b4e1608ad2968f 0x1154084837100c1))) (q (q (w 0x16dc1004ce988ae 0x165463f4ceb8b7a 0x1bba676caab0c2a 0x258c2694cef87c2) (w 0x164c11c85c092c7 0x6bc0fa823c99e3 0x16545ff4cf38362 0x117c5b94cf58b2e)) (q (w 0x185a5b9c94f04fe 0x3c3944cf78c52 0xa6a67cc011001a 0xddc65c4ca99952) (w 0x33f606b842c99f7 0xf0c0ac8229001d 0x34008871e99ff 0x5641e182291a03))))) (q (q (q (q (w 0x341610d85c29a07 0x14c267fccff1a05 0x33c1384d0386ee 0x3842054d0785d2) (w 0x66c13840e18822 0x30257fcaff1a13 0x42685c40f0f1e 0x9ca686c2e705d2)) (q (w 0xc4c2054d0f8336 0x30962cb8c249a23 0x9fa689c24d00e9 0x3456157876317ea) (w 0x75a397c45f0e5d 0x92c151877303e2 0x3d4599477382a6 0x345e0af895a9667))) (q (q (w 0x115a124c2490e35 0x164c63f4d19821e 0x239422d4d1b8b22 0x234c1fd4d1d981a) (w 0x2474469c9570806 0x257449989e31a3f 0x3c6804d21864a 0xd4c35785ce9a03)) (q (w 0x2a3a691c33f07c2 0x8941794d2588fe 0x5540a782a2844b 0x1841b88af29a4f) (w 0x34ae1cd85309a53 0x34b608481330541 0x20ea697c2e11081 0x20cc41f883d12be)))) (q (q (q (w 0x34ce67385fc9a63 0x31d2038c47100e1 0x94422a85d306d6 0x5ec2e94d358972) (w 0x34e64bb84f49a6f 0x127c4424d3b8c0e 0x228c03888769a7b 0x34fe618887a80e3)) (q (w 0x2222038c0711151 0x9442e94d3f9a7e 0x350e31285da9a83 0x14f427a897713fd) (w 0x22ac4598887114a 0x226419f886493ff 0x35142c08c0e9a8b 0x220c45688991142))) (q (q (w 0x22745918ae2981f 0x351e4598887114a 0x3526456849f1105 0x5146a5c49f10fd) (w 0x22cc24f88869a9b 0x35461b5832c9a9f 0x32626a9c01708aa 0x226445088831a8a)) (q (w 0x257a64cc7b5115a 0x229c44f87c30c5a 0x34e45f64d5590d6 0x283c3da8c991aaa) (w 0x21a46a388aa9aaf 0xeec20b8d571a8f 0xc746a984930966 0x303414585fd1a6a)))))) (q (q (q (q (q (w 0x5c6a888c69a6b 0x2e5e5cb88a29aa3 0x1efa4baca0f12ea 0x226c457805712ee) (w 0x22ba4bbc8b11146 0x105c6acc8a30f7e 0x1d0454685fd063a 0x22c424982cd0c0e)) (q (w 0xa2c6a983bb1aa2 0x31c420f4d53981a 0x222444f833f0f86 0x209a638c86b1166) (w 0x280c44e4d5b8f7e 0x356c4348887114a 0x181c3a08a8d1462 0xbcc13780c718e2))) (q (q (w 0x141c03f807d059a 0x2a346ad4a03941e 0x31c43a0860698e3 0x35040bd8a029ab7) (w 0x303414585fd04a2 0x11542598493082e 0x354c196838b118e 0x280e69a8017063a)) (q (w 0x34d642583e11091 0x354e43a83e11105 0x30a6aec4e30a01 0x357e07580ed025e) (w 0x26224edc9db1149 0x1ed427a4d618482 0x358c4ed88aa9ac7 0x227c4f9886a93b7)))) (q (q (q (w 0x2f4442a49f39112 0x35965e888569ac7 0x214a6b3c1290225 0x1fc1784d69828a) (w 0x280c6a8807d1ad7 0xba4173800e9407 0x5640a884589aa3 0x8a411085329adb)) (q (w 0x35242bb8d4a9adf 0x22aa6b8c6070c0a 0x35ce3da88a50a7a 0x181c3a08a8d13b5) (w 0xb8c172800e93b7 0x35de0e681809aeb 0x35e6089805d0659 0x1ec00b80131a3a))) (q (q (w 0x35f62768d6e9af7 0x280c658800f1af6 0xb3418e89769af7 0x280c658800f05c6) (w 0x35ec68e828b0bfa 0x20b46ad884492ef 0x35566aa88ac9ab7 0x34e269dc7b51a76)) (q (w 0x229445586070a7a 0x356c2838d3b1166 0xb3418e8977141e 0x239422a849305ba) (w 0xb8c68e828b0bfa 0x35ec5018cb1001e 0x280c658800f1afa 0xccc00a875092ef))))) (q (q (q (q (w 0x1f0c4594a03865e 0x34e60a288a88f87 0x22cc44f8ae500a5 0x1d8a69dc87b10d6) (w 0x1ed42f24d5b9176 0x22944ec88aa9af7 0x283c4ed8d3a93b3 0x22141f0807093b7)) (q (w 0x1d8a038c877115e 0x23ac69a8d7d8e6a 0x174a6bfc4f505ea 0x280c22d4d818626) (w 0x360e03d82c91407 0x17f26b3c0a91acd 0xcfc6774d859872 0x22b426e8a049b0f))) (q (q (w 0x21ec453886b1166 0x229426e89fe9b13 0x362e5e8884893ff 0x4400687510661) (w 0xbc416488c708b6 0x1d466c182c91ada 0x174a6c0cd8100ed 0xc4c22d8d83852a)) (q (w 0x1d463a882c9065e 0x4446c6caef0f51 0x2f6422a4d8f88b6 0x364e1c883da9b23) (w 0x1af26caca1900ed 0x1ed445088531ab6 0x213c57188469b2f 0x35ec3b189171096)))) (q (q (q (w 0x1bac475891f0e6a 0x365c3da8a0f09ea 0xc4c4e74d978306 0x36561738d95002a) (w 0x3654008800d1af1 0x34740a88d910972 0x17543114d7992ee 0x22726cacd930b86)) (q (w 0x366e4528d998b02 0x367603f88e508a9 0x188c5478d671a39 0x1fc6c984c90b86) (w 0xbc46ce821b0452 0x367e3a88cb11af2 0x189426489430a11 0xbc46ce8d9f00fe))) (q (q (w 0x35e66bc87511962 0x35c6cec3490079 0x1d045468d589b3f 0x2bba6acc8b10c0e) (w 0x36862598011001a 0x221444d85411935 0x326e45188af10ce 0xcb26aacd551165)) (q (w 0x4ac0898015135a 0x32c46bc85fd1a3a 0x239418880789af3 0x356618e8d589b47) (w 0x1ea26d2c493059a 0x36942e983131876 0x31cc27a47a985c2 0x1c7426e85411b4b))))))) (q (q (q (q (q (q (w 0xb8c4638011172a 0x188c2e185089b4f 0x369c6c082f29b53 0xa54658831d0f52) (w 0x368c22a828b0bfa 0x35e44bb8d1d0222 0x124c6ac47518ea2 0x356603f82ea8f53)) (q (w 0x214a515c2411455 0x28026bcc8510a7e 0x15c19f8d819466 0x228c43388851136) (w 0x15c45374da79162 0x227c19f83e109c6 0x229c43588ad1112 0x2154120827e9b57))) (q (q (w 0x213c2bb88529b5b 0x10a46cf84269b5f 0x109c2198ac89b3f 0x90468a4db1885a) (w 0x341dd8c7c9b67 0x23bc6d184549b6b 0x36e651980569b6f 0x36ee1148b03196d)) (q (w 0x226a6dec05f196d 0x34e645888af1a72 0x1d441148c6b1b75 0x31ac6de832c9b7f) (w 0x23240088d910c22 0xbc43a88cb11b7e 0x2e72635cdbf1962 0x343904b9d801a)))) (q (q (q (w 0x8a445c80769b7b 0x14d414b845a9b7f 0xf0c008832e9b83 0x31f422a8dbf1b82) (w 0x1d444bb82c91ada 0x2f646e042c998d6 0x35b663587510452 0x35b417084b918b1)) (q (w 0x36fe6588c6b1b22 0x28c44c68c3b19f1 0x1364550860b0e82 0x4429b870d1b7a) (w 0x15bc1e18cff052e 0xb345ec8dc108b6 0x25dc6588db50926 0x31ac6c88d6d0ea2))) (q (q (w 0x44a164cdbf0592 0x2762305c12d02a2 0x1d464ae89470bc6 0x11724bbca0f1379) (w 0x30ee00a89bd8c16 0x31ae43b8a231109 0x1322176c26505d9 0xe5c1994cff9ad6)) (q (w 0x22a26b6c2c91ad7 0x11726dfc8af0106 0x370603e815111ca 0x15046be88eb0f7d) (w 0x370e42a88a3115e 0xcb23a8cd730ea1 0x371e1648dc5872e 0x371c00a83111379))))) (q (q (q (q (w 0x170c6df4dc98592 0x18443078a1b0436 0x12e46c98a0f0bb6 0x117c18e8dc90c1e) (w 0xb246b6847d080a 0x35cc4bb8d468c23 0x239461d8dc692ef 0xcb26c9c2c900fe)) (q (w 0xbc261dcbd91876 0x364e6c986111b82 0x2f44428807310ad 0x34161148d0480e7) (w 0x184463a82ed0ba5 0x2eec6b684050856 0x56467f82c9072e 0x30ea176c6111b26))) (q (q (w 0x253c42a4611872e 0x253c5fa827c9877 0x13b456e4cff855e 0x4256ec1c9001e) (w 0x371c45c8d938786 0x37240ac844d1b76 0x22aa176c2c905da 0x21a4443889d15c6)) (q (w 0x35e42f14dbb914a 0x2f4442c4d79929e 0x541bb89bc9b7f 0x372e01b81aa9b93) (w 0xaa6e6c9fb1095 0xf0c2d14dcf880a 0x8026e8c44d0a62 0x20fa143c293050e)))) (q (q (q (w 0x1172149c83d0a7e 0x12d42134dd3852e 0x12e42cc87169bab 0x375448386129baf) (w 0x3c6d04dd9896a 0x3776128818a9bb7 0x31fa6e0c1591b81 0x127c4404ddf8966)) (q (w 0x22b44eb88b29bc3 0x12e42ca83c493af 0x378e17182e50022 0x11726f2c1cb0a6d) (w 0x34bc3d48d839b06 0xc4c18882ed059a 0x371c6b682c908fa 0xb246b68cd31bca))) (q (q (w 0x371c189831105da 0xb8c25c80108f53 0x11740ac8d929a5f 0x14dc6b788b9052e) (w 0x8026b7c3130622 0x10aa6c9c2210436 0x360a6efc3511bbe 0xedc0084d839a5e)) (q (w 0xb8c6f18d2f120a 0x174c6ee8286876f 0xedc17985070436 0x35bc6e0830f0622) (w 0xb246b68a9119a6 0xbb43d48dc70626 0xc3c6c18d42861f 0xb246b6840508fa)))))) (q (q (q (q (q (w 0x370418983110f52 0xb261768dc71ade 0xbb644c85811141 0xbb42bb8573112d) (w 0x179c4e2891685db 0x8ac0cd8840861f 0x340ec85970472 0x231c3b581130026)) (q (w 0x17402f83971976 0x2f64196832f0a1e 0x309450d41d98592 0x1dae0068112876f) (w 0x2142015c47d0055 0x160453a47a985a6 0x35b616988569a5f 0x2f64196839708a9))) (q (q (w 0x1f0c45d89c49adf 0x21023e1c8a71166 0x326c259876b1a1e 0x32040a980af1ac6) (w 0x22c402e8cbb0f8e 0xc745ec832d065e 0x31fc5d38aee9a1f 0x12cc25b842b0b3e)) (q (w 0x7641648d0e974f 0x1fd413941d99ade 0x17f25ffc00d17fe 0xac1968d0f935a) (w 0x359a0ecc1d90057 0x9cc4204d8382a6 0x17c2e889c31902 0x14c429a845b00ba)))) (q (q (q (w 0x7642c78bd9065a 0xaac03a49c38592 0x37761648c229b8f 0x116a4e1cdc51385) (w 0xe26f1c4551b06 0x10ac2e980d709da 0x358e4e18d629bcf 0x40c0868dc700c1)) (q (w 0x1fc11c8d94821b 0x335c29a81d5081a 0x378c5d487c70026 0xe2c1978d6f08b6) (w 0x358c196805d00be 0x14da0ecc9c303b2 0x7624e1c4ed0392 0x73c29941d99b8a))) (q (q (w 0xabc14141cf89da 0xae01581d899af 0x359a0ecc6290c29 0x364468e840d0976) (w 0x36561de88e49ac7 0x364468e8d830819 0x21d40a288709b8b 0x37a60a2883e9b8f)) (q (w 0x1152015c02b0a11 0x2ffa6f5c6191b2a 0xaac0304bff9896 0x344e1278d129bdb) (w 0x2c0a6f7c94f10a5 0x1fc0ea4df18b36 0x1d6c6804df38a6a 0x1d6e5ca8aa1001e))))) (q (q (q (q (w 0x1d6a28bc51713ad 0x15dc41f475b801a 0x88c29b49d79076 0x371c43c4df58a62) (w 0x37de05380389b8f 0x11c44364df989da 0x21b44e3885a9bf7 0x2e6c41d4dfd90e2)) (q (w 0x20cc41b83d51066 0x212c6fd894e9737 0x30c449a83529bff 0x70249ac3d5067e) (w 0x836141827f041a 0x7962d681e50b51 0x9ee13d868b0d4d 0x115c22d84b911c9))) (q (q (w 0x30a61ba8c289c03 0x3732615c3751855 0x275c3014dcd94ea 0x2de65bc887a93af) (w 0x213a701cd3d1161 0x11c44244e0585a6 0xb4c6d34e0790ae 0x1abc38c4e0990aa)) (q (w 0x383605680389c17 0x10a4707c3bf0695 0x384e2c08e049c23 0x38563fa8c7f04e1) (w 0x384e3038e130f51 0x36ea70bc2d3108d 0x29dc4344d799af2 0x386644e88871156)))) (q (q (q (w 0x375455983c10695 0x386e2bb8a749bab 0x38764a789ab14e9 0x227264acc95129d) (w 0x11c44554e1f88e2 0x37ee6fd88869c43 0x212a711ce1f10e1 0x213c4248853126a)) (q (w 0x185249ac84710ae 0x103450c859b0baa 0x12e46f187c70ed6 0x1741cb8cbb0976) (w 0xcbc5ec832d1ade 0x294265dc2c90056 0x359a528cdf51856 0x378c68e88e500fa))) (q (q (w 0x36ae6d5887a9c4b 0x1d6a713cd451105 0x1d6e03b807900ea 0x14d2714cde30819) (w 0x37cc50c41d583aa 0x1eb43e384c90026 0x10bc22a845b1752 0x35346ab4df39c52)) (q (w 0x35366aa8d471932 0x17402f83971be5 0xcbc65d8bd9065a 0x1fc2624d578056) (w 0x1fc2c881d4898b 0x1f1c26480131432 0x10bc22a845b1752 0x17402f83971c52)))))))))) (q (q (q (q (q (w 0x32ec6ab832d17b2 0x206a015c02b065e 0x37d42d141d597a2 0x35dc0074d578a62) (w 0x27f64fe87be9aef 0x21d26f9c1d30545 0x68c1154e2b9c42 0x38644c28dba8347)) (q (w 0x28742b989529b77 0x287612985d292a7 0x17f2716cc7d0e41 0x43c1514e2f8582) (w 0xe2c08480609c63 0x38b2719c45508ae 0x38d60158db7145e 0x38de45189fd115d))) (q (q (w 0x37ac25c8bff1081 0x38d412882c90a16 0x142e0158e01021e 0x228a5ffc2c91bd5) (w 0xa6c152882d13fa 0x94418e8a1b039a 0x37ac612800e9bd7 0x38d41648bff0972)) (q (w 0x142c0158e01021e 0x65c11c822a97ff 0x231c0078597039a 0x43c2858bff17b2) (w 0x38d401582c91c02 0x2ffe17686028a17 0x24226f5c3e11241 0x228c457889b0b02)))) (q (q (q (w 0x71c14d82c11162 0xb2422a8e3306b6 0x142c0158e3504a2 0x38e61528e369213) (w 0x38ee45389fd1165 0x28bc22d81090595 0xcb402f802b1212 0x38fe64d88b09c7b)) (q (w 0xa6c0e6800f0966 0x944164831d1c7a 0x28bc5d4850b1c6a 0x8aa71ec02b1212) (w 0x19e431e4e41832e 0x226c6d382d505ae 0x22c43de87f31146 0x3904007839f0966))) (q (q (w 0x2d9c14885b30b7a 0x38f4415832f0bfa 0x124c517845b1752 0x58c01582c91212) (w 0x142e284850b1c6a 0x36d233ccbd708a9 0x12ec129811117b6 0x2f5e1288df29213)) (q (w 0x1f726d3c2530e41 0xa36129828d00ee 0x38b23eec251156d 0x2a0a55bc32d0716) (w 0x2f5a541c5d108a6 0x2adc6f9c41708a6 0xb24015850b0cf2 0x31f428386da8a17))))) (q (q (q (q (w 0x142c0158bd90cf3 0xb2401587dd156f 0xa6614c85369c5b 0x38d65ec8c7d0eb5) (w 0x38b4164802b0fba 0xa744b38c669c5b 0x9cc3924e3d88a6 0x38f422d82990ba2)) (q (w 0x38b4484803b0072 0x3644164802b0fba 0x37cc71a47258bfa 0x13d2716c2c90056) (w 0x1c8c26d85471732 0x38b448486dd0032 0x2adc39282a5063a 0x2ade164802b1be6))) (q (q (w 0x186c2ea838b1b1d 0xb0c16085f500c2 0xac1648df3156e 0xe2e6c887250a16) (w 0xa6c392c17f0ba5 0x19e6517867904a2 0x2574386871116b1 0x6438f853f0f76)) (q (w 0x31f418e871d0e46 0x12cc6a6471f945e 0xa6c0e6800f156f 0xc7433c871f04a2) (w 0x23520e6ca2f1752 0x18542a0833f0ade 0x19e630f870d0dba 0x6429f8c730f75)))) (q (q (q (w 0x1c7439187290cf2 0x944634800e8cf3 0x73425c84b50cf2 0xc745178c7d1752) (w 0x38cc1288cd8839b 0xb242fe81cd1b6e 0x7361c5850b0056 0x116c0848adf0659)) (q (w 0xe2c01581cd145e 0x251c6bd89d88cf3 0x180c3a0873f151a 0x1b765078e3b05da) (w 0x263238fc61f1555 0x220445082ed1646 0x1ca644b88a710c6 0x28043db853d1c4d))) (w 0x180c3a08a8d1462 0xcfc3a747bb85da 0x1eec4358889115a 0x1d3e18e87291076)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17613853160288775911932482322849480708),(3,1153060607526346949),(4,188022595969046),(5,1148557009375445182),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1720444882751512638),(18,1153061708312830135),(19,13135234841080605941828),(20,1540300897656692758),(21,8707912661913830965434),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,2162697),(33,1245321),(34,1376393),(38,15089778950057228369924),(39,130306960498860),(40,4612194975768654815305),(41,563009333962121289),(42,100617259638807),(43,1720444883825385534),(44,1531278304836354068),(48,13691617436),(54,14942214005766452543494),(55,1896075923175522374),(56,76171477301774765736493124),(57,76776087758486680868978756),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,3854110960922233328962348079792178),(65,563012082405703748),(66,22012264465),(70,13135072691160773132386),(71,153826074976024172909162554341064745992196),(72,89620667891861),(73,14462751801482010001480),(75,1540282755445858323),(79,1270064574820999191),(92,1243039678521843730),(96,85772108734610),(97,116558702747794),(98,116558702772373),(100,152834129715218),(109,819742003801809042),(110,963857191877664914),(111,65289890285396626838331528),(112,990909029164458135),(121,65798368007487139863547262943834980356),(134,589330793994154389098380648603),(144,7768477352751632656509890348580868),(147,126940605530679197676290068),(161,11275329595),(162,69827377897575),(164,25502392405),(173,689132115975217175),(176,10805821596),(184,1044931882117308552),(185,102266259726501),(190,7047457964312231051411),(197,11275640994),(198,11544076450),(199,11544101029),(202,161631296610338),(207,95668787273890),(208,100067236438178),(209,589329885639389040764133908645),(230,71335220530913797725503676),(231,8781713157804248031390),(234,17047175336),(236,9408974521053518610622),(238,1342132618984276011),(240,1148521271623344298),(241,27985068067),(242,1657386792661942317),(245,126941195826498353548836900),(258,1342104578082299938),(260,25502392365),(262,6369414459848786694579663816376346),(264,14094924830807067254831),(267,16107577515),(274,1144019320927740062),(281,1369155862660497452),(286,131953275027628),(292,1860040527677186067),(300,25692219484141622464217094),(302,1540282755446382614),(307,140200283398310),(317,99436436329816806195019802),(323,71333670855770826777927844),(326,345766766418777592947143804730399620751522),(329,1080992565644206189),(332,8707921672961711890587),(341,1071986469458256035),(342,1387155418434011165),(344,114859537981652103437107245),(345,208915598368797),(350,28253503523),(351,9150562459341116579987),(355,16912982202),(356,1062977619862528191),(374,131957099847791),(375,1121514519010992287),(378,486442641329258546),(380,5),(383,1657386792527667233),(389,3652793136153727483908),(390,126034132625999394608021571),(391,1711496513744511068),(404,1459212463790161989),(406,13691822274),(407,14228693186),(408,116561924366530),(409,14228750533),(411,1540282755446284355),(414,4685936919366223913033),(418,12027664488512367419458),(419,841829151022686818468096434180),(421,13826056386),(422,14362927298),(423,14362984647),(424,1121518367436087494),(447,7343049350197241128486661276581930),(452,14027440331),(453,71335294376437438951760066),(458,15906513102),(466,1657386792527847503),(472,1860056470931521615),(475,77078356169959120626737342),(487,1585318751585804361),(488,1477242805352472646),(491,12396716465226540220488),(493,14027440332),(494,16107839694),(495,16107839692),(505,120895902762751938202714130),(523,1062978718233223331),(526,26297162202974379978555414),(564,1531273906789957709),(572,208915598581789),(580,138553297944788),(582,139654084813034),(595,1540287703517159503),(599,7010605019007691284634),(600,1720444884026581023),(608,139652943790294),(610,139652943757487),(623,1139531116745236628),(624,195720317820963),(628,1896074272699867186),(645,74962108728769473894981826),(651,13135225833341125115972),(659,208915598639181),(679,1657393389933281325),(688,139104396091548),(689,23891599365),(690,138554573168874),(691,2877899257575297327110),(693,33249260510085932840034377),(718,112161730027669),(719,118210252169363),(722,3394583760616230035526),(732,1148557009912471767),(743,235302065684530),(747,1153058409375523029),(761,103916332523676),(773,995400533492850834),(776,8191349784654435049658),(789,14351864145614343290884),(790,3023205),(791,14499438098204019703812),(792,118780098034396914232901636),(793,14647012050793696116740),(794,14794586003383372529668),(795,14794631044877875544068),(796,15089787958356128956422),(797,34155954847771458531901513),(798,572015983461122086),(799,202866204311632),(800,3615976216347537866788),(801,3547457),(802,25703719004),(805,3252489),(806,14315015698961427202052),(807,14499483139698522718212),(808,14610163604140780027908),(809,14794640053176776130566),(810,14942204997467551956996),(811,233103042428978),(812,14351918195407746891782),(813,145655974592827369775372087065332959723524),(814,14610172612439680614406),(815,231453774987314),(816,3514711),(817,186925366026245),(820,23575750718060684598444038),(821,3186971),(822,3219739),(823,10441154401987918348292),(825,3514715),(827,3252519),(828,623993115020376083696998457538),(829,3186987),(830,3219755),(833,3547451),(835,3416373),(836,3449141),(837,3383611),(838,3416379),(840,3383643),(841,106663500726277),(843,128655881027746),(844,3416411),(845,229254751731762),(847,1342104577746755623),(849,855786745484386458),(850,1896069325300359218),(853,3449161),(854,3481929),(855,3514697),(856,3187019),(857,3219787),(859,10441334570166161858626),(862,195721459228708),(863,106663500726289),(865,9408681751339450286230),(866,3449173),(868,12986931216838931570757),(869,188572553150496),(871,9408974521053518610654),(873,8080520683831013228691),(874,34155954856781406699954249),(875,927843789497942074),(877,106663903510674),(878,76776087785534661946015804),(883,4612194984565217656905),(884,106663500775570),(886,1148557009912447198),(887,3615985224646304251954),(888,186923084324937),(890,209464213651524),(892,195724143591527),(893,1121528263509672022),(895,3121515),(896,3416427),(898,3481963),(901,2515296122368746694291070814126084),(902,106663500726344),(906,3481969),(907,71939757236704607144108230),(909,227055728476210),(910,1053948976305422442),(911,1148554810351902895),(912,136352462291090),(913,1135013769598091388),(914,11946778787),(915,954869784503271508),(916,9372026982012243755106),(917,1400997),(919,117111142457365),(920,1071985919098699949),(925,1139543212782231701),(926,8670987648569087393987),(932,8670974137771413381323),(933,120960977215644),(934,76171182144862937689981130),(935,628946084140190162529674870878),(936,126039814934830801083924548),(937,1004406083547381919),(939,8781713157805590405295),(941,9372081028504965365906),(943,1153061708514549950),(945,208915598770235),(947,999917328602251414),(949,7600896323567142273179),(951,188022595969094),(953,579423343010606505986220114079),(955,12175256455500821782597),(956,76171182144862936817508547),(958,8043654203535315148893),(960,1540287703517159497),(962,23891632173),(964,3800452665383399792690),(965,1531274456948449348),(966,15235399879),(967,118761551593629),(968,9298140916629932441796),(970,1080993118420090992),(972,7748737179928536990979777603788882),(974,1004420376862843026),(976,1004420374849577106),(978,15772180658),(980,1053944575909773375),(982,1144046262788284630),(984,1144046262788284634),(986,131957099831405),(987,195720318378052),(991,195721459228740),(993,9372081025201866506308),(995,1004404981955256466),(997,193141617416390632146481496068),(999,38387453520379288142553156),(1000,103372529658065006959230998),(1002,1058467972988494019),(1004,2292105426830165765949484571869188),(1006,1058450378654703779),(1008,12618144960200965808201),(1010,981897980142665818),(1011,30830486434547406045691932),(1012,118478825850720236066701318),(1014,14130701413051685068873),(1016,1153060609002922204),(1018,113261375971486),(1020,13826089159),(1022,1724930340168572950),(1114,1139531116543770772),(1115,972895730301067417),(1116,1071986469458452675),(1117,3121509),(1118,117269973957713831009583108),(1119,14462598659850004201478),(1120,1582191371073917402547305542893572),(1121,25502392428),(1122,25502392433),(1123,1148538865957069002),(1124,1148547112361484495),(1125,139104127639708),(1126,34156213174254881469030473),(1127,990912328102273181),(1128,1541626551262151142884897198227460),(1129,56494056013015239330133500646345719812),(1130,495455339551440964),(1131,1062978719374139562),(1132,1612350796187099174),(1133,8781708649255677542556),(1134,8670992153819391287450),(1135,1139541013624758459),(1136,139103053766828),(1137,28186746988),(1138,128656686538949),(1139,19948973299755241034530820),(1140,3800452668132514504777),(1141,3481957),(1142,113262516822174),(1143,999920078253678739),(1144,66499000599488435621978266),(1145,8154316667325106069658),(1146,1148548761293119647),(1147,3481959),(1148,1148557009375576286),(1149,1148557009375445199),(1150,3984960641266122113097),(1151,7010609527555657932954),(1152,1153060607526346938),(1153,1630363545428901930),(1154,1148554810352320734),(1155,131404995747998),(1156,77077691974570931257827475),(1157,1630371791967707210),(1158,1630365194897940522),(1159,1071985917487964323),(1160,2711877),(1161,1121518367436087446),(1162,312071340344536793053234263152011549192619384494931972),(1163,1053944575775555645),(1164,76170997623371307947630762),(1165,195720318345252),(1166,1603335349118509092),(1167,3383655),(1168,4685954936513512489010),(1169,3137879),(1170,108211478892380371997573199),(1171,210015244632155),(1172,13208364209366475857993),(1173,208915598630972),(1174,1148538315932745878),(1175,3383679),(1176,4685981958109867261957),(1177,3416405),(1178,76171182036763899563900986),(1179,187473981096004),(1180,3984938119419493122068),(1181,3514709),(1182,1058467972921188506),(1183,210015244476475),(1184,33249260510082084213694514),(1185,140754200223957),(1186,136904768676053),(1187,3416445),(1188,1878060424416108612),(1189,1058467972921286810),(1190,1058466323385409690),(1191,208915598639163),(1192,186922815889413),(1193,4685981960860928294960),(1194,227057674731582),(1195,186923151433747),(1196,1603350194404778020),(1197,2804103272981692751876),(1198,3416421),(1199,13577366650333239763017),(1200,3137889),(1201,4685968442364458041376),(1202,210015244443710),(1203,1148521271623344282),(1204,1612358493171146790),(1205,108205613165563492789141574),(1206,196819494158374),(1207,196819964190790),(1208,1612358493171146822),(1209,4685981958111276711986),(1210,9150638972696294572068),(1211,76776087785534669999276100),(1212,11275214929),(1213,8080529691030267969683),(1214,208915598811228),(1215,13826056389),(1216,2892117),(1217,2916357),(1218,2941257),(1219,1585329197550215200),(1220,11585118262331840020506),(1221,208915598811195),(1222,13208364209366475923529),(1223,13208364211565834723401),(1224,9482770506747238752425),(1225,209463542431794),(1226,824256599686406294),(1227,2941285),(1228,3383639),(1229,3449175),(1230,1724930340168548422),(1231,4685936913318104604734),(1232,227057674674238),(1233,1148554810352296158),(1234,8117535783462827909273),(1235,136904768675993),(1236,9372067505057135509588),(1237,3137917),(1238,13758865594),(1239,109411956125732189210689610),(1240,9445872496305608679618),(1241,2031715),(1242,1153060609002741948),(1243,470968576149796767899684002923542193684484),(1244,139103053717676),(1245,210015244501023),(1246,67103537435891880705867922),(1247,4612172463818167459913),(1248,25502392412),(1249,1062978718233108643),(1250,208915598762076),(1251,12618036868861838114889),(1252,1585336893124976672),(1253,13134644792563941941321),(1254,4686036005154961473596),(1255,1017915782582255762),(1256,1616862092597116990),(1257,107212853936277),(1258,7859114700806605160595),(1259,1720507011265716318),(1260,107603696185707707914534980),(1261,628949711139100015534692401214),(1262,1896107259256913990),(1263,1139547611097563356),(1264,208915598762044),(1265,195720251088973),(1266,1724210337328127398455371941068804),(1267,1886474568034298724353662823481348),(1268,208915598770261),(1269,208915598762069),(1270,117571246064808974679588868),(1271,1603350193397932105),(1272,1612358492768493606),(1273,13209012788737591754790),(1274,197370860912727),(1275,1657386792527667248),(1276,1657386792662171721),(1277,210015244632151),(1278,68726657941564),(1279,76776087785534669999538244),(1280,1612358492768493638),(1281,66499000707583074291368094),(1282,563012082405646409),(1283,1148557009375559900),(1284,1148557009375559868),(1285,70730351788226115544826010),(1286,4650170895791776491981330816805321859846594564),(1287,1917027),(1288,1531274456680013844),(1289,13135613073081567453252),(1290,140754602934383),(1291,1076488965346123938),(1292,15704744083),(1293,1148554259388391598),(1294,15168135315),(1295,1612420071593664610),(1296,1153060607727730907),(1297,1531274456680013892),(1298,1585317652476911696),(1299,12987016785233059700809),(1300,15705333907),(1301,172627486793754),(1302,1153061706769293471),(1303,128657827389637),(1304,3449191),(1305,3137895),(1306,1585329197550370889),(1307,1616842849600053316),(1308,195728975347780),(1309,25692108790162532430036996),(1310,968391031162069145),(1311,1720444884228038750),(1312,4612194985665668808784),(1313,855784546461098147),(1314,1612350796187099206),(1315,27985420380),(1316,3121505),(1317,563001636642324512),(1318,4686036005155968368732),(1319,210564866080828),(1320,628946084214071730362157588682),(1321,1616854396015837264),(1322,3137905),(1323,4685981961960506974281),(1324,3121511),(1325,131957302050973),(1326,2892119),(1327,71939757254703061325463715),(1328,1711436585461579836),(1329,71335294326897291684176051),(1330,563010433741979690),(1331,8781713157805590405283),(1332,1148550411903025342),(1333,1711436585461702741),(1334,3514721),(1335,33249260510085932840009798),(1336,33249260510085932840009801),(1337,1612349146651091017),(1338,210015244632123),(1339,12101573075742046625860),(1340,1724940787072499760),(1341,572019282264440905),(1342,2941271),(1343,4685981961960171487302),(1344,1477242805889343558),(1345,71032767728592055201939643),(1346,124257096229015),(1347,140204713124056),(1348,117658147291287),(1349,188574767890526),(1350,3449189),(1351,1121517267924459668),(1352,15168135351),(1353,563012082002993225),(1354,855786745819873430),(1355,231460418977890),(1356,3121521),(1357,12483739699),(1358,4612194985665668710460),(1359,563012083210747952),(1360,113261375897702),(1361,140754200436905),(1362,140204444623017),(1363,1531274456948449353),(1364,14093884491596361850967),(1365,1153061708514156719),(1366,196819964190758),(1367,981901272838471763),(1368,761198506106298407),(1369,1148548761561784510),(1370,118761685827679),(1371,628949711139100021590396100676),(1372,1720444883825385566),(1373,1720444883825385563),(1374,210564866211900),(1375,208915598770267),(1376,855787295844130979),(1377,14094393464879741657182),(1378,14228349077),(1379,1053958868621434964),(1380,100065961246871),(1381,3121495),(1382,119860995530845),(1383,25502392349),(1384,140754602672223),(1385,9335110951675620638893),(1386,132507057873052),(1387,819742003801809045),(1388,1540282755446251587),(1389,9445818463007429746864),(1390,71335294313361752313847966),(1391,138552223965340),(1392,138553297895613),(1393,13208377722364716834889),(1394,1144042956669296749),(1395,210015244501051),(1396,1720477324451766366),(1397,1053962167961600093),(1398,16107954385),(1399,972895730032459922),(1400,71939757146614470708412578),(1401,8892402629447102578844),(1402,72846562340430663319314588),(1403,1144034160576274525),(1404,1004422574141300882),(1405,128655075287149),(1406,279798931323641768027426439172),(1407,631416825582965713863374610582),(1408,136354072600669),(1409,8781713157803979694253),(1410,139652608213087),(1411,119861129764959),(1412,227057674731579),(1413,1540282755714834454),(1414,981902380738797652),(1415,14362107990),(1416,1153060608599883932),(1417,14227890260),(1418,202317723713613),(1419,186922681647181),(1420,12064467880474358890500),(1421,1630365194897940554),(1422,1663175),(1423,4685914397519326462002),(1424,228706942173243),(1425,1616862092798517335),(1426,131405465313438),(1427,229254751731771),(1428,23623090193),(1429,22012633095),(1430,10805821589),(1431,140754200207513),(1432,208915598581819),(1433,15121510078609214046209153087049875460),(1434,2150098839976533167854894152990724),(1435,124807321936022),(1436,21103076649220553042591711637287256068),(1437,228706942304350),(1438,1544796800904036425),(1439,995415378645057725),(1440,4685981958111276793929),(1441,38365611197765780921311502653806152128594427559940),(1442,235851553144912),(1443,3357699281317467390025),(1444,12212086874558538317828),(1445,131957099675729),(1446,15121652085187000624538223610226065412),(1447,968378385771675801),(1448,1585318751988457545),(1449,193528073011292),(1450,999917878961954969),(1451,999917329071923353),(1453,14647124667723489001476),(1454,140754200223897),(1455,140754200223912),(1456,3137851),(1457,12987588775371285954633),(1458,14351949740946371952644),(1459,9445872493556225515707),(1460,1585314902892421152),(1461,14499559723433250127876),(1462,465523393665051477904529331194994664538116),(1463,193520355418141),(1464,1896069325031907378),(1465,7708093142835769205412838427287602),(1466,1144020970262388862),(1467,52177918696914125417981485187881730066),(1468,1144031967324389459),(1469,118478235595455469220659206),(1470,1540300897388240918),(1471,1477227411921223688),(1472,1477290084553793604),(1473,14499523693536249692164),(1474,4685936913318104653894),(1475,1121518367435841689),(1476,188022327492615),(1477,1540282755445907475),(1478,140754603065439),(1479,1121518367233720404),(1480,136903762026582),(1481,136353737072735),(1482,1135020367473262716),(1483,136355146358895),(1484,196271215050812),(1485,1477298337736433732),(1486,136353267695774),(1487,208915598368813),(1488,1477325818681696326),(1489,1080995317913600191),(1490,10403119253),(1491,552187454179865326179407347895),(1492,120960977551519),(1493,990912328101986453),(1494,12765570287405265018909),(1495,15772041379),(1496,15772082339),(1497,208915598630971),(1498,15168102547),(1499,6369374840931900075437193016082455),(1500,1612413468551208998),(1501,13691838661),(1502,202317723713581),(1503,67405731997307390244651154),(1504,231454110531634),(1505,9482765994899462119626),(1506,9187446923243293974664),(1507,855784546461016211),(1508,1540282755446382662),(1509,563001636642488379),(1510,563001636575379515),(1511,4169428083102863499337),(1512,17047027771),(1513,990909029164474520),(1514,8191345281055881461912),(1515,1058450378587398298),(1516,1663173),(1517,9408897926320587399322),(1518,15237506057474258165830),(1519,108211478923908318638039113),(1520,227056332455986),(1521,1603343596932210761),(1522,202317723713553),(1523,1715933587817988176),(1524,1153061708111470767),(1525,572019282264440900),(1526,1720503709039730782),(1527,15532653962653610991689),(1528,130304812990620),(1529,187473309876274),(1530,3121467),(1531,1342130966160039973),(1532,85772108750997),(1533,12765570287955625025562),(1534,1004421478589440150),(1535,1720507014755377246),(1536,1616836251590639624),(1537,1153061708111732943),(1538,1544791303614152742),(1539,31133455808773400576704534),(1540,14966595740),(1541,8855310942778535420013),(1542,120960977592474),(1543,76775645036644301244448850),(1544,1724175665335251888982071854546948),(1545,1144045709810909342),(1546,8670825501388973662362),(1547,9482775010346799063275),(1548,1657386792661884976),(1549,1711436583985127484),(1550,208922041360492),(1551,824256599619289238),(1552,1148548761762881719),(1553,1148550411768807614),(1554,1148557009375183023),(1555,1148547112294277310),(1556,8707921672963121438927),(1557,8707921672962920112335),(1558,8892393622247847977167),(1559,1148524568480202803),(1560,1531292598621872196),(1561,208915598770268),(1562,1715922041402204228),(1563,138551150084245),(1564,851282594758877330),(1565,1711504210325905500),(1566,131954080358574),(1567,1720444884026613847),(1568,15906414786),(1569,103914050592914),(1570,8117526766917656969362),(1571,13577312604388932247625),(1572,995399983804268701),(1573,855784546461147305),(1574,1135029166586626245),(1575,5192928272639405108857964843958418),(1576,12987079847172446527565),(1577,113261375897752),(1578,423388948346871837),(1579,23891640325),(1580,113261912899742),(1581,1153060609002799291),(1582,129207851352210),(1583,1121517267924459716),(1584,990912328974459027),(1585,3137883),(1586,1541626553378140289119067767357444),(1587,106665178742963),(1589,12544902980492054986820),(1590,8855000166913905844309),(1591,15906660549),(1592,1896144097258741828),(1594,15235383493),(1595,195720318345284),(1596,202867143884868),(1597,4169459615997574684745),(1598,990912328102273171),(1599,113261375897751),(1600,102265051635863),(1601,1080966173539803194),(1602,1135028616360984749),(1603,8191340768108593004690),(1604,860289795624386711),(1605,4612172461069388365874),(1606,1053963822665654466),(1607,4058770141606545268804),(1608,4058770141606545367113),(1609,13208440772759500021833),(1610,572025878461775931),(1611,572025879401316411),(1612,76775645036644302117011524),(1613,9298276034514424684612),(1614,1004412131129745566),(1615,1630414673927848043),(1616,38387453497865138430525490),(1617,4058770141606411051078),(1618,563009334230556740),(1619,572025879535648827),(1620,7342702750563246543845719276347490),(1621,1712331),(1622,1153061708514443471),(1623,188184417019269368620473516036),(1624,120960977461407),(1625,963877533245440151),(1626,7932955736241568268435),(1627,71939794188730202729169068),(1628,71335294344902343740719266),(1629,77077728913094523718484154),(1630,4685981958111276548134),(1631,4685968447312394436646),(1632,121508518387863),(1633,77077212341207866380173498),(1634,631421661544606689548570247354),(1635,9335124487216131555484),(1636,633902376736029476273035395222),(1637,1148554259388358830),(1638,4612167960218540089417),(1639,12684927138),(1640,968391031027605652),(1641,121510733455532),(1642,9335137999664885350570),(1643,11585118260681968533530),(1645,5131989433243117727418520215707794),(1646,1148557009375428795),(1647,208915598811227),(1648,1139532216055341243),(1649,1148557009375371451),(1650,1139522868595875996),(1651,139101912670395),(1652,8670969634721742938284),(1653,77682376290325531360313508),(1654,77380661380285835404099735),(1655,3615985224646505578546),(1656,72846488553457668425375913),(1657,8855482086162989105288),(1658,9408924976504311570578),(1659,9408974521053518479550),(1660,963883581633183830),(1661,584378731273516566066379456674),(1662,999917328065290387),(1663,4612100383681926283306),(1664,1144027566728003710),(1665,8781713157805590667459),(1666,9445818463005819003055),(1667,1148518521434792089),(1668,855784546259771542),(1669,972894630654967954),(1670,1148531167764930743),(1671,1139540462862442682),(1672,1022438076189417667),(1673,106664910282911),(1674,4612172441275964211226),(1675,2804103275730471821316),(1676,999920078253678751),(1677,1085498917607686295),(1678,1053963273782206618),(1679,3969995445642372536025202401366383602140495876),(1680,69288179740780386733907255217998577668),(1681,255045269985485213823152980018),(1682,9187464955237546303636),(1683,842270998262964375),(1684,72846562340430665466871964),(1685,8781708649257825312970),(1686,8080516175283046555797),(1687,1720444883825385531),(1688,1657456619972640893),(1689,1139540462862434491),(1690,963886880972759098),(1691,11946746019),(1692,139654890193136),(1693,1144052859522416766),(1694,136353804181599),(1695,102768066577119801248817220),(1696,15168135331),(1697,1144052860529279192),(1698,131948912238663),(1699,9372081028507650146428),(1700,1144046261109653599),(1701,117656267833439),(1702,9372081028507650146372),(1703,1144052858179518559),(1704,1148531167496429731),(1705,1080981572541087827),(1706,9372081028507649425476),(1707,76775645045663053022609610),(1708,932350138709885086),(1709,196271215050811),(1710,1612349146919657510),(1711,7969948287086235893896),(1712,1414199006632304666),(1713,631420150313545195517422117050),(1714,1144052856300830844),(1715,102265185853589),(1716,8855274894738653503546),(1717,14832795845),(1718,1135009369202589759),(1719,122060489138370),(1720,14094456518575207211070),(1721,138554573144173),(1722,1148531167496462499),(1723,559611164336586053228418064542),(1724,940942638015984523951876816988),(1726,233104854581307),(1727,529902416745334137756664234034),(1728,1724948483452756038),(1729,122608030015637),(1730,76473265944722269415891090),(1731,31133455840301347754287154),(1732,9372081028507650130046),(1733,1144030866068275284),(1734,9371950410921632088210),(1736,122060556427461),(1737,8707723493685574607012),(1738,131407344656581),(1739,72544183216976832465182788),(1740,1134976933408137323),(1741,1135035757481656431),(1742,968387732694122642),(1743,8191327264457945964706),(1744,67405695090315589963759774),(1745,1053953926456688786),(1746,68726725296196),(1747,1116999372766601378),(1748,628949711434265948316023521456),(1749,76775645036644307955597406),(1750,11585672273255928922138),(1751,1080966173674037306),(1752,9187478466035421986971),(1753,563009331210444826),(1754,67405731997299143102152851),(1755,70730351792736861527957666),(1756,1616862092395864126),(1757,9298240005717405696068),(1758,9150512908747482087582),(1759,139650460352638),(1760,1053962722549948575),(1761,1135043461244207172),(1762,70730278001255318868762810),(1763,1135039061720817748),(1764,71032583252144118314819770),(1765,58639396266423068233318546),(1766,1720492717882990702),(1767,121510599106754),(1768,5152326321881675615128444368281774),(1769,8191340768108928786603),(1770,9408825884671951257790),(1771,9408897943914786971846),(1772,77380661281220939132428446),(1773,67405695090315592111341726),(1774,77077913394053757955432645),(1775,616560336222705108720767320222),(1776,1053959969072562271),(1777,990912328102264981),(1778,8707921672961711890605),(1779,71032361864182091096711346),(1780,1080963974650896487),(1781,38387342839918694645801010),(1782,8781713157804113813660),(1783,14020606462192799055964),(1784,9408902456310104449197),(1786,1062978719843958959),(1787,106663500767381),(1788,1058470720022175893),(1789,1135024768069378134),(1790,12618536833292132057170),(1791,14020489382900232331350),(1792,9408893440865653530778),(1793,139654621479007),(1794,102263105044543),(1795,1135023666812919866),(1796,9372063010809263374463),(1797,3023177),(1798,106663500800151),(1799,14966907074),(1800,972895730368266390),(1801,14094366416890007248990),(1802,927845989125308574),(1803,102263104798783),(1804,12102199151415320870980),(1805,1720444884228038715),(1806,572025879535517755),(1807,138545310965845),(1808,1135039055009652821),(1809,138552693014621),(1810,8634067138823836876949),(1812,8117553799512148492474),(1813,1135039061720694877),(1815,1139540462862295213),(1816,8080529691030267969695),(1819,1135043461243240508),(1820,1135043461244231748),(1821,9372081025201866309692),(1823,9372081032905696657476),(1824,71938096822548198619160739)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2307234,get4 s2307234 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2307234 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22841768a790c05 0x254a3ddc8a71696 0x29e63dd883f0a7a 0x14f42b88c790b59) (w 0x227c43588ad07aa 0x8ac11687bb14f2 0x9ac3a784b3001e 0x13646c6817b091a)) (q (w 0x186c2ea86210ba6 0xa3c14886790bea 0x28bc63e845b1752 0xac164831d0926) (w 0x35bc0e6838b0a16 0x30ac6fa8010839b 0xf0c2e142919752 0x2a44420438b876a))) (q (q (w 0x8021dac1cd0626 0x271a285c1c30346 0x27f46cc467987c2 0x160415c889c8e9f) (w 0x29e60cd822a8f77 0x6525acc2190401 0xcac6724c2b8cee 0x15cc63d4c698bfa)) (q (w 0x31ce29e857389ba 0x38ea63cce130c05 0x336642c88b30552 0xed4672c31d1b85) (w 0x73418883130522 0x116c5d48d849af7 0xc4400a83b51af6 0x160441e43b5839a)))) (q (q (q (w 0x27444c74d7b8c06 0x22744438d6d0b02 0x1d3a4e8c8a510d2 0x1d04301883d0f76) (w 0x124c3a7c82d18e2 0x1c7c00847bb8a0e 0x1eec4224d6d8972 0x2ea46b68291063a)) (q (w 0xc4418983b51522 0x1eee1da89df039a 0x2efe199805d177d 0x2744638874118f1) (w 0x1eec6e249d199b2 0x73418883130522 0x18542cb801098e3 0x274466cc4b90976))) (q (q (w 0xc74638842f0baa 0xa443dd85070926 0x73418883b50626 0x1eec00a8bbf0592) (w 0xed44ef81cd0622 0x277e3db88268f77 0x123428582a50db9 0xcac030850d046a)) (q (w 0x2a344ef4bbf863a 0x21e2638cd730e82 0x15ce45288690ae6 0x2ea418e8ab70021) (w 0x31c45614ab78622 0xc4c18e8d891522 0x5142b94ac38926 0x36246b9883f1076))))) (q (q (q (q (w 0x31c41258c4a98e3 0xb2455b8bbf1586 0x1eec24983130522 0x734188845b0212) (w 0x2b0e3888d30956f 0x36ec5078d731b49 0xa4418e8ab7096a 0x73418887bb0626)) (q (w 0x1f1c6928d4c956f 0x2efe18e845b1bc6 0x2efa638c42f1bbd 0x425dfc311002a) (w 0x2432692c4b3096e 0x276c39f82770e02 0x326436e89350e52 0x362450782ed17fe))) (q (q (w 0xc745df8d2513fe 0x1ec50142778926 0x35cc2b988aa8dbb 0x9dc5df86dc8ae7) (w 0xc441898291076a 0x9de55b87bb039a 0x14346dd8d970355 0x10c30a8b25043a)) (q (w 0xccc6b184350baa 0x12d425d84b9063a 0x4470087c700ba 0x2adc13b84b90976) (w 0xa441da80150592 0x1eec0e683110626 0x174c1478c3884ef 0xa3e2fe845b1752)))) (q (q (q (w 0xc4c147827708a9 0x7360e680150622 0x363213bc24b18cd 0xa8a1dac0771436) (w 0xed236ec251038e 0x334c36e86a304a6 0xe5c198844f1b9e 0xcc60e682c90056)) (q (w 0x1cb449786031161 0x117c1dac8af1382 0x11f445c856f0926 0x37d461480110976) (w 0xcc40e6844d0626 0x1d043628c6a8f77 0x124c22f88b10c06 0x349400887bb0976))) (q (q (w 0x22e46148df50ade 0xc4c0e6844d063a 0xc7471f47bb8662 0x276e0e6847d0f76) (w 0x27fe0e18e39053d 0x1eec18e89db1436 0x7342278cd308fa 0x27fc69249db8592)) (q (w 0xcc43dd831d13b6 0x7342278cd308fa 0x73423e8ce50592 0xcc60e68d6b0f76) (w 0x2d623ddc2c111fd 0x1fb442748ff843e 0x2f446e688471096 0x235c2b781cb1b7e)))))) (q (q (q (q (q (w 0x141c19684931172 0xcc41cb833319a6 0x1d3c3e147ed839a 0x2744249845f1522) (w 0x31d4249831d0fda 0xe5c199847d0a0e 0x33623f6c1cd0662 0x27f441349d18c3e)) (q (w 0x70c416829f054a 0x12dc6ef8df503aa 0x334c23e89d10fda 0x2eec63a8333080a) (w 0xb2418e8507065a 0x734227844d072e 0x72c01547ed8662 0x73422688b90a6a))) (q (q (w 0x1ca41768a4c93a3 0x27445078d471aaa 0x124c22f831d0f5a 0xccc0e68cd30fda) (w 0xcca394c1cd072e 0xe5c39489d188fa 0x1bd42f54729839a 0x3a46b98a0f102a)) (q (w 0x70c14f82a51812 0x1e7418e832d0022 0x379435182530496 0x35e23cec6a30ba2) (w 0x283c3a886f70dea 0x32ec0088df11ae6 0xe5c22f831d0f3a 0x12e4164844f089a)))) (q (q (q (w 0x102423f84050976 0x1fb439481cd19a6 0x27440e683970666 0x350a37ac1cd072e) (w 0xcc437a84b50fda 0xcc60e6847d080a 0xcc437acd6b0399 0x1b746d386a28663)) (q (w 0x1ca6669853708a2 0x13b435181110e41 0x334c0e587290ba2 0x1a8c1298da28e53) (w 0xa6a3cec45d0dba 0x1c8412881c71c72 0xac394879d0222 0x334c19882c9063a))) (q (q (w 0xed2394c1cd08fa 0xed645c856f1c06 0x1ca41da8c9b0f85 0x73423e845f063a) (w 0xed45dd8426876b 0x7342028331072e 0x1a8c146829e876b 0x72c22883750dba)) (q (w 0x4443ad428d9bca 0xa342e884ed0d46 0x33da146c47d19a6 0xcc46ee46dd88fa) (w 0xb241da86dd076a 0x37321dac1cd0662 0x35946df89c11356 0x117c45c8de50ade))))) (q (q (q (q (w 0x31d4196847d19a6 0xe5c5dd83510a0e 0xed45ec8331039a 0x208424f874e8dbb) (w 0x1b740398a91105e 0x31d423e845f063a 0xe5c5dd83510a0e 0x1ce1da8331039a)) (q (w 0x334c14681cb11ad 0x11f4164831d1a9a 0xe5c5dd835100e6 0xa361da8331039a) (w 0x44c03e8d5712ed 0x54188831308ba 0x117c18e828d0056 0xd44039847d08fe))) (q (q (w 0xcc40e683971776 0x1d44561402b876a 0x323c44e4073941e 0x35cc039888710d2) (w 0x31d422e82991522 0x11f422f831d17b2 0xb2430c856f1846 0xe5c5dd83510056)) (q (w 0x1ce1da8331039a 0x1bda146cbf519ad 0x298214ccaad148e 0x226442782b9051a) (w 0x261470c428d8532 0x221c434889d14e6 0x7bc0d58191051a 0x235c02181b503da)))) (q (q (q (w 0x1ec0a385a101d2 0x3204089823f00fa 0x11742e9850d01e2 0x32ec00a83110626) (w 0x15bc5dd835100e6 0xed40158c230c32 0x11fc2048cd308fa 0x117c164831d080a)) (q (w 0xae19881cd072e 0x3574282833f10c5 0x51e1ea885a80e7 0x67a0e6c2d31089) (w 0xac37a41ef91fe 0x21ac60c88ac8057 0x44087845c851b 0x226c50088a28533))) (q (q (w 0xf41a482988593 0x117408881c70386 0xc460fd82ca807b 0x3212198c6330cfd) (w 0xdcc00843b580be 0x14161b980788813 0x196236ec6a319a5 0x31fc3b346f58b1a)) (q (w 0x2c7421647298022 0x1d462c987568e9f 0x334c09b838d0921 0x23bc351829d08ba) (w 0xcd452247578222 0x4241b780608ecf 0x168a3cec45708aa 0xf046ab4227844e))))))) (q (q (q (q (q (q (w 0x1f0e1bb831b0a62 0x3782369c2530da5 0x24bc4aa8d4b00ae 0xb7c16e800e8fdb) (w 0x21a419f888691ff 0x25de25c8cac92ab 0x23ba282c505118d 0x11c442d49859b6a)) (q (w 0x276e56589c093a3 0x115a4ffc9d110d1 0x334c6064a0399a6 0x291e0788dac948b) (w 0x2986157824104f9 0x2ade5018cd317a5 0x2802561c64b1741 0xe941d687131462))) (q (q (w 0x32e0658038875b 0x2b2e4508b4b0b51 0x2d2e43089f91131 0x271422f8c9f08a9) (w 0x1dda5acc701128e 0x79c09283a71692 0x1efc4f0890b070a 0x1d045468a4d0d7a)) (q (w 0x180c39f8701128e 0xea61d48776824b 0x1efe5b5815f09ad 0x2936193855109e9) (w 0x28e618e8a390055 0xe72293c4750a4d 0x23846744b4986e2 0xd401985029743)))) (q (q (q (w 0x1cf6275873c977f 0x13fa59cc2b31671 0x334c6744bd38746 0x306645d820897eb) (w 0x154452688bb13d1 0xf5c0ae84d29853 0x94c3ab4c67917e 0x13b41288a5e98d7)) (q (w 0x12dc0e8800c94bf 0x1d5c4a682a3190b 0x14d264cc11104a6 0x2e741ba85911ba6) (w 0x340a64dc2df05ba 0x327e52f872109d6 0x4943018a330591 0x228c2c087f30efe))) (q (q (w 0x43c6094a339136 0x9441558c9b0542 0x72c36987210fba 0x319a609cba10582) (w 0x1d4414c4c678d76 0x326e2758377185a 0x94c3ab817d0019 0x1d5e238872682fb)) (q (w 0x32b61b8813500c1 0x211a20bc371082d 0xddc3984cbb929e 0x117c4e04cd989d6) (w 0x6240e4820099cb 0xc6c50f8af28313 0x73a0e4c4eb06ee 0x13ac67d41cf8b26))))) (q (q (q (q (w 0x73c0074201802e 0x1c820e7c4ed185a 0x6260e586d30312 0x2ce432686f50c09) (w 0x1bd625184a50566 0x100c1fd80b713c9 0x25744998d1e93cb 0x1cfc1084a1f864a)) (q (w 0x19642c68a1f0dee 0x136c10484790c9a 0x2a343628d1e8423 0x14c10885530e66) (w 0x128c2528c2908e2 0x1dfc108c32509b6 0x219c44d87f30f7a 0x2bce5c98877115e))) (q (q (w 0x2ce260ccc190f09 0xce41864b39973e 0xda434d82450c66 0x193432886b116ca) (w 0x29341048479030a 0x136c4ae8947123a 0x326464f430d864a 0x14c33c853b110a)) (q (w 0xb3443b88af10ce 0x30a60cd87f486d3 0xda4616cae710a9 0x1cfc30186070ade) (w 0x136c19e830d0d9a 0x226c43388af10ee 0x10f43bf87bd0fe6 0x2b52186c51115e6)))) (q (q (q (w 0xda60158bd9119e 0x724084847f08b5 0x23b46bb4cf786ee 0x2fd448d84b70306) (w 0x14cc1ba805b0a76 0x74c487825115ea 0x43c0e74cfb89da 0x233a681cbd70b62)) (q (w 0x156c56a837719a6 0x327e52f8c9f0e42 0x55c4ea84390815 0x1314669898506d2) (w 0x94c6358c990d46 0x15bc1668c9f0222 0xc3457986030c0e 0x8ec152818886d3))) (q (q (w 0x117c66985e70ab6 0x36a429d88c29a3f 0x36f41b883db0472 0x4446308c7d129a) (w 0x33dc68f8cfb0e42 0x1d045188a8d1472 0x1cfc4a3889b09b6 0x20ac18688af06d2)) (q (w 0x2e740ac8d1898c3 0x347c63085910b26 0x28c45468a3919ee 0x251c44d84db0e82) (w 0xc3445783690e7e 0x340c64f4c619056 0x33dc6308c990e42 0x1d045188a8d1472)))))) (q (q (q (q (q (w 0xc3444d84db06d2 0x261426288ee98c3 0x19640b181390e42 0x824328864d0c66) (w 0xcdc2c683ed159e 0x31844428bdf138e 0x28e44f78cf71a3e 0x2a344cd8a31128e)) (q (w 0xc341b487410e7e 0xcf43f987bd0efe 0x2bcc457889b09b6 0x32521b4c82b10ce) (w 0x27bc59c4acf88be 0x290a59cc95d128e 0xc0e04a43849a 0x29407e83f300d2))) (q (q (w 0x9046b08a610cbe 0x195431b86810ce2 0x2ce44f78b9f0566 0x1cfc54689470d1a) (w 0x10f420a8ae70e82 0x1dfc18683f50a22 0x136c19e87f30f7a 0x219c57988af1136)) (q (w 0x3582001c36910aa 0x163432788bf027e 0x2f7c20f8b9f0566 0x251c3468b3913de) (w 0x1cfc546899b1462 0x221419f8ae70e82 0xcf41b488550006 0x226c43388af09b6)))) (q (q (q (w 0x2bcc3bf87bd0fe6 0x180c0928d808007 0x1d943eb88630b02 0xc51988ae824b) (w 0x2172001c43d15e6 0xb046b342b3893e 0xdc42d9859d021a 0x17f43ea85f50822)) (q (w 0xac23e845708aa 0xb040c4430d8aae 0x62611d85571936 0x257434d8b8309f1) (w 0xc040af80fc86d3 0x70400082a71456 0xa9c1b4827d0d2a 0x1dfc288843d0482))) (q (q (w 0xc3443b83250f7a 0x62442a81db10ce 0x13e45c183fa86d3 0xda43478a8d0d8a) (w 0x19c434086850466 0x1634329806d117e 0x1ef43bf85a70c02 0x117c26d83250fe6)) (q (w 0x219c25284a303b6 0x124c470830d10ee 0x2dc3388b7680db 0xf940b2863504c2) (w 0xfec556809d0b9a 0x28c434684f90806 0x1d0439f8a8d0d8a 0x1b416984db0c0a))))) (q (q (q (q (w 0x2384252818910aa 0x1ef43bf843d08be 0x124c1868877064a 0x304c640406d90ce) (w 0x155c2fd812b085a 0x10b2130c4570faa 0x4340e78721015a 0xdc458e82610b66)) (q (w 0x1b43ea845708aa 0xc24985571056 0xa82036cd3d1136 0xb040e58de50ba2) (w 0xe742dd85f484c3 0x113c130436986e2 0x2e821f9c8e1089a 0x47c38541898312))) (q (q (w 0x29b420183cf09a2 0x1cfc3a286c51292 0x23840ed8ae70e82 0x14442f085a708be) (w 0x47e19287f30efe 0x115c07882d31455 0x47c616873f0d1a 0xc3443b818910aa)) (q (w 0x20ac433806d0006 0x155c1f98d328313 0x155c01583f306d2 0x11f408f8876861b) (w 0xda61868c2c823f 0x2d9438483cf0aa9 0x1dfc12081850cbe 0x247427a81e90f7a)))) (q (q (q (w 0x27522aaca8d064a 0x1c844098df7049e 0x1840e488410556 0x28ac2d9813301e2) (w 0x26b42fa841105a6 0x29b42aa88770bfa 0x1cfc3a28a310d1a 0x215408f83690e82)) (q (w 0x219c26d8189061a 0x155c015806d1136 0xc2f085a70a22 0x47e4f18a1e80db) (w 0x15a0c4c69f06fd 0x279c34d41c99c2e 0xc361208185143e 0xf421343698a8a))) (q (q (w 0x1a8c14d843b08a2 0xb34420824b169e 0xf62408ce711c2 0x1d0439f8a8d023d) (w 0x221208fca0f00ae 0x2e722aacd3d11d2 0x113c25984b70f76 0x15541698855007a)) (q (w 0x23840ed811f059a 0x1fcc3de877f08be 0x21dc45188671136 0x2d3c21d8426807b) (w 0x10ee16688410496 0x148c5b5820b117d 0x28c4380811f13e2 0x25d43a0873f030e)))))))) (q (q (q (q (q (q (q (w 0xd6c58e843b00ae 0x380c25184a508aa 0x1fcc3de877f141e 0xc94451889b0b02) (w 0x47e43b8867007a 0xd6c2398caf0a45 0x5942a2845513ca 0x1c044f1891d0f6e)) (q (w 0x1d0439f8a8d0d8a 0x9d408f8ab90c7a 0x1fcc3de877f141e 0xc94451889b0b02) (w 0x1b401e886710ee 0x34bc42a403d8006 0x24741b487b6823f 0x1d0439f8a8d13c6))) (q (q (w 0x283c01e8855023e 0x226c3f987bd0efe 0x219c43b83251146 0x1ac40c4403d80da) (w 0x2794239864d0cf6 0x1fcc3de877f04ea 0x47c1868854823f 0xb240b285450672)) (q (w 0x1c044f1891d0f6e 0x1cfc54686c51462 0x2ae431e833d0e82 0x21dc192803d0926) (w 0x1ef43bf8a0f087a 0x226c2c088670fe6 0x9c201ec06d1146 0x1c845ce8841032e)))) (q (q (q (w 0x2e943ce836b01c2 0x43c1608ce70516 0x104405485fd08aa 0x10b208fc47d08ae) (w 0x4a408f8e091902 0x2f6458e85b70822 0x20ac22b84551442 0xc01e847d00da)) (q (w 0x6265148a1c823f 0x104416184310182 0x16dc01585fd0816 0x204a0cbc47d18b6) (w 0xce620582c98862 0x16dc50c8c391369 0x65c19c802b1a3a 0x28c44c68885096e))) (q (q (w 0x47c2498ab90e82 0x228c2c0803d08fa 0x1b4507889b10ce 0x164c58140038006) (w 0x3474208403d95aa 0x17d42b0873b0256 0x1b623e89b50fe2 0x1c6a08fc1c30535)) (q (w 0x88414e41978482 0xda618684f88673 0x18aa001c0031161 0x9263268b650492) (w 0xe262e183890a69 0x10ee4418145110d 0x155643a814510f1 0x16764018e1b1021))))) (q (q (q (q (w 0x2fd20c0c1d30301 0xef42d145c38e62 0x85c11a8cc70a6e 0x24bc4eb45a38abe) (w 0x7ec0fb81aa8bf7 0x1a565b782588c03 0x1e2001c0030a11 0x2c9c59d46b18222)) (q (w 0x2a3437c81aa8e13 0x254c3a08191045a 0x8b629e8bff0c7a 0x1be62408ce70bed) (w 0x13d2398c3e10e11 0x17e239dc91b04b2 0x232c241897591be 0x1cee26d873a93ab))) (q (q (w 0x9621a2cb190689 0x81c2d549e7816a 0x23dc38a857b155a 0x287e0068726840f) (w 0x3542519c4b50c25 0x308a579c61512ee 0x17441514b039506 0x23743694b198a66)) (q (w 0xddc14848dd8222 0x163c309429189d6 0x2cee6b384109673 0x7146754b65821a) (w 0x2ddc0e281a296ef 0x2f420841a38b7a 0x68e03b81a300c2 0x2dde1718a5f00ed)))) (q (q (q (w 0x21ca5c1c2cd1845 0x381c3b185411662 0x1d3c22e4b9f861e 0x304e25a815502a2) (w 0x308c2cb82e91729 0xb9c30a4c2d8c26 0x30b264cc59718c3 0x304c3944c2d92ee)) (q (w 0x25dc6118c9b8b2e 0x281a519c4b51466 0x282a657c6130b62 0x273a3b5c76b0022) (w 0x282e00a80170632 0x21c44368a7310b5 0x211c69a89c699d7 0x65a67bc84f1096))) (q (q (w 0x216c42e8cfb87c2 0x346600a837a9a07 0x308a36ec44f0db9 0x2e0c6d64d1f85c2) (w 0x68a5c1c45701e2 0x16dc0158b49058e 0x73c41581a38b76 0x2e0c25d860f1436)) (q (w 0x1a344a7845f0522 0x215445782a9128e 0x21025c1c5b70b1e 0xcc2697c81316ae) (w 0x25432f81c107d6 0xaac390873302d2 0x372461d8cff03b6 0x1ef43bf845f19a6)))))) (q (q (q (q (q (w 0x215412082cd1146 0x2d245b28456812b 0x84c04a42ab8522 0x219c19f8a7312da) (w 0x226c155888509b6 0x1bdc01585bb0b1e 0x16dc0018b831a5e 0x228c53488af1146)) (q (w 0x8040d140958006 0x64411581c519a6 0x16dc433833f12da 0x73c28788850b7a) (w 0x12ec25a860f1436 0x16dc5c186f7012a 0xc451858f1136 0x286c1738840812b))) (q (q (w 0x25459c86150006 0x25600188a30b1e 0x68e001860f1a5d 0x65433b80f31b59) (w 0x21543f987bd0efe 0xaa466981db059a 0x115a100c855115e 0x160c2708201148e)) (q (w 0x263c191896d0b0a 0x21541548867067e 0x221416688af0a82 0x226c001860f0346) (w 0x1cb43458a3113fa 0xaa44f08733151a 0x68e04a88af10aa 0x25b41f684e111cd)))) (q (q (q (w 0x219c19f831f138e 0x80644287bd0efe 0x308c2498a1b0406 0xc2d981a31566) (w 0x266c4fe85411136 0x27843998a8d1462 0x25445788550552 0x68e4bb8b9c812b)) (q (w 0x2104155c2e905ce 0x143e2cb86148663 0x2541988c231436 0x59c12440958006) (w 0xf9413f827d0236 0xfec20185530b9a 0x1b14192891d00a6 0x2a34526872d0d16))) (q (q (w 0x136c23885e70e66 0x1dfc16688670493 0x215415487f30f7a 0x133a201c8af10ee) (w 0xf5e1eb8c230926 0x26c123862f0d76 0xc94190871b124a 0x221461883e11422)) (q (w 0x169c2d984031566 0x1b1439687bd0efe 0x1cdc5368a311336 0x179c3998a8d149a) (w 0x136c42a82a908e2 0xf5a201c8af10ee 0x18bc42086bb0556 0x1c6c492809b048e))))) (q (q (q (q (w 0xf8450883250642 0x100c51988851862 0x266c5188a6d149a 0x1cb439b8a8d0d8a) (w 0x21dc23885e70e66 0x1dfc2d38003012a 0xaa444d84db0f7a 0x364204ac855115e)) (q (w 0x187459c43d78c22 0x25430e83308807 0xedc61143318006 0x25600180950662) (w 0xc04a8d1f1081 0xede1ba85c28663 0x1b72037c06f0e65 0xb8c64f890904a6))) (q (q (w 0x14d22ddca1b0b2e 0x165c17187511606 0x16dc55545bd83a2 0x28c410045bd8b7a) (w 0x38dc3998a8d1336 0x150444d82b91186 0x124c100c8af1146 0x16f42e1c203096a)) (q (w 0xc04a83311436 0xb8c17281a28663 0x30920d1c61d0c2e 0x68c50d85bd85c6) (w 0xe00180950662 0x359a04acb3b08ad 0x68e22b841102a2 0xcc61728c6b00e9)))) (q (q (q (w 0x37ba308c2ab0c29 0xe6c22a467792fa 0x24265468c768d77 0x1862492cd910129) (w 0xdc4695497d82a2 0x340078c0a931f 0x52c0aa80ec93fb 0x26be27189ae948f)) (q (w 0x1682526c3c11989 0x1172534c07d00f6 0x1f400a83730226 0x2aae173861886e7) (w 0x17f2581c07d1ab1 0x11f404a4b3994b6 0x2144571884a9677 0x2d964278853108e))) (q (q (w 0x20825c1c3bd06f5 0x209c271881f19f6 0x359c22e4c0b904a 0x8bc2bd8a9e984b) (w 0x327e5b88884953f 0x279a284c0030a11 0x204a4f3c3fd016e 0x330422e4cc581a6)) (q (w 0x29345d14cc188aa 0x3096612840e99f7 0x33ee3098cfb0c2d 0x207268fc47d1441) (w 0x2bec6484d2b931a 0x20ec41a88431066 0x1c9a697c56f1042 0xb435f86930492))))))) (q (q (q (q (q (q (w 0x1b5c00682a90e1a 0xba46a88d0d1542 0x28cc2838d2f185a 0x165c30b82cd12ee) (w 0xb6284861f0c26 0xc3a349ca311a55 0x283c41686930e66 0x242c37f87628d7f)) (q (w 0x213c44b889d0a82 0x1bfc35f88208dff 0x1dac0a8845d06b6 0x68c22f847b08fe) (w 0x165c2d8802b005a 0x28cc4bb86130ade 0x1424283861f0c2e 0x21cc2c0887a805b))) (q (q (w 0x1afe58e8cc08b63 0x150465346ff884e 0x2124439887b0b62 0x127c474490b90f2) (w 0xc942a08ca4985b 0x245c3d48248994b 0x1ea665288510fd6 0x2efc3d481c910c5)) (q (w 0x2a34518892f1306 0x283c5cf87330e5a 0x35940168d3b1216 0x726284802d0a0e) (w 0x21c44308ca51139 0x317a0e4c1c9112e 0x1bdc18e8947183a 0x15042c08a0111aa)))) (q (q (q (w 0x1fae5e888508f53 0x1ea61a883350f52 0x212c485c9f51319 0x4961598124922f) (w 0x15042c08ca7122d 0x72450787a9024a 0x10f42848507005a 0x1424283802d0fd6)) (q (w 0x244c35f8350824b 0x141c0928dbe8393 0x141c6b2802d0a12 0x141c412802d0a12) (w 0x1bfc214402d8a12 0x1afe5e88802824b 0x21244238e071859 0x92443646ff9096))) (q (q (w 0x267c3b687df0f56 0x32523d4c2a905a6 0x7523f5c9d10566 0x14244d189178a0e) (w 0x352c64a402d805a 0x21946a488e89307 0x10ec2aa81451c42 0xfc558498d8bfe)) (q (w 0xd5c4b689f70306 0x1aac518871512b2 0x1d8c3998735151a 0x216c1ea8547067e) (w 0x30d433b49d190ea 0x19de4328e2b064a 0x14a4facd5b1395 0x21744368ab18a8e))))) (q (q (q (q (w 0xc9449a4c1d9106 0x23a49ac849108e 0x247427a8a7303d2 0x1aa4353895d123e) (w 0x38642d2849d0942 0xc9419f83d5179e 0x1fdc3e0878310d2 0x221c1f084db1156)) (q (w 0x16966b48858811f 0x51443d89f510d5 0xc9443549f58a8e 0x155261ac87b185b) (w 0x31b66c4814518da 0x304c60182290e51 0x175430b8cfb0c26 0x127c5ef4c13824a))) (q (q (w 0x2f7e518899b10da 0x33ea600cc0109fd 0x329628481250baa 0x329e1768571114d) (w 0x2e8a67dca690c31 0x34ae30b86131606 0x34be39e8373069d 0x2222349c6931041)) (q (w 0x22b443d886b00a2 0x23c43c4d33931a 0x15b2699cd331a77 0x93c3ad456d8736) (w 0x27d44084d3d849a 0x49421988150b4a 0x142422f802d1a66 0x22ac2bb88b293eb)))) (q (q (q (w 0x362463685729a87 0x2ac443d45739ae6 0x34ec4ff8e2b131a 0x33f401c498d9a66) (w 0x174c58e84ed085a 0x2634636c7d508aa 0x33f63ea802d1a7a 0x115c22a8b1d1b61)) (q (w 0xb4284898d1a67 0x15cc4fa8cfc931b 0x27d44c64cfd805a 0x2744424498d99fa) (w 0x2a344e58d0293a3 0x136c3b187330e5a 0x14c42349f58a8e 0x274433b854713ea))) (q (q (w 0x143469d89d1983a 0x300c174872899fb 0x4942ea861717d2 0xb467e8509194a) (w 0x19dc43a4ca5931a 0x27d441a46779106 0x32940168677126a 0x142233bc02d1a76)) (q (w 0x263433b89359826 0x2cbc4084677805a 0x51440b498d8c4a 0xb43128b2f131a) (w 0x25c24c6c5090cee 0x221c4fac33f1646 0x263445588691166 0x614473498d805a)))))) (q (q (q (q (q (w 0xfac609c3ed11cf 0x28c432f82630a06 0x33fc399820f0d12 0x103c22f80b31382) (w 0x175416683d70816 0x136c2b786130c32 0x2e92652c2af0482 0x115c2058411086a)) (q (w 0x251c51c8def08be 0x329453986f712ba 0x1dec42985090cee 0x136c6a288650f72) (w 0x26340168883005a 0x19741688a60994b 0xcfc1d781c10fae 0x654281850111b2))) (q (q (w 0x18cc317867f0cea 0x61c32f83eb07da 0x25645df8241030a 0x28c4103868b18ae) (w 0x1ccc39a872d151a 0x6562a384db0ec6 0x1b5c1eb83751849 0x21442ea82e705d2)) (q (w 0x15bc2b886130c32 0x7045298a728383 0x151c0ca884707aa 0x33e46b3894a8383) (w 0x175417382e9081e 0x22042b786130c32 0x1c5451c895f0b52 0xf543998735151a)))) (q (q (q (w 0x704425885d0ec6 0x136c2848677131a 0x2cd20e0cca50a8e 0xb345308185030e) (w 0x1a2c2b785710c32 0x25642a38c570e5a 0x20ca1d7c733151a 0xfac1f683af14e6)) (q (w 0x28c432f8207177e 0x136c3b187330e6a 0x24921d7ca9b0a8e 0xebc41843d79962) (w 0x32944c681c1106e 0xf7c1a683c48383 0x2e5423d8dc906ea 0x229417382e907ae))) (q (q (w 0x26342b785710c32 0xb40e088ab0cee 0x98c39784d6875f 0x16a40f284f31a2e) (w 0x1c4c51c8e1907a2 0x257434386af14da 0x300437b86fd1462 0x1e0c15383af14e6)) (q (w 0x90419f84db0fee 0x19dc1ea888710ae 0x704434802d1156 0x19dc0e481c11086) (w 0x382c1ab41c18a12 0x31fc0068d5e875f 0x21841928a1287a3 0x253c3998a8d0d8a))))) (q (q (q (q (w 0xb443888991c46 0x19d60e0884f113a 0x21c444e8e2300a1 0x7246a58ae680a3) (w 0x151c3b1872d125e 0x19d444c884f0a12 0xb40e0889d113e 0x117c17f84d68cef)) (q (w 0x16a42b7861907ae 0x1c54536886107aa 0x151c3b187350e6e 0x22740168899109e) (w 0xb633b86750382 0x1354059803f02b5 0x2fcc1fd403f96fa 0x35246a28cee82b7))) (q (q (w 0x105437d41c19106 0x214c12085090382 0x141c43a889909b6 0x33aa17fc50903aa) (w 0x1cc21ebc86d1646 0xace423885d0566 0x19d61eb84db18f6 0x1d0439f8a8d06d1)) (q (w 0x1db43ef87ab14ea 0xc941ea87cf1096 0x19d4159854b0a92 0xda626d857707ae) (w 0x90419283d51a45 0x2164444886b10f6 0xd6233ac4db06d2 0x266c53683ff007e)))) (q (q (q (w 0x1d1440686c50d56 0xc941ea8ae70e82 0x21fc6a5886107c2 0x19d44278871113e) (w 0x1d0c2ce403f85fe 0x18040c8896911ee 0x169c63d853b0bee 0x10c402857709b6)) (q (w 0x167640b880d171e 0x4942ea8a2111c2 0xb401f8415170e 0xbfe28481d505fe) (w 0x226443a84db0381 0x18061b488448383 0x204233aca9b0382 0x23842ea84330b3a))) (q (q (w 0x7542838d33024a 0xb4284803f082a 0x35c60f403f85fe 0x1676174876a85ff) (w 0x19de00a8b8308b9 0x30c2ed80e7086d 0x32240a581510cee 0x1204241859d05d6)) (q (w 0x100c47d8045195e 0x186c30b82290b72 0xb4284803f0dda 0x52e50c867681cf) (w 0x1162073c0e70a19 0x186c37685f50a4a 0x19de192815a8b3b 0x3461e81fb1b95))))))))) (q (q (q (q (q (q (q (q (w 0x232c5888add0fea 0x120c11485991b92 0xef44de46fb91c2 0x120437d8ba30296) (w 0x185c17485070dda 0x2884284802d0c36 0x52e284802d0c36 0x29ca37dc3e10c75)) (q (w 0x219443a8325146e 0x18ec419472f9106 0xf8441b4731906e 0x20ec39788350e62) (w 0xbac0a8859d08be 0x141c49a814b1a56 0x185c114856f01ce 0x142401f86ed0c36))) (q (q (w 0x232c712403f805a 0x115c20581290056 0x240423e85d5081a 0xb6284802d007e) (w 0x325201fc6ff10b1 0x260c44f40e7893e 0x21b2094c84f113a 0x39e43c887b01ce)) (q (w 0x1db43ef87ab0491 0xc940ad82a907c2 0x19da0a5c7eb09b6 0x2de4435815b89b6) (w 0x52e169814a8b3b 0x221c6a788e910d1 0x1674073814b0e5f 0x84464a414b81ce)))) (q (q (q (w 0x1e4c40287c9102e 0x270439986c50cc6 0x8464018807102a 0x1faa073c0e71091) (w 0x9040a5459d8f52 0x2db201fc03f08be 0x1b144cd82bd12ae 0x2594399858d05ae)) (q (w 0x127c09089c10c06 0x212c42c88571a6a 0x48607387610fa6 0xfc219845f0421) (w 0x1cc62198210807f 0xfe016803f0bb9 0x1a2427d83f904c5 0xaa46458733151a))) (q (q (w 0x20321fcc2411382 0xb422f8129134e 0x17342ce403f807e 0x107a0a5c6ff0296) (w 0x37f419f85cd176e 0x266c1698dfb13fe 0x2b9c39f868d0e82 0x19ac43d8dfb093e)) (q (w 0x154c3b487db0c9a 0x127c23b8475192e 0x212443680e70552 0x39c238814a81cf) (w 0x270426d899281cf 0x21ec5bc824108e2 0x39e21e80e710b2 0x52e5738b270e7d))))) (q (q (q (q (w 0x353c26d84fb87c2 0x215c43c88b3110e 0x388c09440e781ce 0x1bd457340e781ce) (w 0x15442a9873f0e72 0x262468a868d0d06 0x904169845701e2 0x21243b487db0f4e)) (q (w 0x177423887308253 0x39c01f802d0252 0x205c5c38844807f 0x210a01fc0e7007e) (w 0x39c01f8815170e 0x20345c3883a807f 0x49201fc0e7007e 0x2dc43a040e78866))) (q (q (w 0x167601685d88253 0x307201fc03f0c3e 0x2704399865f07c2 0x274440f468388e2) (w 0x256412d83fc8deb 0x1a0c2e6824110a6 0x270439986c5151a 0x136c01f86f508e2)) (q (w 0x21fc028886084b7 0xfc12d80519132 0x96c073880684b7 0x20444e5880481cf) (w 0x2ac465d4683951a 0x11c434187331bde 0xfc092843301ce 0x494219880d04b6)))) (q (q (q (w 0x10cc04740e784b6 0x177440a808f913a 0x39c43c803f005a 0x39e2798262807f) (w 0x1cb212dc55510f5 0x14ec2d444f3832e 0x214424f89208aab 0x1bfe2bb8bde8d07)) (q (w 0x200a398c3ed13d9 0x11c440785811c3a 0x326a39cc80d102e 0x1dae309861712ee) (w 0x17623d4c66b01f9 0xfc01687cf8c36 0x249631085d88fd7 0xf6a49ac03f005a))) (q (q (w 0x17dc0fb85c715b6 0x120424188e10ac2 0x1cfc6b888168b8f 0x73440483e10d36) (w 0x73654d8803100e 0x11741ad8b1b101d 0x20344b883351b62 0x1d0439f8a310e02)) (q (w 0x24d4176881114ea 0x260e29e8c7a9297 0x21244c4c851108e 0x252e40b82ed1296) (w 0x21c443d85b107ad 0x2de431d886a931b 0x21fa31dc889113e 0x2042300c3e10c02)))))) (q (q (q (q (q (w 0x24d450781cd1296 0x18044c641cd8fd6 0x29d43a0865f107e 0x20c41768a0f1536) (w 0xb40e689a7108a 0x20220e6c9350fd6 0x904094ca750252 0x201c40b82ed141e)) (q (w 0x348440246019006 0x1f243aa8793101e 0x283c5c78a750e7e 0x2624429475585da) (w 0x205c17687551092 0x117c49a8601082a 0xfc50788e103b6 0x18ec45646018fd6))) (q (q (w 0x9040e0463b90f6 0x90433b41c190a6 0x1d561b4887e8cef 0xf8433b8369109d) (w 0x7044c682b30eaa 0x18045c3863b05da 0x117c3f58935141e 0xe3c2b441cd839a)) (q (w 0x4a609488068567 0x15a640b8a9b1006 0xacc2fe812b0589 0x4a609488168567) (w 0x213c4258d350d05 0x544136823f0252 0xacc02d8c810226 0x15a422b84551432)))) (q (q (q (w 0x73449a881705da 0x4a63f5803f141e 0x44c216807d0ff1 0x2864159805b1902) (w 0x24d4094845708aa 0x248201fc1cd007e 0x4a66a988a11a92 0x73639f8a0f0d35)) (q (w 0x1c4c146822f0acd 0x3004518849d0942 0xcfc57183d51b56 0x22b4435857109c6) (w 0x227c3e287fb114e 0x90409442b39112 0x28aa094c36910a6 0x159e1698a7516c2))) (q (q (w 0x24d43f581290565 0x29d41f081cc8253 0x213c438887f0482 0x1fac15982ed0252) (w 0x260c4304129926a 0x21c40e6c899112e 0xfc4d381288567 0x2dd44b5403f805a)) (q (w 0x1a9c3ea80c7123e 0xc94540845f083a 0x21ec31d867509b6 0x222444f833f16f2) (w 0x22b401f886b07aa 0x28ea01fc7eb126a 0xaf41ff8359066e 0x4a636286ab1336))))) (q (q (q (q (w 0x35c41ea83250e82 0x38146a5886107c2 0xda43ba87b310e2 0x24d401f81c10eaa) (w 0x10cc40b403f8fd6 0x7063f5803f024a 0x24740428b2b0619 0x1d0439f8a8d0d56)) (q (w 0x152c19286051262 0x15dc26d8c7b0a92 0x10545c7880505a6 0x49421981c11022) (w 0x10cc4068935007e 0x10cc401803f024a 0x270201fc03f024a 0x26410640859326))) (q (q (w 0x1874155800a8383 0xc3601f88410557 0x19ba19bc49f1571 0x36b45b7809f1716) (w 0x29b45be84e509ce 0x1d144cd865f0d1a 0xb4c57387410e7e 0x380c1f08241054e)) (q (w 0x226c43b88851162 0x182220ec77f0f7a 0x1cea2b4c2d50b1a 0x226c3f987bd0a7a) (w 0x15e445f46019152 0x15ec0c985008c77 0x19d60ae84d08327 0x13345b646778942)))) (q (q (q (w 0xb9c67944cd82ba 0x253a341ca430332 0x1e4e12084711326 0x193445f81930c55) (w 0x7fc02747eb8c9e 0x1dde1be8776809f 0x102a1d4c37d0751 0x13b457a47f988fa)) (q (w 0x24d61208cd69263 0xf24a5c59b16ed 0x12d4661403d80b6 0x26262308a2492d7) (w 0x64a4c6c01113f9 0x11cc62a419389ce 0x1dce03d8772937b 0xbfa00ec01d1a2d))) (q (q (w 0xd0c5c242ff849e 0x45e66d811693a3 0x2d1a4f6c24119fd 0x4440be49fd87c2) (w 0x273e67389ce82fb 0x2452266c0870999 0x93c65a4915803e 0x284e2d38ca693ff)) (q (w 0x1dca130c55f04c1 0x21c00e477382b2 0x289625b8da0803b 0x45a17fc01305fd) (w 0x2e9c21341178026 0x28ee2ff8d70946f 0x107248ac3e31229 0x10f401f8855061a))))))) (q (q (q (q (q (q (w 0x247412f83fe861b 0x2a04354895d1266 0x22bc18688a9064a 0x219c19f887707c2) (w 0x1e4c01f889b110a 0x221443b83e110aa 0x61c48d430d807e 0x2dc1fe4a9b8a96)) (q (w 0x2a6c3278b6b1563 0x11cc1fe4adb962e 0x136c1864add816e 0x28aa186c03f1136) (w 0x84c4734af585a2 0xcfc539896d0d7a 0x21cc1f583ed1a06 0x239e43687690f4e))) (q (q (w 0x22042a0805310b9 0x28c432f88e707c2 0x2e7c399872d151a 0x287a473c2410bc2) (w 0x163c5f48af31a1a 0x187c2c78615106a 0x1eac124885c95e7 0x1e4c1f087df0eda)) (q (w 0x163c30a82cd0552 0x12e425d8af30c3e 0x4e4264424991ce 0x116c33583bb01fa) (w 0x358415880f10c9a 0x197c4a3868d07da 0xe1c23b87410e7e 0x2b9c64b82d308be)))) (q (q (q (w 0x1f6c4368769192a 0x904249843d10f6 0x37ec64a888891cf 0xf843c94af38bc2) (w 0x124c12488e715e6 0x185417388308493 0x12ec30f86d70b2e 0x92470381210972)) (q (w 0x1bd2090c5e10b4e 0x1a52124c1210bc2 0x151c1fc8d7f14da 0x37ec6ff87ab0e6e) (w 0x354c1f083e70fbe 0x92412085e10f26 0x1cea124c1210926 0x2a3436283f992ae))) (q (q (w 0x1e7c64185e70e66 0x381c4de82b90fa6 0x484124884b1092 0x2a8a090c4930bc2) (w 0x1a5640f82498c42 0x21e237ac24917a1 0x302a34ac1210d2a 0x10dc2ed48e78fe2)) (q (w 0x221c6c3886895e7 0x207419289de9647 0x1fc4473853b0dd6 0x23a440e48e78bea) (w 0x2c8c30f88e708be 0x124c09082410d2a 0x124c59182491042 0xc3409086950482))))) (q (q (q (q (w 0x221c27d88b291cf 0x124c4738bd10492 0x13ee18686950242 0x23a4013c95d004d) (w 0x33dc42386cd064a 0x212c42b88490c42 0xc34090849309f6 0x1a562b8887289f7)) (q (w 0x1c3a473c61b15e5 0x15c429e85a917ba 0x270c39e8a1e93bf 0x238419988cb1be2) (w 0x12e42408483089a 0x3c3934a1f8976 0x20d45f4800d15e7 0x17d42ae83330e7a))) (q (q (w 0xcfc4ef8873143e 0x21b40a3885b069e 0x124c30d84bb0972 0x216a199c12110f2) (w 0x21ec57387410dfe 0xcce24988750666 0x15766298be9101d 0xc3409088e71029)) (q (w 0x20fc5e788328dff 0x33f404785dc91cf 0x23a401386cc811f 0x9e43283250cf2) (w 0x34008800f0e19 0xb9c0cd80808cf3 0x9c5e783e10cf2 0x23c30d85d90a1a)))) (q (q (q (w 0x260a040c24111ce 0x220442e808f8ae2 0x33e441b8be90e1b 0x20444188870c36) (w 0x124c25c84bb0dfe 0xc3427d83330242 0x22b45e7886a8103 0x222237fc3e10296)) (q (w 0x20437f88830eaa 0xc3427d83330926 0x33dc53e8b648103 0x186c36b883117d2) (w 0x215c24984b90976 0x21641b488528667 0x48427d80810666 0x187c2874081861a))) (q (q (w 0x340088af28243 0x484173883a8667 0x13ee5f1886086d3 0x20ea0cbc1970dd6) (w 0x65c44b850f97d2 0x1e4c44e861b1542 0xda444c884f07c2 0x12ec25c8aa110e2)) (q (w 0x52c44f419790fe 0xf844278493032e 0xc34040887f10e2 0x17141ca85be8103) (w 0x10641d18346832f 0x1ccc5e586c51336 0x213c3ba85c91382 0x21c4249889d1c3e)))))) (q (q (q (q (q (w 0x283a1a3c4db10fe 0x12ec30d8aa10a1e 0x5bc33743698972 0x9f41848b8b013e) (w 0x1a345be841904fe 0x26f43a0873f1336 0xda444f8e0515ce 0x21fc4278347054e)) (q (w 0x136c3d988710eea 0x10f404085c90b96 0x177a040c30d0926 0x1844420409f8a0e) (w 0x5be50d85970c3a 0x22fc168813f1b59 0x1bac1a1825d15b6 0x1bbc347893b0cc2))) (q (q (w 0x1dfc64f85cf0e36 0xf8444d87bd0fe6 0x21541538241110a 0x22a42498a1b0406) (w 0xf843c988af02de 0x2154186843d083a 0x136c0408877110a 0x482040c0811136)) (q (w 0x64465e413f85ce 0x8640d0416f859a 0x210a0d0c1b3035e 0x150464542199bd2) (w 0x30bc38e875707c2 0x34199801119f2 0x268c6ba82e5141e 0x9fe30f871f0c2e)))) (q (q (q (w 0xb461bb81d300e9 0xb441bd801703ad 0x1244150813502fa 0x11741c68ae1076a) (w 0x4d603d810f08ae 0x319a0becb590e7d 0x25445c48b290c62 0x266c5368b171862)) (q (w 0x270439987370d8a 0xb4624f847107c2 0xae44fd89ab13c1 0x146a184c5b110e6) (w 0x1ad432883650a8a 0xc3620c83410c66 0x185c172827f1729 0x19e213fc61f0e3e))) (q (q (w 0x3c67c875711d2 0x2e540068aa10666 0x9fc24984bb1ada 0x20438f861f12ee) (w 0x1b146168d3e84ff 0x21ec23889c10e66 0x31ac52f87268667 0x25944fd82cd0ade)) (q (w 0x74c16f8e30868f 0x117c4778757039e 0x251c46189c10a76 0x92c3d283470e7e) (w 0x21b44388309106a 0xd1e13f83330102 0x15a426784cd09a1 0x24bc536866312ae))))) (q (q (q (q (w 0x1cdc362899b057a 0xf844e087330e5a 0x297a1b4c49f08e2 0x181c30182cd0ade) (w 0xc9416a82d0872b 0xb46618895712ca 0x1b1415e892f0762 0x388c4e087330e5a)) (q (w 0xf842d383a386d2 0x10761a3827f0666 0x27bc27c855311a5 0x1b1442e832500a6) (w 0x270426d8733151a 0x1eac6fd805390fe 0xd1c20e876d0fbe 0x1c8c47f826c868f))) (q (q (w 0x18ac32681db0f3a 0x106412280c70682 0x266c15e865f0fa2 0xf843fb87c10f06) (w 0x11bc12584db110e 0x107622f88ef10f2 0x22941ca87a50e45 0x23bc20e8741066e)) (q (w 0x210c125872f08be 0x26f444e88b30102 0xd1c43c88871a9e 0x92c136434784fe) (w 0xe8a266c835083b 0xe8e2d384cd07c2 0xccc1d1841d106d 0x55c0ac841d1086)))) (q (q (q (w 0x20413f83470992 0x1cb416689a0868f 0x117c57089c1053a 0x1e9403c8c7d0222) (w 0xdd42c8824b121e 0x2044388309106a 0xc2613f8333068e 0x1b1415e892f05a1)) (q (w 0x11c44e087330e5a 0x243c03c42d187c2 0xe8e1ba85910f4a 0xc241cf85a705a1) (w 0xb4613f8333068e 0x1eac6fd805310d9 0x14e168876d0fbe 0x9144cd87010619))) (q (q (w 0x24843a0873f0486 0xe8c6cd88a50c06 0x1cbc22f846f130a 0x20421e88430496) (w 0x22cc1cf807f00fa 0x136c3fb87c10f06 0x353c4de83e1113a 0x9fc0298879110e)) (q (w 0x15842fb4053868e 0x316c240848319ce 0x204029827f8c42 0xb461da856c80a7) (w 0x2562184c25f12b1 0x2a34362851713ce 0xae42a385eb0e66 0x1fec5bc88ad08e2)))))))) (q (q (q (q (q (q (w 0xc3644f887b0f8a 0x371c02883690875 0x2c5c6324051861a 0x1b1415e865f1536) (w 0x136c3018741151a 0x19645de864c857b 0x1d0462885690962 0x29bc1a186e30e26)) (q (w 0xaf2186c4db07c2 0x353c4de8a6f0682 0x22ac1f084db1166 0xcfc42d42bd9a86) (w 0x20d4133819112da 0x21b446287331462 0x15b414b85348667 0x1664463845d076a))) (q (q (w 0xd1e25c8c2706ea 0x13ac1b4c3770a71 0xe7e2cd81d11296 0x204438833310e9) (w 0xe8e19288648667 0x2632258c6c51862 0xa62266c2e305ca 0x2f5c00c829986ee)) (q (w 0x1ec25d810f18d6 0xe7c0888b188a1f 0x143c4c6859b03a2 0x228429d8347099a) (w 0x12c439989eb0bd6 0x12c64418e210572 0x2a341f0830907f9 0xc2660e84710d8a)))) (q (q (q (w 0x1ec25d82990661 0x151c18488e28663 0xc9443043098962 0x17ac39986c51862) (w 0x388c44c82b90a8e 0xccc040830910fe 0x2f5c198430980a6 0x4445ed4333821e)) (q (w 0xcca1cfc39f04a6 0x1a7c46c44b185ca 0xea4360851f123e 0x2dc4de8add1272) (w 0x22fc57e867d0d66 0xf342b884db07c2 0x14044cb873a8753 0x147c0df869f0002))) (q (q (w 0xd0434086b906ca 0x13365378655009a 0x14c1848d3b1139 0x1f043fb82bc8613) (w 0x221c44e88790f06 0x146029830900a2 0x21b44398ae310b5 0x1be42fa42bd9462)) (q (w 0x1c4c0a385a88613 0x21d44398571057a 0xe8c27a42bd90e2 0x99c41943a3951a) (w 0xc9443188d90322 0x13ec44b450f89ea 0x2a3451883a30a1e 0x15bc37643a3941e))))) (q (q (q (q (w 0x219427dc4931922 0x283c44c861b004e 0x8c411783a8804f 0x218c2b885ab0b52) (w 0x19dc3b287a30fae 0xcc603450f8df6 0x133228bc0350062 0x16a411883cd0996)) (q (w 0x1f5c43185710b56 0x11cc23783e10a2e 0x133627d8bce8997 0x15c427dc22f0b55) (w 0x143c3b288630996 0xb845cd44cb899a 0x15bc37986150d5e 0x21844c1832517c6))) (q (q (w 0x9c26588970c36 0xe8c37187030e26 0x9e15e8a0f04ea 0x9c43f870d1105) (w 0x2ed2013c2bd141e 0x10f401342bd9452 0xc244ea853b00a6 0x9e02880810c36)) (q (w 0x15c41ea8a5315c5 0x21d42bb83d680a3 0x14c013887110f6 0x266c4e388648747) (w 0x7a44ad43d787c2 0x1ab427a891d06aa 0xf3c36686d112ba 0x35144328419064a)))) (q (q (q (w 0x1dec1f083d70dc6 0x26f444c84db0fde 0x14c01383a31a92 0xf5e125826e86ab) (w 0x132e4ae893315b5 0x20ca266c33f1501 0x25a4063819107ae 0x28c4266886b16fa)) (q (w 0x29ca287c6ab1336 0x247c56d89f30fd2 0x1aa4353895d1266 0x2f3c266849d0942) (w 0x145c3c387fb10d6 0xc32266c4db07c2 0x26f45e78b290eca 0x1b8c266849f0aee))) (q (q (w 0x145c01380810a1e 0x136c1d183e106aa 0xc941f08128861b 0x182417e85ac8253) (w 0x8c42a589f6899b 0x13342bf857d0fce 0x1d0462884d502ba 0xf5409486e30e26)) (q (w 0x26f43d9877510c2 0x1352094c89f093e 0xc34094450f82ba 0x4a61d1802706aa) (w 0x1924020430d90ba 0xd640c289e516d6 0x2a3436286ab123a 0xc941ea84db06ab)))))) (q (q (q (w 0x1b8c26684d48a2f 0x1f62266c7410e26 0x129425188bf0f7e 0x1c4c2d6822f099a) (w 0x152c28b851f8dc6 0xc341ea8c7b0a92 0x222444184db0aee 0x1db43ef87ab10fe)) (q (w 0xe8c02980270252 0xf4c23a8a40804f 0x11d43ec40538a9a 0xb9430b412988ee) (w 0x6445dc430d8976 0x16b21d1c2671522 0x92c13545178fb2 0x145e1ea85168a9b))) (q (q (w 0x19722bec6a303ad 0x1b0a2d6c6ad1586 0x4463f8c5904ee 0x114414f45b18fea) (w 0x21a402888a48b8b 0x374462645c99156 0xddc52887c31bea 0x177e4c780608b97)) (w 0x290a12dc25b10e1 0x1ff455c45eb85c2 0x18c61668cbe8c23 0x2e2c5c51bc9))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136355616989403),(2,17613853160288775911932482322849480708),(3,1153060607526346949),(4,188022595969046),(5,1148557009375445182),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1720444882751512638),(14,41784394915849),(18,1153061708312830135),(19,136903896252628),(20,1540300897656692758),(21,129758010237125),(22,128108004597946),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,1085496716369977517),(31,1121518367704514746),(32,2162697),(33,1245321),(34,1376393),(38,15089778950057228369924),(39,15906611389),(40,4169450608248899690569),(41,68727060938829),(42,100617259638807),(43,1720444883825385534),(44,1531278304836354068),(48,13691617436),(54,1153060609002791125),(55,1715931938080702534),(56,76171477301774765736493124),(57,13208922659568896106534),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,120410886275258),(65,563012082405703748),(66,563003835665760306),(70,13135072691160773132386),(71,4169446102449913503817),(72,89620667891861),(73,14462751801482010001480),(74,67103500542409780936261790),(75,1540282755445858323),(79,1153058409979510953),(92,1243039678521843730),(96,85772108734610),(97,116558702747794),(98,116558702772373),(100,152834129715218),(101,873798943896707223),(109,819742003801809042),(110,963857191877664914),(111,65289890285396626838331528),(112,990909029164458135),(115,11363685279701645279252),(121,65798368007487139863547262943834980356),(134,589330793994154389098380648603),(139,76472601789873624123146395),(143,7010609527555859275949),(144,1148554810351927471),(146,999919528296767674),(147,126940605530679197676290068),(148,2535581003015740517744036104159236),(154,623988883263449051136389431455),(159,1148554810351870127),(161,11275329595),(162,69827377897575),(163,116555816534097),(164,25502392405),(165,572011035054719035),(173,3800443657084633423922),(176,10805821596),(183,7047408407121392099422),(184,1044931882117308552),(185,102266259726501),(190,14131205879983705538667),(192,71032730672951778725888163),(196,15705006227),(197,11275640994),(198,11544076450),(199,11544101029),(201,1612350795918204963),(202,563012082741207099),(203,9445818464106941366448),(207,95668787273890),(208,8560108998253153108104),(209,67103500542409780936302778),(224,52178243255081260601996605983754985491),(228,9187478468235586347194),(230,8855491058173374906453),(231,8892393622247377756318),(234,17047175336),(236,9408974521053518610622),(238,1342132618984276011),(240,1148521271623344298),(241,27985068067),(242,1657386792661942317),(245,126941195826498353548836900),(247,71333560112249941819424930),(256,9298276034514424414254),(258,1342104578082299938),(259,1914091971288031279),(260,25502392365),(262,6369414459848786694579663816376346),(264,76776087659407487993176156),(267,16107577515),(268,1135039059707551847),(274,1144019320927740062),(275,1144046262788145319),(278,4868357711896920424841406992670814),(281,1369155862660497452),(286,131953275027628),(292,139104932995241),(300,25692219484141622464217094),(301,1144052859925069908),(302,1540282755446382614),(304,9335110958272690364570),(307,140200283398310),(315,13020651699),(317,99436436329816806195019802),(319,1139547611097424059),(323,71333670855770826777927844),(326,13577947684505434046512),(327,76473265971762562971811986),(328,1062978719441445059),(329,1080992565644206189),(332,71032583243129772234465454),(341,77078356169959120559628471),(342,1387155418434011165),(344,114859537981652103437107245),(345,8855491114249004826722),(350,15704973459),(351,9150562459341116579987),(355,16912982202),(356,136354006229205),(360,1135039063399309524),(374,131957099847791),(375,1121514519010992287),(378,486442641329258546),(380,5),(383,118209782284435),(388,1153060608667246779),(389,3652793136153727483908),(390,1153061707037761695),(391,1711496513744511068),(392,138551150026908),(404,1459212463790161989),(406,13691822274),(407,14228693186),(408,631425591033135778060691587231),(409,631425591033135778060893118623),(411,1720444883825385559),(412,6936818042713390014618),(414,4685936919366223913033),(418,1744480366323456663760408087150596),(419,631425591217675283540328702139),(421,13826056386),(422,14362927298),(423,14362984647),(424,1121518367436087494),(426,573051790662011647380727661012767226249220),(436,8781708649257691013290),(441,8191340770857976283292),(447,7343049350197241128486661276581930),(452,633898146676459639960375787690),(453,9445818463006825767088),(458,14094370921041806483550),(463,1148547112294113455),(465,13209017277497637453927),(466,1657386792527847503),(468,18179179394489268352492576154219406710006094664489132227608580),(470,38387564223372725196677199),(471,1661872247864344584),(472,1860056470931521615),(474,138553297895597),(475,589330491430671611160809824443),(487,1585318751585804361),(488,65289816606514419638411400),(491,102816619479190),(493,14027440332),(494,16107839694),(495,16107839692),(505,76473266012296609019945147),(508,7221379650771506302764221588439046),(513,1148557009375551710),(516,986399931912011934),(523,8707921669113622519971),(526,104466155495574),(541,9298239994716450775126),(564,1531273906789957709),(572,208915598581789),(580,138553297944788),(582,139654084813034),(595,1540287703517159503),(599,7010605019007691284634),(600,77078319217912082282799263),(608,139652943790294),(610,139652943757487),(613,1032560773895212364737009549316),(614,15495837041198489124944),(623,1139531116745236628),(624,195720317820963),(628,1896074272699867186),(633,209463542431803),(637,1657386792662171695),(642,9408830389920308936850),(644,16644907227),(645,39549320100205198233345256197312585897),(647,193520355377183),(651,500914421684320078174888386807470143619076),(655,571695480213794361871858718149395248889860),(659,25502392397),(678,104466155495590),(679,1657393389933281325),(682,1657454962584436816),(686,77380661222655998209228906),(688,139104396091548),(689,23891599365),(690,138554573168874),(691,69826370822170),(692,1720444883556876335),(693,33249260510085932840034377),(694,1135039063399309484),(697,9372081028507650130023),(702,579413369261873683508621492378),(718,1153058408704467130),(719,118210252169363),(721,5152358509531622854604928931143836),(722,9372026955617991974970),(726,8620222175534992613418860854509574),(728,1148531167227920542),(732,1148557009912471767),(733,631424382328749159258066165947),(734,1148557009375158447),(737,77078319276467124916936879),(738,39216992801527575382267219979256832170),(739,9445872508951737376987),(740,76171182126787508365484119),(741,5152356033651581217891864320573635),(743,235302065684530),(747,1153058409375523029),(751,71939757254720105903128732),(757,1148520721598980259),(761,103916332523676),(765,1860118599714201694),(768,107603548611685296631939090),(773,995400533492850834),(776,38387342839918694645800982),(789,14351864145614343290884),(790,3023205),(791,14499438098204019703812),(792,7047228253789777281062),(793,14647012050793696116740),(794,14794586003383372529668),(795,14794631044877875544068),(796,15089787958356128956422),(797,970579147049783329211019296774),(798,572015983461122086),(799,202866204311632),(800,3615976216347537866788),(801,3547457),(802,25703719004),(805,3252489),(806,14315015698961427202052),(807,14499483139698522718212),(808,14610163604140780027908),(809,14794640053176776130566),(810,14942204997467551956996),(811,233103042428978),(812,14351918195407746891782),(813,145655974592827369775372087065332959723524),(814,14610172612439680614406),(815,231453774987314),(816,3514711),(817,186925366026245),(820,23575750718060684598444038),(821,3186971),(822,3219739),(825,3514715),(826,193520355475487),(827,193520221216799),(828,113261375897672),(829,3186987),(830,3219755),(833,77077876482523720678924424),(835,3416373),(836,3449141),(837,3383611),(838,3416379),(840,3383643),(841,15533122372750059298914),(842,8634031051746929598548),(843,128655881027746),(844,3416411),(845,229254751731762),(849,855786745484386458),(850,1896069325300359218),(853,3449161),(854,3481929),(855,3514697),(856,8080606256072827879579),(857,3219787),(859,10441334570166161858626),(861,1067475172176011466),(862,195721459228708),(863,139650460352664),(866,3449173),(868,12986931216838931570757),(869,188572553150496),(871,9408974521053518610654),(873,986391685037899923),(874,34155954856781406699954249),(875,927843789497942074),(877,106663903510674),(878,67405768890801585246396594),(883,4612194984565217656905),(884,106663500775570),(886,1148557009912447198),(887,3615985224646304251954),(888,186923084324937),(890,1144053410285101115),(893,4169428082003351871561),(896,3416427),(898,3481963),(900,4685968444563615531067),(901,2515296122368746694291070814126084),(906,3481969),(907,71939757236704607144108230),(909,227055728476210),(911,1148554810351902895),(912,136352462291090),(913,1135013769598091388),(914,11946778787),(915,954869784503271508),(916,999917328602087582),(917,1400997),(920,14351958748145626693636),(924,9371999934022039871573),(925,881445952768732451262758518790),(926,1058466322244468931),(932,8670974137771413381323),(933,120960977215644),(934,76171182144862937689981130),(935,122060220752022),(936,8892393622247847714991),(937,1004406083547381919),(941,9372081028504965365906),(943,1153061708514549950),(945,208915598770235),(947,1612398075589779559),(949,9445881516150321012951),(951,188022595969094),(953,8634080632029593223327),(955,1486237360290619461),(956,76171182144862936817508547),(958,8043654203535315148893),(960,1540287703517159497),(962,23891632173),(964,3800452665383399792690),(965,1531274456948449348),(966,15235399879),(967,118761551593629),(968,9298140916629932441796),(969,563003835195998267),(970,1080993118420090992),(972,7748737179928536990979777603788882),(976,1004420374849577106),(978,15772180658),(980,14351972229807048187922),(982,1144046262788284630),(984,1144046262788284634),(986,131957099831405),(987,195720318378052),(989,9334908288042316177562),(995,1004404981955256466),(997,193141617416390632146481496068),(999,140204713124072),(1002,1058467972988494019),(1004,2292105426830165765949484571869188),(1006,1058450378654703779),(1008,12618144960200965808201),(1010,981897980142665818),(1011,30830486434547406045691932),(1013,267897727120140612170597113742653769388235147372969988),(1014,1860115303326801982),(1016,1153060609002922204),(1018,113261375971486),(1020,1139531116745236676),(1114,1139531116543770772),(1115,972895730301067417),(1116,1071986469458452675),(1117,3121509),(1118,117269973957713831009583108),(1119,14462598659850004201478),(1120,1582191371073917402547305542893572),(1121,25502392428),(1122,25502392433),(1123,1148538865957069002),(1124,1148547112361484495),(1125,139104127639708),(1126,34156213174254881469030473),(1127,990912328102273181),(1128,1541626551262151142884897198227460),(1130,495455339551440964),(1131,1062978719374139562),(1132,1612350796187099174),(1133,8781708649255677542556),(1134,71032767724088454567911571),(1135,1139541013624758459),(1136,139103053766828),(1138,128656686538949),(1140,3800452668132514504777),(1141,3481957),(1142,113262516822174),(1143,999920078253678739),(1144,66499000599488435621978266),(1145,8154316667325106069658),(1146,1148548761293119647),(1147,3481959),(1148,1148557009375576286),(1149,1148557009375445199),(1150,3984960641266122113097),(1151,927846539149631651),(1152,1153060607526346938),(1153,1630363545428901930),(1154,1148554810352320734),(1155,131404995747998),(1156,231454446248004),(1157,4685968447312663076937),(1158,1630365194897940522),(1159,1071985917487964323),(1160,2711877),(1161,1121518367436087446),(1162,4650225346454036132294450151205226163478855686),(1163,1144051210724909242),(1164,76170997623371307947630762),(1165,195720318345252),(1166,1603335349118509092),(1168,4685954936513512489010),(1169,3137879),(1170,139104932995304),(1171,210015244632155),(1172,13208364209366475857993),(1173,208915598630972),(1174,1148538315932745878),(1175,3383679),(1176,8892402629444485013660),(1177,3416405),(1178,1414199006430838810),(1179,187473981096004),(1181,3514709),(1182,1058467972921188506),(1183,210015244476475),(1184,33249260510082084213694514),(1185,140754200223957),(1186,136904768676053),(1187,3416445),(1188,1878060424416108612),(1190,1058466323385409690),(1191,208915598639163),(1192,186922815889413),(1193,4685981960860928294960),(1194,1135024762163880007),(1195,186923151433747),(1196,1603350194404778020),(1198,3416421),(1199,13577366650333239763017),(1200,3137889),(1201,4685968442364458041376),(1202,210015244443710),(1203,1148521271623344282),(1204,1612358493171146790),(1205,9408825884121323061434),(1206,196819494158374),(1207,196819964190790),(1208,1612358493171146822),(1209,4685981958111276711986),(1210,9445872506752915439803),(1211,1153061708514418895),(1212,11275214929),(1213,8080529691030267969683),(1214,1148548761762652315),(1215,13826056389),(1216,2892117),(1217,4169459615447818870857),(1219,1585329197550215200),(1220,1585317102452645968),(1221,208915598811195),(1223,8781708649257825427661),(1224,9482770506747238752425),(1225,209463542431794),(1226,824256599686406294),(1227,2941285),(1228,3383639),(1229,3449175),(1230,1724930340168548422),(1231,4685936913318104604734),(1233,1148554810352296158),(1234,8117535783462827909273),(1235,136904768675993),(1236,9372067505057135509588),(1238,13758865594),(1239,13355951675504417628234),(1240,9445872496305608679618),(1241,2031715),(1242,1153060609002741948),(1243,470968576149796767899684002923542193684484),(1244,139103053717676),(1245,210015244501023),(1246,51682885672989),(1247,4612172463818167459913),(1248,25502392412),(1249,1062978718233108643),(1250,208915598762076),(1251,12618036868861838114889),(1252,1585336893124976672),(1253,13134644792563941941321),(1254,4686036005154961473596),(1255,76472896937784852065042578),(1256,572013783364026447),(1257,107212853936277),(1258,9445872506752915431611),(1259,1720507011265716318),(1260,107603696185707707914534980),(1261,23019364444),(1262,1896107259256913990),(1264,208915598762044),(1265,195720251088973),(1266,56494056013015239330133498997078278148),(1268,208915598770261),(1270,563000535117422634),(1271,1603350193397932105),(1272,1612358492768493606),(1274,572019281995948105),(1275,1657386792527667248),(1276,1657386792662171721),(1278,409875400551432265),(1279,968378385771577491),(1280,1612358492768493638),(1281,999919528095088794),(1282,563012082405646409),(1283,1148557009375559900),(1284,1148557009375559868),(1285,111613517971638),(1286,4650170895791776491981330816805321859846594564),(1287,1917027),(1288,1531274456680013844),(1289,1144042955796766823),(1290,140754602934383),(1291,1076488965346123938),(1292,15704744083),(1293,1148554259388391598),(1294,15168135315),(1296,1153060607727730907),(1297,1531274456680013892),(1298,8228234263954539790498),(1299,12987016785233059700809),(1300,15705333907),(1301,172627486793754),(1302,1153061706769293471),(1303,128657827389637),(1304,3449191),(1305,9445881516151059210455),(1306,1585329197550370889),(1307,66196658585723574397943991),(1308,1603409575146987618),(1309,1720507013413199934),(1310,968391031162069145),(1311,1720444884228038750),(1312,4612194985665668808784),(1313,104465886945443),(1314,986405430275440794),(1315,972882533544042632),(1316,3121505),(1317,563001636642324512),(1318,77077839544019371282784442),(1319,210564866080828),(1321,1616854396015837264),(1322,3137905),(1323,4685981961960506974281),(1324,3121511),(1325,131957302050973),(1326,2892119),(1328,1414199006632304682),(1329,71335294326897291684176051),(1330,563010433741979690),(1331,8781713157805590405283),(1332,131957436268703),(1333,1711436585461702741),(1334,3514721),(1335,33249260510085932840009798),(1336,33249260510085932840009801),(1337,1612349146651091017),(1338,210015244632123),(1339,12101573075742046625860),(1340,71938096854073946102120617),(1341,572019282264440905),(1343,4685981961960171487302),(1344,1477242805889343558),(1345,71032767728592055201939643),(1346,124257096229015),(1347,140204713124056),(1348,117658147291287),(1349,188574767890526),(1350,3449189),(1351,1121517267924459668),(1352,15168135351),(1353,563012082002993225),(1354,855786745819873430),(1355,231460418977890),(1356,3121521),(1357,195720653889581),(1358,4612194985665668710460),(1359,563012082740985903),(1360,113261375897702),(1361,140754200436905),(1362,140204444623017),(1363,1531274456948449353),(1364,14093884491596361850967),(1365,1148548761762848943),(1366,196819964190758),(1367,981901272838471763),(1368,1531274456545771549),(1369,1148548761561784510),(1370,118761685827679),(1371,8191340774156578160792),(1372,1720444883825385566),(1373,1720444883825385563),(1374,210564866211900),(1375,208915598770267),(1376,855787295844130979),(1378,14228349077),(1379,1053958868621434964),(1380,100065961246871),(1381,13577884630811042218090),(1382,119860995530845),(1383,995365345026621499),(1384,140754602672223),(1385,9335110951675620638893),(1386,132507057873052),(1387,819742003801809045),(1388,1540282755446251587),(1390,186922681647133),(1391,138552223965340),(1392,138553297895613),(1394,1144042956669296749),(1395,210015244501051),(1396,1720477324451766366),(1397,1053962167961600093),(1398,16107954385),(1399,972895730032459922),(1400,71939757146614470708412578),(1402,172627285237786),(1403,1144034160576274525),(1404,1004422574141300882),(1405,128655075287149),(1406,279798931323641768027426439172),(1407,631416825582965713863374610582),(1408,136354072600669),(1409,113812272791734),(1410,139652608213087),(1411,119861129764959),(1412,227057674731579),(1413,1540282755714834454),(1414,981902380738797652),(1415,14362107990),(1416,1153060608599883932),(1417,14227890260),(1418,202317723713613),(1419,186922681647181),(1421,1630365194897940554),(1422,1663175),(1423,4685914397519326462002),(1424,228706942173243),(1426,131405465313438),(1428,23623090193),(1430,10805821589),(1431,140754200207513),(1432,208915598581819),(1433,15121510078609214046209153087049875460),(1435,124807321936022),(1436,9335133493865227976861),(1437,76472749431399451878441118),(1438,1544796800904036425),(1439,995415378645057725),(1440,4685981958111276793929),(1441,38365611197765780921311502653806152128594427559940),(1442,235851553144912),(1444,71335294317890093301997764),(1445,1657456611650535526),(1446,15121652085187000624538223610226065412),(1447,968378385771675801),(1448,1585318751988457545),(1449,193528073011292),(1450,999917878961954969),(1451,999917329071923353),(1452,15385584476995955048555),(1453,14647124667723489001476),(1454,140754200223897),(1455,140754200223912),(1457,12987588775371285954633),(1459,9445872493556225515707),(1460,1585314902892421152),(1461,14499559723433250127876),(1463,193520355418141),(1465,7708093142835769205412838427287602),(1469,118478235595455469220659206),(1471,1477227411921223688),(1472,1477290084553793604),(1475,1121518367435841689),(1477,1540282755445907475),(1478,140754603065439),(1480,136903762026582),(1481,136353737072735),(1482,1135020367473262716),(1483,136355146358895),(1484,196271215050812),(1486,136353267695774),(1488,9335110969269954240684),(1489,1080995317913600191),(1490,10403119253),(1492,120960977551519),(1493,990912328101986453),(1494,12765570287405265018909),(1495,15772041379),(1496,15772082339),(1497,208915598630971),(1498,15168102547),(1501,13691838661),(1503,196819494387719),(1504,231454110531634),(1505,9482765994899462119626),(1506,9187446923243293974664),(1507,855784546461016211),(1508,1540282755446382662),(1510,563001636575379515),(1511,4169428083102863499337),(1512,17047027771),(1513,13208364209366475874383),(1514,8191345281055881461912),(1515,1058450378587398298),(1516,1663173),(1518,15237506057474258165830),(1520,227056332455986),(1521,1603343596932210761),(1522,202317723713553),(1523,1715933587817988176),(1524,1153061708111470767),(1525,572019282264440900),(1526,1720503709039730782),(1527,15532653962653610991689),(1528,130304812990620),(1530,8670969634171584471212),(1531,1342130966160039973),(1532,85772108750997),(1533,12765570287955625025562),(1534,1004421478589440150),(1535,1720507014755377246),(1537,1153061708111732943),(1538,1544791303614152742),(1539,31133455808773400576704534),(1540,14966595740),(1542,120960977592474),(1543,76775645036644301244448850),(1544,1724175665335251888982071854546948),(1545,215426654481590576143302443012),(1546,8670825501388973662362),(1547,9482775010346799063275),(1548,8389484589),(1549,1711436583985127484),(1551,824256599619289238),(1552,1148548761762881719),(1553,1148550411768807614),(1555,1148547112294277310),(1556,927842139895029918),(1557,218256145440802),(1561,208915598770268),(1562,139652204838981),(1563,138551150084245),(1564,851282594758877330),(1565,1711504210325905500),(1566,131954080358574),(1567,1720444884026613847),(1568,15906414786),(1569,103914050592914),(1570,8117526766917656969362),(1571,13577312604388932247625),(1572,995399983804268701),(1573,855784546461147305),(1575,5192928272639405108857964843958418),(1576,12987079847172446527565),(1577,113261375897752),(1580,113261912899742),(1581,1153060609002799291),(1582,129207851352210),(1583,1121517267924459716),(1584,1153061708312797359),(1585,3137883),(1588,626468994619286449688080244892),(1589,9298158932676165722259),(1590,71032583247640520029561010),(1591,15906660549),(1592,75263712913305982071062686),(1593,572019282264367177),(1594,15235383493),(1595,195720318345284),(1596,1720503712999268446),(1597,4169459615997574684745),(1598,990912328102273171),(1599,113261375897751),(1600,102265051635863),(1601,1080966173539803194),(1602,581899224159214536245994938515),(1603,8191340768108593004690),(1606,1053963822665654466),(1607,4058770141606545268804),(1609,13208440772759500021833),(1610,572025878461775931),(1612,1153061708514123951),(1614,1004412131129745566),(1615,15533275520425351880754),(1616,38387453497865138430525490),(1617,4058770141606411051078),(1620,7342702750563246543845719276347490),(1621,1712331),(1622,8670965130571285889173),(1624,120960977461407),(1625,963877533245440151),(1627,71939794188730202729169068),(1628,71335294344902343740719266),(1630,4685981958111276548134),(1632,999919527357005975),(1634,136353871749271),(1635,9335124487216131555484),(1636,633902376736029476273035395222),(1637,1148554259388358830),(1638,4612167960218540089417),(1639,12684927138),(1640,968391031027605652),(1641,121510733455532),(1642,9335137999664885350570),(1644,1071985918628880557),(1646,1148557009375428795),(1647,208915598811227),(1648,1139532216055341243),(1649,1148557009375371451),(1650,25503178877),(1651,139101912670395),(1652,8670969634721742938284),(1654,77380661380285835404099735),(1656,72846488553457668425375913),(1657,8855482086162989105288),(1658,9408924976504311570578),(1659,12618536833298306154554),(1660,963883581633183830),(1661,9408920470160200417439),(1664,1144027566728003710),(1666,9445818463005819003055),(1667,1148518521434792089),(1668,855784546259771542),(1669,972894630654967954),(1670,1148531167764930743),(1671,1139540462862442682),(1672,1022438076189417667),(1673,106664910282911),(1676,1053955576194228371),(1677,1085498917607686295),(1678,1053963273782206618),(1679,1153060607727722709),(1681,255045269985485213823152980018),(1682,1004423127856865454),(1683,842270998262964375),(1684,72846562340430665466871964),(1686,8080516175283046555797),(1687,581898921927755123492052746396),(1688,1657456619972640893),(1689,9187478468785610612918),(1691,11946746019),(1692,139654890193136),(1696,15168135331),(1697,9372081028500267327591),(1698,131948912238663),(1700,1144046261109653599),(1701,117656267833439),(1703,1144052858179518559),(1704,1148531167496429731),(1711,7969948287086235893896),(1712,1414199006632304666),(1714,1144052856300830844),(1719,122060489138370),(1721,138554573144173),(1725,14094366414690983927902),(1726,233104854581307),(1729,122608030015637),(1732,9372081028507650130046),(1733,1144030866068275284),(1737,8707723493685574607012),(1738,131407344656581),(1741,1135035757481656431),(1742,968387732694122642),(1743,8191327264457945964706),(1750,11585672273255928922138),(1751,1080966173674037306),(1752,9187478466035421986971),(1753,563009331210444826),(1755,70730351792736861527957666),(1756,1616862092395864126),(1760,1053962722549948575),(1770,9408825884671951257790),(1771,9408897943914786971846),(1772,77380661281220939132428446),(1773,67405695090315592111341726),(1777,990912328102264981),(1778,8707921672961711890605),(1779,71032361864182091096711346),(1781,38387342839918694645801010),(1782,8781713157804113813660),(1786,1062978719843958959),(1787,106663500767381),(1788,1058470720022175893),(1790,12618536833292132057170),(1792,9408893440865653530778),(1793,139654621479007),(1798,106663500800151),(1799,14966907074),(1800,972895730368266390),(1802,927845989125308574),(1803,102263104798783),(1806,572025879535517755),(1812,8117553799512148492474),(1815,1139540462862295213),(1819,1135043461243240508),(1824,71938096822548198619160739)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2307234 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a44259878d0855 0x19262198b8701a6 0xfce14883f314c5 0xfcc46585ed119d) (w 0x94c57783f386ee 0x25341a5466f84a2 0x2bbc06681110856 0x19bc2e987a509da)) (q (w 0x147a34fc4330bb6 0x31ec2a4854b06aa 0x21a41aac32507aa 0x1f0445584db1a86) (w 0x22743c188b30fee 0xec13746c38d3e 0x23b413746f98072 0x35c16f894d0dff))) (q (q (w 0x13b437c859f0222 0x1c361258a910f4a 0x331c1ba82270361 0x16c2af8de50b46) (w 0x10c0d0872b031a 0x174c128866f0baa 0x175467941a18e1a 0xee577803b00ee)) (q (w 0x17c467385ef1691 0x12dc11281aa844f 0x237414e872b042e 0x25341ee82270da6) (w 0x1744386803b0222 0x10c19784ed09d6 0xee01381a109d6 0x17c4673837118f9)))) (q (q (q (w 0x8964ea83088343 0x1b0c40a803b8076 0xfcc13b4227804e 0x2372184c2250ba6) (w 0x6844a682a1190a 0x8942e88c5d0222 0x23fc60f43098612 0x2e1c0698b4f0966)) (q (w 0xc24416432f8496 0x2892113c027044e 0x10cc5c38b4f05ba 0xf7606989948613) (w 0xfce4f485fb0e59 0x17843128b5d004d 0x7fc16545a3844e 0x92c1f988168bf7))) (q (q (w 0x14e411485fb0536 0x124c692810903a2 0x14ec16887d508b6 0xb462f083770b96) (w 0x6c21f9ca1d0eb5 0x35041f945cb843a 0x178401385a305a2 0x2b8446e42d1844e)) (q (w 0x3121f9c0271a66 0x3405881d11a5a 0x10cc1f984b70846 0x1d6c088894d0bb6) (w 0x174427584ed0e1a 0x1784312802705a2 0x2c7422a4227844e 0x7ec0c742d1884e))))) (q (q (q (q (w 0x1a7c01d881e87e7 0xee013822704b6 0xc54113cac908b9 0x339a2d1c4270852) (w 0xa3e14785fd06de 0x312337cd7b1075 0xb74058829d0266 0x316088832f01ae)) (q (w 0x117411a82950a15 0x120447089cf0bda 0xc541a480d118fe 0x2bbc213842905a2) (w 0x146c565434984a2 0x1cfc3a187010e2a 0x229a285c2ed0cde 0x227c456886b011e))) (q (q (w 0x69c077469f941e 0x5843dd8235050e 0x120c470844f0186 0xa5411541a7851e) (w 0x116c0da81a9034a 0x1d2c1ad851d01de 0x17b42858acb0186 0x1c540d3853b14b6)) (q (w 0x19bc39f87430e02 0xd2424984b71a4a 0x283c2e9825115de 0x9c4d386490bb6) (w 0xbcc14d40c385da 0xd2c06885f100fe 0x69e213842905a2 0xa1e41e853d107d)))) (q (q (q (w 0x124c507835b0a16 0x20fc0478832851f 0x14ec56582959076 0x390414585fd0693) (w 0x4240b080ef0352 0x6a6507845b158a 0x17c42f68d930d45 0xa3c0d488e1089e)) (q (w 0x19bc00787430e2a 0x69c24984b3096e 0x1234277817502fe 0x5d62e8869f05da) (w 0x69e2fe839d19cd 0x113c2f881c30541 0xd240d341a991c2 0x19bc3a187150352))) (q (q (w 0x109c2498d2515da 0x5d418c8313062e 0x176c24680c30ba2 0x269c34f82ed0c92) (w 0x30e01d8a0f004e 0x5d650782951079 0x9c061832f1031 0x30c32488348187)) (q (w 0x36e450040c3804e 0xb3440781cd034f 0xcd418b8aef1486 0x6a61768a0f084e) (w 0x70e12582dd1895 0xa2e25984b71bb5 0x21ca0d4c1a90d3d 0x6a4438887b034e)))))) (q (q (q (q (q (w 0xc5c5778a43059a 0x70c1458427066a 0x9c54880c30076 0x6a628685dc834f) (w 0xa3e29d85ef1951 0x32320d3c1a70351 0x36c22e845700fa 0xa5621485a31592)) (q (w 0x28c440689711021 0xcd440b866f0e82 0x124c25b80db0856 0x9c06181a7052a) (w 0x12041ef40c38076 0x28820d3c455078a 0x33cc15085d508a2 0x339c03c819902fe))) (q (q (w 0x31fc0d3836b0632 0x10cc021842d01b2 0x5fe0e18a910496 0xc5c1eb819900f1) (w 0xf5a0d3c4250f1a 0x12cc25b84230fea 0x70c0d3817f052b 0x5d441a417f9522)) (q (w 0xd2634f887a834f 0x2072159ca0f0565 0x283c4078811011e 0x5fc40f82ed0566) (w 0x30c1a48433091a 0x69c01d80270312 0xbb40e640c38076 0x96c5078d890ae6)))) (q (q (q (w 0x115a01dc03b0186 0xa7a061c45d191a 0x1e3429c417f83ae 0x10ac1108229163a) (w 0x28da0e6c0d31a12 0x1cf42158de704ca 0x28c451c84ff066a 0x136c3018741151a)) (q (w 0x205c408880d0aee 0x124c14585dd039a 0x9c01d803f0966 0x8a41b48076839b) (w 0x93412782f10442 0x30a413782710ba2 0x12cc0e682658846 0x9c01d803f096e))) (q (q (w 0x203a0e6c03b03aa 0xbb41598811045a 0x34c116c0430692 0x28c427f83350856) (w 0xbb41598bff0e82 0xfc2498a0f0692 0xd2601d81cd004e 0x8b21b4c7f519e5)) (q (w 0xfc24983490866 0x7360e680270076 0x34c116c2ff1abd 0xec0e681d485ff) (w 0xd2626d8354839b 0x1d843cf87d3108e 0xd2441943558aee 0xd262bb879b0eba))))) (q (q (q (q (w 0xd221b5c01d09a9 0x2b9c3a1871517ca 0x20ec41f857706aa 0x7342498845106a) (w 0xd6201dc03b007e 0xf5419281e506d6 0x270442141cd962a 0xd264e0881483cb)) (q (w 0xc2612583dd0611 0xd564028ccd101d 0xc24403881508e2 0x9c01d870d0492) (w 0xa560e1829486d7 0x9c184836b1019 0x70c14a828a8613 0x23b40888d9c8517))) (q (q (w 0x9b40cc845d05be 0x92c1eb842d0e9e 0x9445d741998516 0x141c4d388008517) (w 0xa56184803b004e 0x892184cdb108b9 0x424694436b8c42 0x346c01c845d09d6)) (q (w 0xed458e80cd01a2 0x10cc69984270852 0x3342154423804e 0x1d4446b878d15de) (w 0x176c1e885b703a2 0x12dc219828b0bba 0x11419784230966 0xdac013828b052a)))) (q (q (q (w 0x237437443d18076 0x2a441458c6d15c2 0x108e013824b0f4a 0x92c62980c50dd1) (w 0xa2c21184b70966 0x2064013824b0f4a 0xa5401d83d106d6 0x2b140b080ee818b)) (q (w 0x2c74068845d0212 0x10cc02284270852 0x19ba077c295004e 0x11c407784930c8a) (w 0x314013832f105a 0x207c14a803b04fe 0xd5440640ef852a 0x9fc403881508e2))) (q (q (w 0x20bc07780c50076 0xce415040c5852a 0x9fe39c880681df 0x10cc17f4295902a) (w 0x9c022827f05ff 0x9ca13fc0c51aca 0xbc43fa8c7f0ba2 0x11340f8803d0a6e)) (q (w 0x155c3f885f711c2 0x9942ee432f8c42 0x99625b84b30a0e 0x20346c584710421) (w 0x3594013804505fe 0xec1978265018a 0x31401f84b70966 0x2d7435f4211804e))))))) (q (q (q (q (q (q (w 0xec01386210492 0x269c14a4265818a 0x844132827f0a0e 0x846062803b004e) (w 0x113401e8bd10dad 0x24943f8850711c2 0x12dc259803b0c42 0xf601380c5007e)) (q (w 0x251c4e08471100d 0x205c40a8ae90e7e 0x9fe28389a684cb 0xdea132c26503aa) (w 0x1584095845b1416 0xa562fc85f5135a 0xf414a89170b8d 0xec10882650c42))) (q (q (w 0x31401f84b30926 0x66c0d8403b804e 0xbc470a403d8472 0x34c37f8b4e818b) (w 0x21a426d8c7a8423 0xef418442659156 0xc341708ba3120e 0x186c37682250c2e)) (q (w 0x265c1d14295896a 0x8f40d981831236 0x14146cf83b50baa 0x36463f8d730566) (w 0x6643868a430386 0xa541708c6b0c2e 0x19240218c210ade 0x9c01d84b5007e)))) (q (q (q (w 0x4d603e81348333 0x12d46108b2504cd 0x7840da8a6485e3 0x115457088270572) (w 0x4d41788347077a 0x19242b78199102a 0xfc14a824b1842 0x4d6013803b096a)) (q (w 0x23d4172833314d1 0x99443c419980fa 0x28c43898acb16b2 0xc2419a84ff0dee) (w 0xacc6248491071a 0x35cc507856f0446 0x1ca4171839f1566 0xa540cc81351a66))) (q (q (w 0x9c01d84b5007e 0xd1c09a81a684cb 0x12d401f829504ca 0x1daa01fc0270076) (w 0xec25a803f0c3e 0x1f414c4027804e 0x2f5c03a403b80f6 0xfe01d810f18d6)) (q (w 0x4d642282191075 0x69e40681451021 0x9b210cc43b10fd 0x99612583d711da) (w 0xa6c0d681090621 0x1fc1118b250546 0x2af430341ad80f6 0xa66129897a852b))))) (q (q (q (q (w 0x1472159c4db126d 0x69c40a42f189c6 0x70c63f826485ff 0x232c0e585c484cb) (w 0x120467388e10906 0x1f420484548613 0x18942ec431180fe 0x71e0e382a0865f)) (q (w 0x115a199c05d15bd 0x156c299433995c2 0x15f415143478396 0xdae527860286ab) (w 0x1ec03a825306a9 0xf4626e89828747 0x115c19c83b502fd 0x43c17284bb00f6))) (q (q (w 0x1154096837282ff 0x18b42d4437388ba 0x207402888208813 0x20a46b98825104e) (w 0x109628685d88847 0x34c2214ce010821 0x270421dc7350e2a 0x2bc214845f102a)) (q (w 0x174c5da80ab8156 0x2be14c89011452 0x11f42fc80071889 0x205421d8762800f) (w 0x104214ccd731006 0x8a40d68c430056 0xa6436e829b043a 0x174462784230086)))) (q (q (q (w 0x1c2b28617096a 0x8a45928223015e 0x1c14c41ad80f6 0x6ac667829e8533) (w 0x1764015831b08a6 0xa6412880770aca 0x1c30b84b50846 0xd3c13880430ba6)) (q (w 0x2bc30b84b50f42 0x8a4592821d0446 0x1e59781ad00f6 0x240451480ab0ba5) (w 0x2cbc17382e30532 0xaa003c0070c2a 0x1a4c40640ab98de 0x141c40c40af8e66))) (q (q (w 0x48410d8197035b 0x1e003813f0b2e 0x241430a84bb05d5 0x117c057830e8243) (w 0x12ec30b8dc10346 0x1b4507882d18a6 0x2a8c00381210ade 0x2bc18685b0815f)) (q (w 0xba462940af800e 0x185c25d8c52827f 0x2be00380af027e 0x2ba09fca330bad) (w 0x314a057c13f165e 0x168430984bb165e 0x1672003c007015e 0x2002057c0070972)))))) (q (q (q (q (q (w 0x2bc170813f965e 0x1e00384b90c2e 0x2be5ec8c6f0a71 0x2bc20584350ffd) (w 0x86c1c4855b19a6 0x18544bb81210442 0x1572090c0070b1e 0x25dc2888121165e)) (q (w 0x48600389a30976 0x25dc090871f0b61 0x2a8c00389a30976 0x2f6405785348243) (w 0x65e25a81c8815f 0x16c20d1ca5d09a9 0x16642d8421b8972 0xe7c186821b0c26))) (q (q (w 0x65400c421b800e 0x4467c86d7001e 0x12ec5ca8aa1001a 0x2fa42ec802d0972) (w 0x86c4808197027e 0x20f2003c0070242 0x48641f829300a2 0x151c373845f1c51)) (q (w 0x48441984930e92 0x20ec41f8833106e 0x2ec207413f886a 0x71411a822a832f) (w 0x200409f8842838b 0x1c30f861b096a 0xda459285ca827f 0x117450c8c868437)))) (q (q (q (w 0xb410d8c27077a 0x9543d2421b8c32 0x177210ec015002e 0x4fc0168221886a) (w 0x48441b413f9002 0x61439841219066 0x15c454e422b8c9a 0x27dc2508128846b)) (q (w 0x1c445b484d509ae 0x16c2094c3d50dc2 0x48441d42558662 0xa4e03e83308243) (w 0x58409781310819 0x340088036825f 0x4c621a81a8806f 0xedc22e84eb0d61))) (q (q (w 0x6a625c859906ea 0xa4c09780df006e 0x10d4090839f0516 0x1c30f861b1002) (w 0x117c4e24037827e 0x486546895881bf 0x8d2097c5711079 0x20cc41e83d50572)) (q (w 0x8d66b9883f1076 0xe7c14581a918fd 0x186c30f8199046a 0xdc25a8913000e) (w 0x35cc2e44037827e 0x4fe30f889d110e 0x1c30d80371085 0x20944af8826806f))))) (q (q (q (q (w 0x1cd438a8829103a 0x1e8211acd731186 0x66c138826b049e 0x12e425d860f1c2a) (w 0x182c67d81128527 0x115422e847f1432 0x203a089c0070c3e 0x1cd43828811135e)) (q (w 0x44c1ad880d1186 0x187c11a82931ae6 0x44e00380370c36 0x62453480dd04d9) (w 0x44c61082e10496 0xdc30d82350526 0xc6a089c0070c3e 0x66c03b826b0ba2))) (q (q (w 0x11341a78e151486 0x62625c84bb0c1e 0x1cc441895f10b9 0x15bc0c88acb1696) (w 0x6240168c2104ce 0x1ccc39a8a310e2a 0x103c22f80bb1866 0x1774286802b0816)) (q (w 0x35cc2b28113086a 0x1c30f80370c36 0xa2c613825480e7 0x334a089c2e1073e) (w 0x3854714819b038a 0x12ec307860d0e92 0x1774286802d0972 0xdc089861f086a)))) (q (q (q (w 0xb20c4c0070c36 0xda20cdc50d0526 0x1d20e2c2e905ce 0x71410d8d13178e) (w 0xf7c697834d1bae 0x1a0c55b805f00b6 0x44c0c4819b0086 0xdc003861f0c36)) (q (w 0x35bc20287d4838b 0x66c2ee81c50437 0xdc30d81130312 0x31fa0e2c0070c3e) (w 0x330406a852b1556 0x1b6c1278bb5183e 0xf7c697834d1bae 0x71455b805f00b6))) (q (q (w 0x66c2ee8bb10436 0x186c03981130312 0x86e003861f006e 0x208420f833f1039) (w 0x178c399899b104a 0x117c66981ef0a76 0x9ac06380a70822 0x1cf436d824f183e)) (q (w 0x307a0c5c2c70316 0x116c36d8a89049e 0x62c5ec84050ef2 0x183c3068293069e) (w 0x177410d84930972 0x186c089861f0336 0x62401b8bb1000e 0x186c09f807380e6)))))))) (q (q (q (q (q (q (q (w 0xa4c0e24113800e 0x44c01b8189105a 0x1e03980070c36 0x9ca039c24b0db9) (w 0xc5c6ea41139512 0xdc0e482e11522 0x1c25a8351085e 0xde4bc85a8800f)) (q (w 0xdec061805d1901 0x1504457413f9982 0xf6c2e041899146 0x66e15f840a8317) (w 0x22920e2c61d00d9 0xda0e4c8ab1636 0x14444d40378e2a 0x219c44288a31152))) (q (q (w 0x17e210dcd7303df 0x14f40f7423596ce 0x12d40f7c8a31152 0x1f1a149c00704ab) (w 0xa6650c8c391672 0x17d42fc8a5b17e1 0xafe1738d08853f 0x8ec0d981fd0b81)) (q (w 0x271c609850283fb 0x2a344cd8a310d7a 0x230c71b8733063e 0x22bc3de877f0572) (w 0x62419f88a309c6 0x80c10042c79136 0x12d42498007173a 0xa4c0e284bb0972)))) (q (q (q (w 0xa4e0ae87d88403 0x18620c5c2370315 0x2cea11bc59705c6 0x29cc431430d97b2) (w 0x43c2d8430f9102 0x308435185970b2a 0x10c4113431f8496 0x241c6ec83bd085a)) (q (w 0x66430b82e11746 0x66600386290d9e 0x22d2113c2e1063d 0x115c6108d95174a) (w 0x53c186847d08aa 0xb4421684311592 0x115c22a8b1d03de 0x1c23e8d1f0c3a))) (q (q (w 0x308442041ef8402 0x43c11b8b9d0b2a 0x7bc10d820108ae 0x89c4204237800e) (w 0x80411b822799a6 0x86e00381ef0436 0x2dec45f83c9099d 0x19dc0dd81bd0c5e)) (q (w 0x1a2c53689351b5a 0x1cb439b83eb07da 0x1ef43bf8c3b010a 0x215412082a90fe6) (w 0x193c5bd82c6846f 0x6246d98c19059e 0x228c3f987bd0efe 0x8dc23a8477115e))))) (q (q (q (q (w 0x219c100845701e2 0x2214451889b09c6 0x86c42a81ef115e 0x160c4604237800e) (w 0x1af453981850b0a 0x2a345188a6d0cee 0x1ccc39b83eb07da 0x8dc22f8c3b010a)) (q (w 0x1fcc3de877f0482 0x22bc44d84e310ce 0x21540f788851146 0x308210dc0070436) (w 0x10c42168ac919ea 0x23bc1688b1d021e 0x664113845508ae 0x86c00381ef0402))) (q (q (w 0x66416481248333 0x49610d80070402 0x225a0ccca6912f9 0x232c6f641ef861e) (w 0xdc405d80bf00ee 0x1fe439e8de30872 0x19a2100c47d116a 0x15e426a83ed027a)) (q (w 0x2f7437289c7083e 0xcfc35386ad1332 0x2fa4420421b87aa 0xd4c18e82010c52) (w 0x166c19f83d50436 0x22144548203073e 0x1fcc4338a1b1136 0xd3c24981250f7a)))) (q (q (q (w 0x80600384b50972 0x73c03b819b0821 0x14d40f685c08337 0x11ec2268ad507b6) (w 0x8aa0e7c47f19a6 0x46447584f7030e 0x7b629d8ad51afa 0x7b46be88eb13dd)) (q (w 0x136c377819b0a76 0x1fcc3de877f0e7a 0x9044338885067e 0x35f44758c768337) (w 0xe4467841ed8a76 0x7b4148832d1056 0xc7442a889b0006 0x226c42a834f0336))) (q (q (w 0x73c25a84bb0926 0x286c2dd81c5115e 0x12e4100858f0006 0x35ba001c007024a) (w 0x1b3c23e8b3b0faa 0x11f42af8e2e8337 0xd341ef8dd6838b 0x23241ba837308f6)) (q (w 0x212a0e7c003024a 0x53c49641ed94e6 0x8063ea84570696 0x16641ba890f0351) (w 0x89e2b786ce8353 0x2563ea8d6f0129 0xdc40818ad50219 0x4363ea845508ae)))))) (q (q (q (q (q (w 0x2e720f6c1ed108d 0x6a40e2822b8962 0x4940038bf5073e 0x166c0cd41a98006) (w 0x6a40018125173a 0x151c6d9419b800e 0x2acc45780f1059a 0xdd40e7847d08ba)) (q (w 0x4940cd88c90b32 0x22a40d488550006 0x25f422b419b800e 0xa9407341c58006) (w 0x22d42fe83530166 0x1bf445786870d5e 0x233453985470dee 0x9040e2856f0a4a))) (q (q (w 0x8046b78885067e 0xc09287d508aa 0x22a41ea81a910aa 0x136c0cd807d10ce) (w 0x2902059c0071136 0x11f44578547044e 0xf5400180b308be 0x2ce00388671152)) (q (w 0x49400181a90129 0x39e0c58b9c812b 0x6d461382cd13d9 0x2b5407383750a6a) (w 0x117c23f8cd308f6 0x6a442a802d012a 0x2cc20188af0b1e 0x25600381250006)))) (q (q (q (w 0xf6c2e0823b1055 0x11fc669847b15aa 0xb404a807d021a 0xc059858f0352) (w 0x133a001c007024a 0x1dda003c3850702 0x24443bb4095874e 0xb8c08f40b38652)) (q (w 0xee418a80c281cf 0x22ac4d7889c821b 0xdd4643411f914a 0x29644b6412580fa) (w 0x66e4b7889c8317 0x151c26d806f0bc5 0x8e453c406f9136 0x67412682728353))) (q (q (w 0x2aac420419d85ce 0x73e0eb81e0838b 0x1eda086c10d08b9 0x21d204ac521012a) (w 0x6fc04a4201828e 0x13432a86b90d02 0x18043c289e30002 0x1fcc3bf895d0e02)) (q (w 0x22a429e889b0ae2 0x64454a8840812b 0x1bdc12e88d9018e 0xa4c26a42278d9a) (w 0x8de1ea833b13ee 0x95411cc003004d 0x9542de85c284ab 0x9c25a80030102))))) (q (q (q (q (w 0x251c11342558006 0x21dc44288a914d6 0x202148c8a3115e 0x9541cf84b50006) (w 0xa4e018866884ab 0xc01382551435 0xb1e001887684ab 0x23e2164c4dd0ddd)) (q (w 0x2b7404a42d18b2e 0xf8453782271266 0x138c454857104ea 0x24ec38340959136) (w 0x8c43ec83a915ba 0x1c4458a85a90b56 0x128424e88bf0996 0x9d41f0853d012a))) (q (q (w 0x15c43f987bd0efe 0x228c04ac89b1152 0x80c21e839f05c6 0x10540018081058e) (w 0x26ba113c25505a2 0x18e438286b90eee 0x14fc24e84a10e6a 0x22a4148807114d6)) (q (w 0x21dc3f987bd082a 0x712038c8af1146 0xe7c17180710b2e 0x1054113889b0102) (w 0x80c12a8003087a 0x4fc0ce807680e3 0xaa45b9413f80fe 0x92c6628272838b)))) (q (q (q (w 0xb8c30c8b251082 0x1c4442807b00fe 0x3314496422784aa 0x321c09f83150523) (w 0xb9c2cd8b2513fe 0x1ec03f88411556 0x89c12a8071110a 0x219a038c003004e)) (q (w 0x89e43b813f864a 0x2f22163c01d06b1 0x1682168c343093a 0x3084170830d8016) (w 0x23640c88266861f 0x8bc2d587131462 0x228c44280950a7a 0x10f445482e11136))) (q (q (w 0x3084155856f10ee 0xc420808104aa 0x43c172829c812b 0x1be2117c10f0672) (w 0xaae1748d0d001a 0x18a42ca822f1739 0x3084170824b0c2e 0x95400180811082)) (q (w 0xc2204ac09500e2 0x1d447781a111ba 0x6860878bd7044a 0x2e842f681cb0a69) (w 0x16643098375118e 0x309c01f85b0844b 0x13ac4c7422f85c2 0xec17281a08613))))))) (q (q (q (q (q (q (w 0x1c820d0c225173a 0x42408880610612 0x243c463845d076a 0x684115859906ea) (w 0x25403882550006 0x186460b8616812b 0xc04a8080844b 0x5fc00b80c28103)) (q (w 0x4344964095821e 0x2f0a0bfc15502a2 0xa9c141422b8a4a 0xaf615e8c868507) (w 0xc265268b031565 0xaf218ac5950c51 0x43c06142bd8772 0xc04a8b9c863f))) (q (q (w 0xa4204ac07104aa 0x30840d0830f0782 0x68411780948343 0x95403888410102) (w 0x308430b81a1062a 0x1c412a884105c2 0xc3455940958102 0x1c412a8b9d02fe)) (q (w 0x1f415e417f8102 0x5fc18482910612 0x5fe04a808104aa 0x6d411f868d0505) (w 0x14dc2e986a901e2 0x2c743c68a8108ba 0x100c454885510ce 0x24b419a800310ee)))) (q (q (q (w 0x2acc30b822b01b2 0x9545ce884105d2 0x5fc04a808100e2 0x6d413d8a808343) (w 0x14d4153824110ce 0x25ac07885ed066a 0x300c4a688c9059a 0x684613859906ea)) (q (w 0x9540bf84031152 0x215400188770102 0x3334433417f812a 0x5fc43b88af08e2) (w 0x686451889b0006 0x1b3c2b7806f1151 0x5fc457847104aa 0x163c19a800310ee))) (q (q (w 0x2040d082e91566 0x1be4208071173a 0xed424886bb196d 0x25344648125020e) (w 0xc613859906ea 0x24b40aa82248007 0x2540018b9d00de 0x9540bf81a100e2)) (q (w 0x185a001c2390102 0x166c555406f85c2 0x11f424c884c80e3 0xd6400e84d68103) (w 0x1b1c49986ad0dc2 0x2561f18894803b 0x41e4448b050da9 0x224a092c2191111))))) (q (q (q (q (w 0x21f20bfcacd08c2 0xff20d0c3e307c2 0x122a0bfc1a102fe 0xc26442198736) (w 0x8ae0ab82258986 0x125444c88e910c9 0x183c57f422f88c2 0x224c23088788473)) (q (w 0x11844f24255959a 0x24742a48895030a 0x136c63b8a9b004e 0x2a343fd87c50f0e) (w 0x22b444f887b0d8a 0x924459427b986a 0x2252141c3fb08e2 0xa0c43d83e3004e))) (q (q (w 0x21ec362827b105e 0x152445e427b986a 0x9ee13d88b08507 0x10aa0cbc435032d) (w 0x29c00a89131c1e 0x175a053c40f1a16 0xcb2148c5070c42 0x36c2068015090a)) (q (w 0x25fc1a840db95ae 0x36c15ec07d02ae 0x2ff448940db885e 0x11f45d54309885e) (w 0x2a140d5430d89be 0x31d411e8017031a 0x30402e805b065a 0x203a0c6c0d70086)))) (q (q (q (w 0x1b8a0d5c81117d6 0x229c51a853d1212 0x6ac456886b113e 0x12142f6832d1172) (w 0x1fc0c6840d08be 0xa4424987b1098e 0x36418e89430c36 0x2f64186830901b6)) (q (w 0x30454740d9885e 0xd445dd805d090a 0xc2406d80d701b2 0x2bba02ec42f014e) (w 0x20206cc21d1386 0x20ea040c60314ea 0x2043a08a3109fe 0x211406c82ed141e))) (q (q (w 0x10bc58e83350c36 0x17c5dd8c5f0bda 0x36e12881c68103 0xf544a982fd12c5) (w 0x20e441982870932 0x16a20c6c83f107a 0x218444b83d50a7a 0x28c438a84ff1132)) (q (w 0x18120d5c7410e86 0x283c17681ab031a 0x379418b8aee831b 0x14f452941ab9386) (w 0x229c1ea8a1309fe 0x634456886b113e 0x17b404081ab141e 0x65c62f87f908be)))))) (q (q (q (q (q (w 0x10bc19a8b1d1776 0x317a040c05f0c36 0x13fc18e86c908be 0x2a345188a6d0f6e) (w 0x14f42d487130e32 0x136c1ea88a71426 0xeec13080d8831b 0x16c4658af9098e)) (q (w 0x36401587f881b3 0x227a06cc05b1196 0x636456886b031a 0x20fc0d5c28713f1) (w 0x19bc3a187151066 0x124c06c818d05da 0x10ac21380cd01a2 0x20630d842f0102))) (q (q (w 0x19bc2498b8106a1 0x1c4c38786ab125e 0xbb441981ab07aa 0xa2c68740cd907e) (w 0x14f42048c7681b3 0x227c45383d51426 0x36406688ad10d6 0x1841cc832b15de)) (q (w 0x2a3c18e80bf0176 0x10bc04089b918be 0x69413840818c36 0x30242638bc505de) (w 0xc241df878f0ff2 0x2040698b57147a 0x186c148842f00ba 0x10bc2ee805d9286)))) (q (q (q (w 0x33624c88388103 0x3663518c370539 0x2aba0c6c2a90bd1 0xc9443441a58342) (w 0x224c2a0888c8357 0x87657288b2838f 0x21b2130cafb1085 0x21f20d0c1a50342)) (q (w 0x22ca0d2c88708ca 0xbdc303428795ee 0x126444942918bce 0x126464a42f79166) (w 0xc3602d848e85fb 0x249a187c3970819 0xc5641d88450aee 0x20e2198cb450e89))) (q (q (w 0x127c24a88450006 0x1f8c00187fa8673 0xd842c1851a86d3 0xdee48a860286e7) (w 0x224a10cca5b0431 0x22ca1c0c1ab0f16 0x17721c2c87b08e2 0x3121c4c5db1322)) (q (w 0x3c00686f90496 0x125447440c58022 0x1c9c67c839f88c2 0x2a845978b5d0cf2) (w 0x314001861f0fca 0x314c008800f001a 0x4457740c598b2 0x314a1d4c00d001e))))) (q (q (q (q (w 0x721d4c3a90866 0x15bc2aa43b78a92 0x1c8c30d86ed0bea 0x1b8c267845f0efa) (w 0x1e04368899b0e2a 0x33e400187e5092a 0x2a841ea83a9044a 0x3400880c50032)) (q (w 0x27d468043b9801e 0x31400c8aa10772 0x33e4007800d0022 0x2a2a006c6790752) (w 0x29ba007c0290952 0x345ce40118926 0x31646585fc8033 0x2a9a0fcc1f90479))) (q (q (w 0xee651a83a99302 0x27f21e0ca3f10fd 0x14f402843db87aa 0x100e192880487d7) (w 0x21d21ccc3990815 0xba400c44098d2a 0xf542328a408847 0x180c10a8606884f)) (q (w 0x10ae5e087408853 0x10ee254899d0035 0xa600d89230051 0x224a227ccb70c31) (w 0x40c22d44518952 0x1e403b80188207 0xfa421d407580ea 0x1e6230883880ef)))) (q (q (q (w 0x205c405800f1011 0x22c470e88548877 0x5fc6fe4453915e 0x5fe4cd86c50342) (w 0x122e0a28d4512d9 0x12463ea88ef00e9 0x9a05ec0bd00e9 0x2d74405447f88fe)) (q (w 0x9c24c8b05093b 0x12c45ae88168963 0x5d2258c027160a 0xb9400c88fb0b32) (w 0x184c03786170452 0x124c01384890962 0x21b45ae880682eb 0x9c0ba886f092a))) (q (q (w 0x2b1c31f85a882eb 0x117c20488750402 0x2a42114c87102ea 0x12c62cf807509d6) (w 0x181c43d44b59486 0x21b425a82cd05c2 0x1b7c4cd892f0f02 0x9c43784cf0dc6)) (q (w 0x289c52e89c6896b 0x216c437886d0342 0x8a425a88348973 0x80442d845f10e2) (w 0x12fc00c422982ea 0x257449983f8896b 0x202c1dc880487f3 0x28d444144bb9022))))))))) (q (q (q (q (q (q (q (q (w 0x23a443e83a90987 0x266433480088997 0x7ac37585ab041e 0x1c4c54d854b056a) (w 0x324330800883d7 0x193c3f586670dfa 0x2a6c54681ea841f 0xfec1908259041e)) (q (w 0xf4c3ec84db12ae 0x7ae4c483cd0cee 0x15ec2b482e10519 0x2a6c0638afd04da) (w 0x266447587150012 0x7ac36086c7125e 0x26241e983cd0fb2 0x7ae4de824b0cee))) (q (q (w 0xdec13682e110d5 0xfec0048321018e 0x1b144cd892f1422 0x7ac37186e10dbe) (w 0x217c419885d0496 0x1f5c3d1876510ca 0x8a40ba845f0996 0x21820f5c0270342)) (q (w 0x222c44c887f07b6 0x7ae114802703d6 0x8a40ba845f0975 0x92401381eb16ba) (w 0x1ada0bac0270912 0x19dc26780fb0742 0x2b645fd844518a2 0x1a645368a2312ae)))) (q (q (q (w 0x1cfc3a286c51336 0xc540f5c9bd0e82 0x20fc41c8837108a 0x2c14310845f04ea) (w 0x12240ba861b0342 0x21c2107c835004e 0x1e62114c8750972 0x289c0f586e10d32)) (q (w 0x222c43f8861113e 0x30fa124cb0504ea 0x21ac0f582598aee 0x1b5442f41eb8daa) (w 0x25841e041eb83d6 0x7ac444885d0986 0x7ae58282750492 0x1884447822f1105))) (q (q (w 0x7ac013848902ea 0x117c107824b0452 0x186c58285f10c42 0x9c0d0848902ea) (w 0xf5c0b7826c83d7 0x1b544358611018e 0x2584554416f8496 0x218444f8a27041f)) (q (w 0x130a0b7c16f1116 0x21745ff824992c2 0xa362888b051112 0x226419b89230fc1) (w 0x5bc44788ad10ca 0x117c1148b05051a 0x5d430d8b050c42 0x5be0f580270912))))) (q (q (q (q (w 0xa8414d815105e5 0x20cc1078a348453 0x20fc41c8837108a 0x926124885c841f) (w 0x2c14310845f041d 0x9c24481750c36 0x145a0b7c1eb02de 0x57c3a18715162a)) (q (w 0xcf44b1860302ba 0x80443884db0aee 0x21d443d849910b6 0x1e9c3ed876910de) (w 0x5d430d862108be 0xd120f5c0270912 0x197c1d38307048a 0x218426d897103c6))) (q (q (w 0x28c451a87a30eca 0x11143a28a6d0e82 0x8061f1873f0d32 0x804107caa710c9) (w 0x2182100c7410d8a 0x12c2146c8990772 0x2ffc4eb82cd072a 0x80620a82010c0e)) (q (w 0x279448e816512d1 0x2a3436282b59462 0x31ec266854b0a92 0x15dc1ea832509b6) (w 0x1ebc447885f1116 0x80610087710fc6 0x21ac13d86e31469 0x8060138201115a)))) (q (q (q (w 0x190447e8187076d 0x2a9c1ea82f389b6 0x227c61a83e3062b 0xcf644a88ad10d6) (w 0x147c00e8a8d0569 0x136c63d854b0a92 0x222c2bb83d5064a 0x1f8c3d7888f10be)) (q (w 0x80419e84990ee2 0x5d430d862108be 0x7ac0b780270912 0x5d624c880a82df) (w 0x2194434814510c1 0xad636286f083d7 0x2d043608b0910a5 0x26dc102433d954e))) (q (q (w 0xd9c29e8953121a 0xe9c319867f0d6a 0x2fec2228be50146 0x1d0c34c87010e2a) (w 0x2efc301816b0e7e 0x25a42bb89710cbe 0xc9c0118a3107c6 0x1e021a2c4db0642)) (q (w 0x2c1422f837b967a 0x22243fc840b112a 0x28e43b788948743 0x1aa4353895d1332) (w 0x136c19f831d06a6 0x10d42ee83a1113e 0x21ac44f88ad07aa 0x118444a43539112)))))) (q (q (q (q (q (w 0x21ec01381070743 0x22b4435889f06a6 0x18842428c5a820f 0xb7460a435399ce) (w 0x9ee13d886a876f 0xee62bc8bd30b51 0xf062c885930031 0xa1c55f8a49144d)) (q (w 0x8921e9c8b3112a 0x2cfc2fb44898786 0x318c22344b18bea 0x2fa451680188973) (w 0xcc457344bb9806 0x100e20188068663 0x21ea261c541104d 0x35401c4095812a))) (q (q (w 0x8942cb89048073 0x56430940d58032 0x2c403a44cb8c2a 0x207464988208163) (w 0x90440d44cd904e 0x18841a989b48a0b 0x1884036802686a7 0x6b60d6892480db)) (q (w 0x207441089c71049 0x22241f488948a17 0x14961f488228a43 0x208229cc6210bb5) (w 0x1b449285070a4a 0x149421785388a4b 0x201c1f1880a8a4b 0x208c1f1881e8a73)))) (q (q (q (w 0x157624c886e8aab 0x249428385250aa9 0x14143c4452580da 0x208425488250a0b) (w 0x155649285250a0e 0xfec36089990a15 0x316c582845f064a 0x1b428386210aaa)) (q (w 0x208c41789250a4a 0x2d7c03689250a0e 0x142e49285070c42 0x24bc4cc893f19ed) (w 0xfd42308aa70d82 0x15a6283881c8aab 0x2492285c9250a16 0x55c67645698ad2))) (q (q (w 0x1bc12582e104da 0xaaa2bec1ad0ae7 0x8fc61188fb1aa2 0xaae2b589410926) (w 0x15bc30984930a09 0xaae64c88250556 0x163c298838d0961 0x136450787f10aae)) (q (w 0x2082036c06d0c42 0x26b425842ab8556 0x1b415544b18bee 0x24942838621035a) (w 0x142c2dc83f50a4a 0x142c310857d0ad2 0xaae1a9881e80db 0xd4e19f8c05138d))))) (q (q (q (q (w 0x163c0058a0f0021 0xcfc26582e90ade 0xba612085ce8023 0x271c282c66109b6) (w 0x4406a88fb0926 0x208431081ad0dea 0x249428385250ad2 0x206c4928507104a)) (q (w 0x141c15589250a0e 0x207a008c06d124a 0x1b449285071286 0x196a008c6210022) (w 0xe8443d406d86c2 0x16642cd8018835b 0xd2639983488557 0xa7a1d0c40307f5))) (q (q (w 0xbfc40b42198432 0xb0c056811485ff 0x332411181e10546 0x18541e18a690b42) (w 0x2b612582e100de 0x13142648cb106a9 0x44412988ef181a 0x2f645ea42238006)) (q (w 0x227a129c49308aa 0xfd44d4886b07d6 0x20408343eb8006 0x34745d2882f0022) (w 0xc1f5840b09be 0x124c5f543eb88fa 0x100e18e8bd908aa 0x13161f5847d0816)))) (q (q (q (w 0xfae1f5847d0805 0x3060608c431671 0x30423e80130445 0x10bc21a83eb116a) (w 0x88e23e8011098a 0x1d045188a7310c9 0x35245ff889905da 0x4400188ad1106)) (q (w 0x20441443eb8446 0x88e111801107d6 0x220444b89f510c5 0xc45380111142) (w 0x20441343eb8446 0x1152111c22307d6 0x445ec8ba90532 0xa66111847d1a3a))) (q (q (w 0x26b41f5cc0d1a31 0x11f46f18ba50182 0x10d411188b50022 0x302201c2990ff2) (w 0x10d40088ba507d6 0x100c2fe838f0ff2 0x88c14c88b51bc6 0x14444f40c188fa)) (q (w 0x304013405190d6 0x88e63988828183 0x220214cc3d50661 0x20da111c85d0446) (w 0x874461438f92ca 0xce619c883687d7 0xe22201cb9909f9 0xcd41a844c5885e))))))) (q (q (q (q (q (q (w 0xf5405944c98926 0x1c4c059c11f0b52 0x235437b8a310e02 0xeb41a8833512e2) (w 0x22941fa843d0926 0x227400188b31b36 0x2ca08fc0c11156 0x28c438087150772)) (q (w 0x2fac3a0873f0e86 0x22746cd88a517da 0x47c6a740b39156 0x22cc1fa843d0166) (w 0x22b2059c0c10006 0x2ca028c8a700a2 0x2ce0608d73141e 0x47e0608003065d))) (q (q (w 0x7ac4858a571131 0x35cc507805105da 0x2ae42648a0080a3 0x7ac56589f91132) (w 0x21aa0f5cd7305da 0x229c456889f188e 0x28c438a892f03d6 0x178c39987350e5a)) (q (w 0x1440928c5f08be 0xc0608d730166 0x3042b2811f0056 0x242c4404051804e) (w 0x203a059c89710c6 0x141c01385810442 0xfc45d6411f80a2 0x18ac02682050936)))) (q (q (q (w 0x1a74350867b0cb2 0x1ccc362820e809b 0x2fc06241eb9382 0x10d4060847d09be) (w 0x291c05f8160840b 0x58613680ed01d6 0x13262fc84871621 0xb0446f89b90be9)) (q (w 0x1140b044fd8992 0x223a0b0c0d30496 0xc14468450b805a 0x149622384450236) (w 0x15960018465111d 0x2f643bc8c410a61 0x108402a848a8ad3 0x1d0411f899b1462))) (q (q (w 0xfa426d801b163e 0x117c714888e80ab 0x214c1698c9500aa 0x1564328899067e) (w 0x1e5463a80bb061d 0x124c254850a861f 0x34c184405580aa 0xc3c54880548843)) (q (w 0x22ac5ec84211106 0x15621a85dd115a 0x1546b982ed191d 0xc744328899115a) (w 0x1e0202ac4211106 0x1594447830f93b6 0x226445580550006 0x156210888310ca))))) (q (q (q (q (w 0xb340c8854d10a5 0xfa44cf83530296 0x17bc015414b9132 0x22b40a5888f040a) (w 0x15426d861b1a92 0x177459788651132 0xae2108883086a 0x223c4558565061d)) (q (w 0x219444c80030c36 0x2a444294055965e 0x267c60782d30f2a 0x35243fc888f07d2) (w 0x226420a88650c4a 0x65c21a8b2f115a 0x11202ac0550056 0x30243128bc500ba))) (q (q (w 0x1e3c5978b550bba 0xac21a80551106 0x30240228bc480bb 0xefc1a5805d0472) (w 0x34c5aa88b70f1e 0x2cbc21a80551106 0xc447402b8056 0xfa4215801a80ab)) (q (w 0xae015883e8037 0x17606980450459 0x21d4455846b03d5 0x2a1c0158027111e) (w 0xcf410088828297 0x22b42308499045e 0x21d443288990296 0x52e0158027111e)))) (q (q (q (w 0x52c219839f1105 0xac43a8027111e 0x307a015c89910ca 0x52e2e8826f02f6) (w 0x105424a80551a91 0x20140ba8b6280ab 0x65e015881082eb 0x7ae3018ae71b5d)) (q (w 0x221a0bac175102d 0x1c2100c893092a 0x1c603f807b044a 0x19d2116ca5513f1) (w 0x4c06e422f88c2 0x4e009811481bb 0x1d200ac0150229 0x2a403a4115849e))) (q (q (w 0x44608880748153 0x1d205dc0bb00e9 0x42c03a40d781ae 0x40608080748217) (w 0x45203ac10500e9 0x92c1db4105849a 0x42e08583a2822b 0xdca127c24d07b9)) (q (w 0x144284430f89c6 0x23e26e808e867b 0x379a0ccc1530331 0x136c1dc4373820a) (w 0x2b600180ac873f 0x1492083c011020d 0x2efc3f543a3803e 0xee61ea88aa876f)))))) (q (q (q (q (q (w 0x18521eec4db06a5 0x281443844218c36 0x2c2215c861113a 0x27da080c0390202) (w 0x152c11889490e22 0x12fc108448b864a 0x113c41885d1097a 0x17c1cd838d0a62)) (q (w 0x2e4462f878f091e 0x15bc428884b1006 0x21344fc895f0f02 0x211c4e5884910ae) (w 0x1cd438a899b0b4a 0x1ccc5468c77063a 0x215c6418853118a 0x12640f54211909e))) (q (q (w 0x1fe45ec8e28889f 0xe24254c43508fa 0x12fe0018027086a 0x21220f6c1ed109d) (w 0x7b40408847056a 0x1d0451888530aee 0x12fc4268011089e 0x8420f6c84f10b2)) (q (w 0xf6c4244211897e 0x2d7459788471096 0x214c10881ed0c36 0x211a0f6c4bf109a) (w 0x216424c827f0aaa 0x7b425f884d154a 0x84411088488423 0x1bea0f6c1ed0a0e)))) (q (q (q (w 0xd141fd421188c2 0xf8c12c87410d8a 0x1e0212cc49908c2 0x200a15ac4950d96) (w 0x1e020f6c81b03da 0x119415a43db94ba 0x113e06b8308856b 0xa0a02ec43300b9)) (q (w 0x145c2d7857f0cb2 0x143a25fc3d50fb2 0x10d44e9450b894a 0x3760aa80dc8a1f) (w 0x24a2256c4ad1375 0x61427c45178b16 0x13441c187ca8a4b 0x53c00a4383899e))) (q (q (w 0x53c00945559c1a 0x1504407414f8aaa 0x15ae261882c8aab 0x21ca2bec54110c5) (w 0x1504440457f8a82 0x162e5e881ec8b07 0x1ed22c8c61f17a1 0x8842aa459384fe)) (q (w 0x11c42bf87b50a0e 0x197a2bfc49f192a 0x24ac39983e9141e 0x16762f08003038e) (w 0x160a2c9c5930aa9 0xabc12085930b3a 0x15fc2c985828b3b 0x15fe2f0859d043a))))) (q (q (q (q (w 0x15aa2c9c541112d 0x622b5c5e10afe 0x10622bfc4b70966 0x10661f4846513b6) (w 0x106225ac4bd0969 0x187c17081c715a2 0xcfc3da85e10006 0x12f62b581ed0b26)) (q (w 0x127c08f8419038d 0x150425e821d0166 0xcfc20a8a0f0bc2 0x178413084c30b26) (w 0x47e28389448167 0x3b4075814d1659 0x9fc5aa80d3008a 0x2cc2c187b50aaa))) (q (q (w 0x160c219855481d7 0x178413080eb0166 0x140c10984fe8167 0x3b61cb8c7481d7) (w 0x15f42f080b30311 0x20bc0b084cc8167 0x28c421a882503aa 0x141c05988c30e66)) (q (w 0x10d459785dd0c3e 0x10d404f881882c3 0x9fc40c41c782c2 0x21142c0890b106e) (w 0x137441d81c70c3e 0x71e0b08833107a 0x18ea0a1c14303d9 0xb8c25a42138af6)))) (q (q (q (w 0x70210ec6130c2a 0x3620e0c0b90002 0x43c4784261974a 0x116c1dd8018897b) (w 0x12f625e80ef08ae 0x130e21780271599 0x2a0a266c3250f6d 0x116c60680191962)) (q (w 0x2ec42488111022a 0x155612587a51522 0x22b42b5ca13113d 0x22ac2b888a48afb) (w 0xfa41a94583913a 0x21842b8886286a7 0x2d5c11c80ba8b27 0x34c42cec24f01a6))) (q (q (w 0xc74513887f19a2 0x1cdc041871514da 0x2afc2328b2f0e6a 0x227c445880d0856) (w 0x160c2c98d73141e 0x167441e442b85da 0x2cbc3c0888119a2 0x1ccc204831d1336)) (q (w 0x2bac55f8a050106 0x15c4509888d101e 0x35cc2c985830856 0x65c286833d141e) (w 0x20342b8880e8857 0x35141f482c88b3b 0x1674450888f1106 0x7b424980c10482)))))))) (q (q (q (q (q (q (w 0x1bb430d8c61096a 0xb262b7842105c2 0x226444783531105 0xb24215435390ca) (w 0x21fc4fe88708593 0x22022cec3d51116 0x15c4204888d0422 0x10ac06085930b3a)) (q (w 0x12d4164802b165e 0x10ac30d86ed18c2 0x83a164c56f0afa 0x1024438420f88c2) (w 0xb2409781968813 0x4be17682c91076 0xc5668a930811 0x65c2b8880c8593))) (q (q (w 0x4bc11082c88813 0x164c17681970ad6 0x102644b8409032e 0xbb40cb82c90ad5) (w 0x8840cb857110c6 0x65c2b8812f101e 0x4bc3e742c98812 0x65c2b582c90b06)) (q (w 0x3b4207412f85da 0x21aa076c42f151e 0x229c456812f07a2 0x14845828a708593) (w 0x20bc040886b1112 0x4bc06088a709c6 0x22ca204c87b113e 0xb26164840907d6)))) (q (q (q (w 0x4bc43589f91159 0x14fc16487350e2a 0xfae45388ad1166 0x229c4568be30811) (w 0xfac1648733151a 0xb7400c42c990d6 0x102614d83eb85be 0x14cc29b83bd06f1)) (q (w 0x5460a8801286f3 0x22b2215c0bb0819 0x232c6344533930e 0x103420580bf0a7f) (w 0x29042b7874c8ad7 0x1cca2bec45f08f6 0x103a090ccdf0242 0x2a4415084ed0152))) (q (q (w 0xb0412581cb0f4a 0x4142e945839372 0x7ec09980608b27 0x5c27683788b3b) (w 0x167e05d840e86f3 0x4cc08183770161 0x179c4594103826e 0x25d42fa4287850e)) (q (w 0x8be24d822e8b43 0xf361e68497099d 0x125e6db8a2f08b5 0x9c001847d065d) (w 0x11f42038388865f 0x168e001882f004e 0x4441328d270161 0x124c01687170396))))) (q (q (q (q (w 0xd3446686e70ade 0x168c20780ed1352 0x117c3d285d3065a 0xfd444f84db10d6) (w 0xf7c0288bb119a6 0x11f4459854708f6 0x22b4417832f004e 0xddc2be402d8006)) (q (w 0xf5401685d1020a 0x21ac23e88b30a8e 0xc4568051004e 0x9c1108816805b) (w 0xc417802d0a0e 0x2cc2016c003108a 0x10fc34d432f928e 0x8322d1c4db0afb))) (q (q (w 0x10d41c445a58cfe 0x17fc3e687c90b63 0xcbc3ed87f30bc2 0x16dc5d983688b6f) (w 0x23140cb45b7928e 0x1f8440545b9928e 0x266c110880d100a 0x2c140d28ae70e82)) (q (w 0x251c4e085ff0bc2 0x16e408f85b90a0e 0x208c2d18824834b 0xb4c6b081a50482) (w 0x6964a389c10d1a 0x1a6c32680a50f51 0x203409c84db0ac6 0x47c2ee8435044a)))) (q (q (q (w 0xac42db895d0a0e 0x10f42dc811d070e 0x3c44e0845f181a 0x69412081c51ac2) (w 0xb4c34689471186 0x47e2ff827503aa 0x9c26d857d10dd 0x3584197811f10e2)) (q (w 0x251c12082d31382 0x9544a7411f8d1a 0x71603480fc834b 0x205a158cbb3111d) (w 0x15f608f832f886a 0x15f42058a390bb9 0x257444f802709b6 0x15f608f8003005a))) (q (q (w 0x15f44a385e10349 0xabc2f08286834b 0x47e2be811f128e 0x2bc1dd8c5f01a9) (w 0x56453081b50a6a 0x268c2c78615059a 0x151c15840d58c3e 0xabc2f3845f01aa)) (q (w 0x15f434681a50a76 0x47c4a387630166 0x22444a38bb281ab 0x230208fc00301aa) (w 0x29820d2c7bd0efe 0x7140ee428797ee 0x3f40a08a611ac2 0x9041fb80b50d36)))))) (q (q (q (q (w 0xabc2f387630d1a 0x834235894708f2 0x19c433286810382 0x8240f186370caa) (w 0x7c2db868d0482 0x179c0918763070e 0xabc1318947055e 0x1d8c05985110d0e)) (q (w 0x18da05ac241128e 0xe1c2db86650412 0x251c15785e70ec6 0x2d41fb809d0172) (w 0x251c2f38123003e 0x1a1c12082af04c6 0x1a40a08286803f 0x278410680a501fa))) (q (q (w 0x18dc338868d0482 0x16dc01086550d02 0x7a415785e7070e 0x10fc00f89470ec6) (w 0x59c08e84f10d36 0x9041698a611ac2 0xabc2f3801f0d1a 0x22c200fc9470ec6)) (q (w 0x7e08f801f01aa 0x41c45983851381 0x205c219827b0e66 0x1e0452e85328043) (w 0x2402034c895160a 0xcbc010409d89fa 0x20bc00883888043 0x841c440a58042)))) (q (q (q (w 0x21ac61a8314816b 0x22540d68095113e 0x294456887b004e 0x25404080b4812b) (w 0x29dc43540b5905e 0xc7427a86f30d5e 0x254010802d0816 0x227c26d80b51112)) (q (w 0x29445688b30a8e 0x3f41e9886a81fb 0x2d444488b30a8e 0x16b207ec0a5115a) (w 0x574368857b0af2 0x2c14034878114de 0x1f143fd88950a42 0x222419f88ad07aa))) (q (q (w 0x243c29f811080d3 0x116c71487ad0212 0xb43fc8bd908aa 0x136c07e886b00d2) (w 0x25405282c90042 0x2ca2010c0b5113e 0x74553402d892a 0x124025808b08c2)) (q (w 0x9c3f187d7064a 0x2afa00ec7f30fb6 0x151c1b489f71532 0xe243eb87ef0bfe) (w 0x20421785070fee 0x1f34044801d128a 0x698fe6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2089179),(2,17613853160288775911932482322849480708),(3,193520355352645),(4,188022595969046),(5,1148557009375445182),(6,136903023509662),(7,572017631923200022),(8,16980582641),(9,981874339568910491),(10,981891931754954907),(12,13825851550),(13,4685936915517463314482),(14,1736721),(15,27985420347),(16,17047691390),(18,1153061708312830135),(19,16711901396),(20,572007186294095894),(21,136905305038960),(22,193520154107921),(27,1914122208193396844),(28,873798943896756375),(29,8670969634170376511647),(30,8892375579258613211272),(31,76170997605355808047456415),(32,2162697),(33,1245321),(34,1376393),(38,258937625823242484991772593896565196514078413247528964),(39,15906611389),(40,136905305702619),(41,68727060938829),(42,131948912304215),(43,1720444883825385534),(44,1531278304836354068),(46,9187446939187756204185),(48,13691617436),(52,1761297),(54,17780270328602092265278209970992627716),(55,1153061707239088311),(56,1148547111958536367),(57,67405768890801585246396599),(58,873801142919995547),(59,572007186294161470),(60,119858982002773),(64,1139547609352544425),(65,563012082405703748),(66,563003835665760306),(70,13135072691160773132386),(71,508965588677861449),(72,89620667891861),(73,14462751801482010001480),(75,1540282755445858323),(78,1153060608600137941),(79,1153058409979510953),(83,9187451444438664511640),(84,106663500800149),(85,128108340142277),(86,77380661434356521877594295),(87,130857655902378),(88,7158138430403755819156),(89,15704498285),(92,1243039678521843730),(93,959373384130699413),(94,959373384130732181),(96,139104932937947),(97,8634076146023695663258),(98,1139539913106489500),(100,152834129715218),(101,873798943896707223),(102,119858982281311),(106,229264885522491),(107,968380584794800279),(108,9298014799895098245269),(109,846779545894019226),(110,963875334557728919),(111,208922041360491),(112,990909029164458135),(115,9408686257138100986029),(117,1612345298024710191),(118,1121521116215156884),(119,846779546229661850),(121,65798368007487139863547262943834980356),(128,58639654561370297454534804),(129,4766908531723662293540040319647894),(130,13020618931),(133,8633950029289935356063),(134,1053964373293850778),(136,986394983572717723),(137,64684541936387269961408664),(138,1058448729051619482),(139,76472601789873624123146395),(144,563012082741239844),(146,1144052859925086294),(147,126940605530679197676290068),(148,69122391361823174935488746847427674116),(151,136905305702511),(152,1121528262906151065),(154,139654890127542),(159,16643694661),(161,136901681283199),(162,69827377897575),(163,116555816534097),(164,25502392405),(165,124806852051094),(167,119857237680279),(168,981889733067243675),(173,3800443657084633423922),(176,75264524655613617204568189),(183,1121517817478733993),(184,1044931882117308552),(185,102266259726501),(186,12987651874152902754396),(190,14131205879983705538667),(191,127248740655355250990628884),(192,71032730672951778725888163),(196,138555110015085),(197,209463877877798),(198,1711436585126035515),(199,11544101029),(201,1612350795918204963),(202,563012082741207099),(203,16712073328),(204,1148549862079586459),(205,1612427213386137670),(206,1148518522038804630),(207,95668787273890),(208,119861130461267),(209,188572553052192),(210,614041835974208503625103327248),(211,131951596920957),(212,72846562137745039782396073),(213,138546787295301),(225,102816619552937),(227,9187564044874708885629),(228,109417084915129651676692554),(230,911230266487739049283936755785),(231,631420149132809441467375648930),(234,17047175336),(236,9408974521053518610622),(240,1148521271623344298),(241,27985068067),(242,208924122202204),(245,1720507011534151774),(246,16711630906),(247,1612417323821285482),(252,131957301584046),(254,72846562326909967893078152),(256,1135026967227105375),(258,9335174018015067340953),(259,1914091971288031279),(263,1531355822218240085),(264,4169428081453596057673),(265,118478899786350502980222982),(267,16107577515),(268,633901773527709963193415270586),(269,6673192565183586300236634362347526),(270,1153061708313059515),(272,136904768659609),(273,8855491115349657174101),(274,122609909481630),(275,16644735045),(276,76773726363573865208463530),(277,122609909481623),(278,1724940787072729161),(279,193520154091551),(281,1369155862660497452),(282,9445872497405590020283),(283,33618462743591284841326870570996812620742279610372),(284,636378257441902131917048062102),(286,131953275027628),(292,14131286942026138615894),(295,968374536541331609),(297,990912328840183903),(298,138553096568925),(300,4685981958111075426389),(301,1144052859925069908),(302,1540282755446382614),(304,9298014799895098228885),(306,927844339857825950),(307,140200283398310),(315,13020651699),(319,1121528812796190873),(321,14315182367881767813124),(325,15772115107),(326,8854896574225797832789),(327,60152780015004877472015828802689917026),(328,115466435870718983905443873),(329,2877899257575767162896),(330,4686036004055584063548),(332,4685981953163340095547),(335,9445872508402115772602),(341,140203773485214),(342,1387155418434011165),(345,187473981136964),(346,4612149939222625198112),(350,9187446939738451468439),(351,1148518522038853782),(355,99134869029765094272499745),(360,1540287703248707663),(372,235302065684539),(374,131957099847791),(375,1121514519010992287),(376,13355938164705535516714),(377,6916581480427332549345457369325636),(378,486442641329258546),(379,1144052858447954015),(380,5),(382,572025878327550011),(383,139654890127512),(388,1121514519011041430),(389,3652793136153727483908),(390,1135028616763637933),(391,13355929156956256428111),(392,999920078253842627),(399,70730351788226114873680031),(404,1459212463790161989),(406,13691822274),(408,572008835897229371),(409,16913113277),(411,1720444883825385559),(412,14362787935),(414,131957100716251),(418,8539208914063286591853024137355333),(419,8892402629447102455981),(420,230914354511964),(421,13826056386),(422,14362927298),(423,14362984647),(424,1121518367436087494),(425,72543592921125787332755494),(426,70729171052474814881349786),(437,4686036005155095937084),(441,8670942610373790417079),(444,8707921668563799457955),(445,34155954856781406968406089),(447,7343049350197241128486661276581930),(448,12544920997083682144341),(449,58488242829943631997245614326657630212),(452,1144052860529082537),(453,9445818463006825767088),(455,1720492717614555198),(458,14094370921041806483550),(460,1067474072463122637),(463,13578415989046484197455),(464,12544740816812556066898),(465,31606021167544139204145519899826778643484100395014),(466,1657386792527847503),(468,1589821252104265801),(470,38387564223372725196677199),(471,1661872247864344584),(472,1860056470931521615),(474,138553297895597),(475,32702359267595289571606092986163790208524798263300),(476,1135039055814860873),(480,132507192090782),(486,1585329197416144975),(487,1585318751585804361),(488,508967238213738569),(491,102816619479190),(493,1589827299418234953),(494,3800452665383399792678),(495,16107839692),(501,113262516986039),(505,12684951717),(508,1032474637561580401334595747846),(513,563009331613106212),(516,7600905337914900496554),(523,8707921669113622519971),(524,563001636575436870),(526,104466155495574),(528,1148557009912447166),(529,1148531167496429742),(530,140754200428712),(531,4612194985665668800585),(532,210015244501039),(533,8117540287062723543193),(541,9371927891821164609558),(551,75263565330337396778524834),(552,9298140867695691423831),(553,9372081032902474580060),(564,1531273906789957709),(575,136904030511261),(580,131406606549150),(581,508957341132595245),(582,139654084813034),(584,8670969634721742938274),(587,70730278001244871763181722),(590,1153058408435998810),(595,1540287703517159503),(596,9335174018015067324569),(598,210015244476447),(599,7010605019007691284634),(600,9445872506202018709690),(602,140202699579566),(604,14130629349410131820570),(605,1153061708111732919),(606,8117553784117240676506),(607,500916747894159930588620979741667388080132),(608,139652943790294),(609,1121515618656297053),(610,9372081033454177394857),(612,1153060608600088764),(613,140754603065503),(614,1603340848153141321),(623,1139531116745236628),(624,195720317820963),(628,1896074272699867186),(633,209463542431803),(637,1657386792662171695),(638,1153060608600088763),(642,188573157048379),(644,16644907227),(645,193522569969695),(647,9187455946937571967125),(651,13208440770560141156425),(655,571695480213794361871858718149395248889860),(658,195719646969891),(659,25502392397),(668,119860995752019),(678,104466155495590),(679,1657393389933281325),(682,1058466873409495223),(686,981901275522916436),(688,139104396091548),(689,23891599365),(690,1148549854764335197),(691,69826370822170),(692,76171182144862937690054853),(693,626468692387845065625761702041),(694,1135039063399309484),(697,1153061708514156727),(703,122610245099694),(705,626468692424738553773247914167),(709,139654688358568),(712,1157562009606488123),(713,15168192695),(718,112162870960277),(719,7969952814328316182681),(720,1153060608600146107),(722,8032611661429480801512135193804826),(728,9372081033454042816665),(743,235302065684530),(751,71939757254720105903128732),(757,1148520721598980259),(761,103916332523676),(765,138554371448988),(776,38387342839918694645800982),(789,14351864145614343290884),(791,14499438098204019703812),(792,7047228253789777281062),(793,14647012050793696116740),(794,14794586003383372529668),(795,14794631044877875544068),(798,572015983461122086),(801,3547457),(802,25703719004),(805,3252489),(806,14315015698961427202052),(807,14499483139698522718212),(808,14610163604140780027908),(809,14794640053176776130566),(810,14942204997467551956996),(811,233103042428978),(812,14351918195407746891782),(814,14610172612439680614406),(815,231453774987314),(816,3514711),(817,186925366026245),(821,3186971),(822,3219739),(823,1720503712730832990),(825,3514715),(827,193520221216799),(830,3219755),(836,3449141),(837,3383611),(838,3416379),(840,3383643),(843,128655881027746),(844,3416411),(845,229254751731762),(849,855786745484386458),(850,1896069325300359218),(853,3449161),(855,3514697),(857,3219787),(866,3449173),(878,67405768890801585246396594),(887,3615985224646304251954),(893,4169428082003351871561),(896,3416427),(898,3481963),(900,4685968444563615531067),(901,2515296122368746694291070814126084),(906,3481969),(909,227055728476210),(914,11946778787),(920,14351958748145626693636),(925,881445952768732451262758518790),(935,122060220752022),(937,1004406083547381919),(943,1153061708514549950),(947,1612398075589779559),(953,8634080632029593223327),(956,76171182144862936817508547),(960,1540287703517159497),(962,23891632173),(966,15235399879),(967,118761551593629),(968,9298140916629932441796),(969,563003835195998267),(972,7748737179928536990979777603788882),(978,15772180658),(980,14351972229807048187922),(1004,2292105426830165765949484571869188),(1006,1058450378654703779),(1011,30830486434547406045691932),(1014,1860115303326801982),(1016,1153060609002922204),(1115,972895730301067417),(1117,3121509),(1119,14462598659850004201478),(1122,25502392433),(1125,139104127639708),(1126,34156213174254881469030473),(1133,8781708649255677542556),(1138,128656686538949),(1140,3800452668132514504777),(1141,3481957),(1142,113262516822174),(1145,8154316667325106069658),(1147,3481959),(1149,1148557009375445199),(1150,3984960641266122113097),(1151,927846539149631651),(1153,1630363545428901930),(1157,4685968447312663076937),(1158,1630365194897940522),(1161,1121518367436087446),(1164,76170997623371307947630762),(1165,195720318345252),(1166,1603335349118509092),(1168,4685954936513512489010),(1175,3383679),(1176,8892402629444485013660),(1177,3416405),(1182,1058467972921188506),(1183,210015244476475),(1185,140754200223957),(1186,136904768676053),(1187,3416445),(1190,1058466323385409690),(1191,208915598639163),(1192,186922815889413),(1193,4685981960860928294960),(1194,1135024762163880007),(1195,186923151433747),(1196,1603350194404778020),(1198,3416421),(1199,13577366650333239763017),(1201,4685968442364458041376),(1203,1148521271623344282),(1204,1612358493171146790),(1206,196819494158374),(1207,196819964190790),(1208,1612358493171146822),(1209,4685981958111276711986),(1215,13826056389),(1216,2892117),(1220,1585317102452645968),(1221,208915598811195),(1225,209463542431794),(1229,3449175),(1231,4685936913318104604734),(1234,8117535783462827909273),(1235,136904768675993),(1238,13758865594),(1239,13355951675504417628234),(1240,9445872496305608679618),(1241,2031715),(1242,1153060609002741948),(1243,470968576149796767899684002923542193684484),(1244,139103053717676),(1246,51682885672989),(1247,4612172463818167459913),(1248,25502392412),(1250,208915598762076),(1251,12618036868861838114889),(1252,1585336893124976672),(1254,4686036005154961473596),(1256,572013783364026447),(1257,107212853936277),(1260,107603696185707707914534980),(1262,1896107259256913990),(1266,56494056013015239330133498997078278148),(1271,1603350193397932105),(1272,1612358492768493606),(1274,572019281995948105),(1275,1657386792527667248),(1276,1657386792662171721),(1280,1612358492768493638),(1281,999919528095088794),(1283,1148557009375559900),(1284,1148557009375559868),(1286,4650170895791776491981330816805321859846594564),(1287,1917027),(1288,1531274456680013844),(1290,140754602934383),(1291,1076488965346123938),(1297,1531274456680013892),(1299,12987016785233059700809),(1301,172627486793754),(1304,3449191),(1306,1585329197550370889),(1309,1720507013413199934),(1310,968391031162069145),(1313,104465886945443),(1314,986405430275440794),(1315,972882533544042632),(1317,563001636642324512),(1325,131957302050973),(1331,8781713157805590405283),(1334,3514721),(1335,33249260510085932840009798),(1337,1612349146651091017),(1338,210015244632123),(1341,572019282264440905),(1343,4685981961960171487302),(1344,1477242805889343558),(1348,117658147291287),(1350,3449189),(1351,1121517267924459668),(1352,15168135351),(1355,231460418977890),(1357,195720653889581),(1359,563012082740985903),(1361,140754200436905),(1362,140204444623017),(1363,1531274456948449353),(1366,196819964190758),(1368,1531274456545771549),(1370,118761685827679),(1371,8191340774156578160792),(1372,1720444883825385566),(1373,1720444883825385563),(1375,208915598770267),(1376,855787295844130979),(1379,1053958868621434964),(1381,13577884630811042218090),(1383,995365345026621499),(1384,140754602672223),(1385,9335110951675620638893),(1386,132507057873052),(1390,186922681647133),(1395,210015244501051),(1400,71939757146614470708412578),(1402,172627285237786),(1406,279798931323641768027426439172),(1408,136354072600669),(1410,139652608213087),(1411,119861129764959),(1413,1540282755714834454),(1414,981902380738797652),(1415,14362107990),(1416,1153060608599883932),(1417,14227890260),(1418,202317723713613),(1419,186922681647181),(1421,1630365194897940554),(1422,1663175),(1423,4685914397519326462002),(1424,228706942173243),(1431,140754200207513),(1433,15121510078609214046209153087049875460),(1435,124807321936022),(1436,9335133493865227976861),(1440,4685981958111276793929),(1441,38365611197765780921311502653806152128594427559940),(1446,15121652085187000624538223610226065412),(1447,968378385771675801),(1448,1585318751988457545),(1449,193528073011292),(1450,999917878961954969),(1451,999917329071923353),(1453,14647124667723489001476),(1454,140754200223897),(1461,14499559723433250127876),(1463,193520355418141),(1471,1477227411921223688),(1475,1121518367435841689),(1477,1540282755445907475),(1478,140754603065439),(1480,136903762026582),(1481,136353737072735),(1483,136355146358895),(1490,10403119253),(1492,120960977551519),(1494,12765570287405265018909),(1496,15772082339),(1503,196819494387719),(1508,1540282755446382662),(1510,563001636575379515),(1511,4169428083102863499337),(1512,17047027771),(1515,1058450378587398298),(1516,1663173),(1520,227056332455986),(1523,1715933587817988176),(1525,572019282264440900),(1527,15532653962653610991689),(1530,8670969634171584471212),(1532,85772108750997),(1533,12765570287955625025562),(1535,1720507014755377246),(1539,31133455808773400576704534),(1542,120960977592474),(1544,1724175665335251888982071854546948),(1549,1711436583985127484),(1551,824256599619289238),(1552,1148548761762881719),(1557,218256145440802),(1561,208915598770268),(1563,138551150084245),(1566,131954080358574),(1567,1720444884026613847),(1568,15906414786),(1583,1121517267924459716),(1591,15906660549),(1592,75263712913305982071062686),(1594,15235383493),(1595,195720318345284),(1596,1720503712999268446),(1597,4169459615997574684745),(1610,572025878461775931),(1612,1153061708514123951),(1614,1004412131129745566),(1615,15533275520425351880754),(1616,38387453497865138430525490),(1617,4058770141606411051078),(1621,1712331),(1622,8670965130571285889173),(1625,963877533245440151),(1628,71335294344902343740719266),(1630,4685981958111276548134),(1635,9335124487216131555484),(1637,1148554259388358830),(1641,121510733455532),(1642,9335137999664885350570),(1644,1071985918628880557),(1646,1148557009375428795),(1647,208915598811227),(1648,1139532216055341243),(1649,1148557009375371451),(1650,25503178877),(1651,139101912670395),(1652,8670969634721742938284),(1657,8855482086162989105288),(1666,9445818463005819003055),(1667,1148518521434792089),(1672,1022438076189417667),(1681,255045269985485213823152980018),(1691,11946746019),(1692,139654890193136),(1701,117656267833439),(1714,1144052856300830844),(1719,122060489138370),(1721,138554573144173),(1729,122608030015637),(1750,11585672273255928922138),(1778,8707921672961711890605),(1781,38387342839918694645801010),(1786,1062978719843958959),(1787,106663500767381),(1788,1058470720022175893),(1790,12618536833292132057170),(1793,139654621479007),(1798,106663500800151),(1799,14966907074),(1800,972895730368266390),(1803,102263104798783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2307234 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a43ef82110fad 0x19c023804b0fce 0x1fbc03180650092 0x9c3f187db0022) (w 0xf6c01640898fe6 0x11c02587e70fae 0x18c032804900ce 0x2ea016c0690fbe)) (q (w 0x17bc26f856b082e 0x81421a84a919ce 0x30423e809d0f92 0x1fcc044802d0fc6) (w 0xc21a8389005b 0x2263f987cd0fc6 0x21c04482b50fad 0x19c023804b0fce))) (q (q (w 0x1f7c03180650092 0x7401687f700d2 0x125420c401d8f92 0x11e2288886805b) (w 0x12644780111121 0x1ec03e84090451 0x1acc2a083668097 0x136c6034063860a)) (q (w 0xfa40198031006a 0x1f1424f841e80cb 0x198403287af0006 0xc401a896d0dfa) (w 0x8e41a540318066 0x62c66f4065877e 0x187c3d787c10f72 0xcc01a80030c36)))) (q (q (q (w 0x130c1c4879680cf 0x25b437b89471382 0xc43d58033006a 0x1a603380110f82) (w 0x2043d38a810f45 0x1f0437e86af0f2e 0x1a43dc814512d2 0xcc01a80670f8a)) (q (w 0xce3de80310f56 0x1e9a033cc990969 0xbc01a894316fe 0xc43d587bd0066) (w 0x2efc37e86af0f46 0x9aa017c7b309b6 0x29ca018c26f01ba 0x26da019c7411462))) (q (q (w 0x193201ac02f003a 0x743274069803a 0x22600e8650810f 0x18da045c01d0ca9) (w 0x743294095803a 0xbc32c409d805e 0x7432e40a5803a 0x7445f40b5805e)) (q (w 0xbc31540dd805e 0x41e017863281fb 0x476017801d1699 0x47e00e802f1685) (w 0x18d2091c02f0c5d 0xbc57e4141805e 0x6b600e8b6a8317 0x3ca0e0c02f16b5))))) (q (q (q (q (w 0x2cca079c01d005e 0x27920e2c02f003a 0x1cea0eec01d005e 0x1f620f4c01d005e) (w 0x1c2a102c02f003a 0xbc28f4209803a 0x741db420d803a 0x8e601787308453)) (q (w 0x4a213dc01d0525 0x86a094c01d005e 0x8da10dc02f003a 0x304211bc01d005e) (w 0xfe2143c02f003a 0xa0a149c02f003a 0x741d14283803a 0x7425f42af805e))) (q (q (w 0xbc03642b1805e 0x74026406d803a 0x74109404d805e 0x741c14213805e) (w 0x740d2402f805e 0x6960528068803b 0x226215ac0fd00d1 0x19c2164c01109b6)) (q (w 0x1ea403441418282 0x22218ac15f02ba 0x112c22481c108ce 0xd2e5d6806c865f) (w 0x380c24a80031121 0xafc6654369910a 0x64431842bf81a6 0x30da1c1c26f04da)))) (q (q (q (w 0x10443a9836f19ce 0x1ec66981d71752 0x40c030436f802e 0xa74351837117ae) (w 0x1c940854103821e 0xc7c0ac810f0546 0x2ea218fc27700fa 0x5640ab86dd0206)) (q (w 0xe3a081c31f04ee 0x20542f3872d125e 0xbbc14580b10176 0x554166845f0042) (w 0x72c02582a505be 0xc13b86a3063e 0x40c22b847d1406 0x16fc09a4157821e))) (q (q (w 0x11742e9852b0a12 0x12c0fb804f05be 0x55c311831f0396 0x9dc50186a30006) (w 0x43c081845708fa 0x55e16f83548207 0x43c03d88410496 0x1d4a177c103002e)) (q (w 0x334c0e58de503fe 0xec1bb84eb1752 0x7fe177803b8206 0x4362bf810d06a1) (w 0xbbe001866f0041 0x2704396892f0672 0x117c18c8a911086 0x434081845708ba)))))) (q (q (q (q (q (w 0x1ec087803b03fe 0xdbc02d89d2863f 0x1f422688e50822 0xc6a1b7c03b0206) (w 0xdbc5d48405069e 0x7fc086807d086a 0xc7c0ac83550ba2 0x5c01d810f00f6)) (q (w 0x117c0f2407d8206 0x43424b840a821b 0x1f4177873f128e 0x7fc18f84930ee6) (w 0xec0818017021e 0x115c3b9884080fb 0x43c03e847d0182 0x5e01d8103002e))) (q (q (w 0xee12581570031 0x1c0427f83a7135d 0x180c3a0873f1462 0x1f62718577075a) (w 0x108a081c15d0409 0x154441410d85ce 0xb84089896682af 0x79602f830c8227)) (q (w 0x1b20ffc22d1575 0x574036422d859e 0x14f40f742e782be 0xaf615e830883df) (w 0xbbe08280d7183d 0x289a018c24d0061 0xb344cf424d87b6 0x124c22c8b04861b)))) (q (q (q (w 0x15602a83528637 0x1b60dd81b900d9 0x8920dccc2b0169 0x271a18fc07f00f6) (w 0x1bec43e41a38346 0x217c0248b5d1116 0xcd455a434f9016 0x8343558a811682)) (q (w 0x21f463d84330a92 0x1dc426d86fb0aee 0x84445848b07aa 0x12442f834f0c36) (w 0x6140ee434f9016 0x1ccc54686c5123a 0x154c2a883251382 0x1dc426d885f137e))) (q (q (w 0x776445834f1126 0x10bc62f878f091d 0xd4e0438212869f 0x27bc539815d02be) (w 0x4a626d85470252 0x14c427684eb0b3d 0xd3c0f2856d071a 0x202c5c8887d18be)) (q (w 0x27e4094888d0ade 0x151c2f0877112be 0x31dc18e885f111e 0x2a3451887151536) (w 0x30cc3998735128e 0x223c2a381dd10de 0x27d444541299116 0x186c43e802110be))))) (q (q (q (q (w 0x223c09488930102 0x202a094c1dd10de 0x21bc09485070442 0x2cbc405412983ba) (w 0x4a60ee886f0252 0x136c3718a8d0119 0x192c05a408d8a8e 0x86c1ab815d0082)) (q (w 0x7761ea833f09aa 0xc242b487791bf1 0xeba10dcc5f151e 0x81432389f70082) (w 0xcfc0ee84a1014a 0x15e4046821b10fa 0x1dc42b7812f0af6 0xf54445843508be))) (q (q (w 0x4a423b847510be 0x2cbc30d88930a8e 0x202c1108507111e 0x1c4c54b8c5e811b) (w 0x23446689f910fa 0x117c30d88930a8e 0x136c42f8b2f0252 0x884283888f1116)) (q (w 0x204449408d9016 0x844fa814510fa 0x223c445885f011a 0x23640582210a0e) (w 0x51604682550251 0x904691849d10f9 0x23c44685a103da 0x136c094845f07aa)))) (q (q (q (w 0x23443783250092 0x1041ac408f828a 0x83404486ab0c96 0x842bb8c7b0a96) (w 0x11cc237808f0c36 0x1dc442f832507aa 0x136c046886f0252 0x208c0a280491116)) (q (w 0x6bc0fa81b08083 0x16ac02683288093 0x15c44d782f1162a 0x23600a80a8809b) (w 0x11f4673811701b5 0x1582047c4851372 0xf5443040a9890e 0x124c037883681b7))) (q (q (w 0x45e0018041092a 0x28542a38be70319 0x124c0ab885d07aa 0xc0208465092a) (w 0x208208bc11703da 0x125408b81298a0e 0x4a208bc0030082 0x4a608b8021093e)) (q (w 0x8424f85e10249 0x10208bc1170252 0x127c24a80210006 0x1762094c881024b) (w 0x4944104117822e 0x55e092887e828b 0xdd400c81150671 0x72c66c85350222))))))) (q (q (q (q (q (q (w 0x2fd41e0828b0ab6 0x15a0c6c0170926 0x5f6249858102fa 0x117450183b303f9) (w 0x37e39680de835f 0xb3408887ed0622 0x2a241eb826d02f6 0x8841328043035e)) (q (w 0xc01084930a0e 0x2a441258129002e 0x63419c8145004e 0x17840018625004e) (w 0xef406141af822e 0x5c5448cb308ba 0x1fb406f40c3804e 0x9b41de82cd08aa))) (q (q (w 0x884061814504ca 0xce412581af0b66 0x9c00b818d0252 0x45c2f086250926) (w 0x82061c0030042 0x846a5800302fa 0x159a06fc1290006 0xddc0788af10ade)) (q (w 0x124c2e98593127a 0x2ec40f680030042 0x7f465585348253 0x18140d9856f02e6) (w 0x2adc39f855b0476 0x7b4001802101aa 0x35bc28382210086 0xf406f812909d6)))) (q (q (q (w 0xb4c24982210086 0x141c01080c303da 0x45c2f080030c4a 0x30c0a1403d804e) (w 0xce401e80030042 0x48c122871a807b 0x6e428140c38606 0x3740e080c302ae)) (q (w 0xe940c2849b016a 0x1c5463b89590ac6 0x1cb454f8a8d1462 0x231415c87330e6a) (w 0x187c26d81970a8e 0xf40208117160a 0x4ac0a7403d82ae 0x1ec1728354816b))) (q (q (w 0x35618f86188187 0x1e0c0cd8a9b06a5 0x23dc3718b51113a 0x1b34368899b12ba) (w 0x68c3c0815f02ba 0x804443895507d2 0x22741dc80030082 0x244a06fc8691156)) (q (w 0x166425a801901a2 0xe342b685311bea 0xc1a78c5f00be 0x15a415e82aa81a3) (w 0x13b405d40d181a2 0x34606880ed09d6 0x1d9c1a840df81be 0x134c10182e681db))))) (q (q (q (q (w 0x117c0768493096a 0x246c18e81df18be 0x29b40e4890d13b2 0x1c645468a310e02) (w 0x35cc2d487130e22 0x22ac00180410f06 0xee445284e3025e 0x3b644e80df10d2)) (q (w 0x221c4aa83e914dd 0x4bc27180ed0402 0xc02080df114a 0x6ac17940df913a) (w 0x9541dc88690702 0x10406f887907c6 0x227443488ab0006 0x31d42b440df902a))) (q (q (w 0x15bc00180ed869e 0xe5c0534117825e 0x10bc10d81170253 0x4a208bc12f0ade) (w 0xc10d80ed085e 0xaf405340ed9ae6 0x3b42cc859b0032 0x20b2076c42f1ae6)) (q (w 0x28d206fc0df154a 0x23b2094c25505ee 0x37c6b2414382b2 0x124c19a8a7e828b) (w 0x16c20b9cb55116e 0x5f640a882d01be 0x14d408a83750031 0x63656a81cb0222)))) (q (q (q (w 0x21e412a83a90251 0x5f401341299156 0x23a413f88868337 0x21e406f825505ee) (w 0x20540cd886902fa 0x21a40be889d0252 0x4a606f819b0082 0x11c12a88e91139)) (q (w 0x21a406f88b3110e 0x11e0cd817d10f2 0x2d541378a471939 0x10cc0698b4f116e) (w 0x20540948045008e 0x92c0a240459086 0x1160948843008a 0x11b41fe811b088d))) (q (q (w 0x1cfc34c87410d8a 0x14e4230815a808f 0x191206fc805100e 0xa44268412988e2) (w 0x24cc36286e10e66 0x11c424c8833154e 0x9a0a2c1290042 0x514020817d87ea)) (q (w 0x66e5538832828b 0x26604c811b01f5 0xdf41228be106cd 0x46420080fb060a) (w 0x19b435980610132 0x3c419980dd0d46 0x111c3cc82cd0756 0x181c21484ad088a)))))) (q (q (q (q (q (w 0xdac362892f0d22 0x270415c87330e5a 0x12641f184710bc2 0x126464a81ed0496) (w 0x11c4010817d0082 0x187c2b94145828a 0x22dc0328b5482fb 0x34c1fa8b5d00ba)) (q (w 0xe820d5c1450866 0x17841fa83490d8a 0xc02083e308e2 0x176a0d5c1ab028a) (w 0x6c60a281af8c3e 0x21fc09d8a9b0451 0xf340038305161e 0x2b740048445088e))) (q (q (w 0x29b433183fb12ae 0x1b144cd8a310d22 0x1ccc3968737151a 0xf8c2388c1b1496) (w 0xc2a09dc26d018e 0x2c3c5e489511716 0x8fc170813a8393 0x7243c9871b03da)) (q (w 0x266c3628197146a 0x111439b8a6d0e66 0x306c3968691088e 0xf41f184710362) (w 0x51400180410356 0x253c0f6413b8572 0x1ccc66f802b02fa 0x1042388aa70d8a)))) (q (q (q (w 0x179a0d8c1450006 0x5f40f684db09e6 0x1041f184710056 0x6c443081450006) (w 0x199c03182068393 0xdf409e80c904f6 0x9741688097088a 0x266c0bf869107f6)) (q (w 0x1ccc39a872d0d8a 0x17840e48c1b1496 0x1041f1847107ea 0x218401e81450006) (w 0xae40d581b110ba 0xfd421b813a80c7 0x2012031c1ab00c6 0x66a064c4cf07aa))) (q (q (w 0x11c40a487330d8a 0x51403180030082 0x4ee0a882a080c7 0x244a09ec1070d69) (w 0x5165478b5717f2 0x74c3ee833306f1 0x11fc0c68cd282ff 0xa2c1e085550f4a)) (q (w 0x23ca0c6c24b002e 0x6ae1cb848f025a 0x103a0d8c5e10711 0x6ae130840d0356) (w 0x9a0e4c15f1495 0x186c5ae41dd838e 0x77e4388063113a 0x77c23081570519))))) (q (q (q (q (w 0x77e001888b10e2 0x7d63b984af04e5 0xeec29a82890bed 0x642ca855711f6) (w 0x33720fec2e505c6 0xe2c47d420199c2 0x2a4420810d0407 0x1112106c9b903ee)) (q (w 0x19cc08f8bad045a 0x9043bf82e90cbe 0x332c09c888507d2 0x210464c800b0032) (w 0x1d7c45184e30406 0x7dc1068ad11136 0x117c05489b903b6 0x21540018891054a))) (q (q (w 0x197c08f40a98402 0x1361b1804c823f 0x200209cc9af061e 0x266c3c0883701a2) (w 0x337c2138733025e 0x20ec09a80031072 0x20d42f085a70a8e 0x66a068c83300c6)) (q (w 0x1e406684cf1302 0x20cc1ea80271072 0x186c4228011107e 0x1e641a80631086) (w 0xce441b8bcf1075 0x1e42ed84331066 0x18c4218011107e 0x3365978079906a)))) (q (q (q (w 0x20da09ac22100f1 0x186c040884513ea 0x20cc41d80d11086 0x1e440c8507107e) (w 0x1e640080cd026a 0x167415040cd9082 0x9440c040d1974a 0x8ac0a981f4826b)) (q (w 0xb8412585950912 0x2c47d810c8303 0x43605a829a8017 0xa6c15182c3029d) (w 0x2d605a82a28337 0x16a20edc24b0812 0x30a0fac3cb0af2 0x104448415382a6))) (q (q (w 0x23e243808e8083 0x163c30e81fd0c29 0x7a65b781e883fb 0x299a09ec13d06c9) (w 0x21c049420189da 0x8362ba84fa8127 0x86e1b1835d0569 0x2152114c0211161)) (q (w 0x274c34b422b83da 0xdc3a1422d8122 0x8b61168410806f 0x2a4463a832b1881) (w 0x2ffc114425d98be 0x23213fc43d160a 0xc74150841302a2 0xa3c5f581b505be)))))))) (q (q (q (q (q (q (q (w 0x8a421a8a0f0a3a 0x4452d812f0496 0x23612e8b050bde 0x2345f5831d0459) (w 0x1d0c38087151596 0x974582827f0e7e 0x92c114843d14b6 0xe72046c011025e)) (q (w 0x146c5f5835b063a 0x16a458283c7141e 0x1c0438a80811596 0x8a439f8743006e) (w 0x17f46738011025e 0xdc0a2827e806f 0x4404685fd0586 0xde0088197087a))) (q (q (w 0x98a046c011032d 0x186c05640b98172 0x296c11640ad8022 0x2cbc12585f5046a) (w 0x12c00a41458022 0x17dc27781f30542 0x121c04782c10ba6 0x30412581451372)) (q (w 0x24344404145815a 0x12c1f481b51106 0x1040788015088e 0xec1ef83c48097) (w 0xc5c18c804b01de 0x121404785d309de 0x92c22f85f1090e 0x1a64260848d025e)))) (q (q (q (w 0x5145ff873f0e02 0x2b458280110452 0x143c208403b8182 0x12e2e983130816) (w 0x2b2a09dc13b0535 0x14ec09d81b50a3a 0x4bc060824b0bfa 0x44146413b8022)) (q (w 0x12640318461008a 0x11141908a0c828b 0x11845118aa7088e 0x11c362899b0d32) (w 0x30fc17c87410e7e 0x1041f18b050446 0x114008812f04ea 0x10cc0b9415180c6))) (q (q (w 0x65c0a88175036b 0x1184301874514da 0x1264008812f028a 0x4e20a8c0210082) (w 0x1a64380871509c2 0x1d0c1038231151a 0x254c5f587410e7e 0x2b1c55c81ff0c7a)) (q (w 0x1da443a887310e2 0x104010849902a2 0x21b20a8c011025e 0x15bc61084b50012) (w 0x70c01380410a02 0x31c43882670322 0x136c12582e104da 0x96c022806310e2))))) (q (q (q (q (w 0x178c399899b1462 0x21d42a3802704aa 0x181a0f9c04500c6 0x292c396892f05f6) (w 0x842ae82b91382 0x7cc013825502fa 0x201a0f9c04500c6 0xe0c539886d01a6)) (q (w 0x180c3a08a3110b6 0x92c010855d0aee 0x7cc0088875004e 0x1684056422390e2) (w 0x38441b9422d8c36 0x2a4414584eb01ae 0x65c65e828c8463 0x9b40c882cd08c2))) (q (q (w 0x92211ac04104de 0x9262308a3b0052 0x2d042bb800f10b9 0x154441400f88c2) (w 0x9ac0c8800f0592 0x11841468249059a 0x8d406380110082 0x441258231160a)) (q (w 0x88c01381510042 0x3e0f9816f045a 0x9a4569823d02e1 0x8d412580e319e6) (w 0x440e1824b086e 0x3c2ea82230042 0x9c58281510b42 0x1560f9816f045a)))) (q (q (q (w 0x38e1608c3d02e1 0x17f402d81f902e1 0x269c02180e3018a 0x168400785d500aa) (w 0x440b7822d02a2 0x3e01381c303e6 0x3c14584eb05dd 0x118440f40559522)) (q (w 0x2ffc3a28a6d02ea 0x10405680210932 0x3c02e8011004e 0x964410405580aa) (w 0x15340e8819e82a3 0x3c013824b0336 0x3c008842482df 0xb34014880882eb))) (q (q (w 0x52c0b780c70196 0x13ac0ba861b0042 0x3c0208a9109da 0x1ba014c02700aa) (w 0x5440a2406f8c36 0x9c02080ad0042 0x154014808d001e 0x207a014c00f103e)) (q (w 0xa40228063001e 0x266c0048808801f 0xf1202ac7410053 0x14a4151408d87b2) (w 0x181c2e98075059a 0x1e94010803d072a 0x31041a740758496 0x2afc396892f00ea)))))) (q (q (q (q (q (w 0x10429d855915aa 0x3c12587a50bc2 0x1784227834e80eb 0x516007824b0f4a) (w 0x54612587a50659 0x8ec28380d10365 0x37dc0308c1f0396 0x3c12587a5017a)) (q (w 0xb3402a860681a3 0x4dc058829d018e 0x344208848f025a 0x5443c884350086) (w 0x840208145007a 0x2a44276824b0f4a 0x6202ac00f0bc2 0x454068c3c1078a))) (q (q (w 0x14d20a2ca890072 0x141c0b882970b6a 0x92c60f826d1546 0xe3420381450162) (w 0x17c12587a50726 0x5160078435085e 0x64297852d0119 0x98408a82a105be)) (q (w 0x10c0a28411174a 0x10bc21a84c1069a 0x2a44276824b0f4a 0x154199800f00ea) (w 0xd3406840758bc2 0xe3416f82dd0982 0x102c0d580a70726 0x92c3d280750b3e)))) (q (q (q (w 0x3c2f08a9109da 0xb74068407580aa 0x3834136408d85be 0x13041a6808d053a) (w 0x1d45ec8391089e 0x2a4427680550666 0x1784007824b0f4a 0x24bc55c880c80ab)) (q (w 0x119401089c50e5a 0x71c24c880f0082 0x84020800f00aa 0x189459781a680ab) (w 0x1784010800f00aa 0x1e9414580d680ab 0x92c69b40758496 0x17f452d813a811b))) (q (q (w 0x3c125808f0022 0xe545ff40a7941e 0x13b40c7813481a3 0x23c2fe80a70abe) (w 0x1cfc380800f0496 0x4d2053c7430e2a 0x1345f5413589da 0x2c6c03e820d03fe)) (q (w 0x15dc54d88270a7a 0x3c1fa88290eb2 0x1c54380869902c6 0x4d439f895d0e86) (w 0x4406880a707e6 0x15402280210082 0x10424c8825011a 0x7bc01b404d8042))))) (q (q (q (q (w 0x114008800f025e 0xac3a08a311762 0x130401880d1165e 0x840268081160a) (w 0x11404780110082 0x234007824b00aa 0x143411087fe8063 0x11400780378022)) (q (w 0x1404406404d80aa 0x2bc3a0856f1462 0xb3414481911476 0x37dc062826d07ae) (w 0x44206840b017a 0x1e9404085d309b2 0x160a03ec00f0496 0x1f2046c48518ea))) (q (q (w 0x1e94046840d0176 0xc412585d30042 0x3c0268055008a 0x13bc01d8d1080fb) (w 0x174c026808100fa 0x114007824b0062 0xb0c59c404d80aa 0x44277803b0096)) (q (w 0xee007824b0ba6 0x1f600881c301c5 0x15bc1b683910789 0x10ec08a80190822) (w 0x31c54480391bee 0x1304673807d183e 0x13f42ea84350086 0x92c01d87a5069a)))) (q (q (q (w 0x10bc02a80450062 0x104203ec00f009a 0x3142fe80bd18de 0xec3d285d300fa) (w 0x92c018804d085e 0x1f60078055008a 0x1a6422383e91011 0xb340788a3b0e7e)) (q (w 0x26e40e58ad30542 0x13f403e845f0be2 0x10bc21a8b050076 0x84007824b009a) (w 0x15402280110082 0x19ac03440318062 0x13621a842a8077 0x99c0bb80b51581))) (q (q (w 0xc4170824b00ab 0x1f601882e1083a 0x23612582e104d9 0x285c06a40a78062) (w 0x2be15186a306aa 0x3834544831301c1 0xc4c62f40af815e 0x174c05380af01ae)) (q (w 0xb84007824b00fa 0xccc089407d8062 0x10440388c75033e 0x174c0268261151e) (w 0x1f43d2822d05c2 0x13600780310496 0x2f5c09585fb02fd 0x8b403e804d0fba))))))) (q (q (q (q (q (q (w 0x2462026c03105c2 0x1c63ee84ed03a6 0x4a03ec1370595 0x1f44b38199025a) (w 0x92c04781e500e2 0xc40be82e1001e 0x87c0cf4013809a 0x259c096814f04e6)) (q (w 0x1f4170824b03c2 0x4c026803103ca 0xb04073800c80e3 0x26e427e83c302a6) (w 0x1c430d842100de 0x3c125804d0026 0x2b2006c03105c2 0xc4007861b09fa))) (q (q (w 0x179c01487328027 0xa94020845f0053 0x15942a38402809b 0x17540d981830052) (w 0x134208840d063a 0xaac10b82a50c2a 0x37dc15189670086 0x1d470680cb0072)) (q (w 0x31c00785eb0f4a 0xb84125800d04da 0x4c022803102fa 0x4ac0e740138082) (w 0x4c1aa814f00b6 0x340e185eb04da 0x36125803105c2 0x14463881dd1511)))) (q (q (q (w 0x9b41aa8111062e 0x3c2e980171486 0x3406080450496 0x141c19e40138386) (w 0x2a240248a448053 0x12c088403184d2 0xf5c0bd8c0d0212 0x88402180310ba6)) (q (w 0x2514125801704ca 0x4c007800d0052 0x25143f6872d19ca 0x3c00982cd0052) (w 0x30402280030042 0x2e9425e4013801a 0xc7422f841101c2 0x1cb415284f51382))) (q (q (w 0x843f682950dd6 0x92c00785d309b2 0x114001803d0166 0xcf2014c00d0182) (w 0x13bc659822102c2 0xa4166854d02f6 0x3c2e980170296 0x3406080450496)) (q (w 0xb7403940298026 0x3400b8c7106a2 0x2e1c0484017801e 0xc5c3c683bf05de) (w 0x317c207878f002e 0xa421789450156 0x92c006800f0ba6 0x2cbc17f40138026))))) (q (q (q (q (w 0x155423e818d0c4a 0x3c00680030026 0xe6c1cc400d80f2 0x7b42c88942801f) (w 0x114031881f001a 0x3425840138022 0x1ffc098805c802f 0x264c4c540138026)) (q (w 0x342c5402989b6 0xe604084c48063 0x10e28e806d0a35 0x12619784630891) (w 0x2022025c15f0205 0x15dc0f5874117de 0x21d40a38330809b 0x29b4064820e80a3))) (q (q (w 0x7ac3a087450d8a 0x126400681ed00a2 0x14601380410042 0x1040288461100d) (w 0x12ec21b4051804e 0xc020405d8bb6 0x14601c805080db 0x114031809f103d)) (q (w 0x37f2037c61f0022 0x1bc21981a1161a 0x7c366802700c6 0x340f68011008a) (w 0x10417e8229100e 0x9c12a800d03da 0x1be008804500c6 0x6bc21a8aa30ffd)))) (q (q (q (w 0xc4038c06f0c3e 0x1d600f8b2080e7 0x23e01e800d03da 0x840228389085e) (w 0x23c21781b08123 0x1bc038802100e6 0x222008c011008a 0x48c10980530a9e)) (q (w 0x197c27284e7020e 0x1d9407b80f90482 0xfa41bd8bad088e 0x1a4439a87150e66) (w 0x340f6894f0e5a 0x44015882108ca 0x186c4128045007a 0x2cbc01880030082))) (q (q (w 0x2f3402240318ffe 0x7b400180410c36 0xcec1584053801a 0x1dc23184670a16) (w 0x1d14020871514da 0x2b9c19884a90e86 0x14c010862505a6 0x55c43f886107aa)) (q (w 0x340f68b2f0eea 0x4444c880d0022 0x1264026880480a7 0x1be00680210022) (w 0x11f440282530099 0x84048806f0082 0x14c0188011001a 0xfa428287808063)))))) (q (q (q (q (q (w 0xc0208809100a 0x340f680530062 0xf5402584d28063 0x21744fb81f50646) (w 0x6542b185470106 0x1c443998a8d09b6 0x119400f894f0dc2 0x10430d8045007a)) (q (w 0x14c00681ed0006 0xac201ec031165e 0x145c58a80f701ea 0x15dc42e8b0f0ace) (w 0x1e0470b801a8097 0x28c438a85630096 0x1d043a18a8d1336 0x12a40208b0715ce))) (q (q (w 0x2cbc01e80210c4a 0x90402980110062 0x440cb800d03da 0xcfc1f486ee8037) (w 0x90406f880c8063 0x340f680270082 0x2a6c0c5403d8036 0x23ac10386771312)) (q (w 0x136c14986570dc2 0x186c00b87650a76 0x8444de82590452 0x7b40d08241024a) (w 0x4401e802b001a 0x6c013804108c2 0x2172025c063008a 0x684120804b02b6)))) (q (q (q (w 0x104230800d03da 0xcc2025c01b004e 0x55c0ef802101b6 0xac00681ed0096) (w 0x1042308011007a 0x1bba01ec01b004e 0x216c438833f1626 0x68401e886d161a)) (q (w 0x7b400d8241004e 0x20401b401b801a 0x4c00d40378036 0x47409c85a4807b) (w 0x704382868b0d22 0x20c0c28187073e 0x1bdc38887350e5a 0x4842a38465010a))) (q (q (w 0x7c46284db153e 0x1d9400180410482 0xae401e838910ca 0x216c2178037008a) (w 0x6c008800d03da 0x15dc0da8806803f 0x44010803910ea 0x176a01bc03d0036)) (q (w 0x10cc45b8b5500ca 0x17410c404b81a6 0x12c4034017802e 0x13600d803d006e) (w 0x1140768117084d 0xc02080110102 0x7c026801b0096 0x440cb8037007a))))) (q (q (q (q (w 0x88401c850c803f 0x7c00d8011101a 0x884025850c806f 0x7c406801b0022) (w 0x7e00f8871006e 0x34028861b002d 0x6c1fa80270022 0x3600f8063008a)) (q (w 0x84146857702e5 0xac5aa804b0926 0x1184008800d0866 0x7c1fa80270082) (w 0x1e400d80130036 0x5ec47f8272801b 0x3440940118496 0x3e407a821a8027))) (q (q (w 0x343bf88551146 0x74416e81a8802f 0x117465680b08037 0x177a00fc15902aa) (w 0x762010c4eb19b2 0x16c0a74027801a 0xd54086835503ae 0xc170808d00aa)) (q (w 0x87c133402b8496 0x1fc170800303b6 0x4ac00a40378056 0x87c14d82a30d2e) (w 0x1ec01b8273033a 0xb8412580030056 0xae0598abe802b 0xde00682bf1055)))) (q (q (q (w 0x1ccc362822707f5 0x21dc15485e707c6 0xdc6108b5710aa 0x12ec30e88af1602) (w 0x342c780030082 0x13ac4d88cd4806f 0x7dc0f88203198e 0x163c0018137058a)) (q (w 0x18743f8855703fa 0x210201cc5571412 0xde0068013006e 0x20aa01dc03b01f5) (w 0x34457403d801a 0x4c15f8b56808b 0x12e006803d019a 0x111a026c00d1135))) (q (q (w 0x2845c585cf0ce6 0x722028cb0b07d2 0x1e0443340538576 0x2c042f387331336) (w 0x13445788850572 0xc0208039006e 0x10a413d4003801a 0xec41fe841b012e)) (q (w 0x574362899b125e 0x179c52587330e5a 0xda415c83e108e2 0x21dc0018229110a) (w 0x21da01bc00d115e 0x204a01cc00d0252 0x156125800d169e 0xe43038841059a))))))))) (q (q (q (q (q (q (q (w 0xc1148c950456 0xe6006887708e2 0x34457814910ed 0x24f400f801880b7) (w 0x44200fc94d01de 0x7a010c1090042 0xed403e893d04ee 0x33a200fc4910042)) (q (w 0xd1c08482a1009e 0x80449881d304a2 0x9dc14e404f89da 0x7c1da807d127a) (w 0x7e02784910042 0x24f412780d70e9d 0x3c4409884108ba 0x1042498bd11b5a))) (q (q (w 0xc11482d30932 0x3445788550552 0x16c396868b003e 0x8a424c80410926) (w 0xc45780370072 0xae44e6401f801a 0xf04229803f059a 0x1264020801f0ade)) (q (w 0xc11480390926 0xdc457887708e2 0x3443b401f801a 0xde00688848043) (w 0x219a01cc00d0871 0x34454403f801a 0x16e00688a2809f 0x26ca02ec00d0c4d)))) (q (q (q (w 0x345c94063801a 0x1be0068dac80cb 0x327a038c00d1a71 0x340c44073801a) (w 0x1ee006813e80f3 0x7203ec00d044d 0x3415f401d801a 0x206006836880ff)) (q (w 0x2e5a041c00d0151 0x34c137400d801a 0x22622e8040810b 0x212046c4550081) (w 0xa1a047cb4f0286 0x41408040238046 0x11e1f180468123 0x10204bc3710081))) (q (q (w 0x12cc020409f86ee 0x2a61ba8040814f 0x102055c4b70081 0x11f402040ad8902) (w 0x2c60878040815f 0x102059c1090081 0x11ec02040b58906 0x3060888040817b)) (q (w 0x102062c4570081 0x10f4263404188b6 0x32621e848e818f 0x812029c47700a5) (w 0x19c00540cb88ce 0x118c06540678c3a 0x16c29e804e8197 0x2fec12381c481a3))))) (q (q (q (q (w 0x111206ac6990d36 0x35634c80d506c6 0x6440668d070025 0x642b784dd0a02) (w 0x13437b85970b2a 0x8ac123801681af 0x34406b805a802f 0x3c40b180c281af)) (q (w 0x8fc115809b055e 0x35450883fb17f6 0xbe449986990d36 0x35c03683e900b6) (w 0x2042cb85950032 0x15142a184dd082a 0x1b4230805b01a2 0x134474803e8137))) (q (q (w 0x2d4a061c06d08c2 0xbac06a8d050dc2 0x87430a84cb0456 0x14ec061803700ce) (w 0x15142a184dd05f2 0x1b423083e30c3a 0x332061c61d171a 0x30c04d803700ce)) (q (w 0x26e02d807901a2 0x844da8083140d 0x1e429d861d0136 0xfbc0e2409b81a2) (w 0x9f45158035037a 0xd6120868d0d32 0xd4061c73f127d 0x30c115403585a6)))) (q (q (q (w 0x10fc65040d18452 0x1a3413e8a2b0a2a 0xbe4120803501a2 0xb4c2a2854309ba) (w 0x69201ac2290456 0x144c22480f701ea 0xa12068c5870b12 0x328206ac5cd0886)) (q (w 0xa1200bc447002e 0x37407b844b0b9a 0x144c0688467010e 0x12642c385890a2a) (w 0xd2068c6990d1a 0x148c0de804904f2 0x1c0434c827509ba 0x16c2a1854501a2))) (q (q (w 0x8a4169849905f2 0xa9414040358136 0x5c22f84410bfa 0x34401a851901aa) (w 0xbe429d868d0d32 0x16c2a2854309ba 0xb4c13a849900f2 0x8a4061809b0452)) (q (w 0x3411440178136 0x8cc18040358136 0x1a1406e82d702ba 0x17f40458087054a) (w 0x12617c845f08ce 0x30e0af815d0349 0x29b43218049005d 0x13455c87450e8e)))))) (q (q (q (q (q (w 0x150c29e82f90a76 0x126403c805b0a8a 0xfa017c09b0452 0x12624c89630792) (w 0x1241f8815f0075 0x1ac17c84450892 0x180c39f869906c2 0x2e201dc05b0932)) (q (w 0x6fc000824302ce 0x22c15286650d02 0x117c23385fd012a 0x1a2438085230076) (w 0xd8430187410e7e 0x137417c853b005e 0x126402d85450a86 0x1e400b809b0452))) (q (q (w 0x6440424001806a 0xfc5398037155a 0x334125804d005f 0x1d04518822b0026) (w 0x8a424c82d50c12 0x26c00b80350002 0x25fc51e80cc8003 0x102c5ec808d014e)) (q (w 0xcda00bc0af0862 0x16c026800d0066 0xd601b803f0067 0xee1148013002e) (w 0x1260468d830081 0xea01ac0350451 0x1e4010809b0002 0xb6c1a584448003)))) (q (q (q (w 0x197c65086d905b2 0x3ca01dc3e308c2 0x6ec0de89c9020e 0x1a34536827d007e) (w 0x1d141f383e5062a 0xb4c15385670e7e 0xec13a8c790e12 0xbe402d8229001a)) (q (w 0x26c00085430482 0xee02d84dd0a8a 0x1ae05580a70031 0x9f40dd81bd0039) (w 0x197c274868d07ce 0xb4c15387410e7e 0x614156407994ea 0xbe406e801d010e))) (q (q (w 0x13740068078810b 0x8a425184a500b6 0x404d82410076 0x12641f189208077) (w 0xdfc1838a0080f3 0x37435984dd1206 0x6fc0b489f08157 0xb5406e867d0156)) (q (w 0x1bdc32f870300f2 0x128c25284dd0d36 0x16c026800d1242 0x197c3a080570452) (w 0x402d854509ba 0x26c114804d0076 0x134017801280f3 0x92c04d8229001a))))) (q (q (q (q (w 0x1d04518803b0456 0x26c114804d00ae 0x332017c0cd00b6 0xdc01782cd00aa) (w 0x8ac000807907c2 0xd7c481402f8076 0x1a434080fd037e 0x1b143808add0116)) (q (w 0x128c30187410e7e 0x12645b740558b0e 0x1b1409386e101fe 0x2b7405b82b71266) (w 0x3740348671035a 0x15406180a5013a 0x90c12282d705aa 0x8a402d85cd05f2))) (q (q (w 0x15e02b804c80ab 0xff4239802307fd 0x15c3a086c504ae 0x150c02a8243048a) (w 0x16c04d82290a8a 0xbc2e6803b0002 0x126425c86028003 0x60401240238b9a)) (q (w 0x332012c61d0016 0x37aa00ac22b002a 0x2d5a017c0370102 0xda01dca3d1c1e) (w 0xc6040803f0062 0x10202ac07f16ad 0x25c04640578166 0x1fe05980c480f3)))) (q (q (q (w 0x22e29388bb13dd 0x26e04f84eb0a61 0x2cc04d89310181 0x276054808c8137) (w 0x2ae0c8863d0099 0x2de5ec8c750a6d 0x4ac2088bd90081 0x20453d40c18266)) (q (w 0x34601f804f00b6 0x13c11580810531 0x13f406840d5807e 0x8da068c05d0452) (w 0xcc438a8a6d08c6 0xf5403b87430e8a 0xdc11582d315ce 0xc6c17c803f009e))) (q (q (w 0x4cc095841117b2 0x14ec46581190182 0x8a414f84c90bea 0x35203bc0d100ba) (w 0x8a4068807708be 0x26c05883c080ef 0x25e04b80410137 0xb5c16a816b0371)) (q (w 0x136c4e883dd0062 0x20401f804d133e 0x25c114803707d2 0xd42ab85fd19ce) (w 0xc34026403180ee 0xfa4066824b15a6 0x26e4057803f006e 0xc601880350452))))))) (q (q (q (q (q (q (w 0x236c2d981b303a9 0x27c07280bb09da 0x104420580490072 0x17cc0f881fb016e) (w 0x17f44d680c1058a 0xc403b87f10aae 0x2c7a01ac035015e 0x8ac12082d300c6)) (q (w 0x8a401a8031006e 0xc400b80128063 0x441f5810a802f 0x34c1df8317018e) (w 0x3345488b57116e 0x5c01880130862 0x2a44275803a8023 0xc40088013019a))) (q (q (w 0x1d044ee82708023 0x31c49f84db02b2 0x2d540268335077e 0x4c21888b701a6) (w 0xc400b822b019a 0x30a008c2290022 0x25742bd85791536 0x68c3668a6f08c6)) (q (w 0x1e0419f84db049a 0x20402683e907aa 0xbe401f8037009e 0x12c0088ce300da) (w 0xdf422240178022 0xe7c2d780cb040a 0x1a6c38886f705ea 0xc626d85cf0ce6)))) (q (q (q (w 0x294109834312dd 0xc42a48283010e 0x3dc57a40318316 0x1a6c37b8030806b) (w 0x712018c4db07d2 0x64c0378341162a 0xc416780eb0af6 0x23ac5d680351536)) (q (w 0x1bdc38886730d1e 0x1a6c2e7865f0cae 0x15401b808107d2 0xbe4027803d0026) (w 0x8ac153824100da 0x13426d8011002e 0x1c0434031819a 0x161406e82f50f0a))) (q (q (w 0x46425380350086 0x1b84347870311d6 0x197c32b85610d9a 0x20c1f48a070d36) (w 0x402d8493006e 0xc0058067136a 0x136c06680310c3a 0xbe41158241009a)) (q (w 0x1e008806d002e 0x1112005c3e308d1 0x2ac2008c4ab074e 0x82200bc3e308da) (w 0xf4401f4031830e 0x8402d822905da 0x2c4201cc04f000e 0x168405a80ad19ce))))) (q (q (q (q (w 0x8a42bb804c8077 0x82c0424049809e 0x2a6c4b4827d162a 0x1a3438a83e507ce) (w 0x197c54686891462 0xa9c3a0873f0e86 0x136c1698a750482 0x1be05680788097)) (q (w 0x339c01c805d1621 0x1dc05a807e80ef 0x1294025822b00de 0x8a424984990946) (w 0x1c010804f0072 0xea025c04d0092 0xfa01dc03900ba 0x1aac38a8a6d039a))) (q (q (w 0x29d43a087430e8a 0x13c114803b0456 0x12c02480070042 0x46c18380048077) (w 0x2c5454d816b0022 0x25a44b88401088a 0x28c41a286990e2a 0x8c0518a8d0d8a)) (q (w 0x25cc3a0873f0e86 0xec23083e30c06 0xe428882290096 0x1c010804f05f2) (w 0x2fea002c04d0092 0x4634c83fd0132 0x4f201cc4cd007d 0xbc428d834102da)))) (q (q (q (w 0x266c3808b171792 0x2843a0873f0d8a 0xbc308833713a2 0xee17c80370102) (w 0x10b419a8ca3007d 0x8fc047404981a6 0x12424980a71242 0x8401d80cd0026)) (q (w 0x283c02d80070002 0xee114800d009a 0x1d145468a6d03d1 0x1242498ab90e82) (w 0xf9c01780cd0026 0x4010803b0b9a 0x34026805b000e 0x6dc00e402f8452))) (q (q (w 0x133c190809302da 0xfec18782f1045e 0x1b143808a6d162e 0x1cfc3a280470146) (w 0x248447e80230e82 0xbe4026800d1576 0x11841f1849900b6 0x8a400280010b4e)) (q (w 0x360038021005e 0x461f189330021 0x15a011ca6d045d 0x6403080a9016a) (w 0xa7415082df0396 0xbe08a824b19ce 0x26c01780ad012d 0x2a34292402f8aae)))))) (q (q (q (q (q (w 0xf9c2c6868f003a 0x56c2b38a2b07ca 0x234044845f01e2 0x1ec0268b1d09b6) (w 0x1294069842d007e 0x90424980810946 0xb4c00380210026 0x34066802f0456)) (q (w 0x13d200ec229000a 0xf3c5b784f90062 0x2a34536803f00f6 0x181c26d87410e8a) (w 0x8ac169801d009a 0x8a401080cd005e 0x169c00385e105f2 0x160068511000a))) (q (q (w 0x42006c0910449 0xfec19081e30282 0x24cc4ab893307c6 0x1b8417d84d08023) (w 0x126425686070022 0x4200ec27508c2 0x7439f87450046 0x46230849904ea)) (q (w 0x90439f80630d35 0xbe4008822b127e 0x1401083e30452 0x5c0214005800e) (w 0x1a3c38186c1006a 0xf8c17c80730e36 0x122c16340118482 0x2a00bc32507aa)))) (q (q (q (w 0x2e2a483270566 0x24cc1fe82570d35 0x136c010846107c6 0x14003806d009a) (w 0xf5400b84d6803b 0x7435486e1007e 0x84230804f0016 0x134002806d000e)) (q (w 0x4410a811e8017 0x8ac13d8241054e 0x9425380510012 0xbe403380370102) (w 0x13426d846107c6 0x2c001805b0002 0x74370822f0d9a 0x1c010800500da))) (q (q (w 0x2c400c4005819a 0x26a003c09d018a 0x112004c0b315aa 0x90400a400b800a) (w 0x16c00080388023 0x27043998a8d003e 0x14022802108e2 0x97c02c84f48003)) (q (w 0x1ccc2018a8d0d8a 0x8415c88c500fa 0x114000804f0a8e 0x79c27b4001800a) (w 0x25a00ac5530bca 0x1c200bc0bd0ab2 0x1406c4019800a 0x7e0028026803b))))) (q (q (q (q (w 0x32002c0050191 0x1c020809f0152 0x1a8c14e8061026e 0x92c00b8009003a) (w 0x102c567822a800f 0x1ac01e81c312fe 0x8a403284310016 0x265ab8a3d077e)) (q (w 0x17c0078cb900b5 0x5e458e80050156 0x9c459b80bf0496 0x56407489a5169e) (w 0xefc00480c7029a 0x2d5c2188a3d00ca 0x4009822901a6 0xb340034005819a))) (q (q (w 0x1e0668607072a 0x8e40b286650171 0x25403485cd07da 0x251c00a89c712da) (w 0x2a34344899b1462 0x6c00387410e7e 0xb403a80530456 0x242c2b782b9007a)) (q (w 0xfc19f808b0066 0x33400083f509b6 0x13411482f90016 0x160028081006e) (w 0x4c02a86a5006d 0xac008803d0e66 0x1e0008a0f0016 0x14001806d019a)))) (q (q (w 0x4a002c0190007 0x4002803d00aa 0x8ac12080288003 0x14036803707d2) (w 0xc027804d0002 0x1c03640018016 0x33c1554007800a 0xb84125826d003e)) (w 0x1c00980010006 0xcd000a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2307234 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4017 u12 12) u27 27),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1105,(R Z2142 u58 58),Z3231⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4127,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1452 u61 61),Z2363,Z3524⟩,⟨Z607,(R (R u32 Z1611 32) u64 64),(R (R Z2616 u52 52) u59 59),Z3803⟩,⟨Z840,(R u6 Z1918 6),Z2817,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4038 u20 20),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1150 71),(R Z2196 u59 59),Z3301⟩,⟨⟨(R u1 Z382 1),Z4158,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1479 u125 125),(R u48 Z2389 48),Z3641⟩,⟨(R u6 Z650 6),(R u50 Z1701 50),(R Z2724 u61 61),Z3839⟩,⟨(R Z950 u115 115),(R u7 Z1962 7),(R Z2855 u115 115),Z3952⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4074 u27 27) u60 60),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u57 (R u26 Z1223 26) 57),Z2285,Z3337⟩,⟨(R Z468 u90 90),Z1516,(R Z2429 u112 112),Z3707⟩,⟨(R u7 Z700 7),Z1760,(R u50 Z2758 50),Z3883⟩,⟨(R Z1027 u5 5),(R u71 Z2003 71),Z2908,Z3975⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z4107 u100 100) u115 115),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u26 Z1286 26),(R u48 Z2330 48),Z3388⟩,⟨Z557,Z1573,(R u57 (R u50 Z2497 50) 57),Z3759⟩,⟨(R (R Z789 u96 96) u112 112),Z1866,Z2793,Z3911⟩,⟨(R u6 Z1067 6),(R u57 Z2067 57),Z3158,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4022 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1118 7),Z2161,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4131,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1456,(R Z2376 u112 112),Z3566⟩,⟨Z616,(R u1 Z1656 1),(R (R (R Z2694 u100 100) u114 114) u115 115),Z3810⟩,⟨Z872,(R u70 Z1935 70),Z2821,Z3938⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4044 u20 20),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1156 71),(R (R Z2219 u105 105) u123 123),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u65 Z399 65),(R Z4162 u60 60),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1485 32),Z2394,Z3653⟩,⟨(R u70 Z664 70),Z1715,Z2733,Z3866⟩,⟨Z996,(R u7 Z1973 7),(R (R Z2880 u52 52) u64 64),Z3958⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4079,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1235 57),(R Z2300 u61 61),Z3352⟩,⟨(R (R Z495 u12 12) u27 27),(R (R Z1530 u90 90) u96 96),(R Z2433 u112 112),Z3713⟩,⟨(R u71 Z717 71),Z1783,(R u50 Z2765 50),Z3896⟩,⟨Z1037,(R u48 Z2016 48),(R u57 Z2926 57),(R Z3979 u12 12)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4111 u100 100),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1365,Z2334,Z3427⟩,⟨(R Z576 u92 92),Z1579,(R u57 Z2505 57),Z3763⟩,⟨(R u1 Z804 1),(R Z1876 u5 5),(R Z2802 u114 114),Z3917⟩,⟨(R u6 Z1076 6),(R u57 Z2076 57),(R (R Z3182 u61 61) u64 64),(R Z4004 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4028 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1127 7),(R (R Z2168 u105 105) u122 122),Z3257⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4137 u60 60),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1462,(R Z2381 u112 112),Z3596⟩,⟨Z625,(R u65 Z1673 65),Z2700,Z3827⟩,⟨Z898,(R u70 Z1944 70),Z2835,Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4063 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u32 Z1178 32),Z2253,Z3320⟩,⟨⟨(R Z417 u105 105),(R Z4166 u60 60),(R Z417 u105 105),(R Z417 u105 105)⟩,Z1490,Z2401,Z3661⟩,⟨(R u70 Z674 70),(R Z1744 u114 114),(R Z2747 u125 125),Z3875⟩,⟨(R Z1002 u92 92),(R u7 Z1978 7),Z2886,Z3962⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4085,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1260 121),Z2311,Z3375⟩,⟨Z507,(R u32 Z1537 32),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3721⟩,⟨(R u71 Z726 71),Z1800,(R u50 Z2770 50),Z3901⟩,⟨Z1045,Z2023,(R u121 Z2943 121),(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4117 u115 115),(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1373 u92 92) u123 123),(R u48 Z2341 48),Z3446⟩,⟨Z580,(R Z1584 u96 96),(R u50 Z2548 50),Z3780⟩,⟨(R u65 Z821 65),Z1886,Z2807,Z3921⟩,⟨(R u70 Z1091 70),(R u57 Z2083 57),Z3200,Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4033 u20 20) u27 27),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1142 71),(R (R Z2191 u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z373 1),(R Z4154 u115 115),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1471,(R u48 Z2385 48),Z3620⟩,⟨Z633,(R u65 Z1685 65),Z2710,Z3831⟩,⟨Z926,(R u70 Z1950 70),Z2846,(R Z3946 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4068 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1196,(R (R Z2274 u100 100) u112 112),Z3328⟩,⟨(R Z443 u12 12),(R u32 (R u26 Z1494 26) 32),Z2422,Z3670⟩,⟨Z686,Z1749,(R Z2752 u125 125),Z3879⟩,⟨Z1013,(R u71 Z1997 71),Z2897,Z3971⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4089,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u26 Z1274 26),(R Z2326 u125 125),Z3382⟩,⟨Z519,Z1549,Z2488,Z3737⟩,⟨(R u71 Z732 71),(R (R Z1825 u44 44) u52 52),Z2782,(R Z3905 u20 20)⟩,⟨(R Z1055 u69 69),Z2040,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z3992 u100 100)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4121,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1436,Z2348,Z3505⟩,⟨Z599,(R u32 (R u28 Z1592 28) 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3787⟩,⟨(R u65 Z832 65),(R Z1900 u69 69),Z2812,Z3930⟩,⟨(R u70 Z1099 70),Z2126,(R (R Z3207 u122 122) u125 125),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4018 u12 12),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1110,(R (R Z2143 u44 44) u58 58),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z315,Z4128,Z315,Z315⟩,(R Z1453 u61 61),Z2365,Z3530⟩,⟨Z610,(R u1 Z1644 1),(R (R Z2618 u52 52) u59 59),Z3805⟩,⟨Z845,(R u6 Z1921 6),Z2818,Z3935⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4039 u20 20),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1152 71),Z2203,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u1 Z385 1),(R Z4159 u60 60),(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1480 u125 125),(R u48 Z2390 48),Z3644⟩,⟨(R u6 Z651 6),(R u50 Z1705 50),(R Z2726 u61 61),Z3840⟩,⟨Z981,(R u7 Z1965 7),(R Z2857 u115 115),(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4075 u27 27),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u57 (R u26 Z1225 26) 57),Z2294,Z3339⟩,⟨(R Z472 u90 90),Z1517,(R Z2430 u112 112),Z3708⟩,⟨(R u7 Z701 7),Z1763,(R u50 Z2759 50),Z3884⟩,⟨Z1032,(R u71 Z2004 71),Z2909,Z3976⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4108 u100 100),(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R u26 Z1294 26) u58 58),(R u48 Z2331 48),Z3390⟩,⟨Z562,Z1575,(R u57 Z2499 57),Z3760⟩,⟨Z792,Z1869,Z2794,Z3912⟩,⟨(R u6 Z1071 6),(R u57 Z2070 57),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4023 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1122 7),(R (R Z2164 u105 105) u122 122),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4134 u115 115),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1457,(R Z2377 u112 112),Z3589⟩,⟨Z618,(R u1 Z1659 1),(R (R Z2695 u114 114) u115 115),Z3817⟩,⟨(R (R Z895 u90 90) u114 114),(R u70 Z1938 70),Z2823,Z3939⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4045 u20 20) u60 60),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1158,(R (R Z2220 u105 105) u123 123),Z3317⟩,⟨⟨(R u65 Z402 65),Z4163,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u26 Z1486 26),Z2396,Z3654⟩,⟨(R u70 Z667 70),Z1724,Z2738,Z3868⟩,⟨(R Z998 u92 92),(R u7 Z1974 7),(R (R Z2881 u52 52) u64 64),Z3959⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4080,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u121 Z1255 121),(R Z2302 u61 61),Z3353⟩,⟨Z503,(R (R Z1533 u90 90) u96 96),(R u48 Z2437 48),Z3716⟩,⟨(R u71 Z720 71),(R (R Z1795 u100 100) u115 115),(R u50 Z2766 50),Z3897⟩,⟨Z1039,Z2017,(R u57 Z2927 57),(R Z3980 u12 12)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4112 u100 100),(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1370 u92 92) u123 123),Z2335,Z3441⟩,⟨(R Z577 u92 92),(R Z1581 u96 96),(R u121 Z2531 121),Z3775⟩,⟨(R u1 Z806 1),Z1880,(R Z2804 u114 114),Z3918⟩,⟨Z1079,(R u57 Z2078 57),(R (R Z3184 u58 58) u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4029 u12 12) u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1129 7),(R Z2169 u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4138,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1465,Z2382,Z3613⟩,⟨(R Z627 u69 69),(R u65 Z1676 65),Z2703,Z3828⟩,⟨Z911,(R u70 Z1946 70),Z2836,(R Z3943 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4065 u27 27) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1186 u20 20),Z2259,Z3321⟩,⟨⟨Z421,Z4167,Z421,Z421⟩,Z1491,Z2419,Z3663⟩,⟨(R u70 Z676 70),(R (R Z1745 u100 100) u114 114),(R Z2748 u125 125),Z3876⟩,⟨(R Z1003 u92 92),(R u71 Z1988 71),Z2890,(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4086,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1261 121),Z2317,Z3376⟩,⟨Z510,(R u32 Z1538 32),(R (R u48 Z2459 48) u64 64),Z3722⟩,⟨(R u71 Z727 71),(R (R Z1820 u44 44) u52 52),(R u50 Z2771 50),Z3902⟩,⟨Z1048,(R u48 Z2025 48),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z3987⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4118,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1374 u123 123),(R u48 Z2342 48),Z3454⟩,⟨Z583,(R Z1585 u96 96),(R u50 Z2560 50),Z3782⟩,⟨(R u65 Z824 65),Z1889,Z2808,Z3922⟩,⟨(R u70 Z1093 70),Z2086,Z3204,(R Z4009 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4034 u20 20),Z35,Z35⟩,(R u71 Z1144 71),(R (R Z2193 u44 44) u59 59),Z3291⟩,⟨⟨(R u1 Z376 1),(R (R Z4155 u60 60) u115 115),(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1476 u125 125),(R u48 Z2386 48),Z3623⟩,⟨(R u6 Z638 6),(R Z1687 u105 105),(R Z2721 u61 61),Z3833⟩,⟨Z929,(R u70 Z1951 70),Z2847,(R Z3949 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4071 u27 27) u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1202,(R (R Z2275 u100 100) u112 112),Z3331⟩,⟨Z451,(R u32 Z1497 32),Z2424,Z3690⟩,⟨(R u7 Z688 7),Z1751,Z2753,Z3880⟩,⟨Z1019,(R u71 Z1999 71),Z2902,Z3972⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4102 u100 100),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u26 Z1277 26),(R (R Z2327 u105 105) u125 125),Z3384⟩,⟨Z521,Z1550,(R u57 (R u50 Z2490 50) 57),Z3739⟩,⟨Z739,Z1852,Z2783,(R Z3906 u20 20)⟩,⟨Z1057,(R (R Z2059 u100 100) u112 112),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3993⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4122,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1449,Z2360,Z3517⟩,⟨(R Z601 u5 5),(R u32 (R u28 Z1593 28) 32),(R (R u50 Z2566 50) u58 58),Z3789⟩,⟨(R u65 Z834 65),(R Z1901 u69 69),Z2813,Z3931⟩,⟨(R u70 Z1100 70),(R (R Z2138 u44 44) u58 58),(R Z3208 u125 125),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4020 u12 12) u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1113 7),Z2154,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4129 u60 60),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1454 u61 61),Z2372,Z3550⟩,⟨Z612,(R u1 Z1647 1),(R (R Z2619 u52 52) u59 59),Z3806⟩,⟨(R u50 (R u26 Z854 26) 50),(R u6 Z1923 6),Z2819,Z3936⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4042 u20 20) u115 115),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1153 71),Z2205,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u1 Z386 1),Z4160,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1481,(R u48 Z2392 48),Z3651⟩,⟨(R u6 Z653 6),(R u50 Z1707 50),Z2729,Z3854⟩,⟨Z987,(R u7 Z1967 7),(R Z2858 u115 115),(R Z3956 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4076 u27 27),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u57 (R u26 Z1226 26) 57),(R Z2297 u61 61),Z3341⟩,⟨(R Z473 u90 90),(R (R Z1528 u90 90) u96 96),(R Z2431 u112 112),Z3710⟩,⟨(R u7 Z706 7),Z1768,(R u50 Z2760 50),Z3885⟩,⟨Z1034,Z2005,Z2910,Z3977⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4109 u100 100),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1360,(R u48 Z2332 48),Z3417⟩,⟨Z568,Z1576,(R u57 Z2502 57),Z3761⟩,⟨(R u1 Z795 1),(R Z1874 u5 5),(R Z2800 u114 114),(R Z3915 u100 100)⟩,⟨(R u6 Z1073 6),(R u57 Z2072 57),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4026 u12 12) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1124 7),(R (R Z2166 u105 105) u122 122),Z3245⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4135,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1459,(R Z2378 u112 112),Z3591⟩,⟨Z619,Z1661,(R (R (R Z2696 u100 100) u114 114) u115 115),Z3823⟩,⟨(R (R Z896 u90 90) u114 114),(R u70 Z1940 70),Z2824,Z3940⟩⟩,⟨⟨⟨Z88,(R Z4046 u20 20),Z88,Z88⟩,Z1163,(R (R Z2222 u105 105) u123 123),Z3318⟩,⟨⟨(R u65 Z405 65),Z4164,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u26 Z1487 26),Z2398,Z3656⟩,⟨(R u70 Z668 70),(R (R Z1742 u100 100) u114 114),Z2739,Z3873⟩,⟨Z1000,(R u7 Z1976 7),(R (R Z2884 u52 52) u64 64),Z3960⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4081,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1257 121),Z2304,Z3372⟩,⟨Z504,Z1534,(R u48 Z2444 48),Z3718⟩,⟨(R u71 Z721 71),(R (R Z1796 u100 100) u115 115),Z2767,Z3898⟩,⟨Z1041,(R u48 Z2019 48),(R u57 Z2928 57),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4113,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1371 u92 92) u123 123),Z2336,Z3443⟩,⟨(R Z578 u92 92),(R Z1582 u96 96),(R u121 Z2532 121),Z3776⟩,⟨(R u1 Z809 1),Z1881,(R Z2805 u114 114),Z3919⟩,⟨(R u70 Z1086 70),(R u57 Z2080 57),Z3198,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4030 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1130 7),Z2170,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z368,Z4139,Z368,Z368⟩,Z1466,(R u48 Z2383 48),Z3615⟩,⟨(R Z628 u69 69),(R u65 Z1679 65),Z2704,Z3829⟩,⟨(R (R Z919 u20 20) u27 27),(R u70 Z1947 70),Z2840,(R Z3944 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4066 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1190,Z2265,Z3323⟩,⟨(R u26 Z431 26),(R u32 (R u26 Z1492 26) 32),Z2420,Z3665⟩,⟨(R u70 Z677 70),Z1746,(R Z2750 u125 125),Z3877⟩,⟨Z1004,(R u71 Z1993 71),Z2894,(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4087 u60 60),(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1263 u90 90),(R (R Z2323 u105 105) u125 125),Z3378⟩,⟨Z512,(R u32 Z1543 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3733⟩,⟨(R u71 Z729 71),(R (R Z1823 u44 44) u52 52),Z2777,(R Z3903 u12 12)⟩,⟨(R Z1051 u69 69),(R u48 Z2028 48),Z3095,Z3988⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4119,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1428,(R u48 Z2343 48),Z3500⟩,⟨Z590,(R u32 Z1589 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3784⟩,⟨(R u65 Z828 65),Z1892,Z2810,(R Z3927 u115 115)⟩,⟨(R u70 Z1095 70),Z2117,(R (R Z3205 u122 122) u125 125),(R Z4010 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z4036 u20 20) u100 100),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1146 71),(R (R Z2194 u44 44) u59 59),Z3292⟩,⟨⟨(R u1 Z377 1),(R Z4156 u115 115),(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1477 u125 125),(R u48 Z2387 48),Z3632⟩,⟨(R u6 Z642 6),Z1693,(R Z2722 u61 61),Z3835⟩,⟨Z935,Z1952,(R Z2853 u115 115),(R Z3950 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4072 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1213 u96 96),Z2276,Z3333⟩,⟨Z454,(R u26 Z1499 26),Z2425,Z3696⟩,⟨(R u7 Z691 7),Z1752,(R u50 Z2754 50),Z3881⟩,⟨Z1022,(R u71 Z2000 71),Z2903,(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4103 u100 100),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u28 (R u26 Z1280 26) 28),(R (R Z2328 u105 105) u125 125),Z3385⟩,⟨Z522,Z1571,(R u57 (R u50 Z2493 50) 57),Z3756⟩,⟨(R u48 (R u32 Z749 32) 48),Z1860,Z2787,(R Z3909 u27 27)⟩,⟨(R u6 Z1060 6),(R (R Z2062 u100 100) u112 112),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3994⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4123,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1450 u61 61),Z2361,Z3519⟩,⟨(R Z602 u5 5),(R u32 Z1595 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3791⟩,⟨(R u65 Z835 65),(R u6 Z1912 6),Z2814,Z3932⟩,⟨(R u70 Z1102 70),(R (R Z2140 u44 44) u58 58),(R (R Z3209 u122 122) u125 125),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4021 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1116 7),Z2156,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4130,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1455,Z2374,Z3564⟩,⟨Z613,(R u1 Z1653 1),Z2691,Z3808⟩,⟨(R u50 (R u26 Z863 26) 50),(R u6 Z1925 6),Z2820,Z3937⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4043 u20 20),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1155 71),(R (R Z2217 u105 105) u123 123),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u65 Z396 65),Z4161,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 (R u26 Z1482 26) 32),Z2393,Z3652⟩,⟨Z656,(R u50 Z1710 50),Z2732,Z3861⟩,⟨Z993,(R u7 Z1971 7),Z2859,Z3957⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4078 u100 100),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1234 57),(R Z2299 u61 61),Z3351⟩,⟨Z474,(R (R Z1529 u90 90) u96 96),(R Z2432 u112 112),Z3712⟩,⟨(R u71 Z714 71),Z1769,(R u50 Z2764 50),Z3886⟩,⟨Z1035,Z2011,Z2911,Z3978⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z4110 u60 60) u100 100),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1362,(R u48 Z2333 48),Z3424⟩,⟨(R Z574 u92 92),Z1578,(R u57 Z2503 57),Z3762⟩,⟨(R u1 Z798 1),(R Z1875 u5 5),(R Z2801 u114 114),(R Z3916 u100 100)⟩,⟨(R u6 Z1074 6),(R u57 Z2074 57),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4003 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4027 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1126 7),(R (R Z2167 u105 105) u122 122),Z3247⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4136,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1460,(R Z2379 u112 112),Z3593⟩,⟨Z622,(R u65 Z1670 65),(R (R (R Z2697 u100 100) u114 114) u115 115),Z3826⟩,⟨(R (R Z897 u90 90) u114 114),(R u70 Z1941 70),Z2834,Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4047 u20 20),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u32 Z1172 32),Z2252,Z3319⟩,⟨⟨(R u65 Z411 65),(R Z4165 u60 60),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u26 Z1488 26),Z2399,Z3658⟩,⟨(R u70 Z670 70),(R (R Z1743 u100 100) u114 114),Z2745,Z3874⟩,⟨(R Z1001 u92 92),(R u7 Z1977 7),(R (R Z2885 u52 52) u64 64),Z3961⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4084 u115 115),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1258 121),Z2306,Z3373⟩,⟨Z506,(R u32 Z1536 32),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3719⟩,⟨(R u71 Z723 71),(R (R Z1797 u100 100) u115 115),Z2768,Z3900⟩,⟨Z1043,(R u48 Z2022 48),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4114,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1372 u92 92) u123 123),(R u48 Z2340 48),Z3445⟩,⟨(R Z579 u92 92),(R Z1583 u96 96),(R (R Z2537 u114 114) u115 115),Z3778⟩,⟨(R u1 Z811 1),Z1883,Z2806,Z3920⟩,⟨(R u70 Z1089 70),(R u57 Z2081 57),Z3199,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4031 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1139 71),Z2181,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u1 Z370 1),(R Z4153 u115 115),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1468,(R u48 Z2384 48),Z3619⟩,⟨(R Z631 u69 69),(R u65 Z1682 65),Z2707,Z3830⟩,⟨Z925,(R u70 Z1949 70),Z2841,(R Z3945 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4067 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1193,(R (R Z2271 u100 100) u112 112),Z3327⟩,⟨(R u26 Z440 26),(R u32 (R u26 Z1493 26) 32),Z2421,Z3666⟩,⟨(R u70 Z679 70),Z1748,(R Z2751 u125 125),Z3878⟩,⟨Z1008,(R u71 Z1994 71),Z2896,Z3970⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4088,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u28 (R u26 Z1272 26) 28),(R (R Z2325 u105 105) u125 125),Z3380⟩,⟨Z516,(R u32 Z1544 32),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3735⟩,⟨(R u71 Z730 71),(R (R Z1824 u44 44) u52 52),Z2781,(R Z3904 u12 12)⟩,⟨(R Z1053 u69 69),Z2034,(R (R Z3099 u122 122) u123 123),(R Z3991 u100 100)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4120 u60 60),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1430,(R u48 Z2345 48),Z3501⟩,⟨Z596,(R u32 Z1590 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3786⟩,⟨(R u65 Z830 65),Z1895,Z2811,(R Z3928 u115 115)⟩,⟨(R u70 Z1097 70),Z2124,(R (R Z3206 u122 122) u125 125),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4037 u20 20),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1148 71),(R (R Z2195 u44 44) u59 59),Z3295⟩,⟨⟨(R u1 Z379 1),(R Z4157 u115 115),(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1478 u125 125),(R u48 Z2388 48),Z3633⟩,⟨(R u6 Z644 6),(R u50 Z1696 50),Z2723,Z3837⟩,⟨(R Z947 u115 115),Z1958,(R Z2854 u115 115),Z3951⟩⟩,⟨⟨⟨Z141,(R Z4073 u27 27),Z141,Z141⟩,Z1216,Z2283,Z3335⟩,⟨Z460,(R u26 Z1500 26),Z2427,Z3703⟩,⟨(R u7 Z697 7),Z1754,Z2755,Z3882⟩,⟨(R Z1025 u5 5),(R u71 Z2002 71),Z2907,(R Z3974 u60 60)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4104 u100 100),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u28 (R u26 Z1283 26) 28),Z2329,Z3386⟩,⟨Z526,Z1572,(R u57 (R u50 Z2496 50) 57),Z3758⟩,⟨(R u48 (R u32 Z755 32) 48),Z1864,Z2788,(R Z3910 u27 27)⟩,⟨(R u6 Z1063 6),(R (R Z2063 u100 100) u112 112),(R (R Z3103 u92 92) u123 123),Z3995⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4126 u115 115),(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1451 u61 61),Z2362,Z3521⟩,⟨(R Z606 u5 5),(R u32 (R u28 Z1604 28) 32),(R (R Z2615 u52 52) u59 59),Z3801⟩,⟨(R u65 Z837 65),(R u6 Z1915 6),Z2815,(R Z3933 u60 60)⟩,⟨(R u70 Z1103 70),(R (R Z2141 u44 44) u58 58),Z3211,(R (R Z4015 u12 12) u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
