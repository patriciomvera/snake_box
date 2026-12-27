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
private def s2314682 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14362542166) (lf 286739) (lf 286739)) (lf 7449468967) (lf 12544200348022960848916) (lf 9445818464106941382832)) (node (node (lf 3422740499) (lf 139653681234026) (lf 3422740499) (lf 3422740499)) (lf 105015911276699) (lf 6241820701) (lf 3195149)) (node (lf 2214830107) (lf 1017924579749298371) (lf 1053968771877191842) (lf 3318163)) (node (lf 56628003266595) (lf 5436448843) (lf 68727060930605) (lf 14362386518))) (node (node (node (lf 565253) (lf 2031784) (lf 565253) (lf 565253)) (lf 97318524526761) (lf 1540282755446358038) (lf 208915598770236)) (node (lf 117108525703317) (lf 8389107757) (lf 1826911) (lf 3244315)) (node (lf 1302559) (lf 15503777987) (lf 1071984270166999238) (lf 3391851)) (node (lf 1044931881915957412) (lf 15906480325) (lf 69826572574827) (lf 1376263))) (node (node (node (lf 1286289) (lf 128655343566906) (lf 1286289) (lf 1286289)) (lf 12550824099) (lf 16711885013) (lf 141304358887647)) (node (lf 7896026202252887867526) (lf 69823216705583) (lf 122610245099727) (lf 3473723)) (node (lf 14966841503) (lf 14564335813) (lf 1925227) (lf 3539315)) (node (lf 129205167038635) (lf 14966989007) (lf 140203907735783) (lf 2031623))) (node (node (node (lf 1695903) (lf 131955757547606) (lf 1695903) (lf 1695903)) (lf 104465886920854) (lf 122610245001371) (lf 3162371)) (node (lf 50031738740763) (lf 516129) (lf 1585318752055590944) (lf 3211601)) (node (lf 11476967587) (lf 58829979639883) (lf 1071986469458690250) (lf 3473791)) (node (lf 12684992683) (lf 1080978823360118928) (lf 9372026984762097385646) (lf 14362484822)))) (node (node (node (node (lf 1335429) (lf 16107372656) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 119311307415701) (lf 679987)) (node (node (lf 10403094675) (lf 16913465468) (lf 10403094675) (lf 10403094675)) (lf 855787295844221082) (lf 121510733455565) (lf 3326221)) (node (lf 6241361941) (lf 11953868503918561476612) (lf 195720318304324) (lf 3490145)) (node (lf 100617059377319) (lf 7315529805) (lf 132507057873101) (lf 15704563818))) (node (node (node (lf 1613957) (lf 14228570196) (lf 1613957) (lf 1613957)) (lf 1080961229026328720) (lf 122609976533143) (lf 141304224653533)) (node (lf 1237015) (lf 139100906021037) (lf 6376087583) (lf 3227943)) (node (lf 4228112411) (lf 127007486173379) (lf 1071983720075411622) (lf 3539307)) (node (lf 1400875) (lf 5436465227) (lf 62129856897071) (lf 12483354682))) (node (node (node (lf 1679517) (lf 139650460008506) (lf 1679517) (lf 1679517)) (lf 417813) (lf 1794139) (lf 140754603065566)) (node (lf 119307280507029) (lf 140200551866551) (lf 140202699612319) (lf 3547567)) (node (lf 270365) (lf 15637979273) (lf 59930564976683) (lf 3219847)) (node (lf 129205167022243) (lf 16040714443) (lf 140203907735727) (lf 17046683655))) (node (node (node (lf 401425) (lf 131956025983066) (lf 401425) (lf 401425)) (lf 11584834534455804051498) (lf 120960977551514) (lf 3227907)) (node (lf 10404369013426501148690) (lf 5033730115) (lf 876643) (lf 3424597)) (node (lf 15235080355) (lf 120410416455883) (lf 1071985919098699946) (lf 1089543)) (node (lf 12684992677) (lf 5704933395) (lf 1657386792662171696) (lf 15704662122)))) (node (node (node (node (lf 1597575) (lf 1491112) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 120960776315028) (lf 141303956185305)) (node (lf 12013756563) (lf 1548349) (lf 139103053766813) (lf 3260687)) (node (lf 12684861595) (lf 954875284410613892) (lf 195720318058532) (lf 3424613)) (node (lf 127005338427555) (lf 14027432139) (lf 139104396091597) (lf 16912449541))) (node (node (node (lf 581639) (lf 15704965226) (lf 581639) (lf 581639)) (lf 483379) (lf 999917878962077846) (lf 140754468700348)) (node (lf 100615985504407) (lf 138551150198940) (lf 8523604047) (lf 3244331)) (node (lf 10805829783) (lf 14564253893) (lf 16712016103) (lf 3441009)) (node (lf 58827831894059) (lf 5302214727) (lf 69826438324303) (lf 14362402902))) (node (node (node (lf 9961593105864873607174) (lf 128657088397396) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 303125) (lf 50033349713947) (lf 141304359002361)) (node (lf 972865490711134356) (lf 140200551833759) (lf 1004422578034032798) (lf 3211591)) (node (lf 1335331) (lf 1044949476048404616) (lf 13355938164705535279146) (lf 3441021)) (node (lf 1417261) (lf 8781650092566125297862) (lf 140203773485263) (lf 1376273))) (node (node (node (lf 1450129) (lf 128658296356966) (lf 1450129) (lf 1450129)) (lf 11584834533905444192282) (lf 6241869901) (lf 3350935)) (node (lf 102815008776339) (lf 6644359235) (lf 6913024067) (lf 3408215)) (node (lf 1351717) (lf 129207314784459) (lf 62129722712109) (lf 1245317)) (node (lf 1433647) (lf 6107586627) (lf 132507192074417) (lf 16912449553)))) (node (node (node (node (lf 873787397950718084) (lf 14631108698) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 1761367) (lf 16712007896)) (node (lf 5704491029) (lf 8389107771) (lf 995415378645057692) (lf 3227927)) (node (lf 12684861589) (lf 12027664488512300269574) (lf 1612345298024710182) (lf 3408231)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 1080994218401956012) (lf 1105937))) (node (node (node (lf 1630343) (lf 17047142526) (lf 1630343) (lf 1630343)) (lf 3959840787) (lf 119311441764505) (lf 210015244632126)) (node (lf 118209782145171) (lf 4228341791) (lf 69825364451407) (lf 3424565)) (node (lf 12819095707) (lf 14027382921) (lf 136905372803241) (lf 3391859)) (node (lf 102816082665643) (lf 7449731143) (lf 132507192090855) (lf 15436144742))) (node (node (node (lf 1302663) (lf 139652204838996) (lf 1302663) (lf 1302663)) (lf 105015642742935) (lf 12765570287405265141786) (lf 141304291885304)) (node (lf 1269787) (lf 1144019321196232862) (lf 6376104017) (lf 3244363)) (node (lf 3422871587) (lf 1663051) (lf 130307900334283) (lf 3359103)) (node (lf 7315234853) (lf 12396716465226540220432) (lf 9372026984762366017742) (lf 12483436602))) (node (node (node (lf 1812111379) (lf 139653412798566) (lf 1812111379) (lf 1812111379)) (lf 103916399648939) (lf 68725718605909) (lf 3514795)) (node (lf 837756402579759250) (lf 15235326147) (lf 15504007363) (lf 3359067)) (node (lf 92370051022980) (lf 981897982156300482) (lf 8389533805) (lf 12482723845)) (node (lf 3154468903) (lf 46734814781461) (lf 9445818464107210014928) (lf 1376408))))) (node (node (node (node (node (lf 548883) (lf 14630977626) (lf 548883) (lf 548883)) (lf 7449600047) (lf 1531274456545656852) (lf 9445818463007429755056)) (node (node (lf 3422773267) (lf 16644964464) (lf 3422773267) (lf 3422773267)) (lf 105015911211163) (lf 8389369933) (lf 3244301)) (node (lf 1946378261) (lf 1613893) (lf 7315677253) (lf 3375457)) (node (lf 1324083581831888902) (lf 5167996997) (lf 8389501005) (lf 14630821978))) (node (node (node (lf 1122437) (lf 16912810108) (lf 1122437) (lf 1122437)) (lf 132503030849705) (lf 1540278906820018198) (lf 208915598639164)) (node (lf 702645114753925252) (lf 8389107741) (lf 6376087639) (lf 3277083)) (node (lf 2214846491) (lf 14430101703) (lf 1071984270166999206) (lf 3441003)) (node (lf 1044928033423917192) (lf 15906611405) (lf 62129856929839) (lf 1376391))) (node (node (node (lf 1417361) (lf 131953878499386) (lf 1417361) (lf 1417361)) (lf 12550824083) (lf 14564368537) (lf 141304358887615)) (node (lf 7896026205551489900678) (lf 69823216705567) (lf 140202699612375) (lf 3522875)) (node (lf 8191210140627843104918) (lf 15638077637) (lf 61030211084363) (lf 3252619)) (node (lf 102816082649251) (lf 16040730831) (lf 132507192058063) (lf 2031751))) (node (node (node (lf 1695919) (lf 16644751446) (lf 1695919) (lf 1695919)) (lf 855784546461073558) (lf 122060556427466) (lf 3187075)) (node (lf 50031738707987) (lf 1441185969645944864) (lf 193520355377184) (lf 3342673)) (node (lf 15235063971) (lf 58829979607107) (lf 1071986469458690218) (lf 3506559)) (node (lf 15906218155) (lf 5839167571) (lf 9372022478413690945710) (lf 14630469649)))) (node (node (node (node (lf 1597573) (lf 2031768) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 121510330671253) (lf 203416228479026)) (node (node (lf 12013707411) (lf 17047683198) (lf 12013707411) (lf 12013707411)) (lf 855787295844155546) (lf 139103053766869) (lf 3162383)) (node (lf 85837127663781805736280084) (lf 14295802051) (lf 195720318304292) (lf 3514795)) (node (lf 127005338443943) (lf 6241755205) (lf 132507057873069) (lf 16107217008))) (node (node (node (lf 1105927) (lf 14362787926) (lf 1105927) (lf 1105927)) (lf 1080961229026295952) (lf 122060287959238) (lf 141304224522429)) (node (lf 1252017190627065862) (lf 139100906021021) (lf 6376054863) (lf 3309863)) (node (lf 6375596059) (lf 127008023044291) (lf 136905372803303) (lf 3285391)) (node (lf 58827026571307) (lf 5436465223) (lf 69826438324327) (lf 14227767303))) (node (node (node (lf 1679533) (lf 117661971955796) (lf 1679533) (lf 1679533)) (lf 4094058533) (lf 51133398278219) (lf 140754603065534)) (node (lf 119307280490633) (lf 140200551866543) (lf 140202699579599) (lf 3178821)) (node (lf 88521290514576) (lf 14564335753) (lf 13355938164705535475786) (lf 3375485)) (node (lf 837765199746654370) (lf 14966972615) (lf 140203773485287) (lf 17046757502))) (node (node (node (lf 663569) (lf 16644784218) (lf 663569) (lf 663569)) (lf 11584834534455804051482) (lf 122060489179290) (lf 3260675)) (node (lf 87421711769747) (lf 6644342851) (lf 811075) (lf 3473749)) (node (lf 12013887651) (lf 129206509478091) (lf 1941613) (lf 1089553)) (node (lf 15906218149) (lf 6107619411) (lf 1657386792661942320) (lf 16107315312)))) (node (node (node (node (lf 1335443) (lf 12483625018) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 118761551593620) (lf 140754200363224)) (node (lf 801725406134829203) (lf 499771) (lf 139103053717709) (lf 3326223)) (node (lf 14832345243) (lf 1630279) (lf 1892455) (lf 3457381)) (node (lf 127005875298467) (lf 13758980293) (lf 139104396091565) (lf 16912523388))) (node (node (node (lf 1122439) (lf 16107618416) (lf 1122439) (lf 1122439)) (lf 417827) (lf 122060220711062) (lf 139104060407996)) (node (lf 118208171548823) (lf 138551150084252) (lf 8523603999) (lf 3309867)) (node (lf 12819112095) (lf 15637995717) (lf 136904835915945) (lf 3457393)) (node (lf 58827831861283) (lf 6375989323) (lf 69826438324271) (lf 14630469639))) (node (node (node (lf 1302673) (lf 131955623329876) (lf 1302673) (lf 1302673)) (lf 1387141673934684180) (lf 12765570287955625001034) (lf 141304359002353)) (node (lf 972861642219094152) (lf 860289795624386718) (lf 1144036915530088606) (lf 3342663)) (node (lf 2617548835) (lf 1044953874094915720) (lf 13355929156955920744490) (lf 3473789)) (node (lf 3288703019) (lf 1712209) (lf 140203773485231) (lf 1376401))) (node (node (node (lf 1712273) (lf 131956831289446) (lf 1712273) (lf 1712273)) (lf 105016045559987) (lf 8389369947) (lf 3416479)) (node (lf 120407194820755) (lf 6644392003) (lf 6913024035) (lf 3424599)) (node (lf 303139) (lf 120410416439491) (lf 8389501035) (lf 1376261)) (node (lf 3288719403) (lf 6107586579) (lf 141303419363537) (lf 16912621692)))) (node (node (node (node (lf 1089541) (lf 15436415078) (lf 1089541) (lf 1089541)) (lf 7583703087) (lf 52232641470535) (lf 140754200363224)) (node (lf 10182981046450943836164) (lf 68723570860077) (lf 1135028616763703452) (lf 3277079)) (node (lf 14832345237) (lf 12027736546106338197510) (lf 128108608643239) (lf 3424615)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 1135039063399170220) (lf 1187975))) (node (node (node (lf 11342651529) (lf 116560715481146) (lf 11342651529) (lf 11342651529)) (lf 12550856883) (lf 16711885015) (lf 210015244501054)) (node (lf 118209782210711) (lf 8523341883) (lf 69825364451359) (lf 3359035)) (node (lf 14966579355) (lf 15638143175) (lf 16175145129) (lf 3424627)) (node (lf 129204361732267) (lf 7449862223) (lf 140203907735787) (lf 15704580202))) (node (node (node (lf 1433735) (lf 119861129461846) (lf 1433735) (lf 1433735)) (lf 104465887019174) (lf 122610379350219) (lf 141304291885296)) (node (lf 32437673631771) (lf 1144019320927797406) (lf 6376005665) (lf 3260747)) (node (lf 3422904355) (lf 50032947060803) (lf 131407411962059) (lf 3383707)) (node (lf 7315365933) (lf 14027448525) (lf 9372026984762366017710) (lf 14227767313))) (node (node (node (lf 3422724115) (lf 131957099724906) (lf 3422724115) (lf 3422724115)) (lf 103916399648923) (lf 51133398294557) (lf 3547567)) (node (lf 981871590655615122) (lf 13624729795) (lf 15504007331) (lf 3391835)) (node (lf 94569074278532) (lf 1053955576194228418) (lf 7584194637) (lf 12483338298)) (node (lf 4228243499) (lf 1531274456545771588) (lf 9445818464107210014896) (lf 1491096))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436284006) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702699) (lf 121510599237829) (lf 811091)) (node (node (lf 5570256915) (lf 138554572243056) (lf 5570256915) (lf 5570256915)) (lf 102816351084699) (lf 8389369885) (lf 3260685)) (node (lf 6241361947) (lf 5704818755) (lf 7315677221) (lf 3408225)) (node (lf 100616656707747) (lf 7315497035) (lf 8389500973) (lf 15435874309))) (node (node (node (lf 1220741) (lf 17047027838) (lf 1220741) (lf 1220741)) (lf 132503030833321) (lf 122610110881991) (lf 1711436585126035516)) (node (lf 954848892909928580) (lf 8389107757) (lf 6376087631) (lf 3440925)) (node (lf 2214846487) (lf 15503843527) (lf 1044962122311188646) (lf 3457387)) (node (lf 1044931881915957384) (lf 8707854109071898132676) (lf 69826572574823) (lf 1491079))) (node (node (node (lf 1679505) (lf 16644522042) (lf 1679505) (lf 1679505)) (lf 837769598262853778) (lf 136903762026649) (lf 141304358756543)) (node (lf 7896026205551422750854) (lf 105015911309487) (lf 122610245099679) (lf 3350935)) (node (lf 1318945) (lf 15638143173) (lf 61030211084331) (lf 3449251)) (node (lf 129204361715875) (lf 13893198023) (lf 132507192058031) (lf 16912449543))) (node (node (node (lf 927837191354318982) (lf 138552827412566) (lf 927837191354318982) (lf 927837191354318982)) (lf 1531963) (lf 122060556427418) (lf 3195139)) (node (lf 10404224882845128286226) (lf 1597507) (lf 1859683) (lf 3375445)) (node (lf 11476983971) (lf 12175256455500821782594) (lf 1071986469458493610) (lf 3539327)) (node (lf 11879686309) (lf 6107603027) (lf 1974385) (lf 14630920282)))) (node (node (node (node (lf 1204359) (lf 16912679036) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 120960776315076) (lf 1859763)) (node (node (lf 10403111059) (lf 139654889193596) (lf 10403111059) (lf 10403111059)) (lf 846779546229620890) (lf 121510733455517) (lf 3211535)) (node (lf 10805813403) (lf 117111747289283) (lf 195719646969892) (lf 3375461)) (node (lf 127005875314855) (lf 7315497029) (lf 139104127639757) (lf 2031621))) (node (node (node (lf 188423) (lf 14631223386) (lf 188423) (lf 188423)) (lf 1080961228892078224) (lf 122060287959190) (lf 140754468831452)) (node (lf 100615582834835) (lf 103916332482716) (lf 8523604055) (lf 3162411)) (node (lf 6375858207) (lf 127008023109831) (lf 16175145191) (lf 3375473)) (node (lf 58827831877675) (lf 6376005711) (lf 61030076833871) (lf 14228185172))) (node (node (node (lf 918828892453732484) (lf 119860995244116) (lf 918828892453732484) (lf 918828892453732484)) (lf 4094058517) (lf 51133398278171) (lf 140754602934462)) (node (lf 720660063086346376) (lf 140200551866527) (lf 140202699579551) (lf 3195205)) (node (lf 88521290481808) (lf 1044953874766020804) (lf 13355938164705535475754) (lf 3391869)) (node (lf 1053937981860438178) (lf 16040714439) (lf 131407411994831) (lf 1245201))) (node (node (node (lf 1187977) (lf 138553095848026) (lf 1187977) (lf 1187977)) (lf 11584834534455803985946) (lf 1810525) (lf 3293443)) (node (lf 120407194837147) (lf 5033746499) (lf 811043) (lf 3490133)) (node (lf 15235113123) (lf 120410282221763) (lf 7584194667) (lf 1187973)) (node (lf 15906349229) (lf 5839151171) (lf 1657386792527724592) (lf 2031633)))) (node (node (node (node (lf 1597587) (lf 14228455508) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 120960574849172) (lf 17181909224)) (node (lf 1220629) (lf 8389107771) (lf 139103053717661) (lf 3277077)) (node (lf 10805813397) (lf 56630687883331) (lf 1612349146651181126) (lf 3506533)) (node (lf 127005875364007) (lf 14832738507) (lf 1135039063399416012) (lf 17046741118))) (node (node (node (lf 1237127) (lf 2031798) (lf 1237127) (lf 1237127)) (lf 417811) (lf 14564384981) (lf 2089087)) (node (lf 118209782161559) (lf 1564735) (lf 52232909938767) (lf 3309873)) (node (lf 14966595743) (lf 13356277897) (lf 15638257833) (lf 3482023)) (node (lf 10994520702001000833058) (lf 7449731147) (lf 69826438291535) (lf 14630838362))) (node (node (node (lf 1433745) (lf 16644735060) (lf 1433745) (lf 1433745)) (lf 105015642841239) (lf 12765570287955625000986) (lf 141304358969585)) (node (lf 972865490711134344) (lf 1144019321196298414) (lf 1144036915530023070) (lf 3162443)) (node (lf 2885984291) (lf 1044953874766020744) (lf 13355938164155175485482) (lf 3506557)) (node (lf 3020251173) (lf 7583965263) (lf 140203773452495) (lf 1491089))) (node (node (node (lf 1204243) (lf 16644882534) (lf 1204243) (lf 1204243)) (lf 105016045559979) (lf 6241869853) (lf 3449251)) (node (lf 120409073901723) (lf 13356277955) (lf 7181459523) (lf 3473751)) (node (lf 368677) (lf 129207314800843) (lf 7315742797) (lf 1376389)) (node (lf 3288719399) (lf 1744981) (lf 141303419347177) (lf 17046683665)))) (node (node (node (node (lf 172037) (lf 15704850538) (lf 172037) (lf 172037)) (lf 7583703085) (lf 1540282755446358086) (lf 2072701)) (node (lf 117108257235091) (lf 499741) (lf 1135028616763637916) (lf 3162395)) (node (lf 14832607389) (lf 13893165251) (lf 131407277777095) (lf 3457383)) (node (lf 128104447402149) (lf 15906513101) (lf 1957999) (lf 1245191))) (node (node (node (lf 6198790635083801870468) (lf 117660227125306) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12282388643) (lf 14564384921) (lf 1720444884026638398)) (node (lf 6715326495144419672198) (lf 8523341871) (lf 69825364418639) (lf 3391803)) (node (lf 12819095703) (lf 14564253833) (lf 16712016041) (lf 3473779)) (node (lf 102815948431523) (lf 14027448523) (lf 132507192090831) (lf 16107044871))) (node (node (node (lf 1695879) (lf 126458199326806) (lf 1695879) (lf 1695879)) (lf 104465887019158) (lf 122610379350171) (lf 141304291852528)) (node (lf 32437539397651) (lf 4228358193) (lf 193520355475536) (lf 3342667)) (node (lf 6644129827) (lf 58829979623499) (lf 131407411765419) (lf 3408255)) (node (lf 11879686315) (lf 16174948559) (lf 8855513644349823500462) (lf 14228267092))) (node (node (node (lf 5570207763) (lf 16644915306) (lf 5570207763) (lf 5570207763)) (lf 103916399583387) (lf 6241820749) (lf 3383707)) (node (lf 981886983818403986) (lf 15235342531) (lf 15772442819) (lf 3440987)) (node (lf 94569275629700) (lf 1053962173398221003) (lf 7584194605) (lf 14227767301)) (node (lf 7449468971) (lf 1531274456545771540) (lf 8892402629997261095088) (lf 12483493946))))) (node (node (node (node (node (lf 1204357) (lf 15704719466) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 121510599237781) (lf 811059)) (node (node (lf 10134659219) (lf 139654083887216) (lf 10134659219) (lf 10134659219)) (lf 855787295844221098) (lf 68725718556701) (lf 3293453)) (node (lf 4093878293) (lf 5704884293) (lf 7315431461) (lf 3440993)) (node (lf 127004935774371) (lf 5436448837) (lf 139104396091627) (lf 15436128358))) (node (node (node (lf 1351813) (lf 12483739706) (lf 1351813) (lf 1351813)) (lf 797232803100295312) (lf 122610110881943) (lf 1711436585126035516)) (node (lf 954848893111279748) (lf 8389107741) (lf 8523604059) (lf 3211559)) (node (lf 2080595991) (lf 15503909063) (lf 1071984270166769830) (lf 3506539)) (node (lf 1044931881915941000) (lf 1695823) (lf 62129856897103) (lf 12482723847))) (node (node (node (lf 1417373) (lf 138550948364346) (lf 1417373) (lf 1417373)) (lf 417829) (lf 16711884953) (lf 140203773386943)) (node (lf 84122774184073) (lf 105015911309471) (lf 140202699612367) (lf 3522881)) (node (lf 270367) (lf 14564237449) (lf 59930565173291) (lf 3187075)) (node (lf 129205167055019) (lf 14966972619) (lf 140203907735759) (lf 16912539772))) (node (node (node (lf 270353) (lf 139652339056726) (lf 270353) (lf 270353)) (lf 33539064422427) (lf 999920078253801626) (lf 3219847)) (node (lf 10404368998033204142098) (lf 4765294659) (lf 843875) (lf 3391829)) (node (lf 12013854883) (lf 12175328513094859710530) (lf 1062978719843958954) (lf 1105925)) (node (lf 12685025453) (lf 5704933443) (lf 1657386792662171728) (lf 15436226662)))) (node (node (node (node (lf 1335431) (lf 17046896766) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 990910679573102740) (lf 1851570)) (node (lf 12013723795) (lf 855786745484361882) (lf 139103053766861) (lf 3244303)) (node (lf 10537361557) (lf 14295867589) (lf 1603340847549022244) (lf 3391845)) (node (lf 100617059360931) (lf 7315628109) (lf 139104127639725) (lf 2031749))) (node (node (node (lf 319495) (lf 15436529766) (lf 319495) (lf 319495)) (lf 1466419) (lf 118761685827734) (lf 140754468831420)) (node (lf 118207768879251) (lf 138551150198956) (lf 6376054815) (lf 3195179)) (node (lf 10805829787) (lf 8486466157489704943750) (lf 132506789404841) (lf 3408241)) (node (lf 58827026554915) (lf 7449747535) (lf 61030076833839) (lf 14362001415))) (node (node (node (lf 385055) (lf 126458065109076) (lf 385055) (lf 385055)) (lf 3422855189) (lf 51133398212635) (lf 140203706269886)) (node (lf 7969714099905612644488) (lf 140200551833775) (lf 1144036915530088654) (lf 3342661)) (node (lf 88521156264080) (lf 972891882010476680) (lf 109411845445267746617638954) (lf 3416479)) (node (lf 1053944578930204834) (lf 16040845519) (lf 131407411994799) (lf 1245329))) (node (node (node (lf 1319057) (lf 139652607492186) (lf 1319057) (lf 1319057)) (lf 11584825526706189451290) (lf 6241869909) (lf 3326211)) (node (lf 120409073885339) (lf 5570617411) (lf 7181492323) (lf 3359063)) (node (lf 8338730055520019054755) (lf 129206375243971) (lf 68727060930667) (lf 1245189)) (node (lf 8707709976289488486564) (lf 5839151123) (lf 141303419363561) (lf 2031761)))) (node (node (node (node (lf 1597603) (lf 14362673238) (lf 1597603) (lf 1597603)) (lf 8781505959783715651750) (lf 990910679573102740) (lf 17181909208)) (node (lf 5704425491) (lf 4094124061) (lf 1135028616763703500) (lf 3211543)) (node (lf 14832378013) (lf 56630687948871) (lf 1612349146651181094) (lf 3359079)) (node (lf 6715398561535624495238) (lf 15906480331) (lf 1135039063399415980) (lf 139271))) (node (node (node (lf 1368199) (lf 16912924796) (lf 1368199) (lf 1368199)) (lf 3959840803) (lf 136903762043093) (lf 210015244632158)) (node (lf 100615985488019) (lf 4228341807) (lf 69825364451415) (lf 3391797)) (node (lf 10671579287) (lf 14564335815) (lf 16712081641) (lf 3359091)) (node (lf 10994736874783114616866) (lf 6375989319) (lf 69826438291503) (lf 15435874311))) (node (node (node (lf 1695889) (lf 138552693194836) (lf 1695889) (lf 1695889)) (lf 100617327796375) (lf 12765570287955624935450) (lf 141304224751857)) (node (lf 972865490711117960) (lf 1144019321196298398) (lf 1144036915261587614) (lf 3195211)) (node (lf 2886000675) (lf 1044953874766004360) (lf 131407546245323) (lf 3539325)) (node (lf 7315234859) (lf 7583965261) (lf 140203773452463) (lf 12482723857))) (node (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 105016045559963) (lf 51133398294605) (lf 3482023)) (node (lf 120409073868947) (lf 13624713411) (lf 15772475619) (lf 3490135)) (node (lf 95119098552483) (lf 129207314768067) (lf 7315742765) (lf 1491077)) (node (lf 4228259887) (lf 51132995624981) (lf 141303419314353) (lf 17046839422)))) (node (node (node (node (lf 303109) (lf 16107503728) (lf 303109) (lf 303109)) (lf 11216124826914795126800) (lf 12617996332616565440534) (lf 208915598770268)) (node (lf 117108525670547) (lf 1024061) (lf 1135028616360984732) (lf 3195163)) (node (lf 8117414157133615939732) (lf 14430036163) (lf 131407143297191) (lf 3359083)) (node (lf 792726454291169416) (lf 14832738501) (lf 62129856929895) (lf 1245319))) (node (node (node (lf 9887797121271134814212) (lf 126456320278586) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12282388627) (lf 136903762043033) (lf 1720444884026638398)) (node (lf 7895918115861830975622) (lf 8523341855) (lf 69825364418591) (lf 3440955)) (node (lf 14966579351) (lf 15637995657) (lf 1117024664621465768) (lf 3506547)) (node (lf 129204227498147) (lf 14027448519) (lf 132507192090799) (lf 16107233392))) (node (node (node (lf 1433759) (lf 128657222615126) (lf 1433759) (lf 1433759)) (lf 100617260679318) (lf 121510733373595) (lf 141304157634800)) (node (lf 50031738724379) (lf 516145) (lf 193520355475488) (lf 3178833)) (node (lf 11208532131) (lf 58829174300739) (lf 129207851638955) (lf 3441023)) (node (lf 11611234469) (lf 16174948557) (lf 9372026984762365821102) (lf 14362001425))) (node (node (node (lf 1812127763) (lf 138554169589866) (lf 1812127763) (lf 1812127763)) (lf 105015911276715) (lf 8389369941) (lf 3178765)) (node (lf 1286173) (lf 15235375299) (lf 15772442787) (lf 3490139)) (node (lf 1368103) (lf 1679437) (lf 68727060930637) (lf 14228168788)) (node (lf 4228243495) (lf 1531270608053633044) (lf 9445818464107209818288) (lf 14228324436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10ba447c18d0a49 0xbdc2b04891816a 0x19d43a8489385f2 0x14244bc61f112b) (w 0x1d2434648998d1a 0x226e00280510cca 0x227618e83730601 0x188244fc3270855)) (q (w 0x228e2bc88a1853e 0x118a447c60d111d 0x229e1ba88a5898e 0x22a62c7858d0099) (w 0x22ae34587470dbd 0xfc33087470cfd 0x62457c005115b 0x159a458c4fd09fe))) (q (q (w 0x12459c4fd06ee 0x167c28b46618cc2 0xfc3338680916b 0x1932346c68d0d03) (w 0xe5c02648b78ca2 0x22e62b1856903da 0x22ee12082430031 0x13245ec2ab1151)) (q (w 0x5d445648bf891e 0x199400248ad800a 0x230e27b860e9183 0x1192462c6770e25) (w 0x47414448c781ee 0xb34266864e9193 0x233639a871c9197 0x171c467c6530c91)))) (q (q (q (w 0x234e0dc828a91a3 0x18b246ac27b08c9 0x13a42aa48d7872e 0x236e27d801891b3) (w 0x19246ec6550c91 0x1d6c38f48df842a 0x152c470c74b0e3f 0x238e27485731142)) (q (w 0x239627485730a95 0x1492473c5b90ad1 0x1532474c1870a66 0x15a2475c4e90ada) (w 0xf3403248ed8392 0xf3446f48ef8bae 0x1b543a386ca91bf 0x23c60f981b48dab))) (q (q (w 0x12479c4370859 0x23d6333866509d6 0x142a46bc39511ad 0x1d6c38b48f789ce) (w 0x23ee21a842e91f3 0xfac25a83170839 0x23f61938524896b 0x1bcc47fc7450ebd)) (q (w 0x240e19388fa9203 0x1aa235dc67d0d75 0x139c28646a98e86 0x241e2398622920b) (w 0x1d62484c4c30865 0x1d3c373490b8eb6 0x1c4c39a86ea921b 0x1bb2488c3ff121f))))) (q (q (q (q (w 0xddc23546798cf2 0x244e2ce85228ddb 0x18ea48ac4c50865 0x10dc30b4917894e) (w 0x246e21b86189233 0x192a48ec74f0e99 0x11fc201491f8b82 0x13041ba846a9243)) (q (w 0x249614a86229247 0x8400e83e307fd 0x19f439685e8924f 0x1d6431d49298eb2) (w 0xee431b492b8cfa 0xddc23443b9883a 0x24be2bc88f6925b 0x18e234fc7490d3d))) (q (q (w 0x1a72498c63b0776 0xc3c206469d8e8e 0x164e2c9804c9267 0x1ada387c74f0e1d) (w 0xebc31b46b78e9e 0x24d61898514875f 0x19249bc52b0c25 0x242c38149398422)) (q (w 0xc9c290493b8c6e 0x24fe2ea8648927b 0xc8c47d49418996 0x2516256863a9287) (w 0x251e11d82c90511 0x145a4a4c18d0a45 0x14624a5c4e70b4a 0x139c28a494d89ce)))) (q (q (q (w 0x1ba24a8c5a5129f 0x16442c94953912a 0x8400f89048b23 0x2416485870c8b27) (w 0xa3a2dac5b50c6d 0x15e430f495581ee 0x1b9c3a7870492af 0x256e2c9878492b3)) (q (w 0x158a4aec0f708d5 0x1c4c2c9495f8c1a 0x258614c826a8e27 0x19c602886710d25) (w 0x1a4e010801d1241 0x18821d7c3ad075d 0x258e14a89218af2 0x1c324b2c5390cb5))) (q (q (w 0x1d6c377496791f2 0x1bac33b87128ddf 0x1d143794677924e 0x25a6480841c8e27) (w 0x25ae33e87591289 0x256a4b6c5bb11b9 0x10fc30c495b8a62 0x25c6485874a92df)) (q (w 0x1dbc4b9c4470c31 0x25de4b8861e92eb 0x1e344ba853d0ee5 0x25e6223861692eb) (w 0x14824bdc4f70a41 0x10e4217497d8b86 0x2606192852092ff 0x180245fc491117d)))))) (q (q (q (q (q (w 0xe7c18849838b8a 0x14942e28196930b 0x261e00b832b0a42 0xde24bec32d12f9) (w 0x644291498991ae 0x6340d2498b8b8a 0x18bc24a8590931b 0x11c157498f8c62)) (q (w 0xe4c18842af8562 0xd7445742b185ee 0x114c06f80e306c6 0x26460d681b308aa) (w 0x264e28488970e21 0x187a4cac29f0c45 0x198c33049978ae6 0x19cc3a688a08cc3))) (q (q (w 0x244648885088cc7 0x1f3a4ccc4630fc9 0x129c4cc499b888e 0x19fc01f49998942) (w 0x267622287ce8cff 0xe141b2499f8fde 0x1421c2c5550a9a 0x26860a4868d8d1a)) (q (w 0x199e33383051181 0x1a9c332c7490cc9 0x15b428448c1800a 0x18824d2c4e91347) (w 0xc1c28449a78ae6 0x22ba4d4c4e90aea 0x187a4d5c3e707d2 0x26be2b989ad88fe)))) (q (q (q (w 0x145a4d8c3ed0cc1 0x225438849b38b56 0x18da4dac9a7112b 0x26e62d089b7895a) (w 0x1b1a4ddc5ab0a29 0x1404307467b8cf6 0x26f6329862c8d8f 0x245a4dfc6530c5d)) (q (w 0xdec23549178576 0x270e1bd84629383 0x14a24e2c4e90a15 0xf8c1fe49c78326) (w 0x272e24584629393 0x18da4e6c31306a1 0x58c30749cf8b42 0x274e25184dc93a3))) (q (q (w 0x17fa4eac3e307f5 0x1cc03885bb0b0e 0x135c328849e93af 0x14c02280410c2e) (w 0x236a4ecc7ef00ae 0x236e3cd876d09f2 0x1ce24edc99b0fdd 0x14024eec6f10e9e)) (q (w 0x182a4efc013002a 0x276239bc67d0e6e 0xa4c13549d993b6 0x114020849e93b7) (w 0x278e05a80d493c3 0x178a4f2c4f70ac1 0x1d1438d45e38b0e 0x18624f4c75f13cf))))) (q (q (q (q (w 0x10ec1aa49eb8876 0x1cc03683270a62 0x27be2b5850893db 0x1cc036893506a9) (w 0x27ce29e87d293e3 0x1d7c33a871b13e2 0x27c62d284ef0c6e 0x15a4307823b0395)) (q (w 0x154021801709fa 0x19d43af863693eb 0xc4c28a86758e36 0x139c4fa8311069e) (w 0x17842d289f10fd2 0x1db421d89ed0fce 0x1b402b8055008a 0x1fdc2f284a100e6))) (q (q (w 0x27c62d2863693db 0x116c3ea89ed0fdd 0x276402280410932 0x27d621d861293db) (w 0x1fbc32b89f78a6e 0x180431485fc93f3 0x1faa300c07300e2 0x27844ec89ed13f2)) (q (w 0x27b4261849893db 0x2766022804113b2 0x25fa4f6c9df0c1d 0x36422a497f816a) (w 0x2466328891893f3 0x1452476c4ff11d9 0x278a4fdc59f09de 0x1c124fec06f00da)))) (q (q (q (w 0x137c31189ff923a 0x280e32c85fe9403 0x188a502c9710c6d 0x1d2c4ca4a0792e2) (w 0x158233ec7590cfa 0x1d6c39647598bc2 0x19cc3a6861e9413 0x114020849c8ce7)) (q (w 0x11044f986189417 0x17724ecc7ef13b2 0x1e6c3b688db1162 0x1422506c05700aa) (w 0x1041594a0f8af2 0x11aa508c62b0086 0x284e1bb88b3050a 0x283607b8a0d0c1d))) (q (q (w 0x142250ac8e10a99 0x8ec3ea4a178606 0x28341444a198c1e 0x193c24e8a190c1a) (w 0x28443f786510caa 0x28364ec80450082 0x284600a80f71381 0x283650682c90fa9)) (q (w 0x143250cc56f0c3d 0x1c2c384450d82e2 0x1cd438e85148e13 0x126250dc41d0dea) (w 0x267e0208045133e 0x18e2347c68f00a1 0x22ec0e54a1d8576 0x1cce39a87329177))))))) (q (q (q (q (q (q (w 0x145250fc3130839 0x33c3e74a218b4a 0x14cc3e94a238152 0x2542513c619144b) (w 0x289c3f385a50cea 0x27cc1aa4a278626 0x289c039806d1453 0x129c32b87eb133e)) (q (w 0x282c3f286510fee 0x25444f4863a9417 0x18dc47f873a93d3 0x139c2d288ff8c16) (w 0x18042f18602944f 0x1cc038805500ae 0x282c4cf86168bc7 0x916122860e8c03))) (q (q (w 0xd541ab830b065d 0x1cc036879b00ae 0x267e46686f48c07 0x282e32985c10c91) (w 0x1f9a300c6010fdd 0x236e27288db1442 0x3e2510c5cb0c91 0x157c1474a2b8122)) (q (w 0x5404689c0945b 0xddc0b588ba945f 0x5ae30785610ac6 0x11aa45dc435113d) (w 0x27f43e7455f8abe 0x1f3a4fec7e10faa 0x1f843f789fd087e 0x1c2c3b1863693fb)))) (q (q (q (w 0x1d143884a318dee 0x1144ce849e9467 0xc4c1aa4a358082 0x1d7c3a286f3083a) (w 0x1fac2d084ad0c6e 0xf8c32886570fee 0x1b424587dd0c26 0x1bce4fe860100e6)) (q (w 0x183a51bc99b0c31 0x243c2844a398476 0x28965128a36921f 0x19ce2f386730e5d) (w 0x225e1fd88970dd1 0x1862374c7450dd1 0x64c12d4a378882 0x28f611d82629477))) (q (q (w 0x16742d286490fed 0x11b44ab87f2947f 0xc0c2738a0e92af 0x1b4189834e9483) (w 0x1d344ab4a4380e6 0x139c28a87190e9e 0x264a4abca250fce 0x15e44ab8a430606)) (q (w 0x1f9c3f98a3509ce 0x24924abc46d144a 0x1fdc50687d908da 0x1f9c4ab8a3f0b4a) (w 0x1f663f989d9144a 0x97c521817f0a31 0x18344588413010e 0x166c273816b1482))))) (q (q (q (q (w 0x1d443a287110e36 0x283432782d30fb2 0x169451f87e90fee 0x28d44ab859d0b3e) (w 0x1db43cd80450bca 0x276402a80530086 0x27843f98a250fce 0x14dc301416b8c02)) (q (w 0x278451289fd0832 0x27844ce816b0fd6 0x5ac29b86f282d7 0x14dc2f146038fd2) (w 0x178e0b58657144a 0x178c4eb899b0c05 0x19222f1c16b0cae 0xc4c51446038ca2))) (q (q (w 0x12b42d28a1b0de7 0x139c1f1807300da 0x183c14080f88e23 0xac400a82f908d6) (w 0x254511471b8622 0x1b9c37a83fd0846 0x1c6438e874f0e6a 0x28fc38d8a430a2a)) (q (w 0x1c443fb86510c9a 0x14c020876d008a 0x1f741f1806f00da 0x122c4ec846d09ce) (w 0x266c4fe860102d6 0x178c3f58a250fce 0x178e164826282d7 0x2ac348872b0d35)))) (q (q (q (w 0x197c324460180a2 0x9401484148dcf 0x182c4ee841c8deb 0x9408c85908e23) (w 0x14544b385088e37 0x1f6617b837a8e3b 0x21c2345c7470d15 0x10ca3f3c4e709d2)) (q (w 0x1f0c03248b1827a 0xb44266864c92af 0x275e21b8410933b 0xab24eec231104d) (w 0x14e430a49e183ce 0x2836295861493fb 0x288e2e482cb0c95 0x27da49cc0371271))) (q (q (w 0x1ce430549f78caa 0x289614a88408e73 0x10b2514c6550c25 0x28d608a814b026a) (w 0x35451fc33f085d 0xab251ac0b5146a 0x132520c0490096 0x732521c4950926)) (q (w 0x17c16a4a45841e 0x50447942d585ae 0x235c02642d7827a 0x119423181ed0222) (w 0x1662523c48b0c62 0x98a2ccc049008e 0x63412d4a498326 0x165402585969497)))))) (q (q (q (q (q (w 0xa1c08888b88b2b 0x24743974597851e 0x29362f488b98c42 0x2132527c4e70a2d) (w 0x282438b4a5187d6 0x28262bc8a4c8e2f 0xa1a526c4c30c9d 0x22ac0284a538392)) (q (w 0x16ac31b48ab87b2 0x27d252bc4a714ab 0x172c32749f58a7a 0x296e239861e94b3) (w 0x297601d844701a9 0x297e0b38165050d 0x5ea530c03b0199 0x43c052416182c2))) (q (q (w 0x111c30d4a638112 0x2142533c53d14cb 0x1d243664a698ada 0x257e4af82868d9b) (w 0x179a332c6650009 0x247437848b99172 0x29b6239884c94d7 0x2482537c56f0c41)) (q (w 0x10723a6c74f0e9a 0x29c625b892187d6 0x1a1e01f87010d0d 0xa9e24282a70c45) (w 0x142539c4a10c99 0x704143468b8d16 0x16242c5804c94eb 0x29e609d828894ef)))) (q (q (q (w 0x1ae2390c74f0e41 0xec06b46b98e8a 0x1c9639a872494f7 0x158239ac37507a1) (w 0x29f61ba84f70b9a 0x118a53fc3750acd 0x12c1594a8186ea 0x2a1608e849f1507)) (q (w 0x8a2543c23b1495 0xa41584a8983ba 0x1f661c987d88563 0x5e2531c02514c5) (w 0x9c0bd4179804e 0xc46014831082f7 0x66a0ccc0370331 0x1bc0a5419b806e))) (q (q (w 0x5f6013817c8297 0x29a114c0710451 0xd406240a7804a 0x65e01b8196818b) (w 0x30a060c0350181 0xd405f40c3806a 0x2f601a80bc817f 0x23c246fc03911bd)) (q (w 0x1bc0a748f183a6 0xf6019803c829f 0x8b20a6c06f0299 0x1c4115422d80e2) (w 0x89e03882268457 0x28a052c0250149 0x1cc1f04025804a 0xcbe01c832e8147))))) (q (q (q (q (w 0x2a22014c0291309 0x77c0b043e180e2 0x77e03583d882c3 0xc221ecc4fb11d1) (w 0xc418d43098042 0xc6601883188637 0x2aa0c1c02f0305 0x7404d40ab805a)) (q (w 0x87e034821e8137 0x23ba473c4f711cd 0x13ec4c548e98072 0x261611e8a4891df) (w 0x261a048c09113d9 0x139c38e49878022 0x19a633480048e3b 0x12335c66b0009))) (q (q (w 0x19bc002466d8cda 0x19be342803e800b 0xfa341c683007d 0x1a44028403f8d12) (w 0x42e352810a80a3 0x182a342c73d0c15 0x1cfc30546898e76 0x182e3a0860a8d23)) (q (w 0x1bfa352c70b0ded 0x1b2436146f78e16 0x1b263ad86f88d87 0x1bea35ec74f0d79) (w 0x1d3c39c46f98e9e 0x1a263a286888df7 0x1aba356c7470d59 0x1d2436b46af8e92)))) (q (q (q (w 0x1a663a186988daf 0x1b6a334c7430cd1 0x1cac33546db8e56 0x19be395866e8cd7) (w 0x19b2028c72b00a1 0x1b14002466d8e02 0xfe362803e800b 0x6201ac0350031)) (q (w 0x1d9c00c405d80ba 0xae01580188d8b 0x62019c0330031 0xe400c4037806e) (w 0x16602c80188073 0x6202dc05b0031 0x1e6c00c46ff8f32 0x1c2e3da80188e03))) (q (q (w 0x62395c7a90031 0x1ee400c47398f46 0x1cf63cf80188e77 0x6239fc7bb0031) (w 0x1f0c00c47418f96 0x1d163e380188e87 0x623a3c7a50031 0x1ec400c47498f5a)) (q (w 0x663df80188e9f 0x192006c00d00c9 0x44032400f801e 0xf6011803c8023) (w 0x582032c20507c1 0x6c3624027804e 0xae3b4802a8037 0x1bfa011c0230065)))))))) (q (q (q (q (q (q (q (w 0x1db438040338ed6 0x8163c1870a82c3 0x1ce21f0c77b0e55 0x1e1c39d46c58eea) (w 0x1c063b8873c8dff 0x1d02385c7890e7d 0x1e3c3a1472b8f2a 0x1cee3c987448e73)) (q (w 0x1d2239ec7770e8d 0x1e043a7473f8efe 0x663c580188e83 0x15a23a1c4f9130d) (w 0xc023a2c56103c6 0xcd4209474786ee 0x2d451a88fb01a6 0x186219ac4430c32))) (q (q (w 0x1d3e22087498a62 0x116c24687450099 0x15843a2859a8eb7 0xe401b85288ecf) (w 0x1dae02480f88ed3 0x1d6a3b6c0b904b9 0x10323adc9d90912 0x14823bbc4130236)) (q (w 0xc3c1a7477b89f2 0x1e0627e860e8eff 0x1e0e2f785f50ac1 0x1e1e02e805909ad) (w 0x133e2698061099d 0x1784269c05f09ad 0x15cc43d4789879e 0x13a4284478b8af2)))) (q (q (q (w 0x14223c9c70b0f1f 0x1e663f387958ae6 0x3e23cdc78f1101 0x167c2a5479f8276) (w 0x20cc4e788308f47 0x1e6c2b988808f4b 0x1ea615d863a8f37 0xcba3d6c4ef1365)) (q (w 0xd421747b18796 0x17426847b58072 0x14b429047b980b2 0x15a43a281ca8f77) (w 0x15823dfc063078e 0x29dc2b147c394ee 0x64429447c78392 0x83c109816e8f97))) (q (q (w 0x262e239886e930f 0xd061a083450bf9 0x26ce1eb83d50d19 0xd522cbc1c90b2d) (w 0x424ecc3c10796 0x21aa4f6c4cb099a 0x6ec2b24a4988e6 0x219c251886e9513)) (q (w 0x129c256885a90df 0xfac210486f90de 0x2a3634f88989517 0x1b62547c4e710b9) (w 0xc1c1fd4a918cd2 0x1b4a54ac47d1527 0xec454bc31b000a 0x25c54b4a998062))))) (q (q (q (q (w 0x13ac27380311392 0x1bec3ae4a9789da 0x2a7611e81989537 0x185254fc75d0f51) (w 0x13b454c4aa18a62 0x19a43504aa389ce 0x1bec07282330d43 0x10742108aa3024e)) (q (w 0x2a3654680e4954b 0x1fe2553c2310df5 0x2aae4108aa992f2 0x44006800f0409) (w 0x19c27147e58fca 0x14c430944e380d6 0x2aa557c441155b 0x111430b46978d2e))) (q (q (w 0x2ace07188ae9563 0xb0616182c10d19 0xb0e27785ab11fd 0x9a247fc11d0931) (w 0x1afc37e8ab59322 0x2ae605a825c956f 0x10b255dc3d309b9 0x2afe21c8abd816a)) (q (w 0x19a2560c4370c25 0x10fc30b4ac387e6 0xf9c1f48660958b 0x120423e8680958f) (w 0x2b2e2dc85209593 0x104223bc4771525 0x1e7a549c48b0882 0x13446b84690112)))) (q (q (q (w 0x1bd45238a930232 0x122c318862d03da 0x291e1e387d88deb 0x1532566c8a90c5d) (w 0xf5c2f34acf8aea 0x3401b4ad18af6 0x52426f4ad38022 0x2b5e1f1868895ab)) (q (w 0x108256ac48115a9 0x6fc2b14ad987c6 0x13d43444adb89fe 0x111c55644f587ce) (w 0x2b76274885e955b 0x21f256fc0d908c9 0x168443e4ae189d2 0x64c1968ad295c7))) (q (q (w 0x10f4193842e95cb 0x1caa574c0b515cf 0x219a575c23d047e 0x5940e54aed87c6) (w 0x27c625689f095df 0x2bc61f383e90cc9 0x23d2579c4ad15b1 0x14b449e48f589da)) (q (w 0x12f44b485b495eb 0xee625e83b895ef 0xff225ec8cd0d09 0x2af257cc3e9012e) (w 0x2641294afb887e 0xfbc03f842095fb 0x1ffc57d884a95ff 0x151c0db4b019052)))))) (q (q (q (q (q (w 0x2c0e2d588748a8f 0x1de03b83ef0841 0x205a582c8950c41 0x2c1e25084ad157e) (w 0x1b12584c00f0e71 0x1fc0734b0b801e 0x1e5c002407f824e 0x1e5e1b386dd007e)) (q (w 0x129c49289710c75 0x11fc5364b0d88e6 0x2c3e23f892494db 0x9a2588c5850c41) (w 0xa6e14d862103ae 0x2c4e08780890049 0x11a258ac18f04b5 0x37c22a4b178276))) (q (q (w 0x2c6e27f860e9633 0xf2c26a4b1d847a 0x2c6623a8b18963f 0x2722590c23f0c1d) (w 0x118a591c4810132 0x2c4c2324b17962e 0x15f42f449d793ae 0x2c9e2738688964b)) (q (w 0x35244fc43b113d 0x1d22594c0b5087e 0x1b4418c4749888e 0x2cb61f1841c9657) (w 0x2c743624b2f8626 0xf1c04e87d91022 0x1194208840d05ee 0x9ac06c848b08d2)))) (q (q (q (w 0xa4c15d875d0d7a 0x2cc63fc84450462 0x205c27383eb0df5 0x1f4c3a483351036) (w 0x1fe459888191022 0xaec118863b0eba 0x3e219ac8211046 0x4dc0468b130142)) (q (w 0x10dc47984650822 0x12b440c88170916 0x99419a84a1094e 0x1a5a19ac8211046) (w 0xbc4093815d0cca 0x107457f8ad90d12 0x1a5e389823107c6 0x10bc40d831313d1))) (q (q (w 0x27a622380b515d2 0x34c06a81150295 0x205c4f488109663 0x1d7c3d087730d2e) (w 0x1d7435e826904d6 0x18ec3fc82310526 0x1a5e32b881f0576 0x205c3fc8afb1021)) (q (w 0x205434b84a1095a 0x20845558823066a 0x1a5e03589b2866b 0x13724d9c4731249) (w 0x10724f4c92513fe 0x1d343ae49ff87da 0x8f4408474d8532 0x13dc307808f0d8a))))) (q (q (q (q (w 0x23cc40e881b0656 0x16842d284370856 0x251431c84a1102e 0x11a2047c74d0c76) (w 0x7bc026874d8726 0x2842fb825302e2 0x10442068619012a 0x15ac06c81a9088a)) (q (w 0x9ac13487f908da 0x247435e89250c42 0x8c43af875d0d72 0x20643ba87d30532) (w 0x1fe458388109667 0x207c1578b330c76 0x99415d8b0d011e 0xcd430e88211556))) (q (q (w 0x3fc57c80e6811f 0x11942358395093e 0x1a7c40c80d9102a 0x4ac0fe84a11132) (w 0x9a431d89310c72 0x242c15d8b0d04d6 0x1d443a586e90d76 0x23c40a847f124a)) (q (w 0x187414c87d10f42 0x151a047c231066a 0x122c208412b82ba 0xcd6273887883fb) (w 0x179a2a3c4350819 0x209235dc3d7071a 0x2c4c20a4931811e 0x16043104aab88ca)))) (q (q (q (w 0x2c3611e8b14960f 0x2bf258ac52b0c31 0x1b8a57ec231052e 0x13bc37d46e3807e) (w 0x2cd62d086389667 0x2cde018802d0845 0x17aa59cc4e90e6d 0x1a12034c06b00d2)) (q (w 0x24144e7406b918a 0x21c259ec9a51677 0x2cfe31b89cf0b4a 0x20525a0c1ed0559) (w 0x19e43484b4387c6 0x1d5e3618756968b 0x2d1e3a586c908a5 0x7560aa81d5036d))) (q (q (w 0x11525a4c0870049 0x16e42914b4b87ca 0x3c0088034969b 0x2d461878546969f) (w 0xd4a45ac4ef1169 0x13ec3854b538076 0x4dc05e4b5589f2 0x252c38b85e896af)) (q (w 0x16942bc81ff03ee 0x7fe21b842a83ef 0x198e2bc86630eb9 0xedc17384ad0631) (w 0x1d4c26c861e8e2f 0x1b4c38b8509118a 0x15e403485e70ce2 0x18e40fb812d09ce))))))) (q (q (q (q (q (q (w 0x198c31b83b70062 0x92c344412d8b4a 0x199418483e903ef 0x92e1c581530d9a) (w 0x1b4418c841b03ed 0x187c31082e70496 0x23dc28485931296 0x1cbc51989e7123a)) (q (w 0xc41db812d0e62 0x198c31b84e70af2 0xb742f4412d8b4a 0x279c48e87310c42) (w 0x18e409685150e32 0x15e427385a50cc6 0x13b411986fa825b 0x92e1528b1083ef))) (q (q (w 0x22b2152c4f71595 0x8cc34442dd82e6 0x1ac284431989da 0x13661c1830880d7) (w 0x6d2331c2c9050d 0xa3a366c1f902ae 0x1a22368c28903c2 0x28cc284471787d6)) (q (w 0xbd419748ad8ea2 0x2c4607784689597 0x290c02683a10c59 0x226a1d0c2a90556) (w 0x14625acc315062e 0x2712211c423133e 0xa84313499f82ea 0x4d40a549c58b0a)))) (q (q (q (w 0x2d761e3846896b7 0x52c0978b5b08c9 0x2d8639b874a96bf 0x2d8e1838305115d) (w 0x111c5b2c53d0c31 0x1dc63b8877516cf 0x148a3bac4450e01 0x172c3254b698a62)) (q (w 0x2db629b861496d7 0x4c40a54b6f8cae 0x2652098c0d701a6 0x13b43304b7188fe) (w 0x4ec14544eb89d6 0x140c1fd4b738282 0x247430f890d0df6 0x2dd60e385628a07))) (q (q (w 0x10b25bbc2990c41 0x1dc439c4b79887a 0x1e0058009000e 0xa22004c2e906c9) (w 0x18ec22a82b501b2 0x122c20a400b894e 0x2dee2d8868a8ee3 0x18625bec1970a51)) (q (w 0x12843244b7f8a66 0x2e0e0e6828c9703 0x2e160e382cb051d 0xa3a5c3c21505b5) (w 0x14bc2914b89838e 0x2e360c585269717 0x2e3e1f2847907f9 0x6625c8c4790c45))))) (q (q (q (q (w 0x8440cc4b938426 0x2e5e164864e972b 0x2e6632785ef0c99 0x10ca5cdc2090451) (w 0x131c3274b9d84b2 0xf3c2b04b9f8ba2 0x15825d1c4631743 0x27525d2c3750b7a)) (q (w 0x128c2104ba788fe 0x194c3264ba987d6 0x2eb625b863a9757 0xd425d7c2c90c95) (w 0x12dc2104bb18a62 0x2ed62d586389767 0x2bca5d9c3eb1765 0x4b400c4bb78e26))) (q (q (w 0x2eee2dd864a9773 0x10725dec0bb04c5 0x25225dfc3eb0946 0x1d4445049498a5e) (w 0x2f0e09b80be9783 0x2dd25e2c6530c95 0xf825bac4f70b9e 0x8bc118873d0bc6)) (q (w 0x2f1e0038037006a 0xb76183830505b9 0x18f25e4c4ad09b9 0x14a225fc4bf057e) (w 0x1ce25e5c4f70b96 0x5844c78bcd8cae 0x13bc3444bcf800e 0xad437f8ab717a3)))) (q (q (q (w 0xfac2518bab1416 0xcc00d87410f72 0x1c102822f0056 0x1ee44fb87388f73) (w 0xaa41f0829108da 0x290c0f085670e16 0x122c1bc860d02c2 0x1ee6003805d0926)) (q (w 0x1d7435e86f91569 0x10cc3a083eb128a 0x1cac26a84a70576 0xf842b3870b0f72) (w 0x6c14882a903c2 0xd401c802b0066 0x11b4117860d00b2 0xde410281611486))) (q (q (w 0x1c02e84930916 0x44407c401b979e 0x6c5e6862c8057 0xce21b87b48037) (w 0xf82102c1e70451 0x941548a5d011e 0x464187804d0296 0x5842208411081a)) (q (w 0x1c3958059006a 0x18b431987390ca2 0x27de29e86c48f73 0xe4011844106aa) (w 0x124c02e801b0146 0xca00dc0070f72 0x6c39c4033800e 0x11044fb86128037)))))) (q (q (q (q (q (w 0x6e39c801b0c52 0x18da309c4430049 0x28438047b9896e 0x924fbc01b0822) (w 0xd4011814b01aa 0x10444fb800700b2 0x464012401b8036 0x6c3ba873893ef)) (q (w 0x474089828a8037 0x22f600388bc8eeb 0x132454c0071151 0x1c45f404d800e) (w 0x16460038590917f 0x29da4c7c007131d 0x1c5214a77800e 0x1da600387689487))) (q (q (w 0x1ed201cc0070071 0x1c01b47b5800e 0x176003805c806f 0x16201ac0070069) (w 0x1c3ad4059800e 0x1f0e00387c28eb7 0x16a3c3c0070f0d 0x1c2cb405b800e)) (q (w 0x1f1e00387c68b2f 0x2b9255ac00715a5 0x1c5664ad3800e 0x2b960038b4e959b) (w 0x27fa003c0070741 0x87434643a185ce 0xf5c23e8bc893ff 0x44006870088fb)))) (q (q (q (w 0x1a8a5a7c7cf001e 0x272236dc3670db6 0x256604c8ad512b2 0x1cf25aecb5d08c9) (w 0x1f54007800d0022 0x2f3e0c58522979b 0x18c431682ab0b21 0x4a40828a8c97a7)) (q (w 0x1bea546c45908a6 0x19a447a80e5046e 0x14434788990d46 0x4a403c81030406) (w 0x114c5a5863b076a 0xfc456148f58df2 0xe8c08e804c9587 0x2f5e21b840c97ab))) (q (q (w 0x22ba5ecc6f70ec5 0x174c3274bdb846a 0x90c39e4bdd8596 0x7242b34bdf8482) (w 0x97c5ca825c97c3 0x2f962b6854a97c7 0xcbc17e82fb0ac1 0xd54565835697cf)) (q (w 0x35404380c49597 0x297c0cb4be981ae 0xfac54d8bac97d7 0x23143a988a09537) (w 0x2fbe07b846897db 0x119427f808d02c1 0x266417e87e506f6 0x1f84215842d094e))))) (q (q (q (q (w 0x15c02284a1095a 0xc42029c05500a6 0x27cc1ab405585f2 0xfd402a807300da) (w 0x11fc50c4045808a 0x1f8629b861880af 0x1d7c4f386f311b5 0x1cc0368053139e)) (q (w 0x14e3f087eb02d6 0x1ce46287531145 0x1fdc32887f30f32 0x185c3f489df00a6) (w 0x1143ee840d0606 0x14e3f087eb02d6 0x13fc0b0809d0f9d 0x103417c841100a6))) (q (q (w 0x1d3c0b580450fba 0x1164cd80450fba 0x225a029c9e70a29 0x15e44c941618ade) (w 0x1bce37081de82d7 0x187a371c6e303bd 0x1143f747dd8b06 0x1f9607b828c808b)) (q (w 0x118a3f4c0130149 0xeec2f347eb86ee 0x242c1dc43ad875a 0x59414743b98dde) (w 0x97454e82608777 0x160410e85e88fe7 0x1fde10d89fe8b03 0x121e15184870c45)))) (q (q (q (w 0x18b244bc5e10ac5 0x57c0bd48db8b0e 0x183a4ccc1a7034a 0x1c4c56c499b850a) (w 0x15f433f49f38ebe 0x116022860e93ff 0x12cc54ec2bf0c75 0xa86150868097e3)) (q (w 0x18e25f9c2bf1289 0x540124bf5940e 0x2306460818297ef 0x54e27681530a15) (w 0x158a5fcc18504b5 0x110c2084bfb8392 0x2ffe49a834e97fb 0x35406684450149))) (q (q (w 0x1f3c037806d0082 0x67c3e940418fde 0x8fc0bd804104ae 0x1c40368043047a) (w 0x65a020c0450faa 0x4c012404382ce 0x8ec164825a808b 0x1be48689d480db)) (q (w 0x2ad2038c1471341 0x10449c4167801e 0x20840c6887484af 0x4400787688f9f) (w 0x2f0a3e9c041001a 0x26043e947d5811a 0x3400886fe8fdf 0xd5a49cc041001e))))))))) (q (q (q (q (q (q (q (q (w 0x2d521dfc353077e 0x2345ab498189ee 0x2ad61058aee9343 0x198a095c1d70255) (w 0xba426c41d78476 0x198e27f8be089b3 0x26ea3e5c4fb0f95 0xf3c3df49bb89de)) (q (w 0xbce1798aa28f7f 0x2f9254cc2ed1531 0xc45ac4aa389d2 0xb7600f82dc95df) (w 0x126a552caff1549 0x176a24bc4970092 0x1db224dc5d900c6 0x15dc4cf45d9847e))) (q (q (w 0x1db62a087988bb7 0x59a3cccb371549 0x267e10981678082 0x1cea552c13d11bd) (w 0x1040078011001a 0x2d5e577841c96ab 0x192a5acc2150bb9 0x17443244bc38ba6)) (q (w 0xb3c5e14be18996 0x2f9608c82b29787 0x53408a803b01a5 0x62412d4c018296) (w 0x12f625e89fa9807 0x127a602c0b30859 0x11ac2318113073e 0xe440514c078562)))) (q (q (q (w 0xe6c24f4391877a 0xe4423584630226 0x30260e18286877b 0x1422605c4e702d5) (w 0x345724c0d89ce 0x2a943244c0f8082 0x3e2608c0410c9a 0x15e44214c13811a)) (q (w 0x305e023849e982b 0x11ac231811301f1 0x306e09e82d29833 0xf8c60ecb610c3d) (w 0x30861ca837a983f 0x1ea23cac4e90f29 0x30965bb8c2392e2 0x2262613c30302d5))) (q (q (w 0xd6447242a18542 0x281650289969853 0x30ae37d875d0c7d 0x2dda502c59d1409) (w 0x162616ca1d12e2 0x1482617c0f3130a 0x16143714a1f943e 0x2f241838107062e)) (q (w 0x272420e861f0c46 0x1c4c48e870913aa 0x1d7c3ae87630dd2 0x161623f84ad07c6) (w 0x1922371c13d0125 0x4e42324bc98b8e 0x30ce191842a9863 0x304a61ac1411861))))) (q (q (q (q (w 0x175c3274c13826e 0x30e605c8262986f 0xde247ec53511f9 0x72a61dc3c505f6) (w 0x15842b284ff041a 0x3400883e0987b 0x2c921f0c041001e 0x83c0e54b25843a)) (q (w 0x65a61fc5670ac2 0x50453c4c418426 0x310e04380bc94f3 0x118c622c1131825) (w 0x311e1e4846b1212 0x97c2928aa50a45 0x445854aa58082 0x22a42b14b0b8082))) (q (q (w 0x111c01e4c498082 0x1042988351069a 0x192c4cf82629897 0x3c4f68738989b) (w 0x27b602084cd0996 0x27b426684cb0019 0x13244ab49ed8082 0x2c224abc041098e)) (q (w 0x132584c0410022 0x313e020848d0912 0x149a628c5870ac9 0x34008800f0072) (w 0x149a629c04102ce 0x14b42e18c55864a 0x22f602088bc98af 0x132454c0411151)))) (q (q (q (w 0x10446f404d8082 0xf6020803c91bf 0x22fa474c04111d1 0x1042c848bf8082) (w 0x263e020898e8b23 0x29da38dc0410e35 0x1045214a778082 0x28d60208a349487)) (q (w 0x32008c0410021 0x104007400d8082 0x1f0e02087c2801f 0x1f1a2cbc0410b2d) (w 0x10456947c78082 0x1bd602086f495a7 0x2b92566c0411599 0x1040034ae58082))) (q (q (w 0x2f4e0208bd2800f 0x2ff2020c04117a9 0x16f45854bd5813a 0x31662b08567041e) (w 0x316e27e84ff0d89 0xf3c0064c5998b2 0x3176325864d041e 0xaa462fc1bd050d)) (q (w 0x318607d804d0272 0x13a44d385731429 0x31963298bd298c7 0x290a633c57914b5) (w 0x31944c78c698552 0x64c16d4c6b8ca6 0x1a361ae868c98db 0xaac637c2a90099)))))) (q (q (q (q (q (w 0x31ce2eb864a98e3 0xd3a0e2c1c5001d 0x19d43d64c75807a 0x14dc51446758b56) (w 0x28da63cc44118ef 0xaa453a4a378a7a 0x3bc1b8804c94eb 0x7ba63dc46508c6)) (q (w 0x7ba2fbc5f70bea 0xdd42fb822b0b2a 0x18c030804d01f6 0x31fe0c6825e98fb) (w 0x288c32585c7181d 0x2dee2d98b7a9903 0x320e2ea85d7181d 0x32160ca82cf04b5))) (q (q (w 0xd2643c91d14b5 0x8a2644c4fb09f2 0x322e0d281a303ca 0x2494135846d15bd) (w 0x323632f864c95bf 0x2b4e0ca8ad30865 0x44006800f0e81 0xcb40068038991f)) (q (w 0x147c2194c918656 0x303a649c4cd0176 0x303a64ac5c30b8a 0x1caa64bc5cf0b9a) (w 0x17fa64cc00d0022 0x2e46444c9b8412 0xcac2944c9d9206 0x32864cf8524993f)))) (q (q (q (w 0xd25dec2d11779 0x30e46418c89193e 0x320a651cbbd04c6 0xcac01c4c838176) (w 0x2e2e2e08b8a994b 0xb44653c0b104c1 0x31562ea8c549953 0xc844474cab8a6a)) (q (w 0x324206488f8a6a 0x62413040c9882a 0x104c3bb8024995b 0xb3c1688010995f) (w 0x30ce21a8c329963 0x2f12659c29914dd 0x8f402c4bc58b92 0x2ddc3ab826a996b))) (q (q (w 0x65461c4cb78532 0x1f2a65cc23f001a 0x6541318ca30852 0x8f465285289947) (w 0x32e40ca8ca30c1a 0x732651c4cd0996 0x8ec1478a7903c2 0x13e439e4cbb8276)) (q (w 0xac41a84cbd89f6 0x33061088196997f 0x2f32559c0df1565 0x216a661c4cb099a) (w 0x33164ea83fb07ca 0x331e2de85bf181d 0x33265ae87d908d1 0x326225ec4ef0979))))) (q (q (q (q (w 0x2340624c99801e 0x84416d4ccb826e 0x1341b887c2999b 0x333e1d185608f87) (w 0x2822668c2ab0099 0x220c444829f0b3e 0x20d2669c87510fa 0x9dc3194cd58592)) (q (w 0x31c43194cd788ce 0x335e66b836919b3 0x118a66dc47f02c1 0x14f463e4cdd8562) (w 0xda41e481630c92 0x9dc07784630c1e 0x9040098b5d0506 0x31f62638cd719aa))) (q (q (w 0x22144468b3d10fd 0x5bc0c98ccc99af 0x14a2666c4fb0482 0x57e27d8ccd02be) (w 0x183a0cfc229033d 0x18c0cf8ccd82d2 0x14fc12089d10482 0x11a41e7828302be)) (q (w 0x18b20afc06108c6 0xccc0af419f8cba 0xc44158804b0692 0x222a0afcc7d002e) (w 0x1c34485887d166a 0x3386482850899bf 0x21ec2748ce38c76 0x13ec3074ce5910e)))) (q (q (q (w 0x1ccc57185e899cf 0x337c3cd863b0ec2 0x1442571c1ef0432 0xad4571817119be) (w 0x1e2c672878b0942 0x13466b82b50942 0x198c23184a1061e 0x3bc1418c7d0606)) (q (w 0x57c5ae82770c66 0x1446256886282bf 0x5dc0f7821919a5 0x18cc1208ce70a7e) (w 0xda4077804d06ea 0x2d74141827702be 0x21f466d885482bf 0x2b8e5d3885882ef))) (q (q (w 0x219a0bbc1771105 0x183a571cb3f15c6 0x196c30b4b3f8482 0x11a413b863319a7) (w 0x142448289b899b7 0x2234432887f0ada 0xd1466d4cdf910a 0x31f60af8c7d0562)) (q (w 0x18c66dc22b03dd 0x221c256886099cb 0x33ae256885c99d3 0x2192676c825025a) (w 0x33b4677c88d095a 0x27446724ced99d2 0xa0c29e830f009a 0x31f45ae827701de))))))) (q (q (q (q (q (q (w 0x280a0afc24102be 0x18c31989d1844e 0x118c13b84c7079e 0x12c1cc853b08d2) (w 0x57c00b83110562 0x2c4a63ec15f0a6e 0xb240a5841117d2 0xf141a283490856)) (q (w 0x3bc03084c7114a 0x2c0c43e4ce596ba 0x2ed4482876c9607 0x222c43e88751112) (w 0xc0c31982b519e3 0x339423183750a5a 0x57c63e8b5d04ee 0x21f43ca888899e7))) (q (q (w 0x18cc18186630f2b 0xad431d875f1466 0xf1c672888b0942 0x31f45ae827719e6) (w 0x33963b6881c98fb 0x1d7c31d4cf39466 0x14dc63e4cf599e6 0x131c233415f82be)) (q (w 0xac402480f905b2 0x18400b80130622 0x10aa63ec15f00c6 0x20ea67bc3450666) (w 0x213a67cc83d07c6 0x218267dc85109de 0x21fa67ec85307c6 0x8c44b04cff934a)))) (q (q (q (w 0x34063c5850892c3 0x33fe6808cff1109 0x43c680c3450821 0x4c5ae8d0381f2) (w 0x57e63e815f00c2 0x211a63ec9311089 0x43c07c4d059262 0x20fc0968842821f)) (q (w 0x3414683c9311092 0x342e03182d89a13 0xb3c0074d0d80c2 0x3e42344d0f85a2) (w 0x4e42334d118026 0x34466888d138282 0x344268ac53d1069 0x5c18882b10092))) (q (q (w 0x85410685629a23 0x33a42d28cea9a2f 0x208268cc63b0c72 0x11a268dc5310a6a) (w 0x20d268ec63304ee 0x347e0a0800f058a 0x1e2c43f856d1109 0x1d7c5198cfe9a43)) (q (w 0x33fe3f388250c76 0x14dc68e8d238942 0xb2c68d8d1f0a7a 0x198c2318141001e) (w 0x57c15a83030562 0xb340074d119a22 0x70c0b74d1b8596 0x4c6818cc89a3f))))) (q (q (q (q (w 0x345a681c05f1a22 0x340e6818d1189fe 0x280e10482151405 0x57c61a8d03001d) (w 0x34961208ce69a07 0xc0c6784d279a06 0x3c16582b51a4e 0x9dc319815f186a)) (q (w 0x20e2693cd031992 0x1e6a67ac82319ea 0x1e2c671888700e6 0x18ec2b68ce080e7) (w 0x1cc446887f110a 0x339c3f38cf50a72 0xb1415a83031a4e 0x1f6423184a10482))) (q (q (w 0xb2c66482770c66 0x340c0af8c35001e 0x57c61a800f1a22 0x57e3cd888c80e7) (w 0x2dda670c12d1105 0x109c26b4ce3912a 0x109e02f806319a6 0x221267ac78b0c41)) (q (w 0x19624d1c87f1346 0xd0c2ff85370c8a 0x5da681c209042a 0x2154444886307c6) (w 0x2dda688c30302ef 0x231467c8d278ea6 0x8bc694c50900d6 0xbe402d4d2b8c1e)))) (q (q (q (w 0xc0c3c580911a56 0x344429888370fce 0x183a688c2cf0986 0x95401a8d2b85f2) (w 0x11a4199842f011a 0x118c26b83450562 0x17c03182d50562 0xac423484631a22)) (q (w 0x226044810e9a23 0x43e298853d19fd 0x1cc2318d031a21 0x19143164cff8562) (w 0x304c08886329a07 0x18c19984d7085e 0x33fc2318d03068a 0x33fe02f82b108d2))) (q (q (w 0x2222681c02b0c65 0x247442a887d135e 0x1284445863b0eba 0x21fc2748cde9a23) (w 0x343b583109a5b 0x34be234876b8022 0x344c16c82b1114a 0x16a67fccff0562)) (q (w 0x3dc1408d2b9a56 0x33fc158807308d2 0xb244528bcc9a63 0x3372699c2b11a26) (w 0x34d669982b51a22 0x34d269bc2810c1d 0x34e667f8d310a6e 0x43e2508303021d)))))) (q (q (q (q (q (w 0x33725bec53316f9 0x34cc69a8d39021e 0x43e6988cff056a 0x3dc66ec7b50f0d) (w 0x34740874d3188d2 0x7ba087ccff0562 0x2246804cff855e 0x43c66481391a03)) (q (w 0x1d7c51987949a3b 0x1ed23cac88b0c76 0x34ce2608011001a 0x21f44448cb31105) (w 0x12b459e4cb3908a 0x34e61a281fc9a6b 0x34ee3ec82f700b9 0x1e5615a83030f29))) (q (q (w 0xcc3c34d3d8942 0xb2469e860f05f2 0x15cc5f685088067 0x445aa870b09d2) (w 0xb6a69ec2cb114a 0xc0c0198d3d1a56 0x9dc3198281186a 0x332407b8d3b08c6)) (q (w 0xce0878d1d00e6 0x276a087c06305a5 0x7bc02649db8462 0x9aa68ec09f055e) (w 0x1f4a695c8450462 0x10fc4d04d3d8bbe 0x32da69fc4330856 0x29bc4294d418462)))) (q (q (q (w 0x350e311847f10a2 0x351600683c717dd 0x351e4638d3b08c5 0x2a2610a8a891879) (w 0x30f2697c2b11a5d 0x1efc1e780550096 0x344c5448d2f08c6 0x34540bc4c3d8562)) (q (w 0xb3c322862d1a3a 0x21d268ac209041a 0x3386445888919c2 0x119447d8d1509ad) (w 0xccc2088089010e 0x224c1b8805b068a 0x30d403182151512 0x34560398033187a))) (q (q (w 0x1ce2680cd0108c9 0x340432283450c2e 0x34544538011001a 0x1cc0198c3d186a) (w 0x30f668a8c3505b2 0x2c22540ca810019 0x3439c4d15801a 0x854449805a9a3b)) (q (w 0x159414184689a93 0x14dc29885e09a97 0x4402e87391a9b 0x35246a58647079e) (w 0xac46898bef08c6 0x344e61e803300e6 0x17461a82c91799 0x30f446387eb00b6))))) (q (q (q (q (w 0x2c226a5c0730066 0x353e02d805d1a9a 0x4b400c85371611 0x353c2b184f71272) (w 0x18cc5aa8d4b0e56 0x16c02e81c104ee 0x1fac4638c7b08ca 0x30d461e803300e6)) (q (w 0x310c47d84d69a97 0xd141998bd50822 0x18c16582c51a92 0x30d461e803300e6) (w 0x2f32019cd4b1a26 0x352c01982c9098e 0x2c22621cc35187a 0x4b449c4d4980ba))) (q (q (w 0x352429b85310032 0xc2c02e872b0e76 0x352c0198d4500e6 0x310c6898c35187a) (w 0x9dc3a6804c8067 0xcc31982a90556 0x4e407c4033987a 0x187c4d140738226)) (q (w 0x264a3a6c70f123a 0x1cc23549938fce 0xac40148015187b 0x21544ea88629887) (w 0x352638a86791a27 0x542638cb10489 0x9543074d4b802e 0x18c26b842f04ab)))) (q (q (q (w 0x50416c82d50282 0x342c26b4d4b9a96 0x1cc6a5846a9a17 0xa402a8015068a) (w 0xcc1cf82b10666 0x22240b588829a97 0x14c4296865e9a9f 0x11ac07c86490122)) (q (w 0x18c02f82150fb2 0xcc6a5848b091a 0x8f411f87009aa3 0xb440a5860f01ae) (w 0x4e43ec846a9aa7 0x3461e4d5580c2 0x35666aa87d91aaf 0x15cc69388c50ed9))) (q (q (w 0x14b4422887d1112 0xf244ef8c3c9ab7 0x354c6ad86e70baa 0x34843a64d5b85a6) (w 0x8f411f805c8e9b 0x5b40b18cfe9abb 0x8ac6ae860f0a02 0x24407c4cff85a6)) (q (w 0x14f42988cfe9abb 0x35446ac8d5b0a6e 0x102c24683030692 0xcc627848b080a) (w 0x30f267fcd4b1aaa 0xcc67f801505ee 0x139429487e699ff 0x8242ff8d4e9aa3)))))))) (q (q (q (q (q (q (q (w 0x3566323864512ae 0x35626adc16b0031 0x95c1a18d510c2e 0x191432384c70666) (w 0x11b41818cff0282 0xcc6a5848b080a 0x3566609846a99ff 0x35446a74d5f8862)) (q (w 0x84410a86590bfe 0x28cc2864d518412 0x3464157875f03de 0x82410682b5104a) (w 0x14dc29e85310fce 0x122c23683031aa2 0x101467f842b189e 0xcc6a583430666))) (q (q (w 0x33fc6aa82d88a1b 0x85464d450d8a1a 0x280e50182d89937 0x28cc485863b02bd) (w 0x335c30f87510e96 0x122c3ca4d519a42 0x128467f80331a96 0x109c29b87958a1a)) (q (w 0xccc260842f181e 0x33fc6a5848b080a 0x1e5428681410066 0x33fc28681411a16) (w 0x303c47d8310884f 0x116c2608a890022 0xe7c1998cf70282 0x3452286c4270066)))) (q (q (q (w 0x33fe1688795859e 0x2042685c9251089 0x16ec46e853b19fe 0xd0c19985bb0e6a) (w 0x156c6ab4d4b884e 0xb443738d530ba2 0x302c00c4d53859e 0x302e5aa800d1272)) (q (w 0x302a6abc73515b6 0x14c46ab85d11a1e 0x11b416882cf1aa6 0x354e04980589817) (w 0x30c306845f0125 0x35c68b8a8900b6 0x9a26abc14b05a6 0x204c14c89250eae))) (q (q (w 0x8bc2b181a9106e 0x4e402c80930c1a 0xad456d8d57027a 0x313c245848d08da) (w 0x1d5c32186168eaf 0x123460588350a7a 0x34723abcc4f0916 0x1d5a605c73515b6)) (q (w 0x143419983031a96 0x102c1a18349068a 0xcc2138c430616 0x16411f80928a1b) (w 0x1d5e58e813d0272 0x122c29b82d51406 0x34762728d4e9407 0x302e2368c0b1a2e))))) (q (q (q (q (w 0x6fc00784ff14fd 0x302c10a82d8837f 0x280c16a875719a6 0x122c627830b0a1a) (w 0xd141a18c430816 0x109c01983330606 0x5c3df801085ab 0x14361cf802900aa)) (q (w 0x5042638cff05a5 0x1d5e0a0853705b2 0x345aa84e51ab5 0x11b432384c70eb6) (w 0x1d5c16c848b0282 0x143462781bf0606 0xb5422d8a890282 0x42286c4270066))) (q (q (w 0x14344498757879e 0xb540a0845b1512 0x16a16ac033084e 0x8c45a2442782de) (w 0x21d41f189d509de 0x2154422887d10c6 0x280e4db883c8a1b 0x116c2b083cf0bc1)) (q (w 0x9fc13981ee94ff 0x159c1ba85e084e7 0x2a2668b81c10ac6 0x10aa605c0290065) (w 0x1f9c6a74c438986 0x131c2e8873499ff 0x352e59f81788e6b 0x34ca66accd505a9)))) (q (q (q (w 0x10ac2608d33801e 0x5042184d57858e 0x355e6ab82db027a 0x303c66383750ac9) (w 0x7040df8b9504be 0xad4163823b19e2 0x158c2f88272837f 0x354a139c1c10c1e)) (q (w 0x5e25cac60d09fe 0x183c1398cc78482 0x3d40a08d55172a 0x326c0df82db027a) (w 0x102c16a83030cb2 0x33546058c4f0916 0x6fe019852d0686 0x8ec1818d1d0c1d))) (q (q (w 0x12845ba8d5084e7 0x22ee15a88bb1aae 0x35446a784ad15b9 0x90402c4add9116) (w 0x2dd416d860f0486 0x14fc45d8add09ee 0x9cc15a83030666 0x11b41a2848b037e)) (q (w 0xcc16a8c0b19aa 0x9ce0a08d54837f 0x338245dc4ad10bd 0x283c4464add8916) (w 0x14d456e4a0f910e 0x302c66a81bf0a76 0xad468841bf8066 0x2e561e8801095bb)))))) (q (q (q (q (q (w 0x159a605c53b1041 0x34dc2354cd58382 0xb2c263801099e3 0x353a56ecadd1a23) (w 0x301a68ec87d09d2 0xb540df827315ba 0x21f44d2888295bb 0x34de62189a59a92)) (q (w 0x22fc154865d0c5d 0x11b41818add1a6e 0x302c0df82f505aa 0x1d5a56ec033068a) (w 0x224c141846b0282 0xbe417b85671a2e 0x1d5c1858adc8eaf 0x2e0a0dfc2d5037e))) (q (q (w 0x7ba56ec2c50476 0x208a5c1c20d0412 0x22b269bcd211326 0x14c469b4d498fce) (w 0xc0c188848b0a7a 0xe7c0df853708da 0x345854d378066 0xb2c16687351a9f)) (q (w 0xf3c4ae805c9aa3 0x25762b282151a9a 0x208c4128a071a31 0x117c0ff828d0522) (w 0x183427f895d08b6 0x14c40e08d511512 0x122c62783430a7a 0x11b415a83330622)))) (q (q (q (w 0xe7c0df853705aa 0x33c24aecd370066 0x348c2354a899a22 0xad445f804d01de) (w 0xb6c6a58b8299e3 0x20da688ca390552 0x28e46888d211326 0x14c45448cf108da)) (q (w 0xe7c18185370a7a 0xbe417b81bf0066 0xb544ae875704e6 0x21cc2d5887a8067) (w 0x16942d08870837f 0x265c51241bf837e 0x146c30742d58c46 0x35720e7c1cf042e))) (q (q (w 0x1f623abc4690092 0x21ce2318d0100c2 0x3e243dccf30ea1 0x122c014495d801a) (w 0x289615d88409327 0x265a544c5ab1439 0x2204446815f112a 0x2b940b3826282bf)) (q (w 0x24143c74ae5801a 0x118c43982b0920b 0x183c28d826299e3 0x11a4048879e99e7) (w 0x348e09d80889a23 0x251269bccc903fa 0x98a6a5c85f144a 0x1594234820b1826))))) (q (q (q (q (w 0x1626a8c2b11a5e 0x348c2344d5395b6 0x13fc01a4d5588c6 0x355e217860f0172) (w 0x3b40798d530099 0x24c6a989d09ab7 0x17c6ad8465027e 0x158a4e8cb1706e2)) (q (w 0x1ed26a9c4ff038a 0x192a6aec42f010e 0x358e2eb8d618cbe 0xa4158846312ae) (w 0x13240444d658a7e 0x359e4398cc90822 0x35946b3846d1a39 0x302c1a280330606))) (q (q (w 0x28ac67988349acb 0x1242348b171826 0x14fc01483110562 0x359e1e487d899e7) (w 0x21cc6648d230821 0x210c274816a90e7 0x11b44988d051082 0xd146b28cf310e6)) (q (w 0x210660580330606 0x33ce236853519fd 0x33fe429812d109d 0x12429a8d1108c5) (w 0x20ca682c3110562 0xd144394d11825a 0xc0c4208cf31a0a 0x359c23148419816)))) (q (q (q (w 0x338c28448738c9e 0x2b966018ae499c7 0x159c58b81c5187d 0xa418882b10096) (w 0x2ad261fc4f714fa 0x325c2b185290376 0x10ac48184c5181e 0x1f4a481c4f714fa)) (q (w 0x19045e585630416 0x13dc53e8b6b0992 0xccc63e8c9794b2 0x210460580330a7e) (w 0x302c0198c8c99e7 0x32d611f8cb49a0b 0x35962e981bb0ac5 0x33cc29a8d0519c1))) (q (q (w 0x174c6b04d059816 0x302c420803312ae 0x18c0e548419a0a 0x10bc3c484d70aca) (w 0x2c5c609879f0026 0xac4024804b08d2 0x32620e5c0290622 0x2d5449c800f1772)) (q (w 0xcd619a8a0e8f13 0x33823c4c00d0f11 0x302c67985351082 0x20bc2d288328f3f) (w 0x158410785669083 0x2ee667f8856941f 0x28ac11687cb039d 0x12402585350bae))))))) (q (q (q (q (q (q (w 0x34e419983110ed6 0x131c3ec84691aaa 0x264c6788c0b0066 0x302c0cf41cf8f3e) (w 0x73e0e7879f1326 0x34dc18882b10ead 0x264c67881cf068a 0x325c26b41cf8f3e)) (q (w 0x34041a283331206 0x264c0198a7d187e 0x20d23abc1cf0f3e 0x131c69785d31aa2) (w 0x118c2348a2b0396 0x264c18882b10092 0x1dae04380348397 0x18343b5825d1069))) (q (q (w 0x19040f08d531892 0x46432e82ad16ba 0x7f43168d010112 0xd1419981cb0c66) (w 0x264c60580330eae 0x2c4a0e5c1cf0f3e 0x1194097813701aa 0xd140fe83490992)) (q (w 0x264c0e58b170562 0x302c316865d0f3e 0x1da20e5c79f1326 0x212a0e7c7d30f96) (w 0x20f4492875788fe 0x9ac0fd81b68ed7 0x131c3ec41b784de 0x17820fdc46508d2)))) (q (q (q (w 0x9be2b1899f084e 0x9ba213c3751741 0xdd45d141c5838a 0x1f2e50e8a028f3f) (w 0x2162420c8410c6d 0x1444445490395da 0x28ae15d883e9407 0x2bb6423847f1075)) (q (w 0x28aa5d0c08d0069 0x303c1304ba38b56 0x2e8c5124c3f82ce 0x25c450e4a258c76) (w 0x308c4924ba3924a 0x326623f88769847 0x2192678c47f1109 0x326442747578eae))) (q (q (w 0x139c2bc8ce299e7 0xc0c409881b103e 0x208c0e5853d0a6e 0x183a671c1cb0a7a) (w 0xa43164cff8ab6 0x1bd60e586510dea 0x72c37a853119c5 0x283c3cf87588deb)) (q (w 0x338e03080888eb3 0x34066aa8cc90fb2 0x16c02e80590f11 0x34be6aa84109a0b) (w 0x204a269c06309a5 0x354629e8d399262 0x17820e5c1cb0dea 0x3a2f0c561141e))))) (q (q (q (q (w 0x26d43b64d1f9a3e 0x26d623f88508edb 0x23143a98cf51045 0x1f9c6908d698a12) (w 0x35b60e4828e9ad7 0x34f2678ccf110a5 0x34f602d805d00b2 0x29ba0cec19d042d)) (q (w 0x34f250ac56f142a 0x2cf43954d6f8482 0x3a6b8c0190e16 0x347e27d8d1f0322) (w 0x175c0e74d738482 0xccc39c84fb001e 0x35c26bac873098e 0x35c61818d470942))) (q (q (w 0x35de1e583cf0a51 0x24a64e785a11251 0x3dc6ba8d251ae1 0x72c0198cc901ea) (w 0xccc64b49cf8a5a 0x90c3074c978066 0x72c27b87391ae3 0x2fbc39c4d75939e)) (q (w 0x35ee15486329af3 0xa3a6bec1cb18f6 0x7240078d7f81ea 0x29f45ba8d750482) (w 0x273e0e58033139e 0x11941c980ef0099 0x291c6bc4d7588c6 0x22226c0c1cb1a8e)))) (q (q (q (w 0x20d26c1c87d0eda 0x14fc43984c715ca 0x360412089cf0066 0x2b960e581fb01ea) (w 0x21f2439c03310e5 0xa1c14888230eda 0x90418189570386 0x36145e2800e9b0b)) (q (w 0x273c0198873098e 0x72c0fd80f51b02 0x7ee572853b15ca 0x6f414382a919c1) (w 0x18da439c2411aea 0x242c3cd8ae5837e 0x1e6e3a8874b1466 0x3c18784c102ed))) (q (q (w 0xa1c0de81c3009a 0x335c3cd8cf50522 0x67c25082410606 0x291c23480ef162e) (w 0x273c6c081fb10e6 0xb0a0cfc1cb0066 0xa446c141fb87c6 0x22043b6888c90e7)) (q (w 0x67e605819e99af 0x13fc2cb8987001d 0x231c46a81e90e72 0x331c2f881ee930f) (w 0x14fc4c3828712be 0x118c1ba89cf0066 0x31ec0e0846501ea 0x2c222f8c19f0396)))))) (q (q (q (q (q (w 0x34124c3c0f517ba 0x7a44c3826f09fe 0x70407a88c711aa 0xa1c120873884df) (w 0x7042f8853b04de 0x119463d8d7d06ea 0x72c01988c708c6 0x3512137c19f139e)) (q (w 0x132412180f7170a 0x261e09f80928be3 0x159a6b6c2411ad9 0x1ce26c0c46904fa) (w 0x2c5c62c4d858486 0x16c44b4c5997de 0x351213cc24304f2 0x13408c8739130e))) (q (q (w 0x9e414781c1038e 0x36042308d6d0f3e 0x11846c28288912f 0x1ce262ccc59130f) (w 0xcc62c4d878be2 0x3166137819f0396 0x3162529c24114a5 0x72c0198a530a76)) (q (w 0x27446a24c59833e 0x157402681190e72 0x361414781c1038e 0x31c46c38d8108c2) (w 0x28b22aecd810726 0x35e44e8c60d08c2 0x35b22aec55d145b 0x1572331c66308c2)))) (q (q (q (w 0x67c13786630686 0x14ec62c80330396 0x9bc33189868abb 0x35e40cf80330396) (w 0x72c0cf826f0cc6 0x361c44b49878066 0x28b46c083930cc6 0x9bc331855d130e)) (q (w 0x67c4e781cb0066 0x2fbc29c86c4833f 0x157629b819e84df 0xa2429882431a09) (w 0x266c2b346c588c2 0x11a468284f7112f 0x294c0cf86c517de 0x1b162ae80330396))) (q (q (w 0x1184144894717bd 0x1834131873c88c3 0xd42308469112e 0x294c36285f1006e) (w 0x1c02230c0330396 0x19345af861117d2 0x257c11d84331a9a 0xe407781c1050e)) (q (w 0x16c02c802300ba 0x231c2328c7b006a 0xcc529863308c2 0x183a230c19f0396) (w 0xf1c4e8853104f2 0xcc0e58663033e 0x225e27b8d048d8b 0x198c3628bef1b02))))) (q (q (q (q (w 0x1422362c0330396 0x1cec2738579160a 0x325c2f886ff0032 0x118414883030d8a) (w 0xcc0e586630aba 0x18441c98d308be3 0xaa4316804d0ca2 0xcc33185f10556)) (q (w 0xe4e230819f0396 0x16c6a688970ac5 0x7122f8c53706ea 0x72c2f884ff1a3e) (w 0x193a0e2c53706ea 0x9f40f481c519fe 0x31ec6be88d501ea 0xe4c463846308ca))) (q (q (w 0x67c0e5803308c2 0xe4e0b6860e838b 0x291c1378241050e 0x2fbc2988d0484df) (w 0x19e45714461948e 0x339438687151216 0x337c3cd861f19e2 0x34843f3853d061e)) (q (w 0xf2c1e784c10a52 0x70c0b6804d001e 0x90452f8287037a 0x1284181826f08c2) (w 0x291c23480ef162e 0x15bc5f6879284df 0x1c2c39d85370032 0x904604800e88c3)))) (q (q (q (w 0x2c5c13784c708c2 0x9be1818a4717de 0x351c6ba824118bd 0x72c019863304de) (w 0x1e4a137c1c5033e 0x6467a856f112a 0xc0c385873b0a6e 0x268a230ca4717de)) (q (w 0x1d74519891d19ea 0x335c0df86370ebe 0x1284181855d0fce 0x9ec148846119ce) (w 0x9bc0e28a4708d2 0x288a2aec1cb033e 0x14f46b445f18caa 0x1f9c69082910606))) (q (q (w 0x1574263800f0be2 0xa440cf846119ce 0x291c234827b162e 0x11860e5826f038a) (w 0x1424404856d1061 0x6fc31b875f1466 0xd2429e80d3104a 0xc0c062830f014a)) (q (w 0x8b2062c2a9009a 0x130400782170a7a 0x5a424d825b018a 0x183c2728cdd19ce) (w 0x18b432886110cae 0x9ec13e84610552 0x2fbc2348b1701de 0x72c01984a1148e)))))))))) (q (q (q (q (q (w 0x31613781c5033e 0x14f44118d4919e9 0x339c15485371a42 0x3146a38d7511aa) (w 0xc0c0e2826f0522 0x42062c19f0396 0x67e58b879f141e 0x7161e083cf0bfd)) (q (w 0x31417c8a391069 0x6e40ce81ee84df 0x220c59d878e833b 0x331c143446190fa) (w 0x17fe10381ee8abb 0x60a2aec55d0bed 0xc3463745f78d52 0x15b4230430d8c66))) (q (q (w 0x2042230c87d1106 0x83c29446639472 0x18da354c1cd0416 0x23143c746c5944a) (w 0x222443e85731a4e 0x67c1378303108a 0x1bfe06282f705f2 0x1bfc2348b171a05)) (q (w 0x31417b801504de 0x14442b98c2484df 0x1bfe422888910fa 0x20c238ac4e910fd) (w 0x9ba3c9c6370b56 0x1e3c40e479b8a6e 0x20a23cfc7511466 0x1e7c450483188fe)))) (q (q (q (w 0x14f41818d211046 0x1e6c17c819f04de 0x177a137c0c505ee 0x1314008479b879e) (w 0x14c468348958982 0xaa44bc3031a5a 0x11a458b860f04f6 0xbdc17c826f0c66)) (q (w 0x2f7a062c0c5002a 0x255c66e426f8476 0x6f4147498780b6 0x90c4c3499b8482) (w 0xd14627899b0da2 0x72c1cf831108ba 0x222a4c3c0c50066 0x26543a5890b0c6e))) (q (q (w 0x128423689cf9112 0x132424588930b3a 0xbe450784270022 0x28964c380c508b6) (w 0x18dc3af86e91a25 0x1324250846d1116 0x1e0e3c1862e945b 0x22540088a251459)) (q (w 0x224c2138a0f0b3a 0xbe4062845b0606 0x14bc4104427930e 0x28b6230888a944b) (w 0x234a4c3c30b130d 0x82c2ff48d38552 0x11b418189a48bff 0x3144c38c0b084e))))) (q (q (q (w 0x12841818a2c930f 0x109c4c384c31816 0x1e1a4c3c537084f 0x72c4cd86d10486) (w 0x28b6062845d0066 0x2b8e0628c4f0616 0x29fc0e68775112d 0x5c29e8531008e)) (q (w 0x2b8c1888055093e 0x3141cf803309a6 0x207244bc987084e 0x20a440b83e30586) (w 0x8ec117881b104a 0x29fc69c84a10da2 0x134c17c853d0a62 0x225c45f848b145a))) (q (q (w 0x109c062845d0066 0xc2c39e4897930e 0x1b4411d899b0486 0x1bd618586f48e7b) (w 0x313c019845d0e7a 0x208a39ec897018a 0x283c516cd6b053e 0xc4429e85310022)) (w 0xe7c181873d00aa 0x109c4c380c508b6 0x1cf644b84c9098e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,9445872493556225515707),(4,12175256455500821782597),(5,7748737179928536990979777603788882),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,9335011874682304741522),(17,106663500726409),(18,85772108734610),(19,1400997),(20,121510263562434),(21,851282594758877330),(25,1062977619862528191),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,11275534473),(31,15089778950057228369924),(32,130306960498860),(33,819753550150434983),(34,89620667891861),(38,13691617436),(40,14794640053176776130566),(41,1896075923175522374),(42,124808798503109),(43,1711436585461702741),(44,106663500832914),(45,106664373272722),(46,113812473921682),(50,16107577515),(52,202317723713553),(53,486442641329258546),(54,140200283398310),(55,1878051627987542084),(56,193141617416390632146481496068),(57,995400533492850834),(59,1540282755445858323),(63,1270064574820999191),(68,102265185853589),(71,11275329595),(72,128658296758419),(77,1243039678521843730),(81,131955422773452),(82,116558702747794),(83,116558702772373),(85,152834129715218),(94,819742003801809042),(95,963857191877664914),(96,963870386017198226),(97,963870386419859607),(98,1062977619929817285),(100,990909029164458135),(133,126940605530679197676290068),(135,932350138709885086),(149,1342132618984276011),(150,69827377897575),(152,972863291687862408),(165,10805821596),(166,10805821592),(167,10805805208),(169,195720317820963),(175,9372081025201866506308),(176,37783101309053563436679236),(179,113261375971486),(181,563012082405703748),(187,76171477301774765736493124),(188,11275640994),(189,11544076450),(190,11544101029),(193,161631296610338),(203,819750800968704162),(204,1035923583082487970),(205,1035927981531652258),(206,39549320100205198233345256197312585897),(207,71335294344912241560207555),(219,6369414459848786694579663816376346),(223,1080992568865448047),(226,9445818463006825767088),(229,8707912661913830965434),(231,589329282504779927391449628818),(234,1342130966160039973),(235,1148521271623344298),(239,1513271052884099148),(251,27985068067),(253,38387342839918694645801010),(254,1139531116745236628),(255,1121518367436087494),(258,131954080358574),(271,1369155862660497452),(275,97318457409704),(276,131953275027628),(277,131953275027624),(278,131953275011240),(290,1017915782582255762),(293,25502392365),(298,124257633230999),(299,113262516822174),(311,13020651699),(313,1053962722549948575),(316,2832521350502626051332567434476925905477722274),(333,114859537981652103437107245),(336,20770769650273719131777556246398287876),(338,1085496718383702214),(339,25502392349),(343,16912982202),(344,14228742341),(352,21103076649220553042591711637287256068),(353,4685954936513512489010),(362,1711496513744511068),(363,1121514519010992287),(366,25692219484141622464217094),(377,445897599560597508),(388,1459212463857246274),(390,626468994619286449688080244892),(392,116561924366530),(396,28253503523),(397,1468229558850871362),(407,1035945575865442498),(410,107603770026730503929839684),(416,8892402629996254372016),(450,7343049350197241128486661276581930),(456,16107839691),(457,11946778787),(464,1540282755446251587),(470,1657386792527847503),(471,210015244394575),(476,1860056470931521615),(477,7010605019007691284634),(478,9298239999120672194769),(479,1044953874698895496),(492,1121523314097201315),(496,927843789497942074),(529,31133455808773400576704534),(531,9150648038180068745413),(560,9150666053121890566212),(571,1531273906789957709),(574,12987079847172446527565),(579,208915598581789),(587,138553297944788),(589,1144046262788374758),(602,1540287703517159503),(606,4169446102448839639090),(607,1720444884026581023),(615,139652943790294),(617,139652943757487),(620,178126521458757),(625,23623090193),(629,1751954682080706564),(634,1896074272699867186),(641,15385147558010427162674),(646,614088990132462232944052502596),(648,136353804181599),(675,120960709206212),(686,5213176025664354454326649908707496),(687,8670992153819391287450),(704,1657393389933281325),(706,7768477352751632656509890348580868),(712,139104396091548),(713,23891599365),(714,138554573168874),(715,71939757254703061325463715),(716,131957302050973),(730,1720444883556876367),(748,118210252169363),(749,23891632173),(752,628946084214071732561583390922),(753,9408681751339450286230),(760,1148554810351902895),(763,218256145440802),(767,8707709975739732648100),(768,23575750718060684598444038),(769,1148557009912447198),(773,237501088940082),(777,977398227597959314),(816,14351864145614343290884),(817,15168135336),(818,14499438098204019703812),(819,118780098034396914232901636),(820,14647012050793696116740),(821,14794586003383372529668),(822,14942159955973048942596),(823,14794631044877875544068),(824,15089787958356128956422),(825,4612194985665668808784),(826,572015983461122086),(827,56630687997957),(828,3514709),(829,3547457),(830,25703719004),(831,14315015698961427202052),(832,14499483139698522718212),(833,14610163604140780027908),(834,233103042428978),(835,14942204997467551956996),(836,231453774987314),(837,14351918195407746891782),(838,145655974592827369775372087065332959723524),(839,14610172612439680614406),(840,235302065684530),(841,186925366026245),(843,279798931323641768027426439172),(844,3252503),(846,3186971),(847,3219739),(848,10441154401987918348292),(850,3514711),(852,70730683861140239514165410),(854,3186987),(855,3219755),(859,3416373),(860,3449141),(861,1657386792661917765),(862,3416379),(865,3547451),(866,14094366441083222614110),(867,1053968769662468258),(868,3383643),(870,1342104577746755623),(872,855786745484386458),(874,2711877),(875,3219787),(877,10441334570166161858626),(881,7047457964312231051411),(883,9408974521053518610654),(884,3449173),(886,1058467972921188506),(887,3383639),(889,1765472632016846924),(890,77077728913094524792250554),(891,3514715),(892,3416411),(893,229254751731762),(895,9298276034514425167999),(896,106663500775570),(900,3514721),(901,1053948976305422442),(903,3416421),(904,3615985224646304251954),(905,3449175),(906,138554169589859),(907,1896069325300359218),(909,1139543212782231701),(910,495455339551440964),(911,3383659),(912,3416427),(914,3481963),(917,1144020968852832382),(921,3481969),(922,9408897943914786971846),(923,227055728476210),(924,136352462291090),(925,1135013769598091388),(926,76171034548385752337268933),(927,954869784503271508),(928,963876983758012502),(929,72846340961481333518287016),(930,1071985919098699949),(931,8670987648569087393987),(932,16711999641),(934,126039814934830801083924548),(935,16711999701),(939,1135024768069378134),(940,5152326321881675633144492078096586),(941,71939757254721205549359317),(947,76171182144862937689981130),(948,8781690634857503539346),(949,14020489382900232331350),(950,1035896640953155644),(952,1139531116543770772),(954,995399983804268701),(955,118761551593629),(957,1071984270166769859),(959,7969952820926124441736),(960,15772180658),(961,626470506366955877318346227900),(963,9371950409822120460434),(964,628949711139081997844359790750),(965,131957099831405),(967,195720318378052),(969,14094366414690983927902),(970,9408956483561976160414),(971,17613853160288775911932482322849480708),(972,567647814427707091306314769947308067086340),(973,9372026984762365960366),(975,1716000112163782724),(977,109411956125732189210689610),(978,14094393464879741657182),(980,210015244501051),(982,1612358492768493606),(984,1035950524204638402),(986,972895730032459922),(988,1720444884026613847),(989,1085498367583994054),(991,8670987650768714547362),(993,72846562340430665466871964),(995,72846562340430663319314588),(997,1720492717882990702),(999,136351724134502),(1001,8781690634858308944030),(1002,117658147291287),(1004,128656686538949),(1006,208915598639181),(1008,16712081624),(1010,8080520683831013228691),(1011,15705358435),(1012,116559172567189),(1013,1058467972988494019),(1015,8781695141208057561246),(1017,8486358058452586397846),(1019,2292105426830165765949484571869188),(1048,116560447381597),(1056,14094393462680718401630),(1079,139652608213087),(1081,9298276034515498934340),(1085,14057472952934595534916),(1095,1040438728588681385),(1096,972895730301067417),(1097,1071986469458452675),(1098,1004423127856865454),(1099,76775497458193066924622021),(1100,14462598659850004201478),(1101,1582191371073917402547305542893572),(1102,1017933926202114243),(1103,136904701624535),(1104,25502392428),(1105,25502392433),(1106,1148538865957069002),(1107,1148547112361484495),(1108,139104127639708),(1109,277323052425806752179342671878),(1110,209464213651524),(1111,1541626551262151142884897198227460),(1112,999917328065355935),(1113,1062978719374139562),(1114,1612350796187099174),(1115,1148557009912316094),(1116,4612194985665668710460),(1117,1053959969072562271),(1118,1139541013624758459),(1119,139103053766828),(1120,19948973299755241034530820),(1121,15772475570),(1122,3481957),(1123,999920078253678739),(1124,8154316667325106069658),(1125,1148548761293119647),(1126,3481959),(1127,1148557009375576286),(1128,1148557009375445199),(1129,9334908288042316177562),(1130,8191345281054270775475),(1131,140754468577483),(1132,1630363545428901930),(1133,1153060609002922204),(1134,1148554810352320734),(1135,131404995747998),(1136,3121515),(1137,68726859587658),(1138,1630371791967707210),(1139,1085496718316355754),(1140,1148549312122773662),(1141,1630365194897940522),(1142,1071985917487964323),(1143,1085495069048692899),(1144,1342104578082299938),(1145,1121518367436087446),(1146,312071340344536793053234263152011549192619384494931972),(1147,195720318345252),(1148,3383655),(1149,118211795796118),(1150,1040455773166313638),(1151,995415378645057725),(1152,3137879),(1153,1144031967324389459),(1154,210563725353028),(1155,208915598630972),(1156,1148538315932745878),(1157,3383679),(1158,3416405),(1159,187473981096004),(1160,3984938119419493122068),(1161,1044962122310926447),(1162,986406529182982294),(1163,210015244476475),(1164,1148557009912258773),(1165,136904768676053),(1166,3416445),(1167,1153061708514517182),(1168,1540282755714834502),(1169,1058466323385409690),(1170,208915598639163),(1171,186922815889413),(1172,4685981960860928294960),(1173,227057674731582),(1174,1058466873409560730),(1175,1603350194404778020),(1176,17047027771),(1177,120960776315085),(1178,1612398075388420194),(1179,1153058409979633880),(1180,1035941175671111782),(1181,194072326029406),(1182,1071984270166999255),(1183,1153061707843354831),(1184,1153061707843297487),(1185,118211795869846),(1186,210015244443710),(1187,1148521271623344282),(1188,8892402627248079167657),(1189,1612358493171146790),(1190,196819494158374),(1191,196819964190790),(1192,1612358493171146822),(1193,3121493),(1194,8080529691030267969683),(1195,1148554259388391598),(1196,423388948346871837),(1197,195729781760005),(1198,7600896323567142273179),(1199,71939794188723605458084010),(1200,1414199006632304666),(1201,208915598811195),(1202,9482770506747238752425),(1203,2941285),(1204,1724930340168548422),(1205,227057674674238),(1206,1148554810352296158),(1207,136904768675993),(1208,3137917),(1209,16712007833),(1210,5),(1211,210564866211932),(1212,17181909145),(1213,1071985919501590726),(1214,8892375605650315206863),(1215,968391031162069145),(1216,127008827916394),(1217,77380144830941916288123055),(1218,1040435979809480854),(1219,8892393621148135022789),(1220,9445872496305608679618),(1221,1144034160576274525),(1222,8560329682332281020552),(1223,1153060609002741948),(1224,470968576149796767899684002923542193684484),(1225,1139532216458059970),(1226,25502392412),(1227,208915598762076),(1228,1044931882117308552),(1229,855786745148760218),(1230,1153061706769293471),(1231,131405465313438),(1232,100065961246871),(1233,107603696185707707914534980),(1234,74962256307222364193259588),(1235,208915598762044),(1236,195720251088973),(1237,1724210337328127398455371941068804),(1238,208915598770261),(1239,208915598762069),(1240,117571246064808974679588868),(1241,208915598630971),(1242,1053958869426716765),(1243,210015244632151),(1244,1720444884228071511),(1245,1612358492768493638),(1246,1148557009375559900),(1247,1148557009375559868),(1248,70730351788226115544826010),(1249,70730351792736862132076738),(1250,208915598639149),(1251,8781690634857772146851),(1252,1531274456680013844),(1253,1139532766214004938),(1254,1044949475913695303),(1255,9372081032897374175324),(1256,71032767728592055201939643),(1257,1585317652476911696),(1258,1531274456680013892),(1259,75263823616291722141278360),(1260,1044957723593662600),(1261,172627486793754),(1262,12483739699),(1263,128658297348243),(1264,103916332523676),(1265,7969961814378463568008),(1266,1071986469458731210),(1267,3449191),(1268,563001636642488379),(1269,16712007895),(1270,1148554259388358830),(1271,195728975347780),(1272,1720444884228038743),(1273,1724930340168572950),(1274,140754200223913),(1275,103914050592914),(1276,12765845008632473411666),(1277,1612350796187099206),(1278,140754200436905),(1279,117269973957713831009583108),(1280,563001636642324512),(1281,139654621479007),(1282,8818115693112499880028),(1283,210564866080828),(1284,563012083210747952),(1285,1148557009375518942),(1286,140754200436967),(1287,1062978719843958959),(1288,70730351788226115544768659),(1289,71335294326897291684176051),(1290,37783101322572609528234026),(1291,195726291075170),(1292,1711436585461702748),(1293,33249260510085932840009798),(1294,210015244632123),(1295,846822926517796884433173405778),(1296,1153061708111864030),(1297,1153061708514156719),(1298,136355616989415),(1299,4685981958111276711986),(1300,1148554810352271576),(1301,1035930177400258623),(1302,9298240005718479798340),(1303,70730351788226115544473747),(1304,188574767890526),(1305,3449189),(1306,8597155634077945241749),(1307,16711852201),(1308,15168135351),(1309,1040435979809603747),(1310,855786745819873430),(1311,1049457474862760073),(1312,13758865594),(1313,139103053717676),(1314,1076488965346123938),(1315,128657827389637),(1316,136354072600669),(1317,1040435979809603753),(1318,1148548761561784510),(1319,196819964190758),(1320,981901272838471763),(1321,1058450378654703779),(1322,1720444883825385566),(1323,1720444883825385563),(1324,1148547113099706558),(1325,208915598770267),(1326,1121489226686472342),(1327,855787295844130979),(1328,761196308224721044),(1329,14228349077),(1330,140754200363161),(1331,140754199847065),(1332,1053958868621434964),(1333,3121495),(1334,119860995530845),(1335,1711436585461702716),(1336,1540300897656692806),(1337,140754602672223),(1338,9335110951675620638893),(1339,132507057873052),(1340,1004406083547447455),(1341,972870438983245972),(1342,1062978720179642575),(1343,42207857228854686786719680753169031342),(1344,71032583247640517277892755),(1345,138552223965340),(1346,138553297895613),(1347,1040435980078080169),(1348,1720444883825385531),(1349,1540282755714834454),(1350,3858156880637391879129872562009310750438457350),(1351,126458199302230),(1352,12212041833064035303428),(1353,1139547609620979860),(1354,186922681647181),(1355,841829151022686818468096434180),(1356,3763473600043745951748),(1357,4685914397519326462002),(1358,210015244501023),(1359,228706942173243),(1360,17181909223),(1361,1630365194897940554),(1362,70126220951329077374369958),(1363,229254751731771),(1364,17181909160),(1365,8191345281055881461912),(1366,140754200354969),(1367,140754200355029),(1368,140754200207513),(1369,15121510078609214046209153087049875460),(1370,102266125508775),(1371,38365611197765780921311502653806152128594427559940),(1372,968378385771675801),(1373,193528073011292),(1374,999917878961954969),(1375,999917329071923353),(1376,1153058409375523029),(1377,14647124667723489001476),(1378,140754200223897),(1379,14351949740946371952644),(1380,14499559723433250127876),(1381,70126184012817579743232136),(1382,1153060608599883932),(1383,13355938164155175510058),(1384,202317723713613),(1385,69823657405488098287272086),(1386,193520355418141),(1387,1896069325031907378),(1388,1540282755446382614),(1389,1071986469458256035),(1390,579413671530262612657850040474),(1391,7708093142835769205412838427287602),(1392,16644915299),(1394,14094393464882962882654),(1395,127008022667414),(1396,127008022913177),(1397,1144020970262388862),(1398,1135023666812919866),(1399,2089303612203088261587729672962052),(1400,14499523693536048365572),(1401,1540300897388240918),(1402,1085498367583994071),(1403,4685936913318104653894),(1404,186923151433747),(1405,1121518367435841689),(1406,1387155418434011165),(1407,1540282755445907475),(1408,1121518367233720404),(1409,1117021365884412015),(1411,1711436585461317677),(1412,1117005968963780754),(1413,927837192025522322),(1414,104465886994595),(1415,208915598581819),(1416,990912328102273181),(1417,10403119253),(1418,136905372786904),(1419,120960977551519),(1420,12765570287405265018909),(1421,15772041379),(1422,15772082339),(1423,1144036915529965726),(1424,15168102547),(1425,186922815889437),(1426,202317723713581),(1427,231454110531634),(1428,9187446923243293974664),(1429,1765458338164301890),(1430,1540282755446382662),(1431,1540340480276619349),(1432,972864391199506568),(1433,1878059875398467634),(1434,1720444884228071486),(1435,188022327492615),(1436,227056332455986),(1438,572019282264440900),(1439,15168135331),(1440,130304812990620),(1441,116559507546195),(1442,187473309876274),(1443,14056842373115293614154),(1444,85772108750997),(1445,12765570287955625025562),(1446,8892389116999288766630),(1447,113261375897752),(1448,120960709206221),(1449,8560262136585549848729),(1450,1135020367473262716),(1451,465523393665051477904529331194994664538116),(1452,8855513644349823500479),(1453,14966595740),(1454,120960977592474),(1456,209463542431794),(1457,1724175665335251888982071854546948),(1458,16711876777),(1459,16711491737),(1460,1121527164602957990),(1461,1153061708111863998),(1462,17181909233),(1463,16980582641),(1464,25502392405),(1465,1004406083547381919),(1466,1062978720179380399),(1467,208915598770235),(1468,122060220342422),(1469,117572721930475793989894150),(1470,5050909321196418182810300444950690),(1471,136904701575337),(1472,140754603065439),(1473,8707723493685574607012),(1474,9408897926320587399322),(1475,1144045709810909342),(1476,8670825501388973662362),(1477,9408924972110828609702),(1478,8781695141206178521257),(1479,1531292598890307604),(1480,1711436583985127484),(1481,1076486766054400162),(1482,589326561757584993423820439710),(1483,1148548761762881719),(1484,1148550411768807614),(1485,131954214576300),(1486,8191322751511396016295),(1487,1148547112294277310),(1488,106663500800151),(1489,572025879535517755),(1490,8892393622247847977167),(1491,1531292598621872196),(1492,188022595969046),(1493,1148557009375445182),(1494,1720444882751512638),(1495,1153061708312830135),(1496,9187518994583777738888),(1497,1540300897656692758),(1498,1720444883825385534),(1499,1896085267950510102),(1500,9298240003518248247380),(1501,1153061708514549950),(1502,9408807852129016660127),(1503,188022595969094),(1504,28186746988),(1505,1153061708111470767),(1506,1148557009375183023),(1507,1148524568480202803),(1508,1153061708514443471),(1509,1148547113099509926),(1510,113261912899742),(1511,8781695141208057569449),(1512,1896074273907949618),(1513,1153060609002799291),(1514,120960574496915),(1515,1121517267924459716),(1516,3137883),(1517,1541626553378140289119067767357444),(1518,1148547112495440047),(1520,1153061708111732943),(1521,8486326530506013032598),(1522,138551150084245),(1523,71939794188745597435625671),(1524,65289890285396626838331528),(1525,57430913249739798144680103),(1527,990912328102273171),(1528,25636626463),(1529,210015244443679),(1530,4686036005154961473596),(1531,107212853936277),(1532,855784546461098147),(1533,8781713157805590405283),(1534,120960574496916),(1535,886430357797319781767518675042),(1536,972870439050395798),(1537,855784546461147305),(1538,999917878961758361),(1539,1135029166586626245),(1541,16644972777),(1542,195720318345284),(1543,113261375897751),(1544,1153061707239186583),(1545,102265051635863),(1546,1080966173539803194),(1547,1135028616360984749),(1548,8191340768108593004690),(1549,860289795624386711),(1550,4612172461069388365874),(1551,37782916801080429829070898),(1552,1053963822665654466),(1553,572025878461775931),(1554,572025879401316411),(1555,887277853652828252),(1556,1630414673927848043),(1557,38387453497865138430525490),(1558,572025879535648827),(1559,571994493996662073095202496662),(1560,999920078253711519),(1561,122060220833999),(1562,120960977461407),(1563,1148544913472209071),(1564,7932955736241568268435),(1565,119860459299015),(1566,67103537435891880705867922),(1567,927845989125308574),(1568,1076460377775333538),(1569,1148538315999994054),(1570,121508518387863),(1571,631421661544606689548570247354),(1572,9335124487216131555484),(1573,9187518994583777738920),(1574,633902376736029476273035395222),(1575,121510733455532),(1576,9335137999664885350570),(1577,8781695141206715383966),(1578,1148545463832141990),(1579,132506654990502),(1581,129207851352210),(1582,9445881488109351452819),(1584,5131989433243117727418520215707794),(1585,563010433741979690),(1586,1148557009375428795),(1587,208915598811227),(1588,1139532216055341243),(1589,1148557009375371451),(1590,76775312801574203954585758),(1592,139101912670395),(1593,1153061707843092655),(1594,7969930297429825224856),(1595,140204444623064),(1596,140204444623061),(1597,8670969634721742938284),(1598,139654621249704),(1599,1040432131183288470),(1600,77380661380285835404099735),(1601,9408915964910835785879),(1602,1148544910854865071),(1603,229256563884123),(1604,127008827957394),(1605,8855482086162989105288),(1606,9408974521053518479550),(1607,963883581633183830),(1608,8523364145386782736542),(1609,77077839584549566758051999),(1610,1085498917339250839),(1612,1135033556780425301),(1613,9445818463005819003055),(1614,1040456322922487991),(1615,8781690634858913095846),(1616,72241878051680066983215262),(1617,631421359645211193615417008303),(1618,1040449724778561682),(1619,855784545655709849),(1620,1148518521434792089),(1621,1148544912465404070),(1622,855784546259771542),(1623,972894630654967954),(1624,1148531167764930743),(1625,14020660539480906481850),(1626,106664910282911),(1627,4612172441275964211226),(1628,69823399110542519071654035),(1629,579423343010606505986220114079),(1630,127008828211346),(1631,8560244127685068505224),(1632,860287595661549730),(1633,1148540514955870382),(1634,12544767872495180750916),(1635,102816351060133),(1636,1053963273782206618),(1637,117659959255191),(1638,11946746019),(1639,8781708649257825312970),(1640,1139522868595876012),(1641,1144052860529279192),(1642,8707921672961711890605),(1644,1139540462862434491),(1645,594282552417099288242006851748),(1648,1144052860462170342),(1649,113811936993429),(1652,1144046261109653599),(1653,1035945570563047519),(1654,76776087785532470976643167),(1655,1144052858179518559),(1657,1135033564162474077),(1659,128108004565189),(1660,963886880972759098),(1661,1053968770869780564),(1662,1080981572541087827),(1664,8634067138823836876949),(1666,76776087785532469634416786),(1667,9372026979811341959293),(1668,9372081028507381481640),(1669,1711504210325905500),(1670,139651869827258),(1671,1148531167496429731),(1672,1080963974650896487),(1674,136353267695774),(1675,1062978719843868847),(1676,115461787800176899405111358),(1677,1148531167496462499),(1678,9298276037814301458500),(1680,138554573144173),(1681,122608030015637),(1682,15503679651),(1683,233104854581307),(1684,529902416745334137756664234034),(1685,11585672273255928922138),(1687,8117553799512148492474),(1689,67405695090315592111341726),(1690,572019282264383556),(1691,5132029053067990172542396003819706),(1692,17047175336),(1693,1053953926456688786),(1694,628946084140266739667064602770),(1695,9187478466035421986971),(1696,563009331210444826),(1697,14020606488586916700220),(1698,67405731997299143102152851),(1699,70730351792736861527957666),(1701,14094366432287129591914),(1703,113261375979678),(1704,139654688743610),(1705,8781713157804248031390),(1706,990912328102264981),(1707,71032361864182091096711346),(1708,8191340768108592988311),(1709,589330793994154389098380648603),(1710,7969961822627082551445),(1711,549711574101294567828900757660),(1712,9408974521053518610622),(1713,77078319276470423988453551),(1714,9408902456311715061933),(1715,131407344656581),(1718,1058450378587398298),(1719,5152326321277065131352594903883922),(1720,15168135315),(1721,8523323606392395554974),(1723,1040455773703495846),(1725,1139540462862295213),(1727,8080529691030267969695),(1729,9298276034515497943100),(1730,1116999372766601378)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2314682,get4 s2314682 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2314682 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b8e4ea83e31689 0x1cf432883450c2d 0x334a39ec427112e 0x109c39e84c3130e) (w 0x225e062848b080a 0x34e451688d3117d 0x10bc02a8c0f0bc2 0xd14199853d0a62)) (q (w 0x130c26084c5112e 0xcc18189870e7a 0x31422e845b073e 0x36143684427884e) (w 0x313c2b3845f1336 0x1b4407b87388e7b 0x70439e860d09fe 0x90c69d4897989e))) (q (q (w 0x261e235899b0da2 0x9040de8873050d 0x225c4c380f70e72 0x109c01983030396) (w 0x21ce062848b189e 0x224c2ce8a03139d 0x21ce18588729127 0x10c601c80350861)) (q (w 0xa2a44bc1b91729 0xdd44cd86d104f2 0x9e666a81c108be 0x13fc36880f71a09) (w 0x122c62782790c1a 0x273e29b887284f3 0x313c13c81c11165 0x1d746768ae484f3)))) (q (q (q (w 0x1f9c0af874d0a7a 0x11b4019830304f2 0xccc0ff89cf0916 0x57e4398427018a) (w 0x57e0af830b0395 0x2c2a13cc26f0da1 0x3d407b8bdd0e6a 0xa1402d8cda8e6b)) (q (w 0x9ee663824104f6 0xa44411887b0c4d 0x183c28081bd050e 0x3dc39a8d2104f6) (w 0xd0c185853d04f2 0x122c627846d0606 0xccc0af80331732 0x1bd44398427018a))) (q (q (w 0x17fc0cc415f82be 0x9ee2138c0684f3 0x225c2ae428582be 0xcc29d862f0bde) (w 0x22fc15483430666 0x109c142846b01ea 0xac4062839f0622 0x8840ce455d82be)) (q (w 0x14fc24d83d10022 0xaa466a80f50aba 0xd0c02a83330066 0x109c142846b117e) (w 0xac4062839f0622 0xc0c286419d82be 0x22cc0f087828687 0x22fc02a846d0686))))) (q (q (q (q (w 0x67419983451abe 0xc4421382850922 0x57c15880c5073e 0xd0c2f089a48687) (w 0x6746af80f900c2 0x154199846d0606 0x11ac2488015068a 0xe7c1888427050a)) (q (w 0x6760af82b1018a 0xd0e66a8b991349 0x294067c0cf1015 0xd0c60980f9025e) (w 0xcc181819d1886 0xd1402a833308da 0x22fc24880150692 0xc44213828508d6))) (q (q (w 0x57c15880c5073e 0x20a45718816833b 0x28e43f3860f045e 0x154236830319aa) (w 0xa1429e82b1117e 0x3141cf819d19ee 0x14f469c842702be 0xa140ce88b7033a)) (q (w 0x1cf20afc4270066 0x28940af419d8382 0xc4666a8d1c850b 0xc4417c84fb0e71) (w 0xc0c23580f7050a 0x109c0628c4f08da 0x672142c27b02be 0x117c36889870c1a)))) (q (q (q (w 0x9ec627828505ee 0x67606284270066 0x3e448a86ff1115 0x11ac0898c13002a) (w 0x2454449833305ee 0x11ac0898c1301f2 0x6740e5801505ee 0x109c062846d0666)) (q (w 0x14b421589a4833b 0xac402a8cd5068a 0xe7c23683030666 0x122c45f815f084e) (w 0x14d463e80c5033a 0x3d4235405582be 0x2e6432f419d8022 0xcc21380550c9a))) (q (q (w 0x122c67b89a48397 0x15452c8b990396 0x31423680330606 0x57c298815f084e) (w 0x1560258c168067 0x313a062c3730021 0x227402e41cb8da2 0x4741ca849e84f7)) (q (w 0x1b44144846b189e 0x18e2142c0f7118e 0xf342f042b192ee 0xbde1bb83010ac2) (w 0x3a188c2430fc9 0x904147821701ea 0x33ac5da88ba8687 0x3a213c90b1256)))))) (q (q (q (q (q (w 0x11aa286c2c7058a 0x2f222aec28106e6 0xb345e645e1898e 0x351446345ef8596) (w 0x1bd653589948bff 0x17ba37fc37b17dd 0x313c23245ef8592 0xa6411882688e6b)) (q (w 0x10cc19d842c8e7b 0x1cc44f389ba8e9b 0xd21dbc3ad076e 0x1c943b04783815a) (w 0x2e418f80388fcb 0x11b4614846290e7 0x21ee390891d132e 0x224e20a84431625))) (q (q (w 0x57a1d9c3b30011 0x1f720afc30313de 0x22fc63d47dd8906 0xc40178518912f) (w 0x22ce0e0804c913b 0x22ca3a3c4fd0e8d 0x22ce144828701de 0x334245bc6df03bd)) (q (w 0x1452459c8b314ea 0x313c63d48bb8756 0x77c0a384e09257 0x90c14249779132) (w 0x13fc1208596939f 0x13140e3800c8b2f 0xa14491828f13df 0x25da512c0f70486)))) (q (q (q (w 0x3bc23546e18dc2 0xa14371800c92ef 0x11fc39f42858486 0xdc408d804c8dc7) (w 0x13f41bb8744945b 0x3c2df8d5294d7 0x26aa571c4ff174a 0x100e20183fb0132)) (q (w 0x2fe24d5c24f07fd 0x18341464b05847a 0x117415481c119aa 0x35c2585c8bf08b6) (w 0xf8c4144b3b93be 0x4446648414968b 0x236c31685910e36 0xa1a38dc48b131e))) (q (q (w 0xd6423341b98372 0x2d7e118873688cf 0xa325cac20d0511 0x71c1884b998482) (w 0x2184096886497bb 0x214c096885697bf 0x2fe66058ce097db 0x24aa0b7c1c902dd)) (q (w 0x28c1a74c098e8a 0x16940af8bfe869f 0x242c4204bff89ce 0x179c1e98bfe982f) (w 0x1d8451989e70e66 0x18bc5fc4bff8ebe 0x22a424886309853 0x302c5fc865d1852))))) (q (q (q (q (w 0x31c4247862c9853 0x55c0fc88c098b3 0xbbc6958269010a 0x1a2435e894b12a2) (w 0x28743af875d13ce 0x1e3442282bb0462 0xbbe2d284e70f82 0x197417788bd18b1)) (q (w 0x21d44418c290522 0x1032177cbf91816 0x2af441a4bf98886 0x2ffc52a84a11406) (w 0x21d40df853f0076 0x220c177887d0ada 0x2b5416e4bff9816 0x1c2411a88f71853))) (q (q (w 0x1d7c3b182c31466 0x218c2308ae507c6 0x110c21e88550a22 0x220c43e856d17fe) (w 0xbbc3e087ed10ea 0x3dc02e42ef9816 0x123c638862e88c3 0x2ffe5898cc88a23)) (q (w 0x103262ccb130821 0x14225ffc41117fe 0x18c262fc8f705ba 0x22a42488c6f917a) (w 0x317e2738c5e98fb 0xb72177c2ef1015 0xbbc4454c97812e 0x293c0fa85e885df)))) (q (q (q (w 0x7d646687330b52 0x1cfa663c0af0069 0x13246184cd1801a 0x334e26186489863) (w 0x335e32585e11a1d 0x157e07b855f0621 0x67e27e8377033d 0x16a66dc5bb0c91)) (q (w 0x214266ec2cb0b2e 0x2bb45bb8573161e 0xb3c3254cdf85aa 0x444e04ce58b92) (w 0xbfc12249c192ba 0x2d7a122c015002e 0x26d443f4ce787c6 0x33b600a837a936b))) (q (q (w 0x20d20e5c45d0395 0x54c4604cf1859e 0xb3c2f08d149183 0x17243254cf585a2) (w 0x2e9653b8ba499ef 0x302266dc65319b5 0x14c3a84c0986ea 0x33fe12181ca80a7)) (q (w 0x11aa5e2c2cb1789 0x4344ae4d03872a 0x273c02c410d825e 0x33d4325412f859a) (w 0x34761d184629a27 0x333a68fcc0b0cbd 0x4f406a4ccf86e2 0xdd43b34d2d8266))))))) (q (q (q (q (q (q (w 0xc4c1e983d08ecf 0xbba698c5e706b2 0x1d1268fcd1f0c92 0x13bc3d1474586ea) (w 0x32361688c8c8f47 0x28bc235839508c9 0xf346234a2f811a 0x18402f85dc988f)) (q (w 0x156c6ac825c9a77 0x224c2064d458c1a 0xdcc07c846a9127 0x193a1b9c061002a) (w 0xb3c3274d4985a2 0x43e030810e9a9b 0x3e46a9c5990c65 0x35666a480910056))) (q (q (w 0x205a6afc3c906f5 0x2074277881519ce 0x16a45044ce79036 0x2b5c4314d698436) (w 0x1e563ca864e9ad7 0x298260fc47f183d 0x202c23580ad0112 0x353468a814b06ea)) (q (w 0x1ce441a80899a92 0xbbc605853f09fa 0x22fc2c78adb0922 0x352441a4d759a3e) (w 0x35d43a28d651a2a 0x347c45f858f05de 0x20d46a487949a3f 0xbbc68f88a70f2b)))) (q (q (q (w 0x36c11a8cb69a3f 0xfc33880050572 0xba41d480090dba 0x6cc2f387a3070e) (w 0x35a410e87330e4a 0x28243a98d83142a 0x1e344448b77052a 0x167c27387ed0f82)) (q (w 0x36e43e856d10ea 0x1e8c2f4871f0e59 0x11ac0f783590432 0x5b40b186290c56) (w 0x1404324864f00e6 0x1ce45f859f13be 0x29343a68255021d 0x12f469887a282c7))) (q (q (w 0x35ac1f187230e62 0xdcc039816310c6 0x21d42cf84e705de 0x1244118887d0ada) (w 0x347c06d848b10aa 0x11246058883108a 0x20d2039c2ef0f2a 0x36c03984651ab2)) (q (w 0x211422488831a3e 0x325a039c2ef1816 0x8661fe81638132 0x276c3d180d908cd) (w 0x182c34286c30e4a 0x323441a42558462 0x174c2e88d151816 0x33a233c07305de))))) (q (q (q (q (w 0xcec19f8c13021a 0x2941bb874708d6 0x3514307823f196a 0x174c2e88d1505a2) (w 0x972067c48b0922 0x33c41a460b996a 0x182c41a40cf8066 0x1fac2328c35026e)) (q (w 0x182e2e985d11a2a 0x182c45f858f019d 0x33e233807305de 0x1d34233c0b51015) (w 0x6cc57c8a908c17 0x23ac18b86790012 0xc1c25e86910f46 0x26941f18723060a))) (q (q (w 0x1e3430588631ad6 0x15b443a84e70f82 0x122c42a846d10fa 0x1124605888301b6) (w 0x1cc2ce88350462 0x276a06dc845019e 0x1b0c39785e905be 0xd643d187290e42)) (q (w 0x36c232846301b2 0x15b4039859d10ea 0x33c441884510fa 0x2b2457c40739816) (w 0xc5c57788990bb6 0xadc15c870d0dca 0x8c412a8b5f097a 0x11aa067c56d09ce)))) (q (q (q (w 0x1ca06dc463188a 0x16ac42c42558a6e 0x16ac3e542df90a2 0x2d0c40b44bd9a96) (w 0x182e6758c228b57 0x1c7e0df859f1101 0xd3e01c805d069d 0x16402e805b1381)) (q (w 0x1e5612a8d088e5b 0x22322cdc3a30b35 0x1e523e5c8850b4a 0x1a223cac0730a7a) (w 0x205c27383e30462 0x15e429e8b770ea2 0x14f440a881f1026 0x282629e8823134b))) (q (q (w 0x303c21882cf1619 0x2ec2158323063e 0x1cc3a6843b0172 0x1cc12a8a090863) (w 0x14f4408474d8f2a 0x1d36039874d1523 0x14641c3841b13d1 0x1aac36781830612)) (q (w 0xfb41f7866d000a 0x11b411881730d12 0x57c284889d081a 0x279c0fa895b125e) (w 0x205c3a887531466 0x14f422083f516ee 0x204c039857909ce 0x9543a6853d103e)))))) (q (q (q (q (q (w 0x1cc29e882300e6 0x1e542188a9087db 0x206a1f6c07307da 0xfb4039841b8a7a) (w 0x10c66a8807287db 0x19b600a8d5f08d5 0xb4410a85d1169d 0x24433646ab8c9a)) (q (w 0x118c2478c3d0cdb 0x1aac3268b590792 0x180c328825512f2 0x20441f680730862) (w 0x308a039c0730a7a 0x182c43c4255895a 0x212a1f6c83f10ee 0x95642b885904aa))) (q (q (w 0x1d4434483e31001 0x182e4068431932a 0x182a12ac2551075 0x2be45ab460b8462) (w 0xafc37487130632 0x18dc4a287510b6e 0x33e42568585132a 0x1f5c41e8849108e)) (q (w 0x94a12ac2550ef2 0x28cc35c850f07f2 0x265414a8c1d0ea2 0x111c3ff43f98462) (w 0x139c30582548b0b 0x18642c2847f088e 0x1d722c2c5e500e6 0xf8c305c7a9154e)))) (q (q (q (w 0x219467784e70d57 0x16144238857111a 0x161467983ec8b0b 0xfb403989ea87db) (w 0x16161188c1e87db 0x18523a6cad70ebd 0xfb432d877980e6 0xfb432a877887db)) (q (w 0x11fc4b9843087db 0x1e564b987fe8ef3 0x210c497824f07f9 0x28cc3bc86090462) (w 0x11fc4ca87510dd2 0x139c1f680730f2a 0x93c4b98804849f 0x93e03989eb00e6))) (q (q (w 0x1cc30c84471019 0xf4c1a6424f849e 0x2fb442c43ed8626 0x350c5af874a8ef3) (w 0x2202424c29519f6 0x242c25e890317a2 0x26c225ec7510e96 0x1a7407349b187de)) (q (w 0x2a9e32886149523 0x185256bc24f00e6 0x93e12780730cae 0x8c450e874d1001) (w 0x10b4439842a8e9b 0x25cc40748738876 0x1ffa56bcad700e6 0x1ff42d284e70e9a))))) (q (q (q (q (w 0x2b5c12788051012 0x1cc4f5807312e6 0x2b5e5b08994849f 0x35aa577c079036d) (w 0x2224587875109ce 0x93c42a823110ea 0x21525a1c24f108a 0x33d45d54b59849e)) (q (w 0x93c41a8bd18ca6 0x2fb4544888a97db 0x8c427786fb0eba 0x21d4431887d07c6) (w 0x2a265a18b59049e 0x21125acc4ad14a9 0x1a82544c24f1512 0x34ac56a807f15fe))) (q (q (w 0x1c2457984f109e6 0x1d8c38986890d7a 0xaec3d4875f0eba 0x280c1f182310526) (w 0x21d442a88631116 0x11245f6c78d0f82 0x93c5a18a8919b6 0xaf42db863c9513)) (q (w 0x93c54488448b6f 0x1f042b68c5e9513 0x307e44188750fda 0x457c846d019d) (w 0x1fb43e0878d183e 0x2d7c372870d1106 0x2c8c1f1887509de 0x21f42778b5f0dca)))) (q (q (q (w 0x215443183e310ea 0x169c44c40cf849e 0x16a40c085169647 0x30f60a384de8303) (w 0x136c5ab4c45895e 0xb3c64544db828e 0x29825abcb05030a 0x2941b98d65021a)) (q (w 0x22fc23580db1152 0x13f43f583770922 0x1244044410d8e72 0xb3c12b8a810ba2) (w 0x2b412e825f05a2 0xec5ab810d047e 0x202c06788351042 0x93c039844917da))) (q (q (w 0x1372044ca891686 0x2d8449240cf87aa 0x1982086c23108fe 0x1a0433f88990302) (w 0x1060f6804086e7 0xeca004c3830011 0x122c20643b38706 0x1f1e27f87c69503)) (q (w 0x1c7a4e3c4fb138d 0x174c66e471f8a26 0x274e23789d29513 0x602205c40b1a01) (w 0x12044ac418189e6 0x2d0e02f8cba92b3 0x1e225abc5d71945 0x34dc54047898022)))))))) (q (q (q (q (q (q (q (w 0x328e3068d6e992f 0x2bda449c48b1125 0x318407e4af7862e 0xd3e011834e81fb) (w 0xa1251ac4471469 0x19c26d428581ee 0x136e00e88f480cf 0x15a468b83971875)) (q (w 0x95c29487d3041a 0x2dac4a08649099a 0x23d62e58cd309ee 0x1c7a4a0c23f1871) (w 0x5045a1471f8bca 0x2d5e1678b569687 0x328a61cc48b192d 0x4c07e4c618486))) (q (q (w 0x325e31a8d1881fb 0x211226dc3e509b5 0x23da044c24f0112 0xff20bac57d02ea) (w 0x1a04564857d8132 0xff247bca9502ea 0x276a651c0990902 0x299c3ff4cb78572)) (q (w 0x339a65dc65519ce 0xf8c3ab843114ce 0x1d443a586891976 0x1954118861d19be) (w 0x32ec25e8cde9977 0x334225ec2310c3a 0x16ec5e18cd71962 0x19542dd864b1052)))) (q (q (q (w 0xf8c3ab84309963 0x10c6118861d021a 0x10c40868a670b55 0x131c2648cb10caa) (w 0x48426b4431897a 0x11a434e83c701ce 0x258414d80d90cfe 0x1a2448e86bd07de)) (q (w 0xe3c242875f0eba 0x1ea461282bb08da 0x1f6c425877d1846 0x8c4250844910b2) (w 0x1d5c6118866890b 0xf8c08644bd8c3a 0x12842188485097a 0x192c16788268863))) (q (q (w 0x132432a83e10b92 0x10c45768255098e 0x142212ac61d0bca 0x6cc4d886cb09b2) (w 0x28cc39287a3142a 0x1d443a9856f0b3e 0xa544248d4310a2 0x1eac3be884b10a6)) (q (w 0x2f9c1ce80a287c3 0xc0c320835306ae 0x26942238a670076 0x214c40a85791a52) (w 0x8c412a83e10ffe 0x1c24614439d898e 0x1d542bc83f91a52 0x1f7c3ab876b0f5e))))) (q (q (q (q (w 0x43467e83e307d2 0xe741f0c2310c3a 0x12121cec2550942 0x954250839d07c2) (w 0x1ba457c8c5e873b 0x305431187511466 0x256414f87d70f4e 0xe7441e883b15da)) (q (w 0x956250861d04aa 0xe7629b84471451 0x20541f0c65713f9 0x2db21fcc25510ae) (w 0x1aac44644318caa 0x10c449883e110ca 0x2241fc82550942 0x1ff429b8a6487c3))) (q (q (w 0x9541f088470cae 0x14f430a43e18112 0x10c6007873e87f3 0x111c242cb651029) (w 0x1fe22d5c7ff097b 0x203432886ab87f2 0x25ca3abc08904aa 0x19444bc476b9412)) (q (w 0xf843ab876b0f57 0x20242d2874c8eaf 0x4d452e474d901e 0x14f44ec84d7027e) (w 0x1d343b5c4470076 0xf842d587571262 0x1eac42343e18112 0x1d343b58d388e9b)))) (q (q (q (w 0x22412a83e10ffa 0xf8632a8cf684ab 0x10c600680110861 0x206a015c0910055) (w 0x2f0c417409194ce 0x21dc32880908e9b 0x20141f1810d0eaf 0x1f7e42e884f107e)) (q (w 0x12843ef860b10f1 0x217442783e3107e 0x2a5a12ac08904aa 0x1ba4389841d0756) (w 0x18144ca875113d2 0x21dc64c883f0f0a 0x139c42e884f0942 0x24e43a687e68757))) (q (q (w 0x182e26384c90ca2 0x2bfc03f815d0d41 0x1074135826905e2 0x1d7438986bd15e6) (w 0x28ac3d489590ebe 0xeac149860b10f2 0x213c3c2885d107e 0x181430384e70f6e)) (q (w 0x224250844904aa 0x57629c861a80ff 0x17243298d131069 0x49c695425592ae) (w 0x2b6447b88990572 0x19e4352870d062e 0x1a4439b87110d7e 0x1f043f6878d1ad6)))))) (q (q (q (q (q (w 0x8c443183e310ea 0x255c0f888450526 0x222412a88830942 0x11245f683e3021a) (w 0x215443188450112 0x1fc43a84e700fe 0x96c11f80be80ff 0x30fc223818904c2)) (q (w 0x14f41fc86190c8a 0x2fe5db875e8113 0x69c0d182070335 0x95668888368337) (w 0x1b8c1f185731839 0x446478bc70e16 0xb343f3800d0862 0x17c4326896d1a36))) (q (q (w 0x72402c426b8caa 0x5c0e642b986ee 0x46c14282b906f6 0x2a1402a849f051a) (w 0x3d4232846b072a 0x199c37042b980be 0x2e9c4938b3709c6 0x1ba43898709152a)) (q (w 0xf8c4ca87510eaa 0x2e92178c4ad08fe 0x269a1d5c37512ee 0xa7c4db860592e2) (w 0x2d5216fc2df10a2 0x17c432682cd04d6 0xe745a7426b8caa 0x19542f0826b0992)))) (q (q (q (w 0x1f82135c07f0be2 0x182e4078607888e 0x16744e785970e7d 0x186e4a289b7056a) (w 0x2b8c0e482c71afd 0x15ac23688c70dc6 0x1d7448e88a1132a 0x20a411d87810c36)) (q (w 0x1fc425884f05be 0x137a30dc26b0c16 0x2be42db84dd00ce 0xc6448587090d26) (w 0x1d2c3aa86e90e26 0x11fc1f189950ea2 0x16742cb4067895a 0x199e31d8637056a))) (q (q (w 0x2be44a282bd05e1 0xc6448583b905e3 0x26543a8874b0dd2 0x1794350c06719e6) (w 0x186c135860b07c6 0x1b8630388008c37 0x181c406461b8c36 0x97230dc61b0e1b)) (q (w 0x1e16414874d8476 0x17943c283e30d41 0x1a843a6882a8d43 0x2f9404946a18c16) (w 0x1e161218a790da2 0x5043a686a1106d 0x9ac30d84d7027e 0xad44b5461b80fe))))) (q (q (q (q (w 0x2a144ca82890e96 0x1745f780f708da 0x16f411d88ed0f02 0x213c16f882906ea) (w 0x9ac305861b00fe 0xc6448582f085bf 0x26543a8874b0dd2 0xe9c2f283e308fe)) (q (w 0x9ac305861b05be 0x18ba135c70d0dc2 0x123c2488c710b22 0x9ac16fc65717a6) (w 0x1542cd426b80fe 0x946128892e85e3 0x1ba419a8219125d 0x15e431387511466))) (q (q (w 0x240c443847f053e 0x21e442c87c90fea 0x19e0338bde8433 0x2ee403380911009) (w 0x2f6a033c65b0432 0xc643448175152a 0x18dc3af8a330dd2 0x2c9433f409189ce)) (q (w 0x11f42db84bf0d16 0xc5c38387310ebe 0x86627383e31436 0x256450d83150121) (w 0xf8c273888d19de 0x222048c7cb110a 0x21445cb8b9f0992 0x5fc28b88b50b3a)))) (q (q (q (w 0x205441482c900da 0x139c451875113ce 0x166c1418564866b 0x1744452846b00aa) (w 0xa0e2638b9f06ea 0x2a2427e83770ad1 0x214a23ec5d3038e 0xcd603f884f066a)) (q (w 0x186425fc53d103d 0x182e404859b888e 0xff230dc3770339 0x1ba451983e304a2) (w 0x2d9c400425188fe 0x94612886a1902e 0x17c264861b025d 0x15e41288bc08dc3))) (q (q (w 0x106c30c42518c16 0x1c36402841b888e 0x946135833504a2 0xcd607a8d6d0dc1) (w 0x11f412180f71709 0x20342238b5288fb 0xc0c41183130a7a 0x139c43f89a313f6)) (q (w 0x279c5198877110a 0x1f7e16683348f97 0xa0e141847d16aa 0x153c47c86cd1169) (w 0x328c48883b30dca 0x1abc36b809912b2 0x139c1f188990d2e 0x317a1d9c3d50b3e))))))) (q (q (q (q (q (q (w 0x1b34000851712ce 0x1b741b2854f036a 0x1a1c01f83150d66 0xecc25789591436) (w 0x179c10e821b07aa 0x1c8c3988ad10bd2 0x21fc69087cb0b3e 0x22141f184e70506)) (q (w 0x215c3c887c50fe2 0x1124128886510ee 0x946135807f04ca 0x1e443e287f10121) (w 0x19c432887710ae 0x18b2033c26b04a2 0xfe455440918a22 0xbc21142518ca2))) (q (q (w 0x17a2141c031005a 0x19441fc45118436 0x1b364ef8b208a9f 0x1e52033c25100cd) (w 0x25cc40442518a7a 0x9ac40f826b0a7a 0x1e4611d825e84d7 0x279c527817f0ff6)) (q (w 0x203c57985a50152 0x1e5603f871316ce 0x1f16387890d11ed 0x2564271876f0431) (w 0x2d9c40784ad0b4a 0xa0c03387950e0e 0x139c2d583e304d6 0x2a43c888108edf)))) (q (q (q (w 0x252c0bf871315e6 0x138c10c479593ce 0x25643ca82198e0e 0x19dc41284ad0b4a) (w 0x19c03f82830ede 0x9ac27385ab07c6 0x19ca033c6a10e1a 0x9ae2bf83d70906)) (q (w 0x13241ebc2cd0c99 0xc5417585148907 0x138e11d825a85d7 0x178a2bfc6d10399) (w 0x446078bcd04de 0x117c14545ab82ce 0x283c53f8c068bc7 0xbde1bb875905ee))) (q (q (w 0x213a339cccf0099 0x346c19a46778ef2 0x2952350c47d001e 0x178c66a475993e6) (w 0x67c5858a128bc7 0x22a43148b10833f 0x1ed40cfc377033e 0x2d923b7c2410486)) (q (w 0xdc12f4779887e 0x95c12f4795806a 0x2e416389230f97 0x13fc3ca85d901ee) (w 0x1fc611d8a390f02 0x1dbe307843b0edd 0x18ac638837117dd 0x71c26282da904f))))) (q (q (q (q (w 0x209c188855f0512 0x13fc21d87b501ee 0x1fc43b7860d09fa 0x31f4048476f80ce) (w 0x20343b7c76f0123 0x9ba3f8c0670ef2 0x67e048860f033e 0x248c14689ef0abd)) (q (w 0x183462d80f7104e 0x2f8a0cfc19f0122 0x2d455c84c10a1a 0x208a41dc23b15f6) (w 0x67e03387f1033e 0x1fc64d68c170e95 0x187432d8ac500cd 0x7b4159483f833e))) (q (q (w 0x8ec3f8880e9093 0x15a410a8849050e 0x128444a80ef038e 0x15ac17887eb08d2) (w 0xbde30e837705ee 0xbdc59f8d711a09 0x67c30e8067107e 0x1fc6503884085ef)) (q (w 0x187432d89f500cd 0x7ac0be483f833e 0x21660f4817c9083 0x1e2616282c70f11) (w 0x1fc4006829117b9 0x3dc49184a1098a 0x157c54288c68fe3 0x248c3c488250fe2)))) (q (q (q (w 0x13fc6828a2501ee 0x11fc41f82f709fa 0x67e033819f0c3a 0x67e0cf876f0ced) (w 0x10b417d89a108d5 0x1e4c41742f78856 0x18cc1d28c708edf 0x1de63bc8066874b)) (q (w 0x19c3bc883b1021 0x8ec1628c028ef3 0x13042628d328f13 0xa1c0f3822c8f27) (w 0x5b4191850d0686 0x10ac17e87b502d2 0x206a0b6ca390476 0x138c0bf881d0cea))) (q (q (w 0x19c3c984a1058a 0x19c5b2816d104a 0x30820b6c19f0936 0x2f4235846500c2) (w 0x8b621682f71342 0x279c40289511011 0xc4c407876f0ebe 0x128426280bd085e)) (q (w 0x19c3bc816d045a 0x19c59d843b033e 0x3084232416d833e 0x8b64d0819f88d6) (w 0xa2a053c11b014d 0x5b469c4343839a 0x1de621d8b6482db 0x28a0b6c16d00ce)))))) (q (q (q (q (q (w 0xd4e1aa83530732 0x8b21aac995106d 0x10ac21682f70646 0xbde1208b1a845b) (w 0x188c31085731369 0x10ec3f0816c8733 0x2e54146416d80ce 0x88c0c481a48c43)) (q (w 0xb6616c8c3e8f27 0x1ed605a87cb1571 0x1f2e01c80350865 0x34ea3f0c0610571) (w 0x18446582cd066a 0xcfc53180d6866b 0x52c03680bd0c32 0x1f2c120828f01de))) (q (q (w 0x29344e7899f041e 0x195419a8c0f0596 0xc8c18f8c110ca2 0x93c21d8c43085a) (w 0x19e033816d0986 0x2f602f80610c35 0x3d44e78d6d00b1 0x954417416d817a)) (q (w 0x4b4404424f9072 0x2f7c42e412d900a 0xcd65a2882a84ab 0x8ec3c8825704b9) (w 0x217c47188648c37 0x5ee0f5817a8f23 0x243a3f8c24312a9 0x13bc2a6483b89ce)))) (q (q (q (w 0x4b6096880c907f 0x186a432c3c50699 0x149230dc789181e 0x2faa44ac523079a) (w 0x238e2478c711472 0x23de1e483c50a41 0x23e6292899f0a41 0x284a487c2fb01ea)) (q (w 0x234c2ef49119152 0x22fc17d845f0a42 0x23542c786329273 0x318246ac60f112e) (w 0x183c2318465121e 0x2356033853311aa 0x124445481c10bc5 0x178e2478c71117e))) (q (q (w 0x24e4292818b0339 0x183c2f18c610642 0x2356033853311aa 0xe4011839106a1) (w 0x243e46384631a8e 0x284401c802306a1 0x123c4c989398146 0x13e427d84f7121e)) (q (w 0x2356033853311aa 0x35fc62946638cc6 0x2556291819102ca 0x234c4b3c5df16f9) (w 0x22fc2f1830108be 0xe41c88c4a91a7 0x13e446384631a8e 0x25ae03384f709f6))))) (q (q (q (q (w 0x28c50880391895 0x13dc4b5848f1326 0x235433184f909f6 0x32840e7466380ce) (w 0x165c2e7800e91ab 0x1fac29888d50072 0x165e4e7806702da 0x177a4b8cc610c1d)) (q (w 0x25ce29285210426 0x25c64b9832112e1 0x198c03385970a62 0x3c01c88d48b2f) (w 0x273c0b68b750022 0xbc4298897111ab 0x165e33180670b2e 0xef401c80231761))) (q (q (w 0x25c627c84fb180e 0x19c33189cf0b2e 0x28ec1ec88108b2f 0x118a331cc6100ba) (w 0x25de0318061018a 0x264e0c381931021 0xc9446389770cc5 0x18429887ef0b9a)) (q (w 0x198e2cb806700c6 0x11ac6658a5d0ff5 0x1244471814b150e 0x184298889511ee) (w 0x198c033859700c6 0x9ee603827a91c7 0x5c1ec80291895 0x198c47189cf04f6)))) (q (q (q (w 0x14c419287ef0786 0x165c031806100ce 0x231c36888be84f7 0x13ec02e80f7139e) (w 0x165c13d860d09f2 0x329469f427b80ce 0xf0e3078a390482 0xf6627c84fb0f95)) (q (w 0x198e46384650786 0x32944c388d312e5 0x28441208c610786 0x123c2f18a390c1e) (w 0x28441ec43c3917e 0xf0e24783c309ee 0xf0c196843b0855 0xf0e033827b0cc6))) (q (q (w 0xe5424f86a90ee9 0x15469e8ca50602 0xf642cb8a7d167e 0xf0c4e782f1180e) (w 0x9ee033827b0cc6 0x13dc4b58533121d 0xf0e03384f909f6 0x312a2cbc97100cd)) (q (w 0x2a141454663864a 0x17144cf81cd01ea 0x19c29585250a42 0x1bb2354c2df00aa) (w 0x16e453b876901de 0xe23b4c9cf11aa 0x119407a88f905f6 0xe4292477588c6))))))))) (q (q (q (q (q (q (q (q (w 0xe6c2fe47cb806e 0x148c24f82070746 0x67423585c501de 0x1f2c3ba86a905f6) (w 0x273c033852b0ed2 0x53c0a1419d85be 0x47423242078182 0x3d436882890566)) (q (w 0x67412088ef001e 0x1aa616f80670a56 0x11fc2568a050a4d 0xdc3a080390e76) (w 0x13ec4c0872b0e7e 0x2cfc02e472b89f2 0x1aa42e185210652 0x273c033852b0e56))) (q (q (w 0x672354c27b05be 0x1aa41ec897d1a4a 0x9ec29582df139e 0xbec4b9419d80ce) (w 0xa04248846b1222 0x9ee3e5860f0eea 0x24446248059170d 0x844294427f84fe)) (q (w 0x34f417d8967042a 0x1194235849104fe 0x9ec3078a390502 0x8542ef427b9ae2) (w 0x19c692827a84ff 0x14cc408427b833a 0x123c01489388503 0x13dc27d84f90786)))) (q (q (q (w 0x19c298806704f6 0x90c310828484f7 0xddc24f87cb0236 0x11942358a85072a) (w 0x237c291411b80ce 0x46a142c8f904ae 0xbec630411b81ea 0x3d403387e108d6)) (q (w 0x19c142811b12e6 0x19a1cac27b033a 0xe561ca85df8a62 0x1aa641b883106a9) (w 0x9ec39dc65b0c29 0x35cc4208b748e7f 0x90403382b9001e 0x1cfc299839504f6))) (q (q (w 0x1544e1474180ce 0xae46b9817d0096 0x1d04120801700ce 0x19c39f8533072a) (w 0x340c508439584f6 0x165c1e180f70e7f 0x19c13d839509ee 0x183c2ae805c84f7)) (q (w 0xe560ce827b1ae2 0xe520dec1bd0519 0x6346254395967e 0x2b43fc43c38a4e) (w 0xf0c299851b04be 0x18c030819d05b6 0xe4446380290c1a 0x3dc23583c50792))))) (q (q (q (q (w 0x19c27d84f900ba 0xc42056c27b072a 0x9ee24f81cd023a 0x46c142431180aa) (w 0x19c29583ab00ce 0x140c38a411b85be 0x1d7c3ae83e30d12 0x20a441c86390f22)) (q (w 0xbec29089150b3a 0x90c1ac846d00b2 0xae42358465045e 0xb1c07a811b056a) (w 0x19c2958285027a 0x46e05682df033a 0x1484235832908c1 0x14ac08d85c311ee))) (q (q (w 0x2a0a08dc067015a 0x2a1423242b98092 0xeae48e86a8872b 0x20e431c849f8eba) (w 0xa340b285230b3a 0xa1407a82b5072a 0xb7c12080670a56 0x46c0ce850d015a)) (q (w 0x18463688948a1b 0x67408d88ef0a1a 0x46e03380ad0a56 0x67607b873f118d) (w 0x9ea1ecc3d90e55 0x11ac02a806306d2 0xf6407b88c7033a 0xb7c08d84fb09ee)))) (q (q (q (w 0x2b603380ad0a56 0x46e0e0858b0ac5 0x14cc3078a390085 0x35dc1e583cf0a42) (w 0x10e056806700c6 0x9ee105820f0a45 0x15a43f883770071 0xa3a1ecc5cf038e)) (q (w 0x5043c2450d8afe 0x329447c451b827e 0x14c439d455d89ae 0x177c2ae457f80ce) (w 0x165e03380ad1ae2 0x35c402c832112e5 0x1aa6021859700ce 0x1aa238ac5e31259))) (q (q (w 0x50402c87150a62 0x10c056859701ea 0x3494033857f1ae2 0xf3c290404380ce) (w 0x542ae457f8796 0x1fc22aec52b0afe 0x15743e5800d04f6 0x9ee295857f050a)) (q (w 0x167441c849f0c6d 0xb7c29584a10a42 0x2b4021827b1686 0x7345b9449f80ce) (w 0xbec58b8055150a 0x3d428d87cb093e 0xb7c056827b00be 0x9ee03380430a56)))))) (q (q (q (q (q (w 0xf6614283d918a5 0x1bc441583350839 0x2a1453c823b0756 0x146c3e58377162e) (w 0x1f0c07783d9098a 0x16e4152811b0626 0x15fc16f84a104f6 0x19c05680430a56)) (q (w 0x24741cc883684f7 0x223219ac6370eba 0x167419a888118c6 0x25544c282910352) (w 0x4fc53c828f1ada 0x23bc00780f50282 0xb7c2bf827b0482 0x128403380430a56))) (q (q (w 0x281c31b4043815a 0x164121850c84f7 0x1fc402d433580be 0x1fc21ccc79b041e) (w 0x314c293805b0416 0x9fc29343998732 0xb6a13fc39904ae 0x17fc28680290786)) (q (w 0xf041e7805d01ee 0x1834056827f00c6 0x10c27b84fb09f2 0x109430c427f80ce) (w 0x2b413f83cb09ae 0xe6616d850c84ff 0x1bfa13fc5df04fd 0x18841d5c2b9150a)))) (q (q (q (w 0x32f407b839900c6 0x13dc27d84f90c1a 0x9fc16f80670086 0x2b7402085fc8733) (w 0x143402a818d044e 0xf3c07b85ff0a4e 0x134c3c383cb0782 0x13e4380422789ae)) (q (w 0xb1465c43c389f6 0x13043da83c3001a 0x13e430680ad044e 0x14ac02184f709f6) (w 0xe6413f82df00ce 0x3d40a08334844f 0x13e427d84f7044e 0x10e03380ad0086))) (q (q (w 0x2b62ea83290a41 0x2b41428c370021 0xe6c05140ad8f96 0x174487802906a2) (w 0x13e427b80390046 0xa60218067015a 0x13ec02185d50fdd 0xa6014800f00ce)) (q (w 0xc42056c2cb186d 0x17541ba83690c06 0x3dc463800d08d6 0x19c02180ad0026) (w 0x89c2ef8028844f 0xa60218067015a 0x175c02d83210ef5 0xb7e2238b4e84ff))))) (q (q (q (q (w 0x131c033827f0b55 0x2552188c0430052 0x9040078d1b0bae 0x19441d5432989f6) (w 0x1884165847d18e6 0x5412180f7001a 0x131c03383290622 0x19c14080430052)) (q (w 0xa062ef83108053 0xeaa0c9c19300d9 0x31742d5865108fa 0x89c3f88289098e) (w 0x64c140801501ee 0x19c014823b0592 0x170462940298086 0x19542f885e10327))) (q (q (w 0x10c03380290a56 0xe5402a83428053 0xb34264805f08ca 0xe54144422781ea) (w 0x296432882270482 0x132416680f50906 0xa603380430052 0x3062140c5cf0ad1)) (q (w 0x2a94525431186ee 0x17343b34329831a 0xda62e78bce8687 0x185a0c9c52b0325) (w 0x27dc14543998882 0x11ac122819e8517 0x91616986470272 0x20421cdc09d0825)))) (q (q (q (w 0x85a1d5c44516ca 0x1fea0ddc1bb0442 0x313c62c42218756 0x359c65743ab8e6a) (w 0x12c69d866d1832 0x111430c43ab8756 0xf660b989b08787 0x16aa212c59f1171)) (q (w 0x45c208449f8dc2 0x8a08ac14b022a 0x118228dc00d0022 0xdd4604846b09fa) (w 0x24ba230c4c70ba2 0x1324008455d9466 0x2e7c24f4597898e 0x127e164847d05ee))) (q (q (w 0x28e403681691725 0x72a2e6c073172e 0x230428c45cf8476 0xc0456b831307de) (w 0x96c306822f113a 0x256c13c881705ca 0x5e4157881b00b6 0x313c20987e7013a)) (q (w 0x279c5198b0d03e2 0x103423682d50ea2 0x186451b85950066 0x32ba12dcd210882) (w 0x9e611086cd0882 0x173c13c825b1045 0x1324322845b187e 0xcc20685cd098e))))))) (q (q (q (q (q (q (w 0x88451b84410c32 0xe6432a86510b2a 0x27427e834e84b7 0x103420984890eb6) (w 0x16c04e80d684f3 0x9e613c830b0692 0x32bc11f808704b9 0x309c41140878826)) (q (w 0x1564697846d103e 0xcc02d8b2109ca 0x30fc13c80870616 0x13243228641022a) (w 0x110430c85cd098e 0x28dc12d8b1d093e 0xe6432886550442 0xa443cf86268067))) (q (q (w 0x75c411846d0606 0x34841d589d7195e 0x303c58e8a4d041e 0x30cc4398a371a1e) (w 0x10dc47980b90176 0x88401984c315f6 0xce1cc86510caa 0x81a043c2cf18e5)) (q (w 0x24a05dc2cd01ea 0x4bc06188c7080e 0x30e00a824301ee 0x2832097c5c111b9) (w 0xbec3bd42078caa 0x193c09c819f08d6 0x67c0248c128443 0xca12dc0db06f6)))) (q (q (q (w 0x15cc44440338e9e 0x122c32f427990fa 0xb562ea8d14855f 0xe661658cff00b5) (w 0x1b9a1d5c6530e35 0x18411043ef8bae 0x192401982ae8443 0x3cc0cf44078b96)) (q (w 0x1e003863081e7 0x18b431885991681 0x16561678cac893f 0x3c0e18d1b050d) (w 0x7ac2fe41c38482 0x1ce20d3c225034e 0x3d42d545cd801e 0x2e5c36885c90b8e))) (q (q (w 0x20d22e7c2c90476 0x173c41a45df972e 0x9f431945e1989e 0x27442c6856508d2) (w 0x165c00d860f1166 0x132423e85ff05ee 0x163632086450916 0x17fe32f8bc31069)) (q (w 0x7762b281dd0bf9 0x189e131817f1299 0x190669388c51819 0x191e245858f1af5) (w 0x17441ba88ed08c1 0x3b453b8d5a88c3 0x1fac231846506e2 0x1aa63ef8d148cdb))))) (q (q (q (q (w 0x24ac23e84610c8e 0x14d40d046478066 0x103430984148d9b 0x3582370ca170c27) (w 0x110c20746ff8596 0xc3c309440f813a 0xf41a846138092 0xcec291453f8a7e)) (q (w 0x13720c8c1cf0322 0x148a0e7c38b070e 0x14d40c5827f09f6 0xe1e17d87b08677) (w 0xe2e27483d916bd 0xcc16582af0c95 0x110c589828a855f 0x22145c40d082a))) (q (q (w 0x266c1cc43d98762 0x221ccc45d189e 0x202a22ec4d90daa 0xcc54086d58886) (w 0x1c943a989a68e03 0xd6414485530522 0x2fbc12180f70352 0x255a121c4e90fe2)) (q (w 0xa2a2a9c0330dfe 0x22241218553041e 0x15b44ab82cb0e02 0x90e019887d1106) (w 0xa2e01986d51871 0x255c19d840f1015 0xe2c365440f8066 0x167c35d82eb0612)))) (q (q (q (w 0x1e3443a876d0a16 0x15b427488630f82 0x103a175c2991106 0x1ccc41082eb0bae) (w 0x1d4c3a58a3313ce 0xa2c4448cb30ea2 0x130c1fa8243108a 0x90e019887d12ae)) (q (w 0x1834180893510e9 0x72c1cc859d0bae 0xcc4ab82cb055e 0x33c46b1428b88b6) (w 0x1ccc145884505d6 0x1d4c3a58a3313ce 0x122c44489970ea2 0x130c1fa824308da))) (q (q (w 0xcc43e84e912ae 0x22246b9876c8487 0x70c1488c7103d2 0x2fbc0778739009a) (w 0x202a0e1c4c9098e 0xcc20581e997fa 0xc3c5238cc90386 0x21f412183030616)) (q (w 0x5ac44441c38066 0xc0c0e1846d0916 0x21f444184e90486 0x359c2ef41c38066) (w 0x122c232889308c6 0x238447242438066 0x11ac23683591432 0x175468a80f508ca)))))) (q (q (q (q (q (w 0x220c05686e70b3a 0x2392056c0331112 0x5ac3a9872508ba 0x1b82145c4e91432) (w 0x3bc47287231466 0x118c23288c706b2 0x179c1ea828b08da 0x21d42cf887b0e5e)) (q (w 0x15b41218889015a 0x112443e888309d2 0x2b60e1803307ea 0x10d422180130185) (w 0x90e008834e8187 0x2aaa157c2cb0371 0x16407c42eb97f2 0xbaa024c04906da))) (q (q (w 0xbec0cf40f98386 0xcc41a434f878a 0x17546468d1486db 0x70c1f7836d0dce) (w 0x70e01980f90916 0x1e8c21283a90515 0x1c940e188750b3e 0x211465982990ea6)) (q (w 0x348443e88831112 0x112407c846d0916 0x3e6056803307ea 0x3e4205848b03d1) (w 0x32ca0e1c033015a 0x13a42b681c3115a 0x3e4181887d1106 0x242056c0ad0066)))) (q (q (q (w 0x6443e940f98b1a 0x13dc2e5808b0036 0x22c00d41919186 0x340c481ba8037) (w 0x4644fb82ad0c8a 0x156c2ac86330c5a 0x20d458e801b0c1e 0x6441c383910a7e)) (q (w 0x110c07c8d5506ee 0xcc2458a810ee2 0x132426384c3015a 0x2b42ff89568037) (w 0xbac00dc0330036 0xc44216832e81f3 0xd341ab809d018e 0x62603984430826))) (q (q (w 0x122c01985d30dcd 0x1f7c1214191815a 0x6ee05684610d42 0x2b2c0e1c03b1041) (w 0x1ce03980a303d3 0x90e03083751831 0x28c0398c050311 0xcc22181bb0486)) (q (w 0x2b4203848b0912 0x1ce00d80f90322 0x122c23087df169d 0x2b400d80f90322) (w 0x122c00d86e68147 0x14a0c4c03301f2 0x222443a8d0b09ce 0x16458e883480a7))))) (q (q (q (q (w 0x167402983130e8e 0x122c2368d150312 0x90c01984070322 0x2b400d80730146) (w 0x110c1cd401b81f2 0x11843ef800c80a7 0x6c029880a80e7 0x2c7439c401b8066)) (q (w 0x2b400d830b106a 0x190443a40538066 0x22242bc88451112 0xd1429040a39106) (w 0x2f5440540f98662 0x62601980530916 0x1d6c04580f90821 0x342e984f71186))) (q (q (w 0xcc05184c70992 0x1324006847d0312 0xc0c05684c700a6 0xccc294408b8036) (w 0x229c61a8257050a 0x101c52c84f70b96 0x11f403940f9815a 0x62405680530146)) (q (w 0x6c04580f90606 0x1b54206401b8066 0x9c10b40538066 0xec3c940278342) (w 0x208441a880b00e7 0x22e00d80331816 0x98a051c03312ae 0x2b6167818f047a)))) (q (q (q (w 0x2d4a07cc23f1909 0x353441a41898886 0x64621a822c831f 0x1dfa0ddc3dd10c9) (w 0xdec01c851b07be 0x3d406281bb001e 0x85e2318465118e 0x85a116c2cd0c9d)) (q (w 0x302c04584430bc2 0x85e051801b0066 0x67407b81bb08d5 0x3145cc80368377) (w 0x78c1e881a108be 0x17f419e884903d6 0x32bc1ee8225034e 0x12346058b091022))) (q (q (w 0x30c0dd4037989e 0xda061c01b0756 0x85c04583ab045a 0x14c62785cf0186) (w 0xcc00d8c0b0146 0x171c05d8b08806f 0x173c0c880c3006e 0x85c029848d189e)) (q (w 0x28c019801b1816 0xb4c32740378116 0x30e051864e8177 0x4e4062c34f08d5) (w 0x20840c480c30323 0xcc00d8c0b0176 0x2ee01b808b0146 0xd5c2f982450c99)))))))) (q (q (q (q (q (q (w 0x2ec2e388210076 0x28c019801b1816 0x2ee22180370116 0x30e1ee81c306ad) (w 0x19342e085f303d1 0x30c4e082d10c9e 0x6c60580bb157e 0xdc04580a30066)) (q (w 0x110c0298489091a 0x14e0c68c54806f 0xde01b80331015 0xdb205dc0f31381) (w 0x1732061c0a3172e 0x171c235819d01ea 0xcc0618d670b92 0xdc18580a30036))) (q (q (w 0x30c2058bfc8187 0x3ce019880b006e 0x9cc0a581c301ad 0x102c05180330c9e) (w 0x3cc202848d0186 0x35e019880b006e 0xdb465a818504c5 0x208405d82730e5a)) (q (w 0x11ac06d848d12ba 0x359c2e485c708c6 0x6c01980c301ae 0xdc187830b0146) (w 0x296427b8284806f 0x345205dc05f00c6 0x6c2dd866d0066 0xdc453808b0146)))) (q (q (q (w 0x35e27b87ee8187 0x34541ee837503b9 0x16ec627848d14ee 0x6c605808b0186) (w 0x34206dc0370066 0x306c4058443013a 0x164327813305a2 0x28c019864701b6)) (q (w 0x29dc56d8a6b0116 0x6c01b85bb091a 0x1e3a00dc0c3189e 0x2e32019c55107b2) (w 0x19401340378a6a 0x14d419d818b0fe2 0x9e16585d71042 0xda032c4e916bd))) (q (q (w 0x13a438888210626 0x8c443183e30bae 0x9c43e884510aa 0x9e00d84c30942) (w 0x1b7435981b50065 0x26a4000803f0d0e 0x1c3c3908c1f0bb6 0x21d42cf87ed0f1a)) (q (w 0x20d2019c8830ada 0x22d4054817f147a 0xde378871915b2 0x7c42248a1b0066) (w 0x130c431895907c6 0x13bc00d88550942 0x99444188750b3e 0x9c43e807f0596))))) (q (q (q (q (w 0x3212013c01b0986 0x22e0ca85230c1a 0x1fea051c651106d 0x22604480c396ce) (w 0x204206dc3e3083d 0x175c29880890116 0x19c26184c70992 0x20d2013c0270036)) (q (w 0x302c477827f01f2 0xc5c4554089804e 0x2a5459684dd188a 0x1d5437487130e12) (w 0x11fc1f189af0ea2 0x218c43a88551112 0x2f143e087ed10fa 0x6c2f281f10942))) (q (q (w 0x22e2618089004e 0x11fc56a8c450541 0x224045807e81e7 0x260a044c4c30036) (w 0x82449b8527066e 0xf8432a852b0422 0x9c2e4808900ce 0x247401b40278036)) (q (w 0x2154431888300ae 0xda2044c87d1112 0x208401384f70a6a 0x11f4261801b00fe) (w 0x3cc583408b804e 0x311426e81cf0d2e 0x211c5768ad5174e 0xa12079c9271086)))) (q (q (q (w 0x13dc26484c70a62 0xda207cc01b00ce 0x2054099c4f70a66 0x9c045801b00ce) (w 0x3e40518b6a8313 0x9c045801b00ce 0x62e29888f88147 0x247438380cf01e5)) (q (w 0x2cb43788713121a 0x20f4576818b0626 0x33e3d387d71086 0x312a079c02d0c01) (w 0x137418183d3165e 0x1ba43898709174e 0x11fc49287510eaa 0x33c00d80670266))) (q (q (w 0xf845b586510312 0x22c03384f701f2 0x13240f8802708fa 0x6c25084c3098e) (w 0x28e261882b0146 0x13dc2e9819516d1 0x22c051801b00ce 0x2aec1a84027804e)) (q (w 0x28e01389568117 0x2d6c05280cd169d 0x127c607800d0922 0x2f2c0c980290046) (w 0xe400d806702ce 0x9c0078597001a 0x28c32884c70992 0x1c24298808a814b)))))) (q (q (q (q (q (w 0x28640b087550606 0x1c2c0528b550dc6 0x19c0c98bcb0032 0x8c1f180390146) (w 0x323c0b3800d001e 0x132401384310b2e 0x6c25084c3098e 0x9e00d88548033)) (q (w 0x1c42045c2fb1831 0x33c461b40a389d2 0x22c29440a58032 0x32fa045c01509f2) (w 0x172446740cd8722 0x24346518032819f 0x9941f18a1b006e 0x21d427788830b3e))) (q (q (w 0x328c33c87268067 0x17a410e87f70766 0x1f143978ad10bce 0xcc25784ab1132) (w 0x1e3413283e30ada 0x220c2cf87ed0f82 0xb2c43e803390ea 0x2940f8844908fa)) (q (w 0x106400d807f004e 0x9e00c80cf014a 0x1c9436e80090f45 0x12ac25787530ce2) (w 0x2240bb80570ade 0x1fb43e084191106 0x26444887d10aa 0xb2c00485c9031d)))) (q (q (q (w 0x29443a807f08fa 0x6c2248419004e 0x16a004c1f10032 0x9e031825b015a) (w 0x98a01bc29515bd 0x267c41a823b08ce 0x17c03182cb0c9e 0x15e00c800910c6)) (q (w 0xbec044c4671211 0x267c4a08c19004e 0x20d46a682cf0ba6 0x24431805f00c6) (w 0x3072004c0570032 0x33e44238aed13ba 0x9c6a08836804f 0x364298828509ca))) (q (q (w 0x348416782b5033e 0xa4045860311ba 0x6461b821100be 0x6c00480670bae) (w 0x14c405d402780c6 0x6c0048067004e 0x227c03340278032 0x2400c80270036)) (q (w 0x9e29a82208013 0x32a468a818d1955 0x2441087cf1016 0x17a202bc8350a26) (w 0x1772045c21d0ae2 0x2965cb82c91756 0x279c45a817f00d9 0x15b410d85e90e62))))) (q (q (q (w 0x21d443e88630066 0x215422488830592 0x645cb8bd10b3a 0x6c41a805700fe) (w 0x2424182d48067 0xcc32f80190c92 0x3d4166828880af 0x177a05dc0f5072a)) (q (w 0x15e00c80570b82 0x1d2c02b80651089 0x11fc43e83e3132a 0x6c43188551112) (w 0x2ec68a40578066 0x8ec326865f0b8e 0x1fc41a8b970592 0x2400c801b00ae))) (w 0x157c2f140338066 0x24402c88c7104e 0x2bc0f51ada 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725355524),(3,9445872497405590020283),(4,17114554543),(5,7748737179928536990979777603788882),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,17114587355),(13,17114554581),(17,106663500726409),(18,85772108734610),(19,631421359755927690704930021535),(20,136903896236219),(21,8634112158326697738395),(25,1148554260126589142),(26,106663500767378),(27,940929338725069483082621870130),(28,109414427410578),(30,11275534473),(31,15089778950057228369924),(32,15906611389),(33,1144051209248342203),(34,89620667891861),(36,66196252703304158041825426),(38,13691617436),(40,14794640053176776130566),(41,9408884439712907321513),(42,138553297895597),(43,626468692461645542273786011807),(44,106663500832914),(45,106664373272722),(46,113812473921682),(51,136904634491092),(52,202317723713553),(53,486442641329258546),(54,140200283398310),(55,1878051627987542084),(56,193141617416390632146481496068),(57,8892375579258613211289),(59,1540282755445858323),(63,1035948325181489338),(67,1153061707843035311),(68,9408956490710412476599),(69,1657386792662163501),(71,11275329595),(77,1243039678521843730),(81,3948026617973076181042),(82,5172640917321701310167740673613998),(83,121510263193749),(85,152834129715218),(86,1148518522038804630),(94,8670969634170376511647),(95,1724948482110431254),(96,963870386017198226),(97,16711598249),(98,1053964373293850778),(100,990909029164458135),(102,8855482107055991996552),(107,8781708652557031030942),(109,12617996332616766767126),(121,2877899257575767162896),(126,76472601789873624123146395),(133,126940605530679197676290068),(134,563003835195998267),(135,113812272791734),(138,118761551306910),(141,8892402629447102455981),(149,1342132618984276011),(150,1135039062928982143),(151,1148554810352263390),(152,972863291687862408),(165,10805821596),(166,10805821592),(167,10805805208),(169,195720317820963),(174,1153058409979510953),(175,13135131245652913725538),(177,3136257261247286870022),(181,563012082405703748),(182,76170997605355808047456415),(183,71032730672951778725888163),(186,195720653889581),(188,11275640994),(189,15906152610),(190,11544101029),(192,1612350795918204963),(193,161631296610338),(200,8634076146023225876639),(201,77078208564475834859372702),(203,819750800968704162),(204,1035923583082487970),(205,70126183859670450447859848),(207,8634076146023695663258),(219,6369414459848786694579663816376346),(220,7010609527555859275949),(222,6936818042713255731354),(223,1080992568865448047),(226,9445818463006825767088),(229,67405768890801585246396594),(231,193520355352645),(234,1342130966160039973),(235,1148521271623344298),(239,1513271052884099148),(250,1914091971288031279),(251,27985068067),(253,38387342839918694645801010),(254,1139531116745236628),(255,1121518367436087494),(258,131954080358574),(259,140204444623079),(268,571695480213794367312541464811427097264132),(271,1369155862660497452),(275,631425590996242293211807367327),(276,131953275027628),(277,131953275027624),(290,5172606255000195419084581445746862),(293,25502392365),(295,1144052859925217462),(296,136903426121812),(298,9298240003518382465110),(299,113262516822174),(301,70730351788226114873671831),(309,68727060938829),(311,13020651699),(316,138555110015085),(317,4686036005155095937084),(320,8671010170415783207082),(321,463924643528065031),(333,114859537981652103437107245),(338,1085496718383702214),(339,25502392349),(343,9408686257138100986029),(344,4686036005156035461182),(348,16913113277),(352,21103076649220553042591711637287256068),(353,4685954936513512489010),(363,1121514519010992287),(364,9371873833234554273950),(366,25692219484141622464217094),(367,1121515618052718750),(375,1144050660432199899),(376,1135039063399309524),(377,445897599560597508),(379,15772115107),(388,1459212463857246274),(390,626468994619286449688080244892),(396,28253503523),(397,1468229558850871362),(404,8560329705972250853545),(410,70729318639943150436868250),(416,8892402629996254372016),(417,623994324020018706716565299404),(425,8855482109255216578696),(426,208924122202204),(441,267897727120140612170597113742653769388235147372969988),(450,7343049350197241128486661276581930),(457,11946778787),(462,140204444623001),(464,1540282755446251587),(466,76473265944734366996922555),(470,1657386792527847503),(471,210015244394575),(475,38387564223372725196677199),(476,1860056470931521615),(477,7010605019007691284634),(478,9298239999120672194769),(479,1044953874698895496),(481,136904768659609),(491,1153061707239088287),(502,1044953873959755847),(508,17181909161),(513,56494056013015239330133498997078278148),(517,8634062631925674623125),(525,136904633950310),(529,31133455808773400576704534),(531,15238064573655093862462),(563,136353871749271),(571,1531273906789957709),(578,136903694909524),(579,208915598581789),(587,138553297944788),(589,1144046262788374758),(591,9445872508402115772602),(602,1540287703517159503),(606,136903425990740),(607,136905305694320),(615,139652943790294),(617,139652943757487),(620,178126521458757),(621,4650225346454036132294450151205226163478855686),(625,104466155495590),(629,1751954682080706564),(634,1896074272699867186),(641,15385147558010427162674),(646,70729171052474814881349786),(648,1657386792662171695),(653,927837191622869129),(675,120960709206212),(679,140204713124009),(686,1896084170183860260),(702,1531274456545771549),(703,1044962122311393487),(704,1657393389933281325),(706,4612172461069052846139),(712,139104396091548),(713,23891599365),(714,1148518522038853782),(716,131957302050973),(717,136905305038960),(725,1148531167227920542),(730,1720444883556876367),(731,1720444883556876335),(748,118210252169363),(749,23891632173),(759,140201558532283),(760,1148554810351902895),(763,218256145440802),(768,23575750718060684598444038),(769,1148557009912447198),(770,210564866203708),(771,16712081561),(773,16712073328),(777,120960574922898),(781,927844339857825950),(784,846779546229661850),(787,108205871442513919176663110),(816,14351864145614343290884),(817,9187518994584381718696),(818,14499438098204019703812),(819,14094370921041806483550),(820,14647012050793696116740),(821,14794586003383372529668),(823,14794631044877875544068),(824,15089787958356128956422),(825,71939757254720105903128732),(826,572015983461122086),(827,9372081028507381694548),(828,3514709),(829,3547457),(830,25703719004),(831,14315015698961427202052),(832,14499483139698522718212),(833,14610163604140780027908),(834,233103042428978),(835,14942204997467551956996),(836,231453774987314),(837,14351918195407746891782),(838,145655974592827369775372087065332959723524),(839,14610172612439680614406),(840,235302065684530),(841,186925366026245),(843,279798931323641768027426439172),(844,3252503),(846,3186971),(847,3219739),(850,3514711),(852,631425591512823188719278710958),(853,17181909144),(854,3186987),(855,3219755),(859,3416373),(860,3449141),(862,3416379),(865,3547451),(866,14094366441083222614110),(867,1053968769662468258),(868,3383643),(870,1040428282288586916),(872,855786745484386458),(875,3219787),(877,10441334570166161858626),(884,3449173),(886,1058467972921188506),(887,3383639),(889,1765472632016846924),(890,23019364444),(891,3514715),(892,3416411),(893,229254751731762),(900,3514721),(902,16711991398),(903,3416421),(905,3449175),(907,1896069325300359218),(910,495455339551440964),(911,1144042955796766823),(912,3416427),(914,3481963),(921,3481969),(922,999919528095088794),(923,227055728476210),(924,136352462291090),(925,1144052860529279208),(926,1414199006632304682),(929,72846340961481333518287016),(930,8781708649257691111597),(932,16711999641),(934,104466155495574),(939,9408961000353192444006),(940,38387342839918694645800982),(949,9372067508361576652953),(951,14094366441082954178654),(952,1139531116543770772),(955,118761551593629),(956,16711868585),(957,1071984270166769859),(960,15772180658),(961,873798943896707223),(964,102816619552937),(965,131957099831405),(967,195720318378052),(969,8892375579258613211272),(970,873798944970522770),(971,17613853160288775911932482322849480708),(972,567647814427707091306314769947308067086340),(973,9372026984762365960366),(977,13355951675504417628234),(978,14094393464879741657182),(980,210015244501051),(981,140204713123993),(982,1612358492768493606),(986,7933027793835606130841),(988,1720444884026613847),(989,1085498367583994054),(991,8670987650768714547362),(995,8892402629444485013660),(999,136351724134502),(1001,8781690634858308944030),(1002,117658147291287),(1004,128656686538949),(1006,25502392397),(1010,3137899),(1011,15705358435),(1012,116559172567189),(1013,1058467972988494019),(1017,8486358058452586397846),(1019,2292105426830165765949484571869188),(1053,187473981136964),(1055,13355938164705535516714),(1060,138554371448988),(1068,12684951717),(1079,139652608213087),(1081,1121518367435841698),(1095,1040438728588681385),(1096,972895730301067417),(1099,9335110969269954240684),(1100,14462598659850004201478),(1101,1582191371073917402547305542893572),(1102,196819494387719),(1103,136904701624535),(1104,25502392428),(1105,25502392433),(1106,1148538865957069002),(1108,139104127639708),(1111,1541626551262151142884897198227460),(1112,999917328065355935),(1114,1612350796187099174),(1115,1747458233507364940),(1117,13208364209366475874383),(1118,1139541013624758459),(1121,15772475570),(1122,3481957),(1123,999920078253678739),(1124,8154316667325106069658),(1125,1148548761293119647),(1126,3481959),(1128,1148557009375445199),(1131,140754468577483),(1132,1630363545428901930),(1133,1153060609002922204),(1135,131404995747998),(1139,1085496718316355754),(1140,1148549312122773662),(1141,1630365194897940522),(1142,1071985917487964323),(1144,1342104578082299938),(1145,1121518367436087446),(1146,1153061708111864023),(1148,8560329705973794521246),(1149,118211795796118),(1150,1040455773166313638),(1151,995415378645057725),(1152,3137879),(1153,1144031967324389459),(1154,210563725353028),(1155,208915598630972),(1156,1148538315932745878),(1157,3383679),(1158,3416405),(1161,1044962122310926447),(1163,210015244476475),(1164,1148557009912258773),(1165,136904768676053),(1166,3416445),(1167,1153061708514517182),(1168,1540282755714834502),(1169,1058466323385409690),(1170,208915598639163),(1171,186922815889413),(1172,4685981960860928294960),(1175,1603350194404778020),(1176,17047027771),(1177,120960776315085),(1181,194072326029406),(1182,1071984270166999255),(1183,1153061707843354831),(1185,118211795869846),(1186,210015244443710),(1187,1148521271623344282),(1188,8892402627248079167657),(1189,1612358493171146790),(1190,196819494158374),(1191,196819964190790),(1192,1612358493171146822),(1193,3121493),(1196,51682885672989),(1197,195729781760005),(1199,71939794188723605458084010),(1200,1414199006632304666),(1201,208915598811195),(1202,9482770506747238752425),(1204,1724930340168548422),(1206,1148554810352296158),(1207,136904768675993),(1210,5),(1212,17181909145),(1213,1071985919501590726),(1214,8892375605650315206863),(1215,968391031162069145),(1216,127008827916394),(1218,1040435979809480854),(1220,9445872496305608679618),(1221,1144034160576274525),(1222,8560329682332281020552),(1223,1153060609002741948),(1224,470968576149796767899684002923542193684484),(1225,15503515811),(1226,25502392412),(1228,1044931882117308552),(1230,1153061706769293471),(1235,208915598762044),(1237,12544168821175362150437),(1241,208915598630971),(1244,1720444884228071511),(1245,1612358492768493638),(1246,1148557009375559900),(1247,1148557009375559868),(1250,208915598639149),(1251,1071983718196240547),(1252,1531274456680013844),(1253,1139532766214004938),(1254,1044949475913695303),(1256,71032767728592055201939643),(1257,1585317102452645968),(1258,1531274456680013892),(1260,1044957723593662600),(1261,172627486793754),(1262,12483739699),(1264,103916332523676),(1265,7969961814378463568008),(1266,1071986469458731210),(1267,3449191),(1269,16712007895),(1270,1148554259388358830),(1272,1720444884228038743),(1275,103914050592914),(1276,12765845008632473411666),(1277,1612350796187099206),(1279,117269973957713831009583108),(1280,563001636642324512),(1281,139654621479007),(1285,1148557009375518942),(1293,33249260510085932840009798),(1294,210015244632123),(1295,846822926517796884433173405778),(1296,1153061708111864030),(1297,1153061708514156719),(1299,4685981958111276711986),(1300,1148554810352271576),(1302,8670965130571285889173),(1303,8634076146023695310995),(1304,188574767890526),(1305,3449189),(1306,9187528005630316191893),(1307,16711852201),(1308,15168135351),(1311,1049457474862760073),(1312,13758865594),(1313,139103053717676),(1314,1076488965346123938),(1315,128657827389637),(1316,136354072600669),(1317,1040435979809603753),(1318,1148548761561784510),(1320,981901272838471763),(1321,1058450378654703779),(1322,1720444883825385566),(1323,1720444883825385563),(1324,1148547113099706558),(1325,208915598770267),(1327,855787295844130979),(1328,761196308224721044),(1332,1053958868621434964),(1333,1071985918628880557),(1334,119860995530845),(1335,1711436585461702716),(1336,1540300897656692806),(1337,140754602672223),(1338,9335110951675620638893),(1339,132507057873052),(1341,972870438983245972),(1342,1062978720179642575),(1344,1139531116745236676),(1347,1040435980078080169),(1349,1540282755714834454),(1350,3858156880637391879129872562009310750438457350),(1351,126458199302230),(1352,14351972229807048187922),(1353,1139547609620979860),(1354,186922681647181),(1355,841829151022686818468096434180),(1356,3763473600043745951748),(1357,4685914397519326462002),(1358,210015244501023),(1359,228706942173243),(1360,17181909223),(1361,1630365194897940554),(1362,70126220951329077374369958),(1363,140204713124072),(1366,140754200354969),(1367,140754200355029),(1368,140754200207513),(1369,15121510078609214046209153087049875460),(1370,102266125508775),(1371,38365611197765780921311502653806152128594427559940),(1372,968378385771675801),(1373,193528073011292),(1374,999917878961954969),(1375,999917329071923353),(1376,1153058409375523029),(1377,14647124667723489001476),(1379,14351949740946371952644),(1380,14499559723433250127876),(1382,1153060608599883932),(1383,13355938164155175510058),(1384,202317723713613),(1385,69823657405488098287272086),(1386,193520355418141),(1387,563003835665760306),(1388,1540282755446382614),(1392,16644915299),(1394,14094393464882962882654),(1395,127008022667414),(1396,127008022913177),(1397,1144020970262388862),(1399,52178243255081260601996605983754985491),(1400,14499523693536048365572),(1402,1085498367583994071),(1403,572013783364026447),(1404,186923151433747),(1406,1387155418434011165),(1407,1540282755445907475),(1408,1121518367233720404),(1409,1117021365884412015),(1410,104465886945443),(1415,208915598581819),(1417,10403119253),(1418,136905372786904),(1419,120960977551519),(1420,12765570287405265018909),(1422,15772082339),(1423,1144036915529965726),(1424,15168102547),(1425,970579147049783329211019296774),(1427,231454110531634),(1428,9187446923243293974664),(1429,1765458338164301890),(1430,1540282755446382662),(1432,972864391199506568),(1433,1878059875398467634),(1434,1720444884228071486),(1436,227056332455986),(1438,572019282264440900),(1441,8634080632029593223327),(1443,14056842373115293614154),(1444,85772108750997),(1445,12765570287955625025562),(1446,8892389116999288766630),(1447,113261375897752),(1448,120960709206221),(1451,9408879931715770310831),(1452,1720444883825385559),(1454,120960977592474),(1456,209463542431794),(1457,1724175665335251888982071854546948),(1458,16711876777),(1459,16711491737),(1461,1153061708111863998),(1463,16980582641),(1464,25502392405),(1465,1004406083547381919),(1466,1062978720179380399),(1467,208915598770235),(1468,122060220342422),(1469,117572721930475793989894150),(1470,5050909321196418182810300444950690),(1471,136904701575337),(1472,140754603065439),(1473,8707723493685574607012),(1476,8670825501388973662362),(1477,9408924972110828609702),(1479,1531292598890307604),(1480,1711436583985127484),(1483,1148548761762881719),(1485,131954214576300),(1486,8191322751511396016295),(1487,1148547112294277310),(1488,106663500800151),(1489,572025879535517755),(1491,1531292598621872196),(1492,188022595969046),(1493,1148557009375445182),(1494,1720444882751512638),(1495,1153061708312830135),(1497,1540300897656692758),(1498,1720444883825385534),(1501,1153061708514549950),(1502,9408807852129016660127),(1503,188022595969094),(1505,1153061708111470767),(1508,1153061708514443471),(1510,113261912899742),(1515,1121517267924459716),(1516,3137883),(1520,1153061708111732943),(1521,8486326530506013032598),(1522,138551150084245),(1524,65289890285396626838331528),(1528,25636626463),(1529,210015244443679),(1530,4686036005154961473596),(1531,107212853936277),(1533,8781713157805590405283),(1535,8634067138825112166552),(1536,972870439050395798),(1539,1135029166586626245),(1542,195720318345284),(1548,8191340768108593004690),(1550,4612172461069388365874),(1553,572025878461775931),(1557,38387453497865138430525490),(1558,572025879535648827),(1559,571994493996662073095202496662),(1560,1148538865956937887),(1561,122060220833999),(1562,120960977461407),(1563,1148544913472209071),(1565,119860459299015),(1566,193520355475487),(1568,1076460377775333538),(1570,193520221216799),(1571,77077839544019371282784442),(1572,9335124487216131555484),(1573,9187518994583777738920),(1574,633902376736029476273035395222),(1575,121510733455532),(1576,9335137999664885350570),(1577,8781695141206715383966),(1579,132506654990502),(1583,881445952768732451262758518790),(1586,1148557009375428795),(1587,208915598811227),(1588,1139532216055341243),(1589,1148557009375371451),(1591,9445872506752915439803),(1592,139101912670395),(1594,7969930297429825224856),(1595,140204444623064),(1596,140204444623061),(1597,8670969634721742938284),(1599,1040432131183288470),(1600,77380661380285835404099735),(1601,9408915964910835785879),(1603,229256563884123),(1604,127008827957394),(1605,8855482086162989105288),(1608,8523364145386782736542),(1609,77077839584549566758051999),(1610,1085498917339250839),(1611,14094393462682865885246),(1613,9445818463005819003055),(1614,1040456322922487991),(1615,8781690634858913095846),(1617,186922681647133),(1618,1040449724778561682),(1619,855784545655709849),(1620,1148518521434792089),(1626,106664910282911),(1627,172627285237786),(1632,860287595661549730),(1633,1148540514955870382),(1634,12544767872495180750916),(1635,968380583385440407),(1636,1053963273782206618),(1638,11946746019),(1639,8781708649257825427661),(1642,8707921672961711890605),(1644,1139540462862434491),(1647,14020660531782445645949),(1648,1144052860462170342),(1649,113811936993429),(1650,1153061708514123951),(1652,1144046261109653599),(1654,1053955576194228371),(1667,9372026979811341959293),(1670,139651869827258),(1674,136353267695774),(1675,1062978719843868847),(1678,1067475172176011466),(1681,122608030015637),(1682,15503679651),(1685,11585672273255928922138),(1686,972882533544042632),(1690,572019282264383556),(1692,17047175336),(1693,1080995317913796767),(1699,70730351792736861527957666),(1701,14094366432287129591914),(1703,113261375979678),(1705,9335133493865227976861),(1706,990912328102264981),(1707,71032361864182091096711346),(1710,7969961822627082551445),(1711,1076488967493869762),(1712,9408974521053518610622),(1715,131407344656581),(1716,563012082740985903),(1717,15533275520425351880754),(1718,1058450378587398298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2314682 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225c31481c10ac9 0x17443248375114a 0x2e7c0b685aa80cb 0x13f466740918592) (w 0x2f416680568177 0x1ce202bc0651a2a 0x3bc07b804d0176 0x23b4452846b00aa)) (q (w 0x15c35485d106ea 0xcc00480190036 0x13dc16887d280cb 0x298205dca590b96) (w 0x2ec41a40cf812a 0x6400d807f0012 0x14a207cc03300ca 0x1d142b48ab5064a))) (q (q (w 0x172c27b80f906ea 0x6c019806500fe 0x89c00b819e8067 0x2cc5bc406581ea) (w 0x311c0878a4c80ff 0x4ce2e3865e81f3 0x34520b0c0f5033d 0x2400c801b00ca)) (q (w 0x2946498bbc80cb 0x29611d8b971a2a 0x15c05283cd0111 0x2440324057972e) (w 0x2441a803300ae 0x193402b81330032 0x6441a82c9172e 0x202a02bc0330012)))) (q (q (q (w 0x2400c8d1500fe 0xcc19180658066 0x242423380f880ff 0xcc00c806500fe) (w 0x644474403380ae 0x193403386030b96 0x6c01980190ca2 0x14c40668c1880af)) (q (w 0x196006800f0a36 0x24fc50580290012 0xcc03380190ca2 0x91202bc0570036) (w 0x24fc014807f8012 0x6c03386030b96 0x1944326805705a2 0x19202bc0190066))) (q (q (w 0x193c32a85d511d2 0x19c00480190c9a 0x196019801b0052 0x3064006804906f5) (w 0x198a024c00d033e 0x314c0298c07077a 0x195432182d30a62 0xa403380090032)) (q (w 0x19402b80330036 0x44007804880cb 0x19c0048019127e 0x194019801b0052) (w 0x9c16888108093 0x19c02480190c9e 0x2042013c0330036 0xcc032c7fb16ce))))) (q (q (q (q (w 0x223c1908c4a8113 0xca46254091996a 0x296298832109f2 0x29412d8c2f033d) (w 0xef404480610122 0xa40338019180e 0xcc32a80490036 0x9e013864300ae)) (q (w 0x18432482d100fd 0x12400c80270c9a 0x9e00d80330052 0xdd453e8d1d0685) (w 0x158a024c4f70176 0x30c402a82f1156a 0xb4c27b85310a46 0x172c02b812f0092))) (q (q (w 0x64033802714b2 0x6c01980290012 0x66164864c8013 0x216a00dc25510cd) (w 0xbba013c3e507c6 0x22d443e40338012 0x1262024c88310ea 0x2426b40578746)) (q (w 0xc7c18e807f89a2 0x1804001831a8113 0x1b4c1f18ad9083a 0x4fc03f40038ce2) (w 0x13dc29983288123 0x2ee2998614814b 0x29b4436846f10ad 0x3e65b3880e819b)))) (q (q (q (w 0x6f2099c57b13fd 0x10dc5b241678482 0x1b445f2828882ef 0x62e0138a508313) (w 0x9e0c580271095 0x22320c5c9030012 0x1bc378418f9316 0x6462538c2280df)) (q (w 0x20b20cec0470939 0x12b425188390012 0x68603d8502833f 0x68412684eb0df5) (w 0x76c083838d0cfe 0xf945c8861f07f6 0x1fd2083c91d121a 0x152a0d0c7e30012))) (q (q (w 0x32520d3c3610b5a 0x6ee5738af50166 0x18da0decc410a49 0x166402b41c389b6) (w 0x10a409f88f880af 0x185c4b2861883b7 0x7a629889ea83bb 0x343ca823b05b1)) (q (w 0x2d3c1ce8011001e 0x14f46a741eb979a 0x82416f83528413 0x4400680390046) (w 0x28c2006c1eb001e 0x3452007cbb3096e 0xf3c3264011801a 0x42011c10f0c96)))))) (q (q (q (q (q (w 0x80c31d403985a2 0x4d4600410f8c6e 0xec55e80b513c6 0x826364874a83d7) (w 0xb3c16880530021 0x846593875e80a7 0x85e25b89691759 0x86e5d689011765)) (q (w 0x2d32110c3e51839 0xc943dd422589ee 0x17142e18010844f 0x6342978224845b) (w 0x3b607684688487 0x42122c5570a41 0x16602c805d00b6 0x220a02dc3eb042d))) (q (q (w 0x504458405d8b42 0x85e652852904ae 0x13dc1cb8c3b0489 0x200c0078800848b) (w 0x15fc47c400f901e 0x9562d08806849b 0x76e21781db0855 0x22244458ba31089)) (q (w 0x11cc5a38a5a84b7 0x9fe4a98b8e84e7 0xa163f588c700b1 0x19a04fc09f00b1) (w 0x1334008428b891a 0x3941d486da8543 0x1ee216acc4509ba 0x4e416d42d98b4a)))) (q (q (q (w 0x201216dc28d050e 0x1fec4048a870b4a 0xb7e3dc8bad056a 0x2d2c22983a10f31) (w 0x1be44938ca313aa 0x1d7c3ae86e90e26 0x200c400826505be 0x2d9c40787ff10de)) (q (w 0x194432b846d004e 0x1de4014849707f2 0x23ac4c888f085bf 0x1b641b3856d1252) (w 0x20c1d886690d62 0x1ccc5a5845300d2 0x1d743b086f90e42 0x1a2444e863702b2))) (q (q (w 0xf944a585a512a2 0xc14183802113ce 0xb145c4406989ce 0x169c45d85e685d7) (w 0xbc629a873a85df 0xbee2de85bf0021 0x186430b85370cb5 0x13e419085248623)) (q (w 0x17f218dc52f031a 0x1e4c366833902f6 0x149c62b80110446 0x325427d818d0a5e) (w 0x292c63f813d154a 0x2bac0bdc18d0a5e 0xf3c03f42238636 0x18b447f862e8637))))) (q (q (q (q (w 0xc965ec8454863b 0x4205fc0bf1371 0xcbe5f08bc3133a 0x76a0dec1bd0a41) (w 0x14c4193889f079e 0x2dc01a41db8876 0x192c0a08648806b 0x24e0498058816f)) (q (w 0x3202198c4a71099 0x8ec164825d027e 0x290418e43338032 0x8c4348431d8c5e) (w 0x1efc1e589c6866f 0x28840a0807f0046 0x8e27b8b6b0b96 0x23f219cc3610d19))) (q (q (w 0x15c18e4187830e 0x174c0084057893e 0x132c5e4431d8ba2 0x15e19780568677) (w 0x2652096c12d101d 0x3ea13fca6d04fe 0x75c14782ab011a 0x34ec2ee8c4d041e)) (q (w 0xb2400c864b079e 0xb34008408d8476 0x3e607c8824865f 0x5dc408433d8012) (w 0x34d440b434397d2 0xd0c59486190a7a 0x3d4077814b0606 0x332458980c7067a)))) (q (q (q (w 0x31e0fe848b081a 0x31c30c834901a9 0x3bc07a8b130296 0x122c20681fd1992) (w 0x27dc6a940c78882 0x122c5ff4025804a 0x15ac48287a4867b 0x16417c830d1472)) (q (w 0x7f4050809d0606 0x33a42458445081a 0x245b780c7110e 0xd643b58462861b) (w 0x18cc2b5854b103e 0x1d74390861318e2 0xc346928ae5037e 0x24443848b19d2))) (q (q (w 0x2740638b6f09d2 0x207a186c44503fa 0x31c5b7830d02ee 0xc36220833c818f) (w 0x1e6c5be40c7818e 0x28e417a84d3049a 0x34944c080591a8e 0x2740638b6f0012)) (q (w 0x103466480f503fa 0xbd6245830d088a 0x14242b5861319b1 0x1f9c572875f1466) (w 0x2dbc42f84ad05ea 0x27418180091102 0xc34222840d03fa 0x20720fec0c70916))))))) (q (q (q (q (q (q (w 0x31e06381fd02ee 0x7f6063840b1525 0x290417acb5d19d9 0x122c6aa8b13004a) (w 0x1114063877116de 0x92186c1fd1502 0x11145b78b1305ea 0xc3431983971502)) (q (w 0x31c0fe87711aaa 0x10c69c40258916 0x162063c0250012 0x352a0fec4f909f6) (w 0x2d9c69c42f5966a 0xc3601280090086 0x1d7437d84e9100d 0x1ffc40083e305ea))) (q (q (w 0x10c40482bb0ef2 0xc340048b6f004a 0x9402187fd018e 0x203a17ac30d0012) (w 0x244517433d8012 0x292c63f87791a1a 0x8bc4ee832903fa 0x31c299833d05ea)) (q (w 0x9403380090086 0x16144004025861a 0x13a42b987ff0ffa 0x337c3a5890b1a96) (w 0xcf40048043101a 0x24f2021c779004a 0x251441540c783b6 0x19c3a4804283b7)))) (q (q (q (w 0x67e0cf882a8087 0x7f6021844116fd 0x14f401280090e75 0xc3651b804285eb) (w 0x2c62188c4410621 0xfc47884a907e6 0x1b3c356868b0cc2 0x10a44c243298d96)) (q (w 0x8fc10b433d994a 0x5043da88df047a 0x10fc448832d157a 0xcf62ec833c842f) (w 0x50410b860d0f69 0x2af4448832d067a 0x2bc6444217887e 0x14c457380c7015f))) (q (q (w 0x34b4050814a818f 0xcf612e80d501a6 0xd0e31884951599 0xaa445e8a430c59) (w 0xcfc4b743438686 0x2d411d8891067a 0x40c17488ae867b 0x2f8a1a2c45508a6)) (q (w 0xd26306825f02d2 0xd365908b1d00b1 0xd3e66183d70019 0x30f21b4c03b01a9) (w 0x4c07d436d88de 0x30600a80c08027 0x16200ac01501f5 0x8fc02c407580ea))))) (q (q (q (q (w 0x3de07b805881f7 0x16204ec09d00b1 0x3c402c40b98172 0x166075805881e3) (w 0x223c075c23d01f5 0x8f62e589e481f7 0xcd211fc23b05d5 0x172c06b42eb81e2)) (q (w 0x69e27781a681af 0xbba19ac0eb1aad 0x249c54b42ef89ce 0x236004808c86f7) (w 0xdca1a2c01d0689 0x19443254373913a 0xd402c8092870f 0x7ae21e81ea80b3))) (q (q (w 0x41e4868107171d 0xe2e4098b670ff9 0x1d7c374806907f5 0x129c23783e505b2) (w 0xe3607d80a485b3 0xd321c8c44517ed 0x23d4011434d89ee 0xe561898bbe8047)) (q (w 0x1c21cbc4bb1539 0x1c626e84df0712 0xe265d081370029 0x4de1c481370025) (w 0x3aa1c4c573100d 0x2bc12643998656 0x2be217842b0166 0x41a059c9310715)))) (q (q (q (w 0xf040c9410788f2 0x4bc48f85f905a2 0x14ac32a80870b82 0x13142608010810f) (w 0x11cc37a841c825f 0xb1c12e419387d6 0x634293424d8476 0x13e429442d18a5e)) (q (w 0x9664e380b904b2 0x5ee4a4860d02f5 0x34a150c4cb0541 0x14e448d439b813a) (w 0x17c419d834e873b 0x80428a434f8caa 0x181c1c442018a32 0xe2630e878b04f2))) (q (q (w 0x28e2197c32f0c99 0x23c1c543a389ee 0xeae2d48b22811f 0xece5fb80451ab9) (w 0x24bc3c78163171d 0x20643a88a330dd2 0x29bc3e887a1102a 0xef614f881d0ade)) (q (w 0x192432582cb0541 0x26c0008aee878b 0xf5e5898188879b 0x158a1ecc5351319) (w 0x30d44e843dd8b72 0x8fc2348b5d0022 0x28e458e828501ee 0x21fa1f0c23b0f02)))))) (q (q (q (q (q (w 0xfbe43b88850b3e 0x14c429e859f1035 0xfce25f853d103a 0x9521fcc71f10f1) (w 0x95630581bf0e92 0x101605480d90125 0x106c305859f1009 0x2d9c1de440790e2)) (q (w 0xfe4004859f100e 0x201c1e182550c16 0x101c305859f07e6 0xfbc1f98aa6877b) (w 0x95430583f9077a 0xfbe5b3880c877b 0x3e2037c06f1659 0x1d24406425584aa))) (q (q (w 0xef41f98255154e 0xfe63a487f884ab 0x3ec5254407877a 0x101c061805380a6) (w 0x101c17883f3077a 0x30e1de82550c3a 0x4212aca9908a5 0xa1c178c2c7058a)) (q (w 0x159c1e48378877b 0x4e400943798ac6 0x4e604e84108027 0xf26633855d0ea1) (w 0xc0c26e83ed1659 0x13fc1bc43ed93aa 0xddc0494379802e 0x3b608e811901da)))) (q (q (q (w 0x63e0c786231119 0x1cda1f9cc6f0c59 0xdb2203c4ed046e 0xc2c05c436d8952) (w 0xf5425284dc8817 0x351c523846887ab 0x24245873a881f 0x20941c680668837)) (q (w 0x209417a841b0012 0x24412853d0012 0x19c1e1880e85eb 0x209417a85390446) (w 0x2fdc20942f58012 0xbd441c441b8616 0x247458742f58012 0x107e22686fa883b))) (q (q (w 0x11140ee442589ce 0x187431a87d10f9a 0x10a620e87db0fda 0x247421489b30341) (w 0x2474451860a8343 0xf7627b83dc8853 0x8c440c84251035 0xe241ee8961146e)) (q (w 0xaec39e81a90852 0x2654450856b0d7a 0x2145484425923a 0x139c2c986fb0cfe) (w 0x111403f88050242 0x1c3c29c839d0c32 0x4141c7829b0342 0x1cf40d4842907ba))))) (q (q (q (q (w 0x11b45ae84490ad6 0xdc4b080d9132a 0x22841c484250462 0x34e415d86bd123a) (w 0x213201bc63504ca 0x213c03384e7083e 0xe2420e83dd006e 0x1cf44b081a90852)) (q (w 0x228415d89950ad6 0xde35e891d0462 0x39a14dc0cd1249 0x26cc434439d809e) (w 0x1076222880e87bb 0x107220fc963110d 0x57c30c441d806e 0x19c273841d081a))) (q (q (w 0x2417a870f10f2 0x88c41c415f806e 0x57c20f8009104a 0x57e01b891d0012) (w 0x57c48e861d0535 0xa6430e818e8447 0xde0af8037123a 0x88c63c857907b9)) (q (w 0xdc48e8b7702be 0x21ac48e89b2806f 0x226a0afc009006e 0x1cf20c7c7c10f1a) (w 0xe7409541d583aa 0x39c094873d12c2 0x8c41fb80970df6 0xa643118b770d7a)))) (q (q (q (w 0x6dc23c891d090e 0x1a8c34a86b3079a 0x92c0fb866f0d0e 0x740d086bd0462) (w 0x188c0848b77071e 0xa64129891d0532 0x2ddc1c485410d6e 0x19ba04bc231123a)) (q (w 0xe3c0d086950496 0x247414c862316ee 0x25c1fb807d0136 0x24743118109003a) (w 0x1adc118829904a6 0x13c09481d480fb 0x269c0db808501ce 0x19bc35186bd0462))) (q (q (w 0x68400f86870d66 0x76414c8623071e 0x113403e891d16ee 0x55408285050df6) (w 0x8c415d873d12c2 0xa64311807d0d7a 0x222a00fc91d16ee 0x7e0af801f006e)) (q (w 0x45201bc30b0819 0x111455f8b29026a 0x1fb45b387d080fb 0x8ec05240858f9a) (w 0x29636e8366812f 0x17c03083bd05b5 0xc42738422820b 0x1ecc1f5802f005a)))))))) (q (q (q (q (q (q (q (w 0x244f887c8805b 0x139c14183eb0f66 0xbc4a688cd0ec2 0x14dc3de402f8062) (w 0x1e72017c7c1005e 0x144c033802f0786 0x1e82016c02d0f82 0x1f0401687af0ef2)) (q (w 0xbe67282a0805b 0x192c3248d170541 0x111c5bf87a08063 0xb601687b70f3a) (w 0x14d4193843d015d 0xb601687c0815f 0x1d0c21784fb198d 0x42621e81bb064e))) (q (q (w 0x1d2c48584ad0edd 0x4561c4861f102e 0x4a601680851321 0x1a02095c0850cfd) (w 0x214341415f810a 0xfe042803e8343 0x19ba0dbc0850d0d 0x21402841bb810a)) (q (w 0xb43454051805a 0x21434741d5810a 0x21444c41d9805a 0xb43304223805a) (w 0xa6601686688507 0xa6e042802d156d 0x19aa16dc02d0cc9 0xb400242f5805a)))) (q (q (q (w 0xc9e0168696800b 0xb06042802d0581 0x2b1a1c7c0851591 0xb4578439d805a) (w 0xb404282dc879b 0xf760168ac285bb 0xfde01680851519 0x1076016808516f5)) (q (w 0x107e01680851565 0x100e042802d0805 0x108e042802d18bd 0x58e042802d02c5) (w 0x109601680850fed 0xdca10cc02d0431 0x2140794373810a 0xb40428b6281e7))) (q (q (w 0xb404280028853 0xb404281c28007 0x4ce04281328387 0xd1601680850689) (w 0xce6042802d0671 0xca601680850651 0xeae01680850755 0x1c6016808500e1)) (q (w 0xb60168085020d 0x4aa042c085031d 0xa0c095410783aa 0x10ae17a86a2831f) (w 0xf543af86e906f5 0x29601f80a486f7 0x6821f6c70907d9 0x116422b83dd08ea))))) (q (q (q (q (w 0x128c004886a885b 0x27b2218c8631406 0x13222dc0b50b2a 0x1b441b88d6d01da) (w 0x21f2076c0f50512 0xe4c175405d80ba 0x5840a080f5051e 0x2c5a0b0c26f00c2)) (q (w 0x50409f81cb01da 0x76a076c16104de 0x2034311874b1216 0xb5c17b8093013a) (w 0x4f415a846d01f2 0x7040828291058e 0x2413786d102c2 0x3b4232848b0e6a))) (q (q (w 0x17ec127413f81ea 0x183c27b855b0066 0x79c02082c708d6 0x19640b081c1020a) (w 0x1cd43688009027e 0x3b4232848b04de 0xb1c286403381ea 0x17c41a823b01db)) (q (w 0x4fe019801701ea 0x70466a81ed16e5 0xddc27e8b17189e 0x4fc05ec033017a) (w 0x4bc06281fe827f 0x2c5408a8822825f 0x11140ee86170cb6 0x6f2060c0f90182)))) (q (q (q (w 0x1dbc3d28b7f0a56 0x242c0cf800901f2 0x1dea08ac9950e96 0x109c2ce80c30a56) (w 0x53c0a182b50562 0x26543a58115088a 0x28e406088370712 0x314236848d05fe)) (q (w 0xcc00b846508d6 0x4fc097800901f2 0x30602f80f5017a 0x3160cb852b1225) (w 0x31208ac441027d 0x1dbc3d28637061a 0xd52062c00901f2 0x103c206412f88da))) (q (q (w 0x3143ae891d025e 0x2d0c286860d022a 0x4fc06084a10282 0xcc00b80f500be) (w 0x2d0c41a40c1817a 0x304245802508ca 0x2f4019801701ea 0x8ec0768010802f)) (q (w 0x176061805c8067 0x1c8428a83b10f45 0x18dc3af875d13ce 0x2f627785a5076e) (w 0x21aa01cc2cf0071 0x30625084a71396 0x672062cb830371 0x132c61940ed8096)))))) (q (q (q (q (q (w 0x4be15b8338822b 0x4fe0d881ad0671 0x1fa0b0c5f703b1 0x200a0cec06300be) (w 0x1c4c1f641ad96ce 0x6e63a887550dd2 0x8fa0d6c1ad1031 0x4d406a41bd8222)) (q (w 0x72e4ec809100fe 0x76e18783db06ad 0x68e0d181e50349 0x68c0c287830735) (w 0x76c02683bf0616 0xca426c41a58076 0x1e8c41f8ad10bd2 0x45c53d41db8b3e))) (q (q (w 0xaec54d41178142 0x31c407e816683cb 0x3f62498a430916 0x205a0b3c4950b21) (w 0x240d684a30a7a 0x12b429c881683db 0x205a127c1ed01f2 0x12b430e801b0a66)) (q (w 0x6e0f6824f01f2 0x128c07c80090359 0x6c30a41ed895a 0x93e0f688168037) (w 0xa20f6c1ed10b9 0x7f2158c24f146e 0x196c51b80670486 0x7f6004801b0c3a)))) (q (q (q (w 0x2407c82b1011d 0x14a047c19f03fa 0x23c437819f0a66 0xb6c11a8736833f) (w 0x58428c41fd85ce 0x88c1ee81fd03da 0xeb40b984a903b2 0x1ccc606892f0b26)) (q (w 0x1d2c6b48a3313ce 0x228c14f87510ea6 0x1954273860b0af2 0x23c0d6801b10de) (w 0x4da00dc19f03da 0x6c127408f8222 0x17c166850c8037 0x67e0ce864e82c3))) (q (q (w 0x2b04150851d03fd 0xb6c59541ed8bae 0x7fe0a0825683fb 0x93e1d781d5116d) (w 0x4212bc41d0255 0x3dc2b2823f06ea 0x196a158ca770382 0x19c02180bb0486)) (q (w 0xff408184548087 0x1be43af86e908f6 0x25ec06142cf8eba 0xfbc41142d78b3a) (w 0x3c6078828885cf 0x27541fe83050385 0x1bc4389890d0ebe 0xfd413f81ac8387))))) (q (q (q (q (w 0xc3623f867c84ff 0xce603c810301c9 0xe0c11a8b3906cd 0x3fc20080e505d2) (w 0x1a7c36b804d0672 0x36415c82230da2 0x115400582b5076a 0x18ec087839708a6)) (q (w 0x9ec374890b0d92 0x265414f87510e96 0x129c1f2847f0c3a 0xe2c02189308017) (w 0x1941fa861d0052 0xe2c11d800a8087 0x10c0d684a71846 0x2e032847f01f2))) (q (q (w 0x34a021c6550665 0x10fc05a8a35147e 0x2d943fc40d392de 0x2a069c43b01a6) (w 0x5d41b9427b98ee 0xba4547885d0246 0x114c22a83d5039e 0xfec57c8ca31752)) (q (w 0x279c36487090d26 0x1d5451986e90e26 0x2e4450087510e96 0x97405483e508fe) (w 0x249c57f82f28667 0xcca1aaca8f165a 0x1cdc1c5822f0592 0x1ba43058355021a)))) (q (q (q (w 0x115422987510e26 0x9ec5c8874b0d92 0x34c00d83e508fe 0xa7c0058009035a) (w 0xcce355827b888e 0x3cc402857903e9 0xf5403c812315b2 0x115426f88010c16)) (q (w 0x1c4c364870907fa 0x1d4c3a587550dd2 0xccc32a8b710ea2 0x11fc069801b04f6) (w 0x2c00481ad07ca 0x14c40298c4a80f3 0xc0c3898b2d0626 0x6b41f286e907f6))) (q (q (w 0x2c3a880790012 0x6c40084dd07a6 0x14e23f87550e12 0x21e30f856b010d) (w 0x240d68c670c15 0x2c03c8053010e 0x964219405388fe 0x10ca043c039065a)) (q (w 0x446498bbd0732 0x34e2ea85d71906 0x14c06980870c9d 0xa82043c00b00f2) (w 0x2c029808716ae 0x14e03c874900f2 0x101203cc9931981 0xff406d8455012a))))))) (q (q (q (q (q (q (w 0x1d2c37487130d92 0xc8430684fb0ea2 0x148c4ca88170626 0x2d9c00d80790a4e) (w 0x2ab43218531018e 0x240d683e508fe 0x265203cc0530016 0x111c23f88170372)) (q (w 0xd4a043c01b0a62 0x30dc2ea8c8b0a3e 0x21c01d81cb0c9e 0x14c42238a2900f2) (w 0x1fea03cc1e90016 0xce203cc07900a6 0x77c08686df0d3a 0x274c0e783b106aa))) (q (q (w 0x51c5d3845308aa 0x1ba438986c90e12 0x1d443a587551402 0x265414f827f0326) (w 0x240d683e508fe 0x20ac03c801b0016 0x2be4179408780a6 0x8cc21540c7965a)) (q (w 0x494344810d0672 0x115426f83a1018e 0x2e9c57c8ba908a6 0x1b24384869307fa) (w 0x1d2c3aa86e90e26 0xf9423f8c670ea2 0x6b400d80871056 0x21e029800b0012)))) (q (q (q (w 0x6b41f2847f15ad 0x2d1a063c00b0012 0x15ac2b4862506b2 0xc4325820d053e) (w 0x25b42dd84a10542 0x240d684e50fce 0xd3c4ee40318caa 0xcec150832e81a7)) (q (w 0x34c06340db9446 0x6b41f2847f0062 0x1e4029800b0012 0x14c4084031810e) (w 0x30742bc860a818f 0x240d683e508fe 0x1fa409840d38016 0xb7401d80ff0336))) (q (q (w 0xf240b581710ff6 0x10ec06982351066 0xfd427380c70a7a 0x1e4043803108fe) (w 0x2c00481ad00a6 0x2e0298079105e 0x20041e989cd1659 0x4c146403189ba)) (q (w 0x8400e84008027 0x14e14c86d8803b 0x72452982b906f1 0xa2c1588c4e80f3) (w 0xbdc17d83e10f02 0x232200bc23b002e 0x21e1cf849d0226 0x392063c61d03b9))))) (q (q (q (q (w 0x21c20940d3846a 0x2802043c3d70822 0x1cc00840e58292 0x2c3ab410d834a) (w 0xf2c01c4125909e 0x282c2e0891f05a2 0x2d0c1dd82628263 0x159413a862e82e3)) (q (w 0x171c2c388d1078e 0x64e16682cb0022 0x23420cdcc6918c9 0x20d401c81a5838a) (w 0x6e652181e702ce 0xa6c58c812f08a5 0x1e3419b86890dee 0x48443183eb0462))) (q (q (w 0x33945d5801113da 0x21f427781a5106a 0x247c53988751776 0x290c0e881e70372) (w 0x21ac148846d02ce 0x4be0cd88450012 0x76a0b3c6890535 0x1e8c0d3819b86c6)) (q (w 0x71603288348373 0x1044187809f0099 0x9040b7409f881a 0x24409d817082df) (w 0xb2411d85c70636 0x2eac468803882e3 0x776047828683a3 0x8fc143808f04c5)))) (q (q (q (w 0x77e11d820f0426 0xa1c14782ab026d 0x110c29d810c841b 0x5041e78010821b) (w 0x23c147420f842a 0x84e11d83bd011f 0x109201bc037013d 0x4ec0b0409f8202)) (q (w 0x6b60d6886a8203 0xa8207ec49501f9 0x8560eb8b97038e 0xa6212cc443006d) (w 0x64c3254275846a 0x108a0c9c5bb0ca6 0x704521427b95aa 0xd9213fc63312be))) (q (q (w 0x2b4c131405380a6 0x13ec27c82eb0172 0xa2e11d8a391186 0x1bca14dc4ff17f5) (w 0x168c28842b182be 0xde52180368597 0x63e1b1835d031d 0x2112166c0f91115)) (q (w 0x2fdc36342d18716 0x11045578417008a 0xbce5b7860a85d7 0x23204dc09b04a5) (w 0xbaa046cb6f0ca2 0x8ec31680070b32 0x52003cb6f1562 0x14040f1828d020a)))))) (q (q (q (q (q (w 0x3f4154860f0c5e 0x8ec0038a43092a 0x217a003c08d004a 0xfac0d4886111d6) (w 0x36400a8455020a 0x48c04f4105835a 0x1384568845512b6 0x166c2f5881707d6)) (q (w 0x11045b2841b0786 0xcc1d383d107a6 0xbf417f81050c42 0x125407e860f0a02) (w 0x30c11d846d0c56 0x28cc267849b035a 0x1d7439086f90ebe 0x1d8c38487610e66))) (q (q (w 0x2dbc166800715ca 0x1e012808d10de 0xbe420683910829 0x4c143409f8c1e) (w 0x153451b881c8027 0x18cc2b580130352 0x2dbc06180250476 0x275418180308027)) (q (w 0x1d8c37487130e12 0x205c23787b90ebe 0xb9c5b780c3007a 0x2a400740318016) (w 0x7a4437803118fe 0x8ec0d687490a62 0x2c1738b6f0186 0x27ac16c8800801f)))) (q (q (q (w 0xc607c8b670a7a 0x6b45b7870d0c16 0x1ccc0a981b8807b 0x87451986f90e42) (w 0x1d7c3ae876103ea 0x295433a8929167a 0x214c428884f14d2 0x3e4253803d0efa)) (q (w 0x212a01ecb6f035a 0x16745cb82a11752 0x1e2401481ad0a2e 0x2a1c427806d02fe) (w 0x8ec164825d0152 0xb24543884f09ce 0x19da082c2e70016 0x279c082865b0176))) (q (q (w 0x33430f87510e26 0x2c42985790052 0xb8431d40bb85ce 0x2654500874b1216) (w 0x10c07c8331053e 0x2c05d8029019a 0x3c425404385ce 0xad405480f90436)) (q (w 0x6345438c7f00da 0x6b411d80970ef2 0xfcc04640978052 0xd1c1d240bb8ca2) (w 0x8144cc83db06d6 0x41631982a918e2 0x47a091c46f0359 0xff422a809501b2))))) (q (q (q (q (w 0x41445488bd0246 0x1d7c3ae86e90df2 0xb1c64b861b029a 0x1e2411d825d056a) (w 0x9441f280f916de 0xfcc5b28611035a 0x2ec014886f007a 0x10c5b382df012e)) (q (w 0x2184018885c812b 0xd2018c0f90436 0x4141d2800d06de 0x31c445e83470696) (w 0x29d414482291332 0x8ec01882b5160a 0x9445b78789035a 0xf41f98b650c22))) (q (q (w 0xb7c04b80290176 0x2d9c04a87d50152 0x2f0a018c7790086 0x93400684d50ca2) (w 0x21cc05c83350646 0xa451c82f709fa 0xf0463a40358876 0x22426a82f91122)) (q (w 0x21cc51c8b430a02 0x23421d80310052 0x7f201ec1e9006a 0x20c4a783b105da) (w 0x1be400e8b4b08a6 0x1d7437489e70d12 0x1c341f286370ebe 0xf40a8881508de)))) (q (q (q (w 0x1f9c04680f9094e 0x6b40f480350186 0x10645b780310052 0xd616c8816803b) (w 0x83427181c70331 0xf601880290476 0x98c2b281df0331 0x126413b827d11ae)) (q (w 0x24c08988a9159a 0xf4021c3f30476 0x13fc27e8979014e 0xfcc01480311472) (w 0x25610d88008113 0x6b415a82c901f2 0x224054801d0052 0x25e41f980a70086))) (q (q (w 0x13f427f80310052 0xad404a40439472 0xd2401e80a90f06 0x13f4021865101f2) (w 0xc40d68a3909fe 0x8ec4618029003a 0x18dc18982d6807b 0x1c0c389890b14e2)) (q (w 0x62021cb6f0e0e 0x3c07c40198ca2 0x64080831a801f 0x3c32882c90c96) (w 0x74014823b1a4a 0x17c019400f807a 0xd4386408980c2 0x6b4007808d01f2))))))))) (q (q (q (q (q (q (q (q (w 0xf417980310052 0x3e0188815003a 0xb9c00580311029 0x1874188400f801e) (w 0xbdc05c401d801e 0x3332014c23b0f02 0x166400940318476 0x8ec07e8b6f0c66)) (q (w 0x2b92009c7e7001e 0x5f40b740358cce 0x18cc009858f09fe 0x1c84007823b01fa) (w 0x13fc0b740138eba 0xb2c0cd8b3c807b 0x20742b68aa3017a 0x207c3b985a502ea))) (q (q (w 0x1be40a8800f07ea 0x1c3c3b087330e42 0x4c42c803d0eba 0x3e40d68b6f006a) (w 0x206c018801d05ce 0x28dc07c81ad094e 0x8aa009cd25001e 0x163c0e081ef018a)) (q (w 0xcf400340318552 0xc4280809f0836 0x11040bc8037008e 0x8ec3078b6f146e) (w 0x741738013001e 0x10bc5a18b1e800f 0xe8c21b80b911e6 0x4c307800709f2)))) (q (q (q (w 0x342018c00f0476 0x1fe43c1809d088a 0x115406c80890296 0xfac3dc875d0df2) (w 0x13e40d680f9102e 0x30c11d80130c1e 0x21bc5b780070746 0x3c24a846d0062)) (q (w 0x4e200ec01d05ce 0x743fc8031888a 0x183c00384f9146e 0x1e009800f0476) (w 0xc6c04889851685 0x2ec1a181ed0baa 0x3c32883870032 0x23c52f40138592))) (q (q (w 0x8ec00ec06d02ca 0xb243a680070592 0xb2412e4035800e 0x226003803d8476) (w 0x1b442868a45033d 0xbe4064408d851e 0x2360468ba10faa 0x23405c82f917ad)) (q (w 0x8ec01a860f0112 0x22600382c9001e 0xb240188441010d 0x8ec04487810026) (w 0x1e2018c00f000e 0x294c6b681111092 0xb2400980890062 0x4741594013800e))))) (q (q (q (q (w 0x66446181cc8063 0x44c09b82630416 0xb2411d81d7128e 0x4c00380ed0062) (w 0xabc0064079806a 0xd0c1e781010552 0x19441c380191486 0x8ec009803500f2)) (q (w 0x1e00382c9001e 0x1e0038a37001d 0x9400780090621 0x2ac4096400d800e) (w 0xd3424580170cb6 0x24006878107c2 0x19411d800f000e 0xba41c182d4800f))) (q (q (w 0x2dd41228280801b 0x258a007c4f7038e 0x2ca009c4e716c2 0x4fc2a54017800e) (w 0x11c422b40198a9a 0x2c3ff4035885a 0x21e23787fe80f3 0x2052044c0090359)) (q (w 0x2dbc173800b02ba 0xb343ff84470caa 0x1c1c581ad0322 0xb9c0058067019a) (w 0x23e63c808d96de 0x7c54f4095802e 0x6c003838b012f 0x27c21b80c6813f)))) (q (q (q (w 0x23404780f9012a 0x2c02046cb6f05ce 0x1d743d489450942 0xe2c51b801f0576) (w 0x2dbc173800b000e 0x1c1c5893101f2 0x68200fc08d040e 0xb6c1d5826b0b02)) (q (w 0x1a2427884f30532 0x256c07080e30462 0x28cc1f58b1908aa 0x1b243a987330ea2) (w 0x1c1c589250e96 0x7c2cd881708e6 0x194440d82e70036 0x2ac400b8009035a))) (q (q (w 0x28dc1fc87f90786 0x16c1bd8a9a8037 0x200415d80430c76 0x194407c886f1012) (w 0x14c4118801f1542 0xb9c22480070716 0x1ffc3a4801b00f2 0x1d24043801b0e92)) (q (w 0xe3400b40438036 0x1ffc00582e7004a 0x1d2402181ad0012 0x153c17340258036) (w 0x6c3ff87f90016 0x1ea410888048087 0x8c402180f910de 0xe2c0128067004e)))))) (q (q (q (q (q (w 0xb32013c01b000e 0x9c2cd82d90f56 0x9403381ad003e 0x10e00582e70036) (w 0x10c0138b67102d 0x4945b389308087 0x9c003838b0086 0x9c25e801b004a)) (q (w 0x10ec242401b8036 0x246400d40258036 0x5e00d8177002e 0xf0c03e833f12fd) (w 0xc4c31340278036 0x106c1d98b4901d6 0x5ac18187770826 0xe4013881f09ce))) (q (q (w 0x241c3a889e7022a 0x341c00481ad08e6 0xa7c00f801b086e 0x5c289800705ce) (w 0x1fe200bc025146e 0x9600d8a37042e 0x5c01280271009 0x85c3bc87f8804b)) (q (w 0x5c012884f004f 0x9c00d40178036 0x1c3288056804b 0x2c173801b003e) (w 0x5c1fa802500ce 0x6c21d8b651262 0x1e03280070716 0x37c0c7400b9016)))) (q (q (q (w 0x1e34422887d01c6 0x28b40494017800e 0x6e0a0813d08d6 0x7e27e8a6b0ce5) (w 0x3c2012c0071ac1 0x8d40c7402784de 0x73402381368073 0x7428681dd0a1a)) (q (w 0x8ec00482c9007a 0x84c105806c803b 0x7403182c90012 0x1b1c0888014807b) (w 0x82c0ca8287051e 0x17c01e8263015a 0xb2411d8009003a 0x761c48a5a802b))) (q (q (w 0x72a01ec30b0601 0x114a021c53b0076 0xfac21888891492 0x1c00481ad10c6) (w 0x13f44c48c50808f 0x79c0f081a51892 0x16ec004811d055a 0x194c46d85870326)) (q (w 0x142202bc587137e 0x1c4318431001a 0x99453b80ff0a82 0x1d5438487511466) (w 0x10c422a8083008e 0x6b452d874b0d92 0x15ac0048a49183a 0x3600380571112))))) (q (q (q (q (w 0x2e5c10a81bd0541 0x16ec006883500b7 0x712006c00714ee 0x6b41f5886300b6) (w 0x4202dc0070012 0x36c2fa800f12fa 0x139c43a84e51196 0x29dc004805b001a)) (q (w 0x218a007c0070b76 0x1c2dd8431143e 0x139c43a800f0a5a 0x1c4c02d800d09ca) (w 0x6b44448a5b0ea2 0x15ac02b85bb0012 0x2082006c00714ee 0x2c41a800703d6))) (q (q (w 0xbd434d400f800e 0x248454580ab062a 0x101c37881470472 0x28043a8874b0d12) (w 0xa5427383eb190e 0x2924431843114b6 0x1e34444884510ea 0x15c2b5800d001e)) (q (w 0x16e0038009035a 0x9141128ab511cd 0x3402d80230bea 0x2082006c0090b16) (w 0x8e00384f71716 0x16e1508b9d0c9d 0x292402382091249 0x1c0048889108a)))) (q (q (q (w 0xa94297819700b6 0x82c0b2804b1876 0x15c0048023156a 0xd642dd84f70ac6) (w 0x9a011c00d047a 0xc842f78c3b0572 0x89c29687bb01ae 0x8f427b80570012)) (q (w 0x8c5ba85bb0536 0x1c410400d801a 0x9e00388888047 0x12e41a81eb1015) (w 0x116c55f405b800e 0x1c01181c50016 0x196003887480c7 0x2bfc34886f708a9))) (q (q (w 0x19e54583eb0102 0x9cc382838109b9 0x39203cc583190e 0x72c5cb407d8546) (w 0xb4429d803b0886 0x1d443448231038a 0x292427383eb0c46 0x16ec4448863053e)) (q (w 0x15c006800f00ca 0x2c0038009035a 0xac2043c0071042 0x1d4425a84dd138a) (w 0x243437486ef0e0a 0xe541a8408d8dca 0x202c016803b0de2 0x1c3c684dd07a6))))))) (q (q (q (q (q (q (w 0x27140528046805b 0x1c4c48e86f9096a 0xc1401687070e0a 0x1f429d808d198a) (w 0x218c218885500f2 0x17943c6888910ea 0x62c00480cd035a 0x2752016c0070c6a)) (q (w 0x1f403c8303011a 0x218c2188855005a 0x8c3c6888910ea 0x3c04380cd0316) (w 0x240d68057001a 0x1c2a085e50c6a 0x1dc08780f28013 0x242c1dc83fd0842))) (q (q (w 0x1d2c0a386e90e26 0x11fc3118a010ea2 0x10c414f800d87c6 0x215400482cd10c6) (w 0x2152016c0071112 0x202a023c007061a 0xad411d80071572 0xb44023863b106a)) (q (w 0x11fc00482cd1846 0x42023c00710aa 0x248c31086ed0036 0x3bc00f80f68037) (w 0x1bb4137801a803f 0xa1400f80550062 0xa340208c7a8037 0x724120811b01de)))) (q (q (q (w 0x10627f829b0f8e 0xc4376826f0511 0xa1400f801b00aa 0x12c498401b8082) (w 0x6c00388450012 0xb3425381ad0942 0x24444802d008e 0xa7c5fa401b800e)) (q (w 0xbec12d816d056a 0x129c0d6801b0b3a 0x2416680470942 0xb4444885508fe) (w 0x1c42a401b800e 0xb60038862803f 0x21f2018c0071105 0x1c32e4041800e))) (q (q (w 0x12e00387ce808f 0x338202ac0071a55 0x1c6b54057800e 0x1e6003827880ef) (w 0x2b82024c0070091 0x1c042407d800e 0x21e003845a810b 0x10c2046c0070181)) (q (w 0x1c097408f800e 0x1e0038b02812b 0x65427c80b904c5 0x23aa04fc60d09f6) (w 0x1940208a550fca 0x97a052c1bf0062 0x2e6c52540a7816a 0x63407d83d90346))))) (q (q (q (q (w 0x2ce23581ac815b 0xcac64f820f0865 0x31fc130860d01d6 0x118c0d640bb831a) (w 0x2ae40ff80a6817b 0xec29a80ac814f 0x2ee05a80ba815b 0x3f2060c4fb030d)) (q (w 0x124c5a840c38482 0x1ce29d8072818b 0x10a2063c23b0779 0x3ac02c40218042) (w 0x2be057810880b3 0x70a064c3e5059d 0x169410c40cd87d6 0x35e0e9832881a3))) (q (q (w 0x6b206dc3710359 0x13040d640e386ee 0x3ae1ba81ac81cb 0x6b2076c4c50359) (w 0x122c0d640f1891e 0x3d607a81ac81f3 0x6b2077c0ef0359 0x12240d640fd8922)) (q (w 0x3de07b81ac8203 0x6b2082c4650359 0x1124267410988d2 0x456224837c8227) (w 0x4c208dc44909a9 0x2ba4057411f8ca6 0x33625b80cc815f 0x35a068c4ad01a1)))) (q (q (q (w 0xd8c26c815503e6 0x23ac0d38ad10bd2 0x1c84398850b0a96 0x1c644f3870f0df2) (w 0x109206bc9fb0e3a 0xbc0e8412388ea 0x11c4091402f8ca6 0x1042b680308247)) (q (w 0x2d2c11b841e824b 0x1ba096c6f90df6 0x114a037c315060a 0x4b637c812d06c6) (w 0x5fc0e28ca90015 0x442ce84e90a2e 0x19438c85c90b8e 0x8dc00b412f8b82))) (q (q (w 0x4bc020401785a2 0x5440b0412f824a 0xb4403d834501b2 0x27241fd8b4b045e) (w 0x243437c86fb025a 0x2241f5804112ea 0x17242e38011025e 0x15d42748419011e)) (q (w 0x11bc02081250aee 0x14ec011407b8112 0x67400883c10bf2 0x15ac20c8649016e) (w 0x1c1455d412f8ca6 0xb44169812d1936 0xbc1e2864b016e 0x25d42b5812f005a)))))) (q (q (q (q (q (w 0x194c2bb857509d2 0x2e04044846f07ca 0xbc0e240b78ca6 0x49405b807b005a) (w 0x26f203dc04100f2 0x1ec00f898f012a 0x49403c856b0ca6 0x6cc1f8841e80f7)) (q (w 0x1be413489db0252 0x245a05bc2310d7a 0xaec05b81298eba 0xb3409482d0816f) (w 0x15142268c2a825b 0x4b435e826913b6 0x13a44ba8231016e 0xb4415d85770aea))) (q (q (w 0x37c08340b7859a 0x16cc2a1845701c2 0x114413840df8b62 0x5c615412d8c12) (w 0x1824138401788aa 0x57c11180e108b2 0x15142a180df08ea 0x1af425385b10b66)) (q (w 0x99c05b40df8df2 0x13a42aa81b3006a 0x37c39086f904ca 0x25d402085750aee) (w 0x1ec16682bb094e 0x18cc148826c816f 0x4b400b846d089e 0x1be406f80b70a92)))) (q (q (q (w 0x13a44ba856b0d7a 0x1e402085770aea 0xb3415d8265094e 0x1ec166812900f6) (w 0x7140bd8022802f 0x1c2ce8125016f 0x2da06fc07b059a 0x57c1118121045a)) (q (w 0x1c2090c97508ea 0x15d44ba81211276 0x129c02081250aee 0xb8a090c07b059a) (w 0x88c15f8147043e 0x6dc0af82910d6a 0x25d423684750c66 0x5240a381068253))) (q (q (w 0x19ec0948070820f 0x29543b187650e12 0x25d42b5812100ca 0x1042bb85750ada) (w 0x1ec16684a700f2 0xc7c01e407181be 0x454146860d04de 0x6a401680c518e2)) (q (w 0x115c2aa83eb01b2 0x1d7437c872108a6 0xd841d384a70c6e 0x26a01ec2d10082) (w 0x6d4000823302aa 0x6dc14886950d66 0x11b423a86330376 0x1ae43908555007a))))) (q (q (q (q (w 0xd8431b875f0eba 0x13a44ba856b00e2 0x129c02085770aea 0x7c00b807b059a) (w 0x1a22000c0df00f2 0x6bc1ee803501a6 0x1a2201ac04f0aaa 0xd422583190072)) (q (w 0x684351847509d2 0x1044ba84750376 0x1d7439086f90ebe 0xb3425382bd0c7a) (w 0xaac08b8632806b 0x7140118443021a 0xb4400f80610016 0xfac4fc80328073))) (q (q (w 0x984011802d030a 0x8ec17880b11572 0x2c0f8801105a2 0x1d7437c8035038a) (w 0xb3425382bd0c7a 0x5c06f80010072 0x4942bb85750ad6 0x603c804100f6)) (q (w 0x13e407280f70065 0x28e414584fb013e 0x14340ce8104802f 0xd622189328067) (w 0xe627d84f90139 0x18cc63880350015 0x4444f0403d81f2 0x291c6b381050682)))) (q (q (q (w 0x1d7435e8054809f 0x23416882bb0c76 0x13c07c810901b2 0x18cc14884150822) (w 0x412030c2cd01f2 0x1c652387d919c6 0x23605e8d230211 0x24c40e2852f1319)) (q (w 0xb4400580cb13c2 0x234038840d0232 0x18607c863300c2 0x1c420684430015) (w 0x4ec015409b811a 0x104402780bd0212 0xf4030809b082a 0x15ac00080f90c66))) (q (q (w 0x1e400f807b024a 0xae36182708003 0x1dc01ec1eb0015 0x99436289310ebe) (w 0x1ec0008231059a 0x13e0e2804109d2 0x120457e85070805 0x1d7c09586e90d72)) (q (w 0x25d4615863f073a 0x10042838afc80c3 0x26e04c86e90d72 0x18204ecae90015) (w 0xb342bb857509d2 0xb3415d81b30a8a 0x328c1d882c080c3 0x30ac391867911b2)))))))) (q (q (q (q (q (q (w 0xf8c0518689066e 0xb342748975005a 0x7142bb8575013a 0x49c138409f80c2) (w 0x2b640af82c10446 0x1afc33c86a51946 0xb41f18689066e 0x27c2d885b3013a)) (q (w 0x15d4274897500c2 0x13c0e282cd0aee 0x10403d80010462 0x6c40d98084809f) (w 0x13d435e83e904d2 0xa4c3af875d0d12 0x2bf2030ca1d0576 0x88c042815f02e6))) (q (q (w 0xd64059409f92ea 0x28e138855501b2 0x104274800700c1 0x18616684b10966) (w 0x3c41728d5f016d 0x37408280b3010a 0x57c14b805501b2 0x25d40d881b30446)) (q (w 0x95a059c2650082 0x2cc13480a3052e 0x1044ba86bf0e46 0x13d41f4809e8147) (w 0x1ae427485b30d12 0x2bf40b983cc8167 0x1ae41c7815f0136 0x1c9436e83848137)))) (q (q (q (w 0x9a40b986c1000a 0xfa4274829715fa 0xac394400587ce 0x1b74351838501ce) (w 0xf9c002803f0376 0x6c434484e907d2 0x1ae4059809b0446 0x12c403082bb0146)) (q (w 0x13c25084a70966 0x15d427489750462 0xb3409280790aee 0x16000804100f6) (w 0x712015c52d015d 0x2da01fc00b15d2 0x18631c804f8b3a 0x2fcc56a82570c6d))) (q (q (w 0xf8c34487070ebe 0x25d401f802d011e 0xb342bb857509d2 0x1e6000804100f6) (w 0x26e25383e50585 0x23641c282ed1375 0x28e11186d709d2 0x28c0da81570f59)) (q (w 0x26c15e82230d5e 0x1bec38c86890e46 0xb0c25884b309d2 0xb340208065000e) (w 0x13a4344875f176a 0x1400080410aee 0x1ec166807900ca 0xf8c01e802c80f3))))) (q (q (q (q (w 0x714011800100f2 0x6d41af88d8807b 0x6dc09586b30506 0x1d7437487211946) (w 0x16c425886370ebe 0x3a42538ad480f3 0x2434374810b0e0a 0xe3c6518099053a)) (q (w 0x144111812b0d46 0xaf403c810703aa 0x25d41198235057e 0x14616680410c12) (w 0x1865da806100c9 0xff4240802107fd 0x1843af86e90492 0x15d40288233046a))) (q (q (w 0x1ec16681250aee 0x182400280010082 0xc9431b4001807a 0x2eba002c609094e) (w 0xf632981d102e2 0x5616880150389 0x2b3c0d48c71050d 0x23c0fd405186fe)) (q (w 0x21c55f4061805a 0x13e4195830080f3 0x21e06c828c80f7 0x2f204cc0ef0211) (w 0x3bc082409b81b6 0x2be27380648147 0x2b641fe80a9019d 0x1582059c3eb08de)))) (q (q (q (w 0x3da065c0e309fa 0x32e07780cb0f8e 0x2f2067c4790441 0x46431940bd81d6) (w 0x34e0268a430822 0x4032859f01ad 0x35e3f389750082 0x103206ec0470c61)) (q (w 0x18ca038c08d00e2 0x412046c0dd0b22 0x104206ec109148e 0x2c4c06e407180e2) (w 0x44163814281bb 0x2d2411f83a506d6 0xaac6388b130812 0xe451c40df8c66))) (q (q (w 0x1f411881e48073 0x39e166802d05a2 0xbea01cc0390015 0x424065c0cb01ea) (w 0xd8c16d40db81b6 0x2e4648843281d3 0xa2c27c82c5058e 0x2e651c84fb1472)) (q (w 0x31c205dc0bb0015 0x11c2c3863301b6 0xa2207bc0f90686 0x41e07c808d01de) (w 0x105458980450065 0x31c4155830f006a 0xce07b80f9020e 0x104463880a10119)))))) (q (q (q (q (q (w 0x104201ac443006a 0xfda022c54701ba 0x23637c81f701d2 0xf7c0a780df0829) (w 0x2ac5d940a1861e 0x1d41f5808d0de2 0x13e427d86990066 0x88c0ec823b1472)) (q (w 0xad40e280070b62 0x43c31d863717e2 0x23c016897504ca 0xd400540338082) (w 0x24a055c0f9011b 0x2a422c80d90072 0x25d45388bb31532 0x13ec27c851307d6))) (q (q (w 0x1be4389808f1472 0x2ac1f583190eba 0xe6019875f005a 0x1b2c26c82470a1d) (w 0x1c2a583630506 0x44ba83f50072 0xc643ae87211466 0x1a2411a822f038a)) (q (w 0x10401680ab07d6 0xce03e80330ebe 0x18ac12c80a1006d 0x9fc53a8c710556) (w 0xad40e2859d0476 0x161c31d86370cce 0x21a01cc343008e 0x290c31584550382)))) (q (q (q (w 0x8ec046834308da 0xe43ae86f9038a 0xcc07b811307d6 0x112019c02d011e) (w 0xd621a80f9006a 0x7140328c9d1471 0x30c205403994aa 0xc8c208841311f6)) (q (w 0x7ac14680c71626 0x1c2a680230352 0x71411d8a39193a 0x129c01c875d0e42) (w 0x4020807d006a 0xcc0628c71086a 0x31c0148942806b 0x161c06981c1038a))) (q (q (w 0x31c401a8343008e 0xb3401980c5086a 0x24409a83688053 0x42408280eb00fe) (w 0xce22180f900e2 0x1940e280fb1185 0xcc0738a9b09ce 0x2c35e805501b2)) (q (w 0xb449887a90eba 0xa4c15d8231011e 0xb34007802905a2 0x714025806c8053) (w 0x1e3c02883088067 0x60a01ac70f0e42 0x1c6439780490596 0xb2436586a7006a))))) (q (q (w 0x8d40e2828305b6 0x139c4ba822f0466 0xc4032859f0002 0x54c0ed40358082) (w 0x7d437e80490116 0x1c6439788c50e4a 0x2ccc342868900d6 0x167c18b8315006a)) (w 0x25d4000804101ae 0x139c04483eb0062 0x3580ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917037),(1,846781817947980026834411962398),(2,4685968441264879067162),(3,128658296529007),(4,17114734827),(5,152),(6,4686035996358533095484),(7,215),(8,13825851550),(9,4612194981815633010738),(10,17114677306),(11,70730683811596246573310042),(12,60149798141751235799932432834730622980),(13,138554640261332),(14,208922913775707),(15,1736788),(16,3136257265096450080786),(17,168),(18,1148556459552653502),(19,2064508),(20,17047724245),(21,132506655056025),(22,1753174),(23,1148557009375387831),(24,1966192),(25,17114292326),(26,631425893449125689643630256212),(27,1139529467276132514),(30,77078356138430074340204727),(31,1892567),(32,1917034),(33,8892335065006525980825),(35,17249059056),(37,12282290278),(38,13691617436),(39,16175128687),(41,222852783929093840212819329028),(42,1414232541736960026),(43,139654890127590),(44,7158160948402228273300),(45,1761449),(46,131957099847791),(48,7895778479531149140018),(49,17114521813),(50,1884262),(51,103366773562278190124818451),(52,8539208914063286591853024137355333),(53,486442641329258546),(54,140200283398310),(55,3800452668132514504771),(57,1085468127255666841),(58,13020446739),(59,1896133097444515890),(60,9408807868622026645657),(61,1040449724980166851),(62,1917027),(63,122609909481630),(66,2877989338365145890834),(68,2089050),(69,1657386792662163501),(71,1753183),(74,77380661434357070761205949),(75,69827377741883),(76,990902981246558298),(77,1058467972988379226),(78,15503909047),(79,51177002035677189653110563575131521042),(81,999920076105949274),(82,8855491124145750261802),(83,8228216244056324718745),(86,1080990916444233881),(87,1884259),(89,6937425934758604869500987173953621),(91,16175186151),(92,1040453574143205559),(93,127008022913193),(94,1058467972988395610),(95,4685981960309830230038),(96,127008022798499),(100,1724930340437008413),(101,8892393622245230207066),(102,12655038442301070958677),(103,4612172461069321281586),(104,1039908020563920274645999386628),(109,72846488553451071154380890),(113,129206240960602),(114,122609976598618),(117,129206509461594),(118,122609976205402),(119,102814874558554),(120,139103053652058),(121,351306061715791890),(122,102815008776282),(126,139103053258842),(128,121510330736730),(130,122060555894874),(132,120959836307546),(135,210015244501039),(141,1144036914724323419),(143,9408979020804250853545),(145,34155585908381434494828548),(153,1747458785141817348),(175,1769956437951479812),(177,46733874995221),(179,145657137991884338798340874955976585134084),(181,563012082405703748),(186,195720653889581),(192,1612350795918204963),(196,9298014799895098245269),(208,1783467236833591300),(211,13355929156956256428111),(226,182),(231,193520355352645),(232,1148557009375445175),(234,213860246470686),(236,217708537167902),(245,118209782292633),(251,27985068067),(256,1612345298024710191),(273,215509513912350),(278,132507192058014),(287,1058448729051619482),(289,1085496718316200105),(293,25502392365),(295,115457101750639501997621278),(298,57491179856237720010652281748337082372),(314,1787965339372634116),(317,107607384939975278986960914),(339,25502392349),(344,33852911673072113168908292),(353,4685954936513512489010),(357,1657386792527945775),(358,2080894),(360,1523770),(366,382843903960907794),(375,13578415989046484197455),(376,113262516986039),(396,28253503523),(398,140203773485214),(403,34155142983842989261160452),(412,1270046982769172501),(438,193520154091551),(441,3991987215282628121533946897725072046939062276),(459,210015244476447),(469,1765473183786131486),(490,1585329197416144975),(505,1153060608600146107),(527,225328059175747842285173432324),(530,34155032438489284604035076),(533,1274554980711415812),(571,1531273906789957709),(602,1540287703517159503),(702,1531274456545771549),(712,139104396091548),(730,1720444883556876367),(731,1720444883556876335),(749,23891632173),(770,210564866203708),(819,14094370921041806483550),(826,572015983461122086),(834,233103042428978),(836,231453774987314),(840,235302065684530),(860,3449141),(862,3416379),(868,3383643),(872,855786745484386458),(884,3449173),(891,3514715),(892,3416411),(893,229254751731762),(900,3514721),(903,3416421),(905,3449175),(907,1896069325300359218),(912,3416427),(921,3481969),(923,227055728476210),(940,38387342839918694645800982),(967,195720318378052),(971,17613853160288775911932482322849480708),(1006,25502392397),(1011,15705358435),(1017,8486358058452586397846),(1053,187473981136964),(1055,13355938164705535516714),(1122,3481957),(1157,3383679),(1158,3416405),(1163,210015244476475),(1166,3416445),(1172,4685981960860928294960),(1175,1603350194404778020),(1176,17047027771),(1189,1612358493171146790),(1191,196819964190790),(1192,1612358493171146822),(1196,51682885672989),(1210,5),(1215,968391031162069145),(1223,1153060609002741948),(1226,25502392412),(1237,12544168821175362150437),(1244,1720444884228071511),(1246,1148557009375559900),(1267,3449191),(1293,33249260510085932840009798),(1294,210015244632123),(1299,4685981958111276711986),(1305,3449189),(1322,1720444883825385566),(1323,1720444883825385563),(1338,9335110951675620638893),(1339,132507057873052),(1354,186922681647181),(1374,999917878961954969),(1375,999917329071923353),(1382,1153060608599883932),(1384,202317723713613),(1386,193520355418141),(1396,127008022913177),(1403,572013783364026447),(1404,186923151433747),(1420,12765570287405265018909),(1430,1540282755446382662),(1432,972864391199506568),(1438,572019282264440900),(1445,12765570287955625025562),(1452,1720444883825385559),(1479,1531292598890307604),(1492,188022595969046),(1528,25636626463),(1558,572025879535648827),(1589,1148557009375371451),(1592,139101912670395),(1619,855784545655709849),(1627,172627285237786),(1692,17047175336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2314682 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x110c01a8a75006d 0x183c005851302d2 0xcc036823b0592 0xb463583f5038a) (w 0xce01480630052 0x8c005811f0159 0xde0148035838a 0x48c212838308a5)) (q (w 0x1c6403582ef0bda 0x1a4437b86fb0e5e 0xc5c4a7403989ce 0x4cc0af81d50756) (w 0xe619380390af6 0xe2022c0e1196d 0x139c1f586fb0e32 0xc54568841e8073))) (q (q (w 0x8042d4818100aa 0x1140ba8039056e 0x1bdc35f88c51632 0x1a2434287190e5e) (w 0x23c1f586fb0d22 0x8c0058079005a 0x8c404489750062 0xa401982d10526)) (q (w 0x71401b806509ce 0x176c0e7815e8073 0x642d7822300d6 0x231407f84b5008a) (w 0x1bc438286bf0e46 0x1bec34486850b22 0xb404a83eb137a 0x263c00080410942)))) (q (q (q (w 0x194c00481d1005e 0x19427381c50072 0x25d41688231006e 0xa601480890066) (w 0x11da019c23304e9 0x2b4011403787ca 0x114a01cc1c50016 0x15f2024c4b90762)) (q (w 0x143a028c3e508f6 0x1c3c48686fb1356 0x71404e802c80ab 0xc402082cd1372) (w 0x1bec040802080c7 0x23c1f180bf15aa 0x2b52035c01f005a 0x1d404280210966))) (q (q (w 0xea4035807b0182 0x179c181830502aa 0x1e3c285808b0596 0x152c1ac854d003e) (w 0x1ccc38480230e42 0x1d743b087631466 0xc403e80630ebe 0x10402e80010052)) (q (w 0x1c240354021859a 0x1d743b18157043a 0x19d40528929167a 0xc4016808f16b2) (w 0x10403284ef0002 0xa41668021001e 0x3c46388acc801f 0xa010c3f301fa))))) (q (q (q (q (w 0x7c237802d019a 0x169401c80648007 0x289a02ec031059a 0x5d454a81a10066) (w 0x25640688a330dd2 0x23c1f18a1b062a 0xc44ba82cd005a 0x139c02e8029003e)) (q (w 0x27a031c03900ca 0x252c1348ad103f2 0x1ccc1f383e902ea 0x28cc35c89e70d7a) (w 0x1d7c3ae87610d12 0xaec50e82310526 0x3c404d406b89ce 0x3c0238acc80db))) (q (q (w 0x3f4051407198e2 0x1ac168806d00e2 0x128425384b10966 0x7c018800f059a) (w 0xe4032805d0052 0x3c023802080d7 0x8402d8d388043 0xbb43cb402180c6)) (q (w 0x5d40ac80490206 0x2544200845315a2 0x1a437c87331296 0x20c51986e913ce) (w 0x1d7c3ae8761000a 0x11bc1f28637144e 0x1504166806b0042 0x7c0188975001e)))) (q (q (q (w 0xe4032805d0052 0xff419c8b4a801f 0xfc04740218df2 0x8d416e850a807f) (w 0x256438786fb00aa 0x13c31b4047805a 0x7c00780470eba 0x2a023c2cd0052)) (q (w 0x3c00080470056 0x24c201fc03f00fa 0xbc400b40478176 0x11c16880b901ca) (w 0xfc1f1802d038a 0x14a00bc029003e 0x20fc2a5831502b6 0x1c4c3908a95165a))) (q (q (w 0x2043af875d0dd2 0x1843ac8b5915ee 0xfe4ba802d011e 0x29a023c43d1579) (w 0x128407282c3045e 0xfc0e2800b008e 0x1040148001003e 0x5c003806500fa)) (q (w 0x1c2413d403f859a 0x29543af87631466 0x71400580470942 0xfc30483e900c2) (w 0x1040148001003e 0x5e166801700ca 0x18dc08785b10005 0x952001c4a717e2)))))) (q (q (q (q (q (w 0x1d7c3ae83190df2 0x33459680670006 0x144c0058ae9005a 0xf9416684a712ea) (w 0xa400f81c508de 0x56c0d580848007 0xdb426e83050562 0x2a541fd81a7107e)) (q (w 0x20c37487210e12 0x1d7c3ae87630192 0x1c52b82c3000a 0x129c020897500ca) (w 0x1794001846f07ca 0x10403e800f0002 0xa400f8017059a 0xf9448680208007))) (q (q (w 0x1e384836c800b 0x13407580fd0131 0xa3416381c10022 0x8fc11d8c710512) (w 0x5c07880da802f 0x23a00bc5870196 0x71400584a1008e 0x1d7c0f580768043)) (q (w 0x90c032863b09ce 0x8c400580210046 0x71400b82d10576 0x3c01482cd003e) (w 0x16403f40178006 0x7dc21580048043 0x24341f283fb060a 0x137a002c90d15f2)))) (q (q (q (w 0x18ec002870505c2 0x99423784a7072e 0x1d8c0038004807f 0x129c132803f0eba) (w 0x2bc37d400588de 0x245c11882430eba 0x25d400282d11262 0x71400f83e5059a)) (q (w 0xa40078003002e 0x11402880188007 0x1cdc35f87230dca 0x8c41f2897500ee) (w 0x1e01a8002800b 0x15ec183883b006d 0xff412486fa801f 0x7c23783e5121a))) (q (q (w 0x224003806509ce 0xdca00bc0030052 0x1bac462817500ce 0x256426f81450166) (w 0x25d4016808f00de 0xdb4032800f09ce 0x1c640f5846f07aa 0x2c00b86f10e0a)) (q (w 0x7c01881c50046 0x1c00180890052 0x141018166801f 0xb4407982310526) (w 0xf425a80671752 0x25d4017802d011e 0x194273846f07ca 0x240208001000e))))) (q (q (q (q (w 0x1c141b686f1001e 0x7c0018089002e 0x42001c1c50052 0x1605e810501ea) (w 0x1e0778a770195 0x52007c003004d 0x3401640118462 0xc1668027011e)) (q (w 0x7c005829f0056 0xb2006c003004e 0x2d640e2802303d6 0x104166800d00ca) (w 0x2c3a5890b0036 0x9c00f847f132a 0x44067400d8006 0x403e800d0112))) (q (q (w 0xc013801f0036 0x7a00ac039001b 0xc0138089171e 0x28cc374892f02c6) (w 0x15e40b5861f0ea2 0x22423c806509ce 0xc40018027003e 0xc006801500ae)) (q (w 0x4042c480da801b 0x5e0018056802b 0x9200cc0030311 0xa9c0af40038006) (w 0x8200dc24b0fba 0x1408480e301d6 0x1b44144804d023a 0x8ec00a80070032)))) (q (q (q (w 0x2cc401d8022800f 0x2afc21c80b501da 0x35401d87f2802b 0x46c02f81350282) (w 0x10e44bf83cb002a 0x3400580b5157e 0xd6c1274015838a 0x1c24019845309c2)) (q (w 0x1d2c3aa86890d92 0x6c23983eb0ea2 0x76415a82e1000e 0x18ec2da86670446) (w 0x7142f28bf10b6e 0x11cc002400789ce 0x1d7448e899508da 0x18145ac4005800e))) (q (q (w 0x25c16880050082 0xa7c01180730086 0x25d400781c50886 0x34047802d059a) (w 0x16005801500ca 0x2c03c87170059 0x7400880230ea2 0x1e00687e7001e)) (q (w 0x140048089038a 0xb1c61682d0800b 0x2c00082cd194e 0x16e42e0822d0096) (w 0x144c00780b70b3a 0x5c000c1c5000a 0x8c03c800a800b 0x4a004c00d000a))))))) (q (w 0xb41f582d10462 0x19400480050112 0x2600780010062 0x1e00280070111) (w 0x97400180b10639 0x2400082c90476 0x71400280070016 0x10072)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h26 h28 h32 h44 h48 h50 h52 h58 h59 h61 h64 h90 h100 h105 h114 h122 h123 h125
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1375 28)
  have u27 := (R u32 (R u28 (R u26 Z1376 26) 28) 32)
  have u20 := (R u32 (R u28 (R u26 Z1386 26) 28) 32)
  have u12 := (R u32 (R u28 (R u26 Z1387 26) 28) 32)
  have u60 := (R u32 (R u28 (R u26 Z1388 26) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314682 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4022 u12 12),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1129 7),(R Z2142 u58 58),Z2910⟩,⟨⟨(R u1 Z382 1),Z4161,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1466,(R u48 Z2342 48),Z3373⟩,⟨(R u6 Z635 6),(R Z1687 u105 105),(R Z2537 u114 114),Z3756⟩,⟨Z911,(R u6 Z1909 6),Z2768,Z3920⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z4045 u20 20) u60 60),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1190,(R (R Z2193 u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z460,(R u32 Z1496 32),Z2382,Z3445⟩,⟨Z686,(R u100 Z1775 100),(R Z2641 u123 123),Z3803⟩,⟨(R Z999 u92 92),(R u70 Z1950 70),Z2808,(R Z3945 u20 20)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4085,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1260 121),(R u100 Z2263 100),Z3245⟩,⟨Z524,Z1549,Z2419,Z3594⟩,⟨(R u71 Z732 71),(R u100 Z1836 100),Z2700,Z3841⟩,⟨Z1039,(R u71 Z1993 71),Z2837,(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4128,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1373 u92 92) u123 123),Z2317,Z3317⟩,⟨Z596,(R u32 (R u28 Z1593 28) 32),(R (R u48 Z2459 48) u64 64),Z3690⟩,⟨(R u65 Z824 65),Z1866,(R Z2747 u125 125),Z3884⟩,⟨(R u70 Z1091 70),(R Z2061 u112 112),Z2857,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4028 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1144 71),Z2158,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z399 65),(R Z4165 u60 60),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1477 u125 125),Z2360,Z3380⟩,⟨(R u6 Z651 6),(R Z1715 u36 36),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3762⟩,⟨Z929,(R u6 Z1921 6),Z2782,Z3930⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4066 u27 27),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1213 u96 96),Z2214,Z3198⟩,⟨Z474,Z1516,(R u48 Z2386 48),Z3501⟩,⟨(R u7 Z700 7),Z1784,(R Z2646 u123 123),Z3809⟩,⟨Z1004,(R u7 Z1962 7),Z2813,Z3952⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4089,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u28 (R u26 Z1272 26) 28),Z2276,(R (R Z3258 u123 123) u125 125)⟩,⟨Z557,Z1573,Z2424,Z3620⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1841 100),Z2710,Z3868⟩,⟨Z1048,(R u71 Z2000 71),Z2841,Z3977⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4136,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1450 u61 61),(R (R Z2327 u105 105) u125 125),Z3321⟩,⟨(R Z606 u5 5),(R u1 Z1647 1),(R u57 (R u50 Z2493 50) 57),Z3710⟩,⟨(R u65 Z834 65),Z1880,(R Z2752 u125 125),Z3897⟩,⟨(R u70 Z1100 70),(R u57 Z2074 57),(R (R Z2881 u52 52) u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4033 u20 20) u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1153 71),(R (R Z2166 u105 105) u122 122),Z3095⟩,⟨(R u65 Z411 65),Z1481,Z2365,Z3386⟩,⟨(R u70 Z667 70),(R Z1744 u114 114),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3778⟩,⟨Z937,(R u70 Z1935 70),Z2793,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4072 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 (R u26 Z1223 26) 57),(R Z2221 u123 123),(R (R Z3207 u122 122) u125 125)⟩,⟨Z506,(R (R Z1530 u90 90) u96 96),(R u48 Z2390 48),Z3521⟩,⟨(R u71 Z717 71),(R u100 Z1827 100),(R u100 Z2681 100),Z3828⟩,⟨Z1019,(R u7 Z1971 7),Z2820,Z3960⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4118,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u28 (R u26 Z1283 26) 28),Z2294,Z3291⟩,⟨(R Z576 u92 92),Z1579,(R Z2430 u112 112),Z3644⟩,⟨Z792,(R u100 Z1848 100),(R Z2724 u61 61),Z3876⟩,⟨Z1057,Z2005,Z2846,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4153,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1454 u61 61),(R u48 Z2331 48),Z3328⟩,⟨Z618,(R u1 Z1656 1),(R u57 Z2502 57),Z3718⟩,⟨Z845,Z1886,Z2757,(R Z3904 u12 12)⟩,⟨Z1110,(R u57 Z2081 57),Z2892,Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4039 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1163,Z2170,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R u26 Z440 26),(R u26 Z1488 26),(R Z2377 u112 112),Z3425⟩,⟨(R u70 Z676 70),(R Z1768 u36 36),(R (R Z2618 u52 52) u59 59),Z3786⟩,⟨Z947,(R u70 Z1944 70),(R Z2802 u114 114),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4076 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1235 57),Z2253,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z516,(R u32 Z1537 32),Z2396,Z3566⟩,⟨(R u71 Z726 71),(R u100 Z1832 100),Z2691,Z3835⟩,⟨Z1032,(R u7 Z1977 7),Z2833,Z3968⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4122,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1365,(R Z2302 u61 61),(R (R Z3313 u96 96) u112 112)⟩,⟨Z580,(R Z1584 u96 96),(R u48 Z2437 48),Z3665⟩,⟨(R u1 Z806 1),Z1852,Z2732,Z3880⟩,⟨(R u6 Z1076 6),(R Z2034 u36 36),Z2853,Z3988⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4157,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1459,Z2335,Z3337⟩,⟨(R Z627 u69 69),(R u65 Z1676 65),(R u121 Z2528 121),Z3733⟩,⟨(R (R Z895 u90 90) u114 114),(R Z1900 u69 69),(R u50 Z2764 50),Z3911⟩,⟨(R u7 Z1122 7),Z2126,Z2906,(R (R Z4015 u12 12) u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4023 u12 12),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1130 7),(R (R Z2143 u44 44) u58 58),Z2911⟩,⟨⟨(R u1 Z385 1),(R Z4162 u60 60),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1468,(R u48 Z2343 48),Z3375⟩,⟨(R u6 Z638 6),Z1693,(R u50 Z2547 50),Z3758⟩,⟨(R (R Z919 u20 20) u27 27),(R u6 Z1912 6),(R u50 Z2770 50),Z3922⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4046 u20 20),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1196,(R (R Z2194 u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z468 u90 90),(R u32 Z1497 32),(R u48 Z2383 48),Z3446⟩,⟨(R u7 Z688 7),(R u100 Z1777 100),(R Z2642 u123 123),Z3805⟩,⟨(R Z1001 u92 92),(R u70 Z1951 70),Z2810,(R Z3946 u20 20)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4086,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1261 121),(R u100 Z2264 100),Z3246⟩,⟨Z525,Z1550,Z2420,Z3596⟩,⟨Z735,(R u100 Z1837 100),Z2703,Z3854⟩,⟨Z1041,(R u71 Z1994 71),Z2838,(R Z3974 u60 60)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4129 u60 60),(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1374 u123 123),(R (R Z2323 u105 105) u125 125),Z3318⟩,⟨Z599,(R (R u32 Z1611 32) u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3696⟩,⟨(R u65 Z828 65),Z1869,(R Z2748 u125 125),Z3885⟩,⟨(R u70 Z1093 70),(R u57 Z2067 57),Z2858,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4029 u12 12) u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1148 71),Z2161,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z402 65),(R Z4166 u60 60),(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1478 u125 125),Z2361,Z3382⟩,⟨Z656,(R u100 Z1721 100),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3763⟩,⟨Z931,(R u6 Z1923 6),Z2783,Z3932⟩⟩,⟨⟨⟨Z88,(R Z4067 u27 27),Z88,Z88⟩,(R Z1214 u96 96),(R (R Z2217 u105 105) u123 123),Z3200⟩,⟨(R (R Z495 u12 12) u27 27),Z1517,(R u48 Z2387 48),Z3505⟩,⟨(R u7 Z701 7),Z1786,Z2678,Z3823⟩,⟨Z1008,(R u7 Z1965 7),Z2817,Z3957⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4113,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u26 Z1274 26),Z2281,(R (R Z3259 u123 123) u125 125)⟩,⟨Z568,Z1575,Z2425,Z3632⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1843 100),(R Z2721 u61 61),Z3873⟩,⟨(R Z1051 u69 69),(R u71 Z2002 71),Z2843,Z3978⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4137 u60 60),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1451 u61 61),(R (R Z2328 u105 105) u125 125),Z3323⟩,⟨Z607,(R u1 Z1650 1),(R u57 (R u50 Z2496 50) 57),Z3712⟩,⟨(R u65 Z835 65),Z1881,Z2753,Z3901⟩,⟨(R u70 Z1102 70),(R u57 Z2076 57),(R (R Z2884 u52 52) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4034 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1155 71),(R (R Z2167 u105 105) u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨(R Z417 u105 105),(R u32 (R u26 Z1482 26) 32),Z2372,Z3390⟩,⟨(R u70 Z668 70),Z1746,Z2594,Z3780⟩,⟨Z939,(R u70 Z1938 70),Z2794,Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4073 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 (R u26 Z1225 26) 57),(R (R Z2222 u105 105) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨Z507,(R (R Z1533 u90 90) u96 96),(R u48 Z2392 48),Z3524⟩,⟨(R u71 Z720 71),(R u100 Z1828 100),Z2682,Z3829⟩,⟨Z1022,(R u7 Z1973 7),Z2821,Z3961⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4119,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R u26 Z1294 26) u58 58),(R Z2297 u61 61),Z3292⟩,⟨(R Z577 u92 92),(R Z1581 u96 96),(R Z2431 u112 112),Z3651⟩,⟨(R u1 Z795 1),(R u100 Z1849 100),(R Z2725 u61 61),Z3877⟩,⟨(R u6 Z1060 6),Z2011,Z2847,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4154,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1455,(R u48 Z2332 48),Z3331⟩,⟨Z619,(R u1 Z1659 1),(R u57 Z2503 57),Z3719⟩,⟨(R u50 (R u26 Z854 26) 50),Z1889,(R u50 Z2758 50),(R Z3905 u20 20)⟩,⟨(R u7 Z1113 7),(R u57 Z2083 57),Z2893,Z4012⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4042 u20 20),Z35,Z35⟩,(R u32 Z1172 32),Z2181,(R (R Z3103 u92 92) u123 123)⟩,⟨(R Z443 u12 12),Z1490,(R Z2378 u112 112),Z3427⟩,⟨(R u70 Z677 70),(R Z1769 u36 36),Z2624,Z3787⟩,⟨Z950,(R u70 Z1946 70),(R Z2805 u114 114),Z3942⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4079,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u121 Z1255 121),(R u100 Z2257 100),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z519,(R u32 Z1538 32),Z2398,Z3589⟩,⟨(R u71 Z727 71),(R u100 Z1833 100),(R u100 Z2692 100),Z3837⟩,⟨Z1034,(R u7 Z1978 7),Z2834,Z3970⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4123,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1370 u92 92) u123 123),Z2304,(R (R Z3314 u96 96) u112 112)⟩,⟨Z583,(R Z1585 u96 96),(R u48 Z2444 48),Z3666⟩,⟨(R u1 Z809 1),Z1857,Z2738,Z3881⟩,⟨(R u6 Z1077 6),(R u100 Z2038 100),Z2854,Z3993⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4158,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1460,Z2336,Z3339⟩,⟨(R Z628 u69 69),(R u65 Z1679 65),(R u121 Z2529 121),Z3735⟩,⟨(R (R Z896 u90 90) u114 114),(R Z1901 u69 69),(R u50 Z2765 50),Z3912⟩,⟨(R u7 Z1124 7),(R (R Z2138 u44 44) u58 58),Z2907,(R (R Z4017 u12 12) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4026 u12 12),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1139 71),Z2154,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z386 1),Z4163,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1471,(R u48 Z2345 48),Z3376⟩,⟨(R u6 Z642 6),(R u50 Z1701 50),(R u50 Z2548 50),Z3759⟩,⟨Z926,(R u6 Z1915 6),(R u50 Z2771 50),Z3927⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4047 u20 20),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1202,Z2201,(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z472 u90 90),(R u26 Z1499 26),(R u48 Z2384 48),Z3454⟩,⟨(R u7 Z691 7),(R u100 Z1778 100),(R Z2644 u123 123),Z3806⟩,⟨(R Z1002 u92 92),Z1952,Z2811,(R Z3950 u27 27)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4087 u60 60),(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1263 u90 90),Z2265,Z3247⟩,⟨Z526,Z1571,Z2421,Z3613⟩,⟨Z739,(R u100 Z1839 100),Z2704,Z3861⟩,⟨Z1043,(R u71 Z1997 71),Z2839,Z3975⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4130,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1428,(R (R Z2325 u105 105) u125 125),Z3319⟩,⟨(R Z601 u5 5),Z1640,Z2488,Z3707⟩,⟨(R u65 Z830 65),(R Z1874 u5 5),(R Z2750 u125 125),Z3886⟩,⟨(R u70 Z1095 70),(R u57 Z2070 57),Z2859,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1150 71),(R (R Z2164 u105 105) u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z405 65),Z4167,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1479 u125 125),Z2362,Z3384⟩,⟨(R u70 Z661 70),Z1724,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3775⟩,⟨Z933,(R u6 Z1924 6),Z2787,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4068 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1215 u96 96),(R (R Z2219 u105 105) u123 123),(R (R Z3205 u122 122) u125 125)⟩,⟨Z503,(R (R Z1528 u90 90) u96 96),(R u48 Z2388 48),Z3517⟩,⟨(R u7 Z706 7),Z1789,(R u100 Z2679 100),Z3826⟩,⟨Z1013,(R u7 Z1967 7),Z2818,Z3958⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4114,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u26 Z1275 26),Z2283,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z574 u92 92),Z1576,Z2427,Z3633⟩,⟨(R (R Z790 u96 96) u112 112),(R u100 Z1846 100),(R Z2722 u61 61),Z3874⟩,⟨(R Z1053 u69 69),(R u71 Z2003 71),Z2844,(R Z3979 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4138,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1452 u61 61),Z2329,Z3325⟩,⟨Z610,(R u1 Z1653 1),(R u57 (R u50 Z2497 50) 57),Z3713⟩,⟨(R u65 Z837 65),Z1883,(R u50 Z2754 50),Z3902⟩,⟨(R u70 Z1103 70),(R u57 Z2078 57),(R (R Z2885 u52 52) u64 64),(R Z4009 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4037 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1156 71),(R (R Z2168 u105 105) u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨Z421,(R u32 Z1485 32),Z2374,Z3417⟩,⟨(R u70 Z670 70),Z1760,(R (R Z2615 u52 52) u59 59),Z3782⟩,⟨Z942,(R u70 Z1940 70),(R Z2800 u114 114),Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4074 u27 27) u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 (R u26 Z1226 26) 57),(R u100 Z2251 100),Z3211⟩,⟨Z510,Z1534,Z2393,Z3550⟩,⟨(R u71 Z721 71),(R u100 Z1829 100),(R u100 Z2683 100),Z3830⟩,⟨(R Z1025 u5 5),(R u7 Z1974 7),Z2823,Z3962⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4120 u60 60),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1360,(R Z2299 u61 61),Z3295⟩,⟨(R Z578 u92 92),(R Z1582 u96 96),(R Z2432 u112 112),Z3661⟩,⟨(R u1 Z798 1),(R u100 Z1850 100),(R Z2726 u61 61),Z3878⟩,⟨(R u6 Z1063 6),(R u48 Z2019 48),Z2849,(R Z3986 u27 27)⟩⟩,⟨⟨⟨Z368,(R Z4155 u60 60),Z368,Z368⟩,Z1456,(R u48 Z2333 48),Z3333⟩,⟨Z622,(R u65 Z1670 65),(R u57 Z2505 57),Z3721⟩,⟨(R u50 (R u26 Z863 26) 50),Z1892,(R u50 Z2759 50),(R Z3906 u20 20)⟩,⟨(R u7 Z1116 7),Z2117,Z2896,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4043 u20 20),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u32 Z1178 32),(R (R Z2191 u44 44) u59 59),Z3158⟩,⟨Z451,(R u32 (R u26 Z1493 26) 32),(R Z2379 u112 112),Z3441⟩,⟨(R u70 Z679 70),(R u100 Z1773 100),Z2626,Z3789⟩,⟨Z981,(R u70 Z1947 70),Z2806,(R Z3943 u12 12)⟩⟩,⟨⟨⟨Z188,Z4080,Z188,Z188⟩,(R u121 Z1257 121),(R u100 Z2258 100),(R (R Z3236 u59 59) u64 64)⟩,⟨Z521,(R u32 Z1543 32),Z2399,Z3591⟩,⟨(R u71 Z729 71),(R u100 Z1834 100),(R u100 Z2693 100),Z3839⟩,⟨Z1035,(R u71 Z1988 71),Z2835,Z3971⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4126,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1371 u92 92) u123 123),Z2306,(R (R Z3315 u96 96) u112 112)⟩,⟨Z586,(R u32 Z1589 32),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3670⟩,⟨(R u1 Z811 1),Z1860,Z2742,Z3882⟩,⟨(R u70 Z1086 70),(R u100 Z2043 100),Z2855,Z3994⟩⟩,⟨⟨⟨(R u1 Z377 1),(R Z4159 u60 60),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1462,(R u48 Z2340 48),Z3341⟩,⟨(R Z631 u69 69),(R u65 Z1682 65),(R u121 Z2531 121),Z3737⟩,⟨(R (R Z897 u90 90) u114 114),(R Z1902 u69 69),(R u50 Z2766 50),Z3917⟩,⟨(R u7 Z1126 7),(R (R Z2140 u44 44) u58 58),Z2908,(R Z4018 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4027 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1142 71),Z2156,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z396 65),Z4164,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1476 u125 125),Z2348,Z3378⟩,⟨(R u6 Z650 6),(R u50 Z1710 50),(R u50 Z2560 50),Z3760⟩,⟨Z928,(R u6 Z1918 6),Z2781,Z3928⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4063 u27 27),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1210 u96 96),Z2203,(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z473 u90 90),(R u26 Z1500 26),(R u48 Z2385 48),Z3500⟩,⟨(R u7 Z697 7),(R u100 Z1780 100),(R Z2645 u123 123),Z3808⟩,⟨(R Z1003 u92 92),Z1958,Z2812,Z3951⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4088,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u28 (R u26 Z1271 26) 28),(R u100 Z2269 100),Z3257⟩,⟨Z555,Z1572,Z2422,Z3619⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1840 100),Z2707,Z3866⟩,⟨Z1045,(R u71 Z1999 71),Z2840,Z3976⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4131,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1436,(R Z2326 u125 125),Z3320⟩,⟨(R Z602 u5 5),(R u1 Z1644 1),(R u57 (R u50 Z2490 50) 57),Z3708⟩,⟨(R u65 Z832 65),(R Z1875 u5 5),(R Z2751 u125 125),Z3896⟩,⟨(R u70 Z1097 70),(R u57 Z2072 57),(R (R Z2880 u52 52) u64 64),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4031 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1152 71),(R Z2165 u105 105),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u65 Z408 65),(R Z1480 u125 125),Z2363,Z3385⟩,⟨(R u70 Z664 70),(R u100 Z1730 100),(R (R u50 Z2566 50) u58 58),Z3776⟩,⟨Z935,(R u6 Z1925 6),Z2788,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4071 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1216,(R (R Z2220 u105 105) u123 123),(R (R Z3206 u122 122) u125 125)⟩,⟨Z504,(R (R Z1529 u90 90) u96 96),(R u48 Z2389 48),Z3519⟩,⟨(R u71 Z714 71),Z1798,Z2680,Z3827⟩,⟨Z1017,(R u7 Z1968 7),Z2819,Z3959⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4117,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u26 Z1277 26),Z2285,(R (R Z3263 u123 123) u125 125)⟩,⟨Z575,Z1578,(R Z2429 u112 112),Z3641⟩,⟨(R (R Z791 u96 96) u112 112),(R u100 Z1847 100),Z2723,Z3875⟩,⟨(R Z1055 u69 69),(R u71 Z2004 71),Z2845,(R Z3980 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4139,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1453 u61 61),(R u48 Z2330 48),Z3327⟩,⟨Z616,(R u1 Z1655 1),(R u57 Z2499 57),Z3716⟩,⟨Z840,Z1884,Z2755,(R Z3903 u12 12)⟩,⟨Z1105,(R u57 Z2080 57),Z2890,(R Z4010 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4038 u20 20),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1158,(R Z2169 u122 122),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨(R u26 Z431 26),(R u26 Z1487 26),(R Z2376 u112 112),Z3424⟩,⟨(R u70 Z674 70),Z1763,(R (R Z2616 u52 52) u59 59),Z3784⟩,⟨Z945,(R u70 Z1941 70),(R Z2801 u114 114),Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4075 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1234 57),Z2252,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z512,(R u32 Z1536 32),Z2394,Z3564⟩,⟨(R u71 Z723 71),(R u100 Z1830 100),(R u100 Z2690 100),Z3833⟩,⟨(R Z1027 u5 5),(R u7 Z1976 7),Z2824,Z3967⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4121,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1362,(R Z2300 u61 61),Z3301⟩,⟨(R Z579 u92 92),(R Z1583 u96 96),(R Z2433 u112 112),Z3663⟩,⟨(R u1 Z804 1),(R u100 Z1851 100),Z2729,Z3879⟩,⟨(R u6 Z1067 6),(R u48 Z2025 48),Z2850,Z3987⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4156,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1457,Z2334,Z3335⟩,⟨Z625,(R u65 Z1673 65),(R u121 Z2525 121),Z3722⟩,⟨Z872,Z1895,(R u50 Z2760 50),(R Z3910 u27 27)⟩,⟨(R u7 Z1118 7),Z2124,Z2903,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4044 u20 20),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1186 u20 20),(R Z2192 u44 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z454,(R u32 (R u26 Z1494 26) 32),(R Z2381 u112 112),Z3443⟩,⟨Z682,(R u100 Z1774 100),Z2639,Z3801⟩,⟨(R Z998 u92 92),(R u70 Z1949 70),Z2807,(R Z3944 u12 12)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4084,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1258 121),Z2259,(R (R Z3237 u59 59) u61 61)⟩,⟨Z522,(R u32 Z1544 32),Z2401,Z3593⟩,⟨(R u71 Z730 71),(R u100 Z1835 100),(R Z2695 u114 114),Z3840⟩,⟨Z1037,(R u71 Z1991 71),Z2836,Z3972⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4127,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1372 u92 92) u123 123),Z2311,(R (R Z3316 u96 96) u112 112)⟩,⟨Z590,(R u32 (R u28 Z1592 28) 32),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3689⟩,⟨(R u65 Z821 65),Z1864,Z2745,Z3883⟩,⟨(R u70 Z1089 70),(R u100 Z2049 100),Z2856,Z3995⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4160,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1465,(R u48 Z2341 48),Z3372⟩,⟨Z633,(R u65 Z1685 65),(R u121 Z2532 121),Z3739⟩,⟨Z898,Z1905,Z2767,Z3918⟩,⟨(R u7 Z1127 7),(R (R Z2141 u44 44) u58 58),Z2909,(R Z4021 u12 12)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
