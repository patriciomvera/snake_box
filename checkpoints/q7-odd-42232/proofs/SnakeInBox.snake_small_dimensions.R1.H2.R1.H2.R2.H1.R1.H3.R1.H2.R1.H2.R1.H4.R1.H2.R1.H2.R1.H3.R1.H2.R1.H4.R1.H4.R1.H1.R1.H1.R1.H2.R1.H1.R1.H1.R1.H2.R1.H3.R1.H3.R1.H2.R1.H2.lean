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
private def s2451806 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 1744981) (lf 3195205) (lf 17314365458)) (node (lf 8191210140627843104918) (lf 140202699579551) (lf 3375485) (lf 8191210140627843104918)) (node (lf 16040452267) (lf 139104396091597) (lf 139654083887216) (lf 16040452267)) (node (lf 56630687948871) (lf 2089087) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 5570224147) (lf 122060287959190) (lf 3359067) (lf 5570224147)) (node (lf 56627600613411) (lf 195719646969892) (lf 119856968712216) (lf 56627600613411)) (node (lf 1515669) (lf 140203907735787) (lf 1515669) (lf 1515669)) (node (lf 1044953874766020744) (lf 141304359002353) (lf 1044953874766020744) (lf 1044953874766020744))) (node (node (lf 10330428900450345582600) (lf 1558295504352788506) (lf 3359079) (lf 10330428900450345582600)) (node (lf 58826892337187) (lf 16712081641) (lf 1966192) (lf 58826892337187)) (node (lf 1024061) (lf 1657386792662171728) (lf 1024061) (lf 1024061)) (node (lf 15906480331) (lf 3514795) (lf 15906480331) (lf 15906480331))) (node (node (lf 14832378013) (lf 6376087639) (lf 3539313) (lf 14832378013)) (node (lf 15906250925) (lf 7584194667) (lf 136353804124246) (lf 15906250925)) (node (lf 4228358193) (lf 25233924152) (lf 4228358193) (lf 4228358193)) (node (lf 16040714443) (lf 3178773) (lf 16040714443) (lf 16040714443)))) (node (node (node (lf 11275534473) (lf 121510330671253) (lf 3342667) (lf 11275534473)) (node (lf 270365) (lf 1144036915261587614) (lf 3473789) (lf 270365)) (node (lf 8781505959783715651750) (lf 1135039063399170220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1892551) (lf 210015244501054) (lf 1892551) (lf 1892551))) (node (node (lf 1243008891927830546) (lf 14564384981) (lf 3375457) (lf 1243008891927830546)) (node (lf 11678318759) (lf 1612345298024710182) (lf 139648178307096) (lf 11678318759)) (node (lf 1515577) (lf 132507192058063) (lf 1515577) (lf 1515577)) (node (lf 1486246156383649867) (lf 141304291885296) (lf 1486246156383649867) (lf 1486246156383649867))) (node (node (lf 7969822190145161576584) (lf 999920078253801626) (lf 3359083) (lf 7969822190145161576584)) (node (lf 11678351531) (lf 1117024664621465768) (lf 117661971955796) (lf 11678351531)) (node (lf 16980091037) (lf 141303419347177) (lf 16980091037) (lf 16980091037)) (node (lf 15906480325) (lf 3211529) (lf 15906480325) (lf 15906480325))) (node (node (lf 4228128799) (lf 8523604055) (lf 3473779) (lf 4228128799)) (node (lf 1433647) (lf 7315742765) (lf 139652607492186) (lf 1433647)) (node (lf 1441184869865881632) (lf 140754200363192) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1712209) (lf 3178789) (lf 1712209) (lf 1712209)))) (node (node (node (lf 13691617436) (lf 120960574849172) (lf 3391829) (lf 13691617436)) (node (lf 2617548835) (lf 23622975520) (lf 3383707) (lf 2617548835)) (node (lf 7583703085) (lf 69826572574823) (lf 7583703085) (lf 7583703085)) (node (lf 15638143175) (lf 141304358887615) (lf 15638143175) (lf 15638143175))) (node (node (lf 1237015) (lf 136903762043033) (lf 3514795) (lf 1237015)) (node (lf 31338833174565) (lf 1071984270166769830) (lf 128654135607336) (lf 31338833174565)) (node (lf 12416524441) (lf 131407411994799) (lf 12416524441) (lf 12416524441)) (node (lf 15772278987) (lf 3187075) (lf 15772278987) (lf 15772278987))) (node (node (lf 6107127827) (lf 139103053766869) (lf 3285391) (lf 6107127827)) (node (lf 4094042157) (lf 13355929156955920744490) (lf 131955623329876) (lf 4094042157)) (node (lf 1040447) (lf 9445818464107209818288) (lf 1040447) (lf 1040447)) (node (lf 7449747535) (lf 3260685) (lf 7449747535) (lf 7449747535))) (node (node (lf 10805829783) (lf 69825364451359) (lf 3408249) (lf 10805829783)) (node (lf 7449468967) (lf 8389501005) (lf 138553901154406) (lf 7449468967)) (node (lf 13557612740) (lf 25502392428) (lf 13557612740) (lf 13557612740)) (node (lf 16174948557) (lf 3178801) (lf 16174948557) (lf 16174948557)))) (node (node (node (lf 1695919) (lf 1540282755446358086) (lf 3359063) (lf 1695919)) (node (lf 1315075283132653602) (lf 7181492323) (lf 3539327) (lf 1315075283132653602)) (node (lf 97318457409704) (lf 69826438291535) (lf 97318457409704) (lf 97318457409704)) (node (lf 1044953874766020804) (lf 140754603065534) (lf 1044953874766020804) (lf 1044953874766020804))) (node (node (lf 14362591383) (lf 16711884953) (lf 3424613) (lf 14362591383)) (node (lf 10920724719606218129416) (lf 132506789404841) (lf 1753174) (lf 10920724719606218129416)) (node (lf 4228358171) (lf 140203773452463) (lf 4228358171) (lf 4228358171)) (node (lf 5436448837) (lf 3350935) (lf 5436448837) (lf 5436448837))) (node (node (lf 4093878293) (lf 139103053717709) (lf 3441009) (lf 4093878293)) (node (lf 11879686315) (lf 1071986469458493610) (lf 119861129461846) (lf 11879686315)) (node (lf 12819218590) (lf 24831082578) (lf 12819218590) (lf 12819218590)) (node (lf 14027448523) (lf 3211535) (lf 14027448523) (lf 14027448523))) (node (node (lf 14966579355) (lf 122610245099679) (lf 3506553) (lf 14966579355)) (node (lf 12819243183) (lf 132507057873101) (lf 138554169589866) (lf 12819243183)) (node (lf 1745093) (lf 140754468831452) (lf 1745093) (lf 1745093)) (node (lf 5704933395) (lf 3440961) (lf 5704933395) (lf 5704933395))))) (node (node (node (node (lf 1122313) (lf 186922681647172) (lf 3227975) (lf 1122313)) (node (lf 1318945) (lf 1144036915530088654) (lf 3391869) (lf 1318945)) (node (lf 12819226791) (lf 139104396091565) (lf 138555109113976) (lf 12819226791)) (node (lf 179226167328839) (lf 69826438225983) (lf 179226167328839) (lf 179226167328839))) (node (node (lf 1220629) (lf 118761685827734) (lf 3391835) (lf 1220629)) (node (lf 56628003282983) (lf 1612349146651181126) (lf 126454038577176) (lf 56628003282983)) (node (lf 1548437) (lf 132507192090831) (lf 1548437) (lf 1548437)) (node (lf 1044953874766004360) (lf 141304358969585) (lf 1044953874766004360) (lf 1044953874766004360))) (node (node (lf 7969714099905612644488) (lf 122610379350219) (lf 3408231) (lf 7969714099905612644488)) (node (lf 7181017131) (lf 136905372803241) (lf 2031736) (lf 7181017131)) (node (lf 8389107757) (lf 1657386792662171696) (lf 8389107757) (lf 8389107757)) (node (lf 14027432133) (lf 3547567) (lf 14027432133) (lf 14027432133))) (node (node (lf 12684861589) (lf 6376087631) (lf 3359091) (lf 12684861589)) (node (lf 15906218149) (lf 68727060930667) (lf 138552827412566) (lf 15906218149)) (node (lf 1441185969646010416) (lf 25233924152) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 14966972615) (lf 3277077) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 147339658756124) (lf 120960776315076) (lf 3178833) (lf 147339658756124)) (node (lf 270361) (lf 23623090256) (lf 3506557) (lf 270361)) (node (lf 3288719401) (lf 1957999) (lf 3288719401) (lf 3288719401)) (node (lf 15503909063) (lf 1720444884026638398) (lf 15503909063) (lf 15503909063))) (node (node (lf 10537345173) (lf 136903762043093) (lf 3408225) (lf 10537345173)) (node (lf 15436415143) (lf 130857454854342) (lf 1376296) (lf 15436415143)) (node (lf 3825541145) (lf 132507192058031) (lf 3825541145) (lf 3825541145)) (node (lf 14698520779) (lf 141304291852528) (lf 14698520779) (lf 14698520779))) (node (node (lf 7969822190145161560200) (lf 120960977551514) (lf 3391851) (lf 7969822190145161560200)) (node (lf 15704883371) (lf 1925227) (lf 119860995244116) (lf 15704883371)) (node (lf 1564735) (lf 141303419314385) (lf 1564735) (lf 1564735)) (node (lf 15906611405) (lf 3227913) (lf 15906611405) (lf 15906611405))) (node (node (lf 6375612447) (lf 8523604047) (lf 3506547) (lf 6375612447)) (node (lf 4228259887) (lf 8389533805) (lf 128658296356966) (lf 4228259887)) (node (lf 1630405) (lf 140754200232120) (lf 1630405) (lf 1630405)) (node (lf 7583965263) (lf 3309861) (lf 7583965263) (lf 7583965263)))) (node (node (node (lf 148439304618014) (lf 990910679573102740) (lf 3424597) (lf 148439304618014)) (node (lf 1351717) (lf 843875) (lf 3408255) (lf 1351717)) (node (lf 7583703081) (lf 69826438324327) (lf 7583703081) (lf 7583703081)) (node (lf 15638077637) (lf 141304358756543) (lf 15638077637) (lf 15638077637))) (node (node (lf 118208171548823) (lf 16711885013) (lf 3539297) (lf 118208171548823)) (node (lf 26940786647049) (lf 130857387475110) (lf 138549740404776) (lf 26940786647049)) (node (lf 16711622825) (lf 140203773485263) (lf 16711622825) (lf 16711622825)) (node (lf 129207314800843) (lf 3195139) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 10604478619) (lf 121510733455517) (lf 3309935) (lf 10604478619)) (node (lf 7315267629) (lf 131407546245323) (lf 136353669906516) (lf 7315267629)) (node (lf 8523341871) (lf 9445818464106941382832) (lf 8523341871) (lf 8523341871)) (node (lf 6375989319) (lf 3293453) (lf 6375989319) (lf 6375989319))) (node (node (lf 14966595743) (lf 69825364418639) (lf 3424633) (lf 14966595743)) (node (lf 7449600047) (lf 8389500973) (lf 139653412798566) (lf 7449600047)) (node (lf 1613893) (lf 208915598770236) (lf 1613893) (lf 1613893)) (node (lf 131955422773452) (lf 3391803) (lf 131955422773452) (lf 131955422773452)))) (node (node (node (lf 13825851550) (lf 1540282755446358038) (lf 3408215) (lf 13825851550)) (node (lf 11611218085) (lf 6913024035) (lf 92369177608216) (lf 11611218085)) (node (lf 131953275027628) (lf 69826438291503) (lf 131953275027628) (lf 131953275027628)) (node (lf 972891882010476680) (lf 140754602934462) (lf 972891882010476680) (lf 972891882010476680))) (node (node (lf 18143619768341) (lf 1794139) (lf 3457381) (lf 18143619768341)) (node (lf 101716168335497) (lf 16712016103) (lf 1785946) (lf 101716168335497)) (node (lf 172627352436762) (lf 8855513644349823500462) (lf 172627352436762) (lf 172627352436762)) (node (lf 7315529805) (lf 3416479) (lf 7315529805) (lf 7315529805))) (node (node (lf 10537361557) (lf 139103053717661) (lf 3457393) (lf 10537361557)) (node (lf 11611234469) (lf 129758144315562) (lf 126458199326806) (lf 11611234469)) (node (lf 17047216302) (lf 3080313) (lf 17047216302) (lf 17047216302)) (node (lf 14966989007) (lf 3244303) (lf 14966989007) (lf 14966989007))) (node (node (lf 12819095703) (lf 140202699612367) (lf 3539321) (lf 12819095703)) (node (lf 16040468655) (lf 132507057873069) (lf 139653681234026) (lf 16040468655)) (node (lf 14295867589) (lf 140754468831420) (lf 14295867589) (lf 14295867589)) (node (lf 6107619411) (lf 3473729) (lf 6107619411) (lf 6107619411))))) (node (node (node (node (lf 17716936713) (lf 186922681647124) (lf 3342663) (lf 17716936713)) (node (lf 2214846489) (lf 1004422578034032798) (lf 3416479) (lf 2214846489)) (node (lf 16040452263) (lf 1135039063399416012) (lf 139654620758136) (lf 16040452263)) (node (lf 1695943) (lf 210015244632158) (lf 1695943) (lf 1695943))) (node (node (lf 46730922074131) (lf 999917878962077846) (lf 3490139) (lf 46730922074131)) (node (lf 1324083581899038754) (lf 1612349146651181094) (lf 131951596797976) (lf 1324083581899038754)) (node (lf 1351829) (lf 132507192090799) (lf 1351829) (lf 1351829)) (node (lf 1663051) (lf 141304224751857) (lf 1663051) (lf 1663051))) (node (node (lf 7969822190145161576596) (lf 122060556427466) (lf 3424615) (lf 7969822190145161576596)) (node (lf 7181000739) (lf 16175145129) (lf 2064508) (lf 7181000739)) (node (lf 8389107741) (lf 141303419363561) (lf 8389107741) (lf 8389107741)) (node (lf 14832771277) (lf 3383707) (lf 14832771277) (lf 14832771277))) (node (node (lf 14832345237) (lf 8523604059) (lf 3391859) (lf 14832345237)) (node (lf 15906349229) (lf 8389501035) (lf 139652339056726) (lf 15906349229)) (node (lf 1441185969646010400) (lf 141303956185305) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 16040714439) (lf 3326229) (lf 16040714439) (lf 16040714439)))) (node (node (node (lf 1417373) (lf 120960776315028) (lf 3342673) (lf 1417373)) (node (lf 10805821596) (lf 23623090208) (lf 3539325) (lf 10805821596)) (node (lf 7583703087) (lf 62129856929895) (lf 7583703087) (lf 7583703087)) (node (lf 15503909063) (lf 1720444884026638398) (lf 15503909063) (lf 15503909063))) (node (node (lf 14295441557) (lf 16711885015) (lf 3440993) (lf 14295441557)) (node (lf 15436464295) (lf 130857454854310) (lf 116559507521576) (lf 15436464295)) (node (lf 8120639529) (lf 140203907735727) (lf 8120639529) (lf 8120639529)) (node (lf 129207314784459) (lf 141304157634800) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 1269787) (lf 122060489179290) (lf 3457387) (lf 1269787)) (node (lf 15704899755) (lf 13355938164705535475786) (lf 126458065109076) (lf 15704899755)) (node (lf 516143) (lf 141303419314353) (lf 516143) (lf 516143)) (node (lf 8707854109071898132676) (lf 3178765) (lf 8707854109071898132676) (lf 8707854109071898132676))) (node (node (lf 4228112411) (lf 8523603999) (lf 3252619) (lf 4228112411)) (node (lf 7449485359) (lf 7584194637) (lf 131956831289446) (lf 7449485359)) (node (lf 1663173) (lf 136904768684216) (lf 1663173) (lf 1663173)) (node (lf 7583965261) (lf 3162407) (lf 7583965261) (lf 7583965261)))) (node (node (node (lf 1433759) (lf 1761367) (lf 3473749) (lf 1433759)) (node (lf 2751766563) (lf 876643) (lf 3441023) (lf 2751766563)) (node (lf 11216124826914795126824) (lf 69826438324303) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15638143173) (lf 140203773386943) (lf 15638143173) (lf 15638143173))) (node (node (lf 10604445847) (lf 14564368537) (lf 3375461) (lf 10604445847)) (node (lf 10920724719606218145828) (lf 136905372803303) (lf 139649252048936) (lf 10920724719606218145828)) (node (lf 16711622809) (lf 140203773485231) (lf 16711622809) (lf 16711622809)) (node (lf 15772377291) (lf 3219847) (lf 15772377291) (lf 15772377291))) (node (node (lf 14631010459) (lf 139103053766861) (lf 3375473) (lf 14631010459)) (node (lf 4094009381) (lf 130857723322570) (lf 138552693194836) (lf 4094009381)) (node (lf 8523341855) (lf 9445818463007429755056) (lf 8523341855) (lf 8523341855)) (node (lf 7449731143) (lf 3326221) (lf 7449731143) (lf 7449731143))) (node (node (lf 10671579287) (lf 122610245099727) (lf 3449251) (lf 10671579287)) (node (lf 11879702699) (lf 110016824881924623630434348) (lf 131957099724906) (lf 11879702699)) (node (lf 5704884293) (lf 25502392380) (lf 5704884293) (lf 5704884293)) (node (lf 5839167571) (lf 3350935) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 1543675923) (lf 122609976533143) (lf 3424599) (lf 1543675923)) (node (lf 11544101029) (lf 195720318304324) (lf 1245208) (lf 11544101029)) (node (lf 131953275027624) (lf 110620845065368920025317422) (lf 131953275027624) (lf 131953275027624)) (node (lf 1044949476048404616) (lf 140203706269886) (lf 1044949476048404616) (lf 1044949476048404616))) (node (node (lf 10330428900450345598996) (lf 1558297154224275530) (lf 3506533) (lf 10330428900450345598996)) (node (lf 6789194545579406164104) (lf 136904835915945) (lf 1884262) (lf 6789194545579406164104)) (node (lf 499757) (lf 9372026984762097385646) (lf 499757) (lf 499757)) (node (lf 14027432139) (lf 3449251) (lf 14027432139) (lf 14027432139))) (node (node (lf 12684861595) (lf 1135028616360984732) (lf 3482023) (lf 12684861595)) (node (lf 12684992683) (lf 130857655943338) (lf 128657222615126) (lf 12684992683)) (node (lf 17047216286) (lf 25233924152) (lf 17047216286) (lf 17047216286)) (node (lf 16040730831) (lf 3293455) (lf 16040730831) (lf 16040730831))) (node (node (lf 14966579351) (lf 140202699612319) (lf 3187075) (lf 14966579351)) (node (lf 11745452199) (lf 139104127639757) (lf 136355548954736) (lf 11745452199)) (node (lf 14295867589) (lf 140754468700348) (lf 14295867589) (lf 14295867589)) (node (lf 5839151123) (lf 3522881) (lf 5839151123) (lf 5839151123))))) (node (node (node (node (lf 11342651529) (lf 121510599237781) (lf 3162443) (lf 11342651529)) (node (lf 270367) (lf 1144036915530088606) (lf 3441021) (lf 270367)) (node (lf 16040583343) (lf 1135039063399415980) (lf 139654889193596) (lf 16040583343)) (node (lf 1761479) (lf 210015244632126) (lf 1761479) (lf 1761479))) (node (node (lf 46731190509587) (lf 122060220711062) (lf 3318163) (lf 46731190509587)) (node (lf 127005338443943) (lf 13208364209366475784230) (lf 138548666662936) (lf 127005338443943)) (node (lf 103366442385556) (lf 140203907735783) (lf 103366442385556) (lf 103366442385556)) (node (lf 58829979623499) (lf 141304291885304) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 7969822186296669536392) (lf 122060556427418) (lf 3457383) (lf 7969822186296669536392)) (node (lf 129204361732267) (lf 16712016041) (lf 2080894) (lf 129204361732267)) (node (lf 16980091053) (lf 141303419363537) (lf 16980091053) (lf 16980091053)) (node (lf 14832738501) (lf 3178761) (lf 14832738501) (lf 14832738501))) (node (node (lf 14832607389) (lf 6376087583) (lf 3424627) (lf 14832607389)) (node (lf 8707709976289488486564) (lf 7315742797) (lf 131956025983066) (lf 8707709976289488486564)) (node (lf 1441185969377509408) (lf 140754200363224) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 16040845519) (lf 3490073) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 1679533) (lf 118761551593620) (lf 3162451) (lf 1679533)) (node (lf 10805805208) (lf 193520355377184) (lf 3359103) (lf 10805805208)) (node (lf 3288703017) (lf 69826572574827) (lf 3288703017) (lf 3288703017)) (node (lf 15637995717) (lf 141304358887647) (lf 15637995717) (lf 15637995717))) (node (node (lf 14295474325) (lf 14564384921) (lf 3490145) (lf 14295474325)) (node (lf 1384489) (lf 127558852591782) (lf 126455112319016) (lf 1384489)) (node (lf 8120639513) (lf 140203773485287) (lf 8120639513) (lf 8120639513)) (node (lf 14698537163) (lf 3162371) (lf 14698537163) (lf 14698537163))) (node (node (lf 6107144219) (lf 121510733455565) (lf 3195245) (lf 6107144219)) (node (lf 3288703013) (lf 13355938164705535475754) (lf 128657088397396) (lf 3288703013)) (node (lf 516127) (lf 9445818464107210014928) (lf 516127) (lf 516127)) (node (lf 6376005711) (lf 3195149) (lf 6376005711) (lf 6376005711))) (node (node (lf 6375858207) (lf 69825364451415) (lf 3375481) (lf 6375858207)) (node (lf 4228243495) (lf 7584194605) (lf 136354877866086) (lf 4228243495)) (node (lf 1663175) (lf 2072701) (lf 1663175) (lf 1663175)) (node (lf 1513271052884099148) (lf 3457321) (lf 1513271052884099148) (lf 1513271052884099148)))) (node (node (node (lf 1695903) (lf 52232641470535) (lf 3490133) (lf 1695903)) (node (lf 3020234789) (lf 811043) (lf 3506559) (lf 3020234789)) (node (lf 132503030849709) (lf 69826438324271) (lf 132503030849709) (lf 132503030849709)) (node (lf 15637979273) (lf 140754603065566) (lf 15637979273) (lf 15637979273))) (node (node (lf 14362542231) (lf 136903762026649) (lf 3391845) (lf 14362542231)) (node (lf 10920724719606218145800) (lf 16175145191) (lf 1736788) (lf 10920724719606218145800)) (node (lf 136901614182553) (lf 140203773452495) (lf 136901614182553) (lf 136901614182553)) (node (lf 1053962173398221003) (lf 3260675) (lf 1053962173398221003) (lf 1053962173398221003))) (node (node (lf 4093911069) (lf 139103053766813) (lf 3408241) (lf 4093911069)) (node (lf 7315365933) (lf 130857723322538) (lf 139652204838996) (lf 7315365933)) (node (lf 8523341855) (lf 811091) (lf 8523341855) (lf 8523341855)) (node (lf 7449862223) (lf 3162383) (lf 7449862223) (lf 7449862223))) (node (node (lf 12819095707) (lf 140202699612375) (lf 3473785) (lf 12819095707)) (node (lf 11879702695) (lf 139104396091627) (lf 136355146301546) (lf 11879702695)) (node (lf 178126521466949) (lf 141304224653533) (lf 178126521466949) (lf 178126521466949)) (node (lf 6107603027) (lf 3408193) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 1812111379) (lf 122060287959238) (lf 3490135) (lf 1812111379)) (node (lf 1368103) (lf 195720318304292) (lf 117657945423896) (lf 1368103)) (node (lf 131953275011240) (lf 132507192090855) (lf 131953275011240) (lf 131953275011240)) (node (lf 1044953874094915720) (lf 141304359002361) (lf 1044953874094915720) (lf 1044953874094915720))) (node (node (lf 10330428900450345598984) (lf 1558297154224275482) (lf 3539301) (lf 10330428900450345598984)) (node (lf 1400875) (lf 15638257833) (lf 1917034) (lf 1400875)) (node (lf 499741) (lf 1974385) (lf 499741) (lf 499741)) (node (lf 14832738507) (lf 3482023) (lf 14832738507) (lf 14832738507))) (node (node (lf 14832345243) (lf 1826911) (lf 3506545) (lf 14832345243)) (node (lf 15906218155) (lf 1941613) (lf 131955757547606) (lf 15906218155)) (node (lf 139650795946142) (lf 25233924152) (lf 139650795946142) (lf 139650795946142)) (node (lf 14966972619) (lf 3326223) (lf 14966972619) (lf 14966972619))) (node (node (lf 14966841503) (lf 140202699579599) (lf 3219847) (lf 14966841503)) (node (lf 12819226795) (lf 139104127639725) (lf 138554572243056) (lf 12819226795)) (node (lf 1630279) (lf 139104060407996) (lf 1630279) (lf 1630279)) (node (lf 12470404365078758055954) (lf 3178821) (lf 12470404365078758055954) (lf 12470404365078758055954))))))
set_option maxRecDepth 65536 in
private def p2451806 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83a284c12d0955 0x5b416a450b805a 0x118c248846e8a1b 0x121a287c35906ba) (w 0x144e1b88511877a 0xf6228ac3d90025 0x400983b308fe 0x6140d781708a2f)) (q (w 0x14660c5821e830b 0x4228dc27b0489 0x102a17ec2ff05fa 0x11bc1ad451d88fa) (w 0x14741eb451f878a 0xebc23e83cc8a3b 0xb6a290c0010016 0xebc0004523836a))) (q (q (w 0x149618682a4875f 0xf3e00583b5079d 0xe7c1cd43d987b2 0x14a612a80108a4f) (w 0x111a295c3bf0875 0x1214238444788ba 0xe841cb452d886e 0x14c60e083788a5f)) (q (w 0x6a299c3a3072d 0x12442244535820e 0xb3a29bc4810893 0x6a29cc29505c2) (w 0x14d229dc33903ca 0x8ac110453583ca 0xed41d980008a7b 0x6fe0df85308767)))) (q (q (q (w 0x421dac293053d 0x12442204531838e 0x150611482228a7f 0x1252201c46d0805) (w 0xd8a2a1c41d08ea 0x89a2a2c3c508de 0x14fc237454784ee 0x124424745498546)) (q (w 0xdb22a6c46f0a97 0x1214208454f8266 0xf061e084168823 0x89a20bc54d06bd) (w 0x9941c4455184f2 0xeec24183748aa7 0x155e24284828aab 0x15661b1837508e2))) (q (q (w 0xdd21f7c3bf07dd 0x11541a1455b8282 0xe122aec48f078a 0xe220eac21903aa) (w 0xe1a2afc35f0a9a 0x153a0ebc38903ae 0xef42394561858e 0xf9e21883e68ac7)) (q (w 0x10da2b2c3030021 0x105c1c24437890a 0x7460e88384882f 0x10b22b3c2b506cd) (w 0x40c00d4569877a 0x15b62a584288ad7 0xe1c28fc51f091d 0x15c60c582aa8adf))))) (q (q (q (q (w 0xe222b9c337072d 0xc44152457584d2 0xa4c15145778526 0xda22bdc3110af3) (w 0xc042b2457d858e 0x15fe2a584348acb 0x10218cc3190709 0xbac1b840418116)) (q (w 0x4c1dc83de8b03 0x73e0e781d08773 0x74609a823906d9 0x10621efc23906d5) (w 0x11d420e44198922 0x150e2a18218883b 0xdb22c1c3210a65 0x152c24045858462))) (q (q (w 0xf14247838c8b0f 0xa821c6c4350622 0xefe20a83bf0876 0xd6a20ac41108e1) (w 0x16261dd843b88e2 0x88a2c5c52d06b5 0x95c294458d8316 0x91412b80528a53)) (q (w 0x96c2b2458f849a 0x101a2c8c37d06f6 0x5441c5440788fa 0x1440d385208717) (w 0x31411f823d009e 0x109c22940c38186 0x69e009831d07ba 0xc761b885890905)))) (q (q (q (w 0xa741eec5130871 0x11e41e0820488a7 0x164e17283708b13 0x11ca1d7c3b1075d) (w 0xf3400543b18a26 0x165615f82aa879b 0xfa01ec08b0079 0x22c14745978116)) (q (w 0x3540678162851f 0xf661ec8012819f 0xb8414e45998112 0xdca2cec2950b37) (w 0xe941b4459f85ca 0x5d414e45a1856a 0xa922d1c29505ce 0x144421c45a58626))) (q (q (w 0xe122d3c59f0a23 0xa8a2d4c30f04d2 0xf0c1fe45ab8626 0xff61d083788787) (w 0x5442d6c08b02c9 0x16c60a885528b5f 0xa7a287c1f50a1d 0x7d410245b38b16)) (q (w 0x16de09983688b6b 0xe122dcc30b072d 0x7d410145bb861e 0x16fe08983428b7b) (w 0x11ca2e0c08b0519 0x22c1af828d0ad2 0x118c1ac4569825e 0x16241b04463878a)))))) (q (q (q (q (q (w 0x162623a844486c3 0x8b41b645c3892a 0x171e16f829c8b8b 0x11141de84950709) (w 0xb041168366877b 0x172628f8384888b 0x172e18682990545 0xeee1dd84830b01)) (q (w 0x1602241c3a706a1 0xf1624783c50902 0x123c22ac49108a9 0x14fe29f8480891f) (w 0xb3a1d8c2eb0761 0xb8c1b845378a6e 0x173e04982a08b9b 0xa32217c431085d))) (q (q (w 0x9842e0456d8ada 0x11ce2398475085a 0xd6a2a4c54906b5 0xf6c00943b18762) (w 0x17460a8838687b7 0x10561ad84150405 0xdb222dc45d08b5 0x170c1c445d38576)) (q (w 0xaec1b345c38af6 0xfee22d83fa8bab 0xe5a2a2c5450881 0x10e22ebc3a1064e) (w 0x144c209443988ea 0x11d420945138406 0x17661cf83968827 0xe5a1dfc3bf0405)))) (q (q (q (w 0x18c2b245db875a 0xf5e23e83d68bbb 0x177e149829509d5 0xd62161c2c30b6d) (w 0xe8c222446588ca 0x178e1d183668bc3 0x179612d82590021 0x56e0ae801502b5)) (q (w 0x39402e81bf0021 0x9441be8247048a 0xc14007830682bb 0xdcc2ab8456860b) (w 0xa4c15243078686 0x132e0fd84ca8bcf 0xc1a220c4550881 0x9dc1ce430785d6))) (q (q (w 0x17a60c3821e88ab 0x4a2e4c2650b91 0xe1228ec1ef0a3a 0xcbc1ce45eb8626) (w 0x1c11c80488bdb 0x100623f84008093 0xf4e005842707a5 0xe6a213c26d0711)) (q (w 0xf5c00945ef84be 0xbe417d80108027 0x112e242844a87af 0xe1a226c45d0899) (w 0x36408d445d891e 0x12609b80488237 0x2a000c3b70001 0xf5400543b787a2))))) (q (q (q (q (w 0x7fe20781fe8017 0xd621e8c46906b1 0x11ac1ac43d588ce 0x103e218841e86b3) (w 0x108220fc4310849 0x12141f944218922 0x108e242842287e7 0xf52212c48508c9)) (q (w 0x11f41f643d588ea 0x7fe23e81fe87db 0xf2a218c47f089d 0x114400043cb88da) (w 0xede22883b68003 0x2a1f2c3f507c9 0x3d408d400b87ea 0x46e04b83b481eb))) (q (q (w 0xed6045812b02d1 0x37e16a80df05b9 0x174a1fac1b502e1 0x37c008444f8466) (w 0xc22228c24304a6 0xaca232c2d501be 0x1192233c2ad0322 0x11420bdc16d02f6)) (q (w 0x4ac24e4451849e 0x5e40cd44658956 0xd141a482d488d3 0xa1c00b828288d7) (w 0xa1e00a82888507 0x13d2236c1e7067a 0xa7223ac2eb05ca 0xb9414e447d852a)))) (q (q (q (w 0x13ea242c5df08ff 0x1e4029449188fa 0x17ce18682cc8be3 0x17d626085bb097d) (w 0x124624882e509f5 0x16922fbc1510711 0x37c06445a58532 0x77e00c81df05ba)) (q (w 0x12fa2fcc3d705a9 0x7ac1ec45fb85ca 0x78c0d045fd83da 0x31c16c45ff83b6) (w 0x139413084e885b3 0x99413484d889d3 0x5d410144e989d2 0x112406182ce8c03))) (q (q (w 0x14429042cf8842 0x180e15a83688893 0xf3a01dc03b0519 0xb9e14f851505ce) (w 0xed2302c3c30931 0x4c1ff46078226 0x28428b4085810a 0x4b42af45178146)) (q (w 0x7e41d7455f82a2 0x944119820c8c13 0x6fc2f8824a8c17 0x57430580630022) (w 0x9441be837901ca 0x57617e837a80c7 0x6fe14a831705cd 0xb9e17681ed0681))))))) (q (q (q (q (q (q (w 0xf52044c0890519 0x7d410d434183ea 0x183e11681a28c1b 0xa2a2eac22d0ba9) (w 0x3c405a41cf839e 0x8bc2c640ed81da 0x18460fa84e48b1b 0x15c20fcc1f90765)) (q (w 0x9c1d94613856e 0xd841018175079a 0x9e009851503f2 0xc620e7c26b039d) (w 0x7520fcc2730a86 0x7f410d41d584e6 0x10bc146401d803a 0x18402542738916))) (q (q (w 0xece0a085ac86c3 0xdca2a1c5570ab5 0xeca2d6c14305e6 0x69416a461582a2) (w 0x186603c824a8c2f 0x91230dc04f047d 0x8b428c46198c32 0x174e11c85d28a33)) (q (w 0x5fc30ec1f50431 0x1886114820a8c3f 0xa6e14d80a10549 0x4ae095808b02cd) (w 0x10bc2da803b0c19 0xdd201dc413083a 0xad41b64145828a 0x2e005840c854b)))) (q (q (q (w 0x16ea1e8c52b07a1 0x18362ce840d8afe 0x188e24084210479 0x1882312c1f7047d) (w 0xa64292462182fa 0x15dc22083428a4b 0xc4417580ef01d6 0x8ae115821e81d7)) (q (w 0xf4e1e983eb0131 0x10140e982690305 0xe1c075806f0772 0xc441e2838503a6) (w 0xdcc0b0834281d7 0x110c2c4855708b2 0xf141c380eb0546 0x3ae17582930622))) (q (q (w 0x16fa0b0c3d10539 0x14c21c5c38b091e 0xdec1bc81470292 0x51c0a48010878b) (w 0xfae13485f687a3 0x1202202c07702b1 0x5d4290444188c6 0x122c21785c08887)) (q (w 0x14c61978398891f 0x12c02380710119 0xabc19580a8808f 0x944108404b8556) (w 0x2360a0837280e3 0x15e0b3805702c5 0x11ba0abc157084d 0xbc41b8442788c6))))) (q (q (q (q (w 0x189e18a80128aef 0xac2314c0a90565 0x15541fb462b814e 0x159e1d285668aab) (w 0xe6a1fbc55707ed 0xe221a2c39d068a 0xe72034c06900d6 0xb52035c33304f6)) (q (w 0x18be122862d83ce 0x86e0fd82610435 0xf62318c3a10735 0xc4c1c3463382aa) (w 0x43c04b80b48c6b 0x25c04a8520816b 0x1486134828a821f 0x14a31bc32f0565))) (q (q (w 0x109c1ad463980ba 0x29c1564427852a 0xbf40a4837c814f 0x1b4079851c8293) (w 0x18941c481cf0516 0x108c2a5842f02ea 0x11bc23c85c9082a 0x1b6132835b08e2)) (q (w 0x73e0e580670021 0x147609981350011 0xb52312c2e10599 0xb4106463b82de) (w 0x18fe2c482a28c7b 0x114a171c2e30a25 0x2c0f7451385d6 0x1906172829e8017)))) (q (q (q (w 0x190e1ad852d0541 0x16ca0b1c0d302c5 0x6d4122464585c2 0x192618785d08c8f) (w 0x75620c854b03a9 0x1582325c1f50829 0x8b42a7464d8466 0x11742df464f858e)) (q (w 0x4b41ae445d861e 0x194e13283848ca3 0x4520aac1550711 0x6ec14840d181a2) (w 0x19560ba8414822b 0xc6c1c380ef0bcd 0x191614a864481df 0x178a2bec1330af9))) (q (q (w 0xec24546578582 0x21c2cc403b890e 0x32607e80c8810f 0x77a2ccc2990b55) (w 0xa5431241df83ce 0x189602d80108b57 0x6a242c2cb0909 0x1ec29a4659820a)) (q (w 0x1976083833a8cb7 0x91402f81c704b9 0x7ca32fc16d049a 0x9720dec1d9037a) (w 0x934122805f038a 0xa4c28941d9837a 0x1986149829c8a27 0x196e1cd865b072d)))))) (q (q (q (q (q (w 0x14a331c00d04b9 0x1996126824500be 0x11fa333c07b02b1 0x161c2fb447f852a) (w 0x604179800a8b0f 0xdd4290817500b2 0x16f42da821906e2 0x104c20e8557085e)) (q (w 0x7d424a8493092e 0x45c1a8400b84d2 0x45e2a1847080b3 0x14a1bac26d07b1) (w 0xc44036407580ea 0xe72036c5c903ee 0x5241bc43d98672 0x14861e8815c8293))) (q (q (w 0x2a22dac25504ae 0x41615782ab020a 0x1d22e4c35b0985 0x151c122866980be) (w 0x7860f0866b849a 0x22336c2fd05ad 0xaec0ce81990472 0x39407181268333)) (q (w 0x19be08b835c81c7 0x19c613d827d0035 0x42320c2950c81 0x1742129c253049e) (w 0x35c0b1454d8a9a 0xe1c0eb81a682c7 0x167c1728536834f 0xce41cc41d7852a)))) (q (q (q (w 0x167e18083d08a6f 0x4aa339c37d06f2 0xef42d246758226 0x9641e843bd8626) (w 0x195a2d2c37b06f2 0x167c2d246578466 0x4bc24e46778b22 0xd341a480e68cf3)) (q (w 0x189e18b8626869b 0x15560a085550765 0x4622fec13f0bf9 0x3861a9834f01c2) (w 0xca6194832b0035 0x2a233bc3a10ced 0x13c224467b8206 0x80c0fb84d8809f))) (q (q (w 0x5b412544498b7a 0x51c181837a8cfb 0x15162a285e68cff 0x13720b0c29502c1) (w 0x13da340c4df0b3a 0x13e2341c41505c6 0x183627f85070c1a 0x13f427b82e309a5)) (q (w 0xa742bf85a885c7 0x141c27184f905c2 0x181433a45a989fe 0x140413484de8c0b) (w 0x1a1e13484da8d0b 0x1a26282841509ad 0xd6c296c52d0921 0x1212345c5050a0e))))) (q (q (q (q (w 0x13bc28186350afe 0x11fc281457f89ee 0x63c10f447f89ee 0x7d426f468d832a) (w 0x167427c468f89a2 0x1a4e23a829c8d23 0x1a4c348c69109fd 0x6541064693886e)) (q (w 0x16e02d80528d2b 0x92603f80770491 0xf0c25586750939 0x141221fc29d087e) (w 0x152c23b838906ba 0x141221ac4350a56 0x504183457f8afe 0x1404183c113061a))) (q (q (w 0x12d428384f309f6 0x14b432884b48d2f 0x19e41ae44b58a0e 0x13e417084fe8a5b) (w 0xea41b5465188ea 0x12fc18384aa8d33 0x1a6e2488506860f 0xdca34ec0eb09f9)) (q (w 0x166c27f469f88ea 0xe4c1d3459b89f2 0x41c0c983510582 0x63c15946a181f2) (w 0x13840fa82e28d47 0x11c2171c4d30a06 0x177c171835b0d26 0x114a349c1730d46)))) (q (q (q (w 0x13142ef817308ea 0x41c13b86930576 0x5b4122815b0206 0x1a4e0b682450d42) (w 0xdfa350c39306f1 0xa24111807500ba 0x13ec2ce85008d47 0x640c786a28d4b)) (q (w 0x1a4c12286a1032a 0x1a4e00a816d0496 0x140a31cc63906fd 0x155c1ad84f70b26) (w 0xe2424a84930ac6 0x16a2350c25f0d16 0x6a2d4c4f9052a 0x9240af816d0a36))) (q (q (w 0x11fa0afc69302da 0xe2424a856306ba 0x18a221ac4350d36 0x16c34a447f857a) (w 0x57e0af867d00ee 0xb5228dc01902b1 0x77c1224629820e 0x5b412486290036)) (q (w 0x140c34e84ee83bf 0x77c0af42498a0a 0x17c03b805282bf 0x155c1b8859a80bf) (w 0xb8c2968471086e 0x10fc27f41df8ca2 0x19440ef82c708a6 0x1842ef83510086)))))))) (q (q (q (q (q (q (q (w 0xacc07c803900ca 0x9ec2b5801b04ba 0x1fc1c9839504ee 0xe602f814b049a) (w 0x140a021c65108a5 0x18626a84e30c96 0x19440efc5df08a5 0x1a4e02f824c887f)) (q (w 0x11d234ec15f02da 0x41c15981df0906 0x190a0efc0f90206 0x12cc1de84350162) (w 0xa5415b82c509e2 0x13e428385030c1a 0x2c612f814b03be 0x13fc2cd838d09e1))) (q (q (w 0xaec34b85df087e 0x52c05882c1058e 0x10fc2d440b184be 0x1a8413a82c10576) (w 0x1a7403f80b10036 0x5b40a581730072 0x65c0ca8193031e 0x138201cc15f038e)) (q (w 0x2c61ad84d30b7a 0x10f429583c108ee 0xe4c1e8837a83bf 0x17c01c824d02b6) (w 0xe60af81c702da 0xe3603b816d0499 0x13121dec2b30bbd 0x3e41a881730086)))) (q (q (q (w 0x15ac0c9801b077a 0xe4c1ca827b031e 0xe4128869d00fe 0x1d4126403982be) (w 0xe40ad4043844a 0x14340f3801a8073 0x1a7403f82430c52 0xe5a01cc15f0072)) (q (w 0x6d43494075820e 0xb540f3833c82bf 0x9dc10f43938486 0xe3603f838c877b) (w 0x192c27b859d09f9 0x133a21fc1df0d02 0x77c21f84d10b3a 0x3fc07c80e6887f))) (q (q (w 0x13b418984f481f3 0xc4418784ea81ff 0xf7424240ff81fe 0x5442bf42e585ca) (w 0x1a6c288859288eb 0x17da241c4fb0a0e 0x134e1ad846f0a96 0x54421a447588ea)) (q (w 0x12d625a8504886b 0x49e21a8129024d 0x137203cc07900b5 0x1e4125443587d6) (w 0x3ac2604079848a 0x13d434184ce89c3 0x1a4414e847d06ae 0xb8c1ad8471086e))))) (q (q (q (q (w 0xb621abc65102e6 0xc4426042d9866a 0x40416d44eb897a 0x11bc296410185aa) (w 0x14461e8837e85b7 0xbbc1e9457f835a 0x18b2177c643053a 0x6cc31743d38366)) (q (w 0x13ae27583848367 0x1a242cdc61109ad 0x15662ac84f88b3b 0x133e26e85bd099d) (w 0x137626a864b09c5 0x156a2d4c3110ba1 0x7d41df45878b0e 0x18460b68078877f))) (q (q (w 0x141c27985130a01 0xa1e00c82868a27 0xcf616a81010679 0x13dc258812d0ab1) (w 0x12162d384848963 0x15662dd830f0ab9 0x12442aec0ff0709 0x121c24084390a96)) (q (w 0x13ec24285068923 0x6cc080801a890b 0x79c1a841b38c32 0x3dc15941db83b6) (w 0x4640ed435186a2 0x192c26f41db8036 0x103423e44d189a2 0x13f417084f709fa)))) (q (q (q (w 0x504242440d89ee 0x97c0b984750a0e 0xcac0c9835088eb 0x11d415c83a703b6) (w 0x92c2f8800d02d6 0x76e0b686190366 0x12d415cc31d0819 0xdc218ec60d0ca2)) (q (w 0x183418e82bf0922 0x97c0b981db0ca2 0x12c20edc16d0366 0xb1403082e50282) (w 0x5cc0bc8061856e 0x76c0b682770366 0xb940bc835685cb 0x5b40d981db04ee))) (q (q (w 0x92c30c863883b7 0x9140b681db0497 0xb9616081db82da 0x58627a868f02c1) (w 0x10e432885df0539 0x5cc18ec55d092a 0xcae0b5847f098e 0xd4613a82790035)) (q (w 0x5cc15d831d0a25 0x97c0b681b303b6 0x16fc259431d85ca 0x424185816108a6) (w 0xa7421b84570156 0xaec08f85df0ca2 0x340658179058e 0x9f413b85f10036)))))) (q (q (q (q (q (w 0x5cc18e867d04f6 0x5b40d981db0072 0x5b4125824505ca 0x104c2b180b08157) (w 0x97c2ce8385092a 0x11ac1bd40b184fa 0x4261d583c48197 0xd4400d81790161)) (q (w 0x14341e981010616 0x2c6055824302e6 0x194434582b90c19 0x5862b484a6823f) (w 0x5e4058817300c1 0xb1404e812680c3 0x5cc03082770906 0x19400680b104be))) (q (q (w 0x71c0bc825d00ce 0x173426740618156 0xd6c23884110aae 0x19617184dd09a2) (w 0x1840328277023d 0x5e4058825f02e6 0x6c196805880c3 0x9ec13e83a10326)) (q (w 0x16605580610a52 0x97c263855f0955 0x16602c82c50986 0x1640588173087d) (w 0x1034282406182f2 0x152c2fa86a480cb 0xd6c238846f086e 0x97c0b9806504be)))) (q (q (q (w 0x2c4030827700b2 0xcaa030c2c100b3 0xa1c15d846d0726 0x18402c80ab04be) (w 0x12dc1df84b880cb 0xf4407380930bbe 0xe4c033c0cd023a 0x94414382c70576)) (q (w 0x71c0b980650a52 0x19603080590156 0x156c26a85bd09c5 0x10f429583c10912) (w 0x4042ef8651053a 0x5cc0bc82bb0036 0x16403080ab0486 0x24e032827d04f6))) (q (q (w 0x194049839f0789 0xb8425f406580b2 0x17d424a8439053a 0xcf426384c10bbe) (w 0x19413b82750576 0x90c12f817300c2 0x13f202cc0590156 0x544263406189a2)) (q (w 0x5e402c865e80cb 0xf442e7834c8127 0x177c06681df078a 0x374065409d82e6) (w 0x10c294809d0a46 0x14c00a818f032a 0x164049824d04ae 0x5e40b680ab038e))))) (q (q (q (q (w 0x27419e843e813b 0x5cc0218053002e 0x93412b8195031e 0x5b405580590126) (w 0x192c26d404382f2 0x4fc09d409d899a 0xa84176809105de 0xa4c330854507e6)) (q (w 0xc2c296809d08e2 0x4c4261806103be 0x2bc05680bd0252 0x148c05f80d901b6) (w 0xd14164843f0a1a 0x10c1de8053002a 0x6540c7803902e6 0x1342948257032e))) (q (q (w 0x2ac02c8093049a 0x19a021c17902da 0x14c00b8015067a 0x93412b852902e6) (w 0x1a3416382c102da 0x1640bc80ab038e 0x10c29380930086 0x10e02c80390126)) (q (w 0x10c04982b70211 0xe6c1a283ac809b 0x18601c8059009a 0x184128868d087d) (w 0x5cc02685ed068a 0x10c02c80ab0072 0x198a01cc0430576 0x172c27f404d801e)))) (q (q (q (w 0x61c0b8405989f2 0x19e129821080c3 0x19a049c253048d 0x6441104067805e) (w 0x8d4285409d844e 0x74c10b81828157 0x74c1ed8403084a 0x1514051841700de)) (q (w 0x111c2cc84710626 0x11bc2a5863508ee 0x12ac2ef812d06ba 0x9e136802680df) (w 0xdd2037c06f0979 0xbc414e40b1828a 0x60c15440bf82ea 0xed400240a18142))) (q (q (w 0x34c06b83cb0172 0x9c1ed811b012e 0x9ac1c181530536 0x46a05cc12d04da) (w 0x1bc25f40cb82c6 0x3360a2863280df 0x10e0b985c70085 0x15da050c4030141)) (q (w 0x10dc06540d38aae 0x32e23d83c308e2 0x28e051831b0bcd 0xf6a058c26b0161) (w 0x9ac13680270142 0xa4c238841104d2 0x9e23b84470146 0xdc407782f30161))))))) (q (q (q (q (q (q (w 0x155c06984470a96 0x286238847708de 0x58a06bc4b306b6 0xf0c1f784110172) (w 0x46c23b844708f6 0x9e0138471086e 0x10dc17a81770cc1 0x1454218840108e2)) (q (w 0x11dc22380a304d6 0x6e433040b984da 0x10dc04581150522 0x36623c842f08e2) (w 0x4b41ae8027096d 0x19541e740278956 0x141e383c90c12 0x15c0958095016e))) (q (q (w 0xe1c08580ed01e2 0x3b2002c26d034e 0x174400281a7012e 0xf0c13682cb02a2) (w 0x11bc23d83ef0a96 0x13341ad812d08ee 0x1bc19f8027095e 0x155c06980cc800b)) (q (w 0x15e1a5819a804f 0x7bc0ba81bb0539 0xa2c03480130816 0xe1418c831b051a) (w 0x10dc2a5842f0526 0xd6c238846f08f2 0x1419f855f095a 0x4c2af84ae8027)))) (q (q (q (w 0x34c0584005800a 0x36405c40138aae 0x28c2388013094e 0xb2c0558477088e) (w 0x4e09680cb0402 0xcfc00983830ba1 0xd6c01c806f000a 0x842009c0d70a3e)) (q (w 0x18942c582930086 0x4c17d82530126 0x4e037800504be 0x7c40be824f0399) (w 0x19ba034c2f9035a 0x4c27884af025a 0x4e037800500d2 0x157c2b480ab0935))) (q (q (w 0x4e00280130072 0x94c033802f0d29 0x4c17d83d70127 0x1442009c06f000a) (w 0x1a4009825105ee 0x182002c06f000a 0xf7405f4013836a 0x54c066406185e2)) (q (w 0x1600284c280d3 0xdca037c1b501bd 0x25617985b301aa 0x1204bc57f05a9) (w 0x7d425b4005858a 0x17433e82108147 0x16441bc85650bba 0xd241bf405d84a2))))) (q (q (q (q (w 0x1600284c68163 0x18f2058c0b106f9 0x156c25340b7846a 0x2fe2d484fe8173) (w 0xc6c27f8095004d 0xa4c1c283890622 0x2842a583190aae 0x9e1ad847108de)) (q (w 0xd6c237854b017d 0xec42784027804e 0x14124802709da 0x2560718252804f) (w 0x1428083b10491 0x522013c0270a0e 0x15341ad40a18b6a 0xeac05080ff017f))) (q (q (w 0x32e2618027000a 0x6f40f981dd05a9 0x70403c8210819b 0xdf41bc83d10392) (w 0xfb405240d384a2 0x444048809907d2 0x111c1a18525021a 0xd6c23b864508b6)) (q (w 0x13ec18682e10a0a 0x2bc1d580a10a02 0x13cc00280270592 0x6d403c40058196) (w 0x24c00840278422 0x3600680668023 0x155c033c55b0989 0x24e1ad84710123)))) (q (q (q (w 0x27204cc0050742 0xd6a052c27700f6 0x19fc29440af822e 0xff42cf80b08197) (w 0x1404c80930196 0xcb41cc40998986 0x32e31f84868163 0x91c108807700b5)) (q (w 0x3560c383bc80b7 0x78206bc2990be5 0x5419d40d983ca 0x3e40ac40db802e) (w 0xe431d83f481bb 0x38e32380a106ee 0x12f425c82930a1d 0x38c04940ed896e))) (q (q (w 0x2f407a852281c7 0x3b40948679000e 0xe404d80ad0026 0x24c128852905fe) (w 0x1407183350132 0x6b416985108027 0x38c0498013048a 0x16aa009c0990592)) (q (w 0x14c12640ad861a 0x1152071c017035e 0x8bc01a40a5814a 0x146a04ec09d01aa) (w 0xddc06e4017802e 0x14a41cb8455014a 0x35605684cc814b 0x3540fa80ad09b5)))))) (q (q (q (q (q (w 0x69425f84c1084a 0x112c1ce805f049a 0x14052835b08e2 0x26c12880130bbe) (w 0xb240498529028e 0x2b425e40a58132 0x11c422584bf0982 0x2b612281a506b6)) (q (w 0x29604c8013014a 0xcec32c80fb0179 0x4a433c8007030a 0x10fc0b9809b01da) (w 0x141288529013a 0x29406d82c90126 0x4c05680990026 0x932002c4c30132))) (q (q (w 0x161a009c2450cd2 0xb0400240998d0e 0x12e414983408137 0x12da052c487013b) (w 0x2762ad8487013a 0xf5422c40ad898a 0x8b42f440bd8b7e 0x2b406ec00501ab)) (q (w 0x83c0908698815b 0x5e404d80050466 0x3be27084c481db 0x156a076c0ed0159) (w 0xc2c26285790a7e 0x57c1fa839d02fe 0x3c60bc82330416 0x17c02980db0739)))) (q (q (q (w 0x7cc0cd816f049a 0x5c32e405381c6 0x14a02fc39b072e 0x2ac1058009049e) (w 0x3c41828039001a 0x1404d823301da 0x3600282c7015a 0x12f2029c1cb0611)) (q (w 0x14a4339400d801a 0x125204dc3a50cfe 0x17440fa80ad87aa 0xa4c26384b70622) (w 0x9a41c540e38972 0x38c26040ed8622 0x14006809b01ba 0x38e170845c81bb))) (q (q (w 0x17a06ec0dd0979 0xe7c04d805f8142 0x376006800501ba 0xd9410686110415) (w 0x3406e806304a2 0x9a42c34005800a 0x13c404c84f2801b 0x135c00684c88133)) (q (w 0x2c1f540dd89aa 0x131c06e84c50972 0x5442aa84a281bb 0x372078c4f109e6) (w 0x17a411680dd867e 0x4d407840dd81ba 0x264116836d0252 0x127204cc0dd000a))))) (q (q (q (q (w 0x156c24683c30c2a 0xda2078c4c701bb 0x26604c83a9000a 0x1314094813501e1) (w 0xecc24e40998132 0x156c24683c301e3 0xda4094814b026a 0x2641d1839b000a)) (q (w 0x2942ad4099898a 0x142e2809c814b 0x76430740f5897a 0x1474002809d0cbe) (w 0x131425e809901ea 0x27600b839c8133 0x3d60d0816b0345 0x185207cc1fd075d))) (q (q (w 0x262080c55b07ee 0xe7c02f81098136 0x22c24e405f8132 0x125c2178269051a) (w 0x4d42c240998ba2 0x43602f84c68217 0x1a1414980ad0bed 0x262056c4ed0d1e)) (q (w 0x12f404cc4b90622 0x43402f8109015a 0x68a02fc00503a2 0x4c28e81bd02da) (w 0x17c116822106da 0x73a009c0050212 0x944105405f81ca 0x3960af8646815b)))) (q (q (q (w 0x1842084c2770cd5 0x6040fc410d8412 0x45618a81be8223 0x45e16082390bc5) (w 0xa2403e80730091 0x8e400382c70bfe 0x1ce1d180b08093 0x3c2058c2390ac1)) (q (w 0x6c1e180730296 0x4a4262855b091a 0xe8c08b82c106d2 0x26c009827d04f6) (w 0x13142c384c680e7 0x26c08bc25f01e3 0x156a039c01300e6 0x294262411b891e))) (q (q (w 0x7d4220855a814b 0xc340fa80bc823b 0x130425f84ab05c2 0xe7c25c80a10afa) (w 0x4a052c073014a 0x131a05ec0a5022e 0x29426080490132 0x12600984b700e6)) (q (w 0x26626380e3097d 0x131a071c393012d 0xb7c07140ed81da 0x1304255809901da) (w 0x2f4032846d050e 0x4c25b8073014a 0xa4c25e84b90092 0x1ce2618049897a))))))))) (q (q (q (q (q (q (q (q (w 0x90c294837705b1 0x14e02680528133 0x5a2052c2e702ed 0x156205ec34307f6) (w 0xc3425f40e38226 0x45e163836681db 0x12fc26080e30955 0x12fc17084c081c7)) (q (w 0x5fc02183f4823f 0x49e32780488087 0x10e2bd82930085 0x10c25f82e101c5) (w 0x12542c48439097a 0x4d41b684c109d6 0x8c4093801304be 0x128a021c4c70092))) (q (q (w 0x38e0a884af0cea 0x6840cf81c303e5 0x8b401a82228257 0x38c0a885c302fe) (w 0x13ac24c83c30982 0x124009827904be 0x10e26381270086 0xd541a780fb0231)) (q (w 0x155c2e080b881c7 0x17dc24b842f0926 0x26c160810b098e 0x4c12f80430092) (w 0x10c13b80128087 0x3bc25e40138092 0x28c25c4043898e 0xabc32c82aa8093)))) (q (q (q (w 0x3be0c481048147 0x28c2b585350559 0x78c0f382aa81f7 0x12e40248218820b) (w 0xce40c482aa8233 0x4b609a85d2824f 0x29a09dc1b50cc9 0x8cc08b40a78662)) (q (w 0xe4090820e822f 0x8cc1b3836b060a 0x82a090c65701a6 0x141ca845102f6) (w 0x18c32b823306ce 0xcd400d40638242 0xe64035827d028b 0x18e09080630736))) (q (q (w 0x131426083070979 0x51e17584c08243 0x127404582730119 0xe8c1cf84c5028e) (w 0xdb2046c06304be 0x8dc09a850b0072 0x18f40168135012a 0x2360468039846e)) (q (w 0x93c0f9801700d5 0x48407a81bd048a 0x18c1d1839f0012 0x1934119808d000a) (w 0xc9c29940398072 0x1ae1d1860280c7 0x11fa046c3370139 0xe7403b824d02de))))) (q (q (q (q (w 0x5bc1554095802a 0x2761ce8077049a 0x93c0f9851d0345 0x3d60bc82330416) (w 0xaec32b844f04f6 0x3d422741218072 0x23401c82bb0cae 0xeb201cc0390242)) (q (w 0xe8402e408d84a2 0x3d614a82cc80bb 0x48627f85ab09f1 0x112c09081410d3d) (w 0xce42ed41218aae 0xe5c01c83ac828f 0xe6c19383ac82a7 0xe5c01c808c82bf))) (q (q (w 0xdc4278408d865e 0x5a6020849c82c7 0xa2a0bac18902e1 0xf424f417b8372) (w 0x8621281fd0042 0x5dc1ff80f903fd 0x314100842502f6 0xdfc16f829d05a2)) (q (w 0xa5422584370246 0x10bc25f82950042 0xd8c238847907ce 0x19e40d2802304be) (w 0x8ec1088079016e 0x42010c17904ee 0x3f409380e70356 0x119c091812501ee)))) (q (q (q (w 0x12f406b84be8023 0xd6c238844b0982 0x84403c81a50022 0x8432883050416) (w 0x162008c67102f2 0x11dc2ab844706e2 0xdc40b0402188e2 0x2ac1ad84710aae)) (q (w 0x44128865104be 0x155c1b886908023 0x5e4008403d886e 0xf6328803c8023) (w 0x29414681810109 0x8427f84e3094e 0x10bc0b18371007a 0x11dc23c855708b6))) (q (q (w 0x804055835b08e2 0x1944185827704be 0xce4074838f01a6 0xf421d40218022) (w 0xe3c069802102e6 0x130a008c6710022 0x10ea008c0110072 0x3d425f40218242)) (q (w 0xb7c1af84710896 0xc2c091867906fe 0x1c402d80ab073a 0x441288245034a) (w 0x4840d2824c807b 0x14b41cd847100ee 0x6c18580ab075a 0x440a38153066e)))))) (q (q (q (q (q (w 0x8202cc039007a 0xc2c06d8665034a 0x16401e801102a6 0x4601c84c302f2) (w 0xcd42284021804e 0xf601086710022 0x94a02cc0150275 0x15e4278405b80de)) (q (w 0x13b4175816280e3 0x155c22380710af2 0x1c61ad847108ee 0xbac14980cb06e1) (w 0x1c427e850309de 0x16c18583f502fe 0x8404682510072 0x460bc8011007a))) (q (q (w 0x155c25f85930989 0x174261852d08e2 0x5e405580390022 0xe60b7824c8043) (w 0x9e0108179004d 0x44010832100dd 0x18aa008c02704a6 0x4425b4021857e)) (q (w 0x9c0fa8426804f 0x12fc13b803d8972 0x9cc2ad405b8986 0x3ec29b839f098a) (w 0xaec096849d0116 0x4c13d827d04be 0x190202dc05b0022 0x6d416e405d821e)))) (q (q (q (w 0x18740bf863701fa 0x11bc20c833504be 0x9c13b84b900b6 0x462037c4c306b6) (w 0x1cc1ad846f0832 0x1c6008825f04ee 0xb7c14e817307e9 0x28404c80970526)) (q (w 0x11c421b8335097a 0x9dc02d807306b6 0x1bc038817f0022 0x9dc03780730126) (w 0xaec07d406f8022 0x44009827d04f6 0x1e615e80a680e3 0x1c4298839f0989))) (q (q (w 0x16c03780110026 0x7a430f819880e3 0x10bc2de828b02e6 0x121c2458413083a) (w 0x4400980790ab6 0x97c02d806f004e 0x19c413b84b900e2 0xacc0b7866480b7)) (q (w 0x1c6196852e80df 0x1ba03cc05b0739 0x16c1ec83390206 0x6942d5406f802a) (w 0x5425e830d0b1e 0x1bc238844b00b6 0x16426084bf06b6 0x130c049805b00e2))))) (q (q (q (q (w 0x164037801280b3 0xf425f40598022 0x57c1ce403d8986 0x16c072807880df) (w 0x5cc20a4071807a 0x5fc01e81f507ea 0xc2c25e82930546 0x9c1ad8477088e)) (q (w 0x12e401e8071065e 0x1cc07285ec804f 0xf402d8011004e 0x12fc2d584c0804f) (w 0x14b4238844b007b 0x4242a881a50066 0xcec185801b031a 0x9c22a805b0c62))) (q (q (w 0xe42a3407180b2 0x1ba039c07b00ee 0x16400d807300e2 0x1522037c05b004e) (w 0xc2c0bf84bd0bbe 0x6c039845500de 0x1e602d802700b2 0x155c1f385970171)) (q (w 0x67423884790006 0xc401986790a5a 0x1e4084855102da 0xcec1a3800500e2) (w 0x1cc22a839b00de 0x9c02d80590036 0x1be0c38026800b 0x9c03781b50211)))) (q (q (q (w 0x5c22a4005800a 0x16c013800501b2 0x1dc01c40058986 0xe6c00985d90a76) (w 0x44002805b073e 0x15cc02c801a804f 0x14009805b073e 0x15f40cc406f8022)) (q (w 0x175c1c6824d037a 0x1dc01380110026 0x141cf839b00de 0xcdc00d402780b6) (w 0x4c02c805b073a 0x562037c0050022 0x272037c06f00b2 0x16c0088013012a))) (q (q (w 0xf2038c00500de 0x6940338489089a 0xc2c1d1818902e2 0x9c32f80710026) (w 0xf6002805b0022 0xda2033c2bd0b6d 0x6740cc82af0176 0x1dc1c681d90072)) (q (w 0xf41cd8397064e 0xaec013806f00b6 0xe600280110026 0x13402980c905ad) (w 0x101415d82ad048e 0x17b4197802700c6 0x16402d80130072 0x202002c011000a))))))) (q (q (q (q (q (q (w 0x1362008c38f0722 0xa22013c1f703ea 0x169201cc285000a 0x99425d403d80be) (w 0x131c06e84c4809b 0x1662e0849e80a7 0x132202dc0270995 0x1312013c05b004e)) (q (w 0xa5425f405b8282 0x166c002802680bf 0x1c6232810080df 0x124a039c4e309ca) (w 0x1cc26385750122 0x34253407380ca 0x4b403984a9093e 0x131c2b683ea801b))) (q (q (w 0x13a425c808b00e7 0x4b4006809b093a 0x16b40348574801b 0x131c26281d50c02) (w 0x155c2168413096e 0xa34214854b0856 0x14a03bc4b90116 0xad4006810b08ca)) (q (w 0x14c116856680a7 0x5ac025400d801a 0x12403b849c8097 0x1ac2d0844f042a) (w 0x8b42714049825a 0xa942d080490b0e 0x1dc11684e480ef 0x126152806b0092)))) (q (q (q (w 0x131a03bc5430855 0x12e4035804904d2 0x14a024c2a5045a 0xdbc02481330702) (w 0x4d41b780b880a7 0x3dc1a9406b8092 0x5fc0f482b101c2 0x107421782190516)) (q (w 0x7ec03584870916 0x141d183270942 0x4cc15a811b0952 0x1ae0298049026a) (w 0x4d425485e1093d 0x1ac08d80530092 0x97c03184c680d7 0x194a029c05300d6))) (q (q (w 0x18e25e84c70622 0x131c035c0050975 0xca203cc26904c2 0xce2c686130066) (w 0x1ee10e807d0145 0xdfa024c1330091 0x17fc095408585fa 0x24611980ac811b)) (q (w 0x5c1cc81e70735 0xe140798388802f 0x25606482dc8127 0xa040c580210035) (w 0x25431b402184fe 0x1ec10f4095865e 0x188c1b8407b8446 0x2662fb84c6812f))))) (q (q (q (q (w 0x26e14981f707a9 0x27610c82610975 0x28619183250035 0xe6406d81e70071) (w 0x87a051c39f0736 0xac1b0408d811a 0x53c09e85fc8057 0x79c03d40a5829a)) (q (w 0x8b415d818b0a32 0x71416180e280f7 0xdec1e883a5001e 0x262007c3a506f2) (w 0x13a401383d5092a 0x9e00685df045a 0x2740b9817f02e1 0x103c25c84b70892))) (q (q (w 0x2662ef83590782 0x6dc04c804b02e9 0xe042f0801700de 0xbdc18082c3004e) (w 0x3c18185e50a52 0xe62007c3a506ce 0xcb4299402780fe 0xe5a025c01b0072)) (q (w 0x19ca037c39900fe 0x12ea007c3a5001e 0x3a04cc4b903f6 0xccc0a2400f8582) (w 0x244086860a814f 0x2ae04584a48123 0x12e203dc07b0ae1 0xb4023407980f2)))) (q (q (q (w 0x2b603f80fa808f 0x2e61be825b02b9 0x25205dc00509cd 0x2ec342409581be) (w 0xb5205dc21504c2 0x12400640c5865e 0x2561978094801b 0x2a051c00f0145)) (q (w 0xe7c1cc400b81d6 0xaec0c5808c8193 0x32e11685610012 0x98401dc03b0b01) (w 0x2e401e814881a7 0x2e632d822a807b 0x35e132856d0b61 0x55203dc2bb00f5))) (q (q (w 0x4c402340d984e2 0x12f407684c0808f 0x12fa06ec2bb01b7 0x74206fc4c1061e) (w 0x32c06d40e181ba 0x38e06e85c5026a 0x322072c1e30bb1 0x131a056c5d9015a)) (q (w 0x41401c40df81be 0x37c2ec80c900fe 0x37406d80e3098a 0x123c2e6407f8616) (w 0x38c25f8079093a 0x1fe07084c100fe 0x32600982bb01dd 0x32606484e901e1)))))) (q (q (q (q (q (w 0xea406485d50085 0x32614b84628087 0x36e0f582630515 0x15c206ec179041d) (w 0x39405640df865e 0xeec20d40ad8556 0x5fc02484c1013a 0x127c25384a103f6)) (q (w 0xaac06f80ad000a 0x31204ec2bd065e 0x8f40d2837105be 0xa3421585570846) (w 0x1404c80790116 0x12ec04e82bd01be 0xcbc05684c5000a 0x4dc2e9409d857a))) (q (q (w 0xb406e409d813a 0x1a2062c235015b 0x8f4179841f0916 0x9bc03081a9012e) (w 0x3641dc84090526 0x9bc1c485eb0126 0x17ec1b840618222 0x24e11a821280d3)) (q (w 0xe6a01ac07d0069 0x1d601c801b00ea 0x14f203ec0bb09bd 0x197403740978172) (w 0x28c1cf800f00ea 0x6400a803880df 0x4c40158046802b 0x541ce4007800e)))) (q (q (q (w 0x12e40058060802b 0x153c11684bd03ee 0x131c25d82c7001a 0xb1c1b785b70752) (w 0x127401d84c08017 0x1ec03c800d0972 0x804058800b0026 0x80400680428017)) (q (w 0x161a005c00b06de 0x2c00984bb04ca 0xa2005c4c70402 0x8fc2e08089003e) (w 0x104c210842f040a 0x7dc24384810916 0x5405482ac801b 0x62c1d1808c802b))) (q (q (w 0x2415d85d5045a 0x82004c00b025a 0x8b40c5821f071e 0x2600580090baa) (w 0x14e41d780c1076d 0x7c25f83e107c6 0x224260817b001a 0x10bc1028203047e)) (q (w 0x122c209844d0842 0x1a424384890902 0x12ec0fb804900fe 0x2740048079000a) (w 0x19ec15640198016 0x126a00ac32f002a 0x7c0bd84bf00ba 0x80c11f85c10112))))) (q (q (q (q (w 0x104c210842f040a 0x121c240848b0872 0x12ec0fb801500d2 0x2403c800b000a) (w 0x2615d8019025a 0x12f425c82990239 0x9c0254015897e 0x160c19083a3002e)) (q (w 0xe8c2228009002a 0x20c02240098016 0x81414680310046 0x34c24e40158436) (w 0x107421780148033 0x12e4243848b0826 0x7dc09a82390ab6 0x2c00284bb00f2))) (q (q (w 0x2400c84c0802b 0x5400580050976 0x6403b80588033 0x3200ac079002a) (w 0x30c0eb400d87ca 0x50c00684090352 0x7dc2408421047a 0x101c16781a88033)) (q (w 0x6422183cd052e 0x121c20982030c36 0x108411f8051047a 0x102200cc1f70902) (w 0x38c16581a9001a 0x108411e82eb0032 0x36c0f6855b0902 0x12ec0fb80770516)))) (q (q (q (w 0x54004800b000a 0x97c06a80148017 0x41f1400b8016 0x2c26040018052) (w 0x16c30340098012 0x160424683c306de 0x2425b86570982 0x2c32684aa8017)) (q (w 0x3600484b7093a 0x12ec031809b0929 0xe7c09684bd0026 0x24262800f0982) (w 0x5609a83df096e 0x5600a82370159 0x16dc1cf80d7098d 0x5424e808b098a))) (q (q (w 0x4c25d8009058e 0xea200cc64d096e 0xdbc00a8117001a 0x3619f8009096e) (w 0x1e4033839f00e5 0x1314045864f0972 0x5424e8019001a 0x3402484c0801b)) (q (w 0x14c262400d8032 0x7e2608019801e 0x127403286050bed 0x8600684ab002a) (w 0x9e263801f00f2 0x181a010c021098d 0xf0c11f86750272 0x170421584330846)))))))) (q (q (q (q (q (q (w 0x342558015093a 0x1404c80298976 0x32c03c801f004e 0x145a00cc019002a) (w 0x162410282a7004a 0x8941fc817f0826 0x52c08386670cea 0x98c2f783970b72)) (q (w 0xa41cf825f04ce 0x7dc04580d7098e 0x5424e80130976 0x24262800f0982) (w 0xa4c00684ab096e 0x7e1168019097a 0x7dc00f80790051 0x130400c80130976))) (q (q (w 0x12dc00484c5001e 0x54038849c8013 0x2440044013801a 0x8200fc013098a) (w 0x13041c0801f009a 0x4e00984c5001e 0xe7c01e801700dd 0x4c26380090032)) (q (w 0xa3c0528674802f 0x117c230842f0786 0x1fc08f85bf017a 0x97c089808b007a) (w 0xdac0948017012e 0x3c1cf84c10466 0x12ac0048015093a 0x2600984c7001a)))) (q (q (q (w 0x12ac00a800b0939 0x131c00484c5001a 0x2e2e480098026 0x2a006c0790ad1) (w 0x12e424e84bb08e6 0x2e11a8229000a 0x1404c805f08c5 0x8d400380b6800b)) (q (w 0x3e00880a6800f 0x17a40c380350a81 0x2433c84c28023 0x5600484c28027) (w 0x1882004c0090755 0x314008401784b2 0x6600981688023 0x12ea00fc1b50975))) (q (q (w 0x94425d402184aa 0x9e12b84ba804b 0x152014c23b0505 0x8a4008402b8476) (w 0xd628480148023 0xe60ab8627070d 0xd200fc01f05a9 0x22003c013000e)) (q (w 0xdf41bf802f0aca 0xb40be80928077 0x1942a984c6805b 0x10e1af846f0a96) (w 0x19b40d880c70035 0x20200dc0a10bf2 0x23c01b815b0056 0x96c01e80090036))))) (q (q (q (q (w 0x6e01280290bca 0x9400a80070085 0x84201dc03b0053 0xa401d804382f2) (w 0x5400282da8053 0x1606280110052 0x14042802f0085 0x154c02084a88053)) (q (w 0x11bc23c854b07ce 0x67a017c06506ba 0x61c017800300ae 0x5400380090036) (w 0x81c1048023004a 0xbe0028029007a 0x5bc23480030031 0x11e41f3800f05aa))) (q (q (w 0xac008803706c6 0x81c0178677019a 0x9400a80070046 0xddc12d808f04b2) (w 0xe0028029007a 0x5e400d800b041d 0x1401480030022 0x3424e4003818a)) (q (w 0xc1e88015002e 0x1e0a88500800b 0xf4412c802d0009 0x21c14840038006) (w 0x2e0fb8600800b 0x360b380d102c9 0x10d4324807d0bed 0x452007c51f098e)))) (q (q (q (w 0xfc09f813d0166 0x4bc2d78167001a 0x8bc01884a50156 0xf0c0c5821f044e) (w 0x11e423d843707ce 0x97c1f8831708e2 0x55c1c483870072 0x1c1ad846f0a96)) (q (w 0x1e263800f09ea 0x1c2638649097d 0x3fc2e840078a3e 0x11bc2a584c7000e) (w 0x12da003c01506b6 0x84290400d8006 0x131c2d88149004e 0x5428f80070012))) (q (q (w 0xba4067829e800f 0x240f780048013 0x10bc1e1840b0b46 0x11c423c847b086e) (w 0x1c25b833f06be 0xc5c31382950006 0x140198012800b 0x9ac1c184bf000e)) (q (w 0x1605f807904da 0x2625f83130979 0x1400480650add 0x1600a84c709a6) (w 0x174417b830b003d 0x11bc2a58007000a 0x2600a84c706b6 0xc7c21186170479)))))) (q (q (q (w 0x9942d884bd0926 0x131c25b81f700da 0x1417b8003002a 0x109a002c009000e) (w 0x1ac00684bf03ee 0x740004007800a 0x1e425c85690112 0x90405a804e8003)) (q (w 0x69404f80350956 0x62c04a86370b2a 0x1092004c06b065e 0x400484bd0526) (w 0x10bc00582050192 0x104421183ef0832 0x11c423b846f08f2 0x1403581f706b6))) (w 0x540038003096e 0xa80af098a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2451806 : (runProg 5 (evenMask 217) (s2451806,get4 s2451806 0) p2451806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  intro h27 h32 h44 h46 h48 h50 h52 h58 h59 h61 h64 h89 h90 h100 h105 h114 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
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
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u29 := (R (R (R Z4063 u27 27) u91 91) u93 93)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z2117,Z3633,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,⟨Z735,Z2427,Z3873,Z735⟩,⟨(R u71 Z1152 71),Z2793,Z4164,(R u71 Z1152 71)⟩,⟨Z1763,Z3211,Z1763,Z1763⟩⟩,⟨⟨(R u1 Z383 1),(R (R Z2219 u105 105) u123 123),Z3733,(R u1 Z383 1)⟩,⟨Z902,(R (R (R u50 Z2565 50) u52 52) u58 58),Z4023,Z902⟩,⟨(R u90 (R u89 Z1298 89) 90),Z2834,(R u90 (R u89 Z1298 89) 90),(R u90 (R u89 Z1298 89) 90)⟩,⟨(R u100 Z1850 100),Z3292,(R u100 Z1850 100),(R u100 Z1850 100)⟩⟩,⟨⟨(R Z553 u44 44),(R (R Z2301 u46 46) u61 61),Z3784,(R Z553 u44 44)⟩,⟨Z1011,(R u100 Z2690 100),(R (R Z4073 u27 27) u91 91),Z1011⟩,⟨(R u32 (R u29 Z1485 29) 32),(R (R Z2880 u52 52) u64 64),(R u32 (R u29 Z1485 29) 32),(R u32 (R u29 Z1485 29) 32)⟩,⟨(R u70 Z1941 70),Z3337,(R u70 Z1941 70),(R u70 Z1941 70)⟩⟩,⟨⟨(R u70 Z674 70),(R u48 Z2383 48),Z3832,(R u70 Z674 70)⟩,⟨(R u70 Z1099 70),(R u50 Z2754 50),Z4129,(R u70 Z1099 70)⟩,⟨(R u32 Z1589 32),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u32 Z1589 32),(R u32 Z1589 32)⟩,⟨(R u71 Z2000 71),Z3412,(R u71 Z2000 71),(R u71 Z2000 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2161,Z3670,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z2433 u112 112),Z3877,(R u48 (R u32 Z755 32) 48)⟩,⟨Z1158,(R Z2805 u114 114),Z1158,Z1158⟩,⟨(R u100 (R u97 Z1775 97) 100),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u100 (R u97 Z1775 97) 100),(R u100 (R u97 Z1775 97) 100)⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R u100 Z2251 100),Z3758,(R (R Z442 u2 2) u26 26)⟩,⟨(R (R (R Z945 u67 67) u81 81) u91 91),(R (R Z2618 u52 52) u59 59),Z4031,(R (R (R Z945 u67 67) u81 81) u91 91)⟩,⟨Z1375,Z2838,Z1375,Z1375⟩,⟨(R (R Z1875 u5 5) u33 33),(R (R Z3314 u96 96) u112 112),(R (R Z1875 u5 5) u33 33),(R (R Z1875 u5 5) u33 33)⟩⟩,⟨⟨Z578,(R Z2326 u125 125),Z3801,Z578⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),(R Z2695 u114 114),Z4113,(R (R (R Z1051 u69 69) u81 81) u93 93)⟩,⟨(R u90 Z1526 90),Z2896,(R u90 Z1526 90),(R u90 Z1526 90)⟩,⟨(R u70 Z1950 70),Z3352,(R u70 Z1950 70),(R u70 Z1950 70)⟩⟩,⟨⟨(R u7 Z694 7),(R u48 Z2388 48),Z3839,(R u7 Z694 7)⟩,⟨Z1110,(R u50 Z2760 50),Z4139,Z1110⟩,⟨(R (R u32 Z1613 32) u64 64),(R (R Z3100 u122 122) u123 123),(R (R u32 Z1613 32) u64 64),(R (R u32 Z1613 32) u64 64)⟩,⟨Z2011,Z3488,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z2168 u105 105) u122 122),Z3708,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u1 Z795 1),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3881,(R u1 Z795 1)⟩,⟨(R u32 Z1178 32),Z2811,(R u32 Z1178 32),(R u32 Z1178 32)⟩,⟨(R u100 Z1833 100),Z3246,(R u100 Z1833 100),(R u100 Z1833 100)⟩⟩,⟨⟨Z474,Z2259,Z3763,Z474⟩,⟨Z953,(R Z2645 u123 123),Z4043,Z953⟩,⟨(R u90 Z1415 90),Z2845,(R u90 Z1415 90),(R u90 Z1415 90)⟩,⟨(R u97 Z1890 97),Z3318,(R u97 Z1890 97),(R u97 Z1890 97)⟩⟩,⟨⟨(R u29 Z599 29),Z2361,Z3823,(R u29 Z599 29)⟩,⟨(R u6 Z1071 6),(R Z2725 u61 61),Z4119,(R u6 Z1071 6)⟩,⟨(R u32 (R u29 Z1538 29) 32),Z2909,(R u32 (R u29 Z1538 29) 32),(R u32 (R u29 Z1538 29) 32)⟩,⟨(R u7 Z1968 7),Z3376,(R u7 Z1968 7),(R u7 Z1968 7)⟩⟩,⟨⟨(R u71 Z717 71),Z2398,Z3859,(R u71 Z717 71)⟩,⟨(R u7 Z1129 7),(R u50 Z2770 50),Z4156,(R u7 Z1129 7)⟩,⟨(R (R (R u97 Z1687 97) u105 105) u113 113),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R (R (R u97 Z1687 97) u105 105) u113 113),(R (R (R u97 Z1687 97) u105 105) u113 113)⟩,⟨(R u100 Z2049 100),Z3545,(R u100 Z2049 100),(R u100 Z2049 100)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z2191 u44 44) u59 59),Z3716,(R u71 Z313 71)⟩,⟨(R (R Z866 u2 2) u26 26),(R u57 Z2499 57),Z3886,(R (R Z866 u2 2) u26 26)⟩,⟨(R (R Z1210 u72 72) u96 96),Z2823,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,⟨(R u100 Z1846 100),(R (R Z3259 u123 123) u125 125),(R u100 Z1846 100),(R u100 Z1846 100)⟩⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),(R u100 Z2269 100),Z3778,(R (R (R Z526 u67 67) u73 73) u91 91)⟩,⟨(R Z977 u52 52),Z2680,(R (R Z4067 u27 27) u91 91),(R Z977 u52 52)⟩,⟨(R u29 Z1431 29),Z2850,(R u29 Z1431 29),(R u29 Z1431 29)⟩,⟨(R u6 Z1918 6),Z3328,(R u6 Z1918 6),(R u6 Z1918 6)⟩⟩,⟨⟨(R u6 Z650 6),Z2372,Z3828,(R u6 Z650 6)⟩,⟨(R u70 Z1086 70),(R Z2750 u125 125),Z4123,(R u70 Z1086 70)⟩,⟨(R (R (R Z1581 u91 91) u93 93) u96 96),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),(R (R (R Z1581 u91 91) u93 93) u96 96),(R (R (R Z1581 u91 91) u93 93) u96 96)⟩,⟨(R u71 Z1988 71),Z3384,(R u71 Z1988 71),(R u71 Z1988 71)⟩⟩,⟨⟨(R u71 Z727 71),Z2421,Z3863,(R u71 Z727 71)⟩,⟨(R u71 Z1144 71),Z2782,Z4160,(R u71 Z1144 71)⟩,⟨(R u100 (R u97 Z1721 97) 100),(R (R Z3205 u122 122) u125 125),(R u100 (R u97 Z1721 97) 100),(R u100 (R u97 Z1721 97) 100)⟩,⟨(R u57 Z2074 57),Z3616,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3645,Z141⟩,⟨Z739,(R Z2429 u112 112),Z3874,Z739⟩,⟨(R u71 Z1153 71),Z2794,Z4165,(R u71 Z1153 71)⟩,⟨(R (R (R Z1768 u3 3) u33 33) u36 36),Z3231,(R (R (R Z1768 u3 3) u33 33) u36 36),(R (R (R Z1768 u3 3) u33 33) u36 36)⟩⟩,⟨⟨Z421,(R (R Z2220 u105 105) u123 123),Z3735,Z421⟩,⟨Z905,(R (R Z2615 u52 52) u59 59),Z4026,Z905⟩,⟨(R u90 (R u89 Z1301 89) 90),Z2835,(R u90 (R u89 Z1301 89) 90),(R u90 (R u89 Z1301 89) 90)⟩,⟨(R u100 Z1851 100),Z3295,(R u100 Z1851 100),(R u100 Z1851 100)⟩⟩,⟨⟨Z575,Z2304,Z3786,Z575⟩,⟨(R u29 Z1013 29),Z2691,(R (R Z4074 u27 27) u91 91),(R u29 Z1013 29)⟩,⟨(R u29 Z1490 29),(R (R Z2881 u52 52) u64 64),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u70 Z1944 70),Z3339,(R u70 Z1944 70),(R u70 Z1944 70)⟩⟩,⟨⟨(R u70 Z676 70),(R u48 Z2384 48),Z3833,(R u70 Z676 70)⟩,⟨(R u70 Z1102 70),Z2755,Z4130,(R u70 Z1102 70)⟩,⟨(R (R u32 Z1609 32) u64 64),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R u32 Z1609 32) u64 64),(R (R u32 Z1609 32) u64 64)⟩,⟨(R u71 Z2002 71),Z3417,(R u71 Z2002 71),(R u71 Z2002 71)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z2164 u105 105) u122 122),Z3689,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3878,(R u48 (R u32 Z758 32) 48)⟩,⟨(R u32 Z1168 32),Z2806,(R u32 Z1168 32),(R u32 Z1168 32)⟩,⟨(R u100 Z1780 100),(R (R Z3235 u61 61) u64 64),(R u100 Z1780 100),(R u100 Z1780 100)⟩⟩,⟨⟨(R u90 Z459 90),Z2252,Z3759,(R u90 Z459 90)⟩,⟨(R (R (R Z948 u67 67) u81 81) u91 91),(R (R Z2641 u113 113) u123 123),(R (R Z4033 u27 27) u91 91),(R (R (R Z948 u67 67) u81 81) u91 91)⟩,⟨(R u32 Z1392 32),Z2839,(R u32 Z1392 32),(R u32 Z1392 32)⟩,⟨(R u97 Z1883 97),(R (R Z3315 u96 96) u112 112),(R u97 Z1883 97),(R u97 Z1883 97)⟩⟩,⟨⟨Z579,(R (R Z2327 u105 105) u125 125),Z3803,Z579⟩,⟨(R (R (R Z1055 u69 69) u81 81) u93 93),Z2700,Z4114,(R (R (R Z1055 u69 69) u81 81) u93 93)⟩,⟨Z1534,Z2902,Z1534,Z1534⟩,⟨(R u70 Z1951 70),Z3353,(R u70 Z1951 70),(R u70 Z1951 70)⟩⟩,⟨⟨(R u7 Z695 7),(R u48 Z2390 48),Z3840,(R u7 Z695 7)⟩,⟨(R u7 Z1118 7),(R u50 Z2764 50),Z4153,(R u7 Z1118 7)⟩,⟨(R u97 (R u65 Z1670 65) 97),(R (R Z3101 u122 122) u123 123),(R u97 (R u65 Z1670 65) 97),(R u97 (R u65 Z1670 65) 97)⟩,⟨(R u48 Z2019 48),Z3495,(R u48 Z2019 48),(R u48 Z2019 48)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z2169 u122 122),Z3710,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z845,(R u57 (R u50 Z2490 50) 57),Z3882,Z845⟩,⟨(R u32 Z1181 32),Z2817,(R u32 Z1181 32),(R u32 Z1181 32)⟩,⟨(R u100 Z1837 100),Z3247,(R u100 Z1837 100),(R u100 Z1837 100)⟩⟩,⟨⟨Z507,(R u100 Z2263 100),Z3764,Z507⟩,⟨Z963,(R (R Z2646 u113 113) u123 123),Z4046,Z963⟩,⟨(R u90 Z1416 90),Z2846,(R u90 Z1416 90),(R u90 Z1416 90)⟩,⟨Z1892,Z3319,Z1892,Z1892⟩⟩,⟨⟨(R (R (R Z627 u69 69) u73 73) u93 93),Z2362,Z3824,(R (R (R Z627 u69 69) u73 73) u93 93)⟩,⟨(R u6 Z1073 6),Z2729,Z4120,(R u6 Z1073 6)⟩,⟨(R u32 Z1543 32),Z2910,(R u32 Z1543 32),(R u32 Z1543 32)⟩,⟨(R u7 Z1976 7),Z3378,(R u7 Z1976 7),(R u7 Z1976 7)⟩⟩,⟨⟨(R u71 Z721 71),Z2399,Z3860,(R u71 Z721 71)⟩,⟨(R u7 Z1130 7),(R u50 Z2771 50),Z4157,(R u7 Z1130 7)⟩,⟨Z1693,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1693,Z1693⟩,⟨(R (R Z2061 u72 72) u112 112),Z3591,(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z2193 u44 44) u59 59),Z3718,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u90 Z882 90),(R u57 Z2503 57),Z4015,(R u90 Z882 90)⟩,⟨(R (R Z1213 u72 72) u96 96),Z2824,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,⟨(R u100 Z1847 100),(R (R Z3260 u123 123) u125 125),(R u100 Z1847 100),(R u100 Z1847 100)⟩⟩,⟨⟨Z528,Z2276,Z3780,Z528⟩,⟨Z985,(R u100 Z2681 100),(R (R Z4068 u27 27) u91 91),Z985⟩,⟨(R (R u29 (R Z1453 u25 25) 29) u61 61),Z2855,(R (R u29 (R Z1453 u25 25) 29) u61 61),(R (R u29 (R Z1453 u25 25) 29) u61 61)⟩,⟨(R u6 Z1921 6),Z3331,(R u6 Z1921 6),(R u6 Z1921 6)⟩⟩,⟨⟨(R u70 Z664 70),Z2374,Z3829,(R u70 Z664 70)⟩,⟨(R u70 Z1089 70),(R (R Z2751 u113 113) u125 125),Z4126,(R u70 Z1089 70)⟩,⟨(R (R (R Z1582 u91 91) u93 93) u96 96),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R Z1582 u91 91) u93 93) u96 96),(R (R (R Z1582 u91 91) u93 93) u96 96)⟩,⟨(R u71 Z1993 71),Z3385,(R u71 Z1993 71),(R u71 Z1993 71)⟩⟩,⟨⟨(R u71 Z729 71),Z2422,Z3864,(R u71 Z729 71)⟩,⟨(R u71 Z1146 71),Z2783,Z4161,(R u71 Z1146 71)⟩,⟨(R u97 Z1724 97),(R (R Z3206 u122 122) u125 125),(R u97 Z1724 97),(R u97 Z1724 97)⟩,⟨(R u57 Z2076 57),Z3617,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3651,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨(R u48 Z746 48),(R Z2430 u112 112),Z3875,(R u48 Z746 48)⟩,⟨(R u71 Z1155 71),(R Z2800 u114 114),Z4166,(R u71 Z1155 71)⟩,⟨(R u100 (R u97 Z1773 97) 100),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u100 (R u97 Z1773 97) 100),(R u100 (R u97 Z1773 97) 100)⟩⟩,⟨⟨Z425,(R Z2221 u123 123),Z3739,Z425⟩,⟨(R (R Z919 u3 3) u27 27),(R (R Z2616 u52 52) u59 59),Z4028,(R (R Z919 u3 3) u27 27)⟩,⟨(R u90 (R u89 Z1303 89) 90),Z2836,(R u90 (R u89 Z1303 89) 90),(R u90 (R u89 Z1303 89) 90)⟩,⟨Z1852,Z3301,Z1852,Z1852⟩⟩,⟨⟨Z576,(R (R Z2323 u105 105) u125 125),Z3787,Z576⟩,⟨(R u29 Z1022 29),(R u100 Z2692 100),(R (R Z4075 u27 27) u91 91),(R u29 Z1022 29)⟩,⟨(R u29 Z1491 29),Z2890,(R u29 Z1491 29),(R u29 Z1491 29)⟩,⟨(R u70 Z1946 70),Z3341,(R u70 Z1946 70),(R u70 Z1946 70)⟩⟩,⟨⟨(R u70 Z677 70),(R u48 Z2385 48),Z3835,(R u70 Z677 70)⟩,⟨(R u70 Z1103 70),(R u50 Z2758 50),Z4131,(R u70 Z1103 70)⟩,⟨(R (R u32 Z1610 32) u64 64),Z3095,(R (R u32 Z1610 32) u64 64),(R (R u32 Z1610 32) u64 64)⟩,⟨(R u71 Z2003 71),Z3420,(R u71 Z2003 71),(R u71 Z2003 71)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z2166 u105 105) u122 122),Z3696,(R u70 Z277 70)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3879,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R u32 Z1172 32),Z2807,(R u32 Z1172 32),(R u32 Z1172 32)⟩,⟨(R u97 Z1786 97),(R (R Z3237 u59 59) u61 61),(R u97 Z1786 97),(R u97 Z1786 97)⟩⟩,⟨⟨(R u90 Z463 90),(R u100 Z2257 100),Z3760,(R u90 Z463 90)⟩,⟨(R (R (R Z950 u67 67) u81 81) u91 91),(R (R Z2642 u113 113) u123 123),Z4037,(R (R (R Z950 u67 67) u81 81) u91 91)⟩,⟨(R u32 Z1393 32),Z2841,(R u32 Z1393 32),(R u32 Z1393 32)⟩,⟨Z1886,(R (R Z3316 u96 96) u112 112),Z1886,Z1886⟩⟩,⟨⟨Z580,(R (R Z2328 u105 105) u125 125),Z3806,Z580⟩,⟨(R (R (R Z1056 u69 69) u81 81) u93 93),(R Z2721 u61 61),Z4117,(R (R (R Z1056 u69 69) u81 81) u93 93)⟩,⟨(R u32 (R u29 Z1536 29) 32),Z2903,(R u32 (R u29 Z1536 29) 32),(R u32 (R u29 Z1536 29) 32)⟩,⟨Z1952,Z3372,Z1952,Z1952⟩⟩,⟨⟨(R u7 Z700 7),(R u48 Z2392 48),Z3854,(R u7 Z700 7)⟩,⟨(R u7 Z1120 7),(R u50 Z2765 50),Z4154,(R u7 Z1120 7)⟩,⟨(R u97 (R u65 Z1673 65) 97),(R (R Z3102 u122 122) u123 123),(R u97 (R u65 Z1673 65) 97),(R u97 (R u65 Z1673 65) 97)⟩,⟨(R u48 Z2025 48),Z3498,(R u48 Z2025 48),(R u48 Z2025 48)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2170,Z3712,(R u71 Z311 71)⟩,⟨(R u50 Z849 50),(R u57 (R u50 Z2493 50) 57),Z3883,(R u50 Z849 50)⟩,⟨(R Z1186 u8 8),Z2820,(R Z1186 u8 8),(R Z1186 u8 8)⟩,⟨(R u100 Z1839 100),Z3257,(R u100 Z1839 100),(R u100 Z1839 100)⟩⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),(R u100 Z2264 100),Z3775,(R (R (R Z521 u67 67) u73 73) u91 91)⟩,⟨(R Z973 u52 52),Z2678,Z4047,(R Z973 u52 52)⟩,⟨(R u90 Z1417 90),Z2847,(R u90 Z1417 90),(R u90 Z1417 90)⟩,⟨(R u97 Z1895 97),Z3320,(R u97 Z1895 97),(R u97 Z1895 97)⟩⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u93 93),Z2363,Z3826,(R (R (R Z631 u69 69) u73 73) u93 93)⟩,⟨(R u6 Z1074 6),(R (R Z2747 u113 113) u125 125),Z4121,(R u6 Z1074 6)⟩,⟨(R u32 Z1544 32),Z2911,(R u32 Z1544 32),(R u32 Z1544 32)⟩,⟨(R u7 Z1977 7),Z3380,(R u7 Z1977 7),(R u7 Z1977 7)⟩⟩,⟨⟨(R u71 Z723 71),Z2419,Z3861,(R u71 Z723 71)⟩,⟨(R u71 Z1139 71),Z2777,Z4158,(R u71 Z1139 71)⟩,⟨(R u50 Z1710 50),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u50 Z1710 50),(R u50 Z1710 50)⟩,⟨(R u57 Z2067 57),Z3613,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2214,Z3719,(R u1 Z370 1)⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),(R (R (R u50 Z2562 50) u52 52) u58 58),(R (R Z4017 u27 27) u91 91),(R (R (R Z894 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1214 u72 72) u96 96),Z2829,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,⟨(R u100 Z1848 100),(R (R Z3263 u123 123) u125 125),(R u100 Z1848 100),(R u100 Z1848 100)⟩⟩,⟨⟨(R Z550 u44 44),(R (R Z2297 u46 46) u61 61),Z3782,(R Z550 u44 44)⟩,⟨Z998,Z2682,(R (R Z4071 u27 27) u91 91),Z998⟩,⟨(R u32 (R u29 Z1483 29) 32),Z2857,(R u32 (R u29 Z1483 29) 32),(R u32 (R u29 Z1483 29) 32)⟩,⟨(R u70 Z1935 70),Z3333,(R u70 Z1935 70),(R u70 Z1935 70)⟩⟩,⟨⟨(R u70 Z667 70),(R Z2381 u112 112),Z3830,(R u70 Z667 70)⟩,⟨(R u70 Z1091 70),(R (R Z2752 u113 113) u125 125),Z4127,(R u70 Z1091 70)⟩,⟨(R (R (R Z1583 u91 91) u93 93) u96 96),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R (R Z1583 u91 91) u93 93) u96 96),(R (R (R Z1583 u91 91) u93 93) u96 96)⟩,⟨(R u71 Z1994 71),Z3388,(R u71 Z1994 71),(R u71 Z1994 71)⟩⟩,⟨⟨(R u71 Z730 71),Z2424,Z3866,(R u71 Z730 71)⟩,⟨(R u71 Z1148 71),Z2787,Z4162,(R u71 Z1148 71)⟩,⟨(R u100 Z1730 100),(R (R Z3207 u122 122) u125 125),(R u100 Z1730 100),(R u100 Z1730 100)⟩,⟨(R u57 Z2080 57),Z3619,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z2156,Z3661,(R u100 Z187 100)⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z2431 u112 112),Z3876,(R u48 (R u32 Z749 32) 48)⟩,⟨(R u71 Z1156 71),(R Z2801 u114 114),Z4167,(R u71 Z1156 71)⟩,⟨(R u100 (R u97 Z1774 97) 100),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u100 (R u97 Z1774 97) 100),(R u100 (R u97 Z1774 97) 100)⟩⟩,⟨⟨Z428,(R (R Z2222 u105 105) u123 123),Z3756,Z428⟩,⟨Z931,(R Z2617 u52 52),Z4030,Z931⟩,⟨(R (R u90 Z1321 90) u122 122),Z2837,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,⟨Z1860,(R (R Z3313 u96 96) u112 112),Z1860,Z1860⟩⟩,⟨⟨Z577,(R (R Z2325 u105 105) u125 125),Z3789,Z577⟩,⟨Z1034,(R u100 Z2693 100),(R (R Z4076 u27 27) u91 91),Z1034⟩,⟨(R u90 Z1525 90),Z2893,(R u90 Z1525 90),(R u90 Z1525 90)⟩,⟨(R u70 Z1949 70),Z3351,(R u70 Z1949 70),(R u70 Z1949 70)⟩⟩,⟨⟨(R u70 Z679 70),(R u48 Z2386 48),Z3837,(R u70 Z679 70)⟩,⟨Z1105,(R u50 Z2759 50),Z4136,Z1105⟩,⟨(R (R u32 Z1612 32) u64 64),(R (R Z3099 u122 122) u123 123),(R (R u32 Z1612 32) u64 64),(R (R u32 Z1612 32) u64 64)⟩,⟨(R u71 Z2004 71),Z3437,(R u71 Z2004 71),(R u71 Z2004 71)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z2167 u105 105) u122 122),Z3697,(R u70 Z279 70)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3880,(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨(R u32 Z1174 32),Z2808,(R u32 Z1174 32),(R u32 Z1174 32)⟩,⟨(R u100 Z1828 100),Z3245,(R u100 Z1828 100),(R u100 Z1828 100)⟩⟩,⟨⟨(R u90 Z466 90),(R u100 Z2258 100),Z3762,(R u90 Z466 90)⟩,⟨Z951,(R (R Z2644 u113 113) u123 123),Z4042,Z951⟩,⟨(R u32 Z1394 32),Z2843,(R u32 Z1394 32),(R u32 Z1394 32)⟩,⟨(R u97 Z1889 97),Z3317,(R u97 Z1889 97),(R u97 Z1889 97)⟩⟩,⟨⟨(R u29 Z590 29),Z2360,Z3811,(R u29 Z590 29)⟩,⟨(R u6 Z1069 6),(R Z2722 u61 61),Z4118,(R u6 Z1069 6)⟩,⟨(R u32 (R u29 Z1537 29) 32),Z2906,(R u32 (R u29 Z1537 29) 32),(R u32 (R u29 Z1537 29) 32)⟩,⟨(R u7 Z1967 7),Z3373,(R u7 Z1967 7),(R u7 Z1967 7)⟩⟩,⟨⟨(R u7 Z706 7),Z2394,Z3858,(R u7 Z706 7)⟩,⟨(R u7 Z1127 7),(R u50 Z2766 50),Z4155,(R u7 Z1127 7)⟩,⟨(R u97 (R u65 Z1679 65) 97),Z3158,(R u97 (R u65 Z1679 65) 97),(R u97 (R u65 Z1679 65) 97)⟩,⟨(R (R Z2034 u8 8) u36 36),Z3512,(R (R Z2034 u8 8) u36 36),(R (R Z2034 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2181,Z3713,(R u71 Z312 71)⟩,⟨(R u50 Z858 50),(R u57 (R u50 Z2497 50) 57),Z3885,(R u50 Z858 50)⟩,⟨Z1193,Z2821,Z1193,Z1193⟩,⟨(R u100 Z1841 100),(R (R Z3258 u123 123) u125 125),(R u100 Z1841 100),(R u100 Z1841 100)⟩⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z2265,Z3776,(R (R (R Z524 u67 67) u73 73) u91 91)⟩,⟨(R Z976 u52 52),(R u100 Z2679 100),(R (R Z4066 u27 27) u91 91),(R Z976 u52 52)⟩,⟨Z1421,Z2849,Z1421,Z1421⟩,⟨(R Z1902 u69 69),Z3323,(R Z1902 u69 69),(R Z1902 u69 69)⟩⟩,⟨⟨(R u6 Z647 6),Z2365,Z3827,(R u6 Z647 6)⟩,⟨(R u6 Z1077 6),(R (R Z2748 u113 113) u125 125),Z4122,(R u6 Z1077 6)⟩,⟨(R u29 Z1550 29),(R u57 Z2926 57),(R u29 Z1550 29),(R u29 Z1550 29)⟩,⟨(R u7 Z1978 7),Z3382,(R u7 Z1978 7),(R u7 Z1978 7)⟩⟩,⟨⟨(R u71 Z726 71),Z2420,Z3862,(R u71 Z726 71)⟩,⟨(R u71 Z1142 71),Z2781,Z4159,(R u71 Z1142 71)⟩,⟨(R (R (R Z1715 u2 2) u33 33) u36 36),Z3198,(R (R (R Z1715 u2 2) u33 33) u36 36),(R (R (R Z1715 u2 2) u33 33) u36 36)⟩,⟨(R u57 Z2070 57),Z3615,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z2217 u105 105) u123 123),Z3722,(R u1 Z373 1)⟩,⟨Z898,(R (R (R u50 Z2563 50) u52 52) u58 58),Z4022,Z898⟩,⟨(R (R Z1215 u72 72) u96 96),Z2833,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,⟨(R u100 Z1849 100),Z3291,(R u100 Z1849 100),(R u100 Z1849 100)⟩⟩,⟨⟨(R Z552 u44 44),(R (R Z2299 u46 46) u61 61),Z3783,(R Z552 u44 44)⟩,⟨Z1004,(R u100 Z2683 100),(R (R Z4072 u27 27) u91 91),Z1004⟩,⟨(R u32 (R u29 Z1484 29) 32),Z2859,(R u32 (R u29 Z1484 29) 32),(R u32 (R u29 Z1484 29) 32)⟩,⟨(R u70 Z1940 70),Z3335,(R u70 Z1940 70),(R u70 Z1940 70)⟩⟩,⟨⟨(R u70 Z668 70),Z2382,Z3831,(R u70 Z668 70)⟩,⟨(R u70 Z1093 70),Z2753,Z4128,(R u70 Z1093 70)⟩,⟨(R (R Z1584 u93 93) u96 96),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R Z1584 u93 93) u96 96),(R (R Z1584 u93 93) u96 96)⟩,⟨(R u71 Z1999 71),Z3390,(R u71 Z1999 71),(R u71 Z1999 71)⟩⟩,⟨⟨(R u71 Z732 71),Z2425,Z3868,(R u71 Z732 71)⟩,⟨(R u71 Z1150 71),Z2788,Z4163,(R u71 Z1150 71)⟩,⟨Z1746,(R (R Z3209 u122 122) u125 125),Z1746,Z1746⟩,⟨(R Z2086 u33 33),Z3632,(R Z2086 u33 33),(R Z2086 u33 33)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2451806 ok2451806)
