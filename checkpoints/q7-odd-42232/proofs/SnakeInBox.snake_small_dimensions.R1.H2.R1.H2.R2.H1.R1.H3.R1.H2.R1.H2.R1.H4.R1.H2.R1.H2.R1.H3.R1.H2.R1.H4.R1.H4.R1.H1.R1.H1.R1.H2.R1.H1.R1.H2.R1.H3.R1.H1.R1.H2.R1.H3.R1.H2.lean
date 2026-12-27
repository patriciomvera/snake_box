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
private def s2419830 : Store4 := (node (node (node (node (node (lf 286739) (lf 123709085556937) (lf 14630920282) (lf 286739)) (node (lf 46732801155093) (lf 1843297) (lf 14228652116) (lf 46732801155093)) (node (lf 1044931881915957384) (lf 2072811) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 68723570810909) (lf 3244363) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1220741) (lf 136904298930389) (lf 123155503644696) (lf 1220741)) (node (lf 252219172996677640) (lf 7315677253) (lf 128657088397396) (lf 252219172996677640)) (node (lf 106114751766697) (lf 17249050849) (lf 106114751766697) (lf 106114751766697)) (node (lf 140750441906336) (lf 11274616837) (lf 140750441906336) (lf 140750441906336))) (node (node (lf 1286277) (lf 68725987057755) (lf 138549740404776) (lf 1286277)) (node (lf 1318945) (lf 136904835915977) (lf 1318945) (lf 1318945)) (node (lf 270246767524986916) (lf 3195149) (lf 270246767524986916) (lf 270246767524986916)) (node (lf 112713432342723) (lf 15033475168) (lf 112713432342723) (lf 112713432342723))) (node (node (lf 663569) (lf 123709890978005) (lf 14630469686) (lf 663569)) (node (lf 3557105701) (lf 16980484301) (lf 3557105701) (lf 3557105701)) (node (lf 66524279136281) (lf 3277083) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315529805) (lf 15436144742) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 1335429) (lf 8265082710607389065360) (lf 15436226662) (lf 1335429)) (node (lf 99516071190675) (lf 6510215200) (lf 15705047146) (lf 99516071190675)) (node (lf 1417261) (lf 1925307) (lf 1417261) (lf 1417261)) (node (lf 106115557187757) (lf 3342685) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 1368199) (lf 136903762026649) (lf 138548666662936) (lf 1368199)) (node (lf 50031738707987) (lf 7248560196) (lf 128657491050586) (lf 50031738707987)) (node (lf 3691421747) (lf 17249018049) (lf 3691421747) (lf 3691421747)) (node (lf 565315) (lf 442373) (lf 565315) (lf 565315))) (node (node (lf 918828892453732484) (lf 51133398294557) (lf 109963242962996) (lf 918828892453732484)) (node (lf 123708011454621) (lf 15638012073) (lf 123708011454621) (lf 123708011454621)) (node (lf 270246767524872212) (lf 3326221) (lf 270246767524872212) (lf 270246767524872212)) (node (lf 179227241021506) (lf 15704563818) (lf 179227241021506) (lf 179227241021506))) (node (node (lf 1712273) (lf 121510733455517) (lf 16643981366) (lf 1712273)) (node (lf 774711505958748292) (lf 15906709681) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 66524279021593) (lf 3309867) (lf 66524279021593) (lf 66524279021593)) (node (lf 14027432139) (lf 11274616849) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 1597575) (lf 6174711828) (lf 16912449553) (lf 1597575)) (node (lf 117110136348821) (lf 9445746397715736690848) (lf 119860189937736) (lf 117110136348821)) (node (lf 7315365933) (lf 68726792364093) (lf 7315365933) (lf 7315365933)) (node (lf 106115557138589) (lf 3309935) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 6198790635083801870468) (lf 1117012018828214424) (lf 12886278184) (lf 6198790635083801870468)) (node (lf 1946378261) (lf 1892455) (lf 128657893703776) (lf 1946378261)) (node (lf 3959873587) (lf 3187075) (lf 3959873587) (lf 3959873587)) (node (lf 4899512387) (lf 1572869) (lf 4899512387) (lf 4899512387))) (node (node (lf 1695889) (lf 68725987057749) (lf 126455917625396) (lf 1695889)) (node (lf 11476967587) (lf 1941613) (lf 11476967587) (lf 11476967587)) (node (lf 103366241058964) (lf 3260687) (lf 103366241058964) (lf 103366241058964)) (node (lf 1044949476249731208) (lf 16912523388) (lf 1044949476249731208) (lf 1044949476249731208))) (node (node (lf 417811) (lf 139103322218701) (lf 116560715481146) (lf 417811)) (node (lf 127005338443943) (lf 140753327751344) (lf 127005338443943) (lf 127005338443943)) (node (lf 270248416591036442) (lf 3277117) (lf 270248416591036442) (lf 270248416591036442)) (node (lf 15906480325) (lf 442385) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 172037) (lf 118761551593620) (lf 102264782405656) (lf 172037)) (node (lf 450579) (lf 811075) (lf 138551887888456) (lf 450579)) (node (lf 11745452199) (lf 17249050861) (lf 11745452199) (lf 11745452199)) (node (lf 483383) (lf 139269) (lf 483383) (lf 483383))) (node (node (lf 630801) (lf 6107512858) (lf 123156577386536) (lf 630801)) (node (lf 4093878293) (lf 15571148966) (lf 138553901154406) (lf 4093878293)) (node (lf 1482805) (lf 3326211) (lf 1482805) (lf 1482805)) (node (lf 5167980613) (lf 14228168788) (lf 5167980613) (lf 5167980613))) (node (node (lf 1187857) (lf 68725718556749) (lf 12482723894) (lf 1187857)) (node (lf 2751766563) (lf 8389501005) (lf 2751766563) (lf 2751766563)) (node (lf 31339772813353) (lf 3277077) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241755211) (lf 1105974) (lf 6241755211) (lf 6241755211))) (node (node (lf 46730922074131) (lf 9298167940976811278492) (lf 128655343566906) (lf 46730922074131)) (node (lf 252227970163589128) (lf 140754200363224) (lf 252227970163589128) (lf 252227970163589128)) (node (lf 68723570860085) (lf 3227973) (lf 68723570860085) (lf 68723570860085)) (node (lf 53331750395977) (lf 13422362641) (lf 53331750395977) (lf 53331750395977))))) (node (node (node (node (lf 548883) (lf 14027432137) (lf 15033171985) (lf 548883)) (node (lf 46732801187861) (lf 6510313552) (lf 14631305306) (lf 46732801187861)) (node (lf 1044931881915941000) (lf 2072795) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 11658617006051033448476) (lf 3178833) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 1351813) (lf 123709622493337) (lf 126454038577176) (lf 1351813)) (node (lf 87971199090824) (lf 7315677221) (lf 138552693194836) (lf 87971199090824)) (node (lf 11879686313) (lf 17249050817) (lf 11879686313) (lf 11879686313)) (node (lf 1153027620096835744) (lf 11275378728) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 1679493) (lf 53332555816989) (lf 12080037940) (lf 1679493)) (node (lf 1297054836503805968) (lf 128108608430249) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 270246767524986900) (lf 3244301) (lf 270246767524986900) (lf 270246767524986900)) (node (lf 598083) (lf 15435874309) (lf 598083) (lf 598083))) (node (node (lf 1187977) (lf 123709890977997) (lf 15033172022) (lf 1187977)) (node (lf 3557138469) (lf 16980484269) (lf 3557138469) (lf 3557138469)) (node (lf 31339638497305) (lf 3178785) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241755205) (lf 15704580202) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 1597573) (lf 1744981) (lf 15704342545) (lf 1597573)) (node (lf 99516339658901) (lf 53332488618016) (lf 16644571256) (lf 99516339658901)) (node (lf 7315234859) (lf 1794235) (lf 7315234859) (lf 7315234859)) (node (lf 106115557187741) (lf 3318163) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 40134926082057) (lf 136904298930377) (lf 98967321215016) (lf 40134926082057)) (node (lf 1270046982634954770) (lf 7248560164) (lf 136354072559706) (lf 1270046982634954770)) (node (lf 3959857203) (lf 141303956119745) (lf 3959857203) (lf 3959857203)) (node (lf 614467) (lf 1089590) (lf 614467) (lf 614467))) (node (node (lf 2211856) (lf 68725718605901) (lf 116560312827956) (lf 2211856)) (node (lf 123708011454617) (lf 1925227) (lf 123708011454617) (lf 123708011454617)) (node (lf 12617949348) (lf 3162383) (lf 12617949348) (lf 12617949348)) (node (lf 1646665) (lf 16643981317) (lf 1646665) (lf 1646665))) (node (node (lf 172051) (lf 123709890928845) (lf 16912449590) (lf 172051)) (node (lf 1368103) (lf 140753327947984) (lf 1368103) (lf 1368103)) (node (lf 1531963) (lf 3178801) (lf 1531963) (lf 1531963)) (node (lf 14832738507) (lf 11275477032) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 873787397950718084) (lf 5704810516) (lf 16912621692) (lf 873787397950718084)) (node (lf 3691192339) (lf 9445746396616225063072) (lf 123158724870216) (lf 3691192339)) (node (lf 11611234469) (lf 8389492828) (lf 11611234469) (lf 11611234469)) (node (lf 139101174472885) (lf 3252619) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 7379454313395251101828) (lf 1794139) (lf 109962437656616) (lf 7379454313395251101828)) (node (lf 4093878299) (lf 843875) (lf 136354475212896) (lf 4093878299)) (node (lf 3691405347) (lf 3195139) (lf 3691405347) (lf 3691405347)) (node (lf 46734412128323) (lf 1572997) (lf 46734412128323) (lf 46734412128323))) (node (node (lf 1433759) (lf 53332555767837) (lf 128654940913716) (lf 1433759)) (node (lf 11476983971) (lf 8389501035) (lf 11476983971) (lf 11476983971)) (node (lf 103366241058964) (lf 3293455) (lf 103366241058964) (lf 103366241058964)) (node (lf 1044953874766045320) (lf 10201653272) (lf 1044953874766045320) (lf 1044953874766045320))) (node (node (lf 3422773267) (lf 139103322218653) (lf 119859250413626) (lf 3422773267)) (node (lf 127005338427555) (lf 140753059315888) (lf 127005338427555) (lf 127005338427555)) (node (lf 1548349) (lf 3277119) (lf 1548349) (lf 1548349)) (node (lf 15906611405) (lf 12482723857) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 303109) (lf 120960574849172) (lf 12886147096) (lf 303109)) (node (lf 152835740336146) (lf 811043) (lf 119860995244116) (lf 152835740336146)) (node (lf 167129056116752) (lf 139104127525053) (lf 167129056116752) (lf 167129056116752)) (node (lf 21341093942) (lf 1089553) (lf 21341093942) (lf 21341093942))) (node (node (lf 630789) (lf 1810525) (lf 126455112319016) (lf 630789)) (node (lf 6241361941) (lf 1892518) (lf 136355146301546) (lf 6241361941)) (node (lf 33538661834789) (lf 3350935) (lf 33538661834789) (lf 33538661834789)) (node (lf 5704851525) (lf 14630469637) (lf 5704851525) (lf 5704851525))) (node (node (lf 139273) (lf 68725718556701) (lf 1572918) (lf 139273)) (node (lf 3557072931) (lf 8389500973) (lf 3557072931) (lf 3557072931)) (node (lf 31339772813337) (lf 3277079) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315497035) (lf 12483354682) (lf 7315497035) (lf 7315497035))) (node (node (lf 46732801122323) (lf 9298154428528259072156) (lf 136351925076026) (lf 46732801122323)) (node (lf 252227970163572744) (lf 17181909224) (lf 252227970163572744) (lf 252227970163572744)) (node (lf 68723570860077) (lf 3227975) (lf 68723570860077) (lf 68723570860077)) (node (lf 1513254010118275088) (lf 14227767313) (lf 1513254010118275088) (lf 1513254010118275088))))) (node (node (node (node (lf 1161964990027153412) (lf 15101206733) (lf 15033573472) (lf 1161964990027153412)) (node (lf 83417800140907063963435012) (lf 6510313504) (lf 15033958496) (lf 83417800140907063963435012)) (node (lf 1342130966025822242) (lf 2072763) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 11658900734477227884572) (lf 3342673) (lf 11658900734477227884572) (lf 11658900734477227884572))) (node (node (lf 1613957) (lf 136903762026697) (lf 128653061865496) (lf 1613957)) (node (lf 972865490711117960) (lf 6644342821) (lf 123159932829786) (lf 972865490711117960)) (node (lf 12953460909) (lf 141304224555201) (lf 12953460909) (lf 12953460909)) (node (lf 140750441808032) (lf 12080021509) (lf 140750441808032) (lf 140750441808032))) (node (node (lf 1417373) (lf 51133398294605) (lf 102266661453876) (lf 1417373)) (node (lf 106113677910169) (lf 16712016073) (lf 106113677910169) (lf 106113677910169)) (node (lf 252230719546621972) (lf 3260685) (lf 252230719546621972) (lf 252230719546621972)) (node (lf 843849) (lf 15436128358) (lf 843849) (lf 843849))) (node (node (lf 1319057) (lf 123709890977949) (lf 15435874358) (lf 1319057)) (node (lf 99517145063587) (lf 876647) (lf 99517145063587) (lf 99517145063587)) (node (lf 66524279119913) (lf 3277089) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315497029) (lf 16912539772) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 1204359) (lf 51132995510293) (lf 15704662122) (lf 1204359)) (node (lf 117108525703317) (lf 9445746397716005191888) (lf 16913006716) (lf 117108525703317)) (node (lf 4094009381) (lf 138554170359994) (lf 4094009381) (lf 4094009381)) (node (lf 139101174472891) (lf 3342701) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 9740061028098951421956) (lf 123709622395033) (lf 11274731560) (lf 9740061028098951421956)) (node (lf 1270064574820999186) (lf 6577225764) (lf 138553095848026) (lf 1270064574820999186)) (node (lf 3557187619) (lf 17248821441) (lf 3557187619) (lf 3557187619)) (node (lf 811075) (lf 12482723845) (lf 811075) (lf 811075))) (node (node (lf 1302673) (lf 68725718605853) (lf 119858847760436) (lf 1302673)) (node (lf 6644129827) (lf 59930565173291) (lf 6644129827) (lf 6644129827)) (node (lf 12617949332) (lf 3211535) (lf 12617949332) (lf 12617949332)) (node (lf 43985364615176) (lf 16644087928) (lf 43985364615176) (lf 43985364615176))) (node (node (lf 1812111379) (lf 139103322218709) (lf 12886425658) (lf 1812111379)) (node (lf 96218610196643) (lf 140753327947952) (lf 96218610196643) (lf 96218610196643)) (node (lf 4094124059) (lf 3244337) (lf 4094124059) (lf 4094124059)) (node (lf 15906513101) (lf 12080021521) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 1089541) (lf 121510599237781) (lf 98966247473176) (lf 1089541)) (node (lf 204819) (lf 843875) (lf 126457259802696) (lf 204819)) (node (lf 12684992677) (lf 8389492796) (lf 12684992677) (lf 12684992677)) (node (lf 139101174472877) (lf 3187075) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 237585) (lf 6174761034) (lf 116559507521576) (lf 237585)) (node (lf 2214830101) (lf 843815) (lf 138553498501216) (lf 2214830101)) (node (lf 3959840803) (lf 3219847) (lf 3959840803) (lf 3959840803)) (node (lf 5167947843) (lf 13422862408) (lf 5167947843) (lf 5167947843))) (node (node (lf 1695919) (lf 68725987057741) (lf 136351522422836) (lf 1695919)) (node (lf 1351717) (lf 7315742797) (lf 1351717) (lf 1351717)) (node (lf 466999) (lf 3326223) (lf 466999) (lf 466999)) (node (lf 58829979607107) (lf 11275395112) (lf 58829979607107) (lf 58829979607107))) (node (node (lf 1220629) (lf 139103053717709) (lf 123157785346106) (lf 1220629)) (node (lf 783718705347707014) (lf 811059) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 33539064504365) (lf 3309887) (lf 33539064504365) (lf 33539064504365)) (node (lf 14027448523) (lf 1572881) (lf 14027448523) (lf 14027448523)))) (node (node (node (lf 565253) (lf 990910679573102740) (lf 109961363914776) (lf 565253)) (node (lf 1253401) (lf 7181459523) (lf 123159530176596) (lf 1253401)) (node (lf 106114751783081) (lf 1153060608667254972) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115489988768) (lf 10200743941) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 630829) (lf 53332555817045) (lf 128654135607336) (lf 630829)) (node (lf 6241624093) (lf 16712016103) (lf 138554169589866) (lf 6241624093)) (node (lf 33538661834773) (lf 3211529) (lf 33538661834773) (lf 33538661834773)) (node (lf 5704884293) (lf 14630821978) (lf 5704884293) (lf 5704884293))) (node (node (lf 270353) (lf 105180088500219139439820828) (lf 13422362678) (lf 270353)) (node (lf 29140078370853) (lf 13429788191944845393964) (lf 29140078370853) (lf 29140078370853)) (node (lf 66524279136309) (lf 3195163) (lf 66524279136309) (lf 66524279136309)) (node (lf 5436448837) (lf 14228185172) (lf 5436448837) (lf 5436448837))) (node (node (lf 29139004497941) (lf 123710025195727) (lf 138550948364346) (lf 29139004497941)) (node (lf 792726454291169416) (lf 17181909208) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 68723570860061) (lf 3342663) (lf 68723570860061) (lf 68723570860061)) (node (lf 1513262256791060496) (lf 14228267092) (lf 1513262256791060496) (lf 1513262256791060496))))) (node (node (node (node (lf 1204357) (lf 15101206729) (lf 15435874321) (lf 1204357)) (node (lf 83418980732527781374738436) (lf 53332488618016) (lf 15436611686) (lf 83418980732527781374738436)) (node (lf 837765199746654370) (lf 1925339) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 106115557187765) (lf 3277149) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 1122439) (lf 119311307448473) (lf 136349643374616) (lf 1122439)) (node (lf 50031738724379) (lf 7315431461) (lf 126458467762266) (lf 50031738724379)) (node (lf 12953460905) (lf 17249018081) (lf 12953460905) (lf 12953460905)) (node (lf 1153027620096835744) (lf 12080685108) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 1679533) (lf 68725718605909) (lf 12886376500) (lf 1679533)) (node (lf 106113677893785) (lf 16712016041) (lf 106113677893785) (lf 106113677893785)) (node (lf 270245118056103956) (lf 3293453) (lf 270245118056103956) (lf 270245118056103956)) (node (lf 843843) (lf 15704342533) (lf 843843) (lf 843843))) (node (node (lf 1450129) (lf 121510733455565) (lf 15704342582) (lf 1450129)) (node (lf 99517413531813) (lf 24562712678) (lf 99517413531813) (lf 99517413531813)) (node (lf 66524279119897) (lf 3244331) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315628109) (lf 10200743953) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 1335431) (lf 6174711876) (lf 16643981329) (lf 1335431)) (node (lf 117110136316053) (lf 9445746397716005126304) (lf 116561655005256) (lf 117110136316053)) (node (lf 7315234853) (lf 2072701) (lf 7315234853) (lf 7315234853)) (node (lf 106115557138605) (lf 3285391) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 110512261243017) (lf 136903761928345) (lf 102265856147496) (lf 110512261243017)) (node (lf 1286173) (lf 7248314404) (lf 126458870415456) (lf 1286173)) (node (lf 3557187603) (lf 3162371) (lf 3557187603) (lf 3557187603)) (node (lf 1613893) (lf 12483338298) (lf 1613893) (lf 1613893))) (node (node (lf 1433745) (lf 53332555767885) (lf 123157382692916) (lf 1433745)) (node (lf 11208532131) (lf 129758144315562) (lf 11208532131) (lf 11208532131)) (node (lf 12148048020) (lf 3244303) (lf 12148048020) (lf 12148048020)) (node (lf 972891882211803272) (lf 16912449541) (lf 972891882211803272) (lf 972891882211803272))) (node (node (lf 3422724115) (lf 123709890928797) (lf 109963645616186) (lf 3422724115)) (node (lf 127004935774371) (lf 129757943038128) (lf 127004935774371) (lf 127004935774371)) (node (lf 3959840795) (lf 3309873) (lf 3959840795) (lf 3959840795)) (node (lf 14832738501) (lf 12080783412) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 73733) (lf 120960776315028) (lf 10200989720) (lf 73733)) (node (lf 450585) (lf 876643) (lf 128656283091016) (lf 450585)) (node (lf 11879702695) (lf 8389361724) (lf 11879702695) (lf 11879702695)) (node (lf 139101174472861) (lf 3219847) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 368657) (lf 6174760986) (lf 119858042454056) (lf 368657)) (node (lf 4093911069) (lf 1900775) (lf 128658296356966) (lf 4093911069)) (node (lf 3959840787) (lf 3227907) (lf 3959840787) (lf 3959840787)) (node (lf 5704818755) (lf 14227767301) (lf 5704818755) (lf 5704818755))) (node (node (lf 927837191354318982) (lf 68725987057693) (lf 138550545711156) (lf 927837191354318982)) (node (lf 29139809902627) (lf 7315742765) (lf 29139809902627) (lf 29139809902627)) (node (lf 450611) (lf 3227925) (lf 450611) (lf 450611)) (node (lf 1486246156249423938) (lf 12080701492) (lf 1486246156249423938) (lf 1486246156249423938))) (node (node (lf 29138736029715) (lf 139103053717661) (lf 126456320278586) (lf 29138736029715)) (node (lf 1035923583015338118) (lf 802866) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 33539064504349) (lf 3350935) (lf 33539064504349) (lf 33539064504349)) (node (lf 1712209) (lf 1573009) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1122437) (lf 123709622493385) (lf 116558433779736) (lf 1122437)) (node (lf 2214797333) (lf 7181459491) (lf 126458065109076) (lf 2214797333)) (node (lf 12953460911) (lf 17249050873) (lf 12953460911) (lf 12953460911)) (node (lf 140750441906352) (lf 10201636888) (lf 140750441906352) (lf 140750441906352))) (node (node (lf 9887797121271134814212) (lf 53332555817037) (lf 136350717116456) (lf 9887797121271134814212)) (node (lf 10805813397) (lf 15638257833) (lf 138555109113976) (lf 10805813397)) (node (lf 29140480991253) (lf 3178765) (lf 29140480991253) (lf 29140480991253)) (node (lf 97926090784102505085681668) (lf 15033171973) (lf 97926090784102505085681668) (lf 97926090784102505085681668))) (node (node (lf 401425) (lf 105181121517887267174711324) (lf 14227767350) (lf 401425)) (node (lf 3020234789) (lf 15906726093) (lf 3020234789) (lf 3020234789)) (node (lf 66524279136297) (lf 3244315) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241787981) (lf 14630838362) (lf 6241787981) (lf 6241787981))) (node (node (lf 46731190542357) (lf 123710025195679) (lf 13423345736) (lf 46731190542357)) (node (lf 1044928033423917192) (lf 16712007896) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 68723570810925) (lf 3195211) (lf 68723570810925) (lf 68723570810925)) (node (lf 114912858317001) (lf 14630469649) (lf 114912858317001) (lf 114912858317001))))))
set_option maxRecDepth 65536 in
private def p2419830 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130622d815d088d 0xd32261c34d0095 0x140258333072e 0xcbc1ca833e898b) (w 0x132600284c7807e 0xd02197c32f0009 0xd34265c03f066a 0x1407184c6899b)) (q (w 0x133e03a8210898f 0xcd419982990009 0x134614a82aa866b 0x502269c1bb0559) (w 0x69a26ac12b02f2 0xe4c1bd44d78326 0xca417d437b869e 0x6c00c814489b3))) (q (q (w 0xab226ec12b09b7 0x7400d84df852a 0x138e0ca804889c3 0x139600e80190425) (w 0x682273c1270349 0xe5c1ae44e98326 0x13ae16282f886bb 0xeda276c2e30091)) (q (w 0xca41d844ef89ca 0xb8617084ec89e3 0x512276c0970751 0x13841e144f38252) (w 0x12c19d835489eb 0xd560c3814a8677 0x13ce00d801909e5 0x66c1a8838f06e5)))) (q (q (q (w 0x13c41e543738096 0xbf411484ee89e3 0xf2c27884ed073a 0x13ce0ae84f289e3) (w 0x53227bc127033d 0x8b414844f98326 0x65e0cb84e28523 0xb9c1a9838b0721)) (q (w 0x6ec15442e78096 0x138e16983128723 0x842197c331065d 0xcfc01f43318102) (w 0x13ee172840c867f 0x40a03ec07d0285 0x10240338063057e 0x12a204c0d509f6))) (q (q (w 0xe5c19944cd899a 0xc540b9814a8667 0x13f6169831489f7 0xaa227fc31f05f5) (w 0x140614b82d5037a 0x3540a5819307ed 0x10241f580e107de 0x104c16984fa8a07)) (q (w 0xfbc06a840d0a06 0xfae20483eb01c2 0xaa2190c3210639 0xa5c15544098372) (w 0x140e0b9814089f7 0xaaa282c1bb041d 0x3840a2450785a2 0x52607081488a13))))) (q (q (q (q (w 0x68a285c173062d 0x19426b431b8636 0xdec02544d780ce 0x14360bc831686f7) (w 0x30a18dc31b05e1 0x12c1a8838f06ca 0xfdc191831a8a1f 0xc6e034806700ca)) (q (w 0xa121a7c34f0095 0x4ac0a04511816e 0xd441c7835a8a27 0x86a04dc04b0136) (w 0xd2a1adc021004a 0xa5c25b434b872a 0x4a422c4395852a 0x9410c45158256))) (q (q (w 0xb1c17d45178042 0x9c413980488a33 0x9dc13a804884e3 0x95c288831684e7) (w 0x9de18084a084eb 0x1446196820705e5 0x146228dc3090941 0xbc051451d8652)) (q (w 0xde61c983788a3f 0x12290c30b0935 0x90429043338666 0x7b417945218626) (w 0x90424d41ed85da 0xfc1c5834685e7 0x148e05d8142868f 0x146a290c5210939)))) (q (q (q (w 0xfa28dc52105a6 0xc4c0c0817f04aa 0x60418b4521862a 0xfa293c2570a4b) (w 0xd0429082d905b6 0xedc025834d072e 0x128a1a0c52707f6 0xd3619683230a36)) (q (w 0x128a1a5c34b0095 0x61c0c6844b0682 0xd061a68127033e 0x81418a82d105e1) (w 0x62c0c484a30092 0x49c0cf8173031a 0xff41dc8341093a 0x32c1184189869a))) (q (q (w 0x3a2118c28f051a 0xa407b40e98046 0x3d601480f481ef 0x822018c0270061) (w 0x9c019406980d2 0xce00c8084804f 0x7f2042c06103f5 0x5c01641fb80c2)) (q (w 0xb600e81be802f 0x30a043c019010d 0x17c08d40c380ba 0x6fe14b82f68237) (w 0x120fec3370009 0xd1401f40058672 0xa361a1803e8413 0x12a01fc349007d)))))) (q (q (q (q (q (w 0xd4c025428f86a2 0xbc61cb837e8097 0x7f219bc39306ad 0xe3c10441fd8726) (w 0xa3e1c7828e8413 0x12025c38b0095 0xddc01f400586ee 0xa60148012807f)) (q (w 0x4a19cc3df0025 0xf54009434187b6 0xd161f080128687 0x4a1a4c3d30025) (w 0xf8c009434d87ae 0xd4e1f2801286a3 0x4a1abc3d90025 0x3402b401387ba))) (q (q (w 0x3e0078056801b 0x5a008c01100ad 0x7c018401780b6 0x9e00f80268063) (w 0xd0202bc3bd0671 0xe8c1a14339875e 0xd0e1e283448683 0xd321a2c39f0691)) (q (w 0xf241a84349874e 0xd461e88352869b 0x4a1a9c3ab06ad 0x37c26840138772) (w 0xb0616082fe86af 0xaea1bbc0e109a9 0x18c013437f8052 0x18e14b82a8804f)))) (q (q (q (w 0xe2e1ca82d30551 0x11b41c7c19908b5 0xe5e0cc84668727 0x3ea079c0f30575) (w 0x119a1dec1690056 0x6440a643c585a6 0x90425543c98122 0x5b411b43d18966)) (q (w 0x10ac0ae842c87a7 0x57c0b2844287ab 0x93c26643d587aa 0xd7426143d7850a) (w 0x5cc28940ab8156 0xf661b180c286bb 0x8dc041807b0155 0x1114239823d0422))) (q (q (w 0x2ae23a847107e6 0x83a1edc29505ed 0xf7e12783dd837a 0xa5c1f0c3010951) (w 0xf8e09584ad05ee 0x160e4800506f9 0xa6414d81bb00f6 0x13941078211052a)) (q (w 0xf9611e812b05ee 0xbdc14b83010961 0xf9425a83fd8256 0xa5c13b43e387c6) (w 0x4ac1f184a305ee 0xa5414d800484ef 0x75c16b835687c7 0x7f40028381051a))))) (q (q (q (q (w 0x2a41f182f7026a 0x6ec0de81b7014e 0x8f41078237046a 0x113c1d283ed089a) (w 0x2ac13b844b0856 0x2ae09582f68153 0x44006800f00ad 0x17414440578802)) (q (w 0xdec0e4427780c2 0x30c0b1851286af 0x58c043416d82da 0x5d40a3851300d6) (w 0x4ac121823f067e 0xa14053816c8487 0xd641b28243046e 0x29e13b828f0696))) (q (q (w 0x10f20b6c22905f9 0xc0422942438602 0x664221428f852e 0xc041e380a686cb) (w 0x90c07082970416 0xff414b83e1052e 0x6ac0fe42438156 0x4dc0b7834f0472)) (q (w 0x113414782f7026a 0x5be12183a507da 0xaac26182d50995 0x29e07080a68487) (w 0x12d422b83cf0882 0x2a4105816f095a 0x8f410840a982d6 0x5d406e814082df)))) (q (q (q (w 0x8fc0fc828281bb 0x7e614e82f682eb 0xe32147c4070999 0x141214ec2dd007e) (w 0x4ac06e42dd847a 0x132a1bdc16501bb 0xf72127c253049e 0x1ec197833f048a)) (q (w 0x51414c829b0106 0x4ac07082f706f6 0x9160b28403077e 0x77c01f838904bd) (w 0xf3c20882850512 0xe060cc846a84bf 0xaba054c0a90606 0x384289438981c2))) (q (q (w 0x90e14b8242871b 0xf76008800d0051 0x4ac0bb80830285 0xf8e07082aa87c3) (w 0x6ec15743e5852e 0xd8e1a5836287fb 0x12ea0d9c1b3041d 0x30c1eb4401852e)) (q (w 0x6ec10940c386c6 0x41a1ebc49906c7 0x4ac0a2410781a6 0x3840b1842d8102) (w 0xcd614d8334889b 0x1e419f81b30665 0x130c127821100fe 0xa5c22940798696))))))) (q (q (q (q (q (q (w 0x93e128850c8367 0x1322255c10502e1 0x12c228dc2db05b2 0x93c0bc84fd060e) (w 0x5941c645218152 0x14a616d84ca871b 0x41206ec0dd0999 0x9542944105859a)) (q (w 0x9d4261850d062a 0x103c1e582cd82f2 0x2a41bb81650797 0x14ae16d84cc8a53) (w 0xede1fd83b70599 0x8a41ce83e70599 0xedc0b1852d85fa 0x148405483770a52))) (q (q (w 0x95408784cc876f 0x143429383150a26 0x43e1d083e902f2 0x149c1d083e90a55) (w 0x5e4286831504aa 0xede05483b70743 0xe1a279c4f30751 0x108212ec25d0412)) (q (w 0x5940b184b302da 0xedc21c849d06ee 0x14321c3c5210152 0x93c24d83b78482) (w 0xd2c05a83d8849f 0x2a205ac277050a 0x91c28643d986ee 0x10e41db84368937)))) (q (q (q (w 0xe1c05483d9076f 0xbce12882f287b3 0x2a41c383d10a19 0x93c29683d902ca) (w 0xf640b183870152 0x5b424d849c849f 0x93c25284b30842 0x58c0b283870152)) (q (w 0xe1c05483b707b2 0xe1e16c84cc849f 0x34008800f0691 0x7a403443b787de) (w 0xf4616d831480d3 0x130c26583d982f6 0x5ec0f084cc87df 0x108618b83130506))) (q (q (w 0x9d4210825507dd 0x2a41f683a5089e 0xc8c24540a9849e 0xf860b283e0849f) (w 0xdec1f084dd0185 0x93c25f43e182ca 0xf8613b83e1049f 0xfb625183230901)) (q (w 0x10c21f0c0a907c2 0x10de22083ef8646 0x1e21f0c0a907c2 0xdec26e814501ae) (w 0x1e604081630256 0x35e030805d0515 0x1f6095817700f9 0xfb412780d700f1))))) (q (q (q (q (w 0x1e605483e1086e 0xdec26e82770185 0x30e129824f02ca 0xfb206bc1770a45) (w 0x11341f640c38186 0x2a403c84370186 0xc0c12284a480f3 0x12d4259849d0872)) (q (w 0x384121407980f2 0x35e09580d68187 0x50a0b1c32308b5 0x4ac0bb80d7016a) (w 0xa641598356816b 0x35e13b812b05ee 0x29a0a1c3230905 0x2a4181814309ba))) (q (q (w 0x29e0b280790416 0x37411f850f0509 0xfba06ec165016a 0x12f2053c0a9014e) (w 0xf3c20883070186 0x11041bd816500fa 0x35c0ba84cc8187 0xdec03e80c3095a)) (q (w 0x11040b283cf0822 0x143c12f40c3814e 0x594208837b016a 0xf3c22080c301ba) (w 0x1e410580a70822 0x8e203cc0a9049e 0x1212053c23703b2 0x1e425a80a90646)))) (q (q (q (w 0x1e4087837700f3 0x1e40b283a0816b 0xe3421c40b5816a 0x2d603c8179016a) (w 0x2d403c83cb0965 0x2d6054831f00f3 0x30e03c83290151 0xb0205ac0b5091a)) (q (w 0xfd416640d7845e 0x2d605a80c30762 0x1212061c0cd0209 0x2a403c80b50652) (w 0xb61bc802c80f3 0xc5a054c07906c9 0x33612b80b582fa 0x3ea06ec2bd05fd))) (q (q (w 0x32c0d040fb8236 0xcac11582fc820b 0x50e11082fc821f 0xbda0bac08106c5) (w 0x4120ecc4c3066a 0x32c0524105865a 0x8fe1028292814b 0x9601080250439)) (q (w 0x87614d812d05ed 0x131a121c17f07a1 0xbd40a0424581b6 0x94e0e384c4849f) (w 0x13ea12fc08f0299 0x304142428b81c6 0x1322159c23d0183 0x145a160c1bd036e)))))) (q (q (q (q (q (w 0xa6c19742218442 0x49c08142cd8532 0x6921abc01f0046 0xa8410743778196) (w 0x8340a242a185ee 0xde61508312841b 0x8ec128835b0025 0xe860058009000e)) (q (w 0x8421d8c1790629 0x60a1e5c0bd0172 0xeaa0c1c20906e2 0x2921d7c3af0332) (w 0x4a052c021003e 0x8241b84025804a 0xc141a84185830a 0x2c004800706a3))) (q (q (w 0xf6c1a14371875e 0xc4c16882ed057e 0x4a40058009000e 0x149c0bf838687a3) (w 0xe6c00a83170626 0xf0419683d0870f 0xdc41d58127070e 0xf461648356870f)) (q (w 0x921d0c3a10781 0x1c052834502ea 0xed411d800b0012 0x25c1a2402587a2) (w 0x2c00480070446 0xe7c06580a2814b 0x7c05283b902ea 0x941e883b50042)))) (q (q (q (w 0xcba00fc3870756 0xbdc10e82990126 0xe82012c129002a 0x7e1b88387003e) (w 0xf8c14b83090699 0x2c00480070622 0x57407081290282 0xa8403580868127)) (q (w 0xb641468337028a 0x5040c0839b0626 0x57412180150252 0xc4a049c0e10126) (w 0xb641c480a583c6 0xcfc012809282eb 0x90c0a0818102ea 0x574094839b002a))) (q (q (w 0x24003835101c2 0x1c00f83410016 0xebc1d5800b0012 0xe9c0c38150803f) (w 0xebc0108023003e 0x56c0948508803f 0xb1c1ab40218102 0xd2401080258746)) (q (w 0xebc00f83cd06aa 0x24003800b0046 0xca427540218756 0x146a0a8c22f0127) (w 0xa6c14c808300f6 0x38426983630712 0x940dd839b002a 0x841cf8151076a))))) (q (q (q (q (w 0x7c1e683550692 0x1c0058023075e 0x94410740158012 0x10c18582788043) (w 0xd6c18782210082 0x7c1e680150026 0x24003800b075e 0x2400383af06a2)) (q (w 0x842003c3b30016 0x91c18b4009848e 0x4e12683168017 0x50a00ac22b05f1) (w 0x364264401f8656 0x6dc122402381be 0x1c0244025837a 0x10e00381968083))) (q (q (w 0x9c2024c00705c1 0x1c1394143800e 0x5d6003837e82b7 0xf72014c0070051) (w 0x6c1574007800e 0xcb41494197803a 0xb6420441bd840e 0x8ae15182f68443)) (q (w 0xbb2117c2e508f1 0xbd40a24245824e 0x23c10b4271855a 0x28603a80a084e7) (w 0xc4a13cc2470625 0xb4c15542a185b2 0xb8612d8316858f 0x19c032832d0349)))) (q (q (q (w 0x1641b941a587ee 0xc4612084e285f3 0xaac0b980d50295 0xcde169829709fa) (w 0x135a1a0c3230639 0xc6c1a043198632 0xfdc18c83f70326 0x19c032819c8633)) (q (w 0x104c18b817307ee 0xfac15540658632 0x104c20682d3052e 0x90402b83070632) (w 0x104c0d2840500ca 0x13402780510632 0xa5414b82e680af 0xbe202cc05905ee))) (q (q (w 0xedc02c81570256 0x144027804d00ae 0x13e06880e8809b 0x1a028c08f029d) (w 0x3c0ba4007801e 0x15e026800d0022 0x3c00680110685 0x4640834059809a)) (q (w 0x19e08580c280cb 0xa3a002c1ab0009 0x17428740c38786 0x9600d802481a3) (w 0xa2a011c01b0045 0xb2c1c540e985ae 0x1e609c8078820f 0x402003c04d000d)))))))) (q (q (q (q (q (q (q (w 0xbc081410b805e 0x127412384a48233 0xa54154419d85e6 0x6ae070842e834b) (w 0xa2e22281310885 0x1112077c0ef01fd 0x7d403440a98152 0x3fe09281a680d3)) (q (w 0x110a0fac32d0489 0xb24085424582c2 0xa3e17284528217 0x134135826f0081) (w 0xbce045814c84df 0x102163c297058d 0x99e026826904ce 0x102134c1110305))) (q (q (w 0x1340184041809a 0x10e02680428063 0x50a024c04d0091 0x1340ad4143809a) (w 0x46026801082b7 0x3a006c04d0019 0x234020400f809a 0x6440c78040809b)) (q (w 0x88c1378216811b 0x7ee0fd81cc85f3 0x54a07ec11d01f9 0x4dc17b415381ce) (w 0xa4610382908633 0xbca077c0e501dd 0x40218dc041011a 0x8fa1a0c127057e)))) (q (q (q (w 0xa5c156423f865a 0xd16260848a8687 0xd2625e82e50971 0x11421a8c2d307c9) (w 0x6ac222428f851e 0xd5e04b84188357 0x11da1adc4ed0739 0x2340a6422f845e)) (q (w 0x11ec286845486e3 0xe1e0e2847686ff 0x115a1c5c4e30911 0xe0423e439b81c2) (w 0xe760cc845e8703 0x1262145c5150515 0x5c21cfc4b9038a 0x664232417182f2))) (q (q (w 0x59c20b43a188ee 0xd5c22c43a382ba 0x15c0798174874f 0x3ce13b840280af) (w 0xe920bac1c5091d 0xb9424343ab89b6 0x88c13943af8912 0xed61cb84788767)) (q (w 0x97a1dbc2510941 0xcb411843b9830e 0xe6e1cd84408463 0x11e21e0c0970835) (w 0xa5c25e43cd85a6 0xf76172848887a3 0xf8603183890879 0x18e1f0806308a5))))) (q (q (q (q (w 0x117a1dbc3b70961 0x46a1f0c46304a2 0x10521b5c34b06d6 0xc721f2c16502d2) (w 0x32c148418d831a 0xc0c25c4291865a 0x78c05e84cc87d7 0x41c27184fd01be)) (q (w 0xfac1e18407058e 0xc5a083c2e50876 0x66a1e5c25b0796 0x12c1298375026a) (w 0xf1c17b807102ae 0x44c027404b8816 0x12dc1ca804a809f 0x1c612a82a08097))) (q (q (w 0xb82025c1070095 0x2940d241078302 0x79c15440a585b2 0x12e183804a8227) (w 0x21205ac25b0169 0x66e14481818706 0x69a042c0850505 0x5c0e642a18196)) (q (w 0x736121833e802f 0xc5209fc13f0425 0xb6c15582e1821a 0xfae172849686eb) (w 0xc2c1728397045d 0x5f4266422f860e 0x11dc110837509fa 0x101c1e18495096e)))) (q (q (q (w 0xc1c1858395045e 0xc1c1a4804b0592 0x11d4095844e8097 0x5e19e80168443) (w 0xc72025c3030095 0xcba117c2e3032a 0x89c13942e38632 0x69c063804884e7)) (q (w 0x3f218cc323063a 0x4ec17b40ed81da 0x4ee1db84bc81fb 0x101c19ec1c507f1) (w 0xf0e14a8450876f 0x1152089c1e30225 0x814046415982b2 0xfb61ce8470840b))) (q (q (w 0x5321f7c1c508dd 0x12c26c43f7899e 0xfe4183838a87f3 0xe2c12884808717) (w 0x12141fc848d07f2 0xc9c17d438b87f2 0x12e1c5804b064f 0xbda00ac32b0029)) (q (w 0xc0c025432b872a 0xe2e03684aa8097 0x5c2117c323045d 0x17c1b541718256) (w 0x9de13b842086d7 0x1e20c8c19105e5 0x20c10842f38502 0x101616282fa87f3)))))) (q (q (q (q (q (w 0xfba0a8c15107dd 0x1122087c46d021e 0x71422e43ef838a 0xbfe16282fe880f) (w 0xf1e1e3840b0999 0x116a05fc0bf034d 0xfac24a43c18782 0xb1c1fe849687d7)) (q (w 0x6ec070843287fb 0x115c1f184408813 0x48c07381028817 0x78c0ee82828207) (w 0xe8c12284148247 0xa1404f80d083bb 0x91612882750422 0xcba206c12905ed))) (q (q (w 0x1032209c33f0132 0x33c07b4421852e 0x3c1a640cf8232 0x13f207bc011001a) (w 0x3f6163829701fa 0x54e04681530081 0x4020ffc1ff03a1 0x52a078c0f1023a)) (q (w 0x7bc1b8434d8326 0x7be047821904e6 0x39607280ed001d 0x39e07381210231) (w 0x42c0e881c10051 0x10401781270406 0x394014c02f0206 0x742072c2c9005e)))) (q (q (q (w 0xb2410182ef03e2 0x2240068153023a 0x402072c02f01ca 0xb24093802f019e) (w 0x147a029c053019f 0x33a045c08b018e 0x22c02980e500aa 0x12b411e828480a7)) (q (w 0xb0c07340558946 0x7c417740c780a6 0xa2067c20303fe 0x1c06280a30112) (w 0x1040938341019e 0xb0c07880ef018e 0x1e017808b00a6 0xdf404d80030391))) (q (q (w 0xa7c17b40038676 0x12d411e84a28053 0x1222029c19d095a 0x2cc13440898612) (w 0x22e189831703b6 0x31624682470901 0xf5a063c1bb0931 0xb4c25440cf8012)) (q (w 0xf1423540e5895a 0x3b615e832681cf 0x3be15e84d90725 0xaf426c809d0781) (w 0x860dd802081e3 0x106c24080d708fe 0xc1415e84d9091a 0x136424280f101de))))) (q (q (q (q (w 0x12c206bc0ed057a 0x136424640ef8612 0x124048814c81e3 0x40618f831d0123) (w 0x136406b82290781 0x11aa06bc0dd057a 0x9dc04540dd87c2 0x11c2045c235046e)) (q (w 0x1bc1bc41038612 0x4f416682f680df 0x8241ac806f0066 0x44405c81e5067e) (w 0xce0058313041e 0x24a037c207039d 0xb242884093844a 0xb240e9410b824e))) (q (q (w 0x3441424119840e 0xb9418480f6823b 0xce40cc835281ef 0x44007800d01ee) (w 0x3c02b8058801f 0x612006c00d0022 0x5140a080b90222 0xccc0d48212801f)) (q (w 0x15e13382728023 0xbe116802f0231 0xc2416780650571 0x11c16f82ef03d2) (w 0x118c0cc847480b3 0x2e610e81fc80cb 0x3de19981b50995 0x12417480bf0299)))) (q (q (q (w 0xc9418e40bf8326 0x9b419041198326 0x32c11682928243 0x1240a18118827b) (w 0x64c0d38191024a 0x3fa0a0c0cb0646 0x69a07fc143032a 0xbb20a1c0cb065a)) (q (w 0x4ac2154117822e 0xc041954153885e 0x61627f82bd0252 0x64c0a682150201) (w 0x714243410185fa 0x54a0c8c4ff057a 0x64423f4195860a 0x133a0c8c4ff058a))) (q (q (w 0x2fc18e814d0476 0x13fc0c8831f0326 0x2fc14582f6817f 0xc1418082bd072a) (w 0x25c20e40bf89fe 0x13fc16281c5029b 0x64627f82c5080e 0x644228818508c9)) (q (w 0x4020c2c4ff057a 0x71423f4101863e 0x127c0808486833b 0x13fc15e81850322) (w 0x5b424f4101817e 0x2fc27f82bd063e 0xc7c0b641858202 0x2fc27f82c502ea))))))) (q (q (q (q (q (q (w 0xbfa05fc1850202 0x29c0eb4101844a 0x36c07b40a78472 0x36e19a82ab0552) (w 0x3de097807b0289 0x1332019c0330011 0x7941894175814a 0x8420c2c259041e)) (q (w 0x8da0c8c25b00fe 0x54423640b38166 0xcc4045415188ee 0xfcc05f847d04ea) (w 0x43c23a823d075a 0x11cc0a884710832 0x1012045c4770096 0xc1c239410f8652))) (q (q (w 0x11bc049839282a3 0x11e2045c08b070e 0x1364236415182a2 0x832045c08b057a) (w 0xcb427341a9854a 0xe2400b41b58196 0xf40f381df01b6 0xf609881be802f)) (q (w 0x6f206dc0d7073d 0xb6c1e341c1845a 0x4cc01441c985a6 0x4ce092826e8053) (w 0xf32019c2470065 0x2cc18b41cf8616 0x39416c81c9049a 0x6640e740b3861e)))) (q (q (q (w 0x2ce059830f01ce 0x5b2072c24d0a49 0x41c540e78652 0x3541a64001810e) (w 0x5b604a84c4810f 0xa6c0e4c13505ed 0x11c022827a839f 0x47c1968376808b)) (q (w 0xe6414c80b8808f 0x5c205cc12b05ee 0xd7c1b380ad00ce 0xbdc1d880350172) (w 0xa8c0a340678256 0xec417b806700f6 0x14340958179048e 0xbdc15183b080cf))) (q (q (w 0xfc205cc12b09aa 0x1e205cc0b902ba 0x103c194801f0a32 0xfd403383fb0172) (w 0xec4095822a803f 0x41c03d80ac80cf 0xda400084ab048e 0x8241a3836106b2)) (q (w 0x7c0958243043a 0x2ec1d881e70032 0x5e40a38179062e 0x4ac1d880b30596) (w 0x1dc16681cc8003 0x6400f82f70002 0xc5c05d83b103ce 0x60958179028e))))) (q (q (q (q (w 0x118c22d81b50745 0x7e09c83d502ba 0x6f2000c0670001 0x3ac15d4067843e) (w 0x1de02f805b01f2 0xaf4207815f07e1 0x30a03bc2b700ee 0xd401c8077067a)) (q (w 0xa242014079806e 0x1841628015015b 0x561fa807900ba 0x17c02d82b501f1) (w 0xd401c80770186 0x142c0d0405f806e 0x32c0de823b065a 0xc0420883b7045a))) (q (q (w 0x5a41f3807707ea 0x5600a840f00be 0xe403b82e50185 0x541e38037006a) (w 0x5601b80350072 0x2b202fc0ff0379 0x5602e8061002a 0x5841f381b507e9)) (q (w 0x3cc00a83e907e2 0x1de135823e80c3 0xc2403cc19907e5 0x1e41f840ad87e2) (w 0x86c05083e680f3 0xcb415081af07f6 0xaa413c81730476 0x2cc27e84e30806)))) (q (q (q (w 0xc141ff84110622 0x1e41fa81270616 0x17405683c7052e 0x18400a83e900b6) (w 0xd601b8039006a 0x541f4851d07e9 0x76200ac035081e 0xd600a809902ae)) (q (w 0x70201bc22703dd 0xc9402f40398196 0x63c17c405b8196 0x16a02ec08f04be) (w 0x5bc231805b845a 0x13e412f807508be 0x17e0c9830308c2 0x97c231824508bd))) (q (q (w 0xc5c0b9805f08d6 0x372030c05f08d6 0x17c030823b04e6 0x18411d803880c3) (w 0xea40c284cc80c3 0x5f422f83130222 0x97c1b98015062e 0x11ac030831702e6)) (q (w 0x3202fc01500be 0xa4413e827f008e 0x6f4022831a808f 0x23412f80470196) (w 0x61c0d04045845a 0x84425140618196 0x13c0a78075062e 0x4140b9830d059e)))))) (q (q (q (q (q (w 0x8ec023800700c2 0x4f40f581f304d6 0xcb402d80450402 0x11e13a811c808b) (w 0x127425283bf0065 0x342027c015008e 0x8dc0b780550162 0x13c25684a3096a)) (q (w 0xacc23a404f80a6 0xc14274847308e2 0x27402783230332 0xde022805f006e) (w 0x11c251404f8606 0x139401a4055893a 0x2640fe405580aa 0xbdc272829f069e))) (q (q (w 0x3440cd405b802a 0x128c12b82550696 0x55c0fc805b093a 0x13c18380550276) (w 0x11402f809d0396 0x97a022c015006e 0xdc0228057031e 0x1160598312806f)) (q (w 0xa32027c015067d 0x5401f4055802a 0x15e00a8346807f 0xd3a02dc0150695) (w 0x54261405f802a 0x1e600a84cc80c3 0x94a046c01504b9 0x540124099802a)))) (q (q (q (w 0x8e00a8022804b 0x9a2050c01505cd 0x540c140ad802a 0x2e600a829c8163) (w 0x104a04dc0150135 0x5400740bb802a 0x34600a82c0801f 0x5d2001c0150005)) (q (w 0x541b940dd802a 0x3ce00a816c81d7 0x5a019c0150065 0xcbc0274015802a) (w 0x17e0fe805e802f 0x11a2023c241008d 0x3e61ea843f02b2 0x12ec229815d08cd))) (q (q (w 0x4ee05e808c823b 0xc740ad8125033d 0xca4241413d8092 0x71424882c505f6) (w 0xd20a3c0d7094e 0x5cc0a4414f8776 0x55e0b285088293 0x5e03d8083002d)) (q (w 0xe120acc30908f9 0x16c0c0403f807e 0x128c029850482b7 0x36c16280f080a7) (w 0x12ba078c0bf01b7 0x57624980d7038a 0x5760ae810f0909 0x9440afc3090089))))) (q (q (q (q (w 0x5861c7808b02ba 0x34c1674169821e 0xbac08b806901ea 0x114168851d0572) (w 0x1a619482bd0626 0x1a2069c50508b9 0x5740b0816904a2 0xc2428283ea80d3)) (q (w 0x5740cc808b04a2 0x574128806901a6 0xf4c045406982d2 0x9e4059800b0612) (w 0x3b40258147048e 0x1204005c20b00d2 0x1a60ce84868097 0x1dc117804d042d))) (q (q (w 0x136065826d0446 0x2b203bc32301fd 0xc4c18b827703c2 0x11aa069c2750506) (w 0x3b622f800b017e 0x119207ac00b01e1 0x116a07fc0d7038a 0x3b407f845d0126)) (q (w 0x3fe0c2807881db 0x3fa08bc1270285 0x53c23040ff8796 0x1ae0358332828f) (w 0x84a0a7c12f03f9 0x22c23d415d854a 0x58618581468117 0x35c243830907b9)))) (q (q (q (w 0xe5405982aa82d3 0x35c184835501aa 0xfba0b6c0bf01b6 0x5b4228844b0126) (w 0x36c00580d702d2 0xe542064093817e 0x35c049830901da 0x2fe04b80ec8127)) (q (w 0x51a0b4c307028d 0x12c06d416d8606 0x40406b80688097 0x1a4180804a80d3) (w 0x12c06b83ae8097 0x4040a680ec8097 0x12a034c04b01ce 0x3d424740db821e))) (q (q (w 0xfb2034c06901b6 0x2e04980f10016 0x108a034c1c500d1 0x35c0738069017e) (w 0x342005c04b0016 0x12e107821100fe 0x1a614c829b0175 0x24e22b8241089d)) (q (w 0x109a05dc3090115 0x2c22a40bf8016 0x36e00584be81af 0x12ea073c00b08d1) (w 0x2c21f40ed8016 0x3d6005837e81e3 0x1002080c00b0461 0x2c07c410f8016))))))))) (q (q (q (q (q (q (q (w 0x536005834481f3 0x1112005c00b0239 0xf54078411d8612 0x5c627984f081e3) (w 0x3ca068c01d01a1 0x6400b40f389da 0x14e1198052802f 0x51a00ac1e30029)) (q (w 0x98c0a3417584c2 0x606132814682f3 0x51a0c1c27d028d 0xbd40d4414784fe) (w 0x5601d8014831f 0xee000816108d9 0x6320cdc3050115 0x604020418d8646))) (q (q (w 0x724171417982f2 0x4e40b280f08303 0x1164120816082cb 0x5cc2218001062e) (w 0x110c00f819d88d6 0x7b4021419f81ce 0x3e4093819f02c6 0xb940054043829a)) (q (w 0x7c0ce84650602 0x110c07c8043057e 0xc2422c400b81ce 0xc8c2358001008a) (w 0x3e40938443034e 0x8ec060800b029a 0x3e4093814308c6 0x39c0ee800b029a)))) (q (q (q (w 0x40b08458803f 0x110c00f831908d6 0x2c0a680f9024e 0x11ac02380e703ba) (w 0x50c231801f0632 0x77400580f9024e 0x534073844302ce 0x7e0cc80b08017)) (q (w 0xdda005c1550015 0x482021c0390266 0xc141c940478122 0x3060a982f68123) (w 0x3207cc12d029d 0x73c035400d828e 0x29a035c1c306c6 0x264030807305e2))) (q (q (w 0x116c210844680e7 0xa5c25040a78912 0xfe03f803e8243 0xaac15480af0049) (w 0xfe2012c2d10092 0xd7418e407f8492 0x342057c20f0476 0x4bc07482ad00fe)) (q (w 0x38414b81bf025a 0x34409f82ac80ff 0x5c41d240e9825e 0x6c13883a48267) (w 0xaaa00cc01d0032 0x27c144401b81be 0x1ac04d801102b6 0x1840758137026a))))) (q (q (q (q (w 0x212008c2f707be 0x6a035c23d05ba 0x1200dc29705ae 0x8d409b81bb0132) (w 0xa5c17b81cf041e 0x5c0ae8144800b 0x26e281831c810b 0x46204fc2d1054e)) (q (w 0x52c11d80d50a0e 0x356048819307ee 0x11a06fc3e501e1 0x13da023c0910326) (w 0x3c604883230326 0xa2c18081bf0769 0x66a078c30501e2 0x2ae06b810f0156))) (q (q (w 0x43e2588221037d 0x15c015836f01f5 0xc8c1e4813c80af 0x3a07dc0910326) (w 0x75402f41238246 0x8dc11a802900da 0xa611e816f01d6 0xa5c1a181230555)) (q (w 0xbcc1da81330356 0xa2c00580f1061e 0xc04078810f0152 0xe0c035405f860a) (w 0x118c22f83df00b6 0x12c401e847480b7 0xfb41d68028807b 0x16c01e8199076a)))) (q (q (q (w 0xa6182830102da 0xa601480fb00bd 0x46c00780f906d9 0xaac1de81b90362) (w 0x1fc07082ad091e 0x3e00d8297061e 0xf620f807f0829 0x123c03e81b900ad)) (q (w 0x38403f800f055a 0x84a007c01b052e 0x6ec01581fb007e 0x3c22584490a02) (w 0x3c406f801b0032 0x7e40168054801f 0x11c416a812b00fa 0x38403f82ad0556))) (q (q (w 0x1e2015c01b052e 0x73c09b804b0492 0x112c2228501037e 0x72c00d80190056) (w 0x37c0148281001e 0x3e01e830501e2 0x11e421280e10859 0xc1400784a108a6)) (q (w 0xbda007c0f101be 0x3c21e8297032a 0x924011400f81e2 0x6ec269820f0386) (w 0x6fc01c81370892 0x112c222850100ee 0x6614b80910196 0x11c40958077013d)))))) (q (q (q (q (q (w 0x38403f82ad0556 0x24406583250032 0x3c0058029052e 0x2bc16880628033) (w 0x1dc01c84970376 0x114c23c816501c2 0xc9407880190942 0xa4048800f0196)) (q (w 0x940c64019860a 0x1dc17b80c1025e 0x10f42158435052e 0x24400780cb0032) (w 0x2ac0b6802901e2 0x66192809a801f 0x1112007c301001d 0x62011c30506ca))) (q (q (w 0x66070809104da 0x125c1de837b06d5 0x32403381bf084a 0x9b409580190092) (w 0x244014804d0602 0x1d40a4401981c2 0x6bc168821b063a 0x11e414b82ad0556)) (q (w 0x9b418283010032 0x3840488029064a 0x244014804d01be 0x54c0df401981e2) (w 0xc041828019087a 0x2ac01180f1001e 0x21c155400f8602 0xe5a00cc09105ea)))) (q (q (q (w 0xc0400c8023837e 0x3c048811905a2 0xa5c06a40198052 0xc1400c847908e2) (w 0x66014800f0602 0x4c422f800508cd 0x8ec1d3835b0046 0xc140b683010032)) (q (w 0xa400780910282 0x16014800f008e 0x3e05f809701cd 0x644096812f01a1) (w 0x14246401985ee 0x105404b84428047 0x11ac1e8840c804b 0x62015c0050053))) (q (q (w 0x660408213031e 0x642128421082d 0x2c18a817f008a 0x29a00cc02b0166) (w 0x10d41d884710312 0x48425182d307c6 0x1401280190942 0xe9401a84428033)) (q (w 0x11040858498804b 0x4a4002815706c6 0x123400284290102 0x5a2015c00508d6) (w 0x1a420640098012 0x22016c417030a 0x41c121802d0102 0x9400c802b0266))))) (q (q (q (q (w 0x107c04b845e8013 0x62c0d140098012 0x26004800e8033 0x115c05981b30721) (w 0x40c250400f800a 0x5a2012c0fd0002 0xe4223402b8066 0x3c02284490476)) (q (w 0x3e004800508ae 0x10c2014c0050052 0x8ec01c848906a2 0xb6004802f008a) (w 0x2cc1fe840900c5 0x5cc08b80a6805f 0xb401780b3062a 0x3e014800f0012))) (q (q (w 0x24014c09d0055 0x1422b83a5001e 0x3dc19a80608057 0x4a41e7839b05ee) (w 0x42c246402d800a 0xac005846b005a 0x444157402d800a 0x5400b80e3049e)) (q (w 0x84c14c808300f6 0x31c107821d05ee 0x11ac094802d0932 0xac0058009013a) (w 0x13940144015800a 0x2600a800f0012 0x3e25180250895 0x1342004c0050012)))) (q (q (q (w 0x5606e82db05c2 0x90c08380e905ed 0x942514017843a 0x39406e4025800a) (w 0x9422540298486 0x141228456804b 0x4425a402b889e 0x139409482f5002e)) (q (w 0x240158011800a 0xa640c28084805b 0x6b40798002805f 0x72c10e82f7006a) (w 0x241d582b10056 0xa6c0174003805a 0x441ed402d85ee 0x5a008c0050972))) (q (q (w 0x5e121802d05ea 0x2401580030022 0x1122001c00b004a 0x1422b844f0042) (w 0x141e780348023 0x5c010c00508d6 0x2c00480030022 0x1112001c005001e)) (q (w 0x6c03c400982c2 0x434046400b8142 0x3e05e82ab0226 0x282008c1610151) (w 0x1422b82d30562 0x92c126800a802f 0x115c15880170626 0x2e002842b074a))))))) (q (q (q (q (q (q (w 0x115c00bc1690165 0x5a40d9401b800a 0xc1058281001e 0x115c18a8313074a) (w 0x6c008800f800a 0x2dc056400b8016 0x24c18b8199050e 0xbbc0fb81f5089e)) (q (w 0xe9422b82d105b2 0x2c09382bf0886 0x32400c4011800a 0x111422980590082) (w 0x42408683d9058e 0x9341968315003e 0x115c18980930496 0x49c0088005074a))) (q (q (w 0x111c00582bf0886 0x7c1ec80088017 0x2f4007844f04aa 0x115c00d8313062a) (w 0x2c0028443074a 0x2e16980a08013 0x65c125824300f1 0x282007c313049a)) (q (w 0x2409482b1037e 0x282008c00508d6 0x4400482b101fa 0x460bb838c8013) (w 0x2e200cc0050691 0x141e7801106f6 0x137c0f2845702b2 0xb2c25c84410736)))) (q (q (q (w 0xa542058019000a 0x4600280090972 0x10f200dc009051d 0x2cc1ca83e301fa) (w 0x6e00880090036 0x10a00fc1370131 0x7c17b4025865a 0x1ba00fc0d9074a)) (q (w 0xfbc10f80250062 0x10ac00f84df035e 0x11441e18003088e 0x7e00d811d0012) (w 0x2e0b4800b001d 0x2c27a802902d1 0x4400d801f0012 0x14085839e8017))) (q (q (w 0x3e004800b0046 0x2422880fd096d 0xa41474011801e 0x44c18a810d0276) (w 0x4418984f509a2 0xe5414080030416 0xe00780b30012 0xc008c2cb0141)) (q (w 0x7e1ec80dc8037 0x4e00f817d0025 0x5a4014810b07dd 0x2c007800909ea) (w 0x222001c01b0006 0x4c223846d01fa 0x2c01d84468017 0x24001801b09ea))))) (q (q (q (q (w 0xf3c04c4003801e 0xbdc10e812f000a 0x2422b84b9052a 0x90c061400b800a) (w 0x1144257827500e2 0x3e00580090006 0x33412b815f0889 0x2427a800b002a)) (q (w 0x56001844f001e 0x407e80ef08e9 0x6c29380dc8037 0xdd400484f50006) (w 0x2c0078015052a 0x6000808a8007 0x1262004c00508f9 0x1425c400b800a))) (q (q (w 0x5600284a2801f 0xf3a00dc00501b5 0x141c0401f800a 0xa600280ce804b) (w 0x14a015c0050189 0x3d400d4005800a 0x35c0b08000805b 0x1e2000c0030036)) (q (w 0x6c278802d049a 0xb6c16c80010612 0x6a000c0030036 0x35c00080bb0762) (w 0x3f407640018006 0x400180d70036 0xe06680dc8003 0xa00dc1390001)))) (q (q (q (w 0xcdc25b84b106ea 0x13d40b483950002 0x11dc1728150805b 0x904069402d805a) (w 0x6dc0c0804e805f 0xc540d2817d0276 0x5c14a83750626 0x41d983a6802f)) (q (w 0xa0405284f5002e 0x5e1d0802d02ea 0xe8403284e1005d 0x1741ab402d8036) (w 0xb427a801308b2 0x4e1d08001002e 0xe7200bc0ff08e1 0xdd400b80dd016a))) (q (q (w 0xe84009829509ea 0x73c0e380728027 0x64172816905ee 0x240078295003e) (w 0x3e23680098026 0x106c04a81cf0131 0xc5c11d84850766 0x3c00180dd02fa)) (q (w 0x2414a837509ea 0x2d424040038002 0xdd4001846d01ba 0x121c004829509ea) (w 0xe00480230012 0x2c2004c01b005d 0x1212007c01b06ea 0x45417c40138482)))))) (q (q (q (q (w 0x4047805104be 0x662728032802f 0xe00182b10021 0x11e414b8113001d) (w 0x65c0228315017a 0x44c03c400f8166 0xe5c0bd80bd052e 0xc4c00180b3032e)) (q (w 0xc5400780030166 0xe01280030166 0x5405180750051 0x3e000805d0196) (w 0x402006c1830019 0x340bc8105040a 0x402e811f024a 0xcc004849c801b))) (q (q (w 0x83c00e80328013 0x560b080028023 0x6600181890032 0x64005800502c1) (w 0x61c04e8007022e 0x1e00080030772 0x41400a84ef0011 0xc1dc8187013a)) (q (w 0xdc00040098002 0x2c00280148033 0x50c007800c800b 0x2400c8027000a) (w 0xc1dc8187000e 0xc2400140018002 0x1e0088480800b 0xc0af80010025)))) (q (q (w 0x5c0154009802a 0x5c04e80070002 0x8c00480150002 0x6c05840018002) (w 0x109404b8466800f 0x1c08682c70002 0x65c02280bd0496 0x2cc18a800302d6)) (w 0x108005002a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2419830 : (runProg 5 (evenMask 217) (s2419830,get4 s2419830 0) p2419830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u127 := (R u63 Z3211 63)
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
  have u55 := (R (R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64) u191 191)
  have u31 := (R (R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64) u191 191)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have u23 := (R u55 (R u31 (R u7 Z1130 7) 31) 55)
  have u95 := (R u31 Z1534 31)
  have u35 := (R (R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47) u59 59) u171 171)
  have u11 := (R (R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u47 47) u59 59) u171 171)
  have u119 := (R u55 Z2806 55)
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u75 := (R u11 Z474 11)
  have u15 := (R u31 (R u11 (R u7 Z703 7) 11) 31)
  have u91 := (R (R (R (R (R Z1371 u75 75) u89 89) u92 92) u95 95) u123 123)
  have u99 := (R u35 Z1746 35)
  have u39 := (R u55 (R u35 (R u7 Z1977 7) 35) 55)
  have good : Claims4 f s2419830 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z2048,Z3998,(R u1 Z15 1)⟩,⟨Z437,Z2435,(R Z4091 u32 32),Z437⟩,⟨(R Z1002 u92 92),(R u125 (R u121 Z3136 121) 125),(R Z1002 u92 92),(R Z1002 u92 92)⟩,⟨Z1500,Z3665,Z1500,Z1500⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z2261,Z4024,(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z553 u44 44) u140 140),(R u50 Z2547 50),Z4118,(R (R Z553 u44 44) u140 140)⟩,⟨Z1200,(R u120 Z3304 120),Z1200,Z1200⟩,⟨(R (R Z1636 u92 92) u95 95),Z3905,(R (R Z1636 u92 92) u95 95),(R (R Z1636 u92 92) u95 95)⟩⟩,⟨⟨(R u70 Z274 70),Z2332,Z4046,(R u70 Z274 70)⟩,⟨Z739,Z2681,Z739,Z739⟩,⟨(R (R Z1291 u58 58) u154 154),Z3373,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,⟨Z1720,Z3924,Z1720,Z1720⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2356,(R Z4068 u91 91),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u50 Z860 50),(R u120 Z2793 120),(R u50 Z860 50),(R u50 Z860 50)⟩,⟨Z1385,Z3446,Z1385,Z1385⟩,⟨(R u6 Z1921 6),Z3968,(R u6 Z1921 6),(R u6 Z1921 6)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z2059,Z4004,(R u65 Z22 65)⟩,⟨Z450,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),(R Z4097 u32 32),Z450⟩,⟨Z1057,(R u125 (R u121 Z3149 121) 125),Z1057,Z1057⟩,⟨Z1509,Z3749,Z1509,Z1509⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2265,Z4030,(R u71 (R u65 Z126 65) 71)⟩,⟨Z599,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z4135,Z599⟩,⟨(R u57 Z1220 57),(R u120 Z3308 120),(R u57 Z1220 57),(R u57 Z1220 57)⟩,⟨(R u35 (R u1 Z1644 1) 35),(R Z3909 u91 91),(R u35 (R u1 Z1644 1) 35),(R u35 (R u1 Z1644 1) 35)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z2336,Z4051,(R u70 (R Z280 u69 69) 70)⟩,⟨Z781,(R u120 Z2692 120),Z781,Z781⟩,⟨(R (R Z1295 u58 58) u154 154),Z3380,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,⟨(R (R u35 (R Z1769 u3 3) 35) u39 39),Z3930,(R (R u35 (R Z1769 u3 3) 35) u39 39),(R (R u35 (R Z1769 u3 3) 35) u39 39)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2362,(R Z4074 u91 91),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z894 u114 114),(R u120 Z2898 120),(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1395,Z3524,Z1395,Z1395⟩,⟨(R u70 Z1935 70),Z3981,(R u70 Z1935 70),(R u70 Z1935 70)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z4011,(R u65 Z27 65)⟩,⟨Z466,Z2486,Z4104,Z466⟩,⟨(R u6 Z1077 6),Z3178,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1519,Z3824,Z1519,Z1519⟩⟩,⟨⟨Z188,(R Z2273 u107 107),(R Z4035 u32 32),Z188⟩,⟨(R u6 Z638 6),Z2594,Z4142,(R u6 Z638 6)⟩,⟨(R u57 Z1229 57),Z3318,(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨(R u50 Z1696 50),(R Z3913 u32 32),(R u50 Z1696 50),(R u50 Z1696 50)⟩⟩,⟨⟨(R u71 Z303 71),Z2341,Z4057,(R u71 Z303 71)⟩,⟨(R u65 Z824 65),Z2753,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3386,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,⟨(R Z1848 u99 99),Z3936,(R Z1848 u99 99),(R Z1848 u99 99)⟩⟩,⟨⟨(R u11 (R u1 Z382 1) 11),Z2369,Z4079,(R u11 (R u1 Z382 1) 11)⟩,⟨Z931,(R u120 (R Z2909 u119 119) 120),Z931,Z931⟩,⟨(R (R Z1453 u61 61) u157 157),Z3602,(R (R Z1453 u61 61) u157 157),(R (R Z1453 u61 61) u157 157)⟩,⟨(R u70 Z1950 70),(R Z3985 u91 91),(R u70 Z1950 70),(R u70 Z1950 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2167 u105 105) u122 122),Z4018,(R u6 (R u1 Z40 1) 6)⟩,⟨(R u43 (R u11 Z490 11) 43),(R u57 (R u50 Z2496 50) 57),Z4111,(R u43 (R u11 Z490 11) 43)⟩,⟨(R u71 Z1148 71),(R u125 Z3186 125),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R u63 (R u31 Z1547 31) 63),Z3899,(R u63 (R u31 Z1547 31) 63),(R u63 (R u31 Z1547 31) 63)⟩⟩,⟨⟨(R u6 Z257 6),(R (R (R (R Z2302 u41 41) u47 47) u61 61) u173 173),Z4040,(R u6 Z257 6)⟩,⟨(R u6 Z650 6),(R (R (R Z2642 u113 113) u119 119) u123 123),Z4156,(R u6 Z650 6)⟩,⟨Z1269,Z3327,Z1269,Z1269⟩,⟨(R u50 Z1705 50),Z3918,(R u50 Z1705 50),(R u50 Z1705 50)⟩⟩,⟨⟨Z315,Z2346,(R Z4063 u91 91),Z315⟩,⟨(R u50 Z849 50),(R u50 Z2770 50),(R u50 Z849 50),(R u50 Z849 50)⟩,⟨Z1377,Z3417,Z1377,Z1377⟩,⟨(R u6 Z1914 6),(R Z3950 u91 91),(R u6 Z1914 6),(R u6 Z1914 6)⟩⟩,⟨⟨Z425,Z2379,Z4085,Z425⟩,⟨(R (R Z976 u52 52) u148 148),(R (R Z3099 u122 122) u123 123),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,⟨Z1488,Z3635,Z1488,Z1488⟩,⟨Z2022,Z3991,Z2022,Z2022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2049 120),Z3999,(R u1 Z16 1)⟩,⟨Z440,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),(R Z4093 u32 32),Z440⟩,⟨(R Z1003 u92 92),(R u125 (R u121 Z3137 121) 125),(R Z1003 u92 92),(R Z1003 u92 92)⟩,⟨(R Z1502 u32 32),Z3689,(R Z1502 u32 32),(R Z1502 u32 32)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z2262,Z4026,(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z574 u75 75) u92 92),(R u50 Z2548 50),Z4121,(R (R Z574 u75 75) u92 92)⟩,⟨(R u120 Z1202 120),(R u120 Z3305 120),(R u120 Z1202 120),(R u120 Z1202 120)⟩,⟨(R Z1637 u95 95),Z3906,(R Z1637 u95 95),(R Z1637 u95 95)⟩⟩,⟨⟨(R u70 Z276 70),Z2333,(R Z4048 u91 91),(R u70 Z276 70)⟩,⟨(R (R Z760 u15 15) u32 32),Z2683,(R (R Z760 u15 15) u32 32),(R (R Z760 u15 15) u32 32)⟩,⟨(R (R Z1292 u58 58) u154 154),Z3375,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,⟨(R u43 (R u35 Z1748 35) 43),Z3927,(R u43 (R u35 Z1748 35) 43),(R u43 (R u35 Z1748 35) 43)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2357,(R Z4069 u91 91),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u50 Z863 50),(R u120 Z2794 120),(R u50 Z863 50),(R u50 Z863 50)⟩,⟨Z1389,Z3469,Z1389,Z1389⟩,⟨(R u6 Z1923 6),Z3970,(R u6 Z1923 6),(R u6 Z1923 6)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2117,Z4005,(R u65 Z23 65)⟩,⟨Z459,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4099 u32 32),Z459⟩,⟨(R u6 Z1067 6),(R u125 (R u121 Z3150 121) 125),(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1510,Z3756,Z1510,Z1510⟩⟩,⟨⟨Z161,Z2266,Z4032,Z161⟩,⟨(R (R Z601 u5 5) u15 15),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z4137,(R (R Z601 u5 5) u15 15)⟩,⟨(R u57 Z1223 57),Z3309,(R u57 Z1223 57),(R u57 Z1223 57)⟩,⟨(R u35 (R u1 Z1653 1) 35),(R Z3910 u91 91),(R u35 (R u1 Z1653 1) 35),(R u35 (R u1 Z1653 1) 35)⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15) u23 23) u39 39),Z2337,Z4052,(R (R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15) u23 23) u39 39)⟩,⟨Z784,Z2700,Z784,Z784⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z3382,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,⟨Z1799,Z3933,Z1799,Z1799⟩⟩,⟨⟨(R u11 (R u1 Z370 1) 11),Z2366,(R Z4075 u91 91),(R u11 (R u1 Z370 1) 11)⟩,⟨Z898,(R u120 (R Z2906 u119 119) 120),Z898,Z898⟩,⟨Z1428,Z3545,Z1428,Z1428⟩,⟨(R u70 Z1940 70),Z3982,(R u70 Z1940 70),(R u70 Z1940 70)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z4012,(R (R u65 Z34 65) u69 69)⟩,⟨(R u11 Z477 11),Z2487,Z4105,(R u11 Z477 11)⟩,⟨(R u70 Z1089 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1520,Z3854,Z1520,Z1520⟩⟩,⟨⟨Z190,Z2276,Z4036,Z190⟩,⟨(R u6 Z641 6),(R u55 (R u35 Z2606 35) 55),Z4144,(R u6 Z641 6)⟩,⟨(R u57 Z1231 57),Z3319,(R u57 Z1231 57),(R u57 Z1231 57)⟩,⟨Z1698,(R Z3914 u32 32),Z1698,Z1698⟩⟩,⟨⟨(R u71 Z311 71),Z2342,Z4058,(R u71 Z311 71)⟩,⟨(R u65 Z830 65),(R u50 Z2758 50),(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1321 u92 92) u122 122),Z3388,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,⟨(R Z1850 u99 99),Z3944,(R Z1850 u99 99),(R Z1850 u99 99)⟩⟩,⟨⟨(R u1 Z385 1),Z2371,Z4081,(R u1 Z385 1)⟩,⟨Z937,(R u120 (R Z2910 u119 119) 120),Z937,Z937⟩,⟨Z1481,Z3610,Z1481,Z1481⟩,⟨(R u70 Z1951 70),Z3987,(R u70 Z1951 70),(R u70 Z1951 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2168 u105 105) u122 122),(R Z4019 u32 32),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R u11 (R Z495 u3 3) 11) u15 15),(R u57 (R u50 Z2497 50) 57),Z4114,(R (R u11 (R Z495 u3 3) 11) u15 15)⟩,⟨(R (R (R Z1187 u23 23) u32 32) u56 56),Z3204,(R (R (R Z1187 u23 23) u32 32) u56 56),(R (R (R Z1187 u23 23) u32 32) u56 56)⟩,⟨(R (R u31 (R (R Z1555 u15 15) u23 23) 31) u32 32),Z3901,(R (R u31 (R (R Z1555 u15 15) u23 23) 31) u32 32),(R (R u31 (R (R Z1555 u15 15) u23 23) 31) u32 32)⟩⟩,⟨⟨(R u6 Z260 6),Z2329,Z4042,(R u6 Z260 6)⟩,⟨(R u6 Z651 6),(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z4159,(R u6 Z651 6)⟩,⟨Z1274,Z3328,Z1274,Z1274⟩,⟨(R u50 Z1707 50),Z3921,(R u50 Z1707 50),(R u50 Z1707 50)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2348,(R (R Z4064 u32 32) u91 91),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u50 Z854 50),(R u50 Z2771 50),(R u50 Z854 50),(R u50 Z854 50)⟩,⟨Z1378,Z3427,Z1378,Z1378⟩,⟨(R u6 Z1915 6),Z3952,(R u6 Z1915 6),(R u6 Z1915 6)⟩⟩,⟨⟨Z431,Z2380,Z4087,Z431⟩,⟨(R (R Z977 u52 52) u148 148),(R (R (R Z3100 u92 92) u122 122) u123 123),(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,⟨Z1490,Z3645,Z1490,Z1490⟩,⟨(R (R Z2034 u39 39) u56 56),Z3993,(R (R Z2034 u39 39) u56 56),(R (R Z2034 u39 39) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u120 Z2051 120),Z4000,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z442,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),(R Z4094 u32 32),Z442⟩,⟨(R (R Z1027 u5 5) u23 23),(R u125 (R u121 Z3138 121) 125),(R (R Z1027 u5 5) u23 23),(R (R Z1027 u5 5) u23 23)⟩,⟨(R Z1505 u32 32),Z3696,(R Z1505 u32 32),(R Z1505 u32 32)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z2263,Z4027,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z579 u92 92),(R u50 Z2551 50),Z4132,(R Z579 u92 92)⟩,⟨(R u120 Z1204 120),Z3306,(R u120 Z1204 120),(R u120 Z1204 120)⟩,⟨(R (R Z1638 u92 92) u95 95),Z3907,(R (R Z1638 u92 92) u95 95),(R (R Z1638 u92 92) u95 95)⟩⟩,⟨⟨(R u70 Z277 70),Z2334,Z4049,(R u70 Z277 70)⟩,⟨Z771,(R u120 Z2690 120),Z771,Z771⟩,⟨(R (R Z1293 u58 58) u154 154),Z3376,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,⟨(R u43 (R u35 Z1754 35) 43),Z3928,(R u43 (R u35 Z1754 35) 43),(R u43 (R u35 Z1754 35) 43)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2359,(R Z4071 u91 91),(R u71 (R u70 Z343 70) 71)⟩,⟨Z873,(R u63 (R u55 Z2817 55) 63),Z873,Z873⟩,⟨Z1390,Z3472,Z1390,Z1390⟩,⟨(R u6 Z1924 6),Z3976,(R u6 Z1924 6),(R u6 Z1924 6)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2135,Z4006,(R u65 Z25 65)⟩,⟨Z460,Z2482,(R Z4100 u32 32),Z460⟩,⟨(R u6 Z1074 6),(R (R u125 Z3155 125) u127 127),(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1511,Z3817,Z1511,Z1511⟩⟩,⟨⟨(R Z162 u3 3),Z2267,(R Z4033 u91 91),(R Z162 u3 3)⟩,⟨(R (R Z602 u5 5) u15 15),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4138,(R (R Z602 u5 5) u15 15)⟩,⟨(R u57 Z1225 57),(R u120 Z3310 120),(R u57 Z1225 57),(R u57 Z1225 57)⟩,⟨(R u35 (R u1 Z1656 1) 35),Z3911,(R u35 (R u1 Z1656 1) 35),(R u35 (R u1 Z1656 1) 35)⟩⟩,⟨⟨(R u71 Z301 71),Z2339,Z4054,(R u71 Z301 71)⟩,⟨(R u1 Z811 1),Z2707,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z3384,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,⟨(R (R (R Z1825 u44 44) u52 52) u164 164),Z3934,(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R Z1825 u44 44) u52 52) u164 164)⟩⟩,⟨⟨(R u1 Z373 1),Z2367,(R Z4077 u32 32),(R u1 Z373 1)⟩,⟨Z925,(R u120 (R Z2907 u119 119) 120),Z925,Z925⟩,⟨(R u31 Z1431 31),Z3547,(R u31 Z1431 31),(R u31 Z1431 31)⟩,⟨(R u70 Z1947 70),Z3983,(R u70 Z1947 70),(R u70 Z1947 70)⟩⟩⟩,⟨⟨⟨Z35,Z2156,Z4016,Z35⟩,⟨(R u43 (R u11 Z478 11) 43),(R u57 (R u50 Z2490 50) 57),Z4107,(R u43 (R u11 Z478 11) 43)⟩,⟨(R u70 Z1100 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1522,Z3866,Z1522,Z1522⟩⟩,⟨⟨(R u6 Z255 6),(R (R (R (R Z2297 u41 41) u47 47) u61 61) u173 173),Z4037,(R u6 Z255 6)⟩,⟨(R u6 Z644 6),(R u55 (R u35 Z2613 35) 55),Z4145,(R u6 Z644 6)⟩,⟨(R u57 Z1234 57),Z3320,(R u57 Z1234 57),(R u57 Z1234 57)⟩,⟨(R u50 Z1699 50),Z3916,(R u50 Z1699 50),(R u50 Z1699 50)⟩⟩,⟨⟨(R u71 Z313 71),Z2343,Z4060,(R u71 Z313 71)⟩,⟨Z845,(R u50 Z2759 50),Z845,Z845⟩,⟨(R u31 (R u11 Z1328 11) 31),Z3390,(R u31 (R u11 Z1328 11) 31),(R u31 (R u11 Z1328 11) 31)⟩,⟨Z1869,Z3946,Z1869,Z1869⟩⟩,⟨⟨Z421,Z2372,Z4082,Z421⟩,⟨(R Z945 u91 91),(R u57 Z2927 57),(R Z945 u91 91),(R Z945 u91 91)⟩,⟨Z1486,Z3611,Z1486,Z1486⟩,⟨(R u71 Z1988 71),(R Z3989 u32 32),(R u71 Z1988 71),(R u71 Z1988 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2169 u122 122),Z4020,(R u6 (R u1 Z42 1) 6)⟩,⟨Z527,(R u57 Z2505 57),Z4115,Z527⟩,⟨Z1194,(R Z3210 u122 122),Z1194,Z1194⟩,⟨(R (R Z1634 u92 92) u95 95),Z3903,(R (R Z1634 u92 92) u95 95),(R (R Z1634 u92 92) u95 95)⟩⟩,⟨⟨(R u6 Z263 6),Z2330,Z4043,(R u6 Z263 6)⟩,⟨(R u6 Z653 6),(R u120 Z2678 120),Z4160,(R u6 Z653 6)⟩,⟨Z1275,Z3352,Z1275,Z1275⟩,⟨(R u50 Z1710 50),Z3922,(R u50 Z1710 50),(R u50 Z1710 50)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2351,(R Z4065 u91 91),(R u7 (R u6 Z317 6) 7)⟩,⟨Z856,(R Z2777 u56 56),Z856,Z856⟩,⟨Z1379,Z3443,Z1379,Z1379⟩,⟨(R u6 Z1918 6),Z3958,(R u6 Z1918 6),(R u6 Z1918 6)⟩⟩,⟨⟨Z433,Z2410,Z4088,Z433⟩,⟨(R Z998 u92 92),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z998 u92 92),(R Z998 u92 92)⟩,⟨Z1491,Z3651,Z1491,Z1491⟩,⟨(R (R Z2035 u39 39) u56 56),Z3994,(R (R Z2035 u39 39) u56 56),(R (R Z2035 u39 39) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2054 120),Z4003,(R u65 Z21 65)⟩,⟨Z443,(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z4096 u32 32),Z443⟩,⟨(R Z1051 u69 69),(R u125 (R u121 Z3148 121) 125),(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1508,Z3746,Z1508,Z1508⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2264,Z4029,(R u71 (R u65 Z115 65) 71)⟩,⟨Z590,(R u50 Z2560 50),Z4134,Z590⟩,⟨(R u120 Z1207 120),(R u120 Z3307 120),(R u120 Z1207 120),(R u120 Z1207 120)⟩,⟨(R Z1639 u92 92),Z3908,(R Z1639 u92 92),(R Z1639 u92 92)⟩⟩,⟨⟨(R u70 Z279 70),Z2335,(R Z4050 u32 32),(R u70 Z279 70)⟩,⟨Z777,(R u120 Z2691 120),Z777,Z777⟩,⟨(R (R Z1294 u58 58) u154 154),Z3378,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,⟨(R u43 (R u35 Z1760 35) 43),Z3929,(R u43 (R u35 Z1760 35) 43),(R u43 (R u35 Z1760 35) 43)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2360,(R Z4072 u91 91),(R u71 (R u70 Z344 70) 71)⟩,⟨Z882,(R (R u55 (R (R Z2829 u23 23) u39 39) 55) u56 56),Z882,Z882⟩,⟨Z1391,Z3521,Z1391,Z1391⟩,⟨(R u6 Z1925 6),Z3979,(R u6 Z1925 6),(R u6 Z1925 6)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z4009,(R u65 Z26 65)⟩,⟨Z463,Z2485,Z4102,Z463⟩,⟨(R u6 Z1076 6),Z3158,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1518,Z3823,Z1518,Z1518⟩⟩,⟨⟨Z187,Z2269,Z4034,Z187⟩,⟨Z633,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4141,Z633⟩,⟨(R u57 Z1226 57),Z3317,(R u57 Z1226 57),(R u57 Z1226 57)⟩,⟨Z1693,Z3912,Z1693,Z1693⟩⟩,⟨⟨(R u71 Z302 71),Z2340,Z4055,(R u71 Z302 71)⟩,⟨(R u65 Z821 65),(R (R Z2749 u113 113) u119 119),(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z3385,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,⟨(R Z1847 u99 99),Z3935,(R Z1847 u99 99),(R Z1847 u99 99)⟩⟩,⟨⟨(R u1 Z376 1),Z2368,Z4078,(R u1 Z376 1)⟩,⟨Z928,(R u120 (R Z2908 u119 119) 120),Z928,Z928⟩,⟨(R u31 Z1440 31),Z3550,(R u31 Z1440 31),(R u31 Z1440 31)⟩,⟨(R u70 Z1949 70),Z3984,(R u70 Z1949 70),(R u70 Z1949 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2166 u105 105) u122 122),(R Z4017 u91 91),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u43 (R u11 Z484 11) 43),(R u57 (R u50 Z2493 50) 57),Z4108,(R u43 (R u11 Z484 11) 43)⟩,⟨(R u71 Z1142 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1523,Z3868,Z1523,Z1523⟩⟩,⟨⟨(R u6 Z256 6),(R (R (R (R Z2299 u41 41) u47 47) u61 61) u173 173),Z4039,(R u6 Z256 6)⟩,⟨(R u6 Z647 6),(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z4153,(R u6 Z647 6)⟩,⟨(R u57 Z1235 57),Z3321,(R u57 Z1235 57),(R u57 Z1235 57)⟩,⟨(R u50 Z1701 50),Z3917,(R u50 Z1701 50),(R u50 Z1701 50)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2345,Z4061,(R u71 (R Z314 u69 69) 71)⟩,⟨Z847,(R u50 Z2760 50),Z847,Z847⟩,⟨(R u31 (R u11 Z1334 11) 31),Z3415,(R u31 (R u11 Z1334 11) 31),(R u31 (R u11 Z1334 11) 31)⟩,⟨(R (R Z1875 u5 5) u39 39),Z3948,(R (R Z1875 u5 5) u39 39),(R (R Z1875 u5 5) u39 39)⟩⟩,⟨⟨Z424,Z2374,Z4084,Z424⟩,⟨(R Z950 u91 91),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),(R Z950 u91 91),(R Z950 u91 91)⟩,⟨Z1487,Z3613,Z1487,Z1487⟩,⟨Z2011,(R Z3990 u32 32),Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2260,Z4021,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u11 Z528 11),(R u57 Z2506 57),Z4117,(R u11 Z528 11)⟩,⟨(R u120 Z1198 120),(R u120 Z3301 120),(R u120 Z1198 120),(R u120 Z1198 120)⟩,⟨(R (R Z1635 u92 92) u95 95),Z3904,(R (R Z1635 u92 92) u95 95),(R (R Z1635 u92 92) u95 95)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z2331,Z4045,(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z670 70),(R u120 Z2680 120),Z4165,(R u70 Z670 70)⟩,⟨Z1277,Z3372,Z1277,Z1277⟩,⟨Z1715,Z3923,Z1715,Z1715⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2354,(R Z4066 u91 91),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u50 Z858 50),(R u120 Z2782 120),(R u50 Z858 50),(R u50 Z858 50)⟩,⟨Z1384,Z3445,Z1384,Z1384⟩,⟨(R u6 Z1920 6),Z3962,(R u6 Z1920 6),(R u6 Z1920 6)⟩⟩,⟨⟨Z434,Z2412,(R Z4090 u32 32),Z434⟩,⟨(R Z1001 u92 92),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z1001 u92 92),(R Z1001 u92 92)⟩,⟨Z1499,Z3663,Z1499,Z1499⟩,⟨Z2038,Z3997,Z2038,Z2038⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2419830 ok2419830)
