import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2474881 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136349643374616) (lf 286725) (lf 286725)) (lf 12684992677) (lf 1712209) (lf 2072701)) (node (node (lf 5570207763) (lf 138554572243056) (lf 5570207763) (lf 5570207763)) (lf 12819308711) (lf 68725718605909) (lf 3277077)) (node (lf 4093878293) (lf 8389107765) (lf 128108608643271) (lf 3408225)) (node (lf 810742502000967812) (lf 43435608825923) (lf 62129856897071) (lf 15435874309))) (node (node (node (lf 1351813) (lf 116560312827956) (lf 1351813) (lf 1351813)) (lf 12819243183) (lf 6241820741) (lf 210015244632126)) (node (lf 99516339626131) (lf 66524279119913) (lf 1135028616763703452) (lf 3244331)) (node (lf 4228112411) (lf 1135011022429847708) (lf 136355080093864) (lf 3195245)) (node (lf 1384489) (lf 58829979639883) (lf 132507192058031) (lf 12080701492))) (node (node (node (lf 630813) (lf 139650460008506) (lf 630813) (lf 630813)) (lf 132503030833321) (lf 991317) (lf 141304291885304)) (node (lf 1237139) (lf 1531963) (lf 17114587343) (lf 3277119)) (node (lf 2214830105) (lf 17114325167) (lf 1071986469458493610) (lf 3424633)) (node (lf 58827831894059) (lf 6241755205) (lf 62129856946257) (lf 16912539772))) (node (node (node (lf 1302663) (lf 126458467762266) (lf 1302663) (lf 1302663)) (lf 12550824083) (lf 12765570287405265141786) (lf 3383707)) (node (lf 10404224882845128286226) (lf 855787295844221082) (lf 15772475619) (lf 3342663)) (node (lf 12013887651) (lf 15235342531) (lf 132507057873101) (lf 3408255)) (node (lf 3288703019) (lf 5436465223) (lf 9445818464107209818288) (lf 15704342545)))) (node (node (node (node (lf 1204359) (lf 102265856147496) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 7583965257) (lf 1711436585126035516)) (node (node (lf 10403111059) (lf 139654889193596) (lf 10403111059) (lf 10403111059)) (lf 12013854871) (lf 8389369933) (lf 3195163)) (node (lf 12684861595) (lf 68723570810909) (lf 131407143297191) (lf 3375461)) (node (lf 10846892702916925472774) (lf 13893165251) (lf 61030076833871) (lf 16107044869))) (node (node (node (lf 581639) (lf 131953475846196) (lf 581639) (lf 581639)) (lf 12819226791) (lf 120960574849172) (lf 1720444884026638398)) (node (lf 117110136316053) (lf 8120639513) (lf 6376087631) (lf 3244337)) (node (lf 10805829783) (lf 4228341791) (lf 59930565173291) (lf 3408241)) (node (lf 10920724715757726105608) (lf 120410282221763) (lf 131407411994831) (lf 14227767303))) (node (node (node (lf 1417373) (lf 15704342600) (lf 1417373) (lf 1417373)) (lf 3959857203) (lf 991305) (lf 3162371)) (node (lf 84626873552489231146975240) (lf 11584834534455804051482) (lf 6376104017) (lf 3408193)) (node (lf 1335331) (lf 1441185969646010400) (lf 7584194667) (lf 3539321)) (node (lf 102816082665643) (lf 14027432139) (lf 13577312605488510795824) (lf 10201735192))) (node (node (node (lf 1695903) (lf 138553095848026) (lf 1695903) (lf 1695903)) (lf 11363446580124630417428) (lf 122610245001371) (lf 3260685)) (node (lf 102815008776339) (lf 1548349) (lf 15772442787) (lf 3391821)) (node (lf 29139809902627) (lf 4899512387) (lf 139104396091597) (lf 3539327)) (node (lf 3288703013) (lf 6375989323) (lf 679987) (lf 16912449553)))) (node (node (node (node (lf 1597587) (lf 126455112319016) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 5704933443) (lf 141304224522429)) (node (lf 29138736029715) (lf 101167016493206) (lf 139103053766869) (lf 3309861)) (node (lf 14832378013) (lf 139100906021045) (lf 1071984270166769830) (lf 3359079)) (node (lf 11745435815) (lf 1035941177349128326) (lf 69826438291535) (lf 16912449541))) (node (node (node (lf 1630343) (lf 12482838586) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 120960574849172) (lf 140754603065566)) (node (lf 7822230220957683957892) (lf 12416524441) (lf 8523603999) (lf 3391797)) (node (lf 12819095707) (lf 69823216705583) (lf 13355938164705535475754) (lf 3506545)) (node (lf 128104447402121) (lf 129206509461699) (lf 140203773452495) (lf 15436144742))) (node (node (node (lf 253969) (lf 17046683720) (lf 253969) (lf 253969)) (lf 1482931) (lf 1794139) (lf 3227907)) (node (lf 828746454143238280) (lf 105016045559979) (lf 1859683) (lf 3547567)) (node (lf 3422871587) (lf 4765294659) (lf 7315742765) (lf 3391869)) (node (lf 129205167038635) (lf 14832771277) (lf 132507192107241) (lf 12080783412))) (node (node (node (lf 270353) (lf 136354877866086) (lf 270353) (lf 270353)) (lf 99517816152213) (lf 999920078253801626) (lf 3211535)) (node (lf 837756402579759250) (lf 8389107771) (lf 195720318304292) (lf 3277139)) (node (lf 3557105701) (lf 5704851525) (lf 1080994218401956012) (lf 12080021509)) (node (lf 7315234853) (lf 14027448519) (lf 2039929) (lf 98966247473176)))) (node (node (node (node (lf 303109) (lf 138549740404776) (lf 303109) (lf 303109)) (lf 7449468967) (lf 12470404363979179180050) (lf 139104060407996)) (node (lf 46732801187861) (lf 3825639465) (lf 139103053717709) (lf 3457321)) (node (lf 1302559) (lf 139100905971869) (lf 136904835915945) (lf 3539303)) (node (lf 127005338427555) (lf 5436416069) (lf 132507192090831) (lf 10201653272))) (node (node (node (lf 237585) (lf 128655343566906) (lf 237585) (lf 237585)) (lf 7583703085) (lf 1622166) (lf 141304359002361)) (node (lf 10268893331) (lf 136901614280873) (lf 17114587355) (lf 3359035)) (node (lf 14966841503) (lf 12819325087) (lf 130307900137643) (lf 3424627)) (node (lf 8560118009301034123400) (lf 1053955576194228418) (lf 8855513644349823500462) (lf 16107233392))) (node (node (node (lf 647199) (lf 131955623329876) (lf 647199) (lf 647199)) (lf 1532083) (lf 12765570287955625001034) (lf 3416479)) (node (lf 50029859676187) (lf 105015911276699) (lf 811043) (lf 3195205)) (node (lf 15235063971) (lf 13356277955) (lf 8389501005) (lf 3506557)) (node (lf 129205167022243) (lf 15906611405) (lf 141303419314353) (lf 14227767313))) (node (node (node (lf 1319057) (lf 136355146301546) (lf 1319057) (lf 1319057)) (lf 828761849185206420) (lf 6241869909) (lf 3326223)) (node (lf 2214830107) (lf 68723570860077) (lf 1612349146651181126) (lf 3490139)) (node (lf 99517145063587) (lf 116561454579844) (lf 69826572574827) (lf 1089608)) (node (lf 12684992683) (lf 16040714443) (lf 140754200363192) (lf 119856968712216))))) (node (node (node (node (node (lf 286739) (lf 138548666662936) (lf 286739) (lf 286739)) (lf 15906218149) (lf 5436465225) (lf 208915598770268)) (node (node (lf 5570256915) (lf 139654083887216) (lf 5570256915) (lf 5570256915)) (lf 12819308695) (lf 68725718605853) (lf 3293461)) (node (lf 6241361941) (lf 8389107757) (lf 131407277777095) (lf 3473761)) (node (lf 810742502202318980) (lf 56629748359235) (lf 69826572574799) (lf 15436128358))) (node (node (node (lf 1613957) (lf 119858847760436) (lf 1613957) (lf 1613957)) (lf 11745452199) (lf 5704818709) (lf 210015244501054)) (node (lf 117110136283283) (lf 66524279119897) (lf 1135028616763637916) (lf 3260715)) (node (lf 6375596059) (lf 1135011022027194524) (lf 1925227) (lf 3342701)) (node (lf 26940786663461) (lf 58829979607107) (lf 140203907735759) (lf 12482723847))) (node (node (node (lf 9887797121271134814212) (lf 14227767368) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 797232803100295312) (lf 696345) (lf 141304291885296)) (node (lf 1302679) (lf 33539064422427) (lf 17114587295) (lf 3309887)) (node (lf 270365) (lf 17114325151) (lf 1062978719843958954) (lf 3449251)) (node (lf 58827831861283) (lf 7315497029) (lf 62129856716849) (lf 17046683655))) (node (node (node (lf 1433735) (lf 128657491050586) (lf 1433735) (lf 1433735)) (lf 1482805) (lf 122610379350219) (lf 3178765)) (node (lf 10404368998033204142098) (lf 855787295844155546) (lf 15504007363) (lf 3162443)) (node (lf 15235113123) (lf 15235375299) (lf 132507057873069) (lf 3441023)) (node (lf 3020251173) (lf 6376005711) (lf 9445818464106941382832) (lf 16107044881)))) (node (node (node (node (lf 1335431) (lf 11274879016) (lf 1335431) (lf 1335431)) (lf 3288719403) (lf 101553901283135817486237712) (lf 1711436585126035516)) (node (lf 12013723795) (lf 12819161239) (lf 8389369885) (lf 3244315)) (node (lf 14832345243) (lf 95509714816837451367415836) (lf 1071984270166999238) (lf 3391845)) (node (lf 96218610196643) (lf 127007486173379) (lf 61030076833839) (lf 16107217008))) (node (node (node (lf 1122439) (lf 136351522422836) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 14765695124) (lf 141304358887647)) (node (lf 117110136348821) (lf 12416622761) (lf 8523604059) (lf 3260721)) (node (lf 12819112095) (lf 8523341883) (lf 59930564976683) (lf 3441009)) (node (lf 10920724719606218145800) (lf 129206375243971) (lf 131407411994799) (lf 14228185172))) (node (node (node (lf 1679517) (lf 16107044936) (lf 1679517) (lf 1679517)) (lf 3557187619) (lf 598041) (lf 3187075)) (node (lf 101715094462613) (lf 11584834534455803985946) (lf 778273) (lf 3440961)) (node (lf 2617548835) (lf 1441185969645944864) (lf 68727060930667) (lf 3187075)) (node (lf 129204361732267) (lf 13758980293) (lf 13577312605488510795824) (lf 11274616849))) (node (node (node (lf 1695919) (lf 139652607492186) (lf 1695919) (lf 1695919)) (lf 11363464594523139899412) (lf 122060556427466) (lf 3293453)) (node (lf 120407194820755) (lf 4094124085) (lf 1053968771877191842) (lf 3178833)) (node (lf 3557072931) (lf 5167947843) (lf 139104396091565) (lf 10201636888)) (node (lf 4094042157) (lf 6375989319) (lf 203416228479026) (lf 17046683665)))) (node (node (node (node (lf 1597603) (lf 128654135607336) (lf 1597603) (lf 1597603)) (lf 4228243499) (lf 5704933395) (lf 140754468831452)) (node (lf 46732801122323) (lf 104465954029718) (lf 121510733455517) (lf 3227943)) (node (lf 12684861589) (lf 139100906021037) (lf 1071983720075411622) (lf 3408231)) (node (lf 127005338443943) (lf 44535120453701) (lf 69826438291503) (lf 16912523388))) (node (node (node (lf 1122313) (lf 116560715481146) (lf 1122313) (lf 1122313)) (lf 3288719401) (lf 14966907031) (lf 140754603065534)) (node (lf 7822230220957885309060) (lf 16711622825) (lf 69825364451407) (lf 3424565)) (node (lf 14966579355) (lf 69823216705567) (lf 13355938164155175485482) (lf 3539313)) (node (lf 128104447385737) (lf 129207314800843) (lf 140203773452463) (lf 15704342535))) (node (node (node (lf 385041) (lf 119860995244116) (lf 385041) (lf 385041)) (lf 12550840499) (lf 51133398278171) (lf 3260675)) (node (lf 828750302635278472) (lf 105016045559963) (lf 843875) (lf 3424579)) (node (lf 6644129827) (lf 5033730115) (lf 8389533805) (lf 3416479)) (node (lf 102816082649251) (lf 15906513101) (lf 141303419363561) (lf 12482723857))) (node (node (node (lf 401425) (lf 138553901154406) (lf 401425) (lf 401425)) (lf 103915996881045) (lf 120960977551514) (lf 3244303)) (node (lf 981871590655615122) (lf 33539064504365) (lf 195719646969892) (lf 3359067)) (node (lf 3557138469) (lf 97926090784102505085681668) (lf 1135039063399170220) (lf 12080685108)) (node (lf 7315365933) (lf 14966989007) (lf 25233924152) (lf 102264782405656)))) (node (node (node (node (lf 565253) (lf 139649252048936) (lf 565253) (lf 565253)) (lf 7449600047) (lf 1744981) (lf 2089087)) (node (lf 83418980732527781374738436) (lf 3825639449) (lf 139103053717661) (lf 3522857)) (node (lf 2214846491) (lf 851282596235411612) (lf 136905372803241) (lf 3359083)) (node (lf 15503515811) (lf 1663051) (lf 132507192090799) (lf 11274616839))) (node (node (node (lf 368657) (lf 131953878499386) (lf 368657) (lf 368657)) (lf 7583703081) (lf 14899789974) (lf 141304359002353)) (node (lf 10671562903) (lf 136901614280857) (lf 14967070879) (lf 3391803)) (node (lf 8191210140627843104918) (lf 17114325179) (lf 129207851638955) (lf 3252619)) (node (lf 1400875) (lf 5436448843) (lf 9372026984762365821102) (lf 16643981319))) (node (node (node (lf 647215) (lf 136353669906516) (lf 647215) (lf 647215)) (lf 1466531) (lf 12765570287955625000986) (lf 3449251)) (node (lf 50031738724379) (lf 105015911211163) (lf 7181492323) (lf 3227973)) (node (lf 11476983971) (lf 13624713411) (lf 8389500973) (lf 3539325)) (node (lf 837765199746654370) (lf 8707854109071898132676) (lf 9445818464107210014928) (lf 14228267092))) (node (node (node (lf 1450129) (lf 138554169589866) (lf 1450129) (lf 1450129)) (lf 846776247694688404) (lf 6241869901) (lf 3178773)) (node (lf 1946378261) (lf 68723570860061) (lf 1612349146651181094) (lf 3539291)) (node (lf 99517413499043) (lf 954875284410613892) (lf 62129856929839) (lf 14227767301)) (node (lf 15906218155) (lf 14966972615) (lf 17181909176) (lf 126454038577176))))) (node (node (node (node (node (lf 548899) (lf 139648178307096) (lf 548899) (lf 548899)) (lf 15906349229) (lf 7583965263) (lf 208915598770236)) (node (node (lf 10134659219) (lf 138555109113976) (lf 10134659219) (lf 10134659219)) (lf 12416508055) (lf 6241820749) (lf 3424537)) (node (lf 6241624093) (lf 8389107741) (lf 131407143526567) (lf 3490145)) (node (lf 1368103) (lf 56630151028807) (lf 69826572574767) (lf 15704342533))) (node (node (node (lf 73735) (lf 126455917625396) (lf 73735) (lf 73735)) (lf 12819226795) (lf 121510330671253) (lf 1720444884026638398)) (node (lf 99516339658901) (lf 3825541145) (lf 1135028616360984732) (lf 3309867)) (node (lf 6375858207) (lf 1564735) (lf 61030211084363) (lf 3285391)) (node (lf 31338833174565) (lf 12175256455500821782594) (lf 140203907735727) (lf 589831))) (node (node (node (lf 1417361) (lf 14630469704) (lf 1417361) (lf 1417361)) (lf 1080961229026328720) (lf 8120868937) (lf 141304291852528)) (node (lf 1253401) (lf 32439015923739) (lf 1144036915530023070) (lf 3350935)) (node (lf 270361) (lf 1144019321196232862) (lf 1071985919098699946) (lf 3473785)) (node (lf 10994520702001000833058) (lf 7315628109) (lf 1657386792662171728) (lf 17046757502))) (node (node (node (lf 1695879) (lf 131956025983066) (lf 1695879) (lf 1695879)) (lf 11363464596172608782372) (lf 122610379350171) (lf 3195149)) (node (lf 120407194837147) (lf 846779546229620890) (lf 15504007331) (lf 3293515)) (node (lf 8338730055520019054755) (lf 1017924579749298371) (lf 139104127639757) (lf 3473791)) (node (lf 4094009387) (lf 7449747535) (lf 811091) (lf 16643981329)))) (node (node (node (node (lf 1597575) (lf 116559507521576) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 114912791199888) (lf 141304224653533)) (node (lf 801725406134829203) (lf 104465954128038) (lf 68725718556701) (lf 3277083)) (node (lf 10805813397) (lf 103916399665325) (lf 1071984270166999206) (lf 3424613)) (node (lf 11342766243) (lf 15503777987) (lf 69826438324303) (lf 16643981317))) (node (node (node (lf 1237127) (lf 138550545711156) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 14295793812) (lf 141304358887615)) (node (lf 6641530511650192507012) (lf 12416622745) (lf 6376087583) (lf 3309873)) (node (lf 14966595743) (lf 8523341871) (lf 61030076801067) (lf 3457393)) (node (lf 10920724719606218129416) (lf 129207314784459) (lf 140203773485263) (lf 14630469639))) (node (node (node (lf 1679533) (lf 16643981384) (lf 1679533) (lf 1679533)) (lf 3557187603) (lf 991257) (lf 3195139)) (node (lf 720660063086346376) (lf 11584825526706189451290) (lf 761889) (lf 3473729)) (node (lf 2885984291) (lf 1441185969377509408) (lf 8389501035) (lf 3219847)) (node (lf 102815948431523) (lf 14832738507) (lf 1657386792661942320) (lf 11275477032))) (node (node (node (lf 927837191354318982) (lf 128658296356966) (lf 927837191354318982) (lf 927837191354318982)) (lf 11363464596172608667668) (lf 999920078253801626) (lf 3326221)) (node (lf 120409073901723) (lf 4094124077) (lf 7315677221) (lf 3211601)) (node (lf 29140078370853) (lf 5704818755) (lf 1135039063399416012) (lf 11274616837)) (node (lf 7315267629) (lf 7449862223) (lf 1859763) (lf 17046839422)))) (node (node (node (node (lf 873787397950718084) (lf 131952670539816) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468971) (lf 6107586627) (lf 140754468831420)) (node (lf 29139004497941) (lf 104465551376534) (lf 139103053766861) (lf 3408169)) (node (lf 14832345237) (lf 139100906021021) (lf 136905372803303) (lf 3424615)) (node (lf 15503532199) (lf 4899528773) (lf 132507192090855) (lf 17046741118))) (node (node (node (lf 684626317392527492) (lf 119859250413626) (lf 684626317392527492) (lf 684626317392527492)) (lf 7583703087) (lf 1818822) (lf 140754602934462)) (node (lf 1237015) (lf 16711622809) (lf 69825364451359) (lf 3473717)) (node (lf 12819095703) (lf 11732696719070832476190) (lf 131407546245323) (lf 3359091)) (node (lf 6789194545579406164104) (lf 129207314768067) (lf 9372026984762366017742) (lf 15704580202))) (node (node (node (lf 647185) (lf 126458065109076) (lf 647185) (lf 647185)) (lf 12148170915) (lf 51133398212635) (lf 3326211)) (node (lf 828750302635262088) (lf 103916399648923) (lf 876643) (lf 3490115)) (node (lf 11208532131) (lf 5033746499) (lf 7584194637) (lf 3441021)) (node (lf 129204361715875) (lf 14832738501) (lf 141303419347177) (lf 589841))) (node (node (node (lf 663569) (lf 139653412798566) (lf 663569) (lf 663569)) (lf 846777897163571364) (lf 122060489179290) (lf 3260687)) (node (lf 981886983952629915) (lf 33539064504349) (lf 195720318058532) (lf 3391835)) (node (lf 88253503491431971867082756) (lf 117111747289283) (lf 1957999) (lf 12482723845)) (node (lf 11879686315) (lf 13893198023) (lf 141303956185273) (lf 10201137176)))) (node (node (node (node (lf 1122437) (lf 102266661453876) (lf 1122437) (lf 1122437)) (lf 11879702699) (lf 5704933397) (lf 69826438225983)) (node (lf 99516071190675) (lf 8120639541) (lf 1135028616763703500) (lf 3162411)) (node (lf 4228128799) (lf 1135011022429913260) (lf 136355549880550) (lf 3391851)) (node (lf 15503581351) (lf 43435877294147) (lf 140203907735783) (lf 11275395112))) (node (node (node (lf 630801) (lf 136351925076026) (lf 630801) (lf 630801)) (lf 91882494582086001678942224) (lf 14899789974) (lf 141304358969585)) (node (lf 10671562903) (lf 136901614182553) (lf 140202699612367) (lf 3440955)) (node (lf 1318945) (lf 140200551866543) (lf 1071986469458690250) (lf 3375481)) (node (lf 58827831877675) (lf 5167996997) (lf 9372026984762097385646) (lf 16644104312))) (node (node (node (lf 9961593105864873607174) (lf 138552693194836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1466515) (lf 12765570287955624935450) (lf 3482023)) (node (lf 50031738740763) (lf 102816351084699) (lf 6913024067) (lf 3342661)) (node (lf 12013854883) (lf 15235326147) (lf 110016824881924623630434348) (lf 3359103)) (node (lf 1053937981860438178) (lf 1695823) (lf 9445818464107210014896) (lf 14630469649))) (node (node (node (lf 1712273) (lf 139653681234026) (lf 1712273) (lf 1712273)) (lf 846777897163456660) (lf 8389369947) (lf 3195157)) (node (lf 4093911069) (lf 4094074925) (lf 1612345298024710182) (lf 3318163)) (node (lf 99517413531813) (lf 116561924366468) (lf 69826572574823) (lf 14228168788)) (node (lf 11879686309) (lf 16040714439) (lf 16712007864) (lf 128653061865496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98967321215016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488486564) (lf 7583965261) (lf 208915598639164)) (node (node (lf 10403094675) (lf 139654620758136) (lf 10403094675) (lf 10403094675)) (lf 12819259543) (lf 8389369941) (lf 3162395)) (node (lf 10537361557) (lf 68723570810925) (lf 127008828350631) (lf 3514795)) (node (lf 56628003282983) (lf 12027628456416746422278) (lf 69826438324327) (lf 15704563818))) (node (node (node (lf 319495) (lf 128654940913716) (lf 319495) (lf 319495)) (lf 16040452267) (lf 14765695172) (lf 1720444884026638398)) (node (lf 117108525703317) (lf 8120639529) (lf 1826911) (lf 3178801)) (node (lf 86441664369572614550798358) (lf 4228341807) (lf 61030211084331) (lf 3375473)) (node (lf 10920724719606218145828) (lf 120410416455883) (lf 140203773485287) (lf 1105992))) (node (node (node (lf 1417349) (lf 15435874376) (lf 1417349) (lf 1417349)) (lf 1080961228892078224) (lf 5704851481) (lf 141304157634800)) (node (lf 3825410069) (lf 11584834534455804051498) (lf 778333) (lf 3375425)) (node (lf 88521290514576) (lf 1441185969646010416) (lf 1941613) (lf 3506553)) (node (lf 10994736874783114616866) (lf 100344827939109294114947140) (lf 1657386792662171696) (lf 10200743953))) (node (node (node (lf 1433759) (lf 136354072559706) (lf 1433759) (lf 1433759)) (lf 11363464596172608782356) (lf 121510733373595) (lf 3244301)) (node (lf 120409073885339) (lf 855786745484361882) (lf 15772442819) (lf 3342667)) (node (lf 1351717) (lf 1613893) (lf 139104127639725) (lf 3506559)) (node (lf 7315234859) (lf 5302214727) (lf 811059) (lf 16644186232)))) (node (node (node (node (lf 1335443) (lf 119858042454056) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 6107603027) (lf 141304224653501)) (node (lf 1220629) (lf 104465954128022) (lf 121510733455565) (lf 3522847)) (node (lf 12684894365) (lf 103916399665309) (lf 1044962122311188646) (lf 3457381)) (node (lf 127004935774371) (lf 15503843527) (lf 69826438324271) (lf 16644087928))) (node (node (node (lf 1368199) (lf 139650057355316) (lf 1368199) (lf 1368199)) (lf 8781505959783715651750) (lf 120960574849172) (lf 141304358756543)) (node (lf 7822122132367603810436) (lf 16711622837) (lf 8523604047) (lf 3375413)) (node (lf 10671579287) (lf 8523341855) (lf 13355938164705535475786) (lf 3482023)) (node (lf 128104447402149) (lf 120410416439491) (lf 140203773485231) (lf 15435874311))) (node (node (node (lf 918828892453732484) (lf 16912449608) (lf 918828892453732484) (lf 918828892453732484)) (lf 3959840803) (lf 8120770585) (lf 3219847)) (node (lf 828750302635278484) (lf 11584834533905444192282) (lf 1585318752055590944) (lf 3522881)) (node (lf 2886000675) (lf 1441184869865881632) (lf 7315742797) (lf 3375485)) (node (lf 129204227498147) (lf 15906480331) (lf 1657386792527724592) (lf 12080021521))) (node (node (node (lf 139273) (lf 131956831289446) (lf 139273) (lf 139273)) (lf 103915996995733) (lf 122060556427418) (lf 3162383)) (node (lf 120409073868947) (lf 4094124061) (lf 195720318304324) (lf 3342673)) (node (lf 3020234789) (lf 5167980613) (lf 1135039063399415980) (lf 11275378728)) (node (lf 4094009381) (lf 14027448523) (lf 1851570) (lf 92369177608216)))) (node (node (node (node (lf 172037) (lf 136350717116456) (lf 172037) (lf 172037)) (lf 4228243495) (lf 6107586579) (lf 140754468700348)) (node (lf 46732801155093) (lf 1515577) (lf 139103053766813) (lf 3424553)) (node (lf 14832607389) (lf 139100905971885) (lf 132506789404841) (lf 3457383)) (node (lf 11745419427) (lf 5436416071) (lf 140203907735787) (lf 10200743943))) (node (node (node (lf 756683911430455428) (lf 126456320278586) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288703017) (lf 1818774) (lf 140203706269886)) (node (lf 10268893331) (lf 101716973658265) (lf 14967070927) (lf 3522869)) (node (lf 14966579351) (lf 12819325103) (lf 130307900334251) (lf 3391859)) (node (lf 8560118005452542083208) (lf 981897982156300482) (lf 9372026984762366017710) (lf 16107044871))) (node (node (node (lf 385055) (lf 128657088397396) (lf 385055) (lf 385055)) (lf 12148170899) (lf 50033349713947) (lf 3350935)) (node (lf 1269787) (lf 103916399583387) (lf 811075) (lf 3178821)) (node (lf 11476967587) (lf 97322144410151951708749891) (lf 7584194605) (lf 3473789)) (node (lf 129205167055019) (lf 15906480325) (lf 141303419314385) (lf 1187912))) (node (node (node (lf 1187977) (lf 131957099724906) (lf 1187977) (lf 1187977)) (lf 846777897163571348) (lf 1810525) (lf 3293455)) (node (lf 981886983818403986) (lf 68723570860085) (lf 1892455) (lf 3440987)) (node (lf 95119098552483) (lf 112163408068740) (lf 62129856929895) (lf 589829)) (node (lf 11611234469) (lf 14966972619) (lf 17181909224) (lf 116558433779736)))) (node (node (node (node (lf 1220741) (lf 12080185396) (lf 1220741) (lf 1220741)) (lf 11879702695) (lf 51132995624981) (lf 210015244632158)) (node (lf 117108257235091) (lf 31339638497305) (lf 995415378645057692) (lf 3195179)) (node (lf 6375612447) (lf 1135011022429913244) (lf 131957033582760) (lf 3457387)) (node (lf 8486285992611741450374) (lf 58829979623499) (lf 132507192058063) (lf 12080021511))) (node (node (node (lf 368669) (lf 138550948364346) (lf 368669) (lf 368669)) (lf 132503030849705) (lf 696393) (lf 141304224751857)) (node (lf 1253527) (lf 1116994424494424216) (lf 140202699612319) (lf 3277117)) (node (lf 270367) (lf 140200551866527) (lf 1071986469458690218) (lf 3408249)) (node (lf 58827026554915) (lf 7315497035) (lf 1974385) (lf 16912449543))) (node (node (node (lf 1302673) (lf 139652204838996) (lf 1302673) (lf 1302673)) (lf 12550824099) (lf 12765561280206010400794) (lf 3547567)) (node (lf 50031738707987) (lf 855787295844221098) (lf 7181459523) (lf 3211591)) (node (lf 15235080355) (lf 13624729795) (lf 139104396091627) (lf 3383707)) (node (lf 1417261) (lf 5436465227) (lf 8892402629997261095088) (lf 15435874321))) (node (node (node (lf 1812111379) (lf 136355548954736) (lf 1812111379) (lf 1812111379)) (lf 12416606359) (lf 6241869853) (lf 3227925)) (node (lf 6241394717) (lf 4094074909) (lf 13208364209366475784230) (lf 3375457)) (node (lf 774711505958748292) (lf 1630279) (lf 62129856897103) (lf 14630469637)) (node (lf 12685025453) (lf 16040845519) (lf 140754200363192) (lf 131951596797976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x41c078805f009d 0x10b2445c01f010e 0x141c14a488d8152 0x223e05f84388a0f) (w 0x22461ae835b0a79 0x180c449c65b0ea9 0x225e338805c912b 0x174326874d0ce1)) (q (w 0xebc1b24899800e 0x227618086049137 0x12f4235489f8aa6 0x159c2b2804e9143) (w 0x19243a586629147 0x150a452c0070086 0x1a453c4e7076a 0x193c33246498c92))) (q (q (w 0x22a633886658086 0x13a455c3ad009d 0x14fc2a28205079e 0x22be18a88a2915b) (w 0x17ba458c495009d 0x197438748b389c2 0x22d6077846e8e1f 0x1c5a45bc11705c1)) (q (w 0x1d4c39f48b98e5e 0x18c245ec70b1177 0x184a45fc5a30c76 0xf3c23948c1879e) (w 0x231631e86309187 0x1c6a463c22d00d9 0x14bc38dc74f0ebe 0x232626a854d113a)))) (q (q (q (w 0x232e26a854d0a5d 0x14c2466c5950a89 0x1512467c4d50a92 0xff446348d183b2) (w 0x1b8c3a586d6918f 0x235610581c491a7 0x193c32684d7000d 0x23061e688c08c9f)) (q (w 0x128c1e683d90a85 0x134c27848d7822e 0x236e1b884f291b3 0x99246ec75f0e21) (w 0x1a8a46fc24905ee 0x238634686a38e4a 0x238e12882af0521 0x1d8a45dc8bb0d61))) (q (q (w 0x5c13448e58e86 0x198435c48e78032 0x1a4a474c2c70d73 0x1cbc3a246938e76) (w 0x23b626984f291d7 0x10f2477c47d0c0d 0x237439e48f18972 0x23d63af875c91e7)) (q (w 0x13cc47bc70f0d69 0x23ee15c85fc91f3 0x23f612882ab0521 0x1cfc3a986b104d1) (w 0x1ade32f86b691ff 0x10f2480c3b508e9 0x23ac34c49038976 0x2416255862291d7))))) (q (q (q (q (w 0x181a483c4a70c45 0x242623e86590ea2 0x18ca485c7530ea1 0xecc23a490d8b3a) (w 0x1d7c39a490f896e 0x1a62488c5eb0d5e 0xbc430349138cba 0x944157828e922b)) (q (w 0x198439385c6922f 0xc4417049198eba 0x19843ae86229237 0x154c46c491d8d5e) (w 0x1a263a68688923f 0x19c602e80e30ce2 0x248631183ed0c41 0x248e32d87410be5))) (q (q (w 0x24963a087430d95 0x1984493c73d0be5 0x1d2c34349298eba 0x24ae49486228d0f) (w 0x1882496c65b0e81 0x15ac02748e591ca 0x24c63a9870a925f 0x1ac2499c9290c3d)) (q (w 0x23fc2f949358ea6 0xf961f2861e91ff 0x17ea49bc9350d91 0x14542fb4939855e) (w 0x24f6114806c9277 0x1bfe30f88f50dfd 0x130449fc5b10c61 0x250e49886949283)))) (q (q (q (w 0x251612c833b05c1 0x13ea4a3c1950a19 0x13f24a4c4d30afa 0x134c27c494b89a6) (w 0x1aca4a7c57d129b 0x15a449749519126 0x6c00c88ec925f 0x25564a8860692a7)) (q (w 0x1a5a4abc8f50e11 0x164430f46978e86 0x1a6e32f869a92b3 0x249c33087111295) (w 0x256e1ac8390924f 0x14fa4aec9530f01 0xbdc164495f8bda 0x17432b867892c3))) (q (q (w 0xf961f183e48caf 0x1b0233cc5530c09 0x190a360c6750e4a 0x237438449638a36) (w 0x259e15d85fc92cb 0x1d3a4b4c30111dd 0xa5c2fe496b91ea 0x25be14b85fa92db)) (q (w 0x19644b8c73f0be5 0x167c28546b18d62 0x25d60c6829092e7 0x17ca4bbc5750c3d) (w 0x197634c865d0e8a 0x25ca34cc4971161 0x23041db48b1871e 0x16840cc850c92e7)))))) (q (q (q (q (q (w 0x6e60ca81b892f3 0x185c30a849b125d 0xc7c024831c92f7 0xd6c1e5837a863b) (w 0x1b8e3a586e2863f 0x1c32312c32b0c49 0xdc44bec4ef112a 0x260604b826692ff)) (q (w 0x180a4c1c3010c0d 0x192c32449858a9a 0x192e1b884ee8c93 0x10a3a0c8950e81) (w 0xbac13246638cc6 0x261e14e88958492 0xe924c4c09504cd 0x262e2998531077e))) (q (q (w 0x26360f781e9069d 0x1932454c8a900b9 0x1524277464d8e9a 0x18124c8c4d5131f) (w 0x151c30c49938a9a 0x265e1b784ee932b 0x173a4ccc58709f5 0x10242e2499b8812)) (q (w 0xabc1288274933b 0x224e449870c933f 0x264a4d0c1a30b8d 0x1c3427849a39126) (w 0x269e3aa89a58cb6 0x1b3a4d4c58709f1 0x1da41a4865f8cbe 0x26ae27585ee8d9f)))) (q (q (q (w 0x18524d6c63b0c25 0xcac48249af8c76 0x26ce1dc84749363 0x13c24dac3b908d5) (w 0x1c2c27849b789aa 0x144a385c73f0cb2 0xba430c49b98336 0x26f6248846a9377)) (q (w 0x13e24dfc5790c3d 0x8ec2e349c18aea 0x27160b185ee9387 0x13aa4e3c17104d9) (w 0x17aa4e4c00f0022 0xb2239ac6610e6a 0x2fc06949cb85d6 0x273e270853c939b))) (q (q (w 0x1d8c4e8c7430e29 0x275604b826893a7 0x187a4ebc54709dd 0x196e38a865b0ec6) (w 0x23624ecc4490fad 0x27643f349db82e2 0x1f5e22587d68fcf 0x17da4e0c37f1381)) (q (w 0x277631c89d98a3e 0x13e2468c4e911a1 0x9924efc57709b6 0xad406949e182e2) (w 0x1e403b89e3817e 0x279e485870093cb 0x1f9c4f287d70f91 0x1f9e49187548faf))))) (q (q (q (q (w 0x1d042f949238c0e 0x27a64b5861e93cb 0xb824f5c0a901a9 0x16f429e49ed84a6) (w 0x27c63af872693df 0x1adc132475d8eba 0x27ce30381710eb6 0x1d024fac8dd0e9d)) (q (w 0x180a3a0c5f30aa6 0x180a32cc6590ea2 0x198638886610e9e 0x181a4fbc29d0be5) (w 0x255413249f985ee 0x1c6e38d853092ab 0x26ce00880ef1365 0x1c124fdc54b0c05))) (q (q (w 0x1c5c27c47058e0e 0x19cc02e47178e5e 0x27f62a489b68ce7 0x1cb24ffc32b0c41) (w 0x63c2864a018e5e 0x280e32d894e831f 0x1c5427c837f0869 0x16743184a058e86)) (q (w 0xc943104a078c76 0x134c2a9864a9413 0x154c330894e8c97 0x282e12885ee8cc3) (w 0x1d9229dc53b08e9 0x1d0c34247178e2e 0x1c363a1870c8d0b 0x17ba4d3c9a70c05)))) (q (q (q (w 0x19643944a0d84b2 0x8ec2e746598b8a 0x28460c284fc941f 0x2362509c6390c61) (w 0x9241324a1582ce 0x7c011842e942f 0x7c089892e9433 0x13e44b284ee9437)) (q (w 0x28761ad83b892cb 0x19ba50fc8f704c9 0x1354436466f8e96 0x287c4ed4a2189a6) (w 0x130c31a4a1f82e2 0xcec3194a238686 0xb40188438944b 0x1304261834100da))) (q (q (w 0x18f43eb86330c62 0x28a609a8436944f 0x28ae419843f1061 0x28b600f80230859) (w 0xcf4319497b92f6 0xbc49e4a2f8b4a 0x28c631e893a927b 0x17da39bc7370bd5)) (q (w 0xf4c2064a338c7a 0x28d6178883887a7 0x9e413a8113015d 0x15dc2a585c4946f) (w 0x4e41a24a398812 0x12c026831a9477 0x126c24c804e947b 0x1c564728714947f))))))) (q (q (q (q (q (q (w 0x239609a8139086d 0x81408488c1009d 0x185c520c46f08d6 0x1242b84a438922) (w 0x66c14a4a458096 0x29260ca828c948f 0x13c427a84d706e5 0x15b4026856e9497)) (q (w 0xb7c08488ac8adb 0x242c394456f85ce 0x171c526c605115b 0x294626984fa949f) (w 0x1fda1d8c3b106c9 0x27c43884a53889a 0x27c62a98a4e8e23 0x10d252ac4b90c6d))) (q (q (w 0xdfc30f8a57894e 0x296e12982de94b3 0x187a52ec1d905bd 0x29862558a5f8b0e) (w 0x180a531c1f705bd 0x56c16f4a6588fa 0x152442b4a6782ba 0x1b663a686d894d3)) (q (w 0xb7a535c08f04cd 0x1cec36d4a6d83ae 0x257e4af82de8db7 0x172326c64d000d) (w 0x14642ff46c18d82 0x293652685c48bff 0x1c0e396872f0e05 0x210a396c47d10a5)))) (q (q (q (w 0x1d4433c4a6f8892 0x1bf433546798ea6 0xc24133466b8086 0x12c43114751812a) (w 0x29ce184860694e3 0x7ec0ee4a758916 0x19be337805c94ef 0x29e62b08563009d)) (q (w 0x1c7253dc13305c1 0x1d0c359471d8ea6 0x14e629c84728d67 0x17f238fc72f0e3d) (w 0x16a429e472f8a32 0x171253ec3b309c2 0x1d7431043938726 0x2a061c7851294ff))) (q (q (w 0x1294541c04d0645 0xa6c1a44a85822e 0x9645244a87828a 0xc7e011831e9513) (w 0x5fa50ec3cb1439 0x840c0417f8042 0xdf6011837c8303 0xdea1bbc02306ed)) (q (w 0xbc0cf437b8046 0x1e603c8146833f 0x912010c0210305 0x7c059414780f6) (w 0x60e01888c68167 0xd20f0c1e111a9 0x1ec12340358056 0x1ee03d8242848b))))) (q (q (q (q (w 0x2ba058c01f0161 0x7c05640af803e 0x2b603e840c803f 0xde2015c02b006d) (w 0xc41c840238046 0x90e018895a806f 0x102a03ec07d07a5 0x6c1b9424780ea)) (q (w 0xde6014838686e7 0x5d20c4c0270311 0x5c04d41758032 0x8f6039823c8137) (w 0x25e21c3c4e11199 0x94c48d439189ca 0x102e12d8a4687a7 0x269a206c4d312c9))) (q (q (w 0x194400348c78aa6 0x194e32980068ca3 0x10a003c655000d 0x199c02146558cd2) (w 0x10e33680428ccf 0x172334c67500b9 0x1a3c093405d8cee 0x19b636a8356824f)) (q (w 0xf1a1abc6d306ad 0x1bc420c43c78dd2 0x17ae39c85ea8833 0x19b233ac7070df1) (w 0x1b44093466d8e0e 0x19de3af86f2824f 0x1bd2347c7530d75 0x1d4c1e346bb8ea6)))) (q (q (q (w 0x1b463a98736878f 0x17aa1abc74306ad 0x1d2c34e45eb8e86 0x19f63a6867c8d3b) (w 0x1c8234fc74d0d3d 0x1cec33f46d38e9a 0x194639d86508cff 0x194a355c7250d55)) (q (w 0x1c9432a46538e4a 0x19a639286688cab 0x1b92341c6fd0d05 0x1bf402e46d58dfa) (w 0x1e362800680bb 0x52021c6c50085 0x19400a402d805a 0xbe017801480cb))) (q (q (w 0x52018c0310029 0x18c00a406180c2 0x1b163ce801480c7 0x52372c7b10029) (w 0x1e8400a46e98f32 0x1bce3d380148de3 0x5237ac7b50029 0x1ef400a46f98f8a)) (q (w 0x1c1e3e080148dfb 0x52390c7ab0029 0x2403640158f72 0x2e005806c8013) (w 0xd2006c00d00d9 0x740154035803a 0xae3b786c4803b 0x1ba2036c7830dc9)))))) (q (q (q (q (q (w 0x1dcc37846c58ed6 0x1ba63bc86f28dcb 0x1be2378c7870de9 0x1e3c37e46f38f2a) (w 0x1be63c987068deb 0x5237ec77d0e41 0x1c0c2e740158f16 0x5bc46c45cf899e)) (q (w 0x514152834e8e07 0x14f40fd85448e0f 0x1c961da83648e43 0x1cde124829913c1) (w 0x9e413b820102fd 0x1cee0b888de8e73 0x15ca3a1c2b50fe1 0x144a3a5c53d0e42))) (q (q (w 0x3c23a6c031005e 0xbc14947538096 0x2544302475f805a 0xbdc2a9873b0ed7) (w 0xd6c1ba874a8f0f 0x1e4e060828e8f1f 0x1e662168115084d 0x1e763cc84a3084d)) (q (w 0x142a00ec0770039 0x112c426407789c6 0x11343fa47a19002 0x17ba3d0c7a10892) (w 0x9542f747a789ce 0x140c21c47ab89d2 0x131403381370b7a 0x112c42847b187fe)))) (q (q (q (w 0x153443b47b5900a 0x135427747b98aa6 0x264a3e0c6f10f7b 0x233643e87c585e2) (w 0x2356510854d09dd 0x3c248dc7bd10f9 0x15dc297495b8266 0x25e62a6887c92cb)) (q (w 0xcac311491b9236 0x278623e8862934f 0x133a4ccc4db1331 0x28e43fa4a47828a) (w 0x10e2545c7ff0ff6 0x76a546c031005a 0x1ac1fb85450e42 0x2a4653c853c951f))) (q (q (w 0x2a4e0ec8a790a7d 0x21aa54ac1990a25 0x1124405486b88fa 0x101c20288a8952f) (w 0x15be0ec856e9533 0x2a6e54683610871 0x2a7626084c30019 0x150254fc47d10cd)) (q (w 0xbac39b41cb8396 0xa9c14e88068e6f 0x2a8e34488969543 0x2476195891d0e6d) (w 0x67a003c0070dc1 0x19fc3334aa584b6 0x2aa606f88a4954f 0x17ca555c2b50bf5))))) (q (q (q (q (w 0x17b41474aad8542 0xccc19888a8955f 0x2ac61f880ac8663 0x38c04d867f0d15) (w 0x3e403f811b1567 0x99c1648a870692 0x8ec14c83468237 0x2ade32f8768956b)) (q (w 0x198a55cc117093d 0x102442446e38dc6 0x37444c4abb90ee 0x1c1a55ec417082a) (w 0x5b41324abf8476 0x2fc14742f385e6 0x2b0e11d83469583 0x1b42562c5871265))) (q (q (w 0x2b2626f8ac7882a 0x1cda565c0bf086d 0xa842f9873f126a 0x2b3e2258804959b) (w 0x2b4638382b51009 0x17ec42882b5159d 0x1d242f98ad3910e 0x20bc39b82990d6e)) (q (w 0x1ebc4544ad59036 0x15e42e247df8fbe 0x2aac3f74ad78812 0x2b6e55085f295b3) (w 0x197c5438ad9102e 0x188c3b18769125a 0x203c255832b05d6 0x112c4014add95aa)))) (q (q (q (w 0x1fe2570c84f15bf 0x24d43648a87056a 0x17ec195873705d6 0x2b8e48e84ab10ce) (w 0x1c8e2ae80430e45 0x2b7656e8acd15c5 0xa9c4954ae395aa 0x105c328492b8656)) (q (w 0xba44bd882895cb 0x1f441a683490476 0x1d0a573c5fb052e 0x2b9e2fd8ae7028a) (w 0x197c573892b1055 0x12ac19586230ed2 0x2b8c403882d1046 0x2a1c56c4ad595aa))) (q (q (w 0xbac31187690cbe 0x2b6640784ab0656 0x2b64571c441102d 0x112c4214ad9901a) (w 0x1acc39b4ae78fee 0x2472575c76315d3 0x19c0cf4aed8956 0x10dc1c68389098a)) (q (w 0x2aac3fc4aef8872 0x214c43384ab0886 0x2bae57589a70956 0x17cc39e88f5134d) (w 0xbca578cad90542 0x110442942f38492 0x2b645758af10956 0x2aac4024ad995aa)))))))) (q (q (q (q (q (q (q (w 0x2bc642f8aeb8886 0x217c5788441110d 0x207a56ccad515b2 0x2bce4108af1887e) (w 0xc6a56acad515b2 0x2b66102842b0226 0x256a57ac4910855 0x13c4608473010e)) (q (w 0x28645218af50226 0x124430b8613040a 0x2bde1fb8a1c9487 0x124430b8ad90c25) (w 0x228c30a4ad98582 0x2ace03f8ab295f3 0x125c45189b710ad 0xba430a86170a8e))) (q (q (w 0x1f6c38686b3142e 0x184a57dc1710efa 0x10d2520c6171482 0x15d442c85e11562) (w 0xcac1a386210476 0x2ac630a82e903fe 0x215c42c85791385 0x2ac42a388a3125e)) (q (w 0x2bec365872b0ec6 0x290434c8497092a 0x1f6c3be891d094e 0x26c33f86728fb7) (w 0xd2403f80f90466 0x99c1648347150e 0x19c610a867081f3 0x2b64406896f0fb5)))) (q (q (q (w 0x1fb4521885e8fb7 0x46a3edc2c10fb6 0x1acc124832b05d6 0x197c3b0868f0ec6) (w 0xad4401411b8ed2 0xbac49a86c9150e 0x22242fd832b0e6e 0x1f6e56a87db1032)) (q (w 0x99c3f6c08f0855 0x5c427a4ab18d66 0x5c43588a1695f7 0xcac17580f895fb) (w 0x24d4347865f0492 0x3e62f9873f0e92 0x1f6448e84b1095e 0x2bfe40682a10f52))) (q (q (w 0x2c062aa84070b89 0x2b6656c8aff10b5 0xa8430b82e915f9 0x206c42f88870922) (w 0x12c407c4ad995b2 0x46c310862307da 0xa843f487bf0656 0xb3403f80e281f3)) (q (w 0x1a26344869f038e 0x1a7e13380fb0591 0x114440c80f91109 0x34004802e81f3) (w 0x2b6407c888895ff 0x2a8a07ccad50fb6 0xd1c03f80e30416 0xbac16482c704ce))))) (q (q (q (q (w 0x1d8c35982490656 0x1da432f87610d1e 0xbd404c82668fb7 0x101c1e34aa38492) (w 0x8f4242839d0aaa 0x1944355865506da 0x534071868b0d1a 0x285c133805b00fe)) (q (w 0x1f6c1a382c9058e 0x1a3c124832b05d6 0x2a8c3b4865f0ec2 0xd2202dc7630d66) (w 0x16a1b6c2eb027e 0x114450b836d02e6 0xcac3cd876d0f96 0x197c3b186b305d6))) (q (q (w 0xcac311896f0ed2 0xcac02d8620873b 0x1e6c3b687cb08a2 0x290434c81df0962) (w 0x1f343b7839d094e 0x13a40e7853e80b7 0x2a34242c8a3078f 0x11d41fa835f0772)) (q (w 0x10d405e80b901e2 0x24dc13346ab886e 0x1fbc04bc097150e 0x15d430e82eb0d56) (w 0x125412482c100b6 0x129c5208699092e 0x25bc3e6876f073a 0x104426f85ea80b7)))) (q (q (q (w 0x108e21184f4873b 0x9a226fc17100b5 0x151c38682490846 0x1acc50b82e90c2a) (w 0x108e26f89ff0ec6 0x11e02386ab0ffd 0x137e07188e1038d 0x269a355c6b31129)) (q (w 0x16c0b886ab0ec6 0x2b41f784748fb7 0x8ec02348958bc2 0x15d4023ca87068e) (w 0x1b2416480d7112a 0x1abc49a81ff0d72 0x28f424b8a170636 0x92430a861305d2))) (q (q (w 0x225616087d70aea 0x1e0e497893b0f05 0x1e0c3c580470d31 0xbac1a38a1f0476) (w 0x9241608495092e 0xd22023c5470aea 0x35c23744cb8996 0x11c30b82e90592)) (q (w 0x225435586bd0d96 0x1f5c3ed84a70c3a 0x16c21181710492 0x71a023c05b0532) (w 0x1a3432886a3073a 0x38c3dd805b8d16 0x8cc0a680930882 0xb241638a1704ce)))))) (q (q (q (q (q (w 0xcac175836d068e 0x1da432f87610d1e 0xbcc551824911ce 0x269c1cec7630d66) (w 0x5c4571442388a2 0x1b24265461d808e 0x108c30e8a17126a 0xcac175804715c6)) (q (w 0x132e26a88788847 0x187603780730359 0x1aae0cd838f15fd 0x11c57182990845) (w 0x11045758886808f 0x25e17580968847 0x3e456a80470845 0x108e2538aca808f))) (q (q (w 0x1cdc35788f50c46 0x1e2e40c87838656 0x19323edc15b03b5 0x200a208c4110826) (w 0x22243c588958886 0x1d8a023c0f9008e 0x136432740f99562 0x209c2bc88288c9f)) (q (w 0x2bc452188208f17 0x2b5402387d1105a 0x1acc39d40478582 0x27e4473c75511c3) (w 0x38a4b7c4871277 0x92455182670126 0x26604c826a9483 0x17ac351852d038d)))) (q (q (q (w 0x29040b4841d0d1a 0x92450b82f304ce 0xbdc14c82150d66 0x10fc405875508a2) (w 0xb1c31086230962 0x1d3c35c88f50592 0x92417b848713f2 0x1a8e1508afc883b)) (q (w 0xbcc0f388e90d5d 0x38c049826a91d3 0x14b40e3803f02da 0x1ae416482c702a6) (w 0x1d543a786b30bd6 0x238435e416d8492 0x92417b8215058e 0x1af647087628a5b))) (q (q (w 0x1076023832b0839 0x107440d829912dd 0x1a34071441d808e 0xbcc133865500fe) (w 0x2b2c3fb48e18492 0x14a629481c692df 0x9742138359005d 0xa3c21c829304b6)) (q (w 0x161c4384a43817e 0x5c43f6826a9547 0x2ac644986048fdb 0x129c56ac11b0c45) (w 0x2b8e2288ad992de 0x23a2553caa70135 0x238416448e98492 0x1d8c3b086b30d1e))))) (q (q (q (q (w 0x199444b852d0c42 0x27e4302848911d2 0x12bc258824905ee 0x238604886708a5b) (w 0x99c16482c70c42 0x1d3c35986b911ea 0x92417b852d0eaa 0x1d42296c4af0962)) (q (w 0x14b43a8ca7512a2 0x92435e862315c6 0x1ea43ec877b08a2 0x1acc35c869e8d7b) (w 0x1a7e53a87550e9e 0x27e235ec2990d79 0xbdc34f48e9898e 0x3e4311469f8492))) (q (q (w 0xbdc4fc847711d2 0x1af447380f98492 0x239e21188008d7b 0x2c37a4ae38bf6) (w 0x9ac03f809a95d7 0x1f94333867f02e2 0x12240f385fb0f1a 0xbdc4fc8a750c0a)) (q (w 0xb24163890b0492 0x1d8c3b086b30d1e 0xa8414f8ae30c46 0x92417b86bd052e) (w 0x188403f86708d7b 0x23d413382c9058e 0x1d543a786b30d72 0xbdc25884af11d2)))) (q (q (q (w 0x1a7c3cd87cb0492 0x264c02b81c68ce3 0x1954352868d01c6 0x53403f84890cd6) (w 0x27e416482c703c6 0x242c3478a1704ce 0x188c3b187610d66 0x92417b869f0ce2)) (q (w 0x1fba338c76d0f96 0x2b8e15188e98846 0xa5c55085fb102d 0x11c19586bd0ce2) (w 0x2bf220ec41d08a2 0x11c40d8ad305ee 0x107440d8299083a 0x27e44b58622883b))) (q (q (w 0x1cb2338c47d0956 0x2bbc3af46bd890e 0xa4c147825b04ba 0x242c4fc472d817e) (w 0x2b4e20e8adc8ebf 0xa6440d886b1275 0x11c20e8ad31036 0xbc40a28348883b)) (q (w 0x2b4e1e480ac9277 0xbe456ec55b0c09 0x131e26389a685f3 0x1fc2211c423134d) (w 0x129c2268aef9596 0x2bc4495880695e3 0x2bc620e882f1056 0xa5c57ec32b1275))))))) (q (q (q (q (q (q (w 0x156c3814b038bf6 0x1d6c32f8b028e07 0x131c55587f1122a 0x1074023882f15e2) (w 0x2aac58187f0898f 0x2bc426387690cbe 0x11e20e8047105e 0x129c2208acb1001)) (q (w 0x10764d384a712de 0x25a263c4411019 0xbd44c440978492 0x113442d42f58492) (w 0x199220ec41d0886 0x1104433496f878a 0x18624c4c4ab10a6 0x17c17483b91146))) (q (q (w 0xd6c1e5826700d2 0x23c083808701e2 0x109c215846f08d6 0x211402fc4911432) (w 0x924160873f126a 0x2bc615085f3094e 0x203c57186b100bd 0x129c12482c115e2)) (q (w 0x112442784490956 0x41c00f46b1883a 0x31421b842b0182 0x219c248846f11ce) (w 0x1b22571c4a70956 0xbac54382c90d1e 0x2b8c4424af18492 0x7a20ec41d0d62)))) (q (q (q (w 0xa32358c107010e 0x2b2c3e34ae3832e 0x17bc2748a1c9607 0x2c164ad825b08e6) (w 0x11ca583c5bf0c89 0x1ac42394b098266 0x107620e89a69617 0x2652586c0db08b5)) (q (w 0x17ba4cacafb05d2 0x2c3e12d8afb89d2 0x2c463b1892d1559 0x10e41ac8b050061) (w 0x286456584b7017e 0x10ac04f80a7084e 0x2c443f78b058922 0x1e82589c2c1089a))) (q (q (w 0xa6408d4b15818a 0x20041608b04962f 0x2c1620e8b13162a 0x2c1440c8aad1109) (w 0x2c1620e8763125a 0x1ab2588cb110839 0x82c11e809b0d06 0x99c0f480db01be)) (q (w 0x261c16482c7068e 0x924550832b05d6 0x1d8434787630d66 0x13120f4c7690cbe) (w 0x2c1c0f4420b87f6 0x106c0238b11101e 0x7a620e8b05089a 0xcac341c2eb150d))))) (q (q (q (q (w 0x2c1e23f8b0c960b 0x223a586c91d102d 0x7a45864b1186fe 0x239c14f805e961b) (w 0x7a440b888510ce 0xb0458684a70956 0x10743b186b30492 0x7a612e85ee80bf)) (q (w 0x1d8c4968aad098d 0x216c228839c898f 0x107402f84c7102e 0xe744c4891c873b) (w 0x17c20e84c7102e 0x17c26388170532 0x1804320405f883a 0x11aa02fc04700be))) (q (q (w 0x1ac4237439d9612 0xd641bb441d8856 0x1842428a1c898f 0x222c078804500d2) (w 0xd6c35880a7013e 0x11bc21584270796 0x286431184a708d6 0xb042ba8b170922)) (q (w 0x9aa022c4510836 0x23c1b38171132a 0x1c34359842b084e 0x124402286210ec6) (w 0xb1a022c32b0492 0x1a3c17a826711c2 0x2bc436586c90d66 0x92414f82eb160a)))) (q (q (q (w 0x18843f487bf08a2 0x121631184b11242 0x129c2428acb1005 0x4f44e644858c46) (w 0x11458b8484827b 0x11620d84510656 0xbd4133809101c5 0x1b2c33486b30d1a)) (q (w 0xbac5828af10b0a 0x12c43d687dd10ca 0x188c31089210956 0xa7c31f832b0492) (w 0x1da432f8b04890b 0x11c02f84851117 0x12ac56587f8890b 0x12141958623094e))) (q (q (w 0x192456481c691c3 0x247604d867b0d3a 0x50c119807f02d2 0x285c16482c705e6) (w 0xa641a4834704ce 0x1edc3c4832b05d6 0x2626347824910ca 0xcac4cac2eb1569)) (q (w 0x1acc32f8989139b 0x23843b187610ed2 0x17c023863f090a 0x8cc48e44858836) (w 0xd1c0b480db01be 0xbcc16382c9160a 0x1a3c32f8a1704ce 0x1d8c3b087690d66)))))) (q (q (q (q (q (w 0xcac17582990c46 0x1efc3c888690956 0x92420d8045090a 0x2ba43658b04808b) (w 0x108e21187fe890b 0x1fc07d816909bd 0x99c50b82c9058e 0x1b24359868f05e6)) (q (w 0xd1c2c285790d96 0xbac14c823b0c42 0x108c4d384b10656 0x2902211c4510492) (w 0x8cc03f816900b6 0x285c16482c705e6 0xa641b6834704ce 0x1edc3c4832b05d6))) (q (q (w 0x16e359824910b2 0x16a119c6df06f1 0x1da4347865f139a 0x121421187630ec2) (w 0x2bb4432405b88a2 0x1f7434488968847 0x12ac2c285790f5a 0x248407d81690246)) (q (w 0xbcc16486230c42 0x1a3c47a8267142e 0x1b2c36486c70d66 0xbac14c823b068e) (w 0x18fc02d84230656 0x10fc427405b8492 0x25c3c1880285e7 0x16c42e832b0532)))) (q (q (q (w 0x11602f8047008a 0x27c50e8b0f0055 0x10ac213835b07ee 0x35c248847308de) (w 0xcac3b0868f0592 0x2c143f7824905d6 0x82a02dc7690cbe 0x1cb405f843911ca)) (q (w 0x1fbc02d82b51596 0x188c3b4865f160a 0x17c40c832b0ede 0x29c078405b808a) (w 0x10ac09780890d62 0x203c248843708de 0xb0402d84a70956 0x1e202dc0451032))) (q (q (w 0x10fc4054423821a 0x25e14d809689bf 0x11402d84df1019 0x16e225884a808b) (w 0x23c26fc4770855 0x1b7e03a8a988d13 0x9aa396c47d13f1 0x25623c1c0170032)) (q (w 0x1c5e2c883850e2e 0x242c4fc84770fd9 0x188c3b187610d66 0x1fb617b82490656) (w 0xa7c3ad865f1275 0xb22470c29f01f2 0x1acc35c82671566 0x1a7c07c87550e9e))))) (q (q (q (q (w 0x12c419588e10532 0x92420d87ed0956 0x1f6207cc04505ee 0xa7c4c0469f8886) (w 0x1dec3d4852c8fdb 0x1a7c12487510ce2 0x25444fc452d853e 0x1d4624387ed0d3f)) (q (w 0x104407181690131 0x1a94346816d0826 0x1e0c02e8669112e 0x85416487550d66) (w 0x9243a786b9058e 0x5a656587968133 0xa7c338852d15a9 0x5b617b82490ea2))) (q (q (w 0x5b4338829915b1 0x5a45818098842b 0x24843108123094e 0x1ae447a82c90c46) (w 0x85424389f90e9e 0x3e4195867102da 0x26602282f70492 0x3e617b86790ec1)) (q (w 0x17bc045825b0055 0x204c408838d09c2 0x15e42be8435086e 0x3e43118621094e) (w 0x13c1e584728117 0x17641358167040e 0x109c2fe808f014e 0x151c06b81bb0856)))) (q (q (q (w 0xb2416387ef08ee 0xa5c14d89f90c0a 0x46c359890b0d1e 0xbdc12487630ec2) (w 0x203c20d876f0f9a 0x1b2423b875e81f3 0x31414d893b083a 0x3e431184a711d2)) (q (w 0x203c0458815063a 0x11c160832b0ce2 0x264022860100be 0x25c56587ee80bf) (w 0x23d41958623094e 0x203424389f90e9e 0x116022809900be 0x214202fc1530a51))) (q (q (w 0x266443808b8892 0x110442f40f9808a 0x54e0a2809a8237 0x2b44019813d1009) (w 0x1b240d68707069e 0x1cdc35a89351226 0x8ec14c82eb02e2 0x3e440d863f1106)) (q (w 0xce02280471112 0x224429f81610e99 0x21d42ca84e10bde 0x109c04f836711da) (w 0x217c23b879509be 0x23342a387b5090e 0x1c3c3ad89f90c0a 0x1cec44186b50d6e))))))))) (q (q (q (q (q (q (q (q (w 0x206c17b878702e2 0x5864f384ce81f3 0x206c019829901f1 0x1ac42174033808a) (w 0x2bd456586b081f3 0x12ac411849108de 0x20bc403892b094e 0x5a6019882b0066)) (q (w 0xd6c0b6c3cb06ed 0x208210ac427035b 0x20b441581690882 0x5141a641698066) (w 0x1554332431d854a 0x17342c28583112e 0x4fc40f84091336 0xd1c1a682ef05da))) (q (q (w 0x8ec3e7879f0ee2 0x197c3b28a01100e 0xbb619586230ed2 0xd2c177c4771375) (w 0x266c2a3813d099e 0xa5c40f8409003a 0x197c18e87f105da 0x1d9c3b48a010e0a)) (q (w 0x8ec19586230eca 0x112c577413d900e 0x20a409e84a7103e 0x11c41681690c7e) (w 0x207a09ec033105e 0x190402341698892 0x2362176c13d0c02 0xc764a485531342)))) (q (q (q (w 0x181a208c25b15c5 0x11a17dc48b05f6 0x11e09e86010c86 0x13ec0d181a5068d) (w 0x68e41284d311da 0xd220d2c2a515f9 0x17f2209c297099a 0x73c45544cd8a2a)) (q (w 0x1b94274853f0a7a 0x20942c388271122 0x1dcc2ba8413099a 0x27c213832b0fa2) (w 0x1fc423b842b014e 0x104c26681a28a53 0x69421383670a52 0x11f42a388211046))) (q (q (w 0x24543028477090e 0x1c344e8890b0cbe 0x188c3b187610ed2 0x68e19582f1100e) (w 0x133423683f50485 0x2f405380cb01e2 0x109c21a8085083a 0x121c410842b086e)) (q (w 0x69457740cb88ee 0x32c48a875b0cbe 0x68c25384ab1046 0x201c09e82ed008e) (w 0xce1608033105e 0x1872023c5790c41 0xdc44c840cb82e2 0x68e2c28620827b))))) (q (q (q (q (w 0xbb603a80730b99 0x104e4c88957137d 0x187c4df857d10d9 0x11b60b889fc883b) (w 0xa6c4c045298e1a 0x37c06d809a8a5b 0x5340f181c68b07 0x19a645d82668b0b)) (q (w 0x109a259c4b30c3d 0xfec121467186ce 0x165428646798872 0x2c006802c8d6b) (w 0x156c1b488a48d6f 0x92c27884f30ab2 0x99404a80910bce 0xa6c359870d04da))) (q (q (w 0x93413347518602 0xacc0db475f8122 0x49444b41b7832a 0x1394378476f87d6) (w 0x16c431b477189c6 0x1c442e347738982 0x154c10b820f1292 0x11dc21347118afa)) (q (w 0x180c1b387d90f07 0x1c3448584ef0c96 0x154c176872b0e52 0x19943b7478789a6) (w 0x7bc1b781050e22 0x254c30186050c42 0x242c47a88d909de 0x1cac39487270e1a)))) (q (q (q (w 0xa42be84d30aa6 0x1dbc1cb85c48edf 0x15f43c3857d0aa6 0x28041c984ee8edf) (w 0x187c3b187650e1a 0x15f426985530ede 0x1a4444e81748727 0x52c1e081050cd6)) (q (w 0x180c30282ed03de 0x13bc4a98949063a 0x27444858a0111b2 0x1d8c3b087650e1a) (w 0x5d62be84d30aa6 0xc761f5835106f1 0x1c3c3ab84c90c05 0x195c370831d09de))) (q (q (w 0x134c2a982ed0b8a 0xa43108711024a 0x5d430f83eb0726 0xabc14641258afa) (w 0x1b642108372863b 0x180c1a882330782 0x1ca4386890b09de 0xe4c1f581250e56)) (q (w 0x5d430f84d30aa6 0x13242e241258afa 0x13e433089d10e56 0x15f40ba861f024a) (w 0x1b42092c55309a6 0x2b720bac4d90496 0xef41b94233860e 0x108619d82de8727)))))) (q (q (q (q (q (w 0x13c4264c5e704c9 0x1a4638686b30cc3 0x270c36cc9310e51 0x19c633884ee8dc3) (w 0xc0414c81710d21 0xb941128a768e1f 0x7e4173471193da 0x39c239476f85c2)) (q (w 0x13c1eb86128f0f 0x1e561898315147e 0x1f3618b8319009d 0x26da3e8c0a904ed) (w 0x4b403c47ed82e6 0x22ee31c85fa9157 0x1d3a466c3f708e5 0x4a403c48e18e6a))) (q (q (w 0x1812474c0d501a2 0x1dac133491d8eaa 0x28b421f877c8ed7 0x121c4fc47798ef2) (w 0x24ae11d81a68efb 0x19224a8c2bd0bf5 0xb8a4a9c4d709b2 0x17ca4abc1390266)) (q (w 0x26060b8870b8e16 0x9924c4c1d70a7d 0xd1a4d0c17305fa 0x29c24dbc34d01fa) (w 0xca41b643338666 0xc9425386368653 0xe961a983a486db 0x38235fc6550d7d)))) (q (q (q (w 0xf0430149bb80fe 0x279e2c6866e939b 0x260a4fec4430d89 0x286613386b30eaa) (w 0xd1a516c1dd05c9 0xcf41734a418602 0xfac27c4a7183ae 0x2a660eb82e694ef)) (q (w 0x1732556c5170a19 0x181a559c23b0812 0x8341a34ab58902 0x5440a582649593) (w 0x2b2610b8ac895a3 0x181456ac90b0d91 0x67a56ec34715b3 0x174c31a4ae38452))) (q (q (w 0xa2c21e4ae98c6e 0x47408f862295db 0x16b425e8636823f 0x11ac1ff853c95df) (w 0x6de28c81b695e3 0x1882581c63b0c69 0x49400a4b098b0e 0x2c4e0618294961b)) (q (w 0x2c561758249143d 0x5be11b816f034d 0x9b20d3c6c10669 0x251a11bc2fd02e6) (w 0xc0c30246c18a2e 0x18ec31943038ab6 0x2c662d38632962f 0x262627085ab1311))))) (q (q (q (q (w 0x9a234fc69f11bd 0x182a46fc16b0496 0x1384289460b8602 0x2a363bc8a8c9637) (w 0x2c7636284430df9 0x9dc13d82b902fd 0x2c8608580f2963f 0x1de401680310879)) (q (w 0x3c2592c4c51647 0xf2c1db4b278212 0x2cae1eb83769653 0x2cb608b810b05c5) (w 0x228a457c779115d 0x1de402748a38ef2 0x1a663bc8698809f 0x28da497c779125d))) (q (q (w 0x1de453c4a378ef2 0x28fe3bc8a3e94f3 0x1d3254dc7791535 0x1de4018474d8ef2) (w 0xbe3bc802e8063 0xb2032c77900c9 0x1de4030402d8ef2 0x2a463bc8a9080c3)) (q (w 0x15ba031c77900c5 0x1de4549456f8ef2 0x2bfe3bc8afe9527 0x290a355c7790d55) (w 0x1de457c4a438ef2 0x1ade3bc86b695f3 0x1e523e6c7790f99 0x8e445447798ef2)))) (q (q (q (w 0x2cbe2bb88268f2b 0x2c00680090d89 0x233423747c98f92 0x17cc45e8990919b) (w 0x6c00c84f49663 0x47c10888969667 0x2a32108c6211242 0x265a12bc25504ae)) (q (w 0x132427949218ab2 0x185a4cbc70d0d66 0x24ba18cc8a30632 0x2cd630b8613062a) (w 0x2b9259bc2530fa1 0x45c0274ae5882a 0x3ac2374b3987b2 0x146447d4b3b8976))) (q (q (w 0x68e10781a2967b 0x13a59fc205009d 0x2cfa187c30d061e 0x2cfe13c82750226) (w 0xa3a5a0c1d90a85 0x5b25a1c29115c6 0x15242974b459122 0x296e1888a5a968f)) (q (w 0x9a25a4c35f0a79 0x10aa134c4f30bce 0xd745954b4b8152 0x2d3e1ae8376969b) (w 0x13ba5a8c48712fd 0x10241b885c50db2 0x1ca448589fa96a7 0x11ca5aaca39090e))))))) (q (q (q (q (q (q (w 0xd741bd4b5781de 0x2d6e56a834896b3 0x180a4bec55312f9 0x15342784b5d8ab2) (w 0x2d8607782e496bf 0xd1a5b1c8bd09e5 0xd8401b4b6583da 0x9e40428a3696cf)) (q (w 0x2dae11d834e96d3 0x17125b6c3b508d5 0x18121f1c3e307da 0x1c3c3aa43ed85e2) (w 0x2a94149470f913a 0x8d43ca4aa5851e 0x2dbe15a85fc8f2b 0x17ba246c48d0c0d))) (q (q (w 0x3fc1a44b7184a6 0x2dd628d88fa96e7 0xda5bbc55f0c25 0xb742f74b7986be) (w 0x15e453f89c285bb 0x2dee2ab866294ff 0x13325bec2a70be5 0x94418e4b7f855e)) (q (w 0x2e061978622863b 0x7ac11e4b838962 0x7b40f9834e83d7 0x28464e88a10970b) (w 0x164c310821714a1 0x13640a584f0842f 0xdc4243897c8297 0xd3c107823c970f)))) (q (q (q (w 0xa74133420f8692 0x24c449a86609713 0x2e2e0c6828c8cc3 0xc2a5c6c0a904f5) (w 0xc4430c430b8d7e 0x2e3e0ab817e8d7f 0x18125a8c4d316a1 0xadc13c4b9185ee)) (q (w 0x12bc4ac4b938152 0x2e5e17b876a972b 0x28dc5b4800f1685 0x3c00f4b9984a2) (w 0x2fc15682909737 0xcec1464b9d84a2 0x2c57f4b9f84b2 0x24f63eb893c95ff))) (q (q (w 0x21c25d0c09f0119 0x1d325d1c817032a 0x1f5c004800d0016 0x24006806c974b) (w 0x1dc25d3c7d70016 0xfd45bc477189c2 0x1f6e11187da96f3 0x108202fc1e700bd)) (q (w 0xd4c1c941e784b2 0x10862d38b1a8727 0x2a525a0c4e91681 0x136c4d44a9589ca) (w 0x2a3e1ff8a8e9353 0x2d1a58ac2991629 0x1e043ef4b4789aa 0x1e3e1ae878e8f03))))) (q (q (q (q (w 0x1123efc2a11301 0x186c01940458c36 0x25fe269897e9303 0x127624e804b0941) (w 0x12862da806b0b6d 0x16d63eb8107009d 0x1fb22dbc25d0f25 0x148c46a47938aa2)) (q (w 0x11613180448fdb 0xa5246ac1a11301 0x2c004802f005a 0x26063eb84c3153a) (w 0x10da57fc7d715fd 0x8ac57f4ba98186 0x2eae09a81828457 0x2c00680090df1))) (q (q (w 0x16bc3194bad8fae 0x13042d68630975f 0x2ebe1a08bae9763 0xacc173815b033d) (w 0x2ed608983229767 0x12925dbc1910519 0x11d4235810b07aa 0x10fc4234bb9863e)) (q (w 0x20a459788249777 0x2ef622187fa965f 0x21525dfc4d309dd 0x2435b4bbd977a) (w 0x2240784bc18fae 0x2f162a9883a9787 0x3c25e3c0490949 0x2f2623a846b0216)))) (q (q (q (w 0x180a5e5c1711011 0xf341dc4bcd91c2 0x2f464b589a6979f 0xe6c4654bd387da) (w 0x2f5e4f4898497ab 0x18a636887610c51 0x25ae4ff896b07d9 0x1b7a5ecc1bb0a61)) (q (w 0x7d403d46df827e 0x2f76092882897b7 0x2b4a5efc0331039 0x4d404643ef87de) (w 0x2f860c28a5095a7 0x26ea5f1c5a30c61 0x48e22f84590246 0x2f0a4ddc0e705c9))) (q (q (w 0x16cc31b4bc3825e 0x2f9e060829497cb 0x2fa61fa835f076d 0xc663eb83190c25) (w 0x1504274822503b5 0x89c0ed4beb8a7a 0x29ea0edc5430a7a 0x42c5e14a7b8272)) (q (w 0x11d4478846b17db 0x143c5d5850c97df 0x14fa5d5c7d70522 0x9f25f8c7d71146) (w 0xc825f9c2050406 0xc3a5fac201022e 0x8ac14a430f8fae 0x2a7437a4bf78c66)))))) (q (q (q (q (q (w 0x1f5c26184c10016 0x25fe2a6897e97f3 0x2fe426184c10011 0x345754bf98fae) (w 0x80c13d4aeb8fae 0x1f5c3e6861517f7 0x1d7e14d875e97fb 0x2d7a5ffc2b11581)) (q (w 0x4442154b5f89aa 0x123c0274c018152 0x1502601c7d70926 0xc42884c058abe) (w 0x2bfc004800d0016 0x7cc1324aff8fae 0x2c82603c17311b2 0x2c8617282df0262))) (q (q (w 0x228a457c7d7115d 0x1f5c02748a38fae 0x60e3eb8182809f 0x1a6201ac7d70069) (w 0x1f5c49746998fae 0x25ee3eb897a925f 0x29e250dc7d71435 0x1f5c51f4a798fae)) (q (w 0x2a763eb8a9c947f 0x22006c7d70019 0x1f5c00540098fae 0x2a463eb8a908017) (w 0x2a4a2b7c7d70add 0x1f5c3554a938fae 0x2be63eb8af88d57 0x1f3235bc7d70d6d)))) (q (q (q (w 0x1f5c3bc47cd8fae 0x2cd63eb8b348ef3 0x2ce259fc7d7167d 0x73416f47d78fae) (w 0x13c09883131673 0x7cc5b24c0981e6 0x264c2a6871a83e7 0x18ec59a471b89aa)) (q (w 0x25ec1898a3e96cb 0x22a25b2c63b16ca 0xc4c0274c0b873e 0x3ca607c315181b) (w 0x18ca608c2e50262 0x24b44fb4c138b66 0x7540054c158ec6 0x305e2a98a6483ab))) (q (q (w 0x244639b84d31221 0x185c30985690f99 0x161c32d89988ad3 0x184c24c87cc8cb7) (w 0xacc2fe4c198c2a 0xd1c49b82649837 0x84407f896e868f 0xd2444e898303da)) (q (w 0x1b2c3aa87631482 0xeb402741ed8602 0x846237846b01ce 0x25be2ec85d5040d) (w 0x2f0260ec1950521 0x307e51786330b46 0x133a4f3c58f13cd 0xcec31b46ff8dfe))))) (q (q (q (q (w 0x308e54e843c9843 0x30962d885b31781 0x309e0ce83410519 0x5fa614c90b14c9) (w 0x28de51b80af0092 0x30ae27284e30059 0xbc449d89090d91 0x674355843c9213)) (q (w 0x2e94280843c9277 0xaac60e4c2d95fe 0x16c45404c2f84a2 0x2a060cd84e50016) (w 0xe341c780090061 0x9441558a489863 0x2f665ec82de9867 0x130c06185090879))) (q (q (w 0x16ac2d48bc0986b 0x30de060843c8b57 0x30e6004800d0de5 0x30aa61dc2210bc1) (w 0xe342894c3d8182 0x3106115850e987f 0x336158801d0199 0x2c4a621c3010691)) (q (w 0x30fc0164b138686 0xa545f38c251856 0x30c6124c459626 0x311e1c68030984b) (w 0x2ab2624c3b50a79 0xe246114aad8b3a 0x6441494c23801a 0x7a626ca9d1897)))) (q (q (q (w 0x109a627c42d0f32 0x60c21d4c5186ba 0x18d43188343184a 0x315635b8c2c98a7) (w 0x138c611828b0a25 0x2a046188c5500ca 0x308e1a083430c5a 0x30942058c470879)) (q (w 0x2f9a611cc230c6e 0x30dc12e86370a12 0xd041a18c3098ab 0x31560078c3718aa) (w 0x308e62a8c2318a5 0x16cc54e8a811519 0x2e9254ecc230986 0xd0454086b71536))) (q (q (w 0x13042618a9d0c66 0xd045fb46b79846 0x1adc060825d0012 0x1ade61184c10986) (w 0x974004819d17cd 0x31142198a949503 0x144a54ec19d052a 0x17b412d8c45988e)) (q (w 0x1304540819d153a 0x17b45d24a9d8986 0x18bc3158a9d1302 0x18ae26184c10d6e) (w 0x7e40ee46b79846 0x4cc12c82e714f6 0x11b42a486e098a7 0x97412d8a8c98ab)))))))) (q (q (q (q (q (q (q (w 0xafe05b82be98af 0x2b0a07ac10901e9 0x36c5544c59854e 0x1b7e36f834c9553) (w 0x2f0219ac6c30669 0x10dc1c786c3817a 0x5f413e4c5b886a 0x10ac1ea8a3f0f9a)) (q (w 0x9e262ec88d0152 0x169c31b4c5f8bda 0xa743f3889e98c3 0x3196076846e98c7) (w 0x319e4668a1d08e5 0x15ae18b856b0c29 0x13ea61cc00b1871 0xfec5b3458b8b16))) (q (q (w 0x294447985f298d3 0x5c414c81a891e7 0x4d409782e68353 0x26ee18789ba98d7) (w 0x94c29f856114f2 0x13c1d68a9098db 0x31c6607861898df 0x17ba639c4b708d5)) (q (w 0x11a421a4c7589ca 0x23364668c7307ea 0x1ff2639c25f0bdd 0x2a8c43c4a8b9516) (w 0x2d8e5b185f29547 0x1ffa63bc4e518e5 0x31e641d8829012e 0x20dc41286830ff5)))) (q (q (q (w 0x34c08680b098f7 0x264443d40b181a2 0x258612489609323 0x10aa4c8c9911101) (w 0x20fa63ec0f1020e 0x41c0784c7f8066 0x320e092883a9903 0x32160198841106e)) (q (w 0x321e09c813108e1 0x322611682250a7d 0x1ee443d85491101 0x323600980229917) (w 0x319a647c1d302c9 0x19c646800f18fa 0x31f42748c8898fb 0x32363868b5e98fb))) (q (q (w 0x17ea55bcab70349 0x4c42374c918c86 0x31f40054c938272 0x2a63ec8cd1926) (w 0x23346498c95866e 0xd6401148cd98fa 0x12c026832098fb 0x246e48d8888992f)) (q (w 0x2d4264cc12510fd 0x2144444887512f2 0x1ee43024c9b90be 0x21ec4c78880993b) (w 0x327e3178640931f 0xa1c016835d0bdd 0x11cc63e84390112 0x21c6404c7d863e))))) (q (q (q (q (w 0x31f64668c7c9903 0x222444184d5170d 0x328642f887d10a2 0x34004875306f5) (w 0x328e3b086228ea7 0x11cc652c0ef1519 0x32a6640842a994f 0x31f663e8c670262)) (q (w 0x21ca655c2b704ed 0x269a656c87b0b0e 0x112c3fe4ab7956e 0xacc2fd4caf9092) (w 0x3041c480309963 0x2a32659c4351782 0x12dc65ac00d0012 0x2f2e5e5881c996f))) (q (q (w 0x19265cc25104f1 0x2a3265dca1d06b6 0x147265ec5ef06ba 0x32f265fc6410bc2) (w 0x233463380ef05b2 0x2d5441042d998fa 0x20a4412881f104e 0x272e12489ca98fb)) (q (w 0xa4265ec9d31351 0x20ea5b4c25116d2 0x20ba660c8370afa 0x16ec5d2478b8f16) (w 0x220c5aa88749987 0x21f4444885f10a2 0x241fb8b5696ab 0x22d465d846a998b)))) (q (q (q (w 0x2c264e98b089977 0x2faa663c4490de9 0x11ca664c22d0396 0x2faa3a9c31f0ea6) (w 0x2a3c1ff8b59009a 0x321c664875308d6 0x3264438431f863e 0x33223a9c887110a)) (q (w 0x2a3e16c822d168a 0x76a5a2cca908dd 0x324c65b4b59969e 0x324c5a28a8f119a) (w 0xc7e46682d9063e 0x11ca547c009198d 0x2c8a643c54105b6 0x32a65b68c99916a))) (q (q (w 0x331e18f82d9119a 0xb6411681ad190d 0x345464ccb863e 0x33140d68c8707fe) (w 0x332c16c88cd1926 0x9ea16cc31f198e 0xf541be431f861e 0x321e14385ee919b)) (q (w 0x30ea649c3d506ed 0x2d3c6434c3b845a 0xb641ea84c70872 0xf54263843485b3) (w 0x331e1568cb8990f 0x332e08a811704f5 0x213a666c4b70015 0x110c4024ccf8892)))))) (q (q (q (q (q (w 0x1fda669c85f19a3 0xffc2de4cd58896 0x2f0266bc4630a7a 0x94c18f4cd9826a) (w 0x336e25c8434863f 0x12e466d81830c61 0x32de0058cb699bb 0x10ea66fc435096e)) (q (w 0x2a3221dc1350272 0x17bc670c26104be 0x33960e8854299c7 0x28b2673c35d1419) (w 0x21da516c33704b2 0x21b2674c86f0b0e 0x33a6674857d0af2 0x33ae30389851469))) (q (q (w 0x11ac5a280691439 0x33b60b8882c968b 0x11aa677c32b1071 0x33c60d6837707aa) (w 0x20e45e584d509e5 0x246c449898499e7 0x20c248dc87d1112 0x110c42d4cf58892)) (q (w 0x10445464cf79002 0x12ec21c85b71782 0x4cc6404411896e 0x33ee6338af519f3) (w 0xa3401681971781 0xf1c0304cfd851e 0x11ac67c847299ff 0x304274802c9a03)))) (q (q (q (w 0xb2681c4390bde 0xafe14a828d057e 0x3940758cff009d 0x33fe680842a81d7) (w 0x324c1bb83cb0046 0x13a40ea853e9927 0x34160428a8c83ab 0x2872683c2f70599)) (q (w 0x33e42154d0987f2 0x9d25a2cb4518ce 0x34242354d0b82fa 0x64c2894d098c6e) (w 0x27e441441938b66 0x5dc0b24d0d9076 0x2c5868c389a1f 0x2c360048bad174e))) (q (q (w 0x2e9e29e82270a85 0x17ca688c4e91a09 0x2a543a646698cd2 0x84c0e34a95974a) (w 0x2042689c2cd0592 0x2afc4064b6b96d6 0x4840714d158fee 0x94415582749a2f)) (q (w 0x2bc61d98af09a33 0x11c268dc0a70855 0x20da238c137025e 0x121c4194d1d8656) (w 0x2240164d1f907e 0x20e402288269a43 0x348e2a585c6808b 0x10dc692c3fb006d))))) (q (q (q (q (w 0x33bc2c38d1c9a4f 0x110442a4cef8c46 0x34ae19588309a53 0x21ec40981a50ff9) (w 0x315c2f74d2d9072 0xbc4180881c9a5f 0x29541fe80369a63 0x260c40e4d3399b6)) (q (w 0x245269ac60705e2 0xaec0574bd197a2 0x1cda69bc27b04ea 0x23e6269817111f2) (w 0x32e42f781590e71 0x20920acc251055e 0x27ba65cc8110e6e 0x32024f7cba715e2))) (q (q (w 0x319c50e8d3980d2 0x1845864d3b9a02 0x33fa69ec06300ca 0x2e9c2de4d3f835a) (w 0x165c6374d418a7a 0x323e647800a9a87 0x245c157847119f9 0x33f610b88a888e3)) (q (w 0x35160058197191d 0x215a4d1c9a30fd9 0x2d2c3d04d47890e 0x24cc3794d498046) (w 0x33c425b84709a97 0x352412982d9035a 0x8c21580a31926 0xc3c531831e88e3)))) (q (q (q (w 0x11c41ea84251806 0x324c16c82530046 0x298e0ec82e688e3 0x330a6a4c71d0a61) (w 0x330e031806500c2 0x1bca676cced1031 0x353600a86f10826 0x139464781990015)) (q (w 0x353e25b819984be 0x3532684c4b91a11 0x35361b38cbb094e 0x24664df85791231) (w 0x3bc6848c771a99 0x342664982d918ce 0x13540b882a116c5 0x1bd437286f10056))) (q (q (w 0x846a74b6386ce 0x2d5c5b18377009a 0x6b41ce84710a2e 0x2d8e6498d0919e2) (w 0x295616c85a714a9 0x2a34684c2610bdd 0x35365b184e11926 0x76400580ed05cd)) (q (w 0x29f44c48d4d04be 0x2d8e64982d916c6 0xb401782970525 0xf2c073804e9a9b) (w 0x32ea6a7c46b08de 0x1bca6a8cc930972 0x1bc46a68d51158a 0x2bdc5ab86f500da))))))) (q (q (q (q (q (q (w 0x324c16c8cbb094e 0x268c4424ac596c6 0x2d8c28e4d5190f2 0x35565b185209aa7) (w 0x33326abcce90c3d 0xc8a0e9c2df03a6 0x33c457b847301ce 0xddc02684711926)) (q (w 0x2b1412f82d903a6 0x324c6788af7073a 0x33340c5822e9ab3 0x1de416b85d30bb2) (w 0x35646aa80230c32 0x33c457b8473073a 0x354c5628c9305b2 0x5b60b6846a8047))) (q (q (w 0x9840778a711989 0x97c531418b897e 0x11cc16b85428bb3 0x297612f8a5c8ef3) (w 0x350c63789771871 0x298e2f6829492ef 0x1cf447a897792ee 0x18c0328d4d0be6)) (q (w 0xe7437a802f005a 0x12c02683cb16ae 0x324c16c8a5d06ee 0x2b160b684a70046) (w 0x11a65a084690bb1 0x15042ba85971a95 0x11cc37a82d71a9a 0x2b141bb83cb16ae)))) (q (q (q (w 0x8c0b68469094e 0x2d8c28e82d91926 0x12c16c89768047 0x129c1ce8377009a) (w 0x18c016802f19e2 0x23b438488f500ca 0xd9c23886e502e2 0x146c015851500da)) (q (w 0x8c64981ad16ae 0xb646498a5d0057 0xb7616e854282db 0x2d5c2398d3d09c2) (w 0xb646498a5d035a 0x298c16e416d82da 0xbc01681ad08e6 0x324c52e816d0316))) (q (q (w 0x297430c8c9905b2 0x34f20b6cc9305b2 0x6b45ab877909c2 0xb7616c8c9308d2) (w 0x134c2a98ab109dd 0x62c03680150df2 0xba41b382dd14aa 0x324c234802b02da)) (q (w 0xf2c653402b85b2 0xac18a8313009e 0x5b464982d908d2 0xac0d6846a8057) (w 0x14542758a0c8057 0x5b612f81d280db 0x1b657b839d00da 0x24c4374872915ad))))) (q (q (q (q (w 0x54379854b0f82 0x2d5c1b386f10df2 0xe74036816d15ee 0x7c215406d95ee) (w 0x1b625c806c82db 0x32ec6a7825f1671 0x324c16c861900da 0xdda036c02b0046)) (q (w 0x2bdc23980e71506 0xac649847100da 0x74e31e8a2e8317 0x17bc546815f0519) (w 0xb540c586130bea 0xb6457b8b5708e6 0x1b401580231926 0x2e9c006402399e2))) (q (q (w 0x1782015c39d15e2 0xb7a036c3f307fe 0x339c011418b84b2 0xb760c8822e85ab) (w 0x2134238c43f10b5 0x18641ba8c0c8dcb 0x20840b8880c8df3 0x88c11385128ef3)) (q (w 0x15e45a947c183ba 0x33bc30f497789aa 0x12c5a2837c94ab 0xac239801112b6) (w 0x8c16a835b06ba 0x256e2208a6e85ab 0x8c1ad82d508d5 0x18cc2d2800c8047)))) (q (q (q (w 0x33ca16ac4bd097e 0x295401987630e1a 0x212c21f885894c7 0x213c4bb885c94df) (w 0x225442e497790f6 0x12dc25d800c9563 0x322c4bb8880958b 0x2c9c0248b1e92ef)) (q (w 0xb9a56bc0f11902 0x2a32578c25f039a 0x300c578876f04c2 0x324c1ea837b08ca) (w 0x1e821bdc02305b2 0xd6421c8af1817e 0x18f416a437b86f6 0x564531891a85ab))) (q (q (w 0x12ec66f8ba7141a 0xdf4212849105aa 0x14541bb84c7169e 0x11dc16c83670a36) (w 0x8c23184a707aa 0x9fc2fd42d586f6 0x5c414f869e85b3 0x220441d88290ffe)) (q (w 0x190c16c437d902a 0x131c5a784390bde 0xdec25c82d507aa 0x8a16ac0230922) (w 0x150a16ac2d5119a 0x112442442d983f2 0x8c16a8c8686f7 0xb5620488428047)))))) (q (q (q (q (q (w 0x3544466c3011055 0x3407684749237 0x21c44d4887894c7 0xb9411281dc964f) (w 0x1345e349ed93da 0xebe1d7800c9673 0x14f25a2c76f1805 0x2baa5b1c3b30b32)) (q (w 0xf342524aeb8012 0xb8423a8c03022e 0x2f1e07788b50ede 0x10ba4efc37f13bd) (w 0xff46a04c0d9806 0xff61da83650a7a 0x32525b0c26116c1 0xc4c34c4c398672))) (q (q (w 0x321e25e8be298df 0x324e42784871085 0xb9264acc0308dd 0x9241634c998a72) (w 0x2ac6064ca785ee 0x32ee56587a0981b 0xfac39589d11351 0x2dc01643e387c6)) (q (w 0x21dc55d85c4816f 0x2aee051842e87d7 0x331641b85871071 0x261423b8bd508d5) (w 0x2d7a5eac71d1216 0xdfc52b4ccd82e2 0x1d8452c89a894af 0x109a52cc5870e26)))) (q (q (q (w 0x33c62ea8cef8046 0x4141f386e30749 0x264c46583c103de 0x1c345eb8b5f0fda) (w 0x1d8438e890b0ec6 0xfa41d246e38c3e 0x2e3e0fb8b8e9197 0x275e1b389d70045)) (q (w 0x12325aec48916b9 0xeb41ed448d8612 0xa401384fc87b7 0x15644e68bbe99e7) (w 0x181a4e6c90b1262 0x1cfc485830516e6 0x13a5b9c7490cbe 0xf142774d4183a2))) (q (q (w 0x61c2c98a509a87 0x122c18286069a97 0x12bc25888970cca 0x1c9627387249a9b) (w 0xb8416f80e71a81 0x91a6a0c30f04a6 0xbec19846eb8dd6 0x353e3e686188663)) (q (w 0xd321f0c3e109f1 0x1fca6a8c07100e6 0x1e9c5464d53889a 0x3566055842a9aab) (w 0xc0a108cc030421 0x133a181c7031126 0x225c1238703827e 0xce419b8aea9ab7))))) (q (q (q (q (w 0x357e1308bc69abb 0x15be274825f0add 0x358625d81d70011 0x9845e3890f05ce) (w 0x139c6244d6381de 0x2c9a624c56f0dea 0x1e34371861f13a6 0x21c443c85870fca)) (q (w 0x2c9e248842693a7 0x3262376c6ed1ab5 0x81a64cc253061e 0xc3412081d102fa) (w 0x343c2ba8be09ab7 0x26ec0274be1878e 0x2b4c00449bb84a6 0x211a569c261178e))) (q (q (w 0xeb45a04bc78892 0x359648a88309a1f 0x359e59180b9086d 0x5de0bb81cf040d) (w 0x32ea103c88d0f41 0x27045484d69894e 0x270627383b506ca 0x2d8c005859b03a9)) (q (w 0x8cc3314b6389d2 0x35b603283b89ad7 0x7445b081770de9 0x356e2b18d5a82ef) (w 0x8ca68cc17d1a31 0xcc2449c7931126 0x5ac689433185f2 0x35c64ad86e49adf)))) (q (q (q (w 0xb6c6068c990045 0x300c6a089bb009e 0x30342b08cee981b 0x19ba64ccd5b1806) (w 0x187c3118593065e 0x1f5433187a512b2 0x27dc40f4cef8eee 0x8cc53a8cee93ef)) (q (w 0x1cf448589cd11ea 0x326440f89f70e7e 0x213c4238d711ad2 0x275c10349f78a42) (w 0x34ac31142078e1a 0x134c10387631933 0x305464c4207908e 0x35a44fb8207103e))) (q (q (w 0x356c60642079ae2 0x6b43c38a7893ef 0x303660184270046 0x11ca103c449040d) (w 0xed44e080e70926 0x59c49e8c8e982b 0x151c10888d90976 0x2a4c29f83b30092)) (q (w 0x13a40ec88d104be 0x17440768b6291a3 0x300c3c345d18bb2 0x1bd42b18a79076a) (w 0x30323c3c56f1892 0x1e1c07782610ede 0x187c3118575064a 0x2d8e1038d711ad2)))))))))) (q (q (q (q (q (q (w 0x158c12082e902ed 0x5de23b8c030c0e 0x32fc41585471139 0xeb4056823f13ee) (w 0x2cec5ab890f151e 0x213446886f501de 0x1c344eb8c1502ee 0x21c4269876313a2)) (q (w 0x22145b187611216 0x2b62908d71040e 0x166c575813918c9 0x30540bb80ad0b32) (w 0x1d8c4e8870d13ae 0x1d84485887109a6 0x35c4103888516c6 0x17443c340ad8a42))) (q (q (w 0x30540568d630dea 0x1d8c4e8870d13ae 0x81c43884d316c6 0x11dc5e840ad9ae2) (w 0xcc2120c83d02ef 0xcc6498890b1242 0x71a2e8c25b1715 0x38c20c8057000a)) (q (w 0x258465385eb0106 0x2f820e3c68d0492 0x1bd40e784e904aa 0x27041d6804f14f2) (w 0x10bc55d80ab1a02 0x195435281c71056 0x248417c82fb0cd6 0x242c347833113ae)))) (q (q (q (w 0x1d8c3b0870d13a2 0x148c2288241134e 0x1eec3c68d710836 0x21c426987170fca) (w 0x14844268d69110a 0x2b610380ad107a 0x71e30f858706f5 0x161c30f86e31979)) (q (w 0x73e3bb87d51092 0x26a207fc0ff041d 0x27441bd87ed072a 0x73c0e387630e1a) (w 0x2f1c2288d69015a 0x274c44241c7999e 0x11446b480ad038e 0x71e593895a815b))) (q (q (w 0x16d407583131901 0x184c21783ad0ba6 0x11bc235861916da 0x3ae2af80230922) (w 0x2b42af8023038d 0x129c0758470838f 0x73e0e380ad109a 0x74467285ed05c9)) (q (w 0x1a6423184650626 0x2b407586e4840f 0x81c63840eb838e 0x175c30942418abe) (w 0x8c103824107b6 0x124423842078abe 0x81c4d3883c8483 0xc642eb83da84ab))))) (q (q (q (q (w 0xcc62af80231a9e 0x2004682825d1741 0x270458283c70dea 0x174c08980d7009e) (w 0x184c217832b1396 0x10fc42d8619147a 0x1a3c32f83311056 0x1d8c3b0876913a2)) (q (w 0x81c41e824104aa 0x21c442684d301d6 0x157c01181cf038e 0x85423540eb815a) (w 0x12446788b34838f 0x35c424881c6839f 0x272468441c7815a 0x73c67d8426840f))) (q (q (w 0x3ac6b88491038e 0x166c0e540ad815a 0x319c21740eb94f2 0x184c4978a1b0212) (w 0x71e248897b16ee 0x1cd20e5c1c905bd 0x8742f041cf8492 0x87612f82e4842b)) (q (w 0x25ba120c18511e5 0x343a0bdc1cd02f6 0x11dc21442558ac2 0x20404d43319306) (w 0x2b60568098872b 0xf1e42c812510b9 0x436086810f04ed 0x592056c0ad0a39)))) (q (q (q (w 0x2fcc601410f83b2 0x846390821082cb 0x2b0425b84bb1279 0xf6e1288acb173a) (w 0x106607385391375 0x6d2214c0ef00c9 0x614118870d142a 0x355c32d89190ec6)) (q (w 0x7445b044638a92 0x14762208a5288e3 0x10ac21386b118cd 0x16d645786168a73) (w 0xde22e9c8a3092e 0x8342e34007800e 0x22e4500858114a2 0x175e25c863086f3))) (q (q (w 0x1b8e4278c931ac9 0x14ee077853b16c1 0xaa37ac8db10b9 0x32ea015c4e7076a) (w 0x2b605687878972 0x18e19e856f00c5 0x33ac68f87c51a8d 0x337425c8a288f8b)) (q (w 0xd0c5d648d195d2 0x26ee1a0863292df 0x10d24e0cd4710f5 0x2d124e4c46b16f2) (w 0x12e446849cb88ca 0xcec60f8bf691a3 0x169431949d384b2 0x5ee186817a93ef)))))) (w 0x109a108c3b30421 0xa1587ae 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,193140409413007300944476553220),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(14,1376393),(15,810733705035423890),(16,98967590600869),(17,129758010237125),(21,1062978719441445059),(22,106663500767378),(23,106663836401810),(24,109414427410578),(25,139650057699387),(26,1245321),(27,126457663250626),(33,15089778950057228369924),(34,8633913994994082898026),(35,1720444884228071486),(39,13691617436),(45,16107044889),(46,14942214005766452543494),(47,1342132618984276011),(48,106663500832914),(49,77077802709064273244840082),(50,113812473921682),(54,9445818463006825767088),(59,1071984270166769859),(60,10805821596),(61,97318457409704),(62,15906513102),(69,17046683769),(75,382840057146810393),(76,17047683198),(77,10182981046451145187346),(86,136355080093915),(87,954848893111279762),(88,64079857652126527008161928),(89,954862087519273109),(91,106663500783767),(101,1333096279584350225),(102,833253902262648980),(117,8892389100502855819420),(122,981888635099136155),(124,8117526766917053014168),(127,6491123774565774360724352868352029),(134,828761849185181853),(135,71032730672951778725888163),(141,139652204839033),(143,210015244001311),(145,7018411948854286449054533474811925),(146,69827377897575),(147,130869688240410236721250326),(158,1603343596932210761),(163,131953275027628),(165,195720317820963),(169,10182981049200192692242),(172,136901345738900),(176,1715923141249335328),(178,71637009259452786955165844),(180,12080586804),(182,8117526758119349354642),(183,1333096279047479334),(186,229253677752355),(187,995365345026621499),(189,77682376290324982141395107),(191,94569275629730),(192,98967590576290),(193,131404995747998),(196,1324083581899038754),(197,104466222637226),(199,8781695141208057520291),(201,9408879933363896836265),(204,8523323606392395554974),(207,1035923583082487970),(209,1720444884227596335),(210,11806488233050225582105),(211,311984466277949301900057903110),(212,1333094629511577608),(214,1663173),(219,1121523312151003272),(220,8560329682882036834440),(227,1153060609002791125),(229,7010609527555859275949),(231,1860040527677186101),(233,1148554810351902895),(234,8781713157804248031390),(237,71335294344902343740719266),(240,1342104578082299938),(243,140200350539946),(244,1851539),(245,11216124833512066236456),(246,8518926508084899576100688876322820),(249,1441211808303480877),(259,128658297020563),(261,1144036915529965726),(263,792373507637275007030577659936),(264,589330491430671611160809824443),(266,77380144857966262831407275),(267,1720571878760570927),(270,846779545692692634),(277,131405465313438),(281,208915598319661),(283,1387139475112828948),(286,11216124826914795126824),(288,752167665607172152),(289,126457663250629),(290,131953275011240),(291,12396716465226540220488),(298,8892389109850718036131),(299,13020602547),(308,107605761446326966176481300),(351,614076899398373419675305689250),(362,116555816534097),(364,8707921672961711906989),(366,8781505959783715651753),(374,202317723713553),(375,139104059367485),(377,16912449621),(378,11363460092572981239833),(380,208915598368813),(381,208915598368797),(385,68726389317673),(389,2515206976177037316018260806860804),(391,112162871140533),(396,1153060608600146101),(398,136901949825190),(399,918837140468826260),(404,1441184320110108703),(408,14020484870501961801781),(409,210015244214303),(410,14905536699748875354142),(419,18740564065546316900859940),(427,127243058445614023782727747),(438,140203705229375),(441,11953868503918762827842),(443,13691822274),(444,1914091971288031279),(445,15704465514),(446,623994322212008072021699067996),(451,1085496718316355754),(456,1085495069048692899),(457,1459212463790161989),(458,10182981076687983411221),(462,120960977551519),(466,12175256455500821782597),(471,986399931912011934),(472,8670987641972017627331),(483,9298239993616939147348),(489,1139515171880214682),(493,120408872755353),(496,13208364209366475874383),(497,38387564223372725196677199),(498,210015244394575),(501,13577884630811042218090),(502,208915598770235),(503,1712331),(510,5152326321881675633144492010799299),(517,127006345027734),(518,495455339551440964),(520,8228234254057525985464),(521,572019282264440900),(524,4807512974382910690750731004510365),(526,14094366441079263076446),(528,1148547113099509926),(529,10805821589),(532,8080606256072827879579),(541,13289119903),(561,326709956828387455570597242065455250464862),(564,71335294331400890976002211),(566,1603343596931948585),(568,8670956106328527184019),(578,571989591826178073),(582,1711436583582212125),(590,138553297944788),(592,1144046262788374758),(601,1720444884026613839),(611,13691838661),(612,11363640238757300838436),(613,136355146301539),(614,136905372786872),(623,14295400541),(643,8523418188583385055382),(654,14228324473),(660,1896077572711030825),(662,11363577188362316300313),(668,8634067138824910569624),(669,71032767724088454567911571),(692,1153060609002799285),(693,1153060609002479789),(694,138554573168874),(695,1071985916682657955),(705,83419239239165634297397269),(706,1342130966160039973),(709,13208350698567593484326),(725,1076489519061254295),(730,9445872506752915439803),(731,12752191635),(743,34156139324222143325405216),(744,104465954054307),(745,9445872506752915431611),(747,140754603065563),(748,1058450378587398298),(757,231453774987314),(767,1153058409308160169),(773,1711436585126035509),(782,1333096278779002897),(786,1720444884026638395),(788,38387453497865138430525490),(789,17114652895),(804,14351864145614343290884),(805,13134644792563941941321),(806,14499438098204019703812),(807,1769969080590188548),(808,14647012050793696116740),(809,14794586003383372529668),(810,14794631044877875544068),(811,15089787958356128956422),(812,4612194985665668808784),(813,572015983461122086),(814,19932323896),(815,3547457),(816,15385070979222629425188),(817,14315015698961427202052),(818,14499483139698522718212),(819,14610163604140780027908),(820,4464382312605236477972),(821,14942204997467551956996),(822,129660910084843282132140099),(823,14351918195407746891782),(824,1603402427918024802),(825,14610172612439680614406),(826,3514715),(827,3383643),(828,126458804084886),(830,3219733),(831,3252501),(833,1441185969578876953),(834,3449113),(835,3186971),(836,14294949909),(839,3416379),(840,15532644931812305838116),(841,3252519),(843,3449129),(844,139103053766828),(845,3547433),(846,3186987),(847,4612100382032457539620),(849,544968544220520489),(853,1040440927007858846),(856,98966449619093),(857,3449141),(858,8892389116999288766630),(859,2089191),(860,3383611),(861,3416411),(862,119860995530845),(863,1139540462862295221),(864,1085498367583994025),(865,113261375856791),(866,873787398353469464),(871,1724912746170351648),(872,229254751731762),(873,3219821),(874,3318091),(876,3023205),(877,3252549),(879,435580206647270394557213524506863172894724),(880,1607847196761096233),(881,1711506411094491208),(882,16644735096),(884,106663500726344),(885,14315177848892333588552),(886,533621239635708683153523776462564964302854),(888,1053948976305422442),(889,1144020968852832382),(890,107603696059546443463598116),(892,626468994619286449688080244892),(894,954869784503271508),(895,4685968442364458041376),(897,1585318752055590943),(898,3514721),(899,1441184869328953369),(901,544994935116857380),(902,3449189),(903,68726724927529),(904,586854307718535750471763902618),(906,197370860912702),(907,4685936919366223913033),(909,563010433741979690),(910,3416427),(911,3481963),(912,1071985919098699949),(913,2515296122368746694291070814126084),(914,1058466322244468931),(918,1711436583984914485),(919,136904701313193),(922,227055728476210),(923,169328750534697),(924,6789217068525479542932),(925,11363757331797856657449),(928,563016481458847800),(929,1121498024120844312),(933,76171182144862937689981130),(934,8781690634857503539346),(936,8539203950212026318532644777803780),(937,9372081032906099441784),(942,3137905),(943,1387141674135920659),(949,37782916629923850497703956),(951,855786745484386458),(952,127008827916394),(953,140203236384958),(956,954862088324022309),(958,1711436583582261301),(960,569483248557709473859642834972),(961,14295793757),(963,17114792155),(965,9372026982009962094644),(967,76171182144862936817508547),(969,195720250826797),(970,2292105426830165765949484571869188),(972,14295793821),(974,1135026967160651972),(976,2031768),(979,15772180658),(981,15772065955),(984,9372026984762298851546),(986,17046896766),(988,131957099831405),(990,195720318378052),(992,70730683861140239514165410),(994,14020660531782445645949),(996,927837191354384408),(998,139101912670389),(1000,7859159753297432559769),(1003,130306960498860),(1005,102266125508775),(1007,544994935116832809),(1011,25569468472),(1014,1603407919570575428),(1077,1144034160576274525),(1093,1724948480231120921),(1094,117111143178393),(1095,1622169),(1096,1071986469458452675),(1097,68726657818669),(1098,138548666662997),(1099,14462598659850004201478),(1100,1582191371073917402547305542893572),(1101,8338914723447854104771),(1102,208915598770229),(1103,208915598811189),(1104,1148538865957069002),(1105,139104127639708),(1106,1541626551262151142884897198227460),(1107,1062978719374139562),(1108,1582216129875072045039775274549252),(1109,14966595740),(1110,3121521),(1111,1139541013624758459),(1112,1085495069049110735),(1113,15772475570),(1114,999920078253678739),(1115,8154316667325106069658),(1116,3481959),(1117,140204713124024),(1118,3088741),(1119,1148557009375445199),(1120,140754468577483),(1121,1067474072664383642),(1122,1148554810352320734),(1123,563012082405703716),(1124,563010433742094389),(1125,12175278980096028401733),(1126,1116991672023973949),(1127,1630365194897940522),(1128,1153061708514533595),(1129,2711877),(1130,98964569808937),(1131,76170997623371307947630762),(1132,195720318345252),(1133,1603335349118509092),(1134,3383655),(1135,1387139475112747028),(1136,209463542431794),(1137,136901345722518),(1138,1564831),(1139,136347495686168),(1140,828748103612006536),(1141,3088681),(1142,195719982514212),(1143,208915598630972),(1144,140202431004822),(1145,544996034964029478),(1146,3383679),(1147,2924853),(1148,463908148974362665),(1149,136904768397481),(1150,99517145071766),(1151,4464364296557258113044),(1152,1058467972921188506),(1153,120409812099222),(1154,210015244476478),(1155,210021687222334),(1156,4612095880082298961945),(1157,3416445),(1158,1153061708514517182),(1159,129207314800794),(1160,3800398606792762212393),(1161,3481897),(1162,208915598639163),(1163,136901949825174),(1164,4685981960860928294960),(1165,623996741834759918932791853124),(1166,230905831325756),(1167,1603350194404778020),(1168,1603350193397932105),(1169,563016480049299512),(1170,3088705),(1171,544992184458739750),(1172,25703686200),(1173,10920981429183024775204),(1174,3449209),(1175,139104396091548),(1176,3416421),(1177,572023680512278584),(1178,3416373),(1179,2629941),(1180,17181909173),(1181,1040453570921742486),(1182,113262516822174),(1183,1153061707843354831),(1184,140754603008207),(1185,2924841),(1186,140200350539930),(1187,1071984270166999209),(1188,1612358493171146790),(1189,196819494158374),(1190,196819964190790),(1191,1612358493171146822),(1192,140754199847065),(1193,1751954682080706564),(1194,37782326334113491792052260),(1195,1004406083547381919),(1196,1720444883556876367),(1197,1736825),(1198,23892639749),(1199,71939794188723605458084010),(1200,11585118262331840045082),(1201,9482770506747238752425),(1202,109411956125732189210689610),(1203,136904768397465),(1204,208915598630965),(1205,572025879535648827),(1206,16712007737),(1207,9408974497960485568636),(1208,27918278712),(1209,9445872496305608679618),(1210,828760199313776790),(1211,9298240005717271502972),(1212,1144042956669296749),(1213,1153060609002741948),(1214,563012082405703748),(1215,4612167960218540089417),(1216,9408843893571224748206),(1217,208915598639157),(1218,208915598762076),(1219,1387175209643450404),(1220,1062978720179380399),(1221,7343049350197241128486661276581930),(1222,1441182670104338464),(1223,107603696185707707914534980),(1224,13135216819544397938756),(1225,208915598762044),(1226,11806425148020826218537),(1227,15532464787827211018276),(1228,1612358492768493606),(1229,1657386792527667248),(1230,1657386792662171721),(1231,136901815607460),(1232,1387139475112869933),(1233,1035896640953155644),(1234,231454446207012),(1235,210015244501051),(1236,1612358492768493638),(1237,1053968769662468258),(1238,1148557009375559900),(1239,1148557009375559868),(1240,210015244476475),(1241,70730351788226115544768659),(1242,70730351792736862132076738),(1243,1441185969377509405),(1244,1071983720075411619),(1245,140754603065519),(1246,1139532766214004938),(1247,1720444884228071518),(1248,1135035763185762397),(1249,1657386792662171689),(1250,11946778787),(1251,11363464596172608708628),(1252,126458737164507),(1253,67405768890801585246396594),(1254,229256563843149),(1255,1071986469458731210),(1256,3449191),(1257,9445881516149247008926),(1258,93090424309049696622772249),(1259,1603409575146987618),(1260,1153058409912516776),(1261,1603340847884443689),(1262,9408979025202901729448),(1263,1612398075589779559),(1264,1053962167961600093),(1265,136899936329864),(1266,563016481123303480),(1267,117572721930475793989894150),(1268,209465488818270),(1269,7859141737248246145160),(1270,579412764798977389192006615194),(1271,5152326321881675633144492078096586),(1272,563012083210747952),(1273,37782326334113491792052265),(1274,3121511),(1275,1153061708514181295),(1276,1711436584052023349),(1277,1711436585461702748),(1278,873787398353469525),(1279,210015244632123),(1280,3481969),(1281,4685981961960171487302),(1282,1896137496296480866),(1283,1148557009375518942),(1284,210019539738734),(1285,1851573),(1286,1851579),(1287,1657386792527724585),(1288,1896107259256913990),(1289,1148557009912447198),(1290,130306893586637),(1291,11363464597822077575204),(1292,37782326334113491792052244),(1294,128656686538949),(1295,32644797429120939409686569),(1296,15705358435),(1297,17181958303),(1298,140754603065531),(1299,140204444623086),(1300,14899732639),(1301,14228602938),(1302,70729207950471509595930778),(1303,1153061708514156719),(1304,140204444623079),(1305,140204444623080),(1306,1053944575775555645),(1307,4300326452619072284963998948040850),(1308,13577366650333239763017),(1309,1144036913717919918),(1310,112712626946228),(1311,139103053717676),(1312,11806479191216153337904),(1313,990909028762058905),(1314,131957302050973),(1315,1585318752055590937),(1316,1040435979876712617),(1317,881511234947454604767563907076),(1318,4612194985665668710460),(1319,4612194985665668546608),(1320,196819964190758),(1322,14094366441083222614110),(1323,778311),(1324,228706942279783),(1325,1139515171880214698),(1326,1058450378654703779),(1327,1720444883825385566),(1328,1720444883825385563),(1329,67103463590368790980288686),(1330,208915598770267),(1331,855787295844130979),(1332,1053958868621434964),(1333,11363865418738669363250),(1334,8670825501939333480623),(1335,16107864176),(1336,9408897926320587399322),(1337,1711436584051974173),(1338,208915598319645),(1339,13208364209366475989071),(1340,132507057873052),(1341,1004406083547447455),(1342,1062978720179642575),(1343,4685981960860928032809),(1344,1040444776372224147),(1345,1135019818724262044),(1346,1135028616360861876),(1347,1441185969645985817),(1348,1040435980078088361),(1349,111230030895670031501205528),(1350,13020446866),(1352,8892402629447102578844),(1353,72846562340430663319314588),(1354,589329282504779927391449628818),(1355,11275280424),(1356,8670825501388973662362),(1357,124805442617490),(1358,9408911461311745343663),(1359,1117012562744901725),(1360,98967321780281),(1361,9150639029325103300719),(1362,8486358059002342211734),(1363,1703910586891928834940339568640004),(1364,15121510078609214046209153087049875460),(1365,17181909145),(1366,9408924972110828609702),(1367,124807321944214),(1368,138552693424252),(1369,1657386792661884969),(1370,1711436583985127484),(1371,4686035996356653686809),(1372,995415378645057725),(1373,990909029164687507),(1374,15121652085187000624538223610226065412),(1375,1441214007192395801),(1376,104465954128025),(1377,11806425148020893351977),(1378,122610244935854),(1379,1878054926790713394),(1380,1441184869865873447),(1381,1818777),(1382,66524413337641),(1383,139648178307145),(1384,11363464596172608692259),(1385,5111716931693953180404876351537299),(1386,3121473),(1387,616550361293254541643963654290),(1388,176480005750844),(1389,206720266993785),(1390,4612172441276031369264),(1391,138548666662985),(1392,16912679036),(1393,1035932928931324066),(1394,14647124667723489001476),(1395,14228324436),(1398,122059079803047),(1399,1148547112294277310),(1400,2031767),(1401,14228553780),(1402,139102919499924),(1403,128657827389637),(1404,1153060608599883932),(1405,15772041379),(1406,11806488233050225704985),(1407,8781695141206715383966),(1408,202317723713613),(1409,1148557009375445182),(1410,1441221703706779673),(1411,12765570287405265018909),(1412,1616862092395864126),(1413,8117553791813352095893),(1414,628949711139081997844359790750),(1415,1925283),(1416,1253447),(1417,140199679279263),(1418,486445388564701225),(1419,1148557009375576254),(1420,1153061708111863998),(1421,1071985919434211494),(1422,954869784503320722),(1423,75262569062031781549850772),(1424,66801195160903945496641682),(1425,122058811130002),(1426,76774833253793276697493650),(1427,139102919499972),(1428,981897982089142466),(1429,15906414786),(1430,995399983804268701),(1431,8855491124149307170868),(1432,544997684500004920),(1433,23891640325),(1434,1153060609002799291),(1435,7859159754946901352601),(1436,138553297895597),(1438,136904701288617),(1439,8744675526429528965284),(1440,1062978718233223331),(1441,8486331034105640403094),(1443,1630365194897940554),(1444,8781713157805590503619),(1445,120960574726297),(1446,15906660549),(1447,15235383493),(1448,563009333962121289),(1449,4169459615997574684745),(1450,76776087785534671074001022),(1451,990912328102273171),(1452,584378730461783266729005514914),(1453,1715905546915610656),(1454,25502392397),(1455,195721459228708),(1456,986391685037899923),(1458,1148557009375371451),(1459,126459072594119),(1460,7822248249101229785240),(1461,792351144575886188716407324704),(1462,1058467972988494019),(1463,16712007833),(1464,15168135349),(1465,1697925783156621341),(1466,136905372377257),(1467,1153060609002922204),(1468,15436701895),(1469,117269973957713831009583108),(1470,25233924137),(1471,136905372786869),(1472,210015244501023),(1473,25636626463),(1474,1441211807900737568),(1475,563012082405646409),(1476,11363739317948901638164),(1478,7859159751647963676825),(1479,11476992165),(1480,1711436585125765173),(1481,7859128224800700661913),(1482,210015244574799),(1483,37782916625420250870333460),(1484,69521056876090278909608088),(1485,810737553594581141),(1486,12148064409),(1487,140200283406502),(1489,1116984524862701608),(1490,8781690634858308944030),(1491,1062978719843958959),(1492,1818783),(1493,70126220951329077441478822),(1495,140754603040943),(1496,140754603040975),(1497,5050889501158213557731571614933146),(1498,1135011022027194517),(1499,855785096216961193),(1500,1135029166586626245),(1501,15435874389),(1502,126458065518694),(1503,195720318345284),(1504,113261375897751),(1505,102265051635863),(1506,1080966173539803194),(1507,15436030054),(1508,8191340768108593004690),(1509,837768498012176421),(1510,4612172461069388365874),(1511,1053963822665654466),(1513,572025879401316411),(1514,15385584476995955048555),(1515,4686036005155968368732),(1516,7342702750563246543845719276347490),(1517,97318457401512),(1518,8855247873140889280564),(1519,1144016572014460980),(1521,1153061708514443471),(1522,1148544913472209071),(1523,104465551376531),(1524,119860459299015),(1525,71939794188730202729169068),(1526,121508518387863),(1527,9408839397119228428474),(1528,9335124487216131555484),(1530,1135028614817333413),(1531,77380661222659847842152598),(1532,1148554259388022904),(1533,8744603467186022228116),(1534,77380587426671405947003028),(1535,104465551401113),(1536,959366237238042777),(1537,121510733455532),(1538,9335137999664885350570),(1539,107605761603952953134563373),(1540,5131989433243117727418520215707794),(1541,145655974592827369775372087065332959723524),(1543,139101912670395),(1544,539799590273130441112164728978),(1545,1153061707843092655),(1547,208915598811227),(1548,1153060608667197621),(1549,16712007849),(1550,1040432680939102358),(1552,140203706269883),(1553,17114652894),(1554,140203773452439),(1555,1148544910921973935),(1556,229256563884123),(1557,127008827957394),(1558,71939609662744868360011926),(1559,127005741097110),(1560,1040440927007817886),(1561,127006345175209),(1562,1148549312122511519),(1563,14899789971),(1564,113262516986019),(1565,9445818463005819003055),(1566,15504007319),(1567,1071983720075387046),(1568,72241878051680066983215262),(1569,11806479191216153337888),(1570,8781690634855624491154),(1571,127006948999314),(1573,855785096015585430),(1574,77077249126595877638840470),(1575,959374484850278546),(1576,124809335447747),(1577,70730388551099426396192927),(1578,508967238213476393),(1579,1589427),(1580,11806461204855593074729),(1581,127008492601497),(1582,9335011869184880877721),(1583,1022418282630906004),(1584,1148547113099706558),(1585,68727597834293),(1587,1053963273782206618),(1588,126459072733383),(1589,842270998262964375),(1590,596759038692808011505621967018),(1591,1139532216457994427),(1593,15168135331),(1594,15503605923),(1595,15503679651),(1596,72542412176404673762861118),(1597,96722551909212737309032510),(1598,72544183289048721160904756),(1599,9372080998817211940988),(1601,8855274894738653503546),(1602,76775645018614514136187005),(1603,1153061708514418895),(1604,1062978719843868847),(1605,138554573144173),(1606,231455587131428),(1608,1144052860529279160),(1610,999919528095088794),(1611,138552223965370),(1613,9372081025208846811262),(1614,1711499815500619836),(1615,1157563659344142527),(1616,9372081028507650130046),(1617,228706942173246),(1618,986394983572717723),(1619,11585118262331840045098),(1620,8670969634721742938274),(1621,6936791021115222990996),(1622,9298212981914779746415),(1623,15704719466),(1624,17181909161),(1625,999894785660797079),(1626,113261375930526),(1627,1004423127252713630),(1628,11364230276286700634171),(1632,8855473085557985108026),(1633,628946084140266739667064602770),(1634,8634112156673470488634),(1635,99516809420948),(1636,8707921659766834151599),(1637,995395035397914781),(1638,1603350194001715241),(1639,16912449657),(1640,139648178307157),(1641,139652205052030),(1642,116558433779785),(1643,42207857228854686786719680753169031342),(1644,113262516879511),(1645,17114554566),(1647,120409812222110),(1648,13020651699),(1649,15168192699),(1650,8707921672961711890605),(1651,13222043835),(1652,1080992568865448047),(1654,1135006073419169829),(1657,196819494387719),(1658,12483239994),(1659,136353670168696),(1660,122608030015637),(1662,4259929638372363518329334689455885696635027460),(1663,990912328840593594),(1665,129205905408178),(1666,106663500767381),(1667,94905288791508336031121434),(1669,6936804533563976687785),(1670,114856808138313647308800092),(1672,1058470720022175893),(1673,6369414459848786694579663816376346),(1674,96721887745345894692323388),(1675,10404369016175146000402),(1676,103366241132713),(1677,120960574529689),(1678,1035930177400258623),(1680,106663500800151),(1681,13577366650333441122352),(1682,126458804101314),(1683,126457193447574),(1684,126458065264742),(1686,792357796103193085969385381994),(1687,1851586),(1688,102266662002749),(1689,1148544363515101374),(1690,1711470125062791260),(1691,616558219569349973360910762130),(1692,113811936993429),(1693,8634067138823836876949),(1694,76776087785532469634416786),(1695,990912328840552634),(1696,8670956115124821647541),(1697,1603335349655412804),(1698,68311909709055914566508702),(1699,1053958869426716765),(1700,15385080012813586153514),(1701,1612358492499599401),(1702,63140905975316892338747881808950509572),(1703,1139540462862434485),(1704,175926021652497),(1705,102264782921786),(1706,129204562968722),(1707,14094393464882962882654),(1708,120960574726301),(1710,1117005970104868984),(1711,9298158932676165722259),(1712,71032620136617919116566675),(1713,9298217479471321538707),(1715,122058811130009),(1717,960756323050346804231322861572),(1718,8633995072433504403602),(1719,52178243255081260602010120081843200026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474881,get4 s2474881 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474881 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11aa50dc3cd08e9 0x4c431b4a5387b2 0x1b0e3618436951f 0x180c30382f11789) (w 0x4ac09a80d295d3 0x2cee1d9874a95d7 0x25be31a822d12dd 0x16e24b2c4db12c9)) (q (w 0x20a25a2c06900ce 0x184468c4b6385d6 0x350a5d0c6991717 0x270c40443c18782) (w 0x27c25e8c83b175b 0x11d24f8c2350b02 0x21425f0c46b17da 0x2f825f6c8490b0e))) (q (q (w 0x21725f9c43516f2 0x139c68242f385e6 0x9440ac85ef1686 0x10da606c2af0f56) (w 0x1d443aa4bf397e6 0x307e21f8850982b 0x3126428843f10bd 0x212a632cc831081)) (q (w 0x2d5409283c716a2 0x33a42bb887c98e3 0x320e1ec85729903 0x323e440857d1111) (w 0x322c5aa8c7112ed 0x10f461b802c92ef 0x11ac2f78b7909d2 0x10fc4254b5596da)))) (q (q (q (w 0x15ac34c856898e3 0x1b6446c45698c7e 0x324e43e85491386 0x2d0a53fc54914fd) (w 0xabc5cc4c998182 0x31e663c88589977 0x17f265ec171068d 0xabc2fe4cbf857a)) (q (w 0x21c08380ae99bb 0xf1e1e3885e820f 0x2b5648a8ad515f9 0x17da57ec6390bed) (w 0x15245a94ceb8c7e 0x31e61958c7896a7 0x211a677c36309d5 0x33c6437886d16a6))) (q (q (w 0x31e441d4cfb90aa 0x207c58287f498f3 0x23864708d349a03 0xd2a684c07f1a25) (w 0x164c3134d0f847a 0x1cc1a74d19865a 0x8143eb4d1f80e2 0x2ca61ad8b288faf)) (q (w 0x232a1d2c3bd0749 0x13a454943bd877a 0x1aae0ce86aa9197 0x341a4dcc4e51371) (w 0x13dc6404a938492 0x18e2d780629903 0xf6a075c04901d5 0x9245cb43db855a))))) (q (q (q (q (w 0x2fbe25c8bee972f 0x3512066c0cd019d 0x109469d4d0784b6 0x235613188d4884b) (w 0x2602388c2530e21 0x1345fe49818982 0x314e0338c5297fb 0x2a72616cbc11859)) (q (w 0x345864a9d8b66 0x27b612989ec961b 0x3da64cc25d1931 0x2ccc52540f79812) (w 0x2b4e0778ad29497 0x2fa220cc419009d 0x8942a28c89079e 0x130c49e8513174a))) (q (q (w 0x138458c89410c62 0x2f9a2ebc5a70bae 0x16fc640463184ba 0xade15b8c5c9283) (w 0x2a7258cc13918a5 0x3c64c4a9d8682 0x3de00780f697cf 0x2362208c4110869)) (q (w 0x33aa604c55702e6 0x1cdc3f74c538a36 0x317617582490a5a 0x1bf2640c57710ad) (w 0x2c3744c998016 0x2d4a695c009001a 0x18f44fb4d3b8aee 0x240068c9893ef)))) (q (q (q (w 0x350e632883e9933 0x1f62f1807d0bb9 0x27da2eec2b11895 0x76403045e38682) (w 0x4c0ee49f7876a 0x45456989f70772 0x2a1459c84a505ca 0x3b42378475079a)) (q (w 0x15d42b749f780ce 0x312e311861f064a 0x9641478bb30529 0x303c49786149767) (w 0x18fc59a8495092e 0x356e59c8c829a8b 0x2ce464182db0a81 0xecc2d688a108ea))) (q (q (w 0x1512450c4bd15de 0x75c03184e7076a 0xed453140638b5e 0x9840778a7095df) (w 0x31bc30a406380c6 0x8d42e34c6f8c26 0x1b8637089da846b 0x12fc6b2c33f0c69)) (q (w 0x10243ca85cc9ad3 0x35ce3b781dc9ae3 0x2ee2233c46705c5 0x27bc1fe8ba719ae) (w 0x320c46143fd876a 0xf1c42a48c38ae6 0x1afc2b28418878f 0xb447144198d32)))))) (q (q (q (q (q (w 0xc4420c8471005e 0x166c0eb8c6c8833 0x159628d85fc88e3 0x3b41728255061d) (w 0x11c463685990016 0x95612984e903b2 0x17ba139c27305c9 0xb5e16b847319de)) (q (w 0x3392238c33b0ba1 0x2d9c21c446788ce 0x2b2c05f8a0d096e 0xb4017829093df) (w 0x335e49e829098db 0x3bc0608339121e 0x1e9c2748c6d0b6e 0x33be12c8a0d0566))) (q (q (w 0x184460783ad16ad 0x174e2e98c6e9aeb 0x31be27484e71519 0x243c1728d610a75) (w 0x17b463780ef1aea 0x2d0a637ca0d0ba6 0xad456084b71872 0x358612c8acb017e)) (q (w 0x22566778c6f112a 0x10d24bac0bf12e9 0x2de42de822d08d2 0x7645a0853f0766) (w 0x2d8410288c288d3 0x12ec5e081d71912 0x243c01b84350872 0x16f669e8d6301de)))) (q (q (q (w 0x62c461c2050645 0x39c0eb8545045a 0x356c5b68473158a 0x225430083b507fa) (w 0x80e10180208317 0x272425b84bb1a0e 0x62c2de84691ab6 0x62e67788950c02)) (q (w 0x2c32100c2010041 0x3bc48783370672 0x13a41fecd3d1ac6 0x2254300818b09ce) (w 0x62c63783c68317 0x1e9c20c83fc8317 0x62e0c582530f56 0x23417081130165))) (q (q (w 0x3bc6b080c1066e 0x214469d887c8167 0xff651088751106 0x119430881c905c9) (w 0x10fc42441c98d32 0x11a658489a888cb 0x1744192846519e2 0x10d41bf8361151a)) (q (w 0x2eda2decce91442 0x32da44ac259066e 0xff2562c4b70976 0x11a442b45bd8b7a) (w 0xc942de885510be 0xdfc1b08a8d0ba2 0xacc44a8ac5086a 0xb7a234ca0d0316))))) (q (q (q (q (w 0x17dc2fe86110506 0x10dc12c851f1392 0x10d41b08a8d02c6 0x183c5ec4283941a) (w 0x58c16b45bd8a8e 0x18641898245045e 0x187c3b0871d0b7a 0x10e40e48285195e)) (q (w 0x147c5b385f70bfa 0x129c50682591442 0x33a45628337096e 0x21dc370881282c7) (w 0x32ea0e4c86d104e 0x3154649882f02ce 0x220c40d887d1282 0x11a4141816310ea))) (q (q (w 0x58e4f7818b0942 0x33ea117c3fd10bd 0x81c0b142459442 0x33a467841638316) (w 0xf1c5108ca112ee 0x11ba0b1c18b02c6 0xb8a0c5c475179e 0x2d9c2a2420783ba)) (q (w 0x10e4112822d16f2 0x1042141c0bf0bba 0x1c9421c8d03050e 0x27444eb84f906fe) (w 0x134c30f87630e1a 0x25c41b42d78afa 0xb5c68e87fb104a 0x25c16b8854812f)))) (q (q (q (w 0x31b204bccd318f2 0x94447e87a70182 0x64414180970f56 0x12dc2538ac50bfa) (w 0x25e159816317e6 0x20c4141c44b0fe5 0x2dbc1fec03305af 0x58c04b8c0d0a3e)) (q (w 0x118c2328856812f 0x8bc674824518f2 0xd8c2394411806a 0x17bc0bc84eb15ae) (w 0x10445d0825116d2 0xdfc21c80c1017e 0x355c3b189d109f2 0x28841178ce9048a))) (q (q (w 0x129c56285fb0322 0x58c04b8bf30976 0x2f9c05841918566 0x8be1ed80bf056a) (w 0x9164188ab31011 0x355c3b28a010066 0xd8e6698c7919d2 0xabc208c51f0bf9)) (q (w 0x2fcc253822f06c6 0x25e00e809702c6 0x190c65841638322 0x8bc1fe416382c6) (w 0x25e0b180968323 0x1fd20b1c43f19a9 0x58e0b188430886 0x8be3fa897f0ff9))))))) (q (q (q (q (q (q (w 0x2b121b1c2b30ac9 0xff621b82b3112a 0x58a231c25f15f5 0x119604b851b197e) (w 0x181c302854d1381 0x12860618bc088d3 0x174a2b2c54d104d 0x2e421c45bd8c7e)) (q (w 0x11946b045d3951a 0x2a1429d89fc8c1f 0x1e9c506846316aa 0x2cc362453b84b2) (w 0x12ec25b82590f92 0x1e9c231853b0886 0xc940f640b384b2 0x1bf415287511ac6))) (q (q (w 0x203442188210ef2 0x1dec3ec87a90fee 0x118c12c87a70166 0x25c2de860f1562) (w 0x8bc3fd40b388ca 0x8be55884870886 0x1dec23481711829 0x217418087a90fb2)) (q (w 0x1fdc40688431042 0x25c6a28465045e 0x3342059c60f0166 0x1194059885f1ac2) (w 0x2e3c08382728167 0x35841578b9902b2 0x274546422f84a6 0x119411780b284e7)))) (q (q (q (w 0x2cc00e81908167 0x32fa0c8c09706c6 0x2dd460644658a36 0x1bd43714469812e) (w 0x1d84386890b0f8a 0x295464d44878ec6 0xf6c5cc8167090e 0xabc5ba84691442)) (q (w 0x15a40598bf3094e 0x2b0204bc0970322 0x2ce05f82b519ae 0x1e143d987e11151) (w 0x20bc5ee882c8323 0x60c21a43db904a 0x18e450986351ad2 0x30c65944698972))) (q (q (w 0xacc1fe85d1112a 0x25c25c8bf30676 0x121e5b38cda87fb 0xc040f381bb0e35) (w 0x31f42358a850392 0x121c45083f91916 0x15d41fe822f1562 0x11a46108a0d13de)) (q (w 0x72604b84b917e6 0x72431e88d10bed 0x1a45774097812e 0x176403041c980ce) (w 0x8be0e480ed1abe 0xff63fd81250ffd 0x14c2234cd43106d 0xff4401448789b6))))) (q (q (q (q (w 0x14ee159889487fb 0x142a2b4cbed108d 0x142a2dec3f907ea 0x2d4a307c50f0456) (w 0x5437e86e90af2 0x138c26887710de6 0xacc54446c589ca 0x1ba62b386188dc7)) (q (w 0x125c45181d108cd 0x119e24a8c0f0d32 0x125e04b88b50d89 0x2c0188c411529) (w 0x357c1178989001a 0x1bce32185f68d33 0x17bc12f8c470869 0x138c2728b228deb))) (q (q (w 0x1c9645a86f50dfb 0x1bd23b8c38f0869 0x119e24a84671366 0x119c27089b30df9) (w 0x25c3928771092a 0x340058b2288cf 0x8be6af822f1312 0xf3425287c11659)) (q (w 0x2ce46618c4706ca 0x1c946ad822f18e6 0x119c6af86fd1772 0x8be04b8771012e) (w 0x226a1b2c6c5012d 0x2a1417144678716 0x8ac0ee80ed16e2 0x1454287850b0b42)))) (q (q (q (w 0x8ae6a28b39012e 0x29e43a680e71201 0x1a666af86990b2a 0x3b4307835f0061) (w 0x143a37ac46b08de 0x177a017c02f0062 0x129410f83d907a2 0x11d42d080e70a1a)) (q (w 0x1bd4115835f14c6 0x25c28a8699005e 0x22c463b8d451abe 0x14546a28d5f0dfa) (w 0x16ea017c097045e 0x26cc362421f845a 0x28342708497092a 0x60c286422b812e))) (q (q (w 0x2c8a117c60f127a 0x1294644811515a6 0x11bc1e683b51ab6 0xf46115802f08ea) (w 0x2c8c5b68d5b114d 0xbc1e880ef05b6 0x2a1451642db8456 0xb6c115846f1672)) (q (w 0x31121e8cb71005e 0xf4407680ef127a 0x25c16d802f043e 0xb6e5b889f6843f) (w 0x26221e8c22b0de5 0xb6c00581990406 0x8ac12f809716e2 0x25c1e88519043e)))))) (q (q (q (q (q (w 0x13459c89b48407 0x2dc416d81990042 0x80c12f8013012e 0x25c1e88519043e) (w 0x286c4d941998456 0xd9424b80ef0407 0x66604b819909c2 0x26e20e6c1cd05c9)) (q (w 0x25a10fc3f907ea 0x2d820ccc1990ee2 0x8ae25281dd022e 0xd7c48143659672) (w 0xb6c23a826100c2 0x1454117813501da 0x6646a2802f012e 0x11d41c5842887a3))) (q (q (w 0xf442cf85bd0a16 0xe2e04b81990a2a 0x11ba1e8c04b1505 0xb6c1174495950a) (w 0xe2c12f8d45005e 0x22c404b81990a2a 0xbe04b81990a2a 0x80e07782031169)) (q (w 0x2ce403583a70455 0x3bc45a820308ea 0xbc27284e10dfa 0xbe04b81991a8a) (w 0x66642585791091 0x142a115cd7305cd 0x2a117c3fb07fe 0x98411542db8722)))) (q (q (q (w 0x2c721c5c06700c2 0x2a021c8c4e509c6 0x2cc1c88009066e 0x28342f6802f096e) (w 0x4e41c54391812e 0x1394270839101da 0x25c0178a0d09c6 0xe4636c813c805f)) (q (w 0x2f9224bc8ad141d 0x284c1b244a5867a 0x11d42d883b3074e 0x3c07788b50012) (w 0x3be04b802f094a 0x1942338a131771 0xd9601780970b62 0x1bc4233c4d516a5))) (q (q (w 0x34ac00a85750b4e 0xd940068ba51932 0x3bc04b802f094a 0x3be04b80ef0dfa) (w 0x3ba086c10d00f1 0xbc25c809718ee 0xd962ce8afe81df 0x145431e81d3190e)) (q (w 0x3be017809701de 0x11bc24a8b39040d 0x12fc033822b04a6 0x18e463b80ed067e) (w 0x12fc19f8d6918c2 0x3be04b802f01de 0x2cea103ca370e71 0x14541b244958b52))))) (q (q (q (q (w 0x1fec225884686cb 0x143e5a68022894b 0x15122d4ccb9106d 0x6b42a081ad169a) (w 0x223401185fc8b77 0x2a415d81650576 0x15dc52641659696 0x11d427384288b7b)) (q (w 0x12f42d683b30422 0x10a6386891e8423 0x12f625e84bf0019 0x207a25fc2990fdd) (w 0x272a34cc7f10896 0x9241a346c584b2 0x34ca1a3c17105d6 0x2fcc19d8a0d06c2))) (q (q (w 0x35b237ac4b9086a 0x87e5e483af043e 0x304a1d7c25b18e9 0x167446246fd8682) (w 0xc340fb82e48e4b 0xd22186c253063e 0x12f457747718286 0x18c13082110e9a)) (q (w 0x22cc2d384e108c6 0x80c54640638dea 0xe341c78c7700c6 0x18e37a84b9086a) (w 0xee40c5804b1785 0xa1c630420397c2 0xe3403182031166 0x12e421b8435071e)))) (q (q (q (w 0x319c21340638dea 0x21e42a688848423 0x22045a3887a84c3 0x12f64c98838850f) (w 0x10da281c5030869 0x1f7c40c42038406 0x30dc10f46f5905a 0x87e25c806b071e)) (q (w 0x26122eec3410bb9 0x17123a6c37b0fce 0x2a3a3c2c4090aee 0x345c16647c1968a) (w 0x1f1639b8816859b 0x1f266a787cd17f5 0xe961c988d30749 0x72a338c70d0ce1))) (q (q (w 0x18407841cb867a 0x62a078c04b0752 0x2bd21d4c3f506be 0x25944394425884a) (w 0x10d23f0c87b1102 0x27d44a5489b8752 0xb7611f82dc9143 0x22a63e780cb0f95)) (q (w 0xa52458c91b1109 0x65e1a0819704b6 0x11d2468c1dd03cd 0xb5442c43a98752) (w 0xabc1288c2685ab 0x1b6636c899a91a7 0x138c289835f1791 0x226c23a48fd8022)))))))) (q (q (q (q (q (q (q (w 0x23f403582029137 0x16cc0778be50452 0x12e4031809700ce 0x1245e142038f0e) (w 0xf3c2b9843708de 0x138464485451ab6 0x8944628a130406 0x25c0778be50b66)) (q (w 0x80e25c80630f0e 0x34ac37884670029 0x5664c800d0016 0x1ce2112c9b70dbd) (w 0xd0c5d2446789ca 0x151663085a709c2 0x23c42058631188d 0x23c22b9cc25186a))) (q (q (w 0x18c609a81310752 0xe3c10f83a717dd 0x3b40c5421f80d2 0x1b7e61a8b12874f) (w 0x80c00ac0090029 0x15d431c893f140e 0x25c25c8a130b4e 0x169c31880630f0e)) (q (w 0x12e431c8a130c6a 0x1bc60318787012e 0x18f42ba85b10029 0x80c25c86350c6e) (w 0x563c38063012e 0x2f2400480f10771 0x3400580090316 0x25c10184b9127e)))) (q (q (q (w 0x263c3806301de 0x24316821f1859 0x25c10184b9002a 0x26031878701de) (w 0x34da006c3430c6d 0x15cc00640159996 0x25c25c80090c62 0x1252004c0630f0e)) (q (w 0x15141d98a7d14a6 0x1c94378820309c2 0x12e403180970012 0xcec31a40098f0e) (w 0x18e224884a801b 0x20aa078c579168d 0x334a0c5c83d172e 0x1cbc04b4203857a))) (q (q (w 0x300406a42038406 0x306206ac0ab0576 0x18bc626421f8fae 0x21a423c885c8773) (w 0xe1444c44958d7a 0x154c34843838706 0x15545bd438582e2 0x10dc69284388973)) (q (w 0x10b462780850022 0x4dc12184348a8b 0x19e421b457380d2 0x2bd42488b0a8c5b) (w 0x6d414485ee8c63 0x2d3c0a380130302 0x7c025804906ee 0x20c200fc0c1006a))))) (q (q (q (q (w 0x112c68041478896 0x29543b4865f028e 0x1ffc20987fc828f 0x224450687b5028e) (w 0x12643068377169e 0x1314035801f0856 0x18e462984a70f62 0x30c1b38cb10bea)) (q (w 0x6b431885190c5a 0x12c24c816c803f 0x30400f8435098e 0xd1200fc5190c5a) (w 0xf5c03585d10d7e 0xd6412180310932 0x1ac51d4031898e 0x1afc63684c50ba2))) (q (q (w 0x9441eb83750046 0x1f34685804e8097 0x94421580ab0096 0x3040618031086a) (w 0x18e42fa85190c5a 0x184468540319962 0x7c1288031147e 0x28fa00fccb10bea)) (q (w 0x7c21385451716 0x73200fc5191962 0x6c4149403184be 0x22ac26289e311ca) (w 0x18b41fd8799164e 0x7c05f8acb111e 0x32c431c85f50a32 0x20ec4a78836803f)))) (q (q (q (w 0x51e00f8c1a8097 0x5b63b78bb505c1 0x7361fd88e519ad 0x290c05f888f04b6) (w 0x1822263c2b51596 0x153443145f585e2 0x25e4444460990d2 0x12f625e883e8cf3)) (q (w 0x2122378c86b1111 0x112c42247878896 0x21ae02484a28f63 0x128a44cc6911239) (w 0x5944468b4b07aa 0x12ec21a48c581aa 0x1f7400487ea91e3 0xd6c16c804e91fb))) (q (q (w 0x1f5c08b84e707aa 0xe842c4852e85b3 0x2b04095810c86b7 0x43615d825113c6) (w 0x14be06a80a911d1 0xb6c01645898576 0x17f2016c0bd0172 0xaf44a887d792c6)) (q (w 0x1f5e3eb85fa91d3 0x2442005c00b1969 0x50410749018492 0x240e2a488488283) (w 0x4345ce81b10039 0x304452d41b192ce 0x27b2488c2530622 0x2a6c27380bd01e6)))))) (q (q (q (q (q (w 0x2c9248dc2530bde 0x3bc48d806500c2 0x9dc04e80a5166e 0x7dc31c82530576) (w 0x3bc052891102ae 0x9dc04e8275166e 0x18612983110576 0x18430a83d90c2d)) (q (w 0x27448881f7009e 0x9d413b80ef014a 0x94c18882bb166e 0x4540ab8b1e80c3) (w 0x7ec51f804f002a 0x185c1ec82531642 0x2c7a032c3110c2a 0x2ff204ec049022a))) (q (q (w 0x2be40278711010e 0xf64129800f013a 0x29618886150c2e 0x2408ac491005d) (w 0xc4430b80a500ca 0x2740578b1e80cb 0x5600a815703ee 0x28fc0fb82af04e9)) (q (w 0xc4408a8b21002a 0x19431c806104a6 0x2765a785ee802b 0x1240fd8911164e) (w 0x5435f8253009a 0x55e6ac88a2814b 0x18fc0ab8a150ae1 0x29400a80650d7e)))) (q (q (q (w 0xb9429b8a0c814b 0x9dc0578107148a 0x5435f80a5055e 0x18fc03082530622) (w 0x106457b401580ca 0x45445a8b571576 0x3c0328639005e 0x562017c0150022)) (q (w 0x19600a80a3028e 0x134024849f0f91 0x3c1298311163e 0x1afa052c02f002a) (w 0x2be02681fb093e 0x2bc4f684e11779 0x29408380a105ca 0x3c030831100ca))) (q (q (w 0x94c00a85ef005e 0x27b402480ae8143 0x2be129831105ca 0x303413a81af11f5) (w 0x94c27b82af11c6 0x2140078107015e 0x5401780a1014a 0x56032831100c2)) (q (w 0x1de2030cc8110b1 0x98c175826518ba 0x2161a1800a80cb 0x1962050c2b31025) (w 0x188a052c40908fa 0x2a057c61f0436 0x1d3a083c4c30982 0x40455341158cee))))) (q (q (q (q (w 0x5ac00188df04ca 0xf5408b84a282af 0xab456041af885a 0x7ee5f5863683ef) (w 0x2a10dc4e10d69 0x86a20cc5a10b3e 0x11ca24fc1950a2e 0x14d428540e581ca)) (q (w 0xf5c1ec84268a6b 0x14de2bc887e87af 0x311c289843b1279 0xf3c5f485348877) (w 0x8bc30743cf89c2 0x147628e8cf6845f 0x14d640285790ff9 0x87226ec4dd158d))) (q (q (w 0x16dc6aa421d83b2 0x167e24980968ae3 0x41a307c95102c5 0xcf400546b58b5e) (w 0xaf43974711867e 0x28045808d708ef3 0x187c09f81430eca 0x134c2be87170dfe)) (q (w 0x210c16a872f10aa 0x217c2558ae7057a 0x1f643bd885310b2 0x18e431f84770f52) (w 0xb56077849d0c1e 0xf9c1aa824d000d 0x134c4a781750bd6 0x10fc3d28777108e)))) (q (q (q (w 0x1aec22c876313a2 0x1e638840f0ec2 0xc9462582590ae1 0x1e00386231aae) (w 0x1c1aac43f1089 0xd52003c0ef183e 0x1cbc0038c1f0956 0x18e431f8477057a)) (q (w 0xb54077849d0c1e 0x127400a8af302c6 0x494423400781de 0xd1216ac84b109e) (w 0x2cd224ec06900d6 0x15c6607863f0932 0x1992307c3371531 0x17121b5c64d06d6))) (q (q (w 0xa521f0c57f07c2 0x2a094c12b0252 0x2eaa095c5990b36 0x145c5248c1d187a) (w 0x1ec2ef4599832a 0x184c55c861480f7 0x2ebc511800a8b37 0x153440947179762)) (q (w 0x22d64d2872a8f93 0x1b5402e84b50779 0xef61f481c50d4a 0x1c1c3f887431581) (w 0x96411d82df05d2 0x20ac40e8a7f064a 0x2df4399865f18aa 0x233c0dd872b125a))))))) (q (q (q (q (q (q (w 0x15244e187290e3a 0x2360468a8c87d3 0x208236ac32b1069 0x25ea3a1c823081e) (w 0x25a2b8c63f0ae2 0x33ac28a863f038e 0x21544808820838f 0x2d3a47dc833101a)) (q (w 0x9fc4bd85ef147a 0x15c42fd827f8c5a 0x145455589390a8a 0x1fe2480c63f19d6) (w 0x2032488c7f7081e 0x210a48dc80f081e 0x2b9a48ec845081e 0x24f6480863f1556))) (q (q (w 0x24f446d88f713a9 0x17a42f2829f02e2 0x33ac48e851b1236 0x240431f8aab1222) (w 0x24e43a148db838e 0x71c480863f11b6 0x1d0e31f8aaa838f 0x58a46dc8f51361)) (q (w 0x2b9a3a1c41b0e86 0x18fc55587430ae2 0x23de01988088ae3 0x23ec2fd827f0a89) (w 0x71c67585150a36 0x15c431f8aab0e86 0x302a0e3c63f1272 0x16bc005427f8742)))) (q (q (q (w 0x152c05245718b5a 0x1d0e2608be28c7f 0x23ee14d82a5100d 0x12fe47d84bf0fe1) (w 0x20a21fec3fd1009 0x1d523f8c82714fe 0xa6444f8301070a 0xc5404480f2870b)) (q (w 0x2fdc11381e705ce 0x18cc1ff8b450b72 0x22612c833b001a 0x8ec2a486d908d9) (w 0x16e619f800a844f 0x2a3229cc4910a71 0x2bd404f84c719ce 0xbc29c8491084e))) (q (q (w 0x1da017cb27084a 0xbc0b14077871a 0x131e159872e884b 0x74058850103d1) (w 0x2fc44781b10bfa 0x109415a80970ef2 0x24101402f805e 0x80e59e809683d3)) (q (w 0x6dc0dc81fd0301 0x146415983af006a 0x25a0c0c0970406 0x14420c0c1810ef2) (w 0x10241d241b78832 0x1cac0dcc7e10b8a 0x103438989d10e3a 0xf8c21a837f129e))))) (q (q (q (q (w 0x21ec20d8451094e 0x21cc0048889195a 0x6e20fec02f1102 0x274438e8a0107c2) (w 0x104c3b187610eca 0x21cc656887b083a 0x106c22881fd1102 0x288401780091112)) (q (w 0x1bca0dcc02f1916 0x26a20fec02f0012 0x26744378a5f14ae 0x322c67482d507d6) (w 0x21d43c288508407 0x23d4101887d1106 0x1d5c3a789d11402 0x109c23b86030eaa))) (q (q (w 0x240178c8b0372 0xbc2b681fd0046 0x2b3a0c0c4c70302 0x60428f41b982ca) (w 0x12b420b8b0683fb 0x19bc324804303c2 0x10e36b86dd0d3a 0x78662384330815)) (q (w 0xc742db819b040d 0x66e1578251167a 0x60c12d825d0875 0xe3c56581390166) (w 0x16dc0f04183911e 0x60c2f680b283c3 0x223c1c781e10272 0x30aa0c1c2b51596)))) (q (q (q (w 0x29c03c40b98172 0xa3c06980d115d6 0x185c24d8af883c3 0x22bc51f86128407) (w 0x782103c2030626 0x2fc15a8259003a 0x3ec1a988a483c3 0x14f212ec45b08b2)) (q (w 0xb560d6878f1656 0x60c1a9c0bf0c59 0x10760548cc6874b 0x190c4f1801f0039) (w 0x2b2c15a85fd1156 0x7e1d287991556 0xee4455801d13c5 0x1e641fd8037003e))) (q (q (w 0x60c05f8acb111e 0x7e1d28aab056a 0x29ba1d2c01d0b11 0x434058401f803e) (w 0x2fc15a801d17ce 0x1096456899a8163 0x10ce0838d650015 0x330221dc01f0ffd)) (q (w 0x267229cc61f134e 0x26543f945b78eba 0x3ca34ec7ff0fde 0x44079400f801e) (w 0x21e0438a8c8023 0x2a3204fc09f1519 0x3a454640c18182 0x28e0518a8c81d3)))))) (q (q (q (q (q (w 0x7da079c5a7139d 0x96430741f784a2 0x3a6074838a8c1f 0xd6a12dc25b12e9) (w 0x7f4056435b89b6 0x7f609987c0815b 0x340a1c5c41b02c5 0x134c1f046d998ae)) (q (w 0xafe62b82be87c3 0x2c2044c0090111 0x5c12e40b18306 0x1b76204888084bb) (w 0x2152379c6390c65 0x1cbe4238873170e 0xdaa2d5c1370b55 0x193c27884ef02d6))) (q (q (w 0x1d7614e89228c9f 0x33f23c2c32d0c41 0x303401747c1939a 0xe14606881c8fc3) (w 0x68427b8639107e 0x69a3ffc5771072 0x8ec62c834f023a 0xab46a9411d854e)) (q (w 0xba40b38275034f 0x2df43a4865f023a 0x9443d187d30c36 0x26dc1b684ce84eb) (w 0x1864185847701fa 0x151c2aa85570b82 0x191c60b82750e16 0x8ec00488350eea)))) (q (q (q (w 0x1cfc48582a70aea 0x47417487470e0a 0x20f45be87490cbe 0x1e8c3e9883b0c36) (w 0x16043ff84d3103a 0x1c0a07ec83b0afe 0x19bc30c8477095a 0x12e441f85470b82)) (q (w 0x3f417f83010fbe 0x1c1432f811d05d2 0x20f45be87470e92 0x1e8c2bf85810ffe) (w 0x20ec26987750fa6 0x3f600488350c36 0x2df43a28a010489 0x2f1441f8639107a))) (q (q (w 0x47641d81a10dc2 0x89419281a70519 0x197c5e885cd0aae 0x1d240c281871402) (w 0x2df415388f30e8a 0x1dd43d18639107a 0x94441d823b0342 0x267c41e4187903a)) (q (w 0x24b448f8b7d02ce 0x293c39582e90e1a 0x61c41f8bc5175a 0x8ec07e811d103a) (w 0x2ca07ec83b0342 0x7ec2f684c10986 0x1341ec83cd0a7a 0x1fcc21387990946))))) (q (q (q (q (w 0x28e42ba88390896 0x192c419883f133a 0x1d5c5008c651062 0x1d543868bbf06ce) (w 0x20fc5e2883b113e 0x12ac29c40b3906e 0x124469f8b26823b 0xaf400480970fae)) (q (w 0x69e0a38a2a830f 0xd9c21f888d1065 0x2cc40e8bbf1062 0x20fc41b870d178a) (w 0x1d5460b40b3830e 0x61c41a883f0166 0x2ce23281a71076 0x12c1bf888f05ad))) (q (q (w 0x210408e876313a2 0xdfc46e804a823b 0xed427986d90e12 0x1f8467f83671796) (w 0xbc2488147084e 0x319441f811d106a 0x2104515883709a6 0x10dc25b80368097)) (q (w 0x47658786d90182 0x3ac0958ac51751 0x33fc2cf8c031522 0x12c08e84e7076a) (w 0x129c50240eb9456 0x11dc3018bd70eaa 0x297a08ec54d09a6 0x23d41bf8435094e)))) (q (q (q (w 0xd9c277840d0e12 0x33142a6811d084e 0x210426980eb1072 0x12c0e3883f106e) (w 0x97413640eb9456 0x92c35989970cee 0x1d3c2ac85e9049a 0x1c3c14c89550eaa)) (q (w 0x20745e58d311a6a 0x20fc23e87d30f46 0x6c416b411d8342 0x21042558303023a) (w 0xacc3eb411d907e 0x20d408e8809030f 0x12c0e3883701d6 0x80c10f83188097))) (q (q (w 0x147c07e85f681d7 0x3f6404804b106e 0x3f431e8aab05ad 0x2cc141404b8096) (w 0x18b2025c04b1062 0x95c2f740b38182 0x4763d580a281fb 0xebc2f784e30145)) (q (w 0x1e20fdc251034f 0x34406a89eb0176 0xabc3bc80a9003a 0xb5c0c1804a80f3) (w 0x2ee25a8b808097 0x3564ac859114ed 0x4210fc08102a5 0x3a122cd21025e))))))))) (q (q (q (q (q (q (q (q (w 0x1ff2097c245025e 0xa9440142458a9a 0xa94122425d9032 0x43212ec25d0f92) (w 0x9842b28275803a 0x1f2412e82a70532 0x98413a882c8507 0xa0c40c82a70532)) (q (w 0x1124130425d84ba 0xa0e2a6884884eb 0x315a146c54d10ad 0xe3c01642d7871a) (w 0x2e4117402d871a 0x2e621c8435017a 0xe3c06182db0181 0xcc02540bd871a))) (q (q (w 0xd0c1f98364845f 0x1674392890d0bb6 0xb6e28a863d0dfa 0x1ee2185c63d0065) (w 0x112c122434388ca 0xd0e141834306cb 0xd0c13180090065 0x182423e89f286db)) (q (w 0x1f2417b824906da 0x976300834304ba 0xce414a85090871 0x159412e804b04b2) (w 0x1ee420c80c316fe 0x98422482828687 0x9821a1c6010686 0x1dc28a836d889e)))) (q (q (q (w 0x10e405f80c1048a 0x26e414187b90c02 0x65428843438686 0x138c28943d98a2e) (w 0xa2e4dc80c10516 0x2dfc025825d0ac9 0x1ee4300844904c2 0x2a12ec3370506)) (q (w 0xd0c1c7825d11ca 0x14541b6824484bb 0x1aac14a80bd017e 0x315c14187b90c02) (w 0x2f612e8343071a 0xc0446a80e90979 0x113c12281f70aca 0x9842f9873f1216))) (q (q (w 0x30c14782970c02 0x60c1b2436d98ae 0x1f24205828306da 0x2f40618295032a) (w 0xd0c1c68c5704ba 0x97654e8980817b 0x2f433c82db04e9 0xa0c3dc85470c02)) (q (w 0xb6e11e834c817b 0x29ca146c4470519 0xd4c1b243438906 0xad4157854486db) (w 0x74086836487e7 0xa321b2c7b916ea 0xd9405e82450a8a 0x3440968422848b))))) (q (q (q (q (w 0xad405f801d01a6 0x1ee412284651596 0x10ca05ec0bd06da 0x34631e81d30e86) (w 0x1f42069cb5b0c0d 0x86427c41d3855a 0xf545a7421989fa 0x180405e8274848b)) (q (w 0x122c49140bd8506 0x8c42f04275860a 0x1c3c40f4231869e 0x78447b42839016) (w 0x2f7a146c0bd0e1e 0x74297828d03c2 0x2aac2fe863d0a36 0xd9c3c1428d856a))) (q (q (w 0x24c448584ef0c06 0xdb62708a0c86cb 0x204a205c22d19b1 0x110c21d440d870a) (w 0x11cc0158ca48847 0x9541d68561091e 0xc684402b9a82 0xacc1be44478136)) (q (w 0x180400f886508fa 0x1ac40b6437d84c6 0x19bc4f384b282db 0xdc43de44658176) (w 0xc944838ca886e3 0x56212ac02b04aa 0xbc650415983f6 0x6e43c541fb8012)))) (q (q (q (w 0x11dc0fd88c702e2 0x60440d802f1112 0x220c428887d09aa 0x109c0fd41b98012) (w 0x6e4017856d0046 0x22042bb887a8373 0xabc41441fb90e6 0x16c21d437d86fa)) (q (w 0x211c2bb884880b7 0x2b2c1dc809e8907 0x96e216825b017e 0x11f42fd897d06ce) (w 0x21843fd82bd0e5e 0x120c2258a2110ea 0x17ea259cce903f6 0x25f4030836704b6))) (q (q (w 0x1ff415e89e1170e 0x112c25985771282 0x2b4510848303f6 0x21d2030c05b0a3e) (w 0x102424b425b9282 0x1fe43fa8497982e 0x59c174899e8967 0x1c3432f8b5f0e0e)) (q (w 0x211460b87550eb6 0x8ec0c184b30896 0x12d622587f88967 0x162457044bd908a) (w 0x12cc427843f10ba 0x1fba259cc8b003a 0x2e1c40685890896 0x12cc40c880b09aa)))))) (q (q (q (q (q (w 0x12ce0308519003a 0x1096141842513f5 0x13f642782271059 0x208a212c23b084a) (w 0x13f4141847d044e 0x60c3f74283884a 0x12cc141880b0896 0x184645851900b6)) (q (w 0x204c24b88628507 0xa0c43b887b1092 0xa0e0308c8b0a32 0x2832212c57900b5) (w 0x5c4463804509a2 0x21f44098165104e 0x21dc21f88570012 0x1142258534808b))) (q (q (w 0x351a022c8770012 0x8c0228477084e 0x21ec28c88490ada 0x6e4212828300c2) (w 0x162456740238506 0x20ba022c851003a 0x214440d8045044e 0x214428c843f10be)) (q (w 0x11643e888304b6 0x284c31c89bb020d 0x8e02280230aea 0x10ea022c4831095) (w 0x1860cc85790896 0x8c6748183195d 0x2dbc011c02300c2 0x1842bc8cae80c3)))) (q (q (q (w 0x66601185fc82cb 0x16a0dcc88b1361 0x129c267416582ca 0xd3c19285c30c6e) (w 0x15d418081451886 0x1d643ad87050cbe 0xa0e41389830536 0x2182212c1070869)) (q (w 0x120e4f0847d0aee 0x15dc3fd844b0089 0xe1402d404580b6 0x259c59744979022) (w 0xaf40cc44b38046 0x21b402284b3092e 0x16c2bb8786808b 0x125c4b387fc892f))) (q (q (w 0x125e02d85770046 0x1ff42fe82bd0819 0x8c24b8b2f0506 0x59412d80090906) (w 0x116022805b0aee 0x1140fd802315f9 0x1160b2805b04b6 0x5960b280610f69)) (q (w 0x8c2ba82850a19 0x130c35541fb808a 0x142c28681fb086e 0x8c0b280450aea) (w 0x10ac122842c83f7 0x10dc317825c848b 0x17b427282451a0a 0x15d403b85f703f6))))) (q (q (q (q (w 0x8e0b280450046 0x664011806102c5 0x11605182768047 0x2b2c4f187991155) (w 0xcdc005406186a6 0xeda0b2c2df0672 0x66629f854307f2 0x10aa0fdc131001d)) (q (w 0x60c030425b813e 0x1ed460f885f00c3 0x228c37c425d803a 0xa0e2158427014e) (w 0x123c32c85750e95 0x10a43aa428588ee 0xcb438a42bd982e 0x6621a9cd4b0b26))) (q (q (w 0x10b20ccc01309d2 0xed404643f9813e 0x39608b811301ca 0x44e37886071111) (w 0xdda206c5b50c25 0xb66215842d05b2 0x17e2214c2f11245 0x97415984910c86)) (q (w 0x7a412e44838012 0x28a241c4830012 0x94413c84978f4e 0x27c56744b382fa) (w 0x146404b8b0f10a2 0x2412e81810906 0x6043d38377085a 0x120c28c8097091e)))) (q (q (q (w 0xa12261c00904ba 0x130c2f68c57076a 0x124444485530812 0x120c28c809710a2) (w 0x2412e88830302 0xa16004825d06c6 0x9445ce8ae31581 0x130e485877c8907)) (q (w 0x242c17b84df0c0d 0x344a261c4c30fb2 0x23c5c444d18d42 0x24d417b82490986) (w 0x1cdc0c387ca8987 0x1f9449a86010c36 0x1cb447e44c38986 0x10ea261c90b0986))) (q (q (w 0x1a24133829b113e 0x260c12482f7126a 0x14b421d44fd9216 0xbdc27e889f10b2) (w 0xd8c4858249126a 0x10ac14b8a6a89fb 0x13f447b45098bfa 0x1cdc30d82630582)) (q (w 0x12544fc44fd926a 0x38a285c90b0c02 0x1cb4432450d80ae 0x109c4eb85088a23) (w 0x92443a809709a6 0xa1449a893105ee 0x1422296c4fd0012 0xa1449a82f70492))))))) (q (q (q (q (q (q (w 0x2412e852d0a32 0x2412e81e909fa 0xa1628581e989fa 0x242c17b86010225) (w 0x109a089c1e909fa 0xc9465381bb0b76 0x13f631e85970c66 0x11dc27e85530a21)) (q (w 0x1a3c14282f70c0e 0x242c5c880bd03d2 0x161465341138226 0x2584286805e83d3) (w 0x1b440718121194e 0x1a3c124841f0126 0x123417b86071722 0x111c68984811216))) (q (q (w 0x19ac34686810d4a 0x92411981750caa 0xf1400b84c30d1e 0xbdc30381031722) (w 0x24d417b826b1216 0x242c5c880bd0a46 0x254c6b5405f8492 0x17c15180910f76)) (q (w 0x285c08984c30da2 0x40c5c883c5002e 0xbdc135890b0c0e 0x195202fc9350492) (w 0xf1426186810466 0x242c17b86071722 0x24c063809a8127 0x285c02f841f0102)))) (q (q (q (w 0x242c3038103002e 0x24d412482f704d6 0x15c09081e8802f 0x264c689808301c6) (w 0x1954346868f0492 0x130c00c866b0d4a 0x7c417b8607078a 0x17e00b890b1722)) (q (w 0x329c4b0814d08a6 0xbdc30380170d1e 0x242c17d40819216 0xc0a682cc8107) (w 0x1a34368808100be 0x7c41e2865509da 0x9244778b910c0e 0x130c347890b05ee))) (q (q (w 0x5e04180170032 0x51c22588e91009 0x6612e8c4910a2 0x17e59381ad0c61) (w 0x1f1a040c0a30855 0x10e2041c7d90152 0xe3428984350b56 0x31e12b809389c2)) (q (w 0x38e2f989251a3d 0x6ac0c280c71165 0x684039806f1152 0x4865ce87c6818f) (w 0x17cc3a28913018d 0x5d60c187c6818f 0x31c3f287d50896 0x5d614f8174818f))))) (q (q (q (q (w 0x282c3e741e9818e 0x31a0f4c4e103d2 0x7a43f240c7854e 0x197406540c7818e) (w 0x7c63f281e98542 0x18720f4c1e90f9d 0x38a12bc5f311d6 0x20a071c27b05d2)) (q (w 0x38c3ea8445089e 0xba468f4083854e 0x8c1c885cc81c7 0x13343ea87d90fc6) (w 0x1cc03a82bb0152 0x14c01c80510322 0x1f9401d8055007a 0x172a12ec0c70106))) (q (q (w 0x1cc03a82858a92 0x1440c885bf0046 0x15401e80530072 0x38c4cf429f8076) (w 0xa7c15287330cbe 0x1f1c0638b7f0fc6 0x38e04187e504ba 0x28045bf829f0fc5)) (q (w 0xa5c1748d1f0d9a 0x1f94071827904f6 0x347a071c0c70106 0x976180829915b2) (w 0x97213dc5290e55 0x1440c8825d8a9a 0x15401e80530072 0x31c07187cf0076)))) (q (q (q (w 0x64413d829e8547 0xf4029803900a2 0x38c3e7803b00aa 0x1fa40e387e3018e) (w 0x250c236427b8546 0x9ec0f840cb8196 0x1722071c0e30f9e 0x1f8c0118549116a)) (q (w 0x1cc03a896d0a2a 0x64426a80e302ce 0x14c01c8051018e 0x9ee01d8055007a) (w 0x71c3f180230509 0x24c43958b5f0fd2 0x1d430e86950d2e 0xe4028819100e6))) (q (q (w 0xec02a803d00a6 0x31c071816704f6 0x59c153825684f7 0x38e13d87e501c6) (w 0xa8412bc2510f9d 0x9ec0ba87e484f7 0x5d6071825701c6 0x642071c25101c5)) (q (w 0xe402880c70196 0xec02a803d00a6 0x1f8c07187cf02ea 0x5d607181e88197) (w 0x32c0e3825d0fd1 0x38c3e781750fca 0xe401d80c70322 0x1540298051007a)))))) (q (q (q (q (q (w 0x1b2c34b88a8818f 0x98c14c83011a3e 0x32409040cb8342 0x238c13c80b5011e) (w 0x59c0c28251055e 0x1bc038861d0356 0x1a5c34287cf00e6 0x592037c0cb0d96)) (q (w 0x5540cf806b0446 0x1f4c129899f063a 0x354417482f1064a 0x31c0d0806f1a3e) (w 0x2e72037c0cb0f9e 0x267c24180c982aa 0xa5c06381a105d2 0x7da071c2a50f8e))) (q (q (w 0x1d6c32f834b064a 0x25c3ee80e3156a 0x1f1c00e852f0fb2 0x1f3c0378297054a) (w 0x68403980710196 0x282418e406f818e 0x1f3c14c88a88197 0x6844a481850196)) (q (w 0x23d439589d10d2e 0x1f8c2be82ed0e4e 0x1e0403787e9038e 0x15401c803d018e) (w 0xe602880530076 0x1f1c49c88fb1151 0xbb439586971556 0x18e40e387e30342)))) (q (q (q (w 0x1bc3f480390fd6 0xa5c1248cbc8077 0x17ec3e987cf05d2 0x1cc10380eb0406) (w 0xc940e380230c72 0x1fac01d85750de6 0xf603787e90072 0x23042a082d117d5)) (q (w 0x151c30a859b009a 0xf43ec84790b9e 0x8c3798a13094e 0x1c403a803b0aea) (w 0x23f40e387e300e6 0xe43f586390012 0x7c401cc06f0fd2 0xe404187e48077))) (q (q (w 0xa9c30e816704a2 0xf63e780390fca 0x1f94489874516f9 0xe601d803d0072) (w 0x1f5201dc54b0b79 0x13941fc403d8892 0x1f6421f87d480a3 0x266c4568a6480a7)) (q (w 0x1f8c30d855311fa 0x146c3f487d70faa 0x1cc02985fd028e 0xf43f280390f96) (w 0x1f2c01e87e50566 0x41c62d40398072 0x21940e38866807b 0x1560d4879a80a7))))) (q (q (q (q (w 0xde1fd83b9006d 0x1efc3db88a1182d 0x2431c863d0f5a 0x1e8a037c0270052) (w 0x22e400a876513fe 0x4942be89490f7e 0x1c603787c3004e 0x25c5ea802b0f65)) (q (w 0xc9425384ab0f5a 0x27fc310861f0096 0x13fc38988b90eca 0x134c27b80270052) (w 0x300a015c1c70f7e 0x3294051848f061a 0x245a039c09704aa 0x12ac31183250182))) (q (q (w 0x17bc27380730f5a 0x1ce12984f708c6 0x26c42538bf30f59 0x1d9403987a3134e) (w 0x252c3e184f71172 0x1edc01585870f66 0x9c014879f00e2 0x1e6a015c06f0f86)) (q (w 0x1c6434d81a9030e 0x9c01280291296 0x1c6015806f038e 0x51c3d4843f0f49) (w 0x1c6434d81a90f36 0x1edc09289490f7e 0x1bc3e1802b00e2 0x249a015c027004a)))) (q (q (q (w 0x1eec0138029053a 0x327c565406f8056 0x1eec154879703ee 0x1e7c0138029124e) (w 0xac3dd860100de 0xadc22087a880e3 0xaa415387970f36 0x1eec0138029124e)) (q (w 0x1efc037879f0056 0x11243d2402980e2 0xa449c402b8f76 0x17ea037c02b0f3e) (w 0xac159802b0052 0x1c6434d806f00aa 0x134c013802519e6 0x112c0c18796804b))) (q (q (w 0xac3d280250f5e 0x9e0978438804b 0x1992014c0390cc5 0xe4333402b8072) (w 0x1be01c866a80ab 0x172038c0390ca9 0x195a02ec0250072 0x19ba039c0250072)) (q (w 0x19ca03ac039004a 0x225a041c0250072 0x1922063c0250072 0x9432840cb804a) (w 0x9401c8abc81c7 0x486012864c81d7 0x1d420bac0250ca5 0x2b920c8c0250072)))))))) (q (q (q (q (q (q (q (w 0xe44f341a9804a 0x940f641ab804a 0xe455441e98072 0x946a641ed804a) (w 0xe437641f18072 0xe43ca4203804a 0xe43914255804a 0x896012822484af)) (q (w 0x97601280390705 0xdaa0abc03902ad 0x12e2131c039004a 0xe41de42798072) (w 0x943e0427b804a 0x9432742858072 0x9413f429f8072 0xe4021427f8072))) (q (q (w 0xe42324043804a 0x1d40144025804a 0xa8e06580288073 0x152154c2ff0ee1) (w 0x118422e81a908fe 0xb366a487288577 0xbb62d785ad0b71 0xdae05f85dd17f1)) (q (w 0xeb42ec80e5009d 0x39607682e10ede 0x21e2170c9931109 0x3b410843838a6e) (w 0x1a41d381391396 0x3941ce421199c2 0x338409c81371396 0x23943b740e58422)))) (q (q (q (w 0x3b40728c9519c2 0x84605e860281cb 0x255a1c8c3390455 0x300c0e88ce5040a) (w 0x7241da84e7073a 0xea447840e581ca 0x3940768067158a 0x726562889a81cb)) (q (w 0x81612c83910015 0x26621c1c0230705 0x280445c85c7041a 0xb34691420d8afa) (w 0x1d9402381a30426 0x11e26d857d041a 0x1c7427c83e712c9 0x187c3b1876113a2))) (q (q (w 0x68e26d857d07c6 0x212009c01302fd 0xac10140858682 0x291c1dd83df0896) (w 0x12ac4de8866841b 0x2c1434e42cd894e 0x228a1a0c04b0656 0x74a1c8c60d1a36)) (q (w 0x134435439d84a2 0x1ac2d1807a874f 0xea62db8a6080f7 0x9fe0a1813f04fd) (w 0x2d0a1dcc5730c59 0x6221ddcc570182 0x2eca1dec0830d26 0x178c4e981370266))))) (q (q (q (q (w 0x4de19d863307fe 0xf54251811704f9 0x22340548b4b0366 0x17f422587f90b12) (w 0x214c15c8845028e 0x139c1fc41b386aa 0x320c1e6853d09d2 0x1fe4213879d074e)) (q (w 0x267422588630aea 0x21942a986011472 0x28045df8367108a 0x182c3aa87570e1a) (w 0x6cc411835510a6 0x12f20d9c8650aa6 0x6ce0d988610ef2 0x6cc1efc14710d1))) (q (q (w 0x61a0d9c35510a6 0x6ce0d981c70c7a 0x6ce0d989510979 0x18b416a878f1a21) (w 0x8c1f1c4270856 0x6cc3bc84770aea 0x32fc28d89510c72 0x1caa1f3c7b10ff2)) (q (w 0x154c1f3899d0ce2 0x6cc23b863910d2 0x2184269884512a2 0x32fc28d88650ef2) (w 0xf7a0d9c7b10ff2 0x21840d98019024a 0x32fc28d88650ef2 0x214a092c7b10ff2)))) (q (q (q (w 0x49609281b386aa 0xd5442980790979 0x1e41a3882280f3 0x12c092880f0476) (w 0x89203cc0190daa 0x197c4e185cd0aae 0x27fc3b287691402 0x1e4430857d06a6)) (q (w 0x494407823b0efe 0x1e600c86d50096 0xa643fc83a51045 0x896092880f054a) (w 0xd54429812503c1 0x214c1128079097a 0xe9425a407986aa 0x4941aa8853044b))) (q (q (w 0x8944224347908a 0x1512112c3851046 0x283427481e10166 0x9643d3812506da) (w 0x7861a3835510a6 0x7841efc6090e1d 0x49440783471046 0x17c403c805310d2)) (q (w 0x1224245803883c3 0x2b5425784b1068f 0x2adc1818353054a 0x12c092880f0efe) (w 0x21945bf886103c2 0x17c403c805310d2 0xe943fc40538032 0xd54429812500a6)))))) (q (q (q (q (q (w 0x4940f0804b0066 0x154c11d8adc80a7 0x786084860e80f3 0x8ee029863d1271) (w 0x11dc35e86b909f9 0x5c439d869f0d5e 0xcec02543558532 0x18f42cb863306aa)) (q (w 0x208c0e3886900a6 0xf7c092880f0476 0x71c434823b1046 0x219211dc125101e) (w 0x494407823b044a 0x18e438b41b38366 0x89602981b310d2 0x315441186391271))) (q (q (w 0x49440780530046 0x894431823b10ca 0xe4a029c1b310d2 0x121c58085c70086) (w 0xcc2021c57712ca 0x132404784f306ce 0x23fa092c30104da 0x1bc35641b382e2)) (q (w 0x17cc45e84f4844b 0x6ce15081b28477 0x124460780f70061 0xfe4018c499147e) (w 0x126c49740f78936 0xcc61c483b08543 0xd564e1899d1015 0x8aa1c4c109025d)))) (q (q (q (w 0x21721c9c067067e 0x30fc67143b1887e 0x24ac39b8185107e 0xa6439586970d66) (w 0x2204113887b09c2 0xf343cc84a287bf 0x151c07984270012 0x169c16a83df141e)) (q (w 0x33b4113887b09c2 0x206400e8589105a 0x213c36e82f30ef2 0x41c36143df9102) (w 0x320c29e8ba70b5a 0x1e74213804d079a 0xee42b843e78012 0x27a1f3c3e705aa))) (q (q (w 0xf9c12284e709d2 0x277c21a43e787be 0x133c104827e883f 0x11dc20f84a7020e) (w 0x23641b381e3084e 0x1c1414388cf131e 0x1cc438689d10e3a 0x322c2e2872b0e52)) (q (w 0x220400480530f22 0x1b7443d84db0046 0xf7c43983e7109e 0x140a0f1c84f0762) (w 0x8262d985f7020e 0x9fe3ce8b4f05a9 0xa1e01185750012 0x14f43d584e70145))))) (q (q (q (q (w 0xf541e68545085a 0xe9c641828705ab 0x8c2ba800907c6 0xf8c16a827e850f) (w 0x9fe64585470012 0xe9c3d58b7103b5 0x109c2a28b7916ce 0x2c08383b9086a)) (q (w 0x322c13f85ad0b5e 0x2b7a13fc0090a8e 0x289c0f1c84f03c6 0x1694083896e85ab) (w 0x78c31e82d50b46 0xb5619d856e83c7 0x1ce20aac155033d 0x326054841d0192))) (q (q (w 0x223c05f81cd1581 0x31fa0e6c2b51596 0x9640e643b183c6 0x280a0e6c3a50762) (w 0x2b2c44784a706fe 0x7340f188e8874b 0x183c487800a839b 0x73457041e3994a)) (q (w 0xf9403a86ea839b 0x7360e682f28763 0x842179c3b1099d 0xe2a1d8c02313d2) (w 0x2c43fa43b98306 0x106c21f8443030e 0x4dc00643df8c02 0xdc56541378c7a)))) (q (q (q (w 0x106c55580b1111e 0xe2c1ef80bf056a 0xe3c145843c87c7 0x2142d880850517) (w 0x66e46981070336 0x30d458982d70879 0x16c42d98c250016 0xf7c61183e285af)) (q (w 0xf7e1f183df0c56 0xb921f1c55306a9 0x2f6c2f041fb83f6 0x9cc23342e58a7e) (w 0xa2139c4e509c6 0x5ac06586a70282 0x644490836902e6 0x134c3ad865f09de))) (q (q (w 0x1d7c14d870d13b6 0x50618087550d66 0x76452e83d10331 0x128c08588b68323) (w 0x93407043e587aa 0x10ac1f2842c87cf 0x28bc21943e582da 0xb4430a441f8e86)) (q (w 0x157c45f83f70a82 0xcfc19e800b0b46 0x1b603688be85a3 0x28fc0ff82a1010a) (w 0x16940838b028543 0x10a150c2a1162e 0x25941ad80438746 0x252c10c83bc867f))))))) (q (q (q (q (w 0x17419a421989a6 0x43e12f810e866b 0x14c43384491089 0x97e1c482de80a7) (w 0xfde26980d50509 0x2a219c5590055 0x8b6116813907fe 0x27a1c4c38905cd)) (q (w 0x5c409242838506 0x110e0c28b12824b 0xe4a223c6df0015 0x42400741338266) (w 0xc624d80308727 0x79c61081d7020d 0x6de1c781b6889f 0x18ca229c24d01c5))) (q (q (w 0xb462cb863b05a2 0xa52232c0a91955 0x138c07480c11276 0x96450688b309ca) (w 0x53c002898a88cf 0x40413c40058312 0x5c43ef81b304ca 0x8d62bd8234829f)) (q (w 0x268207bcce101ed 0xa0c2154479853a 0xe8c1cf82a28507 0xe7e00c88868547) (w 0x2221d1c04b1079 0xb7a044c1c70c72 0x14c41f541fb83f6 0x18642a381fb0376)))) (q (q (w 0x71c011802f04b2 0x4fc19783488377 0x108c1d2838a83f7 0x640e380231776) (w 0x28040a5833e8717 0x8e438686bb0e3a 0x1d8c3b0876506f2 0xea432d89190826)) (q (w 0x215c42a8a6914be 0x12ac1c5877b10b2 0x71c01180530032 0xe2e0838c208473) (w 0x61429d84fb0aea 0xcec3718855173e 0x1b8c42a84d30566 0x108e0e683df0676)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,492783703919645825499339243800034619490343),(3,1121517817478733993),(4,2089179),(5,13825851550),(6,140754602934459),(7,981874339568910491),(8,981891931754954907),(9,107213927809189),(10,139104932552885),(11,229256563482677),(12,17047691390),(14,1376393),(15,136905305038960),(16,98967590600869),(17,136905305702511),(18,14353287334229856444462),(19,119860056260763),(20,1747438439814627332),(21,1769956437951479812),(22,8892375605648502759575),(23,139104932937947),(24,9335047913925221171363),(25,139650057699387),(26,1245321),(27,636378257700192579945091113110),(28,23576857594774246886965252),(29,4612194984016065724476),(30,140203236114585),(33,151404599881235030769198111991806663833255445070087440255221514244),(34,64382458077957500022702242),(35,38388006967749042387083311),(37,16711630906),(39,13691617436),(40,8523418196280369234073),(41,1785946),(42,1783467236833591300),(45,16712073328),(46,222656339492894),(47,1139531116543639704),(48,136903493099656),(49,16107118704),(50,762635143467024413033241157682),(54,77380661434357071767789744),(55,1823999633479925764),(56,1805985234970443780),(57,224855362748446),(58,213860246470686),(59,130857454854339),(60,4612194959274168221737),(61,631422266524083873873889951912),(62,9445818464106941366448),(64,990909029030469794),(65,217708537167902),(66,17114448063),(67,106663500800149),(68,9408979025202499076283),(69,17046683769),(70,7158138430403755819156),(73,129208120008870),(75,136904634491092),(76,17047683198),(77,10182981046451145187346),(78,13691822258),(79,959373384130699413),(80,1121524962491711528),(81,959373385405841557),(82,4612194985665668800585),(86,1080992569067618523),(87,210015244501039),(88,136903426113689),(89,126457059229858),(91,106663500783767),(92,127558852591769),(93,210015244476447),(94,15704498285),(96,13020446871),(99,215509513912350),(100,7859141737249454227609),(101,1751936541212688388),(102,87971199107220),(104,140204444623035),(105,4612100383681993441312),(106,14094924830806597451855),(113,1787965338231652356),(114,120410818961567),(116,8633950029289935356063),(117,225330175238654026754770034692),(119,136903896236219),(120,1630372891680661578),(121,1148547663124029642),(122,981888635099136155),(123,76472712510880360712069273),(124,8117526766917053014168),(126,15168192693),(127,6491123774565774360724352868352029),(131,17114587310),(134,136901345616008),(135,8670987630974753603747),(137,1878137942200246325),(138,3121499),(141,139652204839033),(142,1058463023441027221),(143,210015244001311),(144,1769950939722170372),(145,7018411948854286449054533474811925),(146,940942035618988395768832237609),(147,130869688240410236721250326),(148,97867676262559),(149,132507192090782),(151,119857237680279),(153,77077655081064639145197727),(155,1148554810352255163),(158,1603343596932210761),(160,7727907577855015686433063026499588),(163,139104932765865),(165,195720317820963),(167,64473805077341989827605427143385096196),(169,10182981049200192692242),(170,1035923583082487973),(171,51176981748309780735544665969199874052),(172,1121523315103932584),(176,1715923141249335328),(177,1736856),(178,927844889882149034),(180,12080586804),(182,76169337240741745947508885),(183,1333096279047479334),(186,1805979736741134340),(187,995365345026621499),(189,77682376290324982141395107),(191,94569275629730),(192,1121528264315855017),(193,16711999641),(195,139654890201257),(196,1324083581899038754),(197,614074481177551579073395228692),(199,8781695141208057520291),(200,623993115094140525498877771939),(201,9408879933363896836265),(203,140199477928086),(204,8707921668563799457955),(205,9408961000906908147864),(207,1035923583082487970),(209,4685981960860928368719),(210,11806488233050225582105),(211,1040448624059105429),(212,1787979085415464964),(213,1751970081485447198),(214,1663173),(215,9298154428528326058132),(216,16711590041),(217,544964695325745172),(219,8892375605649039736990),(220,572007184414973977),(221,500955796806496880255050917672378977976418),(227,16980582641),(228,128657558716570),(229,9408686257138100986029),(230,16913473660),(231,1860040527677186101),(233,959370086871089305),(234,8781713157804248031390),(237,71335294344902343740719266),(240,1058449828831682717),(241,8670956109627061977246),(243,140200350539946),(244,126941897095514827610562564),(245,11216124833512066236456),(246,225328059175747842285173432324),(248,940872817863775675576148656132),(249,1441211808303480877),(251,12752167065),(253,1441221703773913119),(254,9408920470160737034395),(256,103915929796773),(257,7951576108272503065370377547481134),(258,8634004070835323945114),(259,1153060608600088763),(260,1153061709051453671),(261,1144036915529965726),(262,58488303677172442841576421726959640580),(263,792373507637275007030577659936),(264,208922913775708),(266,77380144857966262831407275),(267,1720571878760570927),(268,108202661236107751830339614),(269,1085496718383702182),(270,1058449279075770522),(271,10182981076688318988309),(274,1373639670742876164),(275,508965586664333353),(277,70729171052474814881349786),(278,16040845503),(279,1144051207033487528),(280,6491004971315210995288227581460512),(281,208915598319661),(282,1657386792527945775),(283,1387139475112828948),(284,76776124719555215139487956),(285,544994933103591460),(286,11216124826914795126824),(288,752167665607172152),(289,126457663250629),(290,15235457172),(291,12396716465226540220488),(298,34155032438489284604035076),(299,307042983687591149205452980228),(301,990909029030314137),(302,255037713608641146354984435716),(303,65893467774016297914032279),(304,1135043461243666541),(305,118779507625996565514174468),(308,107605761446326966176481300),(313,69823841733316148160954521),(314,68727597367325),(316,1747458785141817348),(317,2576101250941131395784070798860322),(319,77078319240436128203079789),(321,76473229051248967349977241),(322,567654465922341199449848743887566182514692),(323,631425591549739200912618094703),(325,1071983719807049919),(326,9187564044874708885629),(335,973128469260990032959909281796),(336,77380661434357070761205949),(337,264946674236677399775751061508),(340,1441185969377550365),(347,1139527815861182617),(349,7017946483096730252800011519868932),(350,563012082741239844),(351,74960559008590504660353186),(358,76473708635063635065897055),(360,1148557009375551675),(362,1148548762635296931),(363,140203773452510),(364,1058463024112181396),(365,6491123774564630644571886808530976),(366,8892402604704668139689),(368,14020660539472852377660),(370,5192893617573557370566395716550824),(374,1148549312391143611),(375,139104059367485),(377,520009945263151855116157540855777828536350),(378,11363460092572981239833),(380,208915598368813),(381,208915598368797),(385,68726389317673),(389,9482747982697156902971),(390,7527113854721228750996),(391,112162871140533),(396,1153060608600146101),(398,136901949825190),(399,918837140468826260),(404,1441184320110108703),(408,1058470171139145923),(409,210015244214303),(410,4648930821984250871838),(415,2256104348320290904778213977691630479967569563546630242308),(416,792356889630189303882018971701),(417,1711436583984865309),(419,37782363308660934341541892),(425,69825900961833),(426,1657417029433278572),(427,127243058445614023782727747),(429,13355929156956256428111),(433,16712081577),(434,1878118150991347810),(437,9408956492906348355704),(438,15772475579),(440,1603340848153141321),(441,11953868503918762827842),(443,13691822274),(444,1914091971288031279),(445,15704465514),(446,75264487690053032474550384),(449,1080992561953177711),(450,68727060471849),(451,1085496718316355754),(452,65893467783028445508092055),(453,140203705983150),(456,9482765994900334485657),(457,981888633555632283),(458,10182981076687983411221),(462,117110606307481),(463,17046683768),(465,12483231802),(466,689120569560252519),(467,138553297944749),(468,314470926191660846905205416009),(471,1892515),(472,75264487762078186892673116),(476,16711999573),(477,1035934579272515746),(478,2877899263074399174686),(480,195719647174733),(483,9372081028507381694548),(487,8744815164409612288203),(488,138552223965364),(489,1139515171880214682),(491,15906545869),(492,1085498367583764649),(493,9372081028507381432372),(495,16711131221),(496,13578415989046484197455),(497,1657417030238609518),(498,623987674116169417985067729048),(499,85231410343862726935412763),(500,54406347864620273301405737),(501,13577884630811042218090),(502,208915598770235),(503,1712331),(505,1121522765348241593),(507,69293758047160790948467845551450456068),(508,959374485789884569),(510,9372081028507381202968),(517,131405465510039),(518,1153060608600146107),(520,1121528264047132840),(521,572019282264440900),(524,132507192058014),(526,117110136406169),(527,140754603090107),(528,1148547113099509926),(529,108208269830030912531161257),(530,17114382510),(532,563016480049291320),(537,14499703851815465615364),(541,136905304703000),(545,140199679221799),(547,9408915964910231765166),(551,1148548762635305147),(553,14647012061241271402500),(561,15772115107),(562,7859159751647963717785),(563,127008492732603),(564,9372081028507381481530),(566,1603343596931948585),(568,1148520721666089123),(572,1387175209240772653),(578,571989591826178073),(579,13355938164705535516714),(586,138553096568925),(587,8670929080881868193941),(590,139651869827258),(591,132506923622569),(592,13825851543),(594,15436284006),(601,71032251044096713132679330),(607,98967322034233),(611,16711999657),(613,136355146301539),(616,8032611661429480801512135193804826),(622,1878057675569782834),(623,14295400541),(643,8523418188583385055382),(647,128108340142277),(654,16644735128),(669,136901748449449),(674,1035945025438384280),(692,1144042963648503880),(693,1153060609002479789),(696,140203773485214),(705,83419239239165634297397269),(706,1342130966160039973),(709,13208350698567593484326),(716,1085494516138786985),(724,11364230279586041364582),(744,104465954054307),(745,108864671596697),(747,140754603040999),(748,1058450378587398298),(757,231453774987314),(762,1711436585126035515),(767,1153058409308160169),(775,129205167055002),(786,1720444884026638395),(788,38387453497865138430525490),(789,17114652895),(799,4612194985665601691721),(812,4612194985665668808784),(813,572015983461122086),(815,3547457),(816,15385070979222629425188),(820,4464382312605236477972),(822,129660910084843282132140099),(826,3514715),(827,3383643),(828,1144052859521712237),(830,3219733),(831,3252501),(833,1441185969578876953),(835,3186971),(839,3416379),(840,15532644931812305838116),(841,3252519),(844,12080840756),(849,544968544220520489),(856,98966449619093),(857,3449141),(858,140203773485279),(859,2089191),(860,3383611),(861,3416411),(862,119860995530845),(863,1139540462862295221),(864,1085498367583994025),(866,8228243272802927886523),(871,1724912746170351648),(872,229254751731762),(873,3219821),(876,15772205250),(877,3252549),(881,1121523313560477865),(882,16644735096),(884,1139539913106489517),(889,1148557009912447166),(890,76168968220261088685293666),(895,4685968442364458041376),(898,3514721),(901,544994935116857380),(902,3449189),(903,68726724927529),(904,140201558532283),(907,17181958379),(909,563010433741979690),(910,3416427),(911,3481963),(912,1071985919098699949),(922,227055728476210),(923,169328750534697),(925,11363757331797856657449),(928,563016481458847800),(934,1053911040402358328),(937,9372081032906099441784),(942,563016480049299509),(943,1387141674135920659),(949,37782916629923850497703956),(951,855786745484386458),(953,140203236384958),(962,210015244632111),(969,195720250826797),(972,14295793821),(976,2031768),(979,15772180658),(981,15772065955),(990,195720318378052),(994,11364311334479701958709),(998,139101912670389),(1003,1144052860528820393),(1005,102266125508775),(1011,25569468472),(1014,1603407919570575428),(1016,72544183063822002628755497),(1094,117111143178393),(1095,1622169),(1096,1071986469458452675),(1097,68726657818669),(1098,102816686661801),(1100,4612172440176251281444),(1102,208915598770229),(1103,208915598811189),(1107,1062978719374139562),(1112,76171477274750966666559556),(1113,15772475570),(1116,3481959),(1117,140204713124024),(1121,1135037410910306460),(1122,9298280526566965584008),(1124,563010433742094389),(1125,8892402629444485013660),(1126,1116991672023973949),(1128,77077654923438651918876834),(1131,76170997623371307947630762),(1133,227057674707003),(1135,1387139475112747028),(1136,56221692002950627728179250),(1139,136347495686168),(1142,195719982514212),(1143,208915598630972),(1146,3383679),(1147,1144016572014460968),(1148,463908148974362665),(1153,128650444644424),(1154,210015244476478),(1156,4612095880082298961945),(1157,3416445),(1161,3481897),(1162,208915598639163),(1163,136901949825174),(1169,563016480049299512),(1172,25703686200),(1174,3449209),(1175,139104396091548),(1176,3416421),(1177,572023680512278584),(1178,3416373),(1179,2629941),(1180,17181909173),(1186,140200350539930),(1187,1071984270166999209),(1190,196819964190790),(1194,37782326334113491792052260),(1197,1736825),(1198,23892639749),(1199,71939794188723605458084010),(1204,208915598630965),(1205,572025879535648827),(1208,27918278712),(1209,9445872496305608679618),(1213,1153060609002741948),(1214,563012082405703748),(1217,208915598639157),(1218,208915598762076),(1219,1387175209643450404),(1220,1062978720179380399),(1222,1441182670104338464),(1224,13135216819544397938756),(1228,1612358492768493606),(1231,136901815607460),(1233,1035896640953155644),(1235,210015244501051),(1236,1612358492768493638),(1237,1053968769662468258),(1238,1148557009375559900),(1239,1148557009375559868),(1240,210015244476475),(1247,1720444884228071518),(1250,11946778787),(1251,11363464596172608708628),(1254,229256563843149),(1256,3449191),(1260,1153058409912516776),(1261,1603340847884443689),(1262,9408979025202901729448),(1266,563016481123303480),(1272,563012082740985903),(1280,3481969),(1286,1851579),(1288,1896107259256913990),(1289,1148557009912447198),(1292,37782326334113491792052244),(1294,128656686538949),(1295,32644797429120939409686569),(1296,15705358435),(1298,140754603065531),(1300,14899732639),(1301,14228602938),(1304,140204444623079),(1305,140204444623080),(1306,1053944575775555645),(1311,139103053717676),(1312,11806479191216153337904),(1313,990909028762058905),(1314,131957302050973),(1317,107606351922296704683540516),(1320,196819964190758),(1324,228706942279783),(1326,1058450378654703779),(1327,1720444883825385566),(1328,1720444883825385563),(1330,208915598770267),(1331,855787295844130979),(1334,8670825501939333480623),(1336,9408897926320587399322),(1338,208915598319645),(1340,132507057873052),(1341,1004406083547447455),(1347,1441185969645985817),(1349,111230030895670031501205528),(1353,11585118260682169860122),(1355,11275280424),(1359,1117012562744901725),(1360,98967321780281),(1361,9150639029325103300719),(1362,8486358059002342211734),(1366,9408924972110828609702),(1367,124807321944214),(1371,4686035996356653686809),(1375,1441214007192395801),(1376,104465954128025),(1377,11806425148020893351977),(1380,1441184869865873447),(1381,1818777),(1382,66524413337641),(1384,11363464596172608692259),(1389,206720266993785),(1396,1711499812279394396),(1398,122059079803047),(1400,2031767),(1403,128657827389637),(1408,202317723713613),(1415,1925283),(1416,1253447),(1418,486445388564701225),(1420,1053964920901877919),(1421,1071985919434211494),(1428,119860593516741),(1432,544997684500004920),(1433,23891640325),(1439,8744675526429528965284),(1443,1630365194897940554),(1444,8781713157805590503619),(1445,120960574726297),(1447,15235383493),(1448,563009333962121289),(1452,584378730461783266729005514914),(1454,25502392397),(1457,1080962874132111419),(1458,1148557009375371451),(1459,126459072594119),(1461,792351144575886188716407324704),(1463,16712007833),(1465,1697925783156621341),(1466,136905372377257),(1467,1153060609002922204),(1468,15436701895),(1471,136905372786869),(1473,25636626463),(1474,1441211807900737568),(1478,7859159751647963676825),(1481,7859128224800700661913),(1482,210015244574799),(1485,810737553594581141),(1486,12148064409),(1487,140200283406502),(1489,1116984524862701608),(1491,1062978719843958959),(1497,75264118629071317734998166),(1501,15435874389),(1503,195720318345284),(1507,15436030054),(1510,4612172461069388365874),(1513,572025879401316411),(1519,1144016572014460980),(1522,1148544913472209071),(1524,119860459299015),(1525,71939794188730202729169068),(1528,9335124487216131555484),(1530,1135028614817333413),(1535,104465551401113),(1537,121510733455532),(1538,9335137999664885350570),(1539,107605761603952953134563373),(1540,1603343596663513133),(1542,1121525515268038824),(1543,139101912670395),(1545,1153061707843092655),(1547,208915598811227),(1550,1040432680939102358),(1552,140203706269883),(1555,1148544910921973935),(1556,229256563884123),(1559,127005741097110),(1560,1040440927007817886),(1561,127006345175209),(1564,113262516986019),(1565,9445818463005819003055),(1567,1071983720075387046),(1573,14094370921041806483550),(1576,124809335447747),(1579,1589427),(1583,1022418282630906004),(1585,68727597834293),(1588,126459072733383),(1589,842270998262964375),(1595,15503679651),(1597,96722551909212737309032510),(1601,1135039063399309484),(1602,76775645018614514136187005),(1604,1062978719843868847),(1605,138554573144173),(1606,231455587131428),(1607,9372081028500267327591),(1608,1144052860529279160),(1611,138552223965370),(1614,1711499815500619836),(1617,228706942173246),(1618,986394983572717723),(1622,9298212981914779746415),(1623,15704719466),(1636,8707921659766834151599),(1638,1603350194001715241),(1639,16912449657),(1642,116558433779785),(1646,16712007861),(1647,120409812222110),(1648,13020651699),(1649,15168192699),(1650,8707921672961711890605),(1654,1135006073419169829),(1658,12483239994),(1660,122608030015637),(1666,106663500767381),(1670,114856808138313647308800092),(1671,6491123774564630662586285318012960),(1673,6369414459848786694579663816376346),(1674,96721887745345894692323388),(1676,1720444883556876335),(1678,1035930177400258623),(1680,106663500800151),(1682,126458804101314),(1683,126457193447574),(1684,126458065264742),(1686,792357796103193085969385381994),(1687,1851586),(1688,102266662002749),(1690,1711470125062791260),(1692,113811936993429),(1707,14094393464882962882654),(1710,1117005970104868984),(1715,122058811130009),(1719,52178243255081260602010120081843200026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474881 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108c32185ff078d 0x1254301875513a2 0x21642a980ef0566 0x1f5a1e3c1cd07be) (w 0x16641e382b3026e 0x4de1598259078e 0xf1e31c840d0111 0x139c0608d270db1)) (q (w 0x8e4206ca0d08c6 0x1c26383c701de 0x2c40b14007826e 0x32003c0070163) (w 0x2dfc648400d8c72 0x4de30080ef855e 0xdb423e84ab0761 0x2a11cc01900a6))) (q (q (w 0xce419b8281036e 0x9641f285150bfa 0x8e4003851516de 0x91209bc1370c02) (w 0x1c12c87a7023a 0xfe42a24239941a 0x13a412c87a7026e 0x2cc0038239141a)) (q (w 0x9643d38a0d09d2 0x297c25240b3826e 0x644c2874f11ea 0x15a211cc05308fa) (w 0x187c11c87fd0896 0x6405e8c290ec2 0x2cc14684ab00a6 0x6409b8053000e)))) (q (q (q (w 0x17dc0c3851e8167 0x4dc30080b30c86 0x9640af85ee8167 0x186452281ba826f) (w 0x1c12c8031038e 0x9644e241bb9442 0xa64561843a8473 0xb9c19287f1150e)) (q (w 0x197c0dd82e90472 0x1d943b4871d1402 0x6412c8d570ec2 0x2cc0e68015038e) (w 0x874100810e8473 0x73400a823909d2 0x355a10ec1370166 0x4bc14a42399896))) (q (q (w 0xa0612c831505a6 0x159c2748021021d 0xc400a86190376 0x1d8438e800704b2) (w 0x43a0ddc7651402 0x10c209410f89d2 0x2d1c0d182350752 0x15f460488130a92)) (q (w 0x87440388150eda 0x1aec0a480070836 0x24c43b28a010e3a 0x80408782810ec2) (w 0x14c0e382390376 0x2cc0e680150032 0xfa44364043826e 0x7340e3886f0046))))) (q (q (q (q (w 0x80437480208347 0x68c40841bb821e 0xb040dd84ab0086 0xc400a801900a6) (w 0x1c12c80b3039a 0x2cc0e68147026e 0x1512021cc77000e 0x17bc00a84eb06ba)) (q (w 0x2dbc206800704b2 0x73402181c70a3e 0x73400381470166 0x1a1c01440158166) (w 0x10e458c820a8167 0x17bc27180c1086e 0x541b682590086 0x1bcc10483c6802b))) (q (q (w 0x299a021c33b0c72 0x10aa09bc15b0712 0x2e7c18e82b502da 0xcec0038259026e) (w 0x3a0adc0150086 0x299c5d9810903fa 0x31dc0ad8295032e 0x54068833b04b2)) (q (w 0xa3c15a83e482b7 0x964021833b122e 0x3020d1c015000e 0x56c2f781a318a2) (w 0xf920adc00704b2 0xcec12d88b3181a 0x9640ad87a70086 0x6420d1c007002a)))) (q (q (q (w 0x42463589171186 0x29742ec81d90ae2 0x10c0ad81a305aa 0x10e00a833b04b2) (w 0x297427481d911ad 0xc7409b891682b7 0x4de00a833b04b2 0x3a0c8c1170645)) (q (w 0x6444a281fd0216 0xe9c0ad8c77026e 0xcec00382590062 0x3e021801501a2) (w 0x88c0cf88b303b9 0x2514085812f052a 0xc619d825903ce 0x88c0cf88b30455))) (q (q (w 0xc7448b812f05ce 0xe9c01881170322 0x10c00a833b04b2 0x72c0054031801e) (w 0x81c1ff81330626 0x18e4379800d147e 0x964021800f0062 0x3600a833b000e)) (q (w 0x1c31c82070111 0x5419d800d0dc6 0x25140d7842a801f 0x11c43d38d211a0a) (w 0x34159828f000e 0x3c00a833b04b2 0x12408488d0801f 0x3c115812f0063)))))) (q (q (q (q (q (w 0xacc29d8471051e 0x96400a833b001a 0x146c28c80ac801b 0x3e00682b30bfa) (w 0x337c21a83370d89 0x56003800d01ca 0x2b4565817b1735 0x14045b383fb0776)) (q (w 0x1e64601801506c2 0x17ec2878427085a 0x3400385ef0bfa 0x912007c00f04b2) (w 0x17bc19b81c90d62 0x3415a8259000e 0x91200ac00f055e 0xad4157801502da))) (q (q (w 0x96400385ef001e 0x78a007c00d005e 0x39400787a7161e 0x1e12c8007001a) (w 0xedc59483cd085d 0xeac3cc804e801b 0x9a007c53d1122 0x338467288a706be)) (q (w 0x74416f82e30bda 0xbb435a8634802b 0x2f46144027944a 0x201c1958078805f) (w 0x28431e87168087 0x12c4d188f911ee 0x71c0e680071a62 0xad41f98367094a)))) (q (q (q (w 0x1e418585fa80f3 0x1a6203cc0070096 0x2f7c31e85fb056a 0xabc03cc00700f2) (w 0x2f451083648113 0x34b2050c1cd181a 0x2843648a59181a 0x2242fd863d0032)) (q (w 0x7403c88c5000e 0x1e446284a5038e 0x335203cc1c7003a 0x1acc39b8821021a) (w 0x210c35e89150eaa 0x12c03c880d012e 0x7341ef801d000e 0xabc2088079838e))) (q (q (w 0x28603c89d88113 0x44c394828707c5 0x1c02581cd00f2 0x18405086390d32) (w 0x16c030c01d0162 0x1c117405b80f2 0x2b60a387d68143 0x66a068c5ed04e5)) (q (w 0x7408680ef02b2 0x32ba00eccdd0a32 0x1892072c3550a92 0x12ac072872711ea) (w 0x51c0ac40e580a6 0xaec23d845c81df 0x7407781628217 0x325c16c401d8306))))) (q (q (q (q (w 0x66405140ef84fa 0xc843d38b3f03f2 0x240038c9704de 0x1c077899f0156) (w 0x2ae13884968147 0x6b41ea8c8316b1 0x5e4055842d0856 0x1c2fe851f02fa)) (q (w 0xabc31e801d0146 0x7415c80788147 0x2ac05680788157 0x24e400e80a30c86) (w 0x28c0a38c0c8147 0x6c40b140a3803a 0x7404440a38146 0x2ae00480528113))) (q (q (w 0x58a077cb750111 0x240c425410d815a 0x212c19f8bbe8227 0x70c0e0844b108e) (w 0x2a2c1f58531037a 0x280438f86771666 0x1d543ab874f0e1a 0x73413f847d0bea)) (q (w 0x4340b1841b028e 0x8c510818100a6 0x12c04482b901de 0x6c4051801d000e) (w 0x28cc28d8078803b 0x28600e80a08113 0x71c044818700f1 0x741b1803280f3)))) (q (q (q (w 0x1e451880070096 0x2260f6810a80f3 0x282032c6b300c9 0x51c27b807913ba) (w 0x74030884a8143 0x73403c8c8500f2 0x7405084f7000e 0x3ac19f84d080c3)) (q (w 0x6a438f86b90cee 0x25f40b5817307c2 0x1c4c39487570e9e 0xaf42a9847d11c2) (w 0x5c44f84d313e2 0x1ddc00480530492 0xacc3eb881f1096 0x2840e68d3100c2))) (q (q (w 0x74003804b1086 0x7402d406180f2 0x1c025803309ee 0xe943fb4033803a) (w 0x25c2be80530372 0x6405688591042 0x13dc03c80070096 0x16e01982b3003a)) (q (w 0x223c56580370bf5 0x58c01bc2b3017e 0x25e27b803300b6 0x73413f82870149) (w 0x240298079028e 0x13dc04b80a1806e 0x25e02d803300c2 0x73413f814111dd))))))) (q (q (q (q (q (q (w 0x2d8c3c48859028e 0xdc04b843b1052 0xcc02d800900a6 0x1c02584f700c2) (w 0x309a019c079003a 0x7340058c5706fa 0x284c1c7838d0186 0x18ac16b8435086e)) (q (w 0x16e03c80070012 0x205402d84850031 0x21bc21d8829098e 0x1e400e80070096) (w 0x7402f405b8066 0x24c144843880bf 0x13844598d2f071a 0x18401180e480c3))) (q (q (w 0x64003804b00be 0x8e03c8183098e 0x10c00b86c90681 0x12fc01181cd1a62) (w 0x1c02584c70306 0x8e00c8079003a 0x5c0e681470b51 0x31ec36586c90d66)) (q (w 0x7441280070096 0xad4056851e8087 0x8c68e804316de 0xcc03c80070032) (w 0xdc28f402380b6 0x16a2021c07916de 0x211a02fcb6b126e 0x51414d805f0142)))) (q (q (q (w 0x209417580430ff6 0xcc00e80070096 0x8c35b802300b6 0x345403286ca8047) (w 0xbac0c184c7097e 0x8c41088550492 0x1c025803300b6 0x761dc8007803a)) (q (w 0x73415988bb0219 0xe92011c00707be 0xdc00c8bbb0afa 0x7403c8023003e) (w 0x1c20d80b1000e 0xa5200cc099000f 0x7612c815f1872 0x20ac442829b1211))) (q (q (w 0x2fd200fc0071002 0x11945c982b7061e 0xa8a011c88d07aa 0x20f443c80df01b6) (w 0xb72019c0070f1a 0x90201bc1d7066e 0x22141478295052e 0xa8a021c0070aea)) (q (w 0xe4c173404b849a 0x4ba02dcc6b05be 0x17e11581dd0092 0x57c0cf85050715) (w 0x96419d82950bde 0x84c1ad833480cb 0x5143ab80d30e3e 0x2a7c40086050e36))))) (q (q (q (q (w 0x221443c826110e2 0x1c00480530c36 0x10e021887280f3 0x24b42f988cd00f1) (w 0x10c05e8a650eaa 0x15d42d1800b0232 0xb0400480531842 0xaac14a8195052e)) (q (w 0x96419d828f0562 0x42021c107000e 0x10c0fe89ab0062 0x1940ca818d0456) (w 0xcec12c8009052a 0x8ac02f825e8063 0x17e00388b08087 0xc402189c500b5))) (q (q (w 0xc612c80090676 0x42021c00715e1 0xb7c17389ab0212 0xa540cb8223033a) (w 0x2401880670086 0x2992008c33b04b2 0x7c41e4031817a 0x14c31b8c21064a)) (q (w 0x181a021c0070012 0x1c004890b153e 0x8f407186a880b7 0x116420a873b02d6) (w 0x25541a7898d041a 0x1d7c17a84a7064e 0x10c00f829b028a 0x1e342df80531002)))) (q (q (q (w 0x1acc02d87010d92 0x181c3a786770eaa 0x22144668009153e 0x20ac124863b0b2e) (w 0x151c58a401f800e 0x7dc40b8ba71056 0xdac4388b6716f2 0x41c31584c10c5e)) (q (w 0x1c5c05f84391596 0x8c5a54043800e 0x18cc1e68bea8047 0x15ac30a83190f9a) (w 0x157c31d82d10b2e 0x139c4b98c0480b7 0x7fc0fc806d17e2 0x165c00481170636))) (q (q (w 0x2ddc02d855f05a2 0x16e2af89af0c76 0x308422781e1020d 0x41c3178a6c80cb) (w 0x29e42cb806480db 0x1e63f38a6480cb 0x10c2049c0070f41 0x130406682430222)) (q (w 0x10e44ad8acb014e 0x10c41e4097817e 0x24c04b800700ca 0x1f6c1c3409794f2) (w 0x175c2ea83cf0436 0x242b18065012e 0x1e84446895a80cb 0x23ba04bc00715b6)))))) (q (q (q (q (q (w 0x1cfc48580fd1a62 0x240298ccf012e 0x1cdc07e882a812f 0x205c48a87550d66) (w 0x25c442883d153e 0x108455681ad06be 0x3cc270805b0012 0x18da04bc00700ca)) (q (w 0x1345f4810715da 0x2404b87db0446 0x3cc2cb84e10a7e 0x2cc070409780ca) (w 0x25c4c4838a8133 0x1ea04bc0650b2e 0x14842a085df03ea 0x1942cb83f507e2))) (q (q (w 0x2a03dc007012e 0x18dc212807b1452 0x147203dc597020e 0x18bc21b8427016e) (w 0xedc1e683c91876 0x322466484e71652 0x19c0ea8009067a 0x1ec03580650b2e)) (q (w 0x1e9c04040a1800e 0x165c03381d504a2 0x11dc03d806b00ca 0x20602d8009092a) (w 0x20fc40c8acd1059 0x16c040847d110a 0x206003800900a6 0x221441f8acd1031)))) (q (q (q (w 0x1f1441e40a3800e 0x1d54359892d15b6 0x29600380a31a6a 0x20b440e8aa10851) (w 0x29600380a51056 0x20405281f70f41 0x20600380a100b6 0x1d642f986071109)) (q (w 0x117437b8675125a 0x3462f8495052e 0xf4406b808702fe 0xe6c1db8a71009a) (w 0x150417485ed09ce 0x2040eb895f0a7e 0x7540508637094e 0x14c03d806b00ce))) (q (q (w 0x19402d85970012 0x45422e400d800e 0x150406b86070736 0x1b40eb8a7105d2) (w 0x1b60048053020e 0x308203dc0070dc9 0x16c4428a9f00da 0x194129841f0012)) (q (w 0x3082032c0070b2e 0x1962cb8065094e 0xa3c13b813101e9 0x1e9c060811d011a) (w 0x1eac00482ab04a2 0x213421f885b00db 0x196003800d00ca 0x165c6108037020d))))) (q (q (q (q (w 0x10c00f4037801a 0x19438b8037107a 0x1d7440f401f800e 0x14c698847d0892) (w 0x5142c140438012 0x1aa433d8d13041e 0x5ac0d480cb0d42 0x301c4c3840f082e)) (q (w 0x1a3c36884dd0cbe 0x1cfc3a48931126a 0x134c14e86690be6 0x21cc416824905d6) (w 0x14c0218791107e 0x256a004c1a10012 0x16fc291800900da 0x7c006809700b6))) (q (q (w 0x2bc03a4009806e 0x1c438400d9706 0xde0038800803f 0x216a021c0071055) (w 0x1c426405b800e 0x1b6003864680cb 0x1902040c0071109 0x1c43f4087800e)) (q (w 0x2860038878812f 0x1e32052c0070c89 0x1c40b40ad800e 0x2ce00388e68163) (w 0xafa06fc0071745 0x1c3a940e1800e 0x3be00388cc81cb 0x982079c0071ab9)))) (q (q (q (w 0x1c0c540f5800e 0x41e00384ca81fb 0xb82086c00706d5 0x1c1664111800e) (w 0x1e0038aa2822b 0x138c08bc0c10529 0x4be2f684e5033a 0x4c605f82b10521)) (q (w 0x145c4a385ed0b31 0x4de23a80528267 0xe3461f822d0879 0x307414985ed18ae) (w 0xa740b44141832a 0x50605f8140828f 0x2b20acc4190265 0x2a5c058415b8892))) (q (q (w 0x58e67a83a282bf 0x5020b6c37b0141 0x9640b241418562 0x5ee2718c3e82cb) (w 0xc320bec4e70661 0x6c131417f809a 0x60637a80808037 0x55a0c1cb33053d)) (q (w 0xd1c32c40018002 0x56c243803b03ca 0x23d430f84b1172a 0x2ac00c80470e4e) (w 0x1714394871d0c7e 0xee2a585770812 0x14a023c3ad00a5 0x12dc0294157876a)))))))) (q (q (q (q (q (q (q (w 0x61e1d9805282b7 0x14a0c5c4bb00a5 0x3b402941918922 0x39e073805281db) (w 0x14a0cbc49300a5 0x32940294199891e 0x67623780528337 0x14a0cfc46b00a5)) (q (w 0x1144262405388e6 0x6be22884a28347 0x2028c4e300a1 0xaac25940018496) (w 0x3e273800e8363 0x6e65ce822903ed 0x6de28b8195036d 0x6ee05580090061))) (q (q (w 0x6f626d8ac90b15 0x6ea0e3c1690085 0x6ee2f9873f1216 0x1dcc31b8be5088d) (w 0x307406841c98c56 0x138c12882ad016e 0x152404b40b789ca 0x18ac14540d18142)) (q (w 0xca042c0850b62 0x192019c3a3049e 0xa844d641cb887e 0x18ec0e5805b12f6) (w 0x73606880f50a8e 0x68a0eac7611361 0xe041ab41d9871e 0x7b40d480c706d2)))) (q (q (q (w 0x14ac0e081c301ba 0xac26a82c70592 0x7062a7855100aa 0x117406e80db0071) (w 0x36e2c6858f0a4a 0x11640e184150111 0x115c16740898a66 0xcc31441dd8bd2)) (q (w 0x17a4167403388b6 0xac06380dd08c2 0x149c29280db08fe 0x1a3c255858d0b1e) (w 0x70403240db8d76 0x11fc08582c50586 0x135429980890386 0x1d8c38e86bb0d1e))) (q (q (w 0x153c2a880db0c4e 0xcac25580ad0142 0xb2a044c1cd073e 0x11dc22a861905d2) (w 0x22429581dd0066 0x151c34786bb01b6 0x15442a784d5015a 0xb0425580f50142)) (q (w 0x7540e6839f0656 0x1162019c1cd073e 0x31c0d481fb05de 0x4154802b00aa) (w 0x4cc05840898956 0x36e02182970532 0x186422584770405 0x2240158a8705d2))))) (q (q (q (q (w 0x2b402180db0552 0x2a404940898956 0x22435f8a3f02fe 0x1acc35d87050cbe) (w 0x1d8c3b087670ed2 0x12ac02d85470c46 0x8aa044c0d7073e 0x6a45068149025e)) (q (w 0x83a06ec259015a 0x1bec359865f138e 0x3ec06e84590dee 0xa423f814305fe) (w 0x20c02180db0d4e 0xc9419783d30356 0x152405680d70112 0x12ac06885510a9e))) (q (q (w 0x15d407a80330746 0xe7c2c780070b1a 0x2260508525039a 0x223c05f85071419) (w 0xc9412c809301af 0x12ac35d8ca281bb 0x31c32f81fa8267 0xac3b482e901b6)) (q (w 0x11fc31186190d7e 0x374099845d08ee 0x1c2c785250112 0x2b42a385750b1a) (w 0x28406885510a9e 0xe8c0e6839f0956 0x1b3a044c0f50066 0x4fc20c862701b6)))) (q (q (q (w 0xba40638119065e 0x11fc30c86bf0056 0x4ce25580ad08ee 0x10c06d817105b5) (w 0xc441298b8c81b7 0x13cc0b380db0293 0x133c2258399006e 0x1c34382865f0406)) (q (w 0x189c3b187670ed2 0x464197813f0832 0x1bc01586ad018e 0x151c09984ab015a) (w 0x10dc0ec843881b7 0x46406c8127016a 0x343a05ac39f0956 0x52402182ff02e2))) (q (q (w 0xe6404984f302ce 0x1cc35686ef048e 0x197c26780b500ba 0x1d9c3b4870d0e0a) (w 0xe7c25586270ec6 0x96406b40b58286 0x36c06e80b481af 0x152426a85470266)) (q (w 0x28406885510a9e 0xcc1d181cd073e 0xa6411e40b581ea 0xcbc09f81fb0696) (w 0xba402186ad018e 0x186435f806f0056 0x366056847708fe 0xe206dc3971299)))))) (q (q (q (q (q (w 0x19201cc143027e 0x1bfc3b189d101b6 0x12ac52f80ad0072 0x297c3b4865f01b2) (w 0x15242a380b5003e 0x3d405085510a9e 0xe8c0e6839f0956 0x2d6044805b0066)) (q (w 0x12ac37f840300c9 0x105c0a1809881b3 0x2b422c845d01b2 0x1d8435d83a100b2) (w 0x16605084ab0c3e 0x994135829b0135 0x714001824b029a 0xba402186810d4a))) (q (q (w 0x186435f807100de 0x14cc02c847708fe 0x1d8c3b086b30e3a 0x151c05a83a10c3e) (w 0x15442a784d5015a 0x7341cf84ab0142 0x22407a80330746 0x42c1f385ea80b3)) (q (w 0x15c29981bf0352 0x12e02585ea80af 0x74a037c0c50125 0x15a04cc2590622) (w 0x15434681a90096 0x135400082a900e2 0x61409840018d66 0x2c40ac801f14a2)))) (q (q (q (w 0x10c00082970532 0x1bc01b82590132 0xe8c02d80ad00d2 0x197c38e876313a2) (w 0x189c3b086bb0ed2 0x12e1cf84ab065a 0x10c00082971581 0x2b412c80f30132)) (q (w 0xdc1d1805b0142 0x1da432f871d0ec6 0xcb431387610d76 0x12c037839f0956) (w 0x153c019808900b2 0x2840e680d10aa2 0xf2c07c400181ea 0xce2538115033a))) (q (q (w 0x2a1c36388f50c46 0x10c0628191073e 0x56c0cd82048097 0x119c272812f09c6) (w 0x2b4412e4057941a 0x7c0038a51129a 0x1d7c056806500ae 0x10c14d86b313a2)) (q (w 0x7c0198a5e80b3 0xce0c880a100ae 0xcb401980590ec5 0x3140258325065e) (w 0x13946714033873e 0x12c121888e8097 0xdd40cf809f02b6 0x6442158427035a))))) (q (q (q (q (w 0x1afc6078033006e 0xce0c8861905d2 0x2bdc50e8d390339 0x67c67c805280af) (w 0x16402b842680b3 0x40c880330856 0x3d402d81cd0a8e 0x50405840018396)) (q (w 0x56c0054033806e 0xe6c0cf40578316 0x1be00883a280d3 0x2b2a038c0850391) (w 0x2b2a042c88f1a4a 0x4441f4089821a 0x2e401684368023 0x29d42458160805b))) (q (q (w 0x2d6272818e8133 0x3460ab84e70a79 0x39c06888cb0335 0x13a4273804481a3) (w 0x61c0cf40458bda 0xdc225806481b3 0x211c0898bbe81b7 0x3d625680c681bb)) (q (w 0x222207cc4ab1265 0xd12086c679113a 0xa440da81350442 0x37a08ac18d0ba2) (w 0x29206fc1850cb6 0x5e408a40a5925e 0xd9c3de411584a2 0x49e5a580928233)))) (q (q (q (w 0x28fc18b839d0125 0x29430c4131824e 0x2d3c2a140a58c2e 0x6b40294133835a) (w 0x3b40954135885e 0x11c02980d181a2 0x27c0258084808f 0x29c0528c0f06ea)) (q (w 0x644049842b084e 0x31a2029c4ab0097 0x2834565888f01ae 0x24c0298623064a) (w 0x14e09881471252 0x68c00e80f301d1 0x223c05f83fb06c2 0x14c0498a0d1596))) (q (q (w 0x139c042401d8096 0x740498a0d06da 0x6b402c401d8032 0x740c8842b084e) (w 0x20c449489b08097 0x7402581470892 0x236c35740538262 0x4b4066808f04ce)) (q (w 0x2fc56583fb0346 0x9241758093111e 0x16609880430746 0x4e43b18a110525) (w 0xfec0d189b109a6 0x2fc565801f06fe 0x2c401b8141111e 0x16414b82990536))))))) (q (q (q (q (q (q (w 0x12c02980430746 0x7600c801d0262 0x1c2025c2ff04f1 0xe3407b405384b2) (w 0x202c21380510326 0x212c598846d06ce 0x24c40e3816d0892 0xf45b285f30e7e)) (q (w 0xe444c440518126 0xf419e8c1300a2 0x4c40a3801d0126 0x1c440be83f8807b) (w 0x18440e880150266 0xa0c51f849b0932 0x14610384630722 0x8d402cc16b067d))) (q (q (w 0x44c42380dd09e2 0x5b43c984491096 0x257404980511442 0x1aec38e8a01007a) (w 0x17cc39f87451262 0x2d940e380ab0836 0xf60988147003a 0x146058808901b5)) (q (w 0x4c40e380a1044e 0x19400e8b65012e 0x1c4400a403d807a 0x1e6451f861102fa) (w 0xe44231842707f2 0x1ad44484015840e 0x359a038c5d3086a 0x1c412183590982)))) (q (q (q (w 0x14c0498391002a 0x7401e820708c6 0xf635b801c802b 0x133a029c143043d) (w 0x20c20284a909be 0xca41078349064e 0x1d1c3a487050cbe 0x17cc354808f05d6)) (q (w 0x6a40ba868100a6 0x99c20b841502d6 0x24d43688479130e 0x1a8c12480ab0836) (w 0x58a038c1c705d6 0x134c5e3408f802a 0x24c44ae808f00e2 0x51c00e85f30e7e))) (q (q (w 0x1f2038c03d0262 0x2c54028407d847e 0x71c00a83a30002 0xf400f8131003a) (w 0x1c84007401580e2 0xe4435a836116f2 0x24c565888f010a 0xf400e80150e2e)) (q (w 0x2c40448036801f 0x114a00ac2990536 0x9e42e3401d8496 0x12c568403d84aa) (w 0x1d40a783bd0296 0x17cc39f89351262 0x1460a881888097 0x1c61a681eb0691))))) (q (q (q (q (w 0x256a042c51705c9 0x3c03d4089801e 0x12a407a400f8112 0x3c425380688113) (w 0x3b40054069937e 0x23e02b80d9033a 0x27e0dc81551739 0x42a052c40906e5)) (q (w 0x48407582a30112 0x342066c415082e 0x1ba068c0e714f2 0xa12037c00f0492) (w 0x8cc53a8b951706 0x1cf448588b911ea 0x35e2f9873f0e8a 0x19206cc95b00f5))) (q (q (w 0x5cc34840dd96a2 0x1bc39a40e7860e 0xa6c01940f1820e 0xbca019c0430532) (w 0x9b2057c0af0892 0x9207ac103020a 0x95c01481ab0f0a 0x9600780bb0f22)) (q (w 0x165458d8b4901c1 0xc940c2810f09c2 0x7cc0b7802110f6 0x20642a381df0aa2) (w 0x1fc0714021801e 0x135c091845f0d16 0x13cc13485e509b2 0x1041e183c5077e)))) (q (q (q (w 0x3d425580ae80ff 0x1fc01080250286 0x23d4382865f0176 0x24c449a86bb1226) (w 0x1cf43a387490582 0x17cc051873f0e8a 0x5a43c8888119da 0x242c4b44021801e)) (q (w 0x5a401085f30e7e 0x3c1b7884e8043 0xe3c53d81a2804b 0x2444018acb111e) (w 0x11e401482590196 0xba408080250146 0x1cfc0d989350cc2 0x8ec2f384d909ae))) (q (q (w 0x206467681810be6 0x3c01081690f22 0x492010c02100f2 0x1cfc4858931126a) (w 0x222440d80258be6 0x5a406c8021001e 0x1dc05a81168043 0xc942ba8259032a)) (q (w 0x26c448280f9107e 0x1cf447a800f0a2e 0x842f9800f1102 0xf74250829480f3) (w 0xac063819504b2 0x1564192832d1312 0x7a405d8c9d0a8e 0x1e2441d8301113a)))))) (q (q (q (q (q (w 0x14f203fc2330686 0x1654051c5db07de 0x2994018854709c2 0x23d403f8517010e) (w 0x1cf4496890b002e 0x1e401081690e7e 0x8604585f3001e 0x5c422486db1495)) (q (w 0x2d74184815f00aa 0x242c59982330c0a 0x106c2f9873f1262 0x1e60748c308063) (w 0xb9203fc00f199d 0x14fc29e83ef042a 0x151c05e84e10b2a 0x21c03f80310117))) (q (q (w 0xc600780d902d2 0xc444080251029 0x96007816901b2 0x62c19c81290275) (w 0xc612c80ed0186 0x10640db807d0015 0x2e28b81950062 0xe3c02b85a100f9)) (q (w 0x145c04980b9005a 0x3c0128021010e 0x318c03f402180c6 0x42010c1690042) (w 0x82012c73d039e 0x3c01240218d6e 0xb60d486a8804b 0x156c30281ef09e1)))) (q (q (q (w 0x1ab407f89228063 0x85c1fb805d060a 0x1c2031c4d301aa 0x47c1978b73044a) (w 0xc43a4865f00c6 0x273426989311216 0x1d1445c82170e7e 0x18e2f9873d11ea)) (q (w 0x32b453080051331 0x1a4c03986e710f6 0x3c43980d50106 0x6642b08046800b) (w 0xefc1bf866c808f 0x740c1801b111e 0xac49886d1049a 0x6cc58882188037))) (q (q (w 0x106c00d85e9072a 0x19f404187470e7e 0x85c26980d5018e 0x1cf447a87451172) (w 0x6e00788030be6 0x6c001809b11bd 0x1cfc49a841b089a 0x3545c180c70cfa)) (q (w 0x1d1445c821709a6 0xe2f9873d11ea 0x198412681531709 0xbf40b98c07046e) (w 0x24d4498841b0006 0x19f43a4865f0e7e 0x134c06a8b83018e 0x23d43a288b9042e))))) (q (q (q (q (w 0x26a2001c5f30e7a 0x9942ae801d06a2 0x83c0b889db11da 0xfc02082ff0286) (w 0x197c39f89351262 0x31c36980830e92 0x3545c180750d4e 0x1d1445c821709a6)) (q (w 0xc2f9873d11ea 0xfda001c5bf01ae 0x20b40188b8304ea 0x242c49884d30006) (w 0x23d43a288b90e7e 0xe00785f30e7a 0x222400b860f1081 0x67402b800f0e7e))) (q (q (w 0x210423b847d01a2 0x20bc00b8983021a 0x242c4ae80031112 0x3642f9873f1262) (w 0x845e3800f0042 0x8cc53a82848007 0x2afc1fe401b9216 0x12c17f8acb00a2)) (q (w 0x2c0427d803d094e 0x6c64788811266 0x2e0c03a80830d26 0x6426980d5042e) (w 0x1d1445c8a0107b6 0x1d2432f873d11ea 0x17cc39f893112ba 0x6e00780210006)))) (q (q (q (w 0x23c03581d702c9 0x11dc174806910da 0x1d0460b84690c0a 0x21cc43780170aa6) (w 0x242c38e88f50036 0xf6c2f9873f0e7a 0x3c01080030032 0xd6c2a780548007)) (q (w 0x6f40b580cd0352 0x24d400882eb130e 0x1d1445c871d0d76 0x21ec3c987490cbe) (w 0x24012873f1262 0x3c05585f309a6 0x5ac016823c8023 0x6f4132834f02e2))) (q (q (w 0x17a400882ff0286 0xbc43d80250f26 0x24d445c865f12ba 0x1cfc3a287491262) (w 0x71c05580210be6 0xc00485bf09a6 0x110c5284011801e 0x96422785750ae2)) (q (w 0x305c686860705d2 0x242c3a288b908fa 0xbc05585f30e7e 0x17cc39f80030156) (w 0x112402c40198022 0x264443d83790e16 0x1c7435d84d31916 0x30244ae87451402))))))))) (q (q (q (q (q (q (w 0x17cc39f89311102 0x1b438b401b801e 0x106c00880190036 0x71c055802101b2) (w 0x1d32008c00f0006 0x11f43a0886f0012 0xc055801110e6 0x2862001c00f0042)) (q (w 0xbdc124848b012a 0x662ad84328023 0x2440b9870d0305 0x181407e88990eaa) (w 0xbdc05680110032 0x3c04080430746 0x1ae407d8d6e8023 0x122c3a78a1912aa))) (q (q (w 0x9242ad801914ea 0x3ec1ca401985ee 0x16142f586b91526 0x3f444c87550e9e) (w 0x1a9400880190c0a 0x20c02e80c70cfe 0x1d8406a82170666 0x92400b82f70e26)) (q (w 0x10c04080ad0746 0xef2008c00f09a6 0x266410b833302d6 0x1c4c3b0889901aa) (w 0x92400b82f7143e 0x3c41f401989a6 0x7600783208037 0x21ca010c00f1111)))) (q (q (q (w 0x3c42e4025801e 0xbe0078802805b 0x202018c00f00d9 0x3c043403d801e) (w 0x10600780e4807f 0x17a025c00f0221 0x3c2344051801e 0x3e00781ae80ab)) (q (w 0xe8c008854d0031 0xaa008c043007a 0x661198b5d14ea 0x1d6c200865f0461) (w 0x15d401480190132 0x187c0068039018e 0x151c5c18b951a32 0x1dba006c5590ab6))) (q (q (w 0x61c0278ce101e6 0x67409b819702ae 0x129c255804701a2 0xe7c01e80ad001a) (w 0xdc12c8bfe801b 0x83c5208145064a 0x85c03a86a7047a 0x1d6c0b989d10cbe)) (q (w 0x227444c80b10eaa 0x2e545c1800d0e1e 0x362df839f007a 0x11f404780d10c1d) (w 0x1d84485898308ee 0xf40778043001a 0x85c13d8a5e801b 0x1d3c0b589d111ea))))) (q (q (q (q (w 0x224c464871b0eaa 0x1c028889d1132 0xb0400680010142 0x36420d801f0022) (w 0xf4077839f0086 0x1a0c059400d8006 0x5c19589a70d92 0xfbc0424011807a)) (q (w 0x13844c4853d0146 0x127c05840198b2a 0xf400c85470e1e 0x1dc09780788053) (w 0x15d436083d9016a 0x145c311861f064a 0xac255800a8057 0xa4000870f0162))) (q (q (w 0x10c01e80110746 0xc01f800d073e 0xe8c01480a08017 0xf448580170096) (w 0x443b0800a8023 0xf40778043001a 0x24a005c03f0006 0xf41c280b10282)) (q (w 0x2c0208043012e 0x14c107400b8006 0x1aa433d80ef0ed6 0x33340b581a90196) (w 0x2b420d80e709e2 0x105420b80a10b7e 0x4021806f179a 0x2ac01e847d0012)))) (q (q (q (w 0x1d543ad865f0e1a 0x36400481070422 0xf400580ab08fa 0x3ac268400d8006) (w 0x461248bcd0352 0xf8400880270745 0x11f405684d313e2 0x28043aa89d10aa6)) (q (w 0x305c3a786b90eae 0x4629180ab007a 0x25c00885d7003d 0x101c05240118062) (w 0x1b5c0448053099e 0x105406581210cf6 0x1ef411a876b082e 0x44050806f01e2))) (q (q (w 0x39c077869102d6 0x10c05680d90836 0x1c343a7855308fa 0x1c143ab8a010eaa) (w 0x3404b8c170eb2 0xc00580ab007a 0x65c0cc804e8007 0x360a380028017)) (q (w 0x242c17d833307ed 0x109c0bb83a28023 0xa6405888950486 0x2cc01e829700ae) (w 0x223c1fd839f018a 0x76c05040179596 0x3c06f804d07ae 0x9640ae81a116f2)))))) (q (q (q (q (q (w 0xa4c5578aa5014e 0x4e40678a431582 0x5c0d18067025a 0x2b2c44780b307f6) (w 0xe7c14b80c5017e 0x5c14d8036802f 0x34021800301b2 0xc0a38014801b)) (q (w 0xca006c00d038e 0xe0068003028e 0x1dd442085bf00c5 0x72006c055106e) (w 0x3040d8808d0212 0x17bc587811d008a 0xc15582510f4e 0x341f680bd002b))) (q (q (w 0x6842f9873f1216 0xc04f841c801b 0x360068093002f 0x1c740d080150009) (w 0xccc3a288b90e7e 0x6c2f9873d11ea 0x113401740058042 0x23d410b8005002e)) (q (w 0x17cc3a2873d1172 0x34012802109a6 0x1d1445c8010800b 0x242c17c873d11ea) (w 0x257469485f30e7e 0x28ac2f9873f1262 0x36002811b000a 0x1400684410059)))) (q (q (q (w 0x20c2006c1bb000b 0x1fa008c83306e2 0x11f4574400d801a 0x2ac2f9873f1216) (w 0x18403f800d000a 0x279423b8126800b 0x360018005017a 0x181451a82f10021)) (q (w 0x25c405e89311216 0x302002c005001a 0x5040bd8035022a 0xc1558195185e) (w 0x16002807e801b 0x944008c0230005 0x76153880c8037 0x30bc006849d0815))) (q (q (w 0xa006c0031866 0x32200dc95b0036 0x6c0028251052e 0xa9c40540218006) (w 0x6c010801d088a 0x272002c093000a 0x94c215842d0332 0xc0548003000a)) (q (w 0x124009401d92b6 0xf54007831f06ee 0x2a4002842b111a 0x151c00c40058006) (w 0x12007c6030422 0x164ad801d0036 0xa009c2530005 0x5fc0014019911a))))) (q (q (q (q (w 0x7620e80028037 0xa010c0b70005 0x845064003834e 0x6c00581348043) (w 0xc1d784e30336 0x24a001c013141a 0x2e01e8005800a 0x25aa00dc0050159)) (q (w 0x2c1cf8001000e 0xf040f84007800a 0x1b24069870d1216 0x2adc0a282a50d96) (w 0xd4c00b8037034a 0x1ec00a80b10606 0xcac178801f09a6 0x2c1d18007073e))) (q (q (w 0x1ea003c0050036 0x1400380130022 0x1c00b807a800f 0x24a003c093000a) (w 0x1c343f683670032 0x423e86030eaa 0x1c05580090142 0x16a00ac00b000a)) (q (w 0x400f801501ba 0x1400580070012 0x42006c00d000f 0x2f4a006c00d0026) (w 0x31400380b30116 0xe8c01f800d073e 0x1a006c0050016 0x282001c00d0006)))) (q (q (q (w 0x3c1b68755191a 0xfc003801d02ce 0x2c001847d001a 0x46400c4003800a) (w 0x2ac53287550e1a 0xc00480010142 0x1ec049800b000a 0x1404b4001800a)) (q (w 0x1c5c05040038002 0x10400f80310076 0x2c001800500ca 0x154c00540078002) (w 0x18400340098006 0x25aa007c16d001b 0x141d1839f0706 0x34004800b0002))) (q (q (w 0x1c01080da8003 0x60558001000a 0xd9c2258019006d 0x14083847d12fa) (w 0x34000800b0006 0x192003c00500ca 0x8443aa870d027a 0xc003805b0902)) (w 0x2c007800d000a 0x2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h48 h50 h52 h58 h59 h61 h64 h91 h96 h100 h105 h107 h112 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474881 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4029,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u70 Z1100 70),Z2011,Z3158⟩,⟨⟨(R u1 Z377 1),Z4163,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u91 Z1353 91),Z2335,Z3417⟩,⟨(R u6 Z650 6),(R u32 Z1494 32),Z2623,Z3759⟩,⟨(R Z896 u114 114),Z1747,Z2813,Z3927⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4052,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1144 71),(R u44 Z2128 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z453,Z1390,(R Z2378 u112 112),Z3521⟩,⟨(R u7 Z700 7),(R Z1531 u96 96),(R (R Z2697 u100 100) u114 114),Z3811⟩,⟨Z951,Z1866,Z2839,Z3948⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4089,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1202,(R u48 (R u44 Z2235 44) 48),(R (R Z3313 u96 96) u112 112)⟩,⟨(R u107 (R u91 Z516 91) 107),Z1428,(R u107 Z2425 107),Z3610⟩,⟨(R u32 Z751 32),(R u91 Z1578 91),(R Z2750 u125 125),Z3860⟩,⟨Z1019,(R u6 Z1923 6),Z2862,Z3976⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4134,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1261 121),(R Z2302 u61 61),Z3341⟩,⟨(R Z601 u5 5),(R Z1477 u125 125),(R u121 Z2525 121),Z3651⟩,⟨(R u65 Z835 65),(R u65 Z1682 65),Z2782,Z3882⟩,⟨(R u6 Z1060 6),(R u7 Z1965 7),Z2909,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1110,(R u48 Z2028 48),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z405 65),Z4167,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1362 91),(R u48 Z2343 48),Z3443⟩,⟨(R u70 Z667 70),Z1500,Z2639,Z3775⟩,⟨(R Z919 u27 27),(R u107 Z1783 107),Z2818,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4059,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1153 71),(R (R Z2165 u105 105) u108 108),(R (R Z3237 u59 59) u61 61)⟩,⟨Z463,(R u32 Z1394 32),(R u48 Z2384 48),Z3547⟩,⟨(R u71 Z717 71),(R u32 Z1537 32),Z2707,Z3827⟩,⟨(R Z975 u52 52),Z1883,Z2844,Z3957⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4108 u100 100),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1223 57),(R u48 (R u44 Z2240 44) 48),Z3317⟩,⟨Z548,(R Z1451 u61 61),(R u48 Z2437 48),Z3615⟩,⟨Z792,(R (R u32 Z1610 32) u64 64),(R u50 Z2754 50),Z3864⟩,⟨Z1032,(R u70 Z1935 70),(R Z2882 u52 52),Z3980⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4138,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1293 u58 58),Z2317,Z3376⟩,⟨Z618,Z1481,(R u121 Z2532 121),Z3672⟩,⟨Z847,(R u50 Z1696 50),Z2793,Z3886⟩,⟨(R u6 Z1069 6),(R u7 Z1973 7),(R u57 Z2928 57),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1120 7),(R u57 Z2072 57),Z3200⟩,⟨Z424,(R (R u91 Z1372 91) u123 123),Z2361,Z3495⟩,⟨(R u70 Z674 70),Z1514,(R Z2645 u123 123),Z3784⟩,⟨(R u91 Z929 91),(R Z1795 u100 100),Z2823,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4078 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1163,(R (R Z2169 u108 108) u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨Z472,(R u91 Z1409 91),(R u48 Z2392 48),Z3564⟩,⟨(R u71 Z726 71),Z1549,(R Z2722 u61 61),Z3831⟩,⟨Z987,Z1890,Z2849,Z3968⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4112 u100 100),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u121 (R u91 Z1246 91) 121),Z2276,Z3321⟩,⟨(R Z577 u108 108),Z1456,Z2488,Z3620⟩,⟨(R u1 Z806 1),(R u1 Z1644 1),(R u50 Z2760 50),Z3874⟩,⟨Z1039,(R u70 Z1946 70),Z2886,Z3984⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4155,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1303,(R Z2326 u125 125),Z3384⟩,⟨(R Z627 u69 69),(R u32 Z1485 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3703⟩,⟨(R u50 Z860 50),(R u50 Z1707 50),(R Z2802 u114 114),Z3907⟩,⟨(R u6 Z1076 6),(R u71 Z1991 71),Z3052,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4046,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1129 7),(R Z2086 u43 43),(R (R Z3209 u122 122) u125 125)⟩,⟨Z440,(R u32 Z1386 32),Z2372,Z3512⟩,⟨Z686,Z1526,Z2682,Z3792⟩,⟨Z937,(R u44 Z1810 44),Z2835,Z3944⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4085,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u32 Z1178 32),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3291⟩,⟨(R u107 Z504 107),Z1416,(R u107 Z2420 107),Z3589⟩,⟨(R u71 Z732 71),(R u91 Z1572 91),Z2736,Z3837⟩,⟨Z1002,(R Z1901 u69 69),Z2855,Z3972⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4119,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u121 (R u91 Z1255 91) 121),(R Z2297 u61 61),Z3331⟩,⟨Z584,Z1466,(R u57 (R u50 Z2497 50) 57),Z3633⟩,⟨(R u65 Z828 65),(R u65 Z1670 65),(R u50 Z2770 50),Z3878⟩,⟨Z1048,(R u70 Z1951 70),Z2903,Z3993⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4159,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1319 u122 122),(R u48 Z2330 48),Z3390⟩,⟨(R u6 Z635 6),Z1490,(R (R Z2615 u52 52) u59 59),Z3739⟩,⟨Z873,(R (R Z1743 u100 100) u114 114),Z2808,(R Z3916 u100 100)⟩,⟨(R u70 Z1091 70),(R u71 Z2000 71),(R (R Z3100 u122 122) u123 123),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4030,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1102 70),(R u48 Z2016 48),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z386 1),Z4164,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u91 Z1354 91),Z2339,Z3418⟩,⟨(R u6 Z651 6),(R u32 Z1496 32),Z2626,Z3761⟩,⟨(R Z897 u114 114),Z1749,Z2814,Z3928⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4054,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1148 71),(R u44 Z2132 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z457,Z1391,(R Z2379 u112 112),Z3522⟩,⟨(R u7 Z701 7),(R Z1533 u96 96),Z2700,Z3817⟩,⟨Z952,Z1869,Z2840,Z3951⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4102 u100 100),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1210 u96 96),(R u48 (R u44 Z2236 44) 48),(R (R Z3314 u96 96) u112 112)⟩,⟨(R u107 (R u91 Z519 91) 107),Z1436,(R u107 Z2427 107),Z3611⟩,⟨(R u48 (R u32 Z755 32) 48),(R u91 Z1579 91),(R Z2751 u125 125),Z3861⟩,⟨Z1022,(R u6 Z1924 6),Z2869,Z3977⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4135,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1269,Z2304,Z3372⟩,⟨(R Z602 u5 5),(R Z1478 u125 125),(R u121 Z2528 121),Z3661⟩,⟨(R u65 Z837 65),(R u65 Z1685 65),Z2783,Z3883⟩,⟨(R u6 Z1063 6),(R u7 Z1967 7),Z2910,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4036 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1113 7),Z2034,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z408 65),(R u91 Z1365 91),(R u48 Z2345 48),Z3445⟩,⟨(R u70 Z668 70),Z1506,(R Z2641 u123 123),Z3776⟩,⟨Z925,Z1784,Z2819,Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4060,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1155 71),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3245⟩,⟨Z466,(R u91 Z1403 91),(R u48 Z2385 48),Z3548⟩,⟨(R u71 Z720 71),(R u32 Z1538 32),Z2710,Z3828⟩,⟨(R Z976 u52 52),Z1884,Z2845,Z3958⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4109 u100 100),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1225 57),(R u48 (R u44 Z2241 44) 48),Z3318⟩,⟨Z556,(R Z1452 u61 61),(R u48 (R u44 Z2442 44) 48),Z3616⟩,⟨(R u1 Z795 1),(R (R u32 Z1611 32) u64 64),Z2755,Z3866⟩,⟨Z1034,(R u70 Z1938 70),(R Z2883 u64 64),Z3981⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4139,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1294 u58 58),(R (R Z2323 u105 105) u125 125),Z3378⟩,⟨Z619,(R u32 Z1482 32),(R Z2537 u114 114),Z3689⟩,⟨(R u50 Z854 50),(R u50 Z1699 50),Z2794,Z3904⟩,⟨(R u6 Z1071 6),(R u7 Z1976 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4043,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1124 7),(R u57 Z2074 57),(R (R Z3205 u122 122) u125 125)⟩,⟨Z431,(R (R u91 Z1373 91) u123 123),Z2362,Z3501⟩,⟨(R u70 Z676 70),Z1516,(R Z2646 u123 123),Z3786⟩,⟨Z931,Z1800,Z2824,Z3936⟩⟩,⟨⟨⟨Z141,Z4079,Z141,Z141⟩,(R u32 Z1168 32),(R u107 Z2214 107),(R (R Z3259 u123 123) u125 125)⟩,⟨Z473,(R u91 Z1410 91),Z2396,Z3566⟩,⟨(R u71 Z727 71),Z1550,(R Z2726 u61 61),Z3832⟩,⟨Z993,Z1892,Z2850,Z3969⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4114,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 Z1249 121),Z2283,Z3323⟩,⟨(R Z578 u108 108),Z1457,(R u57 (R u50 Z2490 50) 57),Z3625⟩,⟨(R u1 Z811 1),(R u1 Z1647 1),(R u50 Z2764 50),Z3875⟩,⟨Z1041,(R u70 Z1947 70),Z2890,Z3987⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4156,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1312,(R (R Z2327 u105 105) u125 125),Z3385⟩,⟨(R Z628 u69 69),Z1486,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3733⟩,⟨(R u50 Z863 50),Z1715,(R Z2805 u114 114),Z3908⟩,⟨(R u6 Z1077 6),(R u71 Z1993 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4047,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1130 7),Z2117,Z3211⟩,⟨Z443,(R u32 Z1387 32),Z2374,Z3515⟩,⟨(R u7 Z688 7),(R Z1528 u96 96),Z2691,Z3801⟩,⟨(R u91 Z939 91),Z1852,Z2836,Z3945⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4086,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1181 32),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3292⟩,⟨(R u91 Z506 91),Z1417,(R u107 Z2421 107),Z3591⟩,⟨Z735,(R u91 Z1573 91),Z2745,Z3854⟩,⟨Z1004,(R u6 Z1909 6),Z2856,Z3973⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4120,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u121 (R u91 Z1257 91) 121),(R Z2299 u61 61),Z3333⟩,⟨Z590,Z1468,(R u57 Z2499 57),Z3635⟩,⟨(R u65 Z830 65),(R u65 Z1673 65),(R u50 Z2771 50),Z3879⟩,⟨(R Z1051 u69 69),Z1952,Z2906,Z3994⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4160,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1320 u122 122),(R u48 Z2331 48),Z3412⟩,⟨(R u6 Z638 6),Z1491,(R (R Z2616 u52 52) u59 59),Z3741⟩,⟨Z876,(R Z1744 u114 114),Z2810,Z3917⟩,⟨(R u70 Z1093 70),(R u71 Z2002 71),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4031,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1103 70),(R u48 Z2019 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4165,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u91 Z1356 91),(R u48 Z2340 48),Z3434⟩,⟨(R u6 Z653 6),(R u32 Z1497 32),Z2633,Z3762⟩,⟨Z898,Z1752,Z2815,Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4057,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1150 71),Z2161,(R (R Z3235 u61 61) u64 64)⟩,⟨Z459,(R u32 Z1392 32),(R Z2381 u112 112),Z3524⟩,⟨(R u7 Z706 7),Z1534,Z2703,Z3823⟩,⟨Z953,(R Z1874 u5 5),Z2841,(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4104 u100 100),(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1213 u96 96),(R u44 Z2237 44),(R (R Z3315 u96 96) u112 112)⟩,⟨Z527,Z1445,(R Z2432 u112 112),Z3613⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1584 u96 96),(R Z2752 u125 125),Z3862⟩,⟨(R Z1025 u5 5),(R u6 Z1925 6),(R (R Z2880 u52 52) u64 64),Z3978⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4136,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1291 u58 58),Z2306,Z3373⟩,⟨Z610,(R Z1479 u125 125),(R u121 Z2529 121),Z3668⟩,⟨Z840,(R Z1687 u105 105),Z2787,Z3884⟩,⟨(R u6 Z1065 6),(R u7 Z1968 7),(R u57 Z2926 57),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1116 7),(R (R Z2059 u100 100) u112 112),Z3198⟩,⟨(R Z417 u105 105),(R (R u91 Z1370 91) u123 123),Z2348,Z3446⟩,⟨(R u70 Z670 70),Z1512,(R Z2642 u123 123),Z3778⟩,⟨(R u91 Z926 91),(R u107 Z1786 107),Z2820,Z3933⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4061,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1156 71),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3246⟩,⟨Z468,(R u91 Z1404 91),(R u48 Z2386 48),Z3550⟩,⟨(R u71 Z721 71),(R u32 Z1543 32),Z2713,Z3829⟩,⟨(R Z977 u52 52),Z1886,Z2846,Z3961⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4110 u100 100),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1226 57),(R u48 (R u44 Z2242 44) 48),Z3319⟩,⟨(R Z575 u108 108),(R Z1453 u61 61),(R u48 (R u44 Z2448 44) 48),Z3617⟩,⟨(R u1 Z798 1),(R (R u32 Z1612 32) u64 64),(R u50 Z2758 50),Z3868⟩,⟨Z1035,(R u70 Z1940 70),(R (R Z2884 u52 52) u64 64),Z3982⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4153,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1295 u58 58),(R Z2324 u105 105),Z3380⟩,⟨Z622,(R u32 Z1483 32),(R u50 Z2548 50),Z3690⟩,⟨Z856,(R u50 Z1701 50),(R Z2800 u114 114),Z3905⟩,⟨(R u6 Z1073 6),(R u7 Z1978 7),(R u121 Z2943 121),Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4044,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1126 7),(R u57 Z2081 57),(R (R Z3206 u122 122) u125 125)⟩,⟨Z433,(R (R u91 Z1374 91) u123 123),Z2363,Z3509⟩,⟨(R u70 Z677 70),Z1517,Z2678,Z3787⟩,⟨(R u91 Z933 91),(R u44 Z1801 44),Z2833,Z3938⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4081,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u32 Z1172 32),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨Z474,(R u91 Z1411 91),Z2398,Z3568⟩,⟨(R u71 Z729 71),(R Z1560 u27 27),Z2729,Z3833⟩,⟨Z998,Z1895,Z2853,Z3970⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4117,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 Z1251 121),Z2285,Z3327⟩,⟨(R Z579 u108 108),Z1460,(R u57 (R u50 Z2493 50) 57),Z3629⟩,⟨(R u65 Z821 65),(R u1 Z1653 1),(R u50 Z2765 50),Z3876⟩,⟨Z1043,(R u70 Z1949 70),Z2896,(R Z3991 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4157,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1317 u122 122),(R (R Z2328 u105 105) u125 125),Z3386⟩,⟨(R Z630 u69 69),Z1487,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3735⟩,⟨Z866,Z1724,Z2806,Z3911⟩,⟨(R u70 Z1086 70),(R u71 Z1997 71),Z3096,(R Z4020 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4049,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1139 71),(R u44 Z2121 44),Z3231⟩,⟨Z450,(R u32 Z1388 32),(R Z2376 u112 112),Z3517⟩,⟨(R u7 Z694 7),(R Z1529 u96 96),(R (R Z2694 u100 100) u114 114),Z3803⟩,⟨(R u91 Z942 91),Z1853,Z2837,Z3946⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4087,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1186,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3295⟩,⟨(R u107 Z507 107),Z1421,Z2422,Z3593⟩,⟨Z739,Z1575,(R Z2747 u125 125),Z3858⟩,⟨Z1013,(R u6 Z1912 6),Z2857,Z3974⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4121,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 (R u91 Z1258 91) 121),(R Z2300 u61 61),Z3335⟩,⟨Z596,Z1471,(R u57 Z2502 57),Z3641⟩,⟨(R u65 Z832 65),(R u65 Z1676 65),Z2777,Z3880⟩,⟨(R Z1053 u69 69),Z1958,Z2907,Z3997⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4161,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1321 u122 122),(R u48 Z2332 48),Z3413⟩,⟨(R u6 Z647 6),(R u32 Z1492 32),(R (R Z2618 u52 52) u59 59),Z3756⟩,⟨Z882,(R (R Z1745 u100 100) u114 114),Z2811,Z3918⟩,⟨(R u70 Z1095 70),(R u71 Z2003 71),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4032,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1105,(R u48 Z2025 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z399 65),Z4166,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1360 91),(R u48 Z2341 48),Z3441⟩,⟨(R u70 Z664 70),Z1499,Z2636,Z3763⟩,⟨Z905,(R Z1768 u43 43),Z2817,Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4058,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1152 71),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨Z460,(R u32 Z1393 32),Z2382,Z3545⟩,⟨Z709,(R u32 Z1536 32),Z2704,Z3826⟩,⟨(R Z973 u52 52),Z1880,Z2843,(R Z3956 u100 100)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4107 u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1215 u96 96),(R u44 Z2238 44),(R (R Z3316 u96 96) u112 112)⟩,⟨(R u44 Z543 44),(R Z1450 u61 61),(R u48 (R u44 Z2436 44) 48),Z3614⟩,⟨(R (R Z789 u96 96) u112 112),(R (R u32 Z1609 32) u64 64),Z2753,Z3863⟩,⟨(R Z1027 u5 5),Z1926,(R (R Z2881 u52 52) u64 64),Z3979⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4137,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1292 u58 58),Z2311,Z3375⟩,⟨Z616,(R Z1480 u125 125),(R u121 Z2531 121),Z3670⟩,⟨Z845,Z1693,Z2788,Z3885⟩,⟨(R u6 Z1067 6),(R u7 Z1971 7),(R u57 Z2927 57),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1118 7),(R u57 Z2070 57),Z3199⟩,⟨Z421,(R (R u91 Z1371 91) u123 123),Z2360,Z3467⟩,⟨(R u70 Z673 70),Z1513,(R Z2644 u123 123),Z3780⟩,⟨Z928,(R u107 Z1789 107),Z2821,Z3934⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4062,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1158,(R (R Z2168 u105 105) u122 122),Z3247⟩,⟨Z469,(R u91 Z1405 91),(R u48 Z2390 48),Z3563⟩,⟨(R u71 Z723 71),(R u32 Z1544 32),(R Z2721 u61 61),Z3830⟩,⟨Z981,Z1889,Z2847,Z3967⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4111 u100 100),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1234 57),(R u44 Z2243 44),Z3320⟩,⟨(R Z576 u108 108),(R Z1454 u61 61),(R (R u48 Z2459 48) u64 64),Z3619⟩,⟨(R u1 Z804 1),(R (R u32 Z1613 32) u64 64),(R u50 Z2759 50),Z3873⟩,⟨Z1037,(R u70 Z1941 70),(R (R Z2885 u52 52) u64 64),Z3983⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4154,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1301,(R (R Z2325 u105 105) u125 125),Z3382⟩,⟨Z625,(R u32 Z1484 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3696⟩,⟨(R u50 Z858 50),(R u50 Z1705 50),(R Z2801 u114 114),Z3906⟩,⟨(R u6 Z1074 6),(R u71 Z1988 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4045,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1127 7),(R u57 Z2083 57),(R (R Z3207 u122 122) u125 125)⟩,⟨Z437,Z1375,Z2365,Z3510⟩,⟨(R u70 Z679 70),Z1525,Z2680,Z3789⟩,⟨(R u91 Z935 91),(R u44 Z1804 44),Z2834,Z3943⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4084,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u32 Z1174 32),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u91 Z503 91),Z1415,(R u107 Z2419 107),Z3570⟩,⟨(R u71 Z730 71),(R u91 Z1571 91),Z2733,Z3835⟩,⟨Z1001,(R Z1900 u69 69),Z2854,Z3971⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4118,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 Z1252 121),Z2294,Z3328⟩,⟨Z580,Z1462,(R u57 (R u50 Z2496 50) 57),Z3632⟩,⟨(R u65 Z824 65),Z1661,(R u50 Z2766 50),Z3877⟩,⟨Z1045,(R u70 Z1950 70),Z2902,(R Z3992 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4158,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1318 u122 122),Z2329,Z3388⟩,⟨(R Z631 u69 69),Z1488,Z2594,Z3737⟩,⟨Z872,(R (R Z1742 u100 100) u114 114),Z2807,(R Z3915 u100 100)⟩,⟨(R u70 Z1089 70),(R u71 Z1999 71),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4051 u100 100),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1142 71),Z2124,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z451,Z1389,(R Z2377 u112 112),Z3519⟩,⟨(R u7 Z695 7),(R Z1530 u96 96),(R (R Z2696 u100 100) u114 114),Z3806⟩,⟨Z947,Z1860,Z2838,Z3947⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4088,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1196,(R u48 (R u44 Z2234 44) 48),Z3301⟩,⟨(R u107 (R u91 Z510 91) 107),(R Z1427 u96 96),Z2424,Z3602⟩,⟨(R u48 (R u32 Z749 32) 48),Z1576,(R Z2748 u125 125),Z3859⟩,⟨Z1017,(R u6 Z1915 6),Z2859,Z3975⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4122,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1260 121),(R Z2301 u61 61),Z3339⟩,⟨Z599,(R Z1476 u125 125),(R u57 Z2505 57),Z3644⟩,⟨(R u65 Z834 65),(R u65 Z1679 65),Z2781,Z3881⟩,⟨Z1057,(R u7 Z1962 7),Z2908,Z4003⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4162,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u91 Z1351 91),(R u48 Z2333 48),Z3415⟩,⟨(R u6 Z648 6),(R u32 Z1493 32),(R Z2620 u59 59),Z3758⟩,⟨(R Z894 u114 114),Z1746,Z2812,Z3921⟩,⟨(R u70 Z1097 70),(R u71 Z2004 71),(R (R Z3103 u108 108) u123 123),Z4028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
