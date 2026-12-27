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
private def s2475392 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126454038577176) (lf 286739) (lf 286739)) (lf 3288703013) (lf 5436465227) (lf 141303419347121)) (node (node (lf 5570256915) (lf 138554169589866) (lf 5570256915) (lf 5570256915)) (lf 11363464594523139899412) (lf 122060556427418) (lf 3449251)) (node (lf 837756402579759250) (lf 68723570860077) (lf 6644342821) (lf 3342673)) (node (lf 88253503491431971867082756) (lf 117111747289283) (lf 7584194605) (lf 15436128358))) (node (node (node (lf 1351813) (lf 139649252048936) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 8781650092566125297862) (lf 2072701)) (node (lf 99516339626131) (lf 104465886920854) (lf 68725718556701) (lf 3178773)) (node (lf 14832345237) (lf 1135011022429913260) (lf 131407143297191) (lf 3408231)) (node (lf 88858040197222780681601030) (lf 15637995717) (lf 62129856929895) (lf 12214255623))) (node (node (node (lf 9887797121271134814212) (lf 131953610063926) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7583703085) (lf 12544200348022960848916) (lf 2089087)) (node (lf 10671562903) (lf 335897) (lf 8523603999) (lf 3162411)) (node (lf 12819095703) (lf 105015911309471) (lf 1117024664621465768) (lf 3424627)) (node (lf 8486322024707295297670) (lf 58829979607107) (lf 140203907735787) (lf 16912539772))) (node (node (node (lf 1695889) (lf 136353669906516) (lf 1695889) (lf 1695889)) (lf 3959873587) (lf 991257) (lf 141304359002353)) (node (lf 32437673631771) (lf 105015911276715) (lf 1585318752055590944) (lf 3522881)) (node (lf 87650737709102135901454371) (lf 5033746499) (lf 131407411765419) (lf 3408255)) (node (lf 58827831861283) (lf 5167996997) (lf 9372026984762366017710) (lf 15436226662)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 5302214727) (lf 9445818464107209818288)) (node (node (lf 10403111059) (lf 139654083887216) (lf 10403111059) (lf 10403111059)) (lf 103366241173652) (lf 1810525) (lf 3178765)) (node (lf 1286173) (lf 8389107757) (lf 195719646969892) (lf 3391835)) (node (lf 99517413531813) (lf 56630151012419) (lf 8389500973) (lf 16644087928))) (node (node (node (lf 1122439) (lf 119858847760436) (lf 1122439) (lf 1122439)) (lf 11879702699) (lf 12396716465226540220432) (lf 1711436585126035516)) (node (lf 117108525703317) (lf 8120623157) (lf 139103053766861) (lf 3195163)) (node (lf 4228128799) (lf 1564735) (lf 1071984270166769830) (lf 3391851)) (node (lf 127004935774371) (lf 15638077637) (lf 62129856897103) (lf 14228185172))) (node (node (node (lf 1286277) (lf 116560715481146) (lf 1286277) (lf 1286277)) (lf 132503030849709) (lf 14765695124) (lf 1720444884026638398)) (node (lf 12282159251) (lf 1531963) (lf 17114587355) (lf 3178801)) (node (lf 270367) (lf 140200551833775) (lf 59930564976683) (lf 3449251)) (node (lf 3288670245) (lf 129206509478091) (lf 132507192058063) (lf 10201735192))) (node (node (node (lf 1433759) (lf 128657491050586) (lf 1433759) (lf 1433759)) (lf 3959840787) (lf 51133398278171) (lf 141304291885296)) (node (lf 50031738740763) (lf 855787295844221098) (lf 811075) (lf 3342661)) (node (lf 11476983971) (lf 13624713411) (lf 1071986469458493610) (lf 3539327)) (node (lf 129204361732267) (lf 6241755205) (lf 1974385) (lf 16643981329)))) (node (node (node (node (lf 1597587) (lf 102265856147496) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 14027448523) (lf 203416228479026)) (node (lf 1220629) (lf 1499191) (lf 6241869853) (lf 3293453)) (node (lf 10805813403) (lf 103916399665325) (lf 1612349146651181126) (lf 3408225)) (node (lf 810742502202318980) (lf 15503777987) (lf 139104127639757) (lf 139271))) (node (node (node (lf 11342651529) (lf 136351522422836) (lf 11342651529) (lf 11342651529)) (lf 12819226795) (lf 6107603027) (lf 141304224653501)) (node (lf 7822122132367603810436) (lf 8120623145) (lf 995415378645057692) (lf 3522851)) (node (lf 86441664369572614550798358) (lf 8523341879) (lf 132506789404841) (lf 3285391)) (node (lf 100617059360931) (lf 114362498449544) (lf 69826438324327) (lf 15436144742))) (node (node (node (lf 918828892453732484) (lf 131953878499386) (lf 918828892453732484) (lf 918828892453732484)) (lf 1080961229026328720) (lf 14966907031) (lf 141304358887615)) (node (lf 84122774184073) (lf 11584834534455804051482) (lf 17114587343) (lf 3408183)) (node (lf 88521290481808) (lf 1144019321196298398) (lf 131407546245347) (lf 3391869)) (node (lf 1044931881915957412) (lf 120410416439491) (lf 140203773485287) (lf 12080783412))) (node (node (node (lf 401425) (lf 139652607492186) (lf 401425) (lf 401425)) (lf 12148170899) (lf 12765570287955625000986) (lf 3187075)) (node (lf 120407194837147) (lf 855786745484361882) (lf 7181459523) (lf 3342663)) (node (lf 15235113123) (lf 15235375299) (lf 7584194667) (lf 11274616837)) (node (lf 102816082649251) (lf 15906480331) (lf 1657386792662171696) (lf 17046683665)))) (node (node (node (node (lf 303109) (lf 128654135607336) (lf 303109) (lf 303109)) (lf 1433647) (lf 16040714443) (lf 17181909224)) (node (lf 83418980732527781374738436) (lf 105015642742935) (lf 8389369941) (lf 3244303)) (node (lf 10805813397) (lf 139100906021021) (lf 128108608643271) (lf 3391845)) (node (lf 56628540153895) (lf 13893165251) (lf 1080994218401956012) (lf 11274616839))) (node (node (node (lf 630801) (lf 116560447045686) (lf 630801) (lf 630801)) (lf 16040583343) (lf 6107586579) (lf 140754468831420)) (node (lf 30238650327059) (lf 991285) (lf 6376087631) (lf 3309861)) (node (lf 14966595743) (lf 69823216705583) (lf 16712081641) (lf 3457393)) (node (lf 6715398561535624495238) (lf 127557309071496) (lf 69826438324271) (lf 16107233392))) (node (node (node (lf 385055) (lf 119860995244116) (lf 385055) (lf 385055)) (lf 3691421747) (lf 14899789974) (lf 140754603065534)) (node (lf 84122707067016) (lf 105016045559963) (lf 778321) (lf 3473723)) (node (lf 2885984291) (lf 1597507) (lf 130307900334251) (lf 3506557)) (node (lf 1400875) (lf 981897982156300482) (lf 140203773485231) (lf 14228267092))) (node (node (node (lf 1450129) (lf 138553901154406) (lf 1450129) (lf 1450129)) (lf 12550824099) (lf 122610379350171) (lf 3293443)) (node (lf 102815008776339) (lf 4094124061) (lf 15504007331) (lf 3342667)) (node (lf 3557072931) (lf 5704884293) (lf 7315742797) (lf 12214902838)) (node (lf 837765199746654370) (lf 15906480325) (lf 132507192074417) (lf 100065759117336))))) (node (node (node (node (node (lf 548883) (lf 128653061865496) (lf 548883) (lf 548883)) (lf 4094009381) (lf 5436465223) (lf 141303419314353)) (node (node (lf 82814444134824463330082835) (lf 139653681234026) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 99517816152213) (lf 999920078253801626) (lf 3482023)) (node (lf 981871590655615122) (lf 68723570860061) (lf 7315431461) (lf 3424597)) (node (lf 95119098552483) (lf 14295867589) (lf 68727060930637) (lf 15704563818))) (node (node (node (lf 1613957) (lf 100067638165556) (lf 1613957) (lf 1613957)) (lf 3154468903) (lf 1712209) (lf 208915598770268)) (node (lf 117108525670547) (lf 855784546461073558) (lf 121510733455565) (lf 3227925)) (node (lf 14832607389) (lf 1135011022429913244) (lf 1071984270166999238) (lf 3424615)) (node (lf 88859811084653856798556166) (lf 13356277897) (lf 69826572574827) (lf 12214919222))) (node (node (node (lf 1286289) (lf 136351656640566) (lf 1286289) (lf 1286289)) (lf 7583703081) (lf 121510330671253) (lf 210015244632158)) (node (lf 12282175639) (lf 991273) (lf 69825364451407) (lf 3195179)) (node (lf 14966579351) (lf 140200551866551) (lf 1925227) (lf 3473779)) (node (lf 1384489) (lf 12175256455500821782594) (lf 132507192090831) (lf 17046683655))) (node (node (node (lf 1302663) (lf 138552693194836) (lf 1302663) (lf 1302663)) (lf 3691405347) (lf 189124053729304) (lf 141304358969585)) (node (lf 50029859676187) (lf 105015911276699) (lf 1859683) (lf 3547567)) (node (lf 11208532131) (lf 5570617411) (lf 129207851638955) (lf 3441023)) (node (lf 10994520702001000833058) (lf 6241755211) (lf 8855513644349823500462) (lf 15704662122)))) (node (node (node (node (lf 1335431) (lf 139648178307096) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 7449731147) (lf 9445818464106941382832)) (node (node (lf 12013723795) (lf 138555109113976) (lf 12013723795) (lf 12013723795)) (lf 99517749035156) (lf 6241869909) (lf 3195149)) (node (lf 1946378261) (lf 8389107741) (lf 1603340847549022244) (lf 3490139)) (node (lf 774711505958748292) (lf 1468216364241534982) (lf 139104396091627) (lf 16912523388))) (node (node (node (lf 1237127) (lf 126455917625396) (lf 1237127) (lf 1237127)) (lf 11879702695) (lf 16174948559) (lf 1711436585126035516)) (node (lf 117110136316053) (lf 450601) (lf 139103053766813) (lf 3277083)) (node (lf 6375612447) (lf 4228341815) (lf 1071983720075411622) (lf 3441003)) (node (lf 100617059377319) (lf 14027366537) (lf 62129856897071) (lf 14630469639))) (node (node (node (lf 1417373) (lf 119859250413626) (lf 1417373) (lf 1417373)) (lf 132503030849705) (lf 14295793812) (lf 1720444884026638398)) (node (lf 12282224791) (lf 33539064487979) (lf 14967070879) (lf 3211569)) (node (lf 270365) (lf 140200551833759) (lf 13355938164705535475786) (lf 3187075)) (node (lf 128104447402149) (lf 120410282221763) (lf 132507192058031) (lf 11274616849))) (node (node (node (lf 1695903) (lf 131956025983066) (lf 1695903) (lf 1695903)) (lf 12282405043) (lf 51133398212635) (lf 141304291852528)) (node (lf 50031738707987) (lf 855787295844221082) (lf 811043) (lf 3162439)) (node (lf 12013854883) (lf 15235326147) (lf 1062978719843958954) (lf 1187973)) (node (lf 102815948431523) (lf 14027432139) (lf 62129856946257) (lf 16644186232)))) (node (node (node (node (lf 1597603) (lf 116559507521576) (lf 1597603) (lf 1597603)) (lf 15906218149) (lf 14966989007) (lf 1859763)) (node (lf 46731190509587) (lf 11437260579116744491030) (lf 51133398294605) (lf 3326221)) (node (lf 10537361557) (lf 103916399665309) (lf 1612349146651181094) (lf 3490145)) (node (lf 1368103) (lf 1695943) (lf 139104127639725) (lf 1187975))) (node (node (node (lf 6198790635083801870468) (lf 138550545711156) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452267) (lf 5704933443) (lf 141304224522429)) (node (lf 7822230220957683957892) (lf 8120623129) (lf 1135028616763637916) (lf 3178789)) (node (lf 10805829787) (lf 8523341871) (lf 16712016103) (lf 3375473)) (node (lf 127005338427555) (lf 1044949476048404616) (lf 61030076833871) (lf 15704342535))) (node (node (node (lf 253969) (lf 136351925076026) (lf 253969) (lf 253969)) (lf 1080961229026295952) (lf 1818822) (lf 141304358756543)) (node (lf 720660063086346376) (lf 11584834534455803985946) (lf 17114587295) (lf 3359035)) (node (lf 88521156264080) (lf 1144019321196232862) (lf 131407546245323) (lf 3416479)) (node (lf 1044928033423917192) (lf 129206509461699) (lf 131407411994831) (lf 12214255633))) (node (node (node (lf 663569) (lf 128658296356966) (lf 663569) (lf 663569)) (lf 12550856883) (lf 12765570287955624935450) (lf 3195139)) (node (lf 102814874558611) (lf 1548349) (lf 7181459491) (lf 3162443)) (node (lf 8338730055520019054755) (lf 1017924579749298371) (lf 68727060930667) (lf 11275378728)) (node (lf 129204361715875) (lf 14027432133) (lf 1657386792661942320) (lf 17046839422)))) (node (node (node (node (lf 565253) (lf 131952670539816) (lf 565253) (lf 565253)) (lf 3288719403) (lf 14966972615) (lf 2097401)) (node (lf 86321931657363) (lf 104465887019174) (lf 6241820701) (lf 3293455)) (node (lf 12684894365) (lf 139100905971885) (lf 128108608643239) (lf 3424613)) (node (lf 56628003266595) (lf 15503777987) (lf 1135037413930401964) (lf 11275395112))) (node (node (node (lf 368645) (lf 119858981978166) (lf 368645) (lf 368645)) (lf 8781505959783715651750) (lf 1744981) (lf 140754468700348)) (node (lf 100615582834835) (lf 3557105689) (lf 8523604059) (lf 3326245)) (node (lf 10671579287) (lf 69823216705567) (lf 136905372803241) (lf 3482023)) (node (lf 8486285992611741450374) (lf 1663051) (lf 69826438291535) (lf 16643981319))) (node (node (node (lf 9961593105864873607174) (lf 126458065109076) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959857203) (lf 14899789974) (lf 140754602934462)) (node (lf 87971199107208) (lf 103916399648939) (lf 778273) (lf 3522875)) (node (lf 3422855203) (lf 4765294659) (lf 130307900137643) (lf 3539325)) (node (lf 58827831877675) (lf 1053955576194228418) (lf 140203773452495) (lf 14630469649))) (node (node (node (lf 1712273) (lf 139653412798566) (lf 1712273) (lf 1712273)) (lf 12550824083) (lf 121510733373595) (lf 3326211)) (node (lf 120407194820755) (lf 8389107771) (lf 15772442819) (lf 3178833)) (node (lf 3020234789) (lf 11953868503918561476612) (lf 7315742765) (lf 14228168788)) (node (lf 1053937981860438178) (lf 15906611405) (lf 141303419363537) (lf 102264782405656))))) (node (node (node (node (node (lf 548899) (lf 131951596797976) (lf 548899) (lf 548899)) (lf 11879686315) (lf 6376005711) (lf 9445818464107210014896)) (node (node (lf 10134659219) (lf 136355548954736) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 120960977551514) (lf 3547567)) (node (lf 981886983952629915) (lf 4094074909) (lf 195720318304324) (lf 3227993)) (node (lf 99517145063587) (lf 954875284410613892) (lf 68727060930605) (lf 16107217008))) (node (node (node (lf 319495) (lf 102266661453876) (lf 319495) (lf 319495)) (lf 4228243495) (lf 7583965263) (lf 208915598770236)) (node (lf 117110136283283) (lf 450613) (lf 139103053766869) (lf 3277077)) (node (lf 8117414157133615939732) (lf 1135011022429847708) (lf 1071984270166999206) (lf 3457383)) (node (lf 96218610196643) (lf 14027382921) (lf 62129856929839) (lf 12482723847))) (node (node (node (lf 1417361) (lf 138550679928886) (lf 1417361) (lf 1417361)) (lf 91882494582086001678942224) (lf 14765695172) (lf 210015244632126)) (node (lf 100615985488019) (lf 991257) (lf 69825364451359) (lf 3244331)) (node (lf 14966841503) (lf 140200551866543) (lf 61030211084363) (lf 3506547)) (node (lf 26940786663461) (lf 12175328513094859710530) (lf 132507192090799) (lf 17046757502))) (node (node (node (lf 1433735) (lf 139652204838996) (lf 1433735) (lf 1433735)) (lf 3691405331) (lf 1794139) (lf 141304224751857)) (node (lf 32437539397651) (lf 105015911211163) (lf 843875) (lf 3178821)) (node (lf 11476967587) (lf 5570650179) (lf 1071986469458690250) (lf 3473791)) (node (lf 10994736874783114616866) (lf 7315497035) (lf 9372026984762365821102) (lf 16107044881)))) (node (node (node (node (lf 1597575) (lf 98967321215016) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 6375989319) (lf 811059)) (node (node (lf 12013756563) (lf 139654620758136) (lf 12013756563) (lf 12013756563)) (lf 846776247694688404) (lf 6241869901) (lf 3244301)) (node (lf 6241624093) (lf 68723570810925) (lf 195720318058532) (lf 3318163)) (node (lf 810740302977712260) (lf 13893165251) (lf 132507057873101) (lf 17046683653))) (node (node (node (lf 1368199) (lf 128654940913716) (lf 1368199) (lf 1368199)) (lf 12819243183) (lf 16174948557) (lf 1711436585126035516)) (node (lf 117110136348821) (lf 450585) (lf 139103053717709) (lf 3490077)) (node (lf 4228112411) (lf 4228341791) (lf 136905372803303) (lf 3457387)) (node (lf 127005338443943) (lf 15637979273) (lf 69826572574799) (lf 14630838362))) (node (node (node (lf 1679517) (lf 126456320278586) (lf 1679517) (lf 1679517)) (lf 132503030833321) (lf 120960574849172) (lf 1720444884026638398)) (node (lf 6715326495144419672198) (lf 33539064422427) (lf 140202699612367) (lf 3309873)) (node (lf 270361) (lf 860289795624386718) (lf 13355938164705535475754) (lf 3219847)) (node (lf 128104984289417) (lf 129206375243971) (lf 140203907735759) (lf 11275477032))) (node (node (node (lf 1695919) (lf 136354072559706) (lf 1695919) (lf 1695919)) (lf 12550840499) (lf 50033349713947) (lf 141304157634800)) (node (lf 10404224882845128286226) (lf 855787295844155546) (lf 7181492323) (lf 3211591)) (node (lf 15235080355) (lf 13624729795) (lf 1071985919098699946) (lf 10200743941)) (node (lf 129204227498147) (lf 13758980293) (lf 62129856946225) (lf 16912449553)))) (node (node (node (node (lf 873787397950718084) (lf 119858042454056) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 13893198023) (lf 1851570)) (node (lf 46732801187861) (lf 105015642841239) (lf 68725718605909) (lf 3162383)) (node (lf 12684861595) (lf 139100906021045) (lf 1612345298024710182) (lf 3514795)) (node (lf 56627600613411) (lf 15503843527) (lf 139104396091597) (lf 10200743943))) (node (node (node (lf 237585) (lf 139650057355316) (lf 237585) (lf 237585)) (lf 12819226791) (lf 5704933395) (lf 139104127525053)) (node (lf 1237015) (lf 434217) (lf 1135028616360984732) (lf 3195173)) (node (lf 10805829783) (lf 8523341855) (lf 136904835915945) (lf 3408241)) (node (lf 127005875298467) (lf 127556637982856) (lf 61030076833839) (lf 15704580202))) (node (node (node (lf 385041) (lf 138550948364346) (lf 385041) (lf 385041)) (lf 1080961228892078224) (lf 1818774) (lf 140203773386943)) (node (lf 720660063086346376) (lf 11584834533905444192282) (lf 1144036915530023070) (lf 3391803)) (node (lf 1335331) (lf 1144019320927797406) (lf 131407546245291) (lf 3441021)) (node (lf 1044931881915957384) (lf 129207314800843) (lf 131407411994799) (lf 12215001142))) (node (node (node (lf 1187977) (lf 131956831289446) (lf 1187977) (lf 1187977)) (lf 12282388643) (lf 12765570287405265141786) (lf 3219847)) (node (lf 120407060603027) (lf 4094124085) (lf 15772475619) (lf 3195211)) (node (lf 1351717) (lf 1613893) (lf 62129722712109) (lf 12080021509)) (node (lf 129205167055019) (lf 14832771277) (lf 1657386792527724592) (lf 92369177608216)))) (node (node (node (node (lf 1122437) (lf 136350717116456) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 16040714439) (lf 2040040)) (node (lf 99516071190675) (lf 104465887019158) (lf 8389369933) (lf 3326223)) (node (lf 14832378013) (lf 139100905971869) (lf 131407277777063) (lf 3457381)) (node (lf 56628540137507) (lf 15503843527) (lf 1135039063399170220) (lf 12080021511))) (node (node (node (lf 368669) (lf 126456051843126) (lf 368669) (lf 368669)) (lf 1450033) (lf 5704933445) (lf 1153060608667254972)) (node (lf 10268893331) (lf 8120606761) (lf 6376087583) (lf 3227943)) (node (lf 12819095707) (lf 69823216672799) (lf 16175145129) (lf 3359091)) (node (lf 8486322021408760414342) (lf 58829979623499) (lf 69826438291503) (lf 16644104312))) (node (node (node (lf 1302673) (lf 128657088397396) (lf 1302673) (lf 1302673)) (lf 3557187619) (lf 991317) (lf 140203706269886)) (node (lf 87971199090824) (lf 103916399648923) (lf 6376005665) (lf 3350935)) (node (lf 2886000675) (lf 5033730115) (lf 131407411962059) (lf 3359103)) (node (lf 58827026554915) (lf 1053962173398221003) (lf 140203773452463) (lf 14630920282))) (node (node (node (lf 1812111379) (lf 131957099724906) (lf 1812111379) (lf 1812111379)) (lf 6863008549520194945170) (lf 122610245001371) (lf 3350935)) (node (lf 120409073901723) (lf 33539064504349) (lf 15772442787) (lf 3211601)) (node (lf 3557105701) (lf 13758931139) (lf 8389533805) (lf 14630821978)) (node (lf 3288703019) (lf 8707854109071898132676) (lf 141303419347177) (lf 116558433779736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136349643374616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611234469) (lf 7449747535) (lf 8892402629997261095088)) (node (node (lf 10403094675) (lf 138554572243056) (lf 10403094675) (lf 10403094675)) (lf 103366241173668) (lf 122060489179290) (lf 3383707)) (node (lf 981886983818403986) (lf 8389107765) (lf 195720318304292) (lf 3359067)) (node (lf 99517413499043) (lf 1630279) (lf 8389501005) (lf 16643981317))) (node (node (node (lf 581639) (lf 116560312827956) (lf 581639) (lf 581639)) (lf 7449600047) (lf 7583965261) (lf 208915598639164)) (node (lf 99516339658901) (lf 3691421737) (lf 121510733455517) (lf 3162395)) (node (lf 1302559) (lf 1135011022027194524) (lf 1044962122311188646) (lf 3359083)) (node (lf 100616656707747) (lf 15637995657) (lf 69826572574823) (lf 14227767303))) (node (node (node (lf 1679505) (lf 139650191573046) (lf 1679505) (lf 1679505)) (lf 97318524526761) (lf 120960574849172) (lf 210015244501054)) (node (lf 10671546515) (lf 8120508441) (lf 14967070927) (lf 3309867)) (node (lf 8191210140627843104918) (lf 140200551866527) (lf 61030211084331) (lf 3252619)) (node (lf 2751782949) (lf 120410416455883) (lf 140203907735783) (lf 10200743953))) (node (node (node (lf 1695879) (lf 126458467762266) (lf 1695879) (lf 1695879)) (lf 3959840803) (lf 51133398278219) (lf 141304291885304)) (node (lf 50031738724379) (lf 102816351084699) (lf 876643) (lf 3195205)) (node (lf 15235063971) (lf 13356277955) (lf 1071986469458690218) (lf 3506559)) (node (lf 102816082665643) (lf 5436448837) (lf 9372026984762097385646) (lf 16107315312)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 7449862223) (lf 679987)) (node (node (lf 801725406134829203) (lf 139654889193596) (lf 801725406134829203) (lf 801725406134829203)) (lf 103366241058964) (lf 8389369947) (lf 3260685)) (node (lf 85837127663781805736280084) (lf 68723570810909) (lf 1892455) (lf 3375457)) (node (lf 810742502000967812) (lf 1630403) (lf 132507057873069) (lf 17046741118))) (node (node (node (lf 1630343) (lf 131953475846196) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 1080978823360118928) (lf 141304224653533)) (node (lf 6641530511650192507012) (lf 991287) (lf 139103053717661) (lf 3522847)) (node (lf 6375858207) (lf 8523341883) (lf 16175145191) (lf 3539307)) (node (lf 127005875314855) (lf 127557309087940) (lf 69826572574767) (lf 15435874311))) (node (node (node (lf 1679533) (lf 128655343566906) (lf 1679533) (lf 1679533)) (lf 797232803100295312) (lf 120960574849172) (lf 141304358887647)) (node (lf 1253401) (lf 11584834534455804051498) (lf 140202699612319) (lf 3424565)) (node (lf 88521290514576) (lf 1144019321196298414) (lf 13355938164155175485482) (lf 3375485)) (node (lf 792726454291169416) (lf 129207314784459) (lf 140203907735727) (lf 12080021521))) (node (node (node (lf 927837191354318982) (lf 138553095848026) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170915) (lf 12765570287955625001034) (lf 3162371)) (node (lf 10404368998033204142098) (lf 846779546229620890) (lf 6913024035) (lf 3227975)) (node (lf 12013887651) (lf 15235342531) (lf 1941613) (lf 10201636888)) (node (lf 129205167038635) (lf 14832738507) (lf 1657386792662171728) (lf 16912621692)))) (node (node (node (node (lf 172037) (lf 126455112319016) (lf 172037) (lf 172037)) (lf 8707709976289488486564) (lf 14966972619) (lf 2039929)) (node (lf 83417800140907063963435012) (lf 100617327796375) (lf 6241820749) (lf 3211535)) (node (lf 14832345243) (lf 139100906021037) (lf 13208364209366475784230) (lf 3375461)) (node (lf 56628003282983) (lf 1892551) (lf 139104396091565) (lf 10201653272))) (node (node (node (lf 368657) (lf 102266795671606) (lf 368657) (lf 368657)) (lf 16040452263) (lf 6107586627) (lf 140754468831452)) (node (lf 30238650343447) (lf 434201) (lf 1826911) (lf 3227941)) (node (lf 12819112095) (lf 69823216705591) (lf 15638257833) (lf 3441009)) (node (lf 127005875364007) (lf 127557309087880) (lf 69826438324303) (lf 16107044871))) (node (node (node (lf 647185) (lf 139650460008506) (lf 647185) (lf 647185)) (lf 1466419) (lf 1622166) (lf 140754603065566)) (node (lf 87971199107220) (lf 105016045559979) (lf 6376104017) (lf 3440955)) (node (lf 2617548835) (lf 1441185969645944864) (lf 130307900334283) (lf 3473789)) (node (lf 1044931881915941000) (lf 129207314768067) (lf 140203773485263) (lf 12483436602))) (node (node (node (lf 1319057) (lf 136354877866086) (lf 1319057) (lf 1319057)) (lf 12282388627) (lf 122610379350219) (lf 3227907)) (node (lf 120409073885339) (lf 4094124077) (lf 15504007363) (lf 3244363)) (node (lf 3020202019) (lf 5704818755) (lf 8389501035) (lf 12080685108)) (node (lf 129205167022243) (lf 14832738501) (lf 141303419363561) (lf 98966247473176)))) (node (node (node (node (lf 1220741) (lf 138549740404776) (lf 1220741) (lf 1220741)) (lf 4228259887) (lf 16040845519) (lf 17181909224)) (node (lf 117108257235091) (lf 100617260679318) (lf 8389369885) (lf 3424531)) (node (lf 12684861589) (lf 851282596235411612) (lf 131407143526567) (lf 3359079)) (node (lf 56628540203047) (lf 14027382981) (lf 1957999) (lf 12080701492))) (node (node (node (lf 630829) (lf 128655075131446) (lf 630829) (lf 630829)) (lf 7583703087) (lf 6241820741) (lf 139104060407996)) (node (lf 100615985504407) (lf 8120606745) (lf 8523604047) (lf 3309863)) (node (lf 14966579355) (lf 105015911309487) (lf 16712016041) (lf 3391859)) (node (lf 8486322024707362447494) (lf 58829979639883) (lf 132507192090855) (lf 16912449543))) (node (node (node (lf 1433745) (lf 131955623329876) (lf 1433745) (lf 1433745)) (lf 3557187603) (lf 696345) (lf 141304359002361)) (node (lf 1269787) (lf 103916399583387) (lf 663585) (lf 3375425)) (node (lf 3422871587) (lf 5570601027) (lf 131407411962027) (lf 3383707)) (node (lf 58827831894059) (lf 1053962173398212802) (lf 9372026984762366017742) (lf 15435874321))) (node (node (node (lf 3422773267) (lf 136355146301546) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 122060556427466) (lf 3416479)) (node (lf 120409073868947) (lf 68723570860085) (lf 1053968771877191842) (lf 3244369)) (node (lf 3557138469) (lf 14295802051) (lf 7584194637) (lf 15435874309)) (node (lf 3020251173) (lf 1695823) (lf 141303419347153) (lf 119856968712216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x44c080805d00a1 0x208a448c01f010e 0x203a449c2af0572 0x2ac22548958586) (w 0x2266052844a912f 0x115a44dc1af0a4d 0xda42b2489d8186 0x1a043aa489f86d6)) (q (w 0x16a451c6231143 0x229e33a88a58d2e 0x16c339874d0d2d 0x6740cf88a9800e) (w 0xe341e883729157 0x22b61cb8452871b 0x15f4457c3070c49 0x22ce19b86449163))) (q (q (w 0x11fa44dc6131135 0x22de1ea88b5899a 0x22e62c9859100a1 0x104337874b0d11) (w 0x5245ec0071177 0x15aa45fc4fb09fa 0x1a460c4fb07ae 0x1684289466f8cde)) (q (w 0x10433a868a9187 0x14234bc697118b 0x159c2b6821507e2 0x232618c88b8918f) (w 0x22ea465c4a900a1 0x185245dc00702fe 0x1a0c38e48cd89ea 0x1c7607f84808d07)))) (q (q (q (w 0x233e17581450901 0x23461a384d30cb9 0x195a469c73b0e49 0x235e2e688d58cc2) (w 0x120246cc1e705d9 0xfc431b48db85ba 0x237e1f8848491bb 0x52470c4e70a9d)) (q (w 0x198c32b48e389f2 0x239e11c806e91cb 0x1d3c393c75f0e4d 0x139c2bb854a91d3) (w 0x23b62df856c91d7 0x23be27385710a99 0x239a478c1f70ad9 0x1d2c37248e7883a))) (q (q (w 0x86c0f148f38de6 0x19cc274800691eb 0xfbc46e46758cea 0x160c2c2804091bb) (w 0xfbc1fd856a8b07 0x141a2c2c1230966 0x1d7c38f48f789ca 0x23ee1cb845691f3)) (q (w 0x1bba47ec26b053d 0xe5c29346ef8e8e 0x24063a4876291ff 0x1af2369c6870da5) (w 0x9d400a46bd8e8e 0x1394284490384ee 0x241e2478626920b 0x1d72484c4c908b5))))) (q (q (q (q (w 0xf5c243490b8ebe 0x243e25d8646921b 0x1d42488c4b70c8d 0xe6c22d49138ea6) (w 0x131c1ea8486922b 0x246617d8626922f 0x17c248dc26b0539 0x24763ae86870e66)) (q (w 0x23da48fc31505d5 0x1d3435449218afa 0x191c20786448d53 0x24960a283549247) (w 0x1a9a493c53f0c39 0xe0c22246a78e96 0x24ae2d885169253 0x1912496c5390c31))) (q (q (w 0x165c028492f9202 0x1c663a987189263 0x1442203c4070c85 0x8d40374933870e) (w 0x190c485870e926b 0x24e61cb8522926f 0x24ee26885db0cad 0xbaa49ec39308ad)) (q (w 0x149249fc2730686 0x169c2894941835e 0x139428a494389ca 0x251e2728510928b) (w 0x165449849498b4e 0x6c00c89049263 0x51411a83529297 0x253e4858716929b)))) (q (q (q (w 0xbc24a8c5bb0c85 0x252c3bf495381fe 0x255e07f848692ab 0x1a724acc6130acd) (w 0x101a33ec05b0cfa 0x15f43124407880a 0x191a4adc2fb0d3b 0x1704472495d8662)) (q (w 0x2556299895492bf 0x188c4b0c90b0e9d 0x1a1c3ae864c92c7 0x19124b2c7170b4e) (w 0x172429149678662 0x25ae1c9845892d3 0x148a4b6c52f0a49 0x12ac465496f872a))) (q (q (w 0x22425581009197 0x25c6243847f08b6 0x6e24b9c3f70709 0xe6c29185270b96) (w 0xe744b449758026 0x25de46e83d892d3 0x3324bcc1af03a9 0x16fc43f497b8116)) (q (w 0x25f627284e710ee 0x18ec31c84af1261 0xc8c025832092ff 0xda41f683848643) (w 0x1bce3a586f28647 0x22f2324c32f0c91 0x39c07583c1077a 0x76c0f0847108de)))))) (q (q (q (q (q (w 0x1414451871a9303 0x260e18386269147 0x19ba4c2c5770c45 0x11fc3ee466f8ce2) (w 0x1a2e453868a8ce3 0x19c625b84bb0ce1 0x148a344c6890081 0x64c28948a78a6e)) (q (w 0x15341f283c2930f 0x1a5c02d43e58a9e 0x19ce3a686728d2f 0x139c4c4c5710a09) (w 0x263617982869317 0x14124c7c5770c49 0x2646273857906f2 0x11fa4c9c4990c45))) (q (q (w 0x16c42894995896e 0x26661358286932f 0x17c2450c8a10e35 0x22844c7499b838a) (w 0x1a0438d8506933b 0x16c4288499f8eaa 0x1a1c38b85069343 0x1a1437049a38eba)) (q (w 0x1b8627f86148d0b 0x18e24d2c6610c6d 0xcbc48749a78cc2 0x26a61ed8486921f) (w 0x190a4d5c4e70a0d 0x149a4d6c5a31346 0x6d429549af836a 0x139c2b889ac9363)))) (q (q (q (w 0x26ce2d18642935b 0x17c24dac59f0a21 0x5c430a49b78486 0x189a0b7c16f1373) (w 0x13dc47149bb85e6 0x13fa471c7930ed6 0x18424dec00f0022 0xb4239ec6870e7a)) (q (w 0x67428949bf85ea 0x10c25a49c189ca 0x30c06d49c3808e 0x15924e3c7c9138b) (w 0x1d2439149c989ea 0x144a4e6c7631397 0x1f3427289cf8332 0x117c3e449d18a7e))) (q (q (w 0x1fac4e8861c93a7 0x1d8c340872308ba 0xeda4e8c5a70c86 0x1ec03a83970a66) (w 0x27444ebc7e113ab 0x276622e87ea93a3 0x15bc28249d193a2 0x1f6425b89d093b7)) (q (w 0x24cc1db49d18fe6 0x26b24eec07b00ea 0x144c3e685711336 0x1ccc39189dd0a7e) (w 0x1d743b186870d02 0x26b62d384ed0c86 0x15b430a827303f1 0x17c022801309f6))))) (q (q (q (q (w 0x1a043b1864293bb 0xe1c28889df8e46 0x13944ee83850762 0x179c2d389ad0fc6) (w 0x11c3b589d50fc2 0x1ec03a806100be 0x27643f985e9096e 0x11dc4e887d50fb2)) (q (w 0x26b602380430962 0x1fac4e8c6651259 0x157c17849d588ba 0x26b44ea87e693b3) (w 0x12c24d6c9c30fb2 0x11c02189ad0992 0x27560be88f6935b 0xec24eec9bd0c29))) (q (q (w 0x36c06e84510886 0xb144e387d493c3 0x271e03b8075055e 0x26d24f1c0a50519) (w 0x197c30d49b5870e 0x23c627e88f093cb 0x14424f3c4610f91 0x27824f4c5a109da)) (q (w 0x26b403d807700ea 0x12cc4f287eb13ce 0x278602180470992 0x18402e84a509a9) (w 0x1d44e249ad935a 0x14e433449eb80ee 0x26b44f6c61d0c36 0x199c30449ad93c2)))) (q (q (q (w 0x27be4b0864293c3 0x258431349f18c46 0x271e4e387ea93e7 0x2ac06e49ad935a) (w 0xacc3e887c913eb 0x27de03b80750552 0x15924fcc26d05d5 0x1d7c39949fb8bce)) (q (w 0x17bc3aec75d13fb 0x280647c874e93ff 0x19fe33f87510c45 0x1c7c343874f0c45) (w 0x281617f86269407 0x27d603b807513e9 0xbc2503c55f03f5 0x178c2af88bf0112))) (q (q (w 0x198c48d829b0a3e 0x18402f87930ed6 0x138c4c3829a9413 0x1d3c343871f0fc2) (w 0x282433685c70c4e 0x122432e86150b3e 0x18cc3f782f3135a 0x282615787ea930f)) (q (w 0x178a4c3c9870faa 0x1e4c3b588e3117e 0xf6a505c06100be 0x3fc24382f10ac2) (w 0x197430a8a0b0022 0x10c25989870cc6 0x18cc4d68061008e 0x18cc0228043064e))))))) (q (q (q (q (q (q (w 0x261c1368326930f 0x261e02280430c66 0xf5c46082e7090d 0x129422e87d8941b) (w 0x28461bf8372941f 0x1f4413982a90fa9 0x28563f58a1384da 0x282e07f8a0b0c29)) (q (w 0x40c0078a070c29 0x285417482eb1416 0x17402280430cba 0x281e4c389ad00be) (w 0x7ea50ac8e90a99 0x5be02f804502de 0x5be0b78a1305d1 0x281c0b785c10cb9))) (q (q (w 0x5be4c389ad0fd6 0x1f54503c2a50fa1 0x284e30a827304da 0x284c3098a0b05d5) (w 0x197c331865d0966 0x11c021898702de 0xdd41d8416f935a 0x1c6c2888505070e)) (q (w 0x1d5434386810e3e 0x1ec03a86230e9e 0x1f843f185a10ae6 0x26a2340c4e311c6) (w 0x1a04343c01101fe 0x26b42448061008e 0x27d415687c88d03 0x121c2b182ef064e)))) (q (q (q (w 0x1f9c34088bf01fe 0x26b43c980450ed6 0x10c02384b50fde 0x239450446818c26) (w 0x1f5432889ad0d02 0x281a340c16f0686 0x1f54340861504da 0x188a0b7c16f0686)) (q (w 0x5bc25946818ae6 0x1c4a0b7c0470086 0x1c9428847138e2a 0x1a6402d47258e76) (w 0x261e2b889aa8d33 0x1ce24d5c32f0c89 0x22422a47398e76 0x1f5c13982eb0206))) (q (q (w 0x10c198832f0faa 0xa6a505c32900ba 0x169c2884a138652 0x28660d48524942f) (w 0x286e02180470965 0x1d24391894913ad 0x1f7425d86470ec6 0x275e5058453070e)) (q (w 0x282e4a489cd0c8d 0x19943f989d70fcd 0x286c4d686330cbe 0x286e4f587c893af) (w 0x28763e6853f076d 0x184432189010e81 0x287e27285a71203 0x275e4e389d70c35))))) (q (q (q (q (w 0x1912510c27d0c29 0x285c3f04a238652 0x275a471c4e311c6 0x27dc25a4a0f941e) (w 0x1f545078043008e 0x115406189e693ef 0x240a4f3c9ad13ee 0x402481c76b0f26)) (q (w 0x13d43f149f7811a 0x283e2d385a30fc2 0x191250bc56305e1 0x15f42f74a25941e) (w 0x4404489a8944f 0x28ae27185109453 0x280e2be8a031291 0x1852481c9030c29))) (q (q (w 0x19044f64a2d84d6 0x22fc1b789a8945f 0x9ac0b786150202 0x1e4c03080470c36) (w 0x114c02e80430ed6 0x275c4d689e70fd6 0x112c1d0861c82df 0x28bc3f9816f015e)) (q (w 0x115422989eb0192 0x10c3b58047096a 0x5be4f387eb135a 0x1f5245fc563090d) (w 0x27d4517c7c9055a 0x19724e1c9c302de 0x270c50349f5869a 0x1faa0b7c16f0faa)))) (q (q (q (w 0x121a4e1c9e70c36 0x9bc448801506da 0x25ec06e80b304da 0x1c943b248918116) (w 0x289450787e10e4b 0x224430a84e30a32 0x270c33287e70c3a 0x1e4c02387d50662)) (q (w 0x17402280430ed6 0x1154252807700ea 0x1fac0b78453070e 0x1fcc4d689d713ce) (w 0x10c4f589d28087 0x275c0b784a50fb2 0x279c3f5816f13ca 0x5be3a4871a8087))) (q (q (w 0x1cd238dc2730c29 0x1c0a33fc5ef0cfe 0x90c2fa47038e92 0x224632f86568fd7) (w 0x195a4d6c3430545 0xda41ed49c38cda 0x1a563a5869493a7 0x275e27284e710e5)) (q (w 0x279e1a584d30cb5 0x27ae12d8259106d 0x112a503c14108a9 0x25fc512c01f0046) (w 0x173c1a2865892ff 0x24d601689349463 0x24b239fc73f0c21 0x47c058492d8cc6)))))) (q (q (q (q (q (w 0xd4a519c28b050e 0x4e422a4a35828a 0x115a51bc119029e 0x28dc06d8a39874e) (w 0x13c18f4a378186 0x12b40284a3b809a 0x24bc3914a3d895e 0x183439286448e47)) (q (w 0x1c9627c89ae8c1b 0xd3a497c9ff1165 0x11521a7c35100d2 0x1421a8c141028a) (w 0x11fc10a811511ba 0x12c2cc49af8902 0x6d415149ff809a 0x98419b82d0947f))) (q (q (w 0x290e0d7829a9483 0x231a375c74b0dd5 0x291617882e9022a 0x17c431289130e69) (w 0x29262728512948f 0x1ff2525c3d306e5 0x14fc30f4a4d88c2 0x1c7e4fe871e8c3f)) (q (w 0xec24fec57d148d 0x293e1ba83870846 0x294611e8193039d 0x2942529c4c90cb9) (w 0x141c2f8851302ea 0x29561c7845294a3 0x295e32184b708a5 0xba252cc57310b9)))) (q (q (q (w 0x12dc3214a5b84da 0x297e0fb82e894bb 0x12ec530c5b10c85 0x299610382e894c7) (w 0xee2533c9610c49 0x123c3114a698062 0x29b601880da94d7 0x29be0b5816905d1)) (q (w 0x63a069c03101a5 0x15c442e418f82ca 0x1b9e3a686e694e3 0xba2539c1f505d1) (w 0x19cc003495992b2 0x29d627186148ce7 0x189253bc48f10b1 0x1d4434e4a798ae6))) (q (q (w 0x1c34348469d8ea6 0x1a2c2c146918082 0xcf426086468b07 0xc3424e8040867b) (w 0xc363128623061e 0xc3e24f830f0c4d 0x160a3a8c20b03f5 0x16a187c33d061e)) (q (w 0x1a2c18645838d2a 0x16b42d7830f067a 0xc3e0f782e8861b 0xcf62c6858f00a1) (w 0x1ca2345c13f05d5 0x1d2436746958ea6 0x156e2ad84848d9f 0x1cb2394c03101b9))))) (q (q (q (q (w 0xf54210472d8e76 0x14d629a861c8e77 0xf5427a85d30ac9 0x29f63ae864494f7) (w 0x11fa53fc39d0a55 0x13c1934a8187aa 0x2a1609184b51507 0xc8a543c2731485)) (q (w 0xfb44e943238046 0x636010818c93a7 0xe120c5c0210315 0xb40dd43858046) (w 0x70601681c08377 0x53a0dec02d0379 0x840c8414f80ee 0x94603c82508323))) (q (q (w 0x6fa0dcc02d0371 0xac06641bf805a 0x239e01788e6819b 0x54a47ac1fd11e9) (w 0xa4019415380ee 0x1de03b81508067 0x94a0a8c07904a9 0x1e4127425380f2)) (q (w 0x2ce00f80b280f3 0x2ba058c01f0161 0x1ec21740af803e 0x956015897a849f) (w 0x63a011c02312e5 0x5c04b418f840e 0x10a60398428812f 0xe2a1bdc01b06f5)))) (q (q (q (w 0x940d0438b804e 0x68e01281a28343 0x2620c0c0190301 0x1c41224099802e) (w 0x10be27a88ec848b 0x28fa476c26d123d 0x13b4495491f84ea 0x25ce04689dc9257)) (q (w 0x25d2455c0251155 0x19dc0034975801a 0x19e633c80068cef 0x102003c67b000d) (w 0x1a34020467b8d1e 0x10634980408d1b 0x20a02dc69b00b5 0x1ab408740838d3e))) (q (q (w 0x4c63578130821f 0x18420b0c6b102c1 0x1d04308468f8e86 0x18463a286108d27) (w 0x43a34dc7150e15 0x1b8c36d410f8e2a 0x4c637181308d3f 0x1c1a0b0c6e302c1)) (q (w 0x1d4c36a46ad8ebe 0x1ac63a987088d5f 0x20a36ac7530e7d 0x1d2434940838e92) (w 0x1b063a586c08d27 0x1b0a35ac74d0d69 0x1d3437a46c38e9a 0x1a8e3a386a28db7)))))))) (q (q (q (q (q (q (q (w 0x1c1235bc7470d6d 0x1d1c33b46e38e8e 0x19ee398867a8cef 0x16a33cc70d0cf1) (w 0x1b7435d405b8e1a 0x1e36e80068d77 0x52020c6dd0081 0x19c00a402b8056)) (q (w 0xa6014801480cf 0x52016c02d0029 0x18c00a402f805e 0x196032801480c7) (w 0x5236ec7930029 0x1e6c00a46f58f5a 0x1c1e3d880148e0b 0x52384c7970029))) (q (q (w 0x1ed400a470b8f3e 0x1c563e280148e1b 0x52398c7bd0029 0x1e8c00a473f8f82) (w 0x1d0e3d480148e83 0x1ba00ac7b90029 0x2c03740098012 0x36006806e8017)) (q (w 0x63a019c01d0065 0x7401440218042 0x1be3b586dc8053 0x1c120c7c77d0de9) (w 0x1e0438346dd8ee6 0x1c163b787088deb 0x1c32383c7770e15 0x1e3c38a47098f06)))) (q (q (q (w 0x1c363c487308e17 0x1d0238ac78b0e7d 0x1dec3a147318ef2 0x563c280148e7f) (w 0x23da3a0c4f712e9 0x82c2b6417b82f6 0xf5c1b947438aca 0x3641d1844a8e8b)) (q (w 0x18740618a3708ae 0x1d26299861c8e8f 0xa2c14482110315 0x113a3a6c0a50e97) (w 0x16723a9c3f907f6 0x14aa3afc5650e86 0x4023b5c02f005a 0x9c43a64777809a))) (q (q (w 0xe043af474d801e 0x8142b3475f86d2 0x1df6064829c8ef3 0x11123c0c2710c29) (w 0x11123c1c44b0242 0x12123c2c7830966 0xaac3fc47898202 0xab43fa478b8582)) (q (w 0x62a3c5c78b101e 0x1e3e144828f04de 0x9bc30a8167050d 0x1e5e27b85228f27) (w 0x18523cdc37f0761 0x17f42b2479f89f6 0x9bc30a47a38bee 0x191a3d6c4fd0f53))))) (q (q (q (q (w 0x15dc43e47b1866e 0x139c28247b58afa 0x1ef64ae88368f73 0x1f064eb85770a09) (w 0x4023e2c7b91105 0x16842a54975827e 0x1f142bb888292f7 0x277619786468f8b)) (q (w 0x13b44cb47bd8f7a 0x20143f587f4932f 0x5360a684e0947f 0x2a26017802b08ad) (w 0x2a2e2b6874303f1 0x1592546c06d082e 0xcf42b34a8f867a 0x6cc2954a9183ee))) (q (q (w 0x8cc11b81729527 0xacc15887f4952b 0x203c16387f88567 0x109434b42b38566) (w 0x7dc52242c7884e 0x2a241b78456948b 0x104c20d83b6952f 0x1344269800c9533)) (q (w 0x2a76247886c9537 0x203a54fc1e90ad1 0x208a550c80d0552 0xac655082b1057a) (w 0x2a8616182b91019 0x1ec4551c6d50ec1 0x2a9e13a81ba954b 0x1ab439389810a99)))) (q (q (q (w 0x24005818e9553 0x22f20c7c7dd001a 0x184c14e47dd81d6 0xcec19c8696917b) (w 0x13b42d889008673 0x240609184b08677 0x22a2555c6f30d11 0x2ab621c843701d2)) (q (w 0x1b92557c199132d 0x30c14e4ab18dd6 0x107c0a184d49567 0x2ad645688fb1272) (w 0x2ade0cb81951151 0x26da55cc0c308a9 0x1ebc34b4abb8b42 0x30c47d47df8fbe))) (q (q (w 0x186c550881c957b 0x10e433b4abf856a 0x186c16188309583 0x19ba55fcabf101a) (w 0x2312561c433086a 0x216224bc49b092e 0x1174446449b88ba 0x22ce2d188b2958b)) (q (w 0x1122563c5bf0a45 0x105c4e94ac9894a 0x2b3645c86389597 0x26be31d89af0c6d) (w 0x1432567c2b5103d 0x109c2f74ad182fa 0x240164ad38afe 0x7b42b34ad5801a)))))) (q (q (q (q (q (w 0x13c43494ad789fa 0x286c3ea44f18866 0x2b6655c88429437 0x2b5256dc4e710fd) (w 0x211a56ec1b5073a 0xad44104adf8656 0x2b8e0b481f895c3 0x2b9621984350ce5)) (q (w 0x19d2573c45f1011 0x14bc49c467589d6 0x2bae469868e95d3 0x362576c0950501) (w 0x12dc55c4aef8186 0x11141b3802c95e3 0x115c150827504ee 0x21da579c0c3053a))) (q (q (w 0x22843124af58b62 0x210c578880695ef 0x2bee005870c95f3 0x1a57ec00b0db9) (w 0xf1437c80410f22 0x216c2d3885e8f23 0x28144b0864695ff 0x372580c48f0976)) (q (w 0x126453b4b03823a 0x34005870694ef 0x191a582c7d10012 0x16243124af195e2) (w 0xb0c4064b078602 0x11843fb4b099062 0x5ee2c4817a9617 0x1174586cab9100d)))) (q (q (q (w 0x2c4622e8812961f 0x2c4e0898087015d 0x159258ac1b10535 0x4fc2424b178776) (w 0x2c6e07384709633 0x185258ecb130891 0x2c8613a8b1f89fa 0x2c6a591c41b09a9)) (q (w 0xad440e4b1b8922 0x1852593caa1164b 0x2c6423f4b2984ee 0x112458984809633) (w 0x2cb6376838a9657 0x115c40b83871415 0x53a597c0c3157a 0x2cc606c80db0232))) (q (q (w 0x1fd41528b2f101d 0x199440d832f056e 0x2cce152880e965f 0x12dc15b87f51572) (w 0xad440f8b2f166b 0xb1a597cb27157e 0x14e430e4b3780e6 0xbfc34e87609673)) (q (w 0xc3448986d08d3b 0x9d40d1880f0526 0x185404586dd02aa 0xe6c05a86bd09ea) (w 0x115434c8819102e 0x16bc2d185a708a6 0x248c32284b70982 0x1f2c12d869d0c8e))))) (q (q (q (q (w 0x1212045c7990ee2 0x5d410b805107da 0x24405486030502 0x76422484450c3a) (w 0x1fd4244856f01be 0x281431282d1059e 0x1b3c48986af056e 0xbfc12d87630ec2)) (q (w 0x24640a87730f9a 0x2440d1cb350c8d 0x2c04045881b0642 0x2c9c55f82c9065e) (w 0x22e15a8b2f0c42 0x2463fa8ab9101d 0x1d3c485832f0345 0x22c4098499140a))) (q (q (w 0x2192045cb2f056a 0x22c57041a388ba 0xc36589844c8527 0x144a190c2931611) (w 0x209a2d7c4ef032a 0x1f443a3460388ba 0x39413482d08d3b 0x65c1638ab705f2)) (q (w 0x9a434942c7884a 0xbe43448ac30cde 0x209c163814906ae 0x1604482835b0d3a) (w 0x250c4db85f3038e 0x16bc50584e515a6 0x1dd43a4882b0b4e 0x272c0b787cf0f3a)))) (q (q (q (w 0x1ce43b086af0ec6 0x1a1416087f70eca 0xcbc12186470ed2 0xb1e40682ab1046) (w 0x19143b189cb1291 0xe1c1cb882b0b4e 0xcbc16384b708a6 0x20cc1908665105e)) (q (w 0xb1e1498835157e 0x250c2be899b11ed 0x1a7613a8b148b5f 0x127e24f83030c4d) (w 0x22940a481c906ad 0x20ac2dd85bd120a 0xcbc3e7879d0e92 0x24140e385128393))) (q (q (w 0x7243a4882b09ca 0x11142c48375118a 0x272c0b787cf0eea 0x127c3b486850ec6) (w 0x127424482fb0c4a 0x244c48c8499104e 0xaac41141c98ec2 0xb043fb8af10d7b)) (q (w 0xb1c190832f0392 0x7261498835101a 0xa4e12d82fd15d9 0x17ca163c4e70e79) (w 0x1a3a190c07300e2 0x253c4d945f38d06 0x261a3a3c98b0da3 0x85418f477382fa))))))) (q (q (q (q (q (q (w 0x261e34f875a920b 0x266e3a786ad08dd 0x79255bc0e7021d 0x2ba55fc15903fe) (w 0x10c42384ae1810a 0x2bc61ba844495db 0xaa580c5bf0a49 0x2a2a584c00b001a)) (q (w 0x13b44614a8b8c26 0x2c5601883b49187 0x2c9e27b84f90e11 0x17c2597c13b0199) (w 0x89410f89430e3e 0x111210fc5a70afa 0x22bc0c042258912 0xfa408686910d72))) (q (q (w 0x1894190820302ae 0x252c4a185af0c46 0x244c39c88f70a0a 0x1d843b2816f1396) (w 0x169c272857d0ec6 0x1ae61ad838a8b5f 0x135c311494b881a 0x252c28286830eae)) (q (w 0xc842f7867d0de2 0x87c09784e50afa 0x190c20680270c8a 0xdea097c5a70b5e) (w 0x2cb41f486e7087e 0x244c282862306b6 0x4bc39b873502de 0x190c272857d081a)))) (q (q (q (w 0x17ba097c5a70b5e 0x280c4e5873709ae 0x16bc321812f0a22 0x4be2be84e50b4e) (w 0x284a10fc4f5158d 0x135e322843f8326 0x1a4a2d7c1791175 0x1412373c4eb04ba)) (q (w 0xf841bd45f38be6 0x252e1a182e89177 0x1d76324875d136d 0x26dc501c7190e69) (w 0x139c2d185051427 0x2bc65788504958f 0x27e417782310ea1 0x88c0ae81e28ea3))) (q (q (w 0xbac10482f0966b 0x2cf60b785049677 0x3dc2424b3f8eaa 0xc6c18e80509683) (w 0x2d1629c83b89687 0x18b25a3c0ab0511 0x1dea5a4c5890612 0x105c242477b88be)) (q (w 0x2d3639e874e9697 0x15925a7c57d0029 0x4d40a74b518b16 0x1dea09ac0dd01b2) (w 0x13ac337477b944a 0x7409a44e989d2 0x1dec3b78049003e 0x2b0c3598180803b))))) (q (q (q (q (w 0x51409f82ec803f 0x1dbe0fa85668093 0xf0a3bdc9bb05d5 0x118438249bb86ba) (w 0xca406f82ea944b 0x2d4e25d864708e2 0x260a5aac5b70b05 0x7ec1774b578eaa)) (q (w 0x7d41a282f096b3 0x2d7611c835496b7 0xbc25afc1f50ad9 0xd141744b6183ea) (w 0x99421a86d496c7 0x2d9e0c982a296cb 0x196a5b4c2350375 0x9425b5c65d0bee))) (q (q (w 0xa6422d4b6d845a 0x4a4095864696df 0x175c266865c8253 0x11fc20f85648257) (w 0x2dce330865a96e3 0x19125bac3430cb1 0x4bc00a4b778b62 0x2dee06582a296f3)) (q (w 0x2df62c483090c49 0x19625bfc6610cb1 0x17543b74b818ba2 0x32c14e476f89ea) (w 0xde41bb85ae9707 0x2e16183862c8b5f 0x2a225c3c4f50a55 0x117439f4a89803a)))) (q (q (q (w 0x169c3b586f49713 0x45c0814b8b8b3e 0x2896512870c971b 0x7e25c5c01d1715) (w 0xbc22d4b8f840e 0x13545c8c01d0056 0x2e5608a81009727 0xf625cbc20f04a1)) (q (w 0x45c1764b9987da 0x744644b9b8246 0x22e600e88b89193 0x142463c01d118d) (w 0x744654051803a 0x24c600e89309197 0xcf2519c01d1465 0x7451e433d803a))) (q (q (w 0x2a5e00e8a96947b 0xba3b5c01d0ed5 0x74016402f803a 0x19e00e8066805b) (w 0x18a015c01d0055 0x745474063803a 0x19600e8064951f 0x2a42522c01d1489)) (q (w 0x7456a4a91803a 0x2b7600e8adc95ab 0x26ba579c01d15e5 0x7456649af803a) (w 0x2c2600e8b08959b 0x1a5a00ec01d1685 0x1af44064b438482 0x2e762d0882c8d7b)))))) (q (q (q (q (q (w 0x2c00680090e09 0x2d2c24047058f92 0x29405681029697 0x6c00c850c973f) (w 0x9bc1388a888a1b 0x2400687309743 0x18ea5d1c7d50016 0x24c25d2c8b9063a)) (q (w 0x2e9e31d86370632 0x2b025d4c26d168d 0x48c0284ac1886e 0x1a6c3b34bab87f6) (w 0x9e413d8730975b 0xc441898050975f 0x2ec613682870627 0xa725d9c1f70ad5))) (q (q (w 0x152a5dac29f16d2 0xc5452d4bb78ae2 0x2ee6055844894b7 0x22be3418757115d) (w 0x126439a89130d01 0x2ef64c687d09777 0x28ba5dfc0ff0909 0xe1c22b80c9017a)) (q (w 0x12ec38e818e945f 0x26ac3eb8643096e 0x28bc4a488d30eca 0x1fcc3f0806f141e) (w 0x197c27a84fd09f6 0x15f42b887ef0fc6 0x10c02f805d00c2 0x22403747d78c36)))) (q (q (q (w 0x63c1ed848109fa 0x115425d867106de 0x18402384b708a6 0x190a0c7c05f00ba) (w 0x25243f04671941e 0xee41d88519070e 0xe12507c07b00ea 0x1d943384a2f86d6)) (q (w 0x19c60c78a0f11a6 0x275431681751779 0x138c38c89130a0e 0xb043e44a0f8c26) (w 0x27543e8874b013a 0x2ef23e8c7cd0c26 0x1a0c3ab862d170a 0x13f4037818b0fa2))) (q (q (w 0x1c8451585a10fc6 0x197c3f78499141e 0x1f343f086710fe6 0x14fc28c838706de) (w 0x1d402283b90762 0x186c021861300f6 0x1f5c023843b145e 0x19c624c8680808b)) (q (w 0x28bc0228b450fcd 0x1ec03a80470876 0x11e26a8454808b 0x238c4db83871439) (w 0x1d8c3b289cb0e72 0x1ec03a818f1366 0x1f9c2d085710086 0x249c3e640759672))))) (q (q (q (q (w 0x1f0438c8735136e 0x1d43f9865f0fde 0x1f8c4de85710b42 0x1f6422283750c36) (w 0x1f9c3f08043008a 0x1d5c45840759672 0xadc582407b8d06 0x1bc04f80a50f92)) (q (w 0x174030807509fa 0x11141b5844900be 0x1d2402180450fb2 0x1764e58510808b) (w 0x10a202fc57d1145 0x161c31140618dfa 0x1d62bb850680df 0x271a0c7c0ff05dd))) (q (q (w 0x2145194045808a 0xf5c23f47c98516 0x101420785ee8fa3 0x1f5e17d8624880b) (w 0xa823f0c8fd06a9 0x2d0a3f1c29d154e 0x128431347e7847e 0x179c2b344a18616)) (q (w 0x18523f9c1f90fdf 0x249c50448b184da 0x14ec30e48e38faa 0x28262c58636938f) (w 0x1852507c4bb12b9 0x29f44db4a1d85ce 0x1c8c2894a2b8b46 0x29f619884e50332)))) (q (q (q (w 0x1f5447182ab0f99 0x1f560b1818a8f9b 0x141c1798175050d 0x238e2bb84e7131e) (w 0x190a553c26b0535 0xcd43234b438976 0x240a5c2c4c1168b 0x117c3ec844506fe)) (q (w 0x10c14880451436 0x27cc32240438f9a 0x1f364e6864a808b 0x87a3ecc011015d) (w 0x25b2481c3970a5e 0x55c283496d8b8e 0xdfc222415789d6 0x3c0b18a3289d7))) (q (q (w 0x2ef605587289437 0xa6a5e0c00f0165 0x2ac1464bc3834e 0x2f1e0fb8566978b) (w 0x18fa499c9330761 0x5940c54bc9862a 0x2f360b581b89797 0xa2a5e7c2ff0c49)) (q (w 0x3c5da4bd18156 0x1f261358a330f92 0xa7a5e9c00f015d 0x2f5e1358bd58186) (w 0x2f6613983430535 0x24d256ac00b15a9 0x2c3b549358086 0x2f6e0218009001a))))))))) (q (q (q (q (q (q (q (q (w 0x3437a496f92de 0x2f76021800b0012 0x2cba593c4f5164d 0x5945c74b2f8112) (w 0x2b8e1178ae2971f 0x22ea4a5c2731295 0x17445c348bb86ba 0x2ece27e8bb297bf)) (q (w 0x2682549c4f91525 0x107c54649a189da 0x2ede2738bb6951b 0x1d7a3efc77f0fbd) (w 0x117c587475f86d6 0x16be00c85ae961f 0x17825f0c6410391 0x1422efc5df00da))) (q (q (w 0x1df22f0c0430226 0x150c3e0477d84ee 0x22e13f808a8f83 0x2f82563c571158d) (w 0x29dc3114be18386 0x2b560218ad494ef 0x2b525f1c0cb08a9 0x5044734be5846e)) (q (w 0x34004871497cf 0x19625f4c0430016 0x175c32b4beb8bb2 0xd245f54bed89a2) (w 0x2fbe08f832697d7 0x1dc08c803101b1 0x6ac14d4bf1829e 0x2bae57589e897e7)))) (q (q (q (w 0x12d25fac0c108a9 0x121c23f811707ee 0xfac1274bf78646 0x2e7441544118822) (w 0x117c4024b9d905e 0x2fee22f880097f3 0x216a5fec4e50a09 0x245844bff97f6)) (q (w 0x2f9c32b4c018086 0x402601c0430cb6 0x15f44284c058112 0x302602584b4980f) (w 0x121c23f81170201 0x30360a0834c9817 0x2042607c2b5101d 0xa9c41b4c1182fa))) (q (q (w 0x2d343114c139022 0x305e1f783da982b 0x277260cc5b114f9 0x30763eb8c1b92c2) (w 0x2c6c18184dd021d 0x23d41e180eb0126 0x1b0c36d8ae50ce6 0x109410d8b37114a)) (q (w 0x17c41bb815903fe 0x17c4c885070bde 0x5bc3ac857709ce 0x1d3c35687390eaa) (w 0x1d5c39688ef11d6 0x23aa087c499130a 0x27bc4c244dd8776 0x1b543b0864c93df))))) (q (q (q (q (w 0x31c07d808e983f 0x26ac4b087d69843 0x3096097882e9847 0x309e311896112b9) (w 0x23a0fec1fd0489 0x31c0314c298282 0x30b612486089857 0x114a617c5cd0cad)) (q (w 0x3dc1774c318726 0x301609d8c049867 0x1c1a61ac5dd0cb9 0xa8a61bc27b04f2) (w 0x14dc47f4c398192 0x10541b683d891ff 0x10c5d286369877 0x12ac00e8acc974b))) (q (q (w 0x7e261ec0430952 0x15942b484fd0462 0x31062518484987f 0x1f362d387cd1285) (w 0x310e32589cd1491 0x1972345c1450d15 0x31161a282e90466 0x3012623c0850199)) (q (w 0x242423f8c49822e 0x313620c8c4b890e 0xa7c2938be70a49 0x3457e4be78086) (w 0x22e42b34afd8086 0x84c1474c4f8086 0x48c1924c51842a 0xa2c62ac21118a7)))) (q (q (q (w 0x10c1894c57968e 0x316619888888627 0x316e32c8be50545 0x13440058a9b0e19) (w 0x2262ec04309a6 0x10c62e84d309a2 0x10c0068afa98bb 0x317e109828c95f7)) (q (w 0x3186021801d0c72 0x315a03ac4e700e9 0x4742244c638156 0x142633c0ab18cb) (w 0x31a602184a70946 0x14a2635c58b0ad1 0x24006800b005e 0x14a2636c04315aa))) (q (q (w 0x14bc2e48395872a 0x10cc21a88aa98df 0xba409e8b8c9157 0x10c4644b8d85de) (w 0x22e602188b89193 0x142463c043118d 0x10c47340518086 0xce021803291cf)) (q (w 0x24c2465c0431195 0x10c4bf49318086 0xcf6021833c92ff 0x28da51ec0431479) (w 0x10c54d4a378086 0x36021800c9537 0x2a004c0430011 0x10c547400b8086)))))) (q (q (q (q (q (w 0x29160218a44951f 0x2b72548c0431521 0x10c4d74add8086 0x2b360218acc935f) (w 0x72584c0431611 0x10c5d3401d8086 0x2ec60218bb0974f 0x1122021c0431755)) (q (w 0x170c57e4bab813e 0x31c62b2856b0466 0x31c427d84fd0db9 0x170c2e2800898e3) (w 0x31d614582b098e7 0xc5c63bc1eb05d1 0x31e60818051027a 0x1152520c6af1481))) (q (q (w 0x2eac0548c0512ea 0xef434b4c7b8892 0xc6418b80508d2f 0xbbc09e810298fb) (w 0x32062ee865898ff 0xec20f9c1f30015 0x15f45354c838066 0x1a4c165854c990b)) (q (w 0xb2e3b187610d2a 0x18dc643c5950039 0x277c4cb4c898c76 0xd2461a49df8b62) (w 0x18dc256801c9917 0x321e4bf8c870c72 0x1fe2646c2c51005 0xc3a647c2c5055e)))) (q (q (q (w 0xf3c028430f862e 0x3246240847f01ee 0x111408f83f900a1 0x6bc14f4c938892) (w 0xa240538930992b 0x326618a8bc9192f 0x325a64dc0a70511 0x16e45aa46358c6a)) (q (w 0x24de49b84e096ab 0x116a64bc3430cb9 0x17746004a9b9536 0x6dc4b74c9d8bb6) (w 0x12c0c5496f8a4a 0x28ce5198c9f8162 0x328627c84f70055 0x1972651c26b17e5))) (q (q (w 0x3296600834917ca 0x116a653c66d0cb5 0x116a56ec1b715ba 0x14666368bdb0a32) (w 0x29fa636c26b1929 0x6d427c800b0bb6 0xe74004802e94ff 0x90c5234ca98736)) (q (w 0x32b61358a429957 0x3002657c6b70d19 0x3002658c5c90b96 0x14aa659c5d50ba6) (w 0x32422d4cb59942 0x51411c800a996f 0x343854cb9883e 0x8b43044cbb8012))))) (q (q (q (q (w 0x32fe0648ca0997b 0xe6c2954cc191f6 0x2dee1a58b7a9987 0x32746508cc30055) (w 0x2dee5bd82a31872 0x331665b84d10011 0xba64ec0cb1939 0x2fc1504cc78736)) (q (w 0x176c1ca4cc98696 0x341cc8a9a872b 0x32dc2698cc49537 0x14dc1c8889a998b) (w 0x332e0d582a09137 0x2be2258783015d 0x33361a4834b0019 0x1112667c2ff14f1))) (q (q (w 0x9d40314cd186d6 0x261e4c382d099a7 0x116217fc2ff179e 0x195c1a58c9d11ce) (w 0x2c2428c4cd58cb6 0x2a6c14c852a8a33 0x32a428c806709ee 0xd241a5865114fe)) (q (w 0x247c663845a8a33 0x146628c865d193a 0x9dc32e85211871 0xd2c6544521996e) (w 0x3c65b85210692 0x148428c8cd48a43 0x240db8c388a33 0x1144549452184ee)))) (q (q (q (w 0x247e0db82a316f6 0x184c13a8cc70a55 0x134429081b7123e 0x8240fd452189a6) (w 0x4fc13982f10d16 0x1dcc2b88a12923f 0x9dc13a8a888ee7 0x2a6e05e808e94ff)) (q (w 0x23ec26984d11801 0xc8c1d94b09915a 0x41608a81048767 0x30023eec0e70fb9) (w 0x6241474b7b8182 0xfdc51e801d193b 0x331e44b80ab0892 0x197266ac6130515))) (q (q (w 0x274c2424cd78ba2 0x165c31c4cd99696 0x13b45754cdb8636 0x32ee0058cba95d7) (w 0x33760a0813b05e1 0xcf4619c3131865 0x337e13685670b1a 0x1c12670c3fb0ac9)) (q (w 0x2c9c37a4ce388c2 0x2c9e5c585a70b46 0x2e2e41882af1045 0x217a672c32308fd) (w 0x339e432885d0e8e 0x221c44787471101 0x33ae263847e99d3 0x1412676c66b0c6d))))))) (q (q (q (q (q (q (w 0x33c63238cef929e 0x114a679c4f90c29 0x2d2c675841508fa 0x33ae13c86149697) (w 0x21f267ac1bf02e5 0x33de444887513be 0x208441a82a7108d 0x2114153883299f3)) (q (w 0x6644ef4cfb903e 0x208415e883499fb 0x1e44f04cff911a 0x2bd657a887e9a03) (w 0x222c5bb894f0f81 0x2a84681c87f10ee 0x13e46754cff99fe 0x20b40be88189a0b))) (q (q (w 0x5bc4eb85090f82 0x341c3b186469a0f 0x34261d084529a0f 0x20c2685c4ed0a25) (w 0x4640594d0d856e 0x1852059c0d901b6 0x2202687c52b02d6 0x1ed4282498b9316)) (q (w 0x34444c588869a23 0x40408984489317 0x344e0e488529a23 0x40268ac1c910a9) (w 0x61c0284d178226 0x346e09788509a33 0x34760e48857109a 0x347e1a583490015)))) (q (q (q (w 0x120e0a2813d0905 0x348641082c31119 0x142438b890b0c8e 0x2232691c9d7096e) (w 0x191c0d14d259a06 0x12dc28487171216 0x168417d89fc9a4f 0x215c44188890486)) (q (w 0x34a6410888f10f6 0x120c026800f0f11 0x1e2600983850646 0x34ae11c82310acd) (w 0x34b60e482b110a5 0x230a697c2c31041 0x1f140cc871711f2 0x21ec4418889108e))) (q (q (w 0x21ca698c821111e 0x2b1e40b8875158e 0x121416c82870561 0x349413c8d2302ea) (w 0x349a691c3291766 0x349469181cf02ea 0x348e5d989d70652 0x34ce31f82d90909)) (q (w 0x8b41a289351a46 0x348e0a2800b067e 0x1ed44408571110d 0x1d8c0b7898a9a6b) (w 0x262e4eb8d310c8e 0x14e46998d37896e 0xcfc5498d230a7e 0x51465c800b068a))))) (q (q (q (q (w 0x2ecc1d683a108fe 0x2d2c19483750646 0xd1c00547898f12 0x7c40b94d23868a) (w 0x3c6888cd89a73 0x34aa688c0690f12 0x34466888d3b89fa 0x211a69ec4611015)) (q (w 0x19a430d4d3f8552 0x350e09e84809a83 0x34440054d45828a 0x3414688cb4b1a8a) (w 0xdd429e8cfe9a8f 0x1440c1821699ff 0x2ee467f898b0706 0xdd46a38d25191e))) (q (q (w 0xd1411682310652 0x3dc6a2800b067e 0x2d2c4e9847f096e 0x1e2466c82d90c7e) (w 0x61c10b4cff9a22 0x35261c180511a8f 0x341e67d8d0719f1 0x20d4444807b0f89)) (q (w 0x33ba03dc7b519e2 0x220444386470ae2 0x341c29d807b111e 0x33fc6798d4913ae) (w 0x8b4118832906ea 0x12dc07b8279067e 0xb6431f89d308fe 0x3514005834519b2)))) (q (q (q (w 0x34ec6888b4b0f12 0x1ee5a58d450016 0x1e26026804f0649 0x20ca5a5c3f30c11) (w 0x1f144474acf959e 0x33c6097888499df 0x212467fc45f0ff5 0x34463da86249a0f)) (q (w 0x26264408989110d 0x185269dc6530ccd 0xa540158d4986d6 0x12141d084570112) (w 0x11fc264834f0646 0x22465a4d4b8646 0x11746924cb588ae 0x21c68b4cb5996a))) (q (q (w 0x223469f88349a9b 0x32d665a8ce69a7f 0x262e299853f1315 0x18fa6a5c07b1a95) (w 0x1ddc1c24d4f972a 0x32d23bbc00d0012 0x2b144324cb5896e 0x354e15288429aa3)) (q (w 0x35240324d558572 0x1ec24280ff05c6 0x24226abcd4b0646 0x120c1d088b51802) (w 0xb0c57e4d598646 0x131c0048afb0a7a 0x1d1c00a4d5b99ca 0x32ec00680090e12)))))) (q (q (q (q (q (w 0x356c23f84b7098e 0x3564191848306ea 0x357617186149ab7 0x1ec6ab85391ab5) (w 0x14cc27f871a9abf 0x358e3b086469ac3 0x356c1398d491ac1 0x12dc1ba898a9a93)) (q (w 0x356c6af8ce51a92 0x352c03d83291ab2 0x3fc544498b9aae 0x326a4c48519cb) (w 0x34cc4c54d57898e 0x11224c5c3231a96 0x336409e8d339a9a 0x324032498b9316))) (q (q (w 0x352e1d0837f08ae 0x30040648399005d 0x245444d5988a6 0x357e2638d5b801a) (w 0x222c4428ccf1061 0x2092667c85310fe 0x9ac1454c119822 0x274c1b480669ac3)) (q (w 0x18541b58a889acb 0x35a62d8864c9acf 0x336407f82e31acd 0xd324c5c98b00f6) (w 0x96c4df4d6780da 0x213c2b98850937f 0x35b64e689a09ad7 0x214c418825b05a1)))) (q (q (q (w 0x21342d388509adf 0x21e4557881e9ae3 0x278a6b9c881108a 0x21422b49e384e2) (w 0x105c5df4d758892 0x359423f4d778012 0x27345bb4d658e3a 0x8e454f8c3e9af3)) (q (w 0xc8c3bb84849af7 0x28bc0278c3e8eef 0x1ddc23f8a8d083e 0x1dde19184831af6) (w 0x22344458cf110ed 0x1941d08d74951b 0x262c3bb8239113e 0x34cc2404cf180f6))) (q (q (w 0x1ec6a28d5e9aeb 0x1ddc6a28d7519e2 0x223bbc07b1316 0x227c0324a819502) (w 0xb942424cf18472 0x14cc2f34d7d8ad2 0x117457d4d7f8a72 0x3439f80671afe)) (q (w 0x33c46be8655083e 0xc8c2418bbf08fe 0x120e3bb898b00f6 0x1f4439fc71d1721) (w 0x1ddc4c5807b1afb 0x360e62384569b03 0x33c41d08bab0892 0x1ddc4c5807b067e))))) (q (q (q (q (w 0x2a224c5c4831a8a 0x262c03d837f1aee 0x120c6a287771b02 0x120e189828c80f7) (w 0x1dde08b813d0201 0x1c6448986231311 0x1ddc26484869317 0x1ddc2434cf18022)) (q (w 0x1ec01180111b03 0x275c4514d858646 0x1ed26c3cd351147 0x122429588a313c2) (w 0x278611682350472 0x207c4ef81c71a4d 0x139c297853d10f2 0x2204447888b19d2))) (q (q (w 0x278625b832913c2 0x221c4c4896510f1 0x14cc69489d71b0e 0xca44f085390a7e) (w 0x5146ab84b70912 0xc8c1ba8cf11b0a 0x28bc01183a90742 0x28824b2c07b07ee)) (q (w 0x13346668639003a 0x333600980110ca6 0x115c678c2950c29 0x25942438ccd069e) (w 0x8c51780110eee 0x1ec1fb83230742 0x222c02f888492cb 0x4f44e98486999b)))) (q (q (q (w 0x34d44c54d2780d6 0x9d413b80669317 0x2114155881e9a53 0x361e2648d089b0b) (w 0x32f26c4cc05090d 0xd4c3338cbd8472 0x25941d484a51b0e 0x362e684814500f6)) (q (w 0x5bc485864719dd 0x33a431187550e9e 0xdd46c58d8d9a6a 0x259425284890652) (w 0x342425b8d8700f6 0x12946a085391b17 0x362c03d8d8712ca 0x35ec600845692cb))) (q (q (w 0x34240a28477098e 0x25964b2807b0742 0x18a6c5c08f00c5 0x9dc0474d8f8f5a) (w 0x36460a0813d00c6 0x1926c9c41f0019 0x2ddc42d4d9582e6 0x20bc340882c9b2f)) (q (w 0x2192502ca051b33 0x2a6cbc85d1b2e 0x35ac3114d9b898e 0x117c4054a05940a) (w 0x215a6cec8651ad7 0xf5c6c04d9f8392 0x9c40314d818022 0x179a6d0c6150f5a)))))))) (q (q (q (q (q (q (q (w 0x368e23b8565083e 0x159c2b583d50bcd 0x1ea6d2cd2b03de 0x9b42414da78046) (w 0x36a626484528907 0x1cee26685d70e75 0x13246d488e70cad 0x357e0058d5e9b57)) (q (w 0xd046d6c453098e 0x5040a284589b5f 0x362a6d8cdaf06aa 0x6326c5c61309fa) (w 0x32f46d84db384f2 0x369c25289650cce 0x1ec1d483a11b0e 0x36de1d48cbc9b6b))) (q (q (w 0x3f407f806506a9 0x120c103818705de 0x36326dcc26d0626 0x22b46d884b70ede) (w 0xdd41d085410652 0x361c24484a51b6a 0x363603d89651b4e 0x36d613d82791511)) (q (w 0x5146934dbb8c2a 0x36be19f8dae9a4f 0x34946dec2b91715 0x370623b84529b7f) (w 0x31a46d88239153e 0xca46d78db91b7e 0xe8429b84a518d2 0x3634221896506ea)))) (q (q (q (w 0x1ec6d38d8707ee 0x13342e68420953f 0x10861a28347001a 0x51426389e10019) (w 0x227c2e1800c93c3 0xdd40a289e11a56 0xea4210807b06d6 0x259454f836906ce)) (q (w 0x11746cb4d8d97ee 0x275c28487171216 0x21dc60c88429b2f 0x365c446887f103a) (w 0x8b419f821702ea 0x10846d883290462 0xd9c1b48375062e 0x14f429783a9153e))) (q (q (w 0x36344b2807b1196 0x30660f7856a8843 0x1ec6c688cb0842 0x2a7c1b5836912ca) (w 0x199c6db83548843 0x349c6d4836b0e36 0x12944b28a9f06ce 0x121a6c6c07b0842)) (q (w 0x30646c64d5d9aba 0x259403d842118d2 0x108654f836b06d2 0x36361a284cd0019) (w 0x139c66649e193c2 0x27845fb4ccd90fe 0xea41b5836706ea 0x259454f8d2700f6))))) (q (q (q (q (w 0xc5c335863893c3 0x25944f08da91196 0x1ec2108a9f06ce 0x121c0a28d928843) (w 0x15ac695889f05ca 0x10824f0c36b06d2 0x259454f89e106fe 0xcfc1398b588843)) (q (w 0x8c41168216953f 0x364e1368db296b3 0x34d46d788a319f5 0x120c0c386e09b2f) (w 0x275c59f4da784da 0x14cc6d38d969b5f 0x110c2528c690a7e 0x12241ba83a1070a))) (q (q (w 0xfdc210853912ca 0xb043824d9780f6 0x246008afd01aa 0xd141a3873b029e) (w 0x107c4ab80668e0b 0x37042b482391afe 0x7bc3828da509fa 0xeb41d4853f0a66)) (q (w 0xe14253844318d2 0x108429c89650742 0x1c166cb807b07ee 0x34da39dcd8d1ab9) (w 0x3dc0918487153e 0x255e19488cb00a2 0xd545ac8d930c29 0x35ca54fc71b062e)))) (q (q (q (w 0x275c451898b0e42 0x1c6c54f8d311a6a 0x4c39d89570912 0xdd429c853f0a66) (w 0xda4210807b07ee 0x1c144f08d2706d6 0x16c443e407b92ca 0x168c439442190ea)) (q (w 0x2172210c4210b4e 0x1cee43f870588ba 0x35d4451c06b13a5 0x24080495788fe) (w 0x2786252802292cb 0x214c42183371a49 0x34c6197884e953f 0x3496429832f1a49))) (q (q (w 0x213c60884e70a11 0x33bc45089849a6f 0x2182677c883111e 0x35ce4038d5d88be) (w 0x223254fc2b3153d 0x115a54fca9f1a7a 0x12140268d8d980a 0x8c6cbc3850646)) (q (w 0x300434e8a889b4b 0x131c26584570efa 0x301404380d89b4f 0xc8c026848512ea) (w 0xdd454f8023070a 0x364137802a9b63 0x2ee40558c570e9a 0x369c54f8db11a5a)))))) (q (q (q (q (q (w 0xeb41d0852f0a7a 0x34246c3807b06ea 0x1ec44a787b88e9b 0x21fc44588430aee) (w 0xa3c550494f90a6 0x11fc4ab8322851f 0x185428d82a2953f 0x315e0438ac88a37)) (q (w 0x2b246d8c13f1a99 0xe846c64db399b2 0xe141918485009a 0x1d344f08a9f1b66) (w 0x2a7e0be880e8e9b 0x30026c6c3371071 0xa7414d802b0362 0x1b7415e870c9b67))) (q (q (w 0x9d413b8db78e0e 0x2a43c54db984d6 0x36fe02683850892 0x18a6e0cd4d0519) (w 0x17840438dc395ae 0x2c126e2c4811aea 0x2457e8afb057a 0x11fc6d884849b8f)) (q (w 0x32427e802a9b93 0x1c326e5c4570c2a 0x14456b86dd0586 0x1926e6c0ad014a) (w 0x7e602881f90146 0x7cc0fc81e91b8d 0x2bea0fcc5671b9a 0x214a6e7cafd0586)))) (q (q (q (w 0x37346e8c1c91542 0xe846dc8dca9ba7 0x92411d4db98e9a 0x36fc6e381bd00a2) (w 0x37340fc84fd0ac6 0xe0c2248dc907aa 0x36e41d0807b1b2e 0x373a0fcc74d0a5e)) (q (w 0x31ce2e28c730b86 0x34020fcc74d03f2 0x36e60348385009e 0x36e41c18dd30891) (w 0x7e43a683a91b0e 0x15746d08dd09b73 0x7e46dc8b191b7f 0x1420fccd870e9a))) (q (q (w 0x36e607880fb1b86 0x50c0478dc31a01 0xf3c0348db90902 0x37242244dc39632) (w 0x7e629e81f89b9b 0x184c1ea828d1b8d 0x92410785670ad2 0x31cc3048205041a)) (q (w 0x3146964c738cce 0x159c3098d8b051a 0x18c102820d041e 0x199c6dc8ad70c12) (w 0x7b42b540c598e6 0x9c40474d2d89fa 0x3ec24381431ba2 0x3146df8d2d00c6))))) (q (q (q (q (w 0x31a429e83a918e6 0x7e41fb80230886 0x159a062cd870e9a 0x2a220fcc4fd03e6) (w 0x36fe22b8c73810a 0x20da6cbc9e11b2d 0x2b5c6df4dc78662 0x2b2400e811f063e)) (q (w 0x18fc2fb8d970706 0xe8406289e11412 0x31d44a740c58e9a 0x3c28d818b1aa2) (w 0x12dc4ba8c0513ee 0x11fc2428dc91632 0xe14191804d009e 0x146e2a083750046))) (q (q (w 0x274a3a6c2090519 0x36c4224494f8832 0x33ca4abc95719b2 0x2f41594c7584de) (w 0x31d422b8a890192 0x17a159cccd0a82 0x3454427885109ce 0x255c24482b30392)) (q (w 0xdd41d08d870a36 0x25d2159c0c500f6 0x11fc28dc48512e6 0xe14191804d0a6e) (w 0x365e09788409a2b 0x295a68ac9571a29 0x275c210898b0ec2 0x122467783a10a6e)))) (q (q (q (w 0xdd41598d871a2a 0x253c23f42b3818a 0x22845e7498b8cba 0x14ac0f48ae294af) (w 0x132c6008cb30ace 0x13d453d845311f6 0xacc06285410742 0x334e13b8cd2979f)) (q (w 0x159a68ac0fb00c5 0x179a6e7c5d903d2 0x35d46e28dd180d2 0x371623f83d50892) (w 0x1fca6e9c4611011 0x372c64747f38016 0x375413a8d829bab 0x36fa3f9c7f300ca))) (q (q (w 0x28c3f94d8389fa 0x1fce6c180510152 0x2f740058b791975 0x73a5bcc00917d2) (w 0x159c11b8dbf0306 0x360c3f9824703d2 0x323a123c4c716f2 0x352c309808f017a)) (q (w 0x7a4696856b00ca 0x1124634847708f2 0x36941c183ad048e 0x14dc2638b790742) (w 0x21343d8883c848f 0x21043d888508fe7 0x2a323d8c7f30b4e 0x14dc6848d87048e))))))) (q (q (q (q (q (q (w 0x132c06282b3179e 0xafc3fc42479a12 0x8cc2b542b38552 0x1d1c42042bf8aca) (w 0x361c33547f3907e 0x91c4f080c50c6e 0x2f6c549876a818b 0x1dae1308842848f)) (q (w 0x142549ccaf0301 0x2f3e00480f51b9e 0x204a657c0f100a1 0x179a65dc7fd0582) (w 0x352e2b38be51b2a 0x352a6c1c2b91069 0xf545b841f383e6 0x3656054844896e3))) (q (q (w 0x21323d8c7b10c85 0x2b7c42b4da5865e 0x3756044802a95bf 0x375e427808b1059) (w 0x22e428808b105d 0x17c26eccc050901 0x16c46d24ddb8ae6 0x216a698c6471a62)) (q (w 0x2acc3e44da588ba 0x29fc30a4ddd84d6 0xbec18388249bbf 0x24644b089aa9bc3) (w 0x306e60d891892c3 0x378e2428b1913ed 0x1d2a6f2c32b1079 0x358430a8de782ce)))) (q (q (q (w 0xad44154de984d6 0x157430a4deb902e 0x37be60988249bdb 0x20846f8c2ab108d) (w 0xafc5b889fa9be7 0x20fc155881893f7 0x37de0358d4c9beb 0x37e66e48cd913a6)) (q (w 0x37ee6c38d410189 0x21146fec5a714f9 0x37fe43c8887103e 0x194033806316f1) (w 0x31429c8dfa9c03 0x20942d187729bf7 0x7246eb808b1022 0x37246f38cd49baf))) (q (q (w 0xfb46f1853f0c2a 0x31431f831d003a 0x304a6f1cdfb13c2 0x37146d386bd0392) (w 0xe144ab853f0a66 0x19946f18a3b0742 0x37ec4f086370c7e 0x31603d80c51b0e)) (q (w 0x179e2b282bf0bcd 0x31624abcd390015 0xcc442149e1948e 0x2062681cd031827) (w 0x380269cc87f0586 0x32d26e2c02b1212 0xbcc21087f313c2 0xba411e8d511b66))))) (q (q (q (q (w 0x2de40f881a50476 0x2c6425b84c719d2 0x36a42ef847f090a 0x15046e28bb31a6a) (w 0xc8c5df826d06ea 0x3145e483a100f6 0x1fce5c4870c834b 0x278644582c3103d)) (q (w 0x27844cec99d0f81 0x7c417482f30e76 0x11fc58c84c70016 0x69429e87f31766) (w 0xc8c5df826d06ea 0x6960628bc900f6 0x6943f9826d19e5 0x6960628323177e))) (q (q (w 0xa1a39dc49910b9 0x1fce13682e902ca 0x21e44438abb1101 0x1d5c39a8d11103e) (w 0x34d428286830e32 0x1fcc17989e193ae 0x14fc2998dc51766 0xdd41d081a50a72)) (q (w 0x1ec1918bbf1792 0x9440e741a5818a 0x69601181a484a3 0x14417481eb1449) (w 0x2941c1826d0626 0x1ec5dc8449015a 0x13fa3f9c0c5034a 0xba430a81eb03de)))) (q (q (q (w 0x9b41c1831300a2 0x1124062807b015a 0x1fce3f98533034a 0x31a41898a650905) (w 0x6943f983f70886 0x696062807b04da 0x20f23f9c1f705e1 0x31644204a258662)) (q (w 0x15cc50a8a7894cb 0x1c243a3870a942b 0x6cc0054b89802a 0x262a0d9c4f912ae) (w 0x12dc5c449578992 0x14aa5c4c3751aca 0x247262cc41b083e 0x2e2248ec9b30b46))) (q (q (w 0x336407f89571a0a 0x255e29780c500f6 0x2e2603d85d114a5 0x18fa65ac27b0c29) (w 0x3146488db3862e 0x31465a8a889bc7 0xbc26f3c95709ea 0x9e40fb800b01fa)) (q (w 0x255c53d876f1bce 0x1cc24abc0c500f6 0xac01682a90542 0x379e198883e94f7) (w 0x12041f680f700a1 0x29ec3834dfb88fe 0x2b2c5df8e038e1a 0x3140d2807b1aca)))))) (q (q (q (q (q (w 0x21fc4ce888a9c0b 0x18540b681ce9c0f 0x83c2a08183075a 0x9e46fd81eb05d2) (w 0x382e21086429c13 0x1d3c0b7890b0f8a 0x7c46cd47c58eaa 0x34441798d9b85d2)) (q (w 0x9e41ba8ce90f8a 0x2b2c58c8ced096e 0x255c7028d871c12 0x381a676c0c500f6) (w 0x223a6c3c2f31542 0x2062702c883133a 0x20c2704c8170b62 0x38365508b25964a))) (q (q (w 0x33b6676853d034a 0x13f45228a950015 0x1c7446d82111b6e 0x364c2fc8216952b) (w 0x150454a82e912b2 0x11fc1ea895700f6 0x32440f7848101fa 0x17e60d28ced018a)) (q (w 0x36a46a584fd1c01 0x3f438e88db0422 0x29ec3864a9583de 0x2a541748279186e) (w 0x7bc1d085f90a7a 0x12046488de307aa 0x69403d871d08fe 0x17e66768957018a)))) (q (q (q (w 0x9ec07f8b5b1aed 0x50c0474a7b899e 0x1fce13c87f2952b 0x30de24282df0ad5) (w 0x9ec13982b10e19 0x1c3415e87069a97 0xaf65df8b1918e2 0x9ec16d80650fdd)) (q (w 0x380c54a8d7685b7 0x7bc0fa8051023e 0x1fcc5b882db05e2 0x11223f7cc3708fa) (w 0xaf615e83231b7e 0xaf254aca7b1b6d 0xe8467680c5034a 0x297e13c8a5e857b))) (q (q (w 0x1ec52f853d0579 0x35da15ecced018a 0x14408f8db71b86 0xbc40f781f50ac2) (w 0x2a5461b847d1a96 0x158661b83ed18fa 0x285e309847d142d 0xac15182a90e61)) (q (w 0x2efc3868707005a 0x158454ac613142e 0x2ecc23e87f28ac3 0x6941d4856098e3) (w 0x31467685f918e2 0xaf629e82bd00f6 0x18fc175827b1b89 0x3142fc8c7108fa))))) (q (q (q (q (w 0x255c15e83a100f6 0x18f46e2456199da 0x2efc2f385650c9e 0x17e46388b710ac2) (w 0xe8403d80c519da 0x37122b0c957057a 0x158450b863f177e 0x31467685f918e2)) (q (w 0x255c15e83a100f6 0x1fbc53d8dc48ac3 0x30dc1f68c7d18e2 0xaf41d08561152a) (w 0x69403d85f918e2 0xaf66768957018a 0x9ec70045618a72 0x17e623e82eb0a66))) (q (q (w 0x13d431eca1d0ad5 0x17e45df84851c02 0x1ec0628a5f057a 0xa9c36e45f98ac2) (w 0xbac49f853f175e 0xb9c2b5447d88fa 0xa9c12886dc85cf 0xa8c01081ef0e62)) (q (w 0x121431e861305d2 0xac032802908fa 0x17e453d8707005a 0x31452f82bd034a) (w 0x18fc39f856100f6 0x86062807b14be 0x285c29982db0c29 0x31463882bd082e)))) (q (q (q (w 0x13d4700425180f6 0x9445df8c3705b7 0x94603d80c518e2 0x13942be8af70a09) (w 0x29ec37a80150e2a 0xbcc1ba82511712 0x31463885610042 0xfb46a4425180f6)) (q (w 0x94418c831700a2 0x84062807b18e2 0x35fc16d856684a3 0xb6e29c83d500ca) (w 0xb6c27e81b303e5 0x6ce29c83d5018a 0x8440d98ded0cb9 0x378c46d80fd05be))) (q (q (w 0x1c7423f84811922 0x31403d802104a2 0x33f43984021857a 0x1c2c37a86dd0e36) (w 0x14ec5df84ff0e12 0x9e46cd41b38a5a 0x2c6425b81b303e7 0x14cc70042519596)) (q (w 0x7cc16dcacb177e 0x13245658b1904a2 0x37ec13c8c7683e7 0x1ec31f81f31aca) (w 0x7ce01082bd018a 0x2b2c25b81b305b5 0x1c6c67a41b38992 0x244c688898884a3)))))))))) (q (q (q (q (q (w 0x190c3b1876102de 0xb6e4eb8e050842 0x33cc25b83750ac2 0x121416e82f30366) (w 0xaf40f980211596 0x198c518447d818a 0x33ec59f8d108a5b 0xbcc1ba853f0536)) (q (w 0x5b429689d71a6a 0x11f4266800b0c2a 0x69403d81b319e6 0x121416e8b19057a) (w 0x3140f980211596 0x8ec29f81508367 0x5b42ef84c70016 0x199430a8a8919e6))) (q (q (w 0x6cc18b86370cbe 0x121458c82dd05be 0x31403d8acb177e 0x6ce0f98021057a) (w 0xa6c67d8daf1a21 0x34d429f825102da 0xc5c108853900da 0x236c4e982df19e6)) (q (w 0x11fc2408d651bf6 0x840f982f30366 0x3140d2807b06ea 0xafc0064021857a) (w 0x1420d2cb1916e2 0x6ce0f382331696 0x18220f9c95d107d 0x340a128c413083e)))) (q (q (q (w 0x81455082e904e6 0x92410b42bd84a2 0x63415e800d03ce 0x1446a88d870026) (w 0xdd41be837f0a7a 0xdac0d280f700f6 0x841b484851632 0x814128800c857b)) (q (w 0x14418982e903ce 0x1ec15e826d06fa 0xda42428b1901ee 0x2f3462c42bd8042) (w 0x94410282e904e6 0x6cc10b42df801a 0x11f61b582df0492 0x4c00681b918b1))) (q (q (w 0x1824115852a8a77 0x1c6c29d85618b96 0xd9c23e805107e6 0x11f6009818d06d6) (w 0x14410783a90c11 0x11f4263800d0b96 0x121407b853100f6 0xaf401083691632)) (q (w 0x3dc03d847d1506 0x841b484851632 0x7ea23ec2bd0a62 0x6ca16fc01305be) (w 0xdac17482df0452 0x3403c82508367 0x14ee157889485bf 0xc441f9856105bd))))) (q (q (q (q (w 0x11f413681b30626 0xd9c03d82bd0a62 0x69424280f71632 0x6ce010836906d6) (w 0x27c215ec1e71aad 0x6ac11d42df8932 0x6ce33381b288fb 0x1d8c705871b1a7d)) (q (w 0x15864eb8d35167a 0x158413682bd05d1 0xdf416d805105e6 0x2c6425b807b06ea) (w 0xdac0d2848501ee 0xaf60d9802106d2 0x191c0f989b314c9 0x15cc2d182de83e7))) (q (q (w 0x222c43f8861110a 0x1ee216dc4b70562 0xb7e43f88850da2 0x185216dc71b05b5) (w 0xc4c174456185ba 0x14dc69082db04da 0xdac03d805103ce 0xdfc1be84c7001a)) (q (w 0x3dc58c81b3057a 0xda41b581a5090a 0xb7a0d9c4c90042 0xaf643f88850ae2) (w 0x6cc1b585610c7d 0x6ce0108369090a 0x381216dcd310c85 0xb7e42b888f05f6)))) (q (w 0x62c147c28f1a49 0xdd4297853d05be 0x2c645ca8dc90026 0x121400889750096) (w 0x6cc1b4836b034a 0x2df8042 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(14,139101912670389),(15,1724210330074572507794143667339268),(16,8707912662465063198914),(17,121510263562434),(20,106663500726409),(21,106663500767378),(22,106663836401810),(23,109414427410578),(25,11275534473),(32,15089778950057228369924),(33,130306960498860),(34,4686036005154961473596),(35,1144034165945254038),(36,1004406083547381919),(40,13691617436),(45,14942214005766452543494),(46,1896075923175522374),(47,563012082405703748),(48,1765472632016846924),(49,106663500832914),(50,106664373272722),(51,113812473921682),(55,208915598639181),(58,195721459228708),(59,10805821592),(60,97318457409704),(61,1062977619862528191),(65,127242468005662085500534803),(69,8855274923878597517424),(72,999891479877189656),(75,10182836931263069331474),(76,10182981046451145187346),(87,959374484850278546),(88,954848893111279762),(89,7822230219308483625096),(98,8707912661913830965434),(102,819742003801809042),(105,761196308224721044),(130,981888635099136155),(135,2535581008154745324392071835992068),(148,210015244001311),(149,1148547112294277310),(151,69827377897575),(152,130869688240410236721250326),(154,85772175835272),(166,1585318752055590937),(167,10805821596),(168,131953275011240),(169,10805805208),(171,195720317820963),(176,130869835760325128897200163),(183,3449189),(189,1603350193733214249),(192,10773132750418941878306),(197,94569275629730),(198,98967322140834),(199,8080520683831013228691),(200,98967590600869),(208,10846928735012546469922),(209,139652204839033),(210,71335294344912241560207555),(217,614089594706093041497805463739),(220,819750800968704162),(221,1035923583082487970),(222,1035927981128999074),(223,1035927981531660455),(224,1035927981531652258),(228,139650057699387),(249,115461787800179096280883294),(252,8781713157804248031390),(254,11216124826914795118632),(271,1085496718383702214),(274,14295793757),(290,11216124826914795126824),(291,589329282504779927391449628818),(295,131955422773452),(296,9445818463006825767088),(297,131953275027624),(298,819753549076562071),(327,2832537686050059967635098300870160011154677828),(329,11363577187812560371741),(344,100067639099513),(345,100065759666229),(350,74962256307174529263452228),(351,1062978719843958959),(355,227056332455986),(357,948295319537619351837998555195),(365,14094366441083222614110),(367,42208100647482305159735770743364608197),(371,71335294344902343807885467),(383,37782916638932699019886618),(390,8117526766917053014168),(391,9335110951675620638893),(393,112162871140533),(400,202317723713553),(401,14228742341),(412,21103076649220553042591711637287256068),(413,4685954936513512489010),(414,132507057873052),(423,139650796044470),(424,1564831),(445,1459212463857246274),(450,116561924366530),(453,179225630400578),(454,1017933926202114243),(458,1148545463832141990),(473,8560244127685068505224),(498,7343049350197241128486661276581930),(514,1657386792527847503),(515,210015244394575),(520,16107839691),(528,1080992568865448047),(532,1513271052884099148),(535,1085496718316355754),(543,100617259835431),(574,71938096854073946102120617),(577,918837140468826260),(587,14499559723433250127876),(589,119860995498074),(591,208915598368797),(592,208915598581789),(619,14094136728910964834343),(622,1630414673927848043),(628,1751954682080706564),(629,14765695171),(632,1896074272699867186),(646,23891640325),(652,140203236507831),(653,579425459848424579032898027676),(656,77077802691065817855353007),(662,1148554810351902895),(666,16711999657),(669,12215189625),(685,8744815157811736830106),(705,14351918195407746891782),(706,76170997623371307947630762),(727,210470662604424519479910858758),(751,1144046262788374758),(752,112161730027669),(755,628946084214071732561583390922),(761,486442641329258546),(769,116560313131060),(774,4685968447310783823923),(776,235302065684530),(783,17181909161),(794,76473450488743443173884057),(804,1720444884026638395),(823,14351864145614343290884),(824,1711436585461702741),(825,14499438098204019703812),(826,1769969080590188548),(827,14647012050793696116740),(828,14942159955973048942596),(829,14794631044877875544068),(830,15089787958356128956422),(831,4612194985665668808784),(832,1711436585461702748),(833,3481957),(834,3547457),(835,70730351788226115544768659),(836,14315015698961427202052),(837,1004406083547447455),(838,14610163604140780027908),(839,233103042428978),(840,14942204997467551956996),(841,231453774987314),(842,3416427),(843,145655974592827369775372087065332959723524),(844,14610172612439680614406),(845,3514715),(846,104465886994595),(847,3547451),(849,3252501),(851,3186971),(852,3219739),(854,3383643),(855,3416379),(856,3416411),(858,3219749),(859,3252517),(860,179225630400581),(861,3350821),(862,100067639099444),(864,3186987),(865,3219755),(871,3449141),(873,3383611),(874,229254751731762),(877,3219787),(878,873790697559441448),(880,1053968769662468258),(881,3252569),(883,231452701007907),(885,3187015),(887,3252551),(889,3187019),(890,1035934577795940454),(897,3449173),(898,128657088520298),(902,1116999371088609400),(905,3514721),(908,3416421),(909,15168135351),(910,999920078253678739),(911,3023207),(913,197370860912702),(914,1044962120432017571),(915,3383659),(916,92919471218836),(918,3481963),(924,3481969),(925,1053958869426716765),(926,227055728476210),(928,8892375605648234561704),(929,1071985919098699949),(930,8670987648569087393987),(931,572019282264440900),(932,2040039),(933,815249400364548244),(934,6678523090535762395284),(936,586854307718535750471763902618),(937,130306423758996),(942,38387564232380473602957353),(943,76171182144862936817508547),(949,1116992771199557683),(951,1062978720179380399),(953,508967238213476393),(955,995400533492850834),(956,8781713157805590323373),(957,114854963468408778415644764),(958,12752183443),(960,15168086163),(961,14295793821),(962,1135026967160651972),(964,138552223965370),(965,12215189656),(967,846776247292067988),(968,17613853160288775911932482322849480708),(969,12617949347),(971,1071984270166769859),(973,959381083128357000),(975,15772180658),(977,9482711950605160300746),(980,15168086179),(982,15772065955),(984,115461271246282647860666462),(986,131957099831405),(988,195720318378052),(990,1720477324451766366),(992,1603407919570575428),(994,943387085580496422571342544964),(996,69521056871586679282237592),(998,4685981958111276548134),(1000,1058467972988494019),(1002,94569275646117),(1003,208915598770235),(1004,878300893853974677),(1006,15121510078609214046209153087049875460),(1007,569483248557709473859642834972),(1008,76773837017012310849601686),(1009,8486358058452586397846),(1011,2292105426830165765949484571869188),(1013,1657386792527724585),(1017,1058450378587398298),(1096,1148557009912447198),(1097,12215287929),(1098,100066833408054),(1099,117111143178393),(1100,117111143178387),(1101,1040438728588681385),(1102,13289054361),(1103,1071986469458452675),(1104,3121509),(1105,128656485163167),(1106,14462598659850004201478),(1107,1071983720075411625),(1108,1582191371073917402547305542893572),(1109,2089298664070889265111775794298884),(1110,1892574),(1111,196271215050805),(1112,15168135349),(1113,14093884491596361588791),(1114,1148538865957069002),(1115,1148547112361484495),(1116,139104127639708),(1117,178126521458757),(1118,124807321936022),(1119,8670992153819391287450),(1120,1062978719374139562),(1121,1612350796187099174),(1122,14499483139698522718212),(1123,8781708649255677542556),(1124,1139541013624758459),(1125,139103053766828),(1126,15772475570),(1127,66499000599488435621978266),(1128,140203705983135),(1129,3481959),(1130,1148557009375576286),(1131,1148557009375445199),(1132,7010609527555657932954),(1133,8191345281054270775475),(1134,140754468577483),(1135,1067474072664383642),(1136,1630363545428901930),(1137,14021128877004351840363),(1138,1148554810352320734),(1139,131404995747998),(1140,3121515),(1141,1630371791967707210),(1142,1139515171880214682),(1143,1630365194897940522),(1144,1071985917487964323),(1145,2711877),(1146,1342104578082299938),(1147,195720318345252),(1148,3383655),(1149,1892502),(1150,100617462005910),(1151,127008760996006),(1152,995415378645057725),(1153,16175161575),(1154,1067457028019355804),(1155,208915598630972),(1156,140202431004822),(1157,3383679),(1158,1058467972921188506),(1159,210015244476475),(1160,210021687222334),(1161,3416445),(1162,127008492773526),(1163,129207314800794),(1164,208915598639163),(1165,104465887043734),(1166,4685981960860928294960),(1167,579423343010606505986220114079),(1168,1603350194404778020),(1169,210015244378174),(1170,1144036913717887150),(1171,2039977),(1172,14765695181),(1173,13208440772759499882534),(1174,17114800369),(1175,38387564232380472663433271),(1176,139104396091548),(1177,108206535583824275447799906),(1178,113262516822174),(1179,4685968442364458041376),(1180,130857454854370),(1181,140754603008207),(1182,1695894),(1183,1148521271623344282),(1184,8781695141208057634985),(1185,1612358493171146790),(1186,196819494158374),(1187,196819964190790),(1188,1612358493171146822),(1189,1148521271623344298),(1190,1144036913717919911),(1191,131407344656581),(1192,1720444883556876367),(1193,8080529691030267969683),(1194,195729781760005),(1196,71939794188723605458084010),(1197,208915598811195),(1198,210015244501047),(1199,1148554810352296158),(1200,572025879535517755),(1201,210564866211932),(1202,7600896323567142273179),(1203,210015244632119),(1204,1085495069049110735),(1205,14899863702),(1206,1148550411634622630),(1207,8781695141208057634974),(1208,76472749431393404698706078),(1209,128658296758419),(1211,9445872496305608679618),(1212,8560329682332281020552),(1213,109411956125732189210689610),(1214,1117025214779031651),(1215,1153060609002741948),(1216,470968576149796767899684002923542193684484),(1217,208915598639157),(1218,208915598762076),(1219,14056698240332883968026),(1221,77077655076579184211435710),(1222,99517749035069),(1223,208915598762044),(1224,195720251088973),(1225,208915598770261),(1226,120960977551455),(1227,1612358492768493606),(1228,103366375415972),(1229,14056842373115293614154),(1230,1035896640953155644),(1231,209464213651492),(1232,1612358492768493638),(1233,210563725279268),(1234,1148557009375559900),(1235,1148557009375559868),(1236,70730351788226115544826010),(1237,210015244632123),(1238,9408681751339450286230),(1239,1153060607727730907),(1240,8781690634857772146851),(1241,1720444884228071518),(1242,1612420071593664610),(1243,1657386792662171689),(1244,11946778787),(1245,12175256455500821782597),(1246,128658297348243),(1247,1414164371814653978),(1248,1612349146650828835),(1249,9408974521053518610654),(1250,100616052613256),(1251,16712081577),(1252,1071986469458731210),(1253,3449191),(1254,3137895),(1255,13208364209366475661353),(1256,16980582641),(1257,128656686538949),(1258,1603340847884443689),(1259,15705358435),(1260,72241988714110318246510746),(1261,195728975347780),(1262,210015244501051),(1263,572015983461122086),(1264,76171182126845786508001340),(1265,959370086870974611),(1266,17114833145),(1267,140754602614943),(1268,1612350796187099206),(1269,102266795630643),(1270,17047716089),(1271,4686036005155968368732),(1272,4686036005156035477596),(1273,210564866080828),(1274,77077802650513079706960030),(1275,837767947586076827),(1276,855787295844245658),(1277,5152326321881675633144492078096586),(1278,563012083210747952),(1279,131957302050973),(1280,3121511),(1281,3023205),(1282,114856808354489731648561244),(1283,14899732639),(1284,1153060609002922204),(1285,4685981958111276613694),(1286,71335294326897291684176051),(1287,210015244476471),(1288,1017930627331702979),(1289,1607847196761096233),(1290,37783101322572609528234026),(1292,8781695141208057520291),(1293,7822234736653147332760),(1295,4685981958111276711986),(1296,8338766090915047293074),(1297,210019539738734),(1298,1035927978377003071),(1299,1657393389933281360),(1300,70730351788226115544473747),(1301,4685981960860928032809),(1302,15168102581),(1303,124808798503109),(1304,1153061708514156719),(1305,524941287118136382576026362002),(1306,1144036913717919918),(1307,128105386811541),(1308,15637594249),(1309,112712626946228),(1310,139103053717676),(1311,111230030598389572188110872),(1312,15385156547615750807578),(1313,1040435979809603753),(1314,71939757254703061325463715),(1315,4612194985665668546608),(1316,196819964190758),(1317,8670987641972017627331),(1318,116558434082900),(1319,74772227088453),(1320,61151749790208627556679726986943062114),(1321,140203706245310),(1322,1818819),(1323,1607853793696243765),(1324,8634031058344133632084),(1325,1139515171880214698),(1326,210021687222382),(1327,1058450378654703779),(1328,1720444883825385566),(1329,1720444883825385563),(1330,1144046258962169919),(1331,210564866211900),(1332,1044949475913965721),(1333,208915598770267),(1334,92919471218838),(1335,855787295844130979),(1336,1053958868621434964),(1337,8670825501939333480623),(1338,1458275),(1339,1711487719396319340),(1340,1711436585461702716),(1342,572017632728244265),(1343,13020618931),(1344,71032583247640517277892755),(1345,1135019818724262044),(1346,1135028616360861876),(1347,1040435980078080169),(1348,13020446866),(1349,71939757146614470708412578),(1350,9372081032906099441784),(1351,8892402629447102578844),(1352,72846562340430663319314588),(1353,1541591888941272553707278082113540),(1355,124805442617490),(1356,127558315794568),(1357,801725406336155795),(1358,1117012562744901725),(1359,819747494782476325),(1360,12080971897),(1361,210563054059570),(1362,38387010757986372278476850),(1363,104465887043750),(1364,37726237701609613682603340368872850858710633857028),(1365,12212086874558538317828),(1366,15121652085187000624538223610226065412),(1367,13208440772759499759657),(1368,2679109),(1369,104465887019161),(1370,1144041864204927194),(1371,1062180362358285082164988190740),(1372,14899667097),(1373,13577312604388932247593),(1374,15503646873),(1375,1342130966160039973),(1376,14647124667723489001476),(1377,14351949740946371952644),(1378,139654620758101),(1379,72544183289024528348135492),(1380,139102919499924),(1381,128657827389637),(1382,1153060608599883932),(1383,138550546071676),(1384,1603340845535633449),(1385,202317723713613),(1386,113261375971486),(1387,1071986469458256035),(1388,1117014763647205430),(1389,136355146301539),(1390,8523395661787611512982),(1391,1144016572148334655),(1392,810733705035440277),(1393,102266125508775),(1394,14499523693536048365572),(1395,138548666662997),(1396,132507124949218),(1397,4169446102448839639090),(1398,12765570287955625025562),(1399,100615582810248),(1400,1603402427918024802),(1401,990909028762050713),(1402,9150639029325103300719),(1404,1116958684661334040),(1405,9150512897751291936888),(1406,7600842277073078861864),(1407,8855473099851636269140),(1408,8892389116999288766630),(1409,995381839580528776),(1410,927840490963058740),(1411,208915598368813),(1412,17114652846),(1413,98966248038452),(1414,1117014765660471320),(1415,136354341511253),(1416,116559507824680),(1417,98966449619093),(1418,1044943978355826841),(1419,1071986469458690123),(1420,120960977551519),(1421,12765570287405265018909),(1422,990909028090732696),(1423,15772041379),(1424,15772082339),(1425,1144036915529965726),(1426,136351522816120),(1427,7158066364011812626543),(1428,15168102547),(1429,8191345281055881330840),(1430,215509514117186),(1431,100065961246871),(1432,86871687479432),(1433,100066832850984),(1434,1342104577746755623),(1435,279798931323641768027426439172),(1436,2040049),(1437,855786745484386458),(1439,209464213651524),(1440,990912328102273181),(1441,210015244632155),(1442,210015244501023),(1443,959370086871089305),(1444,208915598639149),(1446,209463542431794),(1447,8855310942778535420013),(1448,9335137999664885547210),(1449,7748737179928536990979777603788882),(1450,117572721930475793989894150),(1451,230905831194677),(1452,8707723493685574607012),(1453,9408897926320587399322),(1454,1144045709810909342),(1455,8781708649256550097071),(1456,8670825501388973662362),(1457,9408686257138100986026),(1458,1878054926387961875),(1459,855784546460942375),(1460,1035932928931324066),(1461,1148550411768807614),(1462,131954214576300),(1463,999907981746692263),(1465,1148557009375445182),(1466,1153061708312830135),(1467,1720444883825385534),(1468,628949711139081997844359790750),(1469,113261375856791),(1470,25502392365),(1471,1148557009375576254),(1472,1153061708111863998),(1473,104465887019167),(1474,25636626463),(1475,1071985919434211494),(1477,136351657132084),(1478,66801195160903945496641682),(1479,102266259726501),(1480,122058811130002),(1481,76774833253793276697493650),(1482,851282594758877330),(1483,131954080358574),(1484,981897982089142466),(1485,995399983804268701),(1486,8855491124149307170868),(1487,8043739782374401204373),(1488,13020602547),(1489,927841590474686518),(1490,1153060608600146101),(1491,1153060609002799291),(1492,959370087273767065),(1493,120960574496915),(1494,3137883),(1495,873801144262352950),(1496,112162736873636),(1497,1062978718233223331),(1498,8486326530506013032598),(1499,1630365194897940554),(1500,120960574726297),(1501,1661896989560627285),(1502,959366237774938265),(1503,990912328102273171),(1504,954862087989067925),(1505,855784546461098147),(1506,7859159751647963676825),(1507,8781713157805590405283),(1508,1139540462862295221),(1509,94569476980901),(1511,42373929596210786096567615317511200915),(1512,959366238378950809),(1513,810737553594581141),(1514,100617260679321),(1515,100617462005913),(1516,140200283398310),(1517,8781690634858308944030),(1518,1035941175671111782),(1519,1148547113099509926),(1520,98964569808937),(1521,14899667103),(1522,131405465313438),(1523,70126220951329077374369958),(1524,1135020367473262716),(1525,1153061708111470767),(1526,140754603040975),(1527,1135011022027194517),(1528,92919538368662),(1529,855784546461147305),(1530,14899470489),(1531,1135029166586626245),(1532,131951596798037),(1533,126454038577237),(1534,195720318345284),(1535,126458065518694),(1536,113261375897751),(1537,1153061707239186583),(1538,102265051635863),(1539,1080966173539803194),(1540,1135028616360984749),(1541,8191340768108593004690),(1542,860289795624386711),(1543,100066832859189),(1544,837768498012176421),(1545,1116992771669819455),(1546,4612172461069388365874),(1547,1053963822665654466),(1548,8707921672961711890605),(1549,572025878461775931),(1550,572025879401316411),(1551,38387453497865138430525490),(1552,986386185600532627),(1553,572025879535648827),(1554,8855247873140889280564),(1555,4686036004055584309303),(1556,7047457964312231051411),(1557,106663500832919),(1558,77380144857966262831407277),(1559,1153061708514443471),(1560,1818831),(1561,66196215737755668879589533),(1562,1148544913472209071),(1564,855784546461073555),(1565,119860459299015),(1566,9445872505652464279733),(1567,71939794188730202729169068),(1568,986405430141468826),(1569,4685968447312394436646),(1570,9408839380075791401135),(1571,819742003801809045),(1572,121508518387863),(1573,9408839397119228428474),(1574,77077839544019370745839802),(1575,9335124487216131555484),(1576,130304276013204),(1577,1135028614817333420),(1578,1135028614817333413),(1579,1139531116543434899),(1581,633902376736029476273035395222),(1582,1148554259388022904),(1583,8744603467186022228116),(1584,77380587426671405947003028),(1585,76170481055971204987764889),(1586,117108794171540),(1587,959366237238042777),(1588,121510733455532),(1589,9335137999664885350570),(1590,1040432131384615062),(1591,132506654990502),(1593,106663500767381),(1594,15503630499),(1596,5131989433243117727418520215707794),(1597,990909028493385881),(1598,139101912670395),(1599,539799590273130441112164728978),(1600,1153061707843092655),(1601,936857587298926744),(1602,208915598811227),(1603,1153060609002741941),(1604,1153060609002799285),(1605,1148544913472151727),(1606,128653061988458),(1607,12215058553),(1608,8670969634721742938284),(1609,1067474072261599404),(1610,1040432131183288470),(1611,1148548761762881719),(1612,76473450412163557810913433),(1613,846776247694631065),(1614,846776247359185044),(1615,64079267288767121828520082),(1616,127008827957394),(1617,855784546662473897),(1618,77077212282643476689174679),(1619,9408974521053518479550),(1620,1040440927007817886),(1621,4612194985665668546601),(1622,1040435979809628329),(1623,986400480124199067),(1624,1085498917339250839),(1625,1076489519061254295),(1626,15168135315),(1627,122059079737491),(1628,131406606360739),(1629,116559508078676),(1630,9445818463005819003055),(1631,127008828219543),(1632,15504007351),(1633,1071983720075387046),(1634,1148526768912973971),(1635,1139527815861182617),(1636,1148518521434792089),(1637,855784546259771542),(1638,76171477301774759427276868),(1639,940910601334190783687191593080),(1640,124809335447747),(1641,106664910282911),(1642,124806717800596),(1643,1148547113099706558),(1644,1053963273782206618),(1645,1153060609002479789),(1646,842270998262964375),(1647,596759038692808011505621967018),(1648,8781708649257825312970),(1649,927837191354384505),(1650,986394983572717723),(1651,76775645036643200524779588),(1652,76776087785534663959494724),(1653,15168135331),(1655,9372081025201866506308),(1656,124257633230999),(1659,76775645036653097337471014),(1660,1144014372991205502),(1661,1135007173736464508),(1663,102264782626874),(1664,42208100647482305233536249587660325032),(1666,15503679651),(1667,116560716038202),(1668,15638184133),(1669,1612349146919657510),(1670,136351522422809),(1671,1071983720075411619),(1672,1711499815500619836),(1673,9372062984418702459000),(1674,986394981894971547),(1675,837756402512601234),(1676,918833840860192924),(1677,8855274894738653503546),(1678,76775645018614514136187005),(1679,1148531167496429731),(1680,139654621102206),(1681,1148531167496462499),(1683,1053962722549948575),(1684,113812474093747),(1685,1062978719843868847),(1686,1062978718233108643),(1687,139649252049017),(1689,990909028493410459),(1690,138554573144173),(1691,107603031859696990631264314),(1692,136355146694762),(1693,1157563659344142527),(1694,139648178307193),(1696,139654890201328),(1697,999920078253711519),(1698,120960977461407),(1699,71333560148283137287602339),(1702,102265185853589),(1703,76473265944722269415891090),(1705,136351656640565),(1706,16644489269),(1708,8191178623127234265239),(1709,113261375930526),(1710,136353669906457),(1711,1004423127252713630),(1712,100617461989524),(1713,228706942173246),(1715,932350138709885086),(1716,14093884488297558556734),(1717,139648178307157),(1718,1724948483452756038),(1719,777501304935034428973220593690),(1720,8855473085557985108026),(1721,136353670168696),(1722,8191345281055881379998),(1724,1616862092395864126),(1725,8707921659766834151599),(1726,8670969634721742938274),(1728,71032583252144118314819770),(1729,139650057355385),(1730,138550680289404),(1732,8191340768108592988311),(1733,71032767597954677370699924),(1734,7822239212209657339963),(1735,1058452577207967890),(1736,7158196988744320671892),(1738,120960574529689),(1739,8855256880340144021558),(1740,114856808354486429422420020),(1742,139652205052030),(1743,1144016572014461054),(1744,1058470170266607775),(1745,42207857228854686786719680753169031342),(1746,126458065264742),(1747,8228234254057525985463),(1748,17114554566),(1749,1153061707037794462),(1750,120409812222110),(1752,122608030015637),(1753,1139540462862295213),(1754,13020651699),(1756,589330793994154389098380648603),(1757,15168192699),(1758,136351657132153),(1759,108864671596693),(1760,56826376525932391260471451),(1763,837769594772381754),(1764,990912328102264981),(1765,1058454777103835314),(1766,990912328840593594),(1767,9408902456311715061933),(1768,9372026984762097385631),(1769,138548666663033),(1770,106663500800151),(1771,76775645036628912645668991),(1772,8191345281054069194903),(1773,13577366650333441122352),(1774,69521056903112977057906852),(1775,15168192695),(1776,102266662002749),(1778,1035927976698961979),(1779,1053942376886517823),(1780,100617462022292),(1781,126455918166118),(1783,837769598330011706),(1784,139650191573033),(1785,139650191917182),(1786,128655075639402),(1787,113811936993429),(1788,8634067138823836876949),(1790,572019281995685929),(1791,76171182108804999719936124),(1792,76776087785532469634416786),(1795,76171477274750962639601724),(1796,8634112146777865838632),(1797,14094393464882962882654),(1798,16644473000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475392,get4 s2475392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf6690845d0579 0xdf429b87c51325 0x34d4674837f19ce 0x69425b837505be) (w 0x1324010836906d6 0x121458c8d4e85bf 0xda400881b305be 0x841b4847f0042)) (q (w 0xb7e5ca8dc08367 0x34da1bec5390365 0xb6c0e4876302de 0x1ee456888188ac3) (w 0x18f60978a648bf3 0x5bc2fc87b91059 0x107c2f245f98eaa 0x131c265800c8bcb))) (q (q (w 0xdf46a081b28c9f 0xb745ca41b38992 0x18fc2428b190c2a 0xdf40d9847e86fb) (w 0x84008836906d6 0x9e40f582f08043 0x2cec13d8a888367 0xe1423c8c690366)) (q (w 0x8403d80c507ee 0x11dc15f864e818b 0x6ce062836b0042 0x27ba1bec37f0189) (w 0xac443f88770b62 0x27e4175827319f6 0x14f40c5828f0912 0xdd42648cef0a5e)))) (q (q (q (w 0x11e425b848900f6 0x12c0d980c50026 0xdf425a81230242 0x3332147c02107ee) (w 0xa3c2648ce708ba 0x8425b848906ea 0x30b2147c37d0366 0x19841d4800d0b9e)) (q (w 0x232c06284cd099e 0x23621c2c021051e 0x377444a43a9862e 0x5bc2848175055e) (w 0xdd455082db0ec6 0xb6e25b81a313ae 0x16c453e8a2d1085 0x223443b881d0ac2))) (q (q (w 0x14bc29e82db10fe 0xdf41b584b706ea 0x232c062864f0752 0x1ec0108479051e) (w 0x2232062c1b3070a 0x12dc673845d057a 0x3141be8375051f 0x14e4062c1b30992)) (q (w 0xaf66eb8d9e8367 0x278467d83071b31 0x1d5c175826d04e6 0x34d44eb85050d06) (w 0x21743b9882685b7 0xaec40243859026 0x33da15dc81b105e 0x206c43a88410332))))) (q (q (q (q (w 0x12d409182da8ac3 0xea446542db8912 0x66441f42db85b6 0x141452485711032) (w 0x7cc3b1816f1396 0x15844eb8421158e 0x185415e826b1be6 0x28bc60085e705b6)) (q (w 0xe8429f853308ae 0x132426384cb06fa 0xfdc03d83750366 0x8423c8477096e) (w 0x20e2010cd09018a 0x2b7a03dc8130332 0xc1c41840c5865e 0x3407e84868367))) (q (q (w 0x21dc4d0887e83e7 0xdf633b86c485b7 0x27e4177823103f5 0x15860278c088753) (w 0x19a341c3d10019 0x2cec63446d187a2 0xf542e185648e0f 0x1c2e6958a728e13)) (q (w 0x2bea38ac273175d 0x244c53c47318012 0xe361c680668e7f 0x31a409183ef0969) (w 0x1c7459d82eb090e 0xf2c02847c581fe 0xf2e240847f01ee 0xdca3f7cc730895)))) (q (q (q (w 0x31a42264895871e 0x255e4b1864491b3 0xdcc2b2841d0bcd 0x514398496387ae) (w 0x9ec0c749759a56 0x8ec07e800a831f 0x2a4c4c27905e2 0x232a4f0c341067e)) (q (w 0x1b4445a4a17862e 0x287663484808da3 0x191253ccc131119 0x169c5124a7b8842) (w 0x2996323864314ca 0x236254ac8c10e19 0x272c4d048d9815a 0x1016202840d0e6e))) (q (q (w 0x32aa563c0bb0055 0x1cb43b24ad185f6 0x2cf6052844c95ef 0x2d2e16182c50fe9) (w 0x2dc6064838f005d 0xb2e3b082cb0e7d 0x11fa26bc4d71a15 0x244c4c2848909ba)) (q (w 0x5f403a44dd8d2a 0x17f4010844482fb 0x1c6448988e28e7f 0x277c0c98bd691c7) (w 0xabc16280909713 0x2aac4dd4091896e 0xfa4101810d0812 0x1d43e0898f11d6)))))) (q (q (q (q (q (w 0x244c3b1816f13de 0x80e32187610d2a 0xb144078bd70fe9 0x2444ef8193055e) (w 0xa1a048caa10586 0x9ac55943e9840e 0x2aae1618816931f 0x161c28240918122)) (q (w 0xe2c28a4baf86f2 0x2f2a002c005032a 0x276c0104195840e 0x127403749db86ea) (w 0x2460488d3880df 0x145224ec8cb1921 0x14228ac027004a 0x16f45244bcb83de))) (q (q (w 0x13ec3a24197832e 0x2c461618b108e8b 0xbac17480f71795 0x15a25e6c31304da) (w 0x182668086090452 0x18fa604c6fb0851 0x10b41fe4c13803a 0x10b425483fc985b)) (q (w 0x14421fec58b079e 0x2457e44038806 0x11346dc8d1695fb 0x30de24087d1167a) (w 0x118455088970fe9 0x31660108b110586 0x2002638c79f1511 0x2b42244c7788c2)))) (q (q (q (w 0x2a84666cc691957 0x2c4462c858f067a 0xf5c44a40918122 0x7b46a3489589f6) (w 0x31666348c909623 0x339e0bd88a116f9 0x2ebc674c8a11325 0x2c3442145878b0e)) (q (w 0x2c3625b82ab0582 0x2294214814909c1 0xd0419f8730975f 0x16ec53e884319db) (w 0x23143808baf07fe 0x1c4c0cb84a10082 0x1d843b389cb1226 0x1e1c19486470ec6))) (q (q (w 0x16ee24c87e90f76 0x1dea304c6670c11 0x1cc43b080fd1226 0x167c2e185c50c86) (w 0x13c1e7842d0c12 0x12642c385bb179a 0x339c27285e904da 0x306a2ddc81d1116)) (q (w 0x2c342dd88530932 0x16ee430888b103a 0x37c00281e505a5 0x1d3c24089cb0da6) (w 0x127c18184b50eaa 0x1b0c2a188c50212 0x5ec2c48ce8800b 0x1a64377800483cb))))) (q (q (q (q (w 0x1c8c0cb4005914a 0x1627280050b7a 0x210a24fcc0508a9 0x16ec43b4589961e) (w 0x1eb45c845bb8122 0x1bbe16088068c13 0x8440e85bb112e 0x9ec3e245bb8122)) (q (w 0x10a409484e08e03 0x9e45224129914a 0x7d4004472389fa 0x245c178877b8996) (w 0x291607f827b0f8a 0x2c92586c2b51061 0xb6a2ddc0910b76 0x13742298721070e))) (q (q (w 0x12dc43b887f0b62 0x10fc5bb4b0f9116 0x10fe3908761132e 0x80c32189cd05b5) (w 0x21fc2d887e90f0e 0x16ec101cb0f10ee 0x16ee04884651116 0x2a524e6c4a50889)) (q (w 0xa24143809d040e 0x117c4034a9584d6 0x2b5c4218a95161f 0x18e446585f70556) (w 0xad4418801d1826 0x16ec01083fd103a 0x2c3254ac09110c2 0xff454a84a51826)))) (q (q (q (w 0x16ec0108091103a 0x207453e858887fb 0x21dc1fe887f0b62 0x2a5625b809110c2) (w 0x201a586c6fd175d 0xe1c430845f113a 0x1d8c42189cb05b6 0x2a544ef86430332)) (q (w 0xff443f85b1103a 0x844e6809110ee 0x2f5c37741998b76 0xad44cb88310326) (w 0x26ac42187631396 0x21dc43f85b114fa 0x229216dc853103a 0x1d5446289cb032e))) (q (q (w 0x13044c9858703ca 0x12dc50e8861097e 0x13943f487bb0f0e 0xff607b81090ade) (w 0x1bf40cb89510251 0x23144e5890b0e26 0x7943aa874f0eb2 0x21844c984990b0e)) (q (w 0x13943f487bb0f0e 0x222c1fe81090ade 0x2752094c877103a 0x4a46668831115e) (w 0x21dc2f4858f067a 0x222c0cc856f103a 0x222c23282030122 0xce400241298122))))))) (q (q (q (q (q (q (w 0x12fc260858703ca 0x1fa43dd878710c2 0x12dc429888b09ca 0x1466681c8800b) (w 0x30740848853103a 0x21dc2c7833d0b1a 0x214c44581990ade 0x222c10180910252)) (q (w 0xb6a002c09108ca 0x162c2fe8091174e 0x140cc85971196 0x9b46198050800b) (w 0x1f1461480088123 0xca4178412984f6 0xf3c0908050832f 0x7961e78bb28333))) (q (q (w 0x80e5c880bd08a9 0xb6e27d83d70e85 0xf5c1b989b5151d 0x17140fc433989f6) (w 0xff627e87090016 0x2a6a2c3c06707b5 0x14f40024597813e 0x16ee13a8bc2800b)) (q (w 0x30dc38684fd12e9 0xcf419c83cf07aa 0x113459e80ad1b92 0x17146a28afa8dfb) (w 0x1bf659e86fd0b86 0x7bc60c861305dd 0x11dc23c8709862e 0x2cd41f247c59196)))) (q (q (q (w 0x25464de8cb4915f 0xbaa4bac1e705d1 0x9e417749b58462 0x2a560fa818e951f) (w 0x14446853d1a5d 0x7962c681e4800b 0x218a54dcc510041 0x2e8257dc85f025e)) (q (w 0x46c1444b2594aa 0x13f40b94ba78232 0x369422e8afa975f 0x2bba5d9c005151a) (w 0x2104577c0ab0062 0x4bc23082af100a 0x2f0c15c882e9787 0x2bbc4044bc3825e))) (q (q (w 0x2f0c1578461108a 0x30a415c88329853 0x2bbc4154bc39786 0x118415c883d1002) (w 0x15045d98bc3055e 0x5ca5d9c005151a 0x2a6c6344bc383ee 0x2a6e5dc80ab112e)) (q (w 0x31a235bc6b70301 0x2a6c4324c2998a2 0x2ecc0028a8d08ba 0x2ecc0028a8d1a7a) (w 0x2ecc0028a8d1b06 0x3fc13d85969537 0x2ece3a18c588b2f 0x2e92619c18900a1))))) (q (q (q (q (w 0x132c49a4c37987a 0x2ae45eb8ab3098e 0x93c1d84c3d84d6 0x2e841c6838f18b3) (w 0xa1c309827104de 0x12a4465801d0312 0x372406e438d8062 0xc5400e814f11ba)) (q (w 0x18dc31d84cb13fe 0x114a65acc37135e 0xe341ba83a1051e 0x30dc2a08031196a) (w 0xa3e54d80050cd6 0x740c48999191d 0x146a1c6c4a91196 0x27fc18a801d11ba))) (q (q (w 0xe344d786370c76 0x19ac2a0828f186e 0x37e21c6ca9b000a 0x1114224863b062a) (w 0x19ac61b838d094a 0x2421c6ca9b000a 0x30da048c0f70ab6 0x1294147451b8cd6)) (q (w 0x19ac31d428f9536 0x272c39c8a508ab7 0x26ac3b1876502de 0xa3c2ad831510a6) (w 0x2a6c28d887f0ae2 0x21dc44285a709ca 0x142a08031071a 0x242c4ca8e0a851f)))) (q (q (q (w 0x141c028871707e2 0x21dc27281750312 0x146c54d48dd8ade 0x12946ae451b800a) (w 0x29461568842932b 0xfc446e8dc91ac1 0x18dc18a801d063a 0x2654528866b0c76)) (q (w 0x1454d85410a36 0xa3e1c6828f100e 0x232c25582111599 0xe360028a9b0cd6) (w 0x2a6c33584ab1599 0x4dc5f8451b800a 0xb405d80db0efa 0x73c0188dbd034e))) (q (q (w 0x82410788c10062 0x232c2c9838d0a36 0xa3c54d80050a82 0x169c4ed8932839f) (w 0x242c532438d89ca 0x17bc211838c8a37 0x2a6c002855a871b 0xf3c63e455b839e)) (q (w 0x73c31b8a9a91bb 0x36f20e7c0050cd6 0x1504018828f138a 0x73c45c811b000a) (w 0xe3208dca9b0ab6 0x1d940b789cb0e72 0x18e454d41cf8ec6 0x22e4255863a871b)))))) (q (q (q (q (q (w 0x1454d866b071a 0x31f425486368ab7 0x1afc15281a09267 0x2040ae82230cf2) (w 0x25241b18d6f059e 0x272c34986af1286 0x96c4d587630ec2 0x1eec3c38853065e)) (q (w 0x6862d384e51062 0x19ac0d088c91265 0x21dc442855b05e6 0x142a081c30236) (w 0x180a08dc28f1536 0x18ec1b1c4a50572 0x1454d828f0cd6 0x180c1b184448ab7))) (q (q (w 0x2a6c01083638572 0xfe41b14603851e 0x180c10a89ff00a2 0x156c147811b1536) (w 0x2ae453c4363800a 0x73c5308b77096e 0x21dc21085410062 0x221408d887f0ae2)) (q (w 0x19a08dc00506c6 0x5a40e0436381fe 0x7bc0c7455b845e 0x11540448b948c07) (w 0x117452646bf8902 0x372a528c4a5149b 0x34246d38457052a 0x2934222837f0742)))) (q (q (q (w 0x46c5288b0b0566 0x3362159ca9b051e 0x32d622484451626 0x46c52882b3149a) (w 0x682159ca9b051e 0x19ac1c682f31266 0xa3c54d85410386 0x14159888510ee)) (q (w 0xe36464863a8343 0x1202499c8b90956 0xeb458981cf14ba 0x21842d384450892) (w 0x22e425581cf88be 0xa3c54d81a10ade 0x14442811b100e 0x73a0d0c2b310ee))) (q (q (w 0x68443f8571132a 0xacc43b8885100e 0x2a6c002828f0236 0xfc46e4844c8237) (w 0x18dc18a801d07f2 0x22340d184a50c76 0x223454d866b1b06 0x17c2002c11b000a)) (q (w 0x1ce42d58a49043a 0x1324101411b91a6 0x68e05e802a8343 0x195a0e7c2c31025) (w 0x12c46c42038992 0x3fc45f818e843b 0x13ec1eb81a4851f 0xace043844a834b))))) (q (q (q (q (w 0x113245fc53d1541 0x1c8c03248d99a9a 0x347c6394995868a 0x323c1c9838f16d6) (w 0x225c6d4844b08aa 0x1445f85fd0042 0x29461578838917f 0x22fc526845d1572)) (q (w 0x281a45fc0050992 0x2dac6d58a5d8992 0x132460184549537 0xd2432c4ccd9b52) (w 0x22fc666800499cf 0x259400689a8917f 0x1cee39d888099d3 0x1d2c145818718d1))) (q (q (w 0x30c46004cef889a 0x11e43834cf3868a 0x2a6e2648a9a8e0f 0x244c48c84890e7d) (w 0x354a39fc8531116 0x33d615b88071572 0x335467bc1890e95 0x1c343c08271014a)) (q (w 0x87437e833918d2 0x29741fe8cf51062 0x22fc43b84e514a6 0x1c8401080050b82) (w 0x1bf61a487308673 0x21fc2fe873f0671 0xce600284c9117e 0xce619c8a9b0009)))) (q (q (q (w 0x201c160853d1039 0x194c67a8831112e 0xbec4ce8375000a 0xce445f888b10a6) (w 0xce600285f714a6 0x2a6a39fc2ab1085 0x162219cc0050672 0x194c29e881d0556)) (q (w 0x33342fb8a5310c2 0xce645f80050672 0xce400286611535 0xd1c61887308673) (w 0x1445f8339068a 0x17de1ea8bb28673 0x2daa02ec05d0ea9 0x1426480050672))) (q (q (w 0x22fe1fc84448673 0x25924cec3ef090d 0x18a099c1330222 0x11fa5b5c3470e02) (w 0xce43364bb387f6 0x33d609e865c99ab 0x36a4602838f1351 0x300422a49a988aa)) (q (w 0x33861e78ce099f7 0x2d3e004800b169d 0x11525bdcb7b08a9 0x301a67ec4810276) (w 0x3406311862705f6 0x340e09b814101b5 0x345e46382090649 0x11544738c4d1801)))))))) (q (q (q (q (q (q (q (w 0x195c690c23914ba 0x1466a8d258cb6 0x3486690865a99ab 0x25ea3a1c3d50e85) (w 0x2f3c032497b89da 0xe4c6d44bcf83f2 0x121c1f784809a63 0x3132514c0891452)) (q (w 0x34b468a441d883a 0x1a42f14c4d890e 0x1e241ed4d2d80d6 0xf3c45c8db89a6f) (w 0x35d43e8847f01e2 0x266269cc4a50902 0x232c3198d3f8312 0x18cc0c48b589a8f))) (q (q (w 0x120424385571196 0xac13880890c2a 0x115452987ad181a 0x303661b8d09112a) (w 0x34e45268ab91b7a 0x23f269cc00519aa 0xd241a589351802 0x30dc6a3865d116e)) (q (w 0x352e272882a9a93 0x353e41c845f0ff1 0x184c2ae8d890539 0x354e44a8b909aa3) (w 0x354430a827504ee 0x232c2c980210956 0x36f466a80050ca2 0x19460028ccd1a72)))) (q (q (q (w 0x354c6a8c0c71801 0x15746264d5388aa 0x1eb46a94c4d9b42 0x232c2c980210ca2) (w 0x34e42ec85d719aa 0x33f45ca4651800a 0x154c30a863f011a 0x1944240847f0aba)) (q (w 0xce42a08d3919aa 0x10540e683b0811b 0x59c24382170822 0x26f427f810102e2) (w 0x12ac4658d290c2a 0x195c319806b0042 0x2342a08cd5000a 0x40424341cd8672))) (q (q (w 0xf46035801107a2 0xf440e6834d14a5 0x3354255800500d6 0x19461a5865c839b) (w 0x33a452eca5d14a5 0x12a40468005039a 0x19720e6ccd50956 0x1b44d44b958692)) (q (w 0x12a40468005039a 0x359a0e6ccd50956 0x18bc6664cfd80d6 0x73666a8005039a) (w 0x301435f89ff0c7d 0x3336240845514ba 0x23466a8005039a 0xe3c1ed41cd8672))))) (q (q (q (q (w 0x1154602804d08a6 0x34e620e89a89a53 0x335400284a90956 0x34a266ac08d039a) (w 0x34a6240847f0832 0x23604681cd19aa 0x73642082ab1035 0x204266ac41907b5)) (q (w 0x35764288d57936e 0x359619c89c30009 0x359e11f85ab13f9 0x2afc1af808106f9) (w 0xb44167869302b2 0x1e1c42182610656 0x1bf432e40818f76 0x1f5c195898686bf))) (q (q (w 0x34a1bec26105f6 0x201c24380bb1a9a 0x1cc40a782b707aa 0x35243288b951062) (w 0x1460685408177 0xadc0d088068dfb 0x1c3405d86fd1062 0x1419c854109f6)) (q (w 0x164c56b84ab011a 0x1cc205dcd651196 0x2ec3a18dcf14ba 0x232c2c9808d000a) (w 0x19441af40bb9aca 0x350c35f863e8343 0x146b285570cba 0x36e45e7873086bf)))) (q (q (q (w 0x19466aa88308aaf 0x1405d88b70342 0x61414641a1811a 0x1c340d0811304de) (w 0x155c45c863101ea 0x150404689af06be 0x120445b87d10672 0x2ec23f83cf1aca)) (q (w 0x97c17f40bb800a 0x1c0c0832d01c2 0x1be435d80410cfa 0xf9c1ae84011376) (w 0x78449085ef12f6 0x9040b787390e5a 0x1d5c7038a151ace 0x1f5c17d89fd0eaa))) (q (q (w 0x1fa43dd87871116 0x15c443b85a109ca 0x1c9c39940e190fe 0xeec11e897b0be2) (w 0x18bc3198487042e 0x19743bb817102ce 0x16844de84ff0cae 0x33c467e41a19196)) (q (w 0xf440d08a5308aa 0x21fc2b88877000a 0x70c05d80e10956 0xce444288530a82) (w 0x12ac4d4808d08ca 0x70c05d80e10952 0xce444288530a82 0x3334046800508ca)))))) (q (q (q (q (q (w 0x15040e180bb01c2 0x2344298465110a 0x329a05dc0050672 0x248428280810696) (w 0x1d3c6b3816f0da6 0x15f43eb82fb0eaa 0xce442988851116 0x1cc42a1887709ca)) (q (w 0x2ec00285d90bae 0xadc4034081811a 0x20c404684550182 0x142ec85d70e62) (w 0x12020d0c08d0176 0x225211ec7d11a2a 0x232c3178c4d0042 0x68461b87ad047a))) (q (q (w 0x142ec85d70e62 0x206040808d0176 0x12a40028d390175 0x70c04080e10956) (w 0xce444288530a82 0x2ec6948465011a 0x312424340058102 0x235c398408188fe)) (q (w 0x2ee6c68848811b 0x18545da84fb18e5 0x3863d6826b1bd2 0x215a0d0c5390009) (w 0x2b4440942ff9a36 0x26dc38f89ce865b 0x834107828c86bf 0xd3c11d81510a83)))) (q (q (q (w 0x6f4639855d0ac6 0x1eb430a80811aa6 0x2c9422a8d0901c2 0x155e229838f0726) (w 0x1d2a35dc5b11845 0x34dc3c946bf98e6 0xe3c30a86bf09fa 0x114c59280810726)) (q (w 0x1bf6002853f08aa 0x1c7e0d08d410009 0x1c9e21085a11105 0x1d0e017806718b1) (w 0x33a24c3c53f0009 0x26a6031806700ca 0x37424d7c3fb0b39 0x22c4444a1580d6))) (q (q (w 0x206c15a882e8117 0x2e441a4869c94bb 0x114c1c9838f1802 0x1c7c22a80c90196) (w 0x5bc4ea8b328d3b 0x29742be87d70eaa 0x14fc6c286bd1bde 0x1bf40d080050d3a)) (q (w 0x1c7e06f8a408d3b 0x37aa196ca590659 0x1a7437e80050a7e 0x336c4658c888d3b) (w 0x1434e85570cca 0x26dc50188f68aaf 0x28aa37ec8830ae2 0x15c44db47d78ae2))))) (q (q (q (q (w 0x1342548dd89407 0xdb420a8a2b87b6 0x155c22a808108a6 0x21322abc9870d3a) (w 0x13f451549878392 0x105401782750c2a 0x324040845306da 0x22a515c69d08aa)) (q (w 0x204441b89871bfa 0x14e46cf808b8392 0x14fc0028a2b0aae 0x3245da4557800a) (w 0x4466a8486930f 0x29064db880c9457 0x22424b9c9731455 0x1a742ab865f1a42))) (q (q (w 0x72467f4005800a 0x1a7615b880a8aaf 0x2c2448c0050c39 0x20d252cc0870226) (w 0x2bec432469d8d3a 0x2bee67e865c95a3 0x2f3e15f8b8f0ad5 0x114a606c7610c89)) (q (w 0x342a5b8c45516e2 0x144a61bc5b5033e 0x10a0cdc5ab0336 0xda45cc4043842a) (w 0x26ee1f089ba9733 0x2a42062c2c90189 0x13e44d84a9189fa 0x312610a8c929363)))) (q (q (q (w 0x1c9a626cd810fa1 0x17644ca47278a1e 0x31662538d94932b 0x37e2625c4c91895) (w 0x345a74c938886 0x66e277819a969f 0x1d42277c27f17c1 0x13c630475184da)) (q (w 0x31861368c9897c3 0x343a48fc069123d 0x17742904c9989f2 0x2de60068b788a43) (w 0x7a1d4c26d0751 0x9dc4c340198032 0x41e63c8106803f 0x4a23a1c0290e85))) (q (q (w 0x244028412981fe 0x34ac1f88c3a8123 0x14ac5ed82310ada 0x24ec32b84d3126a) (w 0x174410184f51702 0x2e0613b8c38930f 0x1c9a5edc0431891 0x13ec6c547278bd2)) (q (w 0x1c262c987089873 0x148248fc145123d 0x3c00f45218692 0x41e0078106803f) (w 0xb2a624c0cb1949 0x5fc47b42cb8ae6 0x168442e417f8b02 0x49607a812498f3))))))) (q (q (q (q (q (q (w 0x702652c57106bd 0x7060eb81d30456 0x21120ebc2611549 0x7dc031422b9b2e) (w 0x4c0fd4aa587ae 0x4840948aa507b6 0x2a142b084b505de 0x3f4240848707de)) (q (w 0x167c391412980d2 0x2a9632386430652 0x26ba666c2730539 0xb942b44cf18ac2) (w 0x22d42438561135e 0x133409583d50bae 0x34261eb856c99ff 0x17640fa899509f6))) (q (q (w 0x7ce1eb81f2932b 0x2dae03484cf16d6 0x2d6a685c0fd0fe6 0x26564ca827b01fe) (w 0x18e2687c3471a15 0x17c250bc637142e 0xad440c423f847e 0x26f64de8b289a2b)) (q (w 0x204a594ca1313a9 0xd1c32d4d1b856a 0xa6a694c4cf1a43 0x2cec0fd4d3784e6) (w 0x2e8c38a89ac9a73 0x26b656a800d1802 0x26540958d0b17b9 0x2e8e23d82ec95ab)))) (q (q (q (w 0x2fda6a1c2431239 0x27ec4b182bf1b46 0x26bc46f496387ae 0xf3c18948df8b3a) (w 0x27ee6708050935f 0x216a670cdff111d 0x16440484ad195a2 0x1f82048c8cb1792)) (q (w 0xb403280630056 0xc540488603061e 0x348c685409184da 0x337a2c8c9950016) (w 0x121a301c5c503ea 0x1f8607f828f135e 0x3f417781e50625 0x180c66f85c30016))) (q (q (w 0x79613684fd03ee 0xbbc02781951761 0x192a301c26d0752 0x99433b49af8842) (w 0x35261a185ba99bf 0x211440f85a106bd 0xca46214d539102 0x2e8e5d18c189acb)) (q (w 0x1f160d287c51419 0x1f1445c862f1681 0x9ec54487c587ae 0xb414f4a0d84f2) (w 0x24d414f4d758056 0x3241a089171aef 0x13f46ba877d01fe 0x1df6139871b0f3e))))) (q (q (q (q (w 0x2efa6baca0d0c29 0x35fe3198c7d079e 0xbac0fa84cb06a9 0x3fc6bf818f051e) (w 0x184c27d84fd1512 0x285a3bec77d1aea 0x1df63be89339266 0x115448b877b031d)) (q (w 0x2a2405e80ff1afe 0x283430a879f09fa 0x2c9c53e4a0d9266 0x9e438a86dd0dea) (w 0x2fe46b587c504f6 0x1b7650689330c2a 0x1bd627e84fb1511 0x245c177877b051d))) (q (q (w 0x184c37a80ff1afe 0x2ed236ec6dd1266 0x30c55984c713c2 0x2b9c37ac2731572) (w 0x1b7649386dd19c2 0x146e4c9851b0e9d 0x34ac0c7821511bd 0x854193471583ea)) (q (w 0x9cc28d869c8ef7 0x15b411c877b05d2 0x12dc32780f703ea 0x15bc67887d1090a) (w 0x1a7631083d712c6 0x30023bdc9f314c9 0x4a45428cf10e16 0x3fc48b84550e3a)))) (q (q (q (w 0x132c38a80088253 0x291407f89170252 0x1884334861e8253 0x12dc28d470b8dba) (w 0x9ec094451b99f2 0x114c37a851a8253 0x258c1c7869d0ade 0x146e38586dd0c42)) (q (w 0x380234ec2110321 0x1884094851b19d6 0xd045bc41298dba 0xbcc54a451b867e) (w 0x12dc265877b0012 0x1c7238ac0ff122e 0x33e438a828f150a 0x291407f89170a36))) (q (q (w 0x4a427d84fd1c02 0x1b7431084990e16 0x4a43be8ad08253 0xf3c46f85688253) (w 0x7d40c783130622 0x132c28d800916ba 0x291407f87e1122e 0x18543cf80911c02)) (q (w 0x4a6094826d0f5a 0x11541b68b2f090d 0x350c407418f88a6 0x379a147c83f1082) (w 0x26bc51289af14c2 0x21043b9880e8a37 0x1dca36ec823107e 0x222441088830e4e)))))) (q (q (q (q (q (w 0x2032385c83510f6 0x1b7438ac2a50556 0xc543c946dd8842 0x1dec36e870a8ef7) (w 0x1c2e229838f1512 0x1df64398a7d1031 0x1e4e43a8a03102d 0x62c23c82131791)) (q (w 0xc543bd82870c06 0x62e37a86dd04da 0x208444187271949 0x62c43d8889108e) (w 0x275c49386f50e16 0xcfc5f9418b8252 0x132c6af460384e6 0x83c0a846dd898e))) (q (q (w 0xe4c4f0898905d2 0xdbc544816d02e2 0x54638d827308a6 0x205a1b7cd151059) (w 0x277c41588750ee6 0x8bc52d842106de 0xdbe19f8d370326 0xdba37ac16d0545)) (q (w 0x1f221b7c6dd096e 0x1dcc37e883502ea 0x222441088830e4e 0xe1442f46fd90f6) (w 0x5441b786fc870b 0x62c09485df124e 0x12040358c1682a3 0x63c59780cd090e)))) (q (q (q (w 0x25245fc436f88aa 0x252442f45df97f6 0x1d8c4e585df10b6 0x21ca28dcd9d0a36) (w 0x272c39c89470f26 0x115c1c3851a8bbf 0xdbc25b84cb019a 0x2544094818b02a2)) (q (w 0x1dcc40f41298252 0x5464408833110e 0x1202094c1291a81 0x2cbc0c5c487182e) (w 0x146e0fd82ec86df 0x8c411c8d0900c9 0x184c13a827706a6 0xb213bc29f0542))) (q (q (w 0x9dc00f838f0362 0x155a016c0c308ae 0x1b74493802d01c2 0x32ec09488910996) (w 0x224426586dd005a 0x2ca016c129124e 0x28e461e80c3003e 0x327a059c0c30c3a)) (q (w 0x185400f8de902ce 0x2cc15e826b0f92 0x7e094802d124e 0x2f401589db0e89) (w 0x20da015c38708ae 0xaa016c81114fa 0x20f2015c94909ca 0x1f32059c8170556))))) (q (q (q (q (w 0xaa03dc0bb00f6 0x640eb402b8f5a 0xa3c47b815703b6 0x37d42b888ef0fae) (w 0x1f3427280270056 0xb403d832f1292 0x272c0b780b30b4e 0x1ec43b086950ec6)) (q (w 0x22c30e81cd04fe 0x7c0948891096e 0x249c00f8df3124e 0x205c16088008057) (w 0xed41f9824e8177 0x3c3a54277876e 0x115c0668c4704aa 0xb41978a0b070e))) (q (q (w 0x22c0e680bb0b4e 0x4a444884cb096e 0x7e493801f0056 0x7c41082c11015) (w 0xdba00fc9270056 0x114c22a818f0726 0x22e13c8b1e8057 0x2a2205dc5771059)) (q (w 0x22540d14129813a 0x2d7a0c7cbf708aa 0x13ec1eb864f0b8a 0xa3e4da82ee84ab) (w 0x288200fcb39003d 0xaf6008801306e2 0x7521b7c2ab1089 0x16720d5c24b0356)))) (q (q (q (w 0x20ca1b8c04d0096 0xed64158835184a 0x34b21dbc0cb1ab1 0x1ac46883471a16) (w 0x155e54d861887e7 0x1cea327cd53110d 0x244c327862d09ba 0x1cd237ec9470e42)) (q (w 0x21e443989b709ba 0x249c37e8875102e 0x34d44eb82f317b2 0x2f945c88279188a) (w 0x265452987010b3e 0x198c1f98c01068a 0xe4c1c78c030cbe 0x22446d48455070e))) (q (q (w 0x7ca00fc01f0992 0x18a0f9c06900d6 0x7cc07e87010fe6 0x211c115883c8dfb) (w 0x1c0621089668457 0x201231ec63d1449 0x192385c801025e 0x1c740f881e70796)) (q (w 0xf2e533864683cf 0x2a8a39dc27b12a5 0x2ca440f474584b2 0x1dee43c88871066) (w 0x15323c9ca41105d 0x1c2c40447b189da 0x1f1620a83ae8e17 0x26b23e6c59f0089))))))))) (q (q (q (q (q (q (q (q (w 0xd1c1a28b05054a 0x275c4cf862c8fc3 0x15f41af483f9a6a 0x2fa457e801509ca) (w 0x26b4006800917ba 0x237e1a383451a46 0x149e2938be50a45 0x236c4a8c5930c7d)) (q (w 0x2e8a46dc615093a 0x232c25588b903de 0x18624a9c4a918fa 0xe7422946198cd2) (w 0x340058b9092c7 0x152c57b864492cf 0x168c2b884e71313 0x24d447385249327))) (q (q (w 0x267434345258a4e 0x7ae0f582ee8d0f 0x267620c84151361 0x12024cfc04d1505) (w 0x1a1c38e49af950a 0x163c2b3468781fe 0x34e417849b583de 0x277e299861893b7)) (q (w 0x282e20d841f0a45 0x190a506c19505dd 0x9ec4ed49f393e6 0x7a13dc06900c6) (w 0xd1461a4a178e92 0x29065d3814e9443 0x12044d785610a35 0x133c03489db04da)))) (q (q (q (w 0xf42267c0fd068e 0x146e243847f022e 0x1d2a2eac5d50ad9 0x132432d49af9466) (w 0x62a519c2030472 0x195409e8487057a 0x178c10142bd869a 0x36b232aca330aae)) (q (w 0x133432d865711ce 0x195632a806b00da 0x237a473c4c91a49 0x80c46fc59f0bae) (w 0x2d3c1af80148407 0x26b45f4800915fa 0x19640958ad50b3e 0x18543cf84e30406))) (q (q (w 0x24cc694855704da 0x1954473808b132a 0x80e26687e0802b 0x155c10188df0cad) (w 0x5432a88e71266 0x2bf41538b048407 0x54101812b135a 0x19544738d29132a)) (q (w 0x193c43c40158c3e 0x1872101cd3513ae 0x2ac61488970042 0x31a458e40219772) (w 0x253c0574557943a 0x13c69689731816 0x1324448461f8aae 0x19560358b6a8c9f))))) (q (q (q (q (w 0x1f860a7811918c9 0x17dc24384fb06c5 0xd8e26685d707aa 0x3002266c16f1241) (w 0x17de4ca808b06c6 0x18b43aa85df0ead 0x267c1ed847f0912 0x294c174859f05e6)) (q (w 0x2e441a281f104f2 0x249c2cb8c011a6a 0xac618838f0042 0x114c1f983870bee) (w 0x198c32f84c908aa 0x2fa20f8c64f002a 0x2654045865506c6 0xfcc493820287e7))) (q (q (w 0x198c32f864f03e2 0xad43fa41f1802a 0xbcc2fc862c8407 0x252c3bd848906ea) (w 0x167c30f8b2b015e 0x294c55382331a6a 0x347c6248c011642 0x32c6188b71124e)) (q (w 0x132455c84550192 0x5432f866303e2 0x14746648ce8802b 0x161a0f8cc8b0bb6) (w 0x33a41f9c683133a 0x7c432e834b1816 0xfcc60541f19916 0x14762ed8afa87e7)))) (q (q (q (w 0x120c188820705dd 0x6b4294459784da 0x62c0268c04835b 0x11122efc08107b6) (w 0xe441d745f799b2 0x11142518743049e 0xa401782768bf3 0x22b2014c5f906fe)) (q (w 0x5600a85f98992 0x187e43f85771115 0x18a316c5dd1385 0x19b2327c4f709f2) (w 0x174432b8015094a 0x1a0e07d818a8cab 0xe7428e8cb707e5 0x24121f9c4c900da))) (q (q (w 0xd24665477b93fe 0x173407e89ac9123 0x9cc64b8b3b0b9e 0x33d246fc3430522) (w 0x81430348e79a5a 0x64c4a242058ad2 0x164c6d949058546 0x23c41b14933894a)) (q (w 0x121a1b1c5d707aa 0xcf46dc499d81f6 0x11fc24083cf01e2 0x2e3c3a649ad8fa2) (w 0x19c2b48a8b014a 0x2b5c03683d50a36 0x1d3668787308a37 0x28ce609801d18bd)))))) (q (q (q (q (q (w 0x23ce45d88f31375 0x27fc2cc89f71465 0x325c4494a339826 0x132423f8445129e) (w 0x20cc1548844948b 0x224c1a18ca68553 0x291425284c9002a 0xd1c07e8b3a9067)) (q (w 0x291661889d29127 0x12944e68a6588fe 0x1a0447488ea94cf 0x120424384890776) (w 0x167c2ed873101fa 0x222c4428a211386 0x23cc47548e9802a 0x1a0402f87570e5a))) (q (q (w 0x5bc578468189ce 0x11fc1dd88eb0e56 0x17bc21286810912 0x21dc2d084dd0e6a) (w 0x15c4533888b11d2 0x20cc43f888509ce 0x132400a843b08ca 0x3600687429067)) (q (w 0x25d20f3c1e716c5 0x30c46714743868a 0x1d0c44984c9112e 0x9b42228c690622) (w 0x30c41ed43119066 0xdfc26484a508fe 0x270a449c3110706 0x5423f83db0832)))) (q (q (q (w 0x2e4220cc38306fe 0x165c24180ff030e 0x224c20c8c690886 0x1324188837f0706) (w 0x89434043119066 0x137439a85ef084a 0x222c47488770b42 0x132421d8465139a)) (q (w 0xc4443f88850ae2 0x12945324681802a 0x1064244805e9127 0x1a041ba88931116) (w 0x5453a8311110a 0xc46419826d0992 0x129400a8777194d 0xacc22284c90622))) (q (q (w 0x2bc0f880288567 0xf4427b861504fa 0x111425184a70b0e 0x132415984870622) (w 0x335420a8c988053 0x270a0f8c01307b6 0x128c0f880291456 0x121c00a8445094a)) (q (w 0x1152014c4c90566 0x7c618884c90102 0x9f620a836d0315 0x7c4208847b075e) (w 0xc442648029000a 0x324c5644029888a 0xace014831103e3 0xf4601484c914c9))))) (q (q (q (q (w 0x34d41548b3f1409 0x34b44a78c0a8553 0x275c15489c3137a 0xacc1e884890bf2) (w 0xdd418884c9002a 0x2cfc66742a98052 0x221427385710566 0xa41ba82a910fe)) (q (w 0x270a014c311002a 0x9f422942a9802a 0x25cc60581010567 0x87426482a91a5a) (w 0x128c4e683110052 0x259210ec5f9088a 0x62c2ef82a3027a 0x18b42ed84f70a3e))) (q (q (w 0x28ca1e8c0151386 0x1294240847f1146 0x349c1a644199926 0x14744b2434d9316) (w 0x1ea4031451f890e 0x121c28f80fb0c9e 0x3ec28e89d281f7 0x18b41bf834d094e)) (q (w 0x3ee00a83830832 0x185423f84a707a1 0x3ec4e1826b129e 0x3ee1c18419002a) (w 0x253c69689731815 0x3ec1c184190552 0xa418884c9043a 0x3ee6aa8b8a8053)))) (q (q (q (w 0x112c1dc80d108a9 0x17644e1421d800a 0x1294188c0150553 0x343c006434d8052) (w 0x3601483630b22 0xf4603583d51815 0x341e8824f0439 0xa432a84a50946)) (q (w 0x2bc2648445069a 0xd8c6878008801b 0x30c46a88454815f 0x1324222834d001a) (w 0x8765008944801b 0x15f4272805d0c45 0x18221a6c87700bb 0x342648029112a))) (q (q (w 0x14760218c5e8833 0x3600688990831 0x222c43b8a5717f9 0x91a20cc83110a6) (w 0x22dc6a285250742 0x195466b84f50ba2 0x402123c37f0052 0x155a1d0c0511266)) (q (w 0xa41d0804b18b2 0x1294240800d0706 0x31ec24043a18992 0xe8407e8b1d094a) (w 0xe8626484a50902 0x545c882a90015 0x1324006837f0052 0x32bc50e451f8742))))))) (q (q (q (q (q (q (w 0x60e0c181d28aaf 0x2214445857d0831 0x5ac0c182b08833 0x106422986150746) (w 0x1427e8b210aae 0xe8428f8d0f00c6 0xe0c1bf83750052 0x5400684c9048e)) (q (w 0x60e1b183d082d7 0x5ae01484c902d6 0x5ac2528c570901 0x265405742478992) (w 0x31c1548008815f 0x541238c3108aa 0x5ae264816b0052 0x2eac03b81251171))) (q (q (w 0x2942528c13003a 0x85410989e280ef 0x2b41378288824b 0x304c00e88b91512) (w 0x110c2404247894a 0x85410982df051a 0x1940fc826f0b3a 0x60c03489950bb2)) (q (w 0xa41bf8383048e 0x2c0178908848f 0xdfc0c1802f9802 0x5ac26482470052) (w 0xdfc0148d8f001a 0x1da0c1c00d02d6 0x1de00784a5047a 0xc42092c1250b39)))) (q (q (q (w 0x60c01484c900ee 0x8f6006838302d6 0x2a042eb851b18d1 0x49411e8c210012) (w 0x9c40528077015e 0xe0c0b584c90306 0x11f2006c029001a 0x9d415140298496)) (q (w 0xce203bc3490362 0xd1446c40af8a5e 0x173c03484810cba 0x1972092c4c9001a) (w 0x3426485cf068a 0x2c54066890882d7 0x40413e8b951c1a 0x13240b58c0b094e))) (q (q (w 0x2bc2e7812500d2 0x35a066c015001a 0x3534080c02b029e 0x3340088a290316) (w 0x494253816b172a 0x132403680690b9e 0x10ac3e240cd801a 0x5ae1a3865c824b)) (q (w 0x13240668c3112cd 0x3fc09284868307 0x17ec1d7423d8d0e 0x5ac243865b04fa) (w 0x8f40c180fd068e 0x132400a800d015e 0x8f60fd894a8307 0x127a123c8df0055))))) (q (q (q (q (w 0x120418684470152 0x121a125c1830992 0x294c09e826f84fa 0x2bc4fa8e0d162a) (w 0x3342648015001a 0xaf432d42718306 0x383401883b90bf6 0x3405782710b9a)) (q (w 0x60c06684c9002a 0xaa138c4c91572 0x6bc1ca427d8992 0xac66188ce88553) (w 0x129c06684c90696 0x92c138827d0946 0x2f8c67442bd8306 0xaf432e82df8b9a))) (q (q (w 0x334264800d04fa 0x92c25184a70306 0x1a0c67440cd84e2 0x132453280cc8307) (w 0x4046798a528497 0x92c253844302d6 0x40606684c9192e 0x121c34380fd12cd)) (q (w 0x4044a785cf0b9a 0x40606684c9001a 0x53c06e80311c19 0x132400a865d1a4e) (w 0x92c25381011926 0x349c1584271819a 0x9c413e8b950cba 0xe0c264824b094e)))) (q (q (q (w 0xa8a125c101019a 0x34c13e8cd3034e 0x38340c18d271352 0x20409984a712ca) (w 0x173c2e6847f090e 0x404649824b129e 0xdfc264800d002a 0x1b12066c0cd0706)) (q (w 0x291422240d38d6e 0x32080c4c908fe 0x40463484c9048e 0x9f20c1c0cd112e) (w 0x302a123c0cd112e 0xaa46774125824a 0x33a409289bd014a 0x345ca865d0696))) (q (q (w 0x49613584a3094e 0x91c09285cf05bd 0x132400a800d015e 0x33408084a3094e) (w 0xc4c14441258306 0xeac303418384da 0x33a406a851d0492 0x31a4253814f13ee)) (q (w 0x177c0c584430946 0x349c32e424786fe 0x5400680af048e 0x128c09284430306) (w 0x2bec26480cd0202 0x128c09284430306 0x91e26480cd0202 0x4cc06a83a31895)))))) (q (q (q (q (q (w 0x173c2e684870102 0x60c0068247129e 0x40425181250886 0x132401584c9019a) (w 0x349c2158ce88057 0x345ca865d0c0e 0x20468f86f48267 0x171c4a785cd09fe)) (q (w 0x28b428e85410266 0x110c0c1802b04d6 0x31a4251812506fe 0x340578101094e) (w 0xae06684c9002a 0x1b466b84f50a49 0x1a469940cd80d2 0x1324240802b132a))) (q (q (w 0x11541cf87ee8203 0x9241fe860708a6 0x129c634833d05b6 0xac2e080690202) (w 0x132400a800d015e 0x2a043e8802e8203 0x132400685c1135a 0xbe01588b70202)) (q (w 0x49621583d50409 0x2b5c16d80091721 0x31a4253833d024a 0x1324080802f0b82) (w 0xac00a800d015e 0x18c06384548013 0x2b5c16d84c90012 0xac2e084a7067a)))) (q (q (q (w 0x260178c69001a 0x3631d877b0c6d 0x231200ac5370359 0x1d0c465402b85ee) (w 0x10441d9402f83ce 0x9b418a802e815f 0x31e2e788d4805f 0x132401782b9104d)) (q (w 0x329a080c45d0012 0x40608083450992 0xd1408085cf14a5 0x11541c785de8203) (w 0x49603684c91b52 0x2452841018202 0x60e0c4828c8267 0x17645ca845d0265))) (q (q (w 0x192080c4c90202 0x19603685df00ee 0x13d406685fd1a55 0x4ce22e8a50819b) (w 0x404264802f0ca1 0xa8c0618b0e805f 0x19745f2802f04e6 0x2184034806d068a)) (q (w 0xbe08084c90012 0xe5c5ef4125824a 0x6b62ec8a53046a 0x1cfc40e8031161d) (w 0x20420883230772 0x14004886108aa 0x4040178125035a 0x114a040c4c9018e))))) (q (q (q (q (w 0x2e04605806506da 0x2e541a485d917ca 0x1324034806d0102 0x173c336402f805e) (w 0x121a032c65b0cba 0x17fc1fe40818566 0x2074018818f0772 0x33401180050e7e)) (q (w 0x201c2408081189a 0x98416882ad01be 0x195c19480691086 0x1b4c17d82391386) (w 0xd1442989190e9e 0x222c24c84c900ca 0x404004802f10c2 0xbc26480650692))) (q (q (w 0x8c0048a168047 0x9ac05f829c8047 0x1960cf8a48805f 0x20612085750be1) (w 0x2fe2f1816b0e61 0x7ea046cd290119 0x2e5c0e840c7840e 0x1b440c281a71332)) (q (w 0x13e43a540cd9a8e 0x18bc0f785688203 0x4961ea88b5093a 0x1cea0c7c95311b5) (w 0x1fcc0c780630abe 0x49432b418f81fa 0x63c0b541258bae 0x49439881f3068e)))) (q (q (q (w 0x5ae0b481b8824b 0x62a032c5ab00c9 0x63e07e84cf0026 0x1eb42ae899d1721) (w 0x2fd452641ad9b42 0x13240118cfb0012 0x26f460541e79a62 0x107467e8a52840b)) (q (w 0xfcc1e389708483 0x2302123c06b073a 0x3f40c54249867a 0xe741cd87310317) (w 0x92c1c980be8497 0x23205fc453024a 0x8c26480bf0cc2 0x63c398408d83ce))) (q (q (w 0x79c01184c90012 0x2fe264808d1862 0x3fc17282490e19 0x4ac67f88f101ee) (w 0x1d342eb83d5122e 0x79c0118009017e 0x2fd4587408d811a 0x8c398800910c2)) (q (w 0x81205fc1e70992 0x91c120806b082a 0x20c40668032824b 0x30c40382b7015e) (w 0x4944848971198a 0x195c1208247000a 0x2fc03588d7083a 0x23400480230992)))))))) (q (q (q (q (q (q (q (w 0x281c529400583ce 0x6b468640af8e62 0x2fd41c78807017f 0x294a057c731015e) (w 0x5041eb8807017e 0x2bc4848c4b0182 0x79c01184c90e62 0x312a057c005011a)) (q (w 0x1405783d50726 0x37c1374005811a 0xcac3a786d305a2 0x222c24c891905f6) (w 0x13240048861000a 0x79c046885304c2 0x2fe1568806815f 0x1cc405789090182))) (q (q (w 0x13242c4802303ce 0xe4c0f3800910c2 0x2212057c4c908a6 0x13244e1859f069a) (w 0x2184002888b0932 0xe5c1c381e70012 0x210c5fa80be819b 0x8c0f387310992)) (q (w 0x294c2e080cc824b 0x8c39880af0696 0x30fa011c1e7024a 0x3d42b084b51766) (w 0xf5448b88b707a2 0x336004812b0bae 0x234066802308a5 0x162648005015e)))) (q (q (q (w 0x7a011c32d10c5 0x1600480050bf2 0x2641c82ab1025 0x22ba046c5cf19cd) (w 0x196a057c6c50dee 0x1de430240cd8686 0x8c42f40f58b1e 0x2b410980508047)) (q (w 0x49613682891762 0x372095c43110e1 0x114a06ec0ad18ce 0x12c20c7c39309a2) (w 0x184c1b941ad87f6 0x8161c1844e83cf 0x2ac3198241803a 0x13cc36a4247968e))) (q (q (w 0x8040e28a928493 0x55e47b85f102ae 0x7aa0e2c1af11fd 0xa3c1aa41eb84f2) (w 0x21444a4884c8497 0x9f66da82ea84e3 0x225a154c4bb1075 0xbaa158c3130706)) (q (w 0x35da159cb3b17de 0x227413a841b06a2 0x9d655c8af30186 0x31656f80c51b8d) (w 0x26ba15ec1171419 0x21ba16fc74b010a 0xaa17bc88f0976 0x13d4458402b85f2))))) (q (q (q (q (w 0xc4602584b2861b 0x20f442385a71685 0xcb626584528647 0xce63ed80050fe1) (w 0xd361df85b30a95 0x23ec57480c11961 0x2acc09b8a4086c7 0x4d209bc26b138a)) (q (w 0x6b206ec0dd0156 0x50c29341ad93fe 0xfdc224437388a2 0x194c3f143958896) (w 0x313a1cfc9270c36 0x356a1d0c04b03de 0x22e431f400b8016 0x30c1d384588747))) (q (q (w 0x9da09bc61d026e 0xe5c29988ad1532 0xc5463f8a5a84ef 0x40c1d443ab84da) (w 0x185454b84fb0182 0x18c5c943b384da 0x2ea450b83b300ce 0x9b4144809d014e)) (q (w 0xeac0b282070cbe 0xa1c5d48a17014e 0x9b418a8289013a 0x18e41fd863a80c7) (w 0xeac103805100c6 0xa2450b80a7013a 0x9b418a8ba9050e 0x19e090828880c7)))) (q (q (q (w 0x9b45c6820b00a2 0xc5431c863b07f6 0x1d440438be0813b 0x3c0338acd00a2) (w 0x18e431d83fb04da 0x129450b43ab862a 0x18ec1d5809d0767 0x2c4144409d862a)) (q (w 0xfa451e406780ce 0xc541d98b8d00ce 0x492033c06304da 0x19c5e48315009e) (w 0x11241fc85e0824b 0x32ac45c43ab888a 0xf1c45f8598878f 0x19c04e8bc90cca))) (q (q (w 0x1a2c5034125824a 0x27e42ac871b06aa 0x29644ff82ef051e 0x2f2409282890162) (w 0x18c136831500ce 0x19e04e86650cbe 0xc5447680870511 0x2b2a058c06704da)) (q (w 0x1c745df8b3d0122 0x27432f8a170766 0x2460338011001e 0xbbc0368089008d) (w 0xd446f4819506aa 0xc5405289e3124e 0x24404e865f04da 0xa22023c0b100ce)))))) (q (q (q (q (q (w 0x2f22092c26d062a 0x82e027820b0962 0x82c1d484f517fd 0x49452c80a105de) (w 0x3c0318315008e 0x9b403386150122 0xea4025820a8143 0x82e136831505de)) (q (w 0x38414381cb0c39 0x82c136850f11fa 0x494042800f14b2 0x18c03380910142) (w 0x1a2c22a40a1862a 0x21414780a106aa 0x9b418a812514b2 0x274033865f00c6))) (q (q (w 0x1b41aa40678162 0x11e0238066810b 0x2a033cc7910bd 0x1964446409d8696) (w 0x190c11386468143 0x134c268800a8163 0x271409c8bf0824b 0x72e0188ab90186)) (q (w 0x12ca105c6ad0e9d 0x112c113c3f70246 0xece2188c148697 0x134c1cb80150015) (w 0x14c40dc43c789a2 0xfa627a8b0087a3 0xfce2e585c90015 0xff60d7853107d1)))) (q (q (q (w 0x148a078c0f10909 0xfec22244118aa6 0x168c44243f987f2 0x1066245883a882b) (w 0x13d41f88c3b0821 0x107650585268823 0x114a215ca4d1ae5 0x214a221c45706e6)) (q (w 0x111e445888d12c2 0x29aa228c37f075d 0x1276247847d9336 0x2a2224fc1f7151d) (w 0x12ec4f840a38146 0x13262ec8124896b 0x196c64084d30015 0xd1400544cf9276))) (q (q (w 0x24ec26784f3868e 0x146e22f87fe899f 0xbbc174813d06a9 0x5fc2c081568a3b) (w 0x23bc4c088f482af 0x1bdc1e28571123a 0x1fc20486770d8a 0x1ce4576846f0642)) (q (w 0x1d843b286b10d2a 0x1a4c28a864302be 0x10c44a185a71292 0xddc1bc801b1396) (w 0x122c438451589ca 0x1ac03683528a3f 0x149619f8b608a47 0x2572293c3f70895))))) (q (q (q (q (w 0x134422a45418e8a 0x15b41f883d88aaf 0x9b417743f18ace 0x21603580848abb) (w 0x100e2d484030bdd 0x2acc5eb894d026d 0x1714005457584d6 0x32fc5f345878b86)) (q (w 0x6bc2988a43192a 0x18dc48086388b13 0x16665d684708b23 0x2a2cec0a71605) (w 0x16ce5f68beb13ce 0x1fda2e1c5771031 0x208c13982c11566 0x20943eb83290662))) (q (q (w 0x107c22145c58ee6 0x110e2998397115a 0x21922e3c3371ad1 0x23c544412b8256) (w 0x18e451d8590811f 0x172e1df86968b23 0x21920d4c1a911fd 0x6b42c8451f8a3e)) (q (w 0x1764005400d801a 0x134461741ad8bae 0x362d9800c8b23 0x176e15b82c11019) (w 0x80e2ed82030fed 0x20ba2edc70b1015 0x6fa2efc82d0fae 0x22408145f9846a)))) (q (q (q (w 0x8cc4a582f10632 0x107c69685e318b6 0x9cc1a180cd0cb2 0x8ce1a3800a8113) (w 0xdfc43d8d051511 0x249c41087730e4e 0x20d42228cd901fe 0x3fe04884a5000a)) (q (w 0x168c2e289271019 0x27144938b328bc7 0x3f407b814f0bc6 0x2c4c06882c901fe) (w 0x244252844519b2 0x178c2d187731592 0x346164809101fe 0x34430e83ad01b5))) (q (q (w 0x3dc07e8b13029e 0x2442228ac919b2 0x129465a40d1894a 0x9d4153884081ff) (w 0x1c6c152884084eb 0x206c13a8a8906d6 0x1114564809f124e 0x2744048882f094a)) (q (w 0x34604880ff01a2 0x34441689271a29 0x2464e681f10122 0x285a068c39b0f2d) (w 0x110c49c40918122 0x18f418383ca81ff 0x244002861883e3 0x10e458d42758a7e))))))) (q (q (q (q (w 0x19bc02088f5097a 0x1b9437486c10b06 0x2f605e8ca0854f 0x3fe29988fb01fe) (w 0x36468180a9029d 0x1e3a054c29d01b6 0x12bc56643cb863a 0x28f431b44438c76)) (q (w 0x110e22183171192 0x249c2f1c2b51035 0x2a41d3861c8bf7 0x2a60618273113a) (w 0x197c2ba82ab1081 0x17ec417861b00c6 0x18e44389271036 0x19042fdc62113d9))) (q (q (w 0x6c45da406380c6 0x30c5eb8137073e 0x7342f1882f04d6 0x18e07f80631112) (w 0x2d1a0d8c00513d9 0x18a158c26d0562 0x123c25a4063924e 0x12d60558d60873f)) (q (w 0x184c14f816d1769 0x18263c08c708bc7 0x18660928d210015 0x35c2316c0631009) (w 0x8a317c64313ba 0x8e42d884900ce 0x40a007c00f0205 0x21c54440118022)))) (q (q (q (w 0x21e04f8a8880cf 0x2a2204dc09b1511 0x3e4544409f8192 0x3ce0798a888193) (w 0x29fa052c0a51511 0x17444e440f99136 0x149613985248207 0x9ea31ec26b1935)) (q (w 0x13b41a6427b8192 0x193e5d086be869b 0x372a328c13f11cd 0x13941af465594fe) (w 0x100e272840286bf 0x20fa044c0050111 0xfc0ab46658c42 0x55e32f8658807f))) (q (q (w 0x31ca340c1431965 0x242341c4f709f2 0xcc13b468781c2 0xaac41b4277924e) (w 0x1ade49388110d2f 0x143c15a80e11049 0x1afe2d0884f0386 0x2142360c2c310a5)) (q (w 0x197c36046d18d7e 0x24840ba89988d83 0x291c39b82f302de 0x1b0442a8c071aae) (w 0x90c36882b5104a 0xe1c8510386 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2089179),(3,15089733908562725355524),(4,116560447733844),(5,13825851550),(6,5192928284428276682152650250576052),(7,981874339568910491),(8,981891931754954907),(10,1071983718196175017),(12,210474893807931214330339803142),(14,139101912670389),(15,136904634491092),(16,1121516718034165913),(17,623994323983120707270722519124),(20,72846562137745039782396073),(21,14499483149046451929092),(22,56221765983597650670051386),(23,855784546662342809),(25,11275534473),(31,61151708623732728287013357033615392772),(32,15089778950057228369924),(33,15906611389),(34,4686036005154961473596),(35,139104932552885),(36,1004406083547381919),(40,13691617436),(45,14942214005766452543494),(46,4612194985665333264454),(47,563012082405703748),(48,1765472632016846924),(49,136905305038960),(50,1612350795918270511),(51,106663500800149),(55,25502392397),(58,195721459228708),(59,1148518522038804630),(60,97318457409704),(61,4300331404681091761832755601326164),(64,1657386792662163501),(65,127242468005662085500534803),(66,139651869827254),(67,959373384130699413),(68,633902378470248627224138178743),(69,15772115107),(70,1153061708514123951),(71,7158138430403755819156),(72,139104932937947),(75,10182836931263069331474),(76,10182981046451145187346),(77,873787398689071253),(78,1148531167496429742),(79,106664910143639),(80,9445849989301513732216),(81,959373384130732181),(82,959373385405841557),(84,1121513417754468505),(87,539067419000905798761328439263165797466151),(88,210015244501039),(89,126456052383846),(93,1053941277240696884),(94,127008827973783),(95,136349643374647),(98,139650460467263),(99,1053937981793280162),(100,873801142920011931),(102,1153061707239088311),(104,130857454854339),(105,11031387167450875600930),(110,117110136316040),(112,1058472368551665832),(120,990912328102043805),(121,873801142919995547),(122,77380144857965714686623917),(124,127005875396777),(125,16644489396),(127,16711999641),(128,8523418178686975017108),(129,1148547663124029642),(130,981888635099136155),(131,76472601789873624123146395),(135,2535581008154745324392071835992068),(141,1914091971288031279),(146,17114587310),(148,873797844385079445),(149,1144034166347645011),(151,69827377897575),(152,130869688240410236721250326),(153,14228570233),(154,85772175835272),(155,1121518365288341657),(166,1585318752055590937),(167,10805821596),(168,76171182126818298717765742),(169,10805805208),(171,1148557009912447166),(176,130869835760325128897200163),(181,819750801170038951),(183,3449189),(189,1603350193733214249),(190,1603350194001715241),(191,1603343596663513133),(192,10773132750418941878306),(193,6936791021115491557524),(197,70730351788226114873680031),(198,98967322140834),(199,2089167),(200,98967590600869),(202,11476992165),(203,842270998262923327),(204,8670965130571285889173),(205,1612350795918204963),(208,8892380108699918360762),(209,106663500783767),(210,1062978719441445059),(212,127008760996003),(213,8892375579258613211272),(214,140203773485214),(216,16913473755),(217,1116991672023973949),(220,819750800968704162),(221,1035923583082487970),(222,1035927981128999074),(223,1035927981531660455),(224,70126183859670450447859848),(225,636378258068960819431539687465),(226,127008761110697),(228,139650057699387),(229,12282306713),(230,131953610522736),(231,116559507824724),(235,4685914399168258334775),(242,8892389109849510027427),(243,909835989534924979),(245,846779545894019226),(248,5152326320066331084924440629985333),(249,8670969634170376511647),(252,8781713157804248031390),(254,11216124826914795118632),(257,12080971928),(258,120960574922900),(261,3121499),(270,209463877877798),(271,1085496718383702214),(274,14295793757),(275,1135028616763580605),(277,9372081028507381448758),(281,1148531167496462510),(286,631420149132809441467375648930),(287,1657386792662171695),(288,9335043410325728043156),(290,11216124826914795126824),(291,9482765981702570786969),(292,1878059873988919331),(293,628931273101677823104461815962),(295,131955422773452),(296,9445818463006825767088),(297,131953275027624),(298,8892389112050680881339),(311,1053964373293850778),(312,108207716328594869120974906),(314,1121528264315855017),(315,136905305677976),(317,8633950029289935356063),(318,873802793932513434),(327,846779546229661850),(329,11363577187812560371741),(339,258937625823242484991772593896565196514078413247528964),(340,981884782848499766),(344,117110539198617),(345,76169337240741745947525269),(349,1080962877890953328),(350,66800088351750974822719645),(351,1062978719843958959),(355,227056332455986),(357,948299853193923863182257569851),(365,1071985918628880557),(367,64079746962663132638675095),(371,71335294344902343807885467),(379,1144052858447954015),(383,9372026955617991974970),(390,129208119943349),(391,9335110951675620638893),(392,1135028616763637933),(393,112162871140533),(400,202317723713553),(401,115461787755114508074049590),(406,14698463391),(412,8456454161),(413,4685954936513512489010),(414,132507057873052),(421,9298154428528326058132),(422,13355929156956256428111),(423,139650796044470),(424,1564831),(431,4169459615997909983273),(433,132506655146137),(439,138550679928873),(440,138554573168797),(441,8560329705974935437463),(445,1459212463857246274),(446,563009331009085466),(450,72544183207966334876762196),(453,179225630400578),(454,9445872506752915439803),(458,14295867540),(463,572025879535648859),(464,9335124487216131694765),(465,1139539913106489500),(468,70729097265500169176367258),(469,1067474072261460123),(473,37782916801080430097506354),(474,9372081028507381432372),(475,999899734268461207),(483,1148548762367156393),(485,9334867747398862741652),(488,72846377854951337586122914),(498,7343049350197241128486661276581930),(500,1085496718383702182),(504,71939757254718455763452074),(505,132507192058014),(508,15906545869),(510,1085496718316200105),(513,13578415989046484197455),(514,38387564223372725196677199),(515,210015244394575),(520,8744815164409612288203),(522,9150665994297548857451),(524,981884780566716470),(526,8560329705974935371934),(528,1080992568865448047),(532,1513271052884099148),(533,16644735128),(535,1085496718316355754),(543,15348515325923214319719),(545,1153060608600088763),(547,76776087821537072431087708),(552,1044952225498579139),(574,37782916783066031587999818),(577,918837140468826260),(587,14499559723433250127876),(589,119860995498074),(590,4612172458870298001482),(591,1058449279075770522),(592,208915598581789),(602,959367338091905177),(612,140203773485279),(614,1896084170183860260),(615,140754603008187),(619,945894395627196080871806165095),(622,15385584476995955048555),(628,1751954682080706564),(629,14765695171),(631,69822948220969),(632,1896074272699867186),(633,140201558532283),(646,23891640325),(650,8539208914063286591853024137355333),(652,140203236507831),(653,119856968712277),(654,76773726363573865208463530),(655,1144034166347645021),(656,1148544913539260591),(657,139651869827258),(658,1058448729051619482),(659,121510330736788),(662,1148554810351902895),(666,16711999657),(669,12215189625),(672,4685914399168258302005),(683,17114456214),(685,126456052408487),(686,846779546430947482),(688,138553297895597),(698,9372067488018531262617),(705,14351918195407746891782),(706,76170997623371307947630762),(707,132507192090782),(708,1085494516071678121),(712,140754603090127),(715,7527113854721228750996),(716,14130629349410131820570),(718,995395033988538504),(727,210470662604424519479910858758),(729,140754603040951),(733,104465886945443),(737,1053934680170930216),(738,54406347864620273301405737),(739,115457101728133599696740407),(741,17780270328602092265278209970992627716),(746,8671010170415783207082),(749,9372081028507381202968),(751,72544183063822002628755497),(752,112161730027669),(753,1035952721147265174),(754,9372026984762365960366),(755,628946084214071732561583390922),(761,486442641329258546),(763,1053963273782337690),(764,1035932929870856359),(765,17047691389),(769,102816619552937),(772,1058470169394167970),(774,4685968447310783823923),(776,235302065684530),(780,1153061706165346478),(783,1135043461243666541),(790,136905304703000),(791,14094393462680986837086),(794,76473450488743443173884057),(798,846777347407585433),(804,1720444884026638395),(807,873797844787806359),(808,9408920470160737034395),(810,129205905408183),(818,72544183289000886498983972),(823,14351864145614343290884),(824,1711436585461702741),(825,14499438098204019703812),(826,1769969080590188548),(827,14647012050793696116740),(828,14942159955973048942596),(829,14794631044877875544068),(830,15089787958356128956422),(831,4612194985665668808784),(832,1076489519061786775),(833,127008827957397),(834,3547457),(835,76473745605122325757730984),(836,14315015698961427202052),(837,1004406083547447455),(838,14610163604140780027908),(839,233103042428978),(840,14942204997467551956996),(841,231453774987314),(842,3416427),(843,102266795671593),(844,14610172612439680614406),(845,3514715),(846,103915929796773),(847,3547451),(849,3252501),(851,3186971),(852,3219739),(854,3383643),(855,3416379),(856,3416411),(858,3219749),(859,136901681397818),(860,179225630400581),(861,4686036004056456814651),(862,100067639099444),(863,56221802629379022020624425),(865,3219755),(871,3449141),(873,3383611),(874,229254751731762),(877,3219787),(878,14967070894),(880,1053968769662468258),(881,3252569),(883,231452701007907),(885,3187015),(887,136349643374633),(889,3187019),(894,76170997605355808047456415),(896,14094393464882962882615),(897,3449173),(898,128657088520298),(899,67405768890801585246396594),(900,9335110958272690364570),(905,3514721),(906,12080971831),(908,3416421),(909,15168135351),(911,15385282685239023853623),(913,1071985916682657955),(914,1044962120432017571),(915,1144042955796766823),(916,92919471218836),(918,3481963),(924,3481969),(926,227055728476210),(927,136351656640553),(928,8892375605648234561704),(929,9408686257138100986029),(930,1724932538856038453),(931,572019282264440900),(932,2040039),(933,815249400364548244),(937,130306423758996),(942,38387564232380473602957353),(943,76171182144862936817508547),(949,1116992771199557683),(951,1062978720179380399),(953,508967238213476393),(958,70730646706404276883505207),(961,14295793821),(962,1135026967160651972),(964,138552223965370),(965,12215189656),(968,17613853160288775911932482322849480708),(969,111230030652441563944026164),(971,1071984270166769859),(973,959381083128357000),(975,15772180658),(977,9482711950605160300746),(982,15772065955),(984,13355938164705535516714),(986,131957099831405),(988,195720318378052),(990,1720477324451766366),(992,1603407919570575428),(996,69521056871586679282237592),(998,8818115693111492984892),(1002,94569275646117),(1003,572019282264178729),(1004,878300893853974677),(1006,15121510078609214046209153087049875460),(1007,569483248557709473859642834972),(1008,14295507102),(1009,8486358058452586397846),(1011,2292105426830165765949484571869188),(1013,1657386792527724585),(1017,1058450378587398298),(1096,1148518522038853782),(1099,117111143178393),(1102,13289054361),(1103,1071986469458452675),(1104,3121509),(1106,14462598659850004201478),(1107,1071983720075411625),(1108,1582191371073917402547305542893572),(1109,2089298664070889265111775794298884),(1110,1892574),(1112,15168135349),(1113,14093884491596361588791),(1116,139104127639708),(1117,178126521458757),(1118,124807321936022),(1120,1062978719374139562),(1121,1612350796187099174),(1122,14499483139698522718212),(1123,8781708649255677542556),(1124,1139541013624758459),(1126,15772475570),(1127,66499000599488435621978266),(1128,140203705983135),(1129,3481959),(1131,1148557009375445199),(1134,9335110967619613073595),(1136,1630363545428901930),(1137,1878100562362212459),(1138,1148554810352320734),(1142,1139515171880214682),(1143,1630365194897940522),(1144,1071985917487964323),(1147,195720318345252),(1148,3383655),(1149,1892502),(1150,100617462005910),(1153,16175161575),(1154,108205871442513919176663110),(1155,208915598630972),(1157,3383679),(1158,1058467972921188506),(1159,210015244476475),(1160,210021687222334),(1161,3416445),(1162,127008492773526),(1163,129207314800794),(1164,208915598639163),(1165,104465887043734),(1167,8634080632029593223327),(1168,1603350194404778020),(1169,210015244378174),(1170,1144036913717887150),(1171,2039977),(1172,14765695181),(1173,13208440772759499882534),(1174,17114800369),(1175,38387564232380472663433271),(1176,139104396091548),(1178,113262516822174),(1179,4685968442364458041376),(1182,1695894),(1183,1148521271623344282),(1184,8781695141208057634985),(1185,1612358493171146790),(1186,196819494158374),(1187,196819964190790),(1188,1612358493171146822),(1189,1148521271623344298),(1192,1139539913106489517),(1194,195729781760005),(1195,4686036005156035461182),(1196,71939794188723605458084010),(1197,208915598811195),(1199,1148554810352296158),(1201,15503966415),(1204,1085495069049110735),(1205,14899863702),(1206,1148550411634622630),(1207,8781695141208057634974),(1210,7010609527555859275949),(1211,9445872496305608679618),(1212,8560329682332281020552),(1213,13355951675504417628234),(1214,1117025214779031651),(1215,1153060609002741948),(1216,470968576149796767899684002923542193684484),(1217,208915598639157),(1218,208915598762076),(1219,140754603040999),(1220,38387453542908282603651134),(1222,99517749035069),(1223,104465887043737),(1224,195720251088973),(1225,572019282264277054),(1227,1612358492768493606),(1228,103366375415972),(1229,14056842373115293614154),(1231,138552223965364),(1232,1612358492768493638),(1233,210563725279268),(1234,1148557009375559900),(1235,1148557009375559868),(1237,210015244632123),(1240,1071983718196240547),(1241,1720444884228071518),(1242,8892402629447102455981),(1243,1657386792662171689),(1244,11946778787),(1245,1486237360290619461),(1247,1414164371814653978),(1248,1612349146650828835),(1250,100616052613256),(1251,16712081577),(1253,3449191),(1255,13208364209366475661353),(1256,16980582641),(1257,128656686538949),(1258,1603340847884443689),(1259,15705358435),(1260,72241988714110318246510746),(1261,70729171052474814881349786),(1262,210015244501051),(1263,1144052860529279207),(1264,927846539149631651),(1266,17114833145),(1268,1612350796187099206),(1269,102266795630643),(1270,17047716089),(1271,4686036005155968368732),(1273,4686036005155095937084),(1276,855787295844245658),(1277,71939757254720105903128732),(1278,563012083210747952),(1279,131957302050973),(1281,1657386792662163497),(1283,14899732639),(1284,1153060609002922204),(1287,210015244476471),(1288,1017930627331702979),(1289,1607847196761096233),(1290,1144046262788341919),(1291,16711901396),(1292,8781695141208057520291),(1293,7822234736653147332760),(1294,999919528095088794),(1295,4685981958111276711986),(1297,210019539738734),(1298,1035927978377003071),(1299,1657393389933281360),(1302,15168102581),(1303,124808798503109),(1304,1153061708514156719),(1306,1144036913717919918),(1307,128105386811541),(1308,15637594249),(1310,139103053717676),(1311,111230030598389572188110872),(1312,99517749010590),(1313,1040435979809603753),(1315,4612194985665668546608),(1316,196819964190758),(1317,8670987641972017627331),(1319,74772227088453),(1320,116560447348820),(1322,1818819),(1324,116558635663509),(1325,1139515171880214698),(1326,131953476305008),(1327,1058450378654703779),(1328,1720444883825385566),(1329,1720444883825385563),(1332,1044949475913965721),(1333,208915598770267),(1334,92919471218838),(1335,855787295844130979),(1336,1053958868621434964),(1337,8670825501939333480623),(1339,1711487719396319340),(1340,1144050657008746559),(1341,14094393464882962882622),(1342,572017632728244265),(1343,13020618931),(1347,1040435980078080169),(1350,9372081032906099441784),(1352,8892402629444485013660),(1353,1541591888941272553707278082113540),(1358,1117012562744901725),(1359,819747494782476325),(1360,12080971897),(1362,14094370921041806483550),(1363,104465887043750),(1364,37726237701609613682603340368872850858710633857028),(1365,126455112474726),(1366,15121652085187000624538223610226065412),(1367,13208440772759499759657),(1368,2679109),(1369,104465887019161),(1370,1144041864204927194),(1371,1062180362358285082164988190740),(1372,14899667097),(1373,13577312604388932247593),(1374,15503646873),(1375,1342130966160039973),(1376,14647124667723489001476),(1377,14351949740946371952644),(1378,139654620758101),(1379,873798943896707223),(1381,128657827389637),(1382,1153060608599883932),(1383,138550546071676),(1384,9372081028507381694548),(1385,202317723713613),(1388,1117014763647205430),(1389,136355146301539),(1390,8523395661787611512982),(1392,810733705035440277),(1393,102266125508775),(1394,14499523693536048365572),(1396,132507124949218),(1397,4169446102448839639090),(1398,12765570287955625025562),(1399,959367338091946137),(1402,9150639029325103300719),(1404,1116958684661334040),(1407,8855473099851636269140),(1411,208915598368813),(1412,17114652846),(1413,98966248038452),(1414,65139311478968345111514132867220373510),(1416,71335294173754012357468323),(1419,1071986469458690123),(1420,120960977551519),(1421,12765570287405265018909),(1424,15772082339),(1425,1144036915529965726),(1426,14899650739),(1428,4169459615997909966889),(1430,215509514117186),(1431,100065961246871),(1432,86871687479432),(1434,1342104577746755623),(1435,279798931323641768027426439172),(1436,2040049),(1437,855786745484386458),(1440,990912328102273181),(1442,210015244501023),(1443,959370086871089305),(1444,208915598639149),(1445,11275534457),(1446,209463542431794),(1448,9335137999664885547210),(1449,7748737179928536990979777603788882),(1450,117572721930475793989894150),(1451,230905831194677),(1452,8707723493685574607012),(1453,9408897926320587399322),(1454,1144045709810909342),(1458,1878054926387961875),(1459,855784546460942375),(1460,1035932928931324066),(1462,131954214576300),(1463,999907981746692263),(1464,14899667106),(1465,1148557009375445182),(1466,1153061708312830135),(1467,1720444883825385534),(1469,122059616534681),(1470,25502392365),(1471,1148557009375576254),(1473,104465887019167),(1474,25636626463),(1475,1071985919434211494),(1476,55315034657844536758034526),(1484,119860593516741),(1485,995399983804268701),(1486,8855491124149307170868),(1487,8043739782374401204373),(1488,13020602547),(1490,1153060608600146101),(1495,8670771448846790983843),(1498,8486326530506013032598),(1499,1630365194897940554),(1500,120960574726297),(1501,1661896989560627285),(1502,959366237774938265),(1504,954862087989067925),(1505,71032730672951778725888163),(1506,7859159751647963676825),(1507,8781713157805590405283),(1508,1139540462862295221),(1509,1058458075168858268),(1510,8670956115124821647541),(1511,8707921672961711882405),(1512,959366238378950809),(1513,810737553594581141),(1514,100617260679321),(1515,100617462005913),(1516,140200283398310),(1517,15906545853),(1519,1148547113099509926),(1523,70126220951329077374369958),(1525,1153061708111470767),(1538,102265051635863),(1539,1080966173539803194),(1540,1747458233507364940),(1542,228706942304318),(1543,100066832859189),(1544,837768498012176421),(1545,1139540462862434485),(1546,4612172461069388365874),(1548,8707921672961711890605),(1549,572025878461775931),(1550,572025879401316411),(1551,38387453497865138430525490),(1553,572025879535648827),(1555,4686036004055584309303),(1557,106663500832919),(1558,8892393614000101343428),(1560,1818831),(1561,918833841128644764),(1563,1612347497383387183),(1564,8670992119180412764308),(1565,119860459299015),(1567,71939794188730202729169068),(1568,986405430141468826),(1569,4685968447312394436646),(1570,9408839380075791401135),(1571,819742003801809045),(1575,9335124487216131555484),(1576,130304276013204),(1577,1135028614817333420),(1578,1135028614817333413),(1582,1148554259388022904),(1584,9335137989766059303065),(1585,76170481055971204987764889),(1587,959366237238042777),(1588,121510733455532),(1589,9335137999664885350570),(1590,1040432131384615062),(1591,132506654990502),(1593,106663500767381),(1594,15503630499),(1595,126454038732902),(1598,139101912670395),(1601,936857587298926744),(1602,208915598811227),(1603,1153060609002741941),(1604,1153060609002799285),(1606,128653061988458),(1607,12215058553),(1608,8670969634721742938284),(1610,1040432131183288470),(1611,1148548761762881719),(1614,846776247359185044),(1617,855784546662473897),(1620,1040440927007817886),(1622,1040435979809628329),(1628,131406606360739),(1629,116559508078676),(1630,9445818463005819003055),(1632,15504007351),(1633,1071983720075387046),(1635,1139527815861182617),(1638,104466155495574),(1640,124809335447747),(1645,1153060609002479789),(1646,842270998262964375),(1647,119988322814695694584037380),(1650,986394983572717723),(1654,9150512907099087233144),(1659,6678523090535359725716),(1662,113812272791734),(1664,1711499812279394396),(1666,15503679651),(1667,116560716038202),(1668,8781708649257691013290),(1670,136351522422809),(1672,1711499815500619836),(1673,9372062984418702459000),(1675,76171108344370893684162716),(1676,918833840860192924),(1677,116559507521589),(1678,76775645018614514136187005),(1685,1062978719843868847),(1686,1080995317913796767),(1687,139649252049017),(1690,138554573144173),(1693,1157563659344142527),(1694,139648178307193),(1695,846777347407716521),(1696,139654890201328),(1700,1148520721598980259),(1701,126455917600820),(1703,116560447602742),(1706,16644489269),(1710,111230030679463161708249146),(1712,100617461989524),(1713,228706942173246),(1714,7047228253789777281062),(1715,563012082740985903),(1718,1724948483452756038),(1719,777501304935034428973220593690),(1724,1616862092395864126),(1725,8707921659766834151599),(1726,8670969634721742938274),(1729,139650057355385),(1736,7158196988744320671892),(1752,122608030015637),(1754,13020651699),(1757,15168192699),(1758,136351657132153),(1759,108864671596693),(1766,990912328840593594),(1769,138548666663033),(1770,106663500800151),(1773,13577366650333441122352),(1775,15168192695),(1776,102266662002749),(1778,1035927976698961979),(1784,139650191573033),(1785,139650191917182),(1786,128655075639402),(1787,113811936993429),(1790,572019281995685929),(1796,8634112146777865838632),(1797,14094393464882962882654),(1798,16644473000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475392 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b060d780f90545 0x1b4615a89271021 0x2092372c4bb0c5d 0x1afc34b46d18da2) (w 0x1ce449388111aba 0x21446038d010eae 0x1254426861b0cc6 0x212c42489e510aa)) (q (w 0x15d43684697803e 0x214235fc697106e 0x20446fe861d0a72 0x215c42686bf124e) (w 0x195234bcd070d2e 0x135442784130f36 0x357401980cb0ae2 0x249c2298457005a))) (q (q (w 0x1afe42b88510b4e 0x1afc493889d0059 0x272c39c8271070e 0x1a5c37287630eca) (w 0x213423288510b4e 0x249c01646bf90ae 0x23e4138402d909a 0x142432a8717070e)) (q (w 0x37341ba8c1107ae 0xb449384450d0e 0x1afc4258091094a 0x214417f85a710aa) (w 0x215c34b884d09ca 0x27444f6402d9672 0xb40e186b684e3 0x24b430d884d1022)))) (q (q (q (w 0xb63a48927005a 0x2920e1c3690889 0x13145a242ff8f5a 0x1a1e5f3829a898b) (w 0x1a5e6ea813b0021 0x4ee34b813b001d 0x187a34bc5771005 0x1afe16186b79672)) (q (w 0x207a2e1c5c31a6a 0x170e69a85c30d7e 0x10722bbc57710b9 0x115c22980c1017a) (w 0x9261318248817b 0x3461f980d1013d 0x181a35fc1c90059 0x8b40d58015074a))) (q (q (w 0x32540a0800b07e6 0x31bc07c852f1486 0x32c0684015835e 0x14bc1cb872511f6) (w 0xa6427b852a81a3 0x18620d5c9b1013e 0x14b6331852d0b22 0xc40558c670269)) (q (w 0x1a5c05d8607977a 0x18842e182c50572 0x11461c784508177 0x1adc05d845d0aed) (w 0x89205dc7b50c42 0x244c282862306ea 0x13d438d42258e32 0x44e089813a8aef))))) (q (q (q (q (w 0x1d822e1c79f0251 0x1ade3808697844a 0x1b463ec8bd31b7d 0x492372c45f0c59) (w 0x1ba632b8659068a 0x339237ac26b0511 0x16342518485034a 0x1c065e681e5079e)) (q (w 0x233a385c53712f1 0x105c005470d81fa 0x1c341478481090a 0x1c764898c848e1b) (w 0x25ac65c84170ad9 0x2ed42f181f713c2 0x1c9613980c31566 0x79419489111af9))) (q (q (w 0x14cc43d47318e02 0x2202393c8890e4e 0x1cee43c88870b42 0xa2c1608a371001) (w 0x14cc29f881704d6 0x1d45ce81750166 0x32143aa816f02fa 0x21ec40b800510ce)) (q (w 0x1cec210853f0b42 0x14fc6fa417d8a66 0xb0451b88028e9b 0x1d346b0853f1032) (w 0x141c4ea8175105a 0x21a4642875502de 0x220c4398819000a 0x275c210853f02fa)))) (q (q (q (w 0x5f669a85330e76 0x14fc40d82c10c59 0x5f639389e502fa 0x18740be85330841) (w 0x1086493881882fb 0x1c9e27b84f90149 0x114a1e3c3c71159 0x294144473b824a)) (q (w 0x1d46094808e8e9b 0x1dde0028091111d 0x12dc0ba81370f91 0x1ccc0b78aa90a0e) (w 0x1e343e189b70e6e 0x139c44485710fe2 0x208428f812b10e2 0x4ae41a8047005a))) (q (q (w 0x220c44486710eed 0x2224338888e826f 0x37cc594812a8a3f 0x15c443d882102fa) (w 0x1d2449388831112 0x220c09b851f0876 0x249c16088208257 0x9ac12341379016)) (q (w 0x20d4423851f8c36 0x22242b88b2906be 0x19c6441817d10f6 0x4dc33889271041) (w 0x1ee209bc8650e92 0x208422283751426 0x2614438848904ea 0x15cc432817d190a)))))) (q (q (q (q (q (w 0x22240958137111e 0x26dc444412b9106 0x5f449388210ae2 0x1d5c39c88831112) (w 0xcfc005412b8256 0x127a09bc2e90682 0x9b430481f7118e 0x15ce09e800e84eb)) (q (w 0x4aa338c0870891 0x13343aa412b81c2 0x1dde6428175099b 0x4aa3bcc3f50761) (w 0x20846f889ed13a2 0x1334642412b8e92 0x4ac15a8834899b 0x12ec435412b9042))) (q (q (w 0xbdc09788668ef7 0x19d217bc77b0976 0x19d602f844100fa 0x19d41f083770789) (w 0x16b409688a50db6 0x1c0c32186470162 0x188c3a7890b0eaa 0x176a096c4710afa)) (q (w 0x237438645ad88be 0x212a33acce5090a 0x13be40a882909de 0x47c07883d7011d) (w 0xe3431b40f18246 0xe366c1888c823f 0xe2c204840d08dd 0xdee558837a881b)))) (q (q (q (w 0x34bc2308cc71015 0xe344468ac510ca 0x18de44b8d82871b 0x2e845dc82b118c5) (w 0x219431b837f1b06 0x2234230845d1016 0x68c047438d871a 0x1441c787788c6f)) (q (w 0x112c3c18033014a 0x2923bcc897088a 0x9ac145877b8f3e 0x1f6422547818312) (w 0x2da4559478d86fe 0x1fc23c7c26b17ae 0x1e1c45447a9825e 0x11843ff47b58f76))) (q (q (w 0x1f461eb8db48f8b 0x1122095c9270255 0x1a0422b47db814a 0x13d41cd852b08a6) (w 0x1a061bf844a8a57 0x181407a822900f1 0xad43e740798ace 0x8a616187e881eb)) (q (w 0x1f3e16187490fd1 0x15f42fa871d0e69 0x190419c807100e6 0x1f7c3d48b390fca) (w 0x15c01a80390f9e 0x1f940298055006e 0x288c55340719672 0x273c0c987d301ea))))) (q (q (q (q (w 0x1cdc4e584e51286 0x169c19087331216 0x1c43f689d10fca 0xd401c87cf0fbe) (w 0x14c02a803700ae 0xd44f287f0806b 0x1f8201ac0710fda 0xde55c89c50272)) (q (w 0x22c201ac0350451 0x72c3e9403989f6 0x1f2c16282af0f8e 0x6042844053806a) (w 0xd449387ca80ab 0x21b201ac0530fd2 0x1472029c86b13a2 0x15e034806b026e))) (q (q (w 0xbac52f879f0191 0x1a0c1444071868e 0x6bc6568c6d17ce 0x98c66f407384d6) (w 0x3d615c879c8193 0x8a646381f71a2d 0x1efc3db821d1909 0x1432f86630f56)) (q (w 0x1e9210ec025004e 0x234c02387651356 0x4bc2d389430f7e 0xc8610e87c3004a) (w 0x7c26e87010f65 0xca425b84bb0f56 0x26ac3228643005a 0x145c39088d30eca)))) (q (q (q (w 0x13942878025004e 0x31a219cc9d10f7e 0x339405284a30b2e 0x246a052c01f0e62) (w 0x191c3d08329013e 0x2943d584bb141e 0x143c045861509f6 0x68430e40a584da)) (q (w 0x277448784b70f56 0x234c3b280a50f4a 0x1ecc4a287c30a1e 0xc843db83390b62) (w 0x1f0c01280270f3a 0x249c3cc4025843a 0x9601282b5004f 0x29601282b90f75))) (q (q (w 0x1e844c78d3b1571 0x1eec16282af0f2a 0x9431080a50f3a 0x331c22e87a68343) (w 0xb1416187950f32 0x2943ce80250f76 0x1e52012c1a10f7e 0x2f5c07a40a588c2)) (q (w 0x29fc5598145126a 0x2ae444e838f0726 0xabc3d040f5814a 0x9430d87bb01ea) (w 0x195c6958124804b 0x3fc3ca40f58cb2 0x9c01287af0582 0x14dc1cb80bc804f))))))) (q (q (q (q (q (q (w 0x3fe1f9896e817b 0x29401280bd0f5d 0x963cc80270f76 0x9401382c30f75) (w 0x2e840558680804b 0x1ab44d9812c804f 0x11f4311874f1216 0x9424a84310afa)) (q (w 0x13e40d140a5806a 0xd8c1cb874108ae 0x4a40d180d6825b 0x68609d845681af) (w 0x8762b6841707e1 0x214a190c53d075d 0x1cfc40e43398ed6 0x9401a898086c7))) (q (q (w 0x11f601a8688875f 0x1a3226ec0351189 0xd40204641806a 0x1a0601a86908083) (w 0x16a33dc0350cf5 0x19f202dc025006a 0x160a33ec025006a 0x1a622c1c035004a)) (q (w 0x2292344c025006a 0x19ba346c025006a 0x9433b466f804a 0x9401a8aac8cef) (w 0x19ce01286728d23 0x19e2003c025000d 0x9459b4679804a 0x125e01a84968d33)))) (q (q (q (w 0x2b92380c0251585 0xd42d7471d804a 0x9456045af804a 0x9401a8aa88e63) (w 0x1dae01a88aa8e83 0x43e01a8025021d 0x1e56012803516a9 0x1f72274c02509d1)) (q (w 0x2c323ccc025006a 0x623cec025006a 0xd43f34019804a 0xd454947a1804a) (w 0xae01a802a8f4b 0x172a01fc035007d 0xa9a2e5c035004a 0x1ed2153c025006a))) (q (q (w 0x940644035806a 0x3262c1847c804b 0x1a223d3c66f08f9 0x124432047a98cee) (w 0x1eae23a84730e62 0x2ed23d7c3390e79 0x29fc0c38189158e 0x1ed60fb8bae8f67)) (q (w 0x8ce2ec85d70465 0x31722d5c5ab047d 0x35922ebc0c31122 0x176614f829d0326) (w 0xf3c3f980f100a1 0x3c607e82eb1676 0x21fa3dbc259153d 0x3f42fb4415882a))))) (q (q (q (q (w 0x1ac0c581450e0e 0x3c458c418b9b6a 0x36d40a281430e0e 0xd4459d40f18316) (w 0x3f40788a1d1b6a 0x50e05d862281e3 0x7bc60c82150091 0xf5c27d8b1918d2)) (q (w 0xcb2024c0f103e6 0x3f403486dd04de 0x5f420a40498092 0x1444204897a81e3) (w 0x1d8c3b089cb0d2a 0x13b42d384050c86 0x8560a487a08317 0x30b204ec3490139))) (q (q (w 0x9be25685950706 0xb42196cb5912e9 0x9ac5a342d18056 0xc460278310880b) (w 0x91a20aca7f0545 0x11f2123c61b004e 0x17241b945f78de6 0x2ba445688fb0a5e)) (q (w 0x48418e828886e7 0x79e0f38db48b93 0x13bc2e2872510d1 0x2af443385a70392) (w 0x14c0958927102a 0x146a277c51b0c2e 0x13be27780470aea 0x219c097853910d5)))) (q (q (q (w 0x146c0958abd0c3a 0x2052277c4ef10de 0x20ec28dc9270556 0x147c41444ef89de) (w 0x205416082b50ffe 0x216428d883b124e 0x277c43344ef89de 0x17a4277886f025e)) (q (w 0x14c4f644ef8256 0x3332029c61709de 0xaac41d44ef8682 0x147e08a85248a37) (w 0x29da30bc92d00a5 0x26dc39a8913044a 0x2054434817d09ce 0x185c435857d124e))) (q (q (w 0x205416087fe8e0f 0x59c2c247bb924e 0xa2c3a5844f032a 0x187401383ad168e) (w 0x18843dd80dd0156 0x205415a88290e0e 0x13f41144167924e 0x1c1c14580a70b86)) (q (w 0x1d5c39c89b70b3e 0x1d24433892102ea 0x205415a88290c42 0x29dc3aa816f124e) (w 0x185c435857d02ce 0x8a4135851a8453 0x249c40a82b51052 0x8a44cc851a8453)))))) (q (q (q (q (q (w 0x1d24433892102ea 0x249c40a82b51052 0x59c53b875502de 0x1ffc30b886b0afa) (w 0x59e0b3885908be 0x14c0b389e510dd 0x74c10681d480a7 0x17c415388ba82cf)) (q (w 0x16844bd87b115a6 0x354088808e83a7 0x14f421683b881ab 0x31f408381ea8223) (w 0x41e2568a3d094a 0x28f20eac4af1261 0x132c20e41eb840e 0x292a106c8ad072e))) (q (q (w 0x1f4438642298732 0x12941d180f71682 0x24fc089891a854f 0xbec37a802d0686) (w 0x45409d411385e6 0x1a41a389da8733 0x10760928b7a8773 0x2b3a0a8c17d02a1)) (q (w 0x14cc29f80e10a7e 0xb0451b8808885b 0x5bc28381750516 0x54455d826b0e6e) (w 0x14fc40f88811a6a 0x14cc43c84e5110e 0x6ea0a8c42d0a72 0x5441b7416382c6)))) (q (q (q (w 0x35a0a8c53f103e 0x34640b940398072 0x159c2fc83c906e2 0x7dc39188f107e2) (w 0x290401c801309fa 0x4e00288d104da 0x187201cc22f02d5 0x19cc59640d782a2)) (q (w 0x251c4e0840302a3 0x11220b5c7210e6a 0xf642b441738966 0x149448b800a86df) (w 0x160c60443f199ca 0x11f2203c407085b 0x69c3da451b8f2a 0x46608c81528a67))) (q (q (w 0x2920a9c6210b59 0x54c031812f0efe 0x10ec00f80530976 0x2963a48b390256) (w 0x3b20a9c40709c1 0xf1203ec07d0216 0xd741f0825f058e 0x1f4084844101da)) (q (w 0x2cec35486db00a2 0x102c06f899f0d1a 0x11bc2388b530652 0x1ab432380b1098a) (w 0x1d3c4f987031216 0x18844c183070eaa 0x1f625d84310932 0x30c51b8a3901b1))))) (q (q (q (q (w 0x38433240b18c3a 0x80c3e481750226 0x1424c843b124e 0x29449680a50162) (w 0x36600281128163 0x44e05285190161 0x29408985210249 0xf1424e40b18162)) (q (w 0x1be434685a1097a 0x1c339840302d6 0x46c132837706f2 0x17c0ad89cb0e72) (w 0x1d543ab8913182a 0x1264642857d099a 0x24b441741138862 0x20ac3ba8d4b0226))) (q (q (w 0x29400280531046 0x2d5a08dc7490162 0x14c21884990d26 0x266a0adc0a5000a) (w 0x15bc2b6862b0776 0x3d432c82311bc2 0x170425b81250dd2 0x14c27189d712be)) (q (w 0x27aa07ac663000a 0x126407a815b0a5a 0x29400280530862 0x3d608d87490162) (w 0x15f426687b71829 0x10c424c86e509ca 0x2c4052800500a6 0x30542be862c82b7)))) (q (q (q (w 0x14c218849908be 0x4d20b5c0a5000a 0xc408481c11782 0x17c0ba8d4f0b5e) (w 0x96412f8841099a 0x13940ad853f02d6 0x46c07a84990876 0x1402980b10e92)) (q (w 0xa9441e40f5814a 0x2c43a4811b01ea 0x42649680a481eb 0x141c1ae81770cdd) (w 0x46e28684e900be 0x5f437b85430789 0x8040bb8a470cee 0x1e846f28356826b))) (q (q (w 0x11041ae813511ee 0xc0408d86a1012e 0x1d2405884310932 0x1c0c08480f504fe) (w 0x5bc286875b0d0a 0x14c21d8a770eaa 0x1d0208dc0a5000a 0x17c1ae83c50b4a)) (q (w 0x11f434c86f309d2 0x5bc22f850d0236 0x3a40758b1b0eaa 0x29dc3a786ad08e2) (w 0x109c01684990876 0x14c218849d0802 0x46e26f80a5000a 0x4d6200840b0cfd)))))))) (q (q (q (q (q (q (q (w 0x25c11086a30d11 0x109c220867f0bea 0x25e24c813507c2 0x25c08d87a10be9) (w 0x9fc30e8955026a 0x5bc24e845f01ea 0x1d5c39c87550e06 0x11c407480eb1636)) (q (w 0x10ec53b874f0d5a 0x14c01684310932 0x25e2be80a5000a 0xbba089c4e50225) (w 0x4c0be411b8ae6 0x44c40b40138b3e 0x4c4db8135901e 0x5bc39c8955124e))) (q (q (w 0x32142be87550eae 0x1402986210c3a 0x4243a480b1014a 0x44a04bc0f5012e) (w 0x25c3fc88010eda 0x1d24058800500a6 0x28fa04bc45f014a 0x117c26c8a270026)) (q (w 0x32142be87570e72 0x2c431082fb005a 0x1402981090e92 0x3d404b8927014a) (w 0x15f43f581348027 0x189c3ab873909b2 0x5c22040f58932 0x2c407a40178036)))) (q (q (q (w 0x5c04b89270e92 0x4c31387550e06 0x29400280530862 0x4e08486e50932) (w 0x6fc2fc82370e45 0x4a4080401b837a 0xa3a04bc4f909ee 0x2cbc224844b044e)) (q (w 0x2c26a8455188e 0x2c612f80ec814b 0x3d61de849308dd 0x209a080c1e51af9) (w 0x18d44d34109931e 0x4d6644831504da 0x56e2c88a310c31 0x105c2b482d70c71))) (q (q (w 0x2c2e6858b11ae 0x235a0b5c347068a 0x3ec04e817784a2 0x28f410781d5190e) (w 0x173c0928b72837f 0x23320dfc1bf16fe 0xf040e941c184d6 0xb04493880e83a7)) (q (w 0x71c4a141d58ff2 0x5bc4e585150a12 0xc8c4938763101e 0x139441d84190552) (w 0x211c3a4883d003e 0x21144e888410cbe 0x71e30d88390026 0x2112110c927181d))))) (q (q (q (q (w 0x91c420828b0eee 0x1d2441e8539004e 0x71c05580211076 0x88441140218c3a) (w 0x692010c1d50042 0x69625282a70c62 0x19d20e3cba10c11 0x110c25281a51b6a)) (q (w 0xe0c0518050834b 0x2f9a0eac4450892 0x9e45e142218532 0x1404012873c844f) (w 0x235c04e423786ee 0x1984046812516e6 0x9461cc82e8811b 0x14c43682b91051))) (q (q (w 0x21b430387c48533 0x21b424d829900a6 0xb0c40a429980a6 0x14e029886d0532) (w 0x2a142c2850891 0x8e611c8145083e 0x4dc14cc39905e1 0x13ac3ed413784e6)) (q (w 0x75627581d4854f 0x135209fc13f0771 0x3a154c41f142a 0x12bc08342c7822a) (w 0x325c0fa8124820f 0x29540d143019296 0x19840b58658860f 0x198409a416b8b82)))) (q (q (q (w 0x2740618556826b 0x24540944323931e 0xa8a1aec1b50e96 0x13dc13d809f15ba) (w 0x9cc38d88cd09f2 0xe0e27e8bc684f7 0x2ed2030c4dd00c1 0xe66135829f1436)) (q (w 0x85a11fc5a5047d 0x28f40ea43b9849a 0xf041de87a6878b 0xf86095888c877b) (w 0x222203c02d10a5 0xba2044c9d10cbe 0x26dc210411b8236 0x46c0ec854d10fa))) (q (q (w 0x244139863f0ade 0x205a08dc9d102fa 0x274443a8773124e 0x20ac439801301ae) (w 0x4c06b89d102fa 0x135432f8bea8817 0x19541c984ef0016 0x22c27d8b71013e)) (q (w 0x320a20cca170e36 0x13541b5889d0826 0x1c6c48f84ff071e 0x2244938a1716e2) (w 0x542210c7490832 0x1fc4a3840906c2 0x1ac400b8aed08de 0x1d8438189cb0d26)))))) (q (q (q (q (q (w 0x102c21886430ec6 0x10840aa83850916 0x275c044812b0976 0x14c3a4841902fa) (w 0x11c4e88927142e 0x33632f80cc802f 0x32ea0a8c0131a35 0x249c1a181510212)) (q (w 0x27b400b80d70026 0xb640474017802e 0x1e7c045809e8213 0x5b430a415184e6) (w 0x27fc08d416d84e6 0x9cc08389d10c7e 0x26e208dc9d7002e 0xad42ef438584e6))) (q (q (w 0x9cc1c282f10652 0x35c02389d10256 0x1a7411343858bf6 0x11c1c284fd093e) (w 0xe160b685fb01ae 0xa8a205caa51c15 0x9cc18c82d90276 0x13f40c882268633)) (q (w 0x11c31f811b0b26 0x1a5400b8273020e 0x46e3b287390ec2 0x1d1a113c4fd044d) (w 0x2edc0c5823f03a6 0x169c0bf88190ae2 0xe14406881b0ee2 0x1ac40aa80170876)))) (q (q (q (w 0x1c643b287390d2a 0x1a7411383190ec2 0x14c4e8840b0236 0x17ec06b80470256) (w 0x1714439411b82da 0x35c4e8887502fa 0x1a744a8819083a7 0x74c40b4191844e)) (q (w 0xb240c884bb0236 0x41c023812b00a6 0x5c13985fb01ae 0x46e682892702da) (w 0x7bc10b832d04a5 0x1e320b6c3170b26 0x12c0b684ff0152 0x2744493818d078a))) (q (q (w 0x5c1398615008e 0x2a62fd80d70236 0x115422b891f1645 0x46c30a84f7013e) (w 0x2a6054857704e6 0x2f640b4829914dd 0x3334054834304e6 0xa7208dc0a90686)) (q (w 0x2a40b6c2730686 0x634668809e831b 0x5c139811b0c2a 0x6460918326831b) (w 0x8bc0dd88cd03f5 0x24fc08b813b0546 0x74e1a182731296 0x8bc0dd88cd13b5))))) (q (q (q (q (w 0x2a9c48d813b05e2 0xc440e981230322 0x634054834304e6 0x1d0c00541bb8236) (w 0x110c20f813f062e 0x197c0ab80cd147a 0x9cc0c6811b0376 0x3360548343002e)) (q (w 0x5c32f84430111 0x2a41a180cd150e 0x24fc1a584488113 0x35243cf8dd518e6) (w 0x9cc066829d002e 0x22604480a90686 0x4ec02581150479 0x352414e808913b6))) (q (q (w 0x2a41a180cd0c06 0x2440d8408984e6 0xfc2054c0890123 0x124054879f1642) (w 0x5e13980170112 0x1404581a513d9 0xfbc1f6844c8093 0x2262b1855d0626)) (q (w 0xc4a054c1ad16b9 0x3362ae85690ea6 0x2a406682d70511 0xbfc04781410112) (w 0x1e7c00b808b1162 0x123c022408984da 0x4ac4e880d700a6 0xbbc1a38a1505e6)))) (q (q (q (w 0x5c2cf855f0152 0x13d46da80490652 0x64412540459b76 0x19c404783110282) (w 0x21e6da8017010e 0x12404383510149 0x5c0428db50112 0xa3c4648568810f)) (q (w 0xb5c2b440a58462 0x30e405188b90746 0x28f4052800b0282 0x5c04280870e12) (w 0x1160228dbb1b6a 0x2a052c65f0885 0x1141a38345031e 0x49461d8452808b))) (q (q (w 0x124043899f068a 0x1142b182ef0112 0x1112043cdb51b76 0x110c63e863307da) (w 0x1142b182ef010e 0x1352022cdb51b76 0xdb41e9845309e6 0xb841a880a90ada)) (q (w 0x5c022879f09f6 0x167c1cf40458092 0x11604580448093 0x21e042841711c9) (w 0xf645cc83ef0899 0xcf42b480870113 0xed417b81f0810f 0x1d4c0288213051a))))))) (q (q (q (q (q (q (w 0x4ac04485690ade 0x185427a82d909e6 0x4f4054808701ae 0x22c672806701e6) (w 0x11417282e30f3e 0x1d4c2b44087802e 0x339404384b30792 0x4f4054844901e6)) (q (w 0xb8c3cf8067002e 0x21e02282e50116 0x22e4256808506dd 0x2a42248087014a) (w 0x22c672806701e6 0xb8c172813d0f3e 0x5ca022c017008a 0x1140288613061e))) (q (q (w 0x26d43af844a810f 0x1440438dbb189e 0x21e02284491736 0x2261fd83ef0ad1) (w 0xaca043c449010e 0x31f430984fb00ce 0x1c8c4ac85670626 0x29445c84b2814b)) (q (w 0x21c0228b9b0112 0x36d40e1856c8113 0xbc2044c0890c26 0x224052c79f00ce) (w 0x21e0228723010e 0x2263cf8ce505e1 0x2243098d091b69 0x21e0228723010e)))) (q (q (q (w 0x1c8c3cf80670891 0x19c0288527008a 0x1c8c3cf81ef01e6 0xaca054c087008a) (w 0x28f4054879f05fe 0x112c043804503de 0x7bc091805107ee 0x11405482eb010e)) (q (w 0x1c8c04381ef03aa 0x1e0c02840a9808a 0x3362b2889f079a 0x14408dc37f0f05) (w 0x184c6da80cd07f2 0x21e04381ef0152 0x2a60258b9b0755 0xd9c22984c91a81))) (q (q (w 0x11e418840cd888a 0x79a09fc36708a6 0xcf4066813f071e 0xbb405480511172) (w 0x154c5ed86151b76 0x1142a883f90aaa 0xdb40d040a9810e 0x184c6da8c191182)) (q (w 0x3360f782e905da 0x22c16e80890965 0x33418b81ef009e 0x12ca044c0450152) (w 0x22459d8db51182 0x33418b81ef009e 0x3062044c0450152 0x2943098db506d2))))) (q (q (q (q (w 0x7bc04484450892 0x226054808b008a 0x1e7c27d83cd05cd 0x251c059406780ce) (w 0x190c4e387631396 0x12dc264812b0552 0xe6c00580c108aa 0xafc62087d9070e)) (q (w 0xf3413681e70452 0x5c3cf84fb0702 0xe5403380870b3e 0x22c054808900a2) (w 0x36d44ec8dba814b 0xe5403380a50167 0x21c022808900a2 0x2ca033c0a90116))) (q (q (w 0x22c033811b01e6 0x114a022c087008a 0x132432d406789aa 0x82043c6e90466) (w 0x22602380170e2a 0x249c409408b924e 0x4c00b80210556 0x114045c08b01ae)) (q (w 0x1dbc20885d4808b 0x2e7a052c4f503ea 0x1502054c2f10ca2 0x8409586bd0976) (w 0x11c02289d7002e 0x14c2188749124e 0xd7a023c9e5142e 0x217c42d881314e2)))) (q (q (q (w 0x4c02380d68167 0x1d2400b80210166 0x11e022817d124e 0x5c01086b70255) (w 0x2ec023874913ae 0x5c405440b3808a 0x1413686150ef2 0xa940c784f30f26)) (q (w 0xdd4222844b0622 0x29ac3aa816f0a0a 0x18840be80170042 0x1cd4059800500a6) (w 0x11c49380bb044a 0x11e022874913ae 0x249c023808901ad 0x289434b8644808f))) (q (q (w 0x5c296812b13ae 0x22c02280bb0e92 0x22602389d101ae 0x142c08681590f49) (w 0xdd43128b7d0a9a 0xa940b789130d2a 0x1d8c3b083e3088a 0x19144c487710912)) (q (w 0xcc453e877d12ae 0x4ac49389d70042 0x2ec3a480170a5a 0x274406b808b008a) (w 0x82044c089008e 0x22470480170556 0x11c296812b0e92 0x31a00bc927008a)))))) (q (q (q (q (q (w 0x2d344ad404582ca 0x5c35f404789ca 0x22e30980968113 0x25e3d5848d08e5) (w 0x2a602580a70795 0x7640ca898d059d 0x1ee03d885a8167 0x15ac20f8b250165)) (q (w 0xeec27185e70aca 0x122c218846f03ae 0x1ac405488b900f6 0x12ec3de87610d5e) (w 0x91c130801f00a6 0x19a401080c500c6 0x1d2430d857504e2 0x249c00b802d0256))) (q (q (w 0x2ce0a5821480f7 0x35c00980e10011 0x1d24493861b0cbe 0x3154227400980f6) (w 0x9c1d68b470516 0x2ac30e80dd002e 0x2430d865f018b 0xa0c3bd400980f6)) (q (w 0x249c3a480e080f7 0x2649380090f16 0x19a063c9270f15 0x23f455385230282) (w 0x144c2888193070e 0x12ec31787631396 0x1d244eb80170256 0x19e004817d08ca)))) (q (q (q (w 0xdd44cc87890f09 0x5bc283850502ea 0x123c06c86290eaa 0x19c32f80d71a6a) (w 0x32ec30d861d0a72 0x5c23280c7124e 0x19e3a4800913ae 0x1412048c0090121)) (q (w 0x2bac2b885ef149e 0x5f40198df5039a 0x1cdc00980d713a2 0x98439e87170d26) (w 0x1d244eb8017005a 0x19c21880090042 0x31e493809100a6 0x3a41b084090f51))) (q (q (w 0x1ac44aa8aed08de 0x1d84134860d02de 0x12ec3178c1f0ec6 0x18741a9812b0432) (w 0x2a9c194814113ca 0xe6416f81551436 0x5f4063826b124e 0x122c21880d713a2)) (q (w 0x14c033843b0026 0x275c00b802d0122 0x205a033c7490012 0x200449387490582) (w 0x19e3a480670123 0x1d72063c00500a5 0x204c32f812b0976 0x5c016802314e2))))) (q (q (q (q (w 0x186c004817d00c6 0x7c0298067124e 0x15d401040238e92 0x197c09584bb03ae) (w 0x8c009843101ae 0x5c016801f00a6 0x1d2430d800913ae 0x91c062400980ce)) (q (w 0x2659c80670012 0x1e6404b40238112 0x2468d882680c7 0x27940114067924e) (w 0xe9c44e4023924e 0x241201bc61d006e 0x1b445708a7f070e 0xdd43c1844b0f1a))) (q (q (w 0xdc15d84e500be 0x1d544e5818f013a 0x14029848f120e 0x35c6f08b391a3a) (w 0x24011850f002e 0x115a011c067124e 0x377c1cd852b052e 0x9da033c4f5119a)) (q (w 0x242044cb39157a 0xde0118089006e 0x216c55e85350405 0x8e0048023006e) (w 0x2400b865f0019 0x7c00980d71672 0x724011843b0112 0x2400b802d124e)))) (q (q (q (w 0x844938714801b 0xe34004c009001a 0x246868806801b 0x331c1898c548027) (w 0x225c1fb8b4717a2 0x3ac07383bc802f 0x243c3885310fe 0x7d419f8028803f)) (q (w 0x121c0cc808e8043 0x27ea011c1450282 0xef2014c4fb05b6 0xb1c178402d84be) (w 0x4ea01bccdd05d2 0x9444ed81fb0096 0x26e401b404b93b6 0x141a1816d0096))) (q (q (w 0x8bc5ec403784e6 0x1b41a18005026e 0x454008404b806e 0x6dc17482f10dc2) (w 0x12c1518077045e 0x9cc002803700d2 0x5bc4ea40378686 0x27453f8ab28097)) (q (w 0x30c22b8393071e 0x323c05f884280ef 0x5c5dc40898012 0x19641f78c3e802f) (w 0x336c31c8ba5003a 0x162c330816b0b82 0x13ec4bb8c6a8123 0x83c1048177189e))))))))) (q (q (q (q (q (q (q (q (w 0x17040028123063e 0x2824048858b02d6 0x2462c589a70cc2 0x325c180851f0249) (w 0x4943298a72817f 0x33600480fa818b 0x13d405289690015 0xdb41b48320814b)) (q (w 0x8ec10e856d0036 0x13cc005865d03ea 0x6e2e088d1000a 0x184c27d80f305e1) (w 0x2c00d872303ea 0x17fc052818f09e6 0x56c05f85fd0c02 0xcf42e0800511a2))) (q (q (w 0x2fe0d180888037 0x13ec30980a3011e 0x29a421540d789fa 0x112206cc009145e) (w 0x36405180d7022e 0x13ec27e823b037a 0x2fc22a40d78ab2 0x13ec27e80d70ca6)) (q (w 0x27c45e40d78016 0xcf42e080d70692 0x17f427d84fd0b1a 0x35e00585ff0c02) (w 0x36661584d308a9 0x33f406ec09f08a9 0x36406b84d10cba 0x170400d84fd09f6)))) (q (q (q (w 0xe941d3860a81af 0x494116845701aa 0x170406b86590cae 0xcf430984fb09fa) (w 0x366004842a81ab 0x23c08b80d50892 0x13ec27e8613067a 0x16cc27e84fb017e)) (q (w 0x26c21540bf81ae 0x13f427d80bf0146 0x4a04dc009067a 0x374c44540a3945a) (w 0x2c2c0d381c6817f 0xae40ba845103a2 0xb0c283842b0fea 0x24230880109ca))) (q (q (w 0x29ac3aa816f0146 0x17fc30085fd0136 0x14c2b780890b66 0x2404880bf000a) (w 0x36f401386148147 0x1052013c1330012 0x2b8c1c9838f013a 0x30c22b8c3b0ada)) (q (w 0x2182013c005004e 0x207421880cd0c0e 0x1d3c03b873f0f5e 0x222c43b8a6b09ca) (w 0x14c04d80a3004e 0x15bc04885c1000a 0x2400d858f0b1a 0xfa4571842e804f))))) (q (q (q (q (w 0x9c4c385fd0822 0x6e002858f0036 0x1972013c4f512d9 0x14c40dc812516de) (w 0x5a40278c3b043e 0x140138ae3045e 0x40c2e084f50ace 0xf445ef40278036)) (q (w 0x49465480a5192e 0x9c1c1876f11a2 0x9e00d85c1000a 0x2a04dc00906c5) (w 0x197439d8393140e 0x10aa051c5c1024a 0x194c22a84450346 0xf641f783eb197a))) (q (q (w 0x34ac6bd84fb1732 0x1a40fc8005068a 0x28c036801b0b82 0x14ec04d406d8012) (w 0x2960048e0c8147 0x263c5a586ef1039 0x2403680a3014a 0xeec105847280db)) (q (w 0xbcc2b480df0c4e 0x49406281f516b6 0x13ca052c00500a6 0x29405fc65d1862) (w 0x1454e815b04da 0x1704048801b1116 0x12dc05f401b8012 0x10aa00dc5c10036)))) (q (q (q (w 0x10c43d780a58396 0x1d3c43b84e510c2 0x2fe00488531232 0x9ac4cc807b0511) (w 0xab41888c531086 0x181c3d68807054e 0x244458a9d017e 0xa2409e810480f7)) (q (w 0x27c17f808f053a 0x1eb4002826b0f3e 0x14c00d807a817f 0x14048806d004e) (w 0x325c0108124800b 0x4a00dc06d0b82 0x1600280cd00ee 0x118415c81cb0fed))) (q (q (w 0x8600480a48027 0x4ca009c013017e 0x1ee64780278c0e 0x3ec03680050026) (w 0x24002806d0026 0x4c00d80fa8027 0x1ec03640918012 0x244009801b000a)) (q (w 0x2d24450817a800b 0x3f40f980228027 0x8c005401b8dfa 0x8e48b828f121a) (w 0xa607b802919c9 0xf3c5e683130045 0x7942b08029090e 0x8a036c26d0202)))))) (q (q (q (q (q (w 0x15840c8890d1b6a 0x3242011cd7d0052 0x26d407b82ef0086 0xe0c54881f704f2) (w 0x243413e407b89fa 0xa401185610322 0x8e036807b1afa 0x4042c385610035)) (q (w 0x6e0f2826d0046 0x95467281290c6d 0x6e13681e50036 0x7d46728db5032d) (w 0x1b7412a8aa50c8e 0x29e43e64029896e 0x242c0148ab90046 0x6c0d986270e9e))) (q (q (w 0x218424c800507c2 0xd5200dc0091116 0x1fc55c80ed024e 0x11f4349828f0d4e) (w 0x139406f826d13f2 0x20c4179830900de 0x260c31384a108e2 0x1d8c3b089130d62)) (q (w 0x10c416484990f0e 0x8e00483e10976 0xf840118a0f15b1 0x1f441840238012) (w 0x210c1948273131e 0x12ec1648a0f0c8e 0x2272014c00900a6 0xa3c26a83550836)))) (q (q (q (w 0x37c13689f90d16 0x189c238883105e6 0x1d8448986b11306 0x10c425d80230052) (w 0x12641f0801b00a6 0x21dc002842b1116 0x6e00488611206 0x1cfc1ab81fd059d)) (q (w 0x1b4c34286c90672 0x1d3c3ad85831572 0x16f425b84db0982 0xcbc17d8919081e) (w 0x6c42984471836 0x1264215890310ee 0x17a4445886107c2 0x21da00dc009000a))) (q (q (w 0x2440340238012 0x1b600488308053 0x19b2037c00910c1 0x24445407b8012) (w 0x246004866680fb 0x210a052c0091109 0x2443f40bf8012 0x35e004866a81ab)) (q (w 0x2072070c0090f0d 0x244be40eb8012 0x3ce0048af881db 0x35ba07dc0091a25) (w 0x2454641018012 0x4160048d548207 0x1cfa086c00914f1 0x2467641178012))))) (q (q (q (q (w 0x48e004861e8237 0x2b6a050c0090141 0x2401a412b8012 0x4de0048338806b) (w 0x1eba09dc0090bad 0x240df413d8012 0x260048af4827f 0x14c44a086130b11)) (q (w 0x55e0e580cc82ab 0x56e16287f71542 0x1c2c0b38b6d1485 0x14a07cc1af01f2) (w 0x8e422d4165890e 0x184c53f839b1986 0x59e0d78c950542 0x3e20b4c2b902b5))) (q (q (w 0x59a07cc0310a6e 0xfcc0aa416b8186 0x5c664680d482db 0x41a0b9c4f90351) (w 0x12b4494410784f2 0x5de6e9807c82eb 0xf820bdc2790a65 0x13c2cb417d9a5e)) (q (w 0x64614a8220831b 0x4b207ac43101e9 0x83455a412d817a 0x65e2d185c4832b) (w 0x14a01dc03b007d 0xf5c029403f879e 0x68626380528333 0x14a0d1c3d500a5)))) (q (q (q (w 0x12a402941a58996 0x6a62528052834f 0x14a07ec0fd00a5 0x11e402940f781ee) (w 0x6ce23d80528363 0x14a0dbc4ab00a5 0x128c02941b9894e 0x6f623b80528377)) (q (w 0x14a0dfcce500a5 0x11fc02941c38902 0x14e2428052839b 0xf720e9c46507bd) (w 0x119400841d588ca 0x3e232800e8023 0x13520f2c4650961 0x119425941e788ca))) (q (q (w 0x4b655e812c83e3 0x263a01dc03d0075 0x1ca01ecbd7046a 0x3144028859b063a) (w 0x1a1a0f9c3fd002a 0x1e220fac4f9036a 0xcfc00a81f30b2a 0x1a0c005864f0512)) (q (w 0x31bc0c8814109ee 0x9ac0fa829f0536 0x14bc09640158a5e 0x7ce09283b6825b) (w 0x19f20adc15b00d9 0x1bb437886730336 0x3254045419b8716 0x13e427b826b158e))))))) (q (q (q (q (q (q (w 0x3542b880a48117 0x101c133801e83eb 0x1e6416886ec803f 0x173c20e41f7881a) (w 0x26a0fcc6610b22 0x49411686050a7a 0x2340fc86570cb2 0x19842b7843b01b2)) (q (w 0x2692046c12303ea 0x234037897f027e 0x7d4091856f0cc2 0x78421b8798811b) (w 0x1ac416789bf075e 0x243a092c25b0d5e 0xcbc092813f8ec2 0x7e61ce81e6824b))) (q (q (w 0x7ee1f0813f080d 0x26fc2a38469183d 0x4940fd86af059e 0x139c070806d04b6) (w 0x101c197857b0af2 0x77c122412587c2 0x3a434641fb86ae 0x3a407380c883fb)) (q (w 0x16dc2dc854508e6 0x78421b80628407 0xb52104c54f08de 0x307a105c60f08da) (w 0xb5200fc471003e 0x1a3407484750c1e 0x1514101849109ba 0x12ec2db85b90a8e)))) (q (q (q (w 0x9ba101c6b10d5e 0x4941ff801d03a6 0xd6407482cd0d1a 0x18c04b863f09ba) (w 0x77c0f084890922 0x139c2b7854f0412 0x1ac4164812303ea 0x15e42bd82030d2a)) (q (w 0xcbc25d80e101aa 0xb4a031c08d07c2 0x1224235863f05e6 0x18c2a4820b003e) (w 0x15bc35786b10406 0x15ec2bc84e701c2 0xb2425d812301aa 0x7e04683e1065e))) (q (q (w 0xb3c16a802b03f9 0xf8400f813e80c7 0x554075401f811a 0x3a60368105056a) (w 0x28f40c6872706e5 0x1bc2b780e91792 0x7c20381f501be 0x242cf812300de)) (q (w 0x54a092c08d07c2 0x11cc35887110ec2 0x1e5423e84910296 0x16e425d80e1066a) (w 0x358a09fc54507c2 0x3a20a9c4bb0d62 0x54c23984891792 0x242a28125027e))))) (q (q (q (q (w 0x15e42b8856f0b3e 0x12ec06a81f50af6 0x7c203808d07c2 0x3a2092c12300de) (w 0x1374346812707e6 0x38424484911792 0x1d9c389879c81d3 0x137434683350c96)) (q (w 0x15bc07484bb01c2 0x11540fc8456827f 0x49c0718131016a 0x138421683e10976) (w 0x192c3b387690e26 0x49e0a583e10976 0x49c0868cc10e35 0x15c42b780e9027e))) (q (q (w 0x3540fa857b0af2 0x7c203808d07c2 0xad412240e98246 0x1a3419a814906ae) (w 0x1374179806d0d9a 0x124431f8bc90d02 0x24aa093c0e10912 0x2d41e0838b16ce)) (q (w 0xcd4071813108e6 0x10a437d86eb0b06 0x1da4070893700c2 0x1d8435887631396) (w 0x32209fc4bb14c2 0x24f2064c14b0292 0xca408d8131016a 0x38c3b48273027e)))) (q (q (q (w 0x18421486fb0b06 0x298407080c9126e 0x2dc05f40b58976 0x118c05a83350262) (w 0x1bfc2c186e301c6 0x24dc03084290df6 0x1da434281270192 0x15bc074802314c2)) (q (w 0x15ec2bc857101c2 0xf8425d812301aa 0x1bc00f8407011a 0xe3c5084061824a) (w 0x75417786131b6a 0x37c0ec817518fa 0x1ac434a84730a9e 0xffc25d86430ec2))) (q (q (w 0x2d620380d5077e 0x56414082b70131 0x1b1c0f1800104ba 0x1a04179806d0d4a) (w 0x124431f8bc90cf6 0x1a542a780b50912 0x190c3b187610d9e 0x3842b78061077e)) (q (w 0x3542bd857909ce 0x101c04683e10976 0x494091806f003e 0x25c05886928003) (w 0x1642a781dd0e62 0x1b9c016869280b3 0x1244273805908ce 0x19ec320806d0d56)))))) (q (q (q (q (q (w 0x38424484911792 0x1ac43b1840701aa 0xccc32587610d2a 0xca016c3e10976) (w 0x27c1b5879b0642 0x41c044871b08ae 0x5d41c98c7d0c7e 0x166067814d0846)) (q (w 0x9b45e281eb14b5 0x2140668bc9062a 0x2d1a030c02900de 0x2f52042c273062a) (w 0x8c04cca490326 0x1b415a80eb02da 0xa40308273010a 0x101c037806b00b2))) (q (q (w 0x1d9c38987631396 0xf8425d83330c96 0x9cc08d8ab280b3 0x15a030c029080e) (w 0x9b45e28a3d040e 0x1840668bc9062a 0x2c03784070052 0x247c22a40618432)) (q (w 0x18fc08380890196 0x184067817518fa 0x86401680590016 0x7c20381250002) (w 0x7d42bd85790ade 0x48c03780d5011a 0x18fc0ba8c7c8003 0x37dc0e1401f8352)))) (q (q (q (w 0x14a016cacb13a6 0x111202cc1cd1b62 0x7c2248059005a 0x1bc2b780010352) (w 0x1a7c16a40018246 0x31d427b80dc803f 0x362016c4b70c2a 0x22c30a40598876)) (q (w 0xb2409b825700b2 0x1762030c25b00da 0x2161f0806b8186 0x10ec004802301b2) (w 0x2ae402c40b187c2 0x4dc12b80b1096e 0xa2030c0610592 0x216135808508be))) (q (q (w 0x72415b81cb0051 0x24011808500da 0x21604683e10002 0x62058c19d02c1) (w 0x78405840b59382 0x52c0fd82ce8163 0x1c04365847d05f2 0x29f405a80b10e3a)) (q (w 0x1abc34280cd04fe 0x1d843b48c1f1396 0x2fc2e383370ec6 0x3840118009010a) (w 0x403083e109ce 0x15c42bc857b011a 0x4b406c408581aa 0xa4a05ac43b0163))))) (q (q (q (q (w 0x1c0c36784410a06 0x2af401440b7812a 0xa40b580ea8197 0xd7206ec2b7056a) (w 0xf45eb80c3146a 0x2a074c26b131e 0x212083c1a50342 0x2160fa8001016a)) (q (w 0x142016c26b0059 0x6dc0d3801d0306 0x375434181c30e96 0x115430a84f718ea) (w 0x1e5c29880a2824b 0x30404441278736 0xe6c22d812707e6 0x12dc01681251742))) (q (q (w 0x17da060c3e10976 0x49616783e505f2 0x49e0ef81e10069 0x1abc34a8435024a) (w 0x1d8c3b0869309e2 0x304011800916ee 0x35427380e1065e 0x12fc26084bb00c2)) (q (w 0x49c16740c187c2 0x1a4c27886af086a 0xcbc17a87630ec2 0x5e414941259356) (w 0x384346803509ba 0x37c1dd8164824f 0x492098c2d50a9e 0x130406a84e70012)))) (q (q (q (w 0x49603683e1097e 0x69c1ac896307b5 0x3940e18165006a 0x137417e810101be) (w 0x3840ef81e10d1a 0xd603682c901aa 0xb3c09882fd0a35 0x38436b872b006a)) (q (w 0x49a01ac06d01aa 0x16e434984f1086a 0x1c72072c6cf09ce 0x137405b829302f2) (w 0xf9205bc6cf092e 0x1b64003872d0df2 0xbf414982cf02f2 0x1e219843509ce))) (q (q (w 0xf94077801f0e5d 0x10433d86f90d56 0x139c21a8433000e 0x2dc34681df0d26) (w 0xcbc01a86cf01ca 0x12fc060806d024a 0x21425b84bb0982 0x15e427380e100c2)) (q (w 0xf840fa81230af6 0x1e00080d5011a 0x7e0fa80b50001 0xd625d84310675) (w 0x23841f283611341 0x18634686db09ce 0x1840f1815d132d 0xd4199868d0d86)))))))) (q (q (q (q (q (q (w 0x1b5439086930e56 0xcec25f84c109ce 0xf8406a80230012 0x139c349876316ee) (w 0x1c00080d50af6 0x2341f0801f0046 0x1dac6bc899680c3 0x1304621408581c2)) (q (w 0x67433b80ae816f 0x19343b08695016e 0x15ec07080850982 0x10cc21a84e7006a) (w 0x238420489a0806b 0x67433b86c5166a 0x2401180d501c2 0x310c1f08433086a))) (q (q (w 0x1d8c3b089cb0d2a 0x15ec01a84bf0c9a 0x24011800701aa 0x18404683e1003e) (w 0x16400040358002 0x7c00480230132 0x101c139808d07c2 0x2ddc3b189cb000e)) (q (w 0x2341f0801f0046 0x7e01a80bf01aa 0x4341398ab301b1 0x10ec046801f0652) (w 0x7e00384070002 0xc544768a590511 0xca412b8ab2806b 0x15a02cc10d00b2)))) (q (q (q (w 0x2f5a02bc069008a 0x13c0618a6d0faa 0x95c143843b03ca 0x15740d88ab8809f) (w 0x13c0d38051040e 0x95c2e48315050e 0x2e14491868c809f 0x4b4557802280c3)) (q (w 0x19cc03087631396 0x1474094821906b2 0x624103818701d6 0xa2414383e101c2) (w 0x2fc132826304ae 0x1574147804480c3 0x440078128808b 0x13c0308051034e))) (q (q (w 0x15c0a7804514b2 0x95c14382890b92 0x400f80590876 0xc5406a81f5011a) (w 0x101c091856f1792 0x69c0284007800e 0x1e003806c809f 0x15e0e582b501d5)) (q (w 0x2fc02cc43b01b2 0x7c000800704b2 0x12ec2cc86428003 0xeec0e640078c1e) (w 0x1861838454803f 0x93a042c13b1571 0xcc1d883f50826 0x111444b8397115a))))) (q (q (q (q (w 0x23607b80528067 0x70a04cc03f0399 0x68c2b240af81ee 0x30601f8050816f) (w 0x1592072c565136a 0x174c05b40c18182 0x1c7c02940b789ea 0x40627c8a1881df)) (q (w 0x48e0cc84fb0ac9 0x3dc0918a91037d 0x4b624a83b2824b 0x184c27e84fb0e99) (w 0x4ee0d181cc8263 0x1a3209fc2c10051 0xc6c64e4149897a 0x22466380a28297))) (q (q (w 0x53e18d8d3e829b 0x1420a9c2410511 0x9ac0a980ad02ea 0x53e0a6814f147a) (w 0x84400e8a3d0409 0xa425a80ab080a 0x5340a780eb0582 0x1440c48b4a829f)) (q (w 0x10141448287015a 0x53c0a6826b003a 0x1c9c29b8190815b 0x5361358a43192a) (w 0x53e31d893101ad 0x1ee2056c1750159 0x33dc146415386ea 0x2f220aac28d030e)))) (q (q (q (w 0x2b2c0e1414f829e 0x6b41d0415d80a6 0x11320b0c26d00e2 0x3f42c3415d82ba) (w 0xfc0298125824a 0x27c654845a82cb 0x9ec27b833f0682 0x5ae38d84f90e36)) (q (w 0xa20b6c0ad02d1 0xadc075815782ae 0x2b40b6806d056a 0x3ac0428028815b) (w 0xd2042c2b5056e 0x22e40604035931e 0x43413680348183 0x3aa01ac0ad0652))) (q (q (w 0x5b655080d5032e 0x3e4075417594ba 0xadc08282b50052 0x5e61cb8b8681f3) (w 0x60e261840908dd 0x66c359837700a9 0x53a02ac4e50b06 0x2f406c414f862a)) (q (w 0x294401088128323 0x2b40c9c2c308ba 0x66e0868644832f 0x27c2f2833f0d81) (w 0x6bc27b852902d6 0xe5c29b8173038a 0x5d401a87d682d7 0x66c164816b01d6)))))) (q (q (q (q (w 0x29400680d501e2 0xb4036416b832e 0x192455e8029056e 0x3c40cd816b080e) (w 0x3aa016c197001a 0x1d9439c8a030322 0x3c405680a5005a 0xb6006819701aa)) (q (w 0x101c01a802102d9 0x3c453d819b1356 0x340cb802d014a 0xc1455b4035815a) (w 0x60459a89bb012a 0x1b0c36d84dd092e 0x1ae405986ed0d6a 0x280c2f8808102b2))) (q (q (w 0x27a446187b112f6 0x1ce43dc89910a0e 0x1d9c0b789cb0d2a 0xd43b187610eca) (w 0x1bc05280e10316 0x340788001015a 0x354016802309da 0x7140e7402d832e)) (q (w 0xb427a82af1072 0x745664035815a 0x2065d281b7034e 0x1aa01ac45d0069) (w 0x1ff4157883904d6 0x118422e8aff10b6 0x3405680810976 0xd601a802d01ae)))) (q (q (q (w 0x6dc0d38c7d1599 0xd40b4406b823e 0x283c0e080be806b 0x20405285a70046) (w 0x1ca401c8178812b 0x10c090811d0c7a 0xa42b2856d1172 0x1ac4237845f0776)) (q (w 0x10c425d80950ec2 0x35c5d280810912 0x13d42cf80ad00de 0x29400685a70046) (w 0x8a021c02d006a 0x10c04ac06d01f2 0xd4052800d0b4e 0x2f407480a28087))) (q (q (w 0xb422f8029061a 0x2ce01a80ad00de 0xd4059850f0129 0x2b4c1118126812b) (w 0x10d40bf8943059e 0x272c35787390866 0x1d94349816f0d9e 0x96c17a87630ec2)) (w 0x2ce272832f1356 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704457325),(2,17114734827),(3,4685968441264879067162),(4,1053968765165699183),(5,13825851550),(6,2080894),(7,734173611150237787),(8,878288799226093659),(9,563006584444526633),(10,1085494516071702694),(11,959366238378991769),(12,25692736060538478311809058),(13,1135039613020831864),(14,139101912670389),(15,122060555370571),(16,14228578473),(17,15436021862),(18,1787965339641208836),(19,819754649326395513),(20,10201530392),(21,1769956439092584452),(22,139654957236458),(23,855784546662342809),(25,8855477604005650538664),(26,139654957236345),(27,140203437547703),(28,100067035119783),(29,111234309995293603218694183),(30,100617462079641),(31,129206375243866),(32,1842014031989407748),(33,139654957236335),(34,70729097265500169579045018),(35,4612194981815633010738),(36,1076430138319405147),(37,1896074823663525929),(39,1139532213303607386),(40,13691617436),(41,120959836307546),(42,2194800015669396341242052118084206868763260869925004263428),(43,100615582580789),(44,100613367701557),(45,222656339492894),(46,4612194985665333264454),(47,563012082405703748),(48,14899495065),(49,52174044726973498320237012163330654212),(50,1612350795918270511),(51,15772475575),(53,1153060608599875674),(54,12080578612),(55,14228062292),(56,9408897926870947217567),(57,8560329685081529950377),(58,195721459228708),(59,17114259609),(60,633898146676459639962121027752),(61,17249042672),(62,16912449656),(64,1153060608599826522),(65,127242468005662085500534803),(66,140200014446645),(67,140754603040955),(68,1491096),(69,1040456320774742169),(70,990902981246558298),(71,7158138430403755819156),(72,17249059068),(74,139654957236455),(75,856682920299884805994901094404),(76,1058467972988379226),(77,12215189624),(78,140201558532279),(79,106664910143639),(80,1153052359242268792),(81,1491112),(82,16107110512),(84,1139510222802624665),(86,2072789),(87,999920076105949274),(88,16175128788),(89,21103928602045675821746283219018752030),(90,16175128661),(91,1062978720179544154),(93,15704498285),(94,15503532185),(95,12214796342),(96,76473339799274549836742746),(98,77682892808186036942758066),(99,2089050),(100,2878034374362090708996),(101,127005874913304),(102,1491124),(104,16175128759),(105,11031387167450875600930),(106,15704457322),(107,17249059056),(108,1736856),(110,127005874913333),(112,983045),(114,596759038729742035897977897050),(117,11275272232),(118,132507191148643),(119,1032508491137142566283863613495),(120,1080992561953177711),(121,65977073451032),(122,12765628835850292469837),(123,102814874558554),(125,1144016572014461048),(126,102815008776282),(127,8892375605650314944670),(128,1071984270166532259),(129,1144052859925217400),(130,1490997),(131,14966702170),(132,480378468424325676063888949396),(134,139650191523903),(135,37783101322572608655572996),(136,1085480223292858504),(137,37783101291038615171162116),(139,12214796329),(140,10805772437),(141,927846539149631608),(145,1071986469458436186),(146,8892393622245230207066),(148,873797844385079445),(149,15704457315),(150,4612172461069321281586),(151,69827377897575),(152,1058470721297547445),(153,14228570233),(154,9408979020801298047129),(155,102266796179507),(157,1058467972988395610),(158,15237848374478392541266),(159,10201530409),(161,208922913775708),(164,1765463286839099438),(165,1139510223138267284),(166,8523355129391904792725),(167,9372085521109006852252),(168,129205167120535),(169,195726291075179),(170,846776247694762132),(171,98967388880920),(173,1474612),(174,8634067135522416001114),(176,631425893264622197019772362925),(177,1035923583082487973),(178,72846488553451071154380890),(179,127005875314838),(180,1474681),(183,3449189),(184,15704719466),(187,16912679036),(188,130857656180902),(189,8670811988390464225443),(190,17047027838),(193,104576769284041344838918215),(198,842272647731691668),(199,2089167),(201,1736825),(202,139653547876578),(203,2072697),(204,129206240960602),(205,14094456486683531477102),(208,14966972506),(209,129206509461594),(210,14966579290),(211,139103053652058),(213,8781690619464139595927),(214,140203773485214),(217,121509659238490),(219,139103053258842),(220,121510330343514),(221,121510330736730),(222,122610379219034),(223,873801142919979098),(224,129208119910581),(225,122060555894874),(227,1058470170266607778),(228,139650057699387),(229,12282306713),(235,4685914399168258334775),(242,995412079572910171),(243,1144036914724323419),(248,1135028615823720539),(249,1148518521971687575),(251,258936621052034888275485404644241101877166087206092804),(277,9372081028507381448758),(283,1022658461473636684649176801284),(292,1878059873988960291),(314,71939757254701411655188634),(322,990909028694925477),(327,846779546229661850),(344,117110539198617),(350,66800088351750974822719645),(357,948299853193923863182257569851),(383,1058463023441027221),(393,112162871140533),(401,140200014946457),(414,132507057873052),(422,13355929156956256428111),(423,139650796044470),(431,4169459615997909983273),(440,138554573168797),(445,1472723262739357762),(446,563009331009085466),(449,1071986469458370723),(453,179225630400578),(463,572025879535648859),(468,70729097265500169176367258),(471,7017978670445036409790575547867140),(476,72846488341756047795757220),(478,264946674236677399775751061508),(483,140203706343593),(496,17046683768),(510,1085496718316200105),(513,13578415989046484197455),(515,12483231802),(543,15348515325923214319719),(577,918837140468826260),(590,4612172458870298001482),(591,1058449279075770522),(602,959367338091905177),(615,140754603008187),(619,945894395627196080871806165095),(650,8539208914063286591853024137355333),(654,76773726363573865208463530),(657,139651869827258),(658,1058448729051619482),(669,12215189625),(672,4685914399168258302005),(685,126456052408487),(686,846779546430947482),(718,995395033988538504),(725,1657386792527913007),(733,104465886945443),(741,264946674236686412472698241028),(749,9372081028507381202968),(752,112161730027669),(753,1035952721147265174),(761,486442641329258546),(769,102816619552937),(771,117110136447129),(772,1058470169394167970),(776,235302065684530),(825,1769950939722170372),(828,1823994135250616324),(831,4612194985665668808784),(832,1823999633479925764),(834,3547457),(836,217708537167902),(839,233103042428978),(840,225330175238654026754770034692),(841,231453774987314),(842,3416427),(845,3514715),(854,3383643),(856,3416411),(860,179225630400581),(861,4686036004056456814651),(873,3383611),(884,140754603065531),(897,3449173),(898,128657088520298),(905,3514721),(909,15168135351),(913,1071985916682657955),(914,8671005645374403969177),(915,1040456322788008085),(918,3481963),(924,3481969),(926,227055728476210),(928,562164749229097570219685738814962668101636),(930,1724932538856038453),(936,58639580774394002280751254),(960,71032251039593113505308834),(967,8486326532155280474265),(968,17613853160288775911932482322849480708),(974,970651380404358284346969915438),(975,15772180658),(977,9482711950605160300746),(982,15772065955),(984,13355938164705535516714),(985,69520392788800026073931929),(992,1603407919570575428),(1003,572019282264178729),(1009,8486358058452586397846),(1013,1657386792527724585),(1099,117111143178393),(1102,13289054361),(1107,1071983720075411625),(1110,1892574),(1113,14093884491596361588791),(1118,124807321936022),(1126,15772475570),(1128,140203705983135),(1129,3481959),(1137,1878100562362212459),(1142,1139515171880214682),(1143,1630365194897940522),(1144,1071985917487964323),(1147,195720318345252),(1149,1892502),(1159,210015244476475),(1161,3416445),(1162,127008492773526),(1170,1144036913717887150),(1172,14765695181),(1175,38387564232380472663433271),(1178,113262516822174),(1185,1612358493171146790),(1187,196819964190790),(1188,1612358493171146822),(1195,4686036005156035461182),(1197,208915598811195),(1223,104465887043737),(1225,572019282264277054),(1233,210563725279268),(1243,1657386792662171689),(1248,1612349146650828835),(1253,3449191),(1264,927846539149631651),(1271,4686036005155968368732),(1278,563012083210747952),(1281,1657386792662163497),(1287,210015244476471),(1295,4685981958111276711986),(1302,15168102581),(1306,1144036913717919918),(1324,116558635663509),(1328,1720444883825385566),(1329,1720444883825385563),(1333,208915598770267),(1342,572017632728244265),(1365,126455112474726),(1369,104465887019161),(1372,14899667097),(1374,15503646873),(1375,1342130966160039973),(1382,1153060608599883932),(1384,9372081028507381694548),(1385,202317723713613),(1398,12765570287955625025562),(1399,959367338091946137),(1411,208915598368813),(1412,17114652846),(1416,71335294173754012357468323),(1419,1071986469458690123),(1424,15772082339),(1431,100065961246871),(1432,86871687479432),(1445,11275534457),(1448,9335137999664885547210),(1458,1878054926387961875),(1466,1153061708312830135),(1470,25502392365),(1473,104465887019167),(1476,55315034657844536758034526),(1488,13020602547),(1499,1630365194897940554),(1500,120960574726297),(1501,1661896989560627285),(1508,1139540462862295221),(1509,1058458075168858268),(1511,8707921672961711882405),(1515,100617462005913),(1538,102265051635863),(1542,228706942304318),(1545,1139540462862434485),(1550,572025879401316411),(1553,572025879535648827),(1555,4686036004055584309303),(1561,918833841128644764),(1563,1612347497383387183),(1570,9408839380075791401135),(1575,9335124487216131555484),(1578,1135028614817333413),(1584,9335137989766059303065),(1593,106663500767381),(1594,15503630499),(1595,126454038732902),(1598,139101912670395),(1602,208915598811227),(1604,1153060609002799285),(1617,855784546662473897),(1622,1040435979809628329),(1632,15504007351),(1672,1711499815500619836),(1686,1080995317913796767),(1694,139648178307193),(1695,846777347407716521),(1712,100617461989524),(1715,563012082740985903),(1718,1724948483452756038),(1725,8707921659766834151599),(1736,7158196988744320671892),(1773,13577366650333441122352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475392 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2b3204cc1a70131 0x3a663e802d01ae 0x26407481b7015d 0x20403680b3080e) (w 0x12dc25d84bf0982 0x29401680d7001a 0x8c02180ad00de 0x1aa057c095006a)) (q (w 0x55a035c02d01ae 0x1b403580fb056e 0xd401680d70102 0x42c1b0879080d7) (w 0x2b4c01d815f0306 0x250c4a4844108de 0x272c28a86b10e72 0x1c03f816f0e06))) (q (q (w 0x287c3b187610eca 0x1ac24584310c86 0xb42a1800d015e 0x2b403780a501c2) (w 0xd404a80230086 0xb655e80d8800f 0xa1c05381a71865 0x9b418a828918c2)) (q (w 0x1bc05a8006806b 0x13a01dc0ad032e 0x3dc52c814f02aa 0xc5401a81d905de) (w 0x1a5412b81370f62 0x1d8c3b080eb0d26 0x2b405f819b14fa 0x66a01ac3e1000e)))) (q (q (q (w 0x1b41f080bf0e8a 0x35b45304035806a 0x2ae444e84b7070e 0x41400c404381b2) (w 0x142c3d8815903fe 0x1d8421e816f0d2a 0x66c01a8a7d0ec6 0x8c0048043017e)) (q (w 0x2b4000806f0076 0x65c1f080d50256 0x1e742dc854c8033 0xefc2ae867303b2) (w 0x2bb423780df0782 0x924389831501ea 0x1b4358869516ca 0x15043b08767080e))) (q (q (w 0x43405f864703ae 0x12ec07080070bd2 0x1bc245843107c2 0x12c3b14035815a) (w 0x8c5c48a6300da 0xd40e580eb157a 0x6406c83e10976 0x65c00080d50256)) (q (w 0x4640a34019815a 0xa34005812918e6 0x7b410381e9069e 0x6f40d980c101ca) (w 0x2e8400e8c13036e 0x2d440918567007e 0x162c2df84f5016e 0x2f2a01ac0070032))))) (q (q (q (q (w 0x2f242ae81b7034e 0xee2c58125062a 0x232021c0ad0265 0x2c02881a3036e) (w 0xbac177834103de 0x12e292827318fa 0x49402581a702c9 0x7040e4404b8b16)) (q (w 0x1eb43c7404f87fa 0x13c06c80210392 0x10c02580ad1092 0x13e22e80070032) (w 0x156c0cc87a303a1 0xa1c1dc81290c26 0x9340a581891622 0x7460981b700a2))) (q (q (w 0x262035c0810b16 0x3bc3b0407f896e 0x18fc179807f0c8e 0x22403581a7007e) (w 0xd401d84070146 0xf8400380190b16 0x33402780bf021a 0x1ecc0cc8bce806b)) (q (w 0x34fc06185e3050e 0x6dc22f80510052 0x1bc2c5801d1826 0x704025826b015a) (w 0x13c0038019006a 0x30146bd88bc803b 0x2640298615020e 0x7402681a7007e)))) (q (q (q (w 0xd4025858b04d6 0xa200ec0070032 0x7403682b700ae 0x1d4200ec04f006a) (w 0xd540a08459071e 0x23b424f828f124a 0x11c422f80df0052 0xc5413687610d62)) (q (w 0x12ec2458431141e 0xf8403780bf080e 0x7400c80ad0086 0x3b458b846e806b) (w 0x150401dc6b109c6 0x12ec24584310ec2 0x1bc05f806d141e 0x1d8201fc13307c2))) (q (q (w 0x243c21881d70076 0x1bc05f84bb0916 0xfc01a813307c2 0x1c00c858b015a) (w 0x178c30a4007803a 0x36401080c3157a 0x66003826b015a 0x164036401d82d2)) (q (w 0x1c00c801d00de 0x8dc3444007815a 0x7609a80068033 0xa2201ac3f70221) (w 0x23c41e481610bc2 0x18400584fd093e 0x6b437480c5188a 0x36418a826d00e2)))))) (q (q (q (q (q (w 0xfe19180d88077 0x10e00380ad0086 0x2cbc639818d0751 0x13625c81488097) (w 0x28a027cd2d11a1 0x14e05680d9017a 0x614022801118e5 0xa241438b31014e)) (q (w 0x16841af80eb0062 0x36400e804f014a 0x1c063831504da 0x8c06a8001015a) (w 0x13641d740118086 0x2942d088ef0bde 0x79200ec02301c2 0x1984644859d006a))) (q (q (w 0x364018848b003a 0x1a3c399869b0e5a 0x4dc04d813d0c22 0x4ac0298011080e) (w 0x1bc218800101aa 0x2fc00380c7015a 0x2a462740118086 0x13d405e81790072)) (q (w 0x1c00880d90ba2 0xec008401d815a 0x34a01ac0ad000e 0x18c55f81ff02b2) (w 0x17cc283840306f2 0x234c39e87330e2e 0x10c434986d70d1e 0xac026403989ca)))) (q (q (q (w 0x17ac06484e106ae 0x11ba015c5a90bda 0xe241b08055097a 0x27044a381f70006) (w 0xe42bf85810056 0x1a6c46986d700ca 0x1a4c38b870f0dbe 0xaac39e86110d1e)) (q (w 0xd420381370656 0x122c00e802309ca 0x442a18005014a 0x10c4070827f017e) (w 0x1c06380ad00de 0x2b4003803f0086 0x56c02b80cc8007 0xc056819701b2))) (q (q (w 0x14dc27a81948007 0x70c07e800a800f 0x2f5a008c1070276 0x25a00ec03d02c6) (w 0x19cc34883bd009a 0x492015c4370872 0x1ba01ac0f7067a 0x3740364039816a)) (q (w 0x16fc29780788077 0x15bc05d803f89ea 0x6ec2c681648087 0x136001881e808b) (w 0x2022027c0030649 0xc03d40538006 0x15e001807c80ab 0x40a02cc0030121))))) (q (q (q (q (w 0xc56840618006 0x196001822a80c7 0x3152035c0030bb5 0xc1b840718006) (w 0x1ee001817680f3 0x7c200dc0030035 0x6e402840038006 0x152c244801e80fb)) (q (w 0x7e48986950c46 0x3aa03fc3411705 0x69415a8b310062 0x1f8a040cab90186) (w 0x4e40a280db0062 0x106c04081e700d2 0xc60618ab9113a 0x33401882b70051))) (q (q (w 0x212018c16900da 0xc40ad80cd02d2 0x3340b4803a8063 0x15404340318062) (w 0x23c08a804e8077 0xbfc098809f0f02 0x9ac3cf86151642 0x7425a404f8062)) (q (w 0x6ec494401d8062 0x18e22e806280d3 0x5601881af0029 0x1852036c1a11571) (w 0x206018826b1982 0x229c0808391038d 0xc429b84f50ba2 0x1cc0388284810b)))) (q (q (q (w 0xc429b814d1ac2 0x24d40948d9080e3 0xc44c78bd7036a 0x236516803080e7) (w 0x1fea00bc0170061 0xb14400880b0d76 0x13c05d801702e2 0x23e010803104d6)) (q (w 0x840188aef00a5 0x2ae2010c08f058a 0x2d2c01e898f146a 0x86010803100a7) (w 0x14ea026c2c30099 0xc4044808f8c0e 0x8601080918266 0x28d4061891500e5))) (q (q (w 0x2d2c559803d0a46 0xc41358021002a 0x118403540218122 0x841578064807b) (w 0xf2032c0bd0396 0x194044802100e2 0x8403280d88043 0x84029853a8043)) (q (w 0x72c01340218062 0x1dc29d40278062 0xa7201ec021004e 0x2742dd8ca303e6) (w 0x14e018826b031e 0xf40448b4b0042 0xc40c2817a8043 0x61c0df818c807b))))))) (q (q (q (q (q (q (w 0x6ec1bf80510906 0x2ac5dc844b0372 0x1b44f040658062 0x9b40588ab30f1e) (w 0x1ae018802100ca 0xbe07f8341005d 0x1ae013806b0a75 0x1b601882b10041)) (q (w 0x1c144ab85b11555 0x2acc39283290176 0x123c018802104da 0x14bc045802e80e3) (w 0x840368071005f 0x9c035853b0062 0xc2035c02702fa 0x9c026402f805e))) (q (q (w 0x23c018402780d6 0xdc035c133009b 0x9e01380050042 0xc2036c26d0061) (w 0xc4c01840718156 0x22e656803080e7 0xc2047c8970061 0x2ee401840958906)) (q (w 0x2664718030812f 0xc204dc18d0061 0x9d4018409d8aba 0x29e3038030813f) (w 0xc2054cc750061 0xbfc01840ab8e4e 0x2be3048030815b 0xc2058c1310061)))) (q (q (q (w 0x12c01840338066 0x5c00e804c8063 0x18a025c02100da 0xdc099404d804e) (w 0x84025804d010e 0x1852013c02700aa 0x2af4013404b80da 0xe0c057402780d6)) (q (w 0x13603684f50ba2 0x2c414e80ad0211 0xf438d815109f6 0x8401ec08900da) (w 0x1401d4063804e 0x31dc04c843e8077 0x840368d3d02e2 0x9c0318089004e))) (q (q (w 0x8401b808880d7 0x64c0358063004e 0x440f7807c80c7 0xd4039828f013a) (w 0x2d2a008c06d008a 0x1160318035804e 0x18e010806d119a 0x11401380150111)) (q (w 0x13dc0df815c802b 0x1ae04680a90156 0x5601380151695 0x1a427b80730061) (w 0x2a4025808111f6 0x18c0228021004e 0x6ac024800c8063 0x180c03f800b073a))))) (q (q (q (q (w 0x8403681670116 0x11401880630176 0x36401a80270112 0xd1c007400b804e) (w 0x2bc03c8723013e 0x1b427a804d0ba2 0xdc048400d818e 0x1140058015001a)) (q (w 0x9c03d400b8042 0x3602b800b8016 0x27ba007c00b01c1 0x341f080d50012) (w 0x13c04440158016 0x246114021814e 0x2c00683e10002 0x3ac00e8116804f))) (q (q (w 0xc6075813f0016 0x101c013801b0042 0x244ab40218016 0x1bc00d84990002) (w 0xf840e5810d002e 0x2c006802100da 0x2fc0048a7c804f 0x3ac011801d0022)) (q (w 0x2ae405f401d8016 0x2400a8a7d096e 0x74037801b0932 0xf84011802701d6) (w 0x76006800b0042 0x1cc00182bd0129 0x25c047801707ee 0x12ec00a801b00e2)))) (q (q (q (w 0x1b41f0801d091e 0xe006800b0042 0x7c390876109ad 0x4406a80010012) (w 0x1b401184e507c2 0x364005800d0042 0x840018603020e 0x6a004c0030112)) (q (w 0x123c25d8015007a 0xc01083e10012 0x3aa004c00b001a 0xc01480090582) (w 0xc402980038016 0x77c01540098016 0xb3c07381db03c2 0x4f417d832b06fa))) (q (q (w 0x1b4c2768407026e 0x1cb41a6874f0d5a 0x8c24786230eae 0x2c006800f017e) (w 0x1b400b80888023 0x1406a80010022 0x2c0048003018e 0x364004c0090146)) (q (w 0x145a008c00300ee 0x1e741c585b5033e 0x3d41e086730dda 0x1ab43aa89cb093a) (w 0xd343ac87130e9e 0x123c31187570e5a 0x4b413282630862 0x56006800f09da)))))) (q (q (q (q (q (w 0x1d461b80190f81 0x1d3c2f48015097a 0xd343aa89cb02de 0x123c31187570e5a) (w 0x1bc063843101aa 0x1400080230012 0x3c00880bf0006 0x3072001c00b001a)) (q (w 0xc14880f30086 0x16405383e1019e 0x28c005800d080e 0x460328009814e) (w 0x26004802f0005 0x309c2b7803f0001 0x123c25d8009017e 0xf8400180590022))) (q (q (w 0x26006800b014e 0x1d540b78153011d 0x406a80c714d6 0x340058009000a) (w 0x1606880028003 0x6e40df809b00a1 0x1ac05584f70376 0x26033804b0152)) (q (w 0x405f82ad0051 0xc01c800b000a 0x2c05240018016 0xd6c1bd40038002) (w 0x17c21284270d72 0x123c089867f00ba 0x16007800d0006 0x4005805300c1)))) (q (q (q (w 0x101c17d83568023 0x2845ba80c90652 0x1fac2cf85a9084e 0x1ce434289b70b56) (w 0x321400987570eb6 0x4bc2be8055091e 0x90c03080c70046 0xc007800b001a)) (q (w 0x2c00880eb0002 0xb3c0ac86908023 0x1ce436988f70806 0x1d3c6b3816f1396) (w 0xdf402387550eae 0x4dc4ad82fb0656 0x4405f8023080e 0x3c03080c70afa))) (q (q (w 0x4005800d0006 0x2c00080610076 0x4400280be8027 0x18406384e50afa) (w 0x3400180230b42 0x4c06a80010016 0x15f400640058016 0x46c04540118006)) (q (w 0x12009c0050016 0x1e0028085000e 0x3ac05182c10195 0x1e002800b000e) (w 0x56003800b01a9 0x101c1f080f11845 0x4400680010016 0x2eec5014017800e))))) (q (q (q (q (w 0x5400583e101e2 0x40038003001a 0x68400f8c0c8033 0x3ac04580130652) (w 0x4ac1f080f10032 0x3400b800900de 0x4400280150016 0x22b2004c001000e)) (q (w 0x4c1ce81ab083e 0x4e00281670116 0xc2c34a85cb176d 0x1cd419983350612) (w 0x90c50187d713fa 0xc1f080f101d6 0x4006800f002a 0x5a00cc0070016))) (q (q (w 0x2600480190026 0x1be41e18401125d 0x344458383030082 0x264c489836507c6) (w 0xcdc3b082cb12ae 0x2fc1f080f11166 0x54000812b0012 0x3c00880030016)) (q (w 0x268a009c007001a 0x1b1c10c81e302b2 0xc2c0ec86810a3a 0x2df468888ef05e6) (w 0x1d841f189130d2a 0x4340cd89571326 0x4ac009840700da 0xc00483e101e2)))) (q (q (q (w 0x3400780150022 0xe7c00580070002 0x3400883e101e2 0x26003800b0002) (w 0xf1c0194013818e 0x5e00480050002 0x5c1ba848f00bd 0xc00680130256)) (q (w 0x167c00bc0070016 0x1401681368033 0x154267401b8016 0x1bc095812d0036) (w 0x1400580110032 0x3400380010012 0x177400b40018026 0x1600480051612))) (q (q (w 0xc00984bd021d 0x1d0400a800d001e 0x4ac3a78431080e 0x1bc24a81430002) (w 0x54007800b000a 0x1c00680130022 0x38c0498082802f 0x16c34086790172)) (q (w 0x2fc36386c5004a 0xefc164803703c6 0x86c100801702b2 0x1d46ed88ef176e) (w 0xddc0b787390e5a 0x17c3aa875707ce 0x10c424a81430cfe 0x4095800500de)))))))) (w 0x24005800f0026 0x340018015000e 0x22 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h58 h59 h61 h64 h96 h100 h105 h107 h112 h114 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u92 := (R u28 Z1375 28)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475392 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4026,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1069 6),(R u7 Z1962 7),Z2900⟩,⟨⟨(R u1 Z386 1),Z4160,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1294 u58 58),(R (R Z2325 u105 105) u125 125),Z3333⟩,⟨(R Z627 u69 69),Z1490,(R u50 Z2551 50),Z3696⟩,⟨Z866,Z1724,(R u50 Z2766 50),Z3928⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4047,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1120 7),Z2005,Z3158⟩,⟨Z453,(R (R Z1373 u92 92) u123 123),Z2348,Z3412⟩,⟨(R u70 Z677 70),(R Z1529 u96 96),Z2639,Z3786⟩,⟨Z919,(R u100 Z1828 100),Z2807,Z3949⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4073,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1178 32),(R Z2142 u58 58),Z3211⟩,⟨(R u107 Z507 107),(R u32 (R u28 Z1392 28) 32),(R u48 Z2392 48),Z3517⟩,⟨(R u71 Z729 71),Z1572,(R Z2695 u114 114),Z3837⟩,⟨Z950,Z1869,Z2834,Z3976⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4120,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1229 57),(R u48 (R u44 Z2242 44) 48),Z3292⟩,⟨Z583,Z1465,(R (R u48 Z2459 48) u64 64),Z3619⟩,⟨Z814,(R u1 Z1653 1),Z2742,Z3882⟩,⟨Z1022,(R u6 Z1912 6),Z2854,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1091 70),(R u7 Z1971 7),Z2909⟩,⟨⟨(R u65 Z405 65),Z4164,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1318 u92 92) u122 122),Z2329,Z3372⟩,⟨Z633,(R u32 Z1496 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3735⟩,⟨Z882,Z1758,(R u50 Z2771 50),Z3934⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1139 71),(R Z2034 u36 36),(R (R Z3182 u61 61) u64 64)⟩,⟨Z460,(R u28 Z1379 28),Z2363,Z3443⟩,⟨(R u7 Z694 7),Z1534,(R Z2645 u123 123),Z3803⟩,⟨Z928,(R u100 Z1837 100),Z2812,Z3958⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4079,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1193,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u107 Z516 107),Z1428,(R u107 Z2420 107),Z3545⟩,⟨(R u48 (R u32 Z749 32) 48),Z1578,Z2710,Z3861⟩,⟨(R u28 Z962 28),Z1881,Z2838,Z3980⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4135,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1235 57),Z2283,(R (R Z3314 u96 96) u112 112)⟩,⟨Z596,(R Z1476 u125 125),(R u57 (R u50 Z2496 50) 57),Z3641⟩,⟨(R u65 Z830 65),(R u65 Z1673 65),(R Z2750 u125 125),Z3886⟩,⟨Z1034,(R u6 Z1923 6),Z2859,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1100 70),(R u71 Z1988 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z421,Z1322,(R u48 Z2333 48),Z3378⟩,⟨(R u70 Z661 70),Z1512,(R (R Z2615 u52 52) u59 59),Z3759⟩,⟨(R Z897 u114 114),(R u100 Z1775 100),Z2787,Z3939⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4060,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u71 Z1150 71),(R u57 Z2070 57),Z3199⟩,⟨Z469,(R u28 Z1384 28),(R Z2377 u112 112),Z3486⟩,⟨Z709,(R u32 Z1541 32),Z2680,Z3823⟩,⟨Z935,(R (R u100 Z1847 100) u108 108),Z2817,Z3968⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4086,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1213 u96 96),(R u107 Z2214 107),Z3246⟩,⟨Z555,(R Z1451 u61 61),(R u107 Z2425 107),Z3574⟩,⟨(R (R Z790 u96 96) u112 112),(R Z1583 u96 96),Z2727,Z3874⟩,⟨(R Z999 u92 92),Z1889,Z2843,Z3984⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4139,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1252 121),(R Z2299 u61 61),Z3318⟩,⟨Z610,(R Z1480 u125 125),(R u57 Z2505 57),Z3651⟩,⟨(R u65 Z837 65),(R u65 Z1685 65),(R u50 Z2754 50),Z3905⟩,⟨Z1041,(R u70 Z1941 70),(R (R Z2881 u52 52) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4043,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1110,(R u71 Z2000 71),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨Z443,Z1365,(R u48 Z2341 48),Z3385⟩,⟨(R u70 Z670 70),Z1517,Z2623,Z3776⟩,⟨Z907,(R u107 Z1783 107),(R Z2802 u114 114),Z3945⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4066,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1156 71),(R u57 Z2083 57),(R (R Z3206 u122 122) u125 125)⟩,⟨Z486,(R u32 (R u28 Z1388 28) 32),(R u48 Z2384 48),Z3495⟩,⟨(R u71 Z721 71),Z1549,(R u100 Z2690 100),Z3829⟩,⟨Z945,(R (R u100 Z1851 100) u108 108),Z2821,Z3972⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4114,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1220 57),(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R Z577 u92 92) u108 108),Z1457,(R u48 (R u44 Z2440 44) 48),Z3594⟩,⟨(R u1 Z798 1),Z1640,Z2733,Z3878⟩,⟨Z1004,(R Z1900 u69 69),Z2847,Z3994⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4156,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1260 121),Z2306,Z3325⟩,⟨Z618,(R u32 Z1484 32),(R u121 Z2529 121),Z3670⟩,⟨(R u50 Z854 50),(R u50 Z1710 50),(R u50 Z2759 50),Z3910⟩,⟨(R Z1051 u69 69),(R u70 Z1950 70),Z2892,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4027,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1074 6),(R u7 Z1965 7),Z2903⟩,⟨⟨Z391,Z4161,Z391,Z391⟩,Z1303,(R Z2326 u125 125),Z3335⟩,⟨(R Z628 u69 69),Z1491,(R u50 Z2560 50),Z3710⟩,⟨Z872,(R u100 Z1730 100),Z2767,Z3930⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4048,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1122 7),Z2011,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z454,(R Z1374 u123 123),Z2360,Z3415⟩,⟨(R u70 Z679 70),(R Z1530 u96 96),(R Z2641 u123 123),Z3787⟩,⟨Z921,(R u100 Z1829 100),Z2808,Z3950⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4074,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1181 32),Z2161,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u107 Z510 107),(R u32 (R u28 Z1393 28) 32),Z2396,Z3519⟩,⟨(R u71 Z730 71),Z1573,Z2700,Z3839⟩,⟨Z951,(R Z1874 u5 5),Z2835,Z3977⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4121,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1231 57),(R u44 (R (R Z2247 u36 36) u43 43) 44),Z3295⟩,⟨Z584,Z1466,Z2488,Z3620⟩,⟨(R u65 Z821 65),(R u1 Z1655 1),Z2745,Z3883⟩,⟨(R Z1025 u5 5),(R u6 Z1914 6),Z2855,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1093 70),(R u7 Z1974 7),Z2910⟩,⟨⟨(R u65 Z408 65),Z4165,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1319 u92 92) u122 122),(R u48 Z2330 48),Z3373⟩,⟨(R u6 Z638 6),(R u32 Z1497 32),(R (R u50 Z2566 50) u58 58),Z3739⟩,⟨(R Z894 u114 114),(R (R Z1768 u36 36) u43 43),Z2781,Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4057,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1142 71),(R u100 Z2043 100),(R (R Z3183 u58 58) u61 61)⟩,⟨Z463,(R u32 (R u28 Z1380 28) 32),Z2365,Z3446⟩,⟨(R u7 Z695 7),(R u32 Z1535 32),(R Z2646 u123 123),Z3805⟩,⟨Z929,(R u100 Z1838 100),Z2813,Z3961⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4081,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1196,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u107 Z519 107),Z1433,(R u107 Z2421 107),Z3546⟩,⟨(R u48 (R u32 Z755 32) 48),Z1579,(R Z2721 u61 61),Z3866⟩,⟨Z981,Z1883,Z2839,Z3981⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4136,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1246 121),Z2285,(R (R Z3315 u96 96) u112 112)⟩,⟨Z599,(R Z1477 u125 125),(R u57 (R u50 Z2497 50) 57),Z3642⟩,⟨(R u65 Z832 65),(R u65 Z1676 65),(R Z2751 u125 125),Z3902⟩,⟨Z1035,(R u70 Z1935 70),Z2862,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4037,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1102 70),(R u71 Z1993 71),(R u121 Z2943 121)⟩,⟨Z428,(R Z1348 u59 59),Z2334,Z3380⟩,⟨(R u70 Z664 70),Z1513,(R (R Z2616 u52 52) u59 59),Z3762⟩,⟨Z898,(R u107 (R u100 Z1777 100) 107),Z2788,Z3942⟩⟩,⟨⟨⟨Z188,Z4061,Z188,Z188⟩,(R u71 Z1152 71),(R u57 Z2072 57),Z3200⟩,⟨Z472,(R u28 Z1385 28),(R Z2379 u112 112),Z3488⟩,⟨(R u71 Z714 71),(R u32 Z1543 32),(R u100 Z2681 100),Z3826⟩,⟨Z937,(R u100 Z1848 100),Z2818,Z3969⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4087,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1214 u96 96),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3247⟩,⟨(R Z574 u92 92),(R Z1452 u61 61),(R u107 Z2427 107),Z3589⟩,⟨(R (R Z791 u96 96) u112 112),(R Z1584 u96 96),Z2729,Z3875⟩,⟨(R Z1001 u92 92),Z1890,Z2844,Z3985⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4153,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1255 121),(R Z2300 u61 61),Z3319⟩,⟨Z612,Z1481,(R u57 Z2506 57),Z3661⟩,⟨Z840,(R Z1687 u105 105),Z2755,Z3906⟩,⟨Z1043,(R u70 Z1944 70),(R (R Z2884 u52 52) u64 64),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4044,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1113 7),(R u71 Z2002 71),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨Z448,(R (R Z1370 u92 92) u123 123),(R u48 Z2342 48),Z3388⟩,⟨(R u70 Z673 70),Z1525,Z2624,Z3778⟩,⟨Z911,(R u107 Z1786 107),(R Z2804 u114 114),Z3946⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4068,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1158,Z2117,(R (R Z3207 u122 122) u125 125)⟩,⟨Z503,(R u28 Z1389 28),(R u48 Z2385 48),Z3496⟩,⟨(R u71 Z723 71),Z1550,Z2691,Z3830⟩,⟨Z947,Z1852,Z2823,Z3973⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4117,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1223 57),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨(R (R Z578 u92 92) u108 108),Z1459,(R u48 (R u44 Z2442 44) 48),Z3596⟩,⟨(R u1 Z800 1),(R u1 Z1644 1),Z2736,Z3879⟩,⟨Z1013,(R Z1901 u69 69),Z2849,Z3997⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4157,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1261 121),Z2311,Z3327⟩,⟨Z619,(R u32 Z1485 32),(R u121 Z2531 121),Z3689⟩,⟨(R u50 Z858 50),(R Z1715 u36 36),(R u50 Z2760 50),Z3918⟩,⟨(R Z1053 u69 69),(R u70 Z1951 70),Z2893,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4028,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1086 70),(R u7 Z1967 7),Z2907⟩,⟨⟨(R u65 Z396 65),Z4162,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1312,(R (R Z2327 u105 105) u125 125),Z3339⟩,⟨(R Z630 u69 69),(R u32 Z1493 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3727⟩,⟨Z873,(R Z1744 u114 114),Z2768,Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4049,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1127 7),(R u48 Z2019 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z457,(R u32 (R u28 Z1376 28) 32),Z2361,Z3417⟩,⟨Z682,(R Z1531 u96 96),(R Z2642 u123 123),Z3789⟩,⟨Z925,(R u100 Z1832 100),Z2810,Z3951⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4075,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1186,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z512,(R u32 (R u28 Z1394 28) 32),Z2398,Z3521⟩,⟨(R u71 Z732 71),Z1575,Z2703,Z3840⟩,⟨Z952,(R Z1875 u5 5),Z2836,Z3978⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4122,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1232 57),Z2276,Z3301⟩,⟨Z586,Z1468,(R u57 (R u50 Z2490 50) 57),Z3632⟩,⟨(R u65 Z824 65),(R u1 Z1658 1),(R Z2747 u125 125),Z3884⟩,⟨(R Z1027 u5 5),(R u6 Z1915 6),Z2856,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1095 70),(R u7 Z1976 7),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z411 65),Z4166,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1320 u122 122),(R u48 Z2331 48),Z3375⟩,⟨(R u6 Z653 6),Z1499,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3756⟩,⟨(R Z895 u114 114),(R u100 Z1773 100),Z2782,Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4058,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1144 71),(R u100 Z2049 100),(R (R Z3184 u58 58) u64 64)⟩,⟨Z466,(R u32 (R u28 Z1381 28) 32),Z2372,Z3456⟩,⟨(R u7 Z700 7),(R u32 Z1537 32),Z2678,Z3806⟩,⟨Z931,(R u100 Z1841 100),Z2814,Z3962⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4084,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1202,(R (R Z2168 u105 105) u122 122),(R (R Z3237 u59 59) u61 61)⟩,⟨Z521,Z1436,Z2422,Z3550⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1581 u96 96),(R Z2722 u61 61),Z3868⟩,⟨Z996,Z1884,Z2840,Z3982⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4137,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1249 121),Z2294,(R (R Z3316 u96 96) u112 112)⟩,⟨(R Z601 u5 5),(R Z1478 u125 125),(R u57 Z2499 57),Z3644⟩,⟨(R u65 Z834 65),(R u65 Z1679 65),(R Z2752 u125 125),Z3903⟩,⟨Z1037,(R u70 Z1938 70),Z2863,Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4039,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1103 70),(R u71 Z1997 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z440,Z1360,Z2335,Z3382⟩,⟨(R u70 Z667 70),Z1514,(R (R Z2618 u52 52) u59 59),Z3763⟩,⟨Z902,(R u100 Z1778 100),Z2793,Z3943⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4062,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1153 71),(R u57 Z2074 57),Z3204⟩,⟨Z474,(R u32 (R u28 Z1386 28) 32),(R Z2381 u112 112),Z3489⟩,⟨(R u71 Z717 71),(R u32 Z1544 32),Z2682,Z3827⟩,⟨Z939,(R (R u100 Z1849 100) u108 108),Z2819,Z3970⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4088,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1215 u96 96),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3257⟩,⟨(R Z575 u108 108),(R Z1454 u61 61),(R Z2432 u112 112),Z3591⟩,⟨Z792,(R Z1585 u96 96),Z2730,Z3876⟩,⟨(R Z1002 u92 92),Z1892,Z2845,Z3986⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4154,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1257 121),(R Z2302 u61 61),Z3320⟩,⟨Z613,(R u32 Z1482 32),(R u121 Z2525 121),Z3663⟩,⟨Z845,Z1693,Z2757,Z3907⟩,⟨Z1045,(R u70 Z1946 70),(R (R Z2885 u52 52) u64 64),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4045,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1116 7),(R u71 Z2003 71),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨Z450,(R (R Z1371 u92 92) u123 123),(R u48 Z2343 48),Z3390⟩,⟨(R u70 Z674 70),Z1526,Z2627,Z3780⟩,⟨Z913,(R u107 Z1789 107),(R Z2805 u114 114),Z3947⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4071,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1163,(R u44 Z2119 44),(R Z3208 u125 125)⟩,⟨(R u107 Z504 107),(R u28 Z1390 28),(R u48 Z2386 48),Z3501⟩,⟨(R u71 Z726 71),Z1553,(R u100 Z2692 100),Z3833⟩,⟨Z948,Z1860,Z2824,Z3974⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4118,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1225 57),(R u48 (R u44 Z2235 44) 48),(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z579 u92 92) u108 108),Z1460,(R u48 Z2444 48),Z3613⟩,⟨(R u1 Z804 1),(R u1 Z1647 1),Z2738,Z3880⟩,⟨Z1017,(R Z1902 u69 69),Z2850,Z3998⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4158,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1263,Z2317,Z3328⟩,⟨Z622,Z1487,(R u121 Z2532 121),Z3690⟩,⟨(R u50 Z860 50),(R u100 Z1720 100),(R u50 Z2764 50),Z3922⟩,⟨(R u6 Z1060 6),Z1952,Z2896,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4029,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1089 70),(R u7 Z1968 7),Z2908⟩,⟨⟨(R u65 Z399 65),Z4163,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1317 u92 92) u122 122),(R (R Z2328 u105 105) u125 125),Z3341⟩,⟨(R Z631 u69 69),(R u32 Z1494 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3733⟩,⟨Z876,Z1746,(R u50 Z2770 50),Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1130 7),(R u48 Z2025 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z459,(R u28 Z1377 28),Z2362,Z3441⟩,⟨Z686,(R Z1533 u96 96),(R Z2644 u123 123),Z3801⟩,⟨Z926,(R u100 Z1835 100),Z2811,Z3957⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4076,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1190,(R (R Z2165 u105 105) u108 108),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u107 Z513 107),(R u28 Z1395 28),(R u107 Z2419 107),Z3524⟩,⟨Z735,Z1576,Z2704,Z3854⟩,⟨(R u28 Z953 28),Z1880,Z2837,Z3979⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4134,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1234 57),Z2281,(R (R Z3313 u96 96) u112 112)⟩,⟨Z590,Z1471,(R u57 (R u50 Z2493 50) 57),Z3633⟩,⟨(R u65 Z828 65),(R u65 Z1670 65),(R Z2748 u125 125),Z3885⟩,⟨Z1032,(R u6 Z1918 6),Z2857,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),(R u7 Z1978 7),(R u57 Z2928 57)⟩,⟨⟨(R Z417 u105 105),Z4167,(R Z417 u105 105),(R Z417 u105 105)⟩,(R (R Z1321 u92 92) u122 122),(R u48 Z2332 48),Z3376⟩,⟨Z656,Z1500,Z2594,Z3758⟩,⟨(R Z896 u114 114),(R u107 (R u100 Z1774 100) 107),Z2783,Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4059,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1148 71),(R Z2061 u112 112),Z3198⟩,⟨Z468,(R u32 (R u28 Z1382 28) 32),Z2374,Z3467⟩,⟨(R u7 Z706 7),(R u32 Z1538 32),(R u100 Z2679 100),Z3809⟩,⟨Z933,(R (R u100 Z1846 100) u108 108),Z2815,Z3967⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4085,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1210 u96 96),(R (R Z2169 u108 108) u122 122),Z3245⟩,⟨Z527,(R Z1450 u61 61),Z2424,Z3566⟩,⟨(R (R Z789 u96 96) u112 112),(R Z1582 u96 96),(R Z2726 u61 61),Z3873⟩,⟨(R Z998 u92 92),Z1886,Z2841,Z3983⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4138,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1251 121),(R Z2297 u61 61),Z3317⟩,⟨(R Z602 u5 5),(R Z1479 u125 125),(R u57 Z2503 57),Z3645⟩,⟨(R u65 Z835 65),(R u65 Z1682 65),Z2753,Z3904⟩,⟨Z1039,(R u70 Z1940 70),(R (R Z2880 u52 52) u64 64),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4042,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1105,(R u71 Z1999 71),Z3052⟩,⟨Z442,Z1362,(R u48 Z2340 48),Z3384⟩,⟨(R u70 Z668 70),Z1516,(R Z2620 u59 59),Z3775⟩,⟨Z905,(R u107 (R u100 Z1780 100) 107),Z2794,Z3944⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4063,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1155 71),(R u57 Z2081 57),(R (R Z3205 u122 122) u125 125)⟩,⟨Z480,(R u32 (R u28 Z1387 28) 32),Z2382,Z3491⟩,⟨(R u71 Z720 71),Z1547,(R u100 Z2683 100),Z3828⟩,⟨Z942,(R (R u100 Z1850 100) u108 108),Z2820,Z3971⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4089,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1216,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R Z576 u92 92) u108 108),Z1456,(R u48 Z2437 48),Z3593⟩,⟨(R u1 Z795 1),(R (R u32 Z1611 32) u64 64),Z2732,Z3877⟩,⟨(R Z1003 u92 92),Z1895,Z2846,Z3988⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4155,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1258 121),Z2304,Z3321⟩,⟨Z616,(R u32 Z1483 32),(R u121 Z2528 121),Z3665⟩,⟨(R u50 Z852 50),(R u50 Z1701 50),(R u50 Z2758 50),Z3908⟩,⟨Z1048,(R u70 Z1949 70),Z2890,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4046,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1118 7),(R u71 Z2004 71),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨Z451,(R (R Z1372 u92 92) u123 123),(R u48 Z2345 48),Z3405⟩,⟨(R u70 Z676 70),(R Z1528 u96 96),Z2633,Z3784⟩,⟨Z916,(R u100 Z1826 100),Z2806,Z3948⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4072,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u32 Z1172 32),(R u44 Z2128 44),(R (R Z3209 u122 122) u125 125)⟩,⟨Z506,(R u28 Z1391 28),(R u48 Z2390 48),Z3505⟩,⟨(R u71 Z727 71),Z1571,(R u100 Z2693 100),Z3835⟩,⟨Z949,Z1866,Z2833,Z3975⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4119,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1226 57),(R u48 (R u44 Z2236 44) 48),Z3291⟩,⟨Z580,Z1462,(R u48 (R u44 Z2453 44) 48),Z3614⟩,⟨(R u1 Z806 1),(R u1 Z1649 1),Z2739,Z3881⟩,⟨Z1019,(R Z1904 u69 69),Z2853,Z4003⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4159,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1269,(R (R Z2323 u105 105) u125 125),Z3331⟩,⟨Z625,Z1488,(R Z2537 u114 114),Z3691⟩,⟨(R u50 Z863 50),(R u100 Z1721 100),(R u50 Z2765 50),Z3927⟩,⟨(R u6 Z1063 6),Z1958,Z2899,Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
