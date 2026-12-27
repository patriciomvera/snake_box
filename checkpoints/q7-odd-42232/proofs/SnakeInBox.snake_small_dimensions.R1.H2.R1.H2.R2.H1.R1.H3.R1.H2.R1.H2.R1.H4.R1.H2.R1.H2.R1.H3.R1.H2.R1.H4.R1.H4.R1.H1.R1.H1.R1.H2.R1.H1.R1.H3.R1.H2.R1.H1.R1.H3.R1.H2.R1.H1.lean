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
private def s2475784 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 112163408068740) (lf 68727060930637)) (node (node (lf 663569) (lf 16912539772) (lf 663569) (lf 663569)) (lf 132504104607917) (lf 15906480331) (lf 1085498367919587504)) (node (node (lf 50029859676187) (lf 17047175226) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023577) (lf 12617996332616565440534) (lf 3178765)) (node (lf 2617548835) (lf 139101174472861) (lf 15504007331) (lf 3162439))) (node (node (node (lf 1122437) (lf 12080685108) (lf 1122437) (lf 1122437)) (lf 4094042157) (lf 118211393151171) (lf 1135039063399170220)) (node (node (lf 10403111059) (lf 16643981329) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 14027448523) (lf 16980582645)) (node (node (lf 1946378261) (lf 138551887888456) (lf 1946378261) (lf 1946378261)) (lf 94902964506261946789871642) (lf 51133398278171) (lf 3424537)) (node (lf 29140078370853) (lf 140200686117051) (lf 128108608643271) (lf 3359067))) (node (node (node (lf 6198790635083801870468) (lf 16643981317) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719403) (lf 128107132035271) (lf 132507192058031)) (node (node (lf 810733705035423876) (lf 98967321215016) (lf 810733705035423876) (lf 810733705035423876)) (lf 6936804533563976614036) (lf 16174948557) (lf 208915598639164)) (node (node (lf 14832345237) (lf 131956831289446) (lf 14832345237) (lf 14832345237)) (lf 1548349) (lf 68725718605853) (lf 3522857)) (node (lf 6912548903) (lf 11806208974138999439392) (lf 132506789159081) (lf 3457383))) (node (node (node (lf 918828892453732484) (lf 12886007872) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040583343) (lf 120410282221763) (lf 1974385)) (node (node (lf 2214797335) (lf 119858847760436) (lf 2214797335) (lf 2214797335)) (lf 3825639465) (lf 14698569923) (lf 3187075)) (node (lf 12819095707) (lf 95507501207548606221221916) (lf 14765654176) (lf 3473719)) (node (lf 10920724719606218145800) (lf 13624713411) (lf 1071986469458690250) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 56630687899719) (lf 110016824881924623630434348)) (node (node (lf 1712273) (lf 10201735192) (lf 1712273) (lf 1712273)) (lf 8855301943827497287824) (lf 14832738501) (lf 1085497268139327664)) (node (node (lf 50031738740763) (lf 126456722931776) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184565) (lf 14430027926) (lf 3293453)) (node (lf 6644129827) (lf 9298023808194401632412) (lf 7315677221) (lf 3342663))) (node (node (node (lf 73735) (lf 13422362629) (lf 73735) (lf 73735)) (lf 90673421238059478307651620) (lf 7896134315035445444742) (lf 62129856929839)) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 16040714443) (lf 2039929)) (node (node (lf 6241394717) (lf 128657222615126) (lf 6241394717) (lf 6241394717)) (lf 105016045559987) (lf 12765561280206010400794) (lf 3178785)) (node (lf 88253503491431971867082756) (lf 140200551866527) (lf 1071984270166999206) (lf 3277151))) (node (node (node (lf 368657) (lf 2080773) (lf 368657) (lf 368657)) (lf 4228243495) (lf 1044949476249747652) (lf 131407411994831)) (node (node (lf 5838659603) (lf 117659019165736) (lf 5838659603) (lf 5838659603)) (lf 9002857884217955877012) (lf 712787) (lf 139104127525053)) (node (node (lf 2214846491) (lf 131957099724906) (lf 2214846491) (lf 2214846491)) (lf 68723839311931) (lf 16980353243) (lf 3309867)) (node (lf 96218610196643) (lf 106115288670369) (lf 1080992019110232232) (lf 3441003))) (node (node (node (lf 385055) (lf 14362402902) (lf 385055) (lf 385055)) (lf 62126769446959) (lf 129207314768067) (lf 1657386792662171696)) (node (node (lf 101715094462613) (lf 136351522422836) (lf 101715094462613) (lf 101715094462613)) (lf 4362543129) (lf 679957) (lf 3260675)) (node (lf 35736342749209) (lf 106115557187757) (lf 14765654176) (lf 3440955)) (node (lf 6789194545579406164104) (lf 15235342531) (lf 1071985919098699946) (lf 3506547)))) (node (node (node (node (lf 1597587) (lf 139269) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 98530627489893313900199942) (lf 139104127639757)) (node (node (lf 3422724115) (lf 12482723857) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 1695823) (lf 203416228479026)) (node (node (lf 120407194837147) (lf 138551351017536) (lf 120407194837147) (lf 120407194837147)) (lf 106115288604825) (lf 712729) (lf 3244303)) (node (lf 11476983971) (lf 35738356244511) (lf 195719646969892) (lf 3342667))) (node (node (node (lf 1122439) (lf 14630469637) (lf 1122439) (lf 1122439)) (lf 15906218155) (lf 1646665) (lf 61030076833839)) (node (node (lf 29139004497941) (lf 117657945423896) (lf 29139004497941) (lf 29139004497941)) (lf 11363464596172608782372) (lf 62127843434573) (lf 136905574121656)) (node (node (lf 10805813403) (lf 17047404630) (lf 10805813403) (lf 10805813403)) (lf 105015911276699) (lf 120960977617050) (lf 3227941)) (node (lf 774711505958748292) (lf 1144019871287591070) (lf 136905372803303) (lf 3391845))) (node (node (node (lf 630829) (lf 10201653272) (lf 630829) (lf 630829)) (lf 11879702695) (lf 1044949476249747592) (lf 140203773452495)) (node (node (lf 118207768879251) (lf 131952670539816) (lf 118207768879251) (lf 118207768879251)) (lf 4228177943) (lf 6107619411) (lf 139104060407996)) (node (node (lf 4228112411) (lf 136355548954736) (lf 4228112411) (lf 4228112411)) (lf 68723570860061) (lf 16980353229) (lf 3375413)) (node (lf 783718705347707014) (lf 869299194305052832) (lf 59930565173291) (lf 3285391))) (node (node (node (lf 1695879) (lf 15436144742) (lf 1695879) (lf 1695879)) (lf 91880723694654925561987088) (lf 5167996997) (lf 1657386792527724592)) (node (node (lf 101715631349897) (lf 109963645616186) (lf 101715631349897) (lf 101715631349897)) (lf 8120639513) (lf 761925) (lf 3416479)) (node (lf 10805829785) (lf 103916399665309) (lf 811075) (lf 3277119)) (node (lf 8560118009301034123400) (lf 1613893) (lf 62129722712109) (lf 3408249)))) (node (node (node (node (lf 73733) (lf 10201636888) (lf 73733) (lf 73733)) (lf 3288703019) (lf 127007083520195) (lf 1135039063399416012)) (node (node (lf 10134659219) (lf 14630469649) (lf 10134659219) (lf 10134659219)) (lf 417827) (lf 7449747535) (lf 1859795)) (node (node (lf 837756402579759250) (lf 126457259802696) (lf 837756402579759250) (lf 837756402579759250)) (lf 864792845361676440) (lf 598041) (lf 3391763)) (node (lf 1351717) (lf 4228341791) (lf 1612349146651181094) (lf 3342673))) (node (node (node (lf 1122313) (lf 15704342533) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 5436416069) (lf 132507192090831)) (node (node (lf 99516071190675) (lf 131951596797976) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608667668) (lf 132505178595529) (lf 2072701)) (node (node (lf 10805813397) (lf 136354072559706) (lf 10805813397) (lf 10805813397)) (lf 855787295844221082) (lf 1810525) (lf 3326247)) (node (lf 1368103) (lf 96716463925156082222497824) (lf 136904835915945) (lf 3539301))) (node (node (node (lf 1679493) (lf 12080701492) (lf 1679493) (lf 1679493)) (lf 12819226795) (lf 58829979639883) (lf 8855513644349823500462)) (node (node (lf 963857191877664902) (lf 102266661453876) (lf 963857191877664902) (lf 963857191877664902)) (lf 1396149973103722518) (lf 6107586579) (lf 2089150)) (node (node (lf 10805829787) (lf 17047683192) (lf 10805829787) (lf 10805829787)) (lf 68723839311917) (lf 52232909938719) (lf 3522869)) (node (lf 26940786663461) (lf 5033730115) (lf 131407546245323) (lf 3441009))) (node (node (node (lf 927837191354318982) (lf 16107233392) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849705) (lf 7315628109) (lf 132507192074417)) (node (node (lf 828750302635278472) (lf 128655343566906) (lf 828750302635278472) (lf 828750302635278472)) (lf 31339638497305) (lf 1531274456344330260) (lf 3547567)) (node (lf 12953329821) (lf 106115557138605) (lf 7181459523) (lf 3440961)) (node (lf 58827831894059) (lf 598085) (lf 68726792478765) (lf 3539321))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (lf 129204361732267) (lf 112163609419908) (lf 68727060930605)) (node (node (lf 1187977) (lf 2080775) (lf 1187977) (lf 1187977)) (lf 132504104607913) (lf 14027432133) (lf 8892402629997261095088)) (node (node (lf 32437539397651) (lf 109964048269376) (lf 32437539397651) (lf 32437539397651)) (lf 66524279021593) (lf 14430126278) (lf 3195149)) (node (lf 2885984291) (lf 139100905971885) (lf 15772442819) (lf 3211591))) (node (node (node (lf 1220741) (lf 12483338298) (lf 1220741) (lf 1220741)) (lf 4094009381) (lf 127007486173379) (lf 1957999)) (node (node (lf 12013756563) (lf 16912449553) (lf 12013756563) (lf 12013756563)) (lf 12148170915) (lf 14027448519) (lf 16712114357)) (node (node (lf 6241361947) (lf 17047289928) (lf 6241361947) (lf 6241361947)) (lf 11584834534455804051498) (lf 51133398212635) (lf 3162395)) (node (lf 3020234789) (lf 140200686117039) (lf 131407277777095) (lf 3391835))) (node (node (node (lf 7379382255801213173892) (lf 16644087928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719399) (lf 128107132035269) (lf 140203907735759)) (node (node (lf 1237015) (lf 102265856147496) (lf 1237015) (lf 1237015)) (lf 9002857885867424759972) (lf 16174948553) (lf 1711436585126035516)) (node (node (lf 14832607389) (lf 136354877866086) (lf 14832607389) (lf 14832607389)) (lf 35738222026805) (lf 8389369933) (lf 3162411)) (node (lf 6912532515) (lf 106115691421881) (lf 136904835670185) (lf 3539303))) (node (node (node (lf 253969) (lf 13422362631) (lf 253969) (lf 253969)) (lf 8781505959783715651750) (lf 129207314784459) (lf 62129856946257)) (node (node (lf 2214797333) (lf 126455917625396) (lf 2214797333) (lf 2214797333)) (lf 3825639449) (lf 14698569875) (lf 3195139)) (node (lf 12819095703) (lf 95509714830349899919622172) (lf 1802400) (lf 3522871)) (node (lf 10920724719606218129416) (lf 14161584323) (lf 1071986469458690218) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 56630151012419) (lf 139104396091627)) (node (node (lf 1204243) (lf 11274616849) (lf 1204243) (lf 1204243)) (lf 8855301943827363070096) (lf 15906480325) (lf 811091)) (node (node (lf 50031738707987) (lf 128655746220096) (lf 50031738707987) (lf 50031738707987)) (lf 101716973658265) (lf 118211594469526) (lf 3326221)) (node (lf 11208532131) (lf 9298023808193998979228) (lf 6644342821) (lf 3490121))) (node (node (node (lf 188423) (lf 13422862408) (lf 188423) (lf 188423)) (lf 11879686315) (lf 8486430125394151096454) (lf 62129856897103)) (node (node (lf 29138736029715) (lf 102264782405656) (lf 29138736029715) (lf 29138736029715)) (lf 837768498751226002) (lf 16040714439) (lf 25233924152)) (node (node (lf 4093878293) (lf 131955757547606) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 121510733439179) (lf 3211553)) (node (lf 99517145063587) (lf 864796144299262110) (lf 1044962122311188646) (lf 3318163))) (node (node (node (lf 630801) (lf 2080901) (lf 630801) (lf 630801)) (lf 7449468967) (lf 936859236700815496) (lf 131407411994799)) (node (node (lf 5838725143) (lf 119858042454056) (lf 5838725143) (lf 5838725143)) (lf 9002857885867424645268) (lf 745555) (lf 139104597410012)) (node (node (lf 2214846487) (lf 136355146301546) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 14832853149) (lf 3457325)) (node (lf 127004935774371) (lf 7121298999747529801888) (lf 1117020816129196200) (lf 3457387))) (node (node (node (lf 9961593105864873607174) (lf 14630469639) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605737) (lf 981897982156300482) (lf 13577312605488510795824)) (node (node (lf 88520954929289) (lf 138550545711156) (lf 88520954929289) (lf 88520954929289)) (lf 8120705081) (lf 6241804357) (lf 3293443)) (node (lf 35736342732825) (lf 106115557187741) (lf 1859683) (lf 3522875)) (node (lf 8560118009301034123428) (lf 14161633475) (lf 1941613) (lf 3539315)))) (node (node (node (node (lf 1597603) (lf 1089553) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 98531217785703672605851654) (lf 139104127639725)) (node (node (lf 1812127763) (lf 12885426193) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 5436465227) (lf 2007267)) (node (node (lf 120409073885339) (lf 17047224384) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184553) (lf 5839069209) (lf 3260687)) (node (lf 12013854883) (lf 4362592303) (lf 195720318058532) (lf 3178833))) (node (node (node (lf 1237127) (lf 14630821978) (lf 1237127) (lf 1237127)) (lf 11879686309) (lf 44535120453701) (lf 13503516619794991923246)) (node (node (lf 3556974613) (lf 119856968712216) (lf 3556974613) (lf 3556974613)) (lf 11363464596172608782356) (lf 12396576851988690042896) (lf 16712106168)) (node (node (lf 10537361557) (lf 126458467762266) (lf 10537361557) (lf 10537361557)) (lf 105015911211163) (lf 120960977551514) (lf 3309861)) (node (lf 810740302977712260) (lf 1144019321196232862) (lf 132506789404873) (lf 3424613))) (node (node (node (lf 9887797121271134814212) (lf 11274616839) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819243183) (lf 1044949476249731208) (lf 140203773452463)) (node (node (lf 118208171548823) (lf 136350717116456) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973103820838) (lf 5839151171) (lf 1139544861982818492)) (node (node (lf 6375596059) (lf 138554572243056) (lf 6375596059) (lf 6375596059)) (lf 35738221977645) (lf 16980353181) (lf 3391797)) (node (lf 1035920284480454790) (lf 869299194036617376) (lf 13355938164705535475786) (lf 3342703))) (node (node (node (lf 1433759) (lf 15704342535) (lf 1433759) (lf 1433759)) (lf 91882494582086001678942224) (lf 5436448837) (lf 132507192107241)) (node (node (lf 720660063086346376) (lf 117660227125306) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737953542185) (lf 761877) (lf 3449251)) (node (lf 12953329823) (lf 139100906021045) (lf 811043) (lf 3350935)) (node (lf 8560118009301034107016) (lf 4899512387) (lf 8389501035) (lf 3424633)))) (node (node (node (node (lf 172037) (lf 11274616837) (lf 172037) (lf 172037)) (lf 3020251173) (lf 118211393167559) (lf 1135039063399415980)) (node (node (lf 10403094675) (lf 15435874321) (lf 10403094675) (lf 10403094675)) (lf 417811) (lf 5302214727) (lf 1859763)) (node (node (lf 981871590655615122) (lf 128656283091016) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116994424494424216) (lf 991257) (lf 3424531)) (node (lf 2751766563) (lf 11732417495893935505438) (lf 1612345298024710182) (lf 3391829))) (node (node (node (lf 40134926082057) (lf 15704563818) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 5436416009) (lf 132507192090799)) (node (node (lf 99516339658901) (lf 136349643374616) (lf 99516339658901) (lf 99516339658901)) (lf 103916265447589) (lf 16174948559) (lf 68726792364093)) (node (node (lf 12684894365) (lf 138553095848026) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 8389369947) (lf 3408169)) (node (lf 2751782947) (lf 11806208975238779568176) (lf 128108608430249) (lf 3359079))) (node (node (node (lf 1417373) (lf 12482723847) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 58829979607107) (lf 9372026984762365821102)) (node (node (lf 963857191810515078) (lf 105565196386356) (lf 963857191810515078) (lf 963857191810515078)) (lf 1396149972701069334) (lf 14698602707) (lf 17114710206)) (node (node (lf 10805829783) (lf 17047715964) (lf 10805829783) (lf 10805829783)) (lf 68723839311901) (lf 1576312102153994270) (lf 3359031)) (node (lf 10920724719606218145828) (lf 5570601027) (lf 130307900137643) (lf 3457393))) (node (node (node (lf 139273) (lf 16643981319) (lf 139273) (lf 139273)) (lf 132504104607919) (lf 14027432139) (lf 132507057856721)) (node (node (lf 828750302635262088) (lf 131953878499386) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524279119913) (lf 1761367) (lf 3383707)) (node (lf 12953329817) (lf 106115557138589) (lf 7181459491) (lf 3473729)) (node (lf 58827831861283) (lf 630853) (lf 8389533805) (lf 3187075))))) (node (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 1630279) (lf 8389501005)) (node (node (lf 1319057) (lf 2080903) (lf 1319057) (lf 1319057)) (lf 7084346957107568115856) (lf 14832771277) (lf 1085498367919390896)) (node (node (lf 50031738724379) (lf 117660629778496) (lf 50031738724379) (lf 50031738724379)) (lf 106115288703145) (lf 14430126230) (lf 3244301)) (node (lf 3422855203) (lf 139100905971869) (lf 15772442787) (lf 3227975))) (node (node (node (lf 1351813) (lf 12885426181) (lf 1351813) (lf 1351813)) (lf 7315234853) (lf 127008023044291) (lf 62129856929895)) (node (node (lf 14161240211) (lf 2080785) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 16040730831) (lf 16980549813)) (node (node (lf 2214830101) (lf 119861129461846) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051482) (lf 12765570287955625001034) (lf 3244315)) (node (lf 3557105701) (lf 140200686117023) (lf 131407277777063) (lf 3440987))) (node (node (node (lf 7379454313395251101828) (lf 16912449541) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 128106595131529) (lf 140203907735727)) (node (node (lf 5838675991) (lf 105564391079976) (lf 5838675991) (lf 5838675991)) (lf 9002857885867424759956) (lf 8855378520966094717072) (lf 1711436585126035516)) (node (node (lf 8117414157133615939732) (lf 138553901154406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026797) (lf 8389369885) (lf 3244331)) (node (lf 6912598055) (lf 106115691389089) (lf 1117024664621465800) (lf 3359083))) (node (node (node (lf 385041) (lf 13422878792) (lf 385041) (lf 385041)) (lf 1450033) (lf 120410416439491) (lf 62129856946225)) (node (node (lf 84626873552489231146975240) (lf 128654940913716) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 8120639541) (lf 761939) (lf 3219847)) (node (lf 855771900802187414) (lf 95509714816837451367415836) (lf 14765654176) (lf 3359035)) (node (lf 101716168319113) (lf 15235326147) (lf 1071986469458493610) (lf 3424627)))) (node (node (node (node (lf 1597575) (lf 1089543) (lf 1597575) (lf 1597575)) (lf 129204361715875) (lf 56630687883331) (lf 132507057873101)) (node (node (lf 1543675923) (lf 12080021521) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 15906611405) (lf 811059)) (node (node (lf 10404368998033204142098) (lf 131954281152576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280873) (lf 712777) (lf 3162383)) (node (lf 11476967587) (lf 1564735) (lf 195720318304324) (lf 3162443))) (node (node (node (lf 319495) (lf 14362001413) (lf 319495) (lf 319495)) (lf 11611234469) (lf 8486466157489772093574) (lf 62129856897071)) (node (node (lf 1946329107) (lf 105563317338136) (lf 1946329107) (lf 1946329107)) (lf 1482805) (lf 1071971074416656582) (lf 136905641238713)) (node (node (lf 6241361941) (lf 136353804124246) (lf 6241361941) (lf 6241361941)) (lf 103916399648939) (lf 121510733439131) (lf 3277089)) (node (lf 99517413499043) (lf 1144019871287689390) (lf 1071984270166769830) (lf 3514795))) (node (node (node (lf 368645) (lf 139271) (lf 368645) (lf 368645)) (lf 7449600047) (lf 8560226109437932765320) (lf 140203773485263)) (node (node (lf 84023517438318590189256710) (lf 126455112319016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3825623079) (lf 680003) (lf 139104597409980)) (node (node (lf 4228128799) (lf 138554169589866) (lf 4228128799) (lf 4228128799)) (lf 68723570860085) (lf 139103053766861) (lf 3260721)) (node (lf 127005338443943) (lf 869299194305118384) (lf 1925227) (lf 3342701))) (node (node (node (lf 1302663) (lf 14630838362) (lf 1302663) (lf 1302663)) (lf 62126769446957) (lf 1053955576194228418) (lf 13577312605488510795824)) (node (node (lf 101715631349911) (lf 17047126068) (lf 101715631349911) (lf 101715631349911)) (lf 3825541145) (lf 6241804309) (lf 3326211)) (node (lf 10625473221738958618640) (lf 139101174472891) (lf 843875) (lf 3178813)) (node (lf 8560081976655523119240) (lf 15235375299) (lf 7584194667) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 1187973) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 113812943986883) (lf 139104396091597)) (node (node (lf 5570256915) (lf 13422362641) (lf 5570256915) (lf 5570256915)) (lf 3557187603) (lf 5436465223) (lf 2007251)) (node (node (lf 120409073901723) (lf 117661166649416) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184537) (lf 8120885273) (lf 3293455)) (node (lf 15235113123) (lf 4362592287) (lf 1892455) (lf 3211601))) (node (node (node (lf 1368199) (lf 15435874309) (lf 1368199) (lf 1368199)) (lf 12685025453) (lf 40136939708425) (lf 132507192090855)) (node (node (lf 3557007381) (lf 126454038577176) (lf 3557007381) (lf 3557007381)) (lf 11363446580124630417428) (lf 114912858317001) (lf 136905574121656)) (node (node (lf 12684861595) (lf 128657491050586) (lf 12684861595) (lf 12684861595)) (lf 102816351084699) (lf 990912328639266970) (lf 3326245)) (node (lf 810742502000967812) (lf 1581121) (lf 132506789404841) (lf 3457381))) (node (node (node (lf 1286277) (lf 11275395112) (lf 1286277) (lf 1286277)) (lf 16040468655) (lf 1663051) (lf 9372026984762366017742)) (node (node (lf 118208171532435) (lf 138549740404776) (lf 118208171532435) (lf 118208171532435)) (lf 1396149973103820822) (lf 5839151123) (lf 2089198)) (node (node (lf 4228112407) (lf 17047617648) (lf 4228112407) (lf 4228112407)) (lf 35738221977629) (lf 1135028616763637916) (lf 3424565)) (node (lf 1035923583015338118) (lf 869298094524989600) (lf 13355938164705535475754) (lf 3375473))) (node (node (node (lf 1695903) (lf 15704580202) (lf 1695903) (lf 1695903)) (lf 106114751783085) (lf 6241787981) (lf 132507192107217)) (node (node (lf 828750302635278484) (lf 119859250413626) (lf 828750302635278484) (lf 828750302635278484)) (lf 35737953542169) (lf 565269) (lf 3482023)) (node (lf 106113677893785) (lf 139100906021037) (lf 7181492323) (lf 3375425)) (node (lf 1400875) (lf 565315) (lf 7315742797) (lf 3449251)))) (node (node (node (node (lf 303109) (lf 11275378728) (lf 303109) (lf 303109)) (lf 7315234859) (lf 127007486189767) (lf 1080994218401956012)) (node (node (lf 12013707411) (lf 15704342545) (lf 12013707411) (lf 12013707411)) (lf 3959840803) (lf 7449731143) (lf 1728691)) (node (node (lf 1286173) (lf 131954818023496) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 8120770585) (lf 3522835)) (node (lf 3020202019) (lf 106115691405487) (lf 1612349146650951718) (lf 3490133))) (node (node (node (lf 79791760533807327459983364) (lf 16107044869) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906349229) (lf 12101424440460528091144) (lf 140203907735783)) (node (node (lf 702645114753925252) (lf 138548666662936) (lf 702645114753925252) (lf 702645114753925252)) (lf 103916265447573) (lf 14027432137) (lf 208915598770268)) (node (node (lf 14832378013) (lf 17047437402) (lf 14832378013) (lf 14832378013)) (lf 846779546229620890) (lf 6241869853) (lf 3424553)) (node (lf 3154452519) (lf 11806208975238779568160) (lf 136905372803273) (lf 3408231))) (node (node (node (lf 1679517) (lf 12483354682) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 12175256455500821782594) (lf 9372026984762097385646)) (node (node (lf 1253401) (lf 109963242962996) (lf 1253401) (lf 1253401)) (lf 1515577) (lf 14430134467) (lf 17114710206)) (node (lf 12819112095) (lf 68723570810925) (lf 14832771233) (lf 3408183)) (node (lf 10920688686960707141640) (lf 5033746499) (lf 131407411962059) (lf 3482023))) (node (node (node (lf 270353) (lf 16644104312) (lf 270353) (lf 270353)) (lf 106114751766697) (lf 13758980293) (lf 132506789224625)) (node (node (lf 1269787) (lf 136351925076026) (lf 1269787) (lf 1269787)) (lf 35737953443865) (lf 6376054855) (lf 3211529)) (node (lf 7084274890716363292816) (lf 139101174472885) (lf 15772475619) (lf 3522881)) (node (lf 10994520702001000833058) (lf 112713432342723) (lf 7584194637) (lf 3219847))))) (node (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 56629748359235) (lf 8389500973)) (node (node (lf 1450129) (lf 10200743953) (lf 1450129) (lf 1450129)) (lf 8855234388183685070992) (lf 15906513101) (lf 1085498367650955440)) (node (node (lf 32437673615379) (lf 119859653066816) (lf 32437673615379) (lf 32437673615379)) (lf 106115288703129) (lf 118211594469526) (lf 3260685)) (node (lf 2886000675) (lf 7084401006900703232156) (lf 1053968771877191842) (lf 3293511))) (node (node (node (lf 1613957) (lf 12885991488) (lf 1613957) (lf 1613957)) (lf 7315365933) (lf 127008023109831) (lf 62129856929871)) (node (node (lf 7748434236364146507923) (lf 92369177608216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824099) (lf 13893198023) (lf 138555110105268)) (node (node (lf 4093911069) (lf 126458199326806) (lf 4093911069) (lf 4093911069)) (lf 11584825526706189451290) (lf 12765570287955625000986) (lf 3277083)) (node (lf 3557138469) (lf 140200551866543) (lf 1071984270166999238) (lf 3490139))) (node (node (node (lf 237585) (lf 16912523388) (lf 237585) (lf 237585)) (lf 4228243499) (lf 128107132035209) (lf 140203773485287)) (node (node (lf 2080563219) (lf 109962437656616) (lf 2080563219) (lf 2080563219)) (lf 9002839869819446395028) (lf 1728595) (lf 139104664527069)) (node (node (lf 1302559) (lf 17047535718) (lf 1302559) (lf 1302559)) (lf 35738222026781) (lf 14832853197) (lf 3260715)) (node (lf 88859811084653856798556166) (lf 106115691323553) (lf 1117024664621465768) (lf 3391851))) (node (node (node (lf 647185) (lf 14362001415) (lf 647185) (lf 647185)) (lf 35737416622121) (lf 129207314800843) (lf 1657386792662171728)) (node (node (lf 88520954929301) (lf 131953475846196) (lf 88520954929301) (lf 88520954929301)) (lf 4362543145) (lf 680005) (lf 3227907)) (node (lf 1318945) (lf 106115557187765) (lf 1704096) (lf 3391803)) (node (lf 101716705222793) (lf 13624729795) (lf 1062978719843958954) (lf 3473779)))) (node (node (node (node (lf 1335443) (lf 1106053) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 56630687948871) (lf 132507057873069)) (node (node (lf 1812111379) (lf 12080783412) (lf 1812111379) (lf 1812111379)) (lf 434227) (lf 8707854109071898132676) (lf 679987)) (node (node (lf 102815008792731) (lf 136352327729216) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280857) (lf 991319) (lf 3211535)) (node (lf 15235063971) (lf 4362592315) (lf 195720318304292) (lf 3293515))) (node (node (node (lf 581639) (lf 14362386518) (lf 581639) (lf 581639)) (lf 12684992683) (lf 8486466157489704943750) (lf 61030076833871)) (node (node (lf 3556941843) (lf 109961363914776) (lf 3556941843) (lf 3556941843)) (lf 33538661834789) (lf 1712209) (lf 16712106216)) (node (node (lf 6241624093) (lf 138552827412566) (lf 6241624093) (lf 6241624093)) (lf 103916399648923) (lf 120960977617098) (lf 3178789)) (node (lf 99517413531813) (lf 1144019871287689374) (lf 1071983720075411622) (lf 3375461))) (node (node (node (lf 368669) (lf 10200743943) (lf 368669) (lf 368669)) (lf 11879702699) (lf 1044945627757707400) (lf 140203773485231)) (node (node (lf 87421443301523) (lf 128654135607336) (lf 87421443301523) (lf 87421443301523)) (lf 4228276263) (lf 679955) (lf 139104597278908)) (node (node (lf 2080595991) (lf 17047568490) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 139103053766813) (lf 3309873)) (node (lf 127005338427555) (lf 869299194305118368) (lf 61030211084331) (lf 3211631))) (node (node (node (lf 1433735) (lf 15435874311) (lf 1433735) (lf 1433735)) (lf 62126769446953) (lf 1053962173263995074) (lf 1657386792661942320)) (node (node (lf 101715631349909) (lf 105565599039546) (lf 101715631349909) (lf 101715631349909)) (lf 8120639529) (lf 5570600981) (lf 3350935)) (node (lf 106113677910169) (lf 103916399665325) (lf 876643) (lf 3277117)) (node (lf 8560118005452542083208) (lf 8338874188302428700867) (lf 68727060930667) (lf 3375481)))) (node (node (node (node (lf 1089541) (lf 10200743941) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 118210990497987) (lf 139104396091565)) (node (node (lf 82814444134824463330082835) (lf 14362001425) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 483379) (lf 6376005711) (lf 2007219)) (node (node (lf 120409073868947) (lf 119860189937736) (lf 120409073868947) (lf 120409073868947)) (lf 136901614182553) (lf 991305) (lf 3326223)) (node (lf 8338730055520019054755) (lf 4228341807) (lf 1612349146651181126) (lf 3244369))) (node (node (node (lf 1630343) (lf 15436128358) (lf 1630343) (lf 1630343)) (lf 15906250925) (lf 5436416071) (lf 140203907735787)) (node (node (lf 86321931657363) (lf 128653061865496) (lf 86321931657363) (lf 86321931657363)) (lf 11363464594523139899412) (lf 14027448521) (lf 16712007864)) (node (node (lf 14832345243) (lf 131956025983066) (lf 14832345243) (lf 14832345243)) (lf 855787295844221098) (lf 120410617757850) (lf 3211559)) (node (lf 810742502202318980) (lf 35738356260913) (lf 136904835915977) (lf 3506533))) (node (node (node (lf 1417349) (lf 12080021511) (lf 1417349) (lf 1417349)) (lf 11745452199) (lf 58829979623499) (lf 9372026984762366017710)) (node (node (lf 711652314142883974) (lf 17047027752) (lf 711652314142883974) (lf 711652314142883974)) (lf 1396146674166186006) (lf 6107586627) (lf 17114710206)) (node (node (lf 6375596055) (lf 138555109113976) (lf 6375596055) (lf 6375596055)) (lf 68723839311925) (lf 52232909938767) (lf 3473717)) (node (lf 1384489) (lf 4765294659) (lf 13355929156955920744490) (lf 3408241))) (node (node (node (lf 1695919) (lf 16107044871) (lf 1695919) (lf 1695919)) (lf 106114751783081) (lf 6241755205) (lf 132507192074449)) (node (node (lf 828746454143238280) (lf 126456320278586) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524816023605) (lf 6241689621) (lf 3514795)) (node (lf 10805813401) (lf 139100906021021) (lf 6913024067) (lf 3408193)) (node (lf 58827831877675) (lf 5167980613) (lf 7315742765) (lf 3473785)))) (node (node (node (node (lf 565253) (lf 12080021509) (lf 565253) (lf 565253)) (lf 3288703013) (lf 127008023060679) (lf 1135037413930401964)) (node (node (lf 14161191059) (lf 16107044881) (lf 14161191059) (lf 14161191059)) (lf 3959840787) (lf 7449862223) (lf 134155586912434)) (node (node (lf 2214830107) (lf 136352864600136) (lf 2214830107) (lf 2214830107)) (lf 34638710399019) (lf 1794139) (lf 3277079)) (node (lf 3557072931) (lf 106115691405471) (lf 13208364209366475784230) (lf 3424599))) (node (node (node (lf 110512261243017) (lf 16107217008) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486564) (lf 128106595147973) (lf 132507192058063)) (node (node (lf 810733704834072708) (lf 17046896664) (lf 810733704834072708) (lf 810733704834072708)) (lf 134702322458773) (lf 132505178579145) (lf 208915598770236)) (node (node (lf 12684861589) (lf 128658296356966) (lf 12684861589) (lf 12684861589)) (lf 855786745484361882) (lf 68725718605901) (lf 3457321)) (node (lf 56628003282983) (lf 11806208975238511067168) (lf 136905372803241) (lf 3424615))) (node (node (node (lf 1679533) (lf 12885426183) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 12175328513094859710530) (lf 9372022478413690945710)) (node (node (lf 18143619768341) (lf 117659824472116) (lf 18143619768341) (lf 18143619768341)) (lf 4362543157) (lf 14430134419) (lf 3162371)) (node (lf 10671579287) (lf 68723570810909) (lf 1802448) (lf 3424567)) (node (lf 10920724715757726105608) (lf 13356277955) (lf 129207851638955) (lf 3539313))) (node (node (node (lf 401425) (lf 16912449543) (lf 401425) (lf 401425)) (lf 132503030833321) (lf 14832738507) (lf 1085498367919587536)) (node (node (lf 32437673631771) (lf 138550948364346) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023593) (lf 6376054807) (lf 3227913)) (node (lf 1335331) (lf 139101174472877) (lf 15504007363) (lf 3547567)) (node (lf 10994736874783114616866) (lf 109964384813188) (lf 7584194605) (lf 3375485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x257608c800300c1 0x257e17282eb11b5 0x1fba4b0c1cb0b55 0x1a4435587e11016) (w 0x2596379880492c7 0x1c3c03549678d7a 0x1b8c3fe870e92d3 0x7144b5c00100d6)) (q (w 0x11941f7496d8386 0x25c620f850292df 0x17ec4b9c3570d7d 0xa841b3833892eb) (w 0x184c308806092ef 0x25e6405875a8c23 0x25f6169897b8fde 0x14c36f87fb0e01))) (q (q (w 0x179a4c0c00112ff 0x24c1c58308d2 0x18942cc46df8dbe 0x14c3728702930b) (w 0x65a387c70f0e07 0x1204030498784ba 0x26262f185e9047a 0x1824c5c3770c21)) (q (w 0x69c4bf498d8a9a 0x1b8c000497f8002 0x1a7a372c6e5015e 0x1d4c159498f8afa) (w 0x70416949918de2 0x265606282d49327 0x16343dac6f50f69 0x26661fa858c932f)))) (q (q (q (w 0x14c24cdc39f0671 0xea436e499d822e 0x26863ee87c0933f 0xb4c2cc89a38ec2) (w 0x32c064896c934b 0x26a640187f0934f 0x190c36a49ab8f62 0xea41d38078935b)) (q (w 0x26c624086ca935f 0x1f124d9c26100f1 0x26d63ff87c59016 0x26de2b785f30ba5) (w 0x17a24dcc6a30d3d 0x16e42d549bb8c6a 0x17b42ea49bd8396 0x8442f449bf8ade))) (q (q (w 0x194c25580789383 0x26ce25589b29387 0x26c24e2c24103f9 0x132c34849b188fe) (w 0x27262b6858e938f 0x1eea4e5c3f90b21 0x166c3a889cd9016 0xa3c17081c1056a)) (q (w 0xa441a682b0939f 0x1c9c3e8874693a3 0x16ac34c85068e8f 0x1d4a4e9c41f0b6e) (w 0x1fb43c249a99352 0x275618486b08f0b 0xad23c5c6f70f15 0x1d924ebc01d0036))))) (q (q (q (q (w 0x276619187658df6 0x16424edc7dd0fed 0x1fd43ec49dd8ada 0x27343f749df8fe6) (w 0x278e3da875693c3 0x27962b682b50b22 0x1a8c4f3c30d0d69 0x1e6e401879a93d3)) (q (w 0x18237bc6f70f39 0x1be43ac479d86fe 0x27ae14183d48eb3 0x159a4edc9db0e7d) (w 0x1bc43de49ed8986 0x25de1d0897693df 0x10aa4f8c9790ea1 0x137425186af0882))) (q (q (w 0x159c28285090d2a 0x27d6401880093e7 0x18f436b49f78fe2 0x16e418986b093f3) (w 0x1d4440587e093f7 0x1bd439f49fd8d22 0x28061a486c093ff 0x280e3fb89a10b31)) (q (w 0xf4a502c9a10b35 0x17ec4e44a078506 0x282e2e189e89413 0x283637987f30d55) (w 0x283e3f987f50ef1 0x1bec508c7ef0d55 0x1c8e3fd87229427 0x1aba50ac6f30fe5)))) (q (q (q (w 0x1ebc4ee4a178d2a 0x1d6c40587749433 0x286e20f85088eeb 0x18250ec5bd0d5d) (w 0x200c3d84a1f8c2e 0x288e40187529443 0x289635183090d65 0x1dda1b1c76d06c5)) (q (w 0x1a8c359476d9446 0x28a62d886ae944f 0x169a515c25d00f1 0x194436a4a2d883e) (w 0x28c6510873a945f 0x165a519c56d0b35 0x25943aa4a358ada 0x28e630a8a1e946f))) (q (q (w 0x277251dc6150d11 0x1b0251ec01f003a 0x1fd439e4a3f946e 0x1d0637c87408e7b) (w 0x284437d87bb1465 0x29062fd86bc9423 0x178a521c4db0a09 0xd341924a458d36)) (q (w 0x1ac3778716948f 0xa841b382c28ddf 0x27ae18289ea8e2f 0x1afa524c305140d) (w 0x29361a48a4b8bf6 0x293e2ba84090b2d 0x1dc638987d10ee1 0x1eba513c30f144d)))))) (q (q (q (q (q (w 0x9bc0f14a51939a 0xc3c35186b494a7 0x1e7e3fa879e94ab 0x1b5252bc8030e75) (w 0xc3c3584a598c6e 0x29763f886aa94b7 0x142252fc1b90b5d 0x7240f74a618836)) (q (w 0x4f42468a1e94c7 0x1bd43fb86aa943f 0x295c3a946f58e7e 0x1d4e20e85a68e7f) (w 0x295e188817b01f1 0xf424c6c54f1319 0x2632532c15b02c6 0x299e36586cd06fe))) (q (q (w 0x184534c3810d9d 0x299c30b8615131a 0xdc285886894cf 0x2242b34a6b8066) (w 0x19043434a6d810a 0x29c6244840094df 0x169c2d5864103a1 0x187a539c013084a)) (q (w 0x29d624680610aa6 0x1b5436c83a51365 0x5e42a9856294ef 0x19040e785a894f3) (w 0x1e761c0879c94f7 0x29f61f0847d0801 0x26023c6c7fb0f19 0x414085845b08ae)))) (q (q (q (w 0x7dc0fd85270a4a 0x16344b387b294ff 0x2a0e05982b29503 0x1af2542c3570d81) (w 0x1b8436f4a878be6 0x1b861fc858c8dbf 0x14a3f9c9670fe5 0xd0c15847018e02)) (q (w 0xef24b3c2f70522 0x2c41594a898686 0x2a2e14782d48163 0x1b8a387c70f00d5) (w 0x439b86e38ffa 0x15bc2f6858c8ffb 0x2a3e14b8690951b 0x1632548c5f30d7d))) (q (q (w 0x2a4e2b785f507f6 0xb5254ac1c10b35 0x2a660628a97871e 0x16621fbc3f70b19) (w 0x25943d94a9b8c46 0xb5254ec6c312cb 0x25945484a9f852e 0x163a551c58d1543)) (q (w 0x2014552c6f30f66 0x2aa63d7858e954f 0x14da37cc6f90ef9 0x15bc2c7477d88da) (w 0x1bc43d8858e9557 0x152436747b18fe2 0x2abe31186d4955b 0x1592558c4e30231))))) (q (q (q (q (w 0x9bc3344ab38a72 0x2ade1b983aa956b 0x2ae63fb87b50dc1 0x161a55dc26f03c1) (w 0x1a422c3c00f0022 0xa3c37dc6fb0fc2 0x2afe1a18324957b 0x2b062b681c30b31)) (q (w 0x2b0e15a84f50b21 0x272a21dc43b0ce1 0x2b160d282b113c6 0x1d7a3dfc7f50f7d) (w 0x27bc3f1475f8fea 0x704348859913df 0x2b2655e87ae958f 0xad2565c1c10b31))) (q (q (w 0x6944e44acd8166 0x2b462c3869e959f 0xe34569c6230dad 0x2b5e1c686d695ab) (w 0x270256cc28f0561 0x15d42cb49c18b0a 0x6941584adb8c4a 0x2836506880495bb)) (q (w 0x1fcc3554adf8d82 0x2b8e150833895c3 0xac2572c80b0fa9 0x1b040d288090eb2) (w 0x2ba62b68a9495cf 0x2bae35585fb0fe5 0x2bb637888010d79 0x2a12577c5bf0d5d)))) (q (q (q (w 0x1aaa378c6f11002 0xd343604af185ee 0x2bd62fd86c495e7 0x1d5456e4af78a72) (w 0x201436046f38de6 0x28fe51f82b095f3 0x175257dc5fb0b19 0x45c3be4afd936a)) (q (w 0x17bc35e477d8022 0x1c46388806a95ff 0x2c0616a89a705a5 0x1f6a581c5ed1555) (w 0x109428147db8fba 0x2c1e0e585a8960b 0x1a7a584c7db0ef5 0x4c1f48b0b8556))) (q (q (w 0x1b52586c42b0022 0x17ec3704b0f8c7a 0x28c08c46e18ada 0x2c4e2fd86669623) (w 0xb523b1c77f0ec5 0x1d6a58ac8050ebe 0x188c51a475b9426 0x2a1416f8b149427)) (q (w 0x177c29b4b15851e 0x2c661d586dc962f 0x1eca390c7f50e41 0x2bb43eb47b38fea) (w 0x191c36a4aed8cce 0x2c7629c8a009637 0x1b0a58fc26f0ce1 0x2c8e1a68b21900a))))))) (q (q (q (q (q (q (w 0x19c2592c2910561 0x29442c64b2784da 0xf842364a518b2e 0x2cae4f182b09653) (w 0x1c324cbc9970fcd 0x27bc2cb470d8ff6 0x27be14884090d22 0x24fa596ca3103bd)) (q (w 0x11b2597c56d0ade 0xfae298853307d6 0x2b3a586cb0d0a15 0x1b62598c1a51656) (w 0xb7c5984b33935e 0x2cde33986ae966b 0x271a59cc2e11661 0x2b124cbc3f9132e))) (q (q (w 0x1a8457749c785e6 0x1a8459b86ca9677 0xf0c3594b378daa 0xab41c386a10db2) (w 0x21521e1cb370286 0x271e4308865138e 0x1b640ae816313e5 0x15d44e349f380f2)) (q (w 0xdfc4f9887110ea 0x18dc31e83410786 0x1b543218645051e 0x11b21e1cb3b14da) (w 0x19cc36a49f387ce 0x28741e186cd0d5e 0x265c4364b378d42 0x19143434b3b90ca)))) (q (q (q (w 0x2cbc59d4b3d84f2 0x2cfe1478b331677 0x2d0632283a70dad 0x28745368b3f166d) (w 0x271a59bc9ad0d42 0xdb41478b3315de 0x17ac36683410786 0x1a8450e8a6d166e)) (q (w 0x28aa1e1cb2f135a 0x1a8451449c7806a 0x28ac52c83c29457 0x1e40b18b0c8787) (w 0x1b5453589af0c8a 0xab41e184db0db2 0x1a8450e8a6d09f6 0x27ca1e1ca2b135a))) (q (q (w 0x14c429b850b0a9a 0x191403c816102c6 0x1b6436a8a5914d6 0x26b453684fb09b6) (w 0x27ce0b18504935f 0x1f8640587e1151d 0x27cc26e842b0a11 0x58c3508a1d1456)) (q (w 0x29ae4d68a6d00f2 0x1aca547c5751349 0x1f8c3484aef85ba 0x2c3640184cb0fc7) (w 0x1b6453586450da9 0x279e2df89e694d7 0xb4a599c6a10d5d 0x2cfe14b8b37871e))))) (q (q (q (q (w 0x218442e8b4385ce 0x19cc366837d06e6 0x1f043ee87611666 0x18dc43a85750b32) (w 0x21540e086d70c46 0xf0c42c86a113ce 0x1f065158a6b10e2 0x2cea55bc37d156d)) (q (w 0x2c0d882c9051a 0x185c51c8141101e 0x1b3c36685eb0c16 0x21644f387c1156e) (w 0x29ac036806f101e 0x287451583c3135e 0x242a1e1c6a114da 0x2f23e0c8f90692))) (q (q (w 0x26be16382c3027e 0x279e02e805f070d 0x28ae2a8855300c1 0xeb2535c25b0429) (w 0x18721d6c3af00e6 0x1e021d7c05d00b6 0x29456847818ff6 0x186402f861a956f)) (q (w 0xcdc09a89888c33 0x27d43eb461b867e 0x2cee3348ad18d7e 0x1a1a5a2c56d0b31) (w 0x170c35b4b478986 0x1eee57287ba9693 0x1afa572c5fb1675 0xfc52b4b4b8682)))) (q (q (q (w 0x5cc08a816494af 0x2d3626d869e82cb 0xcda5a7c4170a05 0x84419b4b518542) (w 0x1ac3b8839a96a7 0x7aa1cdc62b0c5a 0xfc07c47718372 0x2d5e351871696ab)) (q (w 0x64e0c98191066d 0x2d2a5acc40508a1 0x6340da4b4b8bf6 0x26c09980be96b7) (w 0x2d7e1b686cc96bb 0xcda5b0c20f066d 0x1b8c0004a45948a 0xa0c2e08b468dc7))) (q (q (w 0x2b465688666968f 0x1a1a5b1c5bf0d6d 0x1ada5b2c681090e 0x17bc35f4b678626) (w 0x200c4008a4a96d3 0x1eac38448018fe2 0x4b4159470980a6 0x93412582d296d7)) (q (w 0x2dbe118821496db 0x12b2386c70d00d5 0x1a943664b71884e 0x2dd6104833696e7) (w 0x2dde306860f00c1 0x287e3668a1f0d9d 0x1f1a5bcc4c10ac9 0x2dee3f887c79006)))))) (q (q (q (q (q (w 0x14d23aac7f50ea9 0xfc07d4b7d8bb6 0x2e0620f844896ff 0x26523e5c7dd0f95) (w 0x136c2814b8385c6 0x2d7e3508b5e970b 0x2e1e34084a50d11 0x1b325c4c17507a9)) (q (w 0xc4c5b14b8b8c16 0xd9c0bd89ea96c7 0x2e3e0bd8568971b 0xe2a5c8c4270b5d) (w 0x9c53e4b9380be 0x11f623e8b2894fb 0x6ca594c02316b9 0x940d841b3804a))) (q (q (w 0x6d601281b48363 0x1002201c0270805 0xd40ea4401804e 0x74e01a81d283ab) (w 0x3020dbc025036d 0xcc06d40c18046 0x74601a81d081b7 0x35a06cc03301b1)) (q (w 0xdc4d940d78066 0x86610c89c49367 0x102021c0310085 0x2140be40418062) (w 0xa2e043828a82fb 0xa12144c0870511 0x21c1434285810e 0x2fe01180be810f)))) (q (q (q (w 0x131205ec0230179 0xc402240898112 0xa1e01383fe808b 0x10b21ffc0370855) (w 0xdc214442b806e 0x10b601b842e8853 0x2d5a217c02714e1 0x8b45ad44c58612)) (q (w 0xf600c803c938b 0x12ca4dec5811379 0xbc20944b38102 0x104601784108827) (w 0x6a20e3c02d038d 0x1fc13841a9803a 0x5b603e816c84e3 0x26ea139c07f04e5))) (q (q (w 0xac06649bb8afa 0x270e01b89c2819b 0x2d52538c58114f5 0xc5c5a44a7b862e) (w 0x293e3128a4e96ab 0x1df253bc03714ed 0x28c55b477d89c6 0x2160428a1e8147)) (q (w 0x269a4b6c02d12d9 0x3453949a78056 0x29462b68a50943f 0x2539c56f132d) (w 0x1ba400046e78dce 0x1bae37580008dd3 0x14a000c6ed0001 0x1c1402946ed8e0e))))) (q (q (q (q (w 0x14e38580528e0b 0x1aa383c71300d5 0x1c7404b406b8e2a 0x1c4e38d80968e17) (w 0x8a204bc719012d 0x1f9c34842298e96 0x1c663f286908e2b 0x1a4238dc7e90d21)) (q (w 0x1f7411446918fd6 0x1c763d687a68453 0x1c2a3a5c77f0ed5 0x202c3d0470b8efe) (w 0x1d9e40187668ed7 0x25a3bfc8030f45 0x200c3f140979006 0x1c4e3fa87128f43))) (q (q (w 0x1d0a38cc7f50e31 0x1fb437f47438ff6 0x1cc63f687308dff 0x1d32373c7ed0dcd) (w 0x1f44374474d8fa2 0x1bb63e886ec8dd3 0x1e1a383c7d10e0d 0x1eac3c747878f56)) (q (w 0x1bae3d586ea8f1f 0x1ce2035c7ab00d5 0x1dcc39a47398ee6 0x63b980008e6b) (w 0x52029c77300a5 0x1c400a40338066 0xc6018801480e3 0x5201ac0350029)))) (q (q (q (w 0x1b400a4037806e 0x1be037801480db 0x523b9c86d0029 0x215400a47a390ba) (w 0x1eae43880148f4f 0x523d6c8510029 0x219400a47d190b2 0x1f8e43a80148fbb)) (q (w 0x523f2c8850029 0x220400a47e790fa 0x1fae43080148fd3 0x523f6c8690029) (w 0x2403c401590f2 0x2e00580788013 0x1e2006c00d00f1 0xa401e4079901e))) (q (q (w 0x84021403d80f6 0x10601080408087 0x2712022c0210089 0x8401847f5804a) (w 0x1e640a80788063 0x1e8a3b9c8330ee5 0x20743d347a39046 0x1eae41b87aa8f4f)) (q (w 0x1f423d6c8190f59 0x20ac3ee47d19042 0x1f8e41d87e28fbb 0x1f9a3f2c84b0fc9) (w 0x211c3f447e79086 0x1fae41387ea8fd3 0x523f6c82f0fd9 0x15fc50f4015907e)))))))) (q (q (q (q (q (q (q (w 0x200e0d189c88ff7 0xb4c3bac7750775 0xa5c1c782e70382 0x178411885e89017) (w 0x20ce23483ee901f 0x211e1c782e70775 0x214614882f315b9 0x6c242ac5b70d69)) (q (w 0x216616382c50472 0x188242ec1a513a1 0x16ba430c5e1101e 0xb2a432c037006a) (w 0x462434c0250046 0x28dc35f486d80ba 0x21d611585e290e3 0x6c2022c0830089))) (q (q (w 0x20e16282cb0546 0x21e62c282a30d3d 0x21f60128023058d 0x220646b8ae9128d) (w 0x22162fd85f31291 0x1f8c4e2c56f0b19 0x2cbc2f9858c943f 0x2b764e2894e956f)) (q (w 0x253a574c6250ba5 0x2b7656e8b578be6 0x2d6e01b80330a0d 0x178a5aecb770bc1) (w 0x16ba5cac21116ee 0x97c0cb4b97839e 0xbbc4534b9984b6 0x84430d4b9b85e2)))) (q (q (q (w 0xe3c1a483ba973b 0x80e10185e4973f 0x21425d0c29705a5 0xb9446048518686) (w 0x15b44934ba385de 0x2e9e2b687a0974b 0x43c44ba98fe2 0x104e017849b0826)) (q (w 0x184224dc3150d65 0x2eae36586cf0702 0x1752114c5f70451 0x1f163b587c514fe) (w 0x15bc49986471269 0x9bc4054bad8ada 0x23dc32388f89017 0x1aba5d7c56d0ade))) (q (q (w 0x42c4c04bb18b6e 0x9ac0fb82289767 0x1ac2114c1a3068a 0xbec35546b18b62) (w 0x1e9453f8322976b 0x9bc33747a58ed2 0x135c084896a976f 0x6841584bb989b2)) (q (w 0x2eee13783ba8343 0x15e45dec4d70f41 0x226c437870e977f 0x182402987cc9783) (w 0x1f3626c86e68c13 0x2f0e26684cf0dbd 0x16424f8c9f110a1 0x2f1615a868b09de))))) (q (q (q (q (w 0x1b325e3c6350b4d 0x6942c94bc98c22 0x3400480349797 0x2f3e05a82b2979b) (w 0x1c625e8c2910696 0x81c2f14bd38992 0x1db41594bd58b0a 0x13342bc871897af)) (q (w 0x2f6e24d881897b3 0x153c5344bdd8166 0x2f7e2b7892894d3 0x1d1e086874703fd) (w 0x76a5f0c3f90b25 0x14c2122c2450496 0x15bc4a5424b81fa 0x1ec03f81e297c7))) (q (q (w 0x2f9e20f850697cb 0x244a554c6fb1551 0x13244984be9871e 0x2fb6350849a97d7) (w 0x1b8a5f7c1910425 0x28b25f8c4cd099e 0x15bc4724bf38b66 0x20143aa885c97eb)) (q (w 0x15b45624bf795e6 0x2fee4d0871497f3 0x7fa4ecc9d90ea1 0x2c3f34bfd8ba2) (w 0x300600587a697ff 0x53e0a780930219 0x24006800b0fa1 0x25f4355488f911e)))) (q (q (q (w 0x181c35f497d8382 0x301630388029807 0x2c2603c1f50bc5 0x2daa058c2910696) (w 0x2e821a5c2910696 0x2dae0e086ab12f6 0xb4604c1a503bd 0x161434f4c0b8052)) (q (w 0x30c3ad82d4981b 0x303e3a181fe8eb7 0x1c62608c4a708d9 0x1e0c2084c138ada) (w 0x30562db8a2c8f07 0xaca525c34d1495 0x27d43ae4a37946e 0x6260c48bfc982f))) (q (q (w 0x2e825fec56d128d 0x180c35f4c198382 0x1b4a1a7c34f1837 0x118c0444c1d8bd6) (w 0x308628b8920983f 0x1e62611c5171205 0x1e823ccc4b300a6 0x1a542814c258aea)) (q (w 0x2f241bf8a2a984f 0x145c48e4c299756 0x30b6286891e9857 0x2a32617c1a517c9) (w 0x1fc3374c3187f2 0x1ed438a4c338102 0x2eac2a98c28986b 0x2c0e0d28b029757)))))) (q (q (q (q (q (w 0x2c0a614c56f1589 0x14344904c378f66 0x30ee11e83869873 0x158a541c2f51505) (w 0x1d2c4044c3d82f6 0x2f642bd86e48e97 0x30fe2fd86708dcb 0x1d542c984f5056d)) (q (w 0x17ec35f88050f66 0x31061a68291034a 0x86e0c1821b03fd 0xaca4d4c9a90565) (w 0x5ec1e74c4389e6 0x311e28e8920988b 0x16a2624c4cb0a4d 0x5ec07d4c4b8c6a))) (q (q (w 0x2c0068032989b 0x26162ba8984989f 0x2ae05582950565 0x1c5a628c15f01ad) (w 0x29dc2814717860e 0x10de21b866698a7 0x31562b982930f41 0x2f1a1aec35d1805)) (q (w 0x67c4bf4bc78afa 0x15cc149871892ff 0x50c23f80608527 0x300e34a85310a6e) (w 0xac262bcc350b19 0x1d542c78c598d1a 0x11d43cc4c5b8f66 0x1afc35e835b06b2)))) (q (q (q (w 0xd6c0b583c08f33 0x15bc61a8b0298bb 0x317e51087d6986b 0x9645b74c61956a) (w 0x15825b7cae3067a 0x277c3554c6382b2 0x202a633c66718cb 0x5541cd480b8692)) (q (w 0x25e42cc82d705a6 0x7043d78357139a 0xa3c2b68acf1662 0xce4117833e8737) (w 0x26464c8875c845f 0x1ef42cc4c6985aa 0x31b63d0875c98d7 0x31be40287b30b19))) (q (q (w 0x10b2638c4c30ad1 0x130c2284c7387be 0xe3c63682d498eb 0xe0c1c2806098ef) (w 0x1034207896a98f3 0x31f62de845298f7 0x1aca555c1a71555 0xdb41554c7f8d2e)) (q (w 0x3206002800306fa 0x1ffa641c1610755 0x17ec00a4c858df6 0xfec1fa8980990f) (w 0x21a2645c0b51913 0x154150830f0712 0x20aa1c4c69700ae 0x16f43d587a717f2))))) (q (q (q (q (w 0x1400185b10b7e 0x170c35a4869800e 0x323e1d086d8991b 0x1b34321864d0c39) (w 0x1641d4832900f2 0x1b54130869700ae 0xc3c155884b0db2 0x1400185111032)) (q (w 0x1eb2155c82f18fe 0x1de41dd43298a22 0x32460d2826f18b6 0x20ba649c2dd18fd) (w 0x9bc4234c958a22 0xe241878c4c908f 0x8c0108c951032 0x1bcc3bc43898556))) (q (q (w 0xa3413783c10de7 0xd5c18b87a71926 0xaac3f48315104e 0xc00383890fa2) (w 0x212a64bcc7f000a 0x3cc06d81630db2 0x21a400a8c9702ce 0xc5441383570d5e)) (q (w 0x1a5c011802118fe 0x324c15587e9051a 0xc00383890fa2 0x21c415942ab800a) (w 0x20bc15583288713 0xaae00380050006 0x1eb2194c6970d5d 0xc18b87d18a32)))) (q (q (q (w 0x290a438c007000a 0x14ec3b9853118a2 0x325e16e86b498ff 0x10c419488710b91) (w 0x6945958bca90e3 0x17ec43885b90f4e 0x140018869002a 0x324c194828d000e)) (q (w 0x14645ed486987f2 0x21a41ab87eb10e3 0x1c00280030d66 0x2f7415a48698d2e) (w 0x1ee41ab87590fd6 0x6942fd89c91662 0x16f43d387ab002a 0x21a43ee85c30b6e))) (q (q (w 0x1400183291926 0x21a61468697000e 0x209c13781c103b5 0x1d6415a80b317b6) (w 0xb7414686970e82 0x2f6e13781da9657 0x1d5c0e0882713fe 0x1b341a082b11902)) (q (w 0x2cac3dc8acf0bd6 0x1eac00a82dd034a 0x16dc2de86b30f4e 0x1fa414686970b86) (w 0xc002800710d2 0x19242a4846a9657 0xe1c19685e30bce 0x17ac3f186cb0d9a))))))) (q (q (q (q (q (q (w 0x1640018bcb1606 0x15c02a8007000a 0xfe415686970d36 0x1b342f5843a865b) (w 0x1f5c0f182b10682 0x1ee451087410eb2 0x17240d2826f065a 0x1fa414686970f4e)) (q (w 0xc002800710d2 0x19844138b2b1056 0x10ee18b86b2865b 0x1c19687d10d2e) (w 0x2cac4158003000a 0x20fc1e1884a865b 0x21a43f48c93065a 0xaac0018005000e))) (q (q (w 0x2cac415869710e2 0x2792155c6970d5e 0x15cc36f432d834a 0x2abc42547d18ae2) (w 0x1d844d0856d0b32 0xb7414681c105a6 0x1e9c1508823071e 0x1c0028003061a)) (q (w 0xaac4108309104e 0x21c628c882a90d3 0x1eb443488370b6e 0x1c0028003061e) (w 0xaae19482ab1042 0x21a65e1872f0351 0xaae34b82ab0d65 0x1aaa417c50f105d)))) (q (q (q (w 0x27960d287b18f62 0x2062595c4c308a5 0x5ec1ea4bdd989a 0x1d6427482b49903) (w 0x163c3d787b90df6 0x324e17d81a50ade 0x1f9a64cc4eb0f41 0xc1558c9b8d56)) (q (w 0x206264ec007000a 0x8c01080e101e6 0x178a070c1670186 0xbac3f34c9f841e) (w 0x1c00280030556 0xb741788bdc9943 0xaac3f380230042 0x328e28287ec97bb))) (q (q (w 0x1faa652c51b0fcd 0x1c0018ca117ba 0x12bc3384bdd800a 0x2db43344ca184ca) (w 0x191c41b4b6d84d2 0xc2b7856d0fc6 0x1b62653c007000a 0x32ae4258ca9871a)) (q (w 0xaac656c50f0fcd 0x328c00380050006 0x32ac16a80c30d3a 0x2f7464e87ef12f2) (w 0xa3400380050006 0xefc09383ba8557 0x38607083bc824f 0x2b1e3128575158d))))) (q (q (q (q (w 0x1aac13282dd03d1 0x1f643f7881d0cd2 0x9438c86fb158e 0x2f762f685750042) (w 0x1dcc2688c530fd9 0x1c00280030a6e 0x2f74629c4c7102a 0xe84411895d052e)) (q (w 0x12a4311881500aa 0x75400187ab002a 0x194400380051076 0x1934321805900ae) (w 0xd9c19b495d80f2 0x25764ae86d897bb 0x20ac13284330cd5 0x165c0f785c303d2))) (q (q (w 0x20743ec87bd0626 0x2b1c38c87a118ae 0x17b42ba8021004a 0x1b641d08823052e) (w 0x314c1d081188867 0x257442184330db2 0x54254862300aa 0x1c00187ab0c86)) (q (w 0x20ec002865103aa 0x2082219c0790c9a 0xaac16e82e110fa 0x208e1b68336903b) (w 0x20744d2482b8742 0x280c355481d8382 0x1b6241dc1c105de 0x1b62219c4330746)))) (q (q (q (w 0x10ce219895d874a 0xd86376876f06c1 0x1b524d2c3c50ac5 0xb7457544338866) (w 0xaac01180250582 0x11761ec845c9407 0x31a2629c7191641 0x1af2634c0c50166)) (q (w 0x10cc4254c9d8a86 0x1dbe376876e8867 0x9e01380211655 0x18145e584770d79) (w 0xd0429c86c09657 0x32be0e885ae9947 0x31aa658c5bd0d6d 0x170c4384c6b8382))) (q (q (w 0x32ce35986af0632 0x37421982ad0d42 0x20fc2de8026996b 0xc28c87dd15ea) (w 0x1d544028007000a 0xa3c16f80b30566 0x1c65a87e906ae 0x10cc4138003000a)) (q (w 0x3742198cb2804f 0x31fc3f44cb3855a 0x14e465986950d42 0x1c0028003004e) (w 0x158a013cc9501ba 0x129403c4c7f82ce 0xc0138ca4992b 0x1ad2013c007000a)))))) (q (q (q (q (q (w 0x56c06d4ca58b72 0x8400180f701f6 0x193410a4cb38046 0x2a2265ac25b00f2) (w 0x2f3a544c2df071e 0x32c16a435586aa 0x2f3e14782df072a 0x1c00280031959)) (q (w 0x1bce1ab86f2995b 0x30c58a85390ac5 0x1bcc1de816701e6 0xa3c16f80230042) (w 0x13ec65983170f4e 0x1400180271032 0x209c1ab8cad000e 0xc3f48ca90866))) (q (q (w 0x1bce4258007000a 0x22465bc1710acd 0x28a43288bb100f2 0x188c130881d106e) (w 0x1a8402c86d50db2 0x83c1d3833e80b3 0x166653805880f3 0x212c3798ca90daa)) (q (w 0x32b465983170f4e 0x1c002800309f6 0x1bce0138819051e 0x1acc18b80590f4d) (w 0x1c00280030d42 0x843ad80f680b3 0x10cc41382df0046 0x1d6e0138819051e)))) (q (q (q (w 0x3cc28481711365 0x205640a80230042 0x3b40698c950acd 0x1643f3875b102a) (w 0x1b5436c8ca904c2 0x1437987ed051e 0x9c40c8003000e 0x1d6e13083b080b3)) (q (w 0x212a40ac6f91511 0x1bc43bb405980b2 0x1dcc1de853b0de3 0xc0798a4302ce) (w 0x8c0108007000a 0x288c621481d86ae 0x30c16a8b150eba 0x206437987ed103a))) (q (q (w 0x1643f48357004e 0xb7c0018005000e 0x20761478433104e 0x840b880d301e5) (w 0x32d436e40218046 0xe341c787a3066e 0x15c00380050006 0x2c5621988270556)) (q (w 0x9c40c8021103a 0x1c00286f30fda 0x1641c5884b0006 0x15c02a82ad0866) (w 0x9e10f83ba8043 0x71a02bc3530562 0xd4c0d040598ffa 0x20dc514883e8343))))) (q (q (q (q (w 0x1e9c1dd81c104de 0xb1c164830d0682 0x1400180250d46 0x209c1558023000e) (w 0x1bce01088210866 0x94164834101c1 0x10cc41382ab0046 0x1ff616a80211042)) (q (w 0x20dc3ee8be70fd9 0x1e842b685170a1e 0x1c00280030996 0x1dcc521882e9033) (w 0x30c35587f11032 0x14003869505aa 0x210a3fec7fd0006 0x1ff616987fd0de6))) (q (q (w 0x21c240cc53b0d81 0x31441b87ed13a6 0xc3c3d387ad0382 0x9435182c7061a) (w 0x8c00380050006 0x30c01088210556 0x326c16981b905aa 0xc3fe8779142a)) (q (w 0x13e23fec007000a 0x66c23c8bf101c6 0x1c0c1fd89dd0b1a 0x166c2cc849d12d2) (w 0x15b4409880d002e 0x20fc3798a290f56 0x9bc135816902d6 0x1eb41de83bb04ce)))) (q (q (q (w 0xc3418783410f4e 0x210c35182c70592 0x26843bc87f90d56 0x1d7c3b18a210f36) (w 0x943fe875d0ec2 0x8c00380050006 0x208421988270556 0x1a8c42140e38042)) (q (w 0xaac16e82eb10fa 0x844108433104e 0x38e65580e302d3 0x1bcc1a080e105b1) (w 0x210c3518cab0592 0x1d7c50a86f90d56 0x8c01288051012 0x208421988270556))) (q (q (w 0x1f8a070c1690042 0x280c2f9883f14b2 0xd0416486a30fce 0x9407086c10d7a) (w 0x8441082ab0046 0x5ae0018007000a 0x1a94133c3730591 0x1bce1558023004a)) (q (w 0x10cc4138c7f0779 0x266437347a782d2 0x1e9c1ac86bb0e0a 0x1fc43fc8a210df2) (w 0x1f9c08a86ab162a 0xb2434a86a30a62 0x20340118017004a 0x10cc41382ab1026))))))))) (q (q (q (q (q (q (q (q (w 0xa6414d868d02d2 0x14ec3b985430a8a 0x1bcc3f4816b0a72 0x208407182970f46) (w 0xc00280070042 0x158c1d4817c802f 0x5a011ca270db2 0x1bcc3f480e11696)) (q (w 0x8441082970f46 0x38c0018005000e 0x1b6c54d87aa804b 0xb3c012883f13f2) (w 0x268437c87a7071a 0x1f9c35587f70ff2 0x14e400b83410046 0x5a4219805502d6))) (q (q (w 0x1e8c37987e90d1a 0x8441080e3052e 0x212c0018005000e 0x1626787a08007) (w 0x90c1dd40078536 0x14e435e40178492 0x8e4fa87768043 0xd5c59d40258d7e)) (q (w 0x5f42b3405584de 0x38e25d867e81c3 0x5a61f985710b21 0x5ae1a182911661) (w 0x92613581a303b5 0x1592135c3ff0a15 0xd6435f42ab8cea 0x191c36b44338c0e)))) (q (q (q (w 0x15f43258c9e8ceb 0x1dce0cd89808de7 0x9142cc47a78346 0x200c3b941bf837e) (w 0xfd44bf42459392 0xd5c362477387f6 0x20360018baa8ffb 0x2d6a409c57d0b5d)) (q (w 0xc340d8481d8d3a 0x46a410c2c50592 0x4d408c4827826e 0x2076001881c905f) (w 0xcea1cdc2e10735 0x1bea41bc143026e 0xc4c5483f8ada 0x184600186109087))) (q (q (w 0x182425c0031311 0xc4c640618006 0x21f60018a6690e3 0x28e23cec0030f39) (w 0xc53a497f8006 0x262e00189ae9313 0x186a4c6c00316ed 0xc515461b8006)) (q (w 0x21600180849333 0xda432c00310c9 0xc5ad40378006 0xd60018034935f) (w 0xca038c00300e1 0xc03640338006 0x274e0018b5c80db 0x2e72037c00300dd))))) (q (q (q (q (w 0xc5ca4a038006 0x28e60018bcc9457 0x313a533c0031791 0xc63c4a758006) (w 0xe0018c029537 0x262a58ac26d0e1d 0x23ca4c5c2c7013e 0x22d25a5c9271832)) (q (w 0xb4c16a81c1018a 0x189447240c59696 0xa3c16f82d29697 0x3400487ac96b7) (w 0x297a3d6c8890016 0x26ac54648898c46 0x742c94b5d8d56 0x1a5c1604b77803e))) (q (q (w 0x2cdc47f42c18596 0xa9440e42cb9222 0xe8c36b481d8546 0xfda5cec653172b) (w 0x7342d443f78c0a 0x2f26261855e9757 0x1ecc3aa8c590b21 0x18441c286ce979b)) (q (w 0x1b2c1bb897e9807 0xdd43664c198d9e 0x154c4cc897f1887 0x135c3e64c4f9832) (w 0x12340a1806089af 0x1aac4ef86688f9b 0x16243d04c7984de 0xc34187804098ff)))) (q (q (q (w 0x326e2dc89e8992b 0x176411d89870c35 0x1bbc3e949878b0a 0xdbc1b88060994f) (w 0x32b610885e69957 0x2d42659c5ed0ba5 0xa0c3404b5186e6 0x11446398452996b)) (q (w 0x3e404c80da9973 0x45c29a4cbb81f6 0x32fe1f28400997b 0x2a02660c53b0d79) (w 0x17cc2c74cc38bf6 0x331e08b833c998b 0x2d72664c3e907fd 0x1a9460e4ccb87f2))) (q (q (w 0x11a42974c1d86e6 0x125c24f8666999b 0x137c05e82c8892f 0xd2435f449f8d3a) (w 0xec17e8a52999f 0x2676271899c8077 0x19a2529c4e10d3d 0x2c52301c60304da)) (q (w 0xd6460d4b1584d2 0x334617582d89837 0xd6c669c5450d81 0x335e150869e99ab) (w 0xffa66cc1290779 0x62c0da4cdb87ce 0x1c020dac1f303e2 0xbfc3554cdd8bfe)))))) (q (q (q (q (q (w 0x31f4639845099bf 0x33861ef840098e7 0x2e0a671c49b01ad 0x16cc5e34b83851e) (w 0x1a843654ce5883e 0x329e653863299cf 0x33a62b981810b1d 0x1aca675c28f05ad)) (q (w 0x170c2294ced861a 0x33c61d086d699df 0x2a7a1cdc5fb0735 0x3c05f4a9f871e) (w 0x142e26d850a99e7 0xd9267ac2110bc5 0xdcc36943658ede 0x6340d8476f8d4a))) (q (q (w 0x2f2c4f18b2499ef 0x211a67cc2e1034a 0x33ee1a48ccf0046 0x211a67ec34d0d7d) (w 0xb8c1594cff8692 0xb7c56c4d018166 0x1e0e315878295b3 0x28e2681c36d0d9d)) (q (w 0x29b44e34a398016 0x340058864938f 0x1d4c682ca6d0012 0x2400687ea8ea7) (w 0x1eaa3f5ca6d0016 0x29b40058009001a 0x31460508c508f57 0x2fba66dc4a719b5)))) (q (q (q (w 0x8740c44bef84ae 0x8762c28cac8313 0x27525cbc581172d 0xf7420949d58d46) (w 0x68617981a087bb 0x32ca0b5c2f302d5 0x20d45e044138ade 0x279617d89e49783)) (q (w 0x127a410c6a31041 0xbc63d449f8d2a 0x1dce00e877298f7 0x32423d3c01d0f4d) (w 0x1dc32b4c9185e6 0x17dc55546558caa 0x2aae2e68ab68caf 0x97c51cca6d1471))) (q (q (w 0x32b601f81f0956f 0x2cd2659c03f03e5 0x24ac46483570bf6 0x58c4d94b35920a) (w 0x141436a8c271a0f 0x7c2684ca6d0d2a 0x342436c4d0b84a6 0x114424184009a13)) (q (w 0x343e2168d0d889e 0x2c00680090fd1 0x27f442847e994da 0x15b453d88d51a23) (w 0x2652689c4c91872 0x31a445e49919322 0xa3c16f83431a26 0x5741d4891111fe))))) (q (q (q (q (w 0x1a8c47583a502c6 0xe343508d09125e 0x23545aa892098d3 0x2c02689cb031862) (w 0x27344bc8597081a 0x244416f8d130f5e 0x144445e856702f6 0x228c43f8845051e)) (q (w 0x170c2244b018ada 0x253458089529a27 0x12443268643094a 0x188c1308c690fd2) (w 0x24bc36c838d0daa 0x251435188eb1a12 0x2d5445e4b018d42 0x309a634c8d51242))) (q (q (w 0x98432c4d158836 0x346632786d69a2f 0x186a68dc64d0da9 0x29b434b8693041e) (w 0x2fee5fd8ada9a3b 0x2d2e4738b4b11c5 0x2b6268fc56d0b19 0x2453a4d21834a)) (q (w 0x341c36a4a7594da 0x462683ca6d0db2 0x17ec47d4d238142 0x349e2fd890c9a4b) (w 0x14dc29781370231 0xeaa695c6951a53 0x6944614d2d82c6 0x224442d839a9a5f)))) (q (q (q (w 0x34c647d88c311ee 0x2a5a699cc850d79 0x11fc2364d3585be 0x34e614b88d89a6f) (w 0x1154291853711c1 0x1da44db86c3064a 0x1bec38c87cb0ffe 0x236414b83490e2a)) (q (w 0xe941d4816111b6 0x2cbc472888f0be6 0x1a5452c863d0c86 0xe3435186a111d6) (w 0x1122291c2610c46 0x10245284d3b8b7a 0x10ba69fc3f91a7b 0x350663e845107be))) (q (q (w 0x157c18a83130082 0x29b42de84c31962 0x1844c3806e9a87 0x11a42318113022e) (w 0x14bc4704d4594da 0x23ac34a85390a76 0x23b26a3c6a30d42 0x23026a4c6a30daa)) (q (w 0x1a8c4764d139a26 0x353622a89b69a97 0x12a42988161111d 0x14e429d8d4711c2) (w 0x1a8c35088eb0d2a 0xea469c4d4784c2 0x353e13086a3111e 0x19a40ec83f11a25))))))) (q (q (q (q (q (q (w 0x238c5048b451986 0x353c25584a50ca2 0x1efc3ed8c3111ba 0x34cc40288070f66) (w 0x1b642648d47150e 0x15bc6a58d0911be 0x1a8c35088eb0be6 0x2942689cd490c46)) (q (w 0x140c46f4d4f87f2 0x354e0e581ee9aa3 0x58c264850511bd 0x190c322888f0a46) (w 0x352c34a86d50db2 0x148e3518d1311ce 0x23b2689c22b0509 0x12544b64d4b8c9e))) (q (q (w 0x133c5a285970cce 0x34cc1fa87bf0fb6 0xa5c6618805100e 0x351c1d488d91482) (w 0x223c2b681470db2 0x23b4323864d11c6 0x223440f86231a96 0x23ac2fd852311ca)) (q (w 0x133e6a486a30d42 0x1b2520c0890abd 0xc5c5bf4d47819e 0x352e2a585309a93) (w 0x133c4738a5911d9 0x133e351852311ca 0x31cc53681e70081 0x148e0b180a683cf)))) (q (q (q (w 0x2372088c1111a95 0x143c46f4c738a2e 0x355628d88a89a97 0x223a6abc28107a9) (w 0x112a6acc3a50746 0x17043444d5b807e 0x5c0c38c0e9abb 0x11e409185ef0e02)) (q (w 0xd3c5d083250646 0xd2414b8a01199e 0x25e43f8876713ea 0x48e3fc86f90fde) (w 0xeea607c17b0acd 0x6a26afc35904da 0x1626b0c1c10386 0x2e84134800719d2))) (q (q (w 0x236455a866907ea 0xea42b785ed16ba 0x239451087db12f2 0x1fc43fb87ef111e) (w 0x1aac31182610c8e 0x215c51782eb0daa 0x239c2ca838d103e 0x16626788e9161e)) (q (w 0xe8c36a8651111d 0x16602c88db074a 0x12ac6a8c50f1aa1 0x1b5426788e90d2a) (w 0x165c2028d509ac7 0x26842b686950c46 0x16447186ab0fee 0x257c36a84cf11d2))))) (q (q (q (q (w 0x358c6ac84cf11d2 0x35465068cce80b3 0x22a26b1c03f03d1 0x139c2c84d6585e2) (w 0x35a62e08cac9acf 0x140a02cc05911d9 0x44c19e4d6b8836 0x15926b7c6971adb)) (q (w 0x130c33f4d718262 0x5842984d738b66 0x348e0af8d229aeb 0x1c2a6bbc6530db9) (w 0x1c0c37180ad0206 0x1c2e2dc85a88207 0x29b4231811100c1 0x129c1f3846a8223))) (q (q (w 0x29b460186ca9af3 0x153c54d8a669807 0x84a2a6ca6d0a9a 0x17842f2858504b2) (w 0x2400687a29af7 0x84a3d1ca6d0016 0x35f62f385e104b6 0xedc095870d06c5)) (q (w 0xad424e81550442 0xb5c0df81db0562 0x1d645a2859b05a6 0x1ee44e689790e82) (w 0x15b40d285910f5e 0x1b72095c2e10382 0x5561d3833704b6 0x142c29781371a45)))) (q (q (q (w 0x6fe25484db0a6e 0x886536800d1801 0x18443884630a65 0x29b41bb83750656) (w 0x29b430885e286c7 0x35fe2db84489803 0x20e05d83070105 0x32aa6c0c023199d)) (q (w 0x137c06b4cab94da 0x361628185091b07 0x1b6436a83a91366 0x11042b34d8794da) (w 0xeac696815d0a12 0x362636c86d504c2 0x222091c1230d55 0x362e2b18567090a))) (q (q (w 0x2ffa091c2eb0245 0xb225ffca6d001a 0x2a6c3668d8d8476 0xbd40554d8f94da) (w 0xbd62b78cc48157 0x331614882f712c5 0x3400580370b59 0x16b65368a390012)) (q (w 0x69c4e482270561 0x5ec1888cba844f 0x146c48a88b1007e 0x5844134a398a2e) (w 0x210a413c33d066e 0x29b4308484394da 0x212e536884a8c23 0x26ca030ca6d00c1)))))) (q (q (q (q (q (w 0x29b402149b394da 0x10653680408087 0x21c24e1ca6d1385 0x29b443e487194da) (w 0x1e76536879c90fb 0x25fa53bca6d14ed 0x29b44c4497f94da 0x2636536898c9313)) (q (w 0x266230dca6d0c35 0x29b4006499994da 0x265368008801b 0x274a005ca6d0015) (w 0x29b450149d394da 0x28ae5368a2a9407 0x2a6a533ca6d14cd 0x29b40014a9b94da))) (q (q (w 0x2036536880c8007 0x313a60cca6d1831 0x29b464a4c4f94da 0x1f3653687cc992b) (w 0x25c24c3ca6d130d 0x88c0134a6d8d32 0x2a442f98afc804f 0x12043104d918ade)) (q (w 0x27042f18843047a 0x115c3874d938d32 0xddc1ba80609b2b 0xdac1b4806086ef) (w 0xcf40b0811a9b2f 0x366e2ba89629b33 0x157a106c20d0015 0x283435f4d9d894a)))) (q (q (q (w 0x48e1c781229b3f 0x24a26d0c0410895 0x27f26cdc9271b36 0x2a6a4fec8510ada) (w 0x368e36786cb0c2a 0x22b26d2c6a10d3d 0x2dd26d3c2f105d6 0x1db41584b7586ea)) (q (w 0x29419e476d8776 0x1a743668231104e 0x182052c3750d2a 0x14c4297811308c6) (w 0xdec1bc80609b53 0x14a629d852886f3 0x84a6d5c0bb0589 0x84e2f285e1032a))) (q (q (w 0xf3c13e813d00c1 0x8526d6c313079a 0x93c15380870c16 0x18409b88370672) (w 0x46a41bc48d046e 0xcdc0ac82a90a92 0x4f403082310676 0x20de246883707a2)) (q (w 0xc446d7c17b01e9 0x36ce13c86829b63 0x1f6c3384db58c76 0x19443298a749b6f) (w 0x36ee11980869b73 0x280419285390495 0x2400587ec8497 0x9bc59d4dbd801a))))) (q (q (q (q (w 0x370639887049b7f 0x370e31f864114e9 0x3716325864914e9 0x371e004800d0fc9) (w 0x1b426e4c2530d09 0x2adc2d54dcb8f3a 0x373e1ab83bc9b9b 0x374628d8517115d)) (q (w 0x7a26e9c425006d 0xd345b441e984ee 0x1d2e3a583249bab 0x14226ebc34d19fa) (w 0x17b46304dd99366 0xbfc5dd4c619606 0x2ece0828bb29777 0x34c53a4ddb864a))) (q (q (w 0x140c28284271bbb 0x37860d782c09bbf 0x25d26f1c29f0df5 0x354a506c2f7141a) (w 0xde46d54d538356 0x18ec53a4dab80c2 0xa841334de58c72 0x185c5b942678d4a)) (q (w 0x15d45fd4de78706 0x371e0058dc697f7 0x5ec1bc84c10acd 0x1840a080fa9bd3) (w 0x159c4f684c1008a 0xf544f582810ac6 0x37a60bd83071bd2 0xe5e1cb839912d1)))) (q (q (q (w 0x1aaa666c4e11999 0x77a4f0cb4513c2 0x24ca6f5c1a505e6 0x315a6f6c9450a76) (w 0x36a6f7c5ed0ade 0xec2050c15f0142 0x57c19f4df184ba 0x32ac6b64df382c6)) (q (w 0x25b64b682d29adb 0x24a24bec28f12f9 0x2f26fac92b151a 0x37de16182c90616) (w 0x4c20084830abd 0x37ee2c0869e9bf3 0x235c4a3839b11d9 0x4aa6fec8a51106))) (q (q (w 0x2354475812b851e 0x37fe43f88a3128a 0x235c5ab89e511d9 0x2b72700c95b12b2) (w 0x10fc2814e039356 0x381e26488f29c0b 0x1662704c4c91255 0x4e405f4e0b8aea)) (q (w 0x33e209cc0f701f2 0x2a344a64cf9869a 0x291e1488a46951b 0x14ca546ca8d12a5) (w 0x337c4ac4e0d82c2 0x1ed43fb88d71226 0x2b92707cb2f0b22 0x255413786250692)))))))) (q (q (q (q (q (q (q (w 0x251c480894f1226 0x178a708c8d712b6 0x22aa709c26104b2 0x337c4894e158a36) (w 0x337c4824e1791ae 0x27344c24e199192 0x255456e81c10f5e 0x235c4ad8947129e)) (q (w 0x256c7018e169c37 0xcac29a4e0392b2 0x387e6d386aa9c3b 0x24b4710c5111175) (w 0x25342f689529c47 0xea40054e25910a 0x82c0cb4e27874e 0x38ae0bd8cba9c53))) (q (q (w 0xa3c17083571661 0x235c4a3891316ae 0xf7c1434e2d91da 0x120c201443f887e) (w 0x2b744ad44438886 0x38c628b891a9c5f 0x333a719c50f125d 0x221435f4e3592ca)) (q (w 0x1384271806e9c6f 0x381c4038cce9c73 0x38ee2c68c570f6a 0x29f46fc8e390a5d) (w 0x38f609a8d229c73 0x38fe498850f12b1 0x34004886d0801 0x1384271807090db)))) (q (q (q (w 0x14ca721c52f1c83 0x383453e8e4310da 0x39166fc8e3914fa 0x391e28785171229) (w 0x248c3d789cd149d 0x25547178931128e 0xb7c4874e49929e 0x7044c24e4b92be)) (q (w 0x5411087ab1c9b 0x2ffc2de85b70b86 0x287c3d789cd0a1e 0x1f8c28585f31b7a) (w 0x2453a87e9050e 0x10fc1f88e43001a 0x36f2143ca7d1c1a 0x2400a443f8a1e))) (q (q (w 0x287e2dc8cae939b 0xa1e71c8df9050d 0x1b2c36886951c39 0xa1e53e8e45050e) (w 0x23b2657c3571921 0x34bc46c4e1d85ca 0x38e603b83aa9a5f 0x22aa55fc291157d)) (q (w 0x17bc4aa4e458a2a 0x14344984e4f929e 0xc92729c9231ca3 0x395647e88e90522) (w 0x253c4aa8dd511d9 0x395e69185329bab 0x256a72cc65b1a09 0x375a6eac9011baa))))) (q (q (q (q (w 0x38743554e5b8522 0x138c65e4e5d92b2 0x9841018d7a997b 0x1a6402f8d7c8407) (w 0x21b400685350802 0x38341018e4314fa 0xa444d4420394fa 0x21b648088ed0d56)) (q (w 0x80e6fc8203050d 0x58403684e30a61 0x1a6419985e69af7 0xa1c53e852f0a66) (w 0xbac35542038406 0x24c428a88be850f 0x37e66fe89549afb 0x37f609b81610231))) (q (q (w 0x446fe84e10a6d 0x37f653e8203085e 0x1aca540cb2f1501 0x24a2721c567078a) (w 0xa5c62b4e5f8a1e 0x255c66189509cc3 0x58423e85369cc7 0x1dc1d94e6580ea)) (q (w 0x37261308dc88767 0x25144ab8b6b11a9 0xd2446d4b6b91fe 0xa5c5634e67869a) (w 0x146c28788b09cd3 0xf161e285669cd7 0xeca736c2610da9 0x50c16443b380ea)))) (q (q (q (w 0x2bfc47241438282 0xa944d74e6f91ce 0x152c0304e718546 0x3be07785669ce7) (w 0x197273ac16314e9 0x8242f185e708ce 0x10bc1014e779c26 0x2e144d986d49cf3)) (q (w 0x39f615381b29cf7 0x1a7c15482a7135d 0x255457d895a9cff 0x3432184ac95f7) (w 0x1a7a740c3a70752 0x12b40064e838662 0x19e611f8dc90cf2 0x383c6078e6b12b1))) (q (q (w 0x3a0c61386790332 0xccc19580611306 0xfc429b854b022a 0x3a042e083e509c2) (w 0x39e41f083df0886 0x122420185b31bfa 0x8242f346798406 0x254c54389489c1f)) (q (w 0x288440387d70cd2 0x994712858d0f6a 0x2cbc35381af047e 0x188c328869f0b8e) (w 0xccc1d3800d095a 0x138429b83310656 0x38662878e189d03 0x38942c987b50fee)))))) (q (q (q (q (q (w 0x252c2b78e629d07 0x8fc0cc8e829cc7 0x3a0e73183b104a6 0x8fc05e83c701f1) (w 0x3dc6be4e858582 0x1a7c3538e85057e 0x140c06d8e83078a 0xcac19980110b76)) (q (w 0x398c27085370662 0x2a044ad46a79d02 0x152c0308e810d4e 0xf8429c83f11c4a) (w 0x110c33c83e507be 0x80c2448403088a 0x37f473c84e11cca 0x14da222c2030a92))) (q (q (w 0xf8427085e70666 0x39e4222867987ca 0x94c11f44459bfa 0xa8473e46a784b2) (w 0x1a7c35181b29503 0xcac1988061047e 0xa2429b81370666 0x138400983a70742)) (q (w 0x35f64388e1a8663 0xcc46be8c431c35 0x310c3508e1a9887 0x16f42e185b70662) (w 0x80c24483f10806 0x19e41f283e1088a 0x1f02101cdfd1cf2 0x2daa198c6c1150e)))) (q (q (q (w 0x235448882ef071e 0x157a1f0c8ff12ae 0x2408c4445885e 0x2dae0d288ea8cf3) (w 0x256c7178965150d 0x2e6c3554c43929e 0x37f60bd8c709afb 0x3e270dce6b1c45)) (q (w 0x318c08c4e23860e 0xa3c69c4e2f8a66 0x161410385e69a73 0x161410685e2840f) (w 0x39961a683269cc7 0x315a735c17318e1 0x2bcc4734e798992 0xb941594e7d91f6))) (q (q (w 0x2bee5fe8afa9d03 0x1aaa04cc0990065 0x2e5c43249a99352 0xa5c3d04b979a0a) (w 0x34166e081a897fb 0x7fa6e0c35711dd 0x3a0e1938325048e 0x14ba289c5131171)) (q (w 0x38f42844e8588ce 0x2c4271ec4db0a62 0xbdc4894b11826a 0x8340cb4e8791da) (w 0x3a2e13a823e9d13 0x333a631cc630a65 0x333a746c90f0bde 0x24044ad89131c9e))))) (q (q (q (q (w 0x3a465f489009d1f 0x19a2749c50f1209 0x4a41e04e958bde 0x3a5e33e83d28253) (w 0x386274cc4db0a5d 0x243270cc805142a 0x1f042f788fb1402 0x236274dc6c10d7a)) (q (w 0x3a767338dc19b82 0x2d0a74fca8511dd 0x143c4794b438382 0x3a8e1ff85089d43) (w 0xb24161830f0179 0x5ae2fd816a9d4b 0x238a753c5fb19f5 0x3aa6466890910a2))) (q (q (w 0x236267cc5fb19f1 0x395c2824d319a62 0x235c40589129caf 0x3aae480894712aa) (w 0x24aa756cacb1181 0x244a289c91d0a26 0x5ae46b88ed02d6 0x2a755ceab12b5)) (q (w 0x4542994e299c52 0x3ac6221855e9d5f 0x16ba550caa11555 0x17cc4854aab8322) (w 0x3ad6108833e9d67 0x396275bc35716d1 0x3ae6037807100da 0x235275dc28f1869)))) (q (q (q (w 0x2bf45b44b6b96d6 0xa3c5634afd8bde 0x23b275ec95511ae 0x229444188d70256) (w 0x3b061538eb89d7f 0x2a761c205032d 0x16047148ec5839e 0x45419f4e29854e)) (q (w 0x3b2628d88be9d8f 0x3b2e4a58aa112ad 0x3ad2766c2850d09 0xa9c5a94eb5854e) (w 0x3b3e12885ae96a7 0x3b4617582ef1189 0x3a2e1b482011d15 0x2a8a769c3571589))) (q (q (w 0x15bc4a64aa38ade 0x3b5e1478b309dab 0x22ba76cc5191161 0x8fa457c50d0a22) (w 0xf42540c32f1502 0x93c1e64edb84f6 0x2f2c4674edd866e 0x9547674edf938a)) (q (w 0x3b7c4e288e49d9f 0x3b72770c7b31dbf 0x3b7615083670612 0x2352770cee11009) (w 0x2d0c4814ee3956a 0x3b9647888c71232 0x2d0a637cc6f0d89 0x24047268ee79346))))))) (q (q (q (q (q (q (w 0x251c46b894f1226 0xdc01985089dd3 0x3bb632186da9dd7 0x3bbe65582a11d49) (w 0x3bc634e852d045d 0x23a2779c15b1b15 0x3b2c77ac90f06ae 0x3be66078e1a9def)) (q (w 0x3bee08c81590acd 0x152c0308e0f1885 0x32fc53e853907e2 0x3bea77eceb10912) (w 0x110c53e85370a96 0x122420084e10022 0x80c36c8efd1d62 0x14da101ceb10a92))) (q (q (w 0x3ac6270800d022a 0x3ac242cc30910b1 0x81410080370842 0x108626d8537022e) (w 0xe2a4bec2ef12f9 0x1b9c3a24efb8472 0x1196232800c9dfb 0x178276dc39d1db5)) (q (w 0x9aa77fc4670c72 0x3472135c00d14ea 0x39ca780ce130c76 0x384c5b04e738a8e) (w 0x327e31d8c9e96c3 0xce2781c00917fd 0x3b0a001c6970006 0x158a0c9c3690326)))) (q (q (q (w 0x8bc0014ec39ce6 0x8bc73940038d2e 0x14ba117c117133a 0x182782c53908aa) (w 0x14c4297811308c2 0x174a784c4e11e0f 0x105c1f74f059e0a 0x178c12f865c9e17)) (q (w 0x874108819708ce 0x331e1548cc69e1b 0xcfc13181150015 0xdd44384f0f854e) (w 0x8844be888e9e23 0xe2a4bec7ab17fe 0x8c419b4bff8226 0x176c19e4f1386d2))) (q (q (w 0x3c566d485330d3a 0xc8a78bc2ef1185 0x22fa78cc34d0522 0x152c6914f1b981e) (w 0x336c691c52f0a6e 0x3c7626d8b850a0a 0x24aa78fc5770b2d 0xd246df4f218a1e)) (q (w 0x3c8e03a83ea9b7f 0x3c9617f8301114d 0x182793c51711e1 0x158c2af81790982) (w 0x10dc56d4f299ce6 0x201440387bf0fb6 0x353429744378c4a 0x1f1c4fa8a870a72))))) (q (q (q (q (w 0x3cae0d282f49a9b 0x157a796c4c3181d 0xa3c3d04f2f9ce6 0x3cce2a48bc89e63) (w 0x56479ac13102f9 0x3ce61b686d09e6f 0x337a79dc2ef0d55 0x18142c64f3d942a)) (q (w 0x30c2844f3f87f6 0x33de1168cf69e83 0x123a1afc35f19a5 0x146c4564cd388c6) (w 0xbc016859a9e87 0xd6c66c86c09e8b 0x1fe437c87f113ea 0x3d1e104806099b3))) (q (q (w 0x3b0e03081791d85 0x22f27a4c1c103c1 0x11e42c64f4b8a36 0x20ce2c188329e9b) (w 0xce419b81131e8d 0x1a9454d86d29e8f 0x3d4624a85969e9f 0xefa110c0090441)) (q (w 0x3c2a7a9c07d00fe 0x10ca785c58308d2 0x8ba219cc0512ca 0xa9c5014f558552) (w 0x35b40304a038b0a 0x44c29b4d6d8542 0x3bfc64f8eb09eaf 0x179a7acc58308d2)))) (q (q (q (w 0x226b6cd6d08c6 0x8be154822f0a46 0x1592291c4630439 0x44c7398f150276) (w 0x3442824f15931a 0xc446404f5b9dd6 0x398a7afcdd11ebb 0x161477f800b0c76)) (q (w 0x1194038846c9ec3 0x3d8e298852f022a 0x32627b2c5f31c61 0x8047b142af855e) (w 0x37dc11f8695040a 0x17c150836f035e 0x308a7b1c99d00b6 0x3ca67948f67850e))) (q (q (w 0xd727b4ccdb0a11 0x3d1a7b5c65712ca 0xddc3684f6d9b2e 0x3dc63528c029edf) (w 0x161e2c382a90d3d 0x1e827b9c00f0179 0x2f165108a23178a 0x1d443da8d670df5)) (q (w 0x69417d82b10eae 0x359e3ae82d28563 0x14ca7bac201066d 0x1bea558c52f1562) (w 0x35c42984f778522 0x96419c4d718a92 0x19ec6b8897e9ef3 0x1ef26b8c5490da2)))))) (q (q (q (q (q (w 0x278c56c4f7b978a 0x331c3f249e38b22 0x2f561048f5917aa 0x248c50a85c11c2d) (w 0x310c35e83f9100a 0xcf27bec95b16ae 0x1f9408a8f7f854e 0x18e431d8cc71b8e)) (q (w 0x26345ea82091eb2 0x25625eac54b1ce6 0x145c4914f599efa 0x385c7c0c5c11efb) (w 0x24027c1c959142a 0x14e47ac8a0117aa 0x3d827c2c95b1226 0xcf40b08113131a))) (q (q (w 0x1f9410882a716a6 0x380a7c3c99d199a 0x2ae47944e0389e2 0x17047b189231573) (w 0x3ca64ad8b5712b2 0x3ca4491827f1571 0x15b44ac8e030b82 0x251c7ac895b16ae)) (q (w 0x2d5c489897311da 0x2ae67c1880512b6 0x3e1c55c867b0abd 0x2ae67c188051f0a) (w 0x2d0a701c50f1261 0x235c70b87ef12f2 0x25647be89130b82 0x2ae4794c901128e)))) (q (q (q (w 0x328e651895a9573 0x45429884db1c05 0x26743f289591ec2 0xd04548894f199a) (w 0x8f478a4f5992b6 0x253c6518f590cf6 0x3ca44ad83411522 0x2ae67c188051572)) (q (w 0x3df260cc6a51831 0x2ae655c89591e66 0x1e8414f829d0dbd 0x3c6a14fc3f509d6) (w 0x3c562618ca38a36 0x2f5462183f91246 0x6346b64bd58a72 0x25620c7c1b1031e))) (q (q (w 0x37a445f4bd597aa 0x310e55c89590a36 0x2ae228ec51d1245 0xda47394bd597aa) (w 0x38025eacab917aa 0x148a6f4c9591f02 0x33346cb87e50c1a 0x2f546f4899d1f0e)) (q (w 0x2ae44a3856d1886 0x256478a85ca97ab 0x17047af4c439572 0x39cc1bc82811886) (w 0x310e55c89590a8e 0x378e5e18de30dbd 0xa441588f8111ad 0x256462188ed069a))))) (q (q (q (q (w 0x24044ad89470ada 0x2f242e542b197aa 0xac615889591f02 0x35c43ce84c11945) (w 0x2ae443e869512b2 0x1a4c78042b18562 0x151c25e855e90fb 0x3c1c4ce87e49573)) (q (w 0x2f560d781ab1ce6 0x39c2621c75b10c1 0x11042814ca3969e 0x37da6b8c4db0abe) (w 0x44c6558441184e 0x2f542988ab90abe 0x2f564ce82a109b6 0x22e26f4c211032d))) (q (q (w 0xbc445c4df78a36 0x7a60e481e89c03 0x333c480802117a9 0x27d42fd85c71226) (w 0xac42e2895b12aa 0x15842208c268043 0x1af41a085390586 0xa7c3804bd58d7e)) (q (w 0x1af4111854506c2 0x3cfc14fc9f50d7e 0x22941568021076a 0x2bec2fd88831092) (w 0x25545108a090ada 0x86158895b128e 0x27d435f82af0d79 0x17ec01082af91da)))) (q (q (q (w 0xac44aa8a0915f6 0x15b43f88a2112b6 0x1cc40d44e71928e 0x1e841ac8705030a) (w 0x1cc64fa86bf19aa 0x75c4898beb1e7e 0x17ec42488a50b8e 0x1fc45108a090ada)) (q (w 0x256c4a382b112aa 0xa7a738c2ad1ce2 0xed44fa86bd08ee 0x212445282ad1ce2) (w 0x2bec2fd856d1106 0x25543f88a211412 0xabc4ad89470562 0x1fc45108afb1412))) (q (q (w 0x256c2fd89470ada 0x244a157c2b112aa 0x12f46d54e71850e 0x14e40d782bf0ac2) (w 0x5ec07d86bd17aa 0x1b8c3c140fb807e 0xb3414d85991466 0x139c1fa8719030a)) (q (w 0x20143d98afb1412 0x220c424843101f6 0x256c2fd89470ada 0x1ef416e893112aa) (w 0x24c426d80211946 0x39c435585c70a1e 0xac42e28959055e 0xabc72e89591d92)))))))))) (q (q (q (q (q (q (w 0x1a942a68c028043 0xabe25e8cd281f7 0xc2c05d817716fd 0x18740d782c2857f) (w 0x136c74c84811946 0x1e0e07d80208a9b 0x28ce6a58af11d25 0x1a540898b7d1add)) (q (w 0x2df62a48c3c95f7 0x2f5612b819103a9 0x1dca601c209198d 0x1dcc2c640b18162) (w 0x2bec3674cd39392 0x153e308854f1086 0x2c257dc56d19a5 0x15246b840ab8156))) (q (q (w 0x1d3e3c7874e8163 0xabc7b7478f88ba 0x5b2669c5490406 0x2a2469a816d8296) (w 0x2bec2fe87030e56 0x2f44113886d015e 0x334c48082910686 0x220c42488a501ba)) (q (w 0x1fc45118a211d0e 0x1fe437c87ef12f2 0xabc7a788ed15e2 0x244c4a385490406) (w 0xd0c436472b92aa 0x22fc66980b31202 0x3d3c4768e870e56 0x244c2a48203055e)))) (q (q (q (w 0x2bec14a8004855f 0x23b457887f11442 0x17ac308811d0f06 0x229401085c5055e) (w 0x15b415889591106 0x24c2002c913128e 0x2b6c28784051c7a 0x115420987c90f7e)) (q (w 0x3d3c36984bd091e 0x18942a486a50ede 0x2f3c20842af929e 0x12cc3c987810e1a) (w 0x19a456d8269092a 0xfd43ed89a112f2 0x319c3fb87ef07f6 0x23b47438af116ba))) (q (q (w 0x10c410182af091f 0x17b44898883114a 0x2a6a157c94f0c4a 0x152474c854d0902) (w 0x387a24ac30b0d4a 0x125422a841316f6 0x15244ac8e3f1d32 0x25544a3894f0c4a)) (q (w 0x17b431282af091e 0x171c4898005129e 0x229401085c50862 0xac44aa89591106) (w 0x14544984005928e 0x145be88bf0162 0xac44ac80210b8a 0x860578772800b))))) (q (q (q (q (w 0x18b45a282430cd1 0x12058c9a10fb6 0x344019424394b2 0xac62708832855f) (w 0x331a247c3a50db5 0x125634c8117162e 0x1afa28ac5c11c8d 0x280c037454d9cce)) (q (w 0x5e42b2472b874e 0x16423c0c54b0edf 0x27cc73d44f789ee 0x391c3c1c4db0db2) (w 0x38641984833800a 0x17045e4853907c2 0x90c00287831066 0x35d4232846c8663))) (q (q (w 0x1a5435289e70a5e 0x19cc32286cb0da2 0xf864d686d50db2 0x1d403b86431631) (w 0x23742648f768ce7 0x15241f0486d922a 0x90c002833107c3 0x14bc66d85028663)) (q (w 0x244be4b1789b6 0xe341d383a9135a 0x20cc2e080050db2 0x21c460c48338662) (w 0x90c72f497d9bce 0x1cc2121c0050f06 0x88c097836109d6 0x1e0c28a436188ee)))) (q (q (q (w 0x38645434515800a 0x172c5e485391c66 0x20cc4be87830a2a 0x90e12180050662) (w 0x2e52198c2fb10b9 0x130c77c45158c8a 0x90c3c18e470b97 0x26b47814243800a)) (q (w 0x2a4452c894a8e63 0xd2414b8719100a 0x243c3c1892d0992 0x23f44a1856d000a) (w 0x3bfa419c24312ae 0xd3459c497d931a 0xe8c3984b19852e 0x144198243074a))) (q (q (w 0xf82419c0050db2 0xf86419800514b2 0x26b4419c95d1e05 0x90c00283e10a2a) (w 0xe9c1d4873087c3 0x1b64121800507c2 0x11fc29b4243800a 0x1cc60ae83aa87c3)) (q (w 0x19e60ac81310cf1 0x2ce61d48f5500d9 0x2dee5a189a31529 0x14444974b7d8812) (w 0x1742468ab0972b 0x24bc26487e097a3 0x356c70d4c1991fe 0x356e13e83ca99a7)))))) (q (q (q (q (w 0x35be1d183a50fd1 0xb026b8ce0917f9 0x321a6d5c3050356 0x1412643c0090016) (w 0x1d3c1384ddd9bba 0x17ec1a4890c8e9f 0x386635e86c11a4a 0x282435f83611a3d)) (q (w 0x288447d88911a4a 0x23bc4ba856d13ea 0xd864fa8e1911f6 0x33f423b8893053d) (w 0x17ec5048d1f199e 0x3e214fc3611ae2 0x32ec1b0c15d02c6 0x38647a2829e9c3f))) (q (q (w 0x27d4510856d147a 0xa7e3f887f71342 0x2504484812311ed 0x29d241ac89b106a) (w 0x27cc28289b3037e 0x21824f9c26109b6 0x27cc36c4a3d88ce 0x38f636a800493e7)) (q (w 0x334a098c1311561 0x129425586190406 0x132441f4e5d8c9a 0x1e8c3d58dbd052e) (w 0xa7e14f8834907f 0x20d613083a5107d 0x1b6241fcf050d79 0x75c3f7829f106a)))) (q (q (w 0x5ec1d5429f93e6 0x1b6413083611c3e 0x1aac70d82dd007e 0x38f44f98e5d053e) (w 0x1412185c50b8e 0x1b544f98e32853f 0x203a14fc005053e 0x15d457445c588ce)) (w 0x101f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,1103502317981229210),(2,1144050660432199899),(3,27985199123),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,11806208974138999431207),(16,20855925909872747261067270),(17,3121473),(18,176480005750844),(19,11806208975238511042597),(24,106663500726409),(25,106663500767378),(26,106663836401810),(27,109414427410578),(29,89464679944441726964629529),(30,145140366901257),(32,11275534473),(33,13423018121),(34,13423149193),(41,15089778950057228369924),(42,37783101322573157069398057),(43,792374714829109685930913316909),(44,134702993670196),(48,13691617436),(53,14942214005766452543494),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,9408897926320587399322),(65,604173076778852997825073225881),(66,1139544862318100641),(67,1080961229026328744),(68,1080978823360118984),(75,126033542186047456325828627),(76,106663500767381),(80,14362566807),(81,1099006967375159443),(82,9335047916675610927277),(85,419239341956565026762076248244551273283590),(88,1914091971288031279),(94,85772108734610),(95,98966516703378),(96,98966516727957),(98,6288116494234483329109414275072041),(102,10256777031044749778962),(107,86871620378770),(108,117658348617879),(109,117658348609682),(112,936854286213808280),(113,1085498367919587535),(119,114361625682069),(125,139103993290933),(129,39556270268324316846147431149646576675958074425348),(136,8670956118424228823199),(145,37783396483965495401381892),(147,11806208975238511067165),(148,96717496956335008839499805),(149,307040262091647816818927730694),(152,66499000662538279508492443),(156,6789212551180748734600),(161,9003006503005659103389),(167,1270064574820999191),(170,1148521271623303343),(178,8080543203479021412502),(180,195717969240100),(181,628931575037899221849038708795),(182,1297054836503805975),(190,864779649745649816),(196,1342132618984276011),(199,584378731015118026148848926885),(201,559607235438393309120177668259),(208,11363487112521276825641),(212,10773132750418941878306),(216,94569275629730),(217,98967322140834),(218,70124486750212318741995656),(219,98967590600869),(223,8818530073762952954042),(227,10847144907794660253730),(232,95668787273890),(233,126455112851618),(234,126455515504802),(243,338961285152716275350657272241308573245592),(244,58337459986447837324140680),(257,129758010237125),(259,1062978718233108643),(262,1058459173606678686),(265,71939794188730202393526444),(268,1342104578082299938),(269,1342130966160039973),(270,1062978718233223331),(272,927837192025522216),(275,107605761603952953134563373),(276,15680214383551335211049),(279,542281213413427155603989627027),(289,1117025214377279707),(290,484580037162635844347011856612615077806084),(292,10920765256401179451430),(293,63144699018680261011949069729763123250),(307,1139513522209980564),(309,69521167673662057521463454),(312,11215908654132681343016),(313,11216124826914795126824),(322,864788446912544936),(323,25233924161),(324,1080969475564880040),(325,1080969475564863656),(329,231452701007907),(335,76171477270247369656975481),(341,1085498917742411936),(343,968380583385440407),(344,1058466322244468931),(351,905323042246467737),(352,846777897163456660),(357,767598993767958954084101668902),(378,195721459228708),(404,16712007859),(406,31132348864501445294366740),(408,11363757365882918445097),(421,11363613216609780801565),(423,1711436585461309485),(426,11363487114170745634845),(430,208915598319661),(431,208915598319645),(432,860288694569083016),(433,9335110967618807767227),(434,2515206976177037316018260806860804),(443,139101912670395),(444,112163139592373),(452,37782916629923850497703956),(459,14462598669197799194630),(461,309519165776039699101331357702),(470,139650863194298),(471,131957302050973),(473,139651869827258),(481,1148557009912471767),(482,114362162864313),(494,30830375736082308503060484),(496,995415928266662042),(501,8634067138824441004186),(507,1603350193397932105),(511,1035941177416278210),(512,13691822274),(513,13691846853),(520,12027664488512367419458),(521,1630365194897940554),(528,66196621633689181108936875),(532,963883583378350274),(533,1035945575865450695),(534,1035945575865442498),(535,14832672962),(537,563006582632587305),(539,14056927950305380589641),(541,136905573605529),(543,963883581633183865),(545,15638077637),(546,13960257730),(558,12175256455500821782597),(562,986399931912011934),(574,128656686538949),(583,140203706032287),(586,8670992152168043602067),(587,1657386792527847503),(589,136905573802137),(591,64987548177061670326337688),(601,1513254010252525640),(610,1121502422638174372),(615,16712114228),(619,14647124667723489001476),(635,1603335349655076885),(645,120410953269398),(649,1080981571736109168),(650,140203907358895),(654,139651399491609),(657,8707921669113622519971),(660,12765709898993713627162),(678,14020390286112150356027),(679,1139541013625004219),(707,9003065076740997472403),(726,8781695141206715383966),(738,8781708649257691111597),(741,1117025213101973697),(769,13577366650333440778285),(772,2515296122368746694291070814126084),(776,139104127639708),(780,138554573168874),(781,71939757254703061325463722),(810,1144046262788374758),(811,195720250826797),(825,1148550410023731386),(826,140203505017022),(828,927843789497966747),(840,237501088940082),(851,8707723493685574607012),(856,1121530463808970936),(879,14351864145614343290884),(880,1603350194404778057),(881,14499438098204019703812),(882,8539867496350649926114057868328964),(883,14647012050793696116740),(884,14794586003383372529668),(885,14942159955973048942596),(886,14794631044877875544068),(887,15089787958356128956422),(888,1445724206037213237),(889,1062978720179380399),(890,19932323896),(891,3514709),(892,3547457),(893,227055728476210),(895,3252489),(896,14315015698961427202052),(897,14499483139698522718212),(898,14610163604140780027908),(899,14794640053176776130566),(900,14942204997467551956996),(901,9187550532427431878822),(902,14351918195407746891782),(903,1582216129875072045039775274549252),(904,14610172612439680614406),(905,127242468005662085500534803),(906,233103042428978),(907,9002880405514828939417),(908,231453774987314),(909,235302065684530),(910,3514715),(912,3449113),(913,3186971),(917,77077802709064273244840082),(920,864796144299262113),(922,3350821),(924,3350823),(926,3449129),(927,2531625),(928,3547433),(929,3186987),(931,17614096474918247351157474233877225490),(933,14056698240332883968026),(934,3285297),(935,12212032834112997130280),(937,71939646596776409353797790),(938,3449141),(940,3547445),(941,1144045709878091934),(943,3449143),(945,3547447),(946,3383611),(947,3416379),(949,3383643),(950,160950945671164982053787009060),(951,120960239280285),(952,8560118009301034106919),(953,20855925909872747059740678),(954,11474167581912007639088),(958,8634062628077853696147),(959,3416411),(960,120410483466397),(961,17114554583),(962,3252551),(963,3318087),(965,3514697),(966,3187019),(967,11252919251815344201797),(972,7707625167041441959623966649876484),(973,3416405),(974,139101912703165),(975,3449175),(976,229254751731762),(977,927843789497942074),(978,38365611197765780921311502653806152128594427559940),(979,188186834760201105790816354310),(981,1035941175671111782),(982,927837191354384408),(984,544994935116857380),(985,3449189),(986,3481957),(989,3023207),(991,3449191),(992,8633941019887496151101),(994,37726237701609613682603340368872850858710633857028),(995,3416427),(997,3481963),(998,130306960498860),(1000,1751954682080706564),(1005,3481969),(1006,900826588974825544),(1008,227055728476219),(1009,1053948976305422442),(1010,139650997174418),(1011,1116999371088609400),(1012,1135020367473262716),(1013,927847088032825408),(1014,963876983758012502),(1017,207266331328604),(1018,12080996517),(1021,8892375605649576845480),(1022,14020088505352482988085),(1024,207266331369532),(1025,1603340847884378153),(1029,4612194981814492160041),(1030,139104597401793),(1031,13355951675504417628234),(1033,1071985919434211494),(1034,1950094376739184672),(1036,208915598630972),(1038,118210520588467),(1040,75262569062031781549850772),(1041,9334921800491271078058),(1043,66801195160903945496641682),(1045,9408978994413018955946),(1047,851282594758877330),(1049,9408956483562110304376),(1050,8377266587969979617161995825438906),(1051,626469296887544765651485155496),(1053,544996034964373545),(1055,7708211984172514195841321590939746),(1057,1139541013624758459),(1059,11806425149670160818217),(1061,8781708649255677542556),(1064,1387144423317872681),(1066,1121530463137636536),(1068,616567891160374331131672412308),(1070,11363757331797856657449),(1072,76171182144862937689981130),(1074,8781690634857503539346),(1076,205513764180521758627308027908),(1078,124829486982492898074361915),(1080,139103053766828),(1082,8781713157805590323373),(1084,1099007515789009059),(1086,9039990093386020774063),(1088,1612428320011780166),(1090,131957099831405),(1092,1040455772024987687),(1095,927840490963058740),(1111,13423018071),(1198,17114341535),(1199,105565196853305),(1200,8560329705973257412771),(1201,544989436484976690),(1202,3121509),(1203,11363739320698083385380),(1204,14462598659850004201478),(1205,1582191371073917402547305542893572),(1206,421967250374600801396880577554948905107460),(1207,68312389428000567644946627),(1208,127008023134409),(1209,1711436585125814325),(1210,1711436585461358645),(1211,1148524020402397338),(1212,3383607),(1213,3088695),(1214,8892389113699948421276),(1215,139104396091548),(1216,1541626551262151142884897198227460),(1217,1062978719374139562),(1218,1612350796187099174),(1219,4807512969243795248667651682418851),(1220,130307833176236),(1221,73752260351253334273065112),(1222,132507057873052),(1223,1099007517198532786),(1224,215420307399721714149348286484),(1225,11437445230550160130089),(1226,11437373172956122202137),(1227,486442641933279282),(1228,16980353196),(1229,7121289991998116454554),(1230,120960977428627),(1231,140203705983135),(1232,3481959),(1233,2941239),(1234,120959232630969),(1235,255041945107354289329886330884),(1236,4464382312605236477972),(1237,3088741),(1238,17114734799),(1239,968389381626019986),(1240,139104597156043),(1241,131404995747998),(1242,3121515),(1243,1630371791967707210),(1244,1121520566123536562),(1245,1085496718316355754),(1246,1121523314097201315),(1247,1630365194897940522),(1248,1071985917487964323),(1249,1148549312122773662),(1250,195720318378052),(1251,113262516822174),(1252,195720318345252),(1253,195719647010852),(1254,72543150109230114912059504),(1255,31133455732196262046629908),(1256,11363757331797856657444),(1257,8892402629447102578844),(1258,136904768495797),(1259,1387139475112869893),(1260,11400367093718708535338),(1261,3088681),(1262,195719982514212),(1263,3088753),(1264,544996034964029478),(1265,3615868118959888179236),(1266,544994935116832809),(1267,923343489412317364),(1268,136904768397481),(1269,8892199941622327484576),(1270,16174882976),(1271,272377942098592433878585532469),(1272,1400655222199984169),(1273,1148549311317598394),(1274,3416445),(1275,3121529),(1276,140203907670206),(1277,1121530463137570985),(1278,31132865413871204544430121),(1279,3481897),(1280,1711436584052072507),(1281,1071985916682657955),(1282,1914086473058533414),(1283,8892199942722040438944),(1284,1603350194404778020),(1285,136902688022697),(1286,563016481458626613),(1287,3088705),(1288,544992184458739750),(1289,196828621234246),(1290,3449209),(1291,16712007891),(1292,226506308091940),(1293,127008023060630),(1294,136905574195401),(1295,616566079247609641456335437986),(1296,3416421),(1297,3416373),(1298,16711688373),(1299,16711590041),(1300,136905574195431),(1301,72846562340430663319314588),(1302,8781695141208057897161),(1303,17114652879),(1304,2924841),(1305,1693471120521855097),(1306,196819964190790),(1307,14056689230934203318292),(1308,7896075751195107336278),(1309,9335137996364538552496),(1310,623994324130717185557332091084),(1311,37782326334113491792052260),(1312,1080984870674071752),(1313,14698602646),(1314,71939794188723605458084010),(1315,11585118262331840045082),(1316,8892199942721839112352),(1317,1711436585461309493),(1318,1711436585461358651),(1319,13208377722364716834889),(1320,495455339551440964),(1321,1099002568590778546),(1322,136904768397465),(1323,905329639316201622),(1324,17114734827),(1325,1121530463204581529),(1326,27918278712),(1327,1071983720075411495),(1328,118211393167510),(1329,70124486727690471777525896),(1330,869298093987979415),(1331,1139544861915447452),(1332,1139544860841746589),(1333,1076488965346123938),(1334,127008828481737),(1335,8892375605649106927791),(1336,1085495069048692899),(1337,486447589735604274),(1338,113261375897751),(1339,17114390721),(1340,16980123805),(1341,9187383865151929393302),(1342,1663173),(1343,470968576149796767899684002923542193684484),(1344,584364222429493580707906519195),(1345,11363487116369768890393),(1346,1711436584052072501),(1347,208915598762076),(1348,1441187618846318624),(1349,1396149973103845398),(1350,13135216819544397938756),(1351,33249408106538926386593830),(1352,208915598762044),(1353,23891632205),(1354,1612345298024710185),(1355,11437274092115052609558),(1356,93694961046369001632317465),(1357,139101912670389),(1358,1607853793696514108),(1359,1396151622572638230),(1360,1035896640953155644),(1361,563009334230417468),(1362,231454446207012),(1363,209464213651492),(1364,486442641329111076),(1365,8781690634857772048547),(1366,139104597270716),(1367,2089071),(1368,8117553791813754798236),(1369,13959954525),(1370,13577312605488510672937),(1371,131405465313438),(1372,14698520777),(1373,89464679908407982143356936),(1374,227055728476213),(1375,11584848046354197815322),(1376,196819964190755),(1377,107605761581434954997710884),(1378,29621376075439943899824169),(1379,4169446102448839475241),(1380,196269402898485),(1381,1612349146651181097),(1382,11363446580124630417433),(1383,1603340847884443689),(1384,4612194985665668710460),(1385,17114316911),(1386,17113669695),(1387,17114710079),(1388,1387144423384981540),(1389,1612350796187099206),(1390,1603421121025122372),(1391,563016480049299512),(1392,563016481123303480),(1393,855787295844245658),(1394,563012083210747952),(1395,37782326334113491792052265),(1397,563016481458847800),(1398,4612194985665668808784),(1399,16712106041),(1400,206716306726965),(1401,1711436584052023349),(1402,1711436585461579836),(1403,1711489362825191484),(1404,230905831194684),(1405,881445952768588336074682662918),(1406,37783101322572609528234026),(1407,1711436585461702748),(1408,1148554810620690556),(1409,1603343596931948585),(1410,127008023134403),(1411,8781695141208057520291),(1412,3023169),(1413,73752813870671884784517266),(1414,229254751805490),(1415,17114734823),(1416,851282596168188059),(1417,1657393389933281360),(1418,18776927656597554358921924727409786884),(1419,1035948875272872136),(1420,4612172463815952605225),(1421,17114685671),(1422,1711489362824798267),(1423,13577312604387119996969),(1424,1891580570220855356),(1425,15495828031249247068213),(1426,11363464597822077575204),(1427,13577312604387119996973),(1428,12080865429),(1429,14021128846211247677481),(1430,13171227492750291402760),(1431,15705358435),(1432,32644797429120939409686569),(1433,16980582632),(1434,4868308201247853055022547970990130),(1435,11437274092115052609574),(1436,9408825872575444041887),(1437,4612194985665668546608),(1438,9408924972659376513193),(1439,1396151622572638246),(1440,140203907309743),(1441,1396172513696243753),(1442,196819964190758),(1443,1085498365570457769),(1444,136902688047273),(1445,8855491124149307170868),(1446,1099002568590942386),(1447,118211594494147),(1448,1139515171880214698),(1449,1058450378654703779),(1450,136902687924377),(1451,139653681225837),(1452,1044949476249239623),(1453,1396151622773940262),(1454,544997684500004920),(1455,1139547610761666747),(1456,71335294344894647226482863),(1457,136905372475561),(1458,1085498367650930864),(1459,136904768495785),(1460,1711436585461702716),(1461,1135006073419169829),(1462,911217564834510601242796245039),(1463,586854307718535750471763902618),(1464,8781690628811129479370),(1465,139104060145845),(1466,9335110951675620638893),(1467,23891640325),(1468,132505916776608),(1469,3800470670434919473193),(1470,31133455808768452439007273),(1471,7416419872882147139732),(1472,8560329699926614810820),(1473,1396163717401845785),(1474,14698602694),(1475,1085497268139319472),(1476,7121289990348714778777),(1477,1139544862318485692),(1478,8892199941072571670681),(1479,120960239280281),(1480,8781690634858913194150),(1481,9298082356639026282652),(1482,138552827412505),(1483,589329282504779927391449628818),(1484,8818561578617231671459),(1485,92369178271801),(1486,140203236270255),(1487,11806479192865622130736),(1488,1396149973305196582),(1489,98967321780281),(1490,126458199302230),(1491,229255087276082),(1492,207264854720562),(1493,8781695141208057569449),(1494,1148549311249539162),(1495,1148549309102055482),(1496,136905574113481),(1497,15121510078609214046209153087049875460),(1498,206716306628649),(1499,13577312605486631624745),(1500,15121652085187000624538223610226065412),(1501,96718530190178667869995049),(1502,1878054926790713394),(1503,1878059874593038386),(1504,569483248557709473859642834972),(1505,1751945887061426180),(1506,15385025941027131113508),(1507,1085496718383702214),(1508,16175038665),(1509,1603340845535633449),(1510,15532464787827211018276),(1511,1396163717603172383),(1512,8744743091970220966046),(1513,231453775028274),(1514,15436439719),(1515,11843079942089057124372),(1516,231454378844210),(1517,89464679908407982143356964),(1518,7121298999197572677802),(1519,128657222557782),(1520,195720318099492),(1521,136355146301539),(1522,1333096278779002897),(1523,1040449725517078678),(1524,139650862145595),(1525,17047404627),(1526,139104932602009),(1527,102266125508775),(1528,1769960285570908164),(1529,8892402627248079429833),(1530,128654940856372),(1531,4612100382032457539625),(1532,31132533349958230368206889),(1533,4169446102448839639090),(1534,229254751731771),(1535,623987975572856566946932818075),(1536,9335124487216131555484),(1537,8670956106328527184019),(1538,1603350193733214249),(1539,1071986469458690091),(1540,10920724722354997215240),(1541,1333096279584350215),(1542,1099007515788984483),(1543,13960224921),(1544,1053954476615459010),(1545,231454110531634),(1546,9187550532427432255689),(1547,3121463),(1548,15238145629650414436450),(1549,1711436585461358637),(1550,1139531664554631277),(1551,72544220132995625156960456),(1552,138551887888505),(1553,109964048670784),(1554,1878059875398467634),(1555,16443433158),(1556,32341459169572859542913065),(1557,131954818097264),(1558,136352864600151),(1559,1333096279584350225),(1560,195720653922377),(1561,202317723713553),(1562,4169446090902021226537),(1563,1896077572711030825),(1564,138551887888471),(1565,8744621485983115149468),(1566,14765531289),(1567,1657393389933035568),(1568,563012079788138537),(1569,42208100627673450773374766991080415390),(1570,869299194305118361),(1571,1135017065582632985),(1572,1558297154291458074),(1573,8892389116999288766630),(1574,869295893421129864),(1575,139104597450939),(1576,10403119255),(1577,37782916801080429493321778),(1578,229253677752355),(1579,486442641329258546),(1580,11363640238757300838436),(1581,15532644931812305838116),(1582,96718677547953526690521113),(1583,3023205),(1584,4169459615445604016169),(1585,990912328505049247),(1586,24764162104),(1587,4464621033075992297528),(1588,9298280477631382355992),(1589,1873557925038669865),(1590,170980635459634),(1591,4612172461069388251196),(1592,132505916743840),(1593,109963243364404),(1594,1085495067035615368),(1595,29621708139352918277373974),(1596,36574175502958527894716457),(1597,2089303612203088261587729672962052),(1598,9187564030580252770440),(1599,1878060973500547109),(1600,869298094524989593),(1601,864796144299262107),(1602,209463542431794),(1603,72543150109230114643353709),(1604,170849024859902946555495235588),(1605,1399617497595567998504921670402052),(1606,1121530461124231337),(1607,17114341563),(1608,34156139193601260115107881),(1609,4464598513424896770089),(1610,136901614280841),(1611,136905574121529),(1612,1878054926924947506),(1613,136904701288617),(1614,208915598770253),(1615,8892393622247847714991),(1616,1657439573716639852),(1617,968389382095937715),(1618,1121530463137497257),(1619,274854729019061305799199555590),(1620,2089023),(1621,112162871140533),(1622,70125113957525223174881433),(1623,37783101313542318113333289),(1624,136905372541112),(1625,70125113957525223174865049),(1626,8892402629997260972201),(1627,13959946393),(1628,70126184003807081819349128),(1629,7896035213850658939016),(1630,990912328102273171),(1631,15235383493),(1632,208915598770267),(1633,563012082405703748),(1634,4464553463685533098037),(1635,986391685037899923),(1636,1035952722691031239),(1637,544997684500045880),(1638,129207382008003),(1639,1711436585125814331),(1640,11437526296993122795542),(1641,74961296959429793220690089),(1642,208915598417949),(1643,1099002567986733237),(1644,13909408017268712341533),(1645,126457461932231),(1646,117269973957713831009583108),(1647,206716306726953),(1648,13691838661),(1649,9187577533129911623826),(1650,1085496718316462281),(1651,139104932954332),(1652,195720317820963),(1653,1396146674367512598),(1654,136905573703849),(1655,9187415407943923081352),(1656,140203706032315),(1657,98966986522773),(1658,8781713157805590405283),(1659,11476992165),(1660,4612194962572635971625),(1661,4612194984563271229481),(1662,1711436585125765173),(1663,11806479219254303875113),(1664,1387141674136125465),(1665,1139544860908855483),(1666,1541591888941272553707278082113540),(1667,17114390679),(1668,17114767575),(1669,70124745022643199228035208),(1670,1044945627757691016),(1671,70126184003805981972119688),(1672,29621708139352918076047401),(1673,864788446912536744),(1674,134704604504265),(1675,8855513644349823500479),(1676,140203504681135),(1677,17114685647),(1678,9039976582034362949807),(1679,195720318345284),(1680,1387144423384981545),(1681,986403780672569495),(1682,1080966173539803194),(1683,1080969472074686528),(1684,8080619771269689360530),(1685,9039890995499232379026),(1686,864796144299262103),(1687,837768498012176421),(1688,72544035516920154888839226),(1689,4612172461069388365874),(1690,11437274092114851282966),(1691,1053963822665654466),(1692,12483723315),(1693,9187564030580252786884),(1694,4058770141606545268804),(1695,495455339551580233),(1696,75264524646610817674453128),(1697,136905372541121),(1698,4807512974080088863470573134889115),(1699,873787398823288983),(1700,9187383865151929393300),(1701,117659824758836),(1702,15385570961249270612075),(1703,495455339551465542),(1704,4612231013360290193464),(1705,70126220762172394527023240),(1706,98966248038452),(1707,8892199941622528843936),(1708,9408767325230800994356),(1709,58337681405931763935813792),(1710,8892393607402762928297),(1711,96718677764131257546375213),(1712,10773362438398252736549),(1713,60755311630180695435149465),(1714,810731503931039796),(1715,1873531533605093414),(1716,72845197051658138817970329),(1717,118211594543305),(1718,584378731273516561667997401258),(1719,9408974497960619925628),(1720,15385665539039596134459),(1721,1085498367919579337),(1722,990912328639176863),(1723,140203236245679),(1724,119860459299015),(1725,8117553787416043864223),(1726,206719461556345),(1727,9187518994583979081924),(1728,1445724207110955067),(1729,968389928965832855),(1730,118210788835480),(1731,140202162479256),(1732,9408888934516039090362),(1733,131955221397664),(1734,73753219599959565679304852),(1735,76473561020567107294044308),(1736,563010433741979690),(1737,594283158614169680468738654371),(1738,145655974592827369775372087065332959723524),(1739,112163139592379),(1740,539799590273130441112164728978),(1741,579425459515937256217439043634),(1742,16040820943),(1743,563016481123041336),(1744,7674750867053080805528),(1745,1139544862318362805),(1746,1139547610090717362),(1747,105563317805113),(1748,8670960626972128403628),(1749,7121289988698977624212),(1750,75263786650731685355159721),(1751,869295893421146260),(1752,869287647083937940),(1753,72846562344937562890952873),(1754,72846488553457668425375913),(1755,1914091971287842864),(1756,1148549312122437783),(1757,1080961229026295973),(1758,963883581633183830),(1759,37783101322573157069447209),(1760,7084387492799594340410),(1761,1085498917339250839),(1762,1076489519061254295),(1763,139651802579102),(1764,1085497266528575663),(1765,1139540462862434497),(1766,72241878051680066983215262),(1767,96718677547956825762471968),(1768,13423018105),(1769,1040449724778561682),(1770,114857324944418279247003828),(1771,37782916638932699019886618),(1772,1076478521260621974),(1773,28682984419982309845688739230674320646646179872772),(1774,968389382431424665),(1775,1040449725516857497),(1776,6936804533563641110676),(1777,1022656044101540738214270124036),(1778,1085498917607686295),(1779,139104395632813),(1780,71032730672951778725888163),(1781,10920765254751643549704),(1782,1135033564565127261),(1783,508965587268436018),(1784,1144019871287533726),(1785,842270998262964375),(1786,13135162773048992120900),(1787,131951596871792),(1788,76775645018611214795644986),(1789,1099005316765728931),(1790,1085488469965807769),(1791,76170812948735844625711162),(1792,1080947481573720121),(1793,17047404665),(1794,1049456924771819717),(1795,117660227100730),(1796,131955757547603),(1797,1612349146919657510),(1798,990912328102305951),(1799,8707921672961711890605),(1800,628949711139100025436874686632),(1801,1062978719843868847),(1802,102264782921786),(1803,1693493110754312313),(1804,14020606465495427686492),(1805,16644751512),(1806,139650057314361),(1808,136349643374679),(1809,7121258451955640090760),(1810,138554573144173),(1811,1148531167496462499),(1812,8523323606392395554974),(1813,7896075759441444806792),(1814,76775423657688928156450941),(1815,66499000689568675043442834),(1816,128656283213930),(1817,138552827412601),(1818,1607853793696292923),(1819,1711499815500619836),(1820,932350688801276062),(1821,529894556476927298981226618930),(1822,1117023565109838043),(1823,17047683286),(1824,120410684907682),(1825,1121530461594067135),(1826,837753101695508538),(1827,14362935417),(1828,628949711139100025438351196228),(1829,1116998272784212021),(1830,1612350796187099177),(1831,1144046262451937389),(1832,17047404617),(1833,17047404744),(1834,777501304935034428973220593690),(1835,66499000721098271555535004),(1836,628946084140266739667870007454),(1837,4612172441275964235802),(1839,128657222738026),(1840,486442641329258555),(1841,8781713157804248031390),(1842,94905288791508336031121434),(1843,864790092890742843),(1844,4169446102448839548969),(1845,1085488469965807775),(1846,17114325167),(1847,114856808354486429422420020),(1849,14832853164),(1850,113262516879511),(1851,42207857228854686786719678552132247725),(1852,486442641664802866),(1853,1148538315932688542),(1854,114856808138313647308800092),(1855,9003029039697641357499),(1856,11363739317948901638164),(1857,6369414459848786694579663816376346),(1858,1058466873409683663),(1859,1144019870548959289),(1860,581900130373797246123438792862),(1861,8707732500335073534116),(1862,940909390341817856168337170491),(1863,114857324944418279247052986),(1864,139650863153215),(1865,117660630065216),(1866,13577366650333441122352),(1867,72846377755878194171805856),(1868,120960977658058),(1869,114856808354493030586097756),(1870,864793395117137981),(1871,114855037250852332407046197),(1872,117660227412026),(1873,8486470661089399423126),(1874,616567890975906890394308411538),(1875,563012080190840873),(1876,93095774477390448622878779),(1877,76776087785532469500395688),(1878,108205502440041064025571380),(1879,990912328102273183),(1880,8080601756871784095918),(1881,1053947874310463552),(1882,1058450378587398298),(1883,14020088508102268690485),(1884,628946084140266739667064602770),(1885,508965587268313129),(1886,76775644739347901361831989),(1887,76773431130068402064359482),(1888,5152326321277065131352594903883922),(1889,120410215030956),(1890,1040444774828761246),(1891,8080529691030267969695),(1892,17046896761),(1893,76171477274750962639601724),(1894,596759038729620420015468937384),(1895,1040455772025528495),(1896,105564391546937),(1897,309514631197443026666817732649),(1898,138554169589859),(1899,3984960623671989674025),(1900,117657945423945),(1901,8892199941622730186912),(1902,9187347847901594689711),(1903,13135135721761327120452),(1904,14057472925446804701252),(1905,911200037439340121213755031617),(1906,93700237423233158507462728),(1907,1616848895437398057),(1908,76775423657688928559104113),(1909,118210520432786),(1910,140203907473598),(1911,616567891566229724000045727890),(1912,8154447284909244899501),(1913,1080977173689655447),(1914,9150449850652828827709),(1915,5111781309110353309970863294971972),(1917,9298023808193998921884),(1918,11031450212346624000004),(1921,1117005968963780728),(1924,990912327632511148),(1925,71032472544653130893656259),(1926,345766766418777594156807606696867746054307),(1927,4827755765672994872631162500858019),(1928,1139532216457994427),(1929,8744625990132565426349),(1931,837761897788293177),(1932,11585118262331840045098),(1934,1035948325248499898),(1935,1612349146650951747),(1936,131955757621360),(1937,8634067138824306417818),(1938,756688308402659385),(1939,109963646017594),(1941,1603350194001715241),(1942,132504641609881),(1943,14698545324),(1944,229254751731765),(1946,864779649745641624),(1947,105563922063512),(1948,1139540462862344379),(1949,25233924137),(1950,231455318351913),(1951,195721459155021),(1952,14430027799),(1953,105563317805120),(1954,196819494387719),(1955,71032472495102539003814066),(1956,10920936393187220856840),(1957,138548666663033),(1958,1603335349655412804),(1960,13208364209366475874383),(1961,1441187619047669777),(1962,120409275457683),(1963,986403780672577693),(1965,968389381626019993),(1966,869298093988061337),(1970,1053952272357073005),(1971,206721609367673),(1972,1035946125419937942),(1973,68726657818669),(1974,71032472495104188405473458),(1976,139103993299125),(1977,89620667891861),(1978,7010609527555859275949),(1979,1860040527677186101),(1980,6936818042713390014618),(1981,13245203628476823126052),(1982,17047289977),(1983,846779545692692634)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475784,get4 s2475784 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475784 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ba0dfc4ab037d 0x1962088ce730222 0x1c2574c07500e6 0x387e25584a907de) (w 0x3976486834311cd 0x3d32738c56d11c5 0x3c2c4d74ef988ee 0x9040a487469dff)) (q (w 0x29d23a3c3bb077a 0x3562828eff01aa 0x176429981350d9d 0x1b2a77fc6cb0c22) (w 0x14cc780c6950bb2 0x193432786790a62 0x142a485630daa 0x1d471c4679853e))) (q (q (w 0x249c312892a9c73 0x9c63c782709e0b 0x12a43c7cd170db1 0x12a42994f078a5e) (w 0x1b542a48f069e17 0x20bc7858d169e0f 0x1a542718aad0db2 0x152436a8ae91e0e)) (q (w 0x24345a188d09e0f 0x11b278ac9411e17 0x2ad44774f1b8952 0x3c1a794c8fb1186) (w 0x90c002829f0cf2 0x9a43168ae4853f 0x19e65e9892c84d3 0x86c1ed80951df9)))) (q (q (q (w 0xc9419187190306 0x21ec4208297071e 0x333c1c7874a812b 0x3c0a1edc2970692) (w 0xc923a5c3a3074a 0xa546eb4bd38ed2 0x40d4839101fe 0x1e4439a80530dde)) (q (w 0x11cc1ec849308ba 0x7ec5048667101e 0x9b43d987db0f96 0x201c7658afd04d2) (w 0x333c1a48ae5100a 0x228443d884112ae 0x17b44a186250ada 0x2d401040539296))) (q (q (w 0x282404a858c8043 0x1ffc13487b30eca 0x17ec6678349100a 0x90c47e895112ae) (w 0x173448789430ada 0x27cc0024095853e 0x152404a40ff9c7a 0xe3c3b48abe87b3)) (q (w 0xf6429880fd0cf2 0x23f4474829101fe 0xa7c48789430ada 0x81a07dc09501f6) (w 0x3bfc438852b0c26 0x1a5427084e30fce 0xa7c71e809501f6 0x2547838052812b))))) (q (q (q (q (w 0x2544002851f121e 0x171c0eb829f11fa 0x193c41940538486 0x38f414f80050c9a) (w 0x87c138409580a6 0xfec4e48669101e 0x1f543e4840f0162 0x2fec38a8c570f5e)) (q (w 0xa5c26486fb0e32 0x1428f89f3125a 0x250c2b685c703ae 0x14c1da8e3d0c46) (w 0x2544a585ed11fa 0x14e14f824312a2 0x123a04ac2e111d1 0xa5c73c40fb95d2))) (q (q (w 0x249c48c85f307f2 0x269c081896881ff 0x1664560840f038a 0x26841fd83f50b2e) (w 0x132438a869118ae 0x1d2a121c2970ada 0x17cc6a742718c9a 0x251214fc7e30812)) (q (w 0x2cbc47b893f01fe 0xf660ae856681ff 0x34249c50d0fb9 0x2442295c00b0012) (w 0x23fc49088d516fa 0x19e628689188b8f 0x23c2377cc39125d 0x3b6239ac8f30a1a)))) (q (q (q (w 0x152c05f47e78a1a 0x1bec3d789ca901f 0x32ec0b18e969067 0xc540bd80f90ace) (w 0x269e2de85bf008a 0x13dc15b47e78fce 0xa441a681a515e6 0x23743d787ff0ea2)) (q (w 0x28943f388c710da 0x14c2de8f1d0b7e 0x16f478e87350ada 0x33543d344f780a6) (w 0x28844fa80071396 0x38ec203875d0c0a 0xfe414b8b7b1686 0x232444b8867120a))) (q (q (w 0x1d72203c56d0a1a 0x245477284c917fa 0x3c7427b856d080e 0x1cd402985bf0b7a) (w 0x101e02985bd1e3a 0x237c17982911589 0x20ca27bc8c9120a 0x1f9e4758b6b0522)) (q (w 0x13243f38a250b8d 0x23fc2df8f1d125e 0x14c2b685bd1242 0x14344934407880e) (w 0x101c2de89191e3a 0x143448e440780a6 0x1f9e71a86e08b8f 0x20ce4688d7118d5)))))) (q (q (q (q (q (w 0x1b6436a864d1add 0x101c5128eaa95fb 0x17ec5764b7b80a6 0x2b2a5bec56d1066) (w 0x23bc5fecab50f76 0x2df447d8d251186 0x158c2b38539095e 0x188c32783ab02ba)) (q (w 0x2dec36c8a250daa 0x2df62b6840700a6 0x118c2a381111561 0x24aa61cc05d00be) (w 0xfe473045c78b8e 0x248c3f3891298d7 0x1b843ee47e78bf6 0x2c00487af002a))) (q (q (w 0x20d64ae8835001a 0x23c2572c26d15c9 0x35c64798d6f9a7e 0x14c3518ced16f9) (w 0x248c1fc8e4896fb 0x14c5bd85c31baf 0x36825bdcb7d080e 0x129467685c9144e)) (q (w 0x1b545748d171366 0x2dec02986a30db2 0x101c5be86190406 0x2df67738aca96f7) (w 0x170c46a8a251222 0x1b54311850d1242 0x23fc497856d12b6 0xb225bdc05316f6)))) (q (q (q (w 0x98c1458233046a 0x17742ef8859075a 0x348c06a81d30132 0x381435188790d3e) (w 0x105c20d8ca30a0a 0x172426d80530a06 0x3545128e1081ab 0x3565bd840700a6)) (q (w 0x2dea0e9c3f91245 0x14c06a85c31e3a 0x1414683850281ab 0x2dec3c180d48467) (w 0x29e06c80a681ab 0x128406cc47b0111 0xa2e00589cc84c7 0x14a1d6c625129d))) (q (q (w 0x2fdc46b45dd8d66 0x22fa42cc95b1202 0x23b24e6c9310a22 0x35442cc53910b2) (w 0x2fde2fd8b1896f7 0x348e0d280b3139d 0x2dee2ee82dd16f5 0x22f26d0c48d0c41)) (q (w 0x1f9c4aa4b95972a 0x7523f3c6ef1202 0xc4c2ee425d84ba 0x2dec2e18f1d0fce) (w 0x24022eec40700a6 0x5ae4aa895b02d6 0x1f9e46b8c4111d9 0x101c4ad890112aa))))) (q (q (q (q (w 0xfe462b4b7b81aa 0x15b42fd892317d6 0x34e4702c5c71883 0x3542038b170dde) (w 0x38d63ff86c29c23 0x38123f3c7e71201 0x1bbc48084cf0522 0x17747084e059e3a)) (q (w 0x17760298b7b0b86 0xeb46a7cd4f1245 0x38142ee4e1192aa 0x101c0298b7b0b86) (w 0x1ecc370886c8bbb 0x15b42a688050ffe 0xa4459a486d8bf6 0x27bc4734b3591be))) (q (q (w 0x23ec4958e09123a 0xa4468849ef8ada 0x382446888e7121a 0x23025bdc56d11f6) (w 0x28242cc829103b2 0x20143d987bf0e32 0x17ec2b6854d1676 0x2cd659a84c91cce)) (q (w 0x230c4778caf11b1 0x2dee5bd85fb166a 0x143438c8b2311b9 0x1b82591c56d0992) (w 0x237c48a834d153a 0x1e0455885391646 0x34e441a84a9094a 0x17ec36c83a50746)))) (q (q (q (w 0x177436a862313de 0x17ec6b8840701aa 0x101c36a862313de 0x27ba3c0c5dd01aa) (w 0x2abc69e49ef955e 0x21b447988f107f2 0x101c3c089ef0bf6 0x1e0637785dd01aa)) (q (w 0x15b447d8aaf1065 0x237c58c88c89067 0x90c083877290db 0x2b3c361888b0a8a) (w 0x85c756834d148e 0x1ef47618a091e8a 0x7c3b488050f5e 0x1c6437d87a11572))) (q (q (w 0x170c43684c918ae 0x188c5bd85fb0ada 0x20cc36c86d5071a 0x14c2e18d311a72) (w 0x1dce61a894c820f 0x2bf448889f10595 0x132417081c10ee6 0x254c46a892f11d6)) (q (w 0x1e042e1810711fe 0x34e42ee840700a6 0x3562ee878301aa 0xc546c580751975) (w 0x2409c410782f6 0x1dd45ad42cb94ea 0x19e62e186788bbb 0x23345128cfb1211))))))) (q (q (q (q (q (q (w 0x1dce4a289410bf6 0x14c20388f70cf2 0x3c74493467981aa 0x14c3b985c30cf2) (w 0x19e606a88f7080e 0x24fa3b9c0d5128d 0x25743d58c350c9a 0x15449389090992)) (q (w 0x238c14888cd13e6 0x25042fd88f70cf2 0x188c06a8945080e 0x1dcc36c86d504c2) (w 0x1e060ae8d8a8eeb 0x20ce36a82610f56 0x20cc3268aa1127d 0x1dd42e1891907f2))) (q (q (w 0x14c20386d90daa 0x19e4471834d0ee6 0x35606a88f7128a 0x2ad2203c26f0ed9) (w 0x143449546798bda 0x121c6318bd08ee7 0x2ab46738a9b0902 0x14c3bac6a10a92)) (q (w 0x318c558483381aa 0x29a43ce89b1090e 0x158a436caad0a92 0x8f443683870276) (w 0x20cc2a48aad19ce 0x14e02980d50d42 0xfac29984a10ac9 0x14da06ac1350276)))) (q (q (q (w 0x4d600884e31e36 0x4ee4608ab511b5 0x2392051c0a30269 0x318449441358bda) (w 0x20ce46f89051192 0x239c48689f11e15 0x24fe46888fb1282 0x1ada4f7c34d1589)) (q (w 0x15b469149f180a6 0x29a618b86b493e7 0x2f604d81330179 0xd3417180b3146d) (w 0x34e447388b91cfa 0x11fc08c8530953b 0x346958f1b00ba 0x2d0a550c6950012))) (q (q (w 0x25d2558c29718da 0x13bc6614afd990a 0x20142fd87190712 0x15b47338af3153a) (w 0x2c0435744ef9a72 0xb7c17188ac953b 0x159c26188ae9633 0x1b5432283ab02ba)) (q (w 0x183c32f4b238db2 0x1cc0f386890d0e 0x4f4739817d00ea 0x79e26185670abe) (w 0x197e0298b23115e 0x27b42af80f11a81 0x14347724b238986 0x34e43d0875d1646))))) (q (q (q (q (w 0x132432f830f062e 0x36f232fc56d00a6 0x1b544d6815d0c8a 0x130c0f385670db2) (w 0x2dec28c891496f7 0x24525bdc0531162 0xc3c18b8b2309ee 0x197c482834916f6)) (q (w 0x13de4f880530ada 0x197e5978a59128d 0x3fa5bdc75d0f42 0x22d4591894714b2) (w 0xa5c2648b7b132a 0x13dc4848927071e 0x3fe4f882dd00a6 0x13de47985111155))) (q (q (w 0x34e44618ed311e1 0xc3c18b8b2311b2 0x23dc477856d09ee 0x27c416e805301fe) (w 0x4f40ad817c81ff 0x56e59185670abe 0x136c2828f1d0986 0x3fe4f8805301fe)) (q (w 0x245446f89ef1191 0x249a27bc56d115e 0x22bc47949ef915e 0x3c7469c89ef09ee) (w 0x350c1848313062a 0x3fe4f882dd01fe 0x153427bc5fb12a9 0x132469c8719100a)))) (q (q (q (w 0x14c457b88b893df 0xc9415980fd0166 0x1abc1c68695099e 0x20143a889ef0db2) (w 0x34e438c86fb0ed2 0x1aba4f7c4c91cce 0x14c4f78af78d46 0x27c416e856d01fe)) (q (w 0x1d540558c5a93df 0x38ec3578805099e 0xd2414b82e90d7e 0x219c48288b10bf6) (w 0x14c4f7892b112e 0x2a62055c56d01fe 0x1d7c458c29705d2 0x17ec1a486bf100a))) (q (q (w 0x25044848927116a 0x2cd2055c0ff0156 0x24fc0b586d50c46 0x14c35b8317061e) (w 0x1ada4f7c0ab01fe 0x33fc46689f1862e 0x17ec66788090df2 0x2ac4f789411212)) (q (w 0x22aa055c0ff00a6 0x1a8c6988511062e 0x2ac47986b70d5e 0x10ba055c0ff00a6) (w 0xf1422784b7001a 0x29dc4ae83a3134a 0xc5418980410db2 0x217446849a58d6e)))))) (q (q (q (q (q (w 0x23b434887e70eb2 0xc4c69c89a517d6 0x14c35b82dd0612 0x1f9e2b680ab01fe) (w 0xe8c1e284a51069 0x144c62086d90daa 0x1adc18483151a72 0x2ac07f80530fce)) (q (w 0x14c4d289468a27 0x20d618a86b68fcf 0x144c49387e7115d 0x144e02980ab106a) (w 0x1b544d286231add 0x23dc692890111e6 0x2ac07f80530a26 0x14c429c84ee8157))) (q (q (w 0xb740b58b5518a2 0x1adc35184cf1a12 0x141407f80530d5e 0x296a0b5c0ab09b6) (w 0x34e469a44ef899e 0x242435786a3099e 0x17ec66788050ebe 0x14c0b589411212)) (q (w 0x136c28280c301fe 0x3fe0558f1d0156 0x141407f8d071201 0x3fe05584db0a06) (w 0xc4c62888590a61 0x20d451286b705ba 0x136c282878301fe 0x2a72055c0530156)))) (q (q (q (w 0x79a07fc0ab00a6 0x256a0b5c6b71646 0x1ada055c0ab01fe 0x1ffa07fc4c302b6) (w 0xba4454415b9eee 0x3cd429941e79632 0xb8c4c845138aca 0x31b45c147e78166)) (q (w 0xacc7bb875090b3 0x279c06a8386915f 0x2ab4673823d10da 0x35635085490eea) (w 0x18723bac6a10d69 0x2cbc3d0486d8902 0x14c59980aa9323 0x18c40e28e0a8157))) (q (q (w 0x269631589688c63 0x27be03e807f0781 0x1f3252dc3111965 0xcbc58847cd847a) (w 0x1176238845c865f 0x79a238c2ad1c95 0x161451541e7876a 0x2a662618d3a9457)) (q (w 0x1caa54ec2911cc9 0x1a74651472b8c9e 0x2c8e1478d349623 0x321a59ac39d1db9) (w 0xa845b74b7b801a 0x261e108898696df 0x28e2041c05b0105 0x17c6c74a398a1e))))) (q (q (q (q (w 0x176e2ed8d449707 0x364a364c6c9106d 0x1a8c75248378422 0x64e153819297a3) (w 0x21a2620c69b1d81 0x269c41a4869803a 0x318e26d8e56934f 0x38ba2eec2df0bb9)) (q (w 0x45c1174c879d5e 0x1e660408798845f 0x40a122cb770489 0x3244b6410397e2) (w 0x368a4b6c2d50196 0x2fc63528de71332 0x261a294c4cb0a51 0xdec0414987854e))) (q (q (w 0xdee3528b828107 0x3102364c6c916bd 0x13745824b5f8552 0x1f9e14787e69707) (w 0x2722620c2ff18f1 0x28ea63cc5ff034e 0x130c5ac4a3b897e 0x6e42fd89510b36)) (q (w 0x664469803f03de 0xadc48f82dd05e6 0x2804279850d0566 0x268454188bb0d7e) (w 0x1bec38a87ff0ea2 0x24b4264894300a6 0x255c48783430522 0x250c2b680ab11fa)))) (q (q (q (w 0x2f2448f4a018156 0x25625acc5490a1a 0x158a651c5cd1e0e 0x3c0c70d8caf82e2) (w 0x256436a864f0c9a 0x24b45ac8ca31296 0x280650085490156 0x24b428685cb123d)) (q (w 0x163427886c28b97 0x1ffc2e589510bf6 0x255c1a686fb0f5e 0x172e148892d0992) (w 0x38825acc7cb0e29 0x24b42e58549187a 0x172e50080ab11fa 0x172a500c4a50da9))) (q (q (w 0x172e05589430ada 0x24006800b0fb9 0x32ce27682b29947 0x1eb2658c3151961) (w 0x346267dcdbd0a22 0x23e43d18d078746 0x244c54188be8f47 0x34660228cba9a23)) (q (w 0x27c2691c50d1245 0xc4c5a44d358b7e 0x7bc12881d49a77 0x9c436a41ef83e6) (w 0xa5c38c42718db2 0x11a4108806c9a7b 0x35161478d329a83 0x25f62338f5712f9)))))))) (q (q (q (q (q (q (q (w 0x1c42529c58314a5 0x31ec37385970c56 0x2f3c38c84d309aa 0x13563df875f051e) (w 0x1cac2c184690bd1 0x3ac2395c64f041e 0x170c5344c7b88d2 0xe9c1d487ea94d3)) (q (w 0x1cc63d8b389adf 0x1e259cc1151d6a 0x1e639582a9022e 0x1b32395c3a91671) (w 0x7f26b8c6cb1e22 0xa3c38c4d8f9dfa 0x368e1d486d89b27 0x3c7a6f3c0a101ed))) (q (q (w 0x35bc36c4e05881a 0x1eec55a4e0b935a 0x235c72783ad1c9a 0x244c4ad8955129e) (w 0x38862318caa8f77 0x33dc0d88239198d 0x2c7138b38998f 0x388429b4b3980f2)) (q (w 0x125608b8699092a 0x254a3ddc7bb128d 0x1b9a710c9111dc6 0x368c6de4e2f8536) (w 0x1b0271dcb41135a 0x153c6b84a37946e 0xe2e11e838a9c7b 0x2d84724c239036d)))) (q (q (q (w 0x14da725c2a71e1a 0x14141f38e4d98a2 0x2a2a727c4db0a06 0x4d44734a8b85be) (w 0xb7c17388c09caf 0x113c1f28d0c9cc3 0x254c63088d487cb 0x31864a688eb1222)) (q (w 0x34de29b8d370a61 0x13a41594c5198a2 0x39e678a88fa9ccb 0x140c2828cdb1c99) (w 0x106c6284e4d89b6 0x136c28185051c9e 0x30361538c0c98a3 0x37fa727c5f311c9))) (q (q (w 0x141a73ec92107f2 0xa3c5fc4e9781a2 0x3ab61f48b849d4b 0x1a2433f82550509) (w 0x3b0e7bc833c9d83 0x1b2635086c91a05 0x2647aa839d045d 0x2e62681c4db1dd6)) (q (w 0x392c68e8f13036e 0x37cc3518dc7073a 0xa9c2c28211181a 0x141420d84171a06) (w 0x1c3a681c4db0a06 0x1c3e41c8873113a 0xb840d2828f1ef5 0x157a44ec8d71102))))) (q (q (q (q (w 0x2ab46b88377090e 0x11ec7914d718a92 0x1d463d4e4b8ac2 0x3ad40364c7b80e6) (w 0x3b2e63d81151eaa 0x3b4e14782df146d 0x1d47068c1f0ac1 0x20dc19e4c1f82ba)) (q (w 0x14c46bd8d410d3a 0x31ec08a899d1c1a 0x4547258eae9db3 0x8243e6833c9c97) (w 0x34fc4914edd9cee 0x10aa771c9471262 0x100c43082b11c3e 0x160c2348ccd0a8e))) (q (q (w 0x1f3470742b18fca 0x10ae2348ccd1ce6 0x3c3270fce731b51 0x2c4c38b610472) (w 0x14bc7428da90562 0xa3c6804987933a 0x17ac3118ee29a03 0x2d4c77882b09d0b)) (q (w 0x28f2771ce731806 0xac251ece771d0a 0x371c51e86990b0a 0x300c771839f073a) (w 0xac62a38e731b2e 0x28f64a78ebd11d9 0x17226d7c3151b5d 0x1d4456c4e858876)))) (q (q (q (w 0x3b8e2e486ae9d7b 0xc547154ee58876 0x7b40898efa9dcf 0x96c55b833f066e) (w 0x3dd20f6c07300ee 0x39cc7844ef18716 0x1eb428c8ca29dfb 0x251469f89209dff)) (q (w 0x34fc4814f0b925e 0x22f2788c909120a 0x1aca789c9210a32 0x39847524f158632) (w 0x244c47688d706ae 0x3a9673e89471246 0x386289854b01c1 0x2f4278dc23b1ddd))) (q (q (w 0xcdc089811719ee 0x14ca571c2a115c6 0x32ac19587cd0902 0x23b4204889c9e3b) (w 0x2cbc4a389311246 0xf1c73985648813 0xf1e25d86870502 0x12b244ecdf912b5)) (q (w 0x105625b841508ca 0x23b446b8e611dad 0xd042f589471226 0x152436786cb16aa) (w 0x2d5444e44659ca6 0x273418e8e5308ca 0x12b61ab87e688cb 0x24c448988ed117e)))))) (q (q (q (q (q (w 0x392e0ae8e4a9daf 0x394a5caced71729 0x387a78fc4651416 0x3b740884f339cee) (w 0x1d408a865d1db2 0x15d42ea41118762 0x148c66687e48cbb 0x1f92666c463197a)) (q (w 0x2ff43118a0314a6 0x255448988d70ada 0x32f466685eb128e 0x32ac3dd854708c6) (w 0x11941508ae306e6 0x35047574a539e3e 0x35b41d88e7309c6 0x2b8e7098e771e66))) (q (q (w 0x160c24ac4950fc9 0x17a2571cae30b0a 0x270412c87e50b06 0x3abc65e875b0762) (w 0x3c6a12cc54708c6 0x32ac310805b1806 0x96671e8ae304b2 0x1eec2a483730d9d)) (q (w 0x119478f8a5304b2 0x227212cce53143a 0x96469d86c9063a 0x10546e344659ca6) (w 0x1840c98e8b0fca 0x12dc72141938fea 0x11941cf839d1b8e 0xcf220ac2591ca6)))) (q (q (q (w 0xb1467b817b017a 0xc2459a8dbb07aa 0x105415084c506ce 0x350c12c8e531a76) (w 0x9660558e5304b2 0x17ac3118d4f128d 0x1f9475689830bd2 0x39cc2108405181a)) (q (w 0x336c29b8117162e 0x96405584db0a06 0x38947088946858b 0x140c20282c5082b) (w 0x9640558d7109b6 0x1d745118d10858b 0xe3476182d50682 0x3441178b19051e))) (q (q (w 0x2647aa82a9022e 0x30c26d8c0d0fca 0xcfc11a8bfe88cb 0x1b261538f0f066e) (w 0x37cc06b8a690f75 0xdc153869f032a 0x106c20b84650b0e 0x141428188ed058a)) (q (w 0x9640558d7109b6 0x37944c685e4832b 0x119625d8566858b 0x19f46648a810d3d) (w 0x3b42b384bb0cf6 0x39cc29b84211c9a 0x1acc58b8cdb0b7e 0x14142818a1d0d5e))))) (q (q (q (q (w 0x6b401b458789b6 0x14dc655811717a2 0x336c2a3854b1ce6 0xa8426d8503162e) (w 0x21e424a467b8156 0x282c3dd82a10d3e 0xa8434f83e90cf6 0x140c6b88587032a)) (q (w 0x65612c80ab09b6 0x170c50e8d0318a1 0x65424d86af1c9a 0x4e20cac2590156) (w 0x36a209cc03f062e 0x1f9212cc05f0a8e 0x10ac1c58efb1e1a 0xc7aa81131e8e))) (q (q (w 0x1a5412c86970d26 0x10ae2ed8ec287d3 0x984310823d10c2 0x9641f481111e66) (w 0x1a8434b86950d26 0x256a088c1950d46 0x2fac4aa891315fa 0x133c0888b2f051e)) (q (w 0x2e52088c1950d42 0x25f46e38ecb071a 0x125469a8ea4892b 0x21f453e842d1532) (w 0x8243078e0f1306 0x1a54349897d1c3e 0xc740ca86a30d42 0x16f40b5442d8222)))) (q (q (q (w 0x2d94778861e82d7 0x125613c81ed0d02 0x3cdc24a84651b8d 0x1a5c00181150226) (w 0x34d42df86a30d42 0x11941c68ed688cb 0x1a8c69a80430dde 0x4440b586a1085a)) (q (w 0x38b473e4465832a 0x10b40b58465092b 0xc740ca86a30d42 0x9646eb41118222) (w 0x18413e83cc82d7 0xc089816b1b2e 0x1a845b183130d2a 0x261a0b5c111032a))) (q (q (w 0x5ac1cf8dd70562 0x1a5c34a869316c6 0x5ae0ca81110d42 0x1a840b58df91cf9) (w 0xac618e81950d46 0x1a5c34a82591ed9 0x21f41cf8cfa879b 0x25f470f860f079a)) (q (w 0x5ac15889a70812 0x44435186950d26 0x18640c9416b832a 0xcdc08a81130caa) (w 0x1a4c0018f55079a 0x22720c9cd970d2e 0x1a840b58d3b1a86 0x654088831d0d46))))))) (q (q (q (q (q (q (w 0x105462183e88223 0x1a5429b81150d26 0x34d4162849482d7 0x108408a8e4d02d6) (w 0x151c2a58e730a6e 0x1a8c3508b1719b6 0x140c2028505063a 0x5ae08881950d2a)) (q (w 0xac608a81630005 0x82c36481c90f75 0x3d541f489af0caa 0x1a5428282b114ea) (w 0x16c1c5842a8393 0x96470f8e7710c2 0x170c18b8cac858b 0x94c1628c510f76))) (q (q (w 0x1a4c0e48df10eb6 0x105c35186a10d2e 0x14141588a750a06 0x6540b58d150d2a) (w 0x16f407f41c98222 0x1a54282816b0392 0x159a07fc1950222 0x3934135817b0946)) (q (w 0x365c2108337073a 0x2c5c66d85471ce6 0x1a5428282b10d2e 0x29d41ce819282d7) (w 0x5ac68a8d431572 0x140c28282b101fe 0x1a8c35086950222 0x177207fc0ab032a)))) (q (q (q (w 0x541ab826f0382 0x243d587e90442 0x223c7138d6f001a 0x4461d483a7071a) (w 0x1fa46de84ad0f59 0xe9c1c6888f1ade 0xc3c359416b8752 0x12a425280e08327)) (q (w 0x38636a83a902d6 0x36f400a85fb1a7d 0x3400487ab0fd2 0xea41d38ca31c4e) (w 0x2cbc55386c4832b 0x2bfc46741c99c4a 0x9ae3ec8805156a 0x3bbc0cc81af154a))) (q (q (w 0x152c73985c70146 0x3c4478585390a8e 0x12945978e250a26 0x3840ca864d0952) (w 0xea464787831dca 0x35c436a86230db2 0x1fa2051c0ff0156 0x3400487ab053e)) (q (w 0x296471d8ca31c4e 0xe9c3c180a3135a 0x1b5431186d90752 0x28e07f80ab1ae2) (w 0x542b685fb17f9 0x243d587e90442 0xe9c7138d6f001a 0x3c422540e18752))))) (q (q (q (q (w 0x18642a5820302fa 0x12dc326855f0ace 0x1acc2e185bd01c2 0x323c6b880a30d5e) (w 0xea436a89b30c46 0x28e07f80ab0db2 0x202437c82df1b9d 0x3c4429c81670ffa)) (q (w 0x1294712852f0ace 0x1e0c0ca864d0952 0x2ac36c838d191e 0x1a8434a86d50c46) (w 0x3fc0518b01099e 0x44409c816a832b 0xea41d38a750012 0x7261ab81c88223))) (q (q (w 0x224c462839b1219 0x6640e4890910be 0x3cdc09c8289047e 0x45c19980a10656) (w 0x186429b85391ce6 0x1934254855f0ace 0x1e0c0ca8111096e 0x1b6436a83a7191e)) (q (w 0x1a8434a80ab063a 0x28c58086a3099e 0x2cc411040a181fe 0xa3c16f8d350be6) (w 0x243d5816b0fc6 0x29641ab8e27001a 0x2c040508e0b135a 0x28c35084cf0d46)))) (q (q (q (w 0x2ac64783a70752 0x28e07f87830db2 0x2ae21480350b55 0x3fe2d484ab0b55) (w 0x44625484a70b4d 0x16e421489bd0155 0x16ac55b85a68157 0x2e5c0c88ec68273)) (q (w 0x3b1c2d6416b8b5e 0x6562d481cf0322 0x2e5a0e7c65b143d 0x192c00542899b9a) (w 0x97c32d429f9406 0xa2212fc5ab0b4e 0x1bcc006800b006e 0x22fa144cf551d96))) (q (q (w 0xb1649182b18a32 0x140a199cbe11235 0x16044d7438b9ba6 0x3bec71443cd8afe) (w 0x1026213850287d3 0x1056006800b135d 0x254c46a8ebb11d5 0x10ae15089b88843)) (q (w 0x35fa216c42312dd 0xf9c01b4465883a 0x14bc29881150272 0xd401b85aa895b) (w 0x144e130865a806b 0x4e44e389b30b51 0x138427180348b0f 0x13842718eb88b8f)))))) (q (q (q (q (q (w 0xf861f0877c8bb7 0xcf22eec4a7143d 0x19244e04205840a 0x2c0c494462188ce) (w 0x1745c946559192 0x45c1f0899c8cf7 0x19f63508d7087c3 0x17ec5ad8c170ff9)) (q (w 0x29ec37789551226 0x1b1626781b903a2 0x2dac14782df080d 0x1b264a988d51222) (w 0x244c46b85fb1921 0x1b2636486ef92aa 0x1b142d5842914f6 0x30434f8341099e))) (q (q (w 0x5741548c030a72 0x35ec117838d02c6 0x1cc63d8ecb00da 0x171c2158e1f00b6) (w 0x2182117c0a30cfa 0xd4234800d0c96 0x8ba362c5871eaa 0x3b2c0b1839f1486)) (q (w 0x28c2e382590d8a 0xf64765422f8cfa 0x219423488608d8b 0x2dec02a80148efb) (w 0x1fa43f5800d0442 0x1df4311864b111e 0x243e686f28f77 0x3bfa3fac99d1806)))) (q (q (q (w 0x1eec3258dc51b5e 0x1b143fa80bf0efa 0x387c215808900b6 0x16dc2dc867d04b2) (w 0x1fb212cc0a3045e 0x138427184db0926 0x28c11785b704b2 0xa2411d8e28845f)) (q (w 0x72c36442599d96 0xcf41a08239032e 0xe342c3839f022a 0x10ac6fd84cf04b2) (w 0xa9c33e80a31c3e 0xa7a12cc22f0422 0x3b5c78942899d96 0x307c40780f2853f))) (q (q (w 0x28c0558045053e 0x2ae0ae8163071a 0x101a14fca7b1729 0x23ac4888b6b051e) (w 0x23b2203c95311aa 0x101e20384938dde 0x2ac35a82dd053e 0x58c1c68013001e)) (q (w 0xa7e051858702ba 0xa7c78e85231955 0xe7c08a833d0682 0x96434a84db0b0e) (w 0x8bc1448211054e 0x1bca12cc0a30cfa 0x5740058e290476 0x16dc1448e1f1b16))))) (q (q (q (q (w 0x3c741b7818e853f 0x20dc2d280ab032e 0x3c08a839f067a 0xa2410882a70026) (w 0x136c2db85b90cfa 0x28c1178259053e 0x2c3258b968157 0xa7c26d84290156)) (q (w 0x3c00982590b6e 0x231a055c0a3045e 0x1434147891b186a 0x63e4aa88330992) (w 0x20143d981d31dbd 0x9664ad86c1045f 0x18640d9823f0682 0x10ac12881cd1c4a))) (q (q (w 0xc5c02142898402 0x63c12a81ed03d6 0xcbc77d869f099e 0x16a431180730856) (w 0x10ec4e640438146 0xcdc11f86970366 0x152c2e3842b0086 0x16a412a8e730402)) (q (w 0x10e33e86190146 0x3a2c6cb8dad0365 0x161c14486190086 0x39cc758853700e6) (w 0xf9c20c85390a8e 0xf846e98037095a 0x28c2e3825f0856 0x962021c0ab0cfa)))) (q (q (q (w 0x38942dc855f0a72 0x19ec04483410156 0x28c2db867d0856 0x3b0c0ae8e58831f) (w 0x379c79b42598006 0x1ab46c582591652 0x16e402280ab0d3e 0x63c051842b0b6e)) (q (w 0x804353833a84b3 0x14c41f38e73039e 0x6cc33e86190a6e 0xf8475c85b90856) (w 0x8fc1f38ece839f 0x1af211fcf090a5e 0x396411f8539045e 0x256c0e78115066a))) (q (q (w 0x38942db818f04b2 0x16e421581b30c32 0x2ac1f08eb90086 0x73a0c7c67d0146) (w 0x3a2c1b48e59022a 0x3ae41c5818f1dfa 0x16e421583e10366 0x2ac05180430c32)) (q (w 0x2ac05185db0cfa 0x152c08a83e88087 0x19ec236852f0a6e 0x2d9c0db418f8026) (w 0x161c19b818f0472 0x38a4153842b0cfa 0x34dc08a800b0416 0xbd4199418f8026))))))))) (q (q (q (q (q (q (q (q (w 0x73e40287b30367 0x157c29c895b0d7a 0x16dc0db805f0112 0x38a40cc818f0b72) (w 0x10ac7128d37022a 0x4c33e80ab0146 0x7940f6418f8086 0x196c12a8b990a26)) (q (w 0x6de15381cb0e16 0x196c0ca838d080d 0x6dc7248e2900e6 0x6561a082dd054e) (w 0x38a4643847d08a5 0xaec64a8547097a 0x19f40ca8cab06e2 0x97c21486b5001e))) (q (q (w 0x136c02180130156 0x6560c786950146 0x16a40dbc513066d 0x796153818b031a) (w 0x196c19e81910b51 0x7947148073022a 0xa9c05580a3032a 0x73c35f41958086)) (q (w 0x2ac712819912b6 0x28c0ca85b70cfa 0x151c72541cf8682 0xe344ad84931956) (w 0x38a4039865b02d6 0xa9c0078341039e 0x10a4055867d0b72 0x4c05181950b6e)))) (q (q (q (w 0x73e0c784db0086 0x62c0c681b70b5d 0x2aac19e418b854e 0x38a403981150cb6) (w 0x16dc21481cf0316 0x4c05580a3032a 0x63c26d8043054e 0xe7c32d816a832b)) (q (w 0xa9c009800f00e6 0x2cd4724818a82d7 0x10a40b5800b1c52 0x6544fd86af0b6e) (w 0x4c0c7869509b6 0x10e05180ab0086 0x2ae104860f0bc5 0x18d40558a171c3d))) (q (q (w 0x34d45ca416b8b62 0x16ac0c5c38d03a2 0x1abc08a83e70006 0x1a04320800d1d62) (w 0x19f421582350f9a 0x12b401a8efd0716 0x16c42e3816b07c2 0xce2001c0a30086)) (q (w 0x190408a83290316 0x10ac2d381390b56 0x5ac1f0838b0cfa 0x28c02185b10b8e) (w 0xca419b41398006 0x16c403982010b0e 0x3ac41f381388317 0xd477e80030316))))) (q (q (q (q (w 0x16c40b585c707c2 0x592001c0a30086 0x62c006839f14ca 0x151c0018d970502) (w 0xf8401a84ad1dfa 0x10c0b585b10b8e 0x285c69b40038146 0x4c538800b022a)) (q (w 0x10c2d8816b0006 0x39cc29740038146 0x119c32485c51c82 0xfc4e640438c42) (w 0x1af209cc40308a2 0x4e46308e251dc2 0x169c1f88623094a 0x1c41c5842307de))) (q (q (w 0x14dc29c8547022e 0x10ac02181110a5e 0x19f405180031c82 0xfe40d288c68273) (w 0x20143d98edf0366 0x14e4712895b0d7a 0x19f4267899d02cb 0x5ae05185b70b72)) (q (w 0x3ae40b58b5f0d3d 0x4e430c8203085a 0x390421580430cfa 0x10209cc0a30006) (w 0x5ae41a84511a76 0xfbc2d384a50806 0x151c08b80710846 0x28c088852f0a6e)))) (q (q (q (w 0x12a42ee418b9c82 0x10b475c81170a6e 0x4e40c586190406 0x10c03b867d1c82) (w 0x119209cc0a30006 0x10bc729818b896e 0x4e400981110a5e 0x44605180030812)) (q (w 0x133c215804302c9 0x19f409c82a71bf6 0x28c08885b90b6e 0x12842af40438006) (w 0x10e00180430a5e 0x34342b080f10081 0x394c20e84b70d6a 0x6441d8833f0a5a))) (q (q (w 0x1dc03a80ff0396 0xa9c00980a30006 0x10c26d86950272 0x16dc26d8e5281ff) (w 0x3fe051804301fe 0x16dc0228ee70589 0x136c07f89fb142e 0xc03a80430d2a)) (q (w 0x8dc79740438146 0x18fc25d86870cfe 0x28c00180430b62 0x1c41d88f548007) (w 0x16042bf807500ee 0x1f92021c0a30006 0x15fc34c804307c2 0x28c001857d0b02)))))) (q (q (q (q (q (w 0x41c06080a68087 0x10bc262818b008a 0x45c4ce8cc70a96 0x28c03a840900e2) (w 0x16b42db852a814f 0x1bc0368dbd0cb6 0x27ec05383e1079a 0x1a6c34c86930086)) (q (w 0xc2be85810afe 0xc3498a290146 0x96c2d440038146 0x30c4491404384ae) (w 0x95412885a8814f 0x3fe538800a8183 0x2401a86930d5d 0x28bc1d38e27001a))) (q (q (w 0xd600186d90146 0x2ad4083cc5f1861 0x16e42db82211946 0x1f8c00a85ef006a) (w 0x35bc3f4800d0012 0x19f41d386231c4e 0x2c6c36c86d5145e 0x35da01ac0030146)) (q (w 0xc3c42a4111874e 0xd464780028273 0x26b431e85ac806b 0x28c01a85b11682) (w 0xd60018da30006 0x1aba0b2c64b1755 0x3aa447b418b8b86 0x4c1f68b0a831f)))) (q (q (q (w 0x58429b8d370022 0x17ec56841958756 0xeac4e38d0a8367 0x2c426a41b79c72) (w 0x240068014839f 0x24006803083cb 0x80e1ab8ed283db 0x82e4a585f312ad)) (q (w 0x8be4a984131299 0x8bc71b89b70f81 0x30ea117c9f50f8e 0x6bc0f94235875e) (w 0x8c6af423984fe 0x26d471b4023869e 0x1b408c423f8ba6 0x34da08cc05d08c2))) (q (q (w 0x3592128c4a707ce 0x257c474425585ca 0x1f346c6425788e2 0x96e66188fe84b3) (w 0x222a12fc03f1971 0x255a13fc88d185e 0x94429b42899dee 0xa7e0b186dc84a3)) (q (w 0x8d636782350d95 0xaee1fa87a705e9 0x5962be85b902c9 0x1c0a194c5bb0899) (w 0x30c4478432f868a 0xcd661889028667 0x27d43b383490495 0xcee1fc891e8497))))) (q (q (q (q (w 0xfc411084af0651 0x17b45ae8c4118ce 0x7b417587e3002a 0x1fac4e1800d0016) (w 0x7b632886231e06 0x7961d48e2703c9 0x23e2194c3351215 0x7145a243358666)) (q (w 0x9b42f88668867f 0xd163c3873284db 0x8521a7c30b0585 0x6440e84215845a) (w 0x8b6316833e8323 0x142a19fc0090829 0x136c0b1816104a2 0xa441a1832086d3))) (q (q (w 0xdc655a88c28643 0x34a4004811908d9 0x2f4208cc0091a6e 0x15bc64241438286) (w 0xf364028eb68717 0x27d42a68dc116d1 0xf862f78a330fe2 0x290a1f4ce6711b1)) (q (w 0x194c36a43ed8186 0x100e73686d887df 0xbac3f18ccb0fb9 0x2674713800d03da) (w 0x368c6478d6f03ca 0x1b642a486d50806 0x3c8a0f2cb0f145e 0x58470686951362)))) (q (q (q (w 0x7b636c85491aea 0x20bc29989b107d5 0x7940048aa1155a 0x152436a8403145e) (w 0xcac55641e583da 0x12a429785330d2a 0xcae36c85490daa 0xfae0f68403087e)) (q (w 0xfac78389ad087d 0x7960f6840303ca 0x142c74c84a914e9 0x1b640f689b303ca) (w 0x38cc20186d50a92 0x1b641b48e7a83cb 0x1e6458f41e583ca 0x1aac4fb879887d7))) (q (q (w 0x180464e440798ce 0x231418188ac882b 0x14e46ce86d48607 0xa1c3f889f515fe) (w 0x3a4a211cda3087e 0x3c82211c423191e 0x108c6d1843f135a 0x108e72f840303ca)) (q (w 0x108c214ce7b0db1 0x48c49544239b46 0x143c416889711e6 0x79421186d50c7a) (w 0x113632c86d4885b 0x59c28b89ed1229 0x11861758777077a 0x118461284c70495))))))) (q (q (q (q (q (q (w 0x249c1a48297071e 0x10b4226850f11e6 0x92e0f284230806 0x143c6de895d1209) (w 0x92e201824b085b 0x466006800b0231 0x11364558d0111b1 0xcfa125c24b1cbd)) (q (w 0x92c26d86d906d2 0x4c42b2424b8806 0x129425480750a66 0x190c1e386da8263) (w 0x6bc3b88984878f 0x232413287bf05ba 0x36fc59d8805080e 0xf845b48e73086e))) (q (q (w 0x24ac78281310bde 0x24141a489ad0daa 0x20b4029849103ca 0x143c493842311e6) (w 0x23220f2c24b145e 0x1d4782883b1472 0x92c51789270aea 0x7941e3850f03ca)) (q (w 0x108c1258a2f00a6 0x6fc36a40539cbe 0x14e211824b00a6 0xd242f7838b0d7d) (w 0x257431e890f12a2 0x7b44ab894b0daa 0x3c0c6d188fd052e 0x14c49684c90806)))) (q (q (q (w 0x254407d8e8c837f 0x15d438c880512ae 0x13244a581bf1286 0x23f414b81ed125a) (w 0x14c2018f031b46 0x5c44f68c2c81f7 0x30943ae88b11176 0x13244a581bf1286)) (q (w 0x368c47e8297125a 0x3ec02984031e06 0x188c56588d283cb 0x1d2c0b9848f1492) (w 0x1ef407d81e5121e 0x172c2ba8c2511d2 0x24b426481bf1286 0x368c47e82971296))) (q (q (w 0x3ee02984031e06 0x3c0c07d83690db1 0x271207dc0530806 0x6fe2f78a930576) (w 0x1c040bf87430431 0x1e641ac8e410cda 0x19745b48ccf107e 0x20142a28543149e)) (q (w 0x34cc3de87d70f92 0x17bc2488c250e32 0x79631285750992 0x1f6432e82191d29) (w 0x2b6c3de87bf0f8e 0x1b7c20686250bde 0x33541ac87010e86 0x363a0f6cb69082a))))) (q (q (q (q (w 0x1efc70286310c06 0x1f2c32e87db100a 0x92e2f78625100e 0xaee517832b1e0d) (w 0x228443d884103d9 0x28bc18e892d1286 0xaec029894b12ae 0x21ec12580fb0cc2)) (q (w 0x79414c829b063a 0x255c517892d1286 0x252c07d86610576 0x79602988411142) (w 0x14c0f28c8f121d 0x14e409886d483cb 0x79447e82971a66 0x255c2f789430aea))) (q (q (w 0x28bc4a586610576 0x14c49684c901f6 0x4c607d80750852 0x25420f2cc251acd) (w 0x3ec0298131135a 0xdc285843e80a7 0x1cac0068a750012 0x1d1a03cc0791672)) (q (w 0xc8c19281870126 0x8c59b8a9719b2 0x1d9c7508349071e 0x1be43f789790fe2) (w 0x8e17586ab0ff2 0x3a4c01182971d41 0xa2a011c5cd1c66 0xd8c3684093801a)))) (q (q (q (w 0x3c0470640fb8a9e 0x4c62a486d51aea 0x100c36c80fb0756 0x372a0f6c3b50a92) (w 0x1a546958c390bb2 0x240f687eb101a 0x100c36c80fb0262 0x8a07dc6d50a92)) (q (w 0x3ec03c83b50a3e 0xcfc0b18a4283db 0x92e26d86d90806 0x7b40118d070859) (w 0x147c03c80fb0496 0x21d4340402380a6 0x296479040798c1e 0x346c02980230496))) (q (q (w 0x17ec121402380a6 0x2544450887b1082 0x25443118ae51286 0x22ea07dc1470692) (w 0x3ec4ab414785d2 0x3c0c1d4813111fa 0x1b64487864f0c6e 0x92c49682710daa)) (q (w 0x346c01180531636 0x22c4634402380a6 0x1f543b18c31156a 0x3b5460c86910f5e) (w 0x13244a9894d1c4a 0x244447f8297125e 0x2c6c06a8b0f0f06 0x28c01a86d50c46)))))) (q (q (q (q (q (w 0x317c19940538046 0x23ec2dc85b71e52 0x27a41ab83e881f7 0x1f5c22a8371047e) (w 0x3ec4778d4d0a6e 0x2c6c47c88fb0bde 0x2ebc0518b0f0c46 0x285c01180350daa)) (q (w 0x23e447d85ef01f6 0x2c3c36a86231636 0x3ee01180a3006a 0xca42098dbf119d) (w 0x201440387b30f96 0x14c422a85391d36 0x16e471285b70a6e 0x35458786d50c46))) (q (q (w 0x8c0518b1b006a 0x231c3d98c308263 0x333c6df8805119e 0x8fe2b78c6a83db) (w 0x131c0f6890b1206 0x16e471285b70262 0xfbc641805301f6 0x2c3c36a86230db2)) (q (w 0x28c58d803501aa 0x8fc48e41318046 0x389409889491c12 0x35458787830b6e) (w 0x320c02980fb1636 0x1b6401a80a307de 0x2c6416940538046 0x27c469c8195099e)))) (q (q (q (w 0x6e40e8875d13d2 0x15fc22a85ab045e 0x34dc29b82510026 0x188c1c68a2f161e) (w 0x1b641f78c830daa 0x28c58d80d500a6 0x8c50b8023006a 0x16dc77f405380a6)) (q (w 0x2a8434c85ab0936 0x257453b8119156e 0x28bc1f78b1b006a 0x14c01186d50146) (w 0x5340a582d48047 0x193432383fe80a7 0x9bc37883ba81ab 0xfb459140fb86ae))) (q (q (w 0xd0c541875112f2 0x244c45f80031202 0x3b4a08cc8ed051e 0x2ccc4ad83570a76) (w 0x2cc1898913127a 0xc344768317117e 0x1f9c08c89308263 0xc5c45f89010686)) (q (w 0x3a44489830d11da 0x46618981310006 0x64c45f41318d6e 0x248c28b851912b2) (w 0x154454d414d8d4a 0x1a943668ce7032b 0x7b6265893c83a3 0x15a2117c4a50acd))))) (q (q (q (q (w 0x18211fc6cb090e 0x5d424183791bc2 0xfc5bf8451089e 0x271c1e541758622) (w 0x1dc039827703e2 0x90c0ea81f08487 0x73413b81f08487 0xde46ad806083e3)) (q (w 0x114422784830497 0x1b45bf84190176 0x354c067816302de 0x33e2dd8311007e) (w 0x12941f28a2d01b5 0x10740ba84510172 0x16ec0f880cf14ea 0x90a067c311007e))) (q (q (w 0xff41bc806104fa 0x106c68641758132 0x6ac531800b01b6 0x105c06d41f18026) (w 0x7c404c8175089e 0xfc05c80bb01ce 0x2dfa06dc0cf0622 0x36e18880db02f6)) (q (w 0x7bc0d784bd00c1 0x2ec03a80d31972 0x5bc5bf803f019e 0x343a073c0db0622) (w 0x1d406980e70026 0x33e067803f01b6 0x12f4225842f0ac1 0x132c264892481b7)))) (q (q (q (w 0x92c00980da81cf 0x12f422540db82c6 0x92c06d809907fa 0x1104607409982c6) (w 0x5bc5bf80bb0132 0x2660678311007e 0x38aa002c0230009 0x266188803f0132)) (q (w 0x12d41bc8d150585 0x7a453a841b0896 0x36e40e80330356 0x2640bac4dd169d) (w 0x36c2218c0e83d3 0x344188803f03d2 0x295c067809901a6 0x33e2bd87a08133))) (q (q (w 0x1b3436583751331 0x34120f4c6a101b7 0x19a4674821f03b2 0xf5c20841ef9392) (w 0x92e3aa8d008487 0x9460d285fb18b5 0xd0c4ad8c4f1201 0x34d4158427186ae)) (q (w 0x15b44e581a511ae 0x31644e542778f66 0x34d446b82f3034a 0xa2e3aa87b30562) (w 0xd5c13886a112b5 0x184c4cc42718516 0x253c0f4828b8d9e 0x1a8413889551862)))))))) (q (q (q (q (q (q (w 0xd5c1a1895b1202 0x145c4ac87b30682 0x244c69088d68577 0xba6350849b0876) (w 0x2f2c46b85b90261 0x255437085fb128e 0x20d2194c43103a6 0x9dc48989470b62)) (q (w 0x9c628c88bf04e2 0xba424d82bb1225 0x146445f87550d42 0x9dc194895a84ef) (w 0x3372138c7b304e2 0x145c4ac42778bfa 0xa9c102427184e2 0xd0c5eb8a88840b))) (q (q (w 0x30453742bb851e 0xba65f48ba08183 0x2482194c53b1221 0x17cc49a432b87f2) (w 0x2d5c4ad43339276 0xcdc0b0875a867f 0x8c0734363867a 0x16c457b436997d6)) (q (w 0xe2e01a893c86e3 0xc8a197c347065d 0x1a8c35841f983f2 0x1af44b28bca868f) (w 0x226401188a4878f 0x116431785d287af 0xf9609e817c87c3 0x370a1f4c55f0ace)))) (q (q (q (w 0xfb65f38bf301a6 0x2ec21f7cd81173d 0xca203c41f184e 0xce06980d101fe) (w 0x34c06881f1006d 0x25c2068c03f0616 0x3fe20f8d0d07c6 0x7c626985790f41)) (q (w 0xf8e02d82091801 0x242878eeb1b79 0x1046781800b001a 0x3baa20ac6950d65) (w 0x108e00680090016 0x328a214c5bd18e9 0xc401b850d1a1a 0x3400484231b7a))) (q (q (w 0x2f1439d442d8016 0x6940e0856d03b6 0x9bc21685b70f56 0x1fac4478221051e) (w 0xb7418a830f062e 0x10a400a85110f5a 0x108c6de850d1946 0x3401880370822)) (q (w 0xb2a00ac00b0012 0x14443d68015144e 0x2401884231b7a 0x26208800b001a) (w 0xa2a005c29113f9 0x1704228400d9086 0x3406d40158986 0x1b2c0ca86cc801b))))) (q (q (q (q (w 0xde1c18b728063 0x88668d895d0011 0x36645a8428b9a0e 0x108e01f8cee8597) (w 0xb2e15083730595 0x1c4037806d0011 0x5040c6882080db 0x209c11880610286)) (q (w 0x1a84367848d0542 0x2082037c37316e6 0xdea038c05b0282 0x299c0308b6f0136) (w 0x1234150800f00e2 0xdcc5b986a10d9e 0x1c401a806e80e3 0x1c603b83b080df))) (q (q (w 0x23c20a1ce390db1 0x154c533442d8a32 0x19941e044378d9e 0x22845aa8894887f) (w 0x362a220c8871116 0x346c00444438e62 0x11861888a0688ab 0x1196015802d19d5)) (q (w 0x34ca068c41701a1 0xf942af446d8996 0x5601f801487cb 0x274a115c22b010d) (w 0x2c6c45a44718afa 0x11f62b7856d116e 0x2c7a241c57d1895 0x18fc004448f88ea)))) (q (q (q (w 0x14ec49c44938c82 0x12b629d893c894f 0x12d66cb839f07a1 0x1834341847b08e1) (w 0x256a238c63500ba 0x17642d344d38d7a 0x138c270806c89ab 0x22ec28c891e89c3)) (q (w 0x142e17888be89c7 0x3d2271cdd109c5 0xe7c00440f582c6 0x148e32580088a27) (w 0x1352295c39f066d 0x13562be84811af2 0x14b670d841f09c5 0x14ce34a869d1315))) (q (q (w 0x153e70d852d0a05 0x3dc436584870c39 0x1022bcc9990abe 0x161e68685ab0396) (w 0xa7e2d2829f01ad 0x36e40b1c1630db1 0x161c14fc29f0b5e 0x1b434c8a1b12b2)) (q (w 0x286a2d2c4df09ba 0x137c0368587053e 0x386c2a7869909ba 0x319a14fc4e30a5a) (w 0xa7c76445878bda 0x14b4271854f0b4a 0xe8c004429f9c36 0x15dc5de452d874a)))))) (q (q (q (q (q (w 0x15de1088f7e8a9f 0x222d2c5b90d5d 0x1b642d5c3a9074e 0x315437345ad945e) (w 0x171e1d786cc8b8b 0x32922e5c47f1af1 0x5841d845d9862e 0x7ba0b0c33d066e)) (q (w 0x2cca0f7cc790bfe 0x137403643b18b86 0x120423545db89be 0x137426d85e30bd2) (w 0x19245c844818d32 0x178c25485e68bbb 0xaaa2f3c6990953 0x9c449142ab8f9a))) (q (q (w 0xa5c6368ba08bd3 0x180e150833c8be3 0x1c2310c5db0a09 0x3d44333407180ea) (w 0x18ec004462f8c56 0xaa4036463b8c72 0xf5412980868553 0x28bc2214087879e)) (q (w 0x2ec436c84030b5a 0x18fe01c844a8887 0xa8e15182a500d9 0x742152ca030bb5) (w 0x19067b884370f9a 0x355a1c2c3850b8d 0x233a1bfc99906fe 0x20c4bf45c78be6)))) (q (q (q (w 0x17409e8a408107 0x168c284405d9b16 0x2a943ec465b8daa 0x26c09982ca8ccb) (w 0xa841b98267067a 0x264c15988c08597 0x63a33dcd39031e 0x63e69c87551826)) (q (w 0x19f6480829111d9 0x28a353c3a507a1 0x2462356cb330b62 0x23c446389030016) (w 0x2c49346c591ba 0x23cc46f89051192 0x235c00589468d93 0x1bbe47689011226))) (q (q (w 0x1b242de850d0d89 0x16fc2d886ad01ce 0x39e3508c4f1666 0x37ac21ac43513b9) (w 0x15b40e08a95034a 0x26844ff875d1442 0x16fc46b86ad8ec2 0x77a364c3c31666)) (q (w 0x2a540d282e1086a 0x28842b688c50382 0x1d844d089ff0eba 0x1bc60d289ca886b) (w 0xf0c49186c90869 0x2ccc2df85bd01ce 0x10d607383c311da 0x236c5a18c4f11b1))))) (q (q (q (w 0x1a8459985bf1182 0x2d0c0e98ebe8d93 0xf0c2de86b911ae 0x10d459985bf01ce) (w 0xba41fc812a8de7 0x224c46281c105c2 0x10d436486f310be 0x39c1e189230d72)) (q (w 0x251c59985bf0b7a 0x2ccc2d880e70786 0xba64d6800881cf 0x39a1e1c63b0d09) (w 0xe3c2f840e797e2 0xba44ae80e6886b 0x1e72342c0e70a2a 0x2fb407346c98aa2))) (q (q (w 0x2ccc2de8685058a 0x1a1622c8d9481cf 0x79e0f38b1911b5 0x1b6436a8ce31bb1) (w 0x137e26f869512ba 0x1a5478a86950b49 0x193c00445a589be 0x834240464f8c9a)) (w 0x38e475146f38bb6 0x1b642018d871a5a 0x169626e84df0b4a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725355524),(1,139654688628923),(2,136355080093915),(3,27985199123),(4,13825851550),(5,3800398610091699773481),(6,139104597401787),(10,1085478024403820697),(11,11806208974138999431207),(16,2545889393294543290374),(17,2089179),(18,176480005750844),(19,11806208975238511042597),(24,139104597409973),(25,596757225156455090229926371479),(26,16711901371),(27,139104060088493),(29,89464679944441726964629529),(30,145140366901257),(32,11275534473),(33,1044962122311000235),(34,13423149193),(41,1396146674166145055),(42,37783101322573157069398057),(43,792374714829109685930913316909),(44,134702993670196),(46,131955221397661),(48,13691617436),(53,14942214005766452543494),(54,13020446866),(55,139104932552885),(56,139651869835455),(60,8892402629447505428653),(65,626471413245797014233324781721),(66,1139544862318100641),(67,72542670466868098928804000),(68,1080978823360118984),(73,1080977171944816752),(74,1116991671687913513),(75,126033542186047456325828627),(76,905329640121639065),(80,136905305669851),(81,16711991515),(82,9335047916675610927277),(83,1603421118743322731),(85,8892402629447102455981),(88,1914091971288031279),(94,10403119253),(95,98966516703378),(96,8892375605650315149487),(98,6288116494234483329109414275072041),(102,10256777031044749778962),(103,1878059873988919331),(104,574469165407708167345565540503),(106,9408915967108852539586),(107,86871620378770),(108,1080978823360110792),(109,139104597409979),(112,42374254127145053362289412395586879598),(113,1085498367919587535),(115,16980582641),(119,114361625682069),(122,7047484986460086673556),(125,309519165370242859625922076713),(127,8560329699926145015944),(129,4828646271991684370489627065632068869174640644),(131,202867479502921),(136,140203236221103),(140,1144051210120536233),(145,37783396483965495401381892),(147,11806208975238511067165),(148,96717496956335008839499805),(149,307040262091647816818927730694),(152,139654688735401),(154,1053941276435390516),(156,9187577554023518478489),(157,911181903994965917928767979572),(161,140201625649338),(163,1116976278525190201),(166,139654956908725),(167,1270064574820999191),(170,1148521271623303343),(173,1715925339601330229),(176,76773873942032803291316394),(177,17114062999),(178,1121525515335098537),(180,195717969240100),(181,9187523498183606452417),(182,1297054836503805975),(186,14430052547),(190,864779649745649816),(196,1342132618984276011),(197,136905573867689),(199,127247928881507022149058642),(200,95668988608679),(201,136905573703833),(202,139103053521077),(208,11363487112521276825641),(212,10773132750418941878306),(216,94569275629730),(217,563012083210911804),(218,70124486750212318741995656),(219,574462213715251956607731613832),(223,7220847338065918208001973361442822),(227,10847144907794660253730),(228,5111761502069724442096907336458276),(231,38825831702291975976494805207809064401867657756676),(232,139104932954293),(233,17047289925),(234,126455515504802),(242,32342566073299772654370854),(243,105565197107257),(244,139104932954299),(246,17047437395),(247,500954797045618510128357145979593173368836),(248,1878059874324602930),(252,94904624722236330264117295),(257,563000535318700052),(258,846779545894019226),(259,1062978718233108643),(261,1135043461243666541),(262,1058459173606678686),(265,71939794188730202393526444),(266,1053937981793280162),(268,1342104578082299938),(269,1342130966160039973),(270,1062978718233223331),(272,140203504705710),(275,107605761603952953134563373),(276,15680214383551335211049),(277,1080961229026320552),(278,196820165517359),(279,16040714400),(281,17114521810),(282,626471413208890030131168886964),(284,72846340749793457857699976),(287,1139544860908953760),(289,12027664488512367419461),(290,59152836567704570843141095777907113990),(292,10920765256401179451430),(293,231451224612889),(296,127244054709397895025958953),(298,98966248038457),(299,136352328220729),(300,73753219748578353382531220),(301,76169189333477698096889914),(302,126456656355490),(303,574473699359187614264108327065),(305,131955422748872),(307,1139513522209980564),(308,4612194981814492168239),(309,8519191440251583754826589336731713),(310,13577312605488443564077),(312,231464243896373),(313,11216124826914795126824),(315,14315182367881767813124),(319,1333164457022914577),(322,864788446912544936),(323,25233924161),(324,623996741834759925533552607300),(325,17114685633),(329,231452701007907),(335,16644890776),(337,13020602547),(338,8781708643209840148667),(340,106665178718370),(341,1085498917742157984),(343,968380583385440407),(344,17046896713),(349,2398342472750139179028),(351,905323042246467737),(352,846777897163456660),(354,17047290008),(357,9335034388832285180068),(372,140203907203230),(378,195721459228708),(385,7084306412612870471737),(400,94903075195733588503248922),(404,1135012665455501376),(405,138551887888453),(406,31132348864501445294366740),(407,118779765975004035110010884),(408,11363757365882918445097),(409,1135035763588440154),(410,13135135732757651398714),(413,136352864600133),(415,139654890078317),(418,2679077),(419,1121528813870055605),(421,11363613216609780801565),(423,73751411787513494880157849),(426,11363487114170745634845),(430,208915598319661),(431,208915598319645),(432,860288694569083016),(433,76775607953990680858476714),(434,2515206976177037316018260806860804),(436,1753171),(440,136905372786869),(443,139101912670395),(444,112163139592373),(445,1139510223473844372),(447,9335137990316217794720),(450,9335151511563211808925),(452,37782916629923850497703956),(453,139654688366682),(459,14462598669197799194630),(461,309519165776039699101331357702),(470,1144042955796766823),(471,131957302050973),(472,139104932667561),(473,139651869827258),(481,8892393622246639665310),(482,114362162864313),(483,4612172457769242632233),(486,15495828033999032819765),(491,737297),(492,13960208543),(493,563009331411771418),(494,30830375736082308503060484),(496,109411771653785653128945743),(497,9335124487216131694765),(498,936854286415151256),(500,114362095485080),(501,63145794036036813738244070229735186436),(502,72846304045475188969119897),(503,4612172442925231702064),(507,1603350193397932105),(511,1035941177416278210),(512,13691822274),(513,2089135),(515,136904701567177),(516,127008023134415),(520,136353267695774),(521,1630365194897940554),(522,16711835832),(528,76171181883617318817062994),(529,9187415407943923081369),(532,1121528811856904328),(533,1121520566123585717),(534,109963645501465),(535,14832672962),(537,563006582632587305),(538,3615931169354604281894),(539,139104597401788),(541,136905573605529),(543,792315781392715601670683688992),(544,540471540387610641),(545,9408961008055613186240),(546,13960257730),(550,11364032117902022246458),(554,140203504550046),(558,1486237360290619461),(560,8892199942721033732249),(562,170428060835847),(566,4612172461069388439602),(568,8892389116999288594608),(574,140197933899800),(576,8781708643209840279722),(577,1085496718383702182),(583,111225344855146434646253609),(585,132507192058014),(586,5152356031837970969896354770649146),(587,1657386792527847503),(589,136905573802137),(591,64987548177061670326337688),(595,1117012562744901725),(596,1062978719843999914),(598,139652607483997),(601,1513254010252525640),(602,7527140879617729233055),(610,1121502422638174372),(615,16712114228),(617,1711507513289834588),(618,8744815164409612288203),(619,14647124667723489001476),(623,1148554808607269057),(624,14698569890),(625,16644636824),(631,1121523862712033332),(635,139654083879021),(645,139648178266169),(649,927847638929727662),(650,140203907358895),(654,139651399491609),(657,1076489519061647518),(660,1558314196654440474),(661,7121289991998116544671),(662,140201558548671),(665,950360688592978072),(678,14020390286112150356027),(679,1878057675569782834),(699,1058449279075770522),(700,1139544862250934444),(707,4464621033075925188664),(722,77078208447371249028858008),(725,140201558532283),(726,17114652859),(738,1032561981677167196013498253316),(739,1053934680170930216),(741,121510666264775),(748,1121530463137374361),(749,14430134434),(750,8671010170416655884454),(755,1062978718837366954),(756,231464244936757),(760,3615931167705336840230),(769,846779546430947482),(772,2515296122368746694291070814126084),(776,139104127639708),(780,138554573168874),(781,71939757254703061325463722),(784,14429733014),(791,111234383782268798545707087),(792,196819762864175),(797,132507192090782),(799,936859236700815369),(800,1139547611298881717),(807,140203773485214),(810,107603031985791179437031477),(811,195720250826797),(813,1148546013588021398),(814,13355938164705535516714),(815,132506587021411),(818,202867143884836),(825,1148550410023731386),(826,140203505017022),(828,13577312605488443564073),(829,422001314925231047992353289906260783071252),(830,139650460450867),(834,17780270328602092265278209970992627716),(840,237501088940082),(851,9408708775685859311775),(854,11474338724745497190441),(856,1121530463808970936),(866,569512871446643150714812645448),(868,139103053553853),(879,14351864145614343290884),(880,1603350194404778057),(881,14499438098204019703812),(882,8539867496350649926114057868328964),(883,14647012050793696116740),(884,14794586003383372529668),(885,14942159955973048942596),(886,14794631044877875544068),(887,76775275912596254105075794),(888,1603335348313038889),(889,8781708643209840279710),(890,19932323896),(891,3514709),(892,3547457),(893,227055728476210),(895,3252489),(896,14315015698961427202052),(897,14499483139698522718212),(898,14610163604140780027908),(899,14794640053176776130566),(900,14942204997467551956996),(902,14351918195407746891782),(903,579387977797812130688010534940),(904,14610172612439680614406),(905,127242468005662085500534803),(906,233103042428978),(907,9002880405514828939417),(908,231453774987314),(909,235302065684530),(910,3514715),(912,3449113),(913,3186971),(922,117661167468602),(924,3350823),(926,3449129),(927,2531625),(928,3547433),(929,3186987),(931,29231214808626033813761762493379106538569716686866),(933,9408956483562110443640),(934,3285297),(935,12212032834112997130280),(937,71939646596776409353797790),(938,3449141),(940,3547445),(941,1144045709878091934),(943,3449143),(945,3547447),(946,3383611),(947,3416379),(949,3383643),(950,160950945671164982053787009060),(951,120960239280285),(953,131955757547593),(954,139104932921528),(959,3416411),(960,1080977173689917599),(962,3252551),(965,3514697),(966,3187019),(967,9408920472909785120974),(973,3416405),(974,139101912703165),(975,3449175),(976,229254751731762),(977,77076621928287971490742330),(978,38365611197765780921311502653806152128594427559940),(979,188186834760201105790816354310),(984,544994935116857380),(985,3449189),(986,3481957),(991,3449191),(992,8633941019887496151101),(994,37726237701609613682603340368872850858710633857028),(995,3416427),(997,3481963),(998,15906611389),(1000,1751954682080706564),(1005,3481969),(1008,227055728476219),(1017,207266331328604),(1021,8892375605649576845480),(1024,207266331369532),(1025,1603340847884378153),(1029,4612194981814492160041),(1030,139104597401793),(1033,1071985919434211494),(1034,1950094376739184672),(1036,208915598630972),(1041,9334921800491271078058),(1045,9408978994413018955946),(1050,136904768495769),(1059,11806425149670160818217),(1061,8781708649255677542556),(1064,1387144423317872681),(1066,1121530463137636536),(1068,29621892683356498104303641),(1070,11363757331797856657449),(1076,25087129416567597488685062),(1078,1080994218401947820),(1080,139103053766828),(1086,9039990093386020774063),(1088,1612428320011780166),(1090,131957099831405),(1092,1040455772024987687),(1111,242661032893111665791353634836),(1112,1396163717603221529),(1183,72544035543945051993604208),(1198,17114341535),(1200,8560329705973257412771),(1201,544989436484976690),(1203,11363739320698083385380),(1204,14462598659850004201478),(1205,1582191371073917402547305542893572),(1206,51509674140279809521464314950339133444),(1208,127008023134409),(1209,1711436585125814325),(1210,1711436585461358645),(1211,1148524020402397338),(1212,3383607),(1213,3088695),(1215,139104396091548),(1216,1541626551262151142884897198227460),(1218,1612350796187099174),(1220,130307833176236),(1222,132507057873052),(1223,1099007517198532786),(1224,1878129702909657138),(1225,11437445230550160130089),(1226,11437373172956122202137),(1227,486442641933279282),(1228,16980353196),(1229,7121289991998116454554),(1231,140203705983135),(1232,3481959),(1233,2941239),(1234,970579147049783329211019296774),(1236,4464382312605236477972),(1237,3088741),(1238,17114734799),(1241,131404995747998),(1243,1630371791967707210),(1245,1085496718316355754),(1247,1630365194897940522),(1250,195720318378052),(1251,113262516822174),(1252,195720318345252),(1253,195719647010852),(1254,17047404696),(1255,31133455732196262046629908),(1256,11363757331797856657444),(1258,136904768495797),(1259,1387139475112869893),(1260,11400367093718708535338),(1261,3088681),(1262,195719982514212),(1263,3088753),(1264,544996034964029478),(1265,3615868118959888179236),(1266,544994935116832809),(1267,923343489412317364),(1269,8892199941622327484576),(1270,16174882976),(1271,1441187618913452049),(1273,463909248083238937),(1274,3416445),(1276,140203907670206),(1279,3481897),(1280,17114472655),(1281,1071985916682657955),(1282,1914086473058533414),(1284,1603350194404778020),(1285,136902688022697),(1286,563016481458626613),(1287,3088705),(1288,544992184458739750),(1289,196828621234246),(1290,3449209),(1292,226506308091940),(1293,127008023060630),(1294,136905574195401),(1296,3416421),(1297,3416373),(1298,16711688373),(1299,16711590041),(1300,136905574195431),(1301,8892402629444485013660),(1302,8781695141208057897161),(1303,17114652879),(1304,2924841),(1306,196819964190790),(1307,37782326334113491792052244),(1309,9335137996364337193136),(1310,76775645036625613304946770),(1311,37782326334113491792052260),(1314,71939794188723605458084010),(1315,11585118262331840045082),(1317,1711436585461309493),(1318,1711436585461358651),(1320,495455339551440964),(1322,136904768397465),(1324,17114734827),(1325,70125113998057619821199513),(1326,27918278712),(1327,1071983720075411495),(1328,118211393167510),(1329,70124486727690471777525896),(1331,1139544861915447452),(1332,1121530461124108441),(1333,1076488965346123938),(1334,127008828481737),(1335,8892375605649106927791),(1337,486447589735604274),(1339,17114390721),(1340,16980123805),(1342,1663173),(1343,470968576149796767899684002923542193684484),(1346,1711436584052072501),(1347,208915598762076),(1348,1441187618846318624),(1349,1396151622773940246),(1350,13135216819544397938756),(1351,33249408106538926386593830),(1352,208915598762044),(1353,23891632205),(1358,11585118260682169860122),(1359,1396151622572638230),(1361,563009334230417468),(1364,486442641329111076),(1367,2089071),(1368,3800470677031989239849),(1369,13959954525),(1370,13577312605488510672937),(1373,89464679908407982143356936),(1374,227055728476213),(1375,11584848046354197815322),(1376,196819964190755),(1377,107605761581434954997710884),(1378,29621376075439943899824169),(1379,4169446102448839475241),(1380,196269402898485),(1381,1612349146651181097),(1382,11363446580124630417433),(1383,1603340847884443689),(1385,17114316911),(1386,17113669695),(1387,17114710079),(1388,1387144423384981540),(1389,1612350796187099206),(1390,1603421121025122372),(1391,563016480049299512),(1392,563016481123303480),(1395,37782326334113491792052265),(1396,1080995317913796767),(1397,563016481458847800),(1398,4612194985665668808784),(1399,16712106041),(1400,206716306726965),(1401,1711436584052023349),(1402,1711436585461579836),(1404,230905831194684),(1405,881445952768588336074682662918),(1407,1711436585461702748),(1408,1148554810620690556),(1409,1603343596931948585),(1410,127008023134403),(1411,8781695141208057520291),(1412,3023169),(1414,229254751805490),(1415,17114734823),(1416,118210990350515),(1417,1657393389933281360),(1418,18776927656597554358921924727409786884),(1421,17114685671),(1422,1711489362824798267),(1423,13577312604387119996969),(1424,1891580570220855356),(1425,1396151622572613654),(1426,11363464597822077575204),(1427,13577312604387119996973),(1428,12080865429),(1429,14021128846211247677481),(1430,13171227492750291402760),(1431,15705358435),(1433,16980582632),(1437,4612194985665668546608),(1438,9408924972659376513193),(1439,1396151622572638246),(1440,140203907309743),(1441,1396172513696243753),(1443,1085498365570457769),(1444,136902688047273),(1445,8855491124149307170868),(1446,1099002568590942386),(1448,1139515171880214698),(1449,1058450378654703779),(1450,136902687924377),(1452,199567937781810),(1454,544997684500004920),(1456,71335294344894647226482863),(1457,136905372475561),(1460,1711436585461702716),(1462,911217564834510601242796245039),(1463,71637488735172821102379162),(1464,8781690628811129479370),(1465,139104060145845),(1466,9335110951675620638893),(1467,23891640325),(1468,132505916776608),(1470,4058747620858152837161),(1471,7416419872882147139732),(1472,8560329699926614810820),(1473,15503909059),(1474,14698602694),(1475,1085497268139319472),(1476,7121289990348714778777),(1477,1139544862318485692),(1478,8892199941072571670681),(1479,120960239280281),(1485,92369178271801),(1486,140203236270255),(1488,1396149973305196582),(1489,98967321780281),(1490,126458199302230),(1491,229255087276082),(1492,207264854720562),(1494,1148549311249539162),(1496,136905574113481),(1497,15121510078609214046209153087049875460),(1498,206716306628649),(1499,13577312605486631624745),(1500,15121652085187000624538223610226065412),(1501,96718530190178667869995049),(1503,1878059874593038386),(1504,569483248557709473859642834972),(1505,1751945887061426180),(1506,15385025941027131113508),(1507,1085496718383702214),(1508,16175038665),(1509,1603340845535633449),(1510,15532464787827211018276),(1511,1396163717603172383),(1513,15495544278082228994074),(1514,15436439719),(1516,231454378844210),(1517,89464679908407982143356964),(1518,7121298999197572677802),(1519,128657222557782),(1520,195720318099492),(1521,136355146301539),(1522,1333096278779002897),(1523,1040449725517078678),(1526,139104932602009),(1527,102266125508775),(1528,16980517045),(1530,128654940856372),(1531,4612194981814089457705),(1532,31132533349958230368206889),(1533,4169446102448839639090),(1538,1603350193733214249),(1539,1071986469458690091),(1540,10920724722354997215240),(1541,1333096279584350215),(1543,13960224921),(1544,1053954476615459010),(1546,9187550532427432255689),(1549,1711436585461358637),(1550,1139531664554631277),(1552,138551887888505),(1553,109964048670784),(1554,1878059875398467634),(1555,16443433158),(1556,32341459169572859542913065),(1557,131954818097264),(1559,1333096279584350225),(1560,195720653922377),(1561,202317723713553),(1562,4169446090902021226537),(1563,1896077572711030825),(1566,14765531289),(1567,1657393389933035568),(1570,869299194305118361),(1571,1135017065582632985),(1572,1558297154291458074),(1574,869295893421129864),(1575,139104597450939),(1577,37782916801080429493321778),(1578,229253677752355),(1579,486442641329258546),(1582,96718677547953526690521113),(1585,8117553798961654349980),(1586,24764162104),(1587,4464621033075992297528),(1591,4612172461069388251196),(1592,132505916743840),(1593,109963243364404),(1595,29621708139352918277373974),(1596,1603343596663513133),(1598,9187564030580252770440),(1599,1878060973500547109),(1600,869298094524989593),(1602,209463542431794),(1604,170849024859902946555495235588),(1605,1399617497595567998504921670402052),(1606,1121530461124231337),(1607,17114341563),(1609,4464598513424896770089),(1611,136905574121529),(1612,1878054926924947506),(1613,136904701288617),(1615,8892393622247847714991),(1616,1657439573716639852),(1618,1121530463137497257),(1619,274854729019061305799199555590),(1620,2089023),(1621,112162871140533),(1623,14765252761),(1624,1121528811856863385),(1625,93090719578555914608091186),(1626,8892402629997260972201),(1627,13959946393),(1629,7896035213850658939016),(1631,15235383493),(1632,208915598770267),(1633,563012082405703748),(1634,4464553463685533098037),(1636,1035952722691031239),(1639,1711436585125814331),(1640,11437526296993122795542),(1641,74961296959429793220690089),(1642,208915598417949),(1643,1099002567986733237),(1644,13909408017268712341533),(1645,126457461932231),(1647,206716306726953),(1648,13691838661),(1650,1085496718316462281),(1651,139104932954332),(1652,195720317820963),(1653,1396146674367512598),(1654,136905573703849),(1656,140203706032315),(1657,98966986522773),(1658,8781713157805590405283),(1659,11476992165),(1660,4612194962572635971625),(1662,1711436585125765173),(1663,11806479219254303875113),(1664,169328817643545),(1666,1541591888941272553707278082113540),(1667,140203504705711),(1668,17114767575),(1673,864788446912536744),(1674,134704604504265),(1675,8855513644349823500479),(1676,64684910875766845819043993),(1677,17114685647),(1678,9039976582034362949807),(1679,195720318345284),(1681,17047289943),(1682,1080966173539803194),(1683,1080969472074686528),(1686,864796144299262103),(1687,837768498012176421),(1688,72544035516920154888839226),(1689,4612172461069388365874),(1690,136905372278937),(1692,12483723315),(1693,136902688121001),(1694,231453774987323),(1697,136905372541121),(1698,4612172461069388365877),(1699,873787398823288983),(1700,9187383865151929393300),(1701,117659824758836),(1704,4612231013360290193464),(1705,70126220762172394527023240),(1706,98966248038452),(1708,9408767325230800994356),(1709,58337681405931763935813792),(1710,8892393607402762928297),(1712,10773362438398252736549),(1713,60755311630180695435149465),(1716,72845197051658138817970329),(1717,118211594543305),(1721,1085498367919579337),(1726,206719461556345),(1729,968389928965832855),(1730,118210788835480),(1731,140202162479256),(1732,9408888934516039090362),(1733,131955221397664),(1736,563010433741979690),(1737,231453774987317),(1739,112163139592379),(1741,579425459515937256217439043634),(1743,563016481123041336),(1744,1135039063399309484),(1745,17114292383),(1746,1139547610090717362),(1747,105563317805113),(1749,7121289988698977624212),(1752,869287647083937940),(1753,72846562344937562890952873),(1754,72846488553457668425375913),(1755,1914091971287842864),(1756,1148549312122437783),(1762,1076489519061254295),(1764,1085497266528575663),(1765,1139540462862434497),(1770,114857324944418279247003828),(1773,28682984419982309845688739230674320646646179872772),(1774,968389382431424665),(1775,1040449725516857497),(1777,1022656044101540738214270124036),(1780,71032730672951778725888163),(1781,10920765254751643549704),(1782,1135033564565127261),(1783,508965587268436018),(1784,1144019871287533726),(1786,13135162773048992120900),(1787,131951596871792),(1788,76775645018611214795644986),(1790,1085488469965807769),(1791,76170812948735844625711162),(1792,1080947481573720121),(1793,17047404665),(1795,117660227100730),(1801,1062978719843868847),(1802,102264782921786),(1803,1693493110754312313),(1804,14020606465495427686492),(1805,16644751512),(1806,139650057314361),(1808,911200040095977542840100962412),(1809,7121258451955640090760),(1810,138554573144173),(1811,1148531167496462499),(1812,8523323606392395554974),(1815,14647012060140618694660),(1816,128656283213930),(1817,138552827412601),(1818,1855551773201891388),(1819,1711499815500619836),(1820,113812339941562),(1823,17047683286),(1826,837753101695508538),(1827,14362935417),(1831,1053941277240696884),(1832,17047404617),(1833,17047404744),(1834,777501304935034428973220593690),(1835,1080992565509857332),(1837,4612172441275964235802),(1838,8855301945472603103291),(1840,98967321321529),(1841,8781713157804248031390),(1842,11363568181163262910514),(1844,4169446102448839548969),(1845,1085488469965807775),(1847,114856808354486429422420020),(1848,126455917600820),(1850,113262516879511),(1852,93700606493222621519609968),(1855,9003029039697641357499),(1856,11363739317948901638164),(1857,6369414459848786694579663816376346),(1858,75264635363110655496880281),(1859,1144019870548959289),(1860,581900130373797246123438792862),(1863,114857324944418279247052986),(1864,139650863153215),(1865,117660630065216),(1866,13577366650333441122352),(1867,968389381894381715),(1868,120960977658058),(1870,864793395117137981),(1871,114855037250852332407046197),(1872,117660227412026),(1875,563012080190840873),(1877,76776087785532469500395688),(1881,1053947874310463552),(1882,1058450378587398298),(1883,14020088508102268690485),(1886,1855518784631513124),(1888,72846488539933674329964712),(1889,846779546229661850),(1890,1040444774828761246),(1892,17046896761),(1894,596759038729620420015468937384),(1896,105564391546937),(1898,138554169589859),(1901,8892199941622730186912),(1905,9187577558973267116200),(1906,9187577558973267116185),(1908,76775423657688928559104113),(1910,140203907473598),(1913,1080977173689655447),(1914,9150449850652828827709),(1916,195719647174733),(1931,837761897788293177),(1932,11585118262331840045098),(1936,131955757621360),(1938,756688308402659385),(1939,109963646017594),(1941,1603350194001715241),(1942,132504641609881),(1944,229254751731765),(1948,1139540462862344379),(1949,25233924137),(1950,231455318351913),(1951,195721459155021),(1952,14430027799),(1953,105563317805120),(1954,196819494387719),(1956,10920936393187220856840),(1957,138548666663033),(1961,1441187619047669777),(1965,968389381626019993),(1966,869298093988061337),(1970,1053952272357073005),(1971,206721609367673),(1972,1035946125419937942),(1973,68726657818669),(1976,139103993299125),(1977,89620667891861),(1979,1860040527677186101),(1982,17047289977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475784 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e046c5805d02f9 0x8bc25283e482fb 0x16962d282c487cb 0x3292216c42d1155) (w 0x17ec1e3470b8d2a 0x169434a849a878f 0xd5c12888048e57 0x1202128c2f312ea)) (q (w 0x3b46c5473180e2 0x1abc359865b145e 0x1df634a8a290ee3 0x278a3c1c94112aa) (w 0xd5c1fc81a50cbe 0x28a44848919128a 0x32a407d465f8d2a 0x24244a28ded128e))) (q (q (w 0x9444ad40fb89b6 0xb8407d877d1226 0x14ec1fc83c681f7 0x197c07d8782878f) (w 0x1df446b40fb8b4a 0x3ee2d280fb119a 0x238c514877111d9 0x1694395869501f6)) (q (w 0x238c22188ec81f7 0x266232fc69501ce 0xd0c3678901014a 0x253a3b8c6950682) (w 0x278c748856f001a 0x74c0d287710eda 0x136c137828f0d2a 0x197c34a86b305ba)))) (q (q (q (w 0x39c22185c88cbf 0x197c489476d9666 0x1db446b86950eda 0x39c3b689550d2a) (w 0x10ec34a872b01f6 0x142207dc5a50d2a 0x346c06a8d8b01da 0x2314563890a81ab)) (q (w 0x165477285a48cbf 0x1cae34a866101f6 0x243b8c0d30a11 0x26b420183ff0efb) (w 0x1ab4675478389ba 0x1ab60e082dd0186 0x155402f848d1d99 0x12ac2b3855f02ee))) (q (q (w 0x14241ff84a300ee 0x165426d84dd0d5a 0x1d745a1849480ef 0x12362ca8b2f0f42) (w 0x1c403b8a030d89 0x1e0c147848d0bb6 0x1bca03bc4c70b2a 0x137403b83ff0ee2)) (q (w 0x16543c1828f091a 0x19dc65b4077898e 0xa3c24680770c76 0x23b42ca8783098e) (w 0x286203bc5950f06 0xfe42b681a50df6 0x1dc48188db051e 0x1acc3c188d7098e))))) (q (q (q (q (w 0x16542d286950d5e 0x3540f2894880ef 0x1acc36c86d5071a 0xa3c16f81c112aa) (w 0x1dc473890d11a2 0x169426e84c70d2a 0x3b8a03bc0fb0e56 0x165434a807701ce)) (q (w 0x169434a843b01f6 0x1de2d286950936 0x35646d828f0cbd 0x25544c98ad50b31) (w 0x7042ba875d0f7a 0x2524730828f184a 0x39c48688e711a2 0x15fc2c0806c83cb))) (q (q (w 0x255461a88d6891b 0x273224ac94f11da 0x1b3c11e886d1d32 0x39c01186a10d96) (w 0x16660e98dee89bb 0x25544808369052e 0x16644aa45a5929e 0x289c18a82348b33)) (q (w 0xc35084dd0d66 0xe2a480e70046 0x28c2dc80230261 0x16545d880fa846b) (w 0x3ee20a830f0d2a 0x105624685a11d2d 0x2554246cd090d5d 0x397416e8c2889bb)))) (q (q (q (w 0x1acc24d88e71292 0x289c58d88fb1a72 0x255448e85ad0d42 0x16e446880fb12e2) (w 0x16b447d40fb89ba 0x3cac3dc875913a2 0x239c4a482e1034a 0x23444aa8a271636)) (q (w 0x3ec4a984dd0b72 0xd5c1478ae681f7 0x16e44ae8d1889bb 0xc5441a817b0b6e) (w 0x25cc6c988048cbf 0x239c2b7865f121a 0x2c6c51389491c4a 0x1ae407d892b09a2))) (q (q (w 0x2aa232fc023126e 0x239a356c28f034a 0x25242b786ad0326 0x8c49b84d11636) (w 0x1a842ec88d11256 0x1b1607d865f12a6 0xa3c0d286fb1d79 0x1cae51388e68de7)) (q (w 0x2c6c4a4856f0de6 0x1b142f586cd0682 0x24ac011893709a2 0x1a842ec890d11a2) (w 0x2fb407d865f12a6 0x3ee4aa865f12a6 0xbcc0d0873f0491 0x272401e8b2c8343)))))) (q (q (q (q (q (w 0x20f438286090dfe 0x18fc6f54249913e 0x339c4ff8405090a 0x18443ab89cf06ee) (w 0x4741aa80b514ce 0x10c42e683fb0492 0x6942b682f30d42 0xc7409583f112a6)) (q (w 0x7040d0889f10ee 0x132c0f2411d851e 0x24fc01a8937023a 0xab407d894101ba) (w 0x1a8453488d1121a 0x24da08ec72b12a6 0x322c15c412b8142 0x1d541498bcd052a))) (q (q (w 0x206429d8805147e 0x10cc05089370996 0x239c1ab82f3034a 0x227c43b883d144e) (w 0x47448680fb1282 0xb9c26e40a191a2 0x2865aa80a0823b 0x6860508a2511cd)) (q (w 0x7960e082e11811 0xf40f28d3b11a1 0x181c1af87050dfe 0x34cc39d88050c0a) (w 0x132c29d87a10e32 0x20f435089530ada 0x126c1478431113e 0x3ec4a080dd0342)))) (q (q (q (w 0x28607d812b0142 0x64c095c0770465 0x1dcc4aa80a11a12 0x1632050c0a1123a) (w 0x68634586bd09d6 0x92600486490ea5 0x1152149c2a70551 0xaa636c83a9074e)) (q (w 0x23cc464880b1209 0xae6495892f124e 0x256a1bbcda30011 0xca4483443395a6) (w 0x121662388bc88ab 0x46a06bc00f01ad 0x4408d400f801e 0x4600880be8237))) (q (q (w 0x1b2045c08b00d9 0x27c036409b8136 0x27604e806c813f 0x1b205fc11700d9) (w 0x2dc03640b98172 0x2de0118bac80db 0xaea08bc57507c1 0x39c22142bb85be)) (q (w 0x110e2b6862e87c3 0x7ba15cc3b50571 0x1ae40e441ef80a2 0x1c441cb81f88393) (w 0x7e614b86e70dc6 0x1e8a1cbc5a11991 0x1a3c5e244dd9a36 0x2bc15a44eb8d16))))) (q (q (q (q (w 0x143c47e4295852a 0x17660698a1a8b43 0x185c4bf89890edd 0x130c2e086890c16) (w 0x3fc22746058506 0x282c02085b7083e 0x17344ae84dc81ff 0xf861f0878e889f)) (q (w 0xf8226ec51111e5 0xf8636a80e70286 0x18261f08f2711f9 0x146c25780ef1155) (w 0x8ec16182dd18ce 0xdc1c1837b0bda 0x2fc458888fb0af2 0x3cc2077c6d50c46))) (q (q (w 0x8c47a84cb0ade 0x236417b86ab0fe2 0x23bc30488f901de 0x23ca077c3e111fa) (w 0x3be1f080ef0b42 0x140a1bdc52d0db1 0x29dc28888f309be 0x36121c1c49b1156)) (q (w 0x303c72243e1981e 0x26cc25283e111e6 0x168636c86d500ea 0x3bc1bd838311fa) (w 0x23f42d0837a81df 0x258a1bdc0ef0d42 0x8c47a84cb1a72 0x1a9446c88ef05ee)))) (q (q (q (w 0x3bc2b786a111fa 0x3152077c37b11f2 0x23c21bdc19f09d6 0x25d440287b30dc2) (w 0xe0e47b88ff11f6 0xe0c226cb550899 0x94440288c30eaa 0x23ec47f835712ea)) (q (w 0x34bc4e54383855a 0xa3c37d87af16c6 0x132c2b686a3099e 0x13ae05188f511ee) (w 0x13ac24d85191155 0x34e45fc44eb91e2 0xc3c46188d91d3a 0x1abc35985bf05ba))) (q (q (w 0x22ac68480e711fe 0x13ac286851911e6 0x3a12275c8f111ee 0x23cc455848d1a12) (w 0x13ac478850d0a32 0x23640ca8f7089d7 0x170c1a088c30de6 0x113c357843711de)) (q (w 0x132c47b856d01de 0x113e27580a311ea 0x49c062829b0f4d 0x64c1c689c91b12) (w 0x1b643d9875f0df2 0x202446c83fb07ea 0x230c661826f100a 0x23ec6928e190706))))))) (q (q (q (q (q (q (w 0xb743578a1d0b86 0x23dc2b6889110b6 0x113c47f853b09d6 0x1acc47780a311ea) (w 0x34ec50e8d30818b 0x113c47f80c5144a 0x342447940c589d6 0x201474f43838a22)) (q (w 0xa3c47d87191962 0x22ac5aa88c30736 0x133c580853b0706 0x224442d84eb018a) (w 0x23d426588f70ada 0x23fa062c9010146 0x8c48043839666 0x2e121cdc53b11ea))) (q (q (w 0xe6c47f444f883e 0x1234480439b9666 0x16863b6890089d7 0x23bc12888ff0d42) (w 0x10b2304c8c311b2 0x318a216c6a10936 0x157c02e808908f6 0x23fc29d88f50812)) (q (w 0x14e403b8609085a 0x16dc2d888fb0b72 0x240202ec0c50736 0x30d447c80899636) (w 0x230c02e8e071a72 0xe6c2d885b911f6 0x168202ec0c511b2 0xe6e0628c9b0d46)))) (q (q (q (w 0x10941cb82a31699 0x23d426d84090a06 0x13ac1cd88ff0a76 0x31402e87350d46) (w 0x13721cbc05d144a 0x23fc29d88f5089e 0x16dc09c8b331156 0x31402e86a3072e)) (q (w 0x23c420384dc80bb 0x1adc18a88ab0a32 0x80a1cbc0c50b62 0x2cc07388ff00ba) (w 0xe5c477837111b2 0x34d4461439b818a 0x39c47f805d023a 0xe5c1cd88ab11de))) (q (q (w 0x4741b888d8823b 0x22419a411d818a 0x23ec062870b12e2 0x23c2044c317023a) (w 0x224479850d089a 0x201446187b30eaa 0x23bc74e897504a2 0xab408e88fb106a)) (q (w 0x13bc46c40898706 0x13ac26e40898112 0x96a044c0891156 0x2c6c47c80ef0ade) (w 0xfe408e88fb00ba 0x31404485b711e2 0x124c3a9405d9202 0x22634984c30182))))) (q (q (q (q (w 0x3c5c46c80991155 0x17447e82e505e2 0x31620f8c268183 0x23f417580c111dd) (w 0xd5c40c40c180ba 0xcd60bd846084b7 0x2fba1c1c28f12c5 0x18d4349848300f2)) (q (w 0xe6e0b986a6872f 0x393a204c5f3116d 0x17cc48d442d944e 0x11862f98928889b) (w 0xce21284270065 0x140c34c89610bb5 0x33e14c80ce884b 0x124c004827b0d01))) (q (q (w 0x13761d289f884f7 0x38e24980e304f5 0x102213dc4b908a1 0x94c00444518a32) (w 0x1ae4587833e8973 0x28143b044eb910a 0x22147968f6489df 0x18262618d5c8b43)) (q (w 0x16862d0851b0811 0x2bca304c2830c11 0xcfc647811d02b6 0x14ec59788851c9e) (w 0x13ac05183330996 0x289435c85a10416 0x47635c85a10416 0x56e26084890abd)))) (q (q (q (w 0x278c0d28d350b8d 0xd5c2758b2f110a 0x10b41fc811d1d66 0x26b41bb442d88a2) (w 0x145c10543779682 0x1042216c6b9085a 0x2e40b881ab14c6 0xfc06880f701f2)) (q (w 0x1022068c4170836 0x130c28d856702e2 0x24442842d089a 0xcfc4428403135a) (w 0x123423040f78d72 0x82c2de833f0a22 0x113444286b901ee 0xd5c37941ab885a))) (q (q (w 0x34d426784cb0b8e 0x2cbc0118a1d0666 0x13ac442811d1d66 0x10b422681ab0812) (w 0xcfc35c80f70416 0xf7428040f78d72 0x6ae0e08434823b 0xcce76a88591179)) (q (w 0x196219fc2971329 0x5f42bc8bb10c26 0x39c35181930daa 0x1bc512814303a2) (w 0xe8c1d282e883a3 0x2344005894085d3 0xcfc45343a3921a 0x1be473c83bb04de)))))) (q (q (q (q (q (w 0xd2440288090ebe 0x13442b681aa867f 0x293449b88d11282 0x6ae35c82b9067e) (w 0x704268856d0be1 0x23144838909120a 0x8c02e8ca90356 0xae635186408357)) (q (w 0xcfe2b3815d0db1 0x191432186770012 0x1724186812a87bb 0x12341ee8d090d66) (w 0x3bcc004412b8daa 0x4ac32986510cb6 0x4ae36a848d07ba 0x58e0b184030011))) (q (q (w 0x1b6426f8e271b11 0x12340b185050c42 0x137c1f441638256 0x2984117850301da) (w 0x58c03a841b096e 0x1b5468486b30256 0xff435085548257 0x3b422586b3085e)) (q (w 0x157c1f4813d01d6 0x1d425b822f0956 0x39d2075c6d50046 0x3ac36c80ed84c2) (w 0x38e468b40eb8daa 0x23542b68b7c82c7 0x6ca1fec911128a 0x6ac51380a11d3a)))) (q (q (q (w 0x5742b384af07fa 0x4ac311805d0756 0x287436a86d904c2 0x1acc16e818b1762) (w 0xfc46618dfe8357 0x14e451380a10896 0x12ac2af83e901e2 0xea459784b7045e)) (q (w 0x6ac18e82a901c2 0x1acc36c86d50c46 0x3860c58bb1143a 0xfc46d2828d18ad) (w 0x154422580a5197e 0x8bc2af80f11332 0x26cc2f58369096e 0x7a468b8b2f0632))) (q (q (w 0x4ac01182a90752 0x62c5d88a1d0d66 0x1b5413080e103a2 0x1d4433d40a58db2) (w 0x34e43d086fb0eba 0x27404f869f0ad6 0x3cc054801119e6 0x159c2a9844706d2)) (q (w 0xc641a0815d195e 0x2940b184370756 0x62c16e80e103a2 0x1abc3598a1d1762) (w 0x9841c680eb0256 0x2c8204ec6d50db2 0x3a741d1818f0bf6 0xacc059847c814b))))) (q (q (q (q (w 0x4ac1b487550e32 0x79c57c80e18522 0x158c29c80a516aa 0xeac580815d1d3a) (w 0x1b641308b1b0c6e 0x4ac1b486a30daa 0x29604e84cf00ba 0x57425b84c30125)) (q (w 0x11542b1855f12ea 0x1bec3ff86c30a72 0x2c0459780f71d3a 0x1b5436c82610046) (w 0x4ac1b486a10d46 0x274267805d0522 0x2d544674093814a 0x1c64070885d0ade))) (q (q (w 0xda436188050eaa 0x1082070c2910256 0x24bc4a6833316aa 0x3ae26786a10d46) (w 0x1a8c0758e9d01c1 0x174148812b06d2 0x14e43508e25099e 0x1adc0ae82dd0ac6)) (q (w 0x18f432885b70012 0x9841c680a50126 0x24e04e86d50db2 0x29648280551191) (w 0x206c429819f039d 0x9ac40388cd0882 0x2cbc4ba80550392 0x354484405581ee)))) (q (q (q (w 0x2d5405080a500aa 0x157c1f4853901ba 0x2407b84b70c86 0x16b415483a91602) (w 0x1a8c26783690126 0x1aa436c8261013a 0x10c409586d50c46 0x1554244844a80ab)) (q (w 0x157c60781790082 0x98400484b7045e 0x1a8436c895d14ee 0x345a049cd3b0046) (w 0x2ec436c83c5096e 0xa2c04986b3143a 0xf9202ac6d500aa 0x1724189817d00ea))) (q (q (w 0x1abc02a86d51dca 0xf6400440938d66 0x98404986430cee 0x24e36a86af0db2) (w 0x34e474e853918a5 0x3dc0ae83a90ac6 0x29641748009165e 0x27636a82610c86)) (q (w 0x351203ac0750f01 0x2cbc07b855f0a72 0x1d4004864d094a 0x1b5436c8261013a) (w 0xda458084cf00aa 0x22049c12b0126 0x194c32886d900ea 0x15436a80930c7a)))))))) (q (q (q (q (q (q (q (w 0x1b541ee85c88127 0x1acc18686af00aa 0x1b6204ec0930d46 0x2741b8865102fa) (w 0x24c3518a250326 0x269202ac6d500aa 0x17ec2a640938c5a 0x29612888d6813b)) (q (w 0x256c050891311da 0x9c440240d580aa 0x126c21d80d481bb 0x38606e897281ab) (w 0x15cc2b88ddb1279 0xd0c3658ac50a92 0x17f40f4805d1d22 0x220c48985eb0bfe))) (q (q (w 0x15414788a51092 0x24045828e7e81d7 0x2f843dc875910a2 0x694138876901d6) (w 0x244c49188ed11ae 0x10ec03b849b00aa 0x3b9420a86b305ba 0x28403b86af01aa)) (q (w 0x244c75388d680ef 0x14ec66140a192b6 0x74c49e856d01ab 0x280a075c95b128e) (w 0x10ac2ed82110e62 0x168c3be412b8afa 0x154095864b0c92 0x289c03b412b94aa)))) (q (q (q (w 0x286050895480ef 0x256c4768cf912a9 0x244c052895482c7 0x344c34140a592b6) (w 0x1a8c09c417d8086 0x155c2ac87108317 0x64e1fc89c4831f 0x320d5c34d1a01)) (q (w 0x289405041b38d42 0xd40e9805d02c6 0x8c11a88d70006 0x25541d689470b6e) (w 0x1544a340a18046 0x7262db862502c7 0x7240e7c055129d 0x74602a89548393))) (q (q (w 0x1541d641c98392 0x251a0b1c1d102c6 0x10e458f41e7875a 0x201c3d987db0b1a) (w 0x2a1a0f4c56f100a 0x7a449142518a76 0x235c49e825100aa 0x7242dc81cf1c4a)) (q (w 0x1544aa816300aa 0x73e02a895b1226 0x25545818a2511d9 0x94635688ec83d3) (w 0x2a445f83151899 0x74c29d84f90a32 0x7a43db86f703da 0x11446b893d1246))))) (q (q (q (q (w 0x58c0e781c90b72 0x1544ad41e980aa 0xf1c47241e983d2 0x2524467891b144a) (w 0x73c0f4894d126a 0x2840b185b90392 0x169403782508143 0x253c2b789550bda)) (q (w 0xb120e4c00303da 0x28435081c900ee 0x79c2db85b911ae 0x2ccc050c05512aa) (w 0x16a42138ec48393 0x73e34c85db0b4e 0x7a635780a5099d 0x15405081c90232))) (q (q (w 0x256c13883cc8393 0x1544a789131246 0x305435a86a1099e 0x58c0e481d10c46) (w 0x1a4c35a42518142 0x72605081c904a2 0xb12128c0a10d6d 0x94418a840700aa)) (q (w 0x12520e4c1630392 0xc4ad4251851e 0xa3c2cc40038046 0x284599895a84d7) (w 0x14ec1c542e980aa 0xda42cc43159d1e 0xc6469d84948633 0x27541b488ed051e)))) (q (q (q (w 0x72402a894f0142 0xda437287188633 0x2f3c4b488491106 0xb7c40283890ebe) (w 0x220c75b8357051e 0x15449885ef114a 0x4e462e88be85bf 0x22c2868923037e)) (q (w 0x229444185810afe 0xb7c47684cf1262 0x7244a786290c4e 0x9bc40287b302c6) (w 0x1be418c891305ce 0x15417481d11012 0x12bc01c84528117 0x248c3388abb07e2))) (q (q (w 0x154286856f1986 0x1f6c402873d0bde 0x16a40dc826f100e 0xd449e853b0116) (w 0x24c41738cff00ba 0x253c17483191226 0x188c05081d102c6 0x202437c80550392)) (q (w 0xe464d88d68073 0xc6448982df11da 0x253c314862705d2 0x1540e881630392) (w 0xe418a84d28073 0xba435c85ef0632 0xe60e88055129e 0xd47478a251ba9)))))) (q (q (q (q (q (w 0x1ae435e853b127a 0x22e4a789550bde 0x1acc476831304a1 0x532050c6a1144a) (w 0x170c77441398862 0x1bc09c89230b6e 0x170c51e894680df 0x2554050806f0b6e)) (q (w 0x255403788ed04d6 0x7b459980a1129e 0xe045800312b6 0x253c4aa8c8d014d) (w 0x1a8c00188050f66 0x2ad4489406f861a 0x235c2f68a2512aa 0x253c4aa803900de))) (q (q (w 0x1be00188070fb6 0x23b4051844f0bd1 0x28613888ec8117 0x25542f7856f1a89) (w 0x24f40f6853b12b6 0x23b400188050116 0x22e4a7895b00de 0xda44a7856f1b25)) (q (w 0x201403788ed0116 0x2c0c46b408b8006 0x23b406e8002814f 0xec405340dd80de) (w 0x23b404580dd1246 0xc40287b300de 0x1002001c955129e 0x10a422983df02b6)))) (q (q (q (w 0x1be26185bd0082 0x31f4045c0f10acd 0x1bc2de86b70986 0xf7c0458428814f) (w 0x1adc03784c3085e 0x10a2045c0a70b7a 0x22c63880f119c2 0x29c03785bd0d6e)) (q (w 0x17c2458ec080df 0x16f426180a700de 0x2ccc02a81e900df 0x29e0f686ee8117) (w 0x235c5fb8d4312a9 0x1bc75540dd80ba 0x3762ca86b901ba 0x28c001880d014d))) (q (q (w 0x3744ad80e70d42 0xa06ec595055a 0x37e2078c0e70366 0x27ca09cc95b055a) (w 0x3c409c8429080a 0x235c2ca80dd063a 0x39aa06ec8bf0082 0x22420c8453085e)) (q (w 0x32c4514816b0082 0x1062db806f0986 0x23b40c580ff1399 0x20d420389cc80df) (w 0x1042db8b33014a 0x374476406f80de 0x251c04589d5106a 0x2fdc09c408980de))))) (q (q (q (q (w 0x1bc4a388d712b6 0x1a84406408b92aa 0x16f4001808b01bb 0xab4053408b8112) (w 0x29400181b30146 0x1bc04485bd0116 0x1be462e82448117 0xfec1fa829b0f66)) (q (w 0x330c69988051012 0x24f40f6853b09a6 0x17ec2b688a51106 0x28c173826f12b6) (w 0x25544898a27117e 0xae403788d7128e 0x16f404588ed0006 0x22c4768a250112))) (q (q (w 0x22fc512812a80df 0x1af440285190142 0xc01a893d0a76 0x22649185fb0cc2) (w 0x1ae4037803501d5 0xd40448e50806b 0xb1201ac06f1246 0x201467e408980de)) (q (w 0x1dc35184cf0142 0x198403789230112 0x17ec01a8e5300ba 0x7fc190403580de) (w 0xe1c0b68217023e 0x1bac09f87290e92 0x3240b380f30dbe 0x6ec0de83b90186)))) (q (q (q (w 0x1dc74889311646 0x5a401d81db117e 0x27fc4bc87650eee 0x1d5c3a88a230f6a) (w 0x9bc0d282f310a2 0x174489834111da 0x6cc40684370572 0x220c01a895b0d42)) (q (w 0x248c46b80451092 0x198400185cd00de 0xee0378e52806b 0x1bc4918a270561) (w 0x15b456489dc80ef 0x1bc46b81d3034a 0x23b405181ed128e 0xcc282407780ee))) (q (q (w 0x1a5401d8503058a 0x1bc03b85b11452 0x178a01ac03512aa 0x14ec49a403b82fa) (w 0x1de14e86fa80df 0x277c33840898ae6 0x162da80048117 0x2b7a050c2ef11ad)) (q (w 0x8d401a40a58692 0x16c2aa40a78046 0x15c42e240eb80be 0xa443d0884d1022) (w 0x4340c48a9c81e3 0x1d9c07887250e8a 0x33f40328063008e 0x3c614887a113ea))))))) (q (q (q (q (q (q (w 0x3c40578589056d 0x27d467e8a230f42 0x3c6148834d0a76 0xa4407884ed1d01) (w 0x224a078ca23069a 0x222c2dc88350576 0xadc0d58887034a 0x28c03e834d0522)) (q (w 0x20d404e80fa81ff 0x217204ec5b91a6a 0xab404e888b05c2 0x2cc4438a2313ea) (w 0x3c445080a301fe 0x2bcc511853b1132 0x18ec36a409d93ea 0x27d452540f192ba))) (q (q (w 0x3fe02a88a481f7 0x43208fc5cd01ed 0x16fc098412b80d2 0x15440c893c8263) (w 0x29e05389f5069a 0xc8a09ccbb3064d 0x2a720a6c1f515ae 0x56e29084d70306)) (q (w 0x1d9c5df85d10271 0x58e172894a8273 0x26442da84dd01c5 0x15040d3870502b6) (w 0x1b0c4e888cf0a7e 0x21cc41c81630662 0x29644a580f7126a 0x288c4fa834d0522)))) (q (q (q (w 0x8c053809d0ece 0x15ac6038f1881c7 0x1d9c14887a1071e 0x21ec420896a82b7) (w 0x129c17b8cb282c7 0x8c0538a230522 0x11544fa834d0d82 0xd3436080230d72)) (q (w 0x3094484416993ea 0x5ae31b863d1216 0x4e62bd85f90271 0x4e4485814d0bc5) (w 0x241c3d0856b02d6 0x1d9c148882510be 0x11e42f58023013a 0x27d41a686c119fa))) (q (q (w 0x18dc0ad413982d2 0x5a44fa8cfd0bd6 0x27d467e80f70272 0x4e408f80e28273) (w 0x38e4fa8cfd0bd6 0x27d40718d071c6d 0x38c71b411f869a 0x47c110834d13ea)) (q (w 0x1b54328874a823f 0x17ec4a841398db2 0x27d407180a719fa 0x33f417b8d26829b) (w 0x2a74123821a82b7 0x5a61a68291064a 0x3c620b5c819126d 0x1a603483910436))))) (q (q (q (q (w 0x1a4086852118fd 0x5ac5b48169011e 0x1c24393874908aa 0xacc1a582250dda) (w 0x5340ad89d713a2 0x47c67e86c108f2 0x1ae4148802301c6 0x1d9c51189f5069a)) (q (w 0x4ac0c44069813a 0x4340a88f19148e 0xa4427680af0f42 0xd343608cfd0ece) (w 0x3a0c29d89f506be 0x1bb438487270e92 0x1d9c148835d18aa 0x33f423c801b013a))) (q (q (w 0x27d41a686c1025a 0x1734511834d056e 0xa444fa8cfd01ee 0xadc4fa86c109da) (w 0x38e5118291069a 0x12ec5c382ab0d0d 0x32ca08fc17b1902 0x33f42c487a11446)) (q (w 0x38c4fa834d0d82 0x38741a5412b8522 0x27d41a682ad0d82 0x1a405389591446) (w 0x153c1fb8980825b 0x24f449189470ada 0x288400285c10b6a 0x22fa002c883003a)))) (q (q (q (w 0xe3419a814d8166 0x3ec4aa8767064a 0xd3414882b300d2 0x296c0a641519446) (w 0x256428e82830b82 0x288c1a682b30332 0x1a407180fb12aa 0x271a0a6c291014e)) (q (w 0xcd408f81eb01ea 0x53445f817b0622 0x2740d3819f000a 0x23c0548283025a) (w 0x288c14882b302a2 0x66405380fb12aa 0x3874034834d01c6 0x1a40538959055a))) (q (q (w 0x14743812a800b 0x1a40538959055a 0x1419888d6800b 0x288c053806912b2) (w 0x1a60988034800b 0x248c01a83170561 0x256c56486e0814f 0x29c35986a1099e)) (q (w 0x15b40f6806912aa 0x28e49189470146 0x326c48980e111d9 0x28c2dc8923106a) (w 0x256c2fd82b1006a 0x1a44aa40a79246 0x28c2dc8775014e 0x28c2dc8119006a)))))) (q (q (q (q (q (w 0x282c47640a3806a 0x3522053c0350146 0x9240b882030152 0x170c29d800302ca) (w 0x92c45f8a690d26 0x8d449e8819100a 0x256c053835700d2 0xd469d89130762)) (q (w 0x32840f940038146 0x28241f881990846 0x17ec00189471a3e 0x1ecc4aa85c30232) (w 0x22fc01f88070fb6 0x24f440c88050496 0x29c1ab8069046a 0x34ec48983b112b6))) (q (q (w 0x38fc001c0a3006a 0x1a61858ec8806b 0x177c2318d970679 0x160c2c280bf0d36) (w 0x28c64f80088147 0x15741e140a388ce 0x10fc44940a782e6 0x38603e834106fa)) (q (w 0x2f9c2ec8e890bb5 0xa7c28b80e9112a 0x143c44b86a90afa 0xb0c28788970bba) (w 0x6e40eb827f0afa 0x66403f807b03c2 0x176410640e397ca 0x145c2998197112a)))) (q (q (q (w 0x225c2ee898f0bb6 0x38c15e857d0a1e 0x7840dc81d704fe 0x2f940cc807f00f6) (w 0x143c582889681c7 0x38c07ac69d0546 0x27ba071c1d704fe 0xa7a07dc6ab141e)) (q (w 0xd0407d8893060e 0x1aa407a82c9058e 0x9fc5f2819901c6 0x1aac3fb89ff03ae) (w 0x3d602a800281c7 0x38e07180fb9142 0xbbc450411995de 0x2222071c0e30232))) (q (q (w 0x10f40ee866b080a 0x28843c587410fae 0xfe45e587b70f72 0x227c44a88a30bf6) (w 0x16c42db86a1034a 0x1fc03d8081099e 0xbec37a8c2e8233 0x2252095c8a1023f)) (q (w 0x464450812d8a2e 0x3cea098c0e30afa 0x17ec33887d9142a 0x228c09885b3113e) (w 0x464450807f0102 0x2232098c57d01c6 0x228409886a5023e 0x38e2be80e30232))))) (q (q (q (q (w 0x4dc34b899b072d 0x1e740308b8b0da2 0x128423d82850012 0x1a0433f8079049e) (w 0x18d430585e30bc2 0x6e424140798afa 0x1fdc4ff81e10233 0x38c0eb8078823f)) (q (w 0x17ac0708b7280f3 0x1be43388c3304fe 0x1fdc3fc87db13fe 0x1fc04082ef0d56) (w 0x38603c889f03ae 0x169c2f088710b95 0x17ac31183e30da6 0x19c461988910682))) (q (q (w 0x1dec3ec885113de 0x1cec4ff873d1446 0x1fc040888d04fe 0x1e444f857d03ae) (w 0x228406e88930d42 0x228415c80e301c2 0x22843508c9701c2 0x2f9203cc0e301c2)) (q (w 0x120a06ec6ab13b6 0x1ec0ee40e181c6 0x1352098c1a500fe 0x26ec2f1898d0226) (w 0x1cec04e8891067a 0x15f407081b90262 0x18d444680791146 0x1439d40e181c6)))) (q (q (q (w 0x6e414981311122 0x2f1c24189bb07ce 0x4de07180791146 0xdac44982f30771) (w 0x224430d884b071a 0x1cec4ff809d0ef6 0x2761a0807f00fa 0x38404e81190261)) (q (w 0x228c071857d026e 0x27631a888d00f2 0x642070c8191131 0x15f40eb84830086) (w 0x1aaa021c09d01c6 0xb84617409d8116 0x19c444687d90e7a 0x204021889f0bf6))) (q (q (w 0x10e03c88a300fe 0x1ec071811f19bd 0x224c07f88a105fe 0x30fc44f411980fe) (w 0x337c3fb87db0232 0x1e4451807f0102 0x1e607f88a11126 0x28b42ec8dc50a11)) (q (w 0xa7c2878897083e 0x228409688a10afa 0x38c021807913aa 0x1e607b8ae08087) (w 0x113c44c80e38a76 0x225428788970086 0x1c5c44941198a2e 0xa5c1678891077e))))))))) (q (q (q (q (q (q (q (q (w 0x113c44c84cb0f42 0x143c44b807f00fa 0x78414f8517112a 0x1fdc3fc89ff0df2) (w 0x1a942b786ab0fe2 0x1fc03d81191146 0x11c03180430e1e 0x124033804b00ca)) (q (w 0x19ba08cc2ef0d52 0x225444f8039020e 0x2041878855068e 0x11c031870f00fe) (w 0x124033804b00ca 0x10c08c88a10d46 0x47e2f6866c820f 0x198401c807f0102))) (q (q (w 0x19402380630e1e 0x4c602480670096 0x78209bc371113d 0xbf40728f5305a2) (w 0x1fc03d807d1126 0x1be43ec873d0e42 0xdc444f81310fbe 0x41c4438a250086)) (q (w 0x39608c88a10152 0x1f6c1b88131113d 0xd0444989ef0ef6 0xb1c16482dd0612) (w 0x46445086a301ca 0x944f740e58086 0x2252012c35705e6 0x20d402088870a32)))) (q (q (q (w 0x30dc3ec40418b62 0xe408cc66d020f 0x1fc0408041113e 0x17cc012889303ae) (w 0x11c03180430e1e 0x124033804b00ca 0x4c2012c0e5111a 0x11c031870f020e)) (q (w 0x124033804b00ca 0x227c02180e5111a 0x9601288a301ce 0x1c3c03f80810231) (w 0x19402380630086 0x10602480670096 0x227c6178a311605 0x2234012812a820f))) (q (q (w 0x1994335402581ca 0x16c444f80390bda 0x66403f8081192e 0x10c387856f004a) (w 0x12c032804700c6 0x47a072c04900ce 0x228c073889f0072 0x1cf451087d905ea)) (q (w 0x1fc0408be50e76 0x19402380630e1e 0x46602480670096 0x10c012819901ca) (w 0x133c170811881cb 0x940cc804301ca 0x66417780dc81cb 0x9607288a1004a))))) (q (q (q (q (w 0x227c01c85ed0081 0x18c021870f0d62 0x19c0258065008e 0x228416e86970092) (w 0x2282020c02505de 0xb9c44982ef144a 0x225a020c041111a 0x1f643af88b11706)) (q (w 0xa8444888870546 0x224c2f6866b004a 0x2043308039144a 0x18c021870f00fe) (w 0x19c0258065008e 0x37614f81370092 0xe3c1df8f3d0ef1 0x20e34b808281cb))) (q (q (w 0x17ac041809d113d 0x1fc040837d16e6 0x15bc64c858c8107 0x1fc451085f300f2) (w 0x11c031870f0d56 0x124033804b00ca 0x10c0128041051a 0x1e404188a280f3)) (q (w 0x374012804103ae 0x1e4072889280f3 0x2244020807f00fa 0xefa03cc0250542) (w 0x1f41c78c331612 0x2894449407d80fe 0xd1c44f803900fa 0x37403c88a1061e)))) (q (q (q (w 0x9402182a11122 0x1a5c51440398082 0x10c3878107004a 0x12c032804700c6) (w 0x2234020804900ce 0xe4446812b0072 0xe61ab89ee804b 0x1aac3fb89ff1e91)) (q (w 0x945e0807f00f6 0x12403380470096 0x3fc450806300ca 0x9607f88a105de) (w 0x221a020cc651865 0x26444340438a36 0x222c17282f1111a 0x224a03cc12d004a))) (q (q (w 0x27aa03cc07905d6 0x1ee352837d010a 0x20435585fb0115 0x1aaa03ec07900fe) (w 0xc44622408380f2 0xa1c5078f52810b 0x2761888d688117 0x222a045c0790115)) (q (w 0x229206ec0250c0a 0x227c33786230daa 0x1aac3fb87db01ba 0x37603c807f0102) (w 0x168465a86371149 0x7ac0cc89c90bd6 0x2884002888d060a 0x9444582830fe2)))))) (q (q (q (q (q (w 0x1f444f85c10106 0x9444580dd1146 0x10c141809c80fb 0x2292021c0251116) (w 0x1f6c337862319e2 0x10c44f86ab0fee 0x1fc040807d1122 0x2abc337404380f2)) (q (w 0x1aac3fb88a50fb6 0x1f603c807f0102 0xf641d54083913e 0x130c36c8b3d06ee) (w 0x20c012888b0b82 0x1592021c043114a 0x240b9839b0f9a 0x2d1c30482830c86))) (q (q (w 0x20e2e084c3167a 0x10c44d8b0f1149 0x1fdc2f68db6813b 0x16a42be86ab0e1e) (w 0x12c02380810092 0x1fc033806500c6 0x10c44d85bb00f2 0x102021c0251116)) (q (w 0x227c021862300f2 0xddc4484041813a 0x1040964043914a 0x12d425d80088083) (w 0x2ac03081790d0e 0x18d42be8041039a 0x222c2da828308e2 0xe344fc407f804a)))) (q (q (q (w 0x1fc4488ba1114a 0x1fe02081b900f2 0x10a040c3771149 0x6e403f8893167e) (w 0x1aac3f789790082 0x10e03e889f00f2 0x182c44680391145 0xe3419b8a450542)) (q (w 0x27bc04588910682 0x1be43f78979167e 0x1f444f86ab0ff2 0x2f044f0862317aa) (w 0x1e402081b90086 0x18c0328067008e 0x1e8201cc0490096 0x291414685eb0342))) (q (q (w 0x1fc44fa8a21066e 0x188c2b68bd50d56 0x6e40218bc113c2 0x19c02380790082) (w 0x124025806300ca 0x179405180e080ff 0x1fc1a08d970c1a 0x227c35587f113ea)) (q (w 0xe44498bd500fa 0x188c50181d500e6 0x6e40218bc113c2 0x19c02380790082) (w 0x124025806300ca 0x22e1b68b8a80ff 0x3474045807f1145 0x1f444f8a0303aa))))) (q (q (q (q (w 0x10c5e089e10c46 0x11c03c80410372 0x12c031806500ce 0x1fe01c88930092) (w 0x223430181331b55 0xb4c515828f06d6 0x222c03f838d04ba 0x1aac3f78979004a)) (q (w 0x188c5ea807d113e 0x6e40218bc113c2 0x19c02380790082 0x124025806300ca) (w 0x2292012c0391126 0x944488ba115ae 0x10c5e089e10c46 0x1fbc4bc80410372))) (q (q (w 0x19403380470d56 0x1e4024804b00c6 0x1e8426583d6804b 0x1c3c2b78891052e) (w 0x18c0328067008e 0x9404080490096 0x1aac3f8807d113e 0x2562012c0fb00f2)) (q (w 0x58201cc0e714b2 0x39a447e404180e6 0x25444a188d31296 0x29bc12989f88087) (w 0xa6471740478b66 0x218c37888528093 0x12e2b685bd0b7e 0x17ec4278bed10fd)))) (q (q (q (w 0x302c56782f910be 0xb401488531bd6 0x220a025c04b10ee 0x143c43d805580aa) (w 0xb40178a1080c7 0x218a033c87b00cb 0x32a416d40798a2e 0xb401587c30ec6)) (q (w 0x14b436b407d9106 0x167443986231a36 0x216c14b807d15b6 0xbc175885f191e) (w 0x19443b8883005a 0x21cc2ba859e80cb 0xbc36a8a590c46 0xb416c87611342))) (q (q (w 0x21ec441806505e2 0x220c36c838d0056 0x217c175806680fb 0xa5c4cb406790f6) (w 0x216c431887f01ee 0x215c647809900f6 0x15d4011886b05ca 0x214a03dc0f110e6)) (q (w 0x216a03dc07b05de 0xac16b8297191e 0x15d403d84ef005a 0x213c03380f110e6) (w 0xbc441806500fa 0x220a017c87b005a 0x217c55d887706ee 0xa5c0cc805d098a))))))) (q (q (q (q (q (q (w 0xac17682d703be 0x1d8c3a0802d0052 0x214c0178a27109e 0x33b442b8f450f86) (w 0x1960178857099e 0x1192033c6b3005d 0x16fc43b407b85ba 0x1a8443f86b70dc2)) (q (w 0x1ec5a4886300ce 0x1d8c3de8a21005e 0x19e0328f450f86 0xbe442f8835109d) (w 0x214c0258c0b1bd6 0x28843a0806500ce 0xa47a287bd0f86 0xa62b6802f005a))) (q (q (w 0xbe2dd841f0849 0x21ec014886f00f2 0xa6031886700aa 0x1fbc4bc8ca905b1) (w 0x21ec177802d0056 0x214c17786ab00aa 0x220c02a887b0052 0xae28a80088053)) (q (w 0x25741ea84b9079d 0x12f425b837911ae 0xb60bd8099060e 0x21a025c02311ad) (w 0x8dc043405581d6 0x196366806387aa 0x192016c02d181d 0xb2032c17b17e2)))) (q (q (q (w 0xc1c032402d85de 0x1961be86a50132 0x2554033c53b15d5 0x21c075856280f3) (w 0x1b04719407b8046 0x27d425e8b8f0a72 0x1ec3f8834106f2 0xc1c0bd8f2d0d56)) (q (w 0x93c115407b8132 0xb403d8e0280fb 0x18c01b407b80ca 0x220201bc37d010e) (w 0x18e35587f71342 0x1fec2838581055d 0x18a03fc3ed083e 0xb404c8405083e))) (q (q (w 0xaa016c02300f6 0x12f42b3402b935a 0x15461e406382f6 0x1940bd8099060e) (w 0x156796806306f2 0x15426d802d0a05 0x1774291402d80f6 0x1961528cd680ab)) (q (w 0x23f203dc5c10891 0x13ac5704081852e 0xa40128a7e810f 0x27601287008117) (w 0x1c22051c0250e05 0x9437640ab804a 0xa4012806a81bb 0xa4012870680d7))))) (q (q (q (q (w 0x94014870c81c3 0xa4012871081cb 0xa4012896881cf 0x3ee01486de81d7) (w 0x2ee207fc0290dcd 0x1e92083c029004a 0x1b8a08cc0250052 0xa4374411f8052)) (q (w 0x601480008257 0x2f0a096c0290dd5 0x943e241318052 0x941b241338052) (w 0xa40128102826f 0x48e01281228207 0x2eca0a6c0290fa1 0x21a20a8c029004a))) (q (q (w 0xa457d415b8052 0xa40104165804a 0xa46f14021804a 0xa40128b1482d3) (w 0x5e6012896c82d7 0x32220bec0251a09 0x329a0c4c029004a 0x9da0c5c0250052)) (q (w 0x941974191804a 0x6ae01281ee832f 0x6ce01280290d09 0x6ee014802503f1) (w 0x24e01480250125 0x63e0148025031d 0x122012c02502c5 0x3ec04e40298052)))) (q (q (q (w 0x2e8c04a88d28093 0x58e04086fa812b 0x6fe4ac89e1128d 0x23920e4c0f70d79) (w 0x1b420e6c94b05ca 0x351c07941d18c2a 0x65453340f382e2 0xf8466941959ee2)) (q (w 0x315c25b840507e2 0x132c48f804317f6 0x15d40118939132e 0x14b41d2894b12a2) (w 0x1b641d080811286 0x4e440686cd0bd6 0x4e61508bdc8087 0x23d43ca8197108d))) (q (q (w 0x2a4c31382cb0966 0x8c455a8b1f1862 0x26642f589350476 0x20c43678b73086e) (w 0x5ec01b41978d4a 0x145c48b4037860e 0x5640af80f883a7 0x56620e827a81f3)) (q (w 0x57e35589ab0b25 0x7562e084bf08a5 0x76e4a78b5d12a9 0x5e20eec2eb1219) (w 0x1fc43f7854f12f2 0x2bc05a804883bf 0x7a607d872e83c3 0x1220a6c14d0b21)))))) (q (q (q (q (q (w 0x7ae22d845703ee 0x2a120f6c1690f25 0x4415741ef990a 0x7fe25d8c0e83f3) (w 0x23416a42038012 0x85e1418f5c841b 0x272110c3111711 0x126435f80e506b2)) (q (w 0x145c1f5422b8cc6 0x1fc44fa853b1062 0x1aec55a8b1f0932 0x1fe437c826f0776) (w 0xbfc35587f70fb6 0x12b433a806e846b 0x1ae431586271bda 0x39460d809c80df))) (q (q (w 0x1aac3f889f500de 0x916126838d05fe 0x6600c801d03c5 0x9120f1c601091d) (w 0x9bc4ff8019072a 0x1aac3fb87db03c6 0xd6c094401985fe 0x2edc2578ab28253)) (q (w 0x2ad435d83c102ce 0x1fdc3ed81290032 0x9bc35587f90df2 0x334200cc23505fe) (w 0xbfc0e086ab12f6 0x3d428d89388253 0xe5402983bc846b 0x1fe437c87ef12f2)))) (q (q (q (w 0x3d46cf893880a7 0xe4c16942458bf6 0x12c4654247838a 0x92679283028097) (w 0x462125c4cb1849 0x83c00441198e32 0x9361538de8841f 0x24e417f801915bd)) (q (w 0x24e2127c34901ea 0x22ca128c0f5050e 0xa437d425d8a36 0x1c7a135c3f50b16) (w 0x33606682730e9a 0x4940b6812b0e59 0x2a2445881810192 0x24d40f88b3f153e))) (q (q (w 0x25e4418893d14b2 0x259c3fc86f90fde 0xa441a18a230566 0x1fc407a893905ee) (w 0x143c49c412b91ea 0x20543fc416d81ea 0x3d449c82f70d56 0x3d4578893883e3)) (q (w 0x23406f80cc84e3 0x15c1dd801703b2 0x259c1598b3f153e 0x14c51189790df2) (w 0x1fc43f787f90256 0xbdc0f8838f04e2 0xa4418e80f51272 0x161a00bc9370686))))) (q (q (q (q (w 0x37407084b10c4e 0x9043a3810d0e4e 0x2afc0c18149011e 0x259c3b388310646) (w 0x49400b83bb00ae 0xa443f88a230566 0x9c43fc86f9077a 0xd0c07a893905ee)) (q (w 0x14e0b68924802f 0x5c1c686d91279 0xa6c0c4858c802f 0x17ec418868d030a) (w 0x1aac3f88a210446 0x71a02bc0f51272 0x1ce416981e319d2 0x1f3c3e983950146))) (q (q (w 0x17ec5b686330316 0x23e00c817c811b 0x1a3414c858f1df2 0x1fc451085fb011a) (w 0x1fbc4bc87f70fb6 0x20041ac835b06ae 0xbac57582eb050e 0x175c0c181fc811b)) (q (w 0x2743a1878d08ba 0x27142b7862908ee 0x3362fd8aff05ea 0x376674829905a5) (w 0xd6c1ac80cd0119 0x288441881231002 0xa1c3f887c713ea 0x15a046c0f51272)))) (q (q (q (w 0x2bac35f858f025e 0x288417585fb0d1a 0x24e414387f113ea 0x1264046405781ea) (w 0x1f6c2fd8ab5163e 0x3d449c82870fee 0x19a41158670819b 0x71c16983b7072a)) (q (w 0x1cdc04789c9019a 0x15c5b68a210146 0x1fdc3ed87ef12f2 0xd641758aeb025e) (w 0x27d42fd89730d7e 0x3d449c82870fe2 0x2bac2a180579062 0x23e07a893905d6))) (q (q (w 0xe341db806f15e9 0x1264338808f01ba 0x288417585fb011a 0x1fdc3ed87f113ea) (w 0x24e414387ef12f2 0x19d449a406f81ea 0xe341db893d1522 0x27d451082eb01ba)) (q (w 0xa1c3f789790fe2 0x15a046c0f51272 0x2c4c1758aeb08ea 0x1f6c0378669011a) (w 0x17ec49982870fee 0x3aa02bc0f51272 0x1fdc128406f872a 0x28c2398670811b)))))))) (q (q (q (q (q (q (w 0x24c122835b076e 0x25e40ce82d3072a 0x1fbc68f89c91582 0x1f6c4d081c30532) (w 0x15c04786ab0f6a 0xbac41885fb011a 0x24f202bc0f51272 0xb9449c408d86ee)) (q (w 0x22ca047c8e101ea 0x145c28d8917005a 0x5a2066c0f51272 0x194400440df853a) (w 0x43636a8b9d12ba 0x144a091c6d51279 0x8d44594125873a 0x26a401087b08257))) (q (q (w 0x4be5bc8dca8043 0x52607a85171271 0x4ac0a48f2d122d 0x526086893c8257) (w 0x110c058874f08b9 0x17b45ae85d30cd2 0x26843ed87c71606 0x1fc45108c790fee)) (q (w 0xa2c49a416d8d56 0x23841da80b702da 0x24f40918623019a 0x3d449c81491266) (w 0x334047812b126e 0x2de07b8cce811f 0x5c47a808d126d 0x23d2066c08f120e)))) (q (q (q (w 0x24ec046855f163a 0x9443f889f517e2 0x241c28b89170986 0x238407a8939011e) (w 0xfa2046c937019a 0xbc0e940cd8986 0x48e07a893900a6 0x241c04680571275)) (q (w 0x266460e412b811e 0x5260cc81af0b1e 0x524161830b04b9 0xdcc12887f11442) (w 0x24e404789070542 0x15b409586a501ea 0x1e820b6c1231266 0x1be406e802702b6))) (q (q (w 0x1fbc3fc8a2112f2 0xa1c14b87b10fe2 0x23c48382eb071e 0x75c15680f51272) (w 0x23d409189330ada 0x17ac018412382da 0x48e09586a50246 0x2340478057120d)) (q (w 0x24ec352800c80af 0xdcc0cb405780ae 0x1fdc3ed87f11442 0x23435587f90df2) (w 0x241c09188cb05fe 0x4ae07a8939011e 0x4ac49d801915fd 0x1fc44fa8057126a))))) (q (q (q (q (w 0x232c17f808d0d56 0x24e404789070246 0xd040cb401981ea 0x23d412788471276) (w 0x1fdc3ed87f11442 0x23435587f90df2 0x241c09188cb05fe 0x6407a8939011e)) (q (w 0x26cc7a08a8a8033 0x1b6436a8ae9071a 0x1fbc4bc86610552 0x24f402982f70d56) (w 0x64470801711ea 0x24e40478907011a 0x28bc713405781ea 0x22cc6ef85db0db2))) (q (q (w 0x15c0888053046a 0x238400b88f5127a 0x5e04789070032 0x662ed82110bcd) (w 0xaba015c95d0055 0x3843d4405382ea 0x236048820c80af 0x582047c58519e9)) (q (w 0x115c024409196c2 0xc4ac404988b6 0x17602e88fc8007 0xa44084871917a5) (w 0x4462c2824c81c3 0x852091c64f0eb5 0x3214526412b831a 0x8c00b415b8ada)))) (q (q (q (w 0x58614b8c768047 0x252c08581050091 0x41607a884111fa 0x1b6c77686450011) (w 0x5b629d8ae08217 0x3d44ab8d911295 0x62e07a828882eb 0x25344a9832b16b9)) (q (w 0x243a0c6c0f512ae 0x51e07a8da7028e 0x2f220cbc5c104bd 0x3d44a1419d8a72) (w 0x74e07a88ba838f 0x24b20ecc0f511d1 0x3d448f41e381ea 0x83607a895683e3))) (q (q (w 0xc6a10ac0f512a1 0x3d44a5422b81ea 0x91607a890e846b 0x234a126c0f51081) (w 0x3d470d424f81ea 0x97607a8e5484a3 0x1d2a12fc0f51de9 0x3d4105427181ea)) (q (w 0x9ce07a833a8417 0xa7a13bc0f509c5 0x3d4068427b81ea 0x9fe07a8be281a3) (w 0x202012c0f50049 0x3d40b1408181ea 0x10e07a804282c7 0x2520dfc0f5037d)))))) (q (q (w 0x3d412b409581ea 0x3d607a81cc84af 0x24420c3c1870e8d 0x736475820d05ee) (w 0x93a142c537002d 0x3a1c00142899746 0xa7e7188234853b 0x172151ce1d0005)) (w 0x38cc10642a59e4e 0xaae7498244854f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1842008533760098308),(1,2080888),(2,229256563482677),(3,27985199123),(4,13825851550),(5,3800398610091699773481),(6,139104597401787),(7,981874339568910491),(8,107214464581781),(10,1085478024403820697),(11,1785946),(12,8707921666915002081467),(16,299614134120064241323773173810),(17,2089050),(18,36270652577777240387076114),(19,11806208975238511042597),(20,218257487716356),(21,17114734785),(22,905329640121507961),(23,127008023060649),(24,139104597409973),(25,72846340961481333786484887),(26,2080982),(27,9335133471322622197913),(28,139104396075128),(29,40047821170884991263719642327080763560),(30,145140366901257),(32,76773873942032803291283615),(33,77078356151944170347921528),(34,13423149193),(35,9408924972109620912303),(36,264946674236677399775751061508),(37,11275026472),(41,968384431676137623),(42,72241988732144509844242590),(43,192969525542942),(44,134702993670196),(46,12483231802),(48,13691617436),(49,112713432309913),(50,604186678928520290956194832565),(51,563016481458839608),(52,1144016022325764217),(53,222656339492894),(54,873787398689071253),(55,1765453939245309998),(56,139651869835455),(58,131954818670751),(59,1860040527677186083),(60,9372026922082618794040),(61,8892267502764704694441),(62,131953275003048),(63,596757225156455092429419511961),(64,12483231795),(65,1148550409621086377),(66,869299194304995481),(67,8634116626737590403128),(68,227054654545955),(69,7017978670445036409790575547867140),(70,1396149973103583251),(71,1071986469458370723),(72,5152316418058797682647630043562154),(73,1765473183786131486),(74,12080971833),(75,126033542186047456325828627),(76,905329640121639065),(77,106663500800149),(78,1747438439814627332),(79,116011497177237),(80,139649252007993),(81,1769956437951479812),(82,4612231004564197171256),(83,72846488553451620104798369),(85,1823999633479925764),(88,1914091971288031279),(91,1711496509650378811),(92,873797844385079445),(94,10403119253),(95,986394983572717723),(96,110513401315385),(98,134705678311625),(102,1085478024001077400),(103,229255355711523),(104,574469165407708168995638419609),(106,563012082405695556),(107,89620802109591),(108,1080978823360110792),(109,139104597409979),(110,13135477955743474712611),(111,124835942883488859645435908),(112,242663753787876050948525039647),(113,1053911040402350136),(114,213860246470686),(115,217708537167902),(117,215509513912350),(118,131405465510039),(119,1148557008905388090),(120,140203907702977),(121,7158066371160383324296),(122,128654940913721),(123,15704498285),(124,828749753013706888),(125,1751936541212688388),(127,1787965338231652356),(129,71952436447019642151737616444111896580),(130,579412157863798495400436187163),(131,225330175238654026754770034692),(133,140203907334302),(134,17114652865),(136,1058448727910678691),(139,13355929156956256428111),(140,145657137991884338798340874955976585134084),(141,981891931754954907),(142,465523227511552004791115300514372415275012),(143,1769950939722170372),(145,1076489516444278942),(146,113262651236539),(147,11806208975238511067165),(148,4464575972337619640342),(149,128654538793125),(150,1823994135250616324),(151,9335137998564367016096),(152,213860581916676),(153,562164749229097570219685738814962668101636),(154,1053941276435390516),(155,307032101584111000490510352388),(156,869299194237984938),(157,911181903994965917928767979572),(161,140201625649338),(163,12886147129),(164,107603732840475941045313634),(166,14353170208199186464772),(167,1270064574820999191),(168,225328059175747842285173432324),(170,1148521271623303343),(172,8892375605649040023688),(173,37783101291033666026692658),(175,544994933103591460),(176,3615931169354604281878),(177,1860088908739264594),(178,13134568225869362593810),(180,124835942883488859645296644),(181,279798025736176287515788148740),(182,563016481123295288),(186,9298212921440498843690),(188,6287802019077125185725624383586308),(190,188182603630526434778720468996),(195,29231214808626033813761762493379106541318495756306),(196,2545848859249099292676),(197,76170960747881613568704580),(198,9298240005716466171960),(199,1783477685348655150),(200,1747458785141817348),(201,195720318378057),(202,1139544861915390108),(203,596756620066324459212292563097),(206,16174882909),(208,1711563579860025427),(212,10773132750418941878306),(213,7464808181607999058473310184767492),(216,94569275629730),(217,264946674236686412472698241028),(218,70124486750212318741995656),(219,574462213715251956607731613832),(221,52174369245524134358627773654409297924),(223,1144040756571734054),(227,15436021862),(228,208922913775708),(230,1135012671294242873),(231,8781695141207319666846),(232,1139543211641512124),(233,10201530392),(234,8892253991965688144008),(236,12080578612),(237,9372026982006002319416),(238,1080969471806275641),(239,7646723463731045019181241694830596),(240,22972025781610655768551428),(241,14362280022),(242,1333122118107602952),(243,1144042963648520303),(244,1319590976985120772),(245,2170443155347414701820859834843140),(246,124834024422105193851928580),(247,37782547839171858839019570),(248,13422755912),(252,64986404361821765388918933),(255,132505044263065),(257,1085473624746606745),(258,846779545894019226),(259,1062978718233108643),(261,138554169557101),(262,16912449656),(263,1058459174680486046),(265,71939794188730202393526444),(266,16107110512),(267,1085473625686220953),(268,1342104578082299938),(269,1342130966160039973),(270,1062978718233223331),(272,7121289985950198505625),(275,107605761603952953134563373),(276,15680214383551335211049),(277,101716906541208),(278,196820165517359),(279,16040714400),(281,17114521810),(282,15704457322),(284,72846340749793457857699976),(287,1139544860908953760),(289,12027664488512367419461),(290,12885884992),(291,11437445232199427571759),(292,864783497633407033),(293,1878059875398541362),(294,983045),(295,11275272232),(296,1753240),(298,98966248038457),(299,12886376505),(300,73753219748578353382531220),(301,1711436583984963637),(302,94907539839257717953232922),(303,864790092891226173),(305,131955422748872),(307,1139513522209980564),(308,4612194981814492168239),(309,15238798579020763275268),(310,13577312605488443564077),(312,1148531167630712952),(313,13422755909),(315,1638552),(317,1892504),(319,15704457315),(322,115462278168666),(323,25233924161),(324,98967321255976),(325,17114685633),(329,13020651699),(330,1387139475112755219),(334,139650863104057),(335,15705112682),(337,17047126073),(338,13423296570),(339,16913186940),(340,17114685627),(341,14362869824),(351,905323042246467737),(352,846777897163456660),(378,195721459228708),(404,1135012665455501376),(406,31132348864501445294366740),(410,1085473625820438681),(415,17114464415),(418,2679077),(423,73751411787513494880157849),(426,11363487114170745634845),(430,208915598319661),(431,208915598319645),(432,860288694569083016),(433,76775607953990680858476714),(436,1753171),(443,17114734779),(444,112163139592373),(445,229251932921891),(447,9335137990316217794720),(449,544989436484976693),(450,9335151511563211808925),(471,131957302050973),(473,139651869827258),(481,8892393622246639665310),(493,563009331411771418),(497,9335124487216131694765),(503,4612172442925231702064),(507,1603350193397932105),(511,1035941177416278210),(512,13691822274),(513,2089135),(521,1630365194897940554),(530,1044962121572991145),(535,14832672962),(537,138551216799855),(539,139104597401788),(545,13578415989046484197455),(546,13960257730),(566,4612172461069388439602),(576,8781708643209840279722),(578,1135017067461705849),(585,132507192058014),(587,1657386792527847503),(591,64987548177061670326337688),(596,1062978719843999914),(601,1513254010252525640),(624,14698569890),(635,139654083879021),(645,139648178266169),(660,1558314196654440474),(661,7121289991998116544671),(662,140201558548671),(699,1058449279075770522),(700,1139544862250934444),(707,4464621033075925188664),(725,140201558532283),(726,17114652859),(748,1040449724912754841),(749,14430134434),(750,8671010170416655884454),(760,3615931167705336840230),(769,846779546430947482),(770,1139543210366345385),(772,1085497266058829993),(776,139104127639708),(780,138554573168874),(792,196819762864175),(797,132507192090782),(807,140203773485214),(810,107603031985791179437031477),(811,195720250826797),(814,13355938164705535516714),(825,1148550410023731386),(826,140203505017022),(828,13577312605488443564073),(830,139650460450867),(840,237501088940082),(854,486442641329135657),(868,139103053553853),(892,3547457),(893,227055728476210),(905,127242468005662085500534803),(906,233103042428978),(908,231453774987314),(909,235302065684530),(910,3514715),(913,3186971),(929,3186987),(940,3547445),(946,3383611),(947,3416379),(949,3383643),(959,3416411),(962,3252551),(973,3416405),(974,139101912703165),(975,3449175),(976,229254751731762),(984,544994935116857380),(985,3449189),(986,3481957),(991,3449191),(992,8633941019887496151101),(995,3416427),(997,3481963),(998,15906611389),(1005,3481969),(1008,227055728476219),(1017,207266331328604),(1025,1603340847884378153),(1030,139104597401793),(1033,1071985919434211494),(1036,208915598630972),(1041,9334921800491271078058),(1045,9408978994413018955946),(1078,1080994218401947820),(1086,9039990093386020774063),(1088,1612428320011780166),(1111,242661032893111665791353634836),(1201,544989436484976690),(1208,127008023134409),(1211,1148524020402397338),(1212,3383607),(1215,139104396091548),(1218,1612350796187099174),(1220,130307833176236),(1222,132507057873052),(1226,11437373172956122202137),(1228,16980353196),(1231,140203705983135),(1232,3481959),(1233,2941239),(1238,17114734799),(1243,1630371791967707210),(1247,1630365194897940522),(1250,195720318378052),(1252,195720318345252),(1253,195719647010852),(1260,11400367093718708535338),(1262,195719982514212),(1264,544996034964029478),(1266,544994935116832809),(1267,923343489412317364),(1270,16174882976),(1274,3416445),(1279,3481897),(1280,17114472655),(1284,1603350194404778020),(1286,563016481458626613),(1289,196828621234246),(1290,3449209),(1293,127008023060630),(1296,3416421),(1297,3416373),(1301,8892402629444485013660),(1306,196819964190790),(1307,37782326334113491792052244),(1309,9335137996364337193136),(1318,1711436585461358651),(1320,495455339551440964),(1324,17114734827),(1325,70125113998057619821199513),(1326,27918278712),(1327,1071983720075411495),(1328,118211393167510),(1333,1076488965346123938),(1334,127008828481737),(1337,486447589735604274),(1339,17114390721),(1340,16980123805),(1342,1663173),(1346,1711436584052072501),(1349,1396151622773940246),(1350,13135216819544397938756),(1351,33249408106538926386593830),(1352,208915598762044),(1353,23891632205),(1359,1396151622572638230),(1361,563009334230417468),(1364,486442641329111076),(1367,2089071),(1368,3800470677031989239849),(1369,13959954525),(1370,13577312605488510672937),(1374,227055728476213),(1376,196819964190755),(1377,107605761581434954997710884),(1381,1612349146651181097),(1382,11363446580124630417433),(1383,1603340847884443689),(1388,1387144423384981540),(1389,1612350796187099206),(1390,1603421121025122372),(1391,563016480049299512),(1392,563016481123303480),(1396,1080995317913796767),(1397,563016481458847800),(1398,4612194985665668808784),(1411,8781695141208057520291),(1414,229254751805490),(1415,17114734823),(1421,17114685671),(1423,13577312604387119996969),(1426,11363464597822077575204),(1427,13577312604387119996973),(1428,12080865429),(1429,14021128846211247677481),(1431,15705358435),(1437,4612194985665668546608),(1439,1396151622572638246),(1443,1085498365570457769),(1445,8855491124149307170868),(1448,1139515171880214698),(1449,1058450378654703779),(1452,199567937781810),(1463,71637488735172821102379162),(1464,8781690628811129479370),(1466,9335110951675620638893),(1467,23891640325),(1471,7416419872882147139732),(1472,8560329699926614810820),(1473,15503909059),(1478,8892199941072571670681),(1479,120960239280281),(1485,92369178271801),(1488,1396149973305196582),(1490,126458199302230),(1491,229255087276082),(1492,207264854720562),(1498,206716306628649),(1501,96718530190178667869995049),(1503,1878059874593038386),(1508,16175038665),(1511,1396163717603172383),(1516,231454378844210),(1517,89464679908407982143356964),(1519,128657222557782),(1523,1040449725517078678),(1528,16980517045),(1530,128654940856372),(1533,4169446102448839639090),(1538,1603350193733214249),(1543,13960224921),(1544,1053954476615459010),(1552,138551887888505),(1553,109964048670784),(1554,1878059875398467634),(1557,131954818097264),(1560,195720653922377),(1566,14765531289),(1572,1558297154291458074),(1575,139104597450939),(1579,486442641329258546),(1591,4612172461069388251196),(1593,109963243364404),(1600,869298094524989593),(1602,209463542431794),(1607,17114341563),(1609,4464598513424896770089),(1621,112162871140533),(1629,7896035213850658939016),(1632,208915598770267),(1633,563012082405703748),(1634,4464553463685533098037),(1639,1711436585125814331),(1642,208915598417949),(1643,1099002567986733237),(1644,13909408017268712341533),(1645,126457461932231),(1650,1085496718316462281),(1656,140203706032315),(1657,98966986522773),(1659,11476992165),(1662,1711436585125765173),(1674,134704604504265),(1675,8855513644349823500479),(1677,17114685647),(1679,195720318345284),(1681,17047289943),(1686,864796144299262103),(1689,4612172461069388365874),(1692,12483723315),(1694,231453774987323),(1701,117659824758836),(1704,4612231013360290193464),(1705,70126220762172394527023240),(1706,98966248038452),(1708,9408767325230800994356),(1709,58337681405931763935813792),(1712,10773362438398252736549),(1713,60755311630180695435149465),(1717,118211594543305),(1721,1085498367919579337),(1726,206719461556345),(1729,968389928965832855),(1731,140202162479256),(1733,131955221397664),(1739,112163139592379),(1741,579425459515937256217439043634),(1744,1135039063399309484),(1749,7121289988698977624212),(1752,869287647083937940),(1753,72846562344937562890952873),(1754,72846488553457668425375913),(1756,1148549312122437783),(1764,1085497266528575663),(1765,1139540462862434497),(1774,968389382431424665),(1775,1040449725516857497),(1784,1144019871287533726),(1786,13135162773048992120900),(1787,131951596871792),(1790,1085488469965807769),(1792,1080947481573720121),(1793,17047404665),(1801,1062978719843868847),(1802,102264782921786),(1803,1693493110754312313),(1804,14020606465495427686492),(1808,911200040095977542840100962412),(1809,7121258451955640090760),(1810,138554573144173),(1812,8523323606392395554974),(1818,1855551773201891388),(1820,113812339941562),(1827,14362935417),(1835,1080992565509857332),(1837,4612172441275964235802),(1841,8781713157804248031390),(1842,11363568181163262910514),(1844,4169446102448839548969),(1847,114856808354486429422420020),(1848,126455917600820),(1864,139650863153215),(1866,13577366650333441122352),(1872,117660227412026),(1882,1058450378587398298),(1889,846779546229661850),(1892,17046896761),(1896,105564391546937),(1898,138554169589859),(1901,8892199941622730186912),(1936,131955757621360),(1942,132504641609881),(1944,229254751731765),(1948,1139540462862344379),(1951,195721459155021),(1953,105563317805120),(1957,138548666663033),(1965,968389381626019993),(1966,869298093988061337),(1971,206721609367673),(1972,1035946125419937942),(1973,68726657818669),(1976,139103993299125),(1977,89620667891861),(1979,1860040527677186101),(1982,17047289977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475784 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x852157cdf70429 0x15f42ee41dd83ba 0x1562be80548563 0x5620cac6a50329) (w 0x385c00141598b66 0x7600e817c856f 0x10200fc01f0311 0x6c0f040418a56)) (q (w 0x5f62a8823e8037 0x1fa0c4c6a50709 0x1a942bc407f805e 0x34618580d083c3) (w 0x5a026c04d0355 0x138400b41ab89b6 0xae62318016847f 0x5a15dc469002d))) (q (q (w 0x151c00b42bd88ce 0xb1e2a48016858b 0x5a164c54b002d 0x44c00b4115822a) (w 0x2fe05f80168227 0x5a165c531002d 0x14d400b42cf8a5e 0xb4628f846a802f)) (q (w 0x46a169c51f08dd 0x147c007411b8a3e 0xb6628f8554801f 0x1320f0cbf103c1) (w 0xa44457404d809e 0x9fc26885f0809f 0x93a16dc1e300ba 0x206216fc2eb05ce)))) (q (q (q (w 0x3582170c4cb190a 0x2b0426c81f703d2 0x1e842ea89851392 0x239409a8b4b177e) (w 0x238c40688d91a72 0x43402c83a11ce2 0x198440f80230db2 0x26843f887c71442)) (q (w 0x1aac0ec41358fee 0xb9e28b81d883d3 0x106c6078d830a05 0xb9c46e8a61096e) (w 0xb9e36c83a51ab2 0x16bc73784a31565 0x238c0bd8b1b0ca2 0x77c0dc856b1152))) (q (q (w 0x12445d087a1132a 0xe846ac88d91a72 0x27d44bc88eb071a 0x1fc43f781350db2) (w 0x134440f88e703d2 0x2c3209ac02311be 0x77e0118a5917ea 0x1fc40ef83771a71)) (q (w 0xb9c09a41df83d2 0x143c0ec413583be 0x8bc36a41df91be 0x4d20f4cd5902f6) (w 0x1b640ec81e904aa 0x7a629d87f2826b 0x176c00c85ab16a5 0xb9e09a82568033))))) (q (q (q (q (w 0xa6c04680c7012d 0x7f4084839109b2 0x1cbc3a180e501f6 0x45c55a81a908b6) (w 0x25e40268413137e 0x28843e387db0162 0x1fc43fb87ef0302 0x395c35589e10f62)) (q (w 0x39c440f88e71696 0x23647281d911c6 0x236204bc31d1a71 0x236c046809706ee) (w 0x23940118c25026a 0x238c17386ab0fe2 0x23601184cb03b2 0x23ac0ec80670045))) (q (q (w 0x95c0468a5911ce 0x16436c4067826a 0x36033808d001a 0x1e8402cc4cb0045) (w 0x1fc4738800d1a72 0x360ec82e70d56 0x34c16b8db914bd 0x2c6c72b40678186)) (q (w 0x31ca046c661001a 0x76400681df005e 0x25c557813a812f 0xb9c35587f70fb6) (w 0x2360ec8135011a 0x2344738b0f0019 0x8d42f78214801b 0x8d42f68214811b)))) (q (q (q (w 0xc6352803081f7 0x2434180853b0149 0x16cc03f41099172 0x1cc095804080ff) (w 0x180c761812a8083 0x46c00780b880e7 0x176c02985048257 0x3f607e82ca80a7)) (q (w 0x4d61058bf101f5 0xa09dc5751561 0x102c07241df961e 0x17d400d809d0b2e) (w 0x2b6419182250b9e 0x2d43b481c50386 0x1c642f887bd0ea2 0x92c0b180e1009e))) (q (q (w 0x132c0ef81c70aea 0xe3c0408235049a 0x4d40ec834304ae 0x972070c05d048a) (w 0x1c8c3b48161029e 0x6c04e8bd9099a 0xd0c1c7824d016a 0x97205ac05d03b2)) (q (w 0xacc3a8876501fa 0x276456c40fd83b2 0x3f405a819f03f6 0x1a5413f85f50bee) (w 0x17ac07082c70d96 0x95c1c78081046a 0x91409a81d90686 0x2d607d820b00ba)))))) (q (q (q (q (q (w 0xa070c02b0005 0x38407d40fd8046 0xf9c60840b5816a 0x4d617181d281c3) (w 0x2d407d83770005 0x26e08d809a816b 0x18207dc37f025d 0xb6208dc2c50592)) (q (w 0x1c6202dc05f00b6 0x37e40287ff01be 0x78a03bc07702d1 0x2fc165412f8a1a) (w 0xab417d8288829f 0x70e4cc856882d3 0xb3a0e2ccf303f1 0x44c16541df8572))) (q (q (w 0x882105c06103f3 0x8f47ae42218702 0xaec00b422584fa 0x15dc0a2823f00da) (w 0x121c0e1406d8226 0x36820a2c2250c3a 0xd842b187cd1ab6 0xbc01f817b1976)) (q (w 0xb9404b88ec8387 0x51430c4097812a 0x29e4308414582f6 0x9746d0856284bb) (w 0x95c0bd8225028a 0x3240124225812a 0x72c2ed40cb8196 0x72e21382b10a06)))) (q (q (q (w 0x4d612a813503b1 0x17040da823b03e5 0x8844bf41b5807e 0x1f3461e41f38506) (w 0x89416e82831902 0x88612b8095026a 0x2662112c2c70da1 0x9567ae86d104fa)) (q (w 0xb3c2b0842701b1 0x1af40d585390a06 0x8fc16740d99982 0x1b4030421d843a) (w 0x46c10e82b91b2e 0x2e0c7ad406d82f6 0x13640dd421d8bb6 0x54472d83991eee))) (q (q (w 0x189c1fb819f07e6 0x9fc17a89c51ed6 0x8c1268b1b01ea 0x1ecc0f8834d0546) (w 0x33f43ff8765100a 0x17410682150bf6 0x396a0ddc09703b2 0x26dc7b581fb020a)) (q (w 0xf4c07a8175071a 0x2cec132817b0516 0x4d412b82dd0376 0x1f2c1a682a30046) (w 0x8542fd8cfd100e 0x25c0ec805d041a 0x941cc8e5a81eb 0x67c1f984d9020e))))) (q (q (q (q (w 0x15b44e48d1f02c6 0x3d40e3822d0886 0x33f440287ff0f66 0x7c410a824d0bf6) (w 0x1f5c3de82a30046 0x8340ec805d000a 0x323c12b40f5812e 0x30f207ac2a301ea)) (q (w 0x4d404a82550d92 0x41607a822104ae 0x1b245c784bd0f39 0x2fc19e417584aa) (w 0x95a0cfc69b0b06 0x254082822102ea 0x18c16c41bb826a 0x5ec5bf85630282))) (q (q (w 0x4140dd80030046 0x4d404a825705ba 0x16045834063812e 0xaec2c185e0812b) (w 0x18c01582a2812f 0x28ac05f406384ae 0x11b204bc113012e 0x29c1ea41058a76)) (q (w 0x46c1bc82810c1e 0x11fc1694135858a 0x6ee15e82ce8283 0x93a110c28f03b1) (w 0x7ac2ea42558d5a 0x173405a824d0ba6 0x1be1c9806e83d7 0xa2616f8ed10489)))) (q (q (q (w 0xa8e48982ff11ad 0x5c04b81150c75 0x15c2ad40178572 0x8b44d1824680af) (w 0xac62028a12812f 0x2dba0a7c23f029d 0xb3a15ecf73017a 0xb2616382c58356)) (q (w 0x644259816b0ce1 0x1c4108848082d7 0x1a9466b80650bb6 0xae4089806080cb) (w 0x26640d582c90596 0x176c108836280e3 0xa841b98cd700ca 0x398a032c57d0d4a))) (q (q (w 0x2fc149833704c2 0xdd410481150012 0x1c416581bb0576 0x2fe16381ab0592) (w 0x5aa089cf7d0005 0x1a9406d416b8f26 0x3c2dd81b08377 0x12f424582c91702)) (q (w 0x8ec020806110da 0xebc1b982a100e6 0x38a42ed40418376 0x3a42ec8a6117ce) (w 0x10413382c3057a 0xa8435281bb075e 0x1e143cb404186e6 0x90a039c2430966))))))) (q (q (q (q (q (q (w 0x165c22181a9068a 0x1f6c4d0804d0cf2 0x1fc43fb81811442 0x1aac3d881db037e) (w 0x253c2b785ed0006 0x1364a3895503ce 0x10c4156804105d6 0xc01a84fb0226)) (q (w 0x110c03940419226 0x79c4a386670b2e 0xfec01787db1342 0x1aac0ed88d70fee) (w 0x104476829d13ca 0x253c4aa85ed0ade 0x10c401a84fb0006 0x7b425940418226))) (q (q (w 0x1fbc3ed819b163e 0x1ec41fa83fb0fee 0x17b442481db0d56 0xa8c4aa894f0ade) (w 0x79c313802f11ae 0x25544a789130862 0x19e42dd88d680e7 0x1fdc25787db1702)) (q (w 0x134355858707e2 0x253c27d843103b6 0x244c15682eb12aa 0xd0c01081da809b) (w 0x13433e88ed053a 0x24042f6856f00e6 0x86489894f12aa 0xa026c1ab12e1)))) (q (q (q (w 0x44c02080350042 0x6441fd8d1e8043 0x10607580e50146 0x394020805102d5) (w 0x1c430980be80a3 0x1542ec8ec880e3 0x6945ed81b90b5e 0x19401788ed11ae)) (q (w 0x27fc4aa841f0afa 0x8401a86ab0fee 0x48427c40558226 0x47c29e83f50a4e) (w 0x2884049805700a2 0x1f6c3f8877f0f36 0x14631584cb0fee 0x28840a480690585))) (q (q (w 0x1961b986a50fe2 0x9bc094814b077d 0x1441ca806511ae 0xa34147829911da) (w 0x1be43f887a1000e 0x15b426588490ff2 0x1aac3fb89a1045a 0x251c03884fb0862)) (q (w 0x8401a895500aa 0x5241a740518226 0x23b445f86a506e6 0x1e84146828f0a36) (w 0x1fc4510856d0996 0x26840288acb11ae 0xd403886ab0fee 0x1544a3856d0042))))) (q (q (q (q (w 0x15620f881280a3 0x1fc43d084c70a09 0x15b40618901052e 0x2a7c3118055128e) (w 0x1444808b3f0372 0xd435587ef12f2 0x1422010c1130042 0x286c4a38a35080a)) (q (w 0x268454f80c30042 0x1aac3f789790fee 0x1444808113006a 0xd60d585028043) (w 0x244c17580211225 0x45416540218006 0x2f2466d803480a3 0xe0a02ac2c70592))) (q (q (w 0x31449140658996 0x846278e030a2e 0x105c51d840080d3 0xfc00a827908a6) (w 0xf40f288d70b82 0x28c45f86fd1bba 0xd542618d150a36 0x1d4449182271526)) (q (w 0x1bec28b873b0f5e 0x1544a384cb184a 0x23b42b7828f00d2 0x18c4248913129e) (w 0x846278bf10d2a 0x279c0e8403d9c06 0x1a4070850280d3 0x2fc416381ab0592)))) (q (q (q (w 0x145c50d892280e3 0xbac2b781610186 0x244c4a789010996 0xf4701802100e2) (w 0x1004217806880e3 0xfc20b80d108a6 0x130c2e088bf002a 0x8428b89230a36)) (q (w 0x132c09d806991ae 0x244c4a78901128e 0x8401e807100aa 0x33947be403d9c06) (w 0x1c6010803d1c06 0x21f434a8d151bb9 0x248c45f860b189e 0x1a2039c5170a36))) (q (q (w 0x132c03989010016 0x154489894711da 0x380c01e8bf100e2 0x29cc0f8400b8042) (w 0x2e00580028043 0x1a5416381f912fd 0x63c624403d989e 0x7c07f81510a7a)) (q (w 0x39943d0405587ea 0x1d4456140699446 0x68c2c740718f5e 0x26a039c56f0bee) (w 0x2d4430183a9001e 0x1b3c4cc823104b2 0x1a9401183730542 0x154c7b840938062)))))) (q (q (q (q (q (w 0x1c00f409b832a 0xfc1b081b6817f 0x258a062c5bb0616 0x3bc14b850f17be) (w 0x2fc417581890126 0x39600582ab06d2 0x127c68b85d900e9 0x8f411d81430756)) (q (w 0x6240f082330126 0xc436c86d50806 0x394018c00b17e2 0x31436c40e58136) (w 0x26c5f881890126 0x32402a40c58016 0x326574899e80ab 0x152074c5ad0015))) (q (q (w 0x8a462b8a93037a 0x93c16d8a9f01ba 0x1c743ae80c50512 0x1c543d081f10f5e) (w 0x78c28686fb0e36 0x2d4265824d0062 0x2c011823504fe 0x1741c7808104f6)) (q (w 0x156072824501d2 0x2c5f881890125 0x13c427e808a8127 0x189468f8adb137e) (w 0x2fc4018821503c6 0x1ebc02e80b5049a 0x71c12587bd02c6 0x1c543e5871b0e3a)))) (q (q (q (w 0x9fc11a80930102 0x8c07284cb00aa 0x37d2018c09b0016 0x13c3d784f5161e) (w 0xaac5ef83430df6 0x2c6c077800d04ae 0x34e428780230996 0x156018800b0b5a)) (q (w 0x3b41d58a1b00e9 0x1d636a8403161e 0x1b642d68e3900aa 0x143c6cd40558016) (w 0x812045c369051e 0x5dc4cc87cd001e 0x129411780db0abe 0x8cc2d586950bb6))) (q (q (w 0x1b6436a80c91b0e 0x95c01183770116 0x3e018800b001a 0x22a049c9ad0015) (w 0xc4005800d04ae 0x130c1ff408b80aa 0x57428480130ace 0x345c1d58d2d0bb6)) (q (w 0x1b5420181430466 0x2c007808b0db2 0x2e94662400f80aa 0xaac1b4850f11e6) (w 0x26643e682068117 0x10dc009856305a2 0x1a542ed815d02fa 0x1b5468d82330246))))) (q (q (q (q (w 0x3c154808b0db2 0xc4006802300aa 0xd4c56c400f8016 0x13cc08c4013834e) (w 0x78c0b0804f09fe 0xd0c14784cb049a 0x50c1c6805d00ea 0x3401186d90b5a)) (q (w 0xc403182450016 0x24c261819680ab 0x9445e78041042a 0x2c018800d03c6) (w 0x1060e38245049a 0x5fc0d980c70091 0x188c2ed8a8b0ba6 0x1b6436a8233071a))) (q (q (w 0x4c08b824f0082 0x1f2c1238acf06aa 0x1d740f887af0ea2 0x92c53986fb0e2a) (w 0x8d413f8055038e 0x132c122824d016a 0x3c14780630046 0x4e0058031001a)) (q (w 0x86c0b287430321 0x2c941918355015e 0x1ebc3a887690566 0x1bec38c838f0686) (w 0x71c02e80970ada 0x296458d82a9042a 0x18c14780130b9a 0x9141268031001a)))) (q (q (q (w 0x2c011800f0996 0x107c03385088017 0xa3c125400f8afa 0x2d642ea4013838e) (w 0xce408786108063 0x2c1b6839f0da2 0x1260a281748083 0x239c4a0828f174d)) (q (w 0x106020820e80ab 0x1d628b802f1239 0x2c723804904a1 0x157c23d80e08093) (w 0x22e16382c9006a 0x2dd441189990081 0x2c4068697024a 0x1c637d80708083))) (q (q (w 0x2c0ba825d0289 0x253c2f68c928127 0xb4476828f12aa 0x248c04988d70016) (w 0x25e28d88bf0a2e 0xf4204dcc3d0015 0x266436382751c26 0x34546ee809b0d92)) (q (w 0x25c40686930d2a 0x22fc28b892302f6 0x143c498800b0a36 0x25c086800a812f) (w 0x2be145800a8137 0x8bc2ed817b01ad 0x29dc11985091a2e 0x31636c86d5074a)))))))) (q (q (q (q (q (q (q (w 0x25c04d80af0092 0x43406240498016 0x26e04b80af0016 0x1bec3d7850f0ca9) (w 0x3404d8369051e 0x4340578b2f0092 0x2a3a062c00b012e 0x1b6436a838d0c46)) (q (w 0x25244a0828f0382 0x43405780c511a2 0x3402481690016 0xdc1284097812e) (w 0x2c04b80490136 0xb540618a60806f 0xa3c539875d03e2 0x18c1c682710026))) (q (q (w 0x2bc36c80b5046a 0x2c0ec8023021a 0x25e01b80498006 0x1a941be80430005) (w 0x25c01b809b8016 0x2c3028276812f 0x326015800a818b 0x3ea062c0c5012d)) (q (w 0x2c0bd81f30622 0x25e04b80c501af 0x25c09740c584a2 0x314049803703e2) (w 0x1a941be80428127 0x20aa062c0370016 0xc7c021805d0d2e 0x195c00d82b30682)))) (q (q (q (w 0x7d41fd8ac102f2 0x103c20687b50eb2 0xc462b875d0f7a 0x4c5fd87150d22) (w 0x18942b6824d0016 0x8c2688215038e 0x3140ec828f00c6 0xf41124013806e)) (q (w 0x348a00dc00b06da 0x24c00586050046 0x3c406b8ec8807b 0x8d2021c00b0072) (w 0x34e472380b50042 0xf40218d2306ee 0x24c0058605012e 0x8472381e28043))) (q (q (w 0x25c005860517e2 0x15bc03840218126 0x23b201ec4cb034a 0x5a401e4043801a) (w 0x253a038c28f0042 0x10e02180710192 0x8402180c911ad 0x9446fe8e468087)) (q (w 0x10c163800b0116 0x7c46fe81d28087 0x1ebc3a889cb159a 0x1c60d282911eee) (w 0x132c05a802104a9 0x22c0f1409383b2 0x93c00580710992 0x6c02e82c70042))))) (q (q (q (q (w 0x76413f809300c6 0x13042af401b8086 0x10e305800b1b96 0x8ac6ee8f2d1c8d) (w 0xf541e88e130766 0x1b244cc8281014e 0x18e41f140438086 0x182c79c80411332)) (q (w 0x106005880d0d26 0x182c07880210085 0x203402086950d26 0x6e00d800b0072) (w 0x124086801303c5 0x2c05a82350006 0xa005c01b006e 0x6c01b800b015e))) (q (q (w 0x2c5f880368017 0x6e5f8800a8027 0x4c00d809b0015 0x412009cf4b0017) (w 0x22dc01a828f0ade 0x3dc13b851b083e 0x6e6aa82510026 0x94400d8ce504ed)) (q (w 0xb3c15d814e8037 0x2c3c00d80028043 0x1fc24981ce8037 0x237401bc5d90b66) (w 0x6c287851711be 0x4140d585048073 0x16d42128033051e 0x3dc2b789e5118e)))) (q (q (q (w 0x380c01b8921053e 0x2c00d80390a2e 0x16d404a821c8067 0x7c0a640418c6a) (w 0xd7c5958295013a 0x27d4511837b06ba 0x6945da87f11442 0x248441488c7003f)) (q (w 0x145c70180370082 0x6c019803900c6 0x26242af401b8016 0x130c343867f046e) (w 0xce31e8a590b66 0x6a01cc00b1841 0x3ddc71a401b961e 0x6c0014041869a))) (q (q (w 0x9cc1a68c6e8087 0x14ec05a827f00ba 0x8c52c83770066 0x6c10681d90086) (w 0x2c153401b8016 0x12679682568087 0x3cc2038c00b12b5 0xd741af809d0262)) (q (w 0x28844fa837b1e7e 0x15b442486ab0fe2 0x1c4024807f928e 0x3df400d88ed1d92) (w 0x73404181688093 0x8a041c00b001a 0xfc0ea406580ca 0xf445e848911aa)))))) (q (q (q (q (q (w 0x4f4148851b05b2 0xddc5e4856711fe 0x2964006894d0106 0x2c26180490046) (w 0x10602088aa807b 0x20e0858dc90011 0x10479681710ce6 0x2f242b3805b1312)) (q (w 0x132c006851b06ee 0x14ec261801b165e 0x296401e80f70046 0x13a01ec00b0092) (w 0xa9462b834d09ea 0x3dc1bb80631a72 0x132c006803d0072 0x12452c8b2f0046))) (q (q (w 0xc440da403d8036 0xf411040418506 0x132c20280348093 0x17ac3118c5714a2) (w 0xd62b68609168e 0xd412f819d146d 0x74c059832d049e 0x71c0ec820d04a2)) (q (w 0x2c024803d0036 0x1ebc27486fa806b 0x15b40d289dd065a 0x1060208608809f) (w 0x84c047823f002d 0x122c2cb8db50c46 0x10bc20087bd00be 0xf7c170818b00d2)))) (q (q (q (w 0x114c202825f14fa 0x170401f80150082 0x83401a804f049e 0xf40e3856d03b2) (w 0x2c02484c30036 0x2d1c158807a802f 0xad412281a5049e 0x1ef43ff8751150a)) (q (w 0x13d427887a10df6 0x83400b83f109ce 0x6c0e3856d03b2 0x2c02484c3007a) (w 0x13cc27481ee802f 0x1d4427286fa806b 0x97c01a82b3146e 0x2c0ec820d048a))) (q (q (w 0x36c406182d4806b 0x132c7b482848083 0x33cc3a8809f0df6 0x4fc15981c50022) (w 0x1d7402080a91652 0x85c1c6834100d2 0xa3c027824f066a 0x71c13b856d03b2)) (q (w 0x460f8850d03c6 0x9cc008828f0069 0x71c2b681d9002e 0x46031803d0036) (w 0x2bac29d804d1a95 0x2c475801111ce 0x1b200bcc7300c6 0x66452d81c304fa))))) (q (q (q (q (w 0x37d42dd831111e6 0x2324510800502be 0x7c3f8853b09e2 0x20b42fd86ab15d6) (w 0x4415382511e42 0x16005850f11da 0x20f403a801f11a1 0x134038853b15d6)) (q (w 0x18c4768011000a 0x17ec0bd80d8800b 0x391c01c8c2b04ee 0x1435587f113ea) (w 0x1400880f50022 0x1fc03840058016 0x1600288ed00c6 0x6e0058ed500c9))) (q (q (w 0x6a00fc10d0009 0x1543f8401b8516 0x14ec57584cb0d56 0x14006801b0046) (w 0x160318011003e 0x24ac615825b0099 0x13200dc50f121a 0x2bac48182ab0652)) (q (w 0x1fc44fa801b141a 0x2c12b86ab0a2e 0x1400b80710037 0xa3c03340178022) (w 0x248420f8a6d1436 0x146c28b82a7117a 0x2c35587ef12f2 0x5c00682570036)))) (q (q (q (w 0x244a00bc0050022 0x23b40388955141a 0x25142b68abc8037 0x1aac3f780230996) (w 0x2bac486401f8016 0x27d400f853b04b6 0x3412b86ab0fe2 0x1400b801b0046)) (q (w 0x3600180058022 0x132c58d827f1579 0x8c29d86bd0ffe 0x4410a85fb001a) (w 0x2c002820d03b2 0x8341478104801b 0x15b42fd81d90016 0x2c1068023038e))) (q (q (w 0x140068003042a 0x16cc01d40058022 0x3631a857d0986 0x181c35f82230b1d) (w 0xcd40ff852c8023 0x6e00588fe802f 0x187a00fc00b11a9 0x2c49040358016)) (q (w 0xf600589448077 0x22f2020c00b12a5 0x2c48840498016 0x156005820c809f) (w 0x211202fc00b1299 0x2c71240638016 0x19e0058a8c80cb 0x3882034c00b1b41))))))) (q (q (q (q (q (q (w 0x2c76a406d8016 0x1ee005832880eb 0x121203fc00b0865 0x2c0c6408b8016) (w 0x2e005805a8127 0x27b202dc1530a49 0xcfc066409582e6 0x6ac0ef40978986)) (q (w 0x26e0d5811b0416 0x19743188ac103f9 0x377204fc6250bde 0xab400240a79ad6) (w 0x2740d080768153 0x1afc68f835107ea 0x15b44fa80110fde 0x1de35587f11442))) (q (q (w 0x2762f583c301ed 0x1fc45108f3f00ed 0x4d203bc56d0d56 0x2f242b3809d0792) (w 0x1407b84c3012a 0xc1c09a8562812b 0x25413b800502f6 0x1fc44aa87a10996)) (q (w 0xa5c35580f70bf6 0x2124480856d00ee 0x61c5d04077928e 0x445488323064a) (w 0x1d9c00389790df2 0x1fe466c8a2113ea 0xb8435587f10fde 0x244c2b68349052e)))) (q (q (q (w 0x1dc74889471202 0x5ec711401180e2 0xd443614077800a 0x2760c988f0812b) (w 0x1ea057c02b0021 0x20a03dcae1199e 0x27b4005898902e2 0x296401184c31792)) (q (w 0x27d403d82a48107 0x1ec339808280f7 0x296405780f70046 0x9da03dca5d0022) (w 0x2bc03d8083812e 0xf7c222407b8022 0x170400a803f08a6 0x1ec01c80b38986))) (q (q (w 0x31404b808a818b 0x22e03d80af0022 0x6c01184cb1561 0x4452c805f0aea) (w 0x22c00f80af009e 0x1202fc07b007a 0x14ec0e4407b805a 0x1fc44fa80230516)) (q (w 0x3862045c0110d56 0x1aac3f889f50a76 0x44011808b012f 0x28046c5405f80be) (w 0x23ea045c17b181e 0x132c5d440af8212 0x6c01182970d56 0x46008805f007a))))) (q (q (q (q (w 0x14008802d04f5 0x124c6d9800880bf 0x201450a82b6818b 0x31405c80f28193) (w 0x546a981590832 0x130c2d9830b007e 0x2e6008827b000a 0x444c682bf04f5)) (q (w 0xd2062c0050172 0xfc11c84530916 0x9ec00284c30616 0x442d980b9018a) (w 0x9941f78ea0806b 0x15840b884930d06 0x29205cc0110556 0xaac05c8ea10a72))) (q (q (w 0x130c2d9803701ee 0x4402f8035001a 0x333a006c01104f6 0x17ac1558ea10192) (w 0xd4008800d006e 0x3544750400d80be 0x3413d40358556 0x26242b1400d8022)) (q (w 0x1b6c11b83ab02ba 0x18f40238d730d0e 0x130c02f800d14b2 0x42006c0110b66) (w 0x344aa4047809a 0xd602f8034809b 0x17e006805f012d 0xd40068079008d)))) (q (q (q (w 0x342fd804c801b 0x3402f8022801b 0x340118f7c801b 0x29640068f7c806b) (w 0x2c6c03c8034808f 0x2dda01ac011008e 0x14e461e40478bf6 0xd4008827b010e)) (q (w 0xd240c98902809b 0x27d435f87c1013a 0x13452e80f71442 0x252006c035001a) (w 0x22c13b40358a82 0x17e0068070809b 0x296403a805912c5 0x3400d805f052e))) (q (q (w 0x19c27387a080b3 0x288413d800f00ea 0x6c008805f052e 0x1aac3f789790fe2) (w 0x34021800d00b2 0x2422006c00d0072 0x13a007c8b50602 0x1704068401185d6)) (q (w 0x308a00ac005002a 0xbac155401b85d6 0x16617880488073 0x142c02fc0991ef9) (w 0x12033c005001a 0x284006405f80be 0xbbc463406780ce 0x1e6175891280eb)))))) (q (q (q (q (q (w 0x5c033c00d00ce 0x5c0268066802f 0x19a00bc0050132 0x2cbc69e404d8056) (w 0x1af413d88050516 0x38540268e010bf6 0x5c02c853b0996 0x5e0338023001a)) (q (w 0x3403d851700e9 0x5c0068b9b002e 0x6a42598b26802f 0x1f82026c72f0f26) (w 0xbac48440598ada 0xbc26580c100b2 0x17ec66087ff0072 0x19c01180b303ba))) (q (q (w 0x6c00680170022 0x347688017001a 0x5c0418039802e 0xc04024405980ce) (w 0xe400b800d009e 0x22406f804c8093 0x347c22184cb07ea 0x22ac2b68f3f1412)) (q (w 0x1ecc3df87db102e 0x1ffc2188301001e 0x3d0c13d8805100e 0x2bc2fd8cc104ee) (w 0x75c033802300b2 0x3400b80390492 0x2e34006c0a90092 0x34c101400f800a)))) (q (q (q (w 0x391c0bd80771db6 0x114002800d06ce 0x212007c00f00f6 0x341b3805f0742) (w 0xb47be4017800a 0x11c41e402d800a 0x2ec0b7812a8073 0x33dc03e82c10796)) (q (w 0x8c4bb83a10272 0xb4002830706ce 0x3e006800f002e 0x3df428780151261) (w 0x30c0378128802b 0x3cfc284849d0146 0x15b46028405037e 0xdc4a388810382))) (q (q (w 0x27d44d0893119aa 0x1fc43fb850f1442 0x212446b82b71226 0x5600a800f1da2) (w 0x15bc03980cf017d 0x3dc4a78add0342 0x3df200bc9f51442 0x3200ac071002a)) (q (w 0x1200ac01506ee 0xc14002402d8616 0x1160d78004806f 0x12023c1ad0009) (w 0xdbc002404986ce 0x1661508004809b 0x6a202fc2c10009 0x32ac00240678152))))) (q (q (q (q (w 0x1d6054813680e7 0x7203bcdab0009 0x25dc002401d8152 0x1609c800480f7) (w 0x2b8203ec585033d 0x242041c00f1da2 0x26c104804d00fa 0x8c02c85eb00ca)) (q (w 0xb40228d62809b 0x84023811080fb 0x8400b804a8043 0x244c14387f100fa) (w 0x80419b8df104a6 0x128403980610012 0x157c0bb826308f6 0x151416280510ac6))) (q (q (w 0x6ac00680590a72 0x2600a8023001e 0x8c004807915c1 0x340078015009a) (w 0x5e00a84f68013 0x193c2d580f91d69 0xfc029808f0c9a 0x17ec6154021805a)) (q (w 0x8400b402d802a 0xb403285eb001a 0x5540534017802a 0x2b7c1a084f70032) (w 0x14ec01680171da2 0x3402c85eb00ca 0x5e00a8009001e 0x42cd87890485)))) (q (q (q (w 0x34cc1fa829b059a 0x24242b68d1f0886 0x13ec029817f05d6 0x1f6c3df8ae103ba) (w 0x145c3d98039100e 0x14ec35e88050996 0x240078015002e 0x1af44028a151ece)) (q (w 0x5c004800f0a76 0xb629d80828033 0x2b8201cc53b0011 0x3c01780390036) (w 0x5c01680170032 0x5479040098012 0x380a00bc5fb0012 0x5b200cc0090046))) (q (q (w 0x24007890505d6 0x2628780170032 0x2400bc02300e1 0x6e00480708033) (w 0x3428b80210075 0x54032801b0012 0x2402140218bd6 0x9c03340218042)) (q (w 0x4b408f873300de 0x1bec00383f50532 0x15b422189c91a3e 0x16ac36e40079442) (w 0xbc04986470396 0x132c00d8007007a 0x1040278063001a 0x26843ed87ef0fe2))))))))) (q (q (q (q (q (q (w 0x1aac3fc86f90fee 0x3c00a80090022 0x10c010801903ae 0x49c03a40078012) (w 0x18c006831d1776 0x13c00a804104de 0x2b2a00cc00f0012 0x19d401e856d00fe)) (q (w 0x17fc00c838d00e2 0x268402080650bfa 0x1aac3fc86f90fee 0x7c00780150022) (w 0x6200dc009000e 0x664018d1f08e6 0x50403482110951 0x2dc400586990bb6))) (q (q (w 0x6401e8b831bbe 0x16ac1df81670ac2 0x1c436e838d074e 0x9bc008800d002e) (w 0x2402780150082 0x188c02184af001e 0x7c00d806d163e 0x28843ed86f9000e)) (q (w 0x1aac3f887f70ff2 0x4400a8041009e 0x3b24003c009001e 0xa2c53586d48013) (w 0x1403b805f008a 0xdc03d83a1017a 0x1600680070092 0x1c157814715d5)))) (q (q (q (w 0x140118a590a76 0x51c0b6400b8012 0x8c002800b01ee 0x35f2002c0070012) (w 0x38a005c1e9000e 0x140038a591736 0xaba006c0090046 0x9240b680070bf6)) (q (w 0x8c00280070516 0x2a006c00d0012 0x34004802301ee 0x160038013000a) (w 0x14126400780aa 0x2e00280028013 0x58c3ff400d8056 0x2d401186bf0996))) (q (q (w 0x71c52c82350aea 0x2c1bb805d0692 0x1c002800d048a 0x4600280fc801f) (w 0x1740408c85016d 0x4e002800704fe 0x17413983491545 0xddc0198235016a)) (q (w 0x914007800b14b2 0x360038005001a 0x3e00680050429 0x7200ac28b0015) (w 0x1ffc0fb83fb006a 0xc45548c571582 0x92c26587bd02c6 0x8c647805d0102))))) (q (q (q (q (w 0x18942ba808d0016 0x75c0e38015046a 0x3c0068005000e 0x66c26c81ea802f) (w 0x17417a80351cd2 0x323c51089f50f8e 0x2c0118acb0f7a 0x8d43128575011a)) (q (w 0x5c12781c7002a 0x34003800f000a 0x3c13980d4801b 0x41a00ac005000e) (w 0x272422183230306 0x1ecc3df87db0eca 0x201440387ff04d2 0xd241c783db02b6))) (q (q (w 0x71c02e8081149a 0x8c2fd800d048a 0x1c00780090006 0x16c2944017800a) (w 0x66003853b0996 0x117c312826d013d 0x1e4422180250032 0x1f2c058876b0e92)) (q (w 0x4b400087bf0fb6 0xfec40288070ffe 0x1af414d829907ea 0xc7429d81051986) (w 0x17ec2b68023002e 0x3412281c70006 0x240028007001e 0x1a001c5950003)))) (q (q (q (w 0x2a006c00f0bf6 0x8d200bc0011636 0x200dc017000a 0x20200ec00b021a) (w 0x33c4005401f800a 0x12cc58f824e8017 0x1e5c0058245005e 0x189c311801f04d6)) (q (w 0x201c3ed87ff0996 0x330c5498c3103e2 0x1ecc17a827f020a 0x3c29d81c9100a) (w 0x240008005001a 0x44003801b002e 0x63c08e80188003 0x9ac14d80cb01ce))) (q (q (w 0x4140c2800103c6 0x1e7c26586290c4e 0xbd461887ff0ed6 0xfd40e488050f66) (w 0xc13f853b1986 0x5c00280110012 0x6c007800d000e 0x55c04081028003)) (q (w 0x7ec25980570f2a 0x13ec02e8133092e 0x20243ff84cb0862 0x330c1fa8aed08e6) (w 0x1f2c4df824104fe 0x201c3ed8e95043e 0x20143d982f50002 0x24002853b0392)))))) (q (q (q (w 0x44007800d0036 0x1c4a001c017000e 0x4b40638101015a 0x1d14014806b0156) (w 0x116418e81fd0e92 0x90410f80030306 0xbd474a89bf0826 0xfd43d987db0f96)) (q (w 0x330c402880708e6 0x132c29d81c915da 0x24008800104fe 0x3c00d8017000a) (w 0x9fc00a800d000e 0xe0028011002e 0x134400e80130489 0x1400b800303c6))) (q (q (w 0x9ac3a2400b8022 0x60c005831d0432 0x1f2c17a8e95137e 0x201c3ff87b30fb6) (w 0x14ec0e48cc3100a 0x78c268800104fe 0x5c00280090006 0x44003801b001e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475784 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,(R (R Z1744 u106 106) u114 114),Z2767⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3976,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1204,(R u70 Z1941 70),(R Z2907 u128 128)⟩,⟨⟨Z584,(R Z4089 u63 63),Z584,Z584⟩,Z1394,(R Z2196 u59 59),Z3372⟩,⟨(R u1 Z795 1),Z1523,(R u121 Z2529 121),Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3908,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1071 6),Z1783,(R Z2805 u114 114)⟩,⟨⟨(R u65 Z405 65),Z4009,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1249 121),(R u71 Z1988 71),(R u121 Z2973 121)⟩,⟨⟨(R u6 Z638 6),Z4111,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1449,Z2283,Z3434⟩,⟨Z856,Z1564,Z2623,Z3733⟩⟩,⟨⟨⟨Z188,Z3933,Z188,Z188⟩,(R u7 Z1113 7),Z1831,Z2839⟩,⟨⟨(R Z473 u106 106),Z4032,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1316,(R u112 Z2051 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4154,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1481,Z2339,Z3515⟩,⟨(R u27 Z907 27),(R Z1613 u64 64),Z2692,Z3789⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3954,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1156 71),Z1883,Z2859⟩,⟨⟨(R u44 Z534 44),Z4054,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u27 Z1377 27),(R u121 Z2107 121),Z3318⟩,⟨(R u71 Z726 71),Z1502,(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3577⟩,⟨(R Z976 u52 52),(R u65 Z1673 65),(R Z2747 u125 125),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z1754,Z2777⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3980,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1214,(R u70 Z1949 70),(R Z2911 u128 128)⟩,⟨⟨Z596,Z4096,Z596,Z596⟩,Z1414,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3378⟩,⟨(R u1 Z811 1),Z1531,(R u50 Z2548 50),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1079,Z1794,Z2810⟩,⟨⟨Z421,Z4016,Z421,Z421⟩,(R u121 Z1261 121),(R u71 Z2000 71),Z3052⟩,⟨⟨(R u6 Z648 6),Z4127,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1455,(R Z2301 u61 61),Z3469⟩,⟨Z866,Z1576,(R Z2642 u123 123),Z3754⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3937 u63 63),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1127 7),(R Z1846 u108 108),Z2844⟩,⟨⟨(R u27 Z490 27),Z4038,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1320,(R u57 (R u42 Z2067 42) 57),Z3204⟩,⟨⟨(R u7 Z688 7),Z4158,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1485,(R u112 Z2358 112),Z3524⟩,⟨Z925,Z1630,(R Z2696 u114 114),Z3805⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3960,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1172,Z1895,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z556,Z4060,Z556,Z556⟩,(R u27 Z1381 27),(R u44 (R u42 Z2121 42) 44),Z3323⟩,⟨Z745,Z1509,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3593⟩,⟨Z998,(R u65 Z1682 65),(R Z2752 u125 125),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3899,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,Z1768,Z2787⟩,⟨⟨(R u1 Z376 1),Z3987,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1223 57),Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z610,Z4100,Z610,Z610⟩,Z1418,(R u44 (R u42 Z2227 42) 44),Z3385⟩,⟨(R u65 Z830 65),Z1537,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3921,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1093 70),Z1799,Z2819⟩,⟨⟨Z433,Z4022,Z433,Z433⟩,(R Z1291 u58 58),Z2014,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u70 Z661 70),(R Z4131 u63 63),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1466,(R (R Z2325 u111 111) u125 125),Z3491⟩,⟨(R Z894 u114 114),(R Z1585 u91 91),Z2678,Z3776⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3944,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1142 71),(R Z1850 u108 108),Z2849⟩,⟨⟨Z504,Z4044,Z504,Z504⟩,(R u27 Z1339 27),(R u57 Z2076 57),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u7 Z700 7),Z4162,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1491,(R u112 Z2369 112),Z3563⟩,⟨(R Z945 u91 91),(R Z1637 u128 128),Z2707,Z3823⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3968,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1184,(R u6 Z1912 6),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z570,Z4078,Z570,Z570⟩,(R u27 Z1385 27),(R u44 (R u42 Z2128 42) 44),Z3331⟩,⟨(R u112 Z772 112),Z1513,(R u57 (R u50 Z2496 50) 57),Z3610⟩,⟨Z1002,Z1693,Z2757,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3904,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1060 6),Z1775,(R Z2800 u114 114)⟩,⟨⟨(R u65 Z396 65),Z3997,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1968 7),(R u121 Z2942 121)⟩,⟨⟨(R Z627 u69 69),Z4107,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1422 u91 91),(R u44 (R u42 Z2238 42) 44),Z3403⟩,⟨Z845,(R u27 Z1546 27),(R (R Z2616 u52 52) u59 59),Z3696⟩⟩,⟨⟨⟨Z141,Z3929,Z141,Z141⟩,(R u70 Z1100 70),(R u44 Z1810 44),Z2835⟩,⟨⟨Z450,Z4028,Z450,Z450⟩,(R Z1295 u58 58),Z2043,Z3158⟩,⟨⟨(R u70 Z670 70),Z4137,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1477 u125 125),Z2329,Z3506⟩,⟨Z898,Z1608,Z2682,Z3783⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3948,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1150 71),Z1866,Z2855⟩,⟨⟨(R Z525 u91 91),Z4049,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R u27 Z1347 27) u59 59),(R u57 Z2083 57),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z714 71),(R Z4166 u63 63),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1496,Z2395,Z3570⟩,⟨Z952,(R u1 Z1647 1),Z2729,Z3828⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3972,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1196,(R u6 Z1925 6),Z2892⟩,⟨⟨(R Z578 u108 108),Z4085,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1389,(R (R u42 Z2142 42) u58 58),Z3339⟩,⟨(R u112 Z781 112),Z1518,(R u57 Z2505 57),Z3616⟩,⟨Z1019,(R u50 (R u42 Z1707 42) 50),Z2762,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,(R (R Z1745 u106 106) u114 114),Z2768⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3977 u63 63),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1207,(R u70 Z1944 70),Z2908⟩,⟨⟨Z586,Z4090,Z586,Z586⟩,Z1395,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3373⟩,⟨(R u1 Z798 1),Z1525,(R u121 Z2531 121),Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3912,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1074 6),Z1784,Z2806⟩,⟨⟨(R u65 Z411 65),Z4011,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1251 121),(R u71 Z1991 71),(R u121 Z2976 121)⟩,⟨⟨(R u6 Z642 6),(R Z4112 u63 63),(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1450 u61 61),Z2285,Z3441⟩,⟨(R u50 Z858 50),Z1569,Z2626,Z3735⟩⟩,⟨⟨⟨Z189,Z3934,Z189,Z189⟩,(R u7 Z1116 7),Z1837,Z2840⟩,⟨⟨Z474,Z4034,Z474,Z474⟩,Z1317,(R u112 Z2054 112),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u70 Z679 70),Z4155,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1482,(R u42 Z2346 42),Z3517⟩,⟨(R u27 Z913 27),Z1614,Z2693,Z3792⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3955,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1158,Z1886,Z2862⟩,⟨⟨(R u44 Z540 44),Z4057,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u27 Z1378 27),(R u121 Z2109 121),Z3319⟩,⟨(R u71 Z729 71),Z1505,(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3579⟩,⟨(R Z977 u52 52),(R u65 Z1675 65),(R Z2748 u125 125),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,Z1758,Z2781⟩,⟨⟨Z368,Z3981,Z368,Z368⟩,Z1215,(R u70 Z1950 70),(R u57 Z2926 57)⟩,⟨⟨Z599,Z4097,Z599,Z599⟩,Z1415,(R (R Z2222 u111 111) u123 123),Z3380⟩,⟨(R u65 Z821 65),Z1533,(R u50 Z2551 50),Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3916,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1086 70),Z1795,Z2812⟩,⟨⟨Z424,Z4018,Z424,Z424⟩,(R Z1263 u91 91),(R u71 Z2003 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4128,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,Z2307,Z3470⟩,⟨Z873,(R Z1581 u91 91),(R Z2644 u123 123),Z3756⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3938 u63 63),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1129 7),(R Z1847 u108 108),Z2845⟩,⟨⟨(R u27 Z493 27),Z4039,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1321,(R u57 (R u42 Z2070 42) 57),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u7 Z691 7),Z4159,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1487,(R u112 Z2359 112),Z3531⟩,⟨Z928,Z1634,(R Z2697 u114 114),Z3806⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3961,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1174,(R Z1900 u69 69),(R Z2882 u52 52)⟩,⟨⟨Z558,Z4061,Z558,Z558⟩,(R u27 Z1382 27),(R u42 Z2122 42),Z3325⟩,⟨Z751,Z1510,Z2488,Z3596⟩,⟨Z999,(R u65 Z1684 65),Z2753,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3901,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),Z1769,Z2788⟩,⟨⟨(R u1 Z379 1),Z3989,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1225 57),(R u7 Z1962 7),(R u121 Z2932 121)⟩,⟨⟨Z616,(R Z4101 u63 63),Z616,Z616⟩,Z1419,(R u44 Z2232 44),Z3386⟩,⟨(R u65 Z832 65),(R u27 Z1539 27),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3922,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1095 70),Z1800,(R Z2832 u63 63)⟩,⟨⟨(R u42 Z437 42),Z4023,(R u42 Z437 42),(R u42 Z437 42)⟩,(R Z1292 u58 58),(R Z2033 u48 48),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨(R u70 Z664 70),Z4134,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1468,(R (R Z2326 u111 111) u125 125),Z3495⟩,⟨(R Z895 u114 114),(R Z1586 u91 91),Z2679,Z3778⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3945,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1144 71),(R Z1851 u108 108),Z2850⟩,⟨⟨Z507,Z4045,Z507,Z507⟩,(R (R u27 Z1344 27) u59 59),(R u57 Z2078 57),(R Z3209 u125 125)⟩,⟨⟨(R u7 Z701 7),Z4163,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1492,(R u112 Z2371 112),Z3564⟩,⟨(R Z948 u91 91),(R Z1638 u128 128),(R Z2721 u61 61),Z3825⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3969,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1186,(R u6 Z1918 6),Z2886⟩,⟨⟨(R Z575 u108 108),Z4080,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1386,(R u44 (R u42 Z2130 42) 44),Z3333⟩,⟨(R u112 Z775 112),Z1514,(R u57 (R u50 Z2497 50) 57),Z3613⟩,⟨Z1003,(R u50 Z1696 50),(R u50 Z2758 50),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3905,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1063 6),Z1777,(R Z2801 u114 114)⟩,⟨⟨(R u65 Z399 65),Z4003,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1971 7),(R u121 Z2943 121)⟩,⟨⟨(R Z628 u69 69),Z4108,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1425 u91 91),(R u44 (R u42 Z2239 42) 44),Z3405⟩,⟨(R u50 Z849 50),(R Z1558 u63 63),(R (R Z2618 u52 52) u59 59),Z3708⟩⟩,⟨⟨⟨Z161,Z3930,Z161,Z161⟩,(R u70 Z1102 70),(R u44 Z1817 44),Z2836⟩,⟨⟨Z459,Z4029,Z459,Z459⟩,Z1306,(R u112 Z2045 112),Z3178⟩,⟨⟨(R u70 Z673 70),Z4138,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1478 u125 125),(R u42 Z2335 42),Z3509⟩,⟨(R u27 Z900 27),(R Z1609 u64 64),Z2683,Z3784⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3951,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),Z1869,Z2856⟩,⟨⟨(R Z526 u91 91),Z4050,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R u27 Z1348 27) u59 59),(R u121 Z2102 121),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R u71 Z717 71),(R Z4167 u63 63),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1497,(R (R Z2407 u48 48) u63 63),Z3572⟩,⟨(R Z973 u52 52),(R u1 Z1649 1),Z2736,Z3829⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3973,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1198,(R u70 Z1935 70),Z2897⟩,⟨⟨(R Z579 u108 108),Z4086,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1390,Z2170,Z3341⟩,⟨(R u112 Z784 112),Z1519,(R u57 Z2506 57),Z3617⟩,⟨Z1022,(R u50 (R u42 Z1710 42) 50),(R u50 Z2764 50),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,Z1746,(R u50 Z2770 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3978 u63 63),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1210,(R u70 Z1946 70),(R Z2909 u128 128)⟩,⟨⟨Z590,Z4092,Z590,Z590⟩,Z1412,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3375⟩,⟨(R u1 Z800 1),Z1526,(R u121 Z2532 121),Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3913,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1076 6),Z1786,Z2807⟩,⟨⟨(R u65 Z412 65),(R Z4013 u63 63),(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1252 121),(R u71 Z1994 71),(R u121 Z2979 121)⟩,⟨⟨(R u6 Z644 6),Z4123,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1451 u61 61),(R Z2297 u61 61),Z3445⟩,⟨(R u50 Z860 50),Z1570,Z2627,Z3737⟩⟩,⟨⟨⟨Z190,Z3935,Z190,Z190⟩,(R u7 Z1120 7),Z1841,Z2841⟩,⟨⟨(R u27 Z484 27),Z4035,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1318,Z2060,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z682,Z4156,Z682,Z682⟩,Z1483,(R u42 Z2348 42),Z3521⟩,⟨(R u27 Z916 27),Z1619,(R Z2694 u114 114),Z3801⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3956,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1163,Z1889,Z2863⟩,⟨⟨Z548,Z4058,Z548,Z548⟩,(R u27 Z1379 27),(R u44 (R u42 Z2118 42) 44),Z3320⟩,⟨(R Z735 u111 111),Z1506,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3589⟩,⟨Z991,(R u65 Z1676 65),(R Z2750 u125 125),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3897,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,Z1760,Z2782⟩,⟨⟨(R u1 Z370 1),Z3983,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1216,(R u70 Z1951 70),(R u57 Z2927 57)⟩,⟨⟨(R Z602 u5 5),Z4098,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1416,(R u44 (R u42 Z2225 42) 44),Z3382⟩,⟨(R u65 Z824 65),Z1534,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3919,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1089 70),Z1797,Z2813⟩,⟨⟨(R u42 Z428 42),Z4019,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1269,(R Z2005 u111 111),Z3093⟩,⟨⟨(R u6 Z651 6),Z4129,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1459,Z2309,Z3472⟩,⟨Z876,(R Z1582 u91 91),(R Z2645 u123 123),Z3763⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3939,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1130 7),Z1848,Z2846⟩,⟨⟨Z496,Z4042,Z496,Z496⟩,(R u27 Z1324 27),(R u57 (R u42 Z2072 42) 57),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u7 Z694 7),Z4160,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1488,Z2363,Z3548⟩,⟨Z931,(R Z1635 u128 128),Z2700,Z3817⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3962,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1178,(R Z1901 u69 69),(R Z2883 u64 64)⟩,⟨⟨Z559,(R Z4062 u63 63),Z559,Z559⟩,(R u27 Z1383 27),(R u42 Z2124 42),Z3327⟩,⟨(R Z761 u48 48),Z1511,(R u57 (R u50 Z2490 50) 57),Z3598⟩,⟨Z1000,(R u65 Z1685 65),(R u50 Z2754 50),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1053 u69 69),Z1773,Z2793⟩,⟨⟨(R u1 Z386 1),Z3991,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1226 57),(R u7 Z1965 7),(R u121 Z2933 121)⟩,⟨⟨Z622,Z4103,Z622,Z622⟩,Z1420,(R u44 Z2233 44),Z3388⟩,⟨(R u65 Z837 65),(R u27 Z1540 27),Z2594,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3927,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1097 70),Z1803,Z2833⟩,⟨⟨(R u42 Z440 42),Z4026,(R u42 Z440 42),(R u42 Z440 42)⟩,(R Z1293 u58 58),Z2038,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u70 Z667 70),Z4135,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1471,(R Z2327 u125 125),Z3496⟩,⟨(R Z896 u114 114),Z1587,Z2680,Z3780⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3946,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1146 71),Z1852,Z2853⟩,⟨⟨Z513,Z4046,Z513,Z513⟩,(R (R u27 Z1345 27) u59 59),(R u57 Z2080 57),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z703 7),(R Z4164 u63 63),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1493,(R Z2380 u106 106),Z3566⟩,⟨(R Z950 u91 91),(R Z1639 u128 128),(R Z2722 u61 61),Z3826⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3970,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1191,(R u6 Z1920 6),Z2888⟩,⟨⟨(R Z576 u108 108),Z4081,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1387,(R u44 (R u42 Z2132 42) 44),Z3335⟩,⟨Z777,Z1516,(R u57 Z2499 57),Z3614⟩,⟨Z1004,(R u50 (R u42 Z1701 42) 50),(R u50 Z2759 50),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3906,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1067 6),Z1778,(R Z2802 u114 114)⟩,⟨⟨(R u65 Z402 65),Z4005,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1234 57),(R u7 Z1977 7),(R u121 Z2944 121)⟩,⟨⟨Z633,Z4109,Z633,Z633⟩,Z1428,(R u44 Z2243 44),Z3410⟩,⟨(R u50 Z852 50),Z1562,(R (R Z2619 u52 52) u59 59),Z3713⟩⟩,⟨⟨⟨Z163,Z3931,Z163,Z163⟩,(R u70 Z1103 70),(R Z1822 u52 52),Z2837⟩,⟨⟨(R Z469 u106 106),Z4030,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1307,(R u112 Z2048 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z674 70),(R Z4139 u63 63),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1479 u125 125),(R u42 Z2336 42),Z3510⟩,⟨(R u27 Z903 27),(R Z1610 u64 64),Z2690,Z3786⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3952,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),(R Z1874 u5 5),Z2857⟩,⟨⟨Z527,Z4051,Z527,Z527⟩,Z1375,(R u121 Z2104 121),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R u71 Z720 71),Z1499,(R u112 Z2476 112),Z3574⟩,⟨(R Z974 u52 52),(R u1 Z1653 1),Z2738,Z3830⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3974,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1200,(R u70 Z1938 70),Z2904⟩,⟨⟨Z580,Z4087,Z580,Z580⟩,Z1392,(R u44 Z2175 44),Z3352⟩,⟨Z786,Z1520,(R u121 Z2525 121),Z3619⟩,⟨(R Z1025 u5 5),Z1720,(R u50 Z2765 50),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,Z1749,(R u50 Z2771 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3979,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1212,(R u70 Z1947 70),(R Z2910 u128 128)⟩,⟨⟨Z592,Z4093,Z592,Z592⟩,Z1413,(R (R Z2220 u108 108) u123 123),Z3376⟩,⟨(R u1 Z804 1),Z1528,(R Z2537 u114 114),Z3649⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3914,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1077 6),Z1789,Z2809⟩,⟨⟨Z417,Z4015,Z417,Z417⟩,(R u121 Z1260 121),(R u71 Z1997 71),(R (R Z2998 u106 106) u114 114)⟩,⟨⟨(R u6 Z647 6),Z4126,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1453 u61 61),(R Z2299 u61 61),Z3446⟩,⟨(R u50 Z863 50),Z1575,(R Z2641 u123 123),Z3739⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3936,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1124 7),Z1844,Z2843⟩,⟨⟨(R u27 Z486 27),Z4036,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1319,Z2064,Z3201⟩,⟨⟨Z686,(R Z4157 u63 63),Z686,Z686⟩,Z1484,(R u112 Z2357 112),Z3522⟩,⟨Z921,Z1621,(R Z2695 u114 114),Z3803⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3959,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1168,Z1892,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z554,Z4059,Z554,Z554⟩,(R u27 Z1380 27),(R u44 (R u42 Z2119 42) 44),Z3321⟩,⟨Z739,Z1508,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3591⟩,⟨Z994,(R u65 Z1679 65),(R Z2751 u125 125),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,Z1763,Z2783⟩,⟨⟨(R u1 Z373 1),Z3984,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 (R u27 Z1220 27) 57),Z1952,(R u57 Z2928 57)⟩,⟨⟨Z609,Z4099,Z609,Z609⟩,Z1417,(R u44 (R u42 Z2226 42) 44),Z3384⟩,⟨(R u65 Z828 65),(R u27 Z1535 27),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3920,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1091 70),Z1798,Z2818⟩,⟨⟨(R u42 Z431 42),Z4020,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1274,Z2011,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨(R u6 Z653 6),Z4130,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1460,(R (R Z2323 u111 111) u125 125),Z3488⟩,⟨Z882,(R Z1583 u91 91),(R Z2646 u123 123),Z3775⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3943,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1139 71),(R Z1849 u108 108),Z2847⟩,⟨⟨Z501,Z4043,Z501,Z501⟩,(R u27 Z1333 27),(R u57 (R u42 Z2074 42) 57),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u7 Z697 7),(R Z4161 u63 63),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1490,Z2365,Z3550⟩,⟨Z937,(R Z1636 u128 128),Z2704,Z3820⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3967,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1181,(R Z1903 u69 69),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z565,Z4077,Z565,Z565⟩,(R u27 Z1384 27),(R u42 Z2126 42),Z3328⟩,⟨Z771,Z1512,(R u57 (R u50 Z2493 50) 57),Z3602⟩,⟨Z1001,Z1687,Z2755,Z3858⟩⟩⟩,⟨⟨⟨⟨Z35,Z3903,Z35,Z35⟩,Z1057,Z1774,Z2794⟩,⟨⟨Z391,Z3995,Z391,Z391⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1967 7),(R u121 Z2934 121)⟩,⟨⟨Z625,Z4104,Z625,Z625⟩,Z1421,(R u44 (R u42 Z2237 42) 44),Z3390⟩,⟨Z840,(R u27 Z1545 27),(R (R Z2615 u52 52) u59 59),Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3928,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1099 70),(R u44 Z1804 44),Z2834⟩,⟨⟨Z448,Z4027,Z448,Z448⟩,(R Z1294 u58 58),(R u112 Z2042 112),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨(R u70 Z668 70),Z4136,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1476 u125 125),(R (R Z2328 u111 111) u125 125),Z3500⟩,⟨(R Z897 u114 114),Z1589,Z2681,Z3782⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3947,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1148 71),Z1860,Z2854⟩,⟨⟨(R Z521 u91 91),(R Z4047 u63 63),(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R u27 Z1346 27) u59 59),(R u57 Z2081 57),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z704 7),Z4165,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1494,Z2393,Z3568⟩,⟨Z951,(R u1 Z1644 1),(R Z2725 u61 61),Z3827⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3971,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1194,(R u6 Z1923 6),Z2891⟩,⟨⟨(R Z577 u108 108),Z4084,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1388,(R u42 Z2135 42),Z3337⟩,⟨(R u112 Z778 112),Z1517,(R u57 Z2502 57),Z3615⟩,⟨Z1013,(R u50 Z1705 50),(R u50 Z2760 50),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3907,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1069 6),Z1780,(R Z2804 u114 114)⟩,⟨⟨(R u65 Z403 65),Z4007,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1235 57),(R u7 Z1978 7),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R u6 Z635 6),Z4110,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1430,Z2276,Z3427⟩,⟨(R u50 Z854 50),Z1563,(R Z2620 u59 59),Z3719⟩⟩,⟨⟨⟨Z187,Z3932,Z187,Z187⟩,Z1105,Z1828,Z2838⟩,⟨⟨(R Z472 u106 106),(R Z4031 u63 63),(R Z472 u106 106),(R Z472 u106 106)⟩,Z1315,Z2049,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4153,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1480 u125 125),Z2337,Z3512⟩,⟨Z905,(R Z1612 u64 64),Z2691,Z3787⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3953,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),(R Z1875 u5 5),Z2858⟩,⟨⟨Z528,Z4053,Z528,Z528⟩,(R u27 Z1376 27),(R u121 Z2106 121),Z3317⟩,⟨(R u71 Z723 71),Z1500,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3575⟩,⟨(R Z975 u52 52),(R u65 Z1670 65),Z2745,Z3832⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3975,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1202,(R u70 Z1940 70),(R Z2906 u128 128)⟩,⟨⟨Z583,Z4088,Z583,Z583⟩,Z1393,(R u44 Z2177 44),Z3353⟩,⟨Z792,Z1522,(R u121 Z2528 121),Z3620⟩,⟨(R Z1027 u5 5),(R (R Z1743 u106 106) u114 114),(R u50 Z2766 50),Z3873⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
