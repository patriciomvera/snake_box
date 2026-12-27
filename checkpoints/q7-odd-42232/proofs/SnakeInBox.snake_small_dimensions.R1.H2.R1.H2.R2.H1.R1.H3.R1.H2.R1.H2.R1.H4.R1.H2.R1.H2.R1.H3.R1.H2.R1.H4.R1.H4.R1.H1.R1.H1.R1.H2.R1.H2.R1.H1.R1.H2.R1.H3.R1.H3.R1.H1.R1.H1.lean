import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2108727 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15436226662) (lf 155653) (lf 155653)) (lf 10994520702001000833058) (lf 101553901283135817486237712) (lf 745531)) (node (node (lf 663569) (lf 14227767368) (lf 663569) (lf 663569)) (lf 12282388627) (lf 6241869909) (lf 3277083)) (node (lf 13745439023113) (lf 4094124061) (lf 131407277777123) (lf 3391835)) (node (lf 14966841503) (lf 56630687883331) (lf 69826572574767) (lf 14228168788))) (node (node (node (lf 1613957) (lf 119856968712216) (lf 1613957) (lf 1613957)) (lf 90673421238059478307651620) (lf 119311307530389) (lf 140754603065566)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 846777897163456660) (lf 6376087639) (lf 3391797)) (node (lf 1269787) (lf 4228341791) (lf 136904835915945) (lf 3408231)) (node (lf 29140078370853) (lf 12175328513094859710530) (lf 140203773485263) (lf 1187975))) (node (node (node (lf 237585) (lf 16644374568) (lf 237585) (lf 237585)) (lf 3154468903) (lf 122610110881991) (lf 3416479)) (node (node (lf 99516339658901) (lf 139653681234026) (lf 99516339658901) (lf 99516339658901)) (lf 101717107974297) (lf 140202699612367) (lf 3375425)) (node (lf 4093911069) (lf 1144019321196232862) (lf 129207851638955) (lf 3506545)) (node (lf 56628540137507) (lf 14832738507) (lf 1657386792661942320) (lf 14362402902))) (node (node (node (lf 647185) (lf 117659958689846) (lf 647185) (lf 647185)) (lf 1450033) (lf 1794139) (lf 3211535)) (node (lf 84022336846697872777953286) (lf 105016045559987) (lf 193520355377184) (lf 3162443)) (node (lf 1302559) (lf 46734412128323) (lf 132507057873101) (lf 1187845)) (node (lf 1333091880732508168) (lf 14966989007) (lf 1859763) (lf 11275477032)))) (node (node (node (node (lf 9518817198302440767492) (lf 16107315312) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 14698586323) (lf 15906611389)) (node (node (lf 1712273) (lf 15704342600) (lf 1712273) (lf 1712273)) (lf 33538661720085) (lf 51133398294557) (lf 3309863)) (node (lf 1261025489527668744) (lf 11658617006051033448476) (lf 131407277777063) (lf 3440993)) (node (lf 2214830105) (lf 117661570228358) (lf 69826438291503) (lf 14630821978))) (node (node (node (lf 581639) (lf 16644243480) (lf 581639) (lf 581639)) (lf 15906218155) (lf 990910679573217476) (lf 17249067257)) (node (node (lf 46730922074131) (lf 139652339056726) (lf 46730922074131) (lf 46730922074131)) (lf 170428463505430) (lf 6376054863) (lf 3522869)) (node (lf 102814874558611) (lf 8523341879) (lf 136355549880488) (lf 3539303)) (node (lf 88253503491431971867082756) (lf 129207314784459) (lf 9372026984762366017742) (lf 11275395112))) (node (node (node (lf 1286289) (lf 12080185396) (lf 1286289) (lf 1286289)) (lf 7449600047) (lf 999917878962176150) (lf 3547567)) (node (lf 6641530511650192507012) (lf 136901614297241) (lf 1144036915530088654) (lf 3506497)) (node (lf 6241624093) (lf 4228259873) (lf 1062978719843958954) (lf 3187075)) (node (lf 127005338443943) (lf 14832738501) (lf 132507192107185) (lf 15436144742))) (node (node (node (lf 1695889) (lf 131953610063926) (lf 1695889) (lf 1695889)) (lf 7583703085) (lf 122610379350171) (lf 3326223)) (node (lf 100615985504407) (lf 103916399648923) (lf 7315431461) (lf 3375445)) (node (lf 4228112407) (lf 5704851525) (lf 16175177933) (lf 10201636888)) (node (lf 128105521160359) (lf 16040714443) (lf 141303956185273) (lf 12215001142)))) (node (node (node (node (lf 1089541) (lf 17046839422) (lf 1089541) (lf 1089541)) (lf 128655344107691) (lf 14698569875) (lf 15839494332)) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (lf 103916265447603) (lf 14832853205) (lf 3457321)) (node (lf 119309428007063) (lf 12685107373) (lf 131407143297191) (lf 3539297)) (node (lf 88521290514576) (lf 40136939708425) (lf 132507192090799) (lf 15704563818))) (node (node (node (lf 1630343) (lf 102265856147496) (lf 1630343) (lf 1630343)) (lf 12684992677) (lf 990910679573102740) (lf 141304291852528)) (node (node (lf 46732801155093) (lf 16644784218) (lf 46732801155093) (lf 46732801155093)) (lf 105015777091751) (lf 8523603999) (lf 3473719)) (node (lf 120407194820755) (lf 105015911309487) (lf 131407546245347) (lf 3342701)) (node (lf 98967590576260) (lf 1679437) (lf 9372026984762097385646) (lf 12214919222))) (node (node (node (lf 1417349) (lf 126455917625396) (lf 1417349) (lf 1417349)) (lf 16040468655) (lf 136903762043093) (lf 3227913)) (node (lf 1237015) (lf 136901614182553) (lf 1144036915261587614) (lf 3490115)) (node (lf 14832345243) (lf 1441185969645944864) (lf 62129722712141) (lf 3383707)) (node (lf 1035923583082487942) (lf 1695823) (lf 141303419314385) (lf 16107233392))) (node (node (node (lf 1433759) (lf 116560715481146) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 122610245066907) (lf 3227927)) (node (lf 118208171532435) (lf 855787295844221098) (lf 195720318058532) (lf 3490133)) (node (lf 10805829783) (lf 116561924366468) (lf 62129856929895) (lf 12080685108)) (node (lf 128105521225897) (lf 8781650092566125297862) (lf 140754200363192) (lf 1187912)))) (node (node (node (node (lf 565253) (lf 102264782405656) (lf 565253) (lf 565253)) (lf 7315267629) (lf 186923151433796) (lf 141304358887647)) (node (node (lf 10403111059) (lf 131955623329876) (lf 10403111059) (lf 10403111059)) (lf 846777897163571364) (lf 14832804045) (lf 3195179)) (node (lf 7969714099905612644488) (lf 851282596235411612) (lf 1071984270166769830) (lf 3457381)) (node (lf 1306066984232058915) (lf 1477224663142154248) (lf 140203907735727) (lf 2031749))) (node (node (node (lf 79791760533807327459983364) (lf 119858042454056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 188022797295638) (lf 3219847)) (node (node (lf 117108257235091) (lf 16644882534) (lf 117108257235091) (lf 117108257235091)) (lf 828762948696850582) (lf 69825364418591) (lf 3391803)) (node (lf 981871590655615122) (lf 140200551866527) (lf 130307900334251) (lf 3408241)) (node (lf 30239724216359) (lf 7315529805) (lf 62129856946225) (lf 1105992))) (node (node (node (lf 1679533) (lf 139650057355316) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 136354006221012) (lf 3260685)) (node (lf 47830836387863) (lf 1116994424628641944) (lf 193520355475536) (lf 3424585)) (node (lf 12684861589) (lf 5033730115) (lf 7584194637) (lf 3539327)) (node (lf 26940786663461) (lf 6375989319) (lf 9445818464107209818288) (lf 17046757502))) (node (node (node (lf 1187857) (lf 128655343566906) (lf 1187857) (lf 1187857)) (lf 12282405043) (lf 999920078253801626) (lf 3424537)) (node (lf 7895918115861830975622) (lf 855786745484361882) (lf 196819964190790) (lf 3424599)) (node (lf 12819095707) (lf 47834058006599) (lf 69826572574823) (lf 12483338298)) (node (lf 8560118005452542083208) (lf 5436448841) (lf 1040475) (lf 14362484822))))) (node (node (node (node (node (lf 286739) (lf 15704342545) (lf 286739) (lf 286739)) (lf 10994736881380318609451) (lf 114912791199888) (lf 17248919773)) (node (node (lf 1187977) (lf 14362001480) (lf 1187977) (lf 1187977)) (lf 12550824083) (lf 6241869901) (lf 3391779)) (node (lf 1261025489527685140) (lf 33539064504349) (lf 128108608643271) (lf 3318163)) (node (lf 1318945) (lf 56630687948871) (lf 69826438324327) (lf 14362001413))) (node (node (node (lf 73735) (lf 126454038577176) (lf 73735) (lf 73735)) (lf 11879686315) (lf 121510599237829) (lf 140754603065534)) (node (node (lf 7748434236364146507923) (lf 128657222615126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 6376087631) (lf 3424565)) (node (lf 10404224882845128286226) (lf 8523341883) (lf 136905372803241) (lf 3424615)) (node (lf 3020234789) (lf 12175328519692063703115) (lf 140203773485231) (lf 10200743943))) (node (node (node (lf 368657) (lf 139649252048936) (lf 368657) (lf 368657)) (lf 7449468971) (lf 122610110881943) (lf 3449251)) (node (node (lf 117108525703317) (lf 16644964464) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297269) (lf 140202699612319) (lf 3408193)) (node (lf 6241394717) (lf 1144019320927797406) (lf 1071986469458690250) (lf 3539313)) (node (lf 56628540203047) (lf 15906480331) (lf 1657386792527724592) (lf 14630469639))) (node (node (node (lf 9961593105864873607174) (lf 119858981978166) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719401) (lf 12765570287955624935450) (lf 3244303)) (node (lf 84023517438318590189256710) (lf 105016045559979) (lf 193520221159456) (lf 3195211)) (node (lf 2214846487) (lf 5704818755) (lf 132507057873069) (lf 1089553)) (node (lf 1333091880732491784) (lf 16040730831) (lf 1728691) (lf 12080021521)))) (node (node (node (node (lf 1204357) (lf 2031633) (lf 1204357) (lf 1204357)) (lf 129205167055019) (lf 14295916691) (lf 17181802716)) (node (node (lf 1204243) (lf 16107044936) (lf 1204243) (lf 1204243)) (lf 169328817643556) (lf 6241820749) (lf 3375401)) (node (lf 101715094462613) (lf 103916399665325) (lf 131407143526599) (lf 3473761)) (node (lf 2214830105) (lf 126457663250566) (lf 110621361574202983892762670) (lf 15435874309))) (node (node (node (lf 1122439) (lf 139648178307096) (lf 1122439) (lf 1122439)) (lf 11879686309) (lf 990910679573217428) (lf 17249067249)) (node (node (lf 46732801122323) (lf 126458467762266) (lf 46732801122323) (lf 46732801122323)) (lf 170427993604118) (lf 8523604055) (lf 3359031)) (node (lf 120407060603027) (lf 8523341871) (lf 1925227) (lf 3391851)) (node (lf 99517413531813) (lf 129207314800843) (lf 9372026984762366017710) (lf 12080021511))) (node (node (node (lf 1417361) (lf 116560312827956) (lf 1417361) (lf 1417361)) (lf 11879702699) (lf 972895731106496662) (lf 3383707)) (node (lf 7822122132367603810436) (lf 101716973658265) (lf 1004422578034032798) (lf 3522881)) (node (lf 10805813403) (lf 1441185969645944864) (lf 1071985919098699946) (lf 3219847)) (node (lf 127005875314855) (lf 15906480325) (lf 141303419363561) (lf 15704342535))) (node (node (node (lf 1302663) (lf 16644489270) (lf 1302663) (lf 1302663)) (lf 7583703081) (lf 121510733439179) (lf 3391763)) (node (lf 118208171548823) (lf 103916399583387) (lf 23891640388) (lf 3391829)) (node (lf 6375596055) (lf 5704884293) (lf 16175177901) (lf 11274616837)) (node (lf 128104447402121) (lf 14966972615) (lf 141303956054201) (lf 12482723857)))) (node (node (node (node (lf 73733) (lf 92369177608216) (lf 73733) (lf 73733)) (lf 1417261) (lf 981902380739747986) (lf 2089087)) (node (node (lf 10403094675) (lf 119860995244116) (lf 10403094675) (lf 10403094675)) (lf 103915996995733) (lf 121510733455517) (lf 3506473)) (node (lf 119307280490633) (lf 12685107357) (lf 1071984270166999238) (lf 3375461)) (node (lf 88521290481808) (lf 1477224663142154308) (lf 140203907735783) (lf 16107044869))) (node (node (node (lf 1122313) (lf 11274879016) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 1761367) (lf 3162371)) (node (node (lf 46732801187861) (lf 139652607492186) (lf 46732801187861) (lf 46732801187861)) (lf 105015642742935) (lf 52232909938767) (lf 3506487)) (node (lf 120409073901723) (lf 105015911309471) (lf 131407546245323) (lf 3285391)) (node (lf 1368103) (lf 5167996997) (lf 9372022478413690945710) (lf 12482723847))) (node (node (node (lf 1679493) (lf 128654940913716) (lf 1679493) (lf 1679493)) (lf 11745452199) (lf 119311441764505) (lf 3178765)) (node (lf 30238247673875) (lf 833265998702641304) (lf 6376104017) (lf 3342663)) (node (lf 10805813397) (lf 175926021586976) (lf 62129722712109) (lf 3441023)) (node (lf 1035927981128999046) (lf 5436465223) (lf 9445818464107210014928) (lf 2031623))) (node (node (node (lf 1695903) (lf 117660227125306) (lf 1695903) (lf 1695903)) (lf 797232803100295312) (lf 122610245001371) (lf 3277079)) (node (lf 118209782145171) (lf 855787295844221082) (lf 195720318058532) (lf 3539285)) (node (lf 12819112095) (lf 1630279) (lf 69826572574827) (lf 12214255621)) (node (lf 128104984289417) (lf 1712209) (lf 140754200232120) (lf 14227767313)))) (node (node (node (node (lf 1122437) (lf 10201137176) (lf 1122437) (lf 1122437)) (lf 4094009381) (lf 186923151433748) (lf 141304358887615)) (node (node (lf 12013723795) (lf 16644735060) (lf 12013723795) (lf 12013723795)) (lf 846777897163571348) (lf 14832803997) (lf 3309867)) (node (lf 7969822186296669536392) (lf 1564735) (lf 1071983720075411622) (lf 3506533)) (node (lf 1351717) (lf 1477224663142137864) (lf 140203773485287) (lf 17046683653))) (node (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 188022327394326) (lf 3227907)) (node (node (lf 99516339626131) (lf 139653412798566) (lf 99516339626131) (lf 99516339626131)) (lf 855785096552431766) (lf 122610245099727) (lf 3195197)) (node (lf 981886983952629915) (lf 140200551833775) (lf 130307900137643) (lf 3441009)) (node (lf 56628003282983) (lf 6241755205) (lf 1657386792662171728) (lf 14227767303))) (node (node (node (lf 918828892453732484) (lf 102266795671606) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 119311374647448) (lf 3293453)) (node (lf 47832447000599) (lf 1116994424494424216) (lf 1585318752055590944) (lf 3457353)) (node (lf 14832345237) (lf 1450199766641705027) (lf 7584194605) (lf 1105925)) (node (lf 22542605918217) (lf 7449731143) (lf 9445818464106941382832) (lf 10200743953))) (node (node (node (lf 139273) (lf 131953878499386) (lf 139273) (lf 139273)) (lf 12550840499) (lf 990912328639266970) (lf 3473689)) (node (lf 7896026205551489900678) (lf 1548349) (lf 196819964190758) (lf 3473751)) (node (lf 14966579355) (lf 56630151028807) (lf 62129856897103) (lf 589829)) (node (lf 8560118009301034123400) (lf 62127843418185) (lf 1040443) (lf 14630469649))))) (node (node (node (node (node (lf 548883) (lf 15704662122) (lf 548883) (lf 548883)) (lf 102816082665643) (lf 131955422773392) (lf 17248919741)) (node (node (lf 1319057) (lf 14630469704) (lf 1319057) (lf 1319057)) (lf 837769598330101906) (lf 6241869853) (lf 3227941)) (node (lf 1261021641035644936) (lf 4094074925) (lf 128108608643239) (lf 3375457)) (node (lf 2214846489) (lf 98531217821735768159698950) (lf 61030076833839) (lf 14362386518))) (node (node (node (lf 188423) (lf 128653061865496) (lf 188423) (lf 188423)) (lf 11611234469) (lf 121510599237781) (lf 140754602934462)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 8523604059) (lf 3473717)) (node (lf 10404369013426501156891) (lf 4228309039) (lf 136355549880550) (lf 3457383)) (node (lf 3557105701) (lf 120410416455883) (lf 140203773452495) (lf 10201653272))) (node (node (node (lf 630801) (lf 100067638165556) (lf 630801) (lf 630801)) (lf 4228243495) (lf 122609976533143) (lf 3482023)) (node (node (lf 117110136316053) (lf 139654083887216) (lf 117110136316053) (lf 117110136316053)) (lf 101717107875993) (lf 140202699579599) (lf 3440961)) (node (lf 4093878293) (lf 4228358193) (lf 1071986469458690218) (lf 3252619)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 132507192107241) (lf 14630838362))) (node (node (node (lf 1302673) (lf 126456051843126) (lf 1302673) (lf 1302673)) (lf 7583703087) (lf 122610379350227) (lf 3260687)) (node (lf 100615582834835) (lf 105016045559963) (lf 15772475619) (lf 3342667)) (node (lf 4228128799) (lf 46734412161093) (lf 15906726093) (lf 1187973)) (node (lf 101716168335525) (lf 13893198023) (lf 15168323762) (lf 12080783412)))) (node (node (node (node (lf 1204359) (lf 2031761) (lf 1204359) (lf 1204359)) (lf 102266259734699) (lf 14698602707) (lf 17181802684)) (node (node (lf 1543675923) (lf 2031688) (lf 1543675923) (lf 1543675923)) (lf 169328817643540) (lf 6241820701) (lf 3408169)) (node (lf 119307817394327) (lf 103916399665309) (lf 131407143526567) (lf 3490145)) (node (lf 270365) (lf 126458200121478) (lf 132507192090855) (lf 15436128358))) (node (node (node (lf 1237127) (lf 98967321215016) (lf 1237127) (lf 1237127)) (lf 12685025453) (lf 972894631594852500) (lf 141304358969585)) (node (node (lf 29139004497941) (lf 128657491050586) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973036613654) (lf 6376054815) (lf 3408183)) (node (lf 120409073885339) (lf 8523341855) (lf 7449976939) (lf 3441003)) (node (lf 94569275629700) (lf 119860593524939) (lf 8855513644349823500462) (lf 12080701492))) (node (node (node (lf 1679505) (lf 117659824472116) (lf 1679505) (lf 1679505)) (lf 11879702695) (lf 999917878962077846) (lf 3178761)) (node (lf 7822230220957683957892) (lf 136901614280873) (lf 1144036915530088606) (lf 3547567)) (node (lf 10537361557) (lf 175926021685296) (lf 1941613) (lf 3416479)) (node (lf 127005875364007) (lf 15906611405) (lf 141303419347177) (lf 15704580202))) (node (node (node (lf 1433735) (lf 139650191573046) (lf 1433735) (lf 1433735)) (lf 97318524526761) (lf 121510733439131) (lf 3227925)) (node (lf 118209782161559) (lf 105015911276715) (lf 23891640356) (lf 3424597)) (node (lf 6375858207) (lf 13691822212) (lf 1080994218401956012) (lf 11275378728)) (node (lf 128104984289445) (lf 16040714439) (lf 136904835801273) (lf 12483436602)))) (node (node (node (node (lf 172037) (lf 98966247473176) (lf 172037) (lf 172037)) (lf 3288703013) (lf 1744981) (lf 69826438225983)) (node (node (lf 12013707411) (lf 126458065109076) (lf 12013707411) (lf 12013707411)) (lf 103916265447573) (lf 14832853197) (lf 3522857)) (node (lf 119309428007061) (lf 12685058221) (lf 1071984270166999206) (lf 3391845)) (node (lf 2617548835) (lf 12101424440460528091144) (lf 132507192058063) (lf 16107217008))) (node (node (node (lf 40134926082057) (lf 116559507521576) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 52232641372183) (lf 3187075)) (node (node (lf 83417800140907063963435012) (lf 128658296356966) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 855785096552530086) (lf 69825364451415) (lf 3522871)) (node (lf 120409073868947) (lf 140200551866551) (lf 131407546245291) (lf 3342703)) (node (lf 30239321546787) (lf 5436448837) (lf 1974385) (lf 12483354682))) (node (node (node (lf 1417373) (lf 131953475846196) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 136903762043033) (lf 3195149)) (node (lf 47830433718291) (lf 1116994424628740264) (lf 6376005665) (lf 3375433)) (node (lf 12684894365) (lf 175925887369248) (lf 7315742797) (lf 3473791)) (node (lf 1035927981531652230) (lf 5302214727) (lf 9445818464107210014896) (lf 2031751))) (node (node (node (lf 1695919) (lf 119859250413626) (lf 1695919) (lf 1695919)) (lf 1080961229026328720) (lf 999920078253867210) (lf 3375385)) (node (lf 118209782210711) (lf 855787295844155546) (lf 1892455) (lf 3359063)) (node (lf 14966595743) (lf 47833655337027) (lf 62129856929871) (lf 12214902838)) (node (lf 6789194545579406164104) (lf 5436465225) (lf 136904768684216) (lf 14228267092)))) (node (node (node (node (lf 1220741) (lf 116558433779736) (lf 1220741) (lf 1220741)) (lf 7315234853) (lf 186922681532436) (lf 141304358756543)) (node (node (lf 14161207443) (lf 139652204838996) (lf 14161207443) (lf 14161207443)) (lf 828761849185206420) (lf 995415378645057692) (lf 3440941)) (node (lf 7969822190145161576584) (lf 4228341815) (lf 136905372803303) (lf 3539301)) (node (lf 2751766563) (lf 1663051) (lf 131407411994831) (lf 17046741118))) (node (node (node (lf 684626317392527492) (lf 128654135607336) (lf 684626317392527492) (lf 684626317392527492)) (lf 4228259887) (lf 1540282755446259734) (lf 3326211)) (node (node (lf 117108525670547) (lf 131957099724906) (lf 117108525670547) (lf 117108525670547)) (lf 855784546461073558) (lf 140202699612375) (lf 3277117)) (node (lf 1286173) (lf 140200551833759) (lf 131407411962059) (lf 3457393)) (node (lf 56628540153895) (lf 7315628109) (lf 1657386792662171696) (lf 14228185172))) (node (node (node (lf 253969) (lf 12214403126) (lf 253969) (lf 253969)) (lf 16040583343) (lf 136354006220952) (lf 3326221)) (node (lf 47832446984211) (lf 1531963) (lf 193520355475488) (lf 3490121)) (node (lf 14832607389) (lf 1613893) (lf 13429734148749316948012) (lf 1089543)) (node (lf 1333091880732508196) (lf 7449862223) (lf 9445818463007429755056) (lf 10201735192))) (node (node (node (lf 270353) (lf 16644522042) (lf 270353) (lf 270353)) (lf 12148170899) (lf 999919527894007962) (lf 3490073)) (node (lf 7896026205551422750854) (lf 4094124085) (lf 1612349146650951718) (lf 3490135)) (node (lf 12819095703) (lf 56630687899719) (lf 62129856897071) (lf 1089608)) (node (lf 8560118009301034107016) (lf 7583965261) (lf 876635) (lf 14630920282))))) (node (node (node (node (node (lf 548899) (lf 16107044881) (lf 548899) (lf 548899)) (lf 129204361732267) (lf 14430150867) (lf 17248788669)) (node (node (lf 1450129) (lf 15435874376) (lf 1450129) (lf 1450129)) (lf 1482805) (lf 51133398294605) (lf 3211559)) (node (lf 1261025489527685128) (lf 4094074909) (lf 131407277777095) (lf 3408225)) (node (lf 270367) (lf 127008023109831) (lf 69826438291535) (lf 14630469637))) (node (node (node (lf 319495) (lf 131951596797976) (lf 319495) (lf 319495)) (lf 12684992683) (lf 121510330671253) (lf 140203706269886)) (node (node (lf 29138736029715) (lf 16644751446) (lf 29138736029715) (lf 29138736029715)) (lf 170428463505446) (lf 6376087583) (lf 3506485)) (node (lf 120407194837147) (lf 4228309023) (lf 131957033582760) (lf 3506535)) (node (lf 3557138469) (lf 129206509478091) (lf 140203773452463) (lf 11274616839))) (node (node (node (lf 9887797121271134814212) (lf 102266661453876) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468967) (lf 999917878962176198) (lf 3514795)) (node (node (lf 117110136348821) (lf 17047683198) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297257) (lf 140202699579551) (lf 3473729)) (node (lf 6241361941) (lf 4228358177) (lf 1071986469458493610) (lf 3449251)) (node (lf 100617059377319) (lf 15906513101) (lf 132507192107217) (lf 15435874311))) (node (node (node (lf 1433745) (lf 128655075131446) (lf 1433745) (lf 1433745)) (lf 3288703017) (lf 122610379350219) (lf 3293455)) (node (lf 118207768879251) (lf 103916399648939) (lf 15705358563) (lf 3342673)) (node (lf 6375612447) (lf 5167980613) (lf 15906726061) (lf 10200743941)) (node (lf 128104447402149) (lf 14966972619) (lf 141303956185305) (lf 12214255633)))) (node (node (node (node (lf 9798992004) (lf 17046683665) (lf 9798992004) (lf 9798992004)) (lf 128654538801323) (lf 14430134419) (lf 17181671612)) (node (node (lf 1234000593027235859) (lf 17046683720) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 169328347742228) (lf 121510733455565) (lf 3424553)) (node (lf 119307280507017) (lf 12685107381) (lf 127008828350631) (lf 3514795)) (node (lf 270361) (lf 44535120453701) (lf 140203907735787) (lf 15704342533))) (node (node (node (lf 1368199) (lf 100066832859176) (lf 1368199) (lf 1368199)) (lf 15906250925) (lf 990909030104334484) (lf 17249018097)) (node (node (lf 46731190542357) (lf 131956025983066) (lf 46731190542357) (lf 46731190542357)) (lf 101717107957927) (lf 8523604047) (lf 3424567)) (node (lf 102815008776339) (lf 69823216705591) (lf 13355938164705535279146) (lf 3506539)) (node (lf 98967322140804) (lf 128656686547147) (lf 9372026984762365821102) (lf 12214255623))) (node (node (node (lf 1286277) (lf 119858847760436) (lf 1286277) (lf 1286277)) (lf 12819243183) (lf 999917328870719638) (lf 3211529)) (node (lf 7822230220957885309060) (lf 136901614280857) (lf 1144036915530023070) (lf 3424579)) (node (lf 12684861595) (lf 175926021685280) (lf 7584194667) (lf 3359103)) (node (lf 819750800968704134) (lf 8707854109071898132676) (lf 132507057856721) (lf 16107044871))) (node (node (node (lf 1695879) (lf 12482838586) (lf 1695879) (lf 1695879)) (lf 132503030849705) (lf 121510733373595) (lf 3211543)) (node (lf 100615985488019) (lf 105015911276699) (lf 23891312676) (lf 3473749)) (node (lf 10805829787) (lf 14228693124) (lf 1957999) (lf 12080021509)) (node (lf 128104447385737) (lf 16040845519) (lf 140754200363224) (lf 589841)))) (node (node (node (node (lf 303109) (lf 100065759117336) (lf 303109) (lf 303109)) (lf 4094042157) (lf 51132995510293) (lf 1720444884026638398)) (node (node (lf 14161191059) (lf 128657088397396) (lf 14161191059) (lf 14161191059)) (lf 103915996881045) (lf 14832853149) (lf 3162411)) (node (lf 6789122479188201341064) (lf 12685058205) (lf 1044962122311188646) (lf 3424613)) (node (lf 2886000675) (lf 1477220814650114056) (lf 140203907735759) (lf 2031621))) (node (node (node (lf 79790579942186610048679940) (lf 117659019165736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8707709976289488486564) (lf 188022797295686) (lf 3195139)) (node (node (lf 99516071190675) (lf 131956831289446) (lf 99516071190675) (lf 99516071190675)) (lf 855785096552530070) (lf 69825364418639) (lf 3359035)) (node (lf 837756402579759250) (lf 140200551866543) (lf 130307900334283) (lf 3375473)) (node (lf 56627600613411) (lf 6241787981) (lf 62129856946257) (lf 589831))) (node (node (node (lf 1679517) (lf 16644472884) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 136903762026649) (lf 3244301)) (node (lf 30238650343447) (lf 1116994424628740248) (lf 6241787937) (lf 3408201)) (node (lf 14832378013) (lf 4765294659) (lf 7315742765) (lf 3506559)) (node (lf 1384489) (lf 6375989323) (lf 8892402629997261095088) (lf 17046683655))) (node (node (node (lf 927837191354318982) (lf 126456320278586) (lf 927837191354318982) (lf 927837191354318982)) (lf 1080961229026295952) (lf 999920078253867162) (lf 3408153)) (node (lf 6715326495144419672198) (lf 846779546229620890) (lf 61029808136231) (lf 3408215)) (node (lf 10671579287) (lf 56629748359235) (lf 62129856929839) (lf 12482723845)) (node (lf 8560081976655523119240) (lf 7583965263) (lf 1040491) (lf 14362001425)))) (node (node (node (node (lf 1351813) (lf 117657945423896) (lf 1351813) (lf 1351813)) (lf 7315365933) (lf 1531274456545656852) (lf 140203773386943)) (node (node (lf 12013756563) (lf 119861129461846) (lf 12013756563) (lf 12013756563)) (lf 846776247694688404) (lf 1826911) (lf 3375413)) (node (lf 7969822190145161560200) (lf 4228341807) (lf 132506789404841) (lf 3359079)) (node (lf 3557072931) (lf 12175256455500821782594) (lf 131407411994799) (lf 1187847))) (node (node (node (lf 756683911430455428) (lf 131952670539816) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449485359) (lf 119311441748119) (lf 3350935)) (node (node (lf 117110136283283) (lf 16644915306) (lf 117110136283283) (lf 117110136283283)) (lf 101717107974313) (lf 122610245099679) (lf 3350935)) (node (lf 2214830101) (lf 860289795624386718) (lf 131407411962027) (lf 3482023)) (node (lf 56628003266595) (lf 13758980293) (lf 13577312605488510795824) (lf 14362001415))) (node (node (node (lf 385041) (lf 116560447045686) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 136354006204568) (lf 3162383)) (node (lf 47832447049751) (lf 11584834534455803985946) (lf 1585318752055590944) (lf 3539273)) (node (lf 8117414157133615939732) (lf 4899512387) (lf 16175177963) (lf 1106053)) (node (lf 1333088032240467976) (lf 14027448523) (lf 1859795) (lf 11274616849))) (node (node (node (lf 401425) (lf 139650460008506) (lf 401425) (lf 401425)) (lf 12550856883) (lf 1810525) (lf 3522841)) (node (lf 1253401) (lf 4094124077) (lf 196819494158374) (lf 3539287)) (node (lf 14966579351) (lf 47834057990211) (lf 69826572574799) (lf 14227767301)) (node (lf 1400875) (lf 7583965257) (lf 876603) (lf 15435874321))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232609b800b00b5 0x145a465c0c50859 0x3b422548cd8396 0x2346207800e919f) (w 0x1982469c66100c5 0x2403186370e96 0x235e0e081c311ab 0x11d2466c5e11199)) (q (w 0x16a46cc3ab0982 0x13e246dc5670aca 0x18a431148dd8e3e 0x2386314862091bf) (w 0x194a471c7510d55 0x239602386330e92 0x18cc00448e78012 0x23a62b884fa8c67))) (q (q (w 0x18e602386390ca9 0x18a431246558cc2 0x23ae141800e8cc3 0x16a476c31311b5) (w 0x104400748ef892a 0x240d388e491e3 0x23ce32588dc91cb 0x106447ac64b0dd1)) (q (w 0xdf41b488dd11ef 0x23e6055841a91bb 0xa3247dc4e50bc9 0x1da47ec6410d42) (w 0x1bd247fc4c30982 0x10e420d88f591ea 0x240e06d80b11203 0x1062482c1bd054d)))) (q (q (q (w 0x36c154490786d2 0x242e32287189213 0x11da486c13508ed 0x1792487c2f30302) (w 0x131c31349118816 0x29420d49138672 0x245e39f8724922b 0xa9c27d89198d62)) (q (w 0x37c06e88d69237 0x247e3158620923b 0xd7427749218b2e 0xce419b80769247) (w 0x249e10282f4924b 0xba62f182e908ed 0x1a2a494c3c30c15 0x77438f892b8ea2))) (q (q (w 0x6f40d284fb125b 0x8a402d492f84d6 0x18b431049318786 0x24d612e80769267) (w 0x1da49bc58d0a95 0x24d249cc5a707da 0x1144224493587da 0xf04494493b880e)) (q (w 0x24f61b484ee9253 0x1a7c49fc7510e3d 0x9e416182b89283 0x25162c985da9287) (w 0x12ce2598383086d 0xe0c21b83dd09f1 0x252632386dc928f 0xa3a4a5c71509dd))))) (q (q (q (q (w 0x1ada4a6c017002a 0xa0400746b78c96 0x252e320894a929f 0x113a4a8c37b09f1) (w 0x1d1c39d4953897a 0x255e3a8874e92ab 0x13bc4acc90b0d49 0xb342fa495b851e)) (q (w 0x257e3a686ea92bb 0x1c3c35349618dae 0x259614789638de2 0x1c644b3c73f0ddd) (w 0x1bc24b5c41d12d3 0xafc15c496d8c8e 0x1a84147496f84f2 0x166403b49718e9a))) (q (q (w 0x19243544973898e 0x25de2b7851492eb 0x11224bcc4bf089d 0x238c34f497b893e) (w 0x25fe203844a92fb 0x1a2c0ef498188a2 0x10724c1c6ab0c96 0x17ca4c2c019002a)) (q (w 0x164c311498788a2 0x12ec1d5847c9313 0x1a4632286909317 0x263613c82c3056d) (w 0xbca4c7c41d0efd 0x148c3c94991861e 0x9ac28e87929327 0x4c0de81e30f16)))) (q (q (q (w 0x12f423b4995802e 0x6041a14997881a 0x1e2c0de876a9333 0x1b024cdc51d0a46) (w 0x1c124cec6ab0ea2 0x1c3c33e499f927e 0x2686471868a8cfb 0x1c524d1c56b00b5)) (q (w 0x269e36b89a58e9a 0x266c1cd83ff0f25 0x1a824cdc0190026 0x26ae36189a98e9a) (w 0x17ba4d6c2c30be5 0x190c38449af8a3a 0x1bb44d9c4e31363 0x26de12c8076936b))) (q (q (w 0x25ce31189730c49 0x1c124dcc9a90ced 0x169431049bb92ae 0xbca4dfc4c5137b) (w 0x14524e0c27f066a 0x15e427d49c38396 0x271e1be84fe938b 0x268a4e4c57909f1)) (q (w 0x5c27749a38ad2 0x190438a89cb8032 0x273e2578616939b 0x13ba4e8c96b1279) (w 0x274e3a7864b0e26 0x1a52347c7470d1d 0x4d417c46958c92 0x275e16185f493ab)))))) (q (q (q (q (q (w 0x264a26bc4d70735 0x77c1cd876b07fe 0x6400b80131336 0x1c1a4c9c6d70d1a) (w 0x2766375899b8e9a 0x19da4dac9b5083d 0x4c0c78109139a 0x63c08449cd802a)) (q (w 0x27762f0854493b7 0x277e32287191395 0x278638f87510da9 0x19a24f1c3ff09c1) (w 0xd4a31fc0630c7e 0x15a402d4669854a 0x279e1be84f893cb 0x279618b831513c9))) (q (q (w 0x1c4a35dc74b0d75 0x9ac0f149e9927e 0xca44c6877293d7 0x26540ef49ed8636) (w 0x27be4a18772932b 0x1dec4e589a51325 0x1bb44d884d89327 0x1d4437a49b187fe)) (q (w 0x277e4ef86ee93e3 0x1d1c37c49f3930a 0x27d63a887128df3 0x265600b80131329) (w 0x13fa4fbc58f1265 0x11542fa49f993d2 0x192c37a843693f7 0x115c4f9877e93fb)))) (q (q (q (w 0x28060d982b893ff 0x1a3431789eb0f25 0x1dac14786a10c82 0x4c16782d10ede) (w 0x27343b38017002a 0x18a43cb4a038f2e 0x281e2728512940b 0xdcc1be856f0f16)) (q (w 0x12ac3c784370c2e 0x28143cd89ed0bee 0x1ba432586f50e9e 0x1dfc3bd8783083a) (w 0x542fa845708aa 0x27343b380d10032 0x115c4c749ed8f2e 0x191c37885f5131f))) (q (q (w 0x27b43b7828f0d4e 0x6400b80151406 0x27b63cb89cd0ece 0x1bbc322871909dd) (w 0x264c0f589ee9407 0x1dfc062811b007e 0x6400a8011083a 0x1d9c06887610eb6)) (q (w 0x277c2f485e7139a 0x1dba0f5c79713da 0x5c00a81eb12b6 0xb3c2f841eb8032) (w 0x17bc378898e8eb7 0x1dbc14786a70c8e 0x6400b80150eb6 0x264e16785f2931f))))) (q (q (q (q (w 0xb443b989950ed5 0x19042f9868d0592 0x264c3b7828f0d42 0x5c00a898f13fe) (w 0x1e5c4e6876703d6 0x1a8611f835283d7 0x23ea3b9c1b3054d 0x1654289498f84f6)) (q (w 0x265639f86da8b2b 0x1b6e36d89670839 0x23ba4b3c45312fd 0x114444e48ef892e) (w 0xd4084497f9152 0xc422787c093bf 0xf241b849ed805a 0x16561c3859493df))) (q (q (w 0x7ea4ffc9290759 0x26c07b4a058396 0x183424d89a29413 0x102423b4a0b8c1e) (w 0x283e1df8370941b 0x13b2370c7490dc1 0x11ac3054a1192b2 0x262a509c5e513fe)) (q (w 0x25a420c498b881a 0xda450bc4eb142b 0x286e058828c9433 0x10da50ec5dd1011) (w 0x18d43194a1f86fa 0x18d64b584ea8c67 0x13aa510c31b05e1 0x2c420d4a2386d2)))) (q (q (q (w 0x289e51187f0944b 0x2002514c5f71021 0x153c404859309f2 0x28b60d2893c9457) (w 0x1fb2329c653008d 0x153c5114a2f8bfe 0x21c31589449463 0x17dc40249458112)) (q (w 0x28d62a684ec9467 0x36c32286b10555 0xb1c27e87e90e4a 0x7f41be856f0366) (w 0x1fe43ee85db03ee 0x20c22884570a46 0x41a27ec089010e 0xbf41a74a37831e))) (q (q (w 0x138251dc18f1473 0x28f6310849f031e 0xda43fa84fd1019 0x1c54275819b0fe2) (w 0x28fe058841c89fb 0x290623f84190fe9 0x1ff2521c0ad0519 0x29042488a458bfa)) (q (w 0x1534274860b0dd6 0x204227ec80509fa 0xc9c1a94a418c56 0x17dc5204a47830e) (w 0xaa227ec80509fa 0x1cda520c32701be 0xffc479c5bb11e6 0x11443fc8a4986fa))))))) (q (q (q (q (q (q (w 0x20343f883690fea 0x153c2b8871509d6 0x13f640284fd1012 0x292e10d821506a9) (w 0x293640289451451 0x18a527c0db0875 0x62c08146558caa 0x63c1aa4a51815a)) (q (w 0x18de3a5863694a7 0x13aa52ac54f09d5 0x124422d4a578e2a 0x29662fe87fd0c16) (w 0x11443f883690fe9 0x153c52b8a5914b7 0xb4452688090ada 0x203429081fd0bd6))) (q (q (w 0x13402584fd1002 0x66c40280870106 0x25564aa867889fb 0x36c13581070b86) (w 0x182a52bc2c30fd2 0x9ec5174a598c52 0x295e0c78a5694bb 0x28be14c830f145d)) (q (w 0x20141ff8a5d14ae 0x13a40d287e50336 0x1f7401a8a5b0ff2 0x1f841b487f508ae) (w 0x18bc3054a5789fa 0x297414e842514bf 0x298e28e894494c3 0x2014517ca5d145d)))) (q (q (q (w 0x20044a2881094cb 0xaac15481bd0652 0x41c33a864b0d56 0xb0c3f480db031e) (w 0x295c4048a650bda 0x1fd422b87dd006a 0x6943f2819b06d2 0x296c3fc84fd0fc2)) (q (w 0x153c50e4a578fe2 0x287604480870a9a 0x20142f585ed09d6 0x1074052829c94cb) (w 0x29844044a5d94ba 0x2014275854d0a9e 0x1aac3a8867494c3 0x147431785f094cf))) (q (q (w 0x297453087f494d3 0x66c52b8a65100a 0x6943f287150dd6 0x107227ec4fd0fc2) (w 0xdac2754a5786d2 0x20322aac55514bb 0x6f427f44fd89fa 0x29962a6861094c3)) (q (w 0x29ae23f835d085d 0x36c536c31d0551 0x29c61b384ea94df 0x21c04182c703f9) (w 0x29d61ff85c294e7 0xa6253bc3ff0b75 0x200253cc2c304f2 0x148c290880911d2))))) (q (q (q (q (w 0x20c0fa81fd0366 0x12f45224a7b810e 0xca43fc88110c4a 0xaac15380db0636) (w 0x7dc3f487dd0366 0x6943f082c705a2 0x17ac0cd80870106 0xc3c14f4a458bda)) (q (w 0xd408480a514fb 0x19dc0cd87f1031e 0xb3c3ee82cd0fc2 0x203452287e504f6) (w 0x201427e86410d5a 0x2942f0829e94ff 0xd2c084851705f6 0x1fc41cb818f06e6))) (q (q (w 0x6f43fc880114b6 0x36c0d981d903b6 0x1fb418e82a9054e 0x1f843f487dd14fe) (w 0x1f9416682c3059e 0x66c40285ed148a 0x1b5c36186ad0cee 0x76e40684fd0c82)) (q (w 0x1f840d28a2f0fc9 0x1c8440681db14f6 0x20140cd84fd0c82 0x190c38b84ec83b7) (w 0x16ce2d985da89fb 0x24c321c3af08f5 0x33c06484250842 0x17f43f687fd061e)))) (q (q (q (w 0x13402487650bfe 0x1b2a517c80500d2 0x1d641a786498c92 0x28be07f8a2e8d97) (w 0x25aa522c4e70bc9 0x182a53dca2306d2 0x18ac3064a7f8c56 0x2a0e1d7847c9503)) (q (w 0x2012542c18f13c5 0x1c642764a879452 0x2a2620d86ef0c8a 0x139a545c56d0c19) (w 0x25c13e85e514c6 0x15b421280cf0196 0x1d94314860d0c1e 0x2034026804b0092))) (q (q (w 0x109651780ff150e 0x2042517c9e71001 0xb342f84a8d8956 0x2a4617d8610951f) (w 0x1a7a549c4571019 0xda44e84a958ea2 0x2a4c3fa87f1152f 0x76c05284250fba)) (q (w 0x2a663178a1c884b 0x28ba54dc2c70571 0x1c7c2fb8811128a 0x13b42b787130c96) (w 0x17ac2f68a1d0bb6 0x76c4028089010e 0x127c2b78620943b 0x1bd438f843709f2)))))) (q (q (q (q (q (w 0x10da517c37d0c5a 0x1ff432284a10df6 0x29fc51584910e4a 0x13b42a685d90ade) (w 0xdf4517864b0e26 0x18b42f8851d1002 0x76c4028089010e 0x28764028a29143a)) (q (w 0x17f430584910ff9 0x15b451488050c52 0x1fd4026804b143a 0x1fc440281db152e) (w 0x2a5e20881369457 0x281254ec9f10d3d 0x2a7e0438083058e 0x2a8620c83690fe1))) (q (q (w 0x11fc38c86450dde 0x2a9625084d89547 0x1fc43fe8aa787fe 0x1c1c55187f50922) (w 0x11fc40487150c82 0x12c026856d0c16 0x28bc4004aa38bce 0x192c551851d0fe2)) (q (w 0x28743fa4aa38e26 0x153c40487f1127a 0x76c4028aa309da 0x16f250ec8051452) (w 0x2a644044aa384d6 0xdf43f84a998a9e 0x15bc555c4f91553 0x18b44a285db1002)))) (q (q (q (w 0x1c7c5438089010e 0x2a6427687130c96 0x251640281db143a 0x163c54cc55f0bb1) (w 0xcfa556c089010e 0x19c032830f135a 0x151c23383ac955f 0x832558c069009a)) (q (w 0x18343058ab105c6 0x19c02586230c42 0x10e454e828c9563 0x10e254ec0db0162) (w 0x1ba406d864b0dea 0x1d9404b80cc9567 0x27407c4ab58092 0x10e255bc0650f42))) (q (q (w 0x28409c4ab981b6 0xa3255dc0650092 0x2af620d896392c6 0xb0c3f44abf8162) (w 0x191c35982a89583 0x2b0e37e80db063a 0x1272480c0a51201 0x1196026804908ca)) (q (w 0x240606889010ff1 0x26b407d82cf023d 0x1943d08901101a 0x83a480c0850106) (w 0x1fb431182f90b36 0xca418e88011022 0xaac15481bd0636 0x10e2562c0670096))))) (q (q (q (q (w 0x2b1435986470dfa 0x26c08f82d10fc2 0x1fa407e80910132 0x21404180650f42) (w 0x47a04dc0d10ff2 0x26c07282c9019a 0x21404180490eca 0x190433b81028137)) (q (w 0x2c420d86eb031e 0x1f9404d87dd158f 0x134440686291202 0x11fc034806501a2) (w 0x137204dc7f5093e 0x1bac3208707031e 0xa3a480c0b10836 0x191c3538ac9834a))) (q (q (w 0x2943f0841b0de2 0x24043ee811905a2 0x191e3fa80850106 0x192c378c70509b9) (w 0x63c21c86f58dea 0x2b363ee8acb81b6 0x1f944d682cf0fd2 0x19426886290c8e)) (q (w 0x1fe424f847f00d2 0x9ac0f0409b8136 0x2b3e0d284ee8c8f 0x2b4601a81a513d5) (w 0x134204dc09b0be5 0x1a4032809b0c52 0x1d94007409b901a 0x23d420c4ad38f42)))) (q (q (q (w 0x23d61be8369086e 0x1fd43fc8ad58fe2 0xb0c3f24ad79002 0x4443ee80fb0162) (w 0x28ac0518a1d0be2 0x2b5c47d8ad3084a 0x1943d0880d0c52 0x127c23f87f90fea)) (q (w 0x1a426584690136 0x1aca07dc46500ca 0x119637e81118e1e 0x145c374837313f9) (w 0x23d41b488010832 0xb2416887f1039e 0x19c3d085ed08b6 0x28ae2f087f50ff2))) (q (q (w 0x188c2a582ed0419 0x2b5e2f080670096 0x2b5c2cd8ad51001 0x17c43fc847f143a) (w 0x1fd423f8a2b0c52 0x2b5e0e084fa9457 0x127c07d8a2b1019 0x1a426584670136)) (q (w 0x1a403284d100ca 0x3ee27285428137 0x28ae1b48a1509e5 0x69414589591279) (w 0x2b6e3a3872295b3 0x1d1c3574add8ea6 0x2b7e2fc87fc8d5f 0x13ea570c3ff09b1)))))))) (q (q (q (q (q (q (q (w 0x2c41474ae3837a 0x2b9e2a684ea95cb 0x1c1c32086eb120d 0x1fc4574cae10c83) (w 0x1fb2575c7f5093e 0x11fc5754aed8bf6 0x18bc28e85da95d7 0x175a577c089010e)) (q (w 0x22404385db0c06 0x2bce317880c95e3 0x157c04480870bba 0x2bde22a899295eb) (w 0x63c0d287dd0fca 0x1f841b484dd09de 0x1c4c40685230fe2 0x14fc17c4af98e0a))) (q (q (w 0x1fb43f4827f0bca 0x185c18d83230652 0x11fc57c864b0e9e 0x157c2ec856f15ea) (w 0x2a1c57980870112 0x10342348aeb1012 0x1340248811093a 0x192e04d87f5093e)) (q (w 0x26c32584bd0939 0x201204dc04d0092 0x1ff43158aad0bfa 0x27d4355464b897a) (w 0x6f40d282a709da 0x191435882a68e9f 0x69427649f58e4a 0x2bd61ae842c95d7)))) (q (q (q (w 0xa7a57cc0ed12cd 0x15bc3114afb817e 0x13ec57fc31b15fb 0x2c06355871f054e) (w 0x16f2581cab11009 0x2c0a582c31b15fa 0x17042a6854f0ade 0x1362581c6290b86)) (q (w 0x2c0c39e86450e16 0x19163f883ff04d6 0x191257ac0a515e9 0x188a322c809093e) (w 0x15343064b038636 0x24ac5804b0785f6 0x149c2f7492b83ba 0x10b2585c6291613))) (q (q (w 0x3dc0488b0d86da 0x1943d0804d0eca 0x2c3c1c5844a961f 0x1f8416882c70a42) (w 0x11442f985ef0c8a 0x101c03487a10c52 0x2c3e18e87ec8c8b 0x11fc04d86451019)) (q (w 0x15c427c46458c96 0x2c4629087e08c97 0x133a589c1a50515 0x26c03480650922) (w 0x2c5e164811c962b 0x2c66042808301da 0x47a322c6451629 0x9ec1794b15818a))))) (q (q (q (q (w 0x2c763a887369637 0x1a403284910995 0xaa204dc6450136 0x27c438246458d56) (w 0x2c7e06884388d57 0x2b32590c4090bc9 0x115c58a4acd88ae 0x2c8e0428083059e)) (q (w 0x23aa592c53f041d 0x2b4a593c7a10eca 0x2c942f24b29826a 0xbc41798b291576) (w 0x19c0258627164e 0x13b255dc6070136 0x4d45414b258a9e 0x2cae387870c9653))) (q (q (w 0x26ca55dcabb0c49 0x15bc2ec49b3831e 0x2cbe2fc8810965b 0xffc598c18f09c5) (w 0x1cfc39284f89667 0xdf459ac4370df6 0x164c59cc801166f 0x28e43f24b3b8ade)) (q (w 0xcd416186c90fda 0x2b3438687e90e1e 0x11443fc818f09b6 0x1c363f883ff0636) (w 0x18a42f8859b1439 0x2cec404870d1672 0x18a431086250ade 0x2cbc22887f90fe2)))) (q (q (q (w 0x203422887f90942 0x2a4c04d847f0fba 0x1ff4024804d093a 0x198e33180628e1b) (w 0x1ba2549c2fb0c19 0x11941544acd91c6 0x2ce606d8ab90652 0x2cee40281db1649)) (q (w 0x10da59ec407088d 0x284c2a44b3f8d56 0x2abc18c82e305c2 0x1a4314860d0c4a) (w 0xe4a509c04b0092 0x1cf25a0c37d07fe 0x2d162e08b438e7e 0x2d1e0de803503bd))) (q (q (w 0x2d26135854f14e9 0x2d2e3fe8629165d 0x9ac3ee82d10fc1 0x2d361a7834d031e) (w 0x16ec5a7cb430d8d 0x153c30682fb169a 0x1fc4402856d07fe 0xc6c025804d0b36)) (q (w 0x138a5a8c8090ade 0x1cf40c7873f0e16 0xffc16885bb0fba 0x17cc40487f10a4e) (w 0x294586473d8bde 0x1b143a386a3051a 0x2abc2ef87e5169a 0x15343068a1305f6)))))) (q (q (q (q (q (w 0xc6c3b2804d0e7a 0x2d442d688090ade 0x1a431086250be6 0x2a54580473d80ce) (w 0x6943f481bd0516 0x2abc18c87e5066a 0x20043f0860d05f6 0x1cf42c985230b8a)) (q (w 0x204431285ef0c42 0x12423f8b4b15be 0x1c36386809b0096 0x201239ec30f067d) (w 0x15bc2c185d90abe 0x1bea509c089010e 0x164c3104a95922e 0x3cc0074adf8c56))) (q (q (w 0x1274386880c961b 0xe4a386c049009a 0x107a5a5c3ff06d2 0x166c3104b4d86d2) (w 0x1034586844e96a3 0x1d943d0894e96a7 0x2d5604f8136929f 0x2aea5abc0650092)) (q (w 0xca44084abb8136 0xc6c55d8b0e96b3 0x13944024abb96b2 0x2c3e2bc85731002) (w 0x2bc25acc54105f1 0x1512578c5030a16 0xebc2af858d041a 0x17944758b5708fa)))) (q (q (q (w 0x1e84034804d15e2 0x26c033804b0eca 0x1ad2475c70d081a 0x1d4432246b58d9a) (w 0x2bc635782a88c8b 0x11f25abc7470db1 0x267415445418a82 0x1a41c54b5b869e)) (q (w 0x44436e4b5d8f42 0xffc1b483930552 0x2d7447588090fe2 0x111c1b9832901a2) (w 0x103424887f50892 0x1fa404d870d0ff2 0x1d1c33c41119022 0x112458681108cf3))) (q (q (w 0x1fe404d870d081a 0xe2a088c7650f42 0x188422385ef0a0e 0x26c20680690f42) (w 0x444314870d0ff2 0x17ec4084111901a 0xe4c4d986d8961b 0x23ac40483ff14b6)) (q (w 0x1e84034847f0716 0x4443f884550fba 0x1b663fc880d06e6 0x2b12475c9a709d5) (w 0x1f840c7834f133a 0xa7417d8607059a 0x44422a87dd053e 0x103436c844f01a2))))) (q (q (q (q (w 0x1fe404d880d0e1a 0xaa4566841e9367 0x66c4d987e50162 0x296c55d8a15127a) (w 0x3cc04c80910fd2 0x1d943d0847f001e 0x11543ee84910fea 0x178406881110fe2)) (q (w 0x103440686d9089e 0x26ce04d870d0ff2 0x194504876516a5 0x1e8404d86d9089e) (w 0x115420689b30bca 0x1c343fc880d0222 0x153c51587f08223 0x11fc404880503b6))) (q (q (w 0x1b6638684910fea 0x1b624d9c6291451 0x1b660888a1d149a 0x17ba38bc7470e2d) (w 0x9fc2f249b39366 0x1b644d98804943b 0x26ce4b484ea8db3 0x153c2488a190fe9)) (q (w 0x1b6428e88090fe2 0x1b66386847f100a 0x202440884ab15c1 0x28ac3148b509457) (w 0x1064375874d0e0e 0x11fc24887f506d2 0x1b64088870d0136 0x1bb255dc7f10a3a)))) (q (q (q (w 0x266c51546ed8e8e 0x10642c6859b0dd6 0x1fc41c483690a26 0x139421987a100d2) (w 0x1b64088847f0fea 0x1b6638684911576 0x23c24cdcb0d0fd9 0xaf2478c7650f42)) (q (w 0x18844084a2b84fe 0x170a55dc56f0af2 0x2b362a68ac584d6 0x1fc41b488f7145d) (w 0x44436c880108fe 0x23de38684910fea 0x11fc40884ab15a9 0x1fd408886d91002))) (q (q (w 0x23dc517c70d0922 0x2b560c7834e91ef 0x200455d8aab0221 0x28bc314809b0db2) (w 0x2a8236cc8f71012 0x1b64390874d0dd6 0x1c3423f84910fea 0x1bae4b084188db3)) (q (w 0xdf4386c3690726 0xcd415e48f787fe 0x280e501841892c3 0x38433287330ce5) (w 0x1b64406466580c6 0x28be182828a8ce7 0x1e044f241a18342 0x27944264aa19096))))))) (q (q (q (q (q (q (w 0x114442b49e58f0a 0x101c0ac83170856 0x74010842e9577 0x101c55d89a3161b) (w 0x29fc3078aa113ca 0xdf42508b3493cb 0x740ac89a29543 0x13e44f484ea9577)) (q (w 0x25641454b5386fa 0xdb25afc4eb16bb 0x17f4444436d8042 0x197a5b1c88516c3) (w 0x2a845b0465f8e92 0x22b42ff887496c3 0x2d864d1831316c2 0x2d843be8aa10f11))) (q (q (w 0xc4c2ff88769543 0x2a843c688b51346 0x15bc2c9858f14fe 0x268c0a7847a9543) (w 0x10242178021075e 0x2a8453f8abb0ad2 0x11e2550c58f0b2e 0x21c247fc8ff075e)) (q (w 0x29fc4d183130bfe 0x2a845b0c8970f02 0xe2c2274aa18b1e 0x2d862c78b6096cb) (w 0x18945b3c17d089d 0x2da603584c70716 0x2da25b5c7d500ed 0x1f544538077080e)))) (q (q (q (w 0x6945ae8aea96d3 0x163c2ff88a296db 0x1e144d1831310e6 0x2da42e285ef08a2) (w 0x18ac5508b6114fe 0x2a862c985970b32 0x1b3424086f30835 0xa3447f86a9110a)) (q (w 0x206c4d180b1029e 0x165c2c7877d0f72 0x29fc2b482fb0b32 0x205c0d98b008d53) (w 0x204c01e82c703ee 0x2c40cd87a50ed2 0x1cfc352828d0516 0x13ac38987190ea2))) (q (q (w 0xbec354836915b2 0x17142f885c90a9a 0x189247fc62b14fe 0x2da619e8b61898e) (w 0x2d8603b892516c1 0x148c5b7cb6d0fc1 0x224043862d0bb6 0x1c744ba828c96e3)) (q (w 0x1fd43ee84f10162 0x114422a8a5b03b6 0x1f945b885c50bde 0x29fc2a68aad061e) (w 0x10cc088860f05f6 0x2d1c3f44b718c5a 0x1f9416682c30fc2 0x1cfc34686a50516))))) (q (q (q (q (w 0x13c438a87190e9a 0x296c0ed87dd0fe2 0x20042f885ef08aa 0x153431685930b8a) (w 0x9e40e882b889e3 0x2abc19f85ed0886 0x183c03380650f42 0x148c18c84330222)) (q (w 0x18843118aef0bb6 0x183c17d8b7109e2 0x2240888aad14fe 0x10cc024804b010e) (w 0xf1430541118c5a 0x173e2e784f18806 0x1e8620384510855 0x2abe41c85fd1079))) (q (q (w 0x2aba5a3cad9110d 0x15342af8b7196da 0xbec19f824f0bb2 0x2b644c087bc96e7) (w 0xb401887b90f52 0x2dcc19d80771303 0x12f417d85230b9e 0x188c31084c5098e)) (q (w 0xa325b9c62d0222 0x63c05881091372 0x1ea43de87a5006a 0xb4c19d80770f72) (w 0x15a420149b9850e 0x93c5bac5d50bb6 0x11544dc82c7067e 0x2dcc2f885ef08a2)))) (q (q (q (w 0x188431184c5098e 0x26e617d81110c5a 0xc62278c5c709e1 0x182c2ee815d045a) (w 0x258e4b184188b8f 0x22ac41184810162 0x164c17d836911fe 0x265c354caa10d52)) (q (w 0x8d43048319029e 0x17c416884f10b8e 0x26e42cb82870a46 0x23222e3c62d0222) (w 0x189423b8179029e 0x115435484bd081a 0x8d42b485c50bde 0x18b408889b914fe))) (q (q (w 0x23fe1b48a028d53 0xa1c18c4997834a 0x1272550c6a902ba 0x131c312817d1276) (w 0x2a8402c898100ee 0x26e42cb859905f6 0x5742e3862d0222 0x5e454145c78d52)) (q (w 0x125431289ed00ee 0x1aa42e384bd081a 0x163c088862d0866 0x171e4dc85990b2e) (w 0xbf4438890710dd 0x13b438c873f0dde 0x1aa65578b71034a 0x1c6600e80210859)))))) (q (q (q (q (q (w 0x1aa4550c4071416 0x148c2e28621097a 0x183c23f81110bde 0x171c540855f0a9a) (w 0x17f43e646a98c5a 0xda45b14b718f8a 0x18044494a17942e 0x285c5b9c87116c7)) (q (w 0x2dde2628920942f 0x171c307847f142d 0x2dc45b04a178c5a 0x2dee19b862296f3) (w 0x2de65bc8b7d8b32 0x2ddc3168111142e 0x2a045bc85c6942f 0x18b40888a170a9a))) (q (q (w 0x26045b045c796ee 0x1aa429182fb16fa 0x171c22885ef1542 0x171e5bb862d0222) (w 0x26e417189ff0a8d 0x157c2c78a810c46 0x26da354cb770c5a 0x110428c8981805e)) (q (w 0x26bc28e8623098e 0x444316859315be 0x1aa42e349b796ee 0x1dc0be8b648b8f) (w 0x189431089ed0b32 0x10cc2e384bd081a 0x26dc5bb862d0222 0x11f424a83ae8b8f)))) (q (q (q (w 0x26e60bc86a988ee 0x27dc4f6859900ee 0x12f420686250c42 0x2ddc088862d0866) (w 0x27d64fa84f893db 0x1b74387872709f1 0x2ddc4db8b648dbb 0x1e2250bc4c702fa)) (q (w 0xb4c18b89a30902 0x183c4f285c50be2 0x2d86316847f14fe 0x268c3c885fd0f11) (w 0x17142f882d3062e 0x2d963168a7f0c1e 0x22245bcc5ff10dd 0xa7c0cd8a0306d2))) (q (q (w 0x18242b4849d02b6 0x177418a827296ff 0xb4c5bf8b819502 0x23425bfc62d0be2) (w 0x2a040ae849d00a6 0x178c2788b7f0b8a 0x18844fb8b6516c2 0x27b45bb8077098e)) (q (w 0x10cc088862d0b8e 0x20d40de891a91a3 0xc6c468889510be 0x15bc49d833d124a) (w 0xe2c22684550c42 0x26dc0be862d142e 0x2ddc0888077098e 0x214c2ff884691a3))))) (q (q (q (q (w 0x234429185f1059a 0x18b44fb89250b8e 0x2ddc0888077098e 0x246e1b4888491a3) (w 0x136250bc5fd09d6 0x2824225438f871e 0xa7c2f682cf0bc6 0xe3c279819b0542)) (q (w 0x11fc0ad884b1102 0x5741b9860f1416 0x2a821c7c54d1346 0x1e041c74aa188a2) (w 0x285c4f286091542 0x1c4c382872509fe 0x2c0435887510e7e 0x27b42e38433054e))) (q (q (w 0x127c19d80710636 0x2dd42e785d90a9a 0x18b4088862116ee 0x6f4468824f0b32) (w 0x1d462af8aae871f 0xe3c4f2c6011159 0x173c2ec855f0ea2 0x23442cc824f16ea)) (q (w 0x18b40888b7713da 0x21e41c788308ea3 0x173c2ec855f0ea2 0x23442cc824f16ea) (w 0x18b40888b77124a 0x219c2fe8862871f 0x173c2ec855f071e 0x1664127833b16ea)))) (q (q (q (w 0x4445bb89ed11a2 0x286444a438f8c5a 0xc5c3078a0b08fe 0x1e3442888871346) (w 0x15342e389b7071e 0x2ddc5ba85cf0bb2 0x93c2cc862d0222 0x93c5ba852311a2)) (q (w 0x18b408888d10b32 0x444316897316ee 0x148c547438f96ee 0x1ef42a68a168b9f) (w 0x27b42f784511702 0x4445bb84f100da 0x13ec390874d0e2a 0x1ea42c787cd037a))) (q (q (w 0x1eb44a187b10b9e 0x1f24016802f0b8e 0x188c2b789b7071e 0xc7415341118c5a) (w 0x2a0418787b509e3 0x1cfc35881110b8a 0x188c2b784fb0e4a 0x18b42e787a9037a)) (q (w 0x171c3d689430f62 0xe3c3e4802d005e 0x157c5b84111936e 0x250c088873d1502) (w 0xbc035806d0f5a 0x171c4f6838f005a 0xe3e1e384028223 0xa7414c81590195))))))))) (q (q (q (q (q (q (q (q (w 0x1c5631685ee8b8f 0xc62392c1810681 0x10da39fc05700b2 0xf4e25484e107a6) (w 0x1d4624d849900b5 0x23460be81811275 0x8d40a7892900b5 0x183c506892588ea)) (q (w 0x15b24b9c4090922 0xad24dbc05700aa 0x76427649ed8396 0x2860508a4483b3) (w 0x224a50bc4ab0871 0x2c7438f4aa18bf2 0x1792557c5bb0e3f 0x12f43134b01881a))) (q (q (w 0x224c2fe8896963b 0x2d9613d82f096c3 0x13725b8c0db1039 0xdcc2894b7588fe) (w 0x27741784b778ade 0x18de31b800893bb 0x36c15584650879 0x15bc24f8b3696ff)) (q (w 0x1c8c27c4b818c4a 0x196a391c37d0e8e 0xa9a32dc0470e06 0x83a5c1c249048e) (w 0x197c0314b858452 0x2e1e10482f08cbf 0x16a5c4c8db0c19 0x225a2b0c5610ac6)))) (q (q (q (w 0x5ec17945638bee 0x2e360a882f29717 0xbca395c74d0e55 0x1d1c3514b8f8506) (w 0x14ee29d847a8d47 0x146a5c8c40d088d 0x16742a14b9389ca 0x17725cac3ab09ca)) (q (w 0x176a1f1c5d507c6 0x27b25cbc3ef07c2 0x88c13a4b9984fe 0x2e6e0d5820e8447) (w 0xeba507c021141d 0x7c0d74b9d877e 0x6b600f81ac835f 0xdc25cfc01f0361))) (q (q (w 0xbc0e843718042 0x75601781d483a3 0x6420e9c02f03a5 0x21c13a4191810a) (w 0x33e00e80ce84eb 0x73a07ec02d01f9 0xb407c41cf805e 0x3de01680f681f3)) (q (w 0xf249ac0311269 0x2140c9403d8056 0x9de04382768327 0x332139c08704e5) (w 0x7406540cd803a 0x32600e80c88197 0xfa201c0890805 0x841b7403f8056))))) (q (q (q (q (w 0xe2e018838a86df 0xe221c6c0310719 0x22420243898062 0x28260168a08880b) (w 0x2a7a4f7c02113dd 0x18ac5564a9f8a42 0x2c6622a8b18955b 0x88a1c7c089071d)) (q (w 0x8940d84223810e 0x2d600a80b48363 0x100201dc0130075 0x4c01b44018102) (w 0xe60098038806f 0x7121c2c0290709 0x9407041c5804e 0x6a600b81a881c3))) (q (q (w 0x38a49bc4e5126d 0xc449c40e3804a 0x264613d89909273 0x2ac25d0c57113cd) (w 0x10445944ab18c52 0x27e04f80a09653 0x2472050c02711ad 0x18ec00448d7804a)) (q (w 0x2631e80088c77 0x11a31ec659008d 0x197402346578cae 0x18e3338062808f) (w 0x662047c66b011d 0x1a7411041998d06 0x1966368835a8443 0x1bf21adc6cf06b5)))) (q (q (q (w 0x1c3c32c465d8e1e 0x199e366867e8cb3 0x1c02335c74d0d71 0x1d34047467f8e9a) (w 0x6663a68198811f 0x1a5a1adc74706b5 0x1d2c34c46838e92 0x1a663a586e28d2f)) (q (w 0x19b2328c7450ca1 0x1d14338466d8e8a 0x1a163a286848ce3 0x18f231dc7450c75) (w 0x1c0c031463d8e66 0x2635f800880c7 0x3a023c6bf008d 0x1bc007402d805a))) (q (q (w 0xae015800e80df 0x3a017c02f001d 0x1ac00740318062 0x1b6036800e80d7) (w 0x3a34ec7c5001d 0x1ea400746b98f6a 0x1b363e4800e8d7f 0x3a367c7a5001d)) (q (w 0x1ee400746d18f5a 0x1bf63e6800e8dc7 0x3a380c7d9001d 0x1ec400747038faa) (w 0x1cce3de800e8e1f 0x3a3a2c7c1001d 0x3403b400f8fa2 0x1de3af8076801b)))))) (q (q (q (q (q (w 0xda01dc0230075 0x8c01c40378046 0xee03d803a8073 0xe201bc07b006d) (w 0x6c01e403980f6 0xfe00d803e807b 0x6c2111c24b0445 0x6c01541b1803e)) (q (w 0x1de3b280768057 0x1ae234ec7890d39 0x1db435f46b98ef2 0x1b363c686cc8d7f) (w 0x1b42367c7690d9d 0x1df437146d18ee2 0x1bf63c886fc8dc7 0x1c0a380c79d0e01))) (q (q (w 0x1dd438747038f32 0x1cce3c087328e1f 0x3a3a2c7850e89 0x1b6452f400f8f2a) (w 0x1d260d184ec8e8f 0x6f40f08ab90071 0x1d364ce834c8e97 0xc740de875f854e)) (q (w 0x150c114854a8f13 0x1ea618e834c8f4b 0x6b23d6c36d0851 0xa7414d87b18462) (w 0x16a3dcc0bf0f6b 0x1ef623384930f4a 0x1f0640a82c91089 0x1f16018802f0a35)))) (q (q (q (w 0x1f2600f801d0541 0x1ee23e6c057026d 0x3cc15b47b984fa 0x26c24787bc8fa3) (w 0x1ef613e89108137 0x1f56216815b0851 0x1f6641080db10c5 0xfa488c00b0509)) (q (w 0x6b4150403f8106 0x297e0bf80fc923b 0x2e8e21c84650555 0x150a5d2c17f01f1) (w 0x13425d3c5cb0b9a 0x13225d4c06f00d6 0xa72264c4cd00e6 0x1342266c01f003a))) (q (q (w 0xfbc2d88bab80e2 0x16c4283844a975b 0xfbc267807102fe 0x29844364baf8992) (w 0xe625d8c8431176 0x4da5d9c3ff006a 0xf842024bb582f6 0xc4016844a976f)) (q (w 0x152c3d2820c9773 0x78a5ddc07507ce 0x5ec09c4bbd806a 0x2f0606d843c977f) (w 0x2f0e1fe83f70ca9 0x22ca103c2070a8d 0x227a5e2c8a90942 0x2f165e284a50956))))) (q (q (q (q (w 0x2f1e2fd85f910e9 0x21325e4c2fd1625 0x10625e5c84f0942 0x1b4a5e6c48b06d6) (w 0x153430540098012 0x19c633886628da7 0x17ec5e7c6011165 0x2f4e16485f097a3)) (q (w 0x1bc64f8818f0de1 0x1a725eac26b0f11 0x13823fec7fd001a 0xe625ebc08100fa) (w 0xb242f94bd987fe 0x17c25eec45717b7 0x178415b4bdf8a3a 0x2f8e2a9863897c3))) (q (q (w 0xe225f2c26b14e9 0x9ac1a64be787da 0x2fae1fa865497d3 0x12725f6c6ab15c1) (w 0x276420c4bef82ba 0x22f41ff888897e3 0x2fd61358a5297e7 0x13625fbc0ed056d)) (q (w 0x2fee2418bf987f2 0x23525fec3f30bb1 0x11225ffc1bb036e 0x101c2298c0181da) (w 0x13bc57a828e9807 0x21b257ac9a51352 0x294c3d4882b0592 0x2bd60d28af4980b)))) (q (q (q (w 0x301e3ff87c70ca9 0xe12604c4510bdd 0x11c398438586ae 0x1204483455d8aba) (w 0x2fe62458bf88e63 0x302e05889651449 0xda4606c6ed0831 0x30464ac828e981f)) (q (w 0x19ea609c97d1791 0x122c31c4c15932a 0x16342894c17891a 0x306e1e5836c9833) (w 0x10242488c1d885e 0x11ec0498bb4983f 0x307c0ac805b1252 0x8d42048b0d12e6))) (q (q (w 0x25ce248860f0c16 0x11da5dac3e71739 0x2496307860b124a 0x16ea60fc1a509e5) (w 0xe6a610c55907fa 0x340174c23806a 0x20444b9889c984b 0x309e5e882dd0bf6)) (q (w 0xd3a614c0b30519 0x30b617e8c2b830e 0x2b54617c9ab0519 0x2c45a64c318162) (w 0x30d61b484f29867 0x1fa43ee8b190ff1 0x30e63838ae0986f 0xaa45c1867101c5))))))) (q (q (q (q (q (q (w 0xd861b0841881c7 0x194c60b836b083d 0x772338c65f11a6 0x78a11fc23f048e) (w 0x1c0261dc07b00fe 0x11545ed4c3d8502 0x310618e886c987f 0x223a621c2fd1861)) (q (w 0xe40ef4c4595b2 0x3112623c651036e 0x309c2fd884305fa 0x311634681dc984f) (w 0xd824bdc0d112f5 0x198c31d8653182e 0x277a31dc65f11a6 0xd41b4890709ae))) (q (q (w 0x25b435289950162 0x289226bc6a70cfa 0xd8431b4c49982e 0xda41cb43618ca6) (w 0x31361b983929897 0x11fc627c2fb0c1d 0x314e057810898a3 0x3156429857310a9)) (q (w 0x315e42a857910a1 0x309c62cc5fb10b1 0x197c1b088d2984f 0x103422a8c0086c3) (w 0x1a9c33e810498b7 0x317e076811a98bb 0x1372630c3f509c1 0x12a44694c639656)))) (q (q (q (w 0xde41ca4c6582da 0x594083439587ea 0xde41cc416582d2 0x34368416987ea) (w 0xdc1cc4c678fca 0xc0e1818a4298d3 0x1eda521c3990fdd 0x2f66014802317b2)) (q (w 0xd41cc83850735 0x53404980c8870b 0x31b60d281de98d7 0x31be27083b709b9) (w 0x11ea638c17b08f5 0x5ec0514c7398d6 0x31de01a839698eb 0x31e61fd85510b75))) (q (q (w 0x179263dc3231475 0x31fe2088c7d8502 0x1234640c0b30835 0x31c663884749907) (w 0x2fa2642c55b0b79 0x180c23a4c8785fa 0x3b422a8b169913 0x3b422a811c962f)) (q (w 0x1bec4ca8bd89917 0x27c436a4c8d887a 0x32460408bc2991f 0x324e20384091789) (w 0xa3264ac3bf08f5 0x12442154c978d46 0x114c2154c998812 0x32761ba84369937))))) (q (q (q (q (w 0x327e26c816709c5 0xe4a650c5fb118d 0x19243884ca3991e 0x329e3288656994b) (w 0x322c15d8b1f1151 0x21b441581830636 0x30141a680330366 0x7743d48a5306aa)) (q (w 0x1a444f886c303c6 0x2f24352869f1352 0x231413582fd034a 0xe4a58fc8430c5e) (w 0x18e46324ca986fa 0x170c45485590ab6 0x60c0c684d51916 0xcc122886d1056))) (q (q (w 0x294c1aa8c05069a 0x1b0c0f181dd0f52 0x1a944d48b430d22 0x9ac58f81a51792) (w 0x328431788c505fa 0x203c3eb879b184e 0x10ba26ac5fb1086 0xefc1b64b1f98d6)) (q (w 0x6de0db84fa980b 0x3162613c18f06a5 0x14742fa44d589aa 0x121e243841898cb) (w 0x322e1b58559183d 0x10ea373c0470dcd 0x30ea655c029004a 0x1fc2e04cad834a)))) (q (q (q (w 0x6945924caf8102 0x150c1f28388964b 0x32ce11a83189963 0x1d9a65ac6670dfd) (w 0x4c0f5894d18ba 0xe6c3f74015802a 0xe2a0f5c08100f6 0x10c24a6c44b07d6)) (q (w 0xa3262ec01d0042 0xb1c0fc4cb7814e 0x9141554cb98396 0x5b44694cbb8552) (w 0x5dc07b416d87b2 0x13142d28626997b 0xa431c816c997f 0x330616182b482db))) (q (q (w 0x239260cc4e51831 0xcd417848e5833e 0x24419980f89987 0x33161618943056a) (w 0x2a8c663c9a50e71 0xbdc12a8b849993 0x65c1004ccb9636 0x89c17c41978482)) (q (w 0x23f4356424185e6 0x54417b48fd8552 0x333e1be8a4e999b 0xbca668c4811449) (w 0xf2c02d4cd38636 0x183c30583110626 0x230266ac9730922 0xc5c02d4cd78bfa)))))) (q (q (q (q (q (w 0xe0c46a4cd9862a 0xd241564cdb8702 0x199c35a81e1020e 0x293c37d86ff0d22) (w 0x6f406d837d006a 0x27864f0839899bb 0x337e1be803509fe 0x10ec54aca9509fd)) (q (w 0x338e062829a99c3 0x23ba672c1a709d9 0x339e3e4860f0db2 0xcfc0be8173022d) (w 0x33a6470862504ba 0x130c675c191022d 0x17ec3ce8ce914be 0x1de413c85f308aa))) (q (q (w 0x2c00d801d099a 0xc3c24a86d900b6 0x339e1678ce7062e 0x45c0bac1750321) (w 0x2c674845514be 0x18a42f9801d0036 0x33b60b9862499d3 0x2d6e0c780db16b5)) (q (w 0x1d1422785070715 0xcfc039817d16b6 0x2c470862504ba 0xbec31485f10bc6) (w 0x24443e48779063a 0x32941a74b5b8eea 0x3c2408ae119df 0x44434e87810efa)))) (q (q (q (w 0x127c00584bd08a2 0x197455c4cf1831e 0x33ce06d82a90d66 0x127c6798cf10e89) (w 0x17cc17d831d16b6 0x1de43ba800b0f92 0x1c625adc6291222 0x1ae2678c5e308a2)) (q (w 0x2c418e877104f6 0x199c35a81030552 0x5e419f4cf58016 0x1a74170825d08ee) (w 0x127c25088e10c4a 0x18a430785e30016 0x33a45ad86ce99ef 0x13c00589110522))) (q (q (w 0x6941b48b5e8523 0x45c168877d0d7e 0x2d6e00e801b0016 0x63c55c8cf50dfd) (w 0x5d45ad86cf01b6 0xb84368862514be 0x1dd467b829104f6 0x2c343c0804f0016)) (q (w 0x182c2a687850bc6 0x2d7e314860f05f6 0x2d7c13c827f0631 0x14402786290c1e) (w 0x33d61f3847a96bf 0x9fc67bc5fb0ef1 0x11da67ccb5f0f3a 0x178c0c8816f02ea))))) (q (q (q (q (w 0x3f40bb847699f7 0x2d6a67ec5e314be 0x182c307854d05f6 0x33f408b81190bd6) (w 0x2c2fc869d19f6 0x1da4027801d0036 0x33e43ba84ab1672 0x1e142f18b0d0f02)) (q (w 0x33da586cb5f0f3a 0x2c343684b5b84f6 0x2d7c3ce800b16b6 0x2d6e13586be961b) (w 0x2d7e1b5836311cd 0x11f267cc5fb0f39 0x33ee1d7807702f2 0x27dc31285990b2e))) (q (q (w 0x33f62f180531266 0x166c2d285a719f5 0x12ac3ce86210c4a 0x33ee2f18053093e) (w 0x11f267ec62d19f9 0x5e430685ad0a66 0x178c19f829100e6 0x1894470825d19fa)) (q (w 0xfa423e4cfd8c52 0xcf403b88c919ff 0x144027805319fa 0x189412e85e30eca) (w 0x1da464c8e10c52 0x232419c82ef19fe 0x23843128cfb04ba 0x12843ce869d0c52)))) (q (q (q (w 0x178c005849f0956 0x165c2d0856c99f7 0xce417080770c1a 0x238412e805100a6) (w 0x287a170c6290c4a 0x115c3be86cf0de2 0x1b34464849d0e32 0x178c02780530016)) (q (w 0x1bc61708cfb08fe 0xcf4464c2911515 0x166c2d2859300ee 0x189412e82e10de2) (w 0x18a4028805311c2 0x1304300869c85c3 0x1b3a378c7790016 0x1dd44888ce719e6))) (q (q (w 0x1bc403b84cb0676 0x33ec028831b0302 0x2c3400582e10c52 0x2cdc3be46f18f0a) (w 0x15bc3c28cfb0d9a 0x2c31486f10c46 0x14402988c89223 0x17b428b48c98c52)) (q (w 0xaea157c5e1055e 0x232415785f10a12 0x5fc24e87190712 0x169c2c980770986) (w 0x188c1f789110b36 0x178c02780530de2 0x1e1458682e10c52 0x14262cd8622855f)))))))) (q (q (q (q (q (q (q (w 0x2c9415486fd0636 0x1bdc37f89a50d6a 0x115c36780db1572 0x136a378c6290016) (w 0x303c08b87090306 0xffc378878108b6 0x1484007877d0d7e 0x11fc00e801b0a3a)) (q (w 0x1dd413d86d119f6 0xb84157827f14be 0x17cc2f88785161a 0x1da226dc00b0c52) (w 0x127448184c319d6 0x7400d80530f02 0x9ec368847f009e 0x1bc613f87750016))) (q (q (w 0xc6c311856f1669 0x36c37f86b50552 0x1df4367837d143e 0x136c36686f108ae) (w 0x297c3148cfb0be6 0x1dd4586800b05c2 0x136e3c282af04fe 0x145c378cb370d99)) (q (w 0x188c2b783ef0712 0xaac15481b30636 0x36c55c86ff0d6a 0x115c2f6877d0d9e) (w 0x33ec2f185e10e32 0x2c3400582e10c52 0x1e14157827f0eea 0x23d43be44db89b6)))) (q (q (q (w 0xcdc31185a70d9a 0x127426084c300ee 0xb8415784db0f02 0x11fc02780530c52) (w 0x1e140058cfb161a 0x1afc4cb877c855f 0x136e2bc892e85c3 0x339c16882e10da1)) (q (w 0x1e0423f80510016 0x257c61c800e85c3 0xda43c684190a3a 0x1dd2464c00b11ea) (w 0x9ec13f86d11206 0x2ce43ba49118016 0x69435f4a8b84f2 0x1b441428c0b058e))) (q (q (w 0xb8436789111516 0x127467d847f0016 0xa163c08053009e 0x1df2170c9d909b9) (w 0x18bc488c00f15d2 0x11fc0058781050a 0x17e434e428599f6 0xa14607c4911517)) (q (w 0xabc3ce800b161a 0x303c58642858f0a 0xabe157879d0016 0x18bc2f888c90ef9) (w 0x287a607c78119f6 0x303c4884bed97da 0x2c3423f82af0f02 0xa143c2800b19f6))))) (q (q (q (q (w 0x46c0b88190850b 0x17e43ce42af823e 0x13f4362834c9223 0x1ea2586c1a504d6) (w 0x2d0c53a47a984d6 0x30e6516877c981f 0x317e00e801b18bd 0x772673cc1109e5)) (q (w 0x11fc20c4ceb84d6 0x25d414582fb0c1e 0x28b438d871d12da 0xda400586bf034a) (w 0x1df41428cf10f02 0x33ee16885f299e7 0x314420f4cfd88aa 0x1c744b68975051a))) (q (q (w 0xbec4b14cff8e36 0x1534305860d08fe 0x1b3c0588cff09d6 0xda40058cf319fa) (w 0x1df41428cf10f02 0x148c56786be92c7 0x6944ad4cf38016 0x40c4bd84e092b7)) (q (w 0x25ee2f1867d1656 0xa3417d8ae70c21 0x11fc4bd871b0d4e 0x3c3be83ff136a) (w 0x258c058818f0c5e 0xa1467887810016 0x7f4126827492f7 0x14400d801f03f2)))) (q (q (q (w 0x69426b828e99ff 0x179c67f86bf09af 0x2c43be897b0bd6 0x1e0400589630c5e) (w 0x1e024bdc28519e2 0x25ec1428cf106d2 0x1df24bdc00b0dc6 0x304461c4d0186d2)) (q (w 0x15fc0714c11834a 0xaa41a985c102c6 0x269447186490e72 0x2ac51687130e3a) (w 0x1dd413583291822 0x17d416882c90d7e 0x1e7421987630eba 0x25ec3b484550c52))) (q (q (w 0x258c317800f07fe 0xa1467887810016 0x46c075819081c7 0x7400d8163823e) (w 0x38c3be4c11809e 0x1da422a8c110bd2 0x38e142896312f6 0x1b144b1cb570735)) (q (w 0x309c1ff803506d2 0x2c007826b0efa 0x1afc16786cf0c5e 0x1de418e800b059a) (w 0x1dc413c877504f6 0x33c43c085ef01c6 0xda4611497b850a 0x1b145ab877d07fe)))))) (q (q (q (q (q (w 0xb3435f826b06a6 0x1dd413d8779063a 0x33c43c0818f04f2 0x1dc416786cf050a) (w 0x2cb261cc00b01c6 0x13ec2a6826107e6 0x245c27581e10736 0x1ac44d28691132a)) (q (w 0xfce0de82a70d5a 0x1df4366803506d2 0x17a461c87950a3a 0xa14678878112f6) (w 0xb3435f82cf0d9e 0x9ec3bc831d0016 0x38c3b882790eea 0x2cb62c98cf892f7))) (q (q (w 0x176c28a824d04e5 0x1e342ca8403165a 0xc74028805307e6 0x9e43ba827b0ef2) (w 0xb3c36780350bd6 0x38c3b882cd0d7e 0x17842f683690016 0x25ec3be8cf10f02)) (q (w 0x25243644595850a 0x9ac1ff8c271846 0x1df41b48595001e 0xb3436786bf063a) (w 0x33c43c0800b059e 0x1dd413d8779050a 0xa16071877104f2 0x9ec1488cf70f39)))) (q (q (q (w 0x1dc413c82850f92 0x165c03b40e381c6 0x6c15742858b32 0x642148c04f003a) (w 0x1c0a2cac17519da 0xa2a071c00b01c6 0x62c27147c99526 0x25ee2fb87908317)) (q (w 0x1512596c329054d 0x87432a4c398416 0x69c5174ced848e 0x18e40b588d2945f) (w 0x33e62d3807699e3 0x340e1328b830b79 0x106a682c2e70419 0x106a683c149028a))) (q (q (w 0x341c1a78143027e 0xed41db84189a0f 0xd4c0a0834c876b 0xede2bf89ce8283) (w 0x1da4e7c3211859 0x37c21c4c2d87ca 0x342e1c184f89a13 0x1e32686ca1f0d99)) (q (w 0xd641cf4d0f8a32 0x1c6620387189a23 0x1af21bac37511a9 0x102421746bd8c7a) (w 0x7468ac4911a27 0x34665458d178042 0x146a68dc55f12f5 0xdf45bf4d1d839e))))) (q (q (q (q (w 0x135e05884d69a3f 0x122c246830502d9 0xaa465d84390876 0x238c4f88a25051a) (w 0x19dc33a895f1352 0x1d8c00880b10206 0x34863ba80db031e 0x14d4691cb750c15)) (q (w 0x132c17c8071041e 0x188c35c83ef177e 0xaa418d831d0c4a 0x1be431486b50e12) (w 0x2ce421c879d0dfe 0x1ccc68b869d0942 0x2c21980db1a42 0x1dd40718051009e))) (q (q (w 0x114438c4d21831e 0x1894234849c9a4b 0x1e7417986290c1e 0xbf418d83290d72) (w 0x238c14682a905f6 0x40c33b86751352 0x1dd4071804f00a6 0x34943c080b1031e)) (q (w 0x349e0058d210e8a 0x2efc03b825705f1 0x189425e84c5098e 0x1ae43ce86290c46) (w 0x2c18d831d0652 0x34a63ba80e3009e 0xffc6188c511369 0x148c007877d06d2)))) (q (q (q (w 0xa1c2f985ef05a6 0x1e04058818f01fe 0x34843a28d291a4a 0x26ec1db4d2b8016) (w 0x8e45e188d309c2 0xfac24f84bf00ee 0x1a74206844b0892 0x440058481182e)) (q (w 0xd824ddc7630eba 0xedc1a9819504ca 0x255c324828f054e 0x1c4437686a30d5e) (w 0x1d7400887090e0a 0x1a725e1c7750ec6 0x127c2528449081a 0x34c4dd8bc309ba))) (q (q (w 0x63c69380d101ae 0x1e74317800f0162 0x30c418383050c52 0x34943c08d291a56) (w 0x1dd40058d210e8a 0xd4c33e86c89377 0x33fc35f826b13be 0x18bc2f385eb001e)) (q (w 0x2f0c2714d2b8016 0x346c3ca4bc387fe 0x183c306847f1786 0xbec18283071a56) (w 0x349c61880d701a6 0x1e04058818f0eea 0x26ec3be8d291a4a 0x26ee0058d210e8a))))))) (q (q (q (q (q (q (w 0xce449a80f7089d 0x103425e86210c4a 0xbec35c860f093a 0x1e743148c311886) (w 0x34943c08d291376 0x14c0058d210e8a 0x26ee07f8765009e 0x2ae25e1c4a918c1)) (q (w 0x26ec3814d1b8942 0x17f43c849bb8016 0x349e29085f49a43 0x47c0b8c17101f9) (w 0x7400d800b0236 0x34b617986b89a57 0x10da51cc31d1471 0x30a225bc4b706f2))) (q (q (w 0x5f43124c29860e 0x34be08c80fd14be 0x34c6105833705f1 0x2a2a699c25d0685) (w 0x27243664a8b881a 0x2a2e54584489a6b 0x2d6a67cc5a519f1 0x444608800f05a2)) (q (w 0xd34381800b08aa 0x34de00586af0d8a 0x46469cc4550e05 0x2c69b82a901a2) (w 0x1da43ba801d0036 0x34a43814d379376 0x13c0c8800b1a6e 0x34de22987189a53)))) (q (q (q (w 0x127269dcca7006d 0x189430789351722 0x1e6422a862911c2 0x1d940298d2905f6) (w 0x26ec3b48d37009e 0x2e4610582f88ecb 0x180435c8d311a41 0x1dc0278bbf01c6)) (q (w 0x1d9425e869d098a 0xc1414647658016 0x34860058702977f 0x1ab44d2893d0dc5) (w 0x34435f82a9034a 0x1154608811905a2 0x7400d800b1a42 0x13c0c889bb0ed2))) (q (q (w 0x1dd43b2879d0652 0x1d9469b87328ecb 0x1d964dd87690016 0x7408c81751515) (w 0x3ac005804f0036 0x2a2e4dd87690eca 0xd3c51c82fb1a59 0x30463ba80e30016)) (q (w 0x2c694c6290e05 0x2a2c3ce8d2d8c4a 0x4640b9804f02ea 0x1da4075801b003a) (w 0x2c69c87651376 0x1afa3b2c9bb0ed2 0x33a41688a8b95b2 0xbf416e804f0016))))) (q (q (q (q (w 0x26ec3b487990efa 0x18a42ca8d2e99d3 0x13c00e801b0016 0x34be3b289bb0ed2) (w 0x1c0a69bc00b0e06 0x1ccc69b8d3988ae 0x26ec3b4800b19d2 0x34de0b78c1099d3)) (q (w 0x34f60c1819102e6 0xd3269fc1c90a31 0xc141458215842a 0x34469e81189a83) (w 0x13c00e801b0552 0x34f63ba89bb0ed2 0x165602786290b29 0x3f452f817d0cc1))) (q (q (w 0x1986690800b0eca 0xbe43058535041d 0x1c4261817b093a 0x38c028804f00a6) (w 0x350c67c86f09a87 0x188c312856f093e 0xbec56c46f18016 0x1afc3be84570f02)) (q (w 0x198408b811905a2 0x744dd87690036 0x35160058d210b2a 0x6f431085a50f19) (w 0x127415380770982 0x183c18d83370672 0x351402780530de2 0x17ac168877d0d7e)))) (q (q (q (w 0x198408c811708ae 0x1da43ba801d0036 0x16543b287851376 0x2c67486b91a42) (w 0x33e424f8d0c8cc3 0x17ac3be86230c4a 0x6c07e8119022e 0x1e144dd8769003a)) (q (w 0x2c69085950eca 0x33e633086b30cba 0x17ac3118d430c49 0x1d9452f8d2c9a1b) (w 0x343408b4a5f8016 0x7400d8a5f0232 0x34842ca89bb0ed2 0x33e40058ce90d72))) (q (q (w 0x1da422b8d2e94bf 0x170267ccd211376 0x34b61358d0d87fe 0x2c2b78285001e) (w 0xfac50f8d0e9a5f 0x73c6978621093e 0x17ac2f6877d0d7e 0x3f408c811705a2)) (q (w 0x297c19b833900ee 0x1acc5a1865d19f2 0x34842ca86610d62 0x6c0058ce90d72) (w 0x1e144dd8769003a 0x15e44fa40778eca 0x1b34007837d037a 0xb542f685190bb6)))))) (q (q (w 0x1e14143800b03ae 0x1dc3ce83290eca 0xb4469045958eea 0xe2420185950eda) (w 0x1d944dd876900a6 0x34842f585958efa 0x45c03a824f04b2 0x3f41a18d330232)) (w 0x7400d800b0322 0x1dc4dd8769009e 0x6618eca 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,12064467880474358890500),(6,927837191354343568),(7,16107323504),(10,10200981509),(21,1196169),(22,10134634628),(23,11208376452),(24,13355860100),(27,145138219417609),(28,145140366901257),(29,145140367032329),(30,10201727113),(31,1376393),(35,15089778950057228369924),(49,14942214005766452543494),(53,10671505540),(54,11745247364),(55,13892731012),(59,140199947444277),(71,1878015339741216787),(77,589330491430676115860351524996),(79,128658296758419),(80,2089281327771555914135819929124868),(90,10182836931263069331474),(100,810733705035423890),(101,954848893111279762),(102,954862087519248530),(103,954862087519273109),(112,10256632915856673923090),(113,1466501),(123,819742003801809042),(124,963857191877664914),(125,1071986469458731210),(126,963870386419851410),(136,140204444623063),(160,175926021586973),(177,65289927187889774153334920),(178,1261042532360593416),(180,1477228511835529224),(182,1927017100693637863179502787624964),(184,963870386621178002),(186,14966595740),(197,1585317651738239001),(200,10805821596),(201,10805821592),(203,1342104577746755623),(204,1878024136908111907),(208,169328347815977),(212,10773132750418941878306),(214,11544101029),(215,12080971941),(216,12080996517),(219,1612349146650714147),(226,10847144907794660253730),(231,100067236446375),(232,126455515512999),(233,126456052383911),(234,126456052433063),(236,1603340844260466727),(237,128657424261157),(245,22012264465),(259,8781713157803979694253),(266,1441185969645920293),(272,126941195826498353548836900),(273,16107577515),(287,1333126515751460900),(288,855786745484386458),(313,97318457409704),(314,131953275027628),(315,131953275027624),(322,1148550412170936453),(328,118759605084293),(343,7969822187946138304648),(368,187473041522720),(372,8191345281054270775475),(385,1387141124380139545),(429,1896056129751384131),(432,31057935743269785079670584613980085083178251894788),(438,1671365),(439,1736901),(440,14228750533),(442,118431225142237190671067079735411348652036),(450,6653437517734143567478510691098649),(452,14362984647),(453,15436726471),(454,15436792007),(455,15906513102),(458,12101455968956655894536),(474,186922681638989),(475,1720444884227842110),(489,1585455091161882656),(497,9445818463007429746864),(505,5192893576766296567813323763294216),(512,12396716465226540220488),(513,14027440332),(514,16107839694),(530,128657424294033),(562,2810167),(579,1531273906789916740),(601,1540287703517159503),(603,1540300897388191817),(612,139652943790294),(614,101167217918085),(618,139650057699387),(619,382846104058011673),(621,4685981958108659228713),(632,170428262178854),(638,28253716516),(644,1153061708111863998),(669,71637525772793750729613466),(672,71032767724088456044175514),(682,195720251088973),(686,277331515939561721611654660100),(688,8892398125842777112708),(689,128657088569428),(714,42540123615931220586162977256374313013),(729,42540448193914465113535449317458182318),(739,524942193923226595085950009476),(743,1153058409979224233),(793,14351864145614343290884),(794,59379332710420),(795,14499438098204019703812),(796,14499483139698522718212),(797,3791242392715865111832347824879312316426928132),(798,14794631044877875544068),(799,15089787958356128956422),(800,194069977014345),(801,70730278001252019864174746),(802,227053312335894),(803,1333127614860410888),(804,3547457),(805,1612350796187099206),(808,3252489),(809,14315015698961427202052),(810,1582216129875072045039775274549252),(811,14610163604140780027908),(812,1932084926770348099),(813,14942204997467551956996),(814,3514711),(815,14351918195407746891782),(816,860287594990182453),(817,14610172612439680614406),(818,1582161660512826952449269436645382),(819,3547417),(820,11806163931544514986007),(821,3416379),(822,3252501),(824,462798143642073377909074563627525817286660),(825,1810577),(828,3449113),(830,3514649),(831,3416411),(833,3186987),(834,3252517),(839,3449129),(840,3481897),(842,3547433),(843,3219755),(844,3219787),(846,14630928474),(848,1441212907815034912),(849,3449141),(852,8634076146023964197018),(853,2892119),(855,3449143),(858,3547447),(859,3383611),(860,12483444794),(861,3219773),(862,11695578040494670872580),(863,11275485224),(869,210560637960224),(870,15436234854),(871,10201743384),(872,12080791604),(873,17181671533),(876,16711917713),(877,180875367579668),(878,180877045588038),(880,3187019),(881,1196104),(883,12433447803443052937220),(885,180875837481028),(886,3449173),(888,633902376957390407353552789577),(890,188572553150496),(892,3449175),(894,15704670314),(896,17046847614),(897,2031762),(902,414377900331573318),(903,12215009334),(906,1148554810352271576),(907,3449189),(908,118761685950597),(911,3023207),(913,1896075923175432265),(914,1144036913717919918),(917,3416427),(920,186923084324937),(921,14228275284),(926,7047507516554327998622),(927,112712626946228),(930,14362493014),(931,136905372827793),(932,195720317870121),(933,56830501066711308511998840672438583337),(934,170978219360304),(935,3984960624771434192937),(936,995412627181142148),(941,1153058409375244441),(943,279256165937184806),(946,118209714888757),(953,170435509993527),(964,3800299527601094262825),(976,1121517267924459668),(978,1071985919098699949),(980,11806425146921314607145),(982,990910679573217484),(984,12684951717),(986,828761849185239188),(988,959367887847751827),(990,124259109609619),(992,9187311813598091051032),(994,1071983720074985604),(996,1387249438556594212),(998,923340188796805266),(1000,7932955736791659724947),(1002,972894631594852509),(1004,8043600154838470156311),(1022,981897980142665818),(1124,616564564400369241604278100041),(1125,7969952822025031950489),(1126,8560329690579088072873),(1127,7969961829224420925593),(1128,1121514519010992287),(1129,14462598659850004201478),(1130,1582191371073917402547305542893572),(1131,2089303614319446410256819423412228),(1132,9408897944465281007823),(1133,1067482314773233796),(1134,4058747617561094561865),(1135,140204444598462),(1136,140204444598494),(1137,3383607),(1138,1541626553982344917482255098626052),(1139,1541626551262151142884897198227460),(1140,1612350796187099174),(1141,22079701060),(1142,8744815140767158894724),(1143,995415925716025476),(1144,14698569873),(1145,4169459615997910188102),(1146,3800452668132514504777),(1147,4169428082003351871561),(1148,1531274456545533971),(1149,129208120131762),(1150,2287666511357753344020),(1151,50583239729188),(1152,423388948212391961),(1153,28413151353713248679927833),(1154,1396172513494884393),(1155,186923151433801),(1156,1396163717401862169),(1157,3481957),(1158,8191345281055680061587),(1159,544759813722670512407171031194),(1160,17046741083),(1161,1148548761293119647),(1162,186926976696405),(1163,3481959),(1164,2941239),(1165,119852807921733),(1166,6936804533563573993620),(1167,140203907727582),(1168,140203907596495),(1169,23892369444),(1170,77379443800617322860904580),(1171,7010609527555657932954),(1172,17181548747),(1173,633902372935392136912942972964),(1174,1616818657256849444),(1175,4169459613245909671977),(1176,8744671015681398014084),(1177,1148554810352320734),(1178,1076469725167599760),(1179,1085496718316355754),(1180,9408915964909761839248),(1181,1121518367436087446),(1182,195718774595620),(1183,3383655),(1184,2941237),(1185,1121496924677259414),(1186,9187564044874977255511),(1187,1612476689999913039),(1188,3514697),(1189,27984953380),(1190,8486506695384983290006),(1191,12282388625),(1192,1612349146651025481),(1193,9408825884121859932310),(1194,3023129),(1195,3383679),(1196,2924853),(1197,37386952450068),(1198,1121523865061073065),(1199,3416405),(1200,9408681751339450286230),(1201,1896059428487593992),(1202,187470289600532),(1203,968391031161823382),(1204,2924885),(1205,196268530368532),(1206,3514709),(1207,824258248953872534),(1208,229251731456020),(1209,1153041915425800336),(1210,3547445),(1211,1044962122310926447),(1212,8080642293666678038678),(1213,15704563839),(1214,2548021),(1215,9372067505057135509588),(1216,927846537807249552),(1217,1400642026651025416),(1218,22817710085),(1219,1153058408234655928),(1220,1153061708514517182),(1221,1058466323385409690),(1222,1121500773102297238),(1223,1058472920119468213),(1224,104466155479194),(1225,1153058408301502617),(1226,3481929),(1227,414377899861647401),(1228,1144036913717887150),(1229,17047175313),(1230,2629943),(1231,2941281),(1232,2548009),(1233,1085497812794343556),(1234,3416421),(1235,2924873),(1236,3416373),(1237,2629941),(1238,1153058408301519029),(1239,1153058409979633880),(1240,1535789601649295433),(1241,22885007428),(1242,3394583759515912765460),(1243,131957302050973),(1244,70730351788228314702274719),(1245,100064484040729),(1246,1153061707843354831),(1247,1153061707843297487),(1248,1148521271623344282),(1249,8781695141208057634985),(1250,1612358493171146790),(1251,1612345297286537254),(1252,1612358493171146822),(1253,2916357),(1254,204805),(1255,175925820301343),(1256,382846105064603668),(1257,25703252004),(1258,8080529691030267969683),(1259,1121523865061089461),(1260,2892117),(1261,153933305774088),(1262,71939794188723605458084010),(1263,10330505466592283009044),(1264,1616836251590639624),(1265,1585329197550215200),(1266,128657491050555),(1267,1612349146651091017),(1268,2941285),(1269,1333127614860394504),(1270,8523251547150365376681),(1271,14832795845),(1272,3383639),(1273,696325),(1275,1148554810352296158),(1276,196269738344486),(1277,1121523864993988761),(1278,227055460081734),(1279,140752119775435),(1280,828762948696719399),(1281,50583239688228),(1282,70126220762173494508462216),(1283,1071985919501590726),(1284,819753549076562071),(1285,9445818450360092721284),(1286,999920078253891738),(1287,14228742341),(1288,20737523748),(1289,9445818412972603465831),(1290,196269000269892),(1291,188025011888150),(1292,59379802611785),(1293,1387155418501259289),(1294,124258908332215),(1295,1540287703718486089),(1296,846779546229620799),(1297,195720318197833),(1298,1531274456545533977),(1299,195722801414229),(1300,17046839403),(1301,855786745819873430),(1302,1603328201487458345),(1303,20669964333),(1304,1603343596932210761),(1305,15704662143),(1306,23892697124),(1307,153933305790472),(1308,1441184320042999840),(1309,1441185969578876953),(1310,12987660889599836291097),(1311,1531270607113986073),(1312,170430141227039),(1313,1477224662940393480),(1314,128658297209010),(1315,175925551824927),(1316,4169459615997910245449),(1317,175924880646176),(1318,1085496168627888273),(1319,1540278906014588953),(1320,1261037034668236822),(1321,175925887369241),(1322,195720653922372),(1323,186922681573396),(1324,140204444582108),(1325,1121515618656460869),(1326,195720318197837),(1328,1612345296145539113),(1329,1148554810352263313),(1330,14765490285),(1331,2547993),(1332,136905372786872),(1333,959382179283705925),(1334,170428262178838),(1335,1396163717200535577),(1336,195720318132297),(1337,9187523484437563342993),(1338,1657386792527667248),(1339,1657386792662171721),(1340,1121499673590669476),(1341,59379332751380),(1342,842272648067317908),(1343,140203907711196),(1344,140203907711164),(1345,70730351788228314702381210),(1346,1585329197550215193),(1347,17047568529),(1348,486439342995439636),(1349,6198763581046149054517),(1350,139647708291159),(1351,1153058409375244457),(1352,15839494205),(1353,17181802557),(1354,188573156950054),(1355,8080624266071344644251),(1356,9445818464107142709424),(1357,9187302805307043135638),(1358,28412966877251568434323481),(1359,1121523313090568337),(1360,119860995547220),(1361,1657386792662171689),(1362,1585317652476911696),(1363,12987016785233059700809),(1364,79721505939527),(1365,1612368388574470231),(1366,140203907702929),(1367,1616854396015837264),(1368,9408961004756809900177),(1369,1535779155818766361),(1370,954879131560091793),(1371,963886328935800977),(1372,1540282755446136857),(1373,1085497815008977040),(1374,414377898989232148),(1375,414377898989232153),(1376,1121498024188715062),(1377,1544782504903761945),(1378,1657386792527724585),(1379,414377898519240726),(1380,169328347783188),(1381,423388948346626073),(1382,1657454962584191017),(1383,195717633581097),(1384,10920981438529678942233),(1385,1196177),(1386,175926021685273),(1387,1612349146650828835),(1388,382846104527872041),(1389,3449191),(1390,3137895),(1391,140203907670238),(1392,1585329197550370889),(1393,1612349146650828841),(1394,1387155418031357977),(1395,23892697156),(1396,508958441114083401),(1397,195720317935657),(1398,12483436671),(1399,1121528814340202641),(1400,231451358846998),(1401,17248952465),(1402,15385557452105359728681),(1403,1153058408234393753),(1404,968391031162069145),(1405,7859159751647963676819),(1406,140754602672239),(1407,140754602025023),(1408,124259512541362),(1409,140754603065407),(1410,111230621285991657998114864),(1411,17180762173),(1412,9445854494003337822376),(1413,9408961005855918719144),(1414,4169450583507002105897),(1415,1022396838529867887),(1416,1121524415823224872),(1417,169328817643561),(1418,65289853400927223680278664),(1419,9187446923243293974664),(1420,1121514516997415057),(1421,855787295844245658),(1422,1148548761561784510),(1423,66498779337643690846019736),(1424,124259512524978),(1425,1121513417351569553),(1426,1603343596931948585),(1427,12550824081),(1428,70730351788226115544768659),(1429,3514721),(1430,170432825581606),(1431,17046839387),(1432,193520221159449),(1433,1585329197415997465),(1434,495452590168531014),(1435,495452590168531017),(1436,572008835561480217),(1437,1603410124768157809),(1438,999917878962200774),(1439,194070111248454),(1440,12101573075742046625860),(1441,3481969),(1442,1914091971422060592),(1443,8485961687801656680489),(1444,1657386792460558377),(1445,1477242805889343558),(1446,1531274456545697812),(1447,3023169),(1448,1153061708111864030),(1449,4058770141606545268804),(1450,837767947586076827),(1451,3449161),(1452,71032767638504118662086810),(1453,92368775553073),(1454,196266852524068),(1455,1724175665335251888982071854546948),(1456,128657491918932),(1457,119860995194939),(1458,855787295844245674),(1459,8191322758108935610527),(1460,1153061706769293471),(1461,1117005968963780752),(1462,59377654865961),(1463,756684459239505973),(1464,7822104082230603603991),(1465,119860996030548),(1466,193528878317600),(1467,1044962122310475847),(1468,12483125320),(1469,1153061708312830127),(1470,1153061708514156719),(1471,3468379737511575207961),(1472,77380661371278630511632457),(1473,170431751839791),(1474,130307832791211),(1475,8670825501939333480621),(1476,9445791415016285667460),(1477,8228103644170304241823),(1478,8154316667875466035357),(1479,855787295844024467),(1480,8670825501388973662362),(1481,1071985919434211494),(1482,1062978720179642575),(1483,9445818460807802511536),(1484,8523251548799699968169),(1485,8633891473697612832933),(1486,128656686538949),(1487,12081004709),(1488,13208377722364716834889),(1489,423386197419933718),(1490,1004420374849577106),(1491,9482711950605160300746),(1492,1144036915261096068),(1493,1144036915261587631),(1494,9372026984762097524950),(1495,628946084324743185955758473426),(1496,108208232837426736717086790),(1497,12101573059248231096345),(1498,128657827389637),(1499,16107954385),(1500,972895731106070660),(1501,8781708649257959547066),(1502,10920801280799883427865),(1503,169328347815956),(1504,12617996332615760011289),(1505,1585314902892421152),(1506,139652608213087),(1507,14631256191),(1508,169328750534697),(1509,981902378591313972),(1510,22817710157),(1511,139652607492155),(1512,17047437371),(1513,1153058409375260825),(1514,4169428064409286533161),(1515,23623090193),(1516,22012633095),(1517,1153058408301519001),(1518,1153058408100192409),(1519,1153058409979633848),(1520,1022421581367271574),(1521,973055027054585144357029019652),(1522,1657386792527667241),(1523,16040771783),(1524,1441214007326769193),(1525,13459975101205300746142956716715720708),(1526,4169428083103199060041),(1527,995415378645057725),(1528,194069977014340),(1529,131957099675729),(1530,1441214007192395801),(1531,7932955736791659724953),(1532,1585318751585804361),(1533,1585318751988457545),(1534,9445818464107209556049),(1535,17115392637100354808231985657279463428),(1536,8191327264458147291289),(1537,999917329071923353),(1538,1663173),(1539,4665206772184756009858194104090628),(1540,1153058409375523029),(1541,414377898519330841),(1542,231453372358724),(1543,1914091971287785520),(1544,792339055834383541115814322208),(1545,170978017976361),(1546,2695449),(1547,14499559723433250127876),(1548,1085496718383702214),(1549,1941701),(1550,1067474072261771412),(1551,1603340845535633449),(1552,202317723713613),(1553,12101424440460393652249),(1554,7600842276523323031684),(1555,175926021586969),(1556,169330495365149),(1557,175926021685279),(1558,914340137441411205),(1559,176475643224084),(1560,382840057213919257),(1561,12544200348022356746265),(1562,1603340846676647972),(1563,1121476027580071960),(1564,8781713157805590405295),(1565,162730472669201),(1566,139650259116158),(1567,1153058408234410137),(1568,1144014369366466619),(1569,382840057146810393),(1570,1873523836016967716),(1571,983013855503596981728575774744),(1572,973123632709161347052369739780),(1573,1477227411921223688),(1574,1477290084553793604),(1575,17181671485),(1576,17180631101),(1577,10330559504839807803400),(1578,8855491096657959706676),(1579,8855473082259450224692),(1580,139650056806452),(1581,9187478468235586101401),(1582,120960776315013),(1583,7969961814929762885765),(1584,1585318751183118368),(1585,235851553144864),(1586,1121528813870317752),(1587,927840490963058740),(1588,99141657449598618031161368),(1589,98966449619093),(1590,1333094629511577608),(1591,193520355352608),(1592,990912328639266975),(1593,66499000698575873895497877),(1594,67405362877754689415446675),(1595,12101392913613734617113),(1596,13577312605488443662409),(1597,1441221703706779673),(1598,124258908299411),(1599,124259512279187),(1600,1531274456545533981),(1601,186922681409565),(1602,1657386792661680173),(1603,11806425148020826218537),(1604,9482693929058885583050),(1605,13134590733973505613865),(1606,4169387546856785100807),(1607,2810185),(1608,279798931323641768027426439172),(1609,139652272644191),(1610,8117553796213076697242),(1611,231451224612884),(1612,120411020501140),(1613,8117535783464169840788),(1614,1540282755446284355),(1615,193520221159455),(1616,17047683131),(1617,1544778657552711748),(1618,2892097),(1619,9777116656828877504516),(1620,12101528030949210136644),(1621,22951944199),(1622,162731278016529),(1623,202317723713553),(1624,8781713157805590626503),(1625,1067457028019355804),(1626,2810137),(1627,1387141674135920659),(1628,75264192600692997936677000),(1629,170427993677846),(1630,819740354534367378),(1631,1148544913002586302),(1632,9187334333254019203238),(1633,9408686257138436554922),(1634,5050849886170114468884814239039637),(1635,3023205),(1636,1607847196761096233),(1637,71637488735172821102510234),(1638,8154307660125851435165),(1639,12618036865012607672345),(1640,1531273906789720089),(1641,846779546229489727),(1642,9445719371168894550148),(1643,139653681234011),(1644,918838239980290180),(1645,17115575191167699038926681480905146372),(1646,3800421132487614603289),(1647,31133049948873631826493465),(1648,463918595072901142),(1649,7859159753297432559769),(1650,195720317935661),(1651,486426146708422676),(1653,1333127614860410916),(1654,151103483226555375015700246368043690672132),(1655,194067963543584),(1656,15786164666075751062768738668069830660),(1657,107603585509746316132515893),(1658,8228238769203099328666),(1659,12483338367),(1661,1153058408301404313),(1662,1153058408234295449),(1663,1080991466267156613),(1664,8926175301),(1665,13578199816264370020399),(1666,851278747542061227),(1667,1531399800871174173),(1668,1540282755446136863),(1669,1612349146651091023),(1670,1657386792661884976),(1672,12175256455500821782597),(1673,990912328840544404),(1674,120410819035284),(1675,14698586245),(1676,117107787341951),(1677,1540281106178695193),(1678,71939609680754869359984808),(1679,31133308234815862091333657),(1680,2031749),(1681,1585407822161231904),(1682,136903627808901),(1683,1121523315305283753),(1684,17249067154),(1685,7969957311330068406405),(1686,1657386792661884969),(1688,9408897926320587399322),(1689,1144045709810909342),(1690,13208904664963206750278),(1691,6490841545395528340370406439821344),(1692,119311307055250),(1693,188180185631259202587132502020),(1694,96725503523373617894637621),(1695,8781695141206178521257),(1696,1441321209710420013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108727,get4 s2108727 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108727 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc5fc81b90ca9 0x2cac0d08c29054e 0x1d5c35186af0df2 0x16542b786170ea6) (w 0xb442f587810d7e 0x2c3be8d2108ae 0x12ac3b1875d0022 0x1dd403b879d0652)) (q (w 0x58403987650f0a 0x740be8119022e 0x5cc4dd87690036 0xb4438145958cc2) (w 0x2c2ca827313eb 0x5f408b807100a2 0x26ec3b4801b003a 0x73a2cac66102e6))) (q (q (w 0x5cc08b859513ea 0x2c330807102fa 0x26ec3b4801d0036 0xdcc50381d28b2b) (w 0x10dc37e82d10bda 0x185c2fb856f0f32 0x1acc357865d0ea6 0x1da400581b3054e)) (q (w 0x12ac3ba83291376 0x1d943c280770f3a 0xdcc2b7851883a7 0x287c21b86170f1a) (w 0x1acc357865d0ea6 0x1454272897a8cc3 0x27d638b84ee92f7 0x25ec2b789d30c2d)))) (q (q (q (w 0x6f43c68369034a 0x1df435f8661054e 0x115c16885ed0f02 0xca44dd87690016) (w 0x1dc3ce84ab0eea 0x1c0c0e987650f0a 0x34dc0c841d38016 0x6541ba46618306)) (q (w 0x1be414584b7086e 0x304417d86c50d46 0x185c35c8b8305e6 0x1d74008800b0bf6) (w 0x165425580e30ec6 0x3741538a410efa 0x45c0c8816f0306 0x1e7419482a901a2))) (q (q (w 0x1dd43b2878500ee 0x744dd87690036 0x30421bac04f03a6 0x5bc1ba87590c92) (w 0x34408b81830322 0x13c00e801b0552 0x1dc3ce85950652 0x1dd44dd876903a6)) (q (w 0x234c0c186a086eb 0x34406f8639022e 0x12dc5fc8d410c2e 0x1b143a98d070872) (w 0x257c4d4865d1656 0xdd435686b30d5e 0x1e6422b87810efa 0x7400d801103a6))))) (q (q (q (q (w 0x26ec3b487630eba 0x1e7425587750652 0x74e3b2878500ee 0x10e406886610231) (w 0x1acc357865d0d8a 0x1da4027801d0036 0x12ac3ba83291376 0x1d943c280770f3a)) (q (w 0x305a1bac1d30b2a 0xb4446986bf0342 0x1e043cc83d309ba 0x345c35186f91656) (w 0x34f434e86c50d92 0x2c30b85f91706 0x12ac3b1875d0022 0x4640c18a411a56))) (q (q (w 0xca41ba82a901a2 0x1d943c280770f3a 0x1da400d801d0eea 0x34f22cac1d31376) (w 0xdd42ca87590c92 0x1dc3ce832903a6 0x63c36740778eea 0xbec1a781830232)) (q (w 0x6c005801f053e 0x1dc3b880e3003a 0x74e3ba82a901a2 0x138a1bac62f135d) (w 0xffc6118595882e 0x63c0848375001e 0x1b145ab86790016 0x1e0401a86c91656)))) (q (q (q (w 0x1e343a287190efa 0x1afc36781bd01b6 0x7c14e82cd059e 0x1dc4071801d0016) (w 0x1dd415382a900ee 0x74e005870303a6 0xb3c17d8ad50d9d 0x1b143cc829d053e)) (q (w 0x2c00f81d30d5e 0x1dc3b880e3003a 0xc7453e86b883a7 0x74005801f03a6) (w 0x1dc3b8877501c6 0x7400f8a7c83a7 0xc6c4c4466181c6 0x1c6617d8ad48d43))) (q (q (w 0x2bc43b2c6c5053e 0x1b3c06d85eb0d42 0x4443c2800b059e 0x7c03b8771053a) (w 0x1dd40e980e3003a 0xab435787648d43 0x6f416786cf01b6 0x7c14e82cd0d7e)) (q (w 0x1dc3b880e3003a 0x2c35086cd0eea 0xab40888744855b 0x5ec17c42ad8016) (w 0x1894142858f041e 0xc7435c862316fa 0x14400582ad0636 0x1dc414e85eb0eea)))))) (q (q (q (q (q (w 0x38c00e801f00ee 0xc3c67b41d383a6 0x38c00e801f053e 0x74c3ce80770ee2) (w 0x36c3a682a883a7 0x1b3c14f82fb0eea 0x74c007826b059e 0x7c14e82cd0d7e)) (q (w 0x1dc3b880e3003a 0x16541cd42858016 0x19e45ab8b2b0212 0xffc1a786c50d92) (w 0x1e043be818f006a 0xbec14287451a4a 0x1b3c16686bf053e 0x7400f829d059e))) (q (q (w 0x3c03b877101c6 0x1b220e9c00b03a6 0x198435c428598c6 0x1dd400581d3063a) (w 0x2c38180770ee2 0x91411d834c80ef 0xab618d8ad483a7 0x2c4081459585f6)) (q (w 0xd43714661831e 0x742350c00b146e 0x1924379474d84b2 0x1dd619a86268ecb) (w 0x172e31385cb0c49 0x189a4bdc24f04e9 0x32e24ddc5a10982 0x6c00f89d38a42)))) (q (q (q (w 0x38c2664a0780ee 0x1dc22a8c5e899b 0x6c22b82ae94bf 0xada608c04f003a) (w 0x13c086819102e6 0x10e2086c07701c6 0x18ac3124c5f8942 0x1afc568800e98c7)) (q (w 0x287c3c68a070a3a 0x2b46005868f0df2 0x1e542ca85c50c45 0x11fc1ff860b0c1e) (w 0x1b1438484dd09c2 0x1a74250877d15a2 0x63c3148d170be2 0x34943c284cd0da2))) (q (q (w 0x2c6908c110d9e 0x165468c879c8b2b 0xffc37145958016 0x304600584e315a3) (w 0x111c1b985031a69 0x1afa65cc00b0bea 0x1df467f83691846 0x265448b8cb90bce)) (q (w 0x2c52f86cf001e 0x4cc1988c2c9973 0x34435c82b7089e 0x19ec363810318f6) (w 0x134c23b84751972 0x1b44058862f093e 0x297c367818f099a 0x1a7420685e508fe))))) (q (q (q (q (w 0x2c2ca87810902 0x138233dc0e300ee 0x3c608867b15a2 0x297c367818f0c5e) (w 0x281c3b6467b8016 0xd4c4e2826b0f1a 0xadc15c831b0366 0x2b6c324810301a2)) (q (w 0x19ec38487110cf2 0x297c36780b1031e 0x1dc2ca878101c6 0x18bc00784cd0da2) (w 0x994338467b8016 0x2b541a983b7060a 0x34406c82b70636 0x19e44ab86490206))) (q (q (w 0x1c2438287110dda 0x38c3b1875d0022 0x2c4317800f00ee 0x1b44480848d031e) (w 0x1e14255800b099a 0x30462ca87810cf6 0x3044270800b15a1 0x2c317800f031e)) (q (w 0x2b4633d87850956 0x285c37b89a51459 0x45c67f80d10d7e 0xa4408685e70efa) (w 0x19ec3c28ad10ed2 0x1e0400e801b0c5e 0x2c26686d10b2a 0x19ee0c386548523)))) (q (q (q (w 0x138413482650afe 0x15341ff8a750b76 0x1c24679860b001e 0x1bec37c89a51686) (w 0x11fc245848d0dee 0xda406888c9142e 0x1e143be81170956 0x6c0088a5f021a)) (q (w 0x1e043b1875d003a 0x17cc26686d10b2a 0x43600582910be2 0x232623f86d309d5) (w 0x257c3be8369169a 0x3440818677134a 0x2b52568c18f0162 0x257c3628b4d18a2))) (q (q (w 0x2d3605886770cf2 0x11fc32487190c1d 0xffc4e289b50e52 0x281c29186cd001e) (w 0xda45a689df0eda 0x1b8c005818f0162 0xadc15c831b0366 0x17c408686cf15a2)) (q (w 0x16543c080e30522 0x2c26686d100ee 0xcd46218778821b 0x116a148c0770636) (w 0x18a42f986250886 0x38c07f8291056e 0x1b4403b85950f02 0x4343ce800b099a))))))) (q (q (q (q (q (q (w 0x1dc19a86f08523 0x11fc50c46f18c52 0xc64306860f0a9a 0x14402786290de2) (w 0x1e143be8781099a 0x1e74148876914be 0x2c3818595021a 0xa461af84ee821b)) (q (w 0x2442266c0f50579 0xb0c3814595866a 0x1de60d289708de3 0x1e023cec38b089d) (w 0x349436886cf09ae 0x1df43cc82c30592 0x1dc00586bf021a 0x24464d2893c8f03))) (q (q (w 0x1b8a4b8c2c90e05 0x2c43bc867713be 0xda463b4a5f831e 0x68c0ee4ad186fa) (w 0x1bd421b4b4d84ce 0xdf468b869d0942 0x10bc0c7847f0efa 0x1ccc69082c90d9e)) (q (w 0x43403b8021003a 0x763c087850016 0x863688a5f0d9d 0x43403b82c30592) (w 0x1c0c00e800b0d7e 0x2b44371401d8016 0x1afc05887790dae 0xb0c36887810f0a)))) (q (q (q (w 0x43469082c90d9e 0x182a37ac00b00ee 0x153423f8c5d0bd6 0x26943848aeb09ba) (w 0x1b4435f86f70df2 0xb24367818f0586 0x128403b810d1a42 0x102434e87810f0a)) (q (w 0x2c00e86f50e66 0x1de450f86e28ef3 0x1a743c087850942 0x7437a87330812) (w 0x12fc224401d8016 0x1de625084368deb 0xb1c381478186fa 0x1dc086801d14bf))) (q (q (w 0x297c086401d8016 0x1db63b6800b00ee 0x25ae1b4896b1459 0x25940588d010839) (w 0x1db6058876d034a 0x259635f826714a5 0x147c0fb826114a5 0x6c00f82db0396)) (q (w 0x1dc00e878d021a 0x297e36280ff050e 0x194c33e81650cbd 0x2f0c27684850e36) (w 0x8f45fd84dd006a 0x2b5452984a10efa 0x1afc3c281a5031e 0x4452f8a071a4a))))) (q (q (q (q (w 0x743c687630eba 0x1db43998d170d3a 0x59638486c50016 0x2c5038bf50d7d) (w 0x594007870317f7 0x1b14005801d0f1a 0xd4c1078a2082cb 0x147c0fb826104de)) (q (w 0x38c028801b003e 0x1dc00e878d0396 0xaf40bb81388037 0x183431883351382) (w 0x72c0c7801b0ada 0x144027805305b6 0x743c6810d01c6 0x1b1468b828700ee))) (q (q (w 0x2c07f876d0e66 0x31742f5860e8037 0x12840c784dd08fe 0x6c6928785003f) (w 0x59417d82fd0d72 0x1ccc68b869d021a 0x13e384800b0eda 0x345c34e801f0219)) (q (w 0x13942f284070f0a 0x1ccc071801d0f1a 0x165403b401f8016 0x9be0bb80f882cb) (w 0x72c0b282bd05e6 0xbf435c801f05b6 0x1a74143810d05f6 0x179420387091a2e)))) (q (q (q (w 0x743c680ff09ca 0x1db439980e300ee 0x16342a1401f8016 0x1e645fd87950abe) (w 0x14c07c8073075a 0x13942f284071a2e 0x38c00e878d01fe 0x14e005876d0e66)) (q (w 0x163428e862f0ba9 0x9cc5fd87950abe 0x1440e581cd05b6 0x743c6810d00ee) (w 0xaf2028c0ff050e 0x7c0298051055a 0x7e362807701c6 0xbec17e801b0d71))) (q (q (w 0x6e00f800b14be 0x1e140c784a11a45 0x1e5400d8d250c5e 0x1e44027854f0a9a) (w 0x345c34e8709003e 0x6e005876d0e66 0x2b41b3823b0ca9 0x2b3c0b481df03c6)) (q (w 0x1df406c803513be 0x1d8c3ae80110d42 0x1afc0d28d250f0a 0x1ccc0c7800b140e) (w 0x1a3c5ab87030016 0x1e3400d87170cf2 0x46005876d003a 0x99c62f810103c5)))))) (q (q (q (q (q (w 0x281c69286bf0f0a 0x2efc68b869d0f32 0x1db4399801d0f1a 0x1a3c00881a70016) (w 0x259200dc6f90d46 0xc14381800b140e 0x2c008801b0d8a 0x188a008c01d0f1a)) (q (w 0x2c378401b8c56 0x43403b80110ee2 0x2a8c57f834c8023 0x18ac4c4401d84d6) (w 0x444b88768803f 0x2e0058077021a 0x46272859f1871 0x239a027c0db0205))) (q (q (w 0x13b4028c1a3033a 0x10e40b3810280a7 0x8fc27d407781b2 0x86431c40ad8376) (w 0x38e5ff88d303ba 0x40621d83d90871 0x14402980ad01c5 0xdac1b188e480a7)) (q (w 0x38e25584d8815b 0x43625c832d0c2d 0x9ec0b2c5fb0d71 0x12ac59c41698e02) (w 0x1b8c60786c683bf 0x1b3c35f826b184e 0x8fe00782cf059a 0xa6c0a6899102c9)))) (q (q (q (w 0xd0c1948169047e 0x1534035806d0e02 0x2b4c46d83170abe 0xb401789430e1e) (w 0xb340d641658016 0x1ae20b4c29b053e 0x5a413d823f8c02 0x183c477815b0d3a)) (q (w 0xc5c2b381650c52 0x5960058ad311b6 0x15bc2bc87c50d99 0x13942cd851a855b) (w 0x5960b2870287b3 0x4e228fc5fd0df9 0x2c156459582a2 0x1a86112820c855b))) (q (q (w 0x2a04378c5f90e01 0x8fa3aec4910d3a 0x1a7456987510622 0x1d763ae800b0922) (w 0xba43b1c14f026d 0x1c0a3b4c5e308ee 0x1d763ae860b0c5e 0x13443b6c4511771)) (q (w 0x178c035806f0c62 0x182c3ae8d290016 0x2c03586110ed2 0x1dc611682748ed3) (w 0x1bc23bec2271a09 0x1da434e87030c52 0x2d6c2e046f18c16 0x145c28d85210ade))))) (q (q (q (q (w 0x1be45a18a1f0d9a 0xffc57087090e16 0x3c2f0802f0062 0x1a74250847f0eba) (w 0x1b8c00586f10922 0x2c2f1876c8de3 0x1d7437887448ebb 0x147c34e46f18e06)) (q (w 0x1824248849b1712 0x2c3788ad30c06 0x1da614980c88a3f 0x1bc42f18c1b0851) (w 0xdb4217476d8a3e 0x10bc0ac87688f0b 0x115c2f38c1b0c1e 0x147c37885e30e06))) (q (q (w 0x34e406447698eda 0x10bc3b681590526 0x178c28f86f11836 0x27244cf84e08de3) (w 0xdf41ff818f0956 0x1d14367800f0e02 0x1d7422b862f0c52 0x1b8c378860f0e06)) (q (w 0x145c366876d0a3e 0xbc01885e10ed2 0x54417a451f8016 0x313c14646f182ba) (w 0x3124327803a8ebb 0x2c40c78bbf0212 0x1db600588ec8ed3 0x16a3c6c00b11b5)))) (q (q (q (w 0x2c498405b8016 0x1e5600588ee8f23 0x282a3ccc00b1345 0x2c2e348db8016) (w 0x158600585608b8f 0x2ee23a8c00b0ea1 0x2c3e248e58016 0xc600580308f8b)) (q (w 0x1ba017c00b005d 0x2c016406f8016 0x1ae005806a805b 0x2ea204dc00b0135) (w 0x2c03648ed8016 0x23be0058c2480db 0x2e22492c00b1249 0x2c66c49318016))) (q (q (w 0x2e0058cd492cb 0x19524b8c40b15a5 0x17b40fa49a384d2 0x21c04189df83ee) (w 0x2b6c39d8a76940f 0x282e2a6856f09f6 0x2b4c05f8a7b0fe9 0x1cf413c829d014a)) (q (w 0x28862a6806700ca 0x12c02483350631 0x188c51081d514bf 0x14843f885ed00ce) (w 0x1b642f3860f03ce 0x1fc429188091416 0x282e0d985211002 0x211442a8bd5108d)))))))) (q (q (q (q (q (q (q (w 0x214a510c82d10a2 0x5640644a778ae2 0xae40be80f8959f 0x137257fc5e3056a) (w 0x38a5adc18d091a 0x1b3a5c4c3fd0916 0x2e925d4c7dd001a 0x276420d4ba5813a)) (q (w 0x28325dcc0b316b6 0x1c3a5fdc40919ea 0x1452607c7e9001a 0xc5c3074c118392) (w 0xc4c3cc4c258f1a 0x4e2616c60f0c16 0x57402d414b8296 0x11442144c39879a))) (q (q (w 0x12fc09884769893 0x101c6244c4f8822 0x3146290895c9893 0x1cd262ec2830e1d) (w 0xc3402d463f8c7e 0x9ec14c830d8616 0xae43a682b68e6b 0x2d961878b6498ef)) (q (w 0x32e629182c70be1 0x28460d28a111791 0x1ff266ac0c50855 0x24407e4cd98bf2) (w 0x12da674c11f023a 0x19467444b793e2 0x3f2679c0850106 0x10a43fa4cf5813a)))) (q (q (q (w 0x33e64d286f699ef 0x33fe08889450ff1 0x1f7460d8c3119ed 0x319c58687e105a2) (w 0x177c033806500d2 0x188c18d854d05f6 0x16d4026856d0a62 0x183c2f9860b0096)) (q (w 0xb0c39e4cf78db2 0x15b4298862319ee 0x12c026860f0c16 0x17cc36c806700ca) (w 0x27c450f4cf78b6a 0x1884389849f1a03 0x15342e287f909d6 0x1fd41b4860b0222))) (q (q (w 0x20043f8836d0852 0x13467b8809135e 0x26be2f786d90bbe 0x1b64305855f1465) (w 0x13aa67bc9af1022 0xffc1b485bb198e 0x204458787f11a0b 0x1b64305854d135e)) (q (w 0x1fd24d7ccf71012 0x1344d78cf78f5a 0x11ea4d7c6d90bbe 0x1b2c30b4d0f826a) (w 0x1fa43ee8329031e 0x112c24f80f301ce 0xdcc55487f9088e 0x2d6423d46cb8bbe))))) (q (q (q (q (w 0x17e418d87fd026a 0x19c03280690c2e 0x2aa656985e10bbe 0x127c252890d0ff9) (w 0x1d542fd87ed1552 0x2c3c36589c9122e 0x204417d880115a6 0x2014314861109ca)) (q (w 0x194034854d0a9e 0x26bc36c85df00ce 0x17ec55487ec8d97 0x2b4e58785f7100a) (w 0x15e468bc6291021 0x2c3c68b4d199a0a 0x26bc36587f11a0a 0x1b2c31788088d97))) (q (q (w 0x133c22446cb935e 0x1343658cf6935f 0x1fd2365c6d90bbe 0x33de3f880a514ae) (w 0x6cc01a8a070fc1 0xdf41ff84ff0732 0x114422b87f90fba 0x20045cf87f119ee)) (q (w 0x1b2c025842509ca 0x25b4389893f050e 0x1e1267bc71b1292 0x25b451f47858bbe) (w 0x1e143fa83690e36 0x345e02686d919ee 0x1394543856d14b1 0xe4c1be8801150f)))) (q (q (q (w 0x1f7422a87f907fe 0x16d402583691a2e 0x1e143fa871b1292 0x13436c86cb19ee) (w 0x2cbc3fe4cf78fe2 0x31ac539847b1416 0x281c22b842f03aa 0x2bac1b487e10fea)) (q (w 0x1a42a6853709d6 0x1b642ef806700ca 0x12c1438b9f0d96 0x12ac56e8aa8965f) (w 0x204418c8b0f1392 0x12430586110c52 0xdf459786d90096 0xa1c02687f106da))) (q (q (w 0x2aa63fc880119ee 0x182c2f585e703f9 0x13bc2a681a50fc2 0x2aa45cf8a5b09d6) (w 0xa1c67b8b3b09ca 0x1b6404380830096 0xc3c4cd4aa98d96 0x153430586110c52)) (q (w 0x1f9436c84eb1337 0x296e3658a5b1552 0x20424cdc6d91335 0x34142b78579147a) (w 0x1c6c595899b1a32 0x1f7455487e514b6 0xffc22887f508aa 0x20424cdc6cb0fe2)))))) (q (q (q (q (q (w 0x153c6828b0f14b2 0x200427288050ada 0x11443f887f51336 0x1b2c36c804b009a) (w 0x134543499b8b6a 0x28f62da86d90096 0x29663a98adb1555 0x204458784ab15a6)) (q (w 0x28f440086d90c52 0x2bb251ec99b0ff2 0x1b6451e860f061e 0x116a52dcaa90fca) (w 0x26404981170f0a 0xcfc16184cb08f6 0x296c40888e10c46 0x14dc298830f02ca))) (q (q (w 0x28f4305860f0ada 0x1940258069009a 0x177c042808300ce 0x1f942da86cb0db2) (w 0x29323c2c99b1552 0x1e1440484e50a3a 0x18bc08885b29337 0x224043806700d2)) (q (w 0x16ce4cd87851012 0x21c298862f0bb9 0x14c63c288090112 0x14c451ec55f0bad) (w 0x202404480870b66 0x21c51e45318f0a 0x2a3459a45b38112 0xdf42d9856f0b1e)))) (q (q (q (w 0x1b2c29887f9128a 0x266c40087851012 0x1b642e2860a8a63 0x202429886cb0bce) (w 0x2240438a990f0a 0x202429886cb0bce 0x44451445318f0a 0x1fe440287851012)) (q (w 0x20243658531128a 0x1002298c7f10f0a 0x117209fc13f0dce 0x4d417b44018172) (w 0xaf40f482b68b67 0x14c6298880c83d3 0x16e430882fb0699 0x8641a646cb8a9a))) (q (q (w 0x1e1624087fc8dcf 0x266e14e80910b8d 0x2632514c8e31211 0xdcc5bf4a3d8682) (w 0x281c28987e90366 0x29362988521153e 0xd3252dc26b06a9 0xca44844a87960a)) (q (w 0x27ae01a89ea951b 0x10e2486c4111219 0xd0a25cc0d90972 0x27f436a4a999286) (w 0x9944d14aa986fa 0x1e7c03c87611347 0x2b4e12388d29557 0x2bb629081d503e9))))) (q (q (q (q (w 0x134582c36d1891 0x1c142704b0f8db2 0xca40c78a29165f 0xb446794a298956) (w 0x1fe451487dd08ae 0x1fa43f883ff161e 0x197c2c085c09453 0xdc1bc864d1556)) (q (w 0x2e241cd8393030e 0x1b0436a8d0709c2 0x1e437487050e6e 0x2aae1ff84ab0f3e) (w 0x20041b985210a25 0x185c50f84370ade 0x12ac298895713e2 0x3fc3f883691556))) (q (q (w 0x1fe40eb87e90652 0x1f72514ca290fea 0x1fe42558a291672 0x2c9c2f24a298fd2) (w 0x17e43f687fd081a 0x19c03280690bf6 0x20345148aab8a62 0x2c3e2af860a9453)) (q (w 0x1b642fb88050c5e 0x28a64068a291012 0x2e7a593c1b31659 0x12c0fb81fb059a) (w 0x284a59cc0870106 0x2bce2bc880915e6 0x269439c8a750fe1 0x2024135854d09da)))) (q (q (q (w 0x179259dc7e115de 0x18441738b7f91e2 0x6943f68b3b0a8a 0x14c40348c670bf6) (w 0x28a43f0806700ca 0x9ec5bf42e78ce6 0x201417385fb0fda 0x203457788090ae6)) (q (w 0x17e43fe856f0a62 0x2004032806700d2 0x18bc50942e795e6 0x234a509c5791012) (w 0x6940dc83090d76 0x13b459683b70346 0x17ec38b86af12ae 0x15342de873b0e6e))) (q (q (w 0xd340c382fb0c22 0x1e7c03c814106a6 0xb9c33987e90652 0x1aee51487e104d6) (w 0x1704579c3ff0fe1 0x9ac35d86c71686 0x1aee1738a290fc2 0x1636577858d1465)) (q (w 0x1aee2c686bb1011 0x13ec39486b51659 0x156c3294a33837a 0x200435d880c9677) (w 0x28a43f082e71466 0x9fc58042e78fd2 0x12ac3f687fd0ff2 0x1a430b85fb0bf2))))))) (q (q (q (q (q (q (w 0x1aee298806700ca 0x9fc13c84d50fd9 0x153455188089453 0x2dfe30786110c5e) (w 0xbec2c68be91011 0x1d545a1867316fe 0x1aec40687590c92 0x6b414c458d85ce)) (q (w 0x2a7c40646bb8096 0x1636173858d0fc2 0x1fd4252848109b9 0x1a420684070ffa) (w 0x33023aac06700ca 0x14c450e4b7f84f2 0x12ac52c861697d3 0x16344008aab0ff2))) (q (q (w 0x30dc0c787548b1b 0x23c43fe47558ff2 0x19c03280690bf2 0xb9c13f85310bca) (w 0x16362c683230fda 0xe2478c9710bc9 0x12bc63049718c9e 0xef41dc84e294b3)) (q (w 0x86410f83549557 0x2034509858c8433 0x319622b8c6498c3 0x1bda478c53111e1) (w 0x45c06884391296 0x1a46338ab5034a 0x214041806700ca 0x19ea4a5c7f506d2)))) (q (q (q (w 0x13845ad8b890ab6 0x1be45a1870914ea 0x1e7c03c87610df6 0x9ac2c0857f0956) (w 0x28a447887f50fc2 0x20241ff8613153e 0xb9c630880115de 0x19ee2c6856f101a)) (q (w 0x26341a0830f0d75 0x252c33d843901a2 0x19c03285e50fe2 0x23c43f084ab0a62) (w 0x200454f8a290592 0x184c173880d18c2 0x1aee50988008cf7 0x13a453a48f1953e))) (q (q (w 0x2d5c5a181e31846 0x1384384870b0d1e 0xd40c7826b07fe 0x202457786ba9297) (w 0x16342b787e11296 0x1fc433d87dd0956 0x27e4276467b901a 0x7ec0cd854d0366)) (q (w 0x20242918a730bae 0xb1c400857906fa 0x2240438083153e 0x20342c6856f05ce) (w 0x1f92044c67b0fe2 0x2c40688be9147a 0x1c2c08481070eaa 0x19436f89950cce))))) (q (q (q (q (w 0x30dc0c7861300ce 0xb9c151880d0112 0x202428e85128cf7 0x308c1cb83ff06e6) (w 0x1fc401a83690cf6 0x30dc2c6856f0a62 0xb9c151880d0112 0x1fd4406858d0d76)) (q (w 0x101c2988c7c8cf7 0x1d5613c85e48d77 0x101c3d086bb0192 0x14c402487e10cf6) (w 0x2243fc8b190db2 0x2034478880d05ce 0x185a044c2e70b1a 0x102c3d642e795ba))) (q (q (w 0x19ee4c182aa8b1b 0x10ba218c36d0861 0x18a42f746bb884a 0x252c24f88e08f5b) (w 0x14c428a851d1012 0x1f8404488110366 0x1f963f8880d153e 0x1fd405281db0861)) (q (w 0x1a3c518810903c6 0x170439d87170cf2 0x202440283ff04d6 0x1f942b785930b36) (w 0x2a7c3f0818f006a 0x224408804d101a 0x344a0edc7f10ce6 0x317c08287fd014a)))) (q (q (q (w 0x203462487f901b6 0x28c461187f506ba 0x1c5c33c8b570df2 0xffc033806500d2) (w 0x148459c47e5806a 0x1cec3f287e1101a 0x20141ff854f0b76 0x15bc2c9859b1012)) (q (w 0x1fa43f881b30ce6 0x76e044881103b6 0xe6401a8b111019 0x146c1b9851516ae) (w 0xffc0d9853103b6 0x7642e147e58fe2 0x1b5c4d288050a9e 0x20241ff80350732))) (q (q (w 0x1f845f287f083b3 0x6cc29885150a42 0x20442a68ab0900b 0x1f840ec88050112) (w 0x146c1b985150a42 0x1fc40d9853103b6 0x76640487e50e76 0x13b22c5c63f0b15)) (q (w 0x764406463f832a 0x76428e880c83b3 0x6cc29881db0a2a 0x76e265862083b3) (w 0x2244088a631019 0x87c124816c8fcb 0x170c2e0814506ce 0x308c1cc8a53184e)))))) (q (q (q (q (q (w 0x2524363873b0212 0x1a4c348868f0cfa 0xd4135894b03c2 0x63c1ff80790ec2) (w 0x79452687f882db 0x1454289849f0882 0x182c2b6859b0c42 0x13431485ef0be2)) (q (w 0x22440885310096 0x5b43f085210ce6 0x20340ec87e51012 0x76635d842882db) (w 0x1fc20f2c6290be1 0xb0c3da416d82da 0x10fc55b424984f2 0x250c5058c76887f))) (q (q (w 0x26b42f285f1087e 0x3fc29882790586 0x10fe044881102da 0x1b1c5a18af30b75) (w 0xc74311834f0ade 0x1fb421f87e90e7a 0x15340338065061e 0x18a4305860f05f6)) (q (w 0x63c04488110ce6 0x17cc50581f4887f 0x1aee04380830be2 0x1cf60b6806703a9) (w 0x1fd4218858d0191 0x13450387f106d2 0xb1c39e40498092 0x1f840cd86bb0092)))) (q (q (q (w 0x319c57584ed09d6 0x2044033806500d2 0x10fc2a680ff0112 0x19cc40686290c16) (w 0x289a024c0891022 0x202440687470a9a 0x2cda026c7f50092 0x132c25086210ade)) (q (w 0x101c20487f90ffa 0x1fc4275835d03b2 0x2ab4315860b0a9a 0x19c03280690ce6) (w 0x5b440080891022 0x12602680491012 0x2032026c27b0bc9 0x76604488110c52))) (q (q (w 0x1e843fc8cdb1781 0xa3405280b10fea 0x1aec16387e9064e 0x1e43b0819b033e) (w 0x200404488110f3e 0x76438989f102da 0x12438e8975196e 0x319c14581a50fc2)) (q (w 0x25d4033806500d2 0x189424f8355047a 0x183c17d834f0636 0x19240c786730c16) (w 0x2044024880d0e3a 0x17c20b6c1d90112 0x1fb42e2831d1582 0x5b421f830f1012))))) (q (q (q (q (w 0x63c1a7831b0c46 0x2034305860f05f6 0x764024871d0c92 0x12604488110ce6) (w 0xdc3278c170831 0x8f64af841882db 0xa7a218c40d12a5 0x1af4184443f818a)) (q (w 0x163618786108613 0x7f2210c4211569 0x20c03382d115da 0x203402487dd010e) (w 0x253c0258b9f16de 0x1a4033806518ce 0x183c17d860b0a9a 0x1b6404488110c52))) (q (q (w 0x115407e404b901a 0x20c0328117023e 0xb3c13e894f010a 0x1243ee880d0096) (w 0x1fd453d87f0810f 0x1243ee880d1646 0x29940258087014a 0x1b6402580870526)) (q (w 0x764305404b901a 0x21e40686d90a9a 0x1bbc3f08b431589 0x29414b841d0d76) (w 0xb3c305860f010e 0x2c8c3fa83690db2 0x22440887f107fe 0x76640680490fba)))) (q (q (q (w 0x123401b8269194d 0xe6c5628a750916 0x25b44a487390832 0x66c61a871b134a) (w 0xda41ff81d9053a 0xb3c59187f50fe2 0x1243ee80790ec2 0x1e6025880d010e)) (q (w 0x27407e8a5f0569 0x17c408b84551416 0x20c03282d10be6 0x183c02487dd010a) (w 0x182c02585310bca 0x224408880d0db2 0x1b1439d801c81fb 0x3f43f081a509fa))) (q (q (w 0x1b6430782fb010e 0x319c40680891022 0x19c032880900f2 0xc6c586401d80d2) (w 0x132c16886250fc2 0x108420484070be6 0x1e4633801d156a 0x19c03280691012)) (q (w 0x179404380490fba 0x183c17d804b0a62 0x203404488110db2 0x10242e281da803b) (w 0x1a42128ab50bde 0x12c29885e500ca 0x44455686d90c16 0x20340448811003a))))))))) (q (q (q (q (q (q (q (q (w 0x2f6c67a811880cf 0x20c0328067128a 0x179402487dd010a 0x1fe4556804b0a62) (w 0x224408801d0222 0x33fc4c9404b901a 0x1f7400e8aad0096 0x224408880d0092)) (q (w 0x224408880d0c52 0x1260d98976803b 0x12e3d080911275 0x19613c899b18ed) (w 0x9e407682c10571 0x9fc19a82b480cf 0x1e620385e480d3 0x20e1be86dd0725))) (q (q (w 0x1bca042c0a50535 0x1b0c52940878cce 0x2602044c26b1352 0x343e240fd803a) (w 0x26413741d9803a 0x7400686cc83b7 0xa4e27286fc84df 0xe2a210c0991979)) (q (w 0x94c106442587ca 0x19ce13f8cc28a63 0x301a35dc3ef1775 0x9fc66246bd8f16) (w 0x1b762b88b368db3 0x336a39ec02717fd 0x5c05647478052 0x14600b8050815b)))) (q (q (q (w 0x16a62d480750b55 0x33922d5c2810fa1 0xb415e45578aae 0x131c0068c0f005e) (w 0x744774761803a 0x24d23e8c25b0f3f 0x299c08147dd82fa 0x36c058818f1212)) (q (w 0x1f9612e85ac8fc3 0xda41ff8ca3143d 0x168c31147e986fa 0x13142d086208fdb) (w 0x1fb619d87ec8fe3 0x21423fac1c70569 0xb23fcc85514ee 0x1882400c01d001a))) (q (q (w 0x201600e86250fba 0xcfa404c099026d 0x694418480d82fa 0x23be1b48b529023) (w 0x3242478c5fb108d 0x13544234945830e 0x254e06d8814929f 0xe4a4bbc5970c41)) (q (w 0x319a1b3c3fb06ce 0x214a1fdc33d0676 0x17e442749818bfe 0x266e09682f69307) (w 0x21624fcc17908ed 0x6044fc4a078bf2 0x282e25888d293f3 0x2022509c5f710b1))))) (q (q (q (q (w 0x169c313480982ee 0x28a607982bc944f 0x31d251ec3e50759 0x29362f085df02fe) (w 0x1c9c32e84ab143d 0x183c0ad829a94bf 0x298e00e830f1262 0x299600e8c250c15)) (q (w 0x125424b89651261 0x18044574a73803a 0xb0c4584a7790f6 0x29b253dc2790536) (w 0x1f0c3fd8051011a 0x106c1b1836b0c02 0x1bb4357823d09da 0x309c36286c30e2e))) (q (q (w 0x208441c831d04d6 0x14630082cf059a 0xa840cd891b1405 0x29ec43188b100a2) (w 0x56c09e854d08fe 0xb74306855f14ee 0x29cc498849b1126 0x14600e860114ca)) (q (w 0x188c48dc2550419 0x7d253dc58f0a8e 0xa5405b8839007a 0x7540518bd5052e) (w 0xcf40be817910c6 0x151c12e85a1001a 0x139434e88ab1236 0xbec16e85df0bc2)))) (q (q (q (w 0x246c2a44297803a 0xa5e16e897b052e 0x227c54fcbed1109 0x22ac2d187fd098e) (w 0x1424311849f07de 0x29ec53b82970c4a 0x18244b283c108fe 0x2f443008051062a)) (q (w 0x745328a7305ba 0xa5e48d854680a3 0x29ee00e800d0d71 0x63c20d8765069d) (w 0x28c05280b71032 0x15242ef85e10d72 0x32123b2c31b1236 0x264c40c4aad84d2))) (q (q (w 0x5f40bc87649563 0xa5c12e85a114f6 0x25941e082fb08fe 0x21fc18a875110e2) (w 0xc3c5328a73178e 0x1d9600e80510c1a 0x15242a182570419 0x2064559885a956b)) (q (w 0x2dc15b88730836 0x5fc26380a5052a 0xfbc2d1800d149a 0x189431186b9093e) (w 0x21fc3b28ab50bc2 0x1d441e08bc710e2 0x183418a8965061e 0x1445328a7308fe)))))) (q (q (q (q (q (w 0x28644374765803a 0x126c438854d08fe 0x14453287650f1a 0x24244144051803a) (w 0x1c4c471886b114e 0x740068164949b 0x1fc452684ec82cb 0xc6c2a6833902ca)) (q (w 0x22c42fc88c682cb 0x5a415f82cb02ca 0xa7c12a819b035a 0x9ec5318b1b05ee) (w 0x159c0a8815b00a2 0x29cc3b286090f1a 0x185a028c01d14ca 0x123c23d41658652))) (q (q (w 0x15e417389c48ecb 0xb0c04887b485cf 0x10ea526c2811286 0xd141454a639946) (w 0x1a544ba82a703ba 0x13bc389871d11c6 0x2e2a1a2c1bd034a 0x24407b4ab38302)) (q (w 0x2b060a88808956f 0x103423e843108ea 0x1452576c3e915bb 0x7415c85170fba) (w 0x743c685448fbb 0x8d411982a095df 0xc3600e830c95e7 0x2c4632589190551)))) (q (q (q (w 0x1d4258cc3291189 0x1f4415e4751803a 0x68431c4b238c46 0x13042618b6a9673) (w 0x8cc14f4b53803a 0x744b2860d16d7 0x2e2e1188b9e96df 0x55c67185e30855)) (q (w 0x10b25ddc0c502aa 0x16a5e0c40708a6 0x124e00e8493091e 0x14625edc55f0a8d) (w 0x743cf800d0062 0xbc40bc859497d3 0x743b64bff85ee 0x1e3600e878c8edb))) (q (q (w 0x24d202dc01d00b5 0x7401e4935803a 0x1e4600e8790807b 0x1e5249cc01d1271) (w 0x743cc4795803a 0x236e00e88da8f33 0x158255dc01d1575 0x740064561803a)) (q (w 0x25ce00e8972801b 0x24c2492c01d1249 0x744b24931803a 0x2e00e800a92cb) (w 0x1cd2603c01d1859 0x7461c4735803a 0x284e5098852803b 0x852612c1b51659))))) (q (q (q (q (w 0x87c37342158436 0x87e3158c068437 0x87c46d83110ea1 0x17e4454421f8c56) (w 0xc4c188805a8dcf 0x30de2d38622985b 0x2f9e28a8be70a2d 0x182c2b4c56912c9)) (q (w 0x9ac6134c398c1e 0x31d65238c9098c3 0x12041b48bf11549 0x182c24c896498fb) (w 0x236c2b48c858c1a 0x2bfe0178afe9947 0x329e2ff85fd10e9 0x2cf25c3c311170d))) (q (q (w 0x26ac1454b3d88a2 0x149c3ad4cbd869a 0x4b41d4805a9983 0x10245068cc388ea) (w 0x330e6618476998b 0x31240ac83cb00b5 0x72c15c4cdb8f42 0xa6c060879899c7)) (q (w 0x165c40046098c12 0x151a679cb7d0c46 0x9f4380420d841a 0x73419d82b499eb) (w 0x32c02a81ac99ef 0xafc3fa45c78b8e 0x16843134cff84f2 0x7e411582749a0f)))) (q (q (q (w 0xc046484d1783f6 0x140c2ef844e9a33 0x338a690cbe903b2 0x1d12691c279057e) (w 0xafc4f64d25801a 0x103c0354d2984f2 0x131c07a8511089e 0x1a1634286568a23)) (q (w 0x176c2e9822f04e5 0x167c2ce8800845f 0x34ae20787008b3b 0x34be079840f089d) (w 0x78a0c4c18918a5 0x1c0210ac21504ce 0xb8420d4267801a 0x314e079802c85c3))) (q (q (w 0xb2266c33d0999 0x32269ac2bd1452 0xaf269bc42d0faa 0x166400d4d39838e) (w 0x340e68a289a7b 0x73469a4d438502 0x1784018851a9a6b 0x13146a181cd1a6a)) (q (w 0x89c1074d35898e 0x5ec13f82f91566 0x2c942a78cc89a87 0x3516140851e9993) (w 0xd4a6a3c62b1945 0x63c69d4945928a 0x6ac1504d49831a 0x303c627870e9a97))))))) (q (q (q (q (q (q (w 0x3c42274d4d870e 0x178414e40f1881e 0x35462cd86269a9f 0x10245fd8b9d08f5) (w 0x29f613d8a7c9aa7 0x355618a856b0c19 0x61426e816b020d 0x355e12c8342830b)) (q (w 0xa9a4cdc30d1335 0x9ec6354d598142 0x15cc14986cc9ab7 0x16a156c2ad0af2) (w 0xb943084d5d8626 0x358661686109abf 0x22726b1c6490e39 0xb2c06545638ac6))) (q (q (w 0x182a6b2c299053e 0x12ac4534d678c62 0x22dc1be888a9ad3 0x35b62c18b349ad7) (w 0x35be46284ab1149 0x22fa6b8c2cd0531 0x69441e4d738bee 0x130423c4d7590a6)) (q (w 0x215462188269aef 0x54c0664d7990f6 0x21426bdc11b023a 0x35f641d8877190e) (w 0x22a445d89c7111d 0x35fe0a68136938f 0x36060c0817908f1 0x15126c1c64918c1)))) (q (q (q (w 0x28ca6c2c25d04aa 0x226444a88350ae6 0x28326c3c89710be 0xe226c4c18102f2) (w 0x357c6a94d8b8882 0x363e208806c9b1b 0x23026bfc0931afd 0x21e26c8c87f0bfe)) (q (w 0x36562fd8d938bee 0x53c4044d919b22 0x343e683709013 0x365e208806e8f9b) (w 0x23a26ccc4c108ea 0x148468e4d9b837a 0x4d447288ec9a3b 0xb2c14d4d9d88f6))) (q (q (w 0x229c65488b89b3f 0x368638d8949111a 0x239207cc09901f1 0x308a6d1c4bb001a) (w 0x204442349a7934e 0x369613c829c9023 0x301423a861d1b21 0x369e1b784090c16)) (q (w 0x369a6d4c06f1739 0xcfa6c6c36f1b1a 0x27343b34da780ea 0x27362fd88728ecf) (w 0x21f262acc5510b1 0x16bc0ec4dab9942 0x111c22a84209b5b 0x9f457d4daf889e))))) (q (q (q (q (w 0x343e2088d0e95f7 0x11d26d8c00d07ce 0xa5a6d4c90d1b52 0x2ad26d9c25d040e) (w 0xdc42ef8db580b2 0x1f3650787cd08f6 0xfbc1b88059052d 0x36cc3e68d9708ea)) (q (w 0x36ca3e6ca0f1b02 0x11d26d9cd8d180a 0x36e62048db7980a 0xd026ddc5fb04cd) (w 0x36cc3058db90c3a 0x1f366c687cd1b12 0x5e4035841108ed 0x36362068da29b13))) (q (q (w 0xc4c1728c9500b5 0xdbc20486110622 0xc3414f42e58f9a 0x5440bc81368f9b) (w 0x25b420c889a992b 0x27bc1724da38e36 0x36f6140806e9b67 0x36ca6dfc11905a5)) (q (w 0x27ba172c2e50922 0x97431049ef8922 0x21cc06d88189b67 0x56c0ae829e9b83) (w 0x37162fb889c9b87 0x20aa6e3c5fb1139 0x372644e88591202 0x1aa6e5c4d510fd)))) (q (q (q (w 0x32a6e6c5e504fa 0x373e14c82a104fa 0x347a6e8c02b03e9 0x21cc40c81bd0956) (w 0x20c443f886f10ee 0xeac2d84d1f90b6 0x361410485450a92 0x1f3613d87cc9ba7)) (q (w 0x17946eac28311c9 0x376610485489baf 0x368c45f8a551185 0x22dc2c188bc94ab) (w 0x15e42b988b49bb7 0x3409b4ddb9bb6 0x37764f78a7e826f 0x30141b683c908e9))) (q (q (w 0x378640884ee9bbf 0x47c3dc81710235 0xb43cf82bc82e3 0x17ec43e4de3801a) (w 0x379e1c084369bcb 0x32646f4c17b1afd 0xcbc42f4deb9aa6 0xad41608ba4865f)) (q (w 0x36425d2c5e3057a 0x287c43b4ddd9bba 0xa7a6f6c86f10e6 0x37a423d4def9afe) (w 0x314c2254df188ea 0x37d65198c0e9be7 0x23926fbc13100d5 0x6a6fcc44b0122)))))) (q (q (q (q (q (w 0xca442d401b8b1e 0x19ae33582de9bf7 0xb946ee801b1b55 0x354c6f4842a8037) (w 0x6ac14c4ddd9b72 0x169c0e4851a9bd3 0xaf416280f89bfb 0x3e66f181c7056a)) (q (w 0x13941b88a0f1b69 0x167c0bd8136858b 0x377c2a1876500ae 0x13941628c0506da) (w 0x1c42d842c5972a 0x378e2d182069b6b 0x21ea6ffc5fb10ed 0x37fc2bc8e018bf6))) (q (q (w 0x38162ff88be9c07 0xb2c12f81ed1a9d 0x72402c873f0422 0x4dc1b685290bca) (w 0x53c22e861916aa 0xdbc3088c990c16 0x12f45ce847b1be2 0x36dc00d82e50982)) (q (w 0x6c6b341ed93de 0x20920f6c1ed13de 0x7b42924b558bfe 0xb20f6c2c50036) (w 0x254c42642c58122 0x6c0f6852492a7 0x6c6028c708037 0x381443e401b93de)))) (q (q (q (w 0x283c2ef8ab503db 0x6c204837100b2 0xdc618e885e8037 0x6a255ac31d10d1) (w 0x104403541a98d0a 0x224450f88808d0b 0x32a44324d4f912a 0x287c4324ca990ba)) (q (w 0xffc6544d6790ba 0x20ea654c85d10c2 0x1adc36a4a5b94b6 0x273c46942df85be) (w 0x11ec2608b9c8d6f 0xafc14c4db788ee 0x5dc2274e0784f2 0x35a66b488c69c13))) (q (q (w 0x25e2705c32310ed 0x310443f4979881a 0x38364a487409883 0x21e2707c0990059) (w 0x200415d4e118bf6 0xc8c4374e138f3e 0x35166a285e49c2b 0x32a70bc1bd09e1)) (q (w 0x386614f8299059e 0x214270dc1a51405 0x35fa70ec83b1792 0x37c46a98b9d00e6) (w 0x2b8c4224e1f8812 0x2f544364e21905a 0x21fc45d88c51086 0x38961628c769c47))))) (q (q (q (q (w 0x10aa713c5791465 0x2eaa714c4091be2 0x135468f4bab80ea 0x211c2b98cc89a3f) (w 0x13547088e011062 0xefc714836e9c23 0x182c2f3861112ca 0x216a00dc01b13de)) (q (w 0x38ae4188877068a 0x6c716c73f06d9 0x13ca00dc9ef0c22 0x359c43044f38336) (w 0x2c6658c88689acf 0x1b4037806b1b59 0x1bf42b78cc89b5b 0x1c0a717c00f0d7e))) (q (q (w 0x33744154e318822 0x210c44788a910da 0xd144364e339176 0xdba71ac84310b2) (w 0x343c3814e378812 0x283e00d8a0f1c73 0x38ee1f583ef0a35 0x283c6a981350e05)) (q (w 0xa0c2f24a0f8036 0x38fe18886109c7b 0x390671b801b1986 0x16a721c32910cd) (w 0x11d423b83bf025a 0x39067208a0e9c8b 0x11ec723c2eb0a91 0x39241df8c2c9c93)))) (q (q (q (w 0x17842398b589c93 0x38dc7248e3908e7 0xb9400d8a0f1c82 0x186430542e58c22) (w 0x179c1df8d9c941f 0xc44305805b0c52 0xb9471b801b0626 0x18b45be42e58c22)) (q (w 0x2d6652f89e6877f 0x184417283111c89 0x176200dce370036 0xbc2172c3e107de) (w 0x37f429443e1861a 0x225c330882496fb 0x69441a4d9d90a6 0x95c28d4e379096))) (q (q (w 0x15cc6824e3984a6 0x1d8c6f74e418a9e 0x21a454e88268ec7 0x16ba6f7c899114a) (w 0x27bc00d4e4587de 0x249e18889268037 0x20cc4438e1710b9 0xd41f949ef90de)) (q (w 0x3926113825e87e7 0x1c2a6bacd751405 0x2d161ff826b168a 0x392e018802d0899) (w 0x1f3413d822507c1 0x376c5ac86e287c3 0xfc4133826f1a4a 0x217a1c6c5a9071a)))))))) (q (q (q (q (q (q (q (w 0x38622d4c835037a 0x2202726c30d04f6 0x1b42d64e4f87fe 0x178c23682409ca3) (w 0x39561918c409ca7 0x231272bc7170e11 0x308a72cc88f1a1a 0x9541074e0d9c1a)) (q (w 0x124a58dcb1b05ee 0x31422e4e5b8482 0x3272ec429085e 0x20043ce4e5f8662) (w 0x3986212844e8f3b 0x1c0a62ec27f18b9 0x96c2d84e63801a 0x16ce14185b29ccb))) (q (q (w 0x24324bbc4c112ed 0x124c5064db19b62 0x5ac0b381069ccf 0x39a6095847682cf) (w 0x39ae7338493163d 0x232a634c65118d1 0x39401648cb8812 0x35606a87469cdb)) (q (w 0x344a737c5fb10e1 0x160c43c4e71817e 0xf5c6884e7390ee 0x39d60c684e287af) (w 0x8940d64e77982e 0xc2461588d29cf3 0x2b9c00d4c2b8c72 0xea41e74e7b86ba)))) (q (q (q (w 0x330e3ca8cc2879f 0x39f6014802709fd 0x13aa73fc20900b5 0x162427d4e81877a) (w 0x3440814e838376 0xbc40968e7e9d0b 0x25943084e7f85e6 0x39fc5c38d5c9d0f)) (q (w 0x1364109813e9abb 0x11fc3ca841b09ba 0x39fe00686be827f 0x3a2603e807f06a5) (w 0x3312745c03903c5 0x16cc3814cc58926 0x161e2c38d0a9d1b 0x342e25f820b0019))) (q (q (w 0x399e09982411ccd 0x3a3618882091d19 0x266e13d899b00b5 0x392e72580e70891) (w 0xa62747c06f075d 0x3a4618581ab04f6 0xe62749c1c70f3d 0x20403d87f706fa)) (q (w 0x20403e84e29d2b 0x37642f082f69d2f 0x119c23483110412 0x24343814e998f2a) (w 0x3a366f28e8d0f2a 0x3a6e2af8e991ac1 0x3a6c1e785d10c15 0x37942af801b1d32))))) (q (q (q (q (w 0x17dc44445d19d1a 0x3a6620484289d1b 0x35ca74dc4e71c79 0x164410345d18ba2) (w 0x354c68942078ac2 0x182c3cc8abb029e 0x158624888db161e 0x11e2102c20505e1)) (q (w 0xbca2c8c475152e 0x2d742774a9784aa 0x17462e888c69577 0xa6a5aec5fb1031) (w 0x19520a9c15302aa 0x104457f4e9d9852 0x2bce579849295ff 0x2c0274fc7a51989))) (q (q (w 0x29cc5324ea189ce 0x3a8e18d8b6494e7 0x16346cf80c10f19 0x373a752c27b061e) (w 0x14ec4cd4dcf8356 0x103457f453b825a 0x15241f485b09337 0x159c111826d15de)) (q (w 0x2bfe3c686108b63 0x7d2753c3a91859 0x183a754c231045a 0x18c4306878d092e) (w 0x12543054eab8ba2 0x18c46f2876d185a 0xcac6484de59d56 0x38c0868b5b0c2e)))) (q (q (q (w 0x3aae44b88a30956 0x3ab624a8c2d0c19 0x354a757c2090b65 0x3ac62158e9918d6) (w 0x3ace27680ad09d5 0x125c75ac76d0c1d 0x17446f24eb78f1a 0x37c468945d19ae6)) (q (w 0xc3c4b283cb0786 0x1244204860f0c16 0x379605580ac9ae7 0x234a2e8c5d1118d) (w 0x327e2be85b7193e 0x10720dfc1bf09f5 0x16f275cc28f09d2 0x2d0c2be84fb0476))) (q (q (w 0x39c016423b922e 0x3af600687329d77 0x12f43104ebf8672 0x47c0f782a09d83) (w 0x15042d941ef8596 0x18822a0c5df026a 0x35fc6894ec38b1e 0x3b1e0c7804e9d8b)) (q (w 0x5f40bc8e6108f9 0x188a765c4bd1d93 0x171453f4ecd8676 0x4dc5414ecf8c42) (w 0x22444f388809507 0x279c3714ed1912a 0x1664137800d1a4a 0x11a472d4ed38ade)))))) (q (q (q (q (q (w 0xcd46798b229cb7 0x1ffc74a87ee9dab 0x3b5613f8ed49d2b 0xcec76bc9771cc5) (w 0x385c4354ed9867a 0x28625680a09db7 0x7b4761c62b1d85 0x119c5874edd8ba2)) (q (w 0x381476fc25517b6 0x21f476e8b530c3e 0x381276ec5d10c56 0x34f45a94ee19d86) (w 0x174443e8edd1dc2 0x3a7e1d58e9e9dbb 0x189419b83391dad 0xcdc69e4ed78c56))) (q (q (w 0x3b7476b8b531dc3 0x3b1450645d18ba2 0x344c0bc8d7e9d8b 0xa9c42f4ed7941a) (w 0xf0423e4edd8b52 0x385c48c8a609dc7 0x22e2773c37d1dcb 0x36e47624edb9db6)) (q (w 0x3ba61d587a49b73 0x16b2576c3ed15d9 0x36e2775c07300e2 0x102424884771bee) (w 0x3bbe17e88549ddb 0x181c778c1ab1c0d 0x15347594ef38f2a 0x3bde18e8c0e9deb)))) (q (q (q (w 0x177c3ca846b0f49 0xeee1dd8e8088d7 0x1e9674383a90a85 0x217c4228a25102d) (w 0x186c01681e89d03 0x186c30741e98c16 0x11e4093814f01f2 0x16840f4878d0a66)) (q (w 0x49e1d4859081f3 0x18420f4c0731b4d 0x17fc37e4da7936e 0x10446cb8e509df3) (w 0x3bee2488ec49ca3 0x209277ec18f1049 0x20fa77fc8a31212 0x22dc780c8691c2e))) (q (q (w 0x3c161f483ae9e07 0x1492783c5ff1079 0x368c75945d18ba2 0x37405588fc9b47) (w 0x3c260598de491fb 0x310a785c5ff10f9 0x24fc3604f0d863a 0x9940e1834d09f6)) (q (w 0x37de6fb84769e1f 0x11f2788cc1711f1 0x1f92560c4751582 0x24847314aed95da) (w 0x188457686249e27 0x1024248892495db 0x217c77388349e2b 0x160c44e4ee79102))))) (q (q (q (q (w 0x10945604583912e 0xcbc4384ac1888e 0x244648886d6865f 0x23d278bc2fd15b1) (w 0x38941244f198956 0x112278dc2c304f2 0x2742560c40d1582 0xa6c14c80a50336)) (q (w 0x2b6442649d186d2 0x17ec4374f1d906e 0xb3c22b81709e3f 0x267470b4171818a) (w 0x3c8e6ff88ba9e43 0x3c960cd80a51b49 0x3c9e551871f15c5 0xcf43e888011285))) (q (q (w 0x22741b4888e9e53 0x3cb62fd88c49e57 0x1e72797c2c50f69 0x188476587f104ba) (w 0x2b042f3862515da 0x3cc601689429d97 0x1f924f0c9e109f1 0x3cce312862103d2)) (q (w 0x2afe44c8abf104d 0x7526dac0731b69 0x38044624f3584b2 0x113c697802c9e6f) (w 0x3ce62068475084a 0x11dc23a84251b5d 0x3b2c2e84f3b881a 0x15a43074ecb881a)))) (q (q (q (w 0x35543ca8c388ad3 0x17ec4364f3d8c5e 0x18e41ed8c9e9e7f 0x2ec45718e8908fe) (w 0x18444e589c51cfa 0x269448b8b2b0d8a 0x1acc35782fb0602 0x2f5418e86ad0d62)) (q (w 0x156479f81bd1c2e 0x210a1edc54d0ab6 0x31d45624bb18bf6 0x1abc5a1823b0d8a) (w 0x385c17f83010d62 0x1e6c3eb886d1c46 0x2ec41ed85fb04d6 0x20c4713885a87b7))) (q (q (w 0x3cdc78d83db10fe 0x3cda1edc5d11e7a 0x13b25d8c5d11e7a 0x36042c84c75998e) (w 0x179c53984e69c47 0x9e42e88ac11602 0x3d061e78e869e7f 0xc5c4c683a91c45)) (q (w 0x298c4e880d112ca 0x22741b4837d07fe 0x274613c88a9111e 0x21c443784ab0fd1) (w 0xb344e885fb10e6 0x3cfc2e88a731de6 0x27466c88bb107b6 0x1e5422a89651b9d))))))) (q (q (q (q (w 0x3cec5608495092e 0x21ba6e7c5d1059a 0x15e42fd887316b2 0x13ac36584f896b3) (w 0x11fc4d2893f0c92 0x1c3436b86d50dbe 0xda41be83ff1696 0x22a4447889d1882)) (q (w 0x17ec45d4b5996b2 0x27464e88f229e7f 0x3c8a1edc3db1e45 0x2ec41ed8dcf16b2) (w 0x3c6443743db93a2 0x372c26a887310e2 0x223c4cb884293a3 0x39cc59a4bb190b2))) (q (q (w 0x21bc587837d0956 0x274426a847f10e6 0x149c31783db1b96 0x135c40c49d18ba2) (w 0x253c438883110de 0x316c1ed894f89aa 0x221a6e7c9d10ba2 0x225441d88511e2e)) (q (w 0x373e1ed8dcf10ee 0x17446e785231e6d 0x224452f8ed09ce7 0x20c4e64f199102) (w 0x3c6478f836907fe 0x30f450040838af2 0x1b54068893f138e 0xda41ff8b4b14c6)))) (q (q (q (w 0x22a4447889d06fa 0xb1c7398f230106 0x2d724e6c5d11b9e 0x257c20f88f10162) (w 0x3aa40d989c50e42 0xda4682854d0c1a 0x310c40d4a018af2 0x298e43788491c2a)) (q (w 0x2806737803d1402 0x2d76058818f1369 0x20ac61ec36907fe 0x385642c888f113a) (w 0x21444118e0b1885 0x38545008877112a 0x249423f87951403 0x103462d8ac10bce))) (w 0xb1c73983db139a 0x4e6c5d11b9e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,12064467880474358890500),(5,140752186941637),(6,113261375897747),(7,16107323504),(8,1062978720179380399),(10,10200981509),(13,129758010237125),(14,130306960498860),(15,140203907670206),(16,810731505608990761),(21,1196169),(22,1237138),(23,1368210),(24,1630354),(27,145138219417609),(28,145140366901257),(29,145140367032329),(30,1245321),(31,1376393),(35,15089778950057228369924),(36,1044962122310475815),(37,9187478468785342161043),(38,124258908332213),(39,10330568524683647590420),(40,17181794485),(41,267919925828286292564210884132610034374600720658776068),(45,13691617436),(49,14942214005766452543494),(50,569516497928940579173858312344),(51,968374537346662553),(52,1148520721666203814),(53,1302674),(54,1433746),(55,1695890),(59,12618834002143833432084),(60,124259244089522),(65,69521130789170109341376615),(66,846777897163571221),(67,2793753),(68,1391674411291320345),(71,1878015339741216787),(77,71939757254721205549359317),(79,128658296758419),(80,17115737490068282096683381142187016196),(86,210470662604424519479910858758),(90,10182836931263069331474),(100,810733705035423890),(101,954848893111279762),(102,954862087519248530),(103,954862087519273109),(106,17115575191167699038926685329665687556),(112,10256632915856673923090),(113,1585336893997506640),(120,999917328065093779),(123,819742003801809042),(124,2843670361806229595048306115070904849829011602),(125,1071986469458731210),(126,113262516822174),(128,188022327468054),(134,1720444884026581023),(136,140204444623063),(147,581898921964671134584806817948),(155,7600896323567142273179),(159,3925393975684767657809079003226673768938209284),(160,175926021586973),(165,981873240057274514),(169,828761849185181853),(177,65289927187889774153334920),(178,1720444884026638391),(179,1261060124546637832),(180,9187325324955051458708),(182,6896229735601608885873161007079428),(184,616558824954601489610138919048),(186,14966595740),(194,12987768886366803533832),(196,1261054626854281224),(197,1585317651738239001),(200,10805821596),(201,10805821592),(203,1342104577746755623),(204,1878024136908111907),(208,169328347815977),(212,1541591888941272553707278082113540),(214,11544101029),(215,12080971941),(216,12080996517),(219,1612349146650714147),(223,1612349146650763299),(226,10847144907794660253730),(231,100067236446375),(232,126455515512999),(233,175925887361063),(234,126456052433063),(236,8781690634858308944030),(237,117658147291287),(239,69824827285529),(242,140204444549304),(244,113812272791734),(245,22012264465),(246,16644915386),(247,576945347238037414245242708116),(258,7010609527555859275949),(259,8892389100502855819420),(262,71939794188730202393526444),(266,11807249306751695396872),(268,175929175679008),(269,175929175818285),(271,140203907522747),(272,126941195826498353548836900),(273,16107577515),(279,77380144857964063808143528),(285,1914091971288031279),(286,229254349103172),(287,12483444827),(288,855786745484386458),(292,1121496924677275796),(307,1144027566728003710),(311,1035941175671111782),(313,97318457409704),(314,131953275027628),(315,131953275027624),(322,176477925244960),(328,195717969240100),(329,127008827916394),(331,71939794188730202729169068),(342,80272872579183),(343,7969822187946138304648),(354,1237141),(367,12138236856667090534426),(368,423388948212219924),(370,9445818463006825767088),(371,4685981958111276548134),(372,8191345281054270775475),(385,1387141124380139545),(388,188185324230183448801647394820),(390,112162871140533),(407,7822257256847622438975),(418,463908148705927209),(429,1896056129751384131),(432,31057935743269785079670584613980085083178251894788),(435,1477242805352472646),(438,1671365),(439,1736901),(440,954863182198333499),(442,136905372786904),(450,6653437517734143567478510691098649),(452,14362984647),(453,15436726471),(454,345766766378200393130817001427847041237138),(455,15906513102),(458,12101455968956655894536),(474,186922681638989),(475,1720444884227842110),(477,23891517517),(479,1148554810351902895),(487,71335294317890093301997764),(489,1585455091161882656),(491,12175278980096028401733),(492,1148547113099509926),(493,628943968372467925232603578549),(496,7527127368819182772372),(497,9445818463007429746864),(505,5192893576766296567813323763294233),(509,9408767324130752495668),(512,9150562459341116579987),(513,14027440332),(514,16107839694),(528,100065961246871),(530,15436701895),(536,1148538315932745878),(543,7859159751647963676825),(562,2810167),(565,1071985918763294931),(569,71032767728592055201939643),(579,1531273906789916740),(585,121510733455532),(601,1540287703517159503),(603,1860056470931497033),(604,1540300897387798553),(612,139652943790294),(614,9408807852129016660127),(618,139650057699387),(619,382846104058011673),(621,4685981958108659228713),(632,170428262178854),(633,195724143591492),(638,28253716516),(644,1153061708111863998),(648,77077839584549566758051999),(655,14295654546),(664,102266125508775),(669,39383146286144804600067481766267814045),(672,71032767724088454567911571),(682,195720251088973),(683,195720250826797),(686,277331515939561721611654660100),(688,140753663385813),(689,139653681938516),(692,1153054011664597173),(705,9371999948312939389012),(707,1612358492499927119),(709,2555858464789129534723152861593606),(710,129757137559733),(712,67103500542403732950991004),(714,995415375020777618),(718,1076489519061254295),(724,7822239234750920949799),(725,968378385838825619),(728,5152326321579259692758757990015132),(729,986391685037899923),(739,524942193923226597284973289618),(741,1148550411768807614),(743,1153058409979224233),(744,136355080093915),(772,72846525383869030970310809),(793,14351864145614343290884),(794,59379332710420),(795,14499438098204019703812),(796,14499483139698522718212),(797,3791242392715865111832347824879312316426928132),(798,14794631044877875544068),(799,195720317820963),(800,194069977014345),(801,70730278001252019864174746),(802,227053312335894),(803,1333127614860410888),(804,3547457),(805,1612350796187099206),(808,3252489),(809,14315015698961427202052),(810,1582216129875072045039775274549252),(811,14610163604140780027908),(812,1932084926770348099),(813,14942204997467551956996),(814,3514711),(815,14351918195407746891782),(816,1261054628464893974),(817,14610172612439680614406),(818,1582161660512826952449269436645382),(819,3547417),(820,11806163931544514986007),(821,15384863813639971618842),(822,3252501),(824,462798143642073377909074563627525817286660),(825,1148521271623344298),(828,3449113),(829,2029326516585909895176),(830,3514649),(831,3416411),(833,3186987),(834,14698569887),(839,3449129),(840,3481897),(842,3547433),(843,3219755),(844,3219787),(846,14630928474),(848,102266259726501),(849,3449141),(852,8634076146023964197018),(853,2892119),(855,3449143),(858,3547447),(859,970641707743265122871740071942),(860,12483444794),(861,1058470172212977850),(862,569483248557709473859642834972),(863,11275485224),(869,11806907061221991489598),(870,15436234854),(871,10201743384),(872,12080791604),(873,17181671533),(876,616558823995375301376735379605),(877,180875367579668),(878,4169446102449645084745),(880,3187019),(881,1196104),(883,139652338770006),(885,180875837481028),(886,3449173),(888,995399983804268701),(890,8080646800015889784982),(892,3449175),(894,15704670314),(896,17046847614),(897,2031762),(902,414377900331573318),(903,12215009334),(906,1148554810352271576),(907,3449189),(908,175934544527385),(911,3023207),(913,1896075923175432265),(914,1144036913717919918),(917,3416427),(920,186923084324937),(921,14228275284),(922,918837140670292132),(926,2089281327771039405301756061679620),(927,112712626946228),(930,14362493014),(931,2089303612203088261587729672962052),(932,195720317870121),(933,56830501066711308511998840672438583337),(934,126456656363687),(935,3984960624771434192937),(936,14832804012),(938,124258908299445),(941,1153058409375244441),(942,1387249437482852372),(943,279256165937184806),(944,631416825583015253458940182582),(945,56221729135165843711418514),(946,8080633286467893411994),(947,1245189),(948,56498437496288963642952000015119286276),(950,130307900022971),(952,131954080358574),(953,170435509993527),(954,1148548761762881719),(956,188022595969094),(958,103915862737067),(960,1540287703517159497),(962,8043708253328718405717),(964,3800299527601094262825),(966,15906726044),(968,130305752391836),(970,14832853164),(972,16175177884),(974,69521425950599287017947294),(975,113261375971486),(976,1121517267924459668),(978,71939794188743398815129781),(980,11806425146921314607145),(982,140204444549336),(984,12684951717),(986,828761849185239188),(988,959367887847751827),(990,124259109609619),(992,9187311813598091051032),(994,130857387704466),(996,1387249438556594212),(998,918837140468826260),(1000,131405465313438),(1002,972894631594852509),(1004,8043600154838470156311),(1006,574474002033287802400930152614),(1008,3210116308882340356121),(1010,8855513644349823500479),(1012,4169428083102863499337),(1014,1153061708111470767),(1016,1153061708111732943),(1018,7010591510958326538409),(1020,8855491124149307170868),(1022,981897980142665818),(1024,113261375897751),(1026,1153061707239186583),(1028,103916332343447),(1030,860289795624386711),(1032,837768498012176421),(1124,195730250375236),(1125,8080646798915438813337),(1126,8560329690579088072873),(1127,7969961829224420925593),(1128,1121514519010992287),(1129,14462598659850004201478),(1130,1582191371073917402547305542893572),(1131,2089303614319446410256819423412228),(1132,9408897944465281007823),(1133,140753663336636),(1134,4058747617561094561865),(1135,140204444598462),(1136,140204444598494),(1137,3383607),(1138,118761685926034),(1139,1541626551262151142884897198227460),(1140,1612350796187099174),(1141,22079701060),(1142,139652943757458),(1143,4058770141606545367113),(1144,102266662019124),(1145,4169459615997910188102),(1146,3800452668132514504777),(1147,4169428082003351871561),(1148,1531274456545533971),(1149,129208120131762),(1150,26297272802366881110859795),(1151,50583239729188),(1152,423388948212391961),(1153,28413151353713248679927833),(1154,1396172513494884393),(1155,186923151433801),(1156,1396163717401862169),(1157,3481957),(1158,999920078253678739),(1159,544759813722670512407171031194),(1160,180875367620644),(1161,1148548761293119647),(1162,186926976696405),(1163,3481959),(1164,2941239),(1165,105015844110507),(1166,6936804533563573993620),(1167,140203907727582),(1168,140203907596495),(1169,23892369444),(1170,1153043565163274450),(1171,855786745283059866),(1172,17181548747),(1173,633902372935392136912942972964),(1174,1616818657256849444),(1175,4169459613245909671977),(1176,140753260478620),(1177,1148554810352320734),(1178,131404995747998),(1179,1085496718316355754),(1180,1148549312122773662),(1181,1121518367436087446),(1182,195718774595620),(1183,3383655),(1184,2941237),(1185,1121496924677259414),(1186,53171411944246874040440440586586079236),(1187,1612476689999913039),(1188,3514697),(1189,508958439838654489),(1190,8486506695384983290006),(1191,9371900854832117121176),(1192,1612349146651025481),(1193,7896017195047189905431),(1194,3023129),(1195,3383679),(1196,2924853),(1197,37386952450068),(1198,1121523865061073065),(1199,3416405),(1200,9408681751339450286230),(1201,1896059428487593992),(1202,13691756725),(1203,968391031161823382),(1204,2924885),(1205,382846104058011668),(1206,3514709),(1207,824258248953872534),(1208,215509111078921),(1209,140752186941626),(1210,3547445),(1211,1153061708514418895),(1212,986406529182982294),(1213,131954214576300),(1214,2548021),(1215,9372067505057135509588),(1216,128654940528692),(1217,119858848063540),(1218,22817710085),(1219,1153058408234655928),(1220,1153061708514517182),(1221,1058466323385409690),(1222,1121500773102297238),(1223,1058472920119468213),(1224,104466155479194),(1225,1153058408301502617),(1226,3481929),(1227,414377899861647401),(1228,1144036913717887150),(1229,986404329220399256),(1230,2629943),(1231,2941281),(1232,2548009),(1233,2292105426830165765949484571869188),(1234,3416421),(1235,13171335596735547645977),(1236,3416373),(1237,2629941),(1238,1153058408301519029),(1239,628939434384104006163734184086),(1240,1535789601649295433),(1241,22885007428),(1242,3394583759515912765460),(1243,131957302050973),(1244,70730351788228314702274719),(1245,1148547112294277310),(1246,1153061707843354831),(1247,1153061707843297487),(1248,1148521271623344282),(1249,8781695141208057634985),(1250,1612358493171146790),(1251,13209012797539590586406),(1252,1612358493171146822),(1253,2916357),(1254,628943968372467925232603578551),(1255,175925820301343),(1256,42207715237128251338805983412000981095),(1257,9187518980837935972488),(1258,8080529691030267969683),(1259,1121523865061089461),(1260,2892117),(1261,153933305774088),(1262,71939794188723605458084010),(1263,75263638950665110362030216),(1264,4058747610963085148168),(1265,1585329197550215200),(1266,128657491050555),(1267,1612349146651091017),(1268,2941285),(1269,10920981438528873594905),(1270,8523251547150365376681),(1271,11438017255881013788744),(1272,3383639),(1273,696325),(1274,28253388836),(1275,1148554810352296158),(1276,990912328639176863),(1277,1121523864993988761),(1278,227055460081734),(1279,140752119775435),(1280,2854841150516316645817068071085288144019267676),(1281,50583239688228),(1282,70126220762173494508462216),(1283,139650057068596),(1284,819753549076562071),(1285,118479416223113229988134918),(1286,999920078253891738),(1287,1148549312458514652),(1288,59377587757097),(1289,139653681676340),(1290,196269000269892),(1291,188025011888150),(1292,59379802611785),(1293,1387155418501259289),(1294,124258908332215),(1295,1540287703718486089),(1296,594280738954618922648581144628),(1297,195720318197833),(1298,1531274456545533977),(1299,1148544913472209071),(1300,7932955736241568268435),(1301,855786745819873430),(1302,1603328201487458345),(1303,20669964333),(1304,1603343596932210761),(1305,572017632728244265),(1306,23892697124),(1307,153933305790472),(1308,1441184320042999840),(1309,1441185969578876953),(1310,119860459299015),(1311,1531270607113986073),(1312,170430141227039),(1313,1477224662940393480),(1314,128658297209010),(1315,175925551824927),(1316,4169459615997910245449),(1317,175924880646176),(1318,9187302806956243468435),(1319,1540278906014588953),(1320,1261037034668236822),(1321,175925887369241),(1322,9150666053127594803268),(1323,186922681573396),(1324,1585336893124976672),(1325,96722551828111107021045792),(1326,195720318197837),(1327,1616862092127297609),(1328,1612345296145539113),(1329,6862999526924287123528),(1330,140753260740789),(1331,2547993),(1332,136905372786872),(1333,959382179283705925),(1334,170428262178838),(1335,1396163717200535577),(1336,195720318132297),(1337,140753260732597),(1338,1657386792527667248),(1339,131956026589296),(1340,1121499673590669476),(1341,927843789497942074),(1342,102816485245076),(1343,140203907711196),(1344,140203907711164),(1345,38884422113922013366774196199052525724),(1346,1585329197550215193),(1347,911220592425490498433657045040),(1348,486439342995439636),(1349,6198763581046149054517),(1350,1396185709312139289),(1351,1153058409375244457),(1352,15839494205),(1353,17181802557),(1354,188573156950054),(1355,6936818042713390014618),(1356,628948802636715673673136324758),(1357,9187302805307043135638),(1358,28412966877251568434323481),(1359,65890626597080393220571223),(1360,119860995547220),(1361,1657386792662171689),(1362,1585317652476911696),(1363,12987016785233059700809),(1364,1481740908562669641),(1365,193521361985568),(1366,202317723713581),(1367,1616854396015837264),(1368,77380439906764760778489880),(1369,1004406083547447455),(1370,1080963973643755579),(1371,819742003801809045),(1372,1540282755446136857),(1373,37387422310436),(1374,414377898989232148),(1375,72543371280973725518233653),(1376,8486502193434690511034),(1377,1544782504903761945),(1378,1657386792527724585),(1379,414377898519240726),(1380,169328347783188),(1381,423388948346626073),(1382,1657454962584191017),(1383,851279295821291666),(1384,99135717629538678218235929),(1385,118478825850720236066701318),(1386,175926021685273),(1387,1612349146650828835),(1388,382846104527872041),(1389,3449191),(1390,77077212341207866380173498),(1391,140203907670238),(1392,1585329197550370889),(1393,1612349146650828841),(1394,1387155418031357977),(1395,23892697156),(1396,508958441114083401),(1397,195720317935657),(1398,5192928280499046461524916219601082),(1399,1071985919098437788),(1400,231451358846998),(1401,71637009259452786955165844),(1402,15385557452105359728681),(1403,1153058408234393753),(1404,968391031162069145),(1405,959370086870974611),(1406,140754602672239),(1407,129207381754012),(1408,124259512541362),(1409,140754603065407),(1410,1121517267924459724),(1411,17180762173),(1412,9445854494003337822376),(1413,9408961005855918719144),(1414,4169450583507002105897),(1415,140753663516892),(1416,34156102471254296716828694),(1417,169328817643561),(1418,65289853400927223680278664),(1419,9187446923243293974664),(1420,1144046258962169919),(1421,70729097265500169579102362),(1422,1148548761561784510),(1423,66498779337643690846019736),(1424,124259512524978),(1425,633902376736029476273035395222),(1426,1603343596931948585),(1427,170435510526007),(1428,70730351788226115544768659),(1429,3514721),(1430,170432825581606),(1431,226505704210464),(1432,193520221159449),(1433,1585329197415997465),(1434,495452590168531014),(1435,495452590168531017),(1436,973113960970563035043134046212),(1437,117269973957713831009583108),(1438,1121518367436087494),(1439,194070111248454),(1440,12101573075742046625860),(1441,3481969),(1442,1589832798251327529),(1443,8485961687801656680489),(1444,1657386792460558377),(1445,1477242805889343558),(1446,162730741145638),(1447,3023169),(1448,1153061708111864030),(1449,1148554259388391598),(1450,128653061480472),(1451,3449161),(1452,76774685706857888080601191),(1453,193520355418141),(1454,3394583759515912937497),(1455,1724175665335251888982071854546948),(1456,128657491918932),(1457,119860995194939),(1458,104466155479210),(1459,8191322758108935610527),(1460,1153061706769293471),(1461,8744603467186022228116),(1462,59377654865961),(1463,9445651799581023117460),(1464,7822104082230603603991),(1465,119860996030548),(1466,193528878317600),(1467,1044962122310475847),(1468,12483125320),(1469,1153061708312830127),(1470,631424382291846668309908471983),(1471,1121500773102297254),(1472,77380661371278630511632457),(1473,170431751839791),(1474,130307832791211),(1475,1058450378587521197),(1476,12987079847172446527565),(1477,12685050021),(1478,8154316667875466035357),(1479,855787295844024467),(1480,8670825501388973662362),(1481,1071985919434211494),(1482,1062978720179642575),(1483,9445818460807802511536),(1484,8523251548799699968169),(1485,8633891473697612832933),(1486,128656686538949),(1487,12081004709),(1488,13208377722364716834889),(1489,423386197419933718),(1490,67405510600343111440179366),(1491,9482711950605160300746),(1492,927837191354384408),(1493,139652943757487),(1494,9372026984762097524950),(1495,628946084324743185955758473426),(1496,9371756729744812114005),(1497,12101573059248231096345),(1498,128657827389637),(1499,16107954385),(1500,423388948212391965),(1501,65289853400927223747420313),(1502,10920801280799883427865),(1503,169328347815956),(1504,968391031027605652),(1505,1585314902892421152),(1506,139652608213087),(1507,14631256191),(1508,169328750534697),(1509,981902378591313972),(1510,22817710157),(1511,139652607492155),(1512,17047437371),(1513,1153058409375260825),(1514,4169428064409286533161),(1515,23623090193),(1516,22012633095),(1517,1085498367852232874),(1518,1153058408100192409),(1519,1153058409979633848),(1520,1022421581367271574),(1521,973055027054585144357029019652),(1522,1657386792527667241),(1523,1044962122311319718),(1524,8781695141206715383966),(1525,13459975101205300746142956716715720708),(1526,4169428083103199060041),(1527,995415378645057725),(1528,194069977014340),(1529,131957099675729),(1530,1441214007192395801),(1531,7932955736791659724953),(1532,1585318751585804361),(1533,990912328840634522),(1534,9445818464107209556049),(1535,66801195160903945496641682),(1536,8191327264458147291289),(1537,999917329071923353),(1538,1663173),(1539,140753663393979),(1540,1153058409375523029),(1541,414377898519330841),(1542,231453372358724),(1543,927841590474686518),(1544,8781695141208057569449),(1545,170978017976361),(1546,2695449),(1547,14499559723433250127876),(1548,1085496718383702214),(1549,1941701),(1550,1067474072261771412),(1551,1603340845535633449),(1552,202317723713613),(1553,12101424440460393652249),(1554,1396185707164540963),(1555,175926021586969),(1556,169330495365149),(1557,3568225412492302648415204982711438981571067908),(1558,13691756731),(1559,176475643224084),(1560,382840057213919257),(1561,12544200348022356746265),(1562,1603340846676647972),(1563,1153061707843092655),(1564,140753663393973),(1565,162730472669201),(1566,4169378538558220312601),(1567,1153058408234410137),(1568,1144016572148334655),(1569,382840057146810393),(1570,1873523836016967716),(1571,983013855503596981728575774744),(1572,1121517267924459716),(1573,1477227411921223688),(1574,1477290084553793604),(1575,990912328974459027),(1576,1121523315305259177),(1577,14429905047),(1578,9372026982009962094644),(1579,8855473082259450224692),(1580,139650056806452),(1582,12550823990),(1583,188022595969046),(1584,1441214007326613529),(1585,140203907596478),(1586,9187564043225441697945),(1587,927840490963058740),(1588,119997989021192406117449752),(1589,98966449619093),(1590,1333094629511577608),(1591,193520355352608),(1592,990912328639266975),(1593,66499000698575873895497877),(1594,24764055588),(1595,8486331036855090610326),(1596,13577312605488443662409),(1597,1441221703706779673),(1598,409875400551432265),(1599,124259512279187),(1600,1531274456545533981),(1601,186922681409565),(1602,140753327792309),(1603,11806425148020826218537),(1604,9482693929058885583050),(1605,13134590733973505613865),(1606,4169387546856785100807),(1607,2810185),(1608,279798931323641768027426439172),(1609,139652272644191),(1610,995400533492850834),(1611,231451224612884),(1612,120411020501140),(1613,8117535783464169840788),(1614,1540282755446284355),(1615,65139311481449363752120152886060646406),(1616,17047683131),(1617,140753663336629),(1618,2892097),(1619,14631256171),(1620,99140403674543882118922294),(1621,22951944199),(1622,162731278016529),(1623,202317723713553),(1624,8781713157805590626503),(1625,1067457028019355804),(1626,2810137),(1627,1387141674135920659),(1628,1153058409979240617),(1629,170427993677846),(1630,279256165802967076),(1631,1148544913002586302),(1632,77380440014875341092094105),(1633,8670969634171383144620),(1634,8670969634171584471212),(1635,3023205),(1636,508967238213476393),(1637,71637488735172821102510234),(1638,8154307660125851435165),(1639,12618036865012607672345),(1640,1531273906789720089),(1641,846779546229489727),(1642,8117540287063797440665),(1643,139653681234011),(1644,981897980142665855),(1645,75264377018611734270156972),(1646,3800421132487614603289),(1647,31133049948873631826493465),(1648,463918595072901142),(1649,8523224525002509721750),(1650,195720317935661),(1651,486426146708422676),(1652,534854781291855223646099546248),(1653,1333127614860410916),(1654,151103483226555375015700246368043690672132),(1655,194067963543584),(1656,15786164666075751062768738668069830660),(1657,77380661380285835404099735),(1658,139650124898430),(1659,9408879910273146044591),(1660,2924887),(1661,1153058408301404313),(1662,1153058408234295449),(1663,855784546662473897),(1664,1860043277261791305),(1665,13578199816264370020399),(1666,508967238280847433),(1667,1148547112495603902),(1668,1540282755446136863),(1669,581899224159214536245994938515),(1670,1657386792661884976),(1671,990912328102273171),(1672,12175256455500821782597),(1673,990912328840544404),(1674,120410819035284),(1675,72544109294885952004866184),(1676,2292112849937298661624139822972932),(1677,1540281106178695193),(1678,616566079247609641456335503534),(1679,628943061087645253972318814360),(1680,589329282357246511595123884182),(1681,1040432131384615062),(1682,963883581633183830),(1683,1121523315305283753),(1684,1040435979809628329),(1685,139652406861950),(1686,1657386792661884969),(1687,999917328065290387),(1688,9408897926320587399322),(1689,1144045709810909342),(1690,631421359645211193615417008303),(1691,65289853518029061671288978),(1692,7010587004609718722710),(1693,188180185631259202587132502020),(1694,140203907334319),(1695,8781695141206178521257),(1696,1441321209710420013),(1697,70730388551099427000271007),(1698,124259109847223),(1699,140203907522741),(1700,22971214066318568870453252),(1701,6936804533563641110676),(1702,571994797150566779226294698038),(1703,12618608891993600540756),(1704,1148547113099706558),(1705,8634067138824910708890),(1706,140753663074477),(1707,1144019320927740062),(1708,51509674117993261889263134031764127748),(1709,842271547012087957),(1710,8670956115124821647538),(1711,1062970471157817499),(1712,129757137699003),(1713,2924865),(1714,524943402849046212464709173394),(1715,12618608891991587274806),(1716,139654621479007),(1717,1080990361923018823),(1718,4685954936513512529990),(1719,1144046261109653599),(1720,9187325324955051434148),(1721,140752186941621),(1722,70728802031985359848120388),(1723,9408830389920309264538),(1724,72542412176404673762861118),(1725,534854176828936405283429826696),(1726,792351145240270752832425869374),(1727,102265185853589),(1728,990912328102305951),(1729,1950120765219479577),(1730,1062978719843868847),(1731,594281949503887124852529684564),(1732,999920078253711519),(1733,122610110808263),(1734,8228234263954539790494),(1735,14698569903),(1736,17047568570),(1737,128655343738938),(1738,15704998015),(1739,14698569935),(1740,1148538865957069002),(1741,13208377722364716572713),(1742,84633441404112625550049302),(1743,6936791021115222990996),(1744,13172092287794406883396),(1745,337595334718187299880091139927365155684358),(1746,828762948898160788),(1747,1080992568194859165),(1748,70730351792736862400454843),(1749,17047683258),(1750,9372026982013385588882),(1751,75263823593768775060996251),(1752,8117553783566612283539),(1753,1153061707239121071),(1754,1144046262788341919),(1755,77077655067571434596901018),(1756,8191345281055881379998),(1757,1144027566728003643),(1758,13893034163),(1759,4381458567216062779299190237462664),(1760,7896044216645155479575),(1761,995395035397914781),(1762,139652204683348),(1763,139652204494907),(1764,76774611775747709710614620),(1765,1144016572014461054),(1766,124258908283039),(1768,6789194545579406164114),(1769,42207857228854686786719678552132247725),(1770,972895731106406579),(1771,1017932277471658171),(1772,8707921672961711890605),(1773,1080992568865448047),(1774,579422437386283572173777445050),(1775,122060489244869),(1776,13134919548979213008954),(1777,9408902456310104449197),(1778,210470662604424519480112185350),(1779,1540287703718486083),(1780,6936804533563976687785),(1781,579423344117555283741428457658),(1782,12618608891991855710266),(1783,4868308207292998783531895990222901),(1784,8117553796212875280533),(1785,972895731106496695),(1786,510086308730547715104307994665),(1787,999920078253867167),(1788,972895731106496661),(1789,837769594772381754),(1790,9408879933363896836265),(1791,126456320483430),(1792,131953878622320),(1793,1080990366889402479),(1794,16644915259),(1795,846777347407683748),(1796,8191322758108935348379),(1797,1035930177400258623),(1798,13614057454504576884761),(1799,1269911),(1800,76775645036628912645668991),(1801,7600914343464887763102),(1802,76774611775747709710770268),(1803,1396172513293557801),(1804,616558219569349973360910762130),(1805,414377899526103081),(1806,11364230276286700634171),(1807,70730278001253668527489173),(1808,108205576281092440699232308),(1809,67103500542403733286764700),(1810,8486331036855090610325),(1811,572019281995685929),(1812,8117553799512148492474),(1813,69520097636384093220847669),(1814,108314580435124),(1815,8855513644345662259253),(1816,16644792531),(1817,76775276011673246078533758),(1818,76773504971112083230613572),(1819,954862088324022309),(1820,1040455772025512107),(1821,1040455773703495846),(1822,124258908332179),(1823,129757137559725),(1824,572019282264367177),(1825,1053942376886517823),(1826,9372026984762365960366),(1827,71335294344902343942168731),(1828,71938096881095543866368166),(1829,999917878962176153),(1830,616558220159672806966648078482),(1831,116555816534097),(1832,8855513644349823606995),(1833,8154447284909244899501),(1834,1144016572147818555),(1835,2924897),(1836,13577947684505434046512),(1837,67405768890801585246396594),(1838,74961518347386873374605493),(1839,7600918848713782444179),(1840,8486502191235264503958),(1841,136353267695774),(1842,9372026984762097385639),(1843,67103463621887390765170847),(1844,8191345281055679815827),(1845,549711573990591582088763637912),(1846,12282175639),(1847,116560715833428),(1848,8117553797861740028051),(1850,193520221159453),(1851,973127259486741788130101297156),(1852,11476992165),(1853,195728707903685),(1854,24025817095),(1855,927837192025522216),(1856,102766516906484831129141302),(1857,1612358492499599401),(1858,1261090910939324436),(1859,129757137698997),(1860,21475344401),(1861,89470250856639041773010968),(1862,15704514632),(1863,128656552321170),(1864,842274297536159913),(1865,927842139895029918),(1866,180335343747089),(1867,23623073809),(1868,990912329042010308),(1869,1053968770736283795),(1870,419242000676267533708793198699119378481156),(1871,589330491430671611160809824443),(1872,1053968771340492978),(1873,102816485294143),(1874,8670960609377996054681),(1875,1058466322579955899),(1876,6973698017312745242760),(1877,34897276840970105148856840869181834309180913139716),(1878,1153051261811777723),(1879,8670956106328527184019),(1880,579422437386283572173777305752),(1881,881445952104505549421138804742),(1882,1153051812507123899),(1883,1153051812507115707),(1884,12545173138736813613076),(1885,14429659287),(1886,954876382378442836),(1887,77076843347766401886961748),(1888,1153061708313092311),(1889,140203907703006),(1890,67103500542409780936261790),(1891,1261055728110739476),(1892,69521425968616434575073439),(1893,631421964181939506272471277754),(1894,1153061708312797359),(1895,9445881516151059235036),(1896,13208904702352306323540),(1897,886442146041739839734806069406),(1898,77380661380294631497326750),(1899,67103500542409780936302778),(1900,77380661411839072489955511),(1901,11438098344863561375785),(1902,93699573259368511960678462),(1903,633898146676455129764551188655),(1904,140203907309743),(1905,8191349784655307579546),(1906,463909248486006825),(1907,64079783811079544622448699),(1908,8781708649257691111597),(1909,1080995317913796767),(1910,122060489269434),(1911,1080962874132111419),(1912,846777347407716521),(1913,9482621869813164056745),(1914,881484939962188121212023078918),(1915,7600878309168632029243),(1916,15704670267),(1917,8191340774156578275486),(1918,128653061865505),(1919,93700385060214147364929591),(1920,93700606277036640299704379),(1921,93700606493217122753052731),(1922,131407344664779),(1923,128654135222312),(1924,25692219556204164505796614),(1925,16644522091),(1926,382838407610933273),(1927,34156213151714340793409583),(1928,973123632709161347051967086596),(1929,9408956502805509947550),(1930,140752388317397),(1931,382846104460763177),(1932,69521130789137672607424596),(1933,1121522763334852776),(1934,64684172933901218388451388),(1936,1445712109194633257),(1937,139653413290086),(1938,828762948897120277),(1939,4169459615997909983273),(1940,631424684486286464636725665966),(1941,139652204838981),(1942,139654083772475),(1943,828761849185239191),(1944,1121496924677259410),(1945,633902377990606257510365479094),(1946,126456656478375),(1947,139654084378736),(1948,8486502193984647651511),(1949,75264118773204650773110966),(1950,136905372688565),(1951,139653412601915),(1952,71335294317890093301924021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108727 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cda4e8c9d11e45 0x27442918f2316b2 0x20aa4e8c9cd0ba2 0x2164447884309ae) (w 0x2b0422a894e98b7 0x253e2e889d107b6 0x280444c8b191af1 0x1e542f685e708aa)) (q (w 0x148c79d8ac108fe 0xf6c2e889d1129e 0x3cc63b43db939a 0x2594119860c929f) (w 0x388a4e6c4950f2a 0x18a4312860b136e 0x3ccc161806493a3 0xfa44e889cd1982))) (q (q (w 0x29cc47086250fca 0x17441ed86291e7a 0x28047038f329403 0x274424a89cd12ca) (w 0x3cf453987e507d2 0x1744314862511c2 0x2a2c37149d187b6 0xfec19e800d0e66)) (q (w 0x1044782847c87f7 0x17cc08b845a9403 0x2a2c2f68dbe9517 0x5cc0bc8a01019a) (w 0xbec1fd833f101a 0x3b3c5408495092e 0x3b0c2e28921007e 0x18a4312825d0222)))) (q (q (q (w 0x27442e883db11c2 0x17166bc889887f7 0x228a04fc09f1401 0x280642688371992) (w 0x21ec42a8eef157d 0xfee1fd8526957f 0x22dc42a8c131e01 0x32f2609c83f10f6)) (q (w 0x35e61358cc1834a 0x1c84254895f06c1 0xd863a384f9166a 0x2b5c4a0c9410515) (w 0x2af40598361033e 0x38721b0c8fd1e1e 0x11e24d5cd7d1356 0x18a4470860b0a66))) (q (q (w 0x35f62ff88b48a67 0x343b882311ba1 0x9742d089310f3e 0x11f23b8c795092e) (w 0x27c1f48c951ca2 0x238424a87710fca 0x18a4312833d0a46 0x15b204fc5d1058e)) (q (w 0x104439f823501f2 0x2494305860f0bc6 0x3b2c31488e1013e 0x212204fc5d10a46) (w 0x2154425884d11ee 0x237444c40f990a2 0x3aa23b8c8a51116 0x1ca401986b50ee6))))) (q (q (q (q (w 0x217c768837d13c2 0x237644088911c9e 0x1edc3f7836110b9 0x3a721b0c8f70ef6) (w 0x3c3c379837b12ea 0xffc20c85590e1a 0x220c43083691a0a 0xd843c187f70f7e)) (q (w 0xbec10988dd124b 0x1ca43248a3a91bb 0x24944388ed1103a 0xbec10988dd05a2) (w 0x26541cd47718ee2 0xb4454586ef0066 0xffc41180a50832 0x221c3f08abd06d2))) (q (q (w 0x22dc44a88651142 0x24c417d80f90ee2 0x14cc23f84970f2a 0x20340b0817302f2) (w 0x3b2c04f8f33067e 0xc6c2b783fb0a46 0x2384314862504ba 0x27e4e885d107b6)) (q (w 0x21cc4488c43103d 0x6c3c68e1e81f3 0x10ac5068429029a 0x10244b984910bce) (w 0x224204fc5d1013e 0xa6a1edc8711dce 0x53406543fb922a 0x3b243ce414d8126)))) (q (q (q (w 0x66c49e45d1881a 0x1e767908c608ee3 0x20ec41184d7110d 0x2674537480d90a2) (w 0x245618e881691bb 0x138a492c1e90c4d 0xb442f849d19922 0x2a2e1348d48941b)) (q (w 0x2a2a64ac57d11a5 0x29044694a8b958a 0x305a6e7c9471b7f 0xf4c1aa88d304d2) (w 0x26a44f88b2b0d86 0xc8418f869f0d4e 0x2c46218a1b157a 0x16ea1e9c2fd031e))) (q (q (w 0x16642e84dd18a9a 0x3876310862512ee 0x18943f885a30ba1 0x22422e8c62115da) (w 0x310c5aa4aed96e2 0x205a4a9caed12a6 0x2d5642f88451886 0x1acc33e85ff1b39)) (q (w 0x254e5aa89530552 0x211c40c87e110b5 0x254e4a9887110e6 0x20f21edc3db1129) (w 0x17fc5aac88915b2 0x2dc61ed898105fa 0x20c41a2836910dd 0x2dc443b884710b6)))))) (q (q (q (q (q (w 0xc6c4a982d107b6 0x27c31485f10c4a 0x254e79e8ec30222 0x345b8cef914f5) (w 0x3b0c4bb8953067a 0x2384314862504ba 0x36763148f3312a7 0x207451d899d1211)) (q (w 0x21324cec8911096 0x267442f40f981f2 0xd846bc8836933b 0xd844394d799356) (w 0x28841ed8d7910ee 0xbec22d82d11826 0x125c3ca89310426 0x5840bc853308fe))) (q (q (w 0xc6c2b78d9d067e 0x17c4470862504ba 0x18a42f789530ba2 0x174422d4161813e) (w 0x27c5e985ef12a6 0x3cca0b0c62902c2 0x254c0b08a730586 0x58604f86290be2)) (q (w 0xf8c20143619b22 0x18341edc22d0bba 0x125424b87950f32 0x18bc299cb0f07c7) (w 0x18bc29983608ba3 0x153c682409f813e 0x222c26b883e8a67 0x288642a8953904e)))) (q (q (q (w 0x223a609cd871139 0x35e645488bb11ee 0x361e4158c4310b1 0x17126cece151189) (w 0x35e446245c58646 0x20c4504d79913a 0x39461e1856c9c47 0x3944308814f0631)) (q (w 0x3a760a684769ce7 0x22dc45a8533110d 0x33b44f34ea9912a 0x24fc49e84eb138e) (w 0x12b436b86d5134a 0x1fa41b48b4b0952 0x223c246848b06fa 0x1f5c40788c51af2))) (q (q (w 0x22a444e88bb0f36 0x21ea676c161013e 0x20c6ff45c58b8a 0x27c0b08ced1e6e) (w 0x11fc79c8c408107 0x21fc4628e151b0e 0x20c5608455113a 0x17ec676c161013e)) (q (w 0x282e60b8a0a9af3 0x11dc30888091cc1 0x26d42a6847f08ea 0x63c05883691a0a) (w 0x211c437857907fe 0x35e443b88711032 0x2b0422a8ced0b8a 0x202604f8083081a))))) (q (q (q (q (w 0x26d40528cf50535 0x33b6539847f0c0e 0x11dc38080991cc1 0x20ac0c78ced08ea) (w 0x2314447836907fe 0x11542068161113a 0x27c0418ac10bd6 0x5861b0880914e6)) (q (w 0x29cc78d8ef31e71 0x27c700816099db 0x21604289b4813f 0x2120b0c5fb02c1) (w 0x63c1b483ff04fa 0x21c440c886f0d72 0x11fc303809f02c2 0x11542f58ced1e76))) (q (q (w 0x20c4048a731582 0x17fc44b408386c2 0x18ac76c8c62810b 0x5860418e04813f) (w 0x13ea1b0c33d1505 0x16162c288098386 0x2a0e041816110f9 0x20c5418ec31941)) (q (w 0xcac2c486169507 0x20c541887c8b13 0x1f4c2a78eb29507 0xe8a676c8c31016) (w 0x1be456d835b128e 0x12a41d1435b8702 0xe8e32e8659086e 0x74c32cc57b11a5)))) (q (q (q (w 0xe8c39384ff09f2 0xe041ad86c5139e 0x194c31c86e10c66 0x122c6d1435b85fa) (w 0x67c6f2835b0ab2 0xbf4146828b034e 0x15f40e984fa8747 0x156c329865f03a7)) (q (w 0x3acc4a38bcd139e 0x245c4f8896d0d86 0x1a7c35389a91216 0xe8e17e83a30d4a) (w 0x69c274823b0ce1 0x156c0e986708477 0x10744e7823b09da 0x27c44b686c3128e))) (q (q (w 0x1a9c4d4890b122e 0x2ac14686a50d3e 0x202c3e987970746 0xbf444d88a71172) (w 0x14ac230823b9186 0x6fe2be81be8747 0x12b46bcc18709b9 0x2cc2468abc9b47)) (q (w 0xbf40b083a31bcb 0x2a0c041889b10ae 0x1f403f835482c3 0x234c0df86328747) (w 0x720dfc6390ca6 0x5bc0a5401d846a 0x5be1d98d108297 0xf5a541c3eb1b15))))))) (q (q (q (q (q (q (w 0x124474c43d78766 0x362e16e8e549a23 0x336a3b2c4090ec9 0x1541034cdb846a) (w 0x2b7625e8adc840f 0x3622552c4811549 0x109c70f4d898302 0xf8602c83e0884f)) (q (w 0x332a70ac25d1e51 0x12345dc4ccb84f6 0x1d8626287609773 0x350a5b7c05916dd) (w 0x20046904d4380e2 0x34d62d38d349a43 0x34426a4c0131a91 0x9ec58d4deb9bd6))) (q (q (w 0x387e2f08dac9637 0x16a4a7c281129d 0x3774214453b8a76 0x1d2e50f874a9bbb) (w 0x30aa545c0131515 0x3746ac4c2b9d12 0x28f26acc2a901be 0x9542a58d850786)) (q (w 0x131c07e851b03b2 0x139428489bf0c42 0x28a272ac59b1d82 0x7466d4a298502) (w 0x350e0c08d4299b7 0x352269ac33b1a69 0x12fc6c64d4980fa 0x37ae2488dea9b1b)))) (q (q (q (w 0x377270fc2831c3d 0x184c7084ddd8812 0x21f414381609c23 0x156c67241618106) (w 0x18e460b8c8099cb 0x37da730cbcd19ca 0x3aca6fbc7030822 0xdc44ce4e9991f2)) (q (w 0x182c5958b74933b 0x2db45e4854d0d4e 0x63c4ce8cb9106a 0x18bc17e8287103a) (w 0x18bc2918a0c933b 0x17fc5ed8896941b 0x3b4c2338795044e 0x153448b860b1502))) (q (q (w 0x20d45e48a110d4a 0x18bc24f899d141a 0x26766e384c30982 0x204a5bac26117f9) (w 0x2ff617e8a1b1792 0x2c3c2a68a111e0d 0x2f3409f4ec18c16 0x10dc5eb83831d82)) (q (w 0x1a9c4f8896d1656 0x4fe2da8bfd0d3e 0x207c69e831b1861 0x340434f4ec99a4a) (w 0x148c00a8bfd027e 0xbf4764845b0e2a 0x130c260849f0c5a 0x176448b8ed2827f))))) (q (q (q (q (w 0x2a045e4822d0d4a 0x23d420187991066 0x11fc24a84970f2a 0x1304261862d1d82) (w 0x3c7238ac49f133a 0x1c54760c88305fa 0x2674143813f141a 0x17446c8413f82c2)) (q (w 0x4fc14384d50a46 0x1c5623f86d2827f 0x23d4464c9a51191 0x37b443786f706d2) (w 0x4fc43988710c5e 0x17ca09fc161093e 0x23ca4cec2c708b6 0x3af2479c5710a9e))) (q (q (w 0x119c3ca878d1bc6 0x3b2626184c1092e 0x1ad4275835f1ab1 0x1bdc37f857b134a) (w 0xdc442f8d4f166a 0x22041be877f0fe6 0x1fb475e435f9122 0x3b24305854d06be)) (q (w 0x22041be88f3112e 0x130c26088911c9e 0x22646e3849f0c52 0x1b1473086b686bf) (w 0x1ab435789a512be 0xdc61c183811ab2 0x257c35a8e611b7d 0x15ec37b86ff134a)))) (q (q (q (w 0x8e41b88b35086e 0x1e8c5d48915102e 0x1ebc1e943718fb6 0xdc417e8a9d0fce) (w 0x5617e8def002a 0x20fc55f87151421 0x1fb44124371850e 0x39f45eb83d31752)) (q (w 0x245c2ff8b2b1396 0x2ff435286a71216 0x18a400a899d06e2 0x168c4ce8a00802b) (w 0xc7431188610ade 0x229407c8d250636 0x127c3148287002a 0x130c260813f06be))) (q (q (w 0x3bd4305401582c2 0x23d437b847f134a 0x23f45dc888b143e 0x1f3c4348807156a) (w 0x17fc44440f985fa 0x217235bc7e906e3 0x25a475949158fd2 0xd6a4cec559179a)) (q (w 0xa2c784819f034e 0xd6e4ce82fd051a 0x1b0c73081d31b9d 0x245c47189f112da) (w 0x1a7c35389a91216 0x1fbc3db835b0d4a 0x23f45dc87e90ef6 0x1adc295831d05fa)))))) (q (q (q (q (q (w 0x3e631480f9122a 0x287c47a88c90ded 0x1b8a0e9c88b06d2 0x1fb41b8435b801a) (w 0x18a40e987e906b6 0x14ca07cc46101f2 0x1c5457043718ae2 0x26544d2870b09d6)) (q (w 0x7d4019839b0dae 0x168c31180fd049e 0x2aec0cd83711146 0xb4444183ff06d2) (w 0x18a46928bd5106e 0xdc4441471585fa 0x21843f688c99146 0x22943148d250e2a))) (q (q (w 0x1304261801501f2 0x58409f835f093e 0x23143f4888e802b 0x388c45440f98bf6) (w 0x127c00a80f9114a 0x560b0813f06be 0x3e65e4897d1c2d 0x21cc43887e910dd)) (q (w 0x541afc87b093e 0x188a00ac161027e 0x20ea09fc62d0b32 0x1f844118a0d168e) (w 0x4fc18d833b10ca 0x32744734715912a 0x1b544af89f1179a 0x7d4019839b0dae)))) (q (q (q (w 0x2aec0cd819f034e 0xb4444383ff06d2 0x23f407e824f1356 0x168c4328623063a) (w 0xa1c2ff88b50fda 0x2ee4314826f05fa 0x1e2c3e383d31046 0x1c5445b87ff10ee)) (q (w 0x21dc17e8895093e 0x228426184c104de 0x58400a88771e7e 0xce17e8a9c802b) (w 0xe3e2ed838f0ba9 0x36421e9c4651211 0x3b7c69e45d58abe 0x18ac2ff88bf0bb7))) (q (q (w 0x8ea38acb530b32 0x1c5424f8bb90bfe 0x21f40b084611942 0x23ca00ac0151136) (w 0x22444408e4f06fa 0x18a444c8a73112e 0x544258dc71e7a 0x8ee19d813e82c3)) (q (w 0x4fc2cc8edf1301 0x130c3168f3d18ce 0x316238ac0830982 0x2ae238ac7151e7a) (w 0x1fa442447e19586 0x1adc0e948e790aa 0x232235bc8e714e6 0x1adc42688a514e6))))) (q (q (q (q (w 0x1c54041849f0c52 0x1adc5ac8f2c8d6f 0x239e00a81610e2a 0x2162173c1b305cd) (w 0x17ec4e348f191e2 0x127c21c86fb122e 0x2dfc4c681b301a2 0x20c5d5872511e2)) (q (w 0xc8c17348f18d6e 0x213445488a516fe 0x2eac39288e711e2 0x540b087150d6e) (w 0x20a0b0c083093e 0x5844238f3d06be 0x29cc6be4161802a 0x3cfc43b88510c52))) (q (q (w 0x58600a816110ee 0x35543ca856914fd 0x37dc09342e78c56 0x49e14d831712ca) (w 0x37dc6bf8e3108ed 0x49a18bc279024e 0x49e539829b0c0e 0x49e093827d0e05)) (q (w 0xc5e5398ef3062d 0x38921afc2790f69 0x378a1afc35f04f2 0x15a623387950c06) (w 0xd7c18bc2bf062d 0x229c3f4888c86bf 0x226c17388c31172 0x1ade0b0801510ae)))) (q (q (q (w 0x63c5378a67009d 0xda436d8b4a8e07 0x49c052888d06fa 0x6fa093c8c31172) (w 0x10ec1a9838104d2 0x245c32e86c5179a 0x1abc05480af12be 0x1c0c35686b10d66)) (q (w 0x20a40c78a6f01b6 0x202c3cb81270596 0xc7446188b90fa6 0x3252093c87d10d6) (w 0x245c5e68ae30c72 0x1ac418082ff12be 0x210476d8bd50d5a 0x202c3cb886b024e))) (q (q (w 0x230c43e88b90fa6 0x234c0d18c16824f 0x337c6d081bb127a 0xffc1b488f71052) (w 0xd7c44688410582 0x12a42568127062e 0x17fc45f86b7093e 0x1f4c4058797114e)) (q (w 0x21f417388c31172 0x58400a88571136 0x7e412681d4802b 0x54650412783fa) (w 0xa2a00ac16110fa 0x1e6430641619e12 0x301c24a8497185a 0x7f600a81bb8c5e)))))))) (q (q (q (q (q (q (q (w 0x43432f8aad0ca5 0x1cec3a98b890b12 0x93659a83830e12 0x34c2173c3371d7d) (w 0xc5e0368283026a 0x14bc49f819711d1 0x320c31a83d70dd2 0x1a5c34c80b31772)) (q (w 0xfdc2b888d31922 0x13ec4f48eb286bf 0x14bc10081970006 0xe0434d86e5073e) (w 0x65e59a865b008e 0x224444b8ba11101 0x3ab4305439f95b6 0x1cec72785ba87af))) (q (q (w 0x226444b8571073e 0x3a54056439f912a 0x105c3ae463591f2 0x32ac276863508fe) (w 0x1be4641862909d6 0x1c5c37686a316ae 0x18d62b788e0882f 0x222c34bc49f11de)) (q (w 0x74e45b862903a6 0x16ec134826506bd 0x1fbc44485710b7a 0x23dc6d1877b0f6e) (w 0x940138ce08d33 0x134c0cb46b78052 0x16f42dd826907ee 0x1adc3f788890ae2)))) (q (q (q (w 0x18d20cbc48d0916 0x1a5c3f444d3893e 0x15c413285bc8c6b 0x1a643bd8889032e) (w 0x134c57041978c6a 0x32a2269c8870a66 0x252435e83351482 0x1c6c134862311c6)) (q (w 0x15bc2bb85750e26 0x14cc1b48a310b86 0x122c246888707fe 0x65c45a862909a6) (w 0x1c24396873b03a6 0x65e1cf82dd082e 0x1bb433c86a30ed1 0x228446488a483a7))) (q (q (w 0x7f4230839f032e 0x18a41eb8eb70a9a 0x2a40504197802a 0x2ae408084fb06c6) (w 0x1be456d84eb009e 0x13e06d87170cf2 0x213442588ef1091 0x7f40cb87f910a2)) (q (w 0x18a41eb8eb70a9a 0x2abc5d040a1802a 0x3562080c57107fe 0x15e478c41978652) (w 0x28444a889d1132 0x287c445439f83fa 0x87469d44178df2 0x13ac49e8a3f072e))))) (q (q (q (q (w 0x1bec4d2895f132a 0x10dc1b48bf90dee 0x105c3848d6b1116 0x22dc403879303ae) (w 0x2841cf8d6f1772 0x6cc636441783fa 0xb2413f80390572 0x2ce441388690c9e)) (q (w 0xd8c05880d1032e 0x2f345648a170b0e 0x1abc37c8adb09de 0x1c5c376868f0d46) (w 0x134e0d288070f26 0x1e541d48d0f001d 0x2c6413f8b871aba 0x25c463645758636))) (q (q (w 0x2f3457284f70c72 0x25b434a8975086e 0x1c6c38e830513e2 0x6945758b6d0e26) (w 0xee41de80e28aef 0x185c2bb821b0aba 0x1d4c2fb88bd0aea 0x22dc26986c50e12)) (q (w 0x2ee44038793118a 0x33e449e421b9ade 0x20fc0d2821b143e 0x5445b8d6f082e) (w 0x86e1cf80a103fa 0x39821dcc27f1535 0x2d2a20bc9a512be 0xee442e44d386fa)))) (q (q (q (w 0x3441c081b311ae 0x223c50b89c9138a 0x272c74a894709a6 0x1c5c5ab86f915b6) (w 0x271c56989e68aeb 0x26944af893f1cc2 0x12a425686d70daa 0x203c44787e909a6)) (q (w 0x932269c6b70f36 0x2ee43f48bd70ef6 0x1c2426984ab0af2 0x1adc05080150aea) (w 0x25c22bac39f0436 0x2b2473081e30162 0x1c5c376868f0d46 0x39d431c4577834a))) (q (q (w 0x15de13585768b0f 0x204c13f82c90571 0x65c2bb81d3105e 0x15e459a83810706) (w 0x285c06886af0956 0x2b6c4e281b30df2 0x74e65687de832f 0x1c5c34789cb032e)) (q (w 0x1c245eb824c832f 0x15e45dc87e9032e 0x15d44f984d30956 0xe7c05080150d6e) (w 0x67c49e41978436 0x2ac01b864d0c66 0x28fc20e839b193a 0x1c5c3768b570df2)))))) (q (q (q (q (q (w 0xd242e044d386d2 0x156c53a43498c2e 0x16042bf86bd04d2 0x2e2427081870692) (w 0x134c384873b0ea6 0x1e2c0eb888707fe 0x22ec2558bb90f8e 0xe459c864e89a7)) (q (w 0x322c56481e30162 0x69438b868f0d46 0x156c648457584d6 0x185c2e08aa30656) (w 0x1cec13584ab021a 0x61c270410d8ea6 0x156c2db86bd0657 0x61c1828a5a8aef))) (q (q (w 0x1934327865f0c72 0x18d63ff87c70f16 0x2c403b8bbf0ce1 0x25d40f186350072) (w 0x27c44b6867d0d2a 0x13b4389871b0e3a 0x4342c0857f0aee 0x15d436287091712)) (q (w 0x2ee43ff87c70f16 0x9ac0d288bb0956 0x6944fa40399076 0x15fc2bb407786d2) (w 0x4345c48a750b02 0xe403b87090e76 0x2ee4269883b04d6 0x1e2c3e388bb0956)))) (q (q (q (w 0xe7c050821b032e 0xda03bc8830073 0x193c17d8633196e 0x123460b86110ca6) (w 0x67c1bb841908fe 0x2d5c49e8b4b0736 0xffc38b86ed0d46 0xd24270410d86d2)) (q (w 0x65e3a9873b0e12 0x12bc4698e771345 0x170413281970962 0x4320cfc7090e76) (w 0x156c0cf8717145a 0xffc682854d0ab2 0x22a4452857900ee 0x1e0c3fb87bf1142))) (q (q (w 0xe7c0fe80a10072 0x268c32483528073 0x6dc25c80d480ef 0xae441687c11d06) (w 0x235c422827f0772 0x285c4e280d10366 0x1dbc3f186f915b6 0x93206ac3810706)) (q (w 0x2cd406a870916b6 0x215442c8c570956 0x1dbc428884d1096 0x28401c87e30f56) (w 0xd5201cc01503fa 0x2cb2050c5bd169e 0x189206ac85f0b52 0x13e20dbc4c30672))))) (q (q (q (q (w 0xdf45d941fd8702 0x9364d185c08437 0x3962092c6810249 0x1f5c3cd88c51346) (w 0xffc1264349901e 0xc941328352849b 0xee61838c90873f 0x198a25cc241041d)) (q (w 0x2582269c99518d2 0x1e7c4008c0f18ba 0x11be23782f48aeb 0xc3402d812d1635) (w 0x31fc0178f30861b 0x363c6c483428aef 0x5342b2853b1322 0xa6c3ca8ea50b1a))) (q (q (w 0xc3c13d82cd0356 0x8cc6e98b868b83 0x9ec2bb85c1035a 0x363c03583428b83) (w 0x5342f289910822 0x170453e8299059e 0xe413d8577061e 0x159429d4577802a)) (q (w 0x2a6229dc7950b1a 0xbc036806b005a 0xc3c29d8eaf170e 0x8c42d9453b84f6) (w 0x14ea2e0ce79035a 0x5401c85770bbe 0x15dc3148a728aef 0x10442f245778072)))) (q (q (q (w 0xccc077898c8c6b 0xe479e857681df 0x363c238838c8aef 0x11d21c6c0150266) (w 0xf0c1e3838d11da 0x1e541868b1b0b1a 0xc3c13d8d710356 0x39e4726430d802a)) (q (w 0x2c6c17b805900aa 0x376c30b438d84f6 0x1634236804c878f 0x4b470c81ad0466) (w 0x15dc13d830d071a 0x18d400a8039061e 0x139c00a803904f6 0x16cc70c430d8aee))) (q (q (w 0x26dc3ca89cd0452 0xc3c314860d0c1e 0x5401c830d04f6 0xe601c8f3d0aee) (w 0x3762186cb9b1cf1 0xe2c225438d88de 0x11be2068dd488db 0x4d4225898b0715)) (q (w 0x115420688e501ce 0x2d5c0b6839a88e3 0x15642ad819f0dda 0x5b61b483ff1a0a) (w 0x139e016802f0571 0x262c2bbc0fd0571 0x16ac09a80f30666 0x18d613f82c709ce))))))) (q (q (q (q (q (q (w 0x2bbc1d58e6503f5 0x1542b38dd90b62 0xf409381b1173e 0x179423785e70bd6) (w 0x345a326c635081a 0x2394017806d0bce 0x30b430283ce8ce3 0x355c0fa43cf8c0e)) (q (w 0xbcc0d88223097e 0x10141e785b30a82 0x103433881351316 0x200231ac5e10c6a) (w 0x111c2d9817f0416 0x10141c583cf0896 0x17ac47281351316 0x103401e836f0c6a))) (q (q (w 0x343a1e7c0390c9a 0x18d63038c2d0752 0xf3c326ceb707ad 0x1bb43518eb8879f) (w 0x34142ac855b033e 0x11c41e7467187fe 0x342c2d944718072 0x4d431a84491316)) (q (w 0x115420688e501ce 0xab451946978c9a 0xa0c62e86bf0d9a 0x10342f28a2118b6) (w 0xae46fa46998d2e 0x1b403582ad0bd6 0x1c04366806f005a 0x3c472802f0d7e)))) (q (q (q (w 0x342c2a042ad8bc2 0x4d431a898b05ee 0x193420685e1055a 0xe42388699055b) (w 0x1a6612881fa88e3 0x1034223842508e9 0x28cc50e885e8d9b 0x1a5c1e78835055a)) (q (w 0x225444c889d0af2 0x14ec01c840d08e2 0x390a156c039081a 0x23021e3c3c70bee) (w 0x22ec462888f06e2 0xe420688e4879f 0x219c2a7886888e3 0x21a41b8885c8d2f))) (q (q (w 0x20ba36dc86710ca 0x211443388691992 0xda405889b48e2b 0x222477e882517e6) (w 0x1fd2396c5f710a6 0x3a823aec27f0662 0x1da601c827f055a 0x2224412894b1079)) (q (w 0x1e2e2fb8783917a 0x6c411181d513bd 0x1c40be82f507c2 0xf46d7844f01ee) (w 0x2fcc27140f788aa 0x217a111cefd0363 0x17dc11147938db6 0x376c75484f9133e))))) (q (q (q (q (w 0xf3e1e7889c8447 0x30b4065837301ed 0x125424b87950446 0x103474d8f3b08fe) (w 0x1382065c03908aa 0x17dc07bcefd17e6 0xda47068d2c8447 0x2224412883d17e6)) (q (w 0x2cac11147c1917a 0x32c24f83c70eae 0x20ca065c03908aa 0x28cc3e0883f06e2) (w 0x1da43c980cb1826 0x11541e78ddb1d52 0xe42068e9b08e2 0x3b423640cb855a))) (q (q (w 0x15e405886708447 0x21dc43788471032 0x17ec3bb87b30fd6 0x1a9a156c5c51cde) (w 0xffc50d84e11656 0x223c42c82fd031e 0x21fc44e88c51056 0x3cc27342ad855a)) (q (w 0x88c156827912de 0x127c2068d8d038e 0xe406580830976 0x1b41a04223858e) (w 0x3a4c15c82bb0502 0x12ec16382230886 0xe40658083097e 0x20c44a588188447)))) (q (q (q (w 0xab62e284d510de 0xab415dcc5b1139 0xab416489fa855b 0xe41118f1b0a4e) (w 0x88e0658083093e 0x2632156c79f1a2d 0x34b441843c781fa 0x149c2fa43cf90de)) (q (w 0xf1e1e389428887 0x1ecc3f5816d10dd 0x13820b6c5790eee 0x17ec0b6446d9a92) (w 0x5b67378dff1c02 0xd246a4837b13c1 0x1cec51c89cf16b6 0x156408686c50e12))) (q (q (w 0x1f5c3cd8d050a9a 0x69c46283ff101e 0xbf444783691576 0x2fe45ad89a2821b) (w 0x1b1438489cf069a 0x13dc5a5434985fa 0xd243578b57054e 0x223c42c810d0af6)) (q (w 0x1f5c40788c510da 0x310445d889d0f36 0xe6a086c16d10fe 0x15642ad8b2b08da) (w 0x65c682875716ae 0x216c1b483ff02ca 0x38042fd857910de 0x3d020b6cdff1cde)))))) (q (q (q (q (q (w 0x3040f743498036 0x60c1a4878d0c0a 0xffc57084e108fe 0x112c073870083df) (w 0x1c245ab8b4b06e6 0x2274462888f03de 0x75c206810d02da 0x27ec67d8d9101fe)) (q (w 0x127c01c845505a2 0x32c0418bb70446 0xdec18089a2821b 0xd3c1a9855901ae) (w 0x192427582a91696 0x1c4438b86af16ae 0xda41ff84e10e12 0x21b4415888f031e))) (q (q (w 0x1e6c3eb880f118a 0x21fc62088bb113a 0x75c111849f02da 0x35e065810d0106) (w 0x185a086c2d113f5 0x5b670185fb1bf6 0x21fc6208d871139 0x22541978edc83df)) (q (w 0xda426a8de0865f 0x1abc4f78717065e 0x27ea197c16d0ea6 0x149c1978349859e) (w 0x32c041849f0072 0x110a197c0d70446 0x32c1978dcb059e 0xcbe01c845501ae)))) (q (q (q (w 0xdee4188a3310b5 0x21ea221c5790bf6 0x3184411446d9e06 0x11b42218e0b1076) (w 0x1d4c3ac86af0c92 0x32c041849f02da 0x5b606b8223065e 0x21b4421879d1055)) (q (w 0x21fc62088bb118a 0x88c06b832f02da 0x2c408440cb8196 0x5b63178cb881af) (w 0x88e2068daf08f9 0x17742e9825104e5 0x110e0dd80ca865f 0xaf2236ca9705ed))) (q (q (w 0xd043cf88010bc2 0x119c11382070a92 0x157c587860d0f2a 0x12fc25d80cb0c5e) (w 0x11c601c84430106 0x11c623884431b21 0x119c10384d514f5 0x174458785230f2a)) (q (w 0x12fc25d80cb0c5e 0x81e01c84430106 0x1cfc3cc814f0c85 0x53e206860f0c16) (w 0x372c26a837b10ed 0x183411685d90ade 0xf8c20187990a46 0x53c24a84970f2a))))) (q (q (q (q (w 0x32c238862f040e 0xe422180830976 0x384a065c0cb1e7a 0x15dc5fb414f8682) (w 0x1afa103c0ed0592 0x113a010c7330042 0x372a1f1c031005a 0xfa411144439b2a)) (q (w 0x6dc19a87e5126a 0x18a4470864d0c4a 0x32c25e8083097a 0x18b470e40838072) (w 0xe406584bd0106 0x20e31488048073 0x17dc44b8b5510a5 0x119e59b880c8447))) (q (q (w 0x1b2238ccfb1611 0x2ec444e4577921a 0x174614189d48b8b 0xbda2e9c2290b65) (w 0xb1c3ae45dd829a 0x19c650e81ce8c87 0x1d6628b87d10a25 0x3c3998e410dc5)) (q (w 0x2e623aec2930e02 0x159c3084769858e 0xba62f28cc305d2 0xea43088e4708f1) (w 0xba42f18d5d0aca 0xba601c890d1b5a 0x125c3c682090719 0xe3624a8c2d0f2a)))) (q (q (q (w 0x1e5472985e51c3e 0x2882174c03905d2 0x2d2a23ccc5b0ae6 0x24343ae47938dd6) (w 0x2ca43ae479d8072 0x1e76272879d092a 0x210a3e0c03905d2 0x231442c88c11992)) (q (w 0x243403747e58446 0x243412087948feb 0xba42f0806f026a 0xc43ac42e98f82) (w 0xbc01885168f83 0xba60dd82e88ff3 0x34ca402c4111c79 0x36b41768aef00d6))) (q (q (w 0x28741778477092e 0xae2177c8050bca 0x1ac32683430bd2 0x363c0168dad005e) (w 0x20143fc82ef0bc6 0xbbe12e85ae805b 0xb6174802d0071 0x14522d7c0390f3a)) (q (w 0x1e763ac80fd126a 0x2ca2409c4110ff1 0x3aac45e48c99dc6 0x255c2fb878f0f96) (w 0x239e4af87070dd2 0x13ac6ba854f107d 0x315449e8369034a 0x1bbc4858e8d11ce))))))))) (q (q (q (q (q (q (q (q (w 0x2945d885630836 0x72c05182990ac6 0x239e28c82b30562 0x3946ce872d0ac5) (w 0x17a452680e58572 0x34bc47385210a0a 0x2e1411283d70686 0x1e5461682130b66)) (q (w 0x178403a807305d2 0x24341e0847f09ca 0x4d423e83e507d2 0xb42ef803900de) (w 0x2324486402d8b5e 0x6ec01642e9826a 0x21544a98898805b 0x21b4484882a8b5f))) (q (q (w 0x365c338472d9152 0xfac1f785130a42 0xb401c80751c76 0x12e625c82f88ce3) (w 0x232601c88051b59 0x193426885e708dd 0x201401687c11192 0x19c403580390bca)) (q (w 0x1034476446f900a 0x6ec402802d08de 0x19c673c82f688df 0x1c403582830971) (w 0x95c2e8806c8f83 0x94c2e848059c8a 0x20145f4851900da 0x3f41778518900b)))) (q (q (q (w 0x84c47342ef900a 0x17042f886070f2a 0x11fc1a181cb0562 0x146409a8db10972) (w 0x1d425d83ef00de 0x17842ef802d05de 0xac601c846f09ca 0x23044478b491085)) (q (w 0x325c39d8223118a 0x33c16887e518aa 0xbec052829502b2 0x110423680a30bea) (w 0x2fa42688135088a 0xac428583eb0062 0x13942f085df005a 0x12e2067c03908de))) (q (q (w 0x11e43c142238686 0x39c3c582ba8563 0x39441eb85e70896 0xb424f87951a1e) (w 0x140c29084e50bbe 0x1d7409a85e10482 0x1d4a120c03908de 0xac438a861715e2)) (q (w 0x3440738c5b0ac6 0x24a42b185e70896 0x1e541208d0f0636 0x127c1878c2d0622) (w 0x148427285df005a 0xe4237875d0a06 0xb41118bab08da 0x1d7409a84e50bc2))))) (q (q (q (q (w 0x88e01c80cf08de 0x2e141eb85e901c9 0x29343ca83110b66 0x2eac23f85210a0a) (w 0xe4272875d005a 0x2eac6d8846f0bc2 0x33c3ae8223005a 0x28a2072c03908de)) (q (w 0x88c07284bb1cbe 0xb406785050eba 0x33e0dd803908de 0x33c09981810f81) (w 0xe4016846f09ca 0x15bc29986e2805b 0xc401787330a32 0xe43fc8293001e))) (q (q (w 0x3962d288e0819f 0x289a0ddc039005a 0x3940064223866e 0x39601c802d0446) (w 0x15bc2cd85330df9 0x76475e835b001e 0xe401682230376 0x140447041bb81ca)) (q (w 0x6ee01c802d0376 0x33a0a9c1530321 0xa4a067c0e50376 0x3c3fc856f0a66) (w 0x39675e8be906b6 0x18a40728337186d 0xb406784c10072 0x9063148c368377)))) (q (q (q (w 0xbbe00682b1866e 0x33c26080390376 0x331c56241bb805a 0x1bf41ebc54f1462) (w 0x3c01883ff07b2 0x1e7c75e835b1cfe 0x6ec29084c10562 0xbbc01680cf0072)) (q (w 0xb401c80cf0982 0x6ee0368574819f 0x25dc222c59317d1 0x33c28e862d077e) (w 0x6da067c02d0072 0x33e01680cf0c52 0x27b2237c5c70f69 0x11e60e582c70fba))) (q (q (w 0x3042281c3890eb1 0x1474222450b8b3e 0x158e26089bc888b 0x167e2048db71a25) (w 0x10ba2d9c5d112e5 0x35cc307800b159e 0x16cc2e0c4090922 0x34422d9c25704ba)) (q (w 0x174622b85c78016 0xcdc4b945b38b66 0x6a2d9c5b30c46 0x187c4dc47159836) (w 0x342e0475d867e 0x16b431084c30ba2 0x34b22d9c5b30ac2 0xb3474845d18e3e)))))) (q (q (q (q (q (w 0x1e2e22b8cfa8e3f 0x16ce2d984c11e29 0x16cc3eec64d12e5 0x1f9635584e08b67) (w 0x17d23fcc1bd1745 0x115c16788cb0036 0x335406282cf15e6 0x10b200dc4570812)) (q (w 0x1f4434c48058172 0x3bdc53d4699855a 0x23262048e6a8fa3 0x2f722d9c6290b65) (w 0x76c25c48cb8c52 0xcd413f82b719ee 0x24428282b891cf 0x139a282c28118fe))) (q (q (w 0x141469b88ed84f2 0x16cc20485f5085a 0x23c62f389728a0b 0x792479c1cb1a2d) (w 0xcec61b48f191e2 0x24564a5800e91fb 0x2ea473f835b001a 0x148428e85e711fa)) (q (w 0x251e26184c1093e 0x232c47388f10a09 0x18745f045058b66 0x251c1c485f10eb2) (w 0x11d46388d9903b6 0x109c64c84231aa6 0x232c4738505180a 0x15d20edc4090b66)))) (q (q (q (w 0x17ac2b181b711fa 0x109e15185b31a22 0x189402c805506c1 0x23f42b184091192) (w 0x111448a43618b66 0x345d48e7f06b6 0x23f41b0849f0986 0x109c68885eb0ac6)) (q (w 0xb0c16382c90b66 0x130c68781ba86c3 0xdb46ef848f0982 0x6ee60284090546) (w 0x38a409b85eb11f9 0xdb402b848f0eca 0x6ec6ef84c10986 0x16cc2048361180a))) (q (q (w 0x31fc3e241bb83b6 0x16cc0dd84e50b36 0x76e22b8d108377 0x7962d9852103c9) (w 0x15bc37e8cc9001d 0x18841748e7f18ce 0x88c2048563036e 0x4121b0c6290b66)) (q (w 0x36c2a785c312aa 0x9ac05283ff006a 0x3c37187450d9e 0xa4c35f870f0f6a) (w 0xd8402687b904f6 0x76c0f284090b66 0x164c499404d8376 0x1462026c5b3009a))))) (q (q (q (q (w 0xab40e481e59506 0x349c2f8862d0c32 0x24541ad43618a42 0x130424f8ba91cfe) (w 0x16cc15884278986 0x130c26085b305de 0xf426084c306c2 0x76e0ed804d0b66)) (q (w 0x130c0ed83bf0889 0x1362d9804d0982 0x1340edc62912e5 0xac63168bde809b) (w 0x3182177c5a51249 0x109a1dfc31d11ba 0x30142118d0f00da 0x141631485f2891f))) (q (q (w 0x36a46cc8361091d 0x108c6388457007a 0x30142d982b10a0a 0x1360ed8409009a) (w 0x1f34185822505ed 0x2dec5f441db84f6 0x12e41668b1e8563 0x1d642f084271cb6)) (q (w 0x169c30f8939001a 0x115c2f585ed0562 0x130c26084090b66 0x188c71786d08617) (w 0x1341858d1086c3 0x1342f58f148617 0xac2185c30b1a22 0x25dc28e8593036e)))) (q (q (q (w 0xc2e2d9830b0c5a 0x130c19f825903c9 0x25ca0f2c6210c46 0x3444185804d0bd6) (w 0x1342f5800a8617 0xbc28c433f8616 0x2a017c5ef0c32 0x343c017400b8bd2)) (q (w 0x301426083890922 0xc2c005833f0b66 0xc2c2048ddf009a 0x4dc2d381e4805f) (w 0x354c71480570bd6 0x1304261849106da 0xbc60281bb0b66 0x377c026830b0016))) (q (q (w 0x140a005c30b0812 0x1f12017c4c10986 0x23ec2cd84e50506 0x4de2d9804d8812) (w 0x764217809500d9 0x139426084c30136 0x16cc20488fb0b36 0x96468e409b8016)) (q (w 0xbbc1c483d90a26 0x7962cd84e51aa2 0xe2471c8c1b0a89 0x1304261809b03b2) (w 0x13942cd813703ca 0x2e2d981bb0016 0x12f449d80831679 0x1b45f4400b8016))))))) (q (q (q (q (q (q (w 0x1a641b040838c32 0x44c04182b10c3e 0x130c204842f0172 0x124472e84910982) (w 0x454005845d0812 0x2c6888d1508ba 0x164c31582b08107 0x20e26084c30106)) (q (w 0x2fa463382ad1c5d 0x4cc08a811300de 0x34544868e5d08ba 0x10242488d1108ee) (w 0x26e04182230016 0x9fc2d28e670ae9 0x88c1518775066a 0x175c11a85d28227))) (q (q (w 0xf9428c81cf04e2 0x1bc09a847d07be 0x1fd45f484090926 0x164c313833917d2) (w 0x20c11181130136 0x1b45078be88107 0x2ed460d84911a1e 0x377c04184c10986)) (q (w 0x10a2041c4090106 0x1b409a859f0802 0x2d4c00584090922 0x26e04187150016) (w 0x3a3c31383c31abd 0x243428f85e50a02 0x1024089c47508ee 0x20e248809b0106)))) (q (q (q (w 0x26e26084c303b1 0x344a026c04d0105 0x1c546ee806d0802 0x2d4a041c04d0016) (w 0x20c5a941158016 0x170a041c4910016 0x2d3c3d441379516 0x21ac1ff854f158a)) (q (w 0x223445f88c31082 0x306c30882fb10fa 0x2e40e481cd1a2a 0x20c2d3806d0a32) (w 0x37ac22e84c10712 0x20e08a800b009a 0x169c0e483890a31 0x20e2488082822b))) (q (q (w 0x2faa0ddc62b0ac1 0x6ec04141e587f2 0x8d676b86268107 0x39cc0398059075d) (w 0x301423b8adf1df6 0x301472e840908ea 0x20c026840908ea 0x1d62041c4910016)) (q (w 0x26c005838916fa 0x130c04184e50b36 0x17342a242718982 0xf6407e82530a12) (w 0xbc2cd84e50712 0x1304261809b04e2 0xbe041859b09ca 0x377c6a884911dad))))) (q (q (q (q (w 0x134204802f0137 0x12f4089402f8106 0x12f411a404d8812 0x141c7048db88107) (w 0x11dc602804d0106 0xbc25e840908ea 0x12443fa404d8922 0x12f4111891317d2)) (q (w 0x169417483e28107 0x13425e84090106 0xc44bc404d805e 0x30147628177189e) (w 0x102423b804d08ea 0x136248802f097a 0x88c74f89131a41 0x20e2cd84e5097a))) (q (q (w 0x12f404184090135 0x22e2017c04d005e 0x229c45f88c30202 0x22fc461854f111a) (w 0x20e017800b009b 0x26dc659409b897a 0x26e0dd809a8203 0x3b12089c1871345)) (q (w 0x11d45ce80710aee 0x8d603a84090136 0x9c617587910c21 0xfa43ba8c051df5) (w 0x114c0bb88010842 0x11dc04186cd089e 0x102404d8475084a 0x12440dd8235005e)))) (q (q (q (w 0x26e16082b68107 0x344422e80b900d9 0x2aa41c9835d1a2a 0x229c461837d07fe) (w 0x127c4468b531172 0x6ec00584bd005e 0x12442b38e3e8017 0x2c0ddccc5005f)) (q (w 0x2c77640838106 0x8d64f388728017 0x102423b8c6b1a25 0xe2c0bb84308563) (w 0x20c005417788ee 0x20e098847c8017 0x21ba098c9f1199d 0x4d40364235846a))) (q (q (w 0x25945b542eb9322 0xf540b742ef9d0e 0x81619b820482df 0x34e2185c7031051) (w 0x74c3f1433f8676 0xd8619c862683a7 0x18140368135171d 0x13821e1c3370c46)) (q (w 0x2cac39c839b026e 0xda438d89a51292 0x226c1ff8a310a9e 0x202c44688bf1186) (w 0x127c1e18d610762 0x252c41441378016 0xf0e2d7888d1082 0x4dc3ca8469124d)))))) (q (q (q (q (q (w 0x5bc2754137866e 0x169c026416f8a5e 0x146a09bc4bd026e 0xfe62f083df8712) (w 0x226c43580331051 0x33a442b887d114e 0x11640f881f319ee 0x8a410840338a52)) (q (w 0x26dc0ba803304be 0x14a40e485a7093e 0xc641368e488067 0x1cfc1d7847b0256) (w 0xcc0e4806d0c22 0x2c29481c907f2 0x130c6c785a7026e 0x369a019c4c1097a))) (q (q (w 0xf0a095c19102aa 0x73416a812b19d2 0xfc22c83890a32 0x130c2d3800b093e) (w 0x4ae25e84c1022a 0x40630781010c15 0x4dc09580330c3a 0x2b8472b8a308067)) (q (w 0x22fc461889b0257 0x393c44c4175911a 0xcc23f81748393 0x4dc00a800b093e) (w 0xa2a019c00b097a 0x17fc43d413785f6 0x66c0934175917a 0x216042887083e3)))) (q (q (q (w 0x1b9434d820102dd 0x155400180470cb6 0x26943958ced0aae 0x22e42b8880b0f2e) (w 0x21aa001c8c30a9e 0x3440d988d71456 0x1bdc390843911d2 0xe041c1880b0f2e)) (q (w 0xbaa023c571166a 0x44c270416f866e 0x44e1ff837914ea 0xce019816f03d9) (w 0x33da08ac5210229 0x2120b7c2c304f2 0x2160058033019e 0x17fc41883ff07ad))) (q (q (w 0x23520f9c11516f2 0x291c06e81b506f2 0xaa41538c9d086e 0x1d0c35786f90c92) (w 0x331c53a41b58e76 0x33c0f980848403 0x2c01c84bd0982 0xc6c12040858066)) (q (w 0x9ac17e81a5197a 0x183418a879483e7 0x29d42a686290c16 0x5bc433831d036a) (w 0x20f413581f310a6 0x130424f8889022a 0x1f2c3c780390472 0x2c06788791006))))) (q (q (q (q (w 0xcc04284bd1146 0xcc00580cf02ea 0x216760884c8067 0x4560198ee103d9) (w 0x18b428e824f071d 0x166408a8039027e 0xce260800b0066 0x456418881119d5)) (q (w 0xc741b9877307b1 0x238c453886b086e 0x3244566413f93e2 0x291c42b82ff0f4a) (w 0x1e5c1358c870f52 0x22320b7c31d0fa6 0x15a453941759696 0x8e4643816f10ae))) (q (q (w 0xc5c43e831d0b46 0x37f41b9817482df 0x1b545ad816f1082 0x4fc38287370d82) (w 0x21f4272849f10d6 0x2c44d84bd062e 0x12f42608388827f 0xcc0e685a31726)) (q (w 0x4fe4618033027e 0x4fc2d1862b0bb5 0x12f400580150066 0xf6209fc033062e) (w 0x130425e82590712 0x142a0b7c00b0072 0x14220bac4e50a42 0x2c01c816f0c52)))) (q (q (q (w 0x2d4c019c033027e 0x33c1ec8b70827f 0x34018813f0072 0x130426180330f3e) (w 0x9ac74540338016 0x5be005889a827f 0x151457786031cd1 0xbfc31c41b589ca)) (q (w 0x18e417f834c839b 0x6d20f9ce891346 0x21f40368e050822 0x289c11182550c42) (w 0x1e520dac5a70066 0x247a108c577040a 0x31e412642238b32 0x257c64180028483))) (q (q (w 0x9ec18782108007 0x2cd400180468423 0x22e4461857105ba 0x320c4b6872e8007) (w 0x16f413489a306be 0x105c39c8c210b76 0xc25684a911a6 0x1f4c3cb82dd0a9e)) (q (w 0x22e446185711016 0xcdc45f821110ae 0x8e40198461062e 0x2c00a816f036a) (w 0xcc11181b50866 0x11e2568d088007 0x21ba0b7ca3110dd 0x32220dac8711696)))))))) (q (q (q (q (q (q (w 0xba403642118a6e 0x229c18b840d00ea 0x7b411cc0330006 0xda44758b4a84ab) (w 0x36141b9854d111a 0x96444d84e507b2 0x96600585a3163a 0xe2c22f8ebb0861)) (q (w 0x96400580751582 0x88c461823904aa 0xe0198003114e 0xc01c85a711c1) (w 0x3a001c0330016 0x3af41ad86fd0a66 0x8e61b4888c8447 0x1aa212ac5a51cc5))) (q (q (w 0x4cc3e042598266 0xcc313800304aa 0x4d40378e6284ab 0x8e452a425f8672) (w 0x226c12f847708fe 0xc0198adf04aa 0x10443e2425f8016 0xe6a12fc25f0bbe)) (q (w 0x34111426d9a92 0x97c2b785a50447 0xcc56f80030016 0x204a12ac2550672) (w 0x5bc43c425f8bbe 0x9421d87be85ab 0x3a404d42e98052 0x2bc20d409b84f2)))) (q (q (q (w 0x7b612a81ec85d7 0x16f42dd83b51345 0x2f8a12accaf130a 0xc9446982550aa2) (w 0xc566578985008e 0x31bc1a982691855 0x9a42a985bc862f 0x70c19282a686bf)) (q (w 0x16b41b08e628703 0x18f4092808e86c3 0x33942aa80dd0156 0x16d4405879719da) (w 0xb742308047134a 0x226c4af8c83002a 0x234a047c8a70016 0x2b5c52087471e22))) (q (q (w 0x1ad41af864b0b0a 0x1bec37f8b43122e 0x202c3e98797011e 0x15c4453800b1136) (w 0x23e4af83d11172 0x63c027873b04a9 0xb2c20d8829091a 0x66c53e8299014a)) (q (w 0x153c79384ed1082 0x15c440587d30f2e 0xd7a027c30f04f6 0x70c31d8adb0e76) (w 0xa9c002800703fa 0x226a002c5711ab2 0x1e42b800b009e 0xc5a027c8b9008e))))) (q (q (q (q (w 0x12b40c3832716b6 0x1f4c3cb80070b0a 0x1c2416e800b1136 0x1bfc37c89170c92) (w 0x257c047804f0df6 0x5445c88a7134a 0x12003c3d10016 0x320c0238571062a)) (q (w 0x154431c400587a2 0x161464888d30b76 0x30a4027c57106be 0x1e5c00286f312ea) (w 0xd841e8880b0fa6 0x11c01980030b6a 0x22fc45c800b1136 0x35645cd8ea2800b))) (q (q (w 0x1d1c09e808b1aca 0x161456b81fd009e 0xc3c13d85710c96 0x366c420800510ae) (w 0x1bdc3908739008e 0x1f4c3cb80070d5a 0x22e443588bf1016 0x16d41b083d1114e)) (q (w 0xc0f6800b002a 0x6dc78940058066 0x1446180078c56 0xc019800b002a) (w 0x5044a2400583da 0xcd463185ac809f 0x3437e408b8eea 0xcc04f804c811f)))) (q (q (q (w 0xe32002c00503da 0x1ac48686350a82 0x8242a3404d8c9a 0x365c6cc8cc30c06) (w 0x27e2d086210756 0x27c73183390099 0x140018033009b 0x3604235847c813f)) (q (w 0x7b60de81e0824b 0x166c272833d03b1 0x1d8c6bb41d99aa2 0x152c63f87950d42) (w 0xeac2d080731dd2 0x35fc350829e83fb 0x236423e85470c0e 0x1cc0fe85df0422))) (q (q (w 0x189c0f486211b7a 0x20220fec5a10756 0x14c428a42118afa 0x139449b8ee9174e) (w 0x58420c42558756 0xf7a0b0c95f1352 0xc5635684f10366 0x1f4c0b0847f1bed)) (q (w 0xbf44d4828d1016 0xa3643584e5062a 0x57c05280c10615 0x259423587a50f1a) (w 0xa3442b430b9b9a 0x226c09283a90616 0x166c43e88a70016 0x3544731817902e6)))))) (q (q (q (q (w 0xc27281d910d6 0x27c019800b002a 0x4843354125800a 0x215c6bb86d705fa) (w 0x226c0fe86031696 0x7fc18d887d0016 0xdcc44683ab0a96 0x152c46185310a36)) (q (w 0xeac5ca8ee904aa 0x166c2728621024a 0x1404f80151aa2 0x1600180330016) (w 0x373429e808307c5 0x39c0374015881a 0x398a041c3870862 0x27e206838704b2))) (q (q (w 0x39e45c83711119 0x22fc005889b013e 0x14ba04fc8c3009a 0x19840ff86770e56) (w 0xe74303885705ea 0x11f423b89911052 0x4cc0db80eb0ade 0x226c20683391226)) (q (w 0x19d2092c0d10016 0x76c42b86610c8a 0x11f423b83a50f2a 0xc6c4148421156e) (w 0x226c2068cbf0106 0x398c068886b0016 0x27c218812501ce 0x2c44d88c30a9e)))) (w 0x41c04d117e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17114554543),(2,140204377333974),(3,77078171670982740510466222),(4,12064467880474358890500),(5,17114554581),(6,113261375897747),(7,16107323504),(8,1062978720179380399),(10,72241988691608264907333791),(13,1121516718034165913),(14,15906611389),(15,140203907670206),(16,954862088324579474),(21,1196169),(22,1144051209248342203),(23,1058466323251028141),(24,1630354),(25,17114587355),(27,145138219417609),(28,136904634491092),(29,145140367032329),(30,1245321),(31,1376393),(35,188022327271455),(36,1044962122310475815),(37,9187478468785342161043),(38,77078171643961142746243246),(39,6490650872100448491264702219862020),(40,17181794485),(41,267919925828286292564210884132610034374600720658776068),(45,13691617436),(49,14942214005766452543494),(50,569516497928940579173858312344),(51,968374537346662553),(52,1148520721666203814),(53,1302674),(54,1433746),(55,1695890),(59,589387836434722015365602187987071946244100),(60,124259244089522),(65,5172628539734402024375905011810478),(66,7896017203845363572795),(67,2793753),(68,1391674411291320345),(69,631420150682493582291192176814),(71,1053955574180593770),(77,855784546662342809),(80,4169459615995024244768),(86,210470662604424519479910858758),(90,10182836931263069331474),(100,810733705035423890),(101,1144051209986597076),(102,954862087519248530),(103,136903896236219),(106,93699573259368513571446868),(107,10330559516384881221640),(112,10256632915856673923090),(113,1585336893997506640),(114,594281345077870818879903875218),(119,9187320822455136936083),(120,999917328065093779),(123,12987588820455155122270),(124,463903200903602217),(125,1071986469458731210),(126,113262516822174),(128,9445813958307485270196),(134,1121523864993865881),(136,140204444623063),(137,33618462743591284841326870570996812620742279610372),(138,89467373651018278368657446),(147,70126183868684796863742088),(149,4169446097501708525641),(152,15237474523479364001817),(155,169337474687012),(159,89470251041299820634734616),(160,175926021586973),(165,119857573224594),(166,116558635663509),(167,76774390441858018972123294),(169,828761849185181854),(176,1032469801194075023383621402630),(177,65289927187889774153334920),(178,1720444884026638391),(179,1261060124546637832),(180,9187325324955051458708),(182,136905372393641),(183,13134919512141479977018),(184,616558824954601489610138919048),(186,1121525515335098537),(187,5172583968452747775443884062654623),(194,12987768886366803533832),(196,1261054626854281224),(197,1585317651738239001),(200,10805821596),(201,10805821592),(203,15495837041198489124944),(204,1878024136908111907),(207,571695480213794361871858718149395248889860),(208,169328347815977),(212,1541591888941272553707278082113540),(214,11544101029),(215,12080971941),(216,12987588820452067999776),(218,12102018977736633663546),(221,1058467972921335995),(223,32702359267591966461027046038783956510260336836612),(226,10847144907794660253730),(228,131955623100497),(230,118779765956988535008526340),(231,100067236446375),(232,126455515512999),(233,162739801882641),(234,126456052433063),(236,77077692010600826915971246),(237,7527113854721228750996),(239,69824827285529),(242,1643055931045791344029967633661956),(244,113812272791734),(245,22012264465),(246,10920936392637465042952),(247,76774611802785803773608062),(248,70126183868684796863512613),(249,534977052211652088029986547066041373081604),(254,631420452618787070519939604654),(256,1607847196626591792),(258,9408686257138100986029),(259,75263565298804501731590297),(262,71939794188730202393526444),(264,1612350795918270511),(266,11807249306751695396872),(268,175929175679008),(269,99136086636478845958823961),(271,140203907522747),(272,126941195826498353548836900),(273,72544183207980628930969710),(279,77380144857964063808143528),(282,13208832629358260445242),(284,16643694661),(285,1148554810351870127),(286,229254349103172),(287,12483444827),(288,500914421684391879301629848670728880177156),(292,1121496924677275796),(294,500914421684320078174888386807470143619076),(303,127558852763859),(307,1144027566728003710),(310,812112847091835652280317968417),(311,1035941175671111782),(312,8117481725972373012635),(313,97318457409704),(314,131953275027628),(315,131953275027624),(322,176477925244960),(328,195717969240100),(329,127008827916394),(331,71939794188730202729169068),(342,594281344155407496812338331784),(343,7969822187946138304648),(344,67103500542409780936212632),(349,9371900851532776800382),(354,1237141),(362,13135135725056170827834),(367,12138236856667090534426),(368,423388948212219924),(370,9445818463006825767088),(371,9408794353975390855252),(372,22952984583),(373,1531274456545337369),(375,8117486226273935401108),(385,1387141124380139545),(388,188185324230183448801647394820),(390,1053941830285353125),(405,193520355377183),(407,77380144848956864553386152),(415,9408663734191960432790),(418,463908148705927209),(420,1121523864993964185),(429,113261375897672),(435,1477242805352472646),(438,1671365),(439,1736901),(440,508965588677861449),(442,136905372786904),(445,56221765983597650670051386),(448,170431214968879),(450,6653437517734143567478510691098649),(453,15436726471),(455,9445818464106941366448),(458,12101455968956655894536),(463,1441214006856900640),(465,21475328017),(475,1720444884227842110),(476,2292112849937077300695255308353540),(477,23891517517),(479,4169356006265224241177),(483,9187406390848056967318),(487,13577641400147481837626),(489,1544782505105088537),(492,1148547113099509926),(493,77380144848956864285089965),(496,855786745685713044),(505,5192893576766296567813323763294233),(509,102765631471777043826049109),(513,14027440332),(514,16107839694),(530,15436701895),(536,1148538315932745878),(543,7859159751647963676825),(545,1144042960696279208),(546,77078208564475834859372702),(562,2810167),(563,4665399918034519663867306418282569),(565,1071985918763294931),(566,846779546229661850),(567,64079857656643871738888338),(568,9445854494003337822361),(569,71032767728592055201939643),(572,75264192600716638376313001),(579,1531273906789916740),(601,1540287703517159503),(603,1860056470931497033),(604,8633932013241554550938),(612,139652943790294),(614,9408807852129016660127),(617,578493317627761946534930953163900851453958),(618,139650057699387),(619,382846104058011673),(621,4685981958108659228713),(627,101167352135826),(633,195724143591492),(638,28253716516),(642,140204444418232),(644,1153061708111863998),(648,77077839584549566758051999),(655,14295654546),(664,102266125508775),(669,76775977082543983000248501),(686,277331515939561721611654660100),(688,140753663385813),(698,9408767321931125080118),(705,9371999948312939389012),(707,973127259744996222755227697156),(708,1720444883556876335),(709,2555858464789129534723152861593606),(710,129757137559733),(712,67103500542403732950991004),(714,995415375020777618),(718,1076489519061254295),(724,7822239234750920949799),(725,968378385838825619),(728,5152326321579259692758757990015132),(736,1153041915425521810),(738,9371900851532776587356),(739,140752186966229),(741,1148550411768807614),(743,1153058409979224233),(744,1616854396015550505),(746,139654151905466),(750,64080005257618059313741973),(772,72846525383869030970310809),(793,14351864145614343290884),(795,14499438098204019703812),(796,14499483139698522718212),(797,3791242392715865111832347824879312316426928132),(798,14794631044877875544068),(799,195720317820963),(800,194069977014345),(801,1121499123834806441),(803,1333127614860410888),(804,3547457),(805,1612350796187099206),(808,3252489),(809,14315015698961427202052),(810,1582216129875072045039775274549252),(811,14610163604140780027908),(812,970579147049783329211019296774),(814,3514711),(815,14351918195407746891782),(816,1261054628464893974),(817,14610172612439680614406),(818,1582161660512826952449269436645382),(819,3547417),(820,11806163931544514986007),(822,3252501),(824,6936818042712920203418),(825,1148521271623344298),(828,3449113),(829,2029326516585909895176),(830,3514649),(831,3416411),(833,3186987),(834,14698569887),(839,3449129),(840,3481897),(842,3547433),(843,1080992565644075062),(844,594283460734921598935651041416),(846,14630928474),(849,3449141),(853,2892119),(855,3449143),(858,3547447),(859,6912925703),(860,12483444794),(861,1058470172212977850),(862,569483248557709473859642834972),(863,11275485224),(869,11806907061221991489598),(873,17181671533),(876,616558823995375301376735379605),(877,8855491124149441175606),(878,4169446102449645084745),(880,3187019),(883,139652338770006),(885,180875837481028),(886,3449173),(888,995399983804268701),(890,8080646800015889784982),(892,3449175),(896,17046847614),(897,391845606865444884),(902,414377900331573318),(903,12215009334),(907,3449189),(908,175934544527385),(911,1121499123700572329),(913,1896075923175432265),(914,1144036913717919918),(918,93701122929993591508942910),(920,186923084324937),(921,14228275284),(922,918837140670292132),(926,2089281327771039405301756061679620),(927,112712626946228),(932,195720317870121),(933,6937317024745032777343607339614249),(934,126456656363687),(935,3984960624771434192937),(936,14832804012),(938,124258908299445),(940,8560329705973794521246),(941,1153058409375244441),(942,42373990440961601020782400536692834478),(943,279256165937184806),(944,77077249216667869783638070),(947,1245189),(948,9187518984687434784937),(950,130307900022971),(952,195724143403081),(954,1148548761762881719),(956,188022595969094),(958,103915862737067),(960,1540287703517159497),(961,8855491090062567620702),(962,8043708253328718405717),(964,3800299527601094262825),(965,1153058408100077721),(966,15906726044),(969,4169378538558220451908),(970,14832853164),(972,16175177884),(974,8560329705973794463902),(975,113261375971486),(976,1121517267924459668),(978,71939794188743398815129781),(982,140204444549336),(984,12684951717),(986,828761849185239188),(990,124259109609619),(996,1387249438556594212),(1000,7600896327966262542399),(1002,972894631594852509),(1004,8043600154838470156311),(1006,140753260732629),(1008,423386197688508441),(1010,188572553052192),(1012,4169428083102863499337),(1014,1153061708111470767),(1016,1153061708111732943),(1020,3800452665381587591190),(1022,981897980142665818),(1024,113261375897751),(1026,7969952822025031721107),(1030,8486313014208498548821),(1032,837768498012176421),(1126,8560329690579088072873),(1127,7969961829224420925593),(1128,1121514519010992287),(1129,14462598659850004201478),(1132,9408897944465281007823),(1133,140753663336636),(1135,140204444598462),(1136,140204444598494),(1137,3383607),(1138,118761685926034),(1142,101167352160402),(1143,4058770141606545367113),(1145,594281345077744705445953872008),(1146,3800452668132514504777),(1147,4169428082003351871561),(1148,1531274456545533971),(1149,129208120131762),(1151,50583239729188),(1152,423388948212391961),(1153,28413151353713248679927833),(1154,1396172513494884393),(1155,186923151433801),(1156,1396163717401862169),(1157,3481957),(1158,999920078253678739),(1159,544759813722670512407171031194),(1160,180875367620644),(1163,3481959),(1164,2941239),(1165,105015844110507),(1166,6936804533563573993620),(1168,140203907596495),(1169,23892369444),(1172,17181548747),(1173,633902372935392136912942972964),(1174,1616818657256849444),(1175,4169459613245909671977),(1176,140753260478620),(1177,1148554810352320734),(1178,131404995747998),(1181,1121518367436087446),(1182,195718774595620),(1183,3383655),(1184,197366364151844),(1185,1121496924677259414),(1188,3514697),(1189,508958439838654489),(1190,8486506695384983290006),(1191,8486470648993630453907),(1192,1612349146651025481),(1194,3023129),(1195,3383679),(1196,2924853),(1197,37386952450068),(1198,1121523865061073065),(1199,3416405),(1201,1896059428487593992),(1202,13691756725),(1203,968391031161823382),(1204,2924885),(1205,382846104058011668),(1206,3514709),(1209,140752186941626),(1210,3547445),(1213,131954214576300),(1215,9372067505057135509588),(1217,119858848063540),(1218,22817710085),(1219,1153058408234655928),(1220,1153061708514517182),(1221,1058466323385409690),(1222,1121500773102297238),(1223,1058472920119468213),(1224,104466155479194),(1225,1153058408301502617),(1226,3481929),(1227,414377899861647401),(1228,1144036913717887150),(1229,986404329220399256),(1232,2548009),(1233,2292105426830165765949484571869188),(1234,3416421),(1235,13171335596735547645977),(1236,3416373),(1238,1153058408301519029),(1239,628939434384104006163734184086),(1240,1535789601649295433),(1241,22885007428),(1242,3394583759515912765460),(1245,1148547112294277310),(1246,1153061707843354831),(1247,1153061707843297487),(1248,1148521271623344282),(1249,8781695141208057634985),(1250,1612358493171146790),(1252,1612358493171146822),(1253,2916357),(1255,175925820301343),(1256,58488323954616382545418565677748371460),(1257,9187518980837935972488),(1259,1121523865061089461),(1260,2892117),(1261,153933305774088),(1262,71939794188723605458084010),(1265,1585329197550215200),(1266,128657491050555),(1267,1612349146651091017),(1269,10920981438528873594905),(1272,3383639),(1275,1148554810352296158),(1276,990912328639176863),(1278,227055460081734),(1279,140752119775435),(1281,50583239688228),(1282,70126220762173494508462216),(1283,139650057068596),(1284,819753549076562071),(1285,21103421492280426249685019343900950532),(1286,136905372278937),(1289,139653681676340),(1290,196269000269892),(1291,188025011888150),(1292,59379802611785),(1293,1387155418501259289),(1294,124258908332215),(1295,1540287703718486089),(1297,195720318197833),(1298,1531274456545533977),(1299,1148544913472209071),(1303,20669964333),(1304,1603343596932210761),(1306,23892697124),(1307,153933305790472),(1308,1441184320042999840),(1309,1441185969578876953),(1310,119860459299015),(1312,170430141227039),(1313,1477224662940393480),(1314,128658297209010),(1315,175925551824927),(1316,4169459615997910245449),(1317,175924880646176),(1319,1540278906014588953),(1320,1261037034668236822),(1321,175925887369241),(1323,186922681573396),(1324,1585336893124976672),(1326,195720318197837),(1327,1616862092127297609),(1328,1612345296145539113),(1329,6862999526924287123528),(1330,140753260740789),(1332,136905372786872),(1333,959382179283705925),(1334,170428262178838),(1335,1396163717200535577),(1336,195720318132297),(1338,1657386792527667248),(1339,131956026589296),(1340,1121499673590669476),(1344,140203907711164),(1346,1585329197550215193),(1347,911220592425490498433657045040),(1348,486439342995439636),(1350,1396185709312139289),(1351,1153058409375244457),(1352,15839494205),(1353,17181802557),(1354,188573156950054),(1359,65890626597080393220571223),(1360,119860995547220),(1361,1657386792662171689),(1362,1585317102452645968),(1363,12987016785233059700809),(1364,1481740908562669641),(1365,193521361985568),(1368,77380439906764760778489880),(1369,1004406083547447455),(1371,819742003801809045),(1372,1540282755446136857),(1373,37387422310436),(1374,414377898989232148),(1378,1657386792527724585),(1379,414377898519240726),(1381,423388948346626073),(1384,99135717629538678218235929),(1386,175926021685273),(1388,382846104527872041),(1389,3449191),(1390,9408825884121323061434),(1391,140203907670238),(1392,1585329197550370889),(1393,1612349146650828841),(1394,1387155418031357977),(1395,23892697156),(1396,508958441114083401),(1397,195720317935657),(1398,7896161310237211942935),(1399,1071985919098437788),(1402,15385557452105359728681),(1403,1153058408234393753),(1404,968391031162069145),(1405,959370086870974611),(1406,140754602672239),(1407,129207381754012),(1408,124259512541362),(1409,140754603065407),(1410,1121517267924459724),(1411,17180762173),(1413,9408961005855918719144),(1414,4169450583507002105897),(1415,140753663516892),(1416,34156102471254296716828694),(1417,169328817643561),(1418,65289853400927223680278664),(1419,9187446923243293974664),(1421,8633923006042501120154),(1422,1148548761561784510),(1424,124259512524978),(1425,633902376736029476273035395222),(1426,1603343596931948585),(1427,170435510526007),(1429,3514721),(1430,170432825581606),(1431,226505704210464),(1432,193520221159449),(1433,1585329197415997465),(1434,495452590168531014),(1435,495452590168531017),(1437,117269973957713831009583108),(1438,1121518367436087494),(1439,194070111248454),(1440,12101573075742046625860),(1441,3481969),(1442,1589832798251327529),(1445,1477242805889343558),(1446,162730741145638),(1447,3023169),(1448,1153061708111864030),(1451,3449161),(1454,3394583759515912937497),(1455,1724175665335251888982071854546948),(1456,128657491918932),(1457,119860995194939),(1458,104466155479210),(1459,8191322758108935610527),(1460,1153061706769293471),(1463,1153021022355955860),(1465,119860996030548),(1466,9445818464107208777777),(1467,1044962122310475847),(1471,1121500773102297254),(1472,77380661371278630511632457),(1473,170431751839791),(1477,12685050021),(1478,8154316667875466035357),(1480,8670825501388973662362),(1482,1062978720179642575),(1483,9445818460807802511536),(1487,12081004709),(1489,423386197419933718),(1490,67405510600343111440179366),(1492,927837191354384408),(1493,139652943757487),(1494,9372026984762097524950),(1495,628946084324743185955758473426),(1498,128657827389637),(1499,16107954385),(1500,51682751193117),(1501,65289853400927223747420313),(1502,10920801280799883427865),(1504,968391031027605652),(1505,1585314902892421152),(1506,139652608213087),(1507,14631256191),(1508,169328750534697),(1509,981902378591313972),(1510,22817710157),(1511,139652607492155),(1512,17047437371),(1513,1153058409375260825),(1515,23623090193),(1516,22012633095),(1517,1085498367852232874),(1518,1153058408100192409),(1520,1022421581367271574),(1522,1657386792527667241),(1523,1044962122311319718),(1526,4169428083103199060041),(1527,995415378645057725),(1528,194069977014340),(1529,131957099675729),(1530,1441214007192395801),(1531,7932955736791659724953),(1533,990912328840634522),(1535,66801195160903945496641682),(1536,8191327264458147291289),(1537,999917329071923353),(1538,1663173),(1539,140753663393979),(1540,1153058409375523029),(1541,414377898519330841),(1542,231453372358724),(1543,927841590474686518),(1546,2695449),(1547,14499559723433250127876),(1548,1085496718383702214),(1550,1067474072261771412),(1551,1603340845535633449),(1552,202317723713613),(1553,12101424440460393652249),(1554,1396185707164540963),(1555,175926021586969),(1556,169330495365149),(1558,13691756731),(1559,176475643224084),(1560,382840057213919257),(1561,12544200348022356746265),(1562,1603340846676647972),(1563,1153061707843092655),(1564,140753663393973),(1565,162730472669201),(1566,4169378538558220312601),(1567,1153058408234410137),(1568,1144016572148334655),(1569,382840057146810393),(1570,1873523836016967716),(1571,983013855503596981728575774744),(1572,1121517267924459716),(1573,1477227411921223688),(1574,1477290084553793604),(1576,1121523315305259177),(1577,14429905047),(1583,188022595969046),(1584,1441214007326613529),(1585,140203907596478),(1586,9187564043225441697945),(1587,927840490963058740),(1589,98966449619093),(1590,1333094629511577608),(1593,66499000698575873895497877),(1594,24764055588),(1595,8486331036855090610326),(1597,1441221703706779673),(1598,409875400551432265),(1599,124259512279187),(1600,1531274456545533981),(1601,186922681409565),(1602,140753327792309),(1605,13134590733973505613865),(1606,4169387546856785100807),(1607,2810185),(1608,279798931323641768027426439172),(1609,139652272644191),(1612,120411020501140),(1613,8117535783464169840788),(1614,1540282755446284355),(1615,65139311481449363752120152886060646406),(1617,140753663336629),(1618,2892097),(1619,14631256171),(1623,202317723713553),(1624,8781713157805590626503),(1626,2810137),(1627,1387141674135920659),(1628,1153058409979240617),(1629,170427993677846),(1630,279256165802967076),(1631,1148544913002586302),(1632,279256165802967081),(1634,8670969634171584471212),(1635,3023205),(1637,8744810636617776013466),(1638,8154307660125851435165),(1639,12618036865012607672345),(1640,1531273906789720089),(1641,846779546229489727),(1642,8117540287063797440665),(1643,139653681234011),(1644,981897980142665855),(1645,1121526613773295805),(1646,3800421132487614603289),(1649,8523224525002509721750),(1650,195720653479981),(1651,486426146708422676),(1655,194067963543584),(1656,15786164666075751062768738668069830660),(1657,77380661380285835404099735),(1658,139650124898430),(1661,1153058408301404313),(1662,1153058408234295449),(1663,855784546662473897),(1664,1860043277261791305),(1665,13578199816264370020399),(1666,508967238280847433),(1667,1148547112495603902),(1670,1657386792661884976),(1671,990912328102273171),(1672,120411020501188),(1673,990912328840544404),(1675,72544109294885952004866184),(1676,2292112849937298661624139822972932),(1677,1540281106178695193),(1679,628943061087645253972318814360),(1681,1040432131384615062),(1682,963883581633183830),(1683,1121523315305283753),(1684,1040435979809628329),(1685,139652406861950),(1686,1657386792661884969),(1689,1144045709810909342),(1690,9408879931715770310831),(1691,65289853518029061671288978),(1695,8781695141206178521257),(1696,1441321209710420013),(1697,1053964920902049951),(1698,124259109847223),(1699,140203907522741),(1700,342297763620593673),(1701,6936804533563641110676),(1702,571994797150566779226294698038),(1703,12618608891993600540756),(1704,1148547113099706558),(1705,8634067138824910708890),(1706,140753663074477),(1708,6287802019077125185725624316198916),(1709,842271547012087957),(1713,2924865),(1715,12618608891991587274806),(1716,139654621479007),(1718,4685954936513512529990),(1719,1144046261109653599),(1721,140752186941621),(1724,193520355475487),(1725,534854176828936405283429826696),(1729,1950120765219479577),(1730,1062978719843868847),(1732,120960977461407),(1733,139650191056955),(1736,17047568570),(1737,128655343738938),(1743,6936791021115222990996),(1745,193520221216799),(1746,828762948898160788),(1749,17047683258),(1751,75263823593768775060996251),(1753,1153061707239121071),(1754,1144046262788341919),(1757,1144027566728003643),(1760,7896044216645155479575),(1761,995395035397914781),(1762,139652204683348),(1764,76774611775747709710614620),(1765,1144016572014461054),(1766,124258908283039),(1768,1657454962584436816),(1771,1017932277471658171),(1775,122060489244869),(1778,46733271146525),(1779,1540287703718486083),(1780,6936804533563976687785),(1782,12618608891991855710266),(1783,4868308207292998783531895990222901),(1784,8117553796212875280533),(1785,972895731106496695),(1788,972895731106496661),(1789,837769594772381754),(1792,131953878622320),(1795,846777347407683748),(1799,1269911),(1800,8855491099960051826815),(1802,77078208555454890702725301),(1803,1396172513293557801),(1805,414377899526103081),(1808,108205576281092440699232308),(1811,572019281995685929),(1812,8117553799512148492474),(1813,69520097636384093220847669),(1814,108314580435124),(1817,76775276011673246078533758),(1818,76773504971112083230613572),(1819,954862088324022309),(1820,1040455772025512107),(1821,1040455773703495846),(1829,999917878962176153),(1834,1153061708111864023),(1836,13577947684505434046512),(1841,136353267695774),(1846,12282175639),(1848,8117553797861740028051),(1852,11476992165),(1853,195728707903685),(1854,24025817095),(1855,927837192025522216),(1856,102766516906484831129141302),(1858,1261090910939324436),(1859,129757137698997),(1860,21475344401),(1866,180335343747089),(1867,23623073809),(1868,7221379650771100442851810400665606),(1870,67103500542409232119693461),(1875,1058466322579955899),(1876,8855491124151454646374),(1880,579422437386283572173777305752),(1881,881445952104505549421138804742),(1882,1153051812507123899),(1885,14429659287),(1889,140203907703006),(1891,1261055728110739476),(1894,1153061708312797359),(1897,886442146041739839734806069406),(1898,77380661380294631497326750),(1906,463909248486006825),(1909,1080995317913796767),(1912,846777347407716521),(1918,128653061865505),(1919,93700385060214147364929591),(1925,16644522091),(1926,382838407610933273),(1931,382846104460763177),(1933,1121522763334852776),(1938,828762948897120277),(1939,4169459615997909983273),(1941,139652204838981),(1943,828761849185239191),(1946,126456656478375),(1950,136905372688565),(1952,71335294317890093301924021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108727 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a04fc5d115c5 0x140018033000e 0x20e28884cc800f 0x9fc3ba8e630116) (w 0xf8456388568117 0x3440768829029a 0x11f4218847f0f2a 0x22c1f483ed08ea)) (q (w 0x2c44d840d009a 0xcc00383350eea 0x3c2c003c0050006 0x1e4c446404d917e) (w 0x10c423f83730472 0x10346a8817d13f2 0x3b0c461800b1136 0x215a045c38b1cc6))) (q (q (w 0x20a458e80151e1a 0x22c21880eb02fa 0x21f4005889b10d6 0x11fc38640159cc6) (w 0x230c446817707fe 0xdcc005889b1d86 0x76420680f50862 0xc0198e63002a)) (q (w 0x560268007000a 0x22340ff82df1695 0x215c1b9854705fa 0xc6c56e81210c06) (w 0x1fc44c588d903fa 0x544dd85a10756 0xcc0268ec31186 0x226c002840d0006)))) (q (q (q (w 0x16003887d0016 0x26f456f80030445 0x23842cd856f0c52 0x2c00280390066) (w 0x33c001875c800f 0xe4470859b137a 0x1894003833d0016 0x1a1401980050c52)) (q (w 0x14845474003800e 0x1e2cc8ecc800b 0x1892005c5a70c41 0xcec0ec4015866a) (w 0x11c45440339aa2 0x16842cd838a808f 0x22e0018874809b 0x20ac35786c515a9))) (q (q (w 0xdfc21b40e78e5a 0x1a2431b80630952 0x1c02031c1c50d0e 0x486459802d017e) (w 0x4840818cb518bd 0x17ac2144121814a 0x15b418683cb0532 0x11d43c682291756)) (q (w 0x10242e082710c22 0xb409681350922 0x9ec5b28991061e 0x49679e831b1882) (w 0x20ac1e58121085d 0xc3c24886110812 0x8cc02d4121805a 0x9ec14d8735018e))))) (q (q (q (q (w 0x1b1433c810282ef 0x210c64c8c61014a 0x4840bb82cd0bd6 0xb42488d730c22) (w 0x2314415818f061e 0xe4427941039e7a 0x7cc01d82a11556 0xbec0a28651059a)) (q (w 0xd3c33188d31086 0x41c21d839f18c2 0x19f432e8b2b0d8a 0x29425484ad134a) (w 0x1f8435686b30d5e 0x40c43f8a6f0e06 0x1e6c79e88c5024a 0x36c219880f0fae))) (q (q (w 0xee436882b031e 0x10cc17e831d01cd 0x39e436887f10b2 0x30a41cf8a4b13a1) (w 0x25d43248707118a 0x1bcc4af862f094e 0x12046688dc91816 0x22743eb879b031e)) (q (w 0x7ba081c8591056 0x40c2f74121805a 0xb1c43682d11166 0xb440904103859a) (w 0x40e1638103059a 0x40e0818d270071 0x127c22a8d2b088d 0x308c57083731056)))) (q (q (q (w 0x22a44ca87071696 0x31f4377895f118e 0x231424083ff0832 0x1e7a090c843111e) (w 0x146c2358e391b9a 0x15bc1b987a50a8a 0x2d0c4ca8d2d1696 0x2272092cb9509ca)) (q (w 0x3d020a2c6ef0832 0x4940a2847f06de 0x223c0658b95080a 0x2314421889d1e56) (w 0x32c09088b28197 0x138a065c89d1e56 0x2654383839b1a92 0x2fb2090c6ef12be))) (q (q (w 0x2b8a092c8a9178a 0x47a0bbc1bd125a 0x31c16784571776 0x98c18f8c26823f) (w 0x7161e6849c836f 0x766265800309a1 0x10720f7c41d1139 0x26944af8c351e4a)) (q (w 0x43c68b41f386d2 0x349c0e58ce30a42 0x7f62fc88c4821f 0x11e2111c9930c52) (w 0x22dc11cc4e50a42 0x115c44c848111ea 0x9e4250888b0446 0x104a12ac5fd117a)))))) (q (q (q (q (q (w 0x13942f287b5016e 0x226424088f5116e 0x10cc23084571116 0x22f413c82c90942) (w 0x88e11182550bfa 0x128445b88f51115 0x14842f842558902 0x7600e8c8484b3)) (q (w 0x1e02131c5f9115d 0x333a138c6d513e2 0x286c01b428d8df2 0x305c308864f05f6) (w 0x1e6c2a6841908fe 0x13ac35186ed101e 0x24f438b81a5034e 0x22745ab83ff0736))) (q (q (w 0xa8679588c50e2e 0x10740588a0d1055 0x227438b893c85bf 0x69416f88428617) (w 0x227437682a10616 0x156459d42a19e56 0xa8615088c685bf 0xc2e22b840b1009)) (q (w 0x244186c94d1275 0xc56203842d1a6e 0xc5e291862f1811 0x10ac1afc49906d9) (w 0x2cf21bfcab706c3 0xe0e039817f0716 0xe26228840706fe 0xb341638315061a)))) (q (q (q (w 0x30242f9878b0a42 0xc321c6c451080e 0x31ca186c451080e 0xdb21cecc990922) (w 0xd8407980c900ae 0x1144290830d0712 0x3cc4764361880e 0xe342f48521061a)) (q (w 0x1484186838906c2 0x7d42d88d9081e7 0xc5c504807103aa 0xf438f87d50c52) (w 0x17840d58e07080e 0xe342f486071bd2 0x1d442908451062a 0x36420fac0f31892))) (q (q (w 0x112c5d784250a86 0x37a42f081f51276 0x1d4430386030e3e 0x3cc62483151a22) (w 0x18a418b8451080e 0x3ce290838d0bd2 0x23920facbcf10fd 0x17e44564361880e)) (q (w 0xc2c47243a58bee 0x164228840706da 0x1e8405c88e48617 0x1144203830b0ea2) (w 0xebe076830c8617 0xc32079c30b01e5 0xc2e22883150712 0x211440b8c7b10b5))))) (q (q (q (q (w 0xd8622883608713 0x25742fa82c70615 0xed6079810d08a2 0xf0e43d89c910ed) (w 0xf2e17e8c2f1471 0x2e7a1c1c383156d 0xdfa1ebc36d00b2 0x101c225844702fe)) (q (w 0x7dc28785e486ff 0x254267807104ea 0x15c02c80c90096 0xf5c1bf838706da) (w 0x31243d08c05073a 0xf44ae8317080e 0x11442fa82c7076a 0x3cc086838d0c52))) (q (q (w 0x10b404a8d368097 0x114420385e506da 0x133c5598d90812b 0xb146fc893b070e) (w 0x1784272836d085a 0x12642488607012a 0x4344ae83b50096 0x101c1c6862901e6)) (q (w 0x1294431404b88a2 0x21e0438108812b 0x218a064cd8b054d 0x1f6444f40f38652) (w 0x21b42fd885a83ef 0x31046c58dfa84eb 0xb1660c8d90854f 0xbdc17881791a65)))) (q (q (q (w 0xc5e22d837485e3 0xc5e18b82cf14d1 0x19c21bac4811595 0x18343cc8dc302a2) (w 0x9ec3178c07061e 0x8540c281e486ff 0x1c1c6118189036e 0x1a444ca86670c92)) (q (w 0x106437786f312be 0x21fc4478f2b006a 0x1e6c3eb880f1086 0x21d20c2c2a70bf2) (w 0x79645981b78bf6 0x2a8444e4185830a 0x20820c2c185042b 0x61441583b58bf2))) (q (q (w 0xdfc79e851d0692 0x18bc61c4185862e 0xd5c004431788fe 0xe64611838501a6) (w 0x1abc5ab8107184a 0x2601a818f0cf2 0x29a2069c667020d 0x3cbc4c64357859a)) (q (w 0x9e41618bab0e4a 0x73618081cc870b 0xc0638486f91571 0xf5e201805904e5) (w 0x191c1cc84f71a19 0x1c2c3478b571686 0xd40c784e30e12 0x86a1efc26b07fe))))))) (q (q (q (q (q (q (w 0x17e4436421b84e2 0x21b4001886287c7 0x203a1f6c4ab0942 0x1e021fcc7fb0006) (w 0x22cc4548bc50fca 0x20ac3f0887e8803 0x138a201c86d1152 0x104e1ff836917e2)) (q (w 0x34b220bcc531a45 0x192439d8c610c2a 0x252c61186df16ae 0x5cc0a9441d87fe) (w 0xb3c13c8b1717ee 0x47c062816282a7 0x28c20b1c451059e 0x10861b483ff134e))) (q (q (w 0x29a418b82c30309 0xc5e2fc888e830b 0x221424084a51201 0x105440d8a63005a) (w 0x108e314888f1092 0x8be1c783d7045d 0x1e821ebc31b1211 0x2722212c42d0792)) (q (w 0x138a213c37d14be 0xe7c1ff84e11416 0xca41a78353042e 0x824577443194b2) (w 0x17e4133443980aa 0x9ac0d2892a888f 0x111c3fe4459837a 0x11762fe808e888f)))) (q (q (q (w 0x34273827f029d 0x120425088f4829f 0xd6c3998d2508d3 0x1ff41378bdd187e) (w 0x53c00184450c5a 0x1ff2235c00d0592 0xc3168ed5047e 0x25ac1ad423f801a)) (q (w 0x20043cf894318ce 0x2c400687331cfe 0x250c633846b1752 0x53c16388010f3e) (w 0x53e0068733047e 0x8fe317856119b1 0x23a235c14f04ce 0xc3168ed5194e))) (q (q (w 0xd840ec846b13ee 0x1ae20a7c00d029e 0x444692446b9b76 0x1114571826e88f3) (w 0x1ba449f85f904ce 0x8bc240856f0832 0x1ccc1b4814f181e 0x319a117c00d1cfe)) (q (w 0xb40c286b91e2e 0x8bc34e80030072 0x8be00687331cfe 0xc01c802d0589) (w 0xb1666c800d0062 0x11f6506845b0bdd 0xb1413384790866 0x111a117c62f045e))))) (q (q (q (q (w 0xb16117851d0072 0x1ae41a2837f18cd 0x444692837d1dca 0x1ccc1b4814f181e) (w 0x147413785231cfe 0x8be162800d045e 0x1ad47698b030551 0x36c37d86ff122e)) (q (w 0x6944a042c5949e 0x2ea43c58e7f14c2 0x328c17d8c67058a 0x9bc692837d11b6) (w 0x34222862d06c2 0x53e117814f181e 0x53c133823f045d 0x1284565414f86b6))) (q (q (w 0x23942068446845f 0x1654307423f801a 0xc6c3e882fb1322 0x1c443248c6106aa) (w 0x2bdc5d4818f09ba 0xd843998481093e 0x1134472840d0ffa 0x3c13580311002)) (q (w 0x1ae2162c00d029e 0x28e41a9815519a6 0x52e0c181910296 0x3340ad81590c1d) (w 0x60c142814a819b 0x319c16980cd0232 0xac73f826b058a 0x1ccc240849f0bc6)))) (q (q (q (w 0x239420687fd06c2 0x2004226814f001e 0x336151800d0062 0xb345d4890118cd) (w 0x120424f80cd19f6 0x10343fe83610e66 0xc4400844d11ca 0x33611f8629001a)) (q (w 0x2ea208cc505047d 0xc6c35c8c671886 0x1d842ba8943040e 0x8fc08c80cd0e1e) (w 0x1e7c472844d0bc6 0xd8439980311002 0x1e141ef40cd801a 0x53c007826f0072))) (q (q (w 0xd6c00683610e66 0x46606684551752 0x341b0814f01c9 0x1c243768cd081cb) (w 0x120454784e318ce 0xe408c87fd0d7e 0x17b42f5818f01ca 0x11545d483610e66)) (q (w 0x53c007835b07fe 0xab20a5c0cd001a 0x340a5814f0056 0xac1ef8e7e8057) (w 0x9bc01c87fd0902 0x1ccc0a7800f01ca 0x2ea41ad800d06c2 0x482015c0cd08aa)))))) (q (q (q (q (q (w 0x10642ad80e58ab2 0xda40acca1902ab 0xe43fe84810232 0xd6c1ff83610e66) (w 0x466006814f001e 0x23c13d83d908d5 0x8473f842108de 0x52c01581190a42)) (q (w 0x33422a835b1752 0xc43cf83610e66 0x86006814f001e 0x1a74001802d08d5) (w 0x84692841518fa 0x340a7800f07fe 0x147c590869c8057 0x1ccc2fb82930bf2))) (q (q (w 0x1ff2015c00d0056 0x1e7c00183d908ba 0x99a047c00d0062 0x3742015c08f0056) (w 0x18a4470860b0ade 0x2d0c38484d908fe 0x12843c086fb0df2 0x76469280030ffa)) (q (w 0xac13783ff0042 0x23e006814f001e 0x9bc047842704cd 0x340a7800f0056) (w 0x361ad80211a4a 0x398a010c37d1621 0x1204605402b801a 0x20843008818811f)))) (q (q (q (w 0x4662408ae8819b 0x320a5c3ff18f9 0x53e037806d00d6 0xc3c167829b016e) (w 0x56c0b4423f84f6 0x2ffc114805b04cf 0x183430783cd04f6 0x154133426f861e)) (q (w 0x332c0498b6e84cf 0x9ec133893100b6 0xc3c306860f079a 0xa16248802c84cf) (w 0x183c133826f0006 0x15e44574267861e 0xed2137c6170bf2 0x17e4431429383be))) (q (q (w 0x20aa149c293055b 0x21b444e88b306ea 0x227a162cbc50526 0x17e4455435b8dce) (w 0x17721bac8bb06c3 0x348c14c829b1cf2 0x77c43182c30566 0x9ec2fc88211156)) (q (w 0x209456588668567 0xeb42a385f7076b 0x4bc23f834300ea 0x8940ed842b05e2) (w 0xb0c2f580590466 0x2fc57d829b02d2 0x1b620edc27b0816 0xa4c161829b0566))))) (q (q (q (q (w 0x76e5e2827b03b6 0x264404983e102d1 0x24e0a7827b061e 0x343c738853b1769) (w 0xb42048285121a 0x8ce0a782670c52 0x21b4215847f1595 0x2fc14d82c30bd6)) (q (w 0x1bb41fd42938816 0x137443687090586 0xa4c44e84811596 0x76c459882b031e) (w 0x8fc13d830f0126 0x18a41198bc5029e 0xb0c14d41db84ce 0x18a40ed835a8527))) (q (q (w 0x26ba0edc23304ce 0xd0c17b80750132 0x12c46882491cf2 0xc3c05f8afb08a2) (w 0x8cc133862904f6 0xace049814f081e 0x16402a849d05dd 0x8cc13d830f02d2)) (q (w 0x8a424e858c85df 0x1294170422980b2 0x2254455847f031e 0x13942c688231176) (w 0xbdc1148b1b0f1a 0xbbc052814d0176 0x18a411f830f0566 0x103c2f2823304ce)))) (q (q (q (w 0x76e0ed827b029e 0xbdc58d80550451 0x10da159c27b061e 0x6cc1f88373152a) (w 0xb140778943078e 0x3be5e284c906b6 0x63c20f83691035 0x2cac26c84dd0392)) (q (w 0x9bc3a987570dda 0x9be0c784128393 0x208444982c5910a 0x7260e484a5115e) (w 0x7244bf8f2b1405 0xa640f3895d0336 0x10cc16189431e36 0x13d42f2853f01de))) (q (q (w 0x8a402d83c1078a 0x163423f827b05ee 0x53415980bb0f1a 0xbbc05280970122) (w 0x8cc0ed80930636 0x99c314862f029e 0x3c20e4c30f047e 0xd0c0398ab30716)) (q (w 0x179429f80ef0392 0x1e342c683c1078a 0x11b4159822900b6 0x25c05d809105ee) (w 0x9ec18782ef029a 0x8cc0a78629047e 0x24c13381db09ea 0x24e1b6842c8123)))))))) (q (q (q (q (q (q (q (w 0xa6c0b485eb00b2 0x53c048840b017e 0x246187827b04ce 0x7a431183ef0c49) (w 0x3be5e488388177 0x2212078c33d0055 0x5a6437814f8c02 0x72641e82c710cd)) (q (w 0x1eba0edc4b51ad9 0x79e01280270556 0x7a626384c50055 0x30146f88d5b08f5) (w 0x102462487a10bca 0x8ce14b86268453 0x20dc44184d71121 0xc44f423f903e))) (q (q (w 0x99e2fd86011152 0x11d40a8878d1729 0x262c1d584bb081a 0x1bc036802a8533) (w 0x6045b3406b80d6 0x1be240886280db 0x3f2159c41100d5 0x1b6018851b00da)) (q (w 0x3f601581cf1c75 0x21b44218e1710fd 0x243403541cf9176 0x2f605e806a85c3) (w 0x2132177c5f91175 0x2d72178c849143e 0x17cc22a882106d2 0xd9403b4343910a)))) (q (q (q (w 0x2cc44da83070e22 0x2084058818f1862 0x1e1c1ff834305a2 0x3cc44287c30ff6) (w 0x157c2fb88ac80ef 0x208461882fb0c1a 0x3cc03b88af141a 0x208203bc4b1095e)) (q (w 0x32e461f88af187a 0x2f14427888500ee 0x33c048847f0bf2 0x153450c888e80ef) (w 0xd9659988c48687 0x286c17d83430c19 0x1bcc4ba847f1056 0x216467e882b19a2))) (q (q (w 0x2445e280771166 0x17f44124077819e 0xf1e51283439042 0x6240578391083d) (w 0x2b6c5a1864b0482 0x2cc4384870b0cf2 0x212442983ff094e 0x214442a8815109e)) (q (w 0xf1c3d5876f0fc6 0x20545998848815f 0x17f445e43c790aa 0x85c1dc43d9915e) (w 0xd4c56a84e3073e 0x1d9c012816b10ba 0xd0c330818f1666 0x192438383c707b2))))) (q (q (q (q (w 0x2bc379895f0cce 0x30a467840af99fa 0xaa467289cb0422 0x3a5461086db1d52) (w 0x26544ba83d905d2 0x238c4f8890b1686 0x1ba437786f3127e 0x2214250888282d7)) (q (w 0x2f2c0b5841906d2 0x169449085a1015e 0xc6c19c802b07a2 0x54312856f04ba) (w 0x24423f80770c42 0x2b5203bc49f019e 0x2d0c3248241060e 0x225c599870b0e22))) (q (q (w 0xc6c440881d1132 0x33f408887f10ade 0x2244310862505ce 0x129425384a1113a) (w 0x1fcc3bf88930946 0x127c03b87bb1096 0x1de067809108fe 0x7a2057c0cf16c1)) (q (w 0x1894311816b8b46 0x17e444e87f105ce 0x287a10bc0cf1126 0x224c4488aa70d56) (w 0x2bc10b82419102 0x1dc44c847f112a 0x131c01540af819e 0xb9c10bc625186e)))) (q (q (q (w 0x116c2fc889d137e 0x148412c85ef05a2 0x2be0678893015e 0xaa10bc9bf042d) (w 0x26fc10b8339066e 0x213c4808820842f 0x3724154c5f904bb 0x24423f821705cf)) (q (w 0x96416880af00ee 0x17bc168845b019e 0x3a62174c52104b2 0x35621a1c9a512be) (w 0xee635686f71bce 0x106c2a68a9302c1 0x206a1e3c95f0686 0x21221f0c82715d2))) (q (q (w 0x240442a884f0232 0x466048847f07c2 0xf860578077019e 0x22da1f8cae11149) (w 0xfc450f88ab154e 0x1ba44af89f10e0e 0x2a1a1fdc3690832 0x8441a38c910ab6)) (q (w 0x1b0c39087390772 0x13741fe83f71346 0x1ab43838a41154a 0x17e44478bb9078e) (w 0x221c44588851106 0xfec3f787b70ef6 0x2fb4426434799fa 0xd1c42888551092)))))) (q (q (q (q (q (w 0x11fc17483e119fa 0x2bc03b80cf0122 0x23d432083f085d3 0x27c43328c5e87c3) (w 0x88438985bd0486 0x1cec672855b060a 0x38432e8c5e8443 0x18e40df866f0e4e)) (q (w 0x339438b822081c3 0x10641b180ad01c2 0x368c1fe89a311f2 0x3962070caa507ee) (w 0xadc2be8589066a 0x317c67280d11922 0x255c4f8890b1686 0x268c07086e90dde))) (q (q (w 0x368c55283fd07ee 0x3865dc890104fe 0x17e415b8335111d 0x1c2437c8c5f01a2) (w 0x220c13f82c701c2 0x222c442885d1092 0xf843f787b70ef6 0x2bc03b809108fe)) (q (w 0x221a070c0cf05d2 0x22ac45b88a10296 0x38605780cf01c2 0x9642f782d108b5) (w 0x462070c0e10a42 0x38467e80af00ee 0x33f417340af819e 0x38608882150222)))) (q (q (q (w 0x2bc070852308f9 0x33c23f809100ee 0x257c0b0841a80ef 0x2a92057c80f0fae) (w 0xe841fb83d5167e 0xecc1ac86530dc2 0x11c3558da281c3 0x1a045e6863c808f)) (q (w 0x38423180470246 0x203c46280af060a 0x261433f8bc50bf2 0x257c20c8c8311f2) (w 0x11fc03b862f0c52 0x18a437382dd019e 0x2b84447404780ee 0x11c38385f9118a))) (q (q (w 0x1dc3178629178a 0x2212023c0cf08fe 0x2be457870715c2 0x2bc4af89071109) (w 0x18bc3148bc5008e 0x11e067847f00ee 0x218a057c3c11479 0x18a402380e187c6)) (q (w 0x18a410a80cf00ee 0x2252023c0cf00ee 0x226444b82410472 0x2a7c5f683168233) (w 0x48e5e2837506b6 0x2292087c2d1021d 0x1dc31788af04aa 0x4640878123019e))))) (q (q (q (q (w 0x11fc023827f0c86 0x1dc3148bc50c5e 0xc5c4424047819e 0x22ba08cc12b021f) (w 0x11fc08c812383fa 0x1dc3148bc50c5e 0x18a40238dc5019e 0x281c427404780ee)) (q (w 0x18a404880470233 0xaa2023c0cf00ee 0x11c6e48aa1178a 0x18a4048847f178a) (w 0x852023c0cf00ee 0x4ae06780770c52 0x88645b8ae9110d 0xffc1b48c0d032d))) (q (q (w 0x22bc44288ab0af2 0x1c2457042418bf2 0x904462888f0542 0x69c0724241819e) (w 0x241c1ff8a031432 0x396462888f1e56 0x3412090c1210831 0x15e41ff836902aa)) (q (w 0x22bc44288ab02ab 0x349c12080e5094a 0x11fc0eb82d108aa 0x33c03b86290c5e) (w 0x2212023c12b008e 0x22bc41084a5187a 0x2ccc21140e5894a 0x20ac668895f0e0e)))) (q (q (q (w 0x17e4120c8b3118a 0x18bc09580470c52 0x33c23f809100ee 0x11c12080e504ba) (w 0x18a4317809108fe 0x46409580cf00ee 0x33c04880770c52 0x1de300886e808f)) (q (w 0x22ca072c8cd19c5 0x26944f88e7b0ef2 0xd741c986d70daa 0x18e2095c8bb06fa) (w 0x26544698ce506ce 0x1bec2be857b134a 0x61c0c68b350dee 0x22cc5e284010f02))) (q (q (w 0x115c2fa812b1a22 0xb4440787d70f36 0x22ec1be88c507fe 0x22ca095c8a9111e) (w 0xe409282418902 0x22ec095889d024b 0x2f12095c8c5111e 0x8f2121c4030076)) (q (w 0x20ac59987071e56 0x15340654255882a 0x2d0c5188ac51182 0x210c79581451216) (w 0xffc12a83490a42 0x223c42c84150b6a 0x22a404882428197 0x9241c28e9c828b))))))) (q (q (q (q (q (q (w 0x90e161899b0122 0x90c290845b12b9 0x34fc0154145828a 0x12ec25f84410d32) (w 0x3cac48883928487 0xa740cd888f082a 0x36bc0a6837319ea 0xf41ff824308ee)) (q (w 0xb344ae8417111e 0x51420685b50a42 0x22cc20a885908fe 0x126460341458902) (w 0x2e42121cc2d0c5e 0x103c03542498662 0xaa6150888e84ab 0xb7632b8c4716bd))) (q (q (w 0x280c46380390481 0xa0c03542e7882a 0xc5e6778b3285d3 0x1aa1acc5210219) (w 0x119468d427d84fa 0xdd61f781d886b7 0x18a431286231dd6 0xe4e001849c870b)) (q (w 0x30606082c10535 0xe863058bef0c19 0x22aa1d9c18103b1 0x2da401543d59c2e) (w 0x34b21f0c7f10fda 0x71430643f18d96 0x2d1455341c58c1e 0xc5e0c7831687f7)))) (q (q (q (w 0xc7c19082ff1a31 0xc7e2fc884285ff 0x180441843219072 0x11c2e783188803) (w 0x16424c83c5065e 0x16a197c62f02ba 0x18340ae832f07b6 0x20ba197c62f0c16)) (q (w 0x22aa1edc8451626 0x21e2201c8a1096a 0x244207cca713ca 0xcbc2b587950abe) (w 0x104e1d285c48823 0x104a20fc55f081d 0x15ac3a8879508fe 0x1046197855f0822))) (q (q (w 0x83e207820f0de1 0x83a209cb971241 0xce4207420f8302 0x1e54317820f0c4a) (w 0x1e641c785990056 0x104c197856b0abe 0x24ca107c62f0822 0xe3e01581d90b32)) (q (w 0x104631181810c41 0x157c1078047081d 0xcbc2b587510f2a 0xe9466b88b2841f) (w 0x157c2b58795074b 0x32e405d4413865e 0x93c0ec8273008e 0x44431186210822))))) (q (q (q (q (w 0x1d4410785c90826 0x83e197856b0c5e 0x157c127c003081d 0x18bc1078c07065e) (w 0xe261c4886c8827 0x83c60384130ba9 0x1aa107c32f0c5e 0x69404740a38146)) (q (w 0x93e1278d90811f 0x236a11fc23f1099 0x103a121c62f0486 0x2ec1c784110b1e) (w 0x18bc1218d1f065f 0x116c107851d0a46 0x148c169862f0be6 0x158401c4413841e))) (q (q (w 0x108e107851d0c5e 0x23d423f8b0f081d 0x111630088aa8883 0x53c22284410109) (w 0x110443b408596c6 0x214438887310de 0x83c28e85230c5e 0x386c41d40858846)) (q (w 0xda428e852310a2 0xd1441b414f841e 0x359c0a78a1f05e2 0xda420c86e913e2) (w 0x11fc107851d0a46 0x53e3178085180e 0xf1c055868d05b9 0x6940d08c29051e)))) (q (q (q (w 0x320c2ae40ab86d6 0x2bac5a684fb0a5a 0x242c348891712da 0xdac05586a50d4e) (w 0x217444381bd068a 0x1dec42488330fde 0x148c2da814f0f6e 0x108c20980ff0a3a)) (q (w 0x214603847f041e 0xdf454a40858c5e 0x225442f8d4f037a 0x2144488881106a) (w 0x216107851d0a46 0x2ae393865d143d 0x53e42780ef10e9 0x29840d0c4011071))) (q (q (w 0x21412180ab06fa 0x2ae10785230846 0xa3e42d860110c5 0x21412184230156) (w 0x2ac22288768157 0x90c107851d0846 0x3e445040ab810a 0x21cc4268861106e)) (q (w 0x83c28e85230156 0x90c0b480850486 0x1f22042c423010a 0x1d3c356854d1352) (w 0x6940de8329165a 0x20cc42e8887111e 0xe4427740ab9092 0x6f453081a518da)))))) (q (q (q (q (q (w 0x245c34886ad134a 0x148c19080f98d62 0xb760888423041e 0x20bc1ed8b0715d5) (w 0x21408880ab05ba 0x18bc10785230a3a 0x46435689a9134a 0xb7604281110846)) (q (w 0x20e208cc4230231 0x148c19489050bf2 0x38d2178c423041e 0xbc40e782431e56) (w 0x148c28e80850222 0x23fc06a41cf841e 0x18bc603824308fe 0x83c291882f034a))) (q (q (w 0x2ac0e7886d04ea 0x18bc10785230a3a 0x21408882dd0232 0x147421183608157) (w 0x44405588bb041e 0x216107851d010a 0x2ae45484411175 0x385c07c8ca31099)) (q (w 0x218441b88a110e6 0xd7c21641199106 0x127c49d810b0856 0x18bc57b85f3010a) (w 0x36439e41cf88ae 0x38b446d40d9820e 0x6f407c8b2c85bb 0x218c45588b3109e)))) (q (q (q (w 0x2cb471a42f19072 0xda418f81bd01f2 0xf8c503820f0a46 0x148c28e842305e2) (w 0x108c17882ef041e 0xbbe10785230a3a 0x340218fc4411019 0x6942778713178a)) (q (w 0x20e4455884f06d2 0x6941734321913e 0x17e442c88431e56 0x83c28e85230642) (w 0xaea173c4150846 0xb9c61f83218bf2 0x148c20a862f05de 0x135c4104345841e))) (q (q (w 0x148c1a28839109e 0xb9c61f8423041e 0x37b2173c62f05de 0x241c37489f10bf6) (w 0x2f1405582ef8902 0x83c28e862f15ee 0x2ae17380910846 0x1b5c03289a50ee1)) (q (w 0x20ac7198ad10586 0x105445488431176 0xd145e282ee868b 0x108c107851d0a46) (w 0xbbe05582e70122 0xb9c0488423178d 0x20ac1f9886c868b 0x18bc1a288431176))))) (q (q (q (q (w 0xda4107851d0a46 0xb9c04882a70156 0x9e44a7846e868b 0x2ac17783450586) (w 0xb9c107851d0a46 0xb9c04881e5082a 0x2ae211810f0846 0x2122087c42302d1)) (q (w 0x206c087837f011e 0x108c44285231066 0x5fc679408f841e 0xb2413f8335056e) (w 0x128404281e5802a 0x2214291862f06fe 0x83c08888830846 0xe3c70a809a85cf))) (q (q (w 0xe841e285d90b2e 0x9e4003860904e6 0x444211820f0a46 0x18bc6aa8c39059e) (w 0x23c17380768137 0x1de0558423110a 0x108c317809b065d 0x23e0558111082a)) (q (w 0x21424f89f7081d 0x1cfc1d0409b8846 0x108c31782e78c1a 0x1054211808f083e) (w 0x248419c838e811f 0x794042849f0b96 0x148c317808f06fe 0x23e0558111041e)))) (q (q (q (w 0x127c311856f08cd 0x17cc1698015066a 0x18bc1bf845b047e 0x1054107851d0a46) (w 0x23c03b80ab0222 0x26b418f823e83cb 0x1474291849f08b6 0x44420a8423041e)) (q (w 0x18bc0f2808f00ee 0x248407840778156 0x18bc00380770b96 0x79419780ab041e) (w 0x108c31780ab0222 0x3374133887280ef 0x14741858423019a 0x6842118169041e))) (q (q (w 0xa3c10784230a46 0x1dc2118b730846 0x26e04d88ba811f 0x225418580850806) (w 0x108c107851d011e 0x444190408f80ee 0x16a401a867b15da 0x225442f881d1c6e)) (q (w 0x90c4408893106a 0x83c28e8523011e 0x2dca047c0770846 0x23c04880770846) (w 0x3363178ca28157 0x23c3178ca30155 0x5c42018084811f 0x23c2118523007e))))))))) (q (q (q (q (q (q (q (q (w 0x1dc107851d112a 0x23c20381ce8157 0x5c4055809a8343 0x23c291803f0342) (w 0x83c28e88950486 0x19743c0409b80ee 0x2ae1be8a610e4e 0x227442580f901a9)) (q (w 0x2ac448811115ee 0x2204449883510be 0x108c10785230c5e 0x2ae04d808f00ee) (w 0x6840b884a10109 0x83c291803f011e 0x1c844d4814f0156 0x6840b882430846))) (q (q (w 0x83c291803f011e 0x12d417840d58156 0x279c2b788e103ea 0x108c317811901aa) (w 0x127c28e82430136 0x23c0d08171010a 0x2ac1078523007e 0x108c055824302d2)) (q (w 0xdf454a8a1e810b 0x318c24f8b34811f 0xdf4208833d0ade 0x287c24f89f68137) (w 0x1a7c4f88bd1081e 0x22ac427889f01de 0x147429180cd0c02 0x2d8c0878423041e)))) (q (q (q (w 0x21c2055c0770846 0x33631780771946 0x157c5de8b750731 0x21e42b7868b0daa) (w 0x12d40ed8b3713fa 0x36206ac03506fa 0x26a43338291196e 0x23c37b86ff134a)) (q (w 0xf44250818f0f02 0x26c46d838f05f6 0x211c40880d503ea 0x2f7440c8035019a) (w 0x21d443b887110e6 0x2ac3f587771062 0x1474291862f021e 0x21403b8423041e))) (q (q (w 0x8ec2a385828137 0xf142ec82730496 0x28d41d080591252 0x2cd437b856f134a) (w 0x12843c081a506fa 0x224c41a88951122 0x301c121884b1102 0x148c317809b06fe)) (q (w 0x1dc211820f0a3a 0x90c10a409b810a 0x26c08880770846 0x114416e83148157) (w 0x108c107851d16e6 0x21404d8c3f00ee 0x25fa055c0ab0c5e 0x2ac4d684511542))))) (q (q (q (q (w 0x18bc04d84330222 0x1de04280770846 0x2d440c086bb03b1 0x211a042c4e50a12) (w 0x21d4438881919a2 0x2ae31482168137 0x33444af87070361 0x209445688530902)) (q (w 0x2cca066c0771dfa 0x90444e40d593b2 0x16842d1802a81b3 0x43e2408a1881f3) (w 0x3952088c3291979 0x34b441e41198c52 0x26409c414f9112 0x95c33982f90626))) (q (q (w 0xfbc77585ad1646 0x9fc19a80150c46 0x221418d80208133 0xe340fb889f070a) (w 0x24bc41c40218f16 0x12841a383b48273 0x1dc1d286290902 0x219c207809110a6)) (q (w 0xdc444241698bfa 0x1dc45583d91126 0x1dc01041a18bfa 0x4e443188ab0c52) (w 0x218c1ec88ab0ae2 0xe9403b86290132 0x103c04885fd109e 0x1c2407b40218342)))) (q (q (q (w 0x228c444828d0942 0x20f43c5838d104a 0x1dc1ec862908b2 0x24442983a5115a) (w 0x33f406640f7881e 0x22b404881691146 0x26443380f7112e 0x22d403b840f0c52)) (q (w 0x116441e8021074a 0x219c048885307b2 0x1dc20786290132 0x8601083a5116a) (w 0x9ac2a782011649 0x2444278885019b 0xc0427040f79072 0x2c19c802a8273))) (q (q (w 0x2e8a005c625137a 0xb4428c81f70366 0x218c07b82590a42 0x1dc1ec88ad113e) (w 0x187c19a849f0156 0xcdc19c802b07d6 0xe9431480210016 0xd6c77f4169881e)) (q (w 0x2b120d0c8a3104a 0xbec306854d18ea 0x20f413581a5197a 0x2fcc63e88970f16) (w 0x219c45181a11112 0xcd40b485fd10a6 0x1dc1ec80910636 0xe9431480210156)))))) (q (q (q (q (q (w 0xb4412c4169881e 0x1a8c09b860e8343 0xfec39d847f034a 0x22240d0883d029e) (w 0x24442986230ade 0xf642fe80ab1146 0x18a4010816900ee 0x1e0a09bc40f074a)) (q (w 0x84005849f00ee 0x17f41d281370c52 0x2fcc09c414f881e 0x53c0eb82590392) (w 0x228c09b88251dfa 0x127c05580770bfa 0xe9431480210016 0xffc4424137881e))) (q (q (w 0x218c410818f0272 0x227c07b87690342 0x127c0b48137115a 0x841ec80ab0016) (w 0x103c1d280770c52 0x13444fc84b88017 0xa0c4868bfb1756 0x1ac2048003026a)) (q (w 0x3644067828508a2 0x244758800b0006 0x36440678409050a 0x339a010c00b0006) (w 0x210c462854f034a 0x20f207bca130bee 0x3de50980f712b6 0x228c45a84271111)))) (q (q (q (w 0x349c09585f7117a 0x31ac07b804b05a2 0x32641ae8d53014a 0x33c20480770852) (w 0x364414280911426 0xac207bc00b0006 0x4de24f8475180a 0x33c07b84570041)) (q (w 0x2e00580031b22 0x10145db80730b21 0x20c4210886e8043 0x21e4438881910f6) (w 0x3de0ef887280e7 0x53e4218be5111d 0x2e7a0b4c2c71a4d 0x6c64e98a050456))) (q (q (w 0x72629082c7007a 0x1bd20e7cdaf08ed 0x3ae206845501d6 0x76e22b82d11a4d) (w 0x6c20f2c3ed10c1 0xaba0d8c521058e 0x5d401541f5818a 0xe4075800b0532)) (q (w 0x83e0c0879c8403 0x81c49a828100d9 0x233c1c38c010302 0x16ac018406d88aa) (w 0x1b42f082068063 0x233c1c380310302 0x95416484551802 0x23146eb8e008063))))) (q (q (q (q (w 0x2a036c25508aa 0x29da036c06d09ca 0x1b603680030156 0x3f20c0c4570be5) (w 0x2d440428411066e 0x3f6272859b0a12 0x29dc0058509066a 0x18a40d0800300da)) (q (w 0x38040168122840f 0x3442016c207118a 0x242c2fc88af1246 0x48e0d2828b0d4a) (w 0x30e64c80c315fd 0x85622b800b0922 0x231409182fb04c6 0x22640ed883f08ae))) (q (q (w 0x88c0b84123840e 0x76c00d803f115e 0x6e42a806d114a 0xb400d84150245) (w 0x183c24d89308037 0x1db43a8860a805b 0x5c2036c02d0622 0x22ba091c03f02c6)) (q (w 0x6c29341718006 0x81c3148cfa840f 0x81e22b85f9118a 0x115c2fc87ad1189) (w 0x2e40074207840e 0x115c10388af1932 0x253c0a98d7a801f 0x3b607682c9007e)))) (q (q (q (w 0x7f400d862908e1 0x6c0078039115e 0x115423488a482a7 0x226401c88af02a6) (w 0x6c45b888b001e 0x12840b88d6e801f 0x31fc035401b8866 0x5c63de806a82a7)) (q (w 0x35e20fec00f104d 0x27403542078902 0x85e140806a813b 0x1aa111c40b00d5) (w 0x4d40354097812e 0x2de05b806a826b 0x1aa05cc0b900d5 0x4a4035412f825e))) (q (q (w 0x1ae05f806a8253 0x92205fc59b01f5 0xd5c0c240fb84fe 0x30613c80c0830b) (w 0x40a11dc4090739 0xa8c06441038006 0x26600180988193 0x4aa076c03101d9)) (q (w 0x39f40df412b80ee 0x21e043841a837f 0x2b1211fc2230bc9 0x504027865f05be) (w 0x1952027c26b148e 0x15642dc8a470282 0x300c43941418ab6 0x21fa120c49f0956))))))) (q (q (q (q (q (q (w 0x68c61a42438bf2 0xea401041a38ab6 0x867438f4100ae 0x15bc01b8963033d) (w 0x1df415385451862 0x5d412f85e502a6 0x1ecc40881a50a42 0x21fc1b487770fd6)) (q (w 0x139443783ff0006 0xbec42384150072 0xb541b4861109de 0x21bc1b48ae710de) (w 0x92e511886e8493 0x92c2a6836f0041 0x21d416a84150b6a 0x193c124424b88fe))) (q (q (w 0x15642ad8249982e 0x95e23f87770fd6 0x1ddc3f5848b0491 0x95c61a81a708fe) (w 0x92c43e884710de 0x1ce453a41a790ea 0xda42ad8269047a 0x22e045887e8493)) (q (w 0x21bc0b783691429 0x34446028e2882df 0x92e01c84570922 0x21c212bc87f178e) (w 0x60443788730296 0x21ec12b862919fa 0x52e125887505a2 0x211a0c0c4570be9)))) (q (q (q (w 0x149c1a480ed1c56 0x1dc43783690296 0x120447b425790e2 0x21cc22a825684c7) (w 0x21d4438887704c6 0x1dc43d886f0072 0x2064137887084af 0x1dc43d82570902)) (q (w 0xe443a887110de 0x12c07b881884af 0x216c1bd824b01ef 0x21ba125c25710ee) (w 0xf0a133c877084e 0x37cc3898373127e 0x3c6c1ae881109de 0x21cc02584511892))) (q (q (w 0x1024248824b04ce 0x21ec2bc824310ea 0x1dc43f825710ee 0x92e1ae83148487) (w 0x76016801d14c9 0x115c439821b1031 0x149c31485ef1812 0x95c43b887b10de)) (q (w 0x20c4121800310ea 0xf5c311426780ee 0x245c35a82350ade 0xdf421d86fb0dfe) (w 0x206443b88731b82 0x99c437885b0296 0x99c12b804b0486 0x52e03b82430c52))))) (q (q (q (q (w 0xb211ac62d1971 0x188c139c31b0e32 0x1bfc2b788790c92 0x12843c08b370dba) (w 0x17cc40c845110e6 0xb1c00188750f16 0x18a411a887b10de 0x95c12182670296)) (q (w 0x1aac3c0414b90ee 0x90e629830c846b 0x8e2076c45501d9 0x13940a94257842e) (w 0xa0632f82de84cf 0x13840898581030e 0x12ac25b8437032e 0xa02089c9f107fe))) (q (q (w 0x268c12685c30b02 0x12c4195428187fe 0xf3c10088188507 0xa0452c857f031e) (w 0x1ce408988730506 0x1c6c4d287171656 0x21bc1ff81a70e26 0x1dc001887b10fe)) (q (w 0x1204245848d10ea 0x1ddc3f587b3082a 0x63c25b8b2e8227 0x76c025881910e6) (w 0x69e25783ff0296 0x216c01884b710e5 0x1cdc40c895702ca 0x12bc0a583cf1296)))) (q (q (q (w 0x69c0b2c8310afe 0x21d417d80c2834f 0xa9c2fc8d93069a 0x21c422b861308fe) (w 0xe4421e40c38226 0x204406881e309de 0x13840c18b15023a 0xb24018824110e6)) (q (w 0x115c418803f0186 0x44c438814b03b6 0x2cf41ae8c4c8187 0x127c25588731892) (w 0x30c40c818f09c2 0x2cac32482831346 0x1c5c3478b570df2 0x1ecc39d87410e86))) (q (q (w 0xffc23f87770fd6 0x30e0898871034e 0x294c10c82890611 0x1a54324810913d6) (w 0xd4135818f0cce 0x1c441418280823b 0x1ecc4188ac5023a 0x4761ff87770fd6)) (q (w 0x23cc2fb817510f1 0x21cc0ef885b058e 0xf408e85210096 0x69c2da814b1032) (w 0x476061811310e2 0xcb40c382fb06a1 0x1c4432482810c22 0x11fc3bb87eb0f66)))))) (q (q (q (q (q (w 0x2b142a6826b034e 0x76c06183ff1062 0x52c0898871023a 0x1fac3d98280823b) (w 0x30c08e82830eee 0x44c43883ff034e 0xbec10a8bc68187 0x30e061886e823b)) (q (w 0x2144a58ab10201 0x16d42f785211062 0x183c66d88730942 0x18a4437847f0c16) (w 0x44c438800310ea 0xb1c12c41018296 0x216c5a18ac51062 0x63c27081390e16))) (q (q (w 0x115c40c83ff0296 0x21cc250886f0202 0x182c307854d19b6 0x11fc00188750c52) (w 0xd3a080c11310e2 0x9f41538847185e 0x2c27285e5042e 0x5240a388750812)) (q (w 0x21c40a584850286 0x76c07b41438226 0x20c207bc87f0296 0x216c15380f7161a) (w 0x3a1c10b82fb108e 0xef41d8847f0c22 0x102400584e50bca 0x50c061848310ea)))) (q (q (q (w 0x21c40a5810110fe 0x8a443941478226 0x52c272847f03be 0x181410a88190016) (w 0x44c4388973028e 0x50c061848310ea 0x216a0a3c10110fe 0x2c27281471a8a)) (q (w 0x30c24188750812 0x52c080887f0286 0x21ea061c11310e2 0x30e061810180ee) (w 0x47c58a80e90321 0x115c062803f0236 0x2812074c2c303b6 0x1ec42908d2912f6))) (q (q (w 0x9e414d8da50462 0xb0c074803d14d2 0x1b12074c06b0296 0x77c63081a70012) (w 0x13d43bb87b3054e 0x21fc42d83ff0296 0x21bc534887b0013 0x206431480e90296)) (q (w 0xc11788748227 0x21cc07b80c30237 0x44c4188c5108a2 0x52c40c80e910b6) (w 0x21cc08d80088227 0x17cc12c84511062 0x29a443d886f0226 0x3a442d80c30296))))) (q (q (q (q (w 0x8bc04540099032 0x19a4323408b83be 0x19e43478649020e 0xd459987090e22) (w 0x20c4061826b10de 0x216c0808819031e 0x2600482cd01d2 0x3a400481db0245)) (q (w 0x47408840098296 0x9ac00488471022 0x76c418807710f6 0x3f2074c85b0296) (w 0x18a406688791caa 0x1dc43d80e910fe 0x76c4188009108e 0x146a074c86f0296))) (q (q (w 0x6cc2b7854d1962 0x2d0c08a83cf14ea 0x1394384870b0d1e 0xffc2558e1109b2) (w 0x52c135862910fe 0x21ec43988310186 0x2f740188c6510de 0x52c0ed80e90592)) (q (w 0x27ac43740e98012 0x3a440c807710f6 0x2ccc43741018d2a 0x21ec07488190186) (w 0x20c4080871100ee 0x216a080c0091022 0x96431480f70362 0xf4080814b0012)))) (q (q (q (w 0x21cc045885b058e 0x3a440c80c30096 0x1c1c07140098202 0x1064001895f10fe) (w 0xffc63e836910ea 0x21c4061887310de 0x3a603b887b0012 0x1d641b986eb0369)) (q (w 0x17e443a80eb0532 0x21bc22184e506d2 0x21ec00488710186 0x21fc1ac828700ee) (w 0x52c22a85ef0c52 0x190407140eb81d2 0x21bc1ff862910fe 0x211c1a4875b10e6))) (q (q (w 0x2443880c301d6 0x7ea075c07710f6 0xd4c4188261164e 0x1c44357864918c2) (w 0x21bc01e8b330e12 0x18a443f82a7031e 0x1dc43d80c30be2 0x3de07588190546)) (q (w 0x20c41668c33108d 0x2443882a718c2 0x192438486ed0546 0x30c4378b330e22) (w 0x40603b887b1032 0x26c0028e5500e5 0x1bb408080030c52 0x30c4378b330e12)))))))) (q (q (q (q (q (w 0x52c07b807710f6 0x1ce00480eb1032 0x30c039808b10e5 0x3032039c0eb1032) (w 0x21c443783690186 0x1604027408b8012 0xca4362873b1a5a 0x1fac3d981650116)) (q (w 0x92429088310eee 0x21c403b887b0186 0x52c039886f0012 0x153c08c887880e7) (w 0x21d463e810f10e6 0x21c4039887f0006 0x1dc43d83ff0012 0x21ca039c14b10de))) (q (q (w 0x308c07188190062 0x1bbc4af89950e0e 0x52c1b483ff0832 0x216c00488710186) (w 0x22e03b887b00e6 0x21e204dce550109 0x52c314809b02de 0x21ec00488710186)) (q (w 0x22c418400980ee 0x26437800910fe 0x24045c4170391 0x1cc42d80e90062) (w 0x161c64f40098296 0x22039c57b0b6e 0x2c404340c389aa 0x12fc25d802a810f)))) (q (q (q (w 0x275c164831481c7 0x13e2074c4510bea 0x2872075c4ff048e 0x270a07bc4e50446) (w 0x17ec00441018a42 0x44e5c088de821f 0x25e2f280970f69 0x196208ac0770a4d)) (q (w 0x2adc049411b8afa 0x188c19b81e88127 0x9e4149411d8c42 0x51e59080ce8287) (w 0xaa099c133121d 0x11b423b847b07ce 0x9f458041338266 0xd94447414989ca))) (q (q (w 0x5961f3854a8297 0x2fec0158d8908e5 0xb8409a80fb08f6 0x8320b7c409143a) (w 0x90c02c8bad1756 0xc602836d1bbe 0x7d20c1c40904ce 0x47e1678457023e)) (q (w 0x346a0d3c2fd1979 0x22bc452886907a6 0x24408741b583fa 0x7d6035829a83c7) (w 0x25ea100c3eb11c1 0x28142f082b50456 0x274c08081cb058e 0x22a45e281388203))))) (q (q (q (q (w 0x8561648180841b 0x308c59980a514d5 0x19f44a48b2b0212 0x86601a818f07fe) (w 0x8a64428a851041 0x83e470820f11bd 0x23ca118c2190e81 0x4060808a0504a2)) (q (w 0x15142a483e90759 0x90e11385468483 0x25e1618279012d 0x344224849f15c1) (w 0xdb421680a5020a 0x1b7c4ca86670e16 0x1dc46283ff0732 0x1144447803506e6))) (q (q (w 0x416421882b080e 0x2cf4225817f0125 0x2c12049c40708a2 0x24e049810508fe) (w 0x1b7c052866713b5 0xd741e483970f42 0x4161b9888f1056 0xd408284991891)) (q (w 0x24c421882b111e 0x5fc55b8424820b 0x24c0828b3d0896 0x3a2049c40708a2) (w 0x2a074c093022a 0x3a4082c21711f6 0x412074c093080e 0x28da049c093080e)))) (q (q (q (w 0x3441cb86df0cce 0x3a41ae8093061a 0x223c415803506e6 0x278c46240939086) (w 0x19e4384807701d3 0x34424f818f146e 0x101c049844b167a 0x223c415803508a2)) (q (w 0xf7431d40939086 0x34b40468245033a 0x59c32389eb18c2 0x68c0c48a370212) (w 0x199c34a86490e76 0x1b7c5ab89a512be 0x3cac4a58c230dae 0x1e6c3eb88c507fe))) (w 0x22744478035101e 0x210c03b882b031e 0x938126 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2089179),(2,1153058409308135593),(3,1153061708514123951),(4,16711630906),(5,2040042),(6,136903023509662),(7,136905305038960),(8,1062978720179380399),(10,1153061707239088311),(13,131948912304215),(14,140753260683445),(15,140203907670206),(16,594282554151300422044076163253),(21,13825851550),(22,140753260683452),(23,1058466323251028141),(24,1121523315238166681),(25,9408897950512796254391),(27,145138219417609),(28,136904634491092),(29,628948803669737849247849496663),(30,1245321),(31,1376393),(35,1121517817478733993),(36,1044962122310475815),(37,136903627808937),(38,140203773485255),(39,4103772696736221081208016115429644737060061188),(40,17181794485),(41,267919925828286292564210884132610034374600720658776068),(45,13691617436),(49,3813566278610727844145420400216484857193218052),(50,569516497928940579173858312344),(51,968374537346662553),(52,1148520721666203814),(53,14295670933),(54,140753260683451),(55,981884780566716470),(57,479136350221739186560270241780754819366916),(59,2040049),(60,124259244089522),(65,77077839584549566758142111),(66,9445881512852390068410),(67,3394583744670089814024),(68,1391674411291320345),(69,9187518998431061581976),(71,463922444504735782),(72,16711639221),(73,9372067503960442994814),(74,981884782848499766),(75,1121520564311597224),(76,77380661375806427918459063),(77,1153061708111863994),(78,1728663),(79,4169459613247117647913),(80,4169459615995024244768),(81,945853788618670228),(85,1148554809681043643),(86,210470662604424519479910858758),(87,121510666264775),(90,10182836931263069331474),(91,12147957909),(92,14295441557),(93,1153061706232447158),(94,14295474325),(95,1148547663124029642),(96,846777347407585433),(97,1144051207033487528),(100,1396255526421454886),(101,5152348603290487157271713167351860),(102,508965586664333353),(103,136903896236219),(105,1950076232515371016),(106,1535789601514922009),(107,10330559516384881221640),(108,1144034166347645021),(112,139652607950902),(113,122610245099694),(114,70126220825224439517225110),(115,76773652554078470976553047),(116,106394844153009997936664608),(117,196819494158383),(118,9187446939187756204185),(119,11364176226488867577909),(120,1148531167496429742),(121,981884782848458815),(123,1058472920320794807),(124,140203773485214),(125,1058448729051619482),(126,77380661353286779440382120),(128,616566683673625937532752830600),(129,75264192546667947235811454),(134,1121523864993865881),(135,16711630975),(136,4685743240939995267108),(137,77380661416314626785337417),(138,136904835907752),(140,1148554809949610199),(141,118478899786350502980222982),(142,1153061708313059515),(143,1121513417351569544),(144,227806659853998146953347956776),(145,9187437915495692828825),(146,42208039755679491655242749079133528137),(147,70126183868684796863742088),(148,12550643867),(149,628948804075710327460532830261),(151,12550660251),(152,15237474523479364001817),(153,66499000698568177784078490),(154,14698373275),(155,66499000712091070824120415),(156,3468379743009133297689),(159,89470251041299820634734616),(160,435580207255859055680065020219140910137348),(161,1121499673590669460),(162,42208039758141769104733556204899049524),(163,1121520566727565490),(164,1058472920723677365),(165,12987651874146728247321),(166,116558635663509),(167,13577947644923015471212),(169,15168397495),(170,38387564200846479514476584),(172,34155548987872790434054184),(176,1032469801194075023383621402630),(177,9187446939737377677448),(178,8781708649257959547050),(180,1121523315305275561),(181,1148549312391405783),(182,136905372393641),(183,8670960626972329730231),(184,15168348341),(186,1121525515335098537),(187,4058747597217511841828),(192,1121523864859771033),(193,5050914273863417231478011551236279),(194,9372067518258322505909),(197,1585317651738239001),(200,10805821596),(201,10805821592),(203,15495837041198489124944),(204,1878024136908111907),(207,571695480213794361871858718149395248889860),(208,1153058409308037273),(209,13134590733973237112873),(211,279255616047153188),(212,1541591888941272553707278082113540),(214,11544101029),(215,12080971941),(216,9187518980838674210952),(218,75264487690068425435906110),(219,119859250716762),(221,1058467972921335995),(223,3991987215282222468387090580906244691193888772),(226,1153041365602893980),(228,9187518980838674210968),(230,14499483149046451929092),(231,616561243064661787781151375542),(232,126455515512999),(233,162739801882641),(234,126456052433063),(236,122609909481630),(237,1121523315103834265),(239,69824827285529),(241,16711590015),(242,117659958763574),(243,20805238791),(244,140202699579566),(245,22012264465),(246,10920936392637465042952),(247,12544930000984536023060),(248,70126183868684796863512613),(249,126037305920902461437681737),(250,959370087072440498),(251,8043744286523381202967),(254,136905304703000),(256,1148554810150740167),(258,9408686257138100986029),(259,1585318751988523039),(262,628939434309916138023669727257),(263,77078208550965587411222734),(264,1612350795918270511),(266,1121523864859762841),(267,1499315),(268,129665153412462428310282265),(269,34155954843267858098888729),(271,140203907522747),(272,8855473039376281993301),(273,1745107),(276,12987489696180758888538),(279,414381199336071193),(280,111531266118242990689689625),(281,631421359829732681397136998572),(282,1589827299418234953),(284,9187537021625664159913),(285,8080646798915841458328),(286,229254349103172),(287,15168348338),(288,8707921672962785771690),(289,8781713157803979808941),(292,508957341132595245),(293,616563660768709048949789622341),(294,500914421684320078174888386807470143619076),(295,1917114),(298,1761491),(299,1121525515335164073),(302,65893098681462652041642069),(303,127558852763859),(305,4169428081453596057673),(310,812112847091835652280317968417),(311,508957341132595225),(312,1481740908361343049),(313,11807069257885631897625),(314,139650460467254),(315,131953275027624),(318,1482931),(320,500916747894159930588620979741667388080132),(326,15532622428658716827673),(331,71939794188730202729169068),(336,15533302540925483425845),(339,139650460467263),(340,1896155095327817781),(342,119858982281270),(345,1794259),(349,9371900851532776800382),(354,8043289373478832742425),(367,14315182367881767813124),(370,9445818463006825767088),(371,9445795935112345895092),(372,1532083),(373,1531274456545337369),(383,34155143060413530721271812),(385,1387141124380139545),(390,1121522765482598550),(394,616563660768709048950863593624),(395,4169378531960412405785),(415,9408663734191960432790),(417,1032474637155720488923407974406),(428,1121523315238051993),(434,106394844153009997802446873),(435,1477242805352472646),(438,1671365),(439,1736901),(442,131406606549150),(448,170431214968879),(449,616563660731806536558806491285),(452,96723437352929376758595638),(453,15436726471),(457,1148539415243096220),(458,12101455968956655894536),(463,1441214006856900640),(464,1153051261610393804),(465,21475328017),(471,9187514494833447592089),(473,122609909481663),(475,1720444884227842110),(476,8437737439180154530426156308627460),(477,23891517517),(479,4169356006265224241177),(485,265742618141655060),(490,93700237504241868183363625),(495,4169428082002411986969),(496,1153061708111732919),(504,911220591096685411778110668841),(508,8456454161),(520,140754603065503),(523,1040449723704975529),(526,4685981941616857128985),(528,4169446092552630771737),(531,572019281995948105),(536,479170744320658572996355378490973293166596),(540,1071985919098577069),(543,7859159751647963676825),(556,77380660803777245485637673),(579,1531273906789916740),(601,1540287703517159503),(604,8633932013241554550938),(614,9408807852129016660127),(617,578493317627761946534930953163900851453958),(618,139650057699387),(619,382846104058011673),(621,4685981958108659228713),(638,28253716516),(644,1153061708111863998),(664,102266125508775),(709,2555858464789129534723152861593606),(710,129757137559733),(718,1076489519061254295),(739,140752186966229),(772,72846525383869030970310809),(793,14351864145614343290884),(796,14499483139698522718212),(799,195720317820963),(803,1333127614860410888),(804,3547457),(808,3252489),(809,14315015698961427202052),(810,1582216129875072045039775274549252),(811,14610163604140780027908),(814,3514711),(815,14351918195407746891782),(817,14610172612439680614406),(819,3547417),(822,3252501),(825,1148521271623344298),(828,3449113),(833,3186987),(839,3449129),(840,3481897),(842,3547433),(843,1080992565644075062),(849,3449141),(853,2892119),(855,3449143),(858,3547447),(859,6912925703),(862,569483248557709473859642834972),(873,17181671533),(886,3449173),(892,3449175),(897,391845606865444884),(907,3449189),(913,1896075923175432265),(920,186923084324937),(927,112712626946228),(932,195720317870121),(933,6937317024745032777343607339614249),(934,126456656363687),(935,3984960624771434192937),(936,14832804012),(938,124258908299445),(943,279256165937184806),(950,130307900022971),(954,1148548761762881719),(960,1540287703517159497),(964,3800299527601094262825),(965,1153058408100077721),(966,15906726044),(970,14832853164),(976,1121517267924459668),(982,140204444549336),(986,828761849185239188),(1004,8043600154838470156311),(1006,140753260732629),(1010,188572553052192),(1012,4169428083102863499337),(1014,1153061708111470767),(1020,3800452665381587591190),(1128,1121514519010992287),(1129,14462598659850004201478),(1135,140204444598462),(1136,140204444598494),(1137,3383607),(1143,4058770141606545367113),(1145,594281345077744705445953872008),(1146,3800452668132514504777),(1147,4169428082003351871561),(1148,1531274456545533971),(1149,129208120131762),(1153,28413151353713248679927833),(1154,1396172513494884393),(1155,186923151433801),(1156,1396163717401862169),(1164,2941239),(1165,105015844110507),(1166,6936804533563573993620),(1168,140203907596495),(1169,23892369444),(1172,17181548747),(1176,140753260478620),(1182,195718774595620),(1183,3383655),(1185,1121496924677259414),(1188,3514697),(1189,508958439838654489),(1192,1612349146651025481),(1194,3023129),(1195,3383679),(1196,2924853),(1199,3416405),(1202,13691756725),(1203,968391031161823382),(1204,2924885),(1205,382846104058011668),(1210,3547445),(1215,9372067505057135509588),(1217,119858848063540),(1219,1153058408234655928),(1220,1153061708514517182),(1223,1058472920119468213),(1224,104466155479194),(1225,1153058408301502617),(1226,3481929),(1227,414377899861647401),(1228,1144036913717887150),(1232,2548009),(1233,2292105426830165765949484571869188),(1234,3416421),(1236,3416373),(1240,1535789601649295433),(1241,22885007428),(1248,1148521271623344282),(1250,1612358493171146790),(1255,175925820301343),(1260,2892117),(1262,71939794188723605458084010),(1267,1612349146651091017),(1269,10920981438528873594905),(1272,3383639),(1279,140752119775435),(1281,50583239688228),(1284,819753549076562071),(1291,188025011888150),(1292,59379802611785),(1294,124258908332215),(1295,1540287703718486089),(1299,1148544913472209071),(1303,20669964333),(1308,1441184320042999840),(1309,1441185969578876953),(1312,170430141227039),(1313,1477224662940393480),(1314,128658297209010),(1315,175925551824927),(1316,4169459615997910245449),(1320,1261037034668236822),(1323,186922681573396),(1326,195720318197837),(1330,140753260740789),(1334,170428262178838),(1335,1396163717200535577),(1336,195720318132297),(1340,1121499673590669476),(1344,140203907711164),(1347,911220592425490498433657045040),(1348,486439342995439636),(1350,1396185709312139289),(1351,1153058409375244457),(1352,15839494205),(1361,1657386792662171689),(1362,1585317102452645968),(1363,12987016785233059700809),(1364,1481740908562669641),(1373,37387422310436),(1374,414377898989232148),(1378,1657386792527724585),(1381,423388948346626073),(1388,382846104527872041),(1389,3449191),(1391,140203907670238),(1392,1585329197550370889),(1394,1387155418031357977),(1397,195720317935657),(1402,15385557452105359728681),(1403,1153058408234393753),(1404,968391031162069145),(1406,140754602672239),(1407,129207381754012),(1413,9408961005855918719144),(1414,4169450583507002105897),(1415,140753663516892),(1429,3514721),(1433,1585329197415997465),(1434,495452590168531014),(1438,1121518367436087494),(1440,12101573075742046625860),(1441,3481969),(1445,1477242805889343558),(1447,3023169),(1451,3449161),(1455,1724175665335251888982071854546948),(1458,104466155479210),(1467,1044962122310475847),(1471,1121500773102297254),(1473,170431751839791),(1477,12685050021),(1478,8154316667875466035357),(1487,12081004709),(1489,423386197419933718),(1490,67405510600343111440179366),(1504,968391031027605652),(1505,1585314902892421152),(1506,139652608213087),(1507,14631256191),(1508,169328750534697),(1510,22817710157),(1513,1153058409375260825),(1515,23623090193),(1516,22012633095),(1517,1085498367852232874),(1518,1153058408100192409),(1520,1022421581367271574),(1523,1044962122311319718),(1530,1441214007192395801),(1531,7932955736791659724953),(1537,999917329071923353),(1538,1663173),(1540,1153058409375523029),(1541,414377898519330841),(1546,2695449),(1550,1067474072261771412),(1551,1603340845535633449),(1552,202317723713613),(1554,1396185707164540963),(1555,175926021586969),(1558,13691756731),(1562,1603340846676647972),(1564,140753663393973),(1565,162730472669201),(1569,382840057146810393),(1570,1873523836016967716),(1573,1477227411921223688),(1576,1121523315305259177),(1577,14429905047),(1584,1441214007326613529),(1585,140203907596478),(1590,1333094629511577608),(1595,8486331036855090610326),(1598,409875400551432265),(1600,1531274456545533981),(1605,13134590733973505613865),(1606,4169387546856785100807),(1607,2810185),(1608,279798931323641768027426439172),(1609,139652272644191),(1612,120411020501140),(1613,8117535783464169840788),(1614,1540282755446284355),(1618,2892097),(1623,202317723713553),(1627,1387141674135920659),(1628,1153058409979240617),(1629,170427993677846),(1630,279256165802967076),(1631,1148544913002586302),(1632,279256165802967081),(1634,8670969634171584471212),(1635,3023205),(1638,8154307660125851435165),(1642,8117540287063797440665),(1645,1121526613773295805),(1650,195720653479981),(1662,1153058408234295449),(1663,855784546662473897),(1665,13578199816264370020399),(1666,508967238280847433),(1667,1148547112495603902),(1670,1657386792661884976),(1672,120411020501188),(1673,990912328840544404),(1675,72544109294885952004866184),(1683,1121523315305283753),(1686,1657386792661884969),(1690,9408879931715770310831),(1696,1441321209710420013),(1697,1053964920902049951),(1699,140203907522741),(1700,342297763620593673),(1701,6936804533563641110676),(1702,571994797150566779226294698038),(1704,1148547113099706558),(1706,140753663074477),(1713,2924865),(1716,139654621479007),(1729,1950120765219479577),(1730,1062978719843868847),(1733,139650191056955),(1743,6936791021115222990996),(1749,17047683258),(1753,1153061707239121071),(1754,1144046262788341919),(1761,995395035397914781),(1765,1144016572014461054),(1771,1017932277471658171),(1778,46733271146525),(1783,4868308207292998783531895990222901),(1795,846777347407683748),(1799,1269911),(1805,414377899526103081),(1808,108205576281092440699232308),(1811,572019281995685929),(1812,8117553799512148492474),(1829,999917878962176153),(1834,1153061708111864023),(1846,12282175639),(1852,11476992165),(1854,24025817095),(1856,102766516906484831129141302),(1858,1261090910939324436),(1859,129757137698997),(1860,21475344401),(1866,180335343747089),(1867,23623073809),(1875,1058466322579955899),(1881,881445952104505549421138804742),(1882,1153051812507123899),(1885,14429659287),(1891,1261055728110739476),(1912,846777347407716521),(1933,1121522763334852776),(1939,4169459615997909983273),(1941,139652204838981),(1946,126456656478375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108727 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc45d8e1b0195 0x1c1c696814f0ab2 0x1f5c377895f1686 0x3cac421880f0f36) (w 0x23144478249082a 0x5246e540cb80ee 0x1062082c0cf0072 0x32e20a8f2b0196)) (q (w 0x2c065810501b1 0x11546eb40cb882a 0x69a082c4e5080e 0x4140048149854e) (w 0x2c0b18859034a 0x210c03b88c504d6 0x69457a8c44820b 0x41445d8167837a))) (q (q (w 0x210c03b88c504d6 0x58c42c840708aa 0xfc04980cb113a 0xc41d7410590da) (w 0x24c065889d020a 0x139450e80c28127 0x2c01f811f0446 0x30e03b82150a4e)) (q (w 0x216413c80b70f69 0x33c4ba80091792 0x31f420c88b30de6 0x23141ff889d1e56) (w 0x223c04988a90592 0x32e06180771086 0x2162082c0211b95 0x1cec39c82a103e6)))) (q (q (q (w 0x4120b1c89d158a 0x33c0b1854d06de 0x210c065847f01b2 0x23141ff800b0592) (w 0x30e44780c300ee 0x32e44e81251175 0x29b45a5843515c1 0x257c47189950e0e)) (q (w 0x41620c86e90dde 0x34b40dc83790281 0x1ce40648b4b029e 0x1f5c35686c30dae) (w 0x223c421880f0f36 0x1b141f8814e824b 0x29b435886af1686 0x195c33680b5011a))) (q (q (w 0x26944af81a303de 0x11fc245848d024a 0xa9c6e58287020a 0x31f445980cf0012) (w 0x1dc46283ff1e56 0x22a4421880f0f36 0x30c43680ff111e 0x51a046c89d0126)) (q (w 0x8fa05ac4e505d2 0x139426a800905d2 0x2c061808d0246 0x59c649808e824b) (w 0x9ac09288bb037a 0x24c44788a9118a 0x48c42c884308ae 0x1dc061886d011a))))) (q (q (q (q (w 0x1a4c6498218811b 0x2314061c9eb1296 0x8c40a7412580ee 0x4920a0c88f1086) (w 0x234415888f034a 0x23414382bb1086 0x15346028020824b 0x324c248814108ea)) (q (w 0x210c462894b093e 0x139404b4021911e 0x2f1401080cb0076 0x244462800b1296) (w 0x24c454884300ee 0x2164046882b111e 0xba42f24021824a 0x11ec75381328077))) (q (q (w 0x4fa046c2b3026a 0x182a049c6570ca2 0x129c10340979d6a 0xfdc25184d88197) (w 0x4ce17482f6824b 0xc01082570071 0x32209fc00b0922 0x2d2c1b985170366)) (q (w 0x1ba437788e3132a 0x11fc795888f0832 0x2274462813f10da 0x21fc03b800b09ca) (w 0x8401c8521019e 0x2fda09fc4910006 0x19e13c80670e9a 0x3a424f81bb1789)))) (q (q (q (w 0x28e443f80770016 0x4c438286c1031e 0x1054228897f111e 0x50645d882b10da) (w 0x1dc06780d90295 0x2c40c783cb10fe 0xd920a3c82b113a 0xe40a7c0d900ee)) (q (w 0x840a3886d0116 0x52a045c82b111e 0xe40c288c5028a 0x2274010882b029e) (w 0x17920a2c859111e 0x97c0a3c4e504fa 0x8401c85210016 0x2a9c03b81fc8297))) (q (q (w 0x22a40a588b301b2 0x223c0a280ff08aa 0xa84384414590b2 0x22e447845b0116) (w 0x35244d189950729 0x324134848b0d62 0x273c1a68de5020a 0x21b45f38a390366)) (q (w 0x54c17e8d8b1e56 0x2a9445980cf10fe 0x2c29083ff09ca 0x203c03b812b118a) (w 0x840eb879b0fae 0x1c24454888f113a 0x22c22a82a90d8a 0x36479584188117)))))) (q (q (q (q (q (w 0x1bb442c889d0296 0x22e04581450e12 0x248a064c49f01d1 0x2943568d13134a) (w 0x49c3818a6f0336 0x84166882b10da 0x416048813f10fe 0x50c68986050305)) (q (w 0x25fc09f810500d6 0x24422b803d082a 0x1dc005801d0bce 0x1aac07441058116) (w 0x4ae4598bc50f02 0x25fc2288077020a 0x63c45d888f082a 0x41604584571056))) (q (q (w 0x32742bd89cf037d 0x33941818cb706ce 0x1be456d87230c92 0x1c4438b86a316ae) (w 0x1e6c40780e90e12 0xbf4462818f06fa 0x5bc43f8409026e 0x22ec0c7812b027e)) (q (w 0x114420a897f111e 0x21640a0816d0016 0x22c22b882b020a 0x88c0a340e98042) (w 0x416074808b0016 0xbc6628b2b0191 0x83415580e70d66 0x345c43681b301b6)))) (q (q (q (w 0x10544bf845111e6 0x4140c78521007a 0x23141ff84571056 0x2c0ba808b111e) (w 0x832017c0e90042 0x17ac163886d0fba 0x231400583ff005e 0x63c44784510042)) (q (w 0x1dc04584571056 0xe42908102805f 0x3cac1ff81588117 0x227404580d9111e) (w 0x2314017802103ae 0x12c010408b80ee 0x15ec26940c98116 0x61c0c786fb0afa))) (q (q (w 0x2f140958781166a 0xffc3eb880f1166 0x366454837d118a 0x301423d81351c51) (w 0x36409f84091a22 0xbc01081d7111e 0x32445d808b00ee 0x3444602823a8193)) (q (w 0x63c44783ff041a 0x3144415804b10da 0x22c06481db02d2 0x840178077118a) (w 0x146c2ce82b88043 0x19241a5402f89ca 0xbc1b983990dbe 0x250c17d831b02fa))))) (q (q (q (q (w 0x9e453c8b7f0586 0x1fc03d807d0102 0x31452b87f2805f 0x257c33381090fb6) (w 0x1ec03e86d70dbe 0x2554084408b814a 0x48c2b787db0b7e 0x13a41b987f30a36)) (q (w 0x22c0f5839906d2 0x1ec03e8081014a 0x66c01784e500fe 0x743f9408b8fde) (w 0x3263f781eb06d2 0x192408382a50695 0x1f6c06486df0cce 0x22c14e82cf0bd2))) (q (q (w 0x201c03f807b00fa 0x66c01787e70a3a 0xbe17d827d0fde 0xa7a064c5fb0041) (w 0xbc13e819b0116 0x1fc03d81e11876 0x202c28e880703ae 0x146c2b78cae805f)) (q (w 0x252439d839906e6 0x20401786930d1e 0x147440384e500f6 0x82017c80b0fde) (w 0xd4c6578bd70c2a 0x1f400e808b8c52 0x7ac1b487f300fe 0x252459586c70e76)))) (q (q (q (w 0x78434986910d1e 0x1fc03d802f0366 0x202c3f7851d100e 0x1fac045806c805f) (w 0x7ac1b487f31792 0x252459586c70e76 0x1a4c348868f1352 0xbc3f181d30d1a)) (q (w 0x201c0eb807f00fa 0xbe40587ef0a3a 0x202a045ca790fcd 0x1240f040d980ee) (w 0x1e540574049995e 0x10e430885130a86 0x1fac17d854d0ade 0x2f241d185c3195e))) (q (q (w 0x1a3c4d486c70e76 0x1f8c0e9868d0d22 0x13940eb807f0102 0x2be01780d9100e) (w 0xc8c26f8ca51d11 0x11fc3148021094a 0x1f404086110c1a 0x22a06dc0910fd6)) (q (w 0x30ec1a9819b063a 0x1cec3a1868f0c92 0x20406d854d0b86 0x2443f5807f00fa) (w 0x1a3c5a180488117 0x1fc03d86c50d8e 0xfe2017c02f09ca 0xe8c19182fb0116))))))) (q (q (q (q (q (q (w 0x2443f5802f06a6 0x201c03f807d015e 0xe8a017c80b01b2 0xbc005404985f6) (w 0x2d3c1a9402f9016 0x1fc03d81ec8117 0x104022802f0d7a 0x17402f804300c2)) (q (w 0x7ac1258e94815f 0x2442fd87ea81b3 0x1a3c0eb81d301b7 0x201c2bc8caf0e76) (w 0x11401786bd00ee 0x17c02180610082 0x120404340e780ba 0x21e03d807d0fe6))) (q (q (w 0xc3436f80d101a5 0x86c3fb845101b2 0x201c03d807d0fb6 0x11401786bd00ee) (w 0x17c02180610082 0x300a06cc7ef00ba 0x2bc27087e7093e 0x1b7c4ca86950e16)) (q (w 0x203a074c07d0102 0x1f9c2f984db0c52 0x2f042258af90216 0x7ac1cc835d06e6) (w 0x1ec040840701d2 0xbc35e8077100e 0x10c0308041008a 0x115c3f7805d00be)))) (q (q (q (w 0x1fdc1388e9481d3 0x11401786bd01d2 0x17c02180610082 0x1f8c06c87ef00ba) (w 0x3a601f811e81b3 0x1240638aff0015 0x86423f86c90f42 0x86c3fb840707be)) (q (w 0x75c06c80e90fb6 0xbc35e8077100e 0x10c0308041008a 0x1263f7805d00be) (w 0x12602480e707f1 0x1f9a06cc091178d 0x1c24076868f015e 0xf7c74b87f70fb6))) (q (q (w 0xe43fd848104c6 0x201c3f780490fe6 0xbc35e81d700ee 0x10c0308041008a) (w 0xbe405805d00be 0x139428d83731485 0x15e440187ff0396 0x1f7c03d80810ae6)) (q (w 0x2d0c657856f005e 0x126384870b16ae 0x2be25084ab07f1 0x16a073c4a117ad) (w 0x2bc09c40e98252 0x21c3f38c090fee 0x17c43ed87e3058e 0xfe431481a1151e))))) (q (q (q (q (w 0x148403e8081101e 0x21e01787df1016 0x1fdc02580d70fe5 0x1b1433c86af151a) (w 0x1f6c3f3832906a6 0xb3416882c70fc6 0x202c03f807b00fa 0x1fe043802f0fbe)) (q (w 0x2c40f58c150211 0xd643f787db06d2 0x1f7c405807b00fa 0x3943f3407b805e) (w 0x3a2406883730652 0x1be43248a17086e 0x2bc27087090e22 0x1f4040807b0fee))) (q (q (w 0x202c03f8521010e 0x1f9a03dc02f0fbe 0x1fdc01e81df0202 0x14840ed804b0fb6) (w 0x21c01787df1016 0x1f403d87f280fb 0x1ee405807700fe 0x202c03d80db0fc5)) (q (w 0x1204090407b810e 0x10c022802f0102 0xe43fd87ef06d2 0x1f603d880b0fe6) (w 0x202c01787df0096 0x1fbc11a80e6805f 0x104022807b0d7a 0x17402f804300c2)))) (q (q (q (w 0x1f9a020c02f0fee 0x201c0ef8bd70092 0x10405783f900ee 0xbe01787f71016) (w 0x10e22b80b91931 0x1043fd802f0fb6 0x1952017c80b00fa 0x4e01780130046)) (q (w 0x14c2020c27f0471 0x804107404580b2 0x14842cd84e50a26 0x22bc03b88b08093) (w 0xce409782f280b3 0x17e12e889280bb 0x1eca030cc6d0f4d 0x18a43eb80910bf6))) (q (q (w 0x2d2c3db407b8f56 0x31b43d3804b0f76 0x1c9c39489490d2a 0x1ec03b87cf138a) (w 0x8c01486290fae 0x1f4c35b87bf004e 0x1e00381e880f7 0x19203ec0250555)) (q (w 0x19657b82c3130e 0x1f635a802700f9 0x66c3dd893d0f6d 0x1ebc1618065130e) (w 0x1adc3df84f500fa 0x1c844d2872900f6 0x1963e987ab1cfa 0x1f64c38c4b0f75)))))) (q (q (q (q (q (w 0x1eac03282cd0f6e 0x1f4c03d80230052 0x1c9c4a486b70f7e 0xa403e40659cfa) (w 0x1efc3e9807b0046 0xb1c0f3407b8d6e 0x1f403d87b680fb 0x1ad439389490fa6)) (q (w 0x1940308e7d0e52 0x8c73e87290d2a 0x34c36f4061804e 0x943d1818f17b2) (w 0x19603b87cf0046 0x1e9c32389a10555 0x19401883590f5e 0x8c01280770f9e))) (q (q (w 0x8e03087c7004e 0x3232013c0770f9d 0xa400187c30942 0x9c01187bf004a) (w 0xa42558c8c8063 0xc43eb8027004a 0x8e3e980230f7e 0x961878ccd0389)) (q (w 0x194a013c10f0041 0xbc31c4029805e 0x18601786568063 0x19601780230cbd) (w 0x1ee011802f0cc5 0x1f6011802f11a5 0x324203fc0230c65 0x8c02940818046)))) (q (q (q (w 0xbc0564053805e 0x8c75940878046 0xbc4d140ad805e 0x8c0cf40af8046) (w 0xbc12640b1805e 0x8c0b040b98046 0xbc0d440d1805e 0x8c017806281a7)) (q (w 0x8c0178b5e80c7 0x8c017843081af 0xbc011858a81b7 0x39e01783b881cb) (w 0x406011802f0685 0xbfa081c02f05bd 0xbc0e641058046 0xbc011804e8213))) (q (q (w 0x8c0178280809f 0x8c017811a8217 0xbc0118072821f 0xbe01780928047) (w 0x34a039c0650051 0xda449e84eb043a 0x34e2fc80208127 0x35a425080031161)) (q (w 0x14340e8411b914e 0x2f8431382bd057e 0xcec078411f8eaa 0xac6d9862481e3) (w 0x252c42e412183b2 0x21a440b882f03ca 0x6e00d88a48257 0x4de30882370ea1))))) (q (q (q (q (w 0x2a09cc2cb1a95 0x101c64d413f8fba 0x1d4430381388283 0x36d41a04145818a) (w 0x52e1218296828f 0x15bc2bc88df0041 0x294742830c829f 0xf241b641538f42)) (q (w 0x85c6298c7682b3 0x51c2d080f082c3 0x58e11a8aa6828f 0x9020b3c3830619) (w 0x57439f8319044e 0x30720b4c60b0c1a 0x159c3a88223017a 0x15bc52440bd8f1a))) (q (q (w 0x227c09088850822 0x12445580590096 0x23ba0b6c8b10016 0x48444284110ade) (w 0x310c4108cfd113e 0x124455816d1126 0xbf402c8b0d1072 0x22c40058051109e)) (q (w 0x208418b88848243 0x22ac22c88390f16 0x11fc39f84e50742 0x1534305860d02d2) (w 0xbf418e80bb0242 0x1645e380090042 0x2c1518051109e 0x2b6444241219162)))) (q (q (q (w 0x340c0408ac482db 0x238c3248739148e 0x13b4389871d134a 0xc14183860d0a9a) (w 0x694135816d05f6 0x1b444980471072 0x1643c38121012e 0x22c40058051109e)) (q (w 0x127c0a386208243 0x1dc44287e90226 0x22ac1f0889f0fda 0x218c5e380210136) (w 0x164458800b0242 0x5b63f28a1e8227 0x1fb431081470c49 0x20e404480ee828f))) (q (q (w 0xffc0b6408985fa 0x51c24f888501df 0x224c5ee8821031e 0x26c44f88ab0226) (w 0x1dc5e3802107c2 0x48443180590016 0x265c442409b9162 0x11fc44980471072)) (q (w 0x213c04d809700da 0x146458800b00a2 0x162024c0490015 0x23dc44f409b858a) (w 0x1640d08cfd1156 0x44e04d8821110a 0xd6420c8bc51361 0x18a401081551156)))))))) (q (q (q (q (q (q (q (w 0x16444283690226 0x26e04d882103ae 0x224c089c01d0015 0x18a401341218136) (w 0x48609080278122 0x22ac45680410011 0x221421385f70bf6 0x22aa0a3c1df10c6)) (q (w 0x20840ed8885084e 0x18a444f8021028e 0x26c44988af0096 0x5561688180828f) (w 0x18fa0a3c077028d 0x142403188ad0a9e 0xaac45580a70636 0x3b1c4848a411976))) (q (q (w 0x19e435786f9051a 0x2ccc01087090e2e 0xb1c43181f703be 0x1e1c60485f1113e) (w 0x2084090884f03ae 0x221403b88af0f16 0x18e04d8893028e 0x15bc005827311bd)) (q (w 0x19243848adb13ce 0x29e4578b330e22 0x114418a815902a5 0x820a9c5210f16) (w 0x54c44f8427014e 0x2ccc0c787090cf2 0x22ac03b88af0242 0x208444280630a42)))) (q (q (q (w 0x26c44981470f16 0x26e024802080c7 0x82053c4271109 0x1dc45780a70c52) (w 0x26a090c04b113e 0x26e44f886303be 0x48445581c90096 0x213a090c0ff050e)) (q (w 0x1e82013c121004e 0x302404d412182ce 0x3fc00285210392 0x12b4009409b804e) (w 0xe7c52881070027 0x33941dd8bc309c2 0x1c4c38286c10cea 0x218c07f87d90262))) (q (q (w 0x48444f818f07fe 0x18c23f8077115e 0x221404d88ab01fe 0x4c1144107909e) (w 0xeec181839901d6 0x2d5c56d8b2b19ca 0x1b1436487170d46 0xcd41e880091476)) (q (w 0xffc07f831b01e2 0x1b4c524401386fa 0x29c010801315fa 0x32e44c388af113e) (w 0x11fc4278107058e 0x22ac013888500c6 0x4e01381130136 0xdc013c65100f5))))) (q (q (q (q (w 0x13845548399030e 0x1e2a03dc3ff06fa 0x26e00988210c52 0x84213804b113d) (w 0x76c45588850136 0x20840aa8523115e 0x32dc03f40138026 0x6541bb80370126)) (q (w 0x24f45a5839b138a 0x1a8c5ab8adb0ca2 0x2c403082fb0e2e 0x15342ad81030c22) (w 0x18a401085791a0a 0xffc246848b00a2 0x75c3c3888506d2 0x4c449806308fe))) (q (q (w 0x213a01bc0591156 0x2ddc21b405181b2 0x1864ab89f10c2e 0x1b5406d8d4104d9) (w 0x18438286c10d3e 0xffc3c3886301e6 0xdc0208bc680c3 0x10403080508083)) (q (w 0x2f142fb88ad09ca 0xdc29081d7113e 0x1641b480630916 0x10601080131126) (w 0x255c5a58b770c2d 0x1c2438284e516ae 0xffc2fb84e1115a 0x63c009889300b2)))) (q (q (q (w 0x1484020810d1042 0x14601080f3006e 0x12c4057808b0215 0x1e1c0798051095e) (w 0x224c031848b091a 0x63c01080590026 0x1484020810d1042 0x105c0d84013806e)) (q (w 0x104086803d0026 0xdc02480370a42 0x55c3084013910a 0xadc0b982e30322) (w 0x9fc2a28e6d022e 0x331c60f40378592 0x1c5c0cb4041958a 0x153401b856f09de))) (q (q (w 0x20844b580a50082 0x213c0db81a509ae 0x22ac45684e503c6 0x16421383ff0bee) (w 0x2f14442803f06d2 0x840098839113e 0x135c0768820806f 0x221420a80131072)) (q (w 0x107201bc037109e 0x78c01b403f86d2 0x309406b40378042 0x1a2c4af88e311f2) (w 0x280c1b5802f0d1a 0x6940888307060a 0x694605899704d6 0x1e1c5e38091109e)))))) (q (q (q (q (q (w 0x4c01b88631072 0x13a020c02100b2 0x192439c83b71a06 0x1c744d2895711c6) (w 0x18442a684ed0e26 0x9ac08882fb060a 0x24442780f3034a 0x218c41c8787178e)) (q (w 0x2b12024c0590026 0x122028c0650206 0x8401b804108fe 0x9dc0d78136806f) (w 0x180c30382090022 0x4c07b80490ea2 0x24403b800b00da 0x149c10a4011978e))) (q (q (w 0x30c442404180ee 0x389c43180411042 0x213c0d280111156 0x224c5e380590122) (w 0x840098839006e 0x32f418d814e8023 0x2f4a01bc26b02ee 0x127c02f40418a4e)) (q (w 0xdc43180150082 0x20e414381a50e7e 0xbec03b88af0026 0x2fc455860b08fe) (w 0x4431483a11252 0x1e2478d8862806f 0xdc42780910012 0xe8449480bf1156)))) (q (q (q (w 0x20e413580110c52 0xbec03b88af0026 0x1b1439d8a86806f 0x213c0d2804189fa) (w 0xdc2a6856512ca 0x9ac008862905f6 0x1dc45780131072 0x47407e88aa806f)) (q (w 0x2b14040856f0afa 0x1b1439d8a471546 0x218c182813d0f0e 0x10417e80091382) (w 0x9ac306854d034a 0x1dc45780131072 0xdc30781c502a2 0xba024c0110c52))) (q (q (w 0x1a8c6458c3515ca 0xc1402487170d1e 0x9ac3c381a50082 0x1dc45780131072) (w 0x4f4306854d1126 0x443148037038a 0x1abc72a83d4805f 0x309c1df86c5113e)) (q (w 0x218c167831d1042 0x2440a1891d0012 0x159c0ad802f109e 0xdc306860f038a) (w 0x20e413580110c52 0xbe03b88af0026 0x208418e8bdd10c5 0xbec0d28089197a))))) (q (q (q (q (w 0x1b4016884f0012 0x44314802f003a 0x22bc009883904d6 0x7ea008c00b00ee) (w 0x42009c1f90456 0x12ac25080210006 0xce425c402f9142 0x1c1c011403780e2)) (q (w 0x8e124895f0ab2 0x30240f485071679 0x291c01340498b4e 0x197434a86490e96) (w 0x121a013c7270e52 0x1204137405986d6 0x18631480d280bf 0x23ea031c90710b9))) (q (q (w 0x34d40f4407f84aa 0x33f422a8b0a8113 0xbc110408b8c52 0x22ac44a808b0902) (w 0xb2c73c402f8006 0x71430480251b86 0xc187827b1502 0xb8c30640259872)) (q (w 0x157c49083e70a8e 0xce419b802b0b2e 0x24e17289208117 0xffc10c87411589) (w 0x29e06782748137 0x31f443140b18006 0x217c058c8610162 0xffc2f7845708aa)))) (q (q (q (w 0x3302061c07710d2 0x33c42d82a705fa 0x115c3d680e081b3 0xc06c40438086) (w 0x20bc13582cf108a 0x36603b886905a2 0x36e422814910b5 0x2182075c0d901c1)) (q (w 0x30c63e85270156 0x1dc434885d07fe 0x18a406c886305a2 0xb9a055c85f01d6) (w 0x216c17e80410a9a 0xb3c42281a50156 0x21a4168882f04d6 0x3ac31480d900ee))) (q (q (w 0x29e31480a68083 0x25426c89d900c5 0x21741ff80a700de 0x18a4436807710d2) (w 0xffc058409590be 0x217442f807710d2 0x10404a85f308aa 0x36c66d80848083)) (q (w 0x1b4272802d02d2 0x4540d280cd10ce 0x1dc2e3886904d6 0x21143c5882f0bde) (w 0x217402084571326 0x149c05a82ac805b 0x18a40d280db10da 0x2c143886904d6))))))) (q (q (q (q (q (q (w 0x216417802d00ee 0x214021c0430081 0x21b42138860810b 0x217443286290096) (w 0x2142918d2710d2 0x10c2f4804108ae 0x51466a4043805a 0x10401684570446)) (q (w 0x2112016c0410246 0x18a016c02d0086 0xb440b885d01aa 0xe4037807710d2) (w 0x106025803990be 0x217403b80ef10d1 0x21840f2818f10ca 0x10601688170082))) (q (q (w 0x73a021c0cf00dd 0x2c0ba80e31a9a 0x2174137847f00de 0x217c016881704aa) (w 0x21a2025c0410096 0x12e025806380ee 0x2401dc4e50075 0x21b42fb85fb10ce)) (q (w 0x1be02082230c52 0x139403680bd02d1 0x1bc002813f0016 0x10c1c440058082) (w 0x116c62887ad1d02 0x1bb4324800510be 0xffc27087090e22 0x63c02581e50a42)))) (q (q (q (w 0x217401688170082 0x464436400580c6 0xfe210803f10ce 0xb440b885d0256) (w 0x1dc4348005105e 0x1a5c50488fa8083 0x101c24f809b0892 0x2174095894b08a2)) (q (w 0x14417802d102e 0x10442f807710d2 0x14016812a8083 0x12e03180438b6a) (w 0x13946a88dd7054d 0x1b2434b849f18c2 0x234410c809b1296 0xb440b8451080e))) (q (q (w 0x1dc434804b0082 0x10642e8005105e 0x21a4020803f10bd 0x205c025885d00ee) (w 0xfe002882f005a 0x48402140398072 0x21a401c803f005a 0x38401c849100ee)) (q (w 0x302443040418c26 0x205c42e85270436 0x2194002882f005a 0xc4318039007e) (w 0x21a4020886d0c52 0xba4046400580ee 0x954227402d8922 0x4600888b08073))))) (q (q (q (q (w 0x3c201fcd4306e9 0xaf2020cc631242 0x96c07d80439c1e 0x383c17c404b84fe) (w 0x1be193807c80c7 0x4bc01583a701d1 0x93a042c20b0412 0x9544c7408d861e)) (q (w 0xde0bd8036812b 0x163c315808b0c45 0x277410487508117 0x383c15b409b8c22) (w 0x9ec16083351382 0x2ae75d8966814f 0x231a033c2c100cd 0x2443e40218042))) (q (q (w 0xe7c18280728163 0x26205ac0af06aa 0x4204cc0770c52 0x72c03480bd81a6) (w 0x2f2034c2c7019e 0x25c04c40c3819e 0x1a406180998c52 0x4a417b4069808e)) (q (w 0x18400840cd8a72 0xcd406940d5819e 0x71206cc0cf0022 0x142406940db971a) (w 0x354067801101b2 0x14fc04e85e481c3 0x18e15e827f00c6 0x18a025c3310095)))) (q (q (q (w 0x9fc02581d101b2 0x2f2025c0e100d2 0x12c06c80cf11be 0x5631480148097) (w 0xfa025c04b0015 0x5404c806d0092 0xcd4025862911be 0x814006403f817a)) (q (w 0x1b41f780370622 0x18a446f80150ea2 0xcd4025827f007e 0x12440b74015817a) (w 0x5602580150016 0x1b2016c02d0179 0x32016c02d0c52 0x151a006c339066e))) (q (q (w 0x33201bc3cd0782 0xb406a403f8bc2 0x12e01680c28093 0x238417681650019) (w 0xfc06780bd0c46 0x1e34024802d0eda 0x1a62d0800c80c7 0x1db429a82f501a6)) (q (w 0x1e34024809702a2 0xb4067801100c6 0xbc481882280c7 0xbe44a88a110a2) (w 0x20dc05689a501cd 0x2663a7876b106a 0x1a445e6836300a5 0x257c11e80df004e)))))) (q (q (q (q (q (w 0x2e8c2be86b1134a 0x9ac793890501ce 0x1dbc426882d037a 0x39a013c0991096) (w 0x1d3c41a88370202 0x20b406e87f880a7 0x9c0008053109a 0x4f42a68005005e)) (q (w 0x238424f831b036a 0x30c07e800d07a2 0x179412a82f70a6a 0x544067806301b6) (w 0x1e3401f847f002a 0x11c03b80910eda 0x60168049012e 0x3600c80171575))) (q (q (w 0x3e00d800f1bdd 0x1940578103150d 0x1ce41c08a410966 0x34435686c30dee) (w 0x116441b8de5157a 0x2f40078005001a 0x20d2006c0770022 0x2f4314800d08b2)) (q (w 0x3603b800f000a 0x238431480690c49 0xb4067849f178a 0xbec1d8800c801f) (w 0x2f4314860d0742 0x1c84274823c801b 0x9ac7108f2702ee 0xb8c01b4017905a)))) (q (q (q (w 0xe8400b856f15fa 0x8431480970c1a 0x3442588551306 0x24403b8015000a) (w 0x3601680cf0002 0xbc05f89290741 0x14006804b0c52 0x1dc01680cf002a)) (q (w 0x600780010122 0x11c002c061012d 0xb406780110002 0x423f80048003) (w 0x601680cf0022 0x474034816b0c49 0x4400080d30c52 0x6005802d019e))) (q (q (w 0x4400086010011 0x400480c90006 0x1600180108003 0x262a280850a85) (w 0x259431183c1052d 0x163c6aa860d14ca 0x2e2af862b0116 0x89c04989ff17b5)) (q (w 0xc0ae8319045a 0x2c2af808b0b1e 0x157c540862b161e 0x3600085248017) (w 0x20a2007c0011171 0x442b40158002 0x6e000889a802f 0x229a013c00108bd))))) (q (q (q (q (w 0x4446402d8002 0xde00088c2805f 0xb5a01fc00110d5 0x445f40478002) (w 0x12e00086308093 0x2102029c0010f2d 0x416d40618002 0x1a600082d880c7)) (q (w 0x46a03bc0011b55 0x17ec05840018002 0xdc686802e810b 0x2462fb80488117) (w 0x42049c4750021 0x35a001c0030bfa 0x34455e40198032 0x27615980108133))) (q (q (w 0x42056c3a90021 0x125400840bd8756 0x32624880108187 0x42066c12d0021) (w 0x4d400840cf892e 0x34e23b801081a3 0x4ea008c47b0021 0x11841d640d588c2)) (q (w 0x18ac003804081af 0x5c402a8392800f 0x341c1d3891b1d0e 0x166c2a280bf07ce) (w 0x1145d2404189ca 0x104078803301ae 0x9e400285e500fe 0x13942cd8545017e)))) (q (q (q (w 0xcd400489908067 0x15342cd84e50066 0x20c0154009802e 0x22465f8627144e) (w 0x1242a780368083 0x7e004801f008b 0x2241c38c530071 0xcd4127403981e2)) (q (w 0x4e2004c009003e 0x52c1198067016e 0x113c22483e5004e 0x189c078877518a6) (w 0x74200fc1e904aa 0x133407a82b7057e 0x9e400f80f90c36 0x154119401f87c2))) (q (q (w 0xcd430d83e501aa 0x47c227817901e2 0x101c0358c530146 0x9e400283e1003e) (w 0x954522401f83d2 0x7c022402784f2 0x1c00480170a9a 0x184414a80a2808b)) (q (w 0x35c02b83c101aa 0xaf41298b650a8e 0x168c12a8c5302c2 0x1c403a8279000a) (w 0x9c02ac33b19fe 0x2a400c40278a9a 0x5c013804480af 0xc02440098012))))))))) (q (q (q (q (q (q (w 0x6340c380728007 0x1162fb8020804f 0xbaa033c0910041 0xafc73c4071891a) (w 0x26440a6829b053e 0x112039c30f16ca 0x10203ac0490006 0x7a422740398072)) (q (w 0x10610b8c53067e 0x782041c5fd0091 0x3340084035806a 0x28e2fe80c88113) (w 0x2c2049c0ad0125 0x17e406440a98c02 0xbda066c611017f 0x7d206ac5e101a2))) (q (q (w 0xc9403740d98bc2 0x36e253807c80df 0x21206ec57b12a1 0x1d42af80bf0b1a) (w 0x57a05fcd470042 0x2bfc0c980c70252 0x176187827b00ba 0x12c02e80a90009)) (q (w 0x17605f8075003a 0x1a2035c06b053d 0x1e403580d90356 0x181c117802d04fa) (w 0x5402e847f0ea2 0x740258005007e 0x2d0202ec0bf00ea 0xd740078781191e)))) (q (q (q (w 0x9f4002842f11f6 0x504016802f0446 0x13a034c0c5006e 0x1cec1f38d070636) (w 0x1a4434780d70d8e 0x15f42bd81dd0a8e 0x3c0bb81bd0ade 0x10fc47d819b044a)) (q (w 0x84c030826b04fa 0x88c3038603028a 0x17403487510932 0xfc029804b000a) (w 0x2fc01b8075003a 0x1246a38044809f 0x114025860e808b 0x82022c08d0006))) (q (q (w 0x28c022405d8bf2 0x157c06640458092 0x11400e80210096 0xa6c15f81ac80d3) (w 0x2bfc2b380c7053e 0x7a03cc2790c22 0x19cc054401f80aa 0x1d44778806b1cf2)) (q (w 0x9e4034800500f2 0x7a02ac04f008a 0x1ea034c27900fe 0x15ec5a1870900a2) (w 0x1be4123818f030e 0x5b42428b350df6 0x58c1be8781011e 0xb40008033001e))))) (q (q (q (q (w 0x351c01b83ff00d2 0x14c0178077000a 0x7402a830f0c0a 0x138200ec04f008a) (w 0x42019c3f50946 0x30b4008c0ad01a2 0x1b4025855f0c22 0x8404885f90192)) (q (w 0x11601080850446 0x9a027c55914e1 0x26942be857b19ca 0x5b437b8b350906) (w 0xffc3c0837d02c6 0x17f401d8048804f 0xdc0008027001e 0x14029802f005a))) (q (q (w 0x11410f801d002e 0x7a40268774804f 0xaf403181c70082 0x287413f8c5317c2) (w 0x12140c54041866a 0x138401880da8093 0xc022404d8092 0x13b40f8806080a3)) (q (w 0x9943af405595d6 0x134548806f0386 0x124019847f0062 0x63c1ff80531666) (w 0x3cd412d809a8067 0x2e2c5cf801303aa 0x9ac01a4013824e 0x1a3c0098061037a)))) (q (q (q (w 0x1542a680330e12 0xfc007804f19ca 0x120c25380b48027 0x374599804909c2) (w 0x1c7449f8b2b0c92 0xfc00987130e36 0x540208047031e 0x7400b8005007a)) (q (w 0xdc01783ff00a6 0x14401d800d001e 0x36022821f004e 0x4e10889190701) (w 0x2ac1c584c51c95 0x14401d800d08a6 0x361118045004e 0x262456f80bb0765))) (q (q (w 0x85c01c401d8c56 0x1400680a8804f 0x2e0c072400d808a 0xc40818a5c8067) (w 0x320201ac07d00ca 0x30b4498403b8912 0xf604b80cf0186 0xf2020c0c30125)) (q (w 0x17e403b80670096 0x33c02d403d8042 0x10602080d3008b 0x16c05e80cf0111) (w 0x27419982090056 0x9fc61682f305ee 0x274008402b81f6 0x34401580118186)))))) (q (q (q (q (q (w 0x10410481328057 0x1842020c0d1185a 0x30b417a8209008a 0x82c06a8d84808b) (w 0x27402080451332 0xf42af80d1185a 0x214033801100ce 0xac04240118042)) (q (w 0x17403380210022 0x8603880568023 0xc3c19a80a700e5 0xae13c8011001a) (w 0xdc31580250039 0x23d463e800f07fe 0xb40008acb002a 0x3400d8481007e))) (q (q (w 0x2a22000c011000a 0x367a00ec0a50336 0x96187827b016e 0x2a2000c001005d) (w 0x4400280010056 0x1d404a80a88003 0xf600880050002 0x9400a805f005d)) (q (w 0xdc002800d0036 0x9600880750016 0x1cc450c8023013d 0x94030802f0902) (w 0x14006801b00a6 0x2c01b800f007e 0x2a401e801100ea 0x381a011c011000a)))) (q (q (q (w 0xafc13c829b003a 0x1d246b18bf4803b 0x15f408780810212 0x4146c1402587fa) (w 0x9455180a10e86 0x63c24080cb09c6 0x674010402584d6 0x8f43a484ed0836)) (q (w 0x1c2438387170dda 0x7400a8061004a 0x1e34302813d0182 0x2c400183e1003e) (w 0x240158037001e 0x8c13c80070072 0x6c02982870902 0x40088005001a))) (q (q (w 0x257c398802e8003 0x2e40174003800a 0x20c29580331842 0x13d402980050c26) (w 0x6c24081250196 0x1e01f8037000a 0x2605983071579 0x1400d8481000e)) (q (w 0xb4553802e800f 0x1c01380370902 0xc35687070e72 0x20a001c0050036) (w 0x44003c0050016 0x3400080170006 0x80c0cc40038022 0x6404386830382))))) (q (q (q (w 0x23e420c82fd0206 0x17f404c810119ca 0x4c02989a512be 0x28ba005c01b0012) (w 0x16200acce512b2 0x54014803512d2 0x1c1c065812500ca 0xfc00980090016)) (q (w 0x3c00d848100a6 0x6640d980428017 0xcd44e0867303fe 0xbec17e80b104fe) (w 0x106404380190516 0x26a4672803b11f2 0x6c24089a512be 0x5c00180370016))) (q (q (w 0x4400680050002 0xdac4d980588017 0x43c04540138ab2 0x14c05780150062) (w 0x494065800f0026 0x2401b80050902 0x120400587070e72 0x400b80030036)) (q (w 0x1c0068011000a 0x22 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h48 h50 h52 h58 h59 h61 h64 h81 h97 h100 h114 h122 h123 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108727 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4004,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1025 u5 5),Z2034,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4102 u100 100),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1258 121),(R u48 Z2330 48),Z3446⟩,⟨Z529,(R u32 Z1484 32),Z2621,Z3735⟩,⟨(R u71 Z732 71),Z1760,Z2815,Z3918⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4023,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1079,Z2147,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z412 65),Z4126,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1321 u122 122),(R u48 Z2383 48),Z3564⟩,⟨Z580,(R u32 Z1537 32),Z2682,Z3786⟩,⟨Z856,(R Z1875 u5 5),Z2846,Z3942⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4045 u60 60),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1122 7),Z2201,Z3331⟩,⟨⟨Z459,Z4161,Z459,Z459⟩,Z1404,Z2422,Z3614⟩,⟨(R u6 Z647 6),(R Z1584 u96 96),Z2745,Z3831⟩,⟨Z913,(R u70 Z1940 70),(R (R Z2884 u52 52) u64 64),Z3960⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4067,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1163,Z2276,Z3384⟩,⟨Z495,Z1455,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3661⟩,⟨Z686,Z1698,Z2782,Z3900⟩,⟨(R (R Z976 u28 28) u52 52),(R u71 Z1993 71),(R u121 Z2943 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1039,(R u121 Z2096 121),(R u126 Z3204 126)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4108 u100 100),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1286,Z2336,Z3505⟩,⟨(R (R Z553 u28 28) u44 44),(R Z1506 u62 62),Z2627,Z3760⟩,⟨(R u32 Z751 32),(R (R Z1794 u97 97) u100 100),Z2824,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4029 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1093 70),(R Z2164 u122 122),(R u126 Z3291 126)⟩,⟨⟨Z425,Z4131,Z425,Z425⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),(R u48 Z2387 48),Z3570⟩,⟨Z612,(R u32 Z1541 32),(R (R Z2699 u100 100) u114 114),Z3792⟩,⟨Z866,Z1886,Z2853,Z3946⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4051 u100 100),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1130 7),(R Z2219 u123 123),Z3339⟩,⟨Z468,Z1411,(R Z2429 u112 112),Z3618⟩,⟨(R u6 Z653 6),(R u32 Z1595 32),(R Z2751 u125 125),Z3866⟩,⟨Z931,(R u70 Z1949 70),Z2889,Z3968⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4073,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1178 32),Z2306,Z3390⟩,⟨Z506,Z1460,(R u50 Z2560 50),Z3707⟩,⟨(R u7 Z703 7),(R u50 Z1707 50),(R u126 Z2793 126),Z3904⟩,⟨Z986,(R u71 Z2000 71),Z3096,Z3986⟩⟩⟩,⟨⟨⟨⟨Z35,Z4014,Z35,Z35⟩,(R (R Z1055 u69 69) u81 81),(R u121 Z2109 121),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z396 65),Z4113,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1296,(R u126 Z2361 126),Z3512⟩,⟨Z563,(R u126 Z1516 126),Z2639,Z3764⟩,⟨(R (R Z789 u96 96) u112 112),Z1803,Z2836,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4034,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1100 70),(R Z2169 u122 122),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z437,(R Z4137 u60 60),Z437,Z437⟩,Z1353,(R u48 Z2392 48),Z3577⟩,⟨Z619,Z1571,Z2727,Z3817⟩,⟨(R (R Z896 u81 81) u114 114),Z1905,Z2857,Z3950⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4057,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1146 71),Z2252,Z3353⟩,⟨Z474,Z1421,(R Z2433 u112 112),Z3629⟩,⟨(R u70 Z668 70),(R (R u32 Z1611 32) u64 64),Z2756,Z3881⟩,⟨(R Z947 u81 81),Z1958,Z2902,Z3972⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4079,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,Z2315,Z3425⟩,⟨Z513,(R Z1476 u125 125),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3713⟩,⟨(R u71 Z717 71),(R (R Z1744 u97 97) u114 114),Z2807,Z3908⟩,⟨Z995,Z2005,(R (R Z3100 u122 122) u123 123),(R Z3992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4018,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1073 6),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3245⟩,⟨⟨(R u65 Z405 65),Z4119,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1317 u122 122),(R u126 Z2372 126),Z3519⟩,⟨Z575,(R Z1528 u96 96),(R Z2645 u123 123),Z3780⟩,⟨(R (R Z814 u25 25) u49 49),(R (R Z1824 u44 44) u52 52),Z2841,(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z163,Z4039,Z163,Z163⟩,Z1110,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3320⟩,⟨⟨Z451,(R Z4155 u60 60),Z451,Z451⟩,(R Z1372 u123 123),Z2401,Z3591⟩,⟨(R Z628 u69 69),Z1576,Z2733,Z3827⟩,⟨Z903,(R u6 Z1921 6),Z2863,(R Z3956 u100 100)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4062,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),(R (R Z2270 u100 100) u112 112),Z3376⟩,⟨Z481,(R Z1426 u96 96),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3654⟩,⟨(R u70 Z676 70),(R u1 Z1647 1),(R u50 Z2765 50),Z3886⟩,⟨Z952,(R u7 Z1976 7),Z2909,Z3978⟩⟩,⟨⟨⟨Z315,Z4085,Z315,Z315⟩,(R u121 Z1246 121),(R Z2326 u125 125),Z3434⟩,⟨Z522,(R Z1480 u125 125),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3719⟩,⟨(R u71 Z726 71),Z1751,Z2811,Z3912⟩,⟨Z1001,(R u48 Z2022 48),(R u61 (R u57 Z3117 57) 61),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4005,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1028 u5 5),(R (R Z2059 u100 100) u112 112),(R u126 Z3198 126)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4103 u100 100),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1261 121),(R u48 Z2331 48),Z3479⟩,⟨(R (R Z550 u28 28) u44 44),Z1487,Z2623,Z3756⟩,⟨Z739,Z1763,Z2817,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4026,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1086 70),Z2154,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z417,Z4127,Z417,Z417⟩,Z1322,(R u48 Z2384 48),Z3566⟩,⟨(R Z601 u5 5),(R u32 Z1538 32),Z2691,Z3787⟩,⟨(R u50 Z858 50),(R Z1876 u5 5),Z2847,Z3943⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4047,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1126 7),Z2203,Z3333⟩,⟨⟨Z460,(R Z4162 u60 60),Z460,Z460⟩,Z1405,Z2424,Z3615⟩,⟨(R u6 Z648 6),(R Z1585 u96 96),(R Z2747 u125 125),Z3832⟩,⟨Z916,(R u70 Z1941 70),(R (R Z2885 u52 52) u64 64),Z3961⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4068,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 Z1168 32),(R Z2298 u41 41),Z3385⟩,⟨Z496,Z1456,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3663⟩,⟨(R u7 Z691 7),(R u50 Z1701 50),Z2783,Z3901⟩,⟨(R (R Z977 u28 28) u52 52),(R u71 Z1994 71),(R u121 Z2944 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4009 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1045,(R u121 Z2100 121),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨Z368,(R Z4109 u100 100),Z368,Z368⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R u48 Z2340 48),Z3508⟩,⟨Z556,Z1512,Z2632,Z3761⟩,⟨(R u48 Z752 48),(R (R Z1795 u97 97) u100 100),Z2832,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4031,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1095 70),(R Z2166 u122 122),(R u126 Z3292 126)⟩,⟨⟨Z431,Z4134,Z431,Z431⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),(R u48 Z2388 48),Z3572⟩,⟨Z613,(R u32 Z1543 32),Z2700,Z3803⟩,⟨Z882,Z1892,Z2854,Z3947⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4052,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1139 71),(R Z2220 u123 123),Z3341⟩,⟨Z469,Z1415,(R Z2430 u112 112),Z3619⟩,⟨(R u70 Z661 70),(R u32 (R Z1608 u28 28) 32),(R Z2752 u125 125),Z3868⟩,⟨Z933,(R u70 Z1950 70),Z2890,Z3969⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4074 u60 60),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1181 32),Z2307,Z3403⟩,⟨Z507,Z1462,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3708⟩,⟨(R u7 Z704 7),(R u50 Z1710 50),(R u126 Z2794 126),Z3905⟩,⟨Z987,(R u71 Z2002 71),Z3097,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4015,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1057,(R Z2112 u97 97),Z3211⟩,⟨⟨(R u65 Z399 65),Z4114,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1301,Z2362,Z3514⟩,⟨Z568,(R u126 Z1517 126),(R Z2641 u123 123),Z3775⟩,⟨(R (R Z790 u96 96) u112 112),(R (R Z1820 u44 44) u52 52),Z2837,Z3931⟩⟩,⟨⟨⟨Z141,(R Z4036 u100 100),Z141,Z141⟩,(R u70 Z1102 70),Z2170,Z3317⟩,⟨⟨Z440,Z4139,Z440,Z440⟩,Z1365,Z2393,Z3578⟩,⟨Z622,Z1572,Z2729,Z3823⟩,⟨Z898,(R u6 Z1912 6),Z2858,Z3951⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4058,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1148 71),Z2253,Z3372⟩,⟨Z477,(R Z1422 u96 96),(R u48 Z2437 48),Z3651⟩,⟨(R u70 Z670 70),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2757,Z3883⟩,⟨(R Z948 u81 81),(R u7 Z1965 7),Z2906,(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4080,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1210 u96 96),Z2317,Z3427⟩,⟨Z516,(R Z1477 u125 125),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3715⟩,⟨(R u71 Z720 71),Z1746,Z2808,Z3909⟩,⟨Z996,Z2011,(R (R Z3101 u122 122) u123 123),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4020 u100 100),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1074 6),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3246⟩,⟨⟨(R u65 Z408 65),(R Z4120 u60 60),(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1318 u122 122),(R u126 Z2374 126),Z3524⟩,⟨Z577,Z1534,(R Z2646 u123 123),Z3782⟩,⟨Z845,(R (R Z1825 u44 44) u52 52),Z2843,Z3937⟩⟩,⟨⟨⟨Z164,Z4042,Z164,Z164⟩,(R u7 Z1116 7),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3321⟩,⟨⟨Z453,Z4157,Z453,Z453⟩,(R Z1373 u123 123),Z2419,Z3599⟩,⟨(R Z630 u69 69),Z1578,Z2736,Z3828⟩,⟨Z905,(R u6 Z1923 6),(R (R Z2880 u52 52) u64 64),Z3957⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4063,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),(R (R Z2271 u100 100) u112 112),Z3378⟩,⟨Z484,(R Z1427 u96 96),(R u48 (R Z2457 u44 44) 48),Z3656⟩,⟨(R u70 Z677 70),(R (R Z1661 u41 41) u49 49),(R u50 Z2766 50),Z3896⟩,⟨Z954,(R u7 Z1977 7),Z2910,Z3979⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4086,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1249 121),(R Z2327 u125 125),Z3436⟩,⟨Z525,Z1481,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3721⟩,⟨(R u71 Z727 71),Z1752,Z2812,(R Z3915 u100 100)⟩,⟨Z1002,Z2023,(R u61 (R u57 Z3118 57) 61),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4006,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1032,(R (R Z2062 u100 100) u112 112),(R u126 Z3199 126)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4104 u100 100),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1263 u81 81),(R u48 Z2333 48),Z3491⟩,⟨(R (R Z551 u28 28) u44 44),(R u32 Z1492 32),Z2624,Z3758⟩,⟨(R u48 Z746 48),Z1772,Z2819,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4027,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1089 70),Z2156,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z421,Z4128,Z421,Z421⟩,Z1339,(R u48 Z2385 48),Z3568⟩,⟨(R Z604 u5 5),(R u32 Z1539 32),(R (R Z2694 u100 100) u114 114),Z3789⟩,⟨(R u50 Z860 50),Z1880,Z2849,Z3944⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4048,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1127 7),Z2214,Z3335⟩,⟨⟨Z463,Z4164,Z463,Z463⟩,Z1409,Z2425,Z3616⟩,⟨(R u6 Z650 6),(R u32 Z1589 32),(R Z2748 u125 125),Z3854⟩,⟨Z921,(R u70 Z1946 70),Z2886,Z3962⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4071,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 Z1172 32),Z2303,Z3386⟩,⟨Z503,Z1457,(R u121 Z2525 121),Z3670⟩,⟨(R u7 Z694 7),Z1704,(R u126 Z2787 126),Z3902⟩,⟨Z979,(R u71 Z1997 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4010 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1051 u69 69) u81 81),(R u121 Z2102 121),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z370 1),(R (R Z4110 u60 60) u100 100),(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R u48 Z2342 48),Z3509⟩,⟨Z560,Z1513,Z2633,Z3762⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R Z1796 u97 97) u100 100),Z2833,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4032,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1097 70),(R Z2167 u122 122),Z3295⟩,⟨⟨Z433,Z4135,Z433,Z433⟩,(R (R Z1347 u28 28) u59 59),(R u48 Z2389 48),Z3574⟩,⟨Z616,(R u32 Z1544 32),(R u61 Z2702 61),Z3805⟩,⟨(R (R Z894 u81 81) u114 114),(R (R Z1900 u69 69) u97 97),Z2855,Z3948⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4053,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1142 71),(R Z2221 u123 123),Z3351⟩,⟨Z472,Z1416,(R Z2431 u112 112),Z3620⟩,⟨(R u70 Z664 70),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2753,Z3875⟩,⟨Z942,(R u70 Z1951 70),Z2896,Z3970⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4076,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1190,Z2309,Z3415⟩,⟨Z510,Z1465,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3710⟩,⟨(R u7 Z706 7),(R (R (R Z1742 u97 97) u100 100) u114 114),(R Z2802 u114 114),Z3906⟩,⟨Z990,(R u71 Z2003 71),Z3098,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4016,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1069 6),Z2117,Z3231⟩,⟨⟨(R u65 Z402 65),Z4117,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1307,(R u126 Z2363 126),Z3515⟩,⟨Z569,(R u126 Z1525 126),(R Z2642 u123 123),Z3776⟩,⟨(R u1 Z795 1),(R Z1821 u44 44),Z2838,Z3932⟩⟩,⟨⟨⟨Z161,Z4037,Z161,Z161⟩,(R u70 Z1103 70),Z2188,Z3318⟩,⟨⟨Z442,Z4153,Z442,Z442⟩,(R Z1370 u123 123),Z2394,Z3579⟩,⟨Z625,Z1573,Z2730,Z3825⟩,⟨Z900,(R u6 Z1918 6),Z2859,Z3952⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4059,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),Z2259,Z3373⟩,⟨Z478,(R Z1423 u96 96),(R u48 Z2444 48),Z3652⟩,⟨(R u70 Z673 70),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u50 Z2759 50),Z3884⟩,⟨(R Z950 u81 81),(R u7 Z1971 7),Z2907,(R Z3974 u60 60)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4081,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1213 u96 96),(R Z2323 u125 125),Z3432⟩,⟨Z519,(R Z1478 u125 125),Z2594,Z3716⟩,⟨(R u71 Z721 71),Z1748,Z2809,Z3910⟩,⟨Z998,(R u48 Z2016 48),(R (R Z3102 u122 122) u123 123),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4021,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1076 6),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3247⟩,⟨⟨(R u65 Z409 65),Z4122,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1319 u122 122),(R Z2377 u112 112),Z3530⟩,⟨Z578,(R u32 Z1535 32),Z2678,Z3783⟩,⟨(R u50 Z849 50),Z1852,Z2844,Z3938⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4043,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1118 7),(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨⟨Z454,Z4158,Z454,Z454⟩,(R Z1374 u123 123),Z2420,Z3602⟩,⟨Z633,Z1579,Z2738,Z3829⟩,⟨Z907,(R u6 Z1925 6),(R (R Z2881 u52 52) u64 64),Z3958⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4065 u100 100),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1156 71),(R (R Z2274 u100 100) u112 112),Z3380⟩,⟨Z490,Z1428,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3658⟩,⟨(R u70 Z679 70),Z1693,(R Z2777 u62 62),Z3897⟩,⟨(R (R Z973 u28 28) u52 52),(R u7 Z1978 7),Z2911,Z3980⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4087 u60 60),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1252 121),(R Z2328 u125 125),Z3437⟩,⟨Z526,(R u32 Z1482 32),(R (R Z2617 u49 49) u52 52),Z3722⟩,⟨(R u71 Z729 71),Z1754,Z2813,(R Z3916 u100 100)⟩,⟨Z1003,(R u48 Z2025 48),(R u61 (R u57 Z3122 57) 61),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4007,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1034,(R u121 Z2093 121),(R u126 Z3200 126)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4107 u100 100),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1269,Z2334,Z3500⟩,⟨(R (R Z552 u28 28) u44 44),(R u32 Z1493 32),Z2626,Z3759⟩,⟨(R u48 (R u32 Z749 32) 48),Z1789,Z2823,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4028,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1091 70),Z2161,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z424,(R Z4129 u60 60),Z424,Z424⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),(R u48 Z2386 48),Z3569⟩,⟨Z610,(R u32 Z1540 32),(R (R Z2696 u100 100) u114 114),Z3791⟩,⟨(R u50 Z863 50),Z1881,Z2850,Z3945⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4049,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1129 7),(R Z2217 u123 123),Z3337⟩,⟨⟨Z466,(R Z4166 u60 60),Z466,Z466⟩,Z1410,Z2427,Z3617⟩,⟨(R u6 Z651 6),(R u32 Z1590 32),(R Z2750 u125 125),Z3861⟩,⟨Z929,(R u70 Z1947 70),Z2888,Z3967⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4072,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1174 32),Z2304,Z3388⟩,⟨Z504,Z1459,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3696⟩,⟨(R u7 Z695 7),(R u50 Z1705 50),(R u126 Z2788 126),Z3903⟩,⟨Z981,(R u71 Z1999 71),Z3095,Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4013,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z1053 u69 69) u81 81),(R u121 Z2106 121),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z4112 u100 100),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2360,Z3510⟩,⟨Z562,(R u126 Z1514 126),Z2636,Z3763⟩,⟨(R u48 (R u32 Z758 32) 48),Z1800,Z2834,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4033,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1099 70),(R Z2168 u122 122),(R u126 Z3301 126)⟩,⟨⟨Z434,Z4136,Z434,Z434⟩,Z1350,(R u48 Z2390 48),Z3575⟩,⟨Z618,Z1547,(R Z2723 u49 49),Z3808⟩,⟨(R (R Z895 u81 81) u114 114),(R (R Z1901 u69 69) u97 97),Z2856,Z3949⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4054,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1144 71),(R Z2222 u123 123),Z3352⟩,⟨Z473,Z1417,(R Z2432 u112 112),Z3625⟩,⟨(R u70 Z667 70),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u50 Z2754 50),Z3880⟩,⟨(R Z945 u81 81),Z1952,Z2897,Z3971⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4078 u100 100),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1196,Z2311,Z3424⟩,⟨Z512,Z1466,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3712⟩,⟨(R u71 Z714 71),(R (R (R Z1743 u97 97) u100 100) u114 114),Z2806,Z3907⟩,⟨Z993,(R u71 Z2004 71),(R (R Z3099 u122 122) u123 123),(R Z3991 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4017,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1071 6),Z2135,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z403 65),Z4118,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1312,(R u126 Z2365 126),Z3517⟩,⟨Z574,(R u126 Z1526 126),(R Z2644 u123 123),Z3778⟩,⟨(R u1 Z804 1),(R (R Z1823 u44 44) u52 52),Z2840,(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z162,Z4038,Z162,Z162⟩,Z1105,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3319⟩,⟨⟨Z450,Z4154,Z450,Z450⟩,(R Z1371 u123 123),Z2399,Z3589⟩,⟨(R Z627 u69 69),Z1575,Z2732,Z3826⟩,⟨Z902,(R u6 Z1920 6),Z2862,(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4060 u60 60),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),Z2265,Z3375⟩,⟨Z480,(R Z1424 u96 96),(R u48 Z2450 48),Z3653⟩,⟨(R u70 Z674 70),(R u1 Z1644 1),(R u50 Z2760 50),Z3885⟩,⟨Z951,(R u7 Z1973 7),Z2908,Z3977⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4084,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1214 u96 96),(R Z2325 u125 125),Z3433⟩,⟨Z521,(R Z1479 u125 125),Z2613,Z3718⟩,⟨(R u71 Z723 71),Z1749,Z2810,Z3911⟩,⟨Z1000,(R u48 Z2019 48),(R u61 (R u57 Z3116 57) 61),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4022,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1077 6),(R (R Z2143 u44 44) u58 58),Z3257⟩,⟨⟨(R u65 Z411 65),Z4123,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1320 u122 122),Z2382,Z3563⟩,⟨Z579,(R u32 Z1536 32),Z2680,Z3784⟩,⟨(R u50 Z854 50),(R Z1874 u5 5),Z2845,Z3940⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4044,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1120 7),Z2200,Z3328⟩,⟨⟨Z457,(R Z4159 u60 60),Z457,Z457⟩,Z1403,Z2421,Z3613⟩,⟨(R u6 Z644 6),(R Z1581 u96 96),Z2739,Z3830⟩,⟨Z911,(R u70 Z1938 70),(R Z2882 u52 52),Z3959⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4066,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1158,(R (R Z2275 u100 100) u112 112),Z3382⟩,⟨Z493,(R Z1449 u25 25),(R (R u48 Z2459 48) u64 64),Z3660⟩,⟨Z682,(R u50 Z1696 50),(R u126 Z2781 126),Z3898⟩,⟨(R (R Z975 u28 28) u52 52),(R u71 Z1988 71),(R u121 Z2942 121),Z3981⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4089,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1255 121),Z2329,Z3439⟩,⟨Z527,(R u32 Z1483 32),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3724⟩,⟨(R u71 Z730 71),Z1757,Z2814,Z3917⟩,⟨Z1004,(R u48 Z2028 48),(R u61 (R u57 Z3123 57) 61),Z4003⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
