import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2475392 : Store4 := (node (node (node (node (node (lf 286739) (lf 855785096552431766) (lf 13355938164155175485482) (lf 286739)) (node (lf 120407194837147) (lf 17114325175) (lf 1974385) (lf 120407194837147)) (node (lf 3557138469) (lf 14027432139) (lf 3227927) (lf 3557138469)) (node (lf 1433647) (lf 8389369933) (lf 3375461) (lf 1433647))) (node (node (lf 647199) (lf 11584834534455804051498) (lf 7584194637) (lf 647199)) (node (lf 10537361557) (lf 5033746499) (lf 208915598770236) (lf 10537361557)) (node (lf 100616656707747) (lf 13893198023) (lf 3309867) (lf 100616656707747)) (node (lf 12819226791) (lf 17114587343) (lf 3309935) (lf 12819226791))) (node (node (lf 801725406134829203) (lf 68723570860061) (lf 62129856929871) (lf 801725406134829203)) (node (lf 6375858207) (lf 1695943) (lf 17114579134) (lf 6375858207)) (node (lf 1400875) (lf 6107586627) (lf 3277117) (lf 1400875)) (node (lf 3959873587) (lf 15772475619) (lf 3375485) (lf 3959873587))) (node (node (lf 100615985488019) (lf 16980091037) (lf 132507192090799) (lf 100615985488019)) (node (lf 2885984291) (lf 129206509478091) (lf 3383707) (lf 2885984291)) (node (lf 3288703019) (lf 121510733373595) (lf 3375445) (lf 3288703019)) (node (lf 11363464596172608782372) (lf 1612345298024710182) (lf 1490998) (lf 11363464596172608782372)))) (node (node (node (lf 1597587) (lf 3825655861) (lf 1071986469458690218) (lf 1597587)) (node (lf 102815008776339) (lf 105015911309471) (lf 1085498367919587536) (lf 102815008776339)) (node (lf 94569275629730) (lf 15906611405) (lf 3162395) (lf 94569275629730)) (node (lf 7449485359) (lf 121510666272924) (lf 3506533) (lf 7449485359))) (node (node (lf 1695919) (lf 11584834533905444192282) (lf 139104396091627) (lf 1695919)) (node (lf 12684894365) (lf 1017924579749298371) (lf 16980476124) (lf 12684894365)) (node (lf 127005875314855) (lf 16040714439) (lf 3375413) (lf 127005875314855)) (node (lf 62125695672361) (lf 193520355475536) (lf 3457393) (lf 62125695672361))) (node (node (lf 1946329107) (lf 12685107381) (lf 62129856897071) (lf 1946329107)) (node (lf 14966595743) (lf 15503777987) (lf 3195139) (lf 14966595743)) (node (lf 58827831861283) (lf 5570600981) (lf 3547567) (lf 58827831861283)) (node (lf 3959840787) (lf 15772442787) (lf 3473789) (lf 3959840787))) (node (node (lf 100066162565266) (lf 69823216705591) (lf 140203907735759) (lf 100066162565266)) (node (lf 11476967587) (lf 129207314800843) (lf 3244301) (lf 11476967587)) (node (lf 7315267629) (lf 122060489179290) (lf 3490133) (lf 7315267629)) (node (lf 11363464596172608667668) (lf 1044962122311188646) (lf 131956831289446) (lf 11363464596172608667668)))) (node (node (node (lf 17717067785) (lf 101717107974313) (lf 1941613) (lf 17717067785)) (node (lf 981871590655615122) (lf 855787295642878112) (lf 811091) (lf 981871590655615122)) (node (lf 30239724216359) (lf 6376005711) (lf 3457315) (lf 30239724216359)) (node (lf 4228243495) (lf 6376087583) (lf 3424615) (lf 4228243495))) (node (node (lf 1812127763) (lf 855787295844155546) (lf 139104127639725) (lf 1812127763)) (node (lf 14832607389) (lf 565315) (lf 139104060407996) (lf 14832607389)) (node (lf 127005875364007) (lf 7583965261) (lf 3506485) (lf 127005875364007)) (node (lf 11879686313) (lf 193520221159456) (lf 3424627) (lf 11879686313))) (node (node (lf 3557007381) (lf 103916399665325) (lf 61030076833839) (lf 3557007381)) (node (lf 12819095703) (lf 1908945) (lf 3293443) (lf 12819095703)) (node (lf 129204227498147) (lf 1531274456344330260) (lf 3162443) (lf 129204227498147)) (node (lf 12148170899) (lf 195720318304324) (lf 3408255) (lf 12148170899))) (node (node (lf 1261038683465875464) (lf 69823216672799) (lf 131407411994799) (lf 1261038683465875464)) (node (lf 15235113123) (lf 5436448843) (lf 3162383) (lf 15235113123)) (node (lf 11611234469) (lf 6241869853) (lf 3440987) (lf 11611234469)) (node (lf 846776247694688404) (lf 132506789404841) (lf 1966192) (lf 846776247694688404)))) (node (node (node (lf 1417373) (lf 34638710399003) (lf 8389501035) (lf 1417373)) (node (lf 6241361941) (lf 103366442483872) (lf 1859763) (lf 6241361941)) (node (lf 56628540137507) (lf 6375989319) (lf 3457321) (lf 56628540137507)) (node (lf 16040468655) (lf 14967070927) (lf 3391851) (lf 16040468655))) (node (node (lf 10403094675) (lf 33539064504365) (lf 1135039063399170220) (lf 10403094675)) (node (lf 6375612447) (lf 56630151012419) (lf 210015244501054) (lf 6375612447)) (node (lf 26940786663461) (lf 131955422773452) (lf 3522871) (lf 26940786663461)) (node (lf 3691421747) (lf 811043) (lf 3252619) (lf 3691421747))) (node (node (lf 1237015) (lf 12685058221) (lf 69826438291503) (lf 1237015)) (node (lf 270365) (lf 58829979639883) (lf 3449251) (lf 270365)) (node (lf 129205167022243) (lf 51133398278171) (lf 3342667) (lf 129205167022243)) (node (lf 12550824099) (lf 195720318058532) (lf 119858042454056) (lf 12550824099))) (node (node (lf 50031738740763) (lf 12819325087) (lf 140203773452463) (lf 50031738740763)) (node (lf 3557072931) (lf 7315529805) (lf 3293455) (lf 3557072931)) (node (lf 15906250925) (lf 1024093) (lf 3408225) (lf 15906250925)) (node (lf 11437260579666835947542) (lf 1925227) (lf 11437260579666835947542) (lf 11437260579666835947542))))) (node (node (node (node (lf 548899) (lf 855784546461073558) (lf 131407546245291) (lf 548899)) (node (lf 102814874558611) (lf 17114325167) (lf 1657386792662171728) (lf 102814874558611)) (node (lf 95119098552483) (lf 13758980293) (lf 3375385) (lf 95119098552483)) (node (lf 3288719403) (lf 8389369885) (lf 3391845) (lf 3288719403))) (node (node (lf 148439304618014) (lf 11584834534455804051482) (lf 7584194605) (lf 148439304618014)) (node (lf 12684861595) (lf 5570617411) (lf 208915598639164) (lf 12684861595)) (node (lf 127004935774371) (lf 14966972619) (lf 3178801) (lf 127004935774371)) (node (lf 16040452263) (lf 17114587295) (lf 3375473) (lf 16040452263))) (node (node (lf 1220629) (lf 68723570810925) (lf 62129856929839) (lf 1220629)) (node (lf 10805829787) (lf 15503843527) (lf 140203706269886) (lf 10805829787)) (node (lf 32438613270563) (lf 6107586579) (lf 3277119) (lf 32438613270563)) (node (lf 3691405347) (lf 15504007363) (lf 3391869) (lf 3691405347))) (node (node (lf 10671546515) (lf 139100905971885) (lf 140203907735783) (lf 10671546515)) (node (lf 3422855203) (lf 129206375243971) (lf 3227913) (lf 3422855203)) (node (lf 3020251173) (lf 122060556427466) (lf 3391829) (lf 3020251173)) (node (lf 11363464596172608782356) (lf 13208364209366475784230) (lf 1523770) (lf 11363464596172608782356)))) (node (node (node (lf 1597603) (lf 3825655849) (lf 1071986469458493610) (lf 1597603)) (node (lf 120409073901723) (lf 140200551866551) (lf 1085498367919587504) (lf 120409073901723)) (node (lf 1368103) (lf 8707854109071898132676) (lf 3195163) (lf 1368103)) (node (lf 3154468903) (lf 138553297830044) (lf 3539301) (lf 3154468903))) (node (node (lf 13825851550) (lf 105015911211163) (lf 132507057873101) (lf 13825851550)) (node (lf 14832378013) (lf 1613893) (lf 16980476092) (lf 14832378013)) (node (lf 100617059360931) (lf 16040845519) (lf 3391797) (lf 100617059360931)) (node (lf 1369121227842879528) (lf 1585318752055590944) (lf 3482023) (lf 1369121227842879528))) (node (node (lf 3556941843) (lf 12685107373) (lf 69826572574799) (lf 3556941843)) (node (lf 10671579287) (lf 15503843527) (lf 3219847) (lf 10671579287)) (node (lf 10994520702001000833058) (lf 186923151409220) (lf 3211591) (lf 10994520702001000833058)) (node (lf 12282405043) (lf 1053968771877191842) (lf 3506557) (lf 12282405043))) (node (node (lf 3825475605) (lf 69823216705583) (lf 140203907735727) (lf 3825475605)) (node (lf 11476983971) (lf 129207314768067) (lf 3260685) (lf 11476983971)) (node (lf 4094009381) (lf 1810525) (lf 3539285) (lf 4094009381)) (node (lf 846777897163571364) (lf 1071984270166769830) (lf 1884262) (lf 846777897163571364)))) (node (node (node (lf 368669) (lf 12416639145) (lf 7584194667) (lf 368669)) (node (lf 1286173) (lf 104466222612656) (lf 811059) (lf 1286173)) (node (lf 56628003282983) (lf 7449747535) (lf 3522851) (lf 56628003282983)) (node (lf 7449468967) (lf 8523604047) (lf 3457383) (lf 7449468967))) (node (node (lf 5570256915) (lf 846779546229620890) (lf 139104396091597) (lf 5570256915)) (node (lf 1302559) (lf 630853) (lf 69826438225983) (lf 1302559)) (node (lf 819750800968704162) (lf 1513271052884099148) (lf 3522869) (lf 819750800968704162)) (node (lf 16174686377) (lf 843875) (lf 3473779) (lf 16174686377))) (node (node (lf 99516339626131) (lf 103916399665309) (lf 69826438324303) (lf 99516339626131)) (node (lf 14966841503) (lf 1044949476048404616) (lf 3326211) (lf 14966841503)) (node (lf 129205167038635) (lf 186923151294484) (lf 3195211) (lf 129205167038635)) (node (lf 12550856883) (lf 195720318304292) (lf 3441023) (lf 12550856883))) (node (node (lf 1269787) (lf 11732412989545260630046) (lf 140203773485263) (lf 1269787)) (node (lf 1351717) (lf 5167996997) (lf 3211535) (lf 1351717)) (node (lf 12684992683) (lf 6241869901) (lf 3490139) (lf 12684992683)) (node (lf 846777897163456660) (lf 15638257833) (lf 2064508) (lf 846777897163456660)))) (node (node (node (lf 1679517) (lf 33539064487963) (lf 7315742797) (lf 1679517)) (node (lf 6241624093) (lf 1597507) (lf 1851570) (lf 6241624093)) (node (lf 56628540203047) (lf 7449862223) (lf 3162411) (lf 56628540203047)) (node (lf 11745452199) (lf 17114587355) (lf 3441003) (lf 11745452199))) (node (node (lf 10403111059) (lf 33539064504349) (lf 1957999) (lf 10403111059)) (node (lf 2080595991) (lf 179225630400578) (lf 1720444884026638398) (lf 2080595991)) (node (lf 10920724719606218145828) (lf 745555) (lf 3359035) (lf 10920724719606218145828)) (node (lf 3959857203) (lf 7181492323) (lf 3449251) (lf 3959857203))) (node (node (lf 3691175955) (lf 12685058205) (lf 110620845065368920025317422) (lf 3691175955)) (node (lf 10805821596) (lf 58829979607107) (lf 3482023) (lf 10805821596)) (node (lf 837765199746654370) (lf 12765570287955625001034) (lf 3178833) (lf 837765199746654370)) (node (lf 12550824083) (lf 1892455) (lf 1376296) (lf 12550824083))) (node (node (lf 50031738707987) (lf 17114325179) (lf 8855513644349823500462) (lf 50031738707987)) (node (lf 29140078370853) (lf 6241755205) (lf 3326223) (lf 29140078370853)) (node (lf 12684992677) (lf 761885) (lf 3440993) (lf 12684992677)) (node (lf 855785096552530086) (lf 61030211084331) (lf 855785096552530086) (lf 855785096552530086))))) (node (node (node (node (lf 141841429446674) (lf 1515577) (lf 130307900137643) (lf 141841429446674)) (node (lf 120407060603027) (lf 17114325151) (lf 1657386792662171696) (lf 120407060603027)) (node (lf 99517145063587) (lf 14832738507) (lf 3424537) (lf 99517145063587)) (node (lf 3288719399) (lf 139103053766861) (lf 3424613) (lf 3288719399))) (node (node (lf 1433759) (lf 11584834534455803985946) (lf 8389501005) (lf 1433759)) (node (lf 14832345243) (lf 13624713411) (lf 1711436585126035516) (lf 14832345243)) (node (lf 100617059377319) (lf 16040714443) (lf 3211569) (lf 100617059377319)) (node (lf 16040583343) (lf 6376104017) (lf 3408241) (lf 16040583343))) (node (node (lf 3556941843) (lf 68723570810909) (lf 69826572574823) (lf 3556941843)) (node (lf 10805829783) (lf 1892551) (lf 3162371) (lf 10805829783)) (node (lf 58827831877675) (lf 6241804357) (lf 3309887) (lf 58827831877675)) (node (lf 3691405331) (lf 15504007331) (lf 3416479) (lf 3691405331))) (node (node (lf 12282159251) (lf 139100905971869) (lf 132507192058063) (lf 12282159251)) (node (lf 87650737709102135901454371) (lf 129207314784459) (lf 3178765) (lf 87650737709102135901454371)) (node (lf 7315234859) (lf 122060556427418) (lf 3424597) (lf 7315234859)) (node (lf 11363446580124630417428) (lf 1071984270166999238) (lf 1785946) (lf 11363446580124630417428)))) (node (node (node (lf 13020446866) (lf 3825639465) (lf 1062978719843958954) (lf 13020446866)) (node (lf 120409073868947) (lf 140200551833775) (lf 1085498367650955440) (lf 120409073868947)) (node (lf 30239321546787) (lf 1695823) (lf 3277083) (lf 30239321546787)) (node (lf 4228243499) (lf 1826911) (lf 3359079) (lf 4228243499))) (node (node (lf 1204243) (lf 855787295844221098) (lf 132507057873069) (lf 1204243)) (node (lf 12684861589) (lf 5167947843) (lf 16980345020) (lf 12684861589)) (node (lf 127005338427555) (lf 8781650092566125297862) (lf 3424565) (lf 127005338427555)) (node (lf 1369155862660481064) (lf 193520355475488) (lf 3359091) (lf 1369155862660481064))) (node (node (lf 3557007381) (lf 12685107357) (lf 69826572574767) (lf 3557007381)) (node (lf 12819095707) (lf 1908935) (lf 3227907) (lf 12819095707)) (node (lf 10994736874783114616866) (lf 186923151409172) (lf 3227975) (lf 10994736874783114616866)) (node (lf 12550840499) (lf 7315677221) (lf 3359103) (lf 12550840499))) (node (node (lf 1261025489326342152) (lf 69823216705567) (lf 140203773485287) (lf 1261025489326342152)) (node (lf 15235080355) (lf 981897982156300482) (lf 3293453) (lf 15235080355)) (node (lf 7315234853) (lf 761947) (lf 3359067) (lf 7315234853)) (node (lf 846777897163571348) (lf 1071983720075411622) (lf 131957099724906) (lf 846777897163571348)))) (node (node (node (lf 630813) (lf 12416622761) (lf 68727060930667) (lf 630813)) (node (lf 4093911069) (lf 104466222547104) (lf 679987) (lf 4093911069)) (node (lf 56628540153895) (lf 5302214727) (lf 3309863) (lf 56628540153895)) (node (lf 7449600047) (lf 8523603999) (lf 3539303) (lf 7449600047))) (node (node (lf 82814444134824463330082835) (lf 855786745484361882) (lf 139104396091565) (lf 82814444134824463330082835)) (node (lf 2214846491) (lf 13691822274) (lf 210015244632158) (lf 2214846491)) (node (lf 1035923583082487970) (lf 16174948559) (lf 3424567) (lf 1035923583082487970)) (node (lf 1080961229026328744) (lf 876643) (lf 3506547) (lf 1080961229026328744))) (node (node (lf 10470203538) (lf 139100906021045) (lf 69826438324271) (lf 10470203538)) (node (lf 1318945) (lf 1663051) (lf 3350935) (lf 1318945)) (node (lf 129204361715875) (lf 14899789974) (lf 3244363) (lf 129204361715875)) (node (lf 12282388643) (lf 195719646969892) (lf 3473791) (lf 12282388643))) (node (node (lf 50029859676187) (lf 12819325111) (lf 140203773485231) (lf 50029859676187)) (node (lf 29139809902627) (lf 7315497035) (lf 3244303) (lf 29139809902627)) (node (lf 15906218155) (lf 8389369947) (lf 3318163) (lf 15906218155)) (node (lf 1499191) (lf 16175145129) (lf 2080894) (lf 1499191)))) (node (node (node (lf 1679533) (lf 34638576115755) (lf 7315742765) (lf 1679533)) (node (lf 85837127663781805736280084) (lf 4765294659) (lf 2072701) (lf 85837127663781805736280084)) (node (lf 10847144907794660253730) (lf 14027448523) (lf 3195179) (lf 10847144907794660253730)) (node (lf 12819226795) (lf 14967070879) (lf 3457387) (lf 12819226795))) (node (node (lf 12013723795) (lf 68723570860085) (lf 62129856929895) (lf 12013723795)) (node (lf 4228112411) (lf 1630403) (lf 17114710238) (lf 4228112411)) (node (lf 97318121824421) (lf 680003) (lf 3391803) (lf 97318121824421)) (node (lf 3557187619) (lf 6913024035) (lf 3187075) (lf 3557187619))) (node (node (lf 30238650327059) (lf 16980091061) (lf 132507192090855) (lf 30238650327059)) (node (lf 1335331) (lf 12175256455500821782594) (lf 3514795) (lf 1335331)) (node (lf 1053937981860438178) (lf 12765570287955625000986) (lf 3211601) (lf 1053937981860438178)) (node (lf 1482805) (lf 1612349146651181126) (lf 139649252048936) (lf 1482805))) (node (node (lf 10404368998033204142098) (lf 12819292335) (lf 9372026984762097385646) (lf 10404368998033204142098)) (node (lf 3020234789) (lf 7315497029) (lf 3424531) (lf 3020234789)) (node (lf 15906218149) (lf 8389369933) (lf 3490145) (lf 15906218149)) (node (lf 855785096552530070) (lf 13355938164705535475786) (lf 855785096552530070) (lf 855785096552530070))))) (node (node (node (node (lf 1335443) (lf 31339772813353) (lf 1071986469458690250) (lf 1335443)) (node (lf 120409073885339) (lf 105015911309487) (lf 1657386792661942320) (lf 120409073885339)) (node (lf 99517413531813) (lf 15906480331) (lf 3490073) (lf 99517413531813)) (node (lf 4228259887) (lf 139103053766813) (lf 3457381) (lf 4228259887))) (node (node (lf 1695903) (lf 11584825526706189451290) (lf 8389500973) (lf 1695903)) (node (lf 10805813397) (lf 13624729795) (lf 139104127525053) (lf 10805813397)) (node (lf 127005338443943) (lf 14966972615) (lf 3309873) (lf 127005338443943)) (node (lf 62125695688745) (lf 6376005665) (lf 3441009) (lf 62125695688745))) (node (node (lf 172051) (lf 11658617006051033448476) (lf 62129856897103) (lf 172051)) (node (lf 12819112095) (lf 13893165251) (lf 3187075) (lf 12819112095)) (node (lf 58827831894059) (lf 6241804309) (lf 3350935) (lf 58827831894059)) (node (lf 3959840803) (lf 15772442819) (lf 3441021) (lf 3959840803))) (node (node (lf 12282224791) (lf 1564735) (lf 132507192058031) (lf 12282224791)) (node (lf 11208532131) (lf 129206509461699) (lf 3195149) (lf 11208532131)) (node (lf 3288703013) (lf 120960977551514) (lf 3473749) (lf 3288703013)) (node (lf 11363464594523139899412) (lf 1071984270166999206) (lf 128658296356966) (lf 11363464594523139899412)))) (node (node (node (lf 1122313) (lf 12416639157) (lf 1071985919098699946) (lf 1122313)) (node (lf 837756402579759250) (lf 140200551833759) (lf 1085497268139327664) (lf 837756402579759250)) (node (lf 56627600613411) (lf 5436465223) (lf 3490077) (lf 56627600613411)) (node (lf 7449468971) (lf 8523604059) (lf 3408231) (lf 7449468971))) (node (node (lf 1812111379) (lf 855787295844221082) (lf 139104127639757) (lf 1812111379)) (node (lf 14832345237) (lf 5167947843) (lf 139104060407996) (lf 14832345237)) (node (lf 127005875298467) (lf 7583965263) (lf 3473717) (lf 127005875298467)) (node (lf 11879702697) (lf 1585318752055590944) (lf 3391859) (lf 11879702697))) (node (node (lf 434197) (lf 16980091067) (lf 69826438324327) (lf 434197)) (node (lf 14966579355) (lf 1908933) (lf 3260675) (lf 14966579355)) (node (lf 10994736881380318609451) (lf 186922480205844) (lf 3342663) (lf 10994736881380318609451)) (node (lf 12148170915) (lf 7315431461) (lf 3383707) (lf 12148170915))) (node (node (lf 1261038684136980500) (lf 69823216672815) (lf 131407411994831) (lf 1261038684136980500)) (node (lf 12013887651) (lf 1053955576194228418) (lf 3326221) (lf 12013887651)) (node (lf 7315365933) (lf 8389369947) (lf 3391835) (lf 7315365933)) (node (lf 828761849185206420) (lf 16175145191) (lf 1917034) (lf 828761849185206420)))) (node (node (node (lf 147339658756124) (lf 1531963) (lf 62129722712109) (lf 147339658756124)) (node (lf 4093878293) (lf 104465954111648) (lf 203416228479026) (lf 4093878293)) (node (lf 56628003266595) (lf 6375989323) (lf 3408169) (lf 56628003266595)) (node (lf 11879702695) (lf 69825364451359) (lf 3359083) (lf 11879702695))) (node (node (lf 10134659219) (lf 1548349) (lf 1080994218401956012) (lf 10134659219)) (node (lf 4228128799) (lf 1630279) (lf 210015244632126) (lf 4228128799)) (node (lf 1384489) (lf 16174948557) (lf 3473719) (lf 1384489)) (node (lf 1466419) (lf 811075) (lf 3539315) (lf 1466419))) (node (node (lf 12080873621) (lf 139100906021037) (lf 69826438291535) (lf 12080873621)) (node (lf 270367) (lf 58829979623499) (lf 3416479) (lf 270367)) (node (lf 129205167055019) (lf 1794139) (lf 3293515) (lf 129205167055019)) (node (lf 12282388627) (lf 1603340847549022244) (lf 3506559) (lf 12282388627))) (node (node (lf 50031738724379) (lf 12819325103) (lf 140203773452495) (lf 50031738724379)) (node (lf 2751766563) (lf 5436448837) (lf 3260687) (lf 2751766563)) (node (lf 11879686309) (lf 761933) (lf 3375457) (lf 11879686309)) (node (lf 11437260579666835947558) (lf 131957033582760) (lf 11437260579666835947558) (lf 11437260579666835947558)))) (node (node (node (lf 13691617436) (lf 34638576115739) (lf 8389533805) (lf 13691617436)) (node (lf 10805813403) (lf 5033730115) (lf 208915598770268) (lf 10805813403)) (node (lf 10847144912193109418018) (lf 16040730831) (lf 3244331) (lf 10847144912193109418018)) (node (lf 16040452267) (lf 140202699612319) (lf 3285391) (lf 16040452267))) (node (node (lf 12013756563) (lf 68723570860077) (lf 69826572574827) (lf 12013756563)) (node (lf 6375596059) (lf 15503777987) (lf 17114710206) (lf 6375596059)) (node (lf 8560118009301034123428) (lf 679955) (lf 3440955) (lf 8560118009301034123428)) (node (lf 3557187603) (lf 7181459523) (lf 3219847) (lf 3557187603))) (node (node (lf 1252030385236402194) (lf 16980091053) (lf 132507192090831) (lf 1252030385236402194)) (node (lf 2617548835) (lf 12175328513094859710530) (lf 3547567) (lf 2617548835)) (node (lf 1417261) (lf 122610379350171) (lf 3342673) (lf 1417261)) (node (lf 29140480991253) (lf 1612349146651181094) (lf 1474612) (lf 29140480991253))) (node (node (lf 102815008792731) (lf 12819292319) (lf 9372022478413690945710) (lf 102815008792731)) (node (lf 3557105701) (lf 7315628109) (lf 3162391) (lf 3557105701)) (node (lf 8707709976289488486564) (lf 8389369885) (lf 3514795) (lf 8707709976289488486564)) (node (lf 828762948696850582) (lf 13355938164705535475754) (lf 828762948696850582) (lf 828762948696850582))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171a2fbc12907d1 0x17ee24f85f989b2 0x13ca2fec4f30045 0x1401184c90b7e) (w 0x180608c811b0bff 0x17da301c269096d 0x92411745f78932 0x10bc00f4605839a)) (q (w 0x16f427246078862 0x14304c017098a 0x131626280048c17 0x5c273c4cb09cd) (w 0x7a279c4f30c1b 0x404304460f870a 0xf0424d4609800a 0x184e26d85868c23))) (q (q (w 0xd3230ac08d06c9 0x16ac2c946178086 0x11a623484bc8b27 0x165a30cc1a50055) (w 0x10641fe45978b9e 0x104c1ff461b876a 0xca430c461d876a 0x187e0c1814a8c33)) (q (w 0x132c26483b70009 0x188619d84968997 0x1632311c3b307a5 0x8f40f046258b9e) (w 0x97425546278376 0x15362dc854c8c53 0x174a315c2c507d1 0x138429d462d8b76)))) (q (q (q (w 0xf52317c2210a77 0xe6c1aa46318766 0x18d62e785cc8c67 0x14c22b1c5c50ac5) (w 0x18de0f285690afe 0x18e62c385ab0acd 0x13742b4463b869e 0x18f612f801e89bb)) (q (w 0xa6226fc4df0a65 0x83c0fe45338366 0x9ec302463f8396 0x190e2e285c28c83) (w 0x19161cc82e906d1 0x121228cc4db0a31 0x191e2e684e10b46 0x8ba324c1d303f9))) (q (q (w 0x107c311464b849e 0x192e0e9864a8c9b 0x8ba285c5bf0a15 0x16f4284464f839a) (w 0x194631684b68a13 0x7a283c57f0a0d 0x17142c14653886a 0x14ae2e2852a8b07)) (q (w 0xaa189c3130969 0x18d42bb46558342 0x196616283e48caf 0x11de1d084770979) (w 0xf7a324c2750c91 0xf8232dc3b3088a 0xecc1ee465d8766 0x1592330c4450cbf))))) (q (q (q (q (w 0x17e429646638bf2 0x199e21986528ccb 0x1602334c433091d 0x115c25a466b8c6a) (w 0x19be12e84ac8cdb 0x135601184d509f5 0x13ee0e6824903d5 0x14ca338c1af0521)) (q (w 0xc441894533842a 0x19ce20f84a08627 0x9cc27b859f0a85 0x18d42e044f78046) (w 0x12ea33ac49f0a87 0xf9233bc4e10b9a 0x161c1ea46798782 0xfb226dc56709b6))) (q (q (w 0x11941f245678216 0x19ee0d982928b0f 0x194e05583090ca5 0xf9233ec43b0969) (w 0x9740f6467f8586 0x1a0e14084c08d03 0x130e141846b0985 0xa52307c3870c1d)) (q (w 0x183a342c0c501a2 0x97e25484ab04be 0x7c343c2610959 0x97c21a84330c1e) (w 0xfa423381328d13 0x1a2e00582c907ca 0x1194346c0670055 0x1a2c1f2835508ce)))) (q (q (q (w 0xb2c2c3468b8592 0x130414286188b0f 0x84c0fd468f897a 0x119c09683e68d23) (w 0x18f6130863c825b 0xad201ec03d00d1 0x1542152c2a50606 0xb5c30542b58b7a)) (q (w 0xd6c03b807b05b6 0xc0e0a2814906ba 0x15461e885fb0b09 0x127a2fdc04f03c5) (w 0x131c26246938832 0x131e31d83d0898b 0x5a31dc04f0699 0xfcc1f244e589ca))) (q (q (w 0x1a5e14084be8d2b 0xb72026c04d03c5 0xbd620083ff05ea 0x1ba279c4f30045) (w 0x16fc264469981b2 0xed420983d08993 0x7dc32885348d37 0x1a7e20c84a08d3b)) (q (w 0xed420d82b307a1 0xcf419f860a8d43 0x1a961bc849e8d47 0x1612353c44f07bd) (w 0x4e424245f98bf2 0x1aa622783dc8273 0x1384355c58107a5 0xf2c24d46ad8b9a)))))) (q (q (q (q (q (w 0x1abe1da83d28797 0xfb2358c12f07d1 0x10fc25a46b3825e 0x1ade078849a8d6b) (w 0x16b627085ad092d 0x1ae61d9811907bd 0x174c35dc5bb0b21 0x14d62dd85348d7b)) (q (w 0x4541ef46bf8ba6 0x1b0e02781e48d83 0x164426c85d30969 0x1b1607f862289b3) (w 0x1b1e21e83bb07b9 0x12d2364c6430af1 0x1b3624f86cb8a86 0x168a367c5430945))) (q (q (w 0x120c2e686d18b9e 0x135c2e1849e8b9b 0x13842e0849e89af 0x8f425144e18b1a) (w 0x1b4e20a849e8b87 0x7e22bec57f0af9 0x9a40e084b90d7e 0x195e32b83ac8d7f)) (q (w 0x1aba27ac4f50045 0x74424d46d58826 0x16a62d585a88daf 0xf9a36cc26703f5) (w 0x18b42d846db8246 0xecc2228497096a 0xfe01f808e8c5b 0x14e236ec41f0905)))) (q (q (q (w 0x2541d645398a92 0x107c2708660812b 0x14162dd850489c3 0x126a2c2c5bb0b09) (w 0x135c2d246df83a6 0x16ec2b244d78906 0x136e26d834a8acb 0x13c2370c1bb03c1)) (q (w 0xed42f344f18b7a 0xe8c26046e38766 0xa0c25f428f851e 0x16d2373c46b0dcb) (w 0x15a62b486210afe 0x1522d7c5af092d 0x2b60f781eb015a 0x1ac22c8c6510b21))) (q (q (w 0x17343014621878a 0xdfc04a84a28b9b 0x10da04ac5c70af6 0x88a328c01b0032) (w 0x7ea358c1c104d2 0xecc1ef46e98252 0x1bb617382a88dd7 0x36a2c6c6d10b19)) (q (w 0x8b204fc0c3013e 0x113c25a40c382b2 0x1bbe1b7849e8da3 0x19e2378c24f0955) (w 0x139c2924679858a 0x1b4a273c1ab002e 0x132400246f386de 0x1bd624883d08993))))) (q (q (q (q (w 0x13b600b857509d9 0x9c437bc3950971 0xdfc12284a284e3 0x1bee0ba815c8df3) (w 0x8b2278c4f10045 0x181c25546fd82a6 0x10ac216801e8dff 0x12ac32984ac8857)) (q (w 0x16662e28598885b 0xd9a296c5bb0a59 0x16ac2ce4653880a 0x1c06174832c8b3b) (w 0xc7e245831f091d 0xfb2381c4290955 0x74c37447058596 0x187e0b0861e8e0f))) (q (q (w 0x12096c3c50259 0x133c00244cd899a 0x13462688004899f 0x5a002c4d30009) (w 0x13a400b44d389d6 0x5e277801689d3 0xd2011c4f90045 0x143c04e403589fa)) (q (w 0x13ae28980e4813b 0x125a072c51101c9 0x16c424b44ef8b66 0x13f62da849689f3) (w 0x39224bc5b7092d 0x15fc2b940e58b56 0x2762bf809c8a1f 0x15b2275c54909d5)))) (q (q (q (w 0x171429e45118b9e 0x14f62e2856e8a27 0xd22a4c5c50b5d 0x16ec27c40358b76) (w 0x13fe2de84fe89f3 0x147228dc5bd0a35 0x16fc2a9451d8b7e 0x138e2dc84e28aa7)) (q (w 0x1332280c5b90a01 0x167c26744cd8b72 0x134e2cf84d2899f 0x13422abc5750aad) (w 0x15d401144d18aea 0x162a380048047 0x192a00bc547002d 0xf0c345454784ea))) (q (q (w 0x15be07e86228adb 0x7bc0f6817b0211 0x15ce07f862682f7 0x7f22bac6650941) (w 0x39429b457f80ca 0x167e1e3849a8a6f 0x17b22d5c2690971 0xf422d7c41f0832)) (q (w 0xff22d8c6e30832 0xeec35345b3887a 0x16de1f783e48b6b 0x16e60ac842b0811) (w 0x16ee198832f09e5 0x16f61d083a30055 0x7da2dfc36f0bc9 0x15942b845c58382))))))) (q (q (q (q (q (q (w 0x189e159834a8b9f 0x8e426284e506ee 0xedc1dc80510096 0x14ac2a481e50dc2) (w 0x153a325c1bb0ac6 0x15242e8468b800a 0xc0c1ff46a78b56 0x1522384c5110b2e)) (q (w 0x1ec305470b8376 0x9b413584f28e1b 0x1c462e884b48e1f 0xd32389c26903f1) (w 0x139238ac04f06da 0x4542da42b5856a 0x8e407d81e08e2f 0xd0e1a184cc81f7))) (q (q (w 0x1c6619e833f0989 0x179438ac33b0e29 0x18ea38dc5d30aca 0x83431bc04f0c6e) (w 0xd7410c81e28e3b 0x15842b5851109be 0x6ec106804f0c76 0x179425c836d0676)) (q (w 0x1c7e22286028433 0x1c6c10c838f0bc9 0x12441a483d48433 0x6ec07d471b83ca) (w 0xdec1bb860c81f7 0x86610c85da8e43 0x17d2325c0ff0c95 0x10fc30142198432)))) (q (q (q (w 0x1c9622e83e48e47 0xf6210cc2190bbd 0xcc424143d981fe 0xb241f647278842) (w 0x32606482948e53 0x1360dd823b0099 0xefe19e83bf09f1 0x121424181a70b75)) (q (w 0x7e605d81f8834f 0x1cae111807306c9 0xd2a396c3130751 0xd4a156c33d055a) (w 0x17f427287210566 0x63c114472f89e2 0x133428684f500fa 0x1c6c32544cf899e))) (q (q (w 0x174c2e885850a5a 0x10a42f8464b8376 0x12bc22a844d0bde 0x1b8439082370bfa) (w 0x13ca398c36b01f6 0x88c1148239031e 0x1cc39885290a76 0xdac1bd837706ca)) (q (w 0x64c09d47318376 0x6ec36141898312 0x64c07284ce8e67 0xcfc34c872f031e) (w 0xd3402c8491067a 0x17ac162804f06aa 0xd5c12f84110d8a 0x141c294853b0376))))) (q (q (q (q (w 0x14bc309853109ba 0x183c39541938e66 0x14ec0c9815f0472 0x6ec39887330a52) (w 0x12dc1c68393072a 0x64e07f864b0972 0x36419f805f00dd 0x17f4390872f0e3a)) (q (w 0x1be02784f50a02 0x594362811f0275 0x1cc11381610286 0x57c11c860f06ca) (w 0x14ec26e850700de 0x14a429886130a32 0x8c28a87330a5e 0x5960dd838d0726))) (q (q (w 0x4ea12fc3b50bdd 0xecc08f845b0352 0x47e2d683b50772 0x1f42668143044d) (w 0x8e408f833d067e 0x13d40dd806f0026 0x142c01185a10a2a 0x1374283853b0bfa)) (q (w 0x14bc29485310a32 0x59425a83570e66 0x17c2009c0ff0c96 0x12d4009844b0d12) (w 0x9ac07f864b02ca 0x176c0c9826d04d2 0x1be165802a8027 0x4e2ed820d0025)))) (q (q (q (w 0x17d208fc5ad0d55 0x1322009c2190026 0x18ec09dc33d067e 0x4c2f941438e42) (w 0x5961dc84ca8027 0x13220c9c3ef0cb1 0x177a10cc4e5055a 0x8642fe40138026)) (q (w 0xe4c396421989e2 0x3d402582190473 0x1b8402680fb03c6 0x9ac13681bb047a) (w 0x18d42e3852d0aca 0x170c2e5857d0b82 0x3ee2ed820d06f2 0x170c2e3852d0ae5))) (q (q (w 0x164c277421986f2 0x3ee07d8012855b 0xb2e19f804b0699 0x79c1a680f50275) (w 0x142c165807d00a2 0x15940dd823d0bfa 0xde42e185c70a5a 0xe4c1ca85db06ae)) (q (w 0xb2e02881e681eb 0x12dc25c818f01e9 0x14ec31a82230442 0x8f41bc85c30b82) (w 0x18bc29440f58376 0x4c07d80f4831f 0x1774106821881eb 0x17aa07ac01301ea)))))) (q (q (q (q (q (w 0xc403e40fb889e 0x86400940318176 0x18ea05dc20d0bb6 0x170c2e385650676) (w 0x4c05d85d906de 0x109c250401381ea 0x13ca07ac23f0177 0xea411c823f05f2)) (q (w 0x9ac13684a3093e 0x70438942198972 0x116e213856e847f 0x177a265c4570d71) (w 0x5a40d540138026 0x7ea267c483090e 0x33c1b345018256 0x146603b835c8a17))) (q (q (w 0x15ce0ea83c90935 0xd8a28cc3710a31 0x14442bb450b8a16 0x176611e86728b43) (w 0x17ea2eec66503c5 0xcec1a545fb841a 0xcc417e84828c5f 0x138e27184e885fb)) (q (w 0xf7a325c57d075d 0x188a332c3bd021e 0x4e632d841f0272 0x128a280c1d50a01) (w 0xb2a1bfc37f0482 0x12da165c1bb0476 0x113425b4673887e 0x13ba355c26b0d33)))) (q (q (q (w 0x19ac35a46e18c26 0x3fc36a466b8d36 0x1b5626e84fc8d37 0x1c4e2e0851106b5) (w 0x17f238ec33b06b9 0x1cae18c87218182 0x1212396c0cb00d1 0x6440c3865b0b1a)) (q (w 0x1caa2c6c445083e 0x26c273472f8c1a 0x12140b582fb030a 0x196c09c849f0942) (w 0x190c2d4862307a2 0x17442ea85850d76 0x11141d9841f0ba6 0xc6414e82ba8273))) (q (q (w 0x17241d2849e853b 0x153c14e83d10c26 0xecc20f848309aa 0xc6425b858d0182) (w 0xa762228139096a 0xbec04d816b0e5d 0x188c1e8849f0942 0x169c2d285850c86)) (q (w 0x12d41d9841f053a 0x111409c84b70b1a 0x169c1d28482853b 0xa741ee84e10d76) (w 0xecc2228139096a 0x6f42a44139883e 0x90c05d429d8772 0x13861e087248177))))) (q (q (q (q (w 0x18222c6c10b0db1 0x1b841e8460981f2 0xf4c24981e08db3 0x1a6a0f0c5850a5a) (w 0x1bea249c3b50dc2 0x193e3278233033a 0x5ce11781730469 0x1b861318265003d)) (q (w 0xd9a357c1010d5d 0x16b42e043238646 0xacc158860a8df7 0x1cbe13d84c08e4b) (w 0x78a398c46d097d 0xee426245758aea 0xf3c1a943b7876e 0x64a39ac1e50e67))) (q (q (w 0x9f4100419388ba 0x9b437b4737824a 0x1ce6124822c8def 0x9ec39dc24f0459) (w 0x134c2a082468e7b 0xa7e14f82dc848f 0xd741338073045d 0x18722a0c38f0972)) (q (w 0x1324395473f887e 0x1d0618c83dc8e57 0xd323a1c12707d5 0x128a3a2c33b06ea) (w 0xc44199474786ea 0xcfc2a443b18762 0x30427b4749838a 0x1d360d081348e97)))) (q (q (q (w 0x2de05b80b90971 0x2e61b1832b080d 0x1d3e174845f080d 0x64a3a8c44f096d) (w 0x84c10041938782 0x3e40de81e48403 0x84c13a87068ea7 0x1d5607b860a8e0f)) (q (w 0x6241ef40fd81fa 0x15bc3aa41898226 0x644395456f8c46 0xacc15886088e57) (w 0x1c8618887208c13 0x12aa3aac0ab01b5 0x2941184757886a 0xc8c1b247598162))) (q (q (w 0x7dc21d85668647 0x123a0fbc2690c06 0x11e4372448f8366 0x159e14284c088f3) (w 0xfc4093c12707cd 0x181c13284ac8eb7 0xd061a083428ebb 0x1a621a1c50f0bad)) (q (w 0x94c00f4187830e 0x564206425184a2 0x143e004805484a7 0x1a660ff874d03f9) (w 0x181a3a6c41307f9 0x6cc245426184c2 0x1d860e6849a8ebf 0x1542369c3790da5)))))))) (q (q (q (q (q (q (q (w 0x15741994763883e 0x1d9e212849e8ecb 0x8ca3b4c41907a5 0x35c1d6476b811a) (w 0x19f631a867c8edb 0x120a3b7c2eb06c5 0x1ba2188c3110636 0x9bc25b431b8426)) (q (w 0x108c2724771889a 0x1bd637a834a8ee7 0x116425b81910dd5 0x1dde12784b08eeb) (w 0x37e1dc80df07a5 0x39e00380e70159 0x7ea3bcc27b097d 0x160c37a477b8242))) (q (q (w 0xae41ee46f58ac6 0x3a408442b9899a 0x1dfe11e84a08efb 0x78a3c0c3930cd9) (w 0x15d20f1c04f0412 0x9a42e24575847a 0x19fe33f802a8f07 0x1cda396c03b0e59)) (q (w 0xf2412947378426 0x1d6e233875a84a7 0x1d32354c3bb0d51 0x75c2bf474d876a) (w 0x1abe20e86ae8aff 0x7da2d8c3f90b61 0x68c01541f78382 0x186606886188f0b)))) (q (q (q (w 0x12f23c3c475097d 0x1e261d0847388e6 0x1e1a23ac4750dc9 0xab436346e5851a) (w 0xc741808338855b 0xce601d808e863b 0x127a363c0190715 0xc1417746fb8df6)) (q (w 0x9041d3809c85df 0xb7403d80490a32 0x154c09d84c90c3e 0x60c2dd85fd0a3a) (w 0xac40708163065e 0x1a841e98483090a 0x172c20c83b50ec6 0x14442d485c70b0a))) (q (q (w 0x167430e861b0b82 0x2761bc86930b92 0x1a4a0b1c2d50c35 0x174425d43a78d96) (w 0x1a86134861f8a92 0x10641da83790aa1 0x1b2e0a083fe8aa3 0x32092c1250d21)) (q (w 0x21c119406380c6 0xce606583388f0f 0x572315c3f30c55 0xbb2173c00b05ce) (w 0x12a2176c321054e 0x6740ad475d8eba 0x1e3635e86ea8f17 0xce20d1c1a30265))))) (q (q (q (q (w 0xda43198363014a 0x18641f3478f864a 0x1a4a30cc1ff07d2 0xed43b4479186f2) (w 0x119416183ea8ed3 0xcfc300479387de 0x5bc1234601867a 0x117c230802a82df)) (q (w 0x1e2e115878a8f2b 0x7a279c2d709e5 0xaa125c24d0496 0x10cc370415582aa) (w 0x16d2126c4ad0952 0x1bf2219c44f09b2 0x96400f425784ae 0x4a40ff425984b6))) (q (q (w 0x101c078815a84b7 0x5dc0da40f18816 0xf9c098867e82b7 0x6d632186ee82ef) (w 0x2b402a80190211 0xf141e1800c815b 0x1bf6057805489b3 0x1be098806f06a9)) (q (w 0xaa3cbc6cb0459 0xaa3ccc47108de 0xd5213fc27f04fa 0x19426c479b80ca) (w 0x1e7613a822e89b3 0xb4a3cfc2c90019 0x68409942a5854a 0x1de03b870c8343)))) (q (q (q (w 0x7ba169c10703e5 0x98c3ab41ef8932 0x6bc13e829684c7 0xab61dd82ac852f) (w 0x1146089845107bd 0x1c3606880cb0469 0x17ba3abc2510f0d 0x83c0f540fb81f6)) (q (w 0x1e861dd83de8f0f 0x1022047c0a1011d 0x17c23d1c1a5033a 0xe404741398272) (w 0x1e96107817a811f 0x12e23d3c1cb0d01 0x4c2f147a98ba2 0x177c0dd82228f57))) (q (q (w 0x4e42f547ad8bc6 0xd9a09cc5f50be6 0x7b2115c40b0456 0x72c3d247af841e) (w 0x2bc05881f08f4b 0x7cc0e880548f63 0x23400647b383d6 0x1ede0a9840c8f6b)) (q (w 0x17a62f4844f0bd9 0x17a4222843f0bcd 0xd9c067808e8bcf 0x554204408f86c6) (w 0x1d5414a40cf8792 0x17a608381ea82ab 0x10322f6c5f90efd 0x323aac407033e)))))) (q (q (q (q (q (w 0x7042f047b9806e 0xa5604f82948f77 0x89c111818d0299 0x121c0b48482831b) (w 0x72c10881ea82d3 0x2e617480b88447 0x121201dc03b0019 0xe341b14227882a)) (q (w 0xd9c285803e882b 0x1ef609881fa807f 0x11f6203875508f9 0x191e35a843f0c8d) (w 0x323dfc5e70969 0x76c00647c183b2 0x30e0ec80c28f87 0x142c05c87550055))) (q (q (w 0x142e07f85da8173 0x1da23aac24b0461 0x113c1d347c58bf2 0x17ba3e3c5ef0bd6) (w 0x1b1a3e4c5eb0d52 0xc141c546c7803a 0x185411783690162 0xaf41544615811a)) (q (w 0x1f3635d87c88f97 0x11f233ac675096d 0xbac15484070652 0x1dae0ed876a88fb) (w 0x1f023cec1d30f39 0x101417582330ed6 0xb341aa47c186ce 0x169c35d86a8859b)))) (q (q (q (w 0x1752188c3110632 0x180c2f047cf8b3a 0x1f4e13f81fc8fa3 0x1a4c1b5816306c5) (w 0x1da20b1c5990c86 0x83c0fd47d581fe 0xa8c15d47d78396 0x87420042a38632)) (q (w 0xa8c15d84ef0542 0x13d42a2854d04e6 0x87618c80c10046 0x26c18a82b5053d) (w 0x1a7c30d82fb02d6 0x16141d387690b62 0x17442cc86430ba6 0xc5c14f409b896a))) (q (q (w 0xacc21283d082d7 0x43c15d83e084e7 0x5c43be40038006 0xad61be8766853f) (w 0x7a17dc2e50615 0x1164375430b82a6 0x21c18541138226 0x9440e6822f045a)) (q (w 0xc2e2ad833284a3 0xf421f0c37f0e1d 0x156c19982b305f2 0xeb41d480b709e2) (w 0x151618783dc8803 0x156e1e382eb0f95 0x9cc30dc5f90d49 0x94c3da4767884a))))) (q (q (q (q (w 0xcd416087008efb 0x9e4015470188be 0x1e2c322427984ee 0x94c115840b0d8e) (w 0x8ae13c82e908be 0x55c1e3874f0055 0x8b4172877d0116 0x92411582510c0a)) (q (w 0x5341124251839a 0x1aec29d80730006 0xe2c2e385c106ca 0x1834049837f0482) (w 0x186a001c51d07f2 0xa0a6c45b084e 0xe2fe84f50a9a 0xc22c85910225))) (q (q (w 0x42c0fd40038766 0x1aec0e5820f0dd6 0xf8413485c70bc2 0x8961c982670966) (w 0xb941b483390599 0xe5411280030036 0x178c3b3838d0726 0x17cc1d9814d04a2)) (q (w 0xea2001c5eb0bb6 0x9fc2f0401b8666 0x157c00d84570d82 0x190c2be837f002e) (w 0x174c2e885d70d76 0x8961bc82670972 0x172c2c2857d0801 0x12e422c83e10b8e)))) (q (q (q (w 0xecc3b38379096a 0x5c2af801a8483 0x175c321857d06fe 0x1d9c1bc82410ba2) (w 0x1f5a120c14d0766 0x1b0437585e10216 0x115c33685d30d76 0x120438082250482)) (q (w 0x8960a683b30ece 0x99c2f0820f0afd 0xae2120c4b90b56 0x157c00d84570cca) (w 0x15f41bf801709d2 0x17442eb86bb0c86 0x3401682410ba6 0xe640158461019e))) (q (q (w 0xde4240855b073a 0x8940a683b30ece 0x176c12885e30006 0xe2f982cf0bd6) (w 0x94c06182e50495 0xccc05b83ae8037 0x55c01540b78bfa 0x18543228235073a)) (q (w 0x156c006808d03b6 0x4c2f1822b0036 0x15ba001c003059e 0x9cc34982b10706) (w 0x160c32187490b62 0x10641d987170b1e 0x1d4418c874a8027 0x163c2e887c908a2))))))) (q (q (q (q (q (q (w 0x85c0b185ef0bd6 0x17bc009844f0766 0x6e1c685eb0bb6 0x17442da858d0ea1) (w 0x83c0e581630b1e 0x17bc00985e1089e 0x1b12009c38d0bd6 0x178c00985df0bda)) (q (w 0x10642ed85eb0036 0x1f22009c5f30bde 0x113c04d84b50d7a 0x4e00985eb0bde) (w 0x1a241ab85f30006 0x1aec08985fc8007 0x1d9c0a685c70c1a 0xecc1c983950d4a))) (q (q (w 0x2da00dc0930822 0x15f42ae81130cda 0x172c30686bb0c6a 0x1d9c0a685c70b82) (w 0x10441d986a506f2 0x176c2f9801b0126 0xc240842b0bd6 0x1a241ab85f30026)) (q (w 0x7343ab801e8007 0x40c0a8817e8027 0xac23080ce8037 0x1392046c3c90e9e) (w 0x6c006409b8176 0x1a8a05bc1530ed6 0x33e1a9834b00a2 0xf82001c3f50005)))) (q (q (q (w 0x77c1a7410381ea 0x5460ea877a8227 0x58e31e82130cf5 0x320edc54f0545) (w 0x84c0efc1510afe 0x9a40b185e0844b 0x1c02a416384ce 0x14ac38d85488457)) (q (w 0x165c2c042418b06 0x9460dd85ac8497 0x163a129c19d045d 0x34c06442b98482) (w 0xe00185f48193 0x29e05380a903d9 0x1eca069c0030271 0x9743078387020e))) (q (q (w 0x194c0094319842a 0xbac0064013810e 0x10c40098053011e 0x974258842f0c0e) (w 0x7ac0f981cf011f 0x10543df433384ba 0x7c2c083070c6a 0xecc079810707a6)) (q (w 0x1d3219cc4110bd6 0xd2e16a85d10b32 0x1e9c1f0c7d10bc5 0x181c217808f0026) (w 0x18d412e84b10862 0x3cc08283d30b02 0x9742588411042a 0x180a009c2150666))))) (q (q (q (q (w 0x178c2f0803f0696 0xce427d822303d6 0x12c400985ef0ca2 0x111412e82150632) (w 0xfdc2f585f10766 0x34a009c0d30006 0x1c2c388403f8962 0x2dc1e3847c811f)) (q (w 0x2de127860f0362 0xc6630781b10525 0x194166835f0081 0x14b439a404183ae) (w 0x82430185d30aca 0x32166c1bb009e 0x1784020c55b0082 0x2dc00d85e3059a))) (q (q (w 0xe1c02b863d0362 0xfdc1b583850c1e 0x111400985df01a6 0xb3c2f580030be2) (w 0x1bd40268608859b 0x174c2e8852d0482 0x178401682090c06 0xdac2ad8041001a)) (q (w 0x15c2f1801b0376 0xb3405b863d0362 0xfdc1c2860f070e 0xecc00985df01a6) (w 0x17ac00185f1088a 0xb4417d4041859e 0xb3c069803f0c7a 0x18241e8403f8082)))) (q (q (q (w 0x21c3e040418c46 0x120c1d2863a80af 0x1c2c2d685a50ac2 0x17fa05bc1bb011e) (w 0xac006818101ba 0xd941748081010a 0xe341c9839506c6 0x1061d980408103)) (q (w 0x12d41c6876f0101 0xcfc02085810c6a 0x15c2f180b7067a 0x24c20884450766) (w 0xfc303838704c2 0x17c400985df01a6 0x1caa01fc5eb0006 0x1f2432d81bd037e))) (q (q (w 0x18d431285ad096e 0x131c1a682b10ac2 0x104c2f584450766 0x1f342cd40578bde) (w 0x5042a5861d0576 0x3cc07c817f0276 0xcf42f785eb088a 0x18040c8821c8103)) (q (w 0x165c25b87c90cb6 0x160430986350c4a 0xe5402b808107a6 0x17ac22283b30726) (w 0x18ea040c5ef0826 0x159429180df0e32 0x174c0c281ab0b0a 0x104c21986d10c8e)))))) (q (q (q (q (q (w 0x6c40278081010b 0xe14307863d02be 0x17bc2f5813706d6 0x6440a187208103) (w 0x196c25b848301f2 0x17542d286230d5e 0x16642c285650d76 0xb543a6859b0b3a)) (q (w 0x104c222838d06c6 0x6ac0a18524816f 0x16142b286af01be 0x1b4432385d3030a) (w 0x2de20980b70866 0x34c1fb81370102 0x17bc00985df0bd6 0x20600185f1007e))) (q (q (w 0xa54109823107c1 0x129c25b82670632 0x376307817502f2 0x3e406fc68b0575) (w 0x161435d86230f92 0xcf419f80dd0ba6 0x13c042839300ae 0x4dc1b5860f02be)) (q (w 0x17bc20985eb088a 0xfc2f78081016e 0x4c2f585f10bbe 0x34c00183f7026e) (w 0x4e02586088007 0x112437581850909 0x17d201fc5930b52 0xe6c25e40038006)))) (q (q (q (w 0xf1c17580b880af 0x11ac14684be8103 0x2de0d88290810b 0x2e610a810503e5) (w 0x1e3a069c3bb0b65 0x9423d40dd8652 0x41c1114143804e 0xa0c142802a820f)) (q (w 0x4e028801282bf 0x1a20bac2070bbd 0xc2421c41798012 0x6163cd800c82ff) (w 0x6dc24a861703d9 0xe405080548323 0x286284807c80ab 0x6462e985650321))) (q (q (w 0xf7a0dbc307086d 0xb9a08bc449022e 0x83c3d342078052 0x5ae179816a843b) (w 0xa5a130c3c90b71 0xf1435942958426 0xb360dd8574852f 0x193a08bc3bd022d)) (q (w 0xc1c17642cf839a 0xac0ce840f0f46 0x12f41d1865507da 0x15c1e0873108ee) (w 0x404311405788da 0xcdc334419d8846 0xb9e2ce84ee85a3 0x1a9a176c5430b55))))) (q (q (q (q (w 0xbee1d981c18382 0xeb20bfc6c702fd 0xc661bd830781b2 0x13320b9c17302b9) (w 0x1b5431d4329838a 0xce62ee84a28667 0xd92054c0a901b5 0x8ca177c36905de)) (q (w 0x824361425384a6 0xd7e02781e68697 0xffa0f1c1b903c5 0x1e141f243a38776) (w 0x1f3c25b43bd87d2 0x10fc20983b507fa 0xc9419082968793 0x66c0cf83e6852f))) (q (q (w 0x5ce0b9823487bf 0xc9e193832b07c9 0xaa1f0c6cf0969 0xe6c397412d825a) (w 0x2b6056817a87cf 0x159a093c471024d 0xe6c260439f873e 0x161432643ed8506)) (q (w 0x17bc20c85f287ef 0x102e06b85ba8803 0xa9e19082a705dd 0xa3409581d50405) (w 0xa3615383688257 0xa92153c3f30e85 0x6a424242a5863a 0x5c40ae42ef882e)))) (q (q (q (w 0xc761e2817a82e3 0x18ca075c0eb0265 0x33606880cd051a 0x3461f6839f0055) (w 0xfb401580cd0981 0x37425e40cd8736 0x3361f3839b019a 0xe6c066847301a1)) (q (w 0x3460a083a2819b 0x177a06ec43f0e99 0x7a099c5e3059a 0xa12cc25905a6) (w 0x12641544003819a 0xaa61b88306851b 0xb3607f841f03c1 0x1dca169c1290c55))) (q (q (w 0xdc05643078842 0x68c1f4403782f6 0xdb419d8636815b 0x68e30384b082f7) (w 0x1502190c41f0ddd 0x12e21b8c6350a22 0x1bea0cac4b5032a 0xb0c2db439b8676)) (q (w 0x119c232802a8587 0xfc40d9813e873f 0xfb621f85f087cf 0x19ba20ac2c506a9) (w 0x14c0be801f0612 0x8540e8868103d6 0x4f414c405384ba 0x12643cf80ab07d2))))))))) (q (q (q (q (q (q (q (q (w 0x7cc0f680b904b2 0x85433783090dfa 0x14e02983f304ba 0xef2055c38f05d9) (w 0x5f408440b9864e 0x5f638986ee827b 0x29c06d41eb86de 0x1bbc3318744814f)) (q (w 0xa660dc834a81b7 0x12aa176c38f0d99 0x17dc12d43278ca2 0xef610986488697) (w 0x10321f4c46f0e09 0x8ca192c409064a 0xabc3064409839a 0x151424142af8992))) (q (q (w 0x136430c440d888e 0x4a41f886e904b6 0x73c0e8800c84b7 0x7461a1835c839f) (w 0x1e24372828f0055 0xc9e1328326851f 0xd0e1d6840b0751 0x1732056c0ad07c9)) (q (w 0xe5c0b5440b887e 0x52c29085570046 0x184006416b862e 0x8bc077815c80c3) (w 0x11fa077c0a50eb2 0xd6a013c027004a 0xb6427943178b9e 0x105e091862a872f)))) (q (q (q (w 0x5ea20cc5690e29 0xe84234417b8372 0x6e407f811e8743 0xbb61b782ec823f) (w 0x1086015846f0cfd 0x10820ecc1d90f85 0xde431d4127824e 0x1b5c2cf800c8843)) (q (w 0x1a600380688847 0x242003c0070121 0xb400640098012 0x2460eb800c805b) (w 0x3201cc0390019 0x224006406580ca 0x36041800c8113 0x1032041c1d50121))) (q (q (w 0x3043d640918766 0xf143dc40bf817e 0x3e415740c18786 0x7560b283d307a2) (w 0x90208ec5150239 0x7920ebc491092a 0x1db2157c1bf0096 0x84c14943d1872a)) (q (w 0x75c14e440d8502 0x16f426041d781f2 0x53c072415f82be 0x7ee30c81fa829f) (w 0xa7633684570e81 0xee01d80cb0011 0xee01d80cb000d 0x1222065c4630ef1))))) (q (q (q (q (w 0x1f4a217c3ef066a 0x4141f344318396 0x122c18f847e87cf 0x10ce19a802a863f) (w 0x19221bc49d0801 0xf0436f44398786 0xa24143802a888f 0xfdc2e34287845a)) (q (w 0xbc0b242898642 0xb7a017c76306a2 0x154c01782f30562 0x65422580bd0bfa) (w 0x171c2b284b50972 0x107c24f85c10c6a 0xfc4001402f86ba 0xbce1f8875e8007))) (q (q (w 0x1afa1fbc6430bb1 0x16fc25144498412 0x113e0668643047a 0x152402283b70135) (w 0x128c04c877f05fe 0x6ec11e81e70c86 0x19439b40458a56 0x204191808d0056)) (q (w 0xd6403e85e50166 0x134c286836b00e6 0x128c1a38044811b 0x6ec11e81e70c86) (w 0xc28540458a56 0xc405f84488007 0x85c358803300fa 0x134c286851303ba)))) (q (q (q (w 0x8f425182ff02da 0xc602286430efe 0x2040c6802d0119 0x48420080f90d3e) (w 0xc42f08213027e 0x176c1e681b30a92 0x1be4276852101fe 0x6ec2df83570006)) (q (w 0x5b420880f30a26 0x128c17f836b008a 0x190c24e877f047a 0x113c2fa83f70be2) (w 0xc610a84fa8007 0x1eba019c3b10759 0x61c0d540458396 0x23631e87028103))) (q (q (w 0x10a420384890602 0x1e1a04cc3c108ba 0x7a04dc1cb04ba 0x138c008400d801a) (w 0x2fe1c086268023 0x8f42e3852d06bd 0xfbc04c41218b86 0xecc1da85eb0bde)) (q (w 0x5b61fa875e8133 0x178c0dd82370bf5 0x6ec2d68529049e 0x179419d824f0bc6) (w 0x123a04cc0990d12 0xcdc04c85db07ea 0x177c255863d0852 0x7a04cc4290c52)))))) (q (q (q (q (q (w 0x54c044807f05c6 0x70c194407f82b2 0x1a0c04285bc8113 0x5de1cf8176810b) (w 0xb4c1a586210871 0x63616283f30426 0xba0d5c4c30055 0x170431a85110d6a)) (q (w 0xcec20f817d093e 0xe840d5402f86ea 0x79e28787b88357 0x49e1f983c1024d) (w 0x178c2f582fb0bc1 0x1eec2f142e38bea 0xbfe216853285f7 0x1782050c0a109c9))) (q (q (w 0xe5a0bac5db02ea 0xbec2d643018a32 0xca61f685ee8647 0xc219bc437093d) (w 0x9fc3384031820a 0x34a1a3c0290426 0x1aec2cc83dd062a 0xc4425a85d30ba2)) (q (w 0x103a188c3bb088a 0x13d218ac3c108de 0x1684154434b8a9a 0x9940f642a98a32) (w 0x11c07e4265815e 0x7cc10a85db069a 0xac4159862301e6 0xc8c36c85810ac2)))) (q (q (q (w 0x17aa0f9c2fb0766 0x11432081f300ae 0x24c1b584ab0822 0x12b437f80a5015e) (w 0x11606685e50676 0xcec2f583b30665 0x178c0dd80cd0bca 0x1d6420184be8127)) (q (w 0x177c02b809304f6 0xdac25586ff008a 0x6640aa4045895a 0x12fc26081430b7a) (w 0x1a40bc83ca8127 0x16f43478355007a 0x24c14282810506 0x57a01ec4ad008a))) (q (q (w 0xf4022c47908ee 0x1a60e68738807b 0x12da049c28d03b1 0x112c2fe41798f1a) (w 0x7ce1a582ba8333 0x9ee12e80530961 0x472141c2c70dd9 0x144305411d89a2)) (q (w 0x28c01d404b8096 0x3ae0cd80ea850b 0x197c35c809101bd 0xc2a06fc58f0b4a) (w 0x1a72146c31309e2 0xf2a088c44d0222 0x195c2d542c78a1e 0x2f427b430b871e))))) (q (q (q (q (w 0x12e40ca878106ba 0x2f61c786350a22 0x10f41c882df03d5 0x24406f85590bfa) (w 0xac415980050992 0x1aec2d4803f038a 0x190c37d876301c6 0x107c14485c70b92)) (q (w 0x24619d83790642 0x2420cac5110e39 0x13342aa40918766 0xb5c1b9835a8513) (w 0xc8e011852685af 0x5ba1a5c3c10ec1 0x127c251821905f2 0x171c2e980950752))) (q (q (w 0x73c21140958af6 0x1d7c063839e82df 0x31e0d982930a66 0x91a10cc2850459) (w 0x3142184097812e 0x72c13f8291014e 0x109430640c5841e 0xb84103800c848f)) (q (w 0x55c0a9807f0056 0xa1c1428234801b 0x19c1aa407f83a6 0x1e0518006840f) (w 0x29a142c25d0e05 0x83c31f829100ce 0x97417f40a78396 0x6ae2b381aa850f)))) (q (q (q (w 0x6ae0d586e70b79 0x7c40f682150211 0x57a149c249039a 0x1ca20afc78908ea) (w 0x80404180670f32 0x4a41f4827f0636 0xa2416e40678782 0x4a630687648107)) (q (w 0x72c0ff80e70d31 0x7fe39384e481cf 0x3ae07581a10461 0x1792074c0e902e1) (w 0x8403e4171819a 0x8b4003823480fb 0x6401d40078e1a 0x1f5201dc17302ba))) (q (q (w 0x176c2ef86f30bf2 0x1e942f885f30bde 0x4d41e180390196 0x179424d80ed02e6) (w 0x74c1458203019a 0xec10c4039877a 0x1adc003403b82e6 0x33414580390076)) (q (w 0x67c34b400783a6 0x334014828b00fe 0x28c0044039800e 0x4c411682350796) (w 0xe4101812b0336 0x74c0668007004a 0xbc41d440078516 0x10940da81eb0af2))))))) (q (q (q (q (q (q (w 0xe603282028013 0x152c15d830f099d 0xb8c19e813b0a4a 0xee2fa85eb088a) (w 0xf1409883c30071 0x1f3c30e40398932 0x17c42f585ef0da2 0x126412d40658bce)) (q (w 0x28e1b485e480ff 0x105a065c3630bc9 0x56400640cd878a 0x3b610a8258801b) (w 0x10ba095c4650585 0x83c218413188ca 0x5661e38282826b 0xb5a092c27d0249))) (q (q (w 0x2c407741738676 0x3be0dd81208163 0x442081c2b50205 0x854063411184de) (w 0x261be8008818f 0xf0c00582c90159 0x2b617285e48017 0x1792090c2eb0bc9)) (q (w 0xba42f2419b8732 0x8061ce85e48343 0x1792101c3850bc9 0x21c2f2408b8116) (w 0x8661b085e4810f 0x1792118c3870bc9 0xd942f242598f6a 0x9f61b385e484b7)))) (q (q (q (w 0xc72141c3570711 0x6405842898932 0x2c61f880c68033 0x7ea040c0810359) (w 0x1352063c3c5025e 0x152c2a784c9022e 0x104c2f841178576 0x414163412f8bde)) (q (w 0x12c411181ed04ca 0x1c92082c2110396 0x71c03b4047808e 0x1de29e85490e3a) (w 0x14f403b82db06b5 0x6b60d5812e80ef 0x177a0fdc2fb0d41 0xd6a108c1bb0c52))) (q (q (w 0x15c4135826d0602 0xcec1b684f90c3e 0x88411b84aa8447 0x58c10184a88517) (w 0x1744289828a82c7 0xa2e0a481630976 0x43c33284eb0b29 0x52407c828b0bb6)) (q (w 0x3641d5410f876a 0x15f432f82bb061e 0xb2c29785310b26 0xa2e1bd833d01fe) (w 0x159429687330595 0x176c0b184bb0ba6 0x152c272837b0516 0x43c025813b0e32))))) (q (q (q (q (w 0x88c20d8411067a 0xaba145c3b5083a 0x18c41658725041a 0x43c0b185db01fe) (w 0x94430f84df0b02 0x18a42ef828b092e 0x84407d82230bd6 0x6b42fa8411025e)) (q (w 0x10042f783b5083a 0x58e11d81e2821f 0x8a20f1c4110c51 0x14b428982cb0142) (w 0x12ec05985d30ba2 0x1712050c43b073e 0x176c0ba810d0a6e 0xcec05082f30bc2))) (q (q (w 0x40a480f90382 0x177c2f08269076a 0x88411d84e48003 0xefc2898749098a) (w 0x8a2050c5d30ba2 0x125c29f853903f2 0x13942fe871909f2 0x63c16541f98c1a)) (q (w 0x5d407f81f90476 0x114c22a82f30bb6 0xed405084bb0876 0x42ef85e104d2) (w 0x139429681628143 0x187c25d87190ba6 0x177c00080a107f6 0x10442f0826903c6)))) (q (q (q (w 0x17d420e841b076a 0xb2c1e780ce8003 0x13942b2852d06f6 0x187c25d87190ba6) (w 0xd441e782ca8143 0x58e02885650a5a 0x12ac25482030c79 0xfec111841102eb)) (q (w 0x63e2fa841d076a 0xcec0b185710a31 0xe5c18b416386da 0xcec1b681630e2a) (w 0x1044135826d02ea 0x19dc2b04163883a 0xed430f41e38e2a 0x1f417a41f98bea))) (q (q (w 0x5c26985590a1a 0x144c2cc82cb0452 0x3e42e985d10a5a 0xcfc19e80a10976) (w 0xed40b181e303f2 0x63c2fa841d0836 0x1f609483ae802f 0x17f425780b506d6)) (q (w 0x8a411b823b0c1a 0x14c429d857d0442 0x28622a84530a52 0x196413f80390055) (w 0x17f4059813107de 0x176c07f82cb0c1a 0x10440b180a105e6 0x10ec20e841b0826)))))) (q (q (q (q (q (w 0x63c00b845508a6 0x42200bc0010bea 0x2bc141801d0456 0x8740ba80b1095e) (w 0xaa00ec25d0136 0x177a01cc2010336 0x43c0008017003a 0x100409781ad0422)) (q (w 0x5d2000c4110bde 0x104400085f5071e 0x178a000c1ad0802 0x100400084110de2) (w 0x102412980e88003 0x76101801e802f 0x1582050c38d0829 0x74425a40af832a))) (q (q (w 0x252058c495071e 0x96411a4095871e 0x2d602a80168167 0x1a200ec2310039) (w 0x8040bb40698282 0x2ca074c00b0ada 0x764015812d07be 0x178c03982328167)) (q (w 0xcec29e80770e3a 0x1ef434681fc80ef 0x43e043827c8213 0x32a08bc1170cc1) (w 0xc8c0404129815a 0x12cc2438169030e 0x101a040c3950726 0x3e40b5412d8342)))) (q (q (q (w 0x1abc1ff80dd030e 0x121435a860307a6 0x16942e885810b3a 0x15242d684ef0db2) (w 0x8242ef412f8372 0x2b400f41318bc2 0x11bc09640ad880e 0x11340cc412d8782)) (q (w 0xddc17e835282c7 0x20604084b682d3 0x1edc13c82190ea9 0x12c1a6416b82a6) (w 0xcec2f18149028a 0xb6c00083ff0ac2 0xf1c12c82328097 0xc940b541498932))) (q (q (w 0xcec31641498292 0x63e1e286da830f 0x9bc22c811b02f1 0x4841e384068237) (w 0x5e4130825882f3 0xdd41cd4195810e 0x4fe1fa813e8333 0x10dc2f787c50d49)) (q (w 0x62c15081f2835b 0xa741fe83a3072a 0x1b441dd87a10d52 0x17bc2fa85eb01f6) (w 0x5ec2ef418b8002 0x10220bdc5e10262 0x7c40f68215053e 0x32a0e8c249039a))))) (q (q (q (q (w 0x6ec2f140cb8342 0x17840fd85e283c7 0x125410f835c83db 0x7e614b831483e7) (w 0x6560ca808b0f29 0x7ee1158055059d 0xf52056c6070159 0x44e0df87250226)) (q (w 0x1bfa0fec2550955 0x1d7411882030dc2 0x4a610181288413 0x84612682630039) (w 0x4a412d8231003d 0x1ec405280168433 0x9540e681fd0cce 0xa6c2ff421f849a))) (q (q (w 0x88e17383fe8443 0x10140ec82790e75 0x68c08781210342 0x522087c24f0962) (w 0x7c0a981b10036 0x93c11882030c0e 0x17a4056401b821e 0x9ec0bc8231039e)) (q (w 0x85412e83c100a6 0x13ec05a868080a7 0x19e2056c25d039a 0x48405140b587e6) (w 0x1054093872d00c6 0x11c401c4063819a 0x3b2029c05300c6 0x1054118820303ce)))) (q (q (q (w 0xa4a076c27b019a 0x734302825700aa 0x1872090c24f0186 0x19cc21f826700d2) (w 0xcec1b6837080d3 0x80c0b5801e824f 0x181c1e08777025a 0x101c19581288293)) (q (w 0xac303801f078e 0x7e045808704b2 0xd1c05b815102b9 0x151c0e9809f0e76) (w 0x27e109824f04ea 0x1cec0ab800d003d 0x151c0e980c304ae 0x1cea006c24f04ea))) (q (q (w 0xe410c401f84ea 0xc940fc813c816f 0x56a061c3c1053e 0x30c13f80c50f7a) (w 0x56a061c20f0396 0x8c40a440c5832e 0x9fc084410f821e 0xb1410080b88213)) (q (w 0x18e1e0806307e6 0x6bc14a80a90819 0x114147814308f6 0x1a0c14084bf0656) (w 0x158433e80b48153 0x17d4031838f0e2a 0xe3c0c341298bbe 0x13438c81fe827b)))))))) (q (q (q (q (q (q (q (w 0x14b427c85a9033a 0x174c2ea81190b0a 0x178c134871f0d3a 0x6e41d9813d0036) (w 0x17c42fa85eb088a 0x177c09885e10252 0x178c0398546809b 0xdb409e808f0162)) (q (w 0x17c4222838f0676 0x174c040408f8766 0x13e419983a50b4e 0x2061d984450c5a) (w 0x18943c086f7022d 0x5640c241178c6a 0xd1c13f80390582 0x1b40d880d50522))) (q (q (w 0xf44258805f003a 0xd7c1558345046e 0x13fc38c80f907aa 0x10418380110822) (w 0xecc10981f5026e 0x13c00685e30376 0x19c2f5819d067e 0x175202fc5730be2)) (q (w 0xf3c2ff86ab007e 0xd4c1e880f90726 0x13c1bd82cb0632 0x140c0b4805f007f) (w 0x15842bb85a30a52 0xcfc19e81170b02 0x111409b804f0102 0x342f181bb0be2)))) (q (q (q (w 0x17d403385eb011e 0x43a026c5df009a 0x177c2ed80ff02f6 0x196a02fc04d0f56) (w 0x17ac08a83b30572 0x4c42f081b900be 0x176c07f85f50be2 0x1c5202fc5df009a)) (q (w 0x74c00681270ac2 0x17d42ef87ab049e 0x1822006c04d00be 0x175c120857d0632) (w 0x13635a866b0ba2 0x3c2cd850500e1 0x28c16a82a501ba 0xb1420a80590e5a))) (q (q (w 0x17e13b873a801f 0x178c3a9811d0f05 0xb42968535077e 0x12641e185d300be) (w 0x1ad40c082a7033e 0xe3401c82010172 0xb140278419001e 0x17c41ed83f3019a)) (q (w 0x17840dc81370bea 0x75c1ca85fe801f 0xcfc19e80df009a 0x17ac08d8311025e) (w 0x4c42f081b9001e 0x17bc12f80010bbe 0x17c42fa800d0652 0x15f418c84e6801f))))) (q (q (q (q (w 0x60c0b085d70566 0x19435a866b0c8e 0xb62f780010be2 0x15dc294803f0081) (w 0xcf408b85810ac2 0x178c0dd8081067e 0x3c0c685eb013e 0x3409b80010bbe)) (q (w 0x1cf2007c5f10bea 0x34c02582d50126 0x166c15b82ab0566 0x16b415686d90282) (w 0xcec1b6822309f2 0x2a42f081b90002 0x10f40b883bb0bbe 0x1142f5815f0bde))) (q (q (w 0x1e0a007c5f1001e 0x14d4185834d00d6 0x1d842e985e30aca 0xcec21d810b096a) (w 0x14c05a862b071e 0xf0413d85e106d6 0x97401e85f500ce 0x64425a403f801e)) (q (w 0x11141c7813d06da 0x140ed803a8083 0x16a433086b9067a 0x175435d84f90e92) (w 0x180c08d85d30ba2 0xecc22285e105f6 0x162fa85e30bd6 0x41c0928055016d)))) (q (q (q (w 0x6c00281cb043a 0x4dc01f85eb0082 0xf42fa82150be2 0xd0a00dc00f04ba) (w 0x9ec1c6836b0632 0x18740768147028a 0x13e42cc857d0676 0x1c8c2e985d10bae)) (q (w 0x17bc0c685e105f6 0x17d419480ad0bc6 0x97c12e803d0be2 0xee00782150036) (w 0x41402a81b70145 0xe34002821d020e 0xec2f5802d0082 0x8542f88137015a))) (q (q (w 0x3c12e803d0bea 0x7434340058036 0x3e0ba84350cce 0x1824008805b00e1) (w 0xdec1a782990202 0x137428384df06ee 0x6e427e84970666 0x6e420c4011809e)) (q (w 0x6e2ef825f0bc2 0xb634280c90829 0xe7c24682a70865 0xb14168863d005a) (w 0xb600283f10366 0x6cc1fa82d10119 0x106404f81e28077 0xec37185df0036)))))) (q (q (q (q (q (w 0x55200dc02d000a 0xc7c2578027034a 0xfd4168863d02da 0x7425640278366) (w 0xfd4168863d0036 0xec01384350366 0xa1c00281ab005a 0x97401e4005800a)) (q (w 0x1a6c125861c8037 0x50400683290bde 0x177c3d581d3003e 0x17d400285db0be2) (w 0x39c2b98036803b 0x26c107825d0186 0x7e00e81cb000a 0x99c05380c50fad))) (q (q (w 0x412f86ad096e 0x26c079801f0652 0x142fa801d04ba 0x162426e8714803b) (w 0x57c000825f07a6 0x5c400d85df01fe 0x7600285db003a 0x6ec20c401f801e)) (q (w 0x1c541b680ae804f 0x9c2f1854700e6 0x17d200fc01f071e 0x177c12f801f010a) (w 0xf4a00fc01d0132 0xc2414140278772 0x844337862904ca 0x7400f81cb041e)))) (q (q (q (w 0x176c07f817a803b 0x7400785df000a 0x1d4c02881a6803f 0xe4c2ff84df05de) (w 0xcfc19e858b0b4a 0x1ab41208271096a 0xca408884930d36 0x176c07f81b90be2)) (q (w 0x17d42f7825f0002 0x17840028131003e 0x3200fc5df003a 0x47a006c01f0132) (w 0x142ed800104be 0x57c2ef801d0bc2 0x3600681710676 0x39200fc285043d))) (q (q (w 0x1e42ff80fd021a 0xd6c1ae82db00f6 0x15c40b985190606 0x13e4277845508a6) (w 0xe3c17d85e303da 0x3c00f836d0676 0x176c00e85e1001a 0x1b2c03b400f800a)) (q (w 0x17440d482b30b32 0x1ad4323866b039a 0xdb419d838f03da 0x176c006825d003a) (w 0x7e00785f1000a 0x1ab41e9824b00d1 0xc9c0fd81fc805b 0x73401680f303e2))))) (q (q (q (q (w 0x3dc041402d84ba 0x174435683bf0e92 0xf2419783310ba6 0x178c134840b0e46) (w 0xca400f802d05f6 0x342fa800f0be2 0x142ed801d0bc2 0x3e12f85ef0002)) (q (w 0x3400781ab0035 0x14f413387a8801f 0x744039871d0242 0xf42fa838f06da) (w 0x158430b825d0132 0x17d41b6833b024e 0x3c04c825d007a 0x34104800d039a))) (q (q (w 0x6a40d3401b801e 0xedc0b18307090a 0xd7403d807902ca 0x175429e85a90a32) (w 0xe3c0e085ab0ba2 0x178c104836d0676 0x17c401e85f50036 0x3412e800f0132)) (q (w 0x142ed801d0bc2 0x21c2158194800b 0x8dc0ca879c801b 0x1be4089400f8822) (w 0x190c0eb85490176 0x129200dc5830ac6 0x137c2e381e9079e 0x33a00ec56b0aca)))) (q (q (q (w 0x741a6401f8cc6 0xce200ec2450706 0xb6122838300a2 0x13941a9863904e5) (w 0xee19f87190e4a 0xe0c028801d003d 0x6f424a80150df2 0x7603f82d2802b)) (q (w 0x1bea00fc4950c75 0xde400f81e50692 0x16142b2852d07ae 0x412f83370b8e) (w 0x142f983790326 0x84c00e401f81fe 0x1bec19f8608803b 0x17bc12f81ad0aa2))) (q (q (w 0x142f983790002 0x6e40168193007b 0x7c2ed801d0bc2 0x7e00285f30bbe) (w 0x6fc00a872509b5 0x17f200ac495037a 0x62411c803301ae 0x15e42c785d10aba)) (q (w 0xb4120860d0a2e 0x53407f8767002a 0x77a00ac3b306f2 0x8e41e887750442) (w 0x15e42c785d104ea 0x6f40df801b0bc6 0x17cc1bc84950376 0x6e00282130766))))))) (q (q (q (q (q (q (w 0x1b7c13a83c703bd 0xf411e80338bc6 0x13c00d802d0672 0x542ed821306f2) (w 0x12042f985eb0bea 0x3c24f401b800a 0x2f42e383370946 0x10840fa85610aca)) (q (w 0x177c24a81bb0bc6 0x3e00285f306f2 0x6e2ef801f0035 0x46428d814f0a5d) (w 0x13941fc80f90ea6 0x1d9c08d803d0076 0x8f401685f50766 0xde40dc83390486))) (q (q (w 0x13c00880050be6 0x5400d85e10766 0x17cc2ef84810bea 0x6ac002801f0bd6) (w 0x7410685da8023 0x5600881310bbe 0x1aec2ce86350315 0xcdc2e385c90b82)) (q (w 0x142f983790037 0xee15d83e2803f 0x17fc085854b08b2 0xf4411c813f0276) (w 0x163c2e880f301f2 0xde400180ef0af2 0xcf419f83b30be6 0xccc00f8033000a)))) (q (q (q (w 0x8342ed81b3001e 0x8142f983790bbe 0x17ac1d985f50262 0x21400a8011000a) (w 0x17ba001c0110262 0x1c1c22385db0faa 0x1cfa007c0050be6 0x16042f781410b2e)) (q (w 0x74c0078447045a 0x12842f1823704ea 0x142f9841f0bb2 0x58c18986dc801f) (w 0x4040f040118bfa 0xcfc05f40158486 0x1c9200fc60d03aa 0xce07f83d9055e))) (q (q (w 0xb3409987070bb5 0x107c2ef824500a2 0x4201ec0050be6 0x463b8802d003e) (w 0x1f540e986110bdd 0x177c2f985db0f56 0x16140c680050262 0x17c42ef800f0b8e)) (q (w 0x3e2fa81310006 0x161407f80270065 0x6342ed401f8a5a 0x171c00a803d003e) (w 0x17c420f8379093e 0x142f985df0006 0x6e41388010803f 0x177c00a801f0bc2))))) (q (q (q (q (w 0x16a42e385650b0a 0x127c2e086350b92 0xc2f8841f06f2 0x4600285f50be6) (w 0x4400ac71502e1 0x127c2e385650bbe 0xc2f8841f06f2 0x5400780050be6)) (q (w 0xde424f85c70aca 0xc2f8841f0bbe 0x5c2007c0050be6 0x4c00285f30e8a) (w 0x171c2c285650c9a 0x107c2ef8763093e 0x5c41ba85eb0766 0x4e42f880050be6))) (q (q (w 0xe0028003001e 0x9e401c81a10145 0x36006822f04a6 0xe2a007c427048d) (w 0x142f94011800a 0x5600281388027 0x5fa00fc0050d8d 0x140034027800a)) (q (w 0x8406b807c800b 0x641828010800f 0xac04580a304b6 0x804008c58704f2) (w 0x3a413c80b3004a 0xe400840198b0e 0x9fc11240118eb6 0x282010c2bd0582)))) (q (q (q (w 0x774001402580b2 0xb61b780948057 0x17f2019c1a10659 0x25c3a2400f801e) (w 0xb201ec02b0e8e 0x18409a402b8056 0x13840958177057e 0x72c10780c70782)) (q (w 0x422016c00307de 0xc10781cb025a 0x63c15f816e807f 0xfcc1e0846d0d2a) (w 0x80410340418006 0x117c0194045858a 0xc34681348067 0x29421580f08097))) (q (q (w 0x68405180cb003e 0x42200fc0290336 0xf9a014c0030396 0x32026c0030246) (w 0x360018249039a 0xa027c2150005 0x73400140518492 0x1560e5800280a7)) (q (w 0xa02cc20f0005 0x7bc001405b89f6 0x186144800280bf 0xa01bc0370005) (w 0xc40014065826a 0x1a61a580028063 0xa035c4230005 0xc40354003802e)))))) (q (q (q (q (q (w 0x16b200bc3c100a6 0xa018c0f70682 0x1341e1805b04b2 0x14c1f8804f0022) (w 0x153c01d400380a2 0x1a4426a829b0216 0x99c13586bb03be 0xe9c33a85c7072a)) (q (w 0x17bc00080fb066e 0x12c18683350066 0x17d401081250072 0x16402a85eb0766) (w 0x4600983790026 0x178a00fc45f003d 0x140401b40118022 0x7c025827f00ca))) (q (q (w 0xde400d805900aa 0x1392008c0130022 0x6e009837f01ea 0x13e430082a30cb9) (w 0x153c00d85c70d76 0x1e0425c84f109aa 0x1d9c08d82690dee 0x13c200fc0130766)) (q (w 0x6c1e887190996 0x1aec27c86430afa 0x7c2e985d10bae 0xde41d9811b0ece) (w 0x442f082fb0026 0x462f585f50bc6 0x99c2ce80d10459 0x3ec19b87510b92)))) (q (q (q (w 0x14c2f585ef0002 0x6e028800d0026 0x1744321800d066d 0x17d400883790036) (w 0x1f1c2fa400d8026 0x36432540118026 0xa34081870f0b96 0x109421386f70972)) (q (w 0x1c007401b8026 0x175c321857d06fe 0x109c212801b0ba2 0xc427a40078026) (w 0x1bdc25c862303e6 0x17042e885850a22 0xecc37781b50b8e 0x116422b838f06de))) (q (q (w 0x115c22c80070026 0x4c2f1838f06de 0x7ac18682de800f 0x49421385550096) (w 0x71c1588047099a 0xaa43a2862f0392 0xac004856509f2 0xcec1c7836f0766)) (q (w 0x2600985f500aa 0xf8427c821b0161 0xdbc1d980070056 0x4c19d85e3071e) (w 0xcec17180090bb6 0xfe42f584810bc6 0xdbc2fa838f0022 0xf2003c013001a))))) (w 0x170435282b5084e 0x14c02881270ac2 0x342fa8007042e 0x78026))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1917037),(1,8892384612846952325210),(2,140203437547703),(3,17047625958),(5,1044962120230682792),(9,124),(10,17047617766),(11,129208119943337),(12,596757829656330454280617394266),(14,132506654793897),(17,222656339492894),(18,15502925847),(19,16108069085),(20,127007418941623),(22,132506923622583),(23,572025879736860763),(26,127242468005662085500534803),(27,828760199246659735),(31,1062978720179347546),(32,140203505017001),(34,127005875232858),(39,1515689),(40,1548475),(41,1532083),(42,1499315),(43,17114685671),(44,1515703),(47,124806919127188),(48,1040456320841744532),(49,1058472918240272474),(51,129208119910569),(52,15772475579),(55,8523395661787611512982),(68,218257487749171),(72,563012082741239863),(78,563012083211132958),(85,1715941283123912759),(96,127008827957397),(99,8560329682882506670243),(101,1058467972988395610),(109,68726725238804),(117,56826413423918640950165658),(149,132506655146191),(184,2089050),(190,37782916783066031587999818),(201,16175161575),(204,563009333626626098),(205,14966972506),(213,2089201),(214,15704498212),(251,7748648061243099940566988172492855),(275,13577366650333441122352),(287,11437553315291949621270),(300,873801142919979098),(303,1917027),(312,210015244181535),(327,17114685623),(374,572025879535648859),(400,208915598811227),(404,131957099847791),(411,208922913775708),(488,193522570067999),(522,15503966358),(616,222655534088210),(619,4612194985665668808784),(630,222656205258780),(666,3449143),(702,3514721),(706,3449189),(718,3481963),(724,3481969),(725,1720444882952609847),(727,131957099831405),(767,2877989338365145890834),(769,1720444884026351671),(782,1630365194897940522),(794,3383679),(826,4686036005156035461182),(850,25502392428),(868,3121505),(873,208915598811243),(887,208915598770267),(900,68623626614880074489707731788935872571),(934,1630365194897940554),(945,563012082405703748),(948,195721459228708),(950,193520355475487),(956,17114710203),(968,25502392427),(969,132506654990502),(971,7342702750563246543845719276347490)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2475392,get4 s2475392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2475392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x1724133859d0f2d 0x14c1bc86a50cea 0x6ac00340098026 0x66c01b806e800f) (w 0x7401480450f26 0x15400383ef018e 0x30402f400d80b2 0xe3421d841507ca)) (q (w 0x6b42d5860301e6 0xfbc02780030bc6 0x170431a85e1058a 0xde40038193066e) (w 0x4c0b8800d0bea 0x16ac012823e8007 0x3ac1f5400f800e 0x241e2843b04b2))) (q (q (w 0x3c2f180510032 0xc2ed800b0416 0x171c2e085350c6a 0x17bc000825f066e) (w 0x17842fa82c50326 0x1c1f7837902e2 0x2001c013001a 0x4aa004c007005a)) (q (w 0x1c00e802900c2 0x4c06d804300b2 0x1a004c0090006 0x17fa000c0010326) (w 0x114c31a82db04e2 0x7140e1817d08aa 0x6641c782ed0b82 0x17bc12f85f50f22)))) (q (q (q (w 0xcec00381930356 0x242f0800306ea 0x17c4000c0130002 0x1e00080148007) (w 0x2440b84009851e 0x1c00980030bc2 0x1c22004c5eb0012 0x1bbc04e85c10722)) (q (w 0x142f1833b06ea 0xc2f785af02e2 0xa005c0010026 0x2c2f080130122) (w 0x10f41dd800702e2 0xc2f580090bde 0xc20f8012800f 0x1c03380628013))) (q (q (w 0x3603380068017 0xc00980ab0641 0x17d42f1800d0bc2 0x10400380170016) (w 0x66c065400b800e 0x16401f8029004e 0x7da006c0070002 0x18d400685e10416)) (q (w 0x1a942e385c10a6a 0x2c2ed83c1058a 0xc0098007083e 0xba005c5e30bea) (w 0x2c0018013071e 0x15c00380690bea 0x2e2f78007800e 0x1b4c1bc86c907a1))))) (q (q (q (w 0x4c2fa8329013a 0x1c00080030016 0x1db2006c1710003 0x178c0e485ff0722) (w 0x3e009800d06ea 0x10ec00787790001 0x172c2be84430882 0x66407187630562)) (q (w 0x171c2c2876904be 0x240018375066e 0x34009800b000e 0x341c8809c801f) (w 0x1c2400580130006 0x97c2e0833b0bc6 0x2c1ba8337001e 0x1c009800d0012))) (q (q (w 0x1d402480348023 0x8c27684d100ba 0x1784290851f0112 0xb6410b80050296) (w 0x60c0b3801101c2 0x1da4113861d0e9a 0xac42c285a90b3a 0x1d8c2e385c905ee)) (q (w 0xcec1ba833709ae 0x4006800f04be 0x4c001800b000e 0x12) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h100 h105 h107 h108 h114 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u106 := (R u108 (R u107 (R u100 Z2251 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2254 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2257 100) 107) 108)
  have u76 := (R u108 (R u107 (R u100 Z2258 100) 107) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3933 u60 60) u124 124)
  have u66 := (R (R Z3934 u60 60) u124 124)
  have u3 := (R (R Z3973 u60 60) u124 124)
  have u67 := (R (R Z3974 u60 60) u124 124)
  have u8 := (R (R Z4009 u60 60) u124 124)
  have u72 := (R (R Z4010 u60 60) u124 124)
  have u12 := (R (R (R Z4029 u60 60) u76 76) u124 124)
  have u42 := (R (R (R Z4120 u60 60) u106 106) u124 124)
  have u48 := (R (R (R Z4144 u60 60) u112 112) u124 124)
  have good : Claims4 f s2475392 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1373 u123 123),(R Z2726 u61 61),(R u1 Z15 1)⟩,⟨Z610,(R u96 Z1567 96),Z2859,Z610⟩,⟨(R u50 Z863 50),(R u70 Z1935 70),Z3425,(R u50 Z863 50)⟩,⟨Z1110,(R u42 Z2346 42),Z3775,Z1110⟩⟩,⟨⟨(R u7 Z296 7),(R Z1450 u61 61),(R u50 Z2765 50),(R u7 Z296 7)⟩,⟨(R u70 Z664 70),(R u1 Z1653 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z664 70)⟩,⟨Z926,(R u71 Z1997 71),Z3524,Z926⟩,⟨(R u71 Z1153 71),(R u107 Z2425 107),Z3824,(R u71 Z1153 71)⟩⟩,⟨⟨(R Z417 u105 105),Z1491,Z2809,(R Z417 u105 105)⟩,⟨(R u7 Z706 7),(R u107 (R u100 Z1777 100) 107),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u7 Z706 7)⟩,⟨Z1004,(R u57 Z2081 57),Z3602,Z1004⟩,⟨(R u57 Z1229 57),(R u121 Z2525 121),Z3873,(R u57 Z1229 57)⟩⟩,⟨⟨Z512,(R u96 Z1523 96),Z2836,Z512⟩,⟨(R u1 Z798 1),Z1881,Z3341,(R u1 Z798 1)⟩,⟨(R u6 Z1060 6),Z2311,Z3707,(R u6 Z1060 6)⟩,⟨(R Z1291 u58 58),(R (R Z2618 u52 52) u59 59),(R (R Z4074 u60 60) u124 124),(R Z1291 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u12 Z1378 12),(R Z2748 u125 125),(R u65 Z32 65)⟩,⟨Z618,Z1572,(R Z2906 u128 128),Z618⟩,⟨(R (R Z894 u66 66) u114 114),(R u70 Z1951 70),Z3441,(R (R Z894 u66 66) u114 114)⟩,⟨(R u7 Z1120 7),(R (R Z2377 u106 106) u112 112),Z3782,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1454 u61 61),Z2781,(R u71 Z313 71)⟩,⟨(R u70 Z673 70),(R Z1687 u105 105),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u70 Z673 70)⟩,⟨Z933,(R u71 Z2003 71),Z3563,Z933⟩,⟨Z1176,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3829,Z1176⟩⟩,⟨⟨(R u42 Z428 42),(R u96 Z1508 96),Z2813,(R u42 Z428 42)⟩,⟨(R u71 Z721 71),(R u107 Z1786 107),Z3319,(R u71 Z721 71)⟩,⟨Z1022,(R u42 Z2126 42),Z3620,Z1022⟩,⟨(R u57 Z1235 57),(R u121 Z2532 121),Z3877,(R u57 Z1235 57)⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z1547,Z2840,(R (R Z521 u67 67) u76 76)⟩,⟨(R u65 Z824 65),Z1892,Z3375,(R u65 Z824 65)⟩,⟨(R u6 Z1073 6),(R (R Z2328 u105 105) u125 125),Z3713,(R u6 Z1073 6)⟩,⟨(R Z1295 u58 58),(R Z2644 u123 123),Z4154,(R Z1295 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z1403,Z2753,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨(R Z628 u69 69),(R u96 Z1634 96),(R u57 Z2926 57),(R Z628 u69 69)⟩,⟨Z903,(R u7 Z1967 7),Z3483,Z903⟩,⟨(R u7 Z1127 7),(R u48 Z2386 48),Z3787,(R u7 Z1127 7)⟩⟩,⟨⟨(R u1 Z379 1),(R Z1478 u125 125),Z2788,(R u1 Z379 1)⟩,⟨(R u70 Z679 70),(R u50 (R u42 Z1701 42) 50),(R (R Z3209 u122 122) u125 125),(R u70 Z679 70)⟩,⟨Z942,(R u48 Z2025 48),Z3569,Z942⟩,⟨(R u96 Z1200 96),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3837,(R u96 Z1200 96)⟩⟩,⟨⟨(R u42 Z440 42),Z1512,Z2819,(R u42 Z440 42)⟩,⟨(R u71 Z729 71),(R u108 (R u100 Z1842 100) 108),Z3325,(R u71 Z729 71)⟩,⟨Z1037,(R (R u42 Z2142 42) u58 58),Z3661,Z1037⟩,⟨(R u121 Z1252 121),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3882,(R u121 Z1252 121)⟩⟩,⟨⟨(R (R u12 Z551 12) u44 44),Z1553,Z2845,(R (R u12 Z551 12) u44 44)⟩,⟨(R u65 Z837 65),(R u6 Z1909 6),Z3382,(R u65 Z837 65)⟩,⟨(R u70 Z1089 70),(R u48 Z2333 48),Z3737,(R u70 Z1089 70)⟩,⟨(R Z1320 u122 122),Z2680,(R (R Z4162 u60 60) u124 124),(R Z1320 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1431,(R u50 Z2758 50),(R u70 Z277 70)⟩,⟨(R u6 Z651 6),(R (R u96 Z1639 96) u128 128),(R u121 Z2943 121),(R u6 Z651 6)⟩,⟨Z913,(R u7 Z1976 7),Z3512,Z913⟩,⟨(R u71 Z1146 71),(R u107 Z2419 107),Z3803,(R u71 Z1146 71)⟩⟩,⟨⟨(R u65 Z399 65),Z1486,(R Z2805 u114 114),(R u65 Z399 65)⟩,⟨(R u7 Z695 7),Z1758,(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 Z695 7)⟩,⟨Z952,(R (R Z2061 u72 72) u112 112),Z3579,Z952⟩,⟨(R u57 Z1220 57),(R u57 (R u50 Z2497 50) 57),Z3854,(R u57 Z1220 57)⟩⟩,⟨⟨Z474,(R u96 Z1518 96),Z2824,Z474⟩,⟨(R u48 (R u12 Z752 12) 48),Z1866,Z3333,(R u48 (R u12 Z752 12) 48)⟩,⟨Z1048,Z2283,Z3670,Z1048⟩,⟨(R u121 Z1260 121),(R (R (R u50 Z2567 50) u52 52) u58 58),Z4039,(R u121 Z1260 121)⟩⟩,⟨⟨Z596,(R u96 Z1563 96),Z2850,Z596⟩,⟨(R u50 Z854 50),(R u6 Z1921 6),Z3388,(R u50 Z854 50)⟩,⟨(R u70 Z1099 70),(R u48 (R u42 Z2341 42) 48),Z3759,(R u70 Z1099 70)⟩,⟨(R Z1345 u59 59),Z2700,(R Z1345 u59 59),(R Z1345 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1374 u123 123),Z2730,(R u1 Z17 1)⟩,⟨Z612,(R u96 Z1569 96),(R (R Z2880 u52 52) u64 64),Z612⟩,⟨Z872,(R u70 Z1938 70),Z3432,Z872⟩,⟨(R u7 Z1113 7),(R u42 Z2348 42),Z3776,(R u7 Z1113 7)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1451 u61 61),(R u50 Z2766 50),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z667 70),(R u1 Z1655 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z667 70)⟩,⟨Z928,(R u71 Z1999 71),Z3545,Z928⟩,⟨(R u71 Z1155 71),(R u107 Z2427 107),Z3826,(R u71 Z1155 71)⟩⟩,⟨⟨Z421,Z1499,Z2810,Z421⟩,⟨(R u71 Z714 71),(R u100 Z1778 100),(R (R Z3262 u123 123) u128 128),(R u71 Z714 71)⟩,⟨Z1009,(R u57 Z2083 57),Z3610,Z1009⟩,⟨(R u57 Z1231 57),(R u121 Z2528 121),Z3874,(R u57 Z1231 57)⟩⟩,⟨⟨(R u107 Z513 107),Z1525,Z2837,(R u107 Z513 107)⟩,⟨(R u1 Z800 1),Z1884,Z3353,(R u1 Z800 1)⟩,⟨(R u6 Z1063 6),(R (R Z2323 u105 105) u125 125),Z3708,(R u6 Z1063 6)⟩,⟨(R Z1292 u58 58),(R Z2620 u59 59),(R (R Z4087 u60 60) u124 124),(R Z1292 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u12 Z1383 12),(R Z2750 u125 125),(R u65 Z33 65)⟩,⟨Z622,Z1573,(R Z2907 u128 128),Z622⟩,⟨Z898,Z1952,Z3443,Z898⟩,⟨(R u7 Z1122 7),(R (R Z2381 u106 106) u112 112),Z3783,(R u7 Z1122 7)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1468,Z2782,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z674 70),Z1693,(R (R (R Z3206 u122 122) u125 125) u128 128),(R u70 Z674 70)⟩,⟨Z935,(R u71 Z2004 71),Z3564,Z935⟩,⟨(R (R Z1184 u8 8) u32 32),(R u48 (R Z2457 u44 44) 48),Z3830,(R (R Z1184 u8 8) u32 32)⟩⟩,⟨⟨(R u42 Z431 42),(R u96 Z1509 96),Z2814,(R u42 Z431 42)⟩,⟨(R u71 Z723 71),(R u107 Z1789 107),Z3320,(R u71 Z723 71)⟩,⟨(R Z1025 u5 5),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3644,(R Z1025 u5 5)⟩,⟨(R u121 Z1246 121),(R Z2537 u114 114),Z3878,(R u121 Z1246 121)⟩⟩,⟨⟨(R u12 Z539 12),Z1549,Z2841,(R u12 Z539 12)⟩,⟨(R u65 Z830 65),Z1895,Z3376,(R u65 Z830 65)⟩,⟨(R u6 Z1074 6),Z2329,Z3715,(R u6 Z1074 6)⟩,⟨(R Z1317 u122 122),(R Z2645 u123 123),(R (R Z4155 u60 60) u124 124),(R Z1317 u122 122)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u96 Z1406 96),(R u50 Z2754 50),(R u6 Z261 6)⟩,⟨Z633,(R (R u96 Z1635 96) u128 128),(R u57 Z2927 57),Z633⟩,⟨Z905,(R u7 Z1968 7),Z3486,Z905⟩,⟨(R u7 Z1129 7),(R u48 Z2390 48),Z3789,(R u7 Z1129 7)⟩⟩,⟨⟨(R u1 Z386 1),(R Z1479 u125 125),Z2793,(R u1 Z386 1)⟩,⟨Z686,(R u50 (R u42 Z1710 42) 50),Z3231,Z686⟩,⟨(R Z945 u67 67),(R (R Z2034 u8 8) u36 36),Z3570,(R Z945 u67 67)⟩,⟨(R u96 Z1207 96),(R u57 (R u50 Z2490 50) 57),Z3839,(R u96 Z1207 96)⟩⟩,⟨⟨Z453,Z1513,Z2820,Z453⟩,⟨(R u71 Z732 71),(R u100 Z1848 100),Z3327,(R u71 Z732 71)⟩,⟨Z1039,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3663,Z1039⟩,⟨(R u121 Z1255 121),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3883,(R u121 Z1255 121)⟩⟩,⟨⟨Z580,(R Z1555 u32 32),Z2846,Z580⟩,⟨Z845,(R u6 Z1912 6),Z3384,Z845⟩,⟨(R u70 Z1091 70),(R u42 Z2334 42),Z3739,(R u70 Z1091 70)⟩,⟨(R Z1321 u122 122),(R u100 Z2683 100),(R (R Z4165 u60 60) u124 124),(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1434,(R u50 Z2759 50),(R u70 Z278 70)⟩,⟨(R u6 Z653 6),Z1640,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u6 Z653 6)⟩,⟨Z916,(R u7 Z1978 7),Z3517,Z916⟩,⟨(R u71 Z1148 71),(R u107 Z2420 107),Z3805,(R u71 Z1148 71)⟩⟩,⟨⟨(R u65 Z405 65),Z1487,Z2806,(R u65 Z405 65)⟩,⟨(R u7 Z697 7),(R (R (R Z1768 u3 3) u36 36) u43 43),(R (R Z3237 u59 59) u61 61),(R u7 Z697 7)⟩,⟨(R Z973 u52 52),(R u57 (R u42 Z2070 42) 57),Z3589,(R Z973 u52 52)⟩,⟨(R u57 Z1223 57),(R u57 Z2499 57),Z3861,(R u57 Z1223 57)⟩⟩,⟨⟨(R u12 Z477 12),(R u96 Z1519 96),Z2829,(R u12 Z477 12)⟩,⟨(R (R (R Z787 u72 72) u76 76) u112 112),Z1869,Z3335,(R (R (R Z787 u72 72) u76 76) u112 112)⟩,⟨(R Z1051 u69 69),(R Z2297 u61 61),Z3689,(R Z1051 u69 69)⟩,⟨(R u121 Z1261 121),Z2594,(R (R Z4045 u60 60) u124 124),(R u121 Z1261 121)⟩⟩,⟨⟨Z599,(R u96 Z1564 96),Z2855,Z599⟩,⟨Z856,(R u6 Z1923 6),Z3390,Z856⟩,⟨(R u70 Z1100 70),(R u48 (R u42 Z2342 42) 48),Z3760,(R u70 Z1100 70)⟩,⟨(R Z1370 u123 123),Z2704,(R Z1370 u123 123),(R Z1370 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1375,Z2736,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z613,(R u96 Z1570 96),(R (R Z2881 u52 52) u64 64),Z613⟩,⟨Z873,(R u70 Z1940 70),Z3434,Z873⟩,⟨(R u7 Z1116 7),Z2363,Z3778,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1452 u61 61),(R u50 Z2770 50),(R u71 Z311 71)⟩,⟨(R u70 Z668 70),(R u65 Z1673 65),(R (R Z3183 u58 58) u61 61),(R u70 Z668 70)⟩,⟨Z929,(R u71 Z2000 71),Z3546,Z929⟩,⟨(R u71 Z1156 71),(R u48 Z2437 48),Z3827,(R u71 Z1156 71)⟩⟩,⟨⟨(R u12 Z424 12),Z1500,Z2811,(R u12 Z424 12)⟩,⟨(R u71 Z717 71),(R u107 (R u100 Z1780 100) 107),Z3317,(R u71 Z717 71)⟩,⟨Z1013,(R u42 Z2122 42),Z3611,Z1013⟩,⟨(R u57 Z1232 57),(R u121 Z2529 121),Z3875,(R u57 Z1232 57)⟩⟩,⟨⟨(R u107 Z516 107),Z1526,Z2838,(R u107 Z516 107)⟩,⟨Z814,Z1886,Z3372,Z814⟩,⟨(R u6 Z1067 6),(R (R Z2325 u105 105) u125 125),Z3710,(R u6 Z1067 6)⟩,⟨(R Z1293 u58 58),(R Z2641 u123 123),(R (R Z4137 u60 60) u124 124),(R Z1293 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u12 Z1389 12),(R Z2751 u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z625,Z1578,(R Z2910 u128 128),Z625⟩,⟨Z900,Z1958,Z3446,Z900⟩,⟨(R u7 Z1124 7),Z2382,Z3784,(R u7 Z1124 7)⟩⟩,⟨⟨Z368,(R Z1476 u125 125),Z2783,Z368⟩,⟨(R u70 Z676 70),(R u42 Z1698 42),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 Z676 70)⟩,⟨Z937,Z2005,Z3566,Z937⟩,⟨(R (R Z1189 u8 8) u32 32),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3833,(R (R Z1189 u8 8) u32 32)⟩⟩,⟨⟨(R u12 Z433 12),(R u96 Z1510 96),Z2815,(R u12 Z433 12)⟩,⟨(R u71 Z726 71),(R u108 (R u100 Z1833 100) 108),Z3321,(R u71 Z726 71)⟩,⟨(R Z1027 u5 5),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3645,(R Z1027 u5 5)⟩,⟨(R u121 Z1249 121),(R u50 Z2548 50),Z3880,(R u121 Z1249 121)⟩⟩,⟨⟨(R (R u12 Z549 12) u44 44),Z1550,Z2843,(R (R u12 Z549 12) u44 44)⟩,⟨(R u65 Z834 65),(R Z1900 u69 69),Z3378,(R u65 Z834 65)⟩,⟨(R u6 Z1076 6),(R u48 (R u42 Z2330 42) 48),Z3733,(R u6 Z1076 6)⟩,⟨(R Z1318 u122 122),(R Z2646 u123 123),Z4158,(R Z1318 u122 122)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u96 Z1412 96),Z2755,(R u6 Z262 6)⟩,⟨(R u6 Z647 6),(R (R u96 Z1637 96) u128 128),(R u57 Z2928 57),(R u6 Z647 6)⟩,⟨Z907,(R u7 Z1971 7),Z3505,Z907⟩,⟨(R u7 Z1130 7),(R u48 Z2392 48),Z3792,(R u7 Z1130 7)⟩⟩,⟨⟨Z391,(R Z1480 u125 125),Z2794,Z391⟩,⟨(R u7 Z688 7),(R (R (R Z1744 u66 66) u106 106) u114 114),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 Z688 7)⟩,⟨(R Z947 u67 67),(R u100 Z2043 100),Z3575,(R Z947 u67 67)⟩,⟨(R Z1212 u72 72),(R u57 (R u50 Z2493 50) 57),Z3840,(R Z1212 u72 72)⟩⟩,⟨⟨(R (R (R Z469 u66 66) u76 76) u106 106),Z1514,Z2821,(R (R (R Z469 u66 66) u76 76) u106 106)⟩,⟨Z739,Z1852,Z3328,Z739⟩,⟨Z1043,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3665,Z1043⟩,⟨(R u121 Z1257 121),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3884,(R u121 Z1257 121)⟩⟩,⟨⟨Z584,(R u96 Z1561 96),Z2847,Z584⟩,⟨Z847,(R u6 Z1915 6),Z3385,Z847⟩,⟨(R u70 Z1093 70),(R u42 Z2335 42),Z3756,(R u70 Z1093 70)⟩,⟨Z1322,(R u100 Z2692 100),(R (R Z4166 u60 60) u124 124),Z1322⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1439,(R u50 Z2760 50),(R u70 Z279 70)⟩,⟨Z656,(R u1 Z1644 1),Z3158,Z656⟩,⟨(R Z921 u3 3),(R u71 Z1988 71),Z3519,(R Z921 u3 3)⟩,⟨(R u71 Z1150 71),(R u107 Z2421 107),Z3806,(R u71 Z1150 71)⟩⟩,⟨⟨(R u65 Z408 65),Z1488,Z2807,(R u65 Z408 65)⟩,⟨(R u7 Z700 7),(R u107 (R u100 Z1774 100) 107),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u7 Z700 7)⟩,⟨Z978,(R u57 (R u42 Z2072 42) 57),Z3591,Z978⟩,⟨(R u57 Z1225 57),(R u57 Z2503 57),Z3866,(R u57 Z1225 57)⟩⟩,⟨⟨Z486,(R u96 Z1520 96),Z2833,Z486⟩,⟨Z792,(R Z1874 u5 5),Z3337,Z792⟩,⟨(R Z1053 u69 69),(R Z2299 u61 61),Z3690,(R Z1053 u69 69)⟩,⟨Z1269,(R (R Z2615 u52 52) u59 59),Z4047,Z1269⟩⟩,⟨⟨(R Z602 u5 5),(R u96 Z1565 96),Z2857,(R Z602 u5 5)⟩,⟨(R u50 Z858 50),(R u6 Z1924 6),Z3405,(R u50 Z858 50)⟩,⟨(R u70 Z1102 70),(R u48 Z2343 48),Z3762,(R u70 Z1102 70)⟩,⟨(R Z1371 u123 123),(R Z2721 u61 61),(R Z1371 u123 123),(R Z1371 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1377,(R Z2747 u125 125),(R u65 Z31 65)⟩,⟨Z616,Z1571,(R (R Z2884 u52 52) u64 64),Z616⟩,⟨Z882,(R u70 Z1941 70),Z3437,Z882⟩,⟨(R u7 Z1118 7),Z2365,Z3780,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1453 u61 61),(R u50 Z2771 50),(R u71 Z312 71)⟩,⟨(R u70 Z670 70),(R u65 Z1679 65),Z3204,(R u70 Z670 70)⟩,⟨Z931,(R u71 Z2002 71),Z3550,Z931⟩,⟨Z1170,(R u48 Z2444 48),Z3828,Z1170⟩⟩,⟨⟨(R u42 (R u12 Z425 12) 42),(R Z1502 u32 32),Z2812,(R u42 (R u12 Z425 12) 42)⟩,⟨(R u71 Z720 71),(R u107 Z1783 107),Z3318,(R u71 Z720 71)⟩,⟨Z1019,(R u42 Z2124 42),Z3613,Z1019⟩,⟨(R u57 Z1234 57),(R u121 Z2531 121),Z3876,(R u57 Z1234 57)⟩⟩,⟨⟨(R u107 Z519 107),Z1534,Z2839,(R u107 Z519 107)⟩,⟨(R u65 Z821 65),Z1890,Z3373,(R u65 Z821 65)⟩,⟨(R u6 Z1069 6),(R (R Z2327 u105 105) u125 125),Z3712,(R u6 Z1069 6)⟩,⟨(R Z1294 u58 58),(R Z2642 u123 123),Z4153,(R Z1294 u58 58)⟩⟩⟩,⟨⟨⟨Z141,(R u96 Z1402 96),(R Z2752 u125 125),Z141⟩,⟨(R Z627 u69 69),Z1579,(R Z2911 u128 128),(R Z627 u69 69)⟩,⟨Z902,(R u7 Z1965 7),Z3456,Z902⟩,⟨(R u7 Z1126 7),(R u48 Z2385 48),Z3786,(R u7 Z1126 7)⟩⟩,⟨⟨(R u1 Z373 1),(R Z1477 u125 125),Z2787,(R u1 Z373 1)⟩,⟨(R u70 Z677 70),(R u50 Z1699 50),(R (R Z3208 u125 125) u128 128),(R u70 Z677 70)⟩,⟨Z939,(R u48 Z2019 48),Z3568,Z939⟩,⟨(R u96 Z1194 96),(R (R u48 Z2459 48) u64 64),Z3835,(R u96 Z1194 96)⟩⟩,⟨⟨(R u42 (R u12 Z437 12) 42),(R u96 Z1511 96),Z2817,(R u42 (R u12 Z437 12) 42)⟩,⟨(R u71 Z727 71),(R u108 (R u100 Z1839 100) 108),Z3323,(R u71 Z727 71)⟩,⟨(R Z1028 u5 5),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3651,(R Z1028 u5 5)⟩,⟨(R u121 Z1251 121),(R u50 Z2560 50),Z3881,(R u121 Z1251 121)⟩⟩,⟨⟨(R (R u12 Z550 12) u44 44),Z1552,Z2844,(R (R u12 Z550 12) u44 44)⟩,⟨(R u65 Z835 65),(R Z1901 u69 69),Z3380,(R u65 Z835 65)⟩,⟨(R u6 Z1077 6),(R u48 Z2332 48),Z3735,(R u6 Z1077 6)⟩,⟨(R Z1319 u122 122),(R u100 Z2679 100),(R (R Z4159 u60 60) u124 124),(R Z1319 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1428,Z2757,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z650 6),(R (R u96 Z1638 96) u128 128),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z650 6)⟩,⟨Z911,(R u7 Z1973 7),Z3509,Z911⟩,⟨(R u71 Z1142 71),Z2398,Z3801,(R u71 Z1142 71)⟩⟩,⟨⟨(R u65 Z396 65),Z1481,(R Z2802 u114 114),(R u65 Z396 65)⟩,⟨(R u7 Z694 7),Z1746,(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 Z694 7)⟩,⟨Z951,(R u100 Z2049 100),Z3577,Z951⟩,⟨Z1216,(R u57 (R u50 Z2496 50) 57),Z3841,Z1216⟩⟩,⟨⟨(R (R (R Z473 u66 66) u76 76) u106 106),Z1516,Z2823,(R (R (R Z473 u66 66) u76 76) u106 106)⟩,⟨(R u48 (R u12 Z746 12) 48),Z1860,Z3331,(R u48 (R u12 Z746 12) 48)⟩,⟨Z1045,Z2276,Z3668,Z1045⟩,⟨(R u121 Z1258 121),(R (R u50 Z2566 50) u58 58),Z3885,(R u121 Z1258 121)⟩⟩,⟨⟨Z590,(R u96 Z1562 96),Z2849,Z590⟩,⟨(R u50 Z849 50),(R u6 Z1918 6),Z3386,(R u50 Z849 50)⟩,⟨(R u70 Z1095 70),(R u48 (R u42 Z2340 42) 48),Z3758,(R u70 Z1095 70)⟩,⟨(R Z1344 u59 59),(R (R Z2695 u114 114) u124 124),(R Z1344 u59 59),(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1440,(R u50 Z2764 50),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z661 70),(R u1 Z1647 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z661 70)⟩,⟨(R Z924 u3 3),(R u71 Z1994 71),Z3521,(R Z924 u3 3)⟩,⟨(R u71 Z1152 71),Z2424,Z3823,(R u71 Z1152 71)⟩⟩,⟨⟨(R u65 Z411 65),Z1490,Z2808,(R u65 Z411 65)⟩,⟨(R u7 Z701 7),(R u100 Z1775 100),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u7 Z701 7)⟩,⟨Z999,(R u57 (R u42 Z2074 42) 57),Z3593,Z999⟩,⟨(R u57 Z1226 57),(R u57 Z2505 57),Z3868,(R u57 Z1226 57)⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R u96 Z1522 96),Z2835,(R (R Z500 u3 3) u43 43)⟩,⟨(R u1 Z795 1),(R Z1875 u5 5),Z3339,(R u1 Z795 1)⟩,⟨Z1057,Z2306,Z3696,Z1057⟩,⟨Z1277,(R (R Z2616 u52 52) u59 59),(R (R Z4060 u60 60) u124 124),Z1277⟩⟩,⟨⟨Z609,(R u96 Z1566 96),Z2858,Z609⟩,⟨(R u50 Z860 50),(R u6 Z1925 6),Z3422,(R u50 Z860 50)⟩,⟨Z1105,(R u48 Z2345 48),Z3763,Z1105⟩,⟨(R Z1372 u123 123),(R Z2722 u61 61),(R Z1372 u123 123),(R Z1372 u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
