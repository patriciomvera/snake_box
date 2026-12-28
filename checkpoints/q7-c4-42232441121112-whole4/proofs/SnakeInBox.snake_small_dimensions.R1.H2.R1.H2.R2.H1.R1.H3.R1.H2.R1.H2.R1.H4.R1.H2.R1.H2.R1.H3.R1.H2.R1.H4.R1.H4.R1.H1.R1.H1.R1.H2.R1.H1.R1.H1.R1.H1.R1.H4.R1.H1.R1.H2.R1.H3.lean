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
private def s2475392 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244301) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 16644374568) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148527) (lf 139103322218709)) (node (node (lf 1433759) (lf 3359035) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 17047683198) (lf 3020251173) (lf 3020251173)) (lf 15503777987) (lf 7315431461)) (node (node (lf 6715326495144419672198) (lf 3309935) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959840803) (lf 8707854109071898132676) (lf 8389533805)) (node (node (lf 4228112407) (lf 12080021511) (lf 4228112407) (lf 4228112407)) (lf 136901614297241) (lf 14497136790) (lf 16175177961))) (node (node (node (lf 73733) (lf 3277079) (lf 73733) (lf 73733)) (node (lf 127005875364007) (lf 126456051843126) (lf 127005875364007) (lf 127005875364007)) (lf 17114325167) (lf 15101321435)) (node (node (lf 1812127763) (lf 3227975) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 15638143173) (lf 131407143297191)) (node (node (lf 7969822190145161576584) (lf 3375485) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608782372) (lf 13893198023) (lf 62129856929895)) (node (node (lf 53328528793625) (lf 16912539772) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115739) (lf 14564368537) (lf 1711436585126035516))) (node (node (node (lf 1122313) (lf 3522851) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 126458065109076) (lf 92919941079177) (lf 92919941079177)) (lf 1548449) (lf 1843297)) (node (node (lf 46732801155093) (lf 3424597) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 120410416455883) (lf 1117024664621465768)) (node (node (lf 120409073901723) (lf 1187845) (lf 120409073901723) (lf 120409073901723)) (lf 34638441930775) (lf 16175079633) (lf 110620845065368920025317422)) (node (node (lf 87650737709102135901454371) (lf 15435874321) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844221082) (lf 122060556427466) (lf 17114800369))) (node (node (node (lf 1417373) (lf 3211569) (lf 1417373) (lf 1417373)) (node (lf 10994736881380318609451) (lf 16644833376) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1017924579749298371) (lf 876643)) (node (node (lf 7822230220957885309060) (lf 3514795) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879702701) (lf 5436448837) (lf 129207851638955)) (node (node (lf 14832345243) (lf 15704342533) (lf 14832345243) (lf 14832345243)) (lf 31339772813353) (lf 12544200348022960848916) (lf 9372026984762366017710)) (node (node (lf 3557105701) (lf 119856968712216) (lf 3557105701) (lf 3557105701)) (lf 12685107357) (lf 68725987057741) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 3162383) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 116560312827956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705567) (lf 8265136760400524181660)) (node (node (lf 139273) (lf 3178813) (lf 139273) (lf 139273)) (lf 4094042157) (lf 13893165251) (lf 1603340847549022244)) (node (node (lf 10330320810210796666888) (lf 3457393) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12148170915) (lf 6376005711) (lf 68727060930605)) (node (node (lf 10805829783) (lf 14227767303) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 1777877) (lf 811059))) (node (node (node (lf 1122437) (lf 3490073) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 138550679928886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866551) (lf 17114603743)) (node (node (lf 10134659219) (lf 3244363) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 972891882010476680) (lf 1071984270166769830)) (node (node (lf 50031738724379) (lf 3473789) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608667668) (lf 16040714439) (lf 69826572574823)) (node (node (lf 10805829785) (lf 10201735192) (lf 10805829785) (lf 10805829785)) (lf 11584825526706189451290) (lf 51133398278219) (lf 2089087))) (node (node (node (lf 6198790635083801870468) (lf 3309863) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 138552693194836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 1585320401457348688)) (node (node (lf 99516071190675) (lf 3359067) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 129207314784459) (lf 61030076801067)) (node (node (lf 1286173) (lf 11275378728) (lf 1286173) (lf 1286173)) (lf 11437260579666835947542) (lf 5704933395) (lf 132507192090799)) (node (node (lf 11476983971) (lf 16107044881) (lf 11476983971) (lf 11476983971)) (lf 1548349) (lf 122060489179290) (lf 2089185))) (node (node (node (lf 253969) (lf 3424565) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 131956831289446) (lf 129204227498147) (lf 129204227498147)) (lf 5704818755) (lf 6913024067)) (node (node (lf 10256524826167014998022) (lf 3457381) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 132503030833321) (lf 7315497029) (lf 1062978719843958954)) (node (node (lf 12684861589) (lf 2031621) (lf 12684861589) (lf 12684861589)) (lf 1405154423445291032) (lf 119311307415701) (lf 1974385)) (node (node (lf 99517145063587) (lf 131951596797976) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 105180088500219139439820828) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 128654940913716) (lf 100616656707747) (lf 100616656707747)) (lf 11732696719070832476190) (lf 1826911)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (lf 7315365933) (lf 15637995717) (lf 1612349146651181094)) (node (node (lf 10330428900450345582600) (lf 3424627) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12282388627) (lf 7449731147) (lf 132507057873069)) (node (node (lf 12819095707) (lf 15436144742) (lf 12819095707) (lf 12819095707)) (lf 16711622825) (lf 16711950553) (lf 1851570))) (node (node (node (lf 73735) (lf 3440925) (lf 73735) (lf 73735)) (node (lf 31339370061861) (lf 126456320278586) (lf 31339370061861) (lf 31339370061861)) (lf 140200551833759) (lf 14967070927)) (node (node (lf 12013756563) (lf 3178833) (lf 12013756563) (lf 12013756563)) (lf 3154468903) (lf 1044953874766004360) (lf 132506789404841)) (node (node (lf 10404368998033204142098) (lf 3383707) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447573) (lf 62128917192783) (lf 69826572574767)) (node (node (lf 8264866511433774596240) (lf 12214255633) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399648939) (lf 12765570287955625000986) (lf 210015244501054))) (node (node (node (lf 368669) (lf 3457321) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 128657491050586) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570617411) (lf 1585320401323032608)) (node (node (lf 117110136283283) (lf 3277149) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715651750) (lf 129207314768067) (lf 13355938164155175485482)) (node (node (lf 4093911069) (lf 12214902838) (lf 4093911069) (lf 4093911069)) (lf 100617327796375) (lf 1744981) (lf 140203773485287)) (node (node (lf 15235113123) (lf 16912449553) (lf 15235113123) (lf 15235113123)) (lf 68723570860077) (lf 68725987057755) (lf 2072801))) (node (node (node (lf 647199) (lf 3359031) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 131957099724906) (lf 129205167055019) (lf 129205167055019)) (lf 14295802051) (lf 15772475619)) (node (node (lf 10268893331) (lf 3424615) (lf 10268893331) (lf 10268893331)) (lf 1466419) (lf 14832738507) (lf 68727060930667)) (node (node (lf 1302559) (lf 17046683653) (lf 1302559) (lf 1302559)) (lf 101717107974313) (lf 120960776315028) (lf 13577312605488510795824)) (node (node (lf 810740302977712260) (lf 98967321215016) (lf 810740302977712260) (lf 810740302977712260)) (lf 12685058205) (lf 139103322218715) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 139650057355316) (lf 127005875314855) (lf 127005875314855)) (lf 17114325179) (lf 69825498701855)) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 14027382921) (lf 128108608643271)) (node (node (lf 119309428007063) (lf 3252619) (lf 119309428007063) (lf 119309428007063)) (lf 1482805) (lf 14027448523) (lf 1135039063399415980)) (node (node (lf 14966841503) (lf 16107233392) (lf 14966841503) (lf 14966841503)) (lf 34638710399003) (lf 16711884953) (lf 2072701))) (node (node (node (lf 1122439) (lf 3211553) (lf 1122439) (lf 1122439)) (node (lf 10920724715757726105608) (lf 138550948364346) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1564857) (lf 140202699612319)) (node (node (lf 46730922074131) (lf 3162451) (lf 46730922074131) (lf 46730922074131)) (lf 7449468967) (lf 58829979639883) (lf 16712081641)) (node (node (lf 120407060603027) (lf 3506559) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 14027448525) (lf 69826438324303)) (node (node (lf 3422855203) (lf 14227767313) (lf 3422855203) (lf 3422855203)) (lf 105015911276699) (lf 122610379350219) (lf 140203773386943))) (node (node (node (lf 1286289) (lf 3244331) (lf 1286289) (lf 1286289)) (node (lf 58827831894059) (lf 139652607492186) (lf 58827831894059) (lf 58827831894059)) (lf 13624713411) (lf 15101305049)) (node (node (lf 117110136348821) (lf 3375457) (lf 117110136348821) (lf 117110136348821)) (lf 11215841098488869093392) (lf 1679437) (lf 130307900137643)) (node (node (lf 85837127663781805736280084) (lf 14630469637) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 828762948696850582) (lf 51132995510293) (lf 140203773485231)) (node (node (lf 2751766563) (lf 92369177608216) (lf 2751766563) (lf 2751766563)) (lf 11658617006051033448476) (lf 68725718605853) (lf 1144052860462170336))) (node (node (node (lf 1695889) (lf 3522871) (lf 1695889) (lf 1695889)) (node (lf 1053944578930204834) (lf 16644964464) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1630279) (lf 15772442787)) (node (node (lf 100615985488019) (lf 3391851) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 15906513101) (lf 7315742797)) (node (node (lf 6375612447) (lf 1187975) (lf 6375612447) (lf 6375612447)) (lf 12416639129) (lf 14967054487) (lf 16175194349)) (node (node (lf 30239321546787) (lf 123156577386536) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971885) (lf 121510733455517) (lf 3211529))))) (node (node (node (node (node (lf 155655) (lf 3260685) (lf 155655) (lf 155655)) (node (lf 56628003266595) (lf 138549740404776) (lf 56628003266595) (lf 56628003266595)) (lf 34638576148511) (lf 123709890928797)) (node (node (lf 1695903) (lf 3391803) (lf 1695903) (lf 1695903)) (node (lf 4094009387) (lf 139654889193596) (lf 4094009387) (lf 4094009387)) (lf 1695943) (lf 195720318304324)) (node (node (lf 1253401) (lf 3375473) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 1695823) (lf 7584194637)) (node (node (lf 6375596055) (lf 12080701492) (lf 6375596055) (lf 6375596055)) (lf 12416622761) (lf 122060287819926) (lf 16175145137))) (node (node (node (lf 172037) (lf 3375385) (lf 172037) (lf 172037)) (node (lf 6715398561535624495238) (lf 128655075131446) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 17114325151) (lf 123710025195727)) (node (node (lf 3422773267) (lf 3342663) (lf 3422773267) (lf 3422773267)) (lf 15906349229) (lf 15637979273) (lf 1071984270166999238)) (node (node (lf 7969822190145161560200) (lf 3391869) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608782356) (lf 14966972619) (lf 69826572574827)) (node (node (lf 53328528777241) (lf 17046683655) (lf 53328528777241) (lf 53328528777241)) (lf 11584834534455804051498) (lf 136903762026649) (lf 1711436585126035516))) (node (node (node (lf 9739988966106397196292) (lf 3227941) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128104447402149) (lf 128657088397396) (lf 128104447402149) (lf 128104447402149)) (lf 855787295642878112) (lf 53332690051153)) (node (node (lf 46732801187861) (lf 3473749) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 129206509478091) (lf 1925227)) (node (node (lf 120409073868947) (lf 1187973) (lf 120409073868947) (lf 120409073868947)) (lf 34638307680295) (lf 8855446076609906966672) (lf 132507192090855)) (node (node (lf 11208532131) (lf 15436226662) (lf 11208532131) (lf 11208532131)) (lf 855787295844155546) (lf 122060556427418) (lf 17114800353))) (node (node (node (lf 1679517) (lf 3309873) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 138553498501216) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 811075)) (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (lf 11879702697) (lf 6241787981) (lf 1071986469458690250)) (node (node (lf 10805813397) (lf 15704563818) (lf 10805813397) (lf 10805813397)) (lf 31339772813337) (lf 1531274456545656852) (lf 8855513644349823500462)) (node (node (lf 3557138469) (lf 123155503644696) (lf 3557138469) (lf 3557138469)) (lf 16980091067) (lf 68725987057693) (lf 3227907)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 119858847760436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672815) (lf 9298167940976811278492)) (node (node (lf 270353) (lf 3277117) (lf 270353) (lf 270353)) (lf 7315267629) (lf 127007486173379) (lf 195720318058532)) (node (node (lf 10330428900450345598996) (lf 3482023) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12148170899) (lf 7449747535) (lf 8389501005)) (node (node (lf 12819112095) (lf 14630469639) (lf 12819112095) (lf 12819112095)) (lf 136901614280873) (lf 16711885013) (lf 679987))) (node (node (node (lf 1220741) (lf 3195163) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 139650191573046) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 15101321375)) (node (node (lf 10403094675) (lf 3260747) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 1044949476048404616) (lf 1071983720075411622)) (node (node (lf 50031738740763) (lf 3506557) (lf 50031738740763) (lf 50031738740763)) (lf 101716973740181) (lf 16040845519) (lf 62129856897103)) (node (node (lf 10805813401) (lf 11274616849) (lf 10805813401) (lf 10805813401)) (lf 11584834533905444192282) (lf 51133398278171) (lf 69826438225983))) (node (node (node (lf 237585) (lf 3375401) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 139652204838996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570601027) (lf 1585320401457348640)) (node (node (lf 117108257235091) (lf 3391835) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 120410416439491) (lf 13355938164705535475786)) (node (node (lf 2214830107) (lf 12080021509) (lf 2214830107) (lf 2214830107)) (lf 11437233557518980268054) (lf 6107586627) (lf 132507192058063)) (node (node (lf 12013854883) (lf 16107315312) (lf 12013854883) (lf 12013854883)) (lf 33539064504365) (lf 1810525) (lf 16980582641))) (node (node (node (lf 385041) (lf 3473717) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 16644882534) (lf 129205167038635) (lf 129205167038635)) (lf 5704884293) (lf 6913024035)) (node (node (lf 10256632912558071889926) (lf 3539301) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 16174686381) (lf 7315628109) (lf 1071985919098699946)) (node (node (lf 14832345237) (lf 2031749) (lf 14832345237) (lf 14832345237)) (lf 1405154423445192728) (lf 121510330671253) (lf 62129856946257)) (node (node (lf 99517413499043) (lf 16644243480) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021037) (lf 105181121517887267174711324) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 3326223) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 131953475846196) (lf 127004935774371) (lf 127004935774371)) (lf 12819325111) (lf 69825498701915)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (lf 11879686315) (lf 13356277897) (lf 1612345298024710182)) (node (node (lf 88520954929301) (lf 3473779) (lf 88520954929301) (lf 88520954929301)) (lf 12550824099) (lf 6375989319) (lf 139104127639757)) (node (node (lf 14966579355) (lf 15704342535) (lf 14966579355) (lf 14966579355)) (lf 16711622809) (lf 15101272217) (lf 16712016089))) (node (node (node (lf 188423) (lf 3490077) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 128655343566906) (lf 26940786647049) (lf 26940786647049)) (lf 9371806279240076607646) (lf 17114587355)) (node (node (lf 801725406134829203) (lf 3211601) (lf 801725406134829203) (lf 801725406134829203)) (lf 4228243499) (lf 1663051) (lf 16712016103)) (node (node (lf 102815008792731) (lf 3408255) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 62128917192781) (lf 69826438324327)) (node (node (lf 1335331) (lf 12215001142) (lf 1335331) (lf 1335331)) (lf 103916399648923) (lf 12765570287955624935450) (lf 1720444884026638398))) (node (node (node (lf 630813) (lf 3522857) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 131956025983066) (lf 1400875) (lf 1400875)) (lf 5570650179) (lf 15101321437)) (node (node (lf 99516339658901) (lf 3342685) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 981897982156300482) (lf 131407546245347)) (node (node (lf 4093878293) (lf 12482723845) (lf 4093878293) (lf 4093878293)) (lf 105015642742935) (lf 51132995625029) (lf 131407411994831)) (node (node (lf 8338730055520019054755) (lf 16912621692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860061) (lf 53332555816989) (lf 2040049))) (node (node (node (lf 9961593105864873607174) (lf 3408183) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 16644915306) (lf 129205167022243) (lf 129205167022243)) (lf 117111747289283) (lf 15504007363)) (node (node (lf 100615985504407) (lf 3457383) (lf 100615985504407) (lf 100615985504407)) (lf 3691421747) (lf 15906480331) (lf 62129722712141)) (node (node (lf 2214846491) (lf 17046741118) (lf 2214846491) (lf 2214846491)) (lf 101717107974297) (lf 118761551593620) (lf 13577312605488510795824)) (node (node (lf 810742502000967812) (lf 100066832859176) (lf 810742502000967812) (lf 810742502000967812)) (lf 16980091061) (lf 123709890977949) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3162391) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 116560447045686) (lf 100617059360931) (lf 100617059360931)) (lf 12819292335) (lf 69825364451407)) (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (lf 11879686309) (lf 15638143175) (lf 128108608643239)) (node (node (lf 119307817394325) (lf 3449251) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834789) (lf 14027448519) (lf 1080994218401956012)) (node (node (lf 8191210140627843104918) (lf 2031623) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064487979) (lf 15101272277) (lf 208915598770268))) (node (node (node (lf 1237127) (lf 3244321) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218129416) (lf 139650460008506) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1564833) (lf 17114587343)) (node (node (lf 46731190509587) (lf 3227987) (lf 46731190509587) (lf 46731190509587)) (lf 7449600047) (lf 58829979607107) (lf 136905372803241)) (node (node (lf 120409073885339) (lf 57349) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 16174948559) (lf 69826438324271)) (node (node (lf 2886000675) (lf 14228267092) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 122610379350171) (lf 140203706269886))) (node (node (node (lf 1417361) (lf 3260715) (lf 1417361) (lf 1417361)) (node (lf 58827831861283) (lf 126458870415456) (lf 58827831861283) (lf 58827831861283)) (lf 15235326147) (lf 8302034753247350751392)) (node (node (lf 6641530511650192507012) (lf 3408225) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11216124826914795126800) (lf 5436448843) (lf 131407411962059)) (node (node (lf 10805813403) (lf 15033171973) (lf 10805813403) (lf 10805813403)) (lf 855785096552431766) (lf 1531274456545771588) (lf 140203773452495)) (node (node (lf 3557072931) (lf 98966247473176) (lf 3557072931) (lf 3557072931)) (lf 11658900734477227884572) (lf 53332555767885) (lf 3162371))) (node (node (node (lf 1302663) (lf 3178809) (lf 1302663) (lf 1302663)) (node (lf 1053944579064422562) (lf 138554572243056) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630151012419) (lf 1053968771877191842)) (node (node (lf 10671546515) (lf 3441003) (lf 10671546515) (lf 10671546515)) (lf 3959873587) (lf 14832738501) (lf 7315742765)) (node (node (lf 2080595991) (lf 10200743943) (lf 2080595991) (lf 2080595991)) (lf 16711622839) (lf 14966907031) (lf 16175194345)) (node (node (lf 56627600613411) (lf 126455112319016) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971869) (lf 139103053766861) (lf 3227913))))) (node (node (node (node (node (lf 548871) (lf 3293453) (lf 548871) (lf 548871)) (node (lf 56628540137507) (lf 139649252048936) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705591) (lf 139103053717709)) (node (node (lf 1695919) (lf 3440955) (lf 1695919) (lf 1695919)) (lf 7315234859) (lf 15503843527) (lf 195720318304292)) (node (node (lf 31338296188951) (lf 3408241) (lf 31338296188951) (lf 31338296188951)) (lf 12282405043) (lf 5436465227) (lf 7584194605)) (node (node (lf 6375858207) (lf 12214255623) (lf 6375858207) (lf 6375858207)) (lf 12416622745) (lf 14899789974) (lf 8892402629997261095088))) (node (node (node (lf 303109) (lf 3408153) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 131953610063926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 105015911309487) (lf 123710025195679)) (node (node (lf 5570256915) (lf 3162443) (lf 5570256915) (lf 5570256915)) (lf 8707709976289488486564) (lf 15638143185) (lf 1071984270166999206)) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (lf 11363446580124630417428) (lf 16040714443) (lf 62129856929871)) (node (node (lf 10625473221738958618640) (lf 17046757502) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11584834534455804051482) (lf 16711884953) (lf 16980484317))) (node (node (node (lf 9740061023700435124228) (lf 3211559) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104984289445) (lf 131955623329876) (lf 128104984289445) (lf 128104984289445)) (lf 1597507) (lf 53332690051105)) (node (node (lf 83418980732527781374738436) (lf 3490133) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11745452199) (lf 120410282221763) (lf 59930565173291)) (node (node (lf 837756402579759250) (lf 10200743941) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307581975) (lf 6107603027) (lf 140203907735787)) (node (node (lf 11476967587) (lf 15704342545) (lf 11476967587) (lf 11476967587)) (lf 846779546229620890) (lf 999920078253801626) (lf 2089209))) (node (node (node (lf 1679533) (lf 3375413) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 139653010145376) (lf 129204361732267) (lf 129204361732267)) (lf 46734412128323) (lf 811043)) (node (node (lf 30238247673875) (lf 3391845) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849705) (lf 7315529805) (lf 1071986469458690218)) (node (node (lf 12684894365) (lf 16107044869) (lf 12684894365) (lf 12684894365)) (lf 31339772715033) (lf 121510599237829) (lf 9372026984762365821102)) (node (node (lf 88253503491431971867082756) (lf 126454038577176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 68725718556749) (lf 3293443)))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 123157382692916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216672799) (lf 9298154428528259072156)) (node (node (lf 401425) (lf 3277119) (lf 401425) (lf 401425)) (lf 4094009381) (lf 15503777987) (lf 1892455)) (node (node (lf 10330428896601853558792) (lf 3359091) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12550856883) (lf 5302214727) (lf 8389500973)) (node (node (lf 14966595743) (lf 15033171975) (lf 14966595743) (lf 14966595743)) (lf 136901614280857) (lf 14564368537) (lf 203416228479026))) (node (node (node (lf 1351813) (lf 3244315) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 119859250413626) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866527) (lf 140202833862863)) (node (node (lf 10403111059) (lf 3293515) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 1044953874094915720) (lf 136905372803303)) (node (node (lf 50031738707987) (lf 3539325) (lf 50031738707987) (lf 50031738707987)) (lf 103915996995733) (lf 8781650092566125297862) (lf 62129856897071)) (node (node (lf 15100813469) (lf 12080021521) (lf 15100813469) (lf 15100813469)) (lf 105016045559987) (lf 52232909905947) (lf 210015244632158))) (node (node (node (lf 368657) (lf 3408169) (lf 368657) (lf 368657)) (node (lf 8560118005452542083208) (lf 123159932829786) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644342851) (lf 12986944728738600452128)) (node (node (lf 99516339626131) (lf 3440987) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 129206509461699) (lf 13355938164705535475754)) (node (node (lf 1946378261) (lf 12080685108) (lf 1946378261) (lf 1946378261)) (lf 11437260579116744491030) (lf 6107586579) (lf 132507192058031)) (node (node (lf 15235080355) (lf 2031633) (lf 15235080355) (lf 15235080355)) (lf 33539064504349) (lf 53332555817045) (lf 2072825))) (node (node (node (lf 647185) (lf 3506485) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 138553901154406) (lf 102816082649251) (lf 102816082649251)) (lf 11953868503918561476612) (lf 7181459523)) (node (node (lf 10256632915856606773254) (lf 3359079) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 16174686377) (lf 14027432139) (lf 1941613)) (node (node (lf 14832607389) (lf 16912449541) (lf 14832607389) (lf 14832607389)) (lf 1405154423310975000) (lf 120960776315076) (lf 1657386792662171728)) (node (node (lf 99517413531813) (lf 138548666662936) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021021) (lf 123709890978005) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 3424531) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 16644472884) (lf 100617059377319) (lf 100617059377319)) (lf 12819325103) (lf 53332690034719)) (node (node (lf 1450129) (lf 3178821) (lf 1450129) (lf 1450129)) (lf 11611234469) (lf 14564335815) (lf 1612349146650951718)) (node (node (lf 84122774184073) (lf 3506547) (lf 84122774184073) (lf 84122774184073)) (lf 12550824083) (lf 7449731143) (lf 139104127639725)) (node (node (lf 12819095703) (lf 15704580202) (lf 12819095703) (lf 12819095703)) (lf 136901614182553) (lf 2040025) (lf 16712016057))) (node (node (node (lf 319495) (lf 3522845) (lf 319495) (lf 319495)) (node (lf 10920724719606218145828) (lf 131953878499386) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12819341497) (lf 14967070879)) (node (node (lf 1220629) (lf 3244369) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 58829040083011) (lf 136904835915945)) (node (node (lf 120407194837147) (lf 3441023) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 12396644407632502292496) (lf 61030076833871)) (node (node (lf 2617548835) (lf 12482723857) (lf 2617548835) (lf 2617548835)) (lf 103916399583387) (lf 12765561280206010400794) (lf 1720444884026638398))) (node (node (node (lf 630829) (lf 3162411) (lf 630829) (lf 630829)) (node (lf 32438613270563) (lf 16644784218) (lf 32438613270563) (lf 32438613270563)) (lf 6644392003) (lf 15101321425)) (node (node (lf 117108525703317) (lf 3277151) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688745) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 6241361941) (lf 14227767301) (lf 6241361941) (lf 6241361941)) (lf 855785096552530086) (lf 51132995624981) (lf 131407411994799)) (node (node (lf 1351717) (lf 17046683665) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 68725718605909) (lf 2040033))) (node (node (node (lf 1302673) (lf 3424567) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 138554169589866) (lf 837765199746654370) (lf 837765199746654370)) (lf 14295867589) (lf 15504007331)) (node (node (lf 10671562903) (lf 3539303) (lf 10671562903) (lf 10671562903)) (lf 3959857203) (lf 14027432133) (lf 62129722712109)) (node (node (lf 2214846487) (lf 139271) (lf 2214846487) (lf 2214846487)) (lf 136901614297269) (lf 120960574849172) (lf 1657386792661942320)) (node (node (lf 810742502202318980) (lf 116559507521576) (lf 810742502202318980) (lf 810742502202318980)) (lf 16980091053) (lf 121510733455565) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 119858981978166) (lf 127005338427555) (lf 127005338427555)) (lf 12819292319) (lf 69825364451359)) (node (node (lf 3422724115) (lf 3162439) (lf 3422724115) (lf 3422724115)) (lf 15906250925) (lf 15637995657) (lf 131407277777063)) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661834773) (lf 14966989007) (lf 1135039063399170220)) (node (node (lf 1318945) (lf 2031751) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 136904298930389) (lf 208915598770236))) (node (node (node (lf 1368199) (lf 3277089) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 119860995244116) (lf 97318121824421) (lf 97318121824421)) (lf 1548473) (lf 17114587295)) (node (node (lf 46732801122323) (lf 3375445) (lf 46732801122323) (lf 46732801122323)) (lf 11879702699) (lf 12175256455500821782594) (lf 16175145129)) (node (node (lf 102815008776339) (lf 1105925) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 15101206733) (lf 69826438291535)) (node (node (lf 3422871587) (lf 14630469649) (lf 3422871587) (lf 3422871587)) (lf 102816351084699) (lf 121510733373595) (lf 17114833145))) (node (node (node (lf 1679505) (lf 3309867) (lf 1679505) (lf 1679505)) (node (lf 10994520702001000833058) (lf 128657893703776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624729795) (lf 1859683)) (node (node (lf 7822122132367603810436) (lf 3440993) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11216124826914660876304) (lf 5167996997) (lf 131407411962027)) (node (node (lf 10537361557) (lf 15435874309) (lf 10537361557) (lf 10537361557)) (lf 855784546461073558) (lf 1531274456545771540) (lf 140203773452463)) (node (node (lf 29140078370853) (lf 100065759117336) (lf 29140078370853) (lf 29140078370853)) (lf 12685107381) (lf 68725987057749) (lf 3187075))) (node (node (node (lf 1433735) (lf 3211577) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 139654083887216) (lf 1417261) (lf 1417261)) (lf 1468216364241534982) (lf 7315677221)) (node (node (lf 12282159251) (lf 3457387) (lf 12282159251) (lf 12282159251)) (lf 3691405347) (lf 15906480325) (lf 68726792478797)) (node (node (lf 4228112411) (lf 11274616839) (lf 4228112411) (lf 4228112411)) (lf 101717107875993) (lf 14899937478) (lf 132507192074417)) (node (node (lf 30239724216359) (lf 128654135607336) (lf 30239724216359) (lf 30239724216359)) (lf 9298010295745849426076) (lf 139103053766813) (lf 3178765))))) (node (node (node (node (node (lf 286739) (lf 3326221) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 100067638165556) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705583) (lf 139103053717661)) (node (node (lf 927837191354318982) (lf 3522875) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288703013) (lf 1892551) (lf 195719646969892)) (node (node (lf 31338296188949) (lf 3441009) (lf 31338296188949) (lf 31338296188949)) (lf 12550840499) (lf 5436465223) (lf 68727060930637)) (node (node (lf 10805829787) (lf 12214919222) (lf 10805829787) (lf 10805829787)) (lf 16711622837) (lf 15101272277) (lf 811091))) (node (node (node (lf 565253) (lf 3424537) (lf 565253) (lf 565253)) (node (lf 8486322024707362447494) (lf 16644489270) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 105015911309471) (lf 15101321423)) (node (node (lf 82814444134824463330082835) (lf 3195211) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1433647) (lf 1044953874766020804) (lf 1044962122311188646)) (node (node (lf 50029859676187) (lf 3441021) (lf 50029859676187) (lf 50029859676187)) (lf 11363464594523139899412) (lf 14966972615) (lf 62129856929839)) (node (node (lf 10805829789) (lf 10200743953) (lf 10805829789) (lf 10805829789)) (lf 11584834534455803985946) (lf 1794139) (lf 139104060407996))) (node (node (node (lf 11342651529) (lf 3227943) (lf 11342651529) (lf 11342651529)) (node (lf 128105521160357) (lf 16644735060) (lf 128105521160357) (lf 128105521160357)) (lf 4765294659) (lf 53332689952801)) (node (node (lf 86321931657363) (lf 3539285) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 129206375243971) (lf 61030076801099)) (node (node (lf 981871590655615122) (lf 11274616837) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579666835947558) (lf 5704933443) (lf 132507192090831)) (node (node (lf 15235063971) (lf 15704662122) (lf 15235063971) (lf 15235063971)) (lf 855786745484361882) (lf 120960977551514) (lf 2089201))) (node (node (node (lf 918828892453732484) (lf 3391797) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 128658296356966) (lf 102815948431523) (lf 102815948431523)) (lf 5167947843) (lf 7181492323)) (node (node (lf 30238650327059) (lf 3424613) (lf 30238650327059) (lf 30238650327059)) (lf 11879686313) (lf 6241755205) (lf 1071986469458493610)) (node (node (lf 14832378013) (lf 16107217008) (lf 14832378013) (lf 14832378013)) (lf 31339638497305) (lf 121510599237781) (lf 9372026984762097385646)) (node (node (lf 95119098552483) (lf 128653061865496) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 68725718556701) (lf 3326211)))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 126455917625396) (lf 96218610196643) (lf 96218610196643)) (lf 11732412989545260630046) (lf 9298167940976408625308)) (node (node (lf 663569) (lf 3309887) (lf 663569) (lf 663569)) (lf 7315234853) (lf 15503843527) (lf 1612349146651181126)) (node (node (lf 10330428900450345598984) (lf 3391859) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12282388643) (lf 6375989323) (lf 132507057873101)) (node (node (lf 10671579287) (lf 15435874311) (lf 10671579287) (lf 10671579287)) (lf 12416524441) (lf 1843417) (lf 1859763))) (node (node (node (lf 1613957) (lf 3277083) (lf 1613957) (lf 1613957)) (node (lf 31339370061863) (lf 123157785346106) (lf 31339370061863) (lf 31339370061863)) (lf 140200551833775) (lf 140202833862815)) (node (node (lf 12013723795) (lf 3342667) (lf 12013723795) (lf 12013723795)) (lf 7449485359) (lf 1044953874766020744) (lf 16175145191)) (node (node (lf 10404224882845128286226) (lf 3359103) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 99517816152213) (lf 1712209) (lf 69826572574799)) (node (node (lf 15100813465) (lf 12080783412) (lf 15100813465) (lf 15100813465)) (lf 105016045559963) (lf 12765570287955625001034) (lf 210015244632126))) (node (node (node (lf 630801) (lf 3424553) (lf 630801) (lf 630801)) (node (lf 8560118009301034123400) (lf 126458467762266) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033746499) (lf 1585320401457250336)) (node (node (lf 117108525670547) (lf 3490139) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 129207314800843) (lf 13355929156955920744490)) (node (node (lf 2214830101) (lf 12214255621) (lf 2214830101) (lf 2214830101)) (lf 101717107859607) (lf 12470404363979179180050) (lf 140203907735759)) (node (node (lf 12013887651) (lf 2031761) (lf 12013887651) (lf 12013887651)) (lf 68723570860085) (lf 53332555817037) (lf 2072817))) (node (node (node (lf 385055) (lf 3522869) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 139653412798566) (lf 129204361715875) (lf 129204361715875)) (lf 13758931139) (lf 7181459491)) (node (node (lf 87421443301523) (lf 3408231) (lf 87421443301523) (lf 87421443301523)) (lf 8855234388183685070992) (lf 13758980293) (lf 7584194667)) (node (node (lf 8117414157133615939732) (lf 16912523388) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416639157) (lf 990910679573102740) (lf 1657386792662171696)) (node (node (lf 774711505958748292) (lf 139648178307096) (lf 774711505958748292) (lf 774711505958748292)) (lf 12685058221) (lf 123709890977997) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 138550545711156) (lf 127005338443943) (lf 127005338443943)) (lf 12819325087) (lf 69825498701903)) (node (node (lf 1712273) (lf 3195205) (lf 1712273) (lf 1712273)) (lf 12684992683) (lf 15638077639) (lf 13208364209366475784230)) (node (node (lf 101715094462613) (lf 3539315) (lf 101715094462613) (lf 101715094462613)) (lf 6863008549520194945170) (lf 7449862223) (lf 1135039063399416012)) (node (node (lf 14966579351) (lf 16107044871) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 1777817) (lf 136904768684216))) (node (node (node (lf 581639) (lf 3178785) (lf 581639) (lf 581639)) (node (lf 10920688686960707141640) (lf 16644522042) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1564861) (lf 140202699612367)) (node (node (lf 29138736029715) (lf 3342673) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 58829979623499) (lf 15638257833)) (node (node (lf 102814874558611) (lf 3473791) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 12396716465226540220432) (lf 61030076833839)) (node (node (lf 2885984291) (lf 12483436602) (lf 2885984291) (lf 2885984291)) (lf 105015911276715) (lf 12765570287405265141786) (lf 17114718399))) (node (node (node (lf 9887797121271134814212) (lf 3195179) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831877675) (lf 138553095848026) (lf 58827831877675) (lf 58827831877675)) (lf 13356277955) (lf 15101321377)) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672361) (lf 1053962173398221003) (lf 130307900334251)) (node (node (lf 6241624093) (lf 14228168788) (lf 6241624093) (lf 6241624093)) (lf 855785096552530070) (lf 46734814781461) (lf 140203773485263)) (node (node (lf 29139809902627) (lf 17046839422) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 68725718605901) (lf 1974497))) (node (node (node (lf 1433745) (lf 3473719) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 139653681234026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 954875284410613892) (lf 15772442819)) (node (node (lf 12282175639) (lf 3359083) (lf 12282175639) (lf 12282175639)) (lf 3557187619) (lf 14832771277) (lf 8389501035)) (node (node (lf 4228128799) (lf 1187847) (lf 4228128799) (lf 4228128799)) (lf 12416639145) (lf 14967054535) (lf 1657386792527724592)) (node (node (lf 1368103) (lf 119858042454056) (lf 1368103) (lf 1368103)) (lf 16980091037) (lf 139103053766869) (lf 3178761)))) (node (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 123157516910646) (lf 127005875298467) (lf 127005875298467)) (lf 17114325175) (lf 12913153249393756454942)) (node (node (lf 5570207763) (lf 3211591) (lf 5570207763) (lf 5570207763)) (lf 12684992677) (lf 15638077637) (lf 131407143526567)) (node (node (lf 7969822186296669536392) (lf 3219847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 29140480991253) (lf 16040730831) (lf 1957999)) (node (node (lf 53328528793629) (lf 16912449543) (lf 53328528793629) (lf 53328528793629)) (lf 34638576115755) (lf 16711885013) (lf 208915598639164))) (node (node (node (lf 1630343) (lf 3457315) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 123159530176596) (lf 101716168335525) (lf 101716168335525)) (lf 1548465) (lf 9371954918371161129118)) (node (node (lf 29139004497941) (lf 3391829) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 12175328513094859710530) (lf 16712016041)) (node (node (lf 120407194820755) (lf 1089543) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 16174948557) (lf 69826438291503)) (node (node (lf 6644129827) (lf 15033171985) (lf 6644129827) (lf 6644129827)) (lf 855787295844221098) (lf 122610245001371) (lf 2089213))) (node (node (node (lf 1679493) (lf 3178801) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 131956428636256) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235342531) (lf 843875)) (node (node (lf 7822230220957683957892) (lf 3490145) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97318524526761) (lf 6241755211) (lf 131407411765419)) (node (node (lf 12684861595) (lf 15436128358) (lf 12684861595) (lf 12684861595)) (lf 1515577) (lf 1531270608053633044) (lf 9372026984762366017742)) (node (node (lf 3020234789) (lf 116558433779736) (lf 3020234789) (lf 3020234789)) (lf 12685107373) (lf 53332555767837) (lf 3195139))) (node (node (node (lf 1695879) (lf 3277113) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 16913465468) (lf 3288703019) (lf 3288703019)) (lf 1630403) (lf 6644342821)) (node (node (lf 12282224791) (lf 3285391) (lf 12282224791) (lf 12282224791)) (lf 3691405331) (lf 15906611405) (lf 68726792478765)) (node (node (lf 6375596059) (lf 11275395112) (lf 6375596059) (lf 6375596059)) (lf 136901614297257) (lf 14899937430) (lf 16175194321)) (node (node (lf 56628003282983) (lf 131952670539816) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 123709890928845) (lf 3195149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce2542c0d70ae5 0x8643534a8783d2 0x2a2e07b85809513 0x2a3622d84590dc5) (w 0x1e6c547c7ed124d 0x2a4e40580729523 0x247c4054a958fc2 0x2a5e00580730fbe)) (q (w 0x118254cc205040e 0x121c2be4a9b8996 0x2a7e20287ae953b 0xf02544c78f1511) (w 0x1702550c30707ba 0x2a962678aa38c6e 0x2a9e38a871300cd 0x1ff2438c93110e1))) (q (q (w 0x2aa602b87db123a 0x19e400f4aab8016 0x13443744aad8cee 0x1f6c0054aaf8cee) (w 0x2ac639086908fb7 0x15c559c7e10ffd 0x160255bc80b156b 0x13cc0334ab98b2e)) (q (w 0x2aee37286eb0546 0x2aa255ec5fb00cd 0x1e42554c00b03c6 0x219c1914abf8ce2) (w 0x8041a34ac18fd6 0x2b163f788e89587 0x170a563c1430b85 0x1572564c3c10332)))) (q (q (q (w 0x242c4794acb816a 0x2b3613183c291e7 0x171a567c3b30b85 0xb3c0434ad189e6) (w 0x23de49888f695a7 0x1bdc3654ad59242 0x1d0c3754ad78cc2 0x198437786cc95b3)) (q (w 0x2b7613986ea95b7 0x2b7e3ae8529010d 0x2252569c52915a5 0x972570c8a5123a) (w 0x162c2bf4ae38552 0x1f7c331800a95cb 0x15143c647e18fc2 0x1c1c384805695cf))) (q (q (w 0x2bae32f868495d3 0xc82576c93111d9 0x216a577c2f5079e 0x16542c0485b91fe) (w 0xdd41ac4af1890e 0x16242c04af3860a 0x228648c88a095eb 0x24d257bc4870d4d)) (q (w 0x121c57a4af99236 0x94011832495f7 0x107420d808695fb 0x250449e837b06b6) (w 0x22063fa88809283 0x24644234aff8746 0x2c0632f8686908f 0x1612581c5d10f3d))))) (q (q (q (q (w 0x24c44974b058c66 0x2c26562886a960f 0x1e5a585c38b0f2d 0x249445f4b0d8b2a) (w 0x2c3e1c88b0c917f 0xc9446288e110d9 0x23a448588c29623 0x231258ac55f1627)) (q (w 0x1afc58747f18fe2 0xfd61fa8066961f 0x1722437c7f310dd 0x18d42c24b1789a2) (w 0xc141b783569633 0x2c76308857e9637 0x23ba585c6bf1615 0x23943488b1f8fd6))) (q (q (w 0x2c8e20c8aa09643 0x2192592c6bf1619 0xe443cb4b2790e2 0xcd2595c58b1653) (w 0x2cbe0e18b2d886e 0x2bcc58d82cb044a 0x24f61bd893d060a 0x248a598c58b0f2d)) (q (w 0x247c40e4b33924a 0x17742b1481d9056 0x2cde11c8946966b 0x15b259cc47f0b01) (w 0x133c2e44b3b88e6 0x1fbc4284b3d8c62 0xc141ba835690a3 0x1fd4481876e967f)))) (q (q (q (w 0xc341ab4b41925e 0x2d161f483c09687 0x2baa5a3c3e30781 0xc345a34b498e02) (w 0x20ae48f882a968f 0x2d2e03981311016 0x1eba5a6c3070781 0x251a5a7c7b10a2e)) (q (w 0x2bc44ae86bf0402 0x2d4e23a856c96a3 0x1eba5aac4870b05 0x23844144b5795f2) (w 0x251c5a88b289053 0x2bd4243895d0402 0x2d6649288e496a3 0x2cda433c92510cd))) (q (q (w 0x2cde01280210d7e 0x1eb21edc88907b5 0x11e4347450b8a16 0x2d6e16580869113) (w 0xca4412c8671049 0x9401180210222 0x2d7e58388d896bb 0x121c3514b618f5a)) (q (w 0x2d965ac884c96c7 0x1a425a1c4131685 0x1a4a5b3c65f0e52 0x197c3474b698cbe) (w 0x23025b6c72916d7 0x2a3c4344b6f951e 0x2dce20f8b1a96e3 0x2dd601380251601)))))) (q (q (q (q (q (w 0x24bc3fa88e30d0d 0x2de65b8879e96ef 0x213a5bdcb0711c5 0x1cf43d6484f9236) (w 0x1e5c0fb8b3696fb 0x1a524a0c37b1282 0x23c44a0894f16a2 0x24d43fa87ed1096)) (q (w 0x212e39487ad125e 0xf1a3f9c7f310a5 0xdd43cb48538286 0x2cde380879a9283) (w 0x158c46087ed124e 0x25725a8c9550bba 0x11e430884871096 0x25c457285810a4e))) (q (q (w 0x2d443e989650f8a 0x1f4c4ad896d12ca 0x9c01187d50f9a 0x2212425c59501c6) (w 0x2d4643483a50fda 0xd9c4a7893d1295 0x1acc35f894706ca 0x24f62ca835f0f2e)) (q (w 0x212a5bfcb7512b9 0x172249ec0e3127a 0x1e3c3724b818286 0x2e161e783a49707) (w 0x1fa603987e91025 0x204e1c182ed0885 0x2e1e18383dd0669 0x2cd601380231669)))) (q (q (q (w 0x142a5c4c2e30885 0x24f44b4450b8a12 0x2e2e380879c927b 0x223640788ff1119) (w 0x24da5c6c073081e 0x1ca447487af0fde 0x1ad44ae8b75171f 0x2e4e57688e29723)) (q (w 0x197c3948b2116e9 0x1ad45c8895d068a 0x212e4258968868b 0x2514590c5990f2d) (w 0x1acc5bf4b91927a 0x2dfc5c7895c96ff 0x1f144b883410d66 0x21ea1a0c7d312ca))) (q (q (w 0x3ac1b4881b123a 0x24f4000893b0682 0x25a4425835f1722 0x3ae58389208003) (w 0xd7c5c843418f36 0xd841a2894686d3 0x1fbc4748b7e868b 0xbd41e7832710d6)) (q (w 0xd144a78b4312a6 0x1f4c4b6897112ca 0x8c1b487cd0f8a 0x41af80e3004a) (w 0x1ed2000c84b12d2 0x238c39487f5125e 0xda633886a2868b 0x230c3f788e90d0d))))) (q (q (q (q (w 0x212e0fb86a48fdf 0x1a8a461c1f70d55 0x6bc09048e98e96 0x254e24185829277) (w 0x83c1264b7f8c4e 0x2e4638f87ac971f 0x1a8a5cac58d0b01 0xfcc19b4b97890a)) (q (w 0x24ee1c7893a9733 0x161255ec5fd1579 0x295224ac57f092a 0x13ec23b4b9b8c26) (w 0x1a9c3a68222973b 0x2e7e00e848d0d46 0x1d343a580ff010d 0x12345cf86a30b0a))) (q (q (w 0x23a624788e89743 0x1a925d1c37706a9 0xfd25d2c74d043a 0x2bc08043f587ee) (w 0x70c1a78338974f 0x11642778476869f 0x229648e88a49753 0x4b425d84b71555)) (q (w 0x96c2d885af0252 0x2a444734bab84ae 0xc8a5d6c6831523 0x1bdc3cd4baf8182) (w 0x1f6e3ee87da9763 0x1ffa3eecb150d05 0x3042ae4a95952a 0x1ff63fe8056962b)))) (q (q (q (w 0xc8a5d9c6b70d45 0x2adc0394bb5817e 0x1f7e48f87de956f 0x19845dbc6ef0d05) (w 0xd1c5ab88749773 0x2ef637b879c9777 0x198437c846b0d05 0x151c2a48aaa8df3)) (q (w 0x2f061008692977f 0x1e6a5e1c6ed0f4d 0x1ccc3484bc58bba 0xdd41828334978f) (w 0x2a3e54788e69793 0xd225e5c22d0edd 0x2a3c5de4bcd85f6 0x1fb44738684979f))) (q (q (w 0x2f4e399868e97a3 0x1fd45eac8e30d09 0x19ec3c84bd7925e 0x2f6e26a85c897b3) (w 0x1a125eec6610d09 0x1eb2472c7eb11ca 0x1a9a5efc72317ae 0x87c3554be1843e)) (q (w 0x2f961bf835897c7 0x2f7e33086ef17bd 0xd225f3c7230f59 0x7443c84b27964e) (w 0x2fae0f0832497d3 0x118c5f6c1e11601 0x2fc61e4879e97df 0x2fce00c801b0cf5))))))) (q (q (q (q (q (q (w 0x24363fa890d0f19 0x2fd632f82050d21 0x16430786210c19 0xde4090460d80ba) (w 0x246c4784bf781ee 0x21d25fdc93517f3 0x2ff649a88759236 0x1e343488b1f121d)) (q (w 0x8043484b1f8402 0x3006060832497ff 0x12ba601c7cd139d 0x301624386b30b2a) (w 0x270c603c0970122 0x302e37686829813 0x23c43f689350f59 0x303639487ac8fdb))) (q (q (w 0xf1a306cc030c19 0x78457546dd8dba 0x2fce5f987909807 0x2e52607c4630ae5) (w 0x34419d4c1181ee 0x303e05a8c0e9827 0x16c260ac30d077d 0x19e456e4c17824a)) (q (w 0x1c84333868e9833 0x182c3de89ce9837 0x16402e86290c66 0x17dc300863e983b) (w 0x1806306807900ea 0x24407b83810241 0x248c59b40918126 0x2ccc46d4c1f8fd6)))) (q (q (q (w 0xff41d887909843 0x270c22186710dd6 0x1c7c39483ff138e 0x1643d687b117ce) (w 0x16e04a809300b6 0xf3c2218413136d 0x1fd4490879f0792 0x24c4d7805b125e)) (q (w 0x271a1fec9d3012a 0x3440ea8aad17be 0x25e44a18337066a 0x2f9c07587a097bf) (w 0x3f455689c70de2 0x2f7c1e48437167e 0x272c1fe83050f22 0x194c31f85b90fa6))) (q (q (w 0x1d44bc894306f6 0x183430885cb00f2 0x30744eb860113a6 0x183607587ac87fb) (w 0x3ac3cf47a18f36 0xff61fe89ce9287 0x272a556c7670dc5 0x2a844db4bdf8e02)) (q (w 0x1ec402d83ff080a 0x1e6c49087f5125e 0x272c4eb89d317be 0x1a9456e822280b7) (w 0x271c4e189b70ce2 0x2f9c38f8729080a 0x1dc4bc87ad0f62 0x248459b40779366))))) (q (q (q (q (w 0xe4403b892f0fea 0x1f4c4e5805b0f2a 0x16e4d989d713a6 0x24bc03bc9311205) (w 0x273a4bcc76d125f 0x18fc2dc85bb00b6 0x172c03c80750ca6 0xff460e86010c22)) (q (w 0x1e6576892080b7 0x1e6a1fec65f1781 0x1e6a300c7eb1246 0x194e47687f51242) (w 0xc823f5c3cf0f3d 0x1f144e747f596f2 0x271e2318682936f 0x2b7600d814317b5))) (q (q (w 0x237a5bcc6f10f35 0x2ff41a448df91c2 0x101417d8bc18f62 0x2d7e5af864a97bf) (w 0x69260ec3050f21 0x1cc40788ff107a 0x203640680729847 0x1e42612c6ef17b9)) (q (w 0x242c4844c278616 0x30a61ff83549213 0x1ec2615c2130d49 0x2442616cb6d17f6) (w 0x2be63c687ad15f2 0x23ba617c65f0e52 0x4042c24c1f983e 0x512618c01b091a)))) (q (q (q (w 0x1b841e34c338162 0x30de380876c986b 0x30e600d80ad17b5 0xcda43cc89310f1) (w 0x5443254c3b81a2 0x30f62c48a9c82a3 0x194e380865316d9 0x301c4e584791386)) (q (w 0x15f43e987c513ae 0x1742e5860f0b16 0x274c4e7805b00b2 0x273c3e689cf0faa) (w 0x17648d882680b3 0x1e42413c91b11cd 0x180448248e7861a 0x246c46046018eda))) (q (q (w 0x270e0ea8aea9183 0x156a603c42906b9 0xbd419047ef8fde 0x310620c87ba987f) (w 0x310e015802f0ae9 0x2e4e3478b930d05 0xc82622c45909a9 0x24744044b099612)) (q (w 0x197c3308a669013 0x31260ca8584988f 0x300a625c99d010d 0x15c2584c1e11612) (w 0x20941914c4d8b16 0xac0178572904b 0x2b9c4708914989f 0xf45ad48c5918a)))))) (q (q (q (q (q (w 0x243e487878c95cf 0x2d6e20e80f306ad 0xce419a816901b9 0x10f421b835498a3) (w 0x181c302806698a7 0x2d5e5ab88f08c0f 0x2a7a5f0c67517c1 0x5443cf497992f2)) (q (w 0x54649388dd0bc6 0x315603180610e35 0xe9262bc21f06b9 0x1a4262cc2fb080a) (w 0xd52478c91b11e2 0x198c2364c5b8432 0x227262ec6850d16 0x19438c489d923a))) (q (q (w 0x57c55d47178e2e 0x241238cc3c7077e 0x1a4262fc79d1666 0x1c045224c618cbe) (w 0x3196266846098c7 0x1a4203bc07711d9 0x14bc25448ed8f0e 0x61c0ad81b098cf)) (q (w 0x319e23c8c6698d3 0x15f2635c6330f75 0x18442be4c6d88fe 0x31c65928a4698df) (w 0x1eb2639c307077d 0x9cc1df4c758c22 0x31e639987ac98ef 0x1cb4039888d0821)))) (q (q (q (w 0x195c22144118e56 0x22363a887ba8caf 0x1e6a63dc295077d 0x7140f94c7d8ba2) (w 0x2ac0ae80de98ff 0x225e48f88969903 0xda2641c3c9077d 0x246444c4369890e)) (q (w 0x2e0e5c183be9133 0xb6402b8ab310c1 0x32162e88b789567 0x291a3efc7df0015) (w 0x1e42638cc710722 0x3ac5bc4c878cba 0x317c3b64c8997ce 0x322e2e88a3c98bf))) (q (q (w 0x2e2a646c6f10f39 0x1a0a491c9251246 0x235c4024c8f8f0e 0x554191480580ae) (w 0x2fc1eb83229923 0x325633886aa9927 0x1ec2574ca9515d1 0x32662068c978c32)) (q (w 0x326e15d82b9068d 0xf5c1ea85e100ad 0x1e7a64ec79d0f36 0x15a64fc5e307ae) (w 0x247c3ff870b0e1a 0x328e14c82769943 0x2ba2652c4c30dc5 0x1ca574cc99193e))))) (q (q (q (q (w 0x2a5464e48099012 0x1cbc3988ae91932 0x2ba613583be952b 0x329e387871100cd) (w 0xf02654c0b70215 0x1bf402b4cab8326 0x247c3ff8c9d0dfe 0x327c39c80731016)) (q (w 0x1ffe49288f88dff 0x171a405c91b10d1 0x11c09148698db2 0x23f648588fc91f3) (w 0x1b8a64ec4cf0a59 0x32b626786710ea6 0x12a2657c48f0d55 0x133c3744cb18a72))) (q (q (w 0x32d626785c09967 0x316a65bc0470241 0x7b413b4cb9861a 0xbc5d44cbb83d2) (w 0x31162778c449753 0x31a2640c02b1901 0xb40f84c698126 0x7be01681ee83e3)) (q (w 0x11da0f9c02d03e5 0xf41124477805e 0x8a601e8228844b 0x3820fac02d03e9) (w 0xf411140e18056 0x89e01e82268447 0x2b4a080c03b0201 0x24c0d84ad3807e)))) (q (q (q (w 0x6c613f8ae28127 0xbba024c0390091 0xac06f4095812a 0x37601580dc81bf) (w 0x150a015c02b01b5 0xec5d34097812e 0xbbe0178b9c81b7 0x2e1a048c5990121)) (q (w 0xa5463f4543870e 0x116010804495c7 0x10a29bc08f0a6d 0x23c29a40438042) (w 0x11b6013846c8a6b 0x83223ec03708f9 0xd4104420d806a 0x82e01a820a8413))) (q (q (w 0x792076c03301d9 0x23416c41e5804a 0x31601180c485b3 0xb720d2c08b0349) (w 0x19c456c42dd811a 0xb6e04682da95b3 0x2b7a074c03301d1 0x19d45d24adf807e)) (q (w 0x2d161838b44973b 0x315a5adc37916b5 0xc3c1a74ba5861e 0x2e9e00b8c30869f) (w 0x2a62058c0b117e5 0x5c5cf4a99806a 0x2e8600b8ba0973f 0x10425c9c65f1725)))))))) (q (q (q (q (q (q (q (w 0x1f8c00544118e52 0x1f963f2800a8fc7 0x15a005c7e70015 0x200402b47e79006) (w 0x15e40380569003 0x1ca401c80f00e5 0x205405340739022 0x201e4188158814f)) (q (w 0x562407c83302b1 0x21040e04159906a 0x70641f81c09023 0x153a40ac8bb0a9d) (w 0x244c3c6454f9172 0x20ce488878c9063 0x1e3241ac9150f19 0x242c0e0478d922e))) (q (q (w 0x20fe47088ce8383 0x221a407c8e1101d 0x224c0ac48419126 0x2046449881082b3) (w 0x220a443c9311191 0x24944654883924a 0x22e6492890e9127 0x20ca053c91b014d)) (q (w 0x247440d48339236 0x215648e88549037 0x215a2a7c91d0a9d 0x247c4534857923e) (w 0x1fee48c87fa914f 0x207a40bc919102d 0x2464421481f9232 0x1f8e48c87e29087)))) (q (q (q (w 0x22aa40ac9191029 0x23fc3f348ab91fe 0x200e47f88028fcf 0x1f92456c8d71159) (w 0x235c03947e591ae 0x2e448800a80e7 0x7a02bc89100ad 0x1fc00f403b8076)) (q (w 0xe601c801e80ff 0x7a01ec03d003d 0x1ec00f403f807e 0x1f603e801e80f7) (w 0x7a448c97f003d 0x260c00f48bb9322 0x232e4ca801e9193 0x7a467c9a5003d))) (q (q (w 0x268400f48d7933a 0x23fe4c3801e91c3 0x21a00fc999003d 0x5404340138026) (w 0x5e00b8086802b 0x10a022c0310089 0x22402240438062 0x10e0448042808b)) (q (w 0x2b8a024c0290091 0xa401c402d805a 0x21e2098b468073 0x22ea448c9491121) (w 0x253446448bb92be 0x232e4b188ca9193 0x235a467c973119d 0x25bc47048d792d6))))) (q (q (q (q (w 0x23fe4a888fe91c3 0x2e7a00fc967003d 0x19cc5d0490b8ce6 0x24460ef8aea921f) (w 0x244e51785d11459 0x245637182990dd5 0x1e5a48bc4d108c1 0x246e2cf89198d66)) (q (w 0x7ba489c9130f35 0x247619c8337053e 0x2454033491f81a2 0x13ec492c5b90bf2) (w 0x2bba498c5730ae2 0x245438e495183c2 0xf4355495f8dc6 0x18c0a24963807e))) (q (q (w 0x260e2e3895f12ff 0xc5c01d803d06b5 0x261e5b8879c862f 0x26461e7870112a2) (w 0x2656352849b0d55 0x247e00c830b123d 0x266622c847312bd 0xf3c50685d11415)) (q (w 0x268659b899d8f3a 0x24924d2c0fd06ad 0x15b202dc05b0bea 0x15b2492c57302d6) (w 0x1e6a505c9250c16 0x2682489c913133a 0x264450a499d8e02 0x171a4d0ca01146e)))) (q (q (q (w 0x128c0914a2d828a 0x13ec3058167145f 0x7ba571c5730ae2 0x2d1e19b833d0612) (w 0xc243c881c70669 0x2e8633986a2973f 0x12a25f9c4710951 0x19dc3c84c3188ea)) (q (w 0x31fe184879098af 0xff45154cbd8cf2 0x1ec21feca0514de 0x1bdc5384cbf880a) (w 0x19843414cc18e02 0x1a0a662c8cb1987 0x33266238cc78dee 0x512665ccc314ed))) (q (q (w 0x1c843654ccd8326 0x28945f38a22999f 0x1bdc53b4cd1997e 0x199c5e34ccb9996) (w 0x19cc33a803a978f 0x1602669c6c115f6 0x1a8a66ac03f0076 0x245413a4cd78d5e)) (q (w 0x2142918cd98dd6 0x9cc65386e499b7 0x28dc65f8a8099bb 0x8743554cdf944e) (w 0x338e0c6809299c3 0x339653285d114b1 0xcda673c6f71445 0x2ada674c0d907e2)))))) (q (q (q (q (q (w 0x684675c5330a62 0x27ac32586490346 0x29844cd89cd14f2 0x9cc38c4ced92d2) (w 0x147429384ae8e33 0x18ec31e801699df 0x29842e88a5499e3 0x33d613286e699e7)) (q (w 0x2a5a67bc2fb068d 0x23044664cf98cca 0x52c0a785b10aba 0x142c401883d034a) (w 0x15142e686490c96 0x33f641b81a499f7 0x53406087db0256 0x19942d8864b0136))) (q (q (w 0x224c46f855d0cc6 0x24cc49c88c11066 0x3045f54cff926a 0x33e63318cf89a03) (w 0x2c7a681c65f1171 0x11ac2ad4b1f8cbe 0x12fc455883c9a0b 0x1f9c41e48ab834a)) (q (w 0x22e44994d07834a 0x892685ccbf1a13 0x207c4064d0d861e 0x23dc5d586cc9a1f) (w 0xbd445c4d11910e 0x23c045864e9a27 0x345e40b88009a2b 0x2ada68cc12d1555)))) (q (q (q (w 0x1eb268dc409080e 0x1ccc57c4d1d9266 0x10141a44af98cce 0x8045fe8cf69a3f) (w 0x2ff665f840506c2 0x348606085cd0ab9 0x12fc452c8a50ff9 0x19a426d85050252)) (q (w 0x20cc2d785b115f2 0x152c0958a9695f3 0x8045e34d238a9a 0xf2c0ee83209a4b) (w 0x34a607b83569a4f 0x2d8c29581970c7d 0x1942695cc3d15f6 0x152c45c4d2d834a))) (q (q (w 0x34c607b857e9a5f 0x303c1924d338b1a 0x303e5ac88670d0e 0x153c3fe4d3583c2) (w 0x27044c78ab68a9f 0x34e62a687e29a6f 0x1f6a69dc0f70239 0x12fa69ec5470a92)) (q (w 0x69432684db0a0a 0x1f7c0058839115e 0x4ac22a86610cca 0x16bc0948d3f825a) (w 0x2c4458a4d418b62 0x350e1b38b118182 0x21bc2d883990645 0x2c5445e88c7110e))))) (q (q (q (q (w 0x151417a83670182 0x20411243998b9a 0x15fc24684890c7e 0x11e45b64d458b02) (w 0x35263948a9e9a8f 0x352e3c385570d0d 0xbd46934d4d864a 0x177c2ed8ab49a4f)) (q (w 0x115426d8aaa9a9f 0x16bc3248129025a 0x221c48688db0b62 0x75c0ee88bd117e) (w 0x151417a8b11162a 0x1c8c54f4d518b9a 0x35563a186a29aa7 0x2d2a6abc5231889))) (q (q (w 0x234c2f54b4b856a 0x78461f45eb80ae 0x35660f0868a91a7 0x1db26adc1a50c99) (w 0x1aaa6aec7030a66 0x26c0984d5f891a 0x20ac42b825f0752 0xc8c0a683a49ac3)) (q (w 0x5c009803c9ac7 0xf3406183229acb 0x9a43724d6785ea 0x19b44194d698cf2) (w 0xb546754d6b8a8e 0x193216ac76f0eda 0xdec4ee4d6d8a66 0x4942e14d6f8726)))) (q (q (q (w 0x26cc04889a89ae3 0x26a628586488123 0x220c1d28b4b0745 0x326c68780e89ae7) (w 0x35cc4394c9b8692 0x2f44cd89cd1936 0x343e17a8d670646 0xd2464d80a10749)) (q (w 0x343c43288711102 0x343e17a899b139a 0x11962a384650ab5 0x1ff46a7846b0ac5) (w 0x8d26b9c8091526 0x15fa157c2af0572 0x35d607b82b98b2e 0x8d26bbcd31144d))) (q (q (w 0x19845394d79841a 0x1d0416b82349af7 0x1984332865f041a 0x9541d4420d921a) (w 0x224046823a8e83 0x87c2478d649afb 0x165c24385809aff 0x16143188d649b03)) (q (w 0x36026c1cd7f043e 0xc444674d8581ee 0x24345ea4d87861e 0x2c760718b1c97ab) (w 0x21cc49983490f62 0x362407b8a289b13 0x1ec430885990afe 0x362e4328867160e))))))) (q (q (q (q (q (q (w 0x11926c6c1c904e9 0x20343f187fd1a9e 0x3b26c7c8091526 0x15243ef4d918142) (w 0x353c58a8d938a8e 0x1f8633287e09b2b 0x2d8a6cbc2850751 0x11943ef4d998d5e)) (q (w 0x1c8c50944658ffa 0x11945494d9b9422 0x185c4d444659012 0x266c4e684651353) (w 0x2bf419181d7017a 0xf3c61f8d671a4e 0x2304203840905ea 0x248458389271016))) (q (q (w 0x17743f5892b11be 0x123434a8a6a9b3b 0xc4418b81f708f2 0xd5c1ad8585061e) (w 0xffc30887ab01ee 0x202c4a84d9f92d6 0x1fac6d0c92712a3 0xc9c0ed8d929b47)) (q (w 0x21ec1b580c1162a 0xbd44d488091526 0x21ee4be89471356 0x36962a480bd0ab9) (w 0x15746d3c1d71b25 0x369409880c3064e 0x266c4e68a931056 0x230417a83cf166a)))) (q (q (q (w 0x17743f589271016 0x18645008da98b4e 0x16646984dab8c2e 0x36be06183269b5b) (w 0x2bfc4324db183c2 0xc9a57fcd27050a 0x7740988db3817a 0x6fc364825f00a2)) (q (w 0x20cc44083a50746 0xbd449389211016 0x36de38687fc9b6b 0xad41d189511109) (w 0x193a6dcc2f5079e 0x291a6ddc50b034a 0x2a4a6dec6111a66 0x24d446e88391b76))) (q (q (w 0x36ec3868ab49b77 0x1e743f585e11b7a 0x10242038c9f079e 0x4c26ddc405144e) (w 0xc8c3f3809b105e 0x35e26dec2f51a4e 0x4c416d800703c2 0x2a4c4178b7d0e5e)) (q (w 0x2ad43f3884510c2 0x25a44cd8dba908b 0x1bfc3d64dbb93d6 0x2a4c42e861704be) (w 0x75c55a88050752 0xf3c61f8d271b7a 0x327c203840905ea 0x24d444287eb0bc2))))) (q (q (q (q (w 0xa146b883a89b7f 0x184430b8a93156a 0x101c20482f5079e 0x94c42283a89ae3) (w 0x2df453586710dca 0x169c17a8ab51526 0x1bb420384050812 0x24d43d6871f110a)) (q (w 0x1eb437f8a730e1a 0x327c20384091ae2 0x1e743f585e10b96 0x214449a8885079e) (w 0x266c2d38dbf10d6 0x21b4414810c8dff 0x8c010893d15fa 0x1bfe17a8dbb0dfe))) (q (q (w 0x2116523858d13d5 0x36844e689510dfd 0x286c6d689de8dff 0x4c46c88ca8927b) (w 0x208455a82850752 0x200c5498b5d105e 0x102417a86170c8a 0x97a410c407080a)) (q (w 0x341c32746c58d8a 0x185c4d4850b0bc2 0x1bf433686ca92a3 0x1f8c55a8d61096a) (w 0x185c3d5880d1526 0x101c20482f5079e 0x19b63088d32896b 0xc442b684570079)))) (q (q (q (w 0xd5c5ca835b061e 0x25ac1af86fd81ee 0x2e56523836713d6 0x2e52654c1dd064d) (w 0x1fac2e58367108a 0x21162028a2707fe 0xc9a5cac73314d5 0x25445494d0783c2)) (q (w 0x2a3c3ce4d71956a 0x1bf62c686fc9b77 0x2bfa68bcd170189 0x36f41d24aff85ea) (w 0x24d4499880b1106 0x2ad45498db90f5e 0x1fac3ce85e115fe 0x185c30c82f5079e))) (q (q (w 0x1ebc05b8b4a9b73 0x2c1c19183a50746 0x249c490880b1102 0x186417a83cf1b72) (w 0x2dc46494b4b8c2e 0x16646c44c93993e 0x36e45a58b3313be 0x26e44aa85a705ea)) (q (w 0x17846de4dbf9312 0xd243f583a502f6 0x202c43a8b331106 0x36fc3d889351266) (w 0x25542d382f5079e 0x22046b14dbf9372 0x327c49389211016 0x37064cd8db89ac7)))))) (q (q (q (q (q (w 0x2d765ae8d331289 0x37026e1c5370c9d 0x1bc46e14dc192d2 0x1bc038817304be) (w 0x75c6de88b310ba 0xe941d18ab5100a 0x220c46f8afd187e 0x24d449989391016)) (q (w 0x2bfc4e68dc10f62 0xf3c3f5879d0bc2 0x2d2a0b9c5a705ea 0x20cc40a8005139a) (w 0x216c062825f0d92 0x4c4416882f102e 0x75c04d82b50c32 0xe941d187af0f62))) (q (q (w 0x2bf461f8d270646 0x24844058881160e 0xbd41e78173124e 0xf3c6b140058b4e) (w 0x174442417385ea 0x4c44bd83a5021e 0xcc018882f1a66 0xbd46dc87e70006)) (q (w 0x1e7457f85e102e6 0x191430c8611079e 0x209408740318fd6 0x2b944d380b501c6) (w 0xc40448d33189a 0x172c17a83cf16ba 0xc63f586450c22 0x4c443988830749)))) (q (q (q (w 0xcc4c2882f0692 0xbd46dc87e70006 0x2bfc3f585e102e6 0xe30c83cf0f3a) (w 0x457e8b27129d 0x362405a8ac08003 0xc4d8858b189a 0xbd41e780310002)) (q (w 0x27aa000c7eb0b96 0x235a018ca270cda 0x106c6254645802a 0x1bf4364c6350c62) (w 0x20564e7896b1a66 0x784193809b0189 0x25a44e68801102e 0x20b6248857c904b))) (q (q (w 0x224242dc06f04bd 0x1f9c4684ac1802a 0x5f46de45e98bd2 0x5ec050813091a3) (w 0x5ee6ce8a468143 0x22bc02b89750015 0x2e6c3d84975897e 0x17743f58921160e)) (q (w 0x1fac07587b095ff 0x16ba593c5d10c26 0x2ad43ef84db0a96 0x184c4d486491526) (w 0x20240a78cfc96bb 0x312e68a89a90c96 0x12fc0d284db0c99 0x1fa440188af107a))))) (q (q (q (q (w 0x144436384550252 0x237c2d785b10f5a 0x24ac4198887160e 0x184c3f589271242) (w 0x33cc4cd89cd0a8a 0x102417a8a4714aa 0x177464546c7880e 0x192427088aa9917)) (q (w 0xc5a455c55b0c96 0xd5c18783111a8a 0x1f6a67ec0f706b6 0x141441b88ab0cde) (w 0x11543258649034a 0x5446444558256 0x19be4d78013002e 0x20ca455c6111b59))) (q (q (w 0x4b41d0851119f2 0x248444385b10b5e 0x1c343ce4511924e 0x2ada6a2c3d119f3) (w 0x19244d483d109ca 0x101c204879f0f36 0xbec68f4d638f62 0x36e638689109b3b)) (q (w 0x370620484071525 0xe8a6e1c73d17e9 0x37161e8879d050a 0x27aa696cceb1a59) (w 0x2faa6bac6111aea 0x94c3724dc7816a 0x360c2468b189b93 0x2e941888221062e)))) (q (q (q (w 0x2c6607b835706b6 0x1f3c53c872914d6 0x25ac4e789eb06f2 0x1ec41ff839714fe) (w 0x2ad26c1cd750f5a 0x37364b48dcb9aba 0x170c6c981250e81 0xf2c0ee8abd1a86)) (q (w 0x37323a0c2f504fa 0x22143a089070f56 0x25ac4e7899b1b82 0x3736308861712d2) (w 0x21b46c888290215 0xf340d18d67100e 0x3041b3833f1b9a 0x101c4cd880d103e))) (q (q (w 0xc92403c6170c32 0x23044058b151b4e 0x37043e78a79100e 0xbd453f89691336) (w 0x201e06083670c2e 0x1944088805d11b9 0x207e047808b0112 0xc9443687f11ae5)) (q (w 0x207c4b482f503c2 0x35ce4cd83670182 0xf345538dc90745 0x29cc3388d730292) (w 0xbd4394872314d6 0x185c54987410e3e 0x273c4cd88850c32 0x30440f896912d6))))))))) (q (q (q (q (q (q (q (q (w 0x11923a0c61106ce 0x349c6b3832503ae 0x1d04460880b1b4a 0x1d063e78a790e62) (w 0x1ebc53f89691336 0xbd4060881f100e 0x201e1b386170c32 0x221617a83cd1769)) (q (w 0x201e5008807148d 0x202c6ca81d70649 0x40c67688dd1182 0x25a41b380c1103e) (w 0x1440984bb59336 0x364c44082550752 0x349c6a188650a92 0x20ac5da83cb03ba))) (q (q (w 0x1f3c53c872f1b82 0x207c53f89691336 0x10243d682f50182 0x291c1b387b1080e) (w 0x169c6c188071402 0x21d46d28c9a900f 0x2ed632888dd1182 0x20246758837034a)) (q (w 0xf2c3e78a790e62 0xd8454f8d0f079a 0x25a44cd8a27080a 0x18642d382f514fe) (w 0x20de52389cd0c2e 0x289c2028741153d 0x207c53f89691336 0x185c30c82f50182)))) (q (q (q (w 0x280441b8a4706ce 0x1d061cb880719be 0xe5c1ff83791631 0x29e2403c9cf12d6) (w 0x353c3e78a930e62 0xd8454f8d0f0796 0x25a44cd8a27080a 0x273430b861914fe)) (q (w 0x20de52385a71aea 0x220441488210ee5 0x219443682d71212 0xf2c6938a7910d6) (w 0x1eac6e08d4f0f9e 0x177c1b386430c2e 0x20864cd89690bb6 0x353c1e58b511a4d))) (q (q (w 0x1f3c53c87311526 0x170c09288210f5e 0xbd453f89691336 0x186430885cb0b4e) (w 0x291c4e683670c2e 0x263a410ca01106e 0x29aa41bcb190e52 0x1f3c53c8729100e)) (q (w 0x32fc53f8a2713d6 0x3242403c7ad0f62 0x364c1064b51879a 0x8364cd896904aa) (w 0xea409880071af1 0x21944288881041a 0x77416b8d2710d6 0x353c42389010796))))) (q (q (q (q (w 0x2a4c40680731056 0x1f3c53c872f0e52 0x29fc4b4899b139a 0x32fc2d382f50bbe) (w 0x1ec420384090f5a 0x139c6ac41dd86ce 0x774523420d89d6 0x1d044108a01100e)) (q (w 0x113426e84be83bb 0x20cc449855b0b5e 0x33ec46e88db1182 0x37043a0c8a70a8a) (w 0x1f3c53c8be70e5e 0x29fc52a899b139a 0x101c20487ad05ea 0x173452a48078f62))) (q (q (w 0x201e52388071043 0x291c3d8839914a9 0x7745cd8a01100e 0x200c46a861e83bb) (w 0x10146988a1e8c3f 0x7760ee8a60900f 0x2f0a428cd331449 0x34cc4c248d587ea)) (q (w 0x2d4617a8b509203 0x1e9a5e1cdc70ae1 0x1d41e484d5154e 0x116427783230106) (w 0x2d40ae80ab028a 0x15b42b885c30b82 0xb6203ac5f71886 0x32463b687750516)))) (q (q (q (w 0xe5c64dc58900e9 0x1e9a67dc36705ea 0x136446a4d0f87ea 0x15fa46acab505aa) (w 0x68c08580e30b12 0x242441488d5017e 0x25a467d886b10da 0x27344cd89cf12d6)) (q (w 0x1dba085c3670bee 0x219448488811b2e 0xf2c16b8d2710d6 0x1f3c53c810b05ea) (w 0x1eac6e0803106ce 0x266c30b8619080a 0x17dc2e18125139a 0x42e308861314aa))) (q (q (w 0x1d4436c8671b11 0xc44f583610b1a 0x1d63098a550c22 0x29e43948c3d14d5) (w 0x29fc08587af0f9e 0x23560ee86111402 0x33ee0ae80ab0055 0x25ea6a1c21b06a9)) (q (w 0x78411c49019202 0x35e611086aa9ae7 0x171c3c886791889 0x303a6c1cccd061e) (w 0x33f26c8c1e10cbe 0x26141bc8d978b1a 0x356a6e3c93f12f6 0x65c57a4d5b99d6)))))) (q (q (q (q (q (w 0x372666d848d0c7e 0x12342c283510d55 0x37360c985c686a3 0x33ec11089951261) (w 0x1bac48a85c704ea 0xc44187896309a2 0x24c633885f70f22 0xc441878dc912c5)) (q (w 0x265633889310f22 0xc4418784d112c5 0x19c42fb87910b82 0xc3c1a889629b93) (w 0x40c4ca87910622 0x19c44e7896b0e3e 0x1ca45358be714e6 0x337c3d687cf14f2))) (q (q (w 0x2c646cb4351872e 0x29ac1a889eb06f2 0x337c3e78a790e52 0xffc53f896b139e) (w 0xe5c46a87b10f5a 0x4a42d841dd83ba 0x235633c879086a3 0x1b546874995861e)) (q (w 0x17dc2e08dc90992 0x7760ee8a6099bf 0x160422b8d83007d 0x310c699863101ee) (w 0x15c406580d50ada 0x17aa687c5f70b1a 0x15442038ced041a 0x29ca106c9cd12d2)))) (q (q (q (w 0x310c38f87231262 0x24c653c89cf0bee 0x33b432785330bd5 0x27344b4806f0342) (w 0x36f2327ca790206 0xf241fa83a509b2 0x83416a86ed0f4e 0x24c466f8a72841b)) (q (w 0x273c2fb8c430e46 0x193c10644d994f2 0x273c4b4855105ea 0x221408189cd1336) (w 0x83653c83671a4e 0x169c441839709b2 0x280408185f71886 0x29ac394820c89b3))) (q (q (w 0x310c2d3888309b2 0x83653c8a010bee 0x29ac26cc0e315f5 0x289c2028bfd0692) (w 0xbd41b387cf041a 0x21d440588271266 0x237c49b8909126a 0x8360ee8a011272)) (q (w 0x2f0a2f5c4eb0bd5 0x2fbc2b6464f8b42 0x27ac1cb8d0e9263 0xd843274bc3841a) (w 0x8344f58bc3144e 0x202c17a85f71402 0x83653f81dd126a 0x2fcc46b8cd317c5))))) (q (q (q (q (w 0x18fc28e852b19de 0x30f42c4819701fa 0x193e4b58afb090e 0x2f0e0718d1f144d) (w 0x21d417a8afb0c9e 0xd9c4e781030092 0x2be2327ca01126a 0x33b432481ff11da)) (q (w 0x209c2c489310b96 0x237c499889317f2 0x40c4e689691272 0xd9c6938a790e52) (w 0x29ac17a89351016 0x295450087cf0c9e 0xd462e983508c9f 0x23b62d88d3f0b5d))) (q (q (w 0x24c66c08d851785 0x28041b08d85144d 0x24d443a82f51262 0x304257cc64f13d6) (w 0x340c3c3868f08f2 0x24d45fc8a790e52 0xbd43e789eb1266 0x29ac5fe8a2714fe)) (q (w 0x280453f864f15f2 0x326a106c1dd041a 0x2954085807506ce 0x18443098a0114fe) (w 0x202c17a8397041a 0x1e4203ac1dd126a 0x202c680410b8622 0xbd4498420d926a)))) (q (q (q (w 0x193e4f5893510ea 0x193a498c01711ad 0x280452382f5041a 0xc3c20d89308c9f) (w 0xd6c31a86310622 0x11e40fb858506b2 0x197c4e7868f0d22 0x24c61bc8a6b01ee)) (q (w 0x1ca4513820d13d6 0xbd43278a6b17fa 0x1f3c53c893517f2 0x235a327ca01148e) (w 0xc441878585091a 0x36942324af981ee 0x7e40fe8a931a9e 0x230417a8405068e))) (q (q (w 0x202c6b38d2710ea 0x35fa232c6170c32 0x16145ad83590836 0x273c4b58af91632) (w 0x289a57cc0f706f2 0x266c4b484651aea 0x24d4327820d139a 0xbd45008a7f148e)) (q (w 0x22e2106c1dd00ea 0x15142e68d5111da 0x359c1068b9b14aa 0x224c49a880b05ea) (w 0x280449c88df1266 0x291c4e6899b12d2 0x2c62106c07503ba 0x273c4b58af90d92))))))) (q (q (q (q (q (q (w 0x22e2232c9eb072e 0x29542a285cd1a82 0x24cc44982f508ca 0x266c4b4893911be) (w 0x2fe44984465948e 0x29e45358729126a 0x16c46d284548c9f 0x173445c83510b5e)) (q (w 0xbd43278a550a8a 0x24cc44989351182 0x266c4b4893911be 0x35d4523846513d6) (w 0xd841b38a270f9e 0x280453f820d06be 0x1d653081dd00ea 0x5cc2a886ff0009))) (q (q (w 0x36aa002c5510dfe 0x33cc6d141dd856a 0x165308a01000a 0xe8c3d781dd0f61) (w 0x24844408b07074a 0x291c57f85dd0fd6 0xf3c17a800502f6 0x2052002ca611402)) (q (w 0xd9c4f5835f0b96 0x28040028361144e 0x312c683417b80ea 0x101c204899b05ea) (w 0x24ac40588df0f62 0xf3c0bd87eb124e 0xd8453083670062 0xc65008075000a)))) (q (q (q (w 0x24cc59985511089 0x1d450080050062 0x371441283a482f7 0x1fac64f85e102f6) (w 0x24cc4058b331106 0xf3c17a8031126a 0x1453083670aa2 0x365a018ca0100ea)) (q (w 0x2954593817b87fe 0x25ac53083970062 0x289c1b389eb06be 0x280403a800506c2) (w 0x15746d38dc08063 0x367c62589a9064e 0xbd41cb8409080e 0x27344cd896914c2))) (q (q (w 0xad46d441dd93d6 0xe941d18b4f0c32 0xbd40ee87b10f5e 0x2fe440588c1079e) (w 0x24845838881124e 0x17743f5892b11be 0x1b1c59341dd94c2 0xc452381dd14aa)) (q (w 0xd7c1b38361144e 0x1d45008a61000a 0xc63e68a28800b 0x37342e0407586f6) (w 0x836268898303bb 0x1e44188830f11c2 0x1ca453a8a6d0ce2 0x1f3453d8a2917ce))))) (q (q (q (q (w 0x11563d6871f0fa6 0xc4418784d111c1 0x29b43388791122a 0x29ec5f3872914ea) (w 0x25bc51480670fa6 0x17d402c85f90bee 0x1663d6871f08aa 0x11566268cfb0b85)) (q (w 0x17e401584910ae5 0x11563cb80fd08aa 0x11962c58ae50afa 0x40c3e680751452) (w 0xe5c02c86110c9f 0x36b44f646c7880a 0x16430887cd1452 0x16620283970d8e))) (q (q (w 0x1ca4363c91b14d9 0xb542f586488d93 0x15444428ceb0d92 0xbd457e84070812) (w 0x1bfe4e8899f1a4e 0x2d442f5c5eb05a9 0x205669382f515fa 0xc8c61f81d71ac1)) (q (w 0x2ad422186f30792 0x193441c82d3033a 0x33ac6ad82d50eea 0x1bce69382f515fa) (w 0x205437983cd11a5 0x169c2a886ff0d92 0x267c203840907fe 0x34cc4f646f393a2)))) (q (q (q (w 0x29ec37986110c9e 0x1f3451487d300ea 0x220c49a880b080a 0x237c49b89091266) (w 0x193e00280591272 0xf2e17a83cb1951 0x172c2f58571016a 0x20e22f5c5a70aa2)) (q (w 0x27444cf8d5b1b96 0x1dba379c36712da 0x1bca37fc2d70e0a 0x25b44e8899f0bd6) (w 0x1bfc1b389ed0b46 0x246c5808a6c8bd7 0xc9c05a857308c6 0xd7c17a85eb079a))) (q (q (w 0x7841b389ed0b46 0x1f4c53d86c91156 0xd9c3e68a2913da 0x242446f864f06be) (w 0x24dc49c88271016 0x10142038059126a 0x1202cc0050812 0x30f453645eb8f9a)) (q (w 0x1f4c53d464f8e52 0x1ec430887af0c9e 0x246c6c88a6c8c9f 0x162c37fc3670de7) (w 0x2bec536481586f6 0xd1c0718201104b 0xd9c40a8a290692 0xbd4379481585ea)))))) (q (q (q (q (q (w 0x1b2453d46f38b46 0x211644e847c9073 0x11b43ba88950a62 0x2d9c3438447045e) (w 0x29b432f8c2d1aba 0x784117c5511236 0x29ec45586f31072 0xd1c10086c68de7)) (q (w 0xe4c3798a2906c2 0x24243e9881513da 0x24dc413887517f2 0x17ac32789351266) (w 0x16600282f500b2 0x2ad228dc51b012d 0x193e1b388851a4e 0x32fc3d680750d91))) (q (q (w 0x1b1e3e98a7b0c26 0x1b262cf80750dfd 0xd245fe80e31049 0xd9c17a86c9080a) (w 0x1b1c49a893310ea 0x221c46c46c78c26 0x1ec40bd8a288d93 0x184c4b78397197e)) (q (w 0x295c36389ed0726 0x5ee00280590bd6 0xffc2028d971451 0x303a379c96f072e) (w 0x78432f8729045e 0xbd4379891b14da 0x168c3e98a7b0c26 0x295c36389ed0726)))) (q (q (q (w 0x24cc00280590bd6 0x242449a8bf9104e 0x2faa02cc17b126e 0x5ee060836705ea) (w 0x11f2117c5a51231 0x1d0454945eb913e 0x102420383990e5e 0xbd43d887ad17ce)) (q (w 0xc4407c83568733 0x88447086c79aca 0x1a942408485043e 0x274c4b786b30d46) (w 0x1ca453a8a6d0ce2 0xffc51480750e3e 0x1ec465f87ad17ce 0x2db203ac7d314f6))) (q (q (w 0xc94536886b11e6 0x15f40f08479090e 0x1f4c53d82f50b2a 0x1bce06083670c22) (w 0x1bfe33886b316c5 0x33ac6a78c231769 0x1cc46938d671526 0x10141b08a9f1b16)) (q (w 0x1bcc4f688ab1452 0xbd403a86190c2e 0x29ec4b689d1133e 0x202c0bd40758fa6) (w 0x25bc58c417b926a 0x7dc5b346f393a6 0x1bcc53680f706b6 0xe5c1ff84051452))))) (q (q (q (q (w 0xe4c11746f397f2 0x30b423c8a8a8e83 0x1d045368bfd1452 0x27b41c985a50de6) (w 0x29b20bdc93502f6 0x15f423c848716da 0x18443e98a7b0b2a 0x1d449a8bf902f6)) (q (w 0xe6203ac7d314f6 0x1f4c53d89d1133e 0x173467f85cd0c26 0x1d452b86130a8a) (w 0x29244b6899f05ea 0x16600280590f9a 0x1402c87cd1405 0x2c246508dc080b3))) (q (q (w 0x25944e48a6916fa 0x26444cb83cf05ea 0x324c512837b1236 0x32fc3d882f506ce) (w 0x1643e983671322 0x172c6264075800a 0x2ccc19187eb016a 0x1d449a89331016)) (q (w 0x1641e782f506ce 0x17846db4075800a 0xf3c3f58c9f0f3a 0x1ccc02d8a7082f7) (w 0x2c641ab8a690f1e 0x27a469986fd01ee 0xe5c4e58967144a 0x1c7c3d883ff197e)))) (q (q (q (w 0x19946b0405b8f5a 0x1a14193805500a6 0x209c405888118ba 0x1c040bd89271242) (w 0x3704404889703c2 0xbd448d895d1382 0x101c2048551079e 0x253c37e894480ab)) (q (w 0xe661e78b8a82f7 0x5ec05a83cb1569 0x313c2e585e10ae2 0x1bf6611864b0de7) (w 0x20561d481d704bd 0xbd40a7814b064e 0x178c325814b80a2 0xf3c6e088570dfa))) (q (q (w 0x53e203840907fe 0x269c4d88b191381 0x202c44088df029e 0xe6449389211256) (w 0x1ca42c58091189e 0xe5c02d8be70e5e 0x1ec41ff87ad0fa6 0x263a02dccbf1ade)) (q (w 0x20dc4c240919632 0x24fc4bb897b132e 0x1eb41ff8d6f00b6 0x1f4c1cb87b1197e) (w 0x15c405a8d0680b7 0x53e17a89e90b46 0x53a37ec08f19d5 0x1fac3ce85cb0e02)))))))) (q (q (q (q (q (q (q (w 0x24d4499880b1666 0x1641e7807500b6 0x2d7202dc0050fa6 0x2bbc69380b703ae) (w 0x221c58388df0646 0x249c490892b1016 0x2c9c3f58409080e 0x25944e48a530ba2)) (q (w 0xd9c64983cf132e 0x2ccc4ce407585ea 0x17443f5414f9266 0x20de6108648904b) (w 0x1f4c1b3899100e9 0x101467e8a2480eb 0x168c1c98b2707fe 0xe5c4b389e914a6))) (q (q (w 0x16402d80750fa6 0x2c9c4f04839800a 0x22766b78393080a 0x1c244ac89bd1a35) (w 0x327c48985e10ba2 0x152455c3970fd6 0x22c32640558ba2 0x52c61148d3811e)) (q (w 0x23b66e088570c96 0x220446f805511a6 0x249c490892b1016 0x1d444e83cf1156) (w 0x2f9c002805900b6 0x1cbc3d884070812 0x371c41c87ad0e52 0xe5c3d88cbf07fe)))) (q (q (q (w 0x1402c805b00ea 0x16402d8839029e 0x28941bd845480ab 0x162c2be8ae5080a) (w 0x265c4b289c91696 0x324c08186130c22 0x12d202dc2f506ce 0x1dca03ac0b703ae)) (q (w 0xb5c384886b1212 0x370468d864f029f 0x12d61b3899088ab 0x27a202dc7d300b6) (w 0x34cc4d8483990a2 0x53c3794851934e 0x1eac30b8dc11a36 0x178c2f0861110a2))) (q (q (w 0x313c2e5817b0c86 0xc9a0a7c40507fe 0x1dba0bdc023004a 0x2792379c2d70e12) (w 0x15f448d84790ca6 0x300c51049138b16 0x18444898d331236 0x1fac49388270e02)) (q (w 0x35bc41c8901029e 0x53e2c58611080a 0xd840018b331b11 0x27244f488391a66) (w 0x184c30882f512ca 0xf2c6b840038b16 0x202c58388df02f6 0x1e7449389211256))))) (q (q (q (q (w 0xf3c17a87310e02 0xc9c11887749073 0x24dc40589090646 0x2d441c87af126a) (w 0x17842f186430ae2 0x18641e782f50b96 0x162c308890110a2 0x26c1e5825e9073)) (q (w 0x75c1934913800e 0x4c4028814d04be 0x200c42e882f1226 0x1ebc398872300e6) (w 0x220458383a50746 0x1fac49389211016 0xbd442889011072 0x18643098611079e))) (q (q (w 0x207405040518c2e 0xd241d2809b01d2 0x202c43a88810646 0x40b989271242) (w 0x53c001805106c2 0x1f4c1e782f500b6 0xb52000c6190c26 0x24243278d270e0e)) (q (w 0x370449389291016 0x324c5a587ab1156 0x185c30c82f506ce 0x184c4de898b12b2) (w 0xd8443683228007 0x2b8c50e80b5080a 0x22744f087971a66 0x4529858b0006)))) (q (q (q (w 0x1f4c02a86110c26 0x1641e7879905ea 0x234440a4001800a 0x24cc405888315de) (w 0x1cbc42e87ad126a 0x1bc43848d1b100a 0x25544dc8989148a 0x1e742f085dd0ba2)) (q (w 0x324c20383cf0fd6 0xd9c6d082f506ce 0x1e742ee8c628007 0x1561e780518fd6) (w 0x177468d872f1489 0x1774469405b8bc2 0x178c02d40e99372 0x1dac0f08c5c80b7))) (q (q (w 0x356c029814b0c9a 0x200c42b8897107a 0x29145f3872f1b82 0xbd40bd84070812) (w 0x308c325414b8f5a 0x5ec203840912a2 0x36c417a83cf1016 0x2204413805b0296)) (q (w 0xf3c493880b02f6 0x248458387ad05ea 0x15449588df01d2 0x1ca458c8a4080b7) (w 0x255c50d8a4513be 0xe5c2ee8c8b1376 0xf2c625840507fe 0x202c203840900b6)))))) (q (q (q (q (q (w 0x248458387ad124e 0x16e02a892b11be 0x265c4c28b6d0121 0x24fc4bb898b12f6) (w 0xffc1cb805b006e 0x1544938bf9080a 0x2f9c39788ec80b7 0x202c2038409148a)) (q (w 0x151428840918f5a 0x220420384090122 0x202c0bd892b11be 0x2c1c3d682f5124e) (w 0x1bfc4c940919242 0x265c5b68be7131e 0x16c2e88091006e 0x237c3d6871f01d2))) (q (q (w 0x24844958bf9160e 0xc6b78055124e 0x2912001c405079e 0x1774321895508aa) (w 0x324c3d586170bc2 0x1d202ac2f506ce 0x5ec57783231a4e 0x248440588fd1102)) (q (w 0x1543f589271252 0xd9c6498613079e 0x30440f405585ea 0xc8a02dc9b90bba) (w 0x3043f5807596e2 0x16c02a89890bba 0x1561e782f506ce 0x27a2048c5dd1279)))) (q (q (q (w 0x34b2074ca251b5a 0x202c0bd892b11be 0x101c401883d124e 0xf3c20480c30c2e) (w 0x156a0a5c2f50fd6 0x364c3f18833089a 0x4c41d4814b04aa 0x20ac68380bd0186)) (q (w 0x101c2048dc1101a 0x248444088c10c2e 0x1fac493880b02f6 0x184c07482f5079e) (w 0x26c2074c4050c22 0x26120a5c9a71b5a 0x3a44bd814f9b5a 0x154048893d0296))) (q (q (w 0x10143e980030c22 0x1561b38bae8007 0x20146de885d10b5 0x29140eb85e10de2) (w 0x1fac3ce83a50746 0x5ec02a8aef1a4e 0x24cc4058b331106 0xbd464983cf126a)) (q (w 0x2d2a048c36700b6 0x324c59389551312 0x16e1b3805b05ea 0x154074cb710fd5) (w 0x2443d8805b0bba 0x15659383cf05ea 0x1ec44998b3300a1 0x5cc6df4051879e))))) (q (q (q (q (w 0x2c9c51e893d06c2 0x16e02a80510c22 0x364c09881d71b5d 0x21744178db50a92) (w 0x5ec03988031526 0xad41d289271016 0xbd449088810746 0x25ec1a6814e8123)) (q (w 0x3622019c033006a 0x269c0a5859906c2 0x2c1c3d780330122 0x249c4908b3310ea) (w 0x185c02d85dd0fd6 0x15402886110c32 0x1f4c59383cf05ea 0x16400280010006))) (q (q (w 0xc3c10683168003 0x27ec33887910622 0x2f9c38f872913fa 0xe4ff89490f5a) (w 0xc019c9231265 0xe5c2e585d113ee 0x10144f983ff0f32 0x246c4fd400393fe)) (q (w 0x248458387ad0e52 0xf3c001c0030fd6 0x27fc20289f306f6 0x184c23289f680a3) (w 0x16408180510c22 0x1f4c20289f306f6 0xa028c001000a 0x27fc02889d90cda)))) (q (q (q (w 0x10144f9837b0fa6 0x140008059079e 0x1461e780328007 0xd3454a8b3310e5) (w 0x6cc187820b13e6 0x19c43c880af1122 0x27ec24680e3108e 0x15f4572880d13fa)) (q (w 0x1cc439187290b16 0x2d3c3d786110c32 0x26ac17a80510f62 0x171a02ac97d128e) (w 0x1f4c4ff405b89de 0x164002800300aa 0x1bfc4fd40038002 0x2f9c38f872913fa))) (q (q (w 0x21ec19140558f5a 0x18446d689d90182 0x27cc3e989ff00aa 0xbd42048405080e) (w 0x5246d2813080ab 0x170c2e484f10c1e 0x20ac4fb812513ea 0x5fc15a86111526)) (q (w 0xe8c3d88b4f0f5e 0x237c02a8b27074a 0x23044058881160e 0x1fac49389211256) (w 0x25f400189f50bba 0x1e641e780011356 0x600282f500b2 0xe0f08db30fc1))))))) (q (q (q (q (q (w 0x1bfc52d40559066 0x2f9c38f872914ba 0xe644908b070f5a 0x400287cd14c6) (w 0x278c2cc880680b3 0x27e402c8611096a 0x43e68a5f14c6 0xcc3d84059800a)) (q (w 0x287a057c3cf0067 0xd9c1b089e31a66 0x2be05786111322 0x1520a5c1bf0d89) (w 0x5fc54980910a8a 0x24844058881074a 0x1ebc3988399124e 0x28fc02887b1169e))) (q (q (w 0xbd452f8059015e 0x27e44df895b131a 0x143e68a63079e 0x600287d30002) (w 0x15b2002c5f70ae1 0x15142ad40518b12 0x14cc274876c80ab 0x2460008a8080b3)) (q (w 0x242057c7fb1001 0x2460008a830f9a 0x29f20a7c8df0c99 0x2a044c881738fa6) (w 0x168c2b9417b940a 0x1c7c4258236837f 0x10c40086f305ae 0x2f43fc87e30d66)))) (q (q (q (w 0x292c23580030186 0x198c33280b5037e 0xc9c53784630cba 0x24246018d590d0a) (w 0x24a4413884f1016 0x784380879d124e 0xd9c4f787d314fa 0x2441e78a8102f6)) (q (w 0x25c44d189d5140a 0x2854001c2f50002 0x19ac0fd86908123 0x24d45fc8b6c82f7) (w 0x2420ebc7af037f 0x8360018a170f9a 0x120424286c70079 0x1a94351821f0442))) (q (q (w 0x284450786710d66 0x253438f87230e52 0x1c0416a4255935e 0x24243798b370bc6) (w 0x1eb449989371666 0x1014503837b04aa 0x26044a583ff0812 0x1bfc5074255935a)) (q (w 0x1c7c39187291422 0x28242ee8b36856b 0x2f2c57543179236 0x283c1e5cb670e02) (w 0x209c1bd8317089b 0x24244998b3317f2 0x1ec449a82b5126e 0x38c578445584aa))))) (q (q (q (w 0xbec18b835f0692 0xad422a8a07089a 0x21d45fc8b331212 0x24d44998937104e) (w 0x1e7212ac2550f62 0xc5e1e882b58e12 0x2864506825513e1 0x8340018a130122)) (q (w 0x9561878d42841b 0x3fc07e866f1192 0xffc2028a0706f6 0x11fc507872903ae) (w 0x15fc23c84870906 0x1e7a0ebc5950afa 0x11562f1844d87a6 0x284c106861103ad))) (q (q (w 0x1f4c04880031432 0x1f4453f40038122 0x75e2c78a9c8123 0x36ba048c0910005) (w 0xb6a106c2f5079a 0x8ee11d82390556 0x119640487f70085 0x35f225ac7230f5d)) (w 0x1cc43d7451183c2 0x1dd2336c4070c9f 0x337c08f011a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,76775054497614274899697717),(1,1144037462735388731),(2,1139531116745236628),(5,15089733908562725355524),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(15,1080970574069645424),(21,810733705035423890),(22,12080996517),(24,136901412487222),(25,4686036006804363132988),(28,106663500726409),(29,873787398286360708),(30,873790147803627652),(31,896322989347455108),(33,17716936713),(34,17717067785),(36,92369178460297),(40,14765695172),(42,1531274456948449348),(43,15089778950057228369924),(44,13577312605487772573765),(45,990912328303681690),(46,3449113),(57,14942214005766452543494),(58,14056689230934203318292),(59,3023207),(60,3121511),(61,873787398823231620),(62,873794545850138756),(63,932351786366419076),(67,139100771770522),(72,9372062981119361908795),(73,1008894837821505688),(74,1080961229026328744),(75,1080987069898670284),(80,1270064574820999191),(83,127242468005662085500534803),(87,9777116656828877504516),(88,128658296758419),(98,10182981046451145187346),(109,819753549076562071),(110,954848893111279762),(111,954862087519248530),(112,954862087519273109),(116,1391681010508718133),(117,3137917),(118,1252030385236402194),(128,819742003801809042),(133,15168102547),(165,10994750414719189090347),(167,15827743316089871400992),(168,1891580569482674205),(172,130869614444426742494085140),(185,139654687866992),(189,1612349146650714147),(210,1297054836638056472),(216,1342104578082299938),(223,1724948483855409222),(224,128451984121095870547787811),(235,15503991006),(238,120960977551519),(242,10773132750418941878306),(247,94569275629730),(248,98967322140834),(249,98967590576290),(250,98967590600869),(260,10846928735012546469922),(261,10847144907794660253730),(262,11363577187812560371741),(273,819750800968704162),(274,1035923583082487970),(275,1035927981531660455),(276,1035927981531652258),(279,136904701313177),(285,752757008528485587979675664392),(298,855785096552505507),(343,10920972421984172711972),(346,1711436585461317677),(348,14899421334),(362,4103490942438558604681512558470662736918396932),(364,1369121227842879528),(365,1369155862660497452),(366,1369155862660481064),(375,121510263562434),(395,1711436585461309485),(416,210564866211932),(418,13171547287910615859262),(423,6752323574330410852500),(424,104575662488404121520398365),(436,130857656189159),(460,1711436585461309493),(485,7464813206811027029998218232258601),(493,14315231881091403317276),(506,1139522868595523716),(510,108208232837426736717086790),(520,279808000370303285935342747654),(550,1711436584052023325),(554,1711436584387567645),(562,23575750718061234219982854),(566,1459212463857246274),(571,116561924366530),(574,179225630400578),(586,14899880086),(602,1720444884228071486),(620,15503892503),(645,210015244394575),(648,1333096279584350225),(653,1080987069898653895),(666,1513262256791076940),(667,1513271052884099148),(673,136901748498596),(679,14955518880508028857597636092471934980),(756,1947341606001797778061369811271684),(757,215509514117186),(768,4612194985665668808784),(771,9335047913924214259844),(774,209465488818270),(783,237713202851774099552966148102),(802,74961001748459372992938128),(807,1720444884227702831),(809,4686036006804967358534),(811,8302039240352424460464),(822,1720444884227678255),(823,202317723713553),(868,2892123),(878,72241988714110318246510746),(889,13577366650333440614441),(892,195720251088973),(894,2292152470062705267505270049783812),(907,138554573168874),(908,4827795385798881102874204188049540),(928,16711999641),(966,237501088940082),(976,4686036005156035477596),(1005,14351864145614343290884),(1006,3984938119419493122068),(1007,14499438098204019703812),(1008,1769969080590188548),(1009,14647012050793696116740),(1010,14942159955973048942596),(1011,14794631044877875544068),(1012,15089787958356128956422),(1013,1711436584052023349),(1014,197370860912734),(1015,3615976216347537866788),(1016,3514709),(1017,3547433),(1018,37782326334113491792052260),(1021,3252489),(1022,14315015698961427202052),(1023,3416427),(1024,14610163604140780027908),(1026,14942204997467551956996),(1028,14351918195407746891782),(1029,3449141),(1030,14610172612439680614406),(1031,129660688624812113319378964),(1032,130869835760325128897200163),(1033,8892186430823445373088),(1035,3252501),(1037,3186967),(1040,1117012560865632341),(1042,14020088499305101877301),(1043,3449189),(1044,3514649),(1045,3219739),(1046,128108004573381),(1048,233103042428978),(1049,231453774987314),(1050,235302065684530),(1051,1715924790651093072),(1055,3514715),(1056,3547451),(1057,3252517),(1058,213860246675522),(1059,3252519),(1063,3449129),(1065,8080529691030267969683),(1066,3186987),(1067,3219755),(1075,3416373),(1076,8744815157811736830106),(1079,3547445),(1080,3383607),(1082,3449143),(1084,3547447),(1088,3383611),(1089,3416379),(1090,11363460092572981239833),(1091,3383643),(1092,1612398075388420194),(1094,1148547113099706558),(1096,873790697559441448),(1097,3416411),(1099,3219781),(1100,3252549),(1104,3252551),(1106,12212086874558538317828),(1107,3219787),(1110,3318091),(1116,229254751731762),(1117,1035934577795940454),(1119,3416405),(1120,3449173),(1121,1071983720075411495),(1122,1535781355110703154),(1125,1053948976305422442),(1127,1144020968852832382),(1130,15772041379),(1131,136352462291090),(1135,3514721),(1136,1135013769598091388),(1138,229255422951460),(1139,15168135351),(1140,1085495069049110735),(1144,1896075923175522342),(1145,3481959),(1147,3383659),(1148,7969822195093433688212),(1150,3481963),(1151,873798394140835894),(1156,3481969),(1157,8892375605648234561704),(1158,227055728476210),(1159,72846340961485181808869520),(1160,1603340847884378153),(1162,1071985919098699949),(1163,8670987648569087393987),(1165,136904701550776),(1166,6789217068525479542932),(1167,959367887847751827),(1170,118761551593629),(1175,3137905),(1181,8302007703607811686536),(1184,1121523865061089461),(1185,210564866080828),(1193,122060287893654),(1199,76171182144862937689981130),(1201,71939609680752668994322564),(1210,17613853160288775911932482322849480708),(1212,38387564232380472663433271),(1215,923340188796805266),(1219,169882935984188),(1224,4612194957624632320041),(1226,15772082339),(1228,623994324130717185556929355971),(1232,74960263815642729077940280),(1234,855785096552530067),(1236,14094897809208430526543),(1243,2089105),(1249,195724143591527),(1251,195726291075170),(1285,76170591758970140204040388),(1302,66499000662538279307149458),(1303,70427898873302284353347732),(1346,972894630655205529),(1347,6789217068525546659988),(1348,8560329690579088072873),(1349,118760544854169),(1350,1071986469458452675),(1351,3121509),(1352,196271215050844),(1353,14462598659850004201478),(1355,1582191371073917402547305542893572),(1356,2089281327771555914135819929124868),(1357,8338914723447854104771),(1359,1720444884026351671),(1360,104466155479194),(1361,1148538865957069002),(1362,1148547112361484495),(1363,9335119983611806351492),(1364,12629004730223369785420599748915675140),(1365,1541626551262151142884897198227460),(1366,5152326321881675633144491138433198),(1367,1062978719374139562),(1368,13208377722364716924966),(1369,188181697009966716149051817988),(1370,14499483139698522718212),(1371,1582216129875072045039775274549252),(1372,13288808598),(1373,589330491430522965431245996164),(1374,9335047917222749143172),(1375,15772475570),(1376,510089935508051612032952303656),(1377,93695551328666912121307177),(1378,3481957),(1379,999920078253678739),(1380,66499000599488435621978266),(1381,1531305793096949842),(1382,7010609527555657932954),(1383,8191345281054270775475),(1384,1067474072664383642),(1385,1076469725167599760),(1386,3121515),(1387,1630371791967707210),(1388,1085496718316355754),(1389,1630365194897940522),(1390,70730351788226115544768659),(1391,9408915964909761839248),(1392,2711877),(1394,136904097570966),(1395,927846537807249552),(1396,8670825501939333480621),(1397,195720318345252),(1398,3383655),(1399,11363757331797856657444),(1401,1121496924677259414),(1402,14295810198),(1403,127558852821158),(1405,15503892630),(1408,195719982514212),(1409,1711436584387829820),(1410,140202431004822),(1411,3383679),(1412,32644797429120939409686569),(1413,136903694655657),(1414,16712007864),(1415,2039977),(1416,227806659927695040259314450457),(1417,2924885),(1418,12544200348022960726041),(1419,1058467972921188506),(1421,104465887043734),(1422,14496292887),(1423,4058747612061388652585),(1424,136904768422041),(1425,140200283381914),(1426,16711614633),(1427,38388006895682099480059957),(1428,136904768684201),(1429,136904768659625),(1430,860288696045682852),(1431,7047484998006233948323),(1432,136904768659640),(1433,3416445),(1434,1531292599292960773),(1435,208915598811228),(1436,14497112214),(1437,990910679573176515),(1438,129207314800794),(1439,1121500773102297238),(1440,1724940787072729136),(1441,102816686727318),(1442,1139515171880214682),(1443,6936804533563573993620),(1444,1603350194404778020),(1446,855787295844245658),(1447,210015244378174),(1449,120960776315085),(1450,127008492945558),(1451,197370860912702),(1452,3416421),(1455,1724931989905834016),(1456,194072326029406),(1457,130857454854370),(1458,2924841),(1459,1612358493171146790),(1460,196819494158374),(1461,196819964190790),(1462,1612358493171146822),(1463,3121493),(1464,3121461),(1465,140200014946454),(1466,23891599365),(1467,210563053944868),(1468,1711436585461702748),(1469,3137893),(1470,1720444883556876367),(1471,123709555335318),(1472,999919527357014163),(1473,71939794188723605458084010),(1474,94905288805022433649508378),(1475,102816686710948),(1476,7010609525906390458528),(1478,193137688850243785514731831302),(1479,70124486727690471777525896),(1480,210022760964190),(1481,495455339551440964),(1482,1117019159948812395),(1483,1071984270166999247),(1484,1139511872942653588),(1486,1085495069048692899),(1487,103366442524835),(1488,1071984270166769859),(1489,855784546461098150),(1490,1040435979809480854),(1491,8523395668385687912600),(1492,14228742341),(1493,470968576149796767899684002923542193684484),(1494,563009333626634308),(1496,208915598762076),(1497,1071983720075411625),(1499,1603343596932317252),(1500,195720653922372),(1501,38387453335714659312222246),(1502,208915598762044),(1503,1724210337328127398455371941068804),(1504,38386863039904300606570518),(1506,1711436585126076501),(1507,1612358492768493606),(1508,1121499673590669476),(1510,11437260581316170539030),(1511,196271215042620),(1512,231454446207012),(1513,13208440772759500111942),(1514,486442641329111076),(1515,210563725279268),(1516,1053968769662468258),(1517,70730351788226115544826010),(1518,195720318378020),(1519,4685896365526550503446),(1520,1044962120432017571),(1521,8781690634857772146851),(1522,9187302805307043135638),(1523,1720444884228071518),(1524,11946778787),(1526,1603338096756564009),(1528,208919893876828),(1529,7969952820925654655112),(1530,1612349146650828835),(1531,972878135564640392),(1532,3449191),(1533,3137895),(1535,13208364209366475661353),(1536,93090424309049696622772249),(1537,1603340847884443689),(1538,136904701509768),(1539,9408681751339450286230),(1540,16711295078),(1541,195728975347780),(1542,1720444884228038750),(1543,1032507282617020698194937790500),(1544,117111277412505),(1545,7859159751647963676819),(1546,855787295844262058),(1547,12765845008632473411666),(1548,1071985917487964323),(1549,1612350796187099206),(1550,15168102581),(1551,197370726719580),(1552,3121505),(1554,195720653922340),(1555,15168086163),(1556,828762948696850495),(1557,8781695141208057520291),(1559,4685981958111276711986),(1560,7969952820926124441736),(1561,837767947586076827),(1562,71032767638504118662086810),(1563,1657393389933281360),(1564,70730351788226115544473747),(1565,7859159753297432559763),(1566,15503966421),(1567,11363464597822077575204),(1568,140203706269883),(1570,128656686538949),(1571,15705358435),(1572,122059079803039),(1574,136903963353236),(1576,524942193923226595085950009476),(1577,103916131205286),(1578,131957302050973),(1579,15772180658),(1580,11585127268431583174682),(1581,8523251547150365376681),(1583,4612194985665668710460),(1584,196819964190758),(1585,1080980467190964308),(1586,8670987641972017627331),(1587,972885280779018311),(1588,123156108107928),(1589,140203706245310),(1590,14899937475),(1591,14497136735),(1592,14228463700),(1593,855787295844245674),(1594,210021687222382),(1595,8670825501939333480611),(1596,1720444883825385566),(1597,7010609527555859259557),(1598,1711436585126076507),(1599,15168086179),(1600,116560313409685),(1601,855786745484361789),(1602,14020088508102268952667),(1603,1458275),(1604,4686036006805235810396),(1605,981901275388715101),(1606,1711436585461702716),(1607,195720318181444),(1608,111232391533909935881830440),(1610,1071985919434211494),(1611,1720444883153960991),(1612,1720444883153903647),(1614,71939757236704607144108230),(1615,1711436584387518493),(1617,1067481766225600674),(1618,8781713157805590569165),(1619,8892398125842777112708),(1621,8228103644170304241823),(1622,1062978720179642575),(1623,1071983720075485350),(1624,7969925797678622998664),(1625,8707921672962852905130),(1626,1058467972988494031),(1627,7969822195093433688214),(1628,8523251548799699968169),(1629,8633891473697612832933),(1630,15772065955),(1631,1720444882952609847),(1632,131957099831405),(1633,195720318378052),(1634,107603031895715890569510980),(1635,1603350194002083908),(1636,13135135749246232125508),(1637,13135225823437870047300),(1638,1004404981955256466),(1639,109411956125732189210689610),(1640,115461271264294843655635003),(1642,972884183012753540),(1643,1085498367583994054),(1644,71939757254709658328088738),(1645,71939757254721204609564834),(1646,4888650044971483086125671260487812),(1648,8781690634857772081315),(1649,1008928922883293336),(1650,9371954915616207380573),(1651,1053942376752324662),(1652,959367887847833757),(1655,1044957723593662600),(1656,1148540513613627536),(1657,1117015867520950365),(1658,8781713157803979694253),(1659,11437260581316170539046),(1660,208915598377005),(1661,98966449619093),(1666,1531274456545771597),(1668,210563054059570),(1669,38387010757986372278476850),(1670,8486326531056171548839),(1672,37726237701609613682603340368872850858710633857028),(1673,1878054926186668085),(1674,193520556818449),(1675,1703910586891928834940339568640004),(1676,123875410563966681466545386598760192196612),(1677,21103076649220553042591711637287256068),(1678,228706942304350),(1680,102762273745468080341295129),(1681,15121652085187000624538223610226065412),(1682,13208440772759499759657),(1684,855785096552530073),(1685,76775349875234927596486869),(1687,1878054926790713394),(1688,122060287697049),(1689,122060086370457),(1690,1032507282617020698194937790505),(1691,4665206772184756009858194104090628),(1692,119989245278008415965200388),(1693,7969822202790015082644),(1694,14351949740946371952644),(1698,208915598368813),(1699,1612398076529352807),(1700,14093884491596093153335),(1701,1603328202158407701),(1702,881506398395621404264207106084),(1705,14093884491596361588791),(1706,8892389116999288766662),(1707,128657827389637),(1708,1603340845535633449),(1710,1657386792662081613),(1711,1071983720075387046),(1713,34897589212001704645165698500718249831840373325828),(1714,62266099929281262238433412),(1715,11363577187812761837597),(1716,1071986469458256035),(1717,1896074272699867186),(1718,106389641527148872808898592),(1721,10920724722354997215240),(1723,1117014767875334198),(1724,8781690634857772146863),(1725,16644915299),(1726,1333096278779002897),(1727,571988448961663563937520681092),(1728,15503401110),(1730,15503646873),(1731,1144020970262388862),(1732,125736254805352517990801458),(1734,837765199746654375),(1735,31057991495132781406228438453275766704082016845828),(1737,14499523693536048365572),(1738,534980374957140320869804416960873074049028),(1740,132507124949218),(1741,8855491096657959706676),(1742,11437553315291949621270),(1750,136904097325209),(1756,1603350193733214249),(1757,196271215050812),(1761,13208440770558865891363)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475392,get4 s2475392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f9a362cac51061 0x1bfe5dc86c796f6 0x1eb45f3872914cd 0x1dae0f08c248e13) (w 0x2443fbc7d50005 0x1fe6413876a8123 0x34ea401c7f11069 0xe5c4d0480786f2)) (q (w 0x2076420892c902b 0x207e49088870b5d 0xc442c0847f0079 0x3dc1ab835b061e) (w 0xd9c4b58a2713d6 0xffc202881506be 0x2441e78a790066 0x6be0d788068067))) (q (q (w 0x26441b3859313d5 0x244001803314f2 0x201e40a8a788067 0xd9c1b08d7713d5) (w 0xcc2c78611100e 0xc3ea80910006 0x2463ea8a008067 0x201e0db828104bd)) (q (w 0x24600180330121 0xa40ac5450b61 0x1d0c35248398fae 0x5400b803a907b) (w 0x212e23a80509083 0x2ac2428c78f19b1 0x11c256485b8cce 0x2dc17c832290db)))) (q (q (q (w 0x22760c28a9290f7 0x63c08048ab8a26 0x23461c28b869193 0xab45b380770edd) (w 0x1de3948701056e 0x15f2469cab51155 0x55c55948ed8b16 0x1dbc14684e70556)) (q (w 0xf2c3cd879d0cde 0x2bac3418b7516ce 0x209c5fc8b331212 0x1c0449a8933126e) (w 0x11f21e5c7290cbe 0x14d2480c513088e 0x24a43cd84e30c86 0x228c4808683158a))) (q (q (w 0x1db440487e91162 0x61432f87010cde 0x144c01b87af00ee 0x138e39483cb0f5a) (w 0xd52469c03711a5 0x26c44d6890186ea 0x273417883430636 0x1f7c23685491066)) (q (w 0x7dc0da83ff112e 0xa3446985eb09ce 0x1e7422384e702ae 0x1a0c5ba8b670f36) (w 0x209c5fc8b3315d6 0x144c2718907120a 0x1eb432f8701006e 0x1ca41e587af00ee))))) (q (q (q (q (w 0x190c45b853480ef 0x55c14680570a16 0x2bac3ce866f0eda 0x139c5ac8b33120e) (w 0x194c4778bf9004e 0x1eb403b868f1726 0x1c0432f87290796 0x199417b88b880ef)) (q (w 0xf2e1ea8cf88687 0x30a2271c6711aa9 0x76c554465383ee 0x234e3628682912f) (w 0xefa489c4dd08d9 0x1e2419049198852 0x248e413880b0d0a 0x1b1633086c50ed5))) (q (q (w 0x2d341e282c71945 0xac40dd825c9263 0xd1c0c084108377 0x2bb443886910696) (w 0x197c601820111c6 0xa5c1e3441185e6 0xa641e2493d8782 0x249c4138682927f)) (q (w 0x251e09d85c6928b 0x19a4a4c5451a41 0xcda1fcc3f907f6 0x78c5ee494b81ae) (w 0x253e2c38570929b 0x21424a8c5230b8d 0x243449049578ea6 0x11ac2348aaa92b3)))) (q (q (q (w 0x12b428d84b092b7 0xa6017802900be 0x1e72017c0771175 0x261c191405f924e) (w 0x16641c987968a37 0xbe017801e92cf 0x198e33186650fb5 0x25be0cc81930785)) (q (w 0x25de19286810ac5 0xc924bdc7431b31 0x9c437245598ab2 0x85420d835a92fb) (w 0x260e2048c969303 0xefa4c2c6110f75 0x1f144b5498787ba 0x26461c383389313))) (q (q (w 0xf624cec3e3077d 0x12f21ecc7e71116 0x10d419d488b8892 0x17943cd44358672) (w 0xffc09283c09343 0x26be30987b10b62 0xad24dcc5890add 0x26c09742b587aa)) (q (w 0x3564273879a9377 0x60c3d849df8e16 0x1aaa4f0c40d0692 0x1c8c56d49e38446) (w 0x1ae4359802e93e3 0xbe008800f001a 0x27de47087cd12d5 0x187a455c7df1155)))))) (q (q (q (q (q (w 0x1e5a30fc7b1169e 0x10ac1e34a118d6a 0x144c3474a1b84e2 0x287e2bd84a8943b) (w 0x1aa254ac271078d 0x17542ae4a9d842e 0x17543cf4aa98a8a 0x2b8e1f4833a9563)) (q (w 0x2bc632885090a6d 0x2be617f85491171 0x89257ec1851719 0x10a43dd4aff8596) (w 0x2d2e07b8b429633 0x5e43d8437986f2 0x18dc3dd417982ee 0x14ac3714b518eae))) (q (q (w 0x1d1c3714b5b8b82 0x1acc2554b5d899e 0x2e2e39987ae96eb 0x2e6e22187830fb1) (w 0x44007800d13ed 0x3e3e9896a801b 0xbc3ea85950051 0x36006800f12d6)) (q (w 0x25ca007c077003d 0xd72006c00d1312 0x18d42bf401181fe 0xbe338897a8053) (w 0x25ae338875512f9 0xd6a074c0e915dd 0xbdc192497386ee 0x104c65c497b83b6)))) (q (q (q (w 0x764555497d86ee 0x1a424fbc1df1313 0x2622157c1ff055e 0x22aa488caeb1222) (w 0x11a444b48ab856e 0x1f3446b489788d6 0x19c43a886aa9313 0x2276284889c9557)) (q (w 0x12a25d7c29504e9 0x5ac304856b0ace 0x2f0e38f86aa976b 0x33525e5c15f0289) (w 0x235c5eec00d0b16 0x2fbe2d0802a97d7 0xf0a208c3610821 0x2a9a5fec16d02c2))) (q (q (w 0x3455d4aa7801a 0x19e00680669577 0xfd255ec00d1579 0x3462843f5801a) (w 0x30960068ca69847 0x258a303c00d0c0d 0x3401f4963801a 0x30a60068cd4807f)) (q (w 0x1fa01ec00d0079 0x3401d407f801a 0x1ee006807a8077 0x1c6203ec00d00f9) (w 0x3466e4719801a 0x310e0068d64985b 0x2102625c00d1afd 0x341fc4841801a))))) (q (q (q (q (w 0xfe60b4802a801b 0x230a4a8c9510b85 0x101454f83470e3e 0x9c012868a9187) (w 0x88c358871c989f 0x13cc22e86a30d56 0x258c182830710a2 0x314618586710612)) (q (w 0x2f76184830b17b9 0x54009801711fd 0x85c35249b39366 0x34e2649c6b118bb) (w 0x162c2b64c978a96 0x20fe41f89389937 0x193a650c67d1171 0x1d643dd42ad855a))) (q (q (w 0xc4c18a88fe8c9f 0xf941f380669947 0x32a61838335194f 0x37265cc2730dd1) (w 0x2bfc1ab4cd38036 0x1bbc3654cd586b2 0x33761f48c7299b3 0x110a66fc3f7154d)) (q (w 0x7240ad81ef047a 0xcf41aa83bf0782 0x33ae030841306de 0x104c675815d1541) (w 0x1a1c3c4832499d7 0x33e606b857099db 0x171a67ec3070f21 0x116c23b4cff8286)))) (q (q (q (w 0x340e2ee8b789a03 0x1e6a683cbf90d1d 0x2a446644d0f8baa 0x1c045d64d1f8dee) (w 0x34b645985369a4f 0x1a1269cc70b0f35 0x50c1e24d3b8dee 0x35060d0864a9a7f)) (q (w 0x350e19c80a91845 0x17025c8cb071721 0x145c3b64d4f89a2 0xddc62d45098a12) (w 0x1cc420587ae8a2f 0xd5c686835a9aa3 0x35562f3879e9a1b 0x7ca6adc7670dc9))) (q (q (w 0x3586128824f0386 0x23c26b2c3bd0f21 0x1c143fe48f18402 0x35c60e181ee9adf) (w 0x1a141e481d50669 0x35d637b8661177a 0x272a6bbc3051201 0x274a4e5c0770fa6)) (q (w 0x272e60489cb0f9a 0xaa4e9cc8f0ab5 0x272c4e74c098036 0x1ebc15b8c609397) (w 0xf8c3d349cf8e7e 0x35fe20f8ba2991f 0x6d633281b50d09 0xd2a6c1c5dd1a4d))))))) (q (q (q (q (q (q (w 0x70c6114d8b85e6 0x26143254d918032 0x10463808410930b 0x37a6cbc5970245) (w 0x8441aa4d9f8032 0x22fc5ac89d29b43 0x368e13986e493a7 0x11ee3f1847b0d1d)) (q (w 0x1e9a6d2c8890951 0x7140f74da787d2 0x272c4db89d69b53 0x272e0e58222936f) (w 0x2df24ebc3cf0f39 0xf3c28d4dab8c2e 0x350c00c8cd49b5f 0xaa6a1c3051846))) (q (q (w 0xdcc1ac4db18032 0x19226d9c30501ee 0x33da6dac6130ba2 0x546214db7880a) (w 0x2b9e4db8ae69887 0x4c00b801512c5 0x2e5e5cb8dbd936e 0x5400980171175)) (q (w 0x2b44644dbf936e 0x2ebe0e28bae9193 0x52a6c6c2c51b19 0xc3448c414b850a) (w 0x244e2248912850b 0x32e248cc3771301 0x19d467049818cf2 0x2276047889c9973)))) (q (q (q (w 0x2f4a649c74d1925 0x14ac66d4bd38cce 0x33663308cd899b7 0x2662670c95d1a6d) (w 0x1ea4000499988b6 0x24618c80908003 0x27da44bc025112d 0x1ea401949f7804a)) (q (w 0x1d7c04287608067 0x26dc0ae80668ebf 0x269618889a48ec3 0x33224a6c6fb1299) (w 0xc640004cc98d86 0x2463d480908003 0x230a019c22b0065 0x322c3cd48c385f6))) (q (q (w 0x310e4db8c429a6f 0x310a6e0c0ff0afd 0x11c1274dc5859a 0x372602382509b8f) (w 0x11da6e5c19515a5 0x373625684af09ea 0x5400b801311c1 0x8541aa4dcf936e)) (q (w 0x58427d860e9ba3 0x374e5d485c90b82 0x375628c84ed012d 0x17040b084f70c1d) (w 0x14026ebcdd50b92 0x48a249c4930932 0x293224cc0f101be 0x29366458a3f0baa))))) (q (q (q (q (w 0x2102645c65f0d05 0x5126ecc9b70026 0x1843074ddb815a 0x17040b081449bbb) (w 0x25643cd4ddf8b92 0x378627884d492b3 0x203a663c661198d 0x2ec1a883d30c8e)) (q (w 0x1f7c0d884bd025a 0x2a4c42b88a71b26 0xa0429882a90dfa 0x1db43b78469036e) (w 0x198469386f90d0a 0x249c413892b0dee 0x2b5c49088871212 0x2ec449488fd15b6))) (q (q (w 0x12cc56b42818bba 0x1be63068bb08c8f 0x101445c89330f69 0x16462c8857c8f6b) (w 0x203e07d813f0165 0x2eb2126c2130499 0x1bdc6f1c6610bba 0x379e12986cc9bcb)) (q (w 0x4ba4bac14d12e9 0x8545d1412f8146 0x37ae03b8a129bd3 0x37b620282fb0699) (w 0x2ca6f7c933153d 0x3ec03d4df1832a 0x16bc0bf89ba9be7 0x1af46e349bb8b6a)))) (q (q (q (w 0x37d6241857c9b8f 0x376a6fbc13b0789 0x1d743dd4ddb831e 0x37ee07e835c9bf3) (w 0x9da57bc6b715ed 0x134a6fec01d099a 0x9d26ffc52108ba 0x1b9c33c8e01858e)) (q (w 0xb2413a4e038dc6 0x171a702c6e90dc6 0x2fec6304e078bea 0x19a705c7b31c13) (w 0x180e4db85ff0c06 0xf6a706c2cd0445 0x60414481531012 0x8d419083250a2a))) (q (q (w 0x1a4c1a3834b055e 0x21c43f9886f18c2 0x1a1c47188eb15da 0xd84100865f03c2) (w 0xd2e0cc8caa8303 0x376a1edc0a90201 0x2c142e087f382c2 0x383e2928cab8b92)) (q (w 0xd643538dcb0d49 0x5c5604dcb936e 0x165c0804ac1936e 0x1b92708c57d0b0a) (w 0x122709c9b7154e 0x1acc25584a70b4a 0x17745d84e15936e 0x34c1c28b469c2f)))))) (q (q (q (q (q (w 0xa8c150833c9c33 0x329e4db8ca69c37 0x387627e84ff0ae9 0x19164db80170c89) (w 0x235a70fc2a10675 0x7ca710c6750ce6 0x198469d4e23853e 0x38962c685729a77)) (q (w 0x26dc2fc85f500cd 0x5401f86a89c4f 0x26dc6218013002e 0x38ae24286a89c53) (w 0x2a62716c6af0e96 0xf6254cc5470a92 0x26dc55342918522 0x2aee4db8aba954f))) (q (q (w 0x2b4a033c9b700cd 0x26dc0244ad3936e 0x2b7e4db8ade8093 0xfd255ec9b71579) (w 0x26dc48743f5936e 0x30964db8c24921f 0x33c2303c9b70c0d 0x26dc00b4cf1936e)) (q (w 0x4e4db8012802f 0x1c6200ac9b70029 0x26dc6164719936e 0x312e4db8c4a985b) (w 0x32420c9b71081 0x26dc654400d936e 0x26de4db8cde9953 0x4a410c82114c1)))) (q (q (q (w 0x380266fc7470e92 0x99c1df4e018776 0x38c625b8ab69c5f 0x38ce1f683eb00cd) (w 0x38d61f083df00cd 0x38de1e28191028d 0x1b32137c26f0029 0x24cc3ff88330736)) (q (w 0x7a419a439b926a 0x1ccc3f68bc69c73 0x167c1bf87968fdb 0xfac5744e3b8d7e) (w 0x4ec264806695d3 0x19a71ec5c30b82 0xa9271fc3f107de 0xd623c1c7830f02))) (q (q (w 0x34c19b4e418432 0x1b8c0e882749c87 0x2d8432641d18dce 0x2d86678858484eb) (w 0x39163ad875d1bb1 0x2e5a04ac29b0129 0x31f2723c6a50442 0x1840f74e499666)) (q (w 0xea611cc2301ba 0x3742725c6750ce6 0x1eea726c30506e2 0x312c2c24e4f8eae) (w 0x1a642c24e518442 0x32ba729ce291b7a 0x87c33a80150eb6 0x123c009803e9cab))))) (q (q (q (q (w 0x379c1df4e57891a 0x210e42188009cb3 0x396e3a5874d1bb1 0x39763aa87531bb1) (w 0xdbc20d8dd906b1 0x397e20e8ae7060a 0x233a730c0fd0b09 0x2fca731c013002e)) (q (w 0x399661e85890a3a 0x2bec733c0fd1c95 0x39ae20983c09cd3 0x1a9a736c3771c81) (w 0x10c40084e6f9b8a 0x392c6af803a8023 0x441ae8dfb1c8a 0x391607f8e448023))) (q (q (w 0x38aa738c48d007d 0x12245b04e2b8eb6 0xb8c1244b61802e 0x33c410a835a9ce7) (w 0x33c607b8d3306fa 0xae2b989250055 0x323273ac5891be9 0x20741d24e77879e)) (q (w 0x394a40ec3cf13ae 0xd4c35548419082 0x210403f867316c2 0x10c43db8e551cae) (w 0x39c42c247b7885e 0x1edc3dd8e45174a 0x1eec3508dfa8f6f 0x395a350ce610622)))) (q (q (q (w 0x3984350842f0862 0x37ea350c7b70032 0x1ede18880130442 0xd74008857b1971) (w 0x39c435548418442 0x884420878f061e 0x1ede31e863b0f6e 0x3762420c0f10165)) (q (w 0x30f457d863d0c76 0x39165d484aa96c3 0x3462729c2cb0445 0x35c71241298252) (w 0x39560f6833c9a33 0x161273cc58d19f1 0x1e3c19c4e7b81f6 0x39fe27d8e3e9cfb))) (q (q (w 0x390a126c1e90499 0x171a721c0671c7e 0x2b8a740c951188a 0x1ac41274ae3860e) (w 0x547314e8385da 0x7fc39b86909cc7 0x192c0c1810e8e6f 0x100c549410f8342)) (q (w 0x198446941838802 0x17e462644018dde 0x6540c783c68807 0x37de6538df69d0b) (w 0x33ea743c4ff0dc5 0x1fc3224e89860e 0x2a0c37f8a749d17 0xe2406e4e8d94f6)))))))) (q (q (q (q (q (q (q (w 0x1702747c3350676 0x2dec3414e918c62 0x19d43c84e938f62 0x3a5e17382a49d2b) (w 0x29b274cc4a10af9 0x3a6e5418a750fda 0x29c2113c22703a5 0x3a7653e8a690fda)) (q (w 0x29bc50c84111455 0x3a7e4ea89a3140a 0x602750c2011c15 0x280c5148a1705e6) (w 0x6064cf89d114da 0x29ca751c2010fd9 0x2dec6644b95972a 0x29cc5358a7f1716))) (q (q (w 0x29d45c58a6c9d4b 0x3aa61c2894a9d4f 0x3aae5398cc714fd 0x20b2752cea51501) (w 0xdbc19a4ead8942 0x1e9a758ce3f1d5f 0x199c3484eb387ea 0x4840b180de9d6b)) (q (w 0x72c3c84eb7823e 0x2ee453a41cb8d56 0x2e1617a8b849773 0x29ea75cccc10d05) (w 0x28e25dcceb91772 0x5740a24eb98006 0x3640f580669d77 0x28d275ec30f1d62)))) (q (q (q (w 0x28ec5188ebf80ee 0x15f275cceb90006 0x3b0625084910c62 0x3b0e0cc81910b89) (w 0x238c58387b11501 0x2dde5bb87b09d8b 0x3b0c03180191459 0x3b1e00e84771752)) (q (w 0x1b92764c0331429 0x216a765c2cf058e 0x332c10088e315da 0x29bc53b8a7d1456) (w 0x52766ca051506 0x17140a08ecf882a 0x29d43778a7a8b8b 0x209c5dc4ed19982))) (q (q (w 0x311c76687b1126a 0x17140cc8ece9773 0x17167638ec11752 0x3b1e215842d0029) (w 0x3b2a769c26d03a5 0x3aec7404ed58cf2 0x2a0276bc0190ae2 0x128476b4b7796ee)) (q (w 0x3b322e2c5c50102 0x3b542e24ed78836 0x6640c885c28b8b 0x3b542e280149dab) (w 0x7ac15245c59d82 0x3b0476a8ece9db3 0x332c54145c58b8a 0x3b6e03b8a789d83))))) (q (q (q (q (w 0x29ea76eccc10f39 0x48a76fca75176e 0x3b8605688c91d76 0x106c21c843b0b02) (w 0x20425184a10922 0x3aee0558eba9dc7 0x3b9635986bf1771 0x3b8e5d48ee30b8d)) (q (w 0x209c5398bb714f1 0x2ede54087b1126a 0x385c5304ee7988e 0x2ccc5238a7314fe) (w 0x188c54087b11266 0xdbc48e4ee98c22 0x4c4bf84769dd7 0x2ea42e3497f802e))) (q (q (w 0x3bb4748897e9ddb 0x28d2748cba91d86 0x1e1c3c48a330802 0x10061ff8bb70006) (w 0x3b9a5dbc3051731 0x10061ff84010d6e 0x3aaa748cee31d21 0x10547484eab9d8a)) (q (w 0x36fc100885a9d8b 0x1acc35f801f1582 0x238c57686450d72 0x373c46586f7198a) (w 0x2a8c4d980170026 0x2ea476184630852 0x33165d485c09583 0x3ba4771c0130c89)))) (q (q (q (w 0x2ea476183ff198a 0x3b1435c8ee79582 0x1ec2776c5c51d22 0x118c7724eef9266) (w 0x3bb466284130c22 0x17141ff8ac11dce 0x30a2560cec51d22 0xa92662c5c70286)) (q (w 0x18c400b4ec583e2 0x3a446478ac09dcb 0x3a4625085709583 0x3a040c88ee79d76) (w 0xc51b4ac19582 0x3f4244803e9ddb 0x30a2778c57d1bb2 0x3bce31880170026))) (q (q (w 0x3a4a5bbc1d516ed 0x373c46586610dee 0x29e473b8a149d27 0x39de51b8a7314fe) (w 0x3aaa77ac3050671 0x3aaa77bc46307fe 0x1fa77cc4630c22 0x3a4a77dcc4508b2)) (q (w 0x18443188e63002e 0x3bec2e084150832 0x3a040a183af0f4e 0xffc2318ed51582) (w 0xbd41d24ac18b8a 0xcea749ca37142a 0xcc50b4efd9c7e 0xce51c8a831406)))))) (q (q (q (q (q (w 0x28026cdcd9b1431 0x3b2651b8a811d92 0x232277fc7651b79 0x3c062c2857d0b32) (w 0x291240ec2f51039 0x1e7c2ee8a43191a 0x29b46928a029e07 0x304a782ca751452)) (q (w 0x148c67f4c138616 0x3bec2e04f078026 0x2fec5c54f09958e 0xb3c67a8e029e17) (w 0x2ea44bf85c69e1b 0x34040328e0292ff 0x25fc2e08cdb0a56 0x25fe5d48ec31e1a))) (q (q (w 0x2a0453f8edb14d5 0x15c40548af499b7 0x2a3403e84a10922 0x1714560897f059e) (w 0x3b9e77385c29db7 0x171476a84a11de5 0x25fc76a8ee71db6 0x4a4bfc5c51582)) (q (w 0x2a3403e4cb5996a 0xeec2e34edb859e 0x1acc3b34f0f8dce 0x1fc46b8f118d72) (w 0x3c3c3dc852b002e 0x3b0c67f85c11db6 0x25fc56085c51752 0x3b0e20c897e8f73)))) (q (q (q (w 0x1f403f8f110c89 0x7c35c86449db7 0x1b943388dbf00ee 0x373c76188cf1db6) (w 0x1fc13583af0f4e 0x2b1c71e85c300fa 0x25fc56085c51a9e 0x3a7c53e46459daa)) (q (w 0x3b6e20a897e9583 0x1acc00f80771b7d 0x233c4708e8b0d72 0x3c1c2e2847100fe) (w 0x3b544bf86451db6 0x19a2e2cec30f72 0xfac1f683af00b6 0x16e4bf85c50f4e))) (q (q (w 0x5121d7cca70675 0x3b7a2e2c1610322 0x19165ac8b330f36 0x66431b8421002d) (w 0x1ee600d85c50b92 0x3b444bfcc471759 0x3a2e2e285c8975b 0x16c5d482ef0036)) (q (w 0xffc3558ea49d87 0x29b276dc2cb059e 0x2eb453d8edf068a 0x1afc3598ed7188e) (w 0x172c1ff8edb0d72 0x3b0c0cc8ee50c22 0x12445d484630f72 0x16c27d8d0105de))))) (q (q (q (q (w 0xfd45bb82a4868b 0x311c16082c707fe 0x184416782cb0d56 0x307420047b9957a) (w 0x17c43dc84330f9e 0x1f3431981990c22 0x6c2e283450b92 0x2ea424882ef1a02)) (q (w 0xd1602d84fb08c6 0x100653f8d2714f1 0x20c0c88c450b91 0x31140098e8a8b8b) (w 0x72c4f145f18b8a 0x191676886448f73 0x311c3ad86b70f71 0x107c3e384010cba))) (q (q (w 0x10842f887c50b96 0x16c2fb84630922 0x17222f8c633068a 0x15f23dcc5831bb6) (w 0x16c1a284910aca 0x28cc68f8a3893c7 0x17dc77b4b778006 0x18442f8805b068a)) (q (w 0x38fc19b49e393c6 0x2ddc5ee8387175b 0x118c23886bf0d66 0x15ac2f684fb0b96) (w 0x16c2f883450bee 0x2bd423b434593c6 0x18c478680171bb2 0x124475681990b72)))) (q (q (q (w 0xd161a2805b09f6 0x3baa2f8ccbd00f5 0x19e465949e3860a 0x10025bbc269002a) (w 0x5a5eeca6b0cbe 0xc2c21a4cb38a56 0x347e1b98ef4886b 0x3ac20e9c1d300f9)) (q (w 0xdcc06e4eb1860a 0x30a2761c33b066a 0x5276bc3090616 0xb3c3554eeb8c62) (w 0x6643188ae7002e 0x3c362f980669def 0x3a2e00d84d11d15 0xcd419e830b01b9))) (q (q (w 0x1b8c29587669e27 0xeb41524f158b72 0x133c3b343ad876e 0x3b2c13586e50dd2) (w 0x3c66177805a9e2f 0x15f21d7c307075d 0x311c2004f1b8c66 0x3c7e20c83449e3b)) (q (w 0x18c4779c0151de5 0x7c2790c4270afa 0x2ddc7624f238626 0x235a5bbcea504d6) (w 0x7ac1e28ec58286 0x2ddc18383af052a 0x105420b83df05d6 0x13ec1ff84630d5e))))))) (q (q (q (q (q (q (w 0x3c7c713856b068a 0x2dde02d8f190bee 0x1e4418a83131851 0x17160cc85c49e4b) (w 0x2bec793c6311bb1 0x10545bb86c1187a 0x2dde1a28f19082e 0x19144bf89331d4d)) (q (w 0x3a9e7688c471502 0x19e43c78d3f1851 0xffc753826b1e2e 0x389c1ef85f70b96) (w 0x12841a284630d6e 0x3c6478f8b770d7a 0x1d3c2964b7780b6 0x10ac21680170c6e))) (q (q (w 0x3ba476d80169d4f 0x5a76dc19907fe 0x3b6c7658a8d0e8e 0x3a9c22d84630332) (w 0x2ddc22c8457093e 0x14b400b4edb868a 0xeec5578ea49dd3 0xffc2318edb0b92)) (q (w 0x116422b849f1d4e 0x1f3c357834516ee 0x3b6e13586e89d4f 0x3be42e483b90f21) (w 0x11641a283ff0832 0x3a9c02d85f708b6 0x3a9c7138edb16ee 0x116c22c834500b6)))) (q (q (q (w 0x19842004ea796ee 0x3bdc2be4ef994e6 0x5c318852c9def 0x3bdc78d875f082a) (w 0x115c22c83450b8a 0x127c7538b7708b6 0x66465945c58942 0x3b2c54683bb0b92)) (q (w 0x32ce22d84590dd2 0x17161a28b770b8a 0xb0616382c10549 0x6025bbc3071e45) (w 0x10947904ea792fe 0x3a9e76883971d4e 0xc1c1d781eb17b1 0x3c6662389449def))) (q (q (w 0x1afc3598ef71d4d 0x11dc2b585f71c4e 0xd142e584630922 0x13ec2e286b90942) (w 0x3c9c2c04ea780b6 0x2e0403f4ef791da 0x1b9c1678f110a56 0x2e042dc88ec9703)) (q (w 0x9ac20c8f170cf2 0x124423b8e270d66 0x13ec2e286b9068a 0x3c125c0cea700b6) (w 0x311c4bf864511de 0x239c3e68ecd1da2 0x1afc35984190b96 0x171402d84630d72))))) (q (q (q (q (w 0xd145c08cb308b6 0xd165bb83ac80b7 0x29c21d6c387066d 0x299a2e2ca690e66) (w 0x17162e287290e46 0x3b9c322c0831889 0x17b4177497f8b82 0x32ce00981449703)) (q (w 0x285a753c5f705dd 0x10147524ecd83c2 0x330a752ca37144e 0x28ca673ca2319ce) (w 0x1ccc54f4cc7998e 0x28e45368a751452 0x3b045478bb09dcf 0x331a760ca771506))) (q (q (w 0x28a2663cce7080a 0x3aaa673ca39080a 0x2a0451b8a27080a 0x3a967528a809d57) (w 0x18c78bcddb0b01 0x3c7e23b8ba90b8e 0x9546144f2185de 0x18d42c089a51bb2)) (q (w 0xdbc0014f238c62 0x1af47528f23146e 0x118c25084910d5e 0x188475687c700b6) (w 0x25fc5d44f239d5a 0x1a6c1ae4f278b82 0x2c4666469b8f22 0x64c75d40b18b8e)))) (q (q (q (w 0x1674080050327 0x171c03184911e2d 0x128400284771752 0x167918ea71e4e) (w 0xd5401d821b1bb1 0x3aec19d4f2386ae 0x3ca66b4807a9e4f 0x3cae2e081930b8d)) (q (w 0x1e4407e86790075 0x3ca40334f2d8b02 0x3cbe09a813f1e53 0x3cc633c826f0dc9) (w 0x3cce2c080a91851 0x15c479584cf1e62 0x1424884a11e3e 0x1d1c00a88d69e3f))) (q (q (w 0x1478f874919be 0x3c7e1e783a899bf 0x3bb406c80d11e51 0x3cbc2e185710c4a) (w 0x132435e8ba90f8e 0x1466f81dd0942 0x19c76c807a8c4b 0x15c406c80d11c7e)) (q (w 0x1df436f87d71dda 0x2ea435e84a10c4a 0x1466f81dd0992 0x2ebc77e46258f8e) (w 0x1b7e67a86e710a2 0x35a436f85b91d59 0x13ec1778e270ad6 0x1af477680050ef6)))))) (q (q (q (q (q (w 0x163e386251702 0x189624884a11e35 0x376c619869b1d55 0x17042e381dd0c22) (w 0xbbc23b8ba900c6 0xcea34dc6c108c6 0x14946224297852e 0x3a040c985708dbf)) (q (w 0xc2474a477d92fe 0x235c32e8c2692ff 0x1006360897f0802 0x28cc51a86611a4d) (w 0x2e0420080030066 0x189434d877d0b96 0x1402d84630942 0x172c35b8f1c8803))) (q (q (w 0x1adc05885c08d37 0x2c623b8ba900c6 0x28925bdcb7b198d 0x7b419a4b8180ee) (w 0x2c4250877c998f 0x1423184010d36 0x1eec36f85c08163 0x275a34dc6330803)) (q (w 0x9bc7024cdf951e 0x2ea403286e903ba 0x19c465682ef08ee 0x1aac1328d8c99eb) (w 0x18d46ec8e5d0dca 0x19c4656857d15f6 0x1b04250849119ea 0x284a058c0b1000a)))) (q (q (q (w 0x398a67aca350fd6 0x373c6df8015001e 0x6ac47c400f8026 0x28c465f8a209b7f) (w 0x289465f8a349b9f 0x336a6e7cdcf0e52 0x1405886b70c4a 0x1b8c16486e8800b)) (q (w 0x38162ee8a5a8163 0x3aca731c0a90075 0x12842488f2108ea 0x258a002c0051d4e) (w 0x289a753cdbd1972 0x210c0f24eab85f6 0x210e68a89be83cb 0xea41d282b304bd))) (q (q (w 0x1dd4145876c874b 0x37140e987668517 0xdc419a41d38dca 0xf44b943a9860a) (w 0x9bc0e94ead8076 0x9be17082a483a7 0x133c5ad426584ca 0x2d6e06a857085c3)) (q (w 0x1eb277ecbe71469 0x2b401d4dcf9b9e 0x28d40488a129e3b 0x6b46ed85c29e53) (w 0x1284310865b0b06 0x28ca0d6c49f0922 0x1dba32dccd11dfa 0x45c1ae4a338de2))))) (q (q (q (q (w 0x34a46a14cd186aa 0x2fec7734efd860a 0x18442e04ee79e0a 0x3ce0798dd89e0b) (w 0x3cbe184830b11ad 0x3cd62e381dd1865 0xcec19a838d01b9 0x38167028a6c9e6f)) (q (w 0x3ce653d85dd14bd 0x2472702ce051481 0xdd477a8791038e 0xb8455641c7860a) (w 0x20c75d4aad8162 0x3cac7408c451deb 0x24046b88efc9e77 0x360a480c387060a))) (q (q (w 0x29f45258a650cbe 0x3c826b8ca8314de 0x126c1c4a10922 0x8841aa4efd8faa) (w 0x124465e8f329e43 0x3cec6c184a10ae2 0x3cf62508d830ae2 0x1f403f807b001d)) (q (w 0x389c19e81eb1e7f 0x38fc48f8f3d0ad6 0x1435f8625070e 0x1afc75c8d8308ea) (w 0x360e77e8625000a 0x360a77ecf2b0ae1 0x1435980050d72 0x1d9a002c0050f9a)))) (q (q (q (w 0x523b3c6e30162 0x9b44c34d839da6 0x2f3c6644ed3802a 0x7743188ed2979f) (w 0x33fc18388d70b82 0x3b4e002805b1752 0x3cda79ec5dd1485 0xf7418383bf038a)) (q (w 0x3cdc78d8f3e9e6f 0x18c76986b90d66 0x33fc6d384770922 0x1284002805b1752) (w 0x99c46b42ef85de 0x11d46538067077e 0x15c406880d9060e 0x369e02d800505de))) (q (q (w 0x3b4e18383dd1d51 0x19ea6d3c4a11b4d 0xefc3c8826704d6 0xc1c23a8ca700ce) (w 0x15c4002805b01b2 0x162c6d386b305de 0xeba6d3c2ef1b4e 0x15ac7138ca718f6)) (q (w 0xc1c1778da709f6 0xf1a177c00500b6 0xf7c7174c7b84e6 0x3cde3ff86cc9b4f) (w 0x3bfa79ccf391489 0x3d0603e807f00f6 0xb42766cecd1405 0x17143064f438486))))))))) (q (q (q (q (q (q (q (q (w 0x232c37f88ce9e8b 0x87400a4f47803e 0xc4c6c1c6751b06 0x3c243088f469e93) (w 0x14ac3554f4788c6 0xc4c3c84f4b8a4e 0x1c8c5a04f4d8cea 0x3d347a34b4197ce)) (q (w 0x16c74081430d36 0x31aa34dc6af000a 0x1e427a3c05b0ea2 0x19c446b8f4f862a) (w 0x235a7a8c69b000a 0xfac3d34f5399fe 0xf1a7aac0051c7a 0xc4c13980150282))) (q (q (w 0x1a6c656896b1ea2 0x19a34dc00500b6 0x17042e184ef0276 0x3c246ab8f52995b) (w 0x2f3c53f4f51800a 0x369c6564f5794e6 0x1eb27acc3131b4f 0x2c1c6658f5b8b8a)) (q (w 0x3d764938921104e 0x3bae1df826d1dd5 0x3a347ae8edd0792 0x3a36308831308c6) (w 0x3d646ab81dd07c6 0x16c34d8f510c4a 0x77474687a7000a 0x3d4402d8f591aae)))) (q (q (q (w 0x189634d8625000a 0x3d44189805b1b4d 0x2f3c5414da7800a 0xf247ab4bcf94ee) (w 0x3bac34d84631d1b 0x7747a8831300b6 0x1a6e0028da71aae 0x189634d87cf0c49)) (q (w 0xefc34dc31311ad 0x2b1c71e826b07be 0x369e312800500b6 0xc540a18a1b1e0d) (w 0xc4c63d4f078c72 0x171c1da86e898f7 0x3d5e18a88d69ea3 0xc541d8807d1ab5))) (q (q (w 0x2ea479985708763 0x124425080051ea6 0x31de1898c769ab7 0x1894002805b1ab6) (w 0x9ac1f080669ab7 0x3d442df8f57078e 0x30d27abcf5109de 0x3d4c61ac78f0b7e)) (q (w 0x16fc63d4f539eae 0x369c7a98f579302 0x356c02d80050c4a 0x3cfa6adc6b90c4b) (w 0x16fc1e086b3062a 0x19c46b286e89b4f 0x369c67f85c71e7e 0x16c0028c770c4a))))) (q (q (q (q (w 0xef43744d659ab6 0x35963198d649b4f 0x9ac5c187c51e21 0x2b1c71e807d00fe) (w 0x16c63b87a71aca 0x1e426b2c625000a 0x148c61a86b30762 0x16c0028f570c4a)) (q (w 0x3d4e3388f3e8763 0x3d5c1d88cff1ea2 0x1a0a1d8c05b000a 0x238432f87011b76) (w 0x3d1c78388bb003e 0x35941e484630762 0x16c0028f571ab6 0x1e4c2778cc4803f))) (q (q (w 0x7c1f683eb00ce 0x1894002805b1eae 0x3d4c372401f9aca 0x1ae4267807d1e22) (w 0x19e46c181d28763 0x1ae426780050762 0x1eec36d879083a7 0x5041da829f03a6)) (q (w 0x170c71e8f55159e 0x359400f8ac70b82 0x7e312800500b6 0x22444738ea311fd) (w 0x19ec46588cf1176 0x74e35686bb19fe 0x74c1898be9077d 0x3cfa1d8cd570c22)))) (q (q (q (w 0xfb66ab8cff0d66 0xec41f683131dd5 0xec63198d5703ba 0x3c2465683131c5d) (w 0x1402d87a70762 0xfb21d8c01f0c4a 0x18cc6ab861103a6 0x89e473822683a7)) (q (w 0x209c5998edd1dbd 0x17143d689351266 0x118c6ad8c47179e 0xf240e98e950c22) (w 0x7c6ab85c70766 0x1f1400286250762 0x74e31287cd0c4a 0x33440c08f191db9))) (q (q (w 0x15c411383f9039a 0x2ea476884a10d7e 0xfac14f86b9010a 0x2b3c62283b51d2a) (w 0x17042e18f09195a 0xec41e481d3158e 0xbbc02d8463003e 0x7e3128005072e)) (q (w 0x77417080b1002d 0x89e71a82a483a7 0x2802170c2231e95 0x98c77242ef83c2) (w 0x7c423780670f06 0x3d0c15243b1803a 0x17743d043b584c6 0xec635e83b087db)))))) (q (q (q (q (q (w 0x1ccc47188f70d99 0x29cc5358cc90dee 0x94c623846314fe 0xec45408307077e) (w 0x11bc71a43b180b6 0x171c357813b0762 0x116422d81d303ba 0x98c13743b1803e)) (q (w 0x9bc123865684df 0xb9c3ec8623002e 0x29e43638cc2848f 0x2ddc1df43f994e6) (w 0x91c131826f09df 0x188e2378066848f 0x18c400b805b048e 0xecc3c842478276))) (q (q (w 0x7741d8845b048e 0x91e00f84590b8e 0x91a1d8c4ef0f05 0x1bbc1fc42478c66) (w 0x27d21fcca7314f2 0x1aaa277ca0903c2 0x9dc312c2c50592 0x91e64782468caf)) (q (w 0x1af4776836f1d49 0x19ee3eb8b9b0d5e 0x56c0ee8bcb08c6 0x74c2e3801b199a) (w 0x7c123845908b6 0x6b43ec46bb80b6 0x6b631982470d76 0x171c0ee8bcb0f4d)))) (q (q (q (w 0x116400d8247035a 0x2f2c79341ad803e 0x1aee3308a74848f 0x7c22c81ad0b81) (w 0x19a363c6b9035b 0x2972137ce3504de 0x11bc13746db9e7a 0x1afc22d879116ee)) (q (w 0x4ec0ee81ad1dca 0x9be00f84590b8e 0x1d923bec7930ef9 0x162c77b47838a56) (w 0x18c431a80168f27 0x3b9c5bd8f5a9123 0x37448e48bb9772 0xc141bd890100c2))) (q (q (w 0x35c445d80f71d72 0x128435f86b30b02 0x16c231877d0faa 0x6b422b801d0036) (w 0x7c22c845b03a6 0x1f1413786c70c22 0xecc5e541ad835a 0x1e9c2e381dd0f22)) (q (w 0x9bc0d685c084df 0x7c00d845908b6 0x6b618a8c28803f 0x99e1898267078d) (w 0x389c13381ad1279 0x13ec23b85bb0942 0x1600f805b000a 0x7c2dc80b11121))))) (q (q (q (q (w 0xf0a0d6c00508b6 0xfe454042679c6a 0xece5478d3a84df 0x1be2002c4710009) (w 0x6045398a6b0e66 0xe5c5a683c1061a 0x1abc35e867b0b96 0x16c23186331d82)) (q (w 0x6b42dd86110b96 0x1884307816d02ce 0xfe600f84fb000a 0x118c1fc863304dd) (w 0x2b321fcc1ad0c22 0x1f3c1fc467b87d6 0x1844231826e87f3 0x6b60d6863307f2))) (q (q (w 0x1e54221426f8d72 0x7841b380e887f3 0x29ec51a8a1313d2 0x80474e46c793fe) (w 0x1df64ff8a69144a 0x5b45fe82bd07f1 0x2af20b3c60f02ce 0x2d1a0b3c1670cf6)) (q (w 0x5b445d8eb906ea 0x183c6b8806102d6 0x37643b381670f9a 0x1afc35985811a02) (w 0x18d400284a10922 0x9bc31086330c62 0x184427d805b08c6 0x6b400f85bb0b72)))) (q (q (q (w 0x7c41758226800b 0x59e71a826b18ee 0x6b601f803b0b05 0x20b2113c2631dd1) (w 0x9be00f8565000a 0x3c6a15ec1ed0671 0x3476143f98cb2 0xb7c71a83b48cb3)) (q (w 0x1b043af852d002e 0x127c248805b0fae 0x19c76d85c90282 0x11dc0028dd30be6) (w 0x13ec1378d011752 0x128424887b9003e 0x146e985f31752 0x12441fc801f04de))) (q (q (w 0x7c13780051ba6 0x143ea8dd287f3 0xec21fcc26f07f2 0x2852113c77b044e) (w 0xec65358a0117da 0x124402d86bd044d 0x50455e83eb093e 0x11dc00283f90b92)) (q (w 0x9bc5d4801f09f6 0x5c16f83b4844f 0x89c360875f0a5a 0x16c1f58edb0282) (w 0x2af424f8d010922 0x11dc00283f90b92 0x9bc5d4801f09f6 0x17f425084910f72))))))) (q (q (q (q (q (q (w 0x2ea400f800507f2 0x1f341fc87bf04de 0x1474c401f87f2 0x5042e440058922) (w 0xe1c48e405b802e 0x29ac5e98a72844f 0xf14163827684df 0x1946ee42df969a)) (q (w 0xfe6265807e876b 0xb6e404885f05b5 0x15b223bc93d1c4d 0x17bc78645f38bda) (w 0x19ee1868ca28bdf 0x32323bdc3851c85 0x13c430747959666 0x172471385ef02da))) (q (q (w 0x50c563893d0782 0x1ee623f84608bdf 0x9ba416ce270ae9 0x232e23c88bb97f2) (w 0x1d9a1a0c3410f5d 0x134423086e30a52 0x238618a8d3e919f 0xf1c16881410029)) (q (w 0x132c2e448ff8626 0xfe455149018772 0x2b3671385c287f3 0xefa567c30d1cd5) (w 0x1eba14cc3df0532 0x238434d4b478b8a 0x171c36c84d1078a 0xf3c17a83a28d37)))) (q (q (q (w 0x20b606c882c8747 0x126e2c2849b0afd 0x144c4838bf917a5 0x23f449b4b778a12) (w 0x2e6e25986ca96f7 0x2ee651a8a9f1449 0x17145e5ca9f144d 0x2fb60688574979f)) (q (w 0xfa651ce5f06ad 0x331607e8cad88fe 0xe6e499839b0f29 0x2ec42e586470b81) (w 0x15f2323c7ff1666 0x78469d47958b12 0x11e43088794999b 0x23bc4998bd30f5a))) (q (q (w 0x168467d47958e66 0xdbc1aa4cd18aea 0x114423e4cff860a 0x2ccc6ba44518a26) (w 0xe7c3684d0196b2 0x114423e8831089e 0x203444788a1081e 0x144c01b818500e6)) (q (w 0x1434452888a873f 0x2b5c273828d02ae 0x1be469d8cc9177a 0x1ffc5998935104e) (w 0x222a0abc7ad1266 0x1c2c341428d8a1e 0x11f4349440f88d6 0x36a20fdc00903f6))))) (q (q (q (q (w 0x302c00f46d1852a 0x166c2f9488f88c6 0x22962f08d388be7 0x1402605c3d71aa9) (w 0x13241fa4d398992 0xdc01a86929a7f 0x356e13580669aab 0x31826b2c4eb0d05)) (q (w 0x245a0ffc1ff0e7e 0x269479149178cee 0xc14241847f1cbe 0x4ec6ad4d7186de) (w 0xc1c6adc3c1077e 0x179c2264d75994e 0x360e4588536889b 0x1e9a6d4c4551a35))) (q (q (w 0x13943414dbb801a 0x2024458853708d6 0x22c6325864902f2 0x1a3a6eec5bd0789) (w 0x37743734e2f8a0e 0xd126eece2704d6 0x389c6ee816705d6 0x17d428041679c6a)) (q (w 0x1c3c264853f08ea 0xd140b38050868b 0x3a420b3c7ad0e3e 0x3776713882d01b2) (w 0x1ee633b84d10f71 0x38f2721c2691db1 0x2a3c5e24e3d9c4e 0x3a46385840f1cd7)))) (q (q (q (w 0x327274cc9811d89 0x32763a3853b0906 0x3a8e20a84171dc5 0x1b9c1da8e011679) (w 0x133c3a389811e1e 0x2d7400b4e019d46 0x3a640a082710cee 0x35d455083bf0992)) (q (w 0x3a6618383dd1c02 0x4940fd825f074d 0x24842e18bf91102 0x11541e9860f124e) (w 0x215c3618ab50292 0x36e43868e6a83f7 0x203445081fa874f 0x2d5c0ff41fb9526))) (q (q (w 0x7ee32f81fb0e7e 0xdbc63081f706a9 0x249c5138bf9060a 0xffc3d58da9080a) (w 0x185c4e6899b12d2 0x17246ed849a96af 0x2d5c0fd80630992 0x25a430886170c32)) (q (w 0x28dc74889cd1336 0x1f5c53083a71d32 0x280453f8a470cbe 0x14dc32441fb94d6) (w 0x289a5abca610a6f 0x2d5c39e8bff1cbe 0x237c22a8057116e 0x24cc49c8bf91666)))))) (q (q (q (q (q (w 0x25a41ff87b1126a 0x39ae53085dd139a 0x24ac41388df1161 0x1ec439f8da9124e) (w 0x27344cd89690f5a 0x197c5308e910bba 0x15c45b8b569163 0x24e459988df08aa)) (q (w 0x27344b488b11266 0xe9c32f8e910bba 0x7dc67f48b194c2 0x2fe45ff8c61144e) (w 0x22c439e8b7d126a 0x3a443b48c9d1cd6 0x22c653083a70cbe 0xffc513836f1349))) (q (q (w 0x11ea5abc7b1197e 0x22dc29b873d02f6 0x237c22a80571002 0x24cc49c8bf91666) (w 0x235c04c8b57126a 0x18c477187491e62 0x25a43b487b90c6a 0x3a442ee89cd1336)) (q (w 0x7ec45883a70cbe 0x1f5c5308e99146e 0x145358a01148e 0x32f40d641fb94fe) (w 0xbac72188d688f7 0x1442b98e2701a2 0xd1471f85890f72 0x17ba0fdc00503f6)))) (q (q (q (w 0x132471a42eb862a 0x1c6229bc98118ee 0x4a38cc6790626 0x2cf41e3863504e2) (w 0x22c60a183150bde 0x14dc4c0c7b911ae 0x1f5c0018a371c02 0x260229bc1fb000a)) (q (w 0x327471a8ea318ee 0x18443eb8003146e 0x17ca4c0c345000a 0x104c51345f3800a) (w 0x20cc17882f31ab6 0x15c44d846d0896 0xec46dc8c9f13be 0x24d449988271666))) (q (q (w 0x17cc71a8a6102ce 0x29ac32f89cd12d2 0xd142a88a7f000a 0x280450a85371302) (w 0x20e451b416783f6 0x24420b3c1fb02ce 0x103c5d884690bce 0x2d645998af91992)) (q (w 0x1bdc32f8d2511de 0x2e2c2898afc83f7 0x23bc499826f0e6e 0x29cc53589cd1336) (w 0x1ccc32f83970c8e 0x28045398a4703f6 0x25a44cd89cd14d6 0x194c5c543458c22))))) (q (q (q (q (w 0x191c4778933178e 0x289c399836f060a 0x27345358a7303f6 0xec630889691336) (w 0xec450a8cdf1805 0x28045358345146e 0x291c53f8a730dee 0x1eb45fd826e868b)) (q (w 0x1ccc4e6896902ae 0x1e520abca6b14e6 0x1442e58bb11666 0x59c0ab834514e6) (w 0x1453585a714fe 0x5dc32641578f9e 0x55e3c0815682cf 0xba413581ed0549))) (q (q (w 0x37dc033434587ca 0x37c400943b1860e 0x161229bc3150bde 0x134448a45ef8076) (w 0x9a415245f38cee 0x1d24798465383ce 0x1cce33c8b5d002a 0x235a39bc3cb0ff9)) (q (w 0x1e0613588e10ca6 0x2efa1a2c7110689 0x1e562b1855b0186 0xf2a41cc0cb1081) (w 0x55a420c94d151e 0x35146d441578d7a 0xc7e18f855e9223 0x356a4c0c1db0749)))) (q (q (q (w 0x2bf618684131c6a 0x11425abc30f1b41 0x26947564b5d9146 0x32761bb8bbf96ae) (w 0x356e1c181ed0491 0x2d644338d4d1171 0x2e6e47b8b9a9a9b 0xf026d0c8f711c5)) (q (w 0x353447742c7858e 0x37c618983c49b53 0x15ca00fce1b003d 0x2a026fbc0d10b12) (w 0x27c062415782ae 0x291403b8a489c03 0x31b66368ed69c87 0x5960b18165066d))) (q (q (w 0x39ca016c02d0491 0x39fc7544e6b841e 0x297a739cd191cf2 0x11c476b4e7f80ee) (w 0x39ce2cb8d191ce6 0x35c68c801f1c4d 0x386c713401f9cf2 0x50c18a88389d33)) (q (w 0x3a8e48a8e3c9073 0x2b9a752c15719b5 0x36cc69486310c6a 0x12a2760c3051a62) (w 0x194c1144ec3812e 0xb9c6ad82651d62 0x17ec55e87a503da 0x6ac6cb426587e6)))))))) (q (q (q (q (q (q (q (w 0x9943d38aa701a6 0x9961c183f3008e 0x2af42fe81ed1e25 0x365e1c183f30bee) (w 0xec609d88690761 0x33479584d11311 0x1c4c55387150762 0xc24434c3f30f4e)) (q (w 0x3b161f98335067a 0x8a416287a50549 0x356c75883350612 0x17ec55e81ed05ce) (w 0x3d6a76cc38307e6 0x238c2798b071e0a 0x7540f6868500ce 0x3b7e3768a6b0cbe))) (q (q (w 0x12cc49987ff19b1 0x28dc79a8bcf1dcb 0x3b7c46883a9066a 0x3b643d38a7318aa) (w 0xe2402383f304ca 0x29e43948ea50d82 0x28da132ca6b02ae 0x21a41d88bb71796)) (q (w 0x1e9c38a8aa70e26 0x1a144718b0707e6 0x1bb41c181d503d2 0xe0c76283f30f4e) (w 0x3cd47728a9e8713 0xea419a8a37144e 0x29cc62a8edf170e 0xe0c6cb87a70712)))) (q (q (q (w 0x197c394826507e6 0x55c3608a6b14f2 0x319c3b642659d4a 0x2d6457689050d1e) (w 0x197c3948aeb11c6 0x1ca44478da48713 0x1db429783b18cbe 0x24dc4138bf91212)) (q (w 0x2fe45e34715926a 0x223e0a1807e90d3 0x287a5e5c7a71d49 0x25c2e385c31752) (w 0x3cac6ed811e943f 0xfd41fb84c90b8e 0x287a1fbc7a707c6 0x48406a815d167a))) (q (q (w 0x2a9c2fe81ab0246 0x6fc54f4a1f8e26 0x24642548a2708f2 0x6a459e8013012e) (w 0x3c408f81211902 0x194c3c088d7146e 0x17ec55e83f505ce 0x1ca41c780470bee)) (q (w 0xfdc3dc859714f2 0xe3c0238265000a 0x29ac3608ea50fa2 0x165c50f81570b2e) (w 0x3a943e8838f008e 0x34720dfc1570d82 0x19dc46743f79a26 0xf8c55e82e70f02))))) (q (q (q (q (w 0xb140e482288f03 0xa941248d31143f 0xe2463c81d50c22 0x1ca402385970e2a) (w 0x9221c4c0050dde 0xe224e1c8271386 0x17ec55e83f505ce 0x29ac3608ea5071e)) (q (w 0x55c53c81bf14e6 0x12a446588fa8713 0x17042598dd519b2 0x165c38a8c790c22) (w 0x1b0475287d1008e 0x29cc3778a6b0e52 0x140ab8a79037e 0xb4c4e143898712))) (q (q (w 0x1fb45a0893503ee 0xec2465c6ef1eb6 0x336447d882717f2 0x1e942e084b31baa) (w 0x232c30885970712 0x29e439481bf14e6 0x11c1c787d114d6 0x6fe75281570d82)) (q (w 0x375404b851f0dc5 0xec63e88ea48713 0x3f424d85bb0165 0x202c4bb48cb8622) (w 0xd8c54f89351182 0x235a4bbc2f50182 0x289c465c7b91196 0x1e043298a3712ee)))) (q (q (q (w 0x17f407083f505ce 0x1b042e585fb157a 0x1ca41328a151d4a 0x14535815714f2) (w 0x25de0df89eb148e 0x35344e98885112d 0x2a7c49a89331016 0x235c513809906c6)) (q (w 0x27344cd87b91196 0x28dc32982f50b96 0x1e041fa82e701c2 0x17ec55e85fd12ee) (w 0x99450a8ea50d82 0x55c53c87290cbe 0x27ac523800514d6 0x129478b40e1837e))) (q (q (w 0x132469c85c7092e 0x147528bcb07ea 0x125c0318eb2892f 0x3860708ea5191e) (w 0x125e57588970d05 0x323c75984c91e55 0x1407085f70aea 0x4ec34d40e19d4a)) (q (w 0x1db43218b14894b 0x344c4868905117a 0x2a5a34dc2f507ee 0x3b8c46b82a70366) (w 0x170c26781350272 0x184430b86190b82 0x6ce4e6899b12d2 0x6ca24bc65f092d)))))) (q (q (q (q (q (w 0x2c1c3d686111a9e 0x151c2a4849711c6 0x266c2528a370d36 0x1bb4394865f139a) (w 0x31d42e141b38292 0x15c42518cfb0e2a 0x291c394858900a2 0x17f44db81b3094b)) (q (w 0x298407086ed154e 0x99450a8ea50762 0x55c53c81bf13d6 0xbe445540e194d6) (w 0x1ebc1378b6705ee 0x22f45838aed121a 0x25a43ee855d08d2 0x1ca432f89cd1336))) (q (q (w 0x6ce53986ef14d6 0x2b6c23e88bb11f5 0xa946c98253113e 0x266c4b481d503b6) (w 0x151c5398a6b0e52 0x2a6415b839e8d37 0x23dc3d7826f16ce 0x238c5628b0715da)) (q (w 0x18640d9869b0d0a 0x197c4e689690c2e 0x29cc3778a6b0e52 0x6d469e8b148367) (w 0xb6441388c110be 0x31e45a089350556 0x3040d986ef0fda 0x291c1fa827d05ce)))) (q (q (q (w 0x172c2fb85fb157a 0x29ac4cd89690456 0x365444e41b394e6 0x1ebc3b681db056e) (w 0x2414575894d16ce 0x209c4608bf9126e 0x336447d88fd0ffe 0x25a430885c10966)) (q (w 0x1bbc39489cd1336 0x3654430426f94c2 0x23044a681b505b2 0x2d0449a82ab104e) (w 0x25a413787ed18f2 0x298437789cd1336 0x29840d981b5894a 0x3a94360822b0fa2))) (q (q (w 0x27ac1328a1514d6 0x38453986ef037e 0x218a0d9c15714f2 0x6d2137c88b115a) (w 0x1bbc0d983b10f4a 0x28544f580e114e6 0x9940df8a6b14f2 0x3a940ab86c10456)) (q (w 0x55e05e889681c3 0x1cb463082ab0edd 0x2a020d9c8f31212 0x3c401d40e181c2) (w 0x6fe20c8d74836b 0x74a132c0611059 0x1f20e9c67709a2 0x126a155c42b0e32))))) (q (q (q (q (w 0x2f6a1cfc633032a 0x29d21d8ccb3002e 0x16ec23b44a58db6 0x1a6e3e380e088ef) (w 0x249a36dc4cf1d45 0x3aec2ba47159a0e 0x3aea3eec5c30f03 0x20b62e185750322)) (q (w 0x1ea42fc4f10b91 0x33d2442c42d05d6 0x13fc2e0489d966e 0x10841cf8dd89157) (w 0x22ee1738442873f 0x3a1a465c1910f75 0x381459b49778992 0xe0c5d649c394d2))) (q (q (w 0xe0c0f4833c93a7 0x62c0ca8120957b 0x2cde267895e8317 0x1a3c23c85891e35) (w 0x2f2e20f87ba975b 0x126a5e7c4cf1229 0x333a1cfcc6b073e 0x13c42e14bdb8cce)) (q (w 0x30e60568c390b92 0x1d8a633c5291c1d 0xea263ac0830102 0x139c6b24ccf83da) (w 0x1ee401d849a89cf 0x341e07d8dd899eb 0x15b267ac49b19ea 0x5142e44cd199a2)))) (q (q (q (w 0x516041801b0996 0x141412c826f05b1 0x344e29284d484df 0xe8c3f18859100d) (w 0x1eec46b83ff0132 0x266c4b486790cee 0x2cdc1cf4d1d8d86 0x20cc2258d1d12ee)) (q (w 0x24a432f80e10366 0x76c17a89211102 0x249c4138b49142a 0x29e438085cb0f36) (w 0x2cde53f8a6b0d36 0x2cb63c78b2d0f75 0x38fc2688f2f0669 0xe0c596897712be))) (q (q (w 0x209c5a481d5166e 0x172c3cd8bdd124e 0x28dc3608a6b01c2 0x1a6c53c8a7f0e02) (w 0x257c552839e92bf 0x108c771439f81c2 0x1efc1cf495f8842 0x30c0ab439f81c2)) (q (w 0x2b6c143826e82af 0x209c47e8b4917b6 0x2de427089271252 0x1dbc3b68a7f1df2) (w 0x29e453987210dde 0x108c0c3844284df 0xe0c1e4833d1d76 0x2d2473b8c8d03aa))))))) (q (q (q (q (q (q (w 0x23ec47e88271252 0x170c2e084b315ae 0x1dbc169826f0b96 0x8ac2d38647120a) (w 0x29cc3778721146e 0x29ac137ca7f14f2 0x1b04070839f0f7e 0x2eb4070439f8d36)) (q (w 0x36540c1834892ef 0x291c2988a2706c6 0x298407180ff13d6 0x1f2424d80f512ee) (w 0x266c4b482f503b6 0x2304070865f139a 0xa1c3b68bf910ea 0x29ac49388271692))) (q (q (w 0x1e6c49489090ede 0x60e34d8a790e02 0x60c50a8cbd19e9 0x1c7c2e58bdd08c6) (w 0x3843ab87591dc6 0x1a6c53f8a37073e 0x170c0c7849a8307 0x1d5c3ac8ee30306)) (q (w 0x3843df80e1073e 0x9bc3df80e08307 0x1a6c07086c10306 0x1fcc2e4418394d6) (w 0xd8450a426f8b82 0x1a6e6d68d42873f 0x1e4466a86771cc5 0xdd465e8305038e)))) (q (q (q (w 0x1fce1008dec838f 0x28ea35cc6b90305 0x398c11349779d7e 0x11fc636849b197a) (w 0x28ee0c185950afa 0x126c596c0ff1ae1 0x2cde0c185950afa 0x29144ff81fb1449)) (q (w 0x29f44b289971392 0x1e470b41fb94e2 0x29945258a7707fa 0x11e459b81fb00ee) (w 0x28ec0c185950afa 0x1afc0c187d50d72 0x398c48e41fb8306 0x2cde3e2818294e3))) (q (q (w 0xdd434d41fb83f6 0x1a6c3f98a288d37 0x2d6443c868503aa 0x11e45b588ef11ea) (w 0x126c768857d01c6 0x60c5018a3b0b2a 0x2cdc54187291472 0x7ec32f86b914f6)) (q (w 0x216a0fdc1830d7e 0x2cfc0fb83ff1e16 0x16742b6449b95e6 0x31a422145ed8bda) (w 0xcac19685c9053a 0x315c74584d1119e 0x17b465e8f3f0cee 0x15cc068856d1c4e))))) (q (q (q (q (w 0x1ae40c1859f1a32 0x304c65e8f3e853b 0x11c438e82a30542 0x1ae414e800508ea) (w 0x17143908a76853b 0x25c23f84a88fe7 0x38fc5cf8f3f028a 0x346402485ed04ca)) (q (w 0x15cc068856d0bea 0x167c14e8717000a 0xe1c0fd81830d72 0x1fc76141fb8306) (w 0x1f140fd45ed807e 0xaf471341fb8306 0xaf65f6830b01a2 0x7ea5d6c6bf0305))) (q (q (w 0xec20fdc1830d7e 0xec603d807f00fa 0x1f540fd86b91d71 0x13fc38e41fb8306) (w 0x60c35f81fa97bb 0x29ec3948a8283f7 0x33d61658228991b 0xea68ec7d51d71)) (q (w 0x7ea69cc5851cc2 0x15b20fdc1830f8a 0xd9c4ee4d43800a 0x1afc51d49dd86c2) (w 0x1a6c5104a3b8306 0x34ec54f86bf03aa 0x249c4908827160e 0x1bc45208a5b178a)))) (q (q (q (w 0x299c2e287d514da 0x1ae45348a6f1476 0x1a6e0c181fb1462 0x60c048c6bf0121) (w 0x29bc0fd8a310d72 0x7ec34d8a0f03f6 0x3af4614469b966e 0x2a7c2548a2108fe)) (q (w 0x191c30089330a5e 0x1242e585f501a2 0x1468c856d0ae6 0x167c53385c50e2e) (w 0x60c34d8a31053a 0x1ae4534870114de 0xa765d681fb14da 0x60c14e8091141d))) (q (q (w 0x1ae40fd8a6f1462 0x2460c187cd166e 0xcda0c1c0fd19a9 0x7ee178878b1596) (w 0x37214ec3950f2d 0x2c3206ec0ab02ba 0xe4475c43958122 0x39fc532469b870e)) (q (w 0xe5235cca6314b6 0xe563e287d30d36 0xe5251dce431495 0x32419b43958faa) (w 0x15fc662857c94cf 0x23040fd4b378b2a 0x13cc38d4bad926a 0xe563e68394998b)))))) (q (q (q (q (w 0x1a426b2c09b0749 0x3722101c72d0406 0x13744454691871e 0x222e0428dfc8e5b) (w 0xa325dbc36f176d 0x19e4616428d89ba 0x312e1108c4a985b 0x6ba675c30519d5)) (q (w 0x19d45f141af8b26 0x2f8e17a8f1e8b27 0x1fca6bac0611bb9 0xb9c6ad47f38d1a) (w 0xaae3ac82aa9ab7 0x36ba6cac3731d81 0x18cc6554d9785ea 0x36962418e649957))) (q (q (w 0x80a6d6c56b1e75 0xc1c49842038cd6 0x24c60308e188cd7 0x1eda0e5c6750395) (w 0x5c00747b78eba 0x36be0c78ee0801f 0xb6a16fc30705bd 0x17dc66842db811a)) (q (w 0x60e188818299a3 0x14da2f6c0390bd9 0x19bc16a45378286 0x345668a8d6285ab) (w 0x37ea1f3c3e719d5 0x1da43f94ceb8622 0xfc61f889308fe7 0x60a3dbc42f0f6d)))) (q (q (q (w 0xc1432c41838032 0x24c63d48eb88cb3 0x2baa1cdc6f10735 0x1572382c70503c6) (w 0x25a6b1c0c30bbe 0x3ac65f44f989f2 0x22e45f881fa9b93 0x342a0fdc8bf1666)) (q (w 0x342e32f8bf185f6 0x1c625c0cb811451 0x1ec43d683ff0e3e 0x37b61da8bdc9bbb) (w 0xed45ee83bb0dcd 0x133c3ab8aa30b92 0x1baa551c63716a2 0xaac33b8dfb89a2))) (q (q (w 0x16a155c75904e2 0x1afc14e4dfd89a2 0x37f4442429d8b4a 0x50463d80810c72) (w 0xc540a18a1a8c73 0x10b431c42ab8556 0x286e1868be4910b 0x177c5f2c1a30c95)) (w 0x1c0b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1008898684031033397),(1,1144037462735388731),(2,129758010237125),(5,15089733908562725355524),(6,139101912670389),(7,76776087785532470439821470),(8,77077544251979210161438882),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,70428415481231484552388761),(20,120411020058774),(21,7969952814327376576658),(22,55617229322867031479206024),(23,16175161575),(24,136901412487222),(25,76776087785508279439130748),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,17716936713),(34,17717067785),(36,11275534473),(40,14765695172),(42,1531274456948449348),(43,15089778950057228369924),(44,13577312605487772573765),(45,67103463590368790980288686),(46,3449113),(47,230905831325756),(51,13691617436),(57,14942214005766452543494),(58,14056689230934203318292),(59,69827377897575),(60,3121511),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,139100771770522),(72,1049465171914481850),(73,1008894837821505688),(74,1080961229026295973),(75,1080987069898670284),(80,1270064574820999191),(83,127242468005662085500534803),(87,9777116656828877504516),(88,1062978719843958959),(98,10182981046451145187346),(109,819753549076562071),(110,116558635663509),(111,954862087519248530),(112,1144050660432199899),(116,4612100382032457539620),(117,3137917),(118,1252030385236402194),(121,927842140230459543),(128,819742003801809042),(133,15168102547),(135,871594416043363449824990142472),(148,15121510078609214046209153087049875460),(151,10404224894390134603803),(162,8191340770857976283292),(165,1342132618984276011),(167,15827743316089871400992),(168,1891580569482674205),(171,25692219556204164505796614),(172,130869614444426742494085140),(178,828761849185181853),(179,106389051217826614904086559),(185,139654687866992),(188,210015244001311),(189,1612349146650714147),(192,623991299749885082857206480954),(193,1035929081647267987),(197,7969853728537095381128),(201,122608030015637),(210,1297054836638056472),(214,999917877552496786),(215,123707340300436),(216,1342104578082299938),(217,1914091971288031279),(218,106663500783767),(221,1342104577746755623),(223,9408897943914518372533),(224,128451984121095870547787811),(227,9187537021075908370600),(229,130857387475107),(232,71939794188730202393526444),(233,1062978719441445059),(235,15503991006),(238,120960977551519),(242,1541591888941272553707278082113540),(247,94569275629730),(248,98967322140834),(249,98967590576290),(250,98967590600869),(253,1032497610029993780726429556818),(255,1612358492499599401),(257,1612350795918204963),(260,10846928735012546469922),(261,10847144907794660253730),(262,11363577187812560371741),(273,819750800968704162),(274,1035923583082487970),(275,9187293798107721253012),(276,1035927981531652258),(279,136904701313177),(285,752757008528485587979675664392),(291,56221729135165843711418514),(294,70126220762172394527023240),(298,855785096552505507),(306,986405429537317021),(307,918838790138970266),(311,999919527357005975),(314,38387453493361539474391072),(320,20771479618803674140389415926234136580),(322,1148521271623344298),(325,1657386792661942317),(326,1486240109874995269),(328,269893900405549592242462785540),(331,6678523090535762395284),(332,1067457577842262189),(334,16711491737),(341,1148547112294113455),(342,1720444884227596335),(343,886454532439454422123831173156),(346,1711436585461260333),(348,14899421334),(350,66196547819683041766613139),(352,8707723493685574607012),(355,6936818042713390014618),(362,500914421684394360923036200985188322295812),(364,1369121227842879528),(365,33852800861986789043453958),(366,1369155862660481064),(367,70729097265500169176367258),(368,571996610686834115616328450210),(373,9298158932676165722259),(375,136350716567589),(395,1711436585461309485),(399,102761830983068566870712357),(416,4686036005156035461182),(417,229253677752355),(418,8892389092256921264297),(421,1004406083547447455),(423,6752323574330410852500),(424,104575662488404121520398365),(436,130857656189159),(444,12550856857),(452,72544257098550713670836428),(458,1121522765952409786),(460,1711436585461309493),(461,948299853193923863182257569851),(463,1116991667460038697),(465,11585118262331840045098),(466,6369414459848786694579663816376346),(467,4612149942521025634345),(468,846777347407683748),(470,1121499673456427156),(471,918837140468826260),(472,4746633558828149357329325988479122),(473,209465354575908),(474,1135030266232471725),(485,208915598319661),(492,188185324230183448801647394820),(493,819742003801809045),(499,102816619602077),(502,38388006954238242833809493),(504,99517077889177),(506,16980213949),(507,38387453497865138430500917),(508,9408830389920308936850),(510,108208232837426736717086790),(512,77077655076579184211435710),(513,1121516718033969300),(519,1603350193397997645),(520,2535581006037317224051904484605958),(538,860287045637144723),(550,1711436583582261277),(552,179226771349575),(554,1711436584387567645),(562,23575750718061234219982854),(566,1459212463857246274),(571,67405768890801585246396594),(573,8670969632521041911954),(574,179225630400578),(585,8707854107422429339785),(586,14899880086),(587,7220805245081456353340006162628614),(588,4381525416582647063610353536655496),(589,616549454598763710638042472551),(594,9298212978621948969053),(602,1720444884228071486),(620,15503892503),(625,1085496718383702214),(627,195719647174733),(631,954862088324022309),(636,1080994217730908366),(644,1657386792527847503),(645,210015244394575),(648,1333096279584350225),(651,1040435979809603753),(653,37782916629923850497703956),(666,1513262256791076940),(667,623988883263422019092392083603),(673,136901748498596),(679,14955518880508028857597636092471934980),(684,762599174861357561160967536676),(712,136904298971334),(713,1071983718196240547),(738,1080992568865448047),(756,1947341606001797778061369811271684),(757,215509514117186),(758,594278926672793233117033021586),(759,999907981947846802),(760,1058452577207967890),(761,1071985918628880557),(768,4612194985665668808784),(769,123709890928812),(771,139103053717676),(774,209465488818270),(783,7748194934382456952470509958856710),(785,108314982973596),(786,1040455772025512107),(796,631425591033135778060893118623),(802,128656485163167),(803,15385584476995955048555),(807,1148547112495464623),(809,71335294173751263377039523),(811,70730683861140239514165410),(812,626461740473937834767331590290),(813,115461271264297046370148446),(817,1751954682080706564),(821,71637488735172821102379162),(822,1720444884227678255),(823,202317723713553),(829,106665178718262),(840,1044931881915941017),(845,628949711471168440363558322361),(848,140203236507831),(860,9372081028507381792864),(861,138554169589859),(866,4169446090902021226537),(867,623994322212008072021699067996),(868,2892123),(872,11476992165),(877,589330491430671611160809824443),(878,72241988714110318246510746),(879,131407344656581),(889,13577366650333440614441),(892,4686036005155968368732),(894,2292152470062705267505270049783812),(895,572019282264440900),(898,1603343596663513133),(900,14094366441079263076446),(906,1715931938080702534),(907,138554573168874),(908,1071985916682657955),(918,1486237360290619461),(921,8892393622247377756318),(923,960756323050346804231322861572),(928,16711999641),(943,1144046262788374758),(944,112161730027669),(947,628946084214071732561583390922),(949,1603343596931948585),(957,918833841732681881),(958,628946084140262211876436181086),(960,8117526766917455691931),(961,9372026984762365960366),(966,237501088940082),(969,9187464954137028182174),(970,462799306858620840592785710223284575977476),(976,4686036005156035477596),(986,314470019054511214022663528498),(987,1148544913539260591),(988,129207314710723),(1005,14351864145614343290884),(1006,67103500542409780936261790),(1007,14499438098204019703812),(1008,1769969080590188548),(1009,14647012050793696116740),(1010,14942159955973048942596),(1011,14794631044877875544068),(1012,15089787958356128956422),(1013,1711436584052023349),(1014,572015983461122086),(1015,3615976216347537866788),(1016,3514709),(1017,1144042955796766823),(1018,37782326334113491792052260),(1019,1144051206630735931),(1020,1896077572711030825),(1021,3252489),(1022,14315015698961427202052),(1023,3416427),(1024,14610163604140780027908),(1025,187473309876274),(1026,14942204997467551956996),(1027,1342130966160039973),(1028,14351918195407746891782),(1029,3449141),(1030,14610172612439680614406),(1031,986386185600532627),(1032,130869835760325128897200163),(1033,8892186430823445373088),(1034,12765570287955625025562),(1035,3252501),(1037,3186967),(1038,4612172441275964235802),(1039,14056842373115293614154),(1040,1117015867520688213),(1042,14020088499305101877301),(1043,3449189),(1044,3514649),(1045,3219739),(1046,67103500542409780936302778),(1048,233103042428978),(1049,231453774987314),(1050,235302065684530),(1051,1715924790651093072),(1052,986405428933107859),(1054,8892389116999288766630),(1055,3137883),(1056,68726657818669),(1057,193529079644177),(1058,213860246675522),(1059,3252519),(1061,14765695181),(1063,3449129),(1064,71939757146614470708412578),(1065,8080529691030267969683),(1066,3186987),(1067,3219755),(1069,1612350796187099174),(1071,999920628009640090),(1075,3416373),(1076,1896085269292834854),(1078,8560262136585549848729),(1079,3547445),(1080,3383607),(1082,3449143),(1084,3547447),(1085,11363464596172608577555),(1088,3383611),(1089,3416379),(1090,77078319217912082282799263),(1091,3383643),(1092,1612398075388420194),(1093,932356736383549611),(1094,1148547113099706558),(1095,8080606256072827879579),(1096,122610244935854),(1097,3416411),(1099,210470662604424519479910858758),(1100,3252549),(1102,14020606462196490149980),(1104,3252551),(1106,208915598680141),(1107,3219787),(1109,1067475172176011466),(1110,3318091),(1112,9298217479471321538707),(1116,229254751731762),(1117,7010609525906256240800),(1119,3416405),(1120,3449173),(1121,7748648061243099940566988172492855),(1122,1535781355110703154),(1124,100065961246871),(1125,1148548761762652315),(1127,5152326321881675633144492010799299),(1128,102816485245081),(1129,486442641329258546),(1130,15772041379),(1131,136352462291090),(1135,3514721),(1136,986391685037899923),(1138,229255422951460),(1139,15168135351),(1140,1085495069049110735),(1142,136904097571014),(1144,15532653962653879164969),(1145,3481959),(1147,3383659),(1148,7969822195093433688212),(1150,3481963),(1151,4827755765672994872631162500858019),(1152,67103463594868542048526515),(1156,3481969),(1157,8892375605648234561704),(1158,227055728476210),(1159,8892375605650046607528),(1160,517250301749800934404749589343792422502404),(1161,178126521458757),(1162,1071985919098699949),(1163,1058466322244468931),(1164,100617059377302),(1165,136904701550776),(1166,6789217068525479542932),(1167,959367887847751827),(1169,15532644931812305838116),(1170,118761551593629),(1175,3137905),(1176,623994323835519718789228068991),(1181,8302007703607811686536),(1182,855786745484386458),(1183,8744603470484557111450),(1184,1121523865061089461),(1185,210564866080828),(1186,209464213651524),(1187,990912328102273181),(1188,12544222869319833788441),(1189,7859159753297432559769),(1190,195720250826797),(1191,123709823819924),(1192,120960977592474),(1193,122060287893654),(1195,581901641568073349944506171554),(1196,4612172461069388365874),(1197,1724175665335251888982071854546948),(1199,140204377227455),(1201,8781690634857503539346),(1203,16712007833),(1205,1062978720179380399),(1207,1004406083547381919),(1209,855784545857093782),(1210,144292685089085652270550895188233391587332),(1211,9372026955617991974970),(1212,38387564232380472663433271),(1213,1387139475112747028),(1214,127006143865001),(1215,15503630499),(1216,52178243255081260602010120081843200026),(1217,1720444883153936415),(1218,106394881037526130674597920),(1219,855786745685754026),(1220,139101241360530),(1224,1121495824964288660),(1226,15772082339),(1228,76171182144862936817508547),(1230,1139515171880190122),(1232,1711436585125978189),(1234,104465954168979),(1236,14094897809208430526543),(1239,63477654977974575030106340879084773458),(1241,927841590474686518),(1243,139104127639741),(1244,120960574849172),(1245,7018411948854286449054533474811925),(1249,940910601038997837015751303270),(1251,195726291075170),(1253,819753550150434983),(1255,1720571878760570927),(1257,918833841732657300),(1259,1711436585125765173),(1262,819738698890780713),(1263,14021128846211247677481),(1264,115463853326510728799469599),(1265,824258248886730900),(1272,1630372891680661546),(1275,188186834760201105790816354310),(1285,76170591758970140204040388),(1288,1121523315305283753),(1293,9187320822454331687062),(1294,13208364209366475989071),(1295,126456052408487),(1302,66499000662538279307149458),(1303,70427898873302284353347732),(1305,13577366650333441122352),(1309,9372081028506172842068),(1318,1008926177526521949),(1331,6936804533563976523923),(1336,58639691468378040452792471),(1346,972894630655205529),(1347,6789217068525546659988),(1348,8560329690579088072873),(1349,118760544854169),(1350,1071986469458452675),(1351,3121509),(1352,196271215050844),(1353,14462598659850004201478),(1354,8670825501388973662362),(1355,1582191371073917402547305542893572),(1356,2089298664070889265111775794298884),(1357,8338914723447854104771),(1358,8781695141206178521257),(1359,1720444884026351671),(1360,104466155479194),(1361,5172638443255195945284219491180731),(1362,1148547112361484495),(1363,139104127639708),(1364,1531292598890307604),(1365,1148547113099509926),(1366,5152326321881675633144492078096586),(1367,1062978719374139562),(1368,1711436583985127484),(1369,188181697009966716149051817988),(1370,14499483139698522718212),(1371,1582216129875072045039775274549252),(1372,13288808598),(1373,8781708649255677542556),(1374,846776247090700436),(1375,15772475570),(1376,5152326320066331323638861588832314),(1377,93695551328666912121307177),(1378,3481957),(1379,999920078253678739),(1380,66499000599488435621978266),(1381,1531305793096949842),(1382,999919528095088794),(1383,103366643867802),(1384,1067474072664383642),(1385,131404995747998),(1386,3121515),(1387,1630371791967707210),(1388,1085496718316355754),(1389,1630365194897940522),(1390,70730351788226115544768659),(1391,1148549312122773662),(1392,2711877),(1393,1139513522209980564),(1394,136904097570966),(1395,113262516822174),(1396,9335110951675620638893),(1397,195720318345252),(1398,3383655),(1399,11363757331797856657444),(1400,871611341558262916287430230048),(1401,1121496924677259414),(1402,14295810198),(1403,127008760996006),(1404,1878054926387961875),(1405,15503892630),(1406,1058466322647048375),(1407,1035932928931324066),(1408,195719982514212),(1409,1711436584387829820),(1410,140202431004822),(1411,3383679),(1412,32644797429120939409686569),(1413,136903694655657),(1414,16712007864),(1415,2039977),(1416,227806659927695040259314450457),(1417,2924885),(1418,12544200348022960726041),(1419,1058467972921188506),(1420,1148548761762881719),(1421,104465887043734),(1422,14496292887),(1423,4058747612061388652585),(1424,136904768422041),(1425,140200283381914),(1426,16711614633),(1427,38388006895682099480059957),(1428,136904768684201),(1429,136904768659625),(1430,109413689368727),(1431,7047484998006233948323),(1432,136904768659640),(1433,3416445),(1434,1531292599292960773),(1435,136904097325218),(1436,14497112214),(1437,990910679573176515),(1438,129207314800794),(1439,1121500773102297238),(1440,4685981960860928294960),(1441,102816686727318),(1442,1139515171880214682),(1443,14094393464882962882622),(1444,1603350194404778020),(1445,102816686727321),(1446,855787295844245658),(1447,210015244378174),(1448,1148547112294277310),(1449,120960776315085),(1450,127008492945558),(1451,855785096552456355),(1452,3416421),(1453,990910679572783257),(1454,224306748088391),(1455,1724931989905834016),(1456,140203236434094),(1457,130857454854370),(1458,2924841),(1459,1612358493171146790),(1460,196819494158374),(1461,196819964190790),(1462,1612358493171146822),(1463,3121493),(1464,3121461),(1465,140200014946454),(1466,9187518994583777738888),(1467,38387564223372725196677199),(1468,1711436585461702748),(1469,3137899),(1470,1720444883556876367),(1471,123709555335318),(1472,9298239977124264730678),(1473,71939794188723605458084010),(1474,11585118262331840045082),(1475,102816686710948),(1476,7010609525906390458528),(1477,1720444883825385534),(1478,193137688850243785514731831302),(1479,70124486727690471777525896),(1480,227065191194718),(1481,495455339551440964),(1482,1117021365884412015),(1483,8781695141208057561246),(1484,1139511872942653588),(1485,15237924896088834007138),(1486,1085495069048692899),(1487,103366442524835),(1488,1071984270166769859),(1489,855784546461098150),(1490,1040435979809480854),(1491,8523395668385687912600),(1492,14228742341),(1493,470968576149796767899684002923542193684484),(1494,115761584032634301682720819),(1495,102266259726501),(1496,208915598762076),(1497,1071983720075411625),(1498,554663938795101348440042545288),(1499,139100503318676),(1500,115461271048122061541998702),(1501,38387453335714659312222246),(1502,208915598762044),(1503,873802793664045225),(1504,38386863039904300606570518),(1505,1040455772025438319),(1506,1711436585126076501),(1507,1612358492768493606),(1508,1121499673590669476),(1509,140203706269879),(1510,11437260581316170539030),(1511,8781708649257691111597),(1512,231454446207012),(1513,1612358492768493638),(1514,486442641329111076),(1515,210563725279268),(1516,1053968769662468258),(1517,13355951675504417628234),(1518,1135039063399309484),(1519,4685896365526550503446),(1520,1044962120432017571),(1521,11585118260682169860122),(1522,12986944728738600034329),(1523,1720444884228071518),(1524,11946778787),(1525,117111008805010),(1526,990909029164687507),(1527,8006846293677092020370),(1528,4685914399168258334775),(1529,7969952820925654655112),(1530,1612349146650828835),(1531,972878135564640392),(1532,3449191),(1533,3137895),(1534,995399983804268701),(1535,13208364209366475661353),(1536,93090424309049696622772249),(1537,1603340847884443689),(1538,136904701509768),(1539,9408681751339450286230),(1540,878300893853974677),(1541,1711436583582212125),(1542,1720444884228038750),(1543,1032507282617020698194937790500),(1544,117111277412505),(1545,959370086870974611),(1546,855787295844262058),(1547,12765845008632473411666),(1548,1071985917487964323),(1549,1612350796187099206),(1550,15168102581),(1551,197370726719580),(1552,3121505),(1553,4300326452619072284963998948040850),(1554,132507057873052),(1555,15168086163),(1556,118760276246674),(1557,8781695141208057520291),(1558,8892402629444485013660),(1559,4685981958111276711986),(1560,7969952820926124441736),(1561,837767947586076827),(1562,71032767728592055201939643),(1563,1657393389933281360),(1564,8634076146023695310995),(1565,7859159753297432559763),(1566,15503966421),(1567,11363464597822077575204),(1568,140203706269883),(1569,113261375971486),(1570,128656686538949),(1571,15705358435),(1572,122059079803039),(1573,1040440927611838622),(1574,136903963353236),(1575,23891640325),(1576,5111756551216446610158013136617644),(1577,103916131205286),(1578,131957302050973),(1579,15772180658),(1580,11585127268431583174682),(1581,8523251547150365376681),(1582,8781695141208057569449),(1583,4612194985665668710460),(1584,196819964190758),(1585,1080980467190964308),(1586,8670987641972017627331),(1587,9408915959963302092986),(1588,123156108107928),(1589,140203706245310),(1590,122060287680691),(1591,14497136735),(1592,14228463700),(1593,855787295844245674),(1594,1080995317913796767),(1595,1058450378654703779),(1596,1720444883825385566),(1597,1058450378587398298),(1598,1711436585126076507),(1599,15168086179),(1600,116560313409685),(1601,855786745484361789),(1602,14020088508102268952667),(1603,1458275),(1604,4686036006805235810396),(1605,195720318345284),(1606,9372081028500267327591),(1607,139104060407995),(1608,111232391533909935881830440),(1609,1085494518957334697),(1610,1071985919434211494),(1611,14647124667723489001476),(1612,1720444883153903647),(1613,136903963353284),(1614,106665380077737),(1615,1711436584387518493),(1616,1878060973500547109),(1617,7600887321317233541270),(1618,8781713157805590569165),(1619,112162871140533),(1620,918837140670292132),(1621,1148538315060330682),(1622,13355991186),(1623,1071983720075485350),(1624,7969925797678622998664),(1625,7600896323567142273179),(1626,71032583247640517277892755),(1627,7969822195093433688214),(1628,1071983718196175011),(1629,8633891473697612832933),(1630,15772065955),(1631,1720444882952609847),(1632,131957099831405),(1633,195720318378052),(1634,1080994218401947820),(1635,6936804533563976687785),(1636,1603407919570575428),(1637,13135225823437870047300),(1638,1603350194001715241),(1639,846777347407716521),(1640,9335038906726570426523),(1641,954870333856481429),(1642,69520023853916902279889046),(1643,1085498367583994054),(1644,1630365194897940554),(1645,1144052860462170342),(1646,1139515171880214698),(1647,1607853793696243765),(1648,569483248557709473859642834972),(1649,1008928922883293336),(1650,9371954915616207380573),(1651,9297996782744386895935),(1652,959367887847833757),(1653,104465886920851),(1654,107605761446326966176481300),(1655,1044957723593662600),(1656,77076880191714403380699289),(1657,1117015867520950365),(1658,1035932929870848162),(1659,11437260581316170539046),(1660,990910679572979865),(1661,98966449619093),(1662,15168135349),(1663,104465887043750),(1664,15385413319322950934635),(1665,14020088508102268952661),(1666,1531274456545771597),(1667,113261375840403),(1668,210563054059570),(1669,4685936917166395187255),(1670,69520245219352135603650710),(1671,1711436585126027349),(1672,37726237701609613682603340368872850858710633857028),(1673,1076488967493869762),(1674,4259959620605676836568078430263458231425744900),(1675,1703910586891928834940339568640004),(1676,117111143178393),(1677,21103076649220553042591711637287256068),(1678,628949711471168440361008136360),(1679,824258248618221716),(1680,102762273745468080341295129),(1681,15121652085187000624538223610226065412),(1682,13208440772759499759657),(1683,563012082405703748),(1684,855785096552530073),(1685,76775349875234927596486869),(1686,1765472632016846924),(1687,1878054926790713394),(1688,122060287697049),(1689,122060086370457),(1690,1032507282617020698194937790505),(1691,14020507397294648033377),(1692,999907981948018850),(1693,195721459228708),(1694,14351949740946371952644),(1695,1139539913039503549),(1696,12986944728738600050713),(1697,8707912662465063354581),(1698,208915598368813),(1699,1612398076529352807),(1700,14093884491596093153335),(1701,1603328202158407701),(1702,126034132639500296744484900),(1703,1058467972988494019),(1704,1720444884227645487),(1705,14093884491596361588791),(1706,196819494387719),(1707,128657827389637),(1708,1603340845535633449),(1709,815246651652620424),(1710,1657386792662081613),(1711,1071983720075387046),(1712,70124486750212318741995656),(1713,12544222866021097578525),(1714,52178243255081260601996605983754985491),(1715,11363577187812761837597),(1716,1071986469458256035),(1717,1896074272699867186),(1718,106389641527148872808898592),(1719,117269973957713831009583108),(1720,109413689368734),(1721,10920724722354997215240),(1722,1049459123996237981),(1723,1121500773102297254),(1724,8781690634857772146863),(1725,16644915299),(1726,1333096278779002897),(1727,1148518522240180390),(1728,15503401110),(1729,1747458233507364940),(1730,15503646873),(1731,1144020970262388862),(1732,125736254805352517990801458),(1733,11437233557519181594646),(1734,102266125508775),(1735,31057991495132781406228438453275766704082016845828),(1736,64079857656643871671869592),(1737,14499523693536048365572),(1738,986407077932343449),(1739,4612172439626495467540),(1740,132507124949218),(1741,9372026982009962094644),(1742,11437553315291949621270),(1743,954862087989067925),(1744,2974053),(1745,8781713157805590405283),(1746,1040448625804075144),(1747,71335294344902343807885467),(1748,108504708255088173711245348),(1749,1720444883556900943),(1750,8634062631925674623125),(1751,534846318811117921241675260040),(1752,810737553594581141),(1753,100617462005913),(1754,12987079853770187432016),(1755,11437553315291949621286),(1756,1603350193733214249),(1757,1139540462862434485),(1758,8781690634858308944030),(1759,7969822195093232361620),(1760,122060287697055),(1761,13208440770558865891363),(1762,131405465313438),(1763,8892159402627806052505),(1764,1715941283325239351),(1765,574474002033287802400930152614),(1766,8560262144282265665672),(1767,115461271246282647860666462),(1768,7010591510958326538409),(1769,9298167941526634266821),(1770,131956429430987),(1771,76171182081805395611517137),(1772,113261375897751),(1773,102265051635863),(1774,14094370921041806483550),(1775,8191340768108593004690),(1776,1053963822665654466),(1777,4612172466017526259780),(1778,563008783803654212),(1779,13356212885382383886434),(1780,855784546461147305),(1781,8855247873140889280564),(1782,9298240007367345021140),(1783,1873567271356948535),(1784,846779545692692634),(1785,106663500832919),(1786,14899937487),(1787,117111143178387),(1788,1148544913472209071),(1789,8781708649257691013290),(1790,71032583243129772234465454),(1791,119860459299015),(1792,10182981076687983411221),(1793,71939794188730202729169068),(1794,12986944728738130272281),(1795,986405430141468826),(1796,210563859537958),(1797,4685968447312394436646),(1798,1076460377775333538),(1800,999907981142507666),(1801,9335124487216131555484),(1802,9187518994583777738920),(1803,1711436585058967637),(1805,1067454278904684692),(1806,130306423758996),(1807,8744603467186022228116),(1808,136354945851538),(1809,103915929772194),(1810,117111142949012),(1811,121510733455532),(1812,8781695141206715383966),(1813,1148545463832141990),(1814,132506654990502),(1815,13208364209366475874383),(1816,145655974592827369775372087065332959723524),(1817,139101912670395),(1818,13691756731),(1819,539799590273130441112164728978),(1820,6936804533563976655011),(1821,136903493345449),(1822,8670969634171584471212),(1823,13691756725),(1824,8523224525002509721750),(1826,8560244127685068505224),(1827,8781695141208057634974),(1828,1878069771338784859),(1829,127008827957394),(1830,855784546662473897),(1831,1148547112495603902),(1832,8523395661787611512982),(1833,860287595661549730),(1834,6936804533563641110676),(1835,1040440927007817886),(1836,7342702750563246543845719276347490),(1837,1085498917339250839),(1838,1076489519061254295),(1839,113262516953269),(1841,106663500767381),(1843,127008828219543),(1844,127008828465335),(1845,6789190041979644567688),(1846,1040432131183288470),(1847,72241878051680066983215262),(1848,127006948999314),(1849,14295670937),(1850,14899912911),(1851,114857251139427585899315380),(1852,120960574726297),(1853,122059079540883),(1854,1022418282630906004),(1856,1053963273782206618),(1857,8892371076208338976904),(1858,842270998262964375),(1860,842271547012087957),(1862,9298276034515498934340),(1863,524943402849046212464709173394),(1864,563003836001329229),(1865,94909827262577441050689562),(1866,15503605923),(1867,8707709974640019710116),(1868,71637009259452786955165844),(1869,76776087758510867172016166),(1870,76775645036653097337471014),(1871,5152301546758361939615233331830842),(1872,38387453520383135225143337),(1875,589329282504779927391449628818),(1876,959370086871089305),(1877,136351656140851),(1878,7158192485145163088018),(1879,846777347407757476),(1880,112162468438180),(1882,1612349146919657510),(1883,534854176828936405283429826696),(1884,628949711139082007739427618984),(1886,7859231810341714550933),(1890,76473229051252265683689636),(1891,1148531167496462499),(1892,9372063014105919160488),(1893,1062978719843868847),(1894,1135006073419169829),(1895,927846539149467806),(1896,138554573144173),(1897,117110539198617),(1898,120960977461407),(1899,118760276402355),(1901,8707921672961711890605),(1902,1711499815500619836),(1905,136353267695774),(1911,228706942173246),(1912,67103352806306161915838615),(1913,8228234263953935810718),(1914,113811936993429),(1917,1053953926456688786),(1918,8117553799512148492474),(1919,628946084140266739667870007454),(1920,1121518366294982811),(1921,114856808354504021608505404),(1924,70730351792736861527957666),(1930,42207857228854686786719680753169031342),(1934,106663500800151),(1936,8523251547150365376687),(1938,124259311042747),(1940,8855274923878597517424),(1941,990912328102264981),(1942,8670942601027673055410),(1944,8781713157804248031390),(1945,972886384183623829),(1946,8117553791813754970268),(1947,15385080012813586153514),(1948,9298240000219713241181),(1951,76776087785532469634416786),(1952,628946084140266739667064602770),(1954,14057499976735543779422),(1956,8523323606392395554974),(1958,15503679651),(1959,15168135315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475392 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9da707c30d06a9 0x19ec6034e19927a 0x310c00b8dd91366 0x2c478a8dd28cf7) (w 0x233e2688aad119e 0x26ce38e8bdd15a1 0x18e251dca3b1481 0x18e615580151d8e)) (q (w 0x1f8a3d9c5c50f65 0x133c2e34aad85fe 0x301e1ff8e0a95a3 0x2c5265dccbb0da1) (w 0x1d43cf48039006 0xec01e835880eb 0x398657383589c87 0x7d24d9c2a31365))) (q (q (w 0x23242e441f5853e 0x39962be857f08ba 0x374618684251ba1 0x39fe31886351de5) (w 0x3a1e256845b1b99 0x18d42bc8c431435 0x37842e14a1b8c62 0x3a2e4648de18b92)) (q (w 0x3ada751cae7167d 0x365407b83810306 0x3a8e7518af29b2b 0x2c846ca849d0b01) (w 0x12762ca80f70702 0x25a4e1c9c314d9 0x2c8625784ad09ea 0x15fc73284831d15)))) (q (q (q (w 0x374450d4d958afa 0xdfc6e88e7f06fe 0x235618988d49437 0x1602732c0ff1bb1) (w 0xb1c1e24e7f81e2 0xb9410a824e858f 0xe047308d2885cb 0x1f4c3af4e6181ee)) (q (w 0x13dc27d852d122e 0x170409d87cd0c1e 0x3ab426584890b92 0x286c6e88b571886) (w 0x3fc20989a51c1e 0x20da265c37b1686 0x14bc74d8f030bba 0x165459b84a90c22))) (q (q (w 0xf243e986b91476 0x116c22f82c5077e 0x734721822518ae 0x383c0fb89a511ce) (w 0xc341bd8d290092 0x132e20984cb0f9a 0x16c13b84f104cd 0x20c040814100f6)) (q (w 0x20de1b18c0080b7 0x18c445884150025 0x105429b49178c6a 0x23540d68e631162) (w 0x15f42bf848308fe 0xfb45604a1b8b2a 0x1ae4376871f0302 0xc1c37584631476))))) (q (q (q (q (w 0x13443dc82710162 0x30a44488c570cee 0x1654265839711aa 0x2c3c50d89170c22) (w 0x17ba058c7d30f9a 0x271455b4181807e 0x15f22f7c9611326 0x73447f48918b32)) (q (w 0xc4c1df8791087e 0x1d7c79f841504da 0x120c23f8c391bb2 0x15f42bf87d301ea) (w 0x1f3405884cb1b2a 0x10f4163443f8b2a 0x28a41008e9a887b 0x1e6a3afca6d1406))) (q (q (w 0x1fcc47848ff9e8a 0x29bc5028a2b124e 0x1d7c2ee88ff0f36 0x311c768877d8efa) (w 0x132c3e98a3b0d72 0x184405887cd161e 0x18438e40b1887e 0x37b479a843f80c6)) (q (w 0x19dc265c4d1119e 0x269412a8f3f18ae 0xc9a467c00f0836 0x37ac50b48f18182) (w 0x3cfa48bca0f1432 0x132e3c7830b0996 0x28a46468ce71d41 0x25865368a831406)))) (q (q (q (w 0x2fd4349873d08f9 0x1ff444f8d3d040a 0x355442184e9156a 0x2fe446f8b350ac6) (w 0x24d449c85471182 0x17746e78b8117e2 0x1e6c4bb83d307a2 0x24cc59989c30f3e)) (q (w 0x28ec35c85dd1b9e 0x29f460f83fc89d3 0x2d4799847909d2 0x315c3c8891d0cba) (w 0x258465e85dd0996 0x1a6c59288cf1d72 0x16543e98a3b0d72 0x18d431886110f9a))) (q (q (w 0x28b21fec0b1072a 0x375404b84f700c6 0x95479f847f0952 0x12740c1841b0092) (w 0x2c943cb80050efa 0x1ae476887170d36 0x311c3e68a3b001e 0x18441fe85950fa6)) (q (w 0x2c41ca86350c62 0x20c6fe400f8f8a 0x31ec03d40b18102 0x2c6058814105d6) (w 0x60e5158b811441 0xe564f2807713d1 0x1f21fec31510a5 0x127616388e10626)))))) (q (q (q (q (q (w 0x27b2265c6670d99 0x1f540074395872a 0x13a61bf8dd0801f 0x1a6e35285290d4d) (w 0x1df629285210d45 0x210e3538dc50d45 0xfc01c8dd50955 0x214e56385c11e12)) (q (w 0x3852467c7231485 0x1704784803f1baa 0x19c433a8673158e 0x39bc7534961801e) (w 0x1a8c16687649327 0xfc4c949c38d4e 0x2c44b58017002a 0xe45ba499385d6))) (q (q (w 0x19d46e98dd7007e 0x39c478040398ce6 0x27163c888e70626 0x286e33986750301) (w 0x25ac00b80150301 0x2ff2516c2eb0162 0x1184278860f0cae 0x195e1da8f411ce2)) (q (w 0x19c44b086b510a5 0x1ad600786730cea 0x2a6a01cc039001d 0x1c640c0448b8916) (w 0x37b42e08d4f0daa 0x214e175800f145a 0x374c32b89c50b85 0x1f34175803910a6)))) (q (q (q (w 0x195e0078f4d001e 0x16142cc88e70201 0x195c041848f0afa 0x3c3e682eb0072) (w 0x258c09d8b168caf 0xbac4c98743184a 0x210c22e803e90a7 0x25862e085c30282)) (q (w 0xf601e803f0d4d 0xed402d84811085 0x1ab4429803d12c2 0x3d343e582eb001e) (w 0x1f2c1758a1b11d2 0xbae00786570d5a 0x195e3658b7b0f5d 0x214e39186ef0cc2))) (q (q (w 0x1a924b0c2cf0ec9 0x258e4218ae715a6 0x3b2c0b585370301 0x13c42688ded0c1e) (w 0x1f3417585c90b86 0x353c6f68aae8a6f 0x14dc0a183bb0302 0x105477f87cd05d6)) (q (w 0x14de175800f082e 0xbac29b84171d9d 0x217e42f8adc8a6f 0x19c401c86b50286) (w 0xe600787cd0a6e 0x3d3c3c8890100fd 0x164a29bc2eb0072 0x3a35ac5250a42))))) (q (q (q (q (w 0x14de29b83131d2a 0x183c13b816d11c1 0x13c43e683b511c3 0x1fc0a18ac70b92) (w 0x14dc33986750ce2 0xe60078039010a 0x3c356841712c5 0x1ab4474803905d6)) (q (w 0x2b1a175c00f0072 0x238229bc14310be 0x17241da80850982 0x286c0a18ac70a6e) (w 0x1f2c17586750ce2 0xe63ea800f0072 0xbae13587110dc9 0x291242fc1411bc1))) (q (q (w 0xb2435248cf919e 0xafc35248e1858a 0x38641e342c38586 0x240673888428d4b) (w 0x16fc26889b30939 0x25ac3aa82710dd6 0x149c29586a2893b 0x23841fe890092d7)) (q (w 0xe44b589631dfe 0x124c1274901801e 0x38d438b81f50722 0xf1c1df85bb0b7e) (w 0x24041898f49043a 0x2384161884319fa 0xe44b589631dfe 0x1f3400786b3001e)))) (q (q (q (w 0x30a424e801483eb 0x210c24685771162 0x1f34359896b12c6 0x18d4007803903ea) (w 0x250c3d641f58072 0x25ac2438842843b 0x3c0fa86ad0072 0xb0e5ce801483eb)) (q (w 0x20403d83150d49 0xe431a81f48927 0xb241fe807c83eb 0xb141fe449d8f06) (w 0x127471486a900fa 0x2b9c4b086a887fb 0x10f43cb43fd87fa 0xfc2bb8e570286))) (q (q (w 0x1e3c01c863107fa 0x7d433886750ce6 0x1f4c00786b3001e 0x5040cc8492807f) (w 0x19cc33a8671007e 0xe6007803903ea 0x8ba01fc42b1bf1 0x1f1401c41f5871a)) (q (w 0x17040b081448073 0x308c48e41458b92 0x12344488ba687fb 0x10f6359800e8857) (w 0x124e3be845d1085 0x1e5a24ec75518b9 0x168c1c68a85000a 0x33e406b838d1d32))))))) (q (q (q (q (q (q (w 0x1c8462f438d8b46 0x172433b888e8aef 0x18dc3ab84cf0db6 0x16fe4138b488b77) (w 0xf1231bc6730f21 0xc1c1d783e5052a 0x37840318dda875f 0x29fa1f2c26f09aa)) (q (w 0xfe236dca730dee 0x5a1fcc77d0cea 0x37e2245c6730916 0x19d403d47838842) (w 0x8fc152488f8ce6 0x36f211fc2e70886 0x389c5e787830846 0x22463a8888d0ce2))) (q (q (w 0xa12458c13f1bc1 0x232a142c30d18a6 0x1f1c53c48cb98ea 0x1d6421087ba9203) (w 0x133c60c85ba9287 0x108c63545bb8eae 0x3445d7829692c3 0x51403f86e710a2)) (q (w 0x5166b48085099e 0x15d214bc8851dc5 0x264e4e3856d17de 0x26ce06585a10add) (w 0x271636080490955 0x387a4e3c48108c1 0x1cb2006cdbb001a 0x1bf250dc91315c2)))) (q (q (q (w 0x30cc00646fd8342 0x366dd8c550e36 0x28d2516c2d31465 0x2a1653d8a13079e) (w 0x2a6e3658ad51db9 0x111c23688451129 0x2b0656a8ad6888f 0x17242e584b316f2)) (q (w 0x1d6c77181410b86 0x29e401f8c410e3e 0x2b5a01fc7c514fe 0x349c49488fd1436) (w 0x264a56ac66116f2 0x4ec56b88fb104e 0x17042e18ac70966 0x1db42988ad50b96))) (q (q (w 0x29ac3908647120a 0x1bbc3df8a7f007e 0x29cc53c8a610cc2 0x18cc3e285510b4e) (w 0x2b7600b85ec9327 0x12cc54d828907b1 0x2b542e585e30b82 0x1dbc3b68d5d0a62)) (q (w 0x29ac3908647120a 0x169c3df8a7f007e 0xc641cb86330aa2 0x25a44c98307190e) (w 0x29e43778a61139a 0x32da01fc7c514e6 0x18cc61e4289871e 0x264c46587809327))))) (q (q (q (q (w 0x1e0631985c3007e 0x135468985210395 0x11746f041cb803a 0x141456a44d58a42) (w 0x29ac3908bdb0aee 0xf3c49488fd1326 0x285453f8a371cee 0x17dc7688a7314f2)) (q (w 0x15442d387810b96 0x39da2bbc03f0f8a 0x198437787bf128a 0x15dc2318a7314f2) (w 0x247a2bbc03f0f8a 0x122c5cf83b1057a 0x1eec2118439086e 0xec215ec78304ca))) (q (q (w 0x223c4e387910612 0x1f721d8c5c9027e 0x32ca245c5c31196 0x37841f2835d0322) (w 0x1e0c3ad86730d3e 0x191400643e59796 0x36b42fb85c30b82 0x10e41858336801b)) (q (w 0x100462283f91c7e 0x274c11143f98b82 0x32cc61980191c56 0x1ea200c5c91bbe) (w 0x100409f888f18fe 0x904111413f8b92 0x38ac77d84af086a 0x31140e584d50f76)))) (q (q (q (w 0x4fc6ea85bd0dbe 0x11c41fc85f90aca 0x1e0c38b80051b5a 0xf9209fc475001a) (w 0x1b7c3c885c10bf2 0x4fe09f8bcb060a 0x191c22189051459 0x1e4438f832d0656)) (q (w 0x15d46348e210f76 0x29e42e18bed105a 0x1f1468c87bf14fe 0x1b2c25983b08397) (w 0x1c7c3ad88fd1dc6 0x17d45bc82bd1252 0x1e0c33081cb0b96 0x29e43df8a7f1da2))) (q (q (w 0x18cc132803f14e6 0x18020e5c5770f8a 0x1bbc53f8ad50a62 0x1c8424585cb0bee) (w 0x15442d381cb14d6 0x29cc5308a790c66 0x17020e5c7c5007e 0x33242e588e31736)) (q (w 0x1bbc53f87211a4e 0x4fc623800d14d6 0x29e40e5846308ea 0x18cc01f857714e6) (w 0x35fa006c7c90f8a 0x376c2bf403f842a 0x15bc2f680d50c72 0x353c55285a11366)))))) (q (q (q (q (q (w 0x33442e0800d0992 0x33ec4dc413f8b86 0x4fe31985c3027e 0x1f720dfc1bf0019) (w 0x4fc5f681bf0be2 0x346a785c10992 0x4542bf413f8c66 0x2442d085730962)) (q (w 0x72e4a1800c837f 0x16ec31c888515b9 0x133c6ef4215801a 0x25c0df42658106) (w 0x17d42d0821504ca 0x72c00688910bee 0xaa09fc633027e 0x4a09fc13f0b12))) (q (q (w 0x15fa0dfc5bb110a 0x4fc73a85891a0e 0x2da209fc6330396 0x2dac536407980f2) (w 0x197c38a879a8397 0xaf653582158e02 0x342c487b908f5 0x4fc6fb813f0c66)) (q (w 0x29ac66f8c8a827f 0xcae50a8a3714fe 0x3b544b184911d4d 0x22343388751154a) (w 0xcb6238800d1122 0x3446b89430029 0x1f1409f863308e2 0x29fc380832a8763)))) (q (q (q (w 0x1efc1d8888514f2 0x18cc1968463001a 0x992195c7c5027e 0x18cc195832d8b76) (w 0xaac0df432b801a 0x3ec4a18012837f 0x3473a85890afe 0x304a07dc6330656)) (q (w 0x170a195c2a30542 0xa84123833b0ad6 0x3cc4184871d0546 0x204155875900fa) (w 0x11c423a87bf065a 0x17c47714247801a 0x34238832d0f8a 0x4fc07d8633048e))) (q (q (w 0xa8e195871c848f 0xaae00686331285 0x32d43ab81451c4d 0xa8c155880f0026) (w 0xc2c06887bf037e 0x11d407d8633048e 0x363e4800d027e 0x3ee1be804705c9)) (q (w 0x10bc10d830f06b9 0x51616283be827f 0x17220dfc5a110d9 0x1f1c006421b89aa) (w 0x28343b589f8801b 0x1adc54e424794ba 0x11a44fb8d3a8547 0xb966ea8e448557))))) (q (q (q (q (w 0x3842195c6330f05 0x3842196c01b08fe 0x1c7c04285371112 0x2224655437d8102) (w 0x249c5fc866706fa 0x23f45ed84b30e3e 0x345238d031252 0x29cc3788df914d6)) (q (w 0x29e421087bb0eb2 0x33ac6ef437d8f8e 0x2f6c259837d050a 0x340c378892911fa) (w 0x1d646e282c914e6 0x37e43dd8a7914d6 0x1efc53f84210f8e 0x18cc0068a61148e))) (q (q (w 0x3a1bec081010a 0xcae006837d0656 0xdf637a82d70edd 0x24721d8c29504ed) (w 0x7dc75a43e58cea 0x1a440e1822887f3 0x2d44058867a8803 0x88a058c33f0852)) (q (w 0x2b7c58244358392 0x5c0c0447b9bb2 0x16a216c42d1d8e 0x37842e1801d076a) (w 0x31ac006847b0282 0x18cc1958537085a 0x64410d8b0480b7 0x3d415c442d832a)))) (q (q (q (w 0x11ee6128aae8573 0x50c77185291c21 0x2b5c25985c90282 0xcac3198c410e3e) (w 0x298470b892911fa 0x3452387bf14fe 0x11ec46b448b94e6 0x306409d81430776)) (q (w 0x133c59e8b511546 0x3424582970eae 0x1d8a14bc7bf0656 0x18cc620832b00b6) (w 0xa5c3df80b10f8e 0xa1202dc6330656 0x23f4366825307f2 0x199c493892917f2))) (q (q (w 0x29e45358d030de2 0x29cc02d874f0eb6 0x1c7c3df8a7f0162 0xcac31982971632) (w 0x16e0068a4714c2 0x31ac24387c70ec5 0x18cc1958ee3085a 0x29e45608d028163)) (q (w 0x29cc5308a7f0f8e 0x16c0588cab0966 0x1c7c0068a470f7e 0xcac771842d18d6) (w 0xa1624180b18c66 0x378c40e82ab03c9 0x192c299817f1a76 0x5246c781a10ca2)))))))) (q (q (q (q (q (q (q (w 0x96c12b85c30c1e 0x1c9c04c80ad13d6 0x336470885970d9e 0x27344cd89690cc2) (w 0xffc28185dd146e 0x107c259857d160a 0x209c3788c6718d6 0x24a447e89271182)) (q (w 0x29e4681892b11be 0x32ac26080830f8e 0x18cc058805b050a 0x1efc5308a7f14e6) (w 0x257a056c00d148e 0x2b4319888d091e 0x1c7c15e8a788163 0x1efc53f85dd12c2))) (q (q (w 0x11e4530800d148e 0xcac77187c70162 0x183c4558e028163 0x2a941328139076a) (w 0x2d443ab84cf167a 0xd8c03a4139801a 0x28542ab83cf0293 0x1c0455e8d2712b2)) (q (w 0x17746e989c50cbe 0x235c5308a4714fe 0x3d44f584d11cf6 0x29ac51b8a2705f6) (w 0x5ac0b680ff111a 0x170c65584c90c1e 0x1d146eb8a79031e 0x2c4582819518d6)))) (q (q (q (w 0xcac02d81391dc6 0x18cc00687bf015a 0x2682006c7c90f8a 0x94c265405b8e0e) (w 0x5dc0ba8348815b 0x4e63918cd88163 0x285208ac1150b05 0x19a0baca371b2e)) (q (w 0xcdc65480d90542 0x151452c4177860e 0x200464b85e883cb 0x139c18d83d71172) (w 0x2ccc3308bb1177a 0x2d6469d81db129a 0x38fc72a806684cb 0x12b40d584f5050b))) (q (q (w 0xe3c02388f9095e 0x93c5738442852f 0xaae042808105c6 0x93c22183530451) (w 0x29343cf42ab8556 0x85c171824e857b 0x38fc45d80668657 0x12bc25684f50693)) (q (w 0x1ec47c848101a6 0x165c07781950352 0x1adc1c78047049a 0x147c7438b6281df) (w 0x121414b84af01ae 0x1adc19580ef1bb2 0x3be2cb838f008e 0x38fc03382e70555))))) (q (q (q (q (w 0x37320cace6308de 0x7a45c780150906 0x11fc256424d803a 0x44c1268e63032a) (w 0xe3c02380d701a6 0x6020cac0ef0b2e 0x7a4078847f0af6 0x165c14b82e30d22)) (q (w 0x6042418dd88303 0x3d42cb8195052e 0xc241f98e8e8303 0x34070419583d2) (w 0x393c746833481c3 0x39ac6ec8cdb0c76 0x11bc76b8e6303d2 0x11c47c80d30692))) (q (q (w 0x3d435e8597071e 0x60423186bf01de 0x3b5c543803a849b 0x8a46ad8066852f) (w 0x21414b801d08de 0xec0f48e6a852f 0xa5c6ec828508de 0x11c12681130356)) (q (w 0x3c40778597071e 0xcd2126c0f501ee 0x120c25485391c7e 0xec0f48e6b1bb2) (w 0x44c1a442979dae 0xa12155c38f01a6 0xe3c15588f90356 0x193452f42ab8b2e)))) (q (q (q (w 0x236c482876d1e72 0x90c168871f11ca 0x6740898e7d03aa 0x216c53941138cba) (w 0x2fe4121ca7914d6 0x7dc53f82bd124e 0x110c1e483330492 0x9e4308811311f2)) (q (w 0x19dc1968aa11da2 0x51c6ec846105c6 0x19429e853909da 0x12a429782ab00c6) (w 0x93414b801d08fe 0x1af42cb838f008e 0x39cc07a80f101c2 0x60435f80ef01ee))) (q (q (w 0x18fc29e877a8227 0x376457384211ab6 0x116c19684a90a3a 0x3842cb80470f1e) (w 0x3dc07781810d7e 0x135a126c47f01ea 0x127c23084ed0a32 0xe3c0698dbe84f3)) (q (w 0x356c160822881a7 0x11bc71f806703da 0x11fc12682790952 0x1afc0708047003a) (w 0x34c07b80ef0302 0x18ec2be42798b2e 0x39ac6ec8cdb0557 0xec14b81e90922)))))) (q (q (q (q (q (w 0xe3c023871704f2 0x3bc07a80f10d7a 0x44c2cb81810d7e 0x376424182aa84f3) (w 0x11bc65842978842 0x9ac13980670076 0x120c1ee8307078a 0x1182155cdd90866)) (q (w 0x11bc263847f049a 0x356c0f480670076 0xaac17182cb0492 0x3dc1c78047052e) (w 0x3842cb80d3028e 0x3c407781810d7e 0x44e089827901ea 0x8a42548d5b0c45))) (q (q (w 0x18fa114c0850a3a 0x3dc02382290fa2 0xec23f87bf01ea 0x34c08980f1032a) (w 0x60435f80e11ce6 0x11fc708859701de 0x34c08981950076 0x39cc07880f701ea)) (q (w 0x13dc3d340ef8b2e 0x12a435e853909f2 0x160a089c46f095a 0x11fc4c4418181de) (w 0x32406b80d3032a 0x3bc023838f023e 0x1efc31f41818302 0x1adc35f822901c2)))) (q (q (q (w 0x7b417386910cb2 0x60423f811300ce 0x24ec1f981951312 0x47c06480d701a6) (w 0xa240d48047071e 0x39ac00a40d381de 0x3bc2c0411383d2 0x47c0648113195a)) (q (w 0xa240d48047071e 0x18ec66d418181de 0x33bc35e86b70d7e 0x34e06980470302) (w 0x60606980ef12a5 0x44c2c1847f0359 0x3240d480d30302 0xe3c023811f0512))) (q (q (w 0x100412740d381de 0x1182077c38f008e 0x165c06941138f1e 0x1a4410981f28303) (w 0x604176838f1d06 0x165c0c54195808e 0xa8414a829f047e 0x1a4462181a9032a)) (q (w 0xe3c19582ed1d06 0x17345244195808e 0x6b65268a5714c6 0x2f920f9c821148d) (w 0x1c0449142298ba6 0x86457b423f83c2 0x93e3818d6e849b 0x326a13cccc700cd))))) (q (q (q (q (w 0x32343d642978b96 0x2a41fe429f9506 0x339454140a9923a 0x2a0c3098a568557) (w 0x17e491805e857b 0xb064de800d13a9 0xb4625c87350d95 0x36046cc80f51cb5)) (q (w 0xcce70686a68657 0x35dc58d821f0151 0x210a1a4c305070e 0x2a0a1a9c57b032e) (w 0x2d521ddca4b0bba 0x13ec62643f98b1e 0x39746fd43fd8ae6 0x15b42dc84608803))) (q (q (w 0x4c00a8c28885b 0x184465f4013802e 0x3b8c2ca8012802b 0x5e2cb82888027) (w 0x116e2e685451621 0xa237caa70f4d 0x144c34a447b9636 0x31f2245cb7d0e7a)) (q (w 0x221c4d7449f8e02 0x33bc59044b1960e 0x121c3598c3d09ab 0x38dc66e44e78b16) (w 0xcda27ac30707d2 0x13f42b6451386ea 0x10c621880128a33 0xaee3d682bb0f61)))) (q (q (q (w 0x147e31e863b0025 0x1baa294c8871241 0x54c68b45379b1a 0x76c003897b0642) (w 0x14f62a289588a73 0x19a2b2cb1d1b39 0xdcc694456b81b2 0x3cac74485c68adf)) (q (w 0x121c15180128aef 0x20f22dcc63b0c7a 0x121466b45bb8ce2 0x1d343a58012890b) (w 0x4d609a85c68bd3 0x1c3c3c284ed0dc5 0x15d2276c7430ce2 0xa145ee85ed89fa))) (q (q (w 0xe0c70d81a7154e 0x2f742f6871c8be3 0x1ac41c18e1b0bdb 0x2fac26688508c47) (w 0x56c55e8b4d0616 0x2a9c4db843b1732 0xe0c00987530c46 0x15d20adc6b10be2)) (q (w 0x19c430386ab0922 0x1d5410b85ed1c36 0x124635883831c36 0x91422181910865) (w 0x2edc19e816f02ee 0x2a9c4db87130c0e 0x12440ad86230f7e 0x110a0adc3831c36))))))) (q (q (q (q (q (q (w 0x15d20bbc16f0322 0x2af41858beb08e2 0x386c4db86071732 0x1d0c62842458706) (w 0xe0c70d89d30e3a 0x56c24e82451c3a 0x1b54351415b8ce2 0x11c424089c7048b)) (q (w 0xc240688671007a 0x39c4230415b82b6 0xc2c184878f17d6 0x1fc03e80128867) (w 0x1fe279843280fb 0x1df43b2800d09ad 0x85c24089c70d46 0xa8438d82e70496))) (q (q (w 0x1f3c238807f0e36 0xc243c7803d0706 0x1fe35b815b0616 0xf424087790d45) (w 0x1c5c18583090f1e 0xf603f86b702b6 0xe0c6748e3f04f1 0x56e01e863680ff)) (q (w 0x56c03dc07b00f9 0x56e33989c680fb 0x9e635882ed0495 0x13fc5f68e9500f9) (w 0xf601e807f09fa 0x3d0203ec72314f1 0x10ce3c783090616 0x19c4009849312ad)))) (q (q (q (w 0x69c11e81768923 0x262473884910d4e 0xcdc55e83070616 0x2a9c1f98383067a) (w 0x31220bbc671093a 0x158c52341a78332 0x29f20f9c8c103e6 0x1dbc5dc423d8ede)) (q (w 0x7cc4838935047a 0x118c0d3844305a6 0x1a8c38f86d508c2 0x26247388ec50922) (w 0xc241838305065e 0xfcc01e83830dda 0x1f443e787bf0f9a 0x33405a8671093a))) (q (q (w 0x2a9c3d2817702c6 0x1612066c6710f22 0x196c5404163890e 0x39b40b1861117ae) (w 0x1974339866b1cc6 0xcd43c880dd03aa 0x1f3401e86ed1732 0xe0c5cf87cf0f7e)) (q (w 0x25ac5d3417787e6 0x10cc73889c30106 0x5dc3c783050616 0xfcc1c180cd173e) (w 0x33635b87cf0f7e 0x39c435581a715cd 0x3360c080cc82ef 0x4a0d3c4170025))))) (q (q (q (q (w 0xefa0f9c7530eaa 0x184c51f423d882e 0x10ce3098dc885a7 0x19c42798dff0489) (w 0x1d4429b8aaa848b 0x25ac42144918ce2 0x135e15081ee8927 0x279a170c2e10025)) (q (w 0x15f227ec9ef0e46 0x189c29bc58106a6 0x17b6339848d0afa 0x4a253c471094d) (w 0x34ba211c4230842 0x207c63e45f18cd2 0x9cc6f846238ba2 0x24e0b280928c67))) (q (q (w 0x5966878b6f1551 0x1ea14fc29f14d9 0x20da31bcd4f158e 0x33c03d463985e6) (w 0x18f630987a0819f 0x2d0456d8bab0361 0x216445484bf0dde 0x19bc051850d0fc6)) (q (w 0x1ffc48488150b5e 0x6f449989371126 0x2db44198d550f5a 0x2fe42a28b670e52) (w 0x197c234846b004e 0x6f65448e408147 0x326a322c5cd14b1 0x191e4cc85f31c4e)))) (q (q (q (w 0x15ca32cc4251529 0xcc432dc57109f6 0xddc5a14331994e 0x1bac27984d28cd3) (w 0x1d4c657466b8dca 0x1b9429286e88cf7 0x1b3e18383c48d2b 0x1b7e3ef84671569)) (q (w 0x1bd63958e2f0ed9 0x2a2a381c81f0f35 0x3dc1ac8d8708fe 0x7dc1008a2b0702) (w 0x1d1c3a480128e2b 0x39047338dca8e3b 0x1cae10c86b118b6 0x4a18ac31500f5))) (q (q (w 0x37419b462f8c5e 0x18b6316862e8e6b 0x18be184830b00f5 0x15f23a2c83f0b61) (w 0x2fec5ff44d589aa 0x1d3e02484d48e93 0x1bf632586fd0c91 0x25e2199c3330d45)) (q (w 0x1dc4fd475b8e46 0x1d965e889068ec7 0x22b4039861d0519 0xa36287825d10ba) (w 0xf14055815d09e9 0xfa618383e915c6 0xea0f2c1e51495 0x73c13b403b81f2)))))) (q (q (q (q (q (w 0x3e60b08bfd0782 0x2002059c0b300f5 0x151452041cf992e 0xb4c51e450f949e) (w 0x1de625c8e3085a7 0xc141858e710665 0x1dee1098af68617 0x293c52d8d21141d)) (q (w 0x23144a4477d93ca 0x19163228a4a8f03 0x4a3c1c2f308b5 0x27ba3abc7570eb2) (w 0x14a42d84395872a 0x1d662028b268a53 0x1ea3d0c48d1741 0xc2a3dcc6730cea))) (q (q (w 0xc2e3c783098612 0x22c21c5c38b1649 0x2c923eec01b0106 0x3d4014480f86fe) (w 0x3bec01540298b32 0x2842015c7dd0b92 0x17a435443918722 0x20762c583908fbb)) (q (w 0x207e3c78c3b0f71 0x2086308847911d9 0x15c474084750ec1 0xd423b0ce270ada) (w 0x15c0d886150a9a 0x226c42a88090fb6 0x15ec5d2482d912a 0xc440bb48379ce2)))) (q (q (q (w 0x6647308ad3061e 0x1664545848f1a62 0x20de4d2883682ef 0x6640bb878f1cc1) (w 0x34c4545848f106e 0x39fa0bbc3810b32 0x1c5a34cc7b90d32 0x10b431280050802)) (q (w 0x39c421585810f26 0xa441c8f4d1e4a 0x1e5c34c87cd02ee 0x392a014c5990726) (w 0x7845ea40f181e2 0x7c007440185e6 0x3dc5a18d1c803f 0xc64215c3930f9a))) (q (q (w 0x3352216c741161e 0x3dc6d98d29165e 0x10b4509829d060a 0x10b61c987410f8a) (w 0x35c5f885451489 0xce64688339146a 0xf74367823d028d 0x15147398a448f73)) (q (w 0x299c3dc483797e2 0xfc42d383390da2 0x20dc4bb830707ba 0x29ec52f865f0c26) (w 0x1d0453487cd0faa 0x284c069842d144a 0xe4c2d287c514fa 0x8041b08d7281a7))))) (q (q (q (q (w 0x7fc24582da8673 0x23bc499823513c2 0x8d6100884d10e6 0x35344ef8539039d) (w 0x2d6459988671172 0x1fd41ea83d7046a 0xa744ff836103c2 0x27244cb89650cbe)) (q (w 0x28943e28a7d05e6 0x40c3a08a69085a 0x1f5452f85d101a6 0x1192069c7cd14f6) (w 0xce40ff848b13c2 0x21cc426820106c2 0x27fa0e7c93311de 0x265c0e782db853a))) (q (q (w 0x29f453481031392 0x1d040698a53001a 0x3c1c68a1305e6 0x73e0698a530e82) (w 0xbcc32f83611a69 0x16940e782db0673 0x3c1c68a1314d2 0x73e0698a530e82)) (q (w 0x73c5128e3b0855 0x294c006800f071a 0x18f2069c74101a6 0x168c3cb41cf8ba2) (w 0x347a215c39305b7 0x17e42b8442d81ae 0x38c6c5446581aa 0xd640e68cd48917)))) (q (q (q (w 0x245424845398f1e 0x154c34144918ce2 0x13d231ec7870f36 0x181c2fb80d1052a) (w 0x1d4c5cb44f582d6 0xc4c18a47b98026 0xc5624e87b88627 0x1ea3dcc5dd1629)) (q (w 0x2992085c10b132a 0x315c03d43bb8776 0x34c4f44837984e 0xa7e15e829e9073) (w 0x160e24185970b05 0x51a080c0190201 0x6c0a340198032 0x6e00d80de828f))) (q (q (w 0x1ea04cc09900f5 0x2ac03d40df8622 0x50e0a1807a8157 0x1ea064c0c900f5) (w 0x31c03d40cb8196 0x3f607e807a818f 0x1ea09ec13d00f5 0x34403d4137826e)) (q (w 0x34618780de80f7 0x196206fc3050add 0x199c168430f861a 0xc463a8849085a3) (w 0x3cb2248c62f14e1 0x197c37a456f81a2 0x1bd60cb8e5c8cb3 0x20f60bf81851d25))))))))) (q (q (q (q (q (q (q (q (w 0x20fe33986751cc5 0x1a1434181db0dbd 0x212410546df8fc2 0x1e1c3c58d4c8417) (w 0xbe405e83249087 0x214630c8d409093 0x1eb20bcc1790349 0x696308857b1786)) (q (w 0x121c26a86550b21 0x2c2c0248c050d66 0x210c1a145918b2a 0x1f3451c465583b6) (w 0x1f1451887d312ee 0x216e31787909087 0x42a436ccbd00f5 0xe44024410b8ce2))) (q (q (w 0x165424387d509aa 0x259c3e988430723 0x156226ac8430d66 0x9840e045598cfe) (w 0x19fe0ed86868383 0xd52421c4d5146d 0x1cf450e48859b96 0x78c345488996fa)) (q (w 0x15f2345c7fd049e 0x51a247c587091e 0x62447cf1d031e 0x2a84447c88f031e) (w 0xf9c1b784131686 0x3b443e986da87cf 0x225672f80de9123 0x4a455c3051945)))) (q (q (q (w 0x1e12456c41b083a 0x3c424948b18bd2 0x3c62c0857d01ea 0x135213cc1e904f1) (w 0x1f4c66048c58006 0x18d431880129197 0x1e6446586da91af 0x189c31580129197)) (q (w 0x24560a08aa091cb 0x6a46988cef0025 0x165c02380fb17ee 0x11fc23881be81f7) (w 0x247e3158dc0837f 0x4a253c47f094d 0x24ee28f8e750572 0x1a0c3cd8463052d))) (q (q (w 0x23b214bcb591666 0x104c70749438c22 0x254e33980fc928b 0x255e1bd8b4311ce) (w 0x281a4afc67111cd 0x25864ee89db06ca 0x3c924b1c1690785 0x252450949678ce2)) (q (w 0x13524b5ca531072 0xc1428949778072 0x3140038d648a27 0x26260a08ac8800f) (w 0x170c2e385230025 0xc224c4c989058e 0xc263388791087a 0x127a21ec67110b5))))) (q (q (q (q (w 0x3b5461a485b9666 0xc3c2e389510026 0x239c4ca86370286 0x18de6468a6c861f) (w 0xc3e1868c57061d 0x29f471d81c71e51 0x100a085c10b001a 0x315c2688f350aee)) (q (w 0x2b92085c0d30216 0x2a1410e861104de 0x13442f983050e3e 0x29ec0068a7d18ae) (w 0x3a8c71d86c684df 0x15bc57285270c6a 0x2654069858b01fa 0x172c2fb8e2704de))) (q (q (w 0x17d457e410b8216 0x42e085826f861e 0x171439087c514dd 0x1f1453b430f8d66) (w 0xc3e35985c5061e 0x1714201c7c514f9 0x29ba187c30f0d66 0xe4c1c845778fe6)) (q (w 0x1b1e1c38b0c8be7 0xc3c59547f3861e 0x264c02484e69327 0x29424c9c6410b8a) (w 0x25de0b28d9712ee 0x3044fe83671196 0x264c46787f31b36 0x1f3453a87a909fa)))) (q (q (q (w 0x1c1c2f749a18e46 0x1d44bb83d707aa 0x203c51182f306c6 0x129406088511342) (w 0x1cbc3988993119e 0x1fcc6cd84fd0c82 0x1c8c3e68a750f52 0x1f344658a74894b)) (q (w 0x255c51144fd8e46 0x13542f78f4d1932 0x13f43cd89d70bc2 0x2ccc5838c9f056a) (w 0x366c25288db11b2 0x1cbc39885c50fe6 0x1ea439187cd14ea 0x19cc33a807a856b))) (q (q (w 0xad43ea8a5c894b 0x1d042e242b58e46 0x34c1c842b5856a 0xad618785c5056a) (w 0x13f62ca830f0f2d 0x30f2201c2b50805 0x1f142bb47078b72 0x13f215ac2b50806)) (q (w 0xad615a830f0be6 0x19d4339807b07c9 0x1ec19b430f8f1e 0x13f63e68a828807) (w 0x299453e8d031505 0x15de53b87d50f9a 0x3bf22f9c33911dd 0x12f400481b1072e)))))) (q (q (q (q (q (w 0x15c298885d115e 0x28cc3b684b3100a 0x241456b8adb0de6 0x330c4718b5911ee) (w 0x28142cf856d08c6 0x172c2f185e1161e 0xad424f8bb114b2 0x299452589d512e2)) (q (w 0x15dc3e68a830de2 0x6c63ea8a7714fa 0x43e2d2810f13dd 0x29640f286151a21) (w 0x43c3cb86b3001e 0x268c52583bb0502 0x198437789d512e2 0x244a087ca651506))) (q (q (w 0x43c2a88a1b105a 0x1db411982310a62 0x9643ea8a651466 0x112426e854309aa) (w 0xe1c0ea81d903be 0x1f345418d3b1996 0x28143778adb19b2 0x29dc53e82b50716)) (q (w 0x209c4ea89711346 0x23f4484892700ba 0x237c49088871252 0x249a087c1b11256) (w 0x29dc53e81b10ff2 0x28120d8c10f1432 0x4a0d8c1b1161e 0x8c61df8427084a)))) (q (q (q (w 0x1b94374852509a5 0xcc403d833a8467 0x62198c3070cf2 0x1f4c08741918322) (w 0x6c2087c00f0612 0x3a184c7d3038e 0x31f42318a591a32 0x29bc47189211916)) (q (w 0xc0c26a438b8e02 0x76444f85430fbe 0x14545a4847d03aa 0x1a4c6308469104e) (w 0x2bb44868d27124e 0x292c0f286451a6e 0x1c54739801f0716 0x29bc32f89711346))) (q (q (w 0x2a0c38083870f2e 0x1f4c53e85950f9a 0x160433c8490803f 0x1a4c23c879118ae) (w 0x249a178c2f10cbe 0xc24515438b8b7e 0xc265378a050402 0xa5c3cd800f0c89)) (q (w 0xc2417888ef1666 0x6c41c38a6f0cbe 0x1f4c53e8a830e02 0x1f5453285950f9a) (w 0x11e427b8c3085e3 0x15b449286930c16 0x249c23181e517f2 0xaac24f8d2712b2))))) (q (q (q (q (w 0x1c0432f8a6514b2 0x191c24841e59506 0x318423c871f0b02 0xaae65e865f0d26) (w 0x43c155829711dd 0xe1c537865f03ca 0x29f454187010362 0x1f343e9801f0092)) (q (w 0x28143ea8a650b2a 0x164200fc30905e2 0x7e00f81f50fa6 0x16543e987410e9d) (w 0x43e35987d5090e 0x127a0f2c3130f21 0x7840b982ab8716 0x29940078a5914de))) (q (q (w 0x286408787d509fa 0x3a7a0b9ca05003e 0x24a44eb84d504de 0x2d241558ac514b2) (w 0x7843ea8a650e02 0x29f40878a6f140a 0x28640b987d30362 0x343a00fc4fd003e)) (q (w 0x184c52f40eb81d6 0x22b41a4410f94a6 0xaf403b8a4e82e7 0x43e35c810f0c26) (w 0xa7c37f80a31269 0x29ec53a8a5714da 0x1ae451d8ed111fe 0x3c3e6810f035a)))) (q (q (q (w 0x6c600f86c70d66 0x113c286809d12e9 0x16c42d78d5d03be 0x2c040e5817b0ac2) (w 0x20cc05188931212 0x24dc41388c117f2 0x151432f89351266 0x295c5368637053e)) (q (w 0x2764b68a0314f6 0x349c2b0809b0fc1 0x137423484be8137 0x5f454988a70136) (w 0x1eb43d882bb0e5e 0x248458389271182 0x26e2d887010f36 0x1e6c3818921110e))) (q (q (w 0x293c4ae89c1131e 0x3c03b87010a1e 0x7fc6d58ab68397 0x23bc49988510452) (w 0x197c74881fb11b6 0x294c53483a70a8a 0x25944e489ff1072 0x1b0c04e81cb132e)) (q (w 0x1ae40d6810f0362 0x1acc00787cd1476 0x1f541c3801f0d8e 0x1c2c548840e813b) (w 0x7433c82328363 0x3c8407983568397 0x4d426880b281e7 0x243209ac16d02d2))))))) (q (q (q (q (q (q (w 0x3aba0fdc6650602 0x65c0804233860a 0xe92080cc3d15f6 0x212c1fa42f1879a) (w 0x38635880e08613 0x3400fcb0f003d 0xe2e62b807a8693 0xeee2388c090ae5)) (q (w 0xc146d98aff1a51 0x109642c83a4879b 0xe62213c07713a9 0x1f4c4e484499666) (w 0x1f4c52244d3939a 0x1e6479c87ea89fb 0x1f5459983990fa6 0x145603781308a1f))) (q (q (w 0xe8c577887b100e 0x289462c840506c6 0x1f9c085885d105e 0x2c0c2f18a53100a) (w 0x3b7452f883912ca 0x13ac1cc83cb177a 0x2ccc1e789d70f3e 0x143c269888310ce)) (q (w 0x14961b18bde8a1f 0x2762287c7d30a1d 0xc644b089f306c6 0x143e3ea850e8ac3) (w 0x15de52f882514a5 0x2ccc3e9839914f9 0x143c1a445918a1e 0x1f0438085768693)))) (q (q (q (w 0x2ccc4eb83490f86 0x33cc3cf43498b22 0x341a48b33079e 0x325c0db8be28a1f) (w 0x25a454b45778b56 0x1f2428745919336 0x169640383a28a1f 0x220c17a85771941)) (q (w 0x2ccc1e7879f13ae 0x2e1428a814a8aef 0x22e4098817d0746 0x220c17a8555017a) (w 0x302c1e7879f13ae 0xd2453c414b9666 0x17540a545158892 0x206442e8007074a))) (q (q (w 0xd0c3f38805105e 0x134c44182f50796 0x5544eb84eb0046 0xc9c59983cf0f3e) (w 0x232c3618867079e 0x1e17a8b3313ae 0x2dc4cd86630e6d 0xd2426988b9000e)) (q (w 0x5544eb84eb0046 0xf3c1938b330f3e 0x1f9a003c86705ea 0x13ac26988190796) (w 0x2ccc1e7879f13ae 0x4c07e89188297 0x5c40e989510e66 0x4942d5813114aa))))) (q (q (q (q (w 0x5c63f3882f0b96 0x153c2d3894f19e5 0x21740b883a50012 0x289c50083cb100a) (w 0x3141b18367148e 0x1c2aa809f0296 0x134c44188cb0d86 0x2d40118c3f0692)) (q (w 0x275c27586ed0a2a 0x2ccc3cf81550b96 0x219c17a83cf064e 0x2678e8584800f) (w 0x1492011c0e105dd 0x29409880a1107a 0x220c18c839718b2 0x134c3f3882f0692))) (q (q (w 0xf3c3cf84eb051e 0x1c0128b3313ae 0xe9404c8170813f 0x1b6c0ed8bbd03a6) (w 0x289c1bb824b0422 0x19f417688b9013e 0x201442e81e11402 0x29842d38023193e)) (q (w 0x220c17a89eb19e6 0x1bb401281d509a6 0x13ac2e58007051e 0x1f5c4eb83cf0f3e) (w 0x29e459983490f32 0x1692011c4490692 0x294098806f02fa 0x220c17a8bbd074a)))) (q (q (q (w 0x201442e87e7105e 0x1e7c27584d3004a 0x2ccc4eb828f079e 0x1f5c530406f800e) (w 0xd242248a790bc6 0x22e42aa8e00813f 0x78433e836b0646 0x40c43382f5080a)) (q (w 0x27c3f3887f1032 0x13ac14784d30046 0x2ccc4eb83cf0f3e 0x22e2011c007004a) (w 0xbd433e857700de 0x134c40083491336 0x13ac003828f004a 0x2ccc4eb83cf0f3e))) (q (q (w 0x27c01183a3036e 0x220c59983cf0f3e 0x143c5408007800e 0x134418940238692) (w 0x1be35f8b2a804b 0x2e1a04fc6bf1651 0x2bc432540a18706 0x316317807e814b)) (q (w 0x1602070c2ad05b1 0x1234355857d0dea 0x11c42b941038ce2 0x52e07f8e5c8263) (w 0x269a0aac6b31399 0xd841b389b102ee 0x74e0fb85ba82e3 0x16ea108c7cd1399)))))) (q (q (q (q (q (w 0x22411b428f82aa 0x91216cc1e1011a 0x2b643728c250276 0x213426989b5078a) (w 0x19c414781f705b2 0x1d0c4d6821113a2 0x8c426424582aa 0x7dc18982d9136a)) (q (w 0x138c2dd8ad908ba 0xa3e0aa821113a2 0x134c4da83e11575 0x74c16c42ef909a) (w 0x19c4147824505de 0x26b410889d102aa 0x257c4da41d38e86 0x7dc16c884d09a6))) (q (q (w 0x8444e881550b76 0x16ec47081c90446 0x26b40aa86710456 0x22b470741d383a6) (w 0xd840fb89b10d36 0x144411b89b506be 0x241c482884f09a6 0x554338808d0112)) (q (w 0x8444e889ad03c2 0x74c4e487010eee 0x8444e8808d011e 0x55436389cc83a7) (w 0x7d44e6415583a6 0x846377877283a7 0x2742122c08d011e 0xcd41e483f3177a)))) (q (q (q (w 0x174599811106be 0x2240458907120a 0x12c03481550bde 0x134036804f00d6) (w 0x22e0e989a7016a 0x17bc3b482b50489 0x13c035804b00d2 0x2722088c04d00da)) (q (w 0x55404581110fa6 0x22e4e68991139a 0x1dcc0e9c7f9120d 0x23404789c9056a) (w 0x1ac02580690bde 0x554026806d009e 0x1a42f786f70fa6 0x1b4027806b0096))) (q (q (w 0x55404589ad009a 0x17bc0e98110848b 0x13c035804b00d2 0x22c4d6804d00da) (w 0x27443e589c902aa 0x2d943b5408b848a 0x2732088c9c90a22 0x5cc4d8408b8116)) (q (w 0x269c1b38365135a 0x8ac34d891b045e 0xd944d8417386be 0x12440648af3134e) (w 0x19d433981f1123a 0x22411b81f702e6 0x22c0ea822b011a 0x1f344e8408986be))))) (q (q (q (q (w 0x21345ac8d3b02e7 0x7540aa85ef0112 0x1ac036804b0116 0x226026804f00d2) (w 0xad437787650ee1 0x23c04486ad1392 0x198404581d5011a 0x12c03481550bde)) (q (w 0x134036804f00d6 0x272415a82108113 0x241c69d89d10f96 0x35f4426884f16b2) (w 0x1a42f7808d011e 0x1b4027806b0096 0x22c0ea8089009a 0x2732044c9cd02aa))) (q (q (w 0xd7c117408b82e2 0xd944d34171939a 0x26b418289b102e2 0x15b2045c0890116) (w 0x1f144ea417188e2 0x1dcc4818b07153e 0x1f4c4e482b50de2 0x17bc046808f139a)) (q (w 0x1ac025806902aa 0x26d4026806d009e 0x22418289b1060e 0x12d4497866e83a7) (w 0x27544e48723080a 0x74c4e887bf0f9e 0x12c03481550bde 0x134036804f00d6)))) (q (q (q (w 0xc144d88307136a 0x1f4c08840898112 0x12c03481550bde 0x134036804f00d6) (w 0x273404489ad0116 0x1ddc42d89048113 0xb04046808f0e02 0x1f4c4e489bf0f52)) (q (w 0x13c0448ce1084e 0x1ac026806d0096 0x22e3e989c900d2 0x338404587c3084d) (w 0x1b4025804f0112 0x2724034806b009a 0x3aba025c1730fa6 0x2732026c30507e6))) (q (q (w 0x5c4068404b8096 0x1a649283ba809f 0x371a035c13700cd 0x2732036c2ed071e) (w 0x12e02589ab161e 0x12c01080af0089 0x1162f28d048043 0xf3c493880b11e1)) (q (w 0x131c03340898fd6 0x9cc135813d0266 0x23617e8aac8117 0x26344cb8079093d) (w 0x1f0c3e0898b133e 0xd401b800d0f7a 0x1dc3e6899e806b 0x265a01ac0351346)))))))) (q (q (q (q (q (q (w 0x266c01a80378fa6 0x1acc3a08390806b 0x1da401a898f00f3 0x165c0784035806e) (w 0x75a01bc6b7090e 0x17a4723408f8c52 0x6f45f08952815f 0x121c35b8377049a)) (q (w 0x33743688ae281e3 0xd601a899a8223 0x18bc098c0d70261 0x18bc2d081308267) (w 0x221c5f3809a8263 0x1c0c3cd8921160e 0xd42ea85450e02 0x4cc754409b8096))) (q (q (w 0xfc423741338b42 0x19d40da415587e6 0xcac243890b0b02 0x223c2c041738b2e) (w 0x74e6698e62837b 0x7c633986751be5 0x84635b86710629 0x19ac040801d0445)) (q (w 0x8be37585230c7e 0x8be11786250869 0x1ca410084051c15 0x29ac5008a81144e) (w 0x289a11bca3714f2 0x2a0451b8a6b1a16 0xa3e7558a36848b 0x8f2160c603129d)))) (q (q (q (w 0x12c3fe42d987ba 0xc560258ab485df 0x15a193c04b1001 0x12c40240578096) (w 0xd0e02587e68657 0x1ce01a804b00e5 0xd2601a804b0fd1 0xdae02580351011)) (q (w 0xe8e01a804b1019 0xe9601a804b1525 0x1f8a1f0c0350fb5 0x12c6914427806a) (w 0xd43ef4449806a 0x2e01a800a8923 0x3452269c0350fc9 0xd468d44eb806a))) (q (q (w 0xd416a450f8096 0x144601a87e085ab 0x364a28ac0351a79 0x12c208454f806a) (w 0x12c44b4411806a 0xd464b4555806a 0xd40258d108aef 0x16ae0258a988b4b)) (q (w 0xa02148c04b0521 0x198a140c04b006a 0x12c09445bb806a 0xd43ca4129806a) (w 0x12c1ec45bf8096 0x12c01a849687b3 0x12c01a8156892f 0x12c01a891082af))))) (q (q (q (q (w 0x17be0258ab28bd3 0x996025803504c9 0x180e01a804b12b5 0x93a312c0350df9) (w 0x12c146424f8096 0x12c5c6428d806a 0xd411a4645806a 0x12c01a86de846b)) (q (w 0x12c01a87788c8f 0xd4025882c8c97 0xd4025861e8cc7 0x19ae025868a8c3f) (w 0x232025c04b0b21 0xdac1774035806a 0x28041cf8a26811b 0x15dc2e98326873f))) (q (q (w 0x171a2c8c5b70b66 0x7dc60345b78286 0x19a2e9c35906ae 0x24f42648c7b026a) (w 0x29fa09ac1410782 0x1f4539466f977a 0x20c31a885e80fb 0x11dc09a81dc8d17)) (q (w 0x1a2c1898199032e 0x2b3420b893c826b 0x4d60a08313026a 0x99a23bc8cb0f35) (w 0x7747038e2704d6 0x105c09a814109a2 0x46408b857283bb 0x45c2c4802a822f)))) (q (q (q (w 0x4d400e819b0886 0x20c2e48c4507be 0x99c566829303ba 0x50431a85c30bea) (w 0x1612015c417122a 0x18d410d802b0312 0x335a015c14103ba 0x23b208bc78f0902)) (q (w 0x32ea08cc8d70436 0x8cc6398355058a 0xc1c20983dd06de 0x7760f480a0826b) (w 0x2141bb88ad1711 0x1f615a807c8437 0x1ffc347850d17b5 0x1eb449a893317f2))) (q (q (w 0xa4e333872916ee 0x10c20cbc19701b5 0x2d6c553442f885e 0x1d4c37544318f4a) (w 0x15c234dc6710d17 0x18ec73a46ab80f6 0x1b1e4b7863e8d7f 0x1b7e06880fd19a9)) (q (w 0xd4a378c8a10745 0x30f457d86af0e96 0xfd474b43539b32 0xd4436482288de7) (w 0x1b261b28ac28453 0x8261d188470411 0xfee0b583fb066d 0xc4a37ac307130d)))))) (q (q (q (q (q (w 0x12243b341138226 0x38243d746f788ba 0x1dc03c8a4e8dfb 0x7c52b87d314a6) (w 0x1cbc1d247158f9a 0x219c38682348e67 0xbcc1b083211612 0x1f1438a432183c2)) (q (w 0x1dbc33189128e6f 0x1c845ed84cb1aba 0x1bc6378847c8e9f 0x61e0c3818f0241) (w 0x72a0c7c38f1b7d 0x181430385f704d2 0xfcc06687a68397 0x121c31a849284d3))) (q (q (w 0x34fc2374765987a 0x11962fb84651dfa 0xa06ac0d5031d 0x2ed20c7c7bf0fa2) (w 0x6d23b3c0cb08fe 0x1d9c712811f08e2 0x1d9e30281cb0712 0x47a184c30908dd)) (q (w 0x1d9c33b80cb036a 0x35455383090396 0x1f440c7838f008e 0x319208fc39708ca) (w 0x1f3451b418f8912 0x12a208fc58d023e 0x38941c486c7022a 0x11c423f8677031e)))) (q (q (q (w 0x10e408e41158b1a 0x32c0da83bf0876 0x72c13581150626 0xf8c30386050bee) (w 0x1efc3e8811f191e 0x262208ac58d0862 0x11bc09d8947004a 0x10e408840258bee)) (q (w 0x1c4c67480d900fe 0x2e62088c307154e 0x2ba41f4843909ea 0x444647860704d6) (w 0x961f98307004a 0x223a088c4d30415 0x215c1d2411d82be 0x72e6af8f24823f))) (q (q (w 0x10d20e1c1c30449 0x12442f5420b858a 0x2dac5fa86590613 0x40a1c4c8ef120a) (w 0x2d42b989990d3a 0x40e3568867064a 0x72c246822f0af9 0x1eb438f807d1e4a)) (q (w 0x24cc34c8029057a 0x1ab43ea8a630b46 0x2a0c3fb8a390856 0x792014c1f50f8a) (w 0x303c32e86bb0206 0x168c3fb8a390052 0xd84766842b0f8a 0x7d450b82f31406))))) (q (q (q (q (w 0xce450b40299452 0x23cc49b829f071a 0x1f4c53d8b6711de 0x29b410087d514c6) (w 0x1f145418a290052 0x174a014ca030b46 0xaf448e8c53069e 0xe3418280d71296)) (q (w 0x29b431b83791d72 0x1f4c1c087c51506 0x5dc01487d514c6 0x110a014c29d0052) (w 0x3ac408c829b0836 0x389c2fa8ce307de 0x4d42b680911bb6 0x250424d80051aea))) (q (q (w 0x40e38b859f06ea 0x40c3af86111b29 0x29ec536802914ea 0x1f543e28a830b3e) (w 0x315c03d82268207 0x21e46db8a39060e 0xd941008bff11ea 0x40c0e38cbd1452)) (q (w 0x197c31b802913da 0x280c3e28a8314da 0x197c2f98bfe8207 0x7340a282248233) (w 0x4d64a2841307be 0x9bc473876106f6 0xcc08c8a29061a 0x18dc5018103142e)))) (q (q (w 0x27c3e2859f14da 0x3af407e40338b3e 0x2fcc6188513013f 0x18fc182851d18a6) (w 0xdec4a280ff1d72 0x28a40fb8af50afa 0x2dac5ff8b6708f2 0x298c14f893517f2)) (q (w 0x29ec536865f0c6e 0x1bc0248a030066 0x1f14541859f0052 0x1f5427340338faa) (w 0x207401980290092 0xdac6c140298066 0x338a16 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1008898684031033397),(1,1144037462735388731),(2,129758010237125),(3,1878070871990951989),(4,999907981947846811),(5,1842008533760098308),(6,2089179),(7,136904634491092),(8,77077544251979210161438882),(9,13825851550),(10,1720497661725335607),(11,92919471218838),(12,981874339568910491),(13,954870335467126933),(15,17047691390),(16,342297763620552713),(17,229256563482677),(18,1139539912636719285),(20,1135044011402895484),(21,120410818961567),(22,55617229322867031479206024),(23,16175161575),(24,136901412487222),(25,115457101750639501997621278),(26,1787965339641208836),(27,15503532185),(28,136903896236219),(29,873798943896756375),(30,1067480119575486633),(31,1148518522240229545),(33,17716936713),(34,1531292598487629901),(36,11275534473),(37,74956278805445373977673746),(38,139100503318692),(39,990910679572996275),(40,14765695172),(42,1531274456948449348),(43,1842014031989407748),(44,13577312605487772573765),(45,1711436585461522509),(46,3449113),(47,4612172440176251281444),(51,13691617436),(52,7969952814328383439000),(53,7527145383217088184475),(54,132502493905049),(55,16711852201),(57,222656339492894),(58,37782326334113491792052244),(59,69827377897575),(60,16712073447),(61,959373385405841557),(62,131957099847791),(63,959378882964111529),(67,139100771770522),(68,309512818251408439244851806233),(69,8670884048183659585691),(70,23576857594774246886965252),(71,17114652897),(72,1049465171914481850),(73,67706635115487758793293976),(74,1080961229026295973),(75,1080987069898670284),(76,13020446739),(77,38388006967741344731799556),(78,9372067517707291369640),(79,64382827039860022221922453),(80,102816485286052),(81,8539208914063286591853024137355333),(82,106397868842561390946910240),(83,127242468005662085500534803),(84,524942193923226597285644402839),(85,106663500800149),(86,13356212885382383886439),(87,8892375605650314944670),(88,11437233557518980227103),(89,7158138430403755819156),(98,959378883836551337),(99,873787398689071253),(100,873797844385079445),(101,959373384130699413),(102,1139541013356257449),(103,959373384130732181),(104,13020618931),(105,136905305038960),(106,972894628843069593),(109,819753549076562071),(110,116558635663509),(111,104465887043737),(112,115463631965613179963539496),(116,4612100382032457539620),(117,1724947384008138837),(118,1252030385236402194),(119,70126183859674299409703065),(120,15503646889),(121,69823066997088299727077529),(124,579422738547701204470283468957),(125,1085495065827418265),(126,106664910143639),(128,1040448624126091416),(133,75264487766632369961230448),(135,628949711139082007741574668383),(136,252559716987521837669936152580),(137,909835989534859443),(138,9335133494414513963161),(139,1085498367583740083),(140,65289853067617963254128681),(142,119859452272791),(143,164382223220766),(148,225328059175747842285173432324),(151,10404224894390134603803),(152,117110136529049),(153,117110606307481),(154,569521031511449103175330930856),(155,873801142919995547),(156,1630372891680661578),(158,873801142920011931),(159,1148518522038804630),(161,986394983572717723),(163,981891931754954907),(164,309512817329053221160864653332),(165,1076489519061459095),(167,15827743316089871400992),(168,1891580569482674205),(170,9335110968167892320409),(171,382843905034723349),(172,130869614444426742494085140),(173,127007150604483),(177,15503966358),(178,563009333156814868),(179,106389051217826614904086559),(184,120960776315075),(185,8892375605647362031769),(186,74960263815619088436625428),(188,14094609578827983323160),(189,1612349146650714147),(192,12148088985),(193,9372081028507381448758),(195,7969822189595540005000),(197,7969853728537095381128),(199,1058470171139145923),(200,981889733067243675),(201,122608030015637),(202,8892375605648972652697),(203,1004402784475480215),(210,115460939186895262470824063),(211,113262516986030),(214,1135030266031145053),(215,123707340300436),(216,563003835665784909),(217,1914091971288031279),(218,106663500783767),(221,1342104577746755623),(222,981903479311401115),(223,1044952224625926297),(224,578529539658616447770048764928558920663075),(225,1035923583082487973),(227,9187537021075908370600),(231,4686036005156035502171),(232,71939794188730202393526444),(233,7822149156164592656533),(235,15503991006),(238,102816485286051),(242,15168192699),(247,94569275629730),(248,127008828022935),(249,131407411994782),(253,227054654545955),(255,1612358492499599401),(257,1612350795918204963),(260,23576045938032805247467550),(261,100067035119783),(262,11363577187812560371741),(264,129208119795870),(266,4612194985665333264454),(269,846777347005030560),(270,4686036005155095937084),(273,819750800968704162),(274,1035923583082487970),(276,29319919523413264909443097),(280,7600905337914900496554),(281,103366375415972),(282,69122431924164989859205128439862730788),(283,628948502213262372219263451230),(285,752757008528485587979675664392),(286,846779546229620895),(287,127244054709397895025958953),(289,13208985781440727531558),(290,76775940166519693622624338),(291,107603032030833776471711840),(294,127008761110697),(295,1747458785141817348),(298,855785096552505507),(306,126035128862781461175377924),(307,918838790138970266),(308,1139537714083176617),(311,1058466323251028151),(314,38387453493361539474391072),(316,72846303856305310170136739),(320,309519166034514816707214950404),(322,7527100343922078220436),(324,972870438983245974),(325,1657386792661942317),(326,2576101250941131395784070798860322),(327,136351925583923),(328,32946032764349315459284996),(329,4685981960860928368719),(331,15385706070887359152226),(332,1067457577842262189),(335,945862966101816062494175625313),(337,1071983718196175017),(341,4612194981816639905828),(342,1720444884227596335),(343,886454532439454422123831173156),(346,136905305702511),(348,14899470489),(349,210015244501039),(352,123709353722004),(353,8892375605648972603550),(355,846779546229661850),(360,13355929156956256428111),(361,8265123246297402040404),(362,61146779990770796011112817503074746372),(364,842272648067367071),(365,1121523864859771033),(366,1369155862660481064),(367,70729097265500169176367258),(368,571996610686721521227194974366),(370,72544109475050830102577288),(373,8892402629447102455981),(375,1747438439814627332),(376,52178243255080958149180773441946755098),(388,2878011867358398922756),(389,1044962119291134120),(391,8523418196279563821224),(392,9408897950511454011578),(393,13020651699),(394,1769956437951479812),(395,1711436585461309485),(399,102761830983068566870712357),(400,314474553042884123247686098985),(403,1783467236833591300),(405,1823999633479925764),(406,122058878402718),(408,4766928346925831558238928421429412),(409,70126220951332925597876386),(416,4686036005156035461182),(417,1805985234970443780),(418,8892389092256921264297),(420,224855362748446),(421,1004406083547447455),(424,104575662488404121520398365),(425,132506655146197),(436,130857656189159),(437,213860246470686),(444,12550856857),(446,13577312605488443400233),(452,8437762202817418392333456498638852),(453,8670929080881868193941),(456,1121528264181735576),(458,9372081028507381202968),(460,1711436585461309493),(461,948299853193923863182257569851),(463,1116992775226982457),(465,217708537167902),(466,215509513912350),(467,4612149942521025634345),(468,846777347407683748),(470,1121499673456427156),(471,7527113854721228750996),(472,1053937981793280162),(473,209465354575908),(474,1135030266232471725),(477,7969952813777620795544),(485,208915598319661),(486,69520023853918551547330713),(492,22971841336692315527544836),(493,819742003801809045),(496,1751936541212688388),(498,69823841733316148160954516),(499,119859318284469),(502,38388006954238242833809493),(504,99517077889177),(506,16980213949),(507,38387453497865138430500917),(508,127008694321302),(509,9335047897981899915421),(510,1121515068766920852),(512,3984938117768413618217),(513,64382458077957500022702242),(519,1603350193397997645),(520,37783101291020471216021545),(529,17114448063),(530,8032611661429480801512135193804826),(531,1787965338231652356),(533,136904768659609),(534,959367338091905177),(535,140201558532279),(537,14056990994651775721527),(542,129208120000693),(543,138554573168797),(547,378345254753460293),(548,225330175238654026754770034692),(550,1711436583582261277),(552,179226771349575),(554,1711436584387567645),(557,240187873819958729394325061657),(566,1459212463857246274),(567,1139539913106489500),(571,208922913775708),(573,76775054542658520262819899),(574,179225630400578),(578,1085498367583994063),(581,11437661400033671946278),(583,1040455223880622287),(584,1769950939722170372),(585,8560329705974935371934),(586,14899880086),(587,107598382906339412232339474),(588,4381525416582647063610353536655496),(590,8671014676765800259753),(591,1711436585461620827),(594,1040456322788008085),(595,1044953875101647043),(600,8377100688286760867958216534483026),(602,1720444884228071486),(613,13355938164705535516714),(617,1823994135250616324),(618,16711630906),(619,130303403532450),(620,15503892503),(625,1085496718383702214),(628,1121499123834806441),(629,520014602124716410713876761506769803640836),(630,8892389116999288594608),(631,954862088324022309),(636,1080994217730908366),(638,136903425654868),(644,1657386792527847503),(645,210015244394575),(647,314460346836157933512206548996),(648,216060678782980),(650,1751946989861617668),(651,1040435979809603753),(652,1067474072463122637),(653,37782916629923850497703956),(655,17114587310),(658,38386863026392951834222614),(660,14056842373115293614106),(666,1513262256791076940),(667,8560329705974465675462),(668,8486524692189158899862),(670,37782916801080430097506354),(673,136901748498596),(679,1769961388371099652),(682,3136257270044453732370),(684,762600988545306953025147281458),(688,819747501359177781),(690,93699720585582987004280887),(693,959378882964062357),(695,1058464672977010871),(699,1787979085415464964),(705,122059683471510),(712,57491078444189398967406892503074553860),(713,1071983718196240547),(722,562164749229097570219685738814962668101636),(725,255041340828965974745089818628),(731,8117553791814291906722),(732,1148548762367156393),(733,213861655527428),(735,6896247071901274332296635362852868),(738,1080992568865448047),(756,7707630123940124130319797833916420),(758,1044962122244227267),(759,22971398560786952654913540),(760,1878057675569782834),(768,4612194985665668808784),(769,25692219515670119061798916),(771,139103053717676),(774,209465488818270),(783,115457101678586854822494238),(785,37782916796577929981739082),(786,58488323967010291819058233144317779972),(790,140202833862830),(791,13020602547),(793,1058449279075770522),(796,11363577185613537116185),(798,14021128846213328314451),(802,2877975834164675854366),(803,973128469260990032959909281796),(805,264946674236686412472698241028),(807,1148547112495464623),(809,71335294173751263377039523),(810,1878047777616207907),(811,38387453542908282603651134),(812,13578415989046484197455),(813,118761551667348),(817,31608596910420216748407497223438236767691204739076),(820,102816619503766),(821,960749069052707266935260413956),(822,1720444884227678255),(823,1711506413509763132),(829,1058472921193373862),(831,1603335347977494563),(837,8671010170416118972586),(840,1044931881915941017),(842,1062978719843999914),(845,1058472919918264490),(848,140203236507831),(850,70729171052474814881349786),(853,8117540287062723698850),(858,1040445327000658083),(860,9372081028507381792864),(863,17114505423),(866,4169446090902021226537),(868,93695551328666362029875225),(871,846779546430947482),(872,11476992165),(877,138555110015085),(878,72241988714110318246510746),(879,8486376073401455673506),(888,351319808027246622),(889,76473265872657529357803684),(890,104466155479210),(891,628946084214071732561583333571),(892,4686036005155968368732),(894,572017632728301606),(895,572019282264440900),(897,37782916783066031587999818),(898,1603343596663513133),(899,1148548762367074473),(900,14094366441079263076446),(906,139654688620634),(907,138554573168874),(908,1071985916682657955),(910,132507192090782),(917,8892371076209278599337),(918,1486237360290619461),(921,14462819373070820950046),(922,64080005244108910235967640),(923,16711893082),(928,16711999641),(930,14130629349410131820570),(932,14130701413051953242153),(935,151404599881235030769198111992803726821817544591553562210721873924),(939,140203773485214),(940,38388006895682099278700597),(941,38387564223372723652878391),(944,1053962723825197228),(945,8486258948471169884200),(946,1044962122311360725),(949,1603343596931948585),(957,127008760996003),(958,6896588785367528708635392838639698),(960,29622261658783013325389849),(961,240187873819958730494038016025),(966,237501088940082),(969,9187464954137028182174),(976,130857454854339),(985,115461271264321231934701630),(986,314470019054511214022663528498),(987,1148544913539260591),(988,102763306790157805840408601),(1006,8892375605648435757214),(1014,572015983461122086),(1015,3615976216347537866788),(1016,3514709),(1018,37782326334113491792052260),(1019,1144051206630735931),(1021,3252489),(1023,3416427),(1025,29622077164319029198209049),(1027,1342130966160039973),(1029,3449141),(1031,16711606441),(1032,130869835760325128897200163),(1033,8892186430823445373088),(1034,12765570287955625025562),(1035,3252501),(1037,3186967),(1039,8523418196279832281269),(1040,136903492624455),(1043,3449189),(1044,3514649),(1045,3219739),(1048,233103042428978),(1049,231453774987314),(1050,235302065684530),(1051,1058470169394167970),(1055,127008827957397),(1056,68726657818669),(1057,1523770),(1058,213860246675522),(1060,11363577186163292930067),(1061,14765695181),(1063,3449129),(1064,12987079838376688607257),(1065,572019282264277054),(1066,3186987),(1067,3219755),(1075,3416373),(1076,1896085269292834854),(1078,1058463023441027221),(1079,3547445),(1080,3383607),(1082,3449143),(1088,3383611),(1089,3416379),(1090,70126220951325229083672742),(1091,3383643),(1092,14094924830806597451855),(1093,932356736383549611),(1094,1148547113099706558),(1095,119857237680279),(1096,16913350765),(1097,3416411),(1098,113261980065945),(1100,3252549),(1102,14020606462196490149980),(1106,208915598680141),(1109,927842690590482582),(1110,13825990839),(1112,72846488539946319787458718),(1116,229254751731762),(1117,7010609525906256240800),(1119,3416405),(1120,3449173),(1121,7748648061243099940566988172492855),(1122,9372067508909453508776),(1124,100065961246871),(1125,15704498285),(1128,102816485245081),(1129,486442641329258546),(1130,15772115107),(1131,14967070894),(1135,3514721),(1136,1044962122311000235),(1138,15101321390),(1139,15168135351),(1140,1085495069049110735),(1142,136904097571014),(1144,93090424327064095132254233),(1145,3481959),(1147,3383659),(1148,7969822195093433688212),(1150,3481963),(1151,594281949503504287544094998620),(1152,17114792048),(1156,3481969),(1158,227055728476210),(1159,8892375605650046607528),(1161,178126521458757),(1163,9372081028507381432372),(1164,100617059377302),(1165,136904701550776),(1167,123709555138719),(1169,15532644931812305838116),(1170,118761551593629),(1176,623994323835519718789228068991),(1181,140202028155033),(1183,8744603470484557111450),(1185,136903493468255),(1188,12544222869319833788441),(1190,195720250826797),(1191,123709823819924),(1192,120960977592474),(1196,4612172461069388365874),(1199,129208119943351),(1201,7010605014608973611157),(1203,1058472920522178747),(1205,841874491201748636660444962901),(1209,855784545857093782),(1212,38387564232380472663433271),(1213,1387139475112747028),(1214,127006143865001),(1215,15503630499),(1216,52178243255081260602010120081843200026),(1217,1720444883153936415),(1218,106394881037526130674597920),(1226,15772082339),(1228,76171182144862936817508547),(1230,1139515171880190122),(1236,14094897809208430526543),(1243,139104127639741),(1245,7018411948854286449054533474811925),(1250,614090803521164625594140655768),(1253,819753550150434983),(1255,1720571878760570927),(1264,115463853326510728799469599),(1265,824258248886730900),(1272,1630372891680661546),(1285,76170591758970140204040388),(1295,126456052408487),(1303,70427898873302284353347732),(1305,13577366650333441122352),(1309,9372081028507381694548),(1349,118760544854169),(1350,1071986469458452675),(1351,3121509),(1359,1720444884026351671),(1360,104466155479194),(1363,139104127639708),(1364,1531292598890307604),(1367,1062978719374139562),(1368,1711436583985127484),(1372,13288808598),(1373,8781708649255677542556),(1375,15772475570),(1378,3481957),(1381,1531305793096949842),(1383,103366643867802),(1384,1058466873409659034),(1387,1630371791967707210),(1388,1085496718316355754),(1389,1630365194897940522),(1394,136904097570966),(1396,9335110951675620638893),(1397,195720318345252),(1398,3383655),(1402,14295810198),(1403,127008760996006),(1404,1878054926387961875),(1405,15503892630),(1408,195719982514212),(1411,3383679),(1412,32644797429120939409686569),(1413,136903694655657),(1415,2039977),(1417,2924885),(1418,12544200348022960726041),(1420,1148548761762881719),(1421,104465887043734),(1423,4058747612061388652585),(1425,140200283381914),(1426,16711614633),(1430,109413689368727),(1432,136904768659640),(1433,3416445),(1436,14497112214),(1437,990910679573176515),(1439,1121500773102297238),(1440,4685981960860928294960),(1441,102816686727318),(1442,1139515171880214682),(1443,14094393464882962882622),(1444,1603350194404778020),(1445,102816686727321),(1447,210015244378174),(1449,120960776315085),(1451,855785096552456355),(1452,3416421),(1454,224306748088391),(1455,1724931989905834016),(1456,140203236434094),(1459,1612358493171146790),(1460,196819494158374),(1462,1612358493171146822),(1463,3121493),(1464,3121461),(1465,140200014946454),(1469,3137899),(1471,123709555335318),(1472,9298239977124264730678),(1473,71939794188723605458084010),(1475,102816686710948),(1477,1720444883825385534),(1480,227065191194718),(1481,495455339551440964),(1482,1117021365884412015),(1484,1139511872942653588),(1489,855784546461098150),(1492,14228742341),(1494,115761584032634301682720819),(1495,102266259726501),(1496,208915598762076),(1497,1071983720075411625),(1499,139100503318676),(1501,38387453335714659312222246),(1503,873802793664045225),(1504,38386863039904300606570518),(1506,1711436585126076501),(1507,1612358492768493606),(1508,1121499673590669476),(1510,11437260581316170539030),(1511,8781708649257691111597),(1513,1612358492768493638),(1515,210563725279268),(1516,1053968769662468258),(1517,13355951675504417628234),(1521,11585118260682169860122),(1523,1720444884228071518),(1524,11946778787),(1528,4685914399168258334775),(1529,7969952820925654655112),(1530,1612349146650828835),(1532,3449191),(1534,995399983804268701),(1535,13208364209366475661353),(1537,1603340847884443689),(1540,878300893853974677),(1541,1711436583582212125),(1542,1720444884228038750),(1543,1032507282617020698194937790500),(1544,117111277412505),(1546,855787295844262058),(1547,12765845008632473411666),(1549,1612350796187099206),(1550,15168102581),(1552,3121505),(1554,132507057873052),(1557,8781695141208057520291),(1558,8892402629444485013660),(1559,4685981958111276711986),(1560,7969952820926124441736),(1563,1657393389933281360),(1566,15503966421),(1570,128656686538949),(1571,15705358435),(1573,1040440927611838622),(1574,136903963353236),(1575,23891640325),(1578,131957302050973),(1579,15772180658),(1580,11585127268431583174682),(1583,4612194985665668710460),(1584,196819964190758),(1585,1080980467190964308),(1588,123156108107928),(1590,122060287680691),(1591,14497136735),(1592,14228463700),(1595,1058450378654703779),(1596,1720444883825385566),(1598,1711436585126076507),(1600,116560313409685),(1601,855786745484361789),(1602,14020088508102268952667),(1603,1458275),(1604,4686036006805235810396),(1605,195720318345284),(1607,139104060407995),(1608,111232391533909935881830440),(1609,1085494518957334697),(1610,1071985919434211494),(1612,1720444883153903647),(1614,106665380077737),(1615,1711436584387518493),(1618,8781713157805590569165),(1628,1071983718196175011),(1630,15772065955),(1631,1720444882952609847),(1632,131957099831405),(1633,195720318378052),(1634,1080994218401947820),(1635,6936804533563976687785),(1636,1603407919570575428),(1638,1603350194001715241),(1639,846777347407716521),(1641,954870333856481429),(1642,69520023853916902279889046),(1644,1630365194897940554),(1645,1144052860462170342),(1654,107605761446326966176481300),(1656,77076880191714403380699289),(1658,1035932929870848162),(1659,11437260581316170539046),(1661,98966449619093),(1662,15168135349),(1663,104465887043750),(1664,15385413319322950934635),(1665,14020088508102268952661),(1668,210563054059570),(1670,69520245219352135603650710),(1671,1711436585126027349),(1676,117111143178393),(1682,13208440772759499759657),(1683,563012082405703748),(1685,76775349875234927596486869),(1686,1765472632016846924),(1688,122060287697049),(1689,122060086370457),(1692,999907981948018850),(1693,195721459228708),(1696,12986944728738600050713),(1697,8707912662465063354581),(1698,208915598368813),(1699,1612398076529352807),(1700,14093884491596093153335),(1701,1603328202158407701),(1702,126034132639500296744484900),(1704,1720444884227645487),(1705,14093884491596361588791),(1707,128657827389637),(1708,1603340845535633449),(1710,1657386792662081613),(1711,1071983720075387046),(1712,70124486750212318741995656),(1713,12544222866021097578525),(1715,11363577187812761837597),(1717,1896074272699867186),(1718,106389641527148872808898592),(1720,109413689368734),(1723,1121500773102297254),(1724,8781690634857772146863),(1725,16644915299),(1730,15503646873),(1732,125736254805352517990801458),(1734,102266125508775),(1736,64079857656643871671869592),(1738,8634076146024366653592),(1742,11437553315291949621270),(1743,954862087989067925),(1744,2974053),(1745,8781713157805590405283),(1746,1040448625804075144),(1747,71335294344902343807885467),(1748,108504708255088173711245348),(1749,1720444883556900943),(1751,534846318811117921241675260040),(1752,810737553594581141),(1753,100617462005913),(1754,12987079853770187432016),(1755,11437553315291949621286),(1756,1603350193733214249),(1761,13208440770558865891363),(1767,115461271246282647860666462),(1770,131956429430987),(1774,14094370921041806483550),(1778,563008783803654212),(1779,13356212885382383886434),(1780,855784546461147305),(1782,9298240007367345021140),(1783,1873567271356948535),(1785,106663500832919),(1786,14899937487),(1789,8781708649257691013290),(1792,10182981076687983411221),(1794,12986944728738130272281),(1801,9335124487216131555484),(1803,1711436585058967637),(1809,103915929772194),(1810,117111142949012),(1811,121510733455532),(1814,132506654990502),(1817,139101912670395),(1818,13691756731),(1820,6936804533563976655011),(1822,8670969634171584471212),(1823,13691756725),(1828,1878069771338784859),(1830,855784546662473897),(1832,8523395661787611512982),(1833,860287595661549730),(1836,7342702750563246543845719276347490),(1838,1076489519061254295),(1841,106663500767381),(1842,113261980008599),(1844,127008828465335),(1849,14295670937),(1850,14899912911),(1852,120960574726297),(1854,1022418282630906004),(1858,842270998262964375),(1864,563003836001329229),(1870,76775645036653097337471014),(1880,112162468438180),(1882,1612349146919657510),(1886,7859231810341714550933),(1892,9372063014105919160488),(1894,1135006073419169829),(1896,138554573144173),(1897,117110539198617),(1901,8707921672961711890605),(1902,1711499815500619836),(1911,228706942173246),(1912,67103352806306161915838615),(1914,113811936993429),(1934,106663500800151),(1936,8523251547150365376687),(1945,972886384183623829),(1947,15385080012813586153514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475392 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eea014c7d30051 0x2f62081c73103fa 0x4f41e0414599a6 0x24d42a28832827b) (w 0x3c14f865f0e2a 0x298c0148a4914da 0x28a417987c50faa 0x16545858a17101e)) (q (w 0x209c0518b0082ef 0x6b449a809d1d9a 0xa7c08781770e2a 0x298c03c8a6d001e) (w 0x1f145418a7b0faa 0xa63e980291492 0x28e3098b5f197d 0x1ae20bbc7d300f1))) (q (q (w 0x1f4c3cc81770f8a 0x7c03c8dce8397 0x116c33e816483eb 0xe542b080c11006) (w 0x60c17985450bba 0x257404d41fd8f32 0x245c0fe80d300ee 0x1cdc3098799013a)) (q (w 0x1f4c00f8551001e 0x7f60e58b0f02ee 0x11da113c4bb0069 0x7f2117c2b50c1a) (w 0x221c60b429b901e 0x24c44a488bd159e 0x15143098917072a 0xf240fe800f0e6e)))) (q (q (q (w 0x17743cc85510f3e 0x227214ec1cb003e 0x177423b867111ce 0x231214fc1fd0396) (w 0xa7c14e82bd86f2 0x1df214ec29b03fa 0x151430982bd181a 0x1544007873712d6)) (q (w 0xa6c0fe81cb003e 0x248458389271182 0x272007c079053a 0x15440078375164a) (w 0x5f4322400f83fa 0x1ec415d8dab0b62 0x2763098b07110e 0x147a007c7d3001d))) (q (q (w 0x12fc31141cb8f6e 0x22bc1d287210c2a 0x2c24886590712 0x6cc17f846908d6) (w 0x349c0dc8bf91212 0x249c4948b3312b2 0x177424f87010556 0x1f1400741fd8a8a)) (q (w 0x7f632f81fc801f 0x6d2007c7d5001d 0x109c454401b8036 0xa7603988628537) (w 0x2afa14fc67119f9 0x139414842bd860a 0x19243cd879f09d6 0x2374493893502a2))))) (q (q (q (q (w 0xb4425d874e82a3 0x1f340c1429197b6 0x60e3a087d30f8a 0x60c35987d30721) (w 0x1e643e98b808307 0xc601881831442 0xc601887c51455 0x11da0c1c62f106d)) (q (w 0x45c06243399666 0xbb43a184ed00fe 0x11d40678066869f 0xefa1bac56d0ae2) (w 0x1642f74381823a 0x54c1ec438d8ede 0xe4659d86aa82a7 0x110c04981891155))) (q (q (w 0x6261b78305115a 0x2bec4a7862b07b5 0x1c2c18a43db987a 0x69e20a81a687d3) (w 0x4c261888b00d5 0x1ae138826b0116 0xb3c0cc852b0025 0xb3e39b8a548117)) (q (w 0xc34118811d078d 0x8c60b886aa823b 0x16121bac17106e9 0x57c00c43ef81fe) (w 0x110c07f80928033 0xc141b780df1636 0x148400486ce8863 0x19e433b86e10a46)))) (q (q (q (w 0xcdc1c181ee8013 0x10d61ee83070676 0x357a22dc32d0369 0x25cc06880ff1cba) (w 0x86433d88ad0a2e 0x106444642198ce2 0x11e617c842688cb 0x4a244c29b0979)) (q (w 0x18ec2c1449b8906 0x139606f842f01ee 0x34b2273c6791b45 0x364466a44eb862a) (w 0xbba276c30506b2 0xba415244f59aba 0xba63038374854b 0x31c2289c01f1501))) (q (q (w 0x145e3e68029001e 0x148646a86770dbd 0x13f22b0cca500cd 0x1f540d682d31912) (w 0x7c0078a430072 0x6b63e287cd0052 0xdec4738abf0a41 0x6b60d68517061a)) (q (w 0x13f6014800f1475 0x7c2e88613045d 0x3b741298c82845f 0x2b1447b892913e2) (w 0x297c52e824711c6 0x104c3e9895f045e 0x7c18683e712fa 0x3f2117c7d5059e)))))) (q (q (q (q (q (w 0x91e1868c5711aa 0x174412388cb11fd 0xb3c00f810f0d72 0x2d0c11787d50f32) (w 0xa2117c7d306f6 0x8be3e2822f0f9a 0x1a940a1845f0f25 0x6b43c8802b16ae)) (q (w 0x13a41bf822f061a 0x4d43b042478826 0x6b43c8859f1236 0xdec123822f061a) (w 0x4d60d6822f04de 0x22c1e2878f179d 0x389c2e48e3504d6 0x69c56884cf0bea))) (q (q (w 0xf7443683ac8117 0x3cca0d6c30718ae 0x3cca117c5010ad2 0x1474293822f0ace) (w 0x33c731806715ca 0x8be2c583fc819f 0xb6c0d58a2f1415 0x91e1c985a30faa)) (q (w 0x43c17983631781 0xb043e98917072a 0x38c1178067048e 0x1b5c37080cf0166) (w 0x7941e2867104d6 0x69c0d683ff0626 0x106400f808b0f9a 0x1ae2059c1350062)))) (q (q (q (w 0x1d1c37681cf0faa 0x1bac374868b0e3e 0x315c33b84cd076e 0xa40d3808b059e) (w 0x22e20c801f0f9a 0x22e04584370165 0x22a059c1cf0d71 0x2dfc305408b91aa)) (q (w 0x69c2c58c4d045e 0x4dc78e80ab0f9a 0xee446a8c570286 0x26642b9408b8116) (w 0x2e0c2ce8313184a 0x1f3471a860b077e 0x33e0458c4d17fa 0x43e27f84f10dcd))) (q (q (w 0x2e0a067cc4d019e 0x1f5430541ad9c6a 0x2ff408781ad154e 0x33ec4b1410f8116) (w 0x11642b685a31812 0x1e3c18383130dd6 0x43e08780cf0116 0x43c62b80ab078d)) (q (w 0x33e0458719019e 0x43e62b8143078d 0x43c3c78dfb0625 0x33e0458719019e) (w 0x25442db83bd18ad 0x38f471380130a46 0x43e138826b0056 0x4dc055822f00cd))))) (q (q (q (q (w 0x22c38c8c5704d6 0xbcc0a441ad819e 0x1f143e98917072a 0xc405a886d0196) (w 0x1e443388c57026a 0x6b41e085cb0792 0x1c6413586070052 0x19c11780cf0116)) (q (w 0xf04067826b02da 0xdd2065c08b035a 0x33c13580cb0b16 0x2662065c08b0e32) (w 0x13c437141498fa6 0x5242b68a0b09fe 0x249403341498f9a 0x6b63718a8d098e))) (q (q (w 0x522123c4ff0a31 0x249422b857d11ca 0x162c0d6824700ce 0x43c065878f0626) (w 0x1c64067826b04e2 0x11fc08940cb8116 0x1e440f28471019f 0x43e06586d30daa)) (q (w 0x3b6c557845d0379 0xefc1e1878f0626 0x162c08783df04d6 0x131c6d341138116) (w 0x5260558c570cee 0x315c23984c7019d 0x792067c11300ce 0x33c0d6c3130dba)))) (q (q (q (w 0x44c033822f0292 0x43c46a80cb0116 0x162c2388924819f 0x43c09b81ac821f) (w 0x32c04588d5019e 0x16142cc80da8117 0x33e31f80cb8afa 0x43e1058e530785)) (q (w 0x5740a381910191 0x1b3c1df82d901ba 0xf742a183ad0da2 0x22c6388039060e) (w 0x44e3e68029001e 0x33c065808505c1 0x1f143c881e5091a 0x22c6388039026a))) (q (q (w 0x19c43e68029001e 0x1d0c63181ce8197 0x7946af80cf8e3e 0xe416787c5003e) (w 0x1f34014800f147e 0x20411186710116 0x290409a8c710196 0x22c3e68029001e)) (q (w 0x1bb472489328197 0x33c06584e71bba 0x7c1698a3f059e 0xa40078a410f8a) (w 0x32e04580390f9a 0x229402b889b08d9 0x2d6459985f11602 0xc841eb83d5046a))))))) (q (q (q (q (q (q (w 0x104452287c7003e 0x282427782f306c2 0x31c44fa80cb0226 0xa40078955147e) (w 0x4d401883970f9a 0x1f540458039059e 0x168c6a1842a8073 0x5dc059801e8117)) (q (w 0xe415a80291196 0x32e5fa82908167 0x4d418980db1671 0x98c0d383be819f) (w 0x1d8431888d707be 0xe409a80cf1b2a 0x313c16a402b8056 0x146c413890907ae))) (q (q (w 0x2d420689271252 0xbcc1a0879b04fa 0x172c71383611c4a 0x22c3b18005122e) (w 0xac069842b1da6 0x2c3c01880b3059e 0x3b4438b8029056a 0x1ae409a801f0072)) (q (w 0x163ea81770f8a 0x3c00287c51475 0x16543e681770052 0x47c12e40058fa6) (w 0xae08d8092801f 0x160201cc1c50761 0x16ca045c57d032e 0xe2a049c5910b9e)))) (q (q (q (w 0x65c57a40b3865e 0x33e3178c6d08fe 0x1a82069c00d059d 0x1fdc26a40db8396) (w 0x7d2089c06f000a 0x23cc49a8b691042 0x804364887710ea 0x39cc1ca806f13fe)) (q (w 0x1f4c03c81130f9a 0x1354018840505f6 0x2eea08dc01f000a 0x1d8c394820106ca) (w 0xe54014806f0236 0x1e408987cd1ce6 0xc420282fb0fa6 0x46e00f800509aa))) (q (q (w 0xd946c48c87052d 0x46c53489fb0e02 0xc406782fb080a 0x1bc00f800509aa) (w 0x1f3473983950052 0x44c3e980790b3e 0x12a45968b3e8063 0x2f2402884f7086e)) (q (w 0x1a0c0ea84631d62 0x39cc024859f0d0a 0x18443d9411b80de 0x127c1678091038e) (w 0x24cc08d8ac51252 0x7c0028c87052e 0xe1c59886b900de 0x1f543808031060a))))) (q (q (q (q (w 0x29a408987cd0052 0xb52048c7d300f2 0xc5c22a85e90e5e 0x24145628929114a) (w 0xa438082970236 0x1426a84090f9a 0x70c6188eb0800b 0x46e31f80850a3a)) (q (w 0x27ec0488c870009 0x1ae400f895d14d2 0x1f343e987d500f2 0x44c018830500de) (w 0x1f3403b8028800b 0x30c45f9809e8053 0x120c28e83ad15ea 0x167c45684371cea))) (q (q (w 0xc140378e730092 0x3a74085811a80ef 0x3fc6b888ed1286 0x35dc59f802903ee) (w 0x124018800500ee 0x1bc08987d51ce6 0x167c3e2801f00f2 0x1f3427e40058fa6)) (q (w 0x1f1400287d302ee 0x1b9403586e2800b 0xa6189813c803f 0x3a141df8019078d) (w 0x9dc030888e8033 0x2a3c66640318d4a 0x28045308a15190a 0x1be0028a7f14e6)))) (q (q (q (w 0x18b43e389e314f2 0x19cc34f80ab1632 0x1e440e686a5044a 0x10a41ae800d059e) (w 0x1de3348005061a 0xc635280310701 0x1dc0188be90031 0x66186800d0852)) (q (w 0x23f436687211201 0x29ac5308c7d1252 0xb3c53f8a730db6 0xb2458c862904a6) (w 0xb141868011188e 0x214214811d04da 0x460028019001a 0xf1c5ec815f028d))) (q (q (w 0x4fc1628221077e 0x64040801106ba 0x36214830d001a 0x1922008c5890ae1) (w 0x392431188db09b6 0x5fc09740198e16 0x11ea018c5af0b6a 0x1b0203bc9190836)) (q (w 0x145354079800a 0x27e00289ea8123 0x291a055c0051429 0x1453f410b800a) (w 0x46e00287d88227 0x289a08ec00514f1 0x14539411f800a 0x4d60028968825f)))))) (q (q (q (q (q (w 0x280209ec00514c1 0x14764413f800a 0x5260028cda828f 0x5d20aec0051389) (w 0x14121415f800a 0x5de0028d7a82eb 0x12a0c8c0050489 0x14147404b800a)) (q (w 0x6b60028236832f 0xe7a0dec0050cdd 0x145ca41c5800a 0x32fc0038932800b) (w 0xdbc1bb8002800f 0x6d455c400386aa 0x11f42838c90838f 0x151c2a78861113e))) (q (q (w 0x1ca409a810b0322 0x2b6a0e5c5130122 0x2440978c7916f6 0x1caa0e6c5c5023a) (w 0x172416741e58f1e 0x88e2e082ce83eb 0x212a112c6750ef5 0x9cc035422f8c0a)) (q (w 0x8d6338849c80d7 0x121211bc3830509 0xdbc45542438e96 0x91e2c484a6848b) (w 0x357a131c30705b1 0x168406a426d8ce6 0x63e33b818e81ab 0xeba137c41b1bd1)))) (q (q (q (w 0x9c301428580ca 0x65635b8194804f 0xf3207dc6bd01f5 0x194379428f86e6) (w 0x3e60b680f8852f 0x2220b6c03702e5 0x1d94695408985ea 0xad635e834e82e7)) (q (w 0x17a2067c131019d 0x313c3234131914a 0xb1633b86f68583 0x62081c40b0205) (w 0x9fc33140198bc2 0x74246833285a7 0x1324167401d8ce6 0xb6e26882ce85b3))) (q (q (w 0xb3a17dc4c1059d 0x133c16743178c62 0xcbe31082ce8643 0xb3a199c635059d) (w 0x1314167434f8bf6 0xd762fb82ce86ab 0xb3a0a0c141059d 0x16f4167413b8276)) (q (w 0xdce2fe82ce86c3 0xb3a1bac5f9059d 0x50c167437b8bea 0xdfe2e182ce8287) (w 0x1822167c5c7059d 0x169c31f43818b4e 0xe2e2d3860a870f 0xf921c9c627091d))))) (q (q (q (q (w 0x139c00f43958f1e 0x3e603080f8803f 0x33a0b6cd8502d9 0x1e242ac40cf8b12) (w 0xcc633b8330873f 0xc2162c48d0589 0x38416e40318f16 0xb4e15482d281c3)) (q (w 0x37e6d982cb01bd 0x163c4728df50025 0x85e10b87dc8597 0x87e33a821f1109) (w 0xb7628f80ff1de1 0x12ec48981b705a5 0x2b6c1688d5d0ede 0x1ffc48386850d96))) (q (q (w 0x23bc5fc8b591126 0x9ea168cc1b1726 0x80c1a4427b8592 0x11f444f88a30922) (w 0x4bc377811c8407 0x7b4303814485a7 0xea419b83fb03d2 0x5161b883050f4e)) (q (w 0x4a205cc0b9004d 0x224c45c88150602 0x7a425d85ae83d3 0x16845a941e99126) (w 0x311477a837e83db 0x64c16743a99aae 0x65c3da41938446 0xb4c3e78890875b)))) (q (q (q (w 0xebe1b3809e85a7 0x4a1d8c4eb0c99 0x5b21dbc333062e 0xe411e416d8d5e) (w 0xb1c01c423d8102 0xd3c03340398d9e 0xef630881628773 0x1e2c30987450f59)) (q (w 0x5463098150879b 0x116a1e3c143078d 0xae6698857f0572 0xee21efc0dd0071) (w 0xacc00743b986e6 0xace12986f4801f 0x744878333015d 0xb0c47083c687cb))) (q (q (w 0x27a161c3130026 0x4941e2436386c6 0x224c0f488151086 0xd5a0f4c545026a) (w 0x25a1e3cf211cca 0x12425484f70a3a 0x14468c8487187a 0x4ec16740978b12)) (q (w 0x80e1018b6c87cf 0x34c2548d470a25 0x15742b1854508c6 0xff62cb88f887f7) (w 0x3ba184c30916d1 0xbb4042853b1162 0x1d2c0ca44098d7a 0x1af417682cd01de)))))))) (q (q (q (q (q (q (q (w 0x375425442cd80da 0x48c64082cf1752 0x367c00d41238b2e 0x61c199819a8037) (w 0x61e07a81a90316 0x3820c5c2d90445 0x1dd414582ad053a 0x38630c86170f56)) (q (w 0x1b8a0cdc2fb0445 0x38d4421428b8642 0xa761ff84050886 0xb3a17dc0f5002d) (w 0x18cc0b780c705b6 0xdc0a440c78276 0x36bc2bd837e82df 0x31c2cb80170246))) (q (q (w 0x31e06a81ab008e 0x184c61780370121 0x4f417981238a8a 0x10441b980c68823) (w 0x2a9c4db80d50216 0x5bc08e80ab06be 0x31e0e2811f0a26 0xab4146c1db0519)) (q (w 0x1a144a686cd0272 0x23f43b78be7153e 0x234c482893311c6 0xbcc45c890d1062) (w 0x76c14d872c855b 0x1ffc64586850272 0x244149838916b2 0x4d42a48547006e)))) (q (q (q (w 0x2bb45b380908537 0x92447186b703ee 0xb9c1508cc304a2 0x7b42b6806708c6) (w 0xa6c08585a106ba 0x32a0f6c0470dda 0x1ffc48481b304fe 0x2440e68bf91126)) (q (w 0xdc49a8933126e 0x184c37f8be71682 0x5dc15681ed0a8a 0x31c097807d18aa) (w 0x7141af813d02de 0x2ac09a86ed023e 0x5ba063c513023a 0x31e0e280c70fa2))) (q (q (w 0x118c254857b0c9d 0x24ec64584f90846 0xdc00d80910d7e 0x23e414480470dda) (w 0x10ec3ab89848037 0x24ac46f819d0352 0x34c09e85d1093e 0x165c00d40cb8226)) (q (w 0x127c49388270196 0x34c08e8113087e 0x71406387c9027a 0x6e06387bf06be) (w 0x31c00d87bf0e2d 0x47c1b180aa8037 0x35841508250818f 0xbb4065c0470d7a))))) (q (q (q (q (w 0xd7c0e280c70036 0x16b428888328037 0x5fc1d2861f025a 0x94616c806682ff) (w 0x20e0ca80830811 0x1b8a0cac037018d 0x1d4c145425184a2 0x1cc439942898ce2)) (q (w 0x176c02c85628517 0x38607087ae80b3 0x3b6c0d3836104cd 0x6540e2436184d6) (w 0x6546178090832b 0xd3c08585450c26 0x47c05582f30c0a 0x144c3e8813d023a))) (q (q (w 0x126400b41958f7e 0xb200bc597008e 0x11043d3402d943e 0xd7c031822f002e) (w 0x65406381c50036 0x5dc6848be680c7 0x47c05582f3025e 0x48e091813c832b)) (q (w 0x10541b0878f15d1 0xd8e1b98067010a 0x1e3c33b81430789 0x102434a83608813) (w 0x102434a80128823 0xfd40ca819106c6 0x6c14b81e70f52 0x6560e2837300ce)))) (q (q (q (w 0x23045fc8d4b07f5 0x9d449a852f104e 0x1f4409e81950f5a 0x1ca42cb81870b96) (w 0xa5c0ea8091023a 0x11c1738037005a 0x19c00d835f018e 0x6560e2806306e6)) (q (w 0x79c0ca86110571 0x5c016819d052e 0x19c17380370b2e 0xbcc1af812306e6) (w 0x11c08e811f0156 0x714063801b0fa2 0xff200bc10b00c6 0x34c1c081ab02d6))) (q (q (w 0x5c28941238fa2 0x714063835f0246 0x5dc342401780c6 0x24d408a882705a6) (w 0x181c173829d0f62 0x48e09e835d0c26 0x4541698bd70e11 0xd74309811d006e)) (q (w 0x4f400b87bf0a26 0x5ae0e280c70fa2 0x5dc70981f30121 0x6a40b5865d0cbe) (w 0xd7c14b81d50246 0x181c06a8063023e 0x1f4400b87bf0a26 0x3560e280c70036)))))) (q (q (q (q (q (w 0xa5401686b70d21 0x5c30382e701aa 0x31c0e2804706be 0x6c03183f50f4e) (w 0x18e2a28c2e802f 0x1ea4063816f0389 0x7dc18440d5802e 0x256422582490a9a)) (q (w 0x322c32c81d503b6 0x24417182ab0cbe 0x2fe448480371276 0x127c4938929104e) (w 0xbcc09a835f0e02 0x11c08e811f0156 0x4f42e880c7038a 0x144c06980170226))) (q (q (w 0x35428987c901aa 0x5ae0d482fa8247 0x4f401b81fd0121 0x34c091810b0f92) (w 0x5c08980d50a26 0x4d406381c5023a 0x5424a4017823e 0xb6c01181b51266)) (q (w 0x1b9c5c188430eb2 0x3560118dee802b 0xcb4085861107d9 0x210c1e18143037e) (w 0xb4c00281cf01aa 0x144c0898e23002a 0x83c67a87c70f9e 0x3bc3488785143e)))) (q (q (q (w 0xb34036816b027a 0x47c3eb80830d7a 0xbb4055801b018e 0x30aa00ac1c5002e) (w 0x81c37e40178cea 0x1b8a00dc40b0e7e 0x50a041c2db0cee 0x48e09d8083185a)) (q (w 0x14f200fc01f1541 0x19dc201416f8baa 0x1ea0cac78f0cf2 0x92a0d4c62f1c72) (w 0xecc5e241ab8d7a 0x6d6465813d025e 0x1864158844f0de1 0x2f4c44486cb0996))) (q (q (w 0x1463c86671d6a 0xb4c09785130122 0x31c3c180aa837f 0x1b3a063c09f023e) (w 0xcec19b83830da2 0x88a0e2c3dd060e 0x11c40ad41e78642 0x12bc0e38048840f)) (q (w 0x15043d082a31972 0x121c2c7874d0d5e 0x47c1d68842838f 0x1e2c1d085b08493) (w 0x15c40b487a68497 0x16e213ac0670c0e 0xa5661e8b610eba 0xb4c048872105a1))))) (q (q (q (q (w 0x311c09a813d025e 0x9d638d8274853b 0xcea158c35500f5 0x15b215ccc5710da) (w 0x1a6a0c9c1930752 0x64c2b842d18d6a 0x3e0078ada8327 0x18cc171c06105d1)) (q (w 0x36c417442fb88de 0x33ec17d816907d6 0x9d449f87a682d3 0x5a467d8e330626) (w 0x5a62b6847108ea 0x48e09181410e39 0x81a16cc2d9059e 0x1246d2420785b6))) (q (q (w 0x164c5d9838701fa 0x121c6c28e6901fe 0xc9a17dcafb187a 0x15dc094885905e2) (w 0xbdc23c412985ea 0x14240c2800e85e3 0x3e5f384b50e46 0x942014c2730051)) (q (w 0x23940eb4185954e 0x94633884871af2 0x52e128814b07f1 0x2392184c4871929) (w 0x52e128814b0eaa 0x94630d850d0b5d 0xbe4013831f0d0d 0x62e1a7818a863f)))) (q (q (q (w 0x198437d81df0d09 0xdfc1b9806683bf 0xa1416f432d8316 0x122a142c8c91cc6) (w 0x111402542df83ee 0xe8641f857086c7 0xffc11182991989 0xa665f384b50c22)) (q (w 0x157c33580bd0b75 0x1adc3388172817b 0x8bc067807e8753 0xece2c48192875b) (w 0x259c3c8848d0115 0x69c4ce43c38ce2 0xb6c19086d90626 0xf8c3d3846f07ce))) (q (q (w 0xb9c329841087cf 0xd3c553806704d6 0xfae1f383e306e6 0xb1616d82c508c1) (w 0xdcc3178cc70309 0x19c406682690106 0x2e62066c38307e6 0xfcc1838b8707be)) (q (w 0xda635b8368830b 0x23246f982db03e9 0x84611281630422 0x3341088755076d) (w 0xd3c0e98236819b 0x9a4112816306e6 0x2ba406e843483a7 0x1cd211bc3071542))))))) (q (q (q (q (q (q (w 0x9ac57486cf0872 0xf9c1b9834f00ce 0x8da1efc3e3060e 0x3a11bc3e318ee) (w 0xacc56d400f83b2 0xfb625a872307fe 0xfe62a285cd0961 0x12340ad84a10115)) (q (w 0x1e44317830b05b6 0xd84033415b8ce2 0x19c46478289069e 0x11c409b434f954e) (w 0x2ba4303846f0aea 0x21c20983e318ee 0xb8c1dd4137861a 0xddc2c48bbf16ae))) (q (q (w 0x1841dd856e85c7 0x265445682e90906 0x4da1b0c2e30b12 0x62a09bc08719f6) (w 0x19c33b86e30a56 0x4ec0a18013154e 0x2d5c13b418b8282 0x31a44ce821b1176)) (q (w 0xf8c2098087061a 0x1ac0c5427786ee 0x31dc574899d04e2 0xf8c2098087061a) (w 0x62e2cb8a8a80d7 0x62c0b589190935 0x104c4ce416b81ee 0xcb61db832c8317)))) (q (q (q (w 0x1b4434a82d109ad 0x3c8404a42d18ce2 0xc1416888ad0312 0x3af4059418986de) (w 0xfee0268bb7045e 0xfcc06c835d08dd 0xb4445680f287fb 0x37c0e18db281e7)) (q (w 0x1ba41c082da81bf 0x3240f7867700ca 0xafc04a40c98da2 0xf9c1b9834e812b) (w 0x7be45683c68387 0x1adc24383330925 0x622108c6710422 0x3ce1b7830501e6))) (q (q (w 0x210c4718b071a91 0x118c0b486ed1916 0x47402885710f4e 0x14611783f50b12) (w 0xa5c094826b1085 0x24245fa81d51aba 0x152c5fc8883181e 0x30bc49a8933126e)) (q (w 0x181c309827d0f5a 0x1624028835d0f4a 0xea404887290cbe 0xd8400a811f05e6) (w 0x2ac08e8135022a 0x4a63618513027a 0x252445e8b9106d1 0x4f404f82110c26))))) (q (q (q (q (w 0x2ac01b810b0a26 0x184c03141898252 0x359c28a84f480c7 0x202c41989090e0a) (w 0x24d449b8205104e 0x210c2028d491776 0x4d432f806307d6 0x24439482f3027a)) (q (w 0x47c0c4811d0a26 0x4a408580ab002a 0x210c09280868313 0x173403183f7079a) (w 0x47439486130a8a 0x24d407040878cbe 0x20cc4018643120e 0x38632f8729185e))) (q (q (w 0x2bb46d589830405 0x63c69c4203960e 0x86c45683b70906 0x424173819d0886) (w 0x21443d380ed0772 0x23c423185530792 0x206c28a81db0d0e 0x125c12780210dda)) (q (w 0xddc19f822b026a 0x1ac42182f50cbe 0x24438285490182 0x3b64ca811d0432) (w 0x12c33681b3126d 0x21440ed86170d02 0x177c1068e050ac6 0x16407681098182)))) (q (q (q (w 0x236448188651046 0x151c10188e3117a 0x27c06080e10a92 0x474394822b026a) (w 0x21c035884305ea 0x4a408582190122 0x2ac0c4813d0a26 0x46202cc18902d6)) (q (w 0x16241e180910e52 0x4fc055811d022a 0x213c11c4087823e 0x16bc25488cd0082) (w 0x1bac2598dd51752 0x19c418481f70416 0x3d42c040ed890e 0x165c24380ed03e6))) (q (q (w 0x184c2a285cd018e 0x4fc0f0813d0386 0x21c08580150156 0x31e2898059028e) (w 0x80432f8da916cd 0x21c08580c70122 0x5408f814705e6 0x4fc0f08513023a)) (q (w 0x51a043c0ab00b2 0x21c02c8115026e 0x27c45e8948818f 0xc341bc806b07f2) (w 0x144c055814707c6 0x4f404380c70216 0xf14421405980b2 0xfd407188c90a4a)))))) (q (q (q (q (q (w 0x8bc57d84870116 0x1ffc56d82530b12 0x4743098be71266 0x27c08f8513027a) (w 0x15c40b4819280d7 0x2ac035835d0b12 0x164289807d025e 0x814248406b806e)) (q (w 0x152c23e87ed113e 0x4d414e86130a9a 0x4bc0488293027a 0xe3c0f6408785a6) (w 0x9d402887a700c2 0x8bc1fa808706ba 0x1ac04882ad0b12 0xb4c055811d023e))) (q (q (w 0x5dc289812f00fa 0xa42028c55100b2 0x73437f870504b6 0x224c3ff89090366) (w 0x24dc30883b7104e 0x210c73a89351266 0x104c20d88ad168e 0x5ac04882e307fe)) (q (w 0x47409a805101e2 0x4bc169813d0156 0x1462a8851300b2 0x353446f8e050aa9) (w 0x2f9c37f89331272 0x23ec02e810c80c3 0x12cc17281390082 0x58c07188c903ea)))) (q (q (q (w 0x10544ce4041890e 0x25ec0888db680bb 0x202c43a8d6b1086 0x19cc49a805d0132) (w 0xa9c15182c90f1e 0xedc199849317ce 0x3043c080410c22 0x1adc1128487013e)) (q (w 0x47409a868d006e 0x42c1158513027a 0x12a020c11f05e6 0xe2403086550c32) (w 0xa6c2a48547013e 0x18c00d8293055a 0x47c17980410122 0xb4c0558135002a))) (q (q (w 0x4f4028810b02ee 0x144c02c807d025e 0x38142f74041823a 0x9fc49c846b11be) (w 0x2f9c37f8b410552 0xb4c08e8135039a 0x42424b405d825e 0x238c45e88d910ca)) (q (w 0x3842a485470406 0x27c13b884305ea 0x104078816b0122 0x8ac16980ab026a) (w 0x16409e80510216 0x1f443df811d0a26 0x15740838db68083 0x210c46088750146))))) (q (q (q (q (w 0x7dc3d68cfd126a 0x27c30985450e3e 0x604066836915ee 0x19c4134811f0b96) (w 0x1f4409e85130432 0x14608580410f7e 0x18c2e68bad0f59 0x72a030c7290c26)) (q (w 0x2fd42a3800b16ba 0x20cc57c890916da 0x24d4499893717f2 0x47c0cb8a9f0036) (w 0x197c394810b026a 0x2e28988430122 0x333c13780dd0659 0xfac0058305176e))) (q (q (w 0x144048818100c2 0xe0c08e822b0216 0x1efc3e8813d0a26 0xeb2028c04107e6) (w 0x146020805107f6 0x18442e58e050c49 0x74c12c825704d2 0x1ffc46f854515b6)) (q (w 0x24d449989391066 0x3c408f81971aa6 0x210c04f812f026a 0x1f40858181030a) (w 0x1f4409e811d0a26 0xe0c02881770f7e 0x33140fa40638082 0x2edc667814501ba)))) (q (q (q (w 0x17403086110016 0x27c0c280630122 0x474115810b0302 0x144c3e8813d0706) (w 0x14402083f30f7e 0x333c75e82e88017 0xeb42c4822f176e 0x2e02083f30016)) (q (w 0x155401080e50219 0x177c2af863903c6 0x1fc4414886f0bb6 0xbcc41a878d1006) (w 0x1f3c00540218182 0x1dac6d08ada8017 0x94c02c807d025e 0x2ac0a3830d0316))) (q (q (w 0x144c005813f023a 0x13b44ca80a88083 0xfcc07983fb01be 0xc14005804d06de) (w 0x25467f40518082 0x2f5c3d783ff0862 0x14403e82d302ee 0x1041f9804d03aa)) (q (w 0x1f3c3df800b0a26 0x1366c2809e8083 0xb52028c6650d09 0x21bc1be897b0186) (w 0x23ac48286170096 0x32643d685490a8e 0x1b143b58bd71a9a 0x4d408e807d0206))))))))) (q (q (q (q (q (q (q (q (w 0x4fc0f082f3027a 0x144c097817705a6 0x47c00580150f9e 0x17608580ab0082) (w 0x17402cc7cf00b1 0x30f40df405d8f7e 0x2f9c57688f70c22 0x4743b58bd711c6)) (q (w 0xb4c09781770f9e 0x784289805d027a 0x164055800b027e 0x379c0f440598f7e) (w 0x24cc16b846b0ffe 0x2f9c5a086ff060e 0x17342a286130492 0x4fc02c83f30082))) (q (q (w 0x474085813d0016 0x36841f6405d8f9e 0x2d12030cbd70d0a 0xcd419d80dd0872) (w 0xc1c03081d511a2 0x764244406387e6 0x24cc5eb8d6b15f2 0x214c2988533126a)) (q (w 0x210c202875b1aa6 0x1f402e8063032e 0x16428987cf023a 0x4fc020811f026a) (w 0xb4c085813d0016 0x1763df8177025e 0x8dc44983ff1ddd 0x2e640928385102a)))) (q (q (q (w 0x42c2e68307038a 0x2b2c3df85130c26 0x17342a283f9117a 0x1efc289810b027a) (w 0x164183805d07e6 0x7ac0648b9880c7 0xee41b9838511a2 0x18c1f383df0f4a)) (q (w 0x17402c800b060e 0x1dbc16b82d480c7 0x14442dd828b049e 0xd442d8812d0256) (w 0x24cc49b88931212 0x15143098bf1197e 0x61c0f9406b8b9a 0xb1404184a10946))) (q (q (w 0x1e443d2862f0616 0x19c40ad8155070a 0x1d246a440838016 0x1e1c04180910e52) (w 0x2c08e813f023e 0x21e3e787bf0a26 0x242045c729163d 0x1ac043808b0106)) (q (w 0x144c03181971086 0x1743e7811d0f7e 0x10408f813500b2 0x42c09e800b027e) (w 0x1bfc231809680bb 0x2f5c5fc822d02ea 0x4745f38b41126a 0x16428986130f9e))))) (q (q (q (q (w 0x4f4005813f00ba 0x18e097817705a6 0x1ffc21c82b30d99 0xa640ea8933170e) (w 0x186391830700c2 0x144c030835d0765 0x1e9c169812f02ee 0x18c3e7835d023a)) (q (w 0x16402e87bf07e6 0xd9426c8d9c80c3 0x21d400581ad027e 0x10408f8cbf126a) (w 0x1f3c28980251086 0x16402e87bf00c2 0x961f981328017 0x184c1fe835d0021))) (q (q (w 0x144c012809f0016 0x1743df8061027a 0x75a005c7d100b2 0x30940914011865e) (w 0x48c56740258276 0xc7a020c6ed0792 0x195445c83cb1816 0x1665ac88bf1666)) (q (w 0x249c19486810f45 0x17646388c110de 0x17a030cb6f0b7d 0x1572031c3d503c6) (w 0x1761eb85e700ba 0xf5c2f380c300e9 0x20e2f281b080d7 0xbbc2b18b13081d)))) (q (q (q (w 0x21e2a48515004e 0x179c061805d00c1 0xbdc3c580531816 0xbb41c780ca80a7) (w 0x186209884280bb 0x22e1918b710f45 0x29204ac1e50499 0x358c41d88b502f2)) (q (w 0x31e3c582f1162a 0x31c192855712b1 0x1a24234846b0bba 0x23044058b0711be) (w 0x249c490892b104e 0xbc169817708ee 0x4f42ee81350ed2 0x78400585130226))) (q (q (w 0x2561bb8094818f 0x37944ac85490aa9 0xb4c0978177036a 0x2c089813d0bba) (w 0xbcc035802f0193 0x31c09f8095023e 0x1f1c00581130156 0x14c01387ee818f)) (q (w 0x14e3c582f705f2 0x2941d281a10085 0x22cc15789a90476 0x23bc49987fb10c2) (w 0xc9c18a884d11b6 0x3a44029806b1a9a 0x197c2ee83a703c2 0x273c1b18bbe8087)))))) (q (q (q (q (q (w 0x24cc20989a910a2 0x16442188db11de 0x1e2c17a82f705f2 0xddc32f81130bba) (w 0x19dc5df40538016 0x29642188e70826 0x1ac03a80c9079e 0x3ec04f80c100a6)) (q (w 0x10c09f83770bba 0x44c09e80910a26 0x14e0058769026a 0x11dc3cf80410f35) (w 0x22f4460809d124e 0x9f46b04041867e 0x358c04f8027008e 0x210c02087b90ab6))) (q (q (w 0x1e2c17a82f705f2 0x1af408985dd0156 0x106005837705da 0x14e05580c700a5) (w 0x81442a81c110d5 0xbbc36181db12f6 0x3a4400d80c9010e 0x1ac289865f026a)) (q (w 0xbcc03a83d5079e 0x2c089813d0bba 0x197c09e80c10042 0x2e0c19c88da8043) (w 0x3a40ce88430ca2 0x754711852f1176 0x3584016820f19ea 0xe3c07786910f0a)))) (q (q (q (w 0xb3402e804700da 0x14c08f8021013e 0x10c09f86bd05da 0x2ac09a87690a26) (w 0x244089813d0bba 0x863e3800b018e 0xb61bc80011085 0x8608587d70041)) (q (w 0x210a021c379013d 0xd9c04f80011696 0xd7c0558095027e 0x543eb80018a26) (w 0x2c1c0df40538042 0x24a44908bf911fa 0x177402ec477124e 0x1a5a036c00b0226))) (q (q (w 0x227c39f808788fa 0x6ac2a7804b03ee 0x7540ed88511352 0x22446d88ef1266) (w 0x44c2ee81350046 0x151c2a4809f0cbe 0x200c03680a50016 0xd9c09f82ed0082)) (q (w 0x44c2ee80ab013e 0x197c289801506be 0xb2020c00b0122 0x42c055804102d6) (w 0x144c0108015027a 0x863e380530fae 0x257c09f8ccd025d 0xb6005811312fa))))) (q (q (q (q (w 0x22fc02c839f0179 0x302c5ac863d10ce 0x2ccc02d87010f36 0x47408580ab026a) (w 0x10600581130042 0x4bc12988f713e1 0xb44af83bf11c6 0x210c1e48413061a)) (q (w 0x44c38083990f3a 0x209c01640538016 0x3040d7809e805b 0x249c016815f016a) (w 0x44c055870100a6 0x142c61b402d8016 0xc5202cc3a50516 0x248a02dc3cb00b6))) (q (q (w 0x112036c3d503c6 0x11618a82c10a92 0x249c41388c100da 0x3544035805900b6) (w 0xb408f82f313c2 0x44c38080ab026a 0x9a016c00b0a26 0x9e0f08d591092)) (q (w 0x8fc0af897d027d 0x1c0405583d70186 0xb202dc00b0226 0x10443989051266) (w 0xb60858021023a 0x3544035804500b1 0xb63e4802c8083 0x33341868abf025d)))) (q (q (q (w 0x2ac089813f028e 0x209c078800b002a 0x4740558053124e 0x11628980150042) (w 0x9a016c02d011e 0x202c41381e100a2 0x9c078813e804f 0x1e6c493806d00b6)) (q (w 0xb4085813d0bba 0x2ac010811d0e02 0x102028c00b0226 0x14408f82f31932) (w 0x209c055813500da 0x24a448489271182 0x17743cd8921160e 0x1c04016810b027a))) (q (q (w 0x144c0898021023a 0xdc09f40418016 0x1e6c493806d004e 0x27c380813d0bba) (w 0x44c08f82f300d6 0x34c4a480510016 0x249c46080ab0082 0x47438085dd0f36)) (q (w 0x4f408581130042 0x114013c00b005a 0x34c4a4804c8083 0x230401380150082) (w 0x4f42ee879b124e 0x1c0408580ab005a 0x2c0898021023a 0x34c554810a804f))))))) (q (q (q (q (q (q (w 0x2d240ab800b0226 0x1e6c49388271182 0x197c38080ab1a4e 0x42c06985d50122) (w 0x52408e800b0226 0x860058021004e 0x2a7c366828307b1 0x2bec2c483a0804f)) (q (w 0x85c1db402d86a6 0x30f42438afb03e2 0x14da020c6b106a6 0x1ec2022c393090e) (w 0x21c458384050aca 0x37cc1398e84809b 0xc4c47280130afe 0x30f2028c5ed046a))) (q (q (w 0xb7c18440538c52 0xc840fa405b95f6 0xb1c0d383b700d7 0x272044c0250782) (w 0x1c3c16c40a58ba2 0x12fc2d940bd86f6 0x22a060c54b0ba2 0x15b42b985cb016a)) (q (w 0xb6c1ba82ce8117 0xf04135831300ce 0x2f40128e3504ce 0x178c05f80748187) (w 0xfa2063c3cf05ea 0x209c16040c98e1a 0x17c49380b703c6 0x31c064879d02be)))) (q (q (q (w 0x2ac42183cf026a 0x260205bc00b0226 0x1d43fa8881029a 0x32464f85e31242) (w 0x1d61e782f50e1a 0x22045f1814d1c01 0x249c49088071066 0x1d43ce815f00be)) (q (w 0xe9440b885d016e 0x273c4c183a300e6 0xf3c47789331112 0x4d442182f50046) (w 0x2c32f80ab0226 0x69c18b806a80eb 0x33b2012c0c3004a 0xc418e831b1226))) (q (q (w 0xc6449886716b2 0x22e4236867f0aed 0x197c5ac80310be2 0x59c1d240319132) (w 0x22244e787b109d6 0xc446d88ef1266 0x20bc19386130cbe 0x327c3cf80c90686)) (q (w 0xe5c2898769026a 0x1c2c386813d0ba2 0x272018c00b0226 0xe9464c817d0182) (w 0x174402b80c9115e 0x1ec4443870b0e1a 0x10a035c613160e 0x32640ac811f017e))))) (q (q (q (q (w 0xf5c2e8819f024e 0x36d2021c00b0226 0x10c00581130066 0x22244e7806b0087) (w 0x24b45fc8b0711be 0xc449389211256 0x1da408981350e16 0x144c1cb86c30cbe)) (q (w 0x292018c00b027a 0xc542bb83a51932 0x2c0898135064e 0x15340be804a80d7) (w 0x137423386230126 0x31f44908887026a 0x1aa049c00b0226 0x1a0c0ed80930086))) (q (q (w 0x1ec4413806d0d0a 0x2484496873d0e7e 0x73c46d8933124e 0x184c0188e4918fa) (w 0x1b0c03a8397004a 0x4f405581130aa2 0x2c289865f0ed2 0x260c0ed8208804b)) (q (w 0x17c4448bc7139e 0x35458488ef1266 0x197c17a8023079e 0x24cc0dd8f368063) (w 0x23ea021cc790fda 0x195c56b82b710d2 0x186411183a50966 0x217402186110c2e)))) (q (q (q (w 0x327c2e5832b062a 0x210432f88a51762 0xa343d64043839e 0x1a1456b84cb139e) (w 0x2fe447e8b071992 0x249c4948921104e 0x1442080310086 0x197c01282d3025e)) (q (w 0x2ac08981350d1a 0x960058513027a 0x44a018c00b0c1d 0x2c08d40438016) (w 0x1d6005814880d7 0x37b2049c00b0769 0x2c0de409d8016 0x2de005843e814b))) (q (q (w 0x32037c00b00dd 0x2c1c5400d8016 0x9401780908017 0x172c01640bf8042) (w 0xb602180211762 0x153415d87390095 0x112c0208613039e 0x47c17989e1121a)) (q (w 0x330c09f81db012a 0x21d45838ccd1a76 0xb44938921104e 0x5dc05580430042) (w 0x24405f82d3025e 0x144c09e8021004a 0x1c40d083b0804b 0x19a41378e64805b)))))) (q (q (q (q (q (w 0x327408f4041861a 0x24cc3d8800707fe 0x30f2003c0430046 0x1aa038cbe70c22) (w 0x1ae3e38025804a 0x25642bb84490849 0xbcc04540bf85ea 0x1afc2c48041023e)) (q (w 0x4d405f88430086 0x22e36180d30086 0xc9c30880b11ad9 0x15dc3dd811f0096) (w 0x1c7c020854d0a96 0xc6c1c6884312b2 0x108c04583d7079e 0x220443a81350d7e))) (q (q (w 0x76c036892b11be 0x2fe432c813f08c6 0x6cc5a48c8b1806 0x24a448489210cbe) (w 0x1c0424f8927104e 0x4f406980430ba2 0x104148812e8083 0x6cc5a48c8b03b6)) (q (w 0x242441381350aa2 0x2484443892911fa 0x34c24f892700da 0x1060218701027a) (w 0x21d406d805b023d 0x474069849f124e 0x4f404887510086 0x94035811d0082)))) (q (q (q (w 0x1ba02dc0210156 0x104048805b052a 0x47401280d30042 0x472012c0ab00d6) (w 0x9402187010fae 0x16e3eb80248083 0x864490804d023d 0x10c42181470732)) (q (w 0x13608e85130156 0xe4c2c386b700a1 0x7e440840518042 0x1a1420088eb0aee) (w 0x262035c2f303c2 0x98403585bb02e2 0xcac177832710ba 0x161c2e585d70bb2))) (q (q (w 0x1ae1cb80110d86 0x20ac18a84dd1375 0xc944f0878700b2 0x2c1c44386851ab2) (w 0x209c40588751212 0x1e6c49389291242 0xbcc081806b07ae 0xf2463b895f023e)) (q (w 0x14409f81e100be 0x440268397034e 0x16c08e80750726 0x10c09a804100c6) (w 0x942c385130156 0x1c403a40418042 0x994499805b023a 0x842a88041025e))))) (q (q (q (q (w 0x19040558043026a 0x3052020c513004a 0xbac2b0404d8826 0x3e4278803080a3) (w 0x4c0a081f506fe 0xccc018c8e9034e 0xf940d382c30102 0xedc018405991d2)) (q (w 0x3ac3d640319926 0x18e07f838680bf 0x11fc24188ad1939 0xde403b884280d7) (w 0x1b669983b701ee 0x66409080471a19 0x1b41c38081031a 0x34cc2c68c110a4e))) (q (q (w 0xeea023c35f01ee 0x9bc068804f06ea 0x1ac2c4857d076e 0x27c1b3813f002a) (w 0x182027c0ab00b6 0x18a003cc9d000e 0x91c57a857d0a76 0x1c35e806b0b12)) (q (w 0xd9c09f804f0c26 0x540108047013e 0x4f428980ab00b6 0x52003c7c70fae) (w 0x1f1c02d80070002 0xebc05540018fae 0x32746788020800f 0x14a43cd4047883e)))) (q (q (q (w 0x38c1de404f8baa 0x1e6c2ea8a3e80b7 0x403a406198fa 0x1043e4802480c7) (w 0x2efc2c48068804b 0x9400a841f06be 0x840128015008e 0x24415581e1027e)) (q (w 0x408e80d30086 0x197c69384630156 0x17440488001023a 0x4f4021806301a6) (w 0x3614003813e8083 0x104012801501e2 0x43e48074800f 0x24cc0d24001800e))) (q (q (w 0x12341ad80230afa 0xc3406882211086 0x22b41e380130f1e 0x842c38393123e) (w 0x1c1af80ab0086 0x144c01280150002 0x60038001011e 0x1ec4f140078632)) (q (w 0x4182899518ae 0x406f842c802b 0x8e2e881508043 0xe0fb83ff0005) (w 0x14b2012c37b1095 0x3241d240418642 0x2ac40a98aa8808f 0x1c0114063800e)))))))) (q (q (q (q (q (q (w 0x140415885748047 0x1b6272800080d3 0x912037c1810001 0x90c05784810076) (w 0xdbc10f867109c6 0xee00086af060a 0x1c60eb81c711c9 0x52c07f81f305f5)) (q (w 0xa240f7407795f6 0x1ee000836f060a 0x1e42022c59b0089 0x20600083051cd2) (w 0x60a045c5cb07b5 0x1d445d980170902 0x5e00086b70ce2 0x84204cc2bd0001))) (q (q (w 0x82c56c4037806e 0x9b43d082db0d62 0x19c404c8cbd0306 0x204cc0010e86) (w 0x10f400040ab87e2 0x2c660e8000815f 0x2c6c2c2841d1895 0x41b7830506b2)) (q (w 0x121c19983ee817f 0x30e06780008183 0x912020c7470081 0x742063c0011cca) (w 0x79c0498161184a 0x21418b832103ea 0x24e6c681aa810b 0x32e000830503dd)))) (q (q (q (w 0x336000821304f1 0x1c7c0e7837b00d1 0x429f84750f0a 0xa942b5833c80d3) (w 0x1a9c255827b0482 0x120408b84710efe 0x38fc03f80c5103e 0xf415a88cb00d2)) (q (w 0x406682ed0d62 0x129432d807e807b 0x1adc2c480c302e6 0x39cc00040698002) (w 0x393416e8356818b 0xc1435f842f16ae 0xc1c04440cf8002 0x2044c00107ba))) (q (q (w 0xdc400040d1870a 0x3761c1800081ab 0x2070c3dd0001 0xcdc00040e3860e) (w 0x3ae003836c81d3 0x2076c3350001 0x35c00040ef860a 0x36606c800081af)) (q (w 0x2078c36f0001 0x204c00040f396e6 0x3e65c3800081eb 0x207dcdb30001) (w 0x39f400041039a32 0x4267698000820f 0x2086cd710001 0x34040004111868a))))) (q (q (q (q (w 0x4561ca80008227 0x2054c0a90001 0x2c8c000407f80fe 0x4661878000822f) (w 0x208dc2450001 0xcc40004121912a 0x4a613180008247 0x2095c2330001)) (q (w 0xa3c00040a18142 0x4ce37a8000825b 0x209bc97f0001 0x10d4000413983ba) (w 0x50643680008277 0x20a2c2310001 0x2400041478722 0xae01580008013))) (q (q (w 0x2059c0b30001 0x20dc0004149853e 0x54673c8000829b 0x20a9c1a90001) (w 0x7c0004155832a 0x55e15c8000803f 0x204bc0970001 0x1c01340398072)) (q (w 0x9e1428000800f 0x1022000c0df0001 0x38c3c840df8cf2 0x187420687b082b3) (w 0x57e63480f482b7 0x4e405080b30275 0xc5c0d340b38222 0x9c409940f581ea)))) (q (q (q (w 0x1b440954111882a 0xa2026c0e1009a 0xa60708129082e 0x5640ab86d101bd) (w 0x14206fc0e301c2 0x139c0d3813b01b2 0x53200fc2eb003e 0x14633880e30272)) (q (w 0x4a60ec85771219 0x4e403f85ff028d 0x50c01c412b81c6 0xc4066867301f2) (w 0x38407186b101ba 0xdec1aa82228063 0xedc0cd80c68073 0x3bc03f837b04de))) (q (q (w 0x31840018b8a819b 0x1408988ef1266 0x3bc2898015025e 0x334021809101e2) (w 0x228c04340039086 0x2e8c1a4844503ee 0xffc2038bf9177e 0x1be41a089270c32)) (q (w 0x4bc169800508ee 0x31c281853b0082 0x144c035826f076e 0x3bc09e80910cbe) (w 0x42c2ee804301e2 0x21200ac043027a 0x5442140418e8e 0x95405440158006)))))) (q (q (q (w 0x48406388ad0236 0x17407880ef0082 0x4f4001810b0bba 0x1fa001c043002a) (w 0x5600180c3004a 0x229422a89830119 0x2d6459989351b72 0x2eec43988750e7a)) (q (w 0x80420283650d92 0x9602181350036 0x4fc01280c5013d 0x4f42898091002a) (w 0xc0cb811f1086 0x11346a282ee802b 0x2da2020c043026a 0x2fe441985ab08a2))) (q (q (w 0xd244518041124e 0x260c6d587b106d6 0x197c041801b080a 0xdaa02ec043026a) (w 0x10442885151b86 0x2fe44198b3311be 0x17449a89331272 0x177432f801b0106)) (w 0x10200dc043026a 0x20c043114a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1035928530884796569),(1,76775681912123552678994010),(2,128658296529007),(3,4259935082890376304497749189822945793786740740),(4,8670992145571980476603),(5,1008927826257346651),(6,140203437547703),(7,520012608485546825750212538089488433618981),(8,15503990874),(9,13825851550),(10,76775681912123554490957914),(11,140203505017001),(12,4612122919274396926029),(13,314467903397392855232890159129),(14,1044962120230682792),(15,72846562344939213366665403),(16,1035945024565870745),(17,15495837047794686451716),(18,314467903397275759443219652633),(19,579414578224627323079304085655),(20,129205636915359),(21,67707852614107422505812117),(22,479136183784248837468347737588440760524804),(23,16175161575),(24,596757829619405433239225311322),(25,115457101750639501997621278),(26,1787965339641208836),(27,1058472918240272474),(28,999916229023522906),(29,132506923622583),(30,4888632707160365329887963154194529),(31,1148518522240229545),(32,1747605569139286075),(33,124),(34,1044962122311409877),(35,37782953604471292107653124),(36,11275534473),(37,2877989338365145890834),(38,12550856872),(39,37782916783065481429532698),(40,129208119943337),(41,140203236532437),(42,1531274456948449348),(43,1842014031989407748),(44,40047740031341847195542827929810829402),(45,15502925847),(46,945824577209269469580454453298),(47,38388006954238242632458325),(48,14020534418892412256347),(49,7708157486396638372913217402142724),(51,13691617436),(52,9371986444117972795561),(54,17114259609),(55,1384601),(56,16175128801),(57,222656339492894),(58,17047617766),(59,9372004462364772982875),(60,131957033582760),(61,1062978720179347546),(62,131957099847791),(63,117111680024745),(64,15503892663),(68,132506923262042),(69,8523409189080174624861),(71,17114652897),(72,1884262),(73,596743320775359919987010904228),(74,132506654793897),(75,8855477610054105465000),(76,132506923622490),(77,38388006967741344731799556),(78,1080994217731006676),(79,1245208),(80,12550742180),(81,38386973855495973406957600),(82,25502244924),(83,127242468005662085500534803),(84,64079857643127574895984791),(85,11275575449),(86,13356212885382383886439),(87,15772475586),(88,1851575),(89,1085496717108273321),(91,16108069021),(92,25692219515670119061856277),(94,8892389106552183152730),(95,127008492675222),(96,127005875232858),(97,14295679155),(99,13825925294),(100,1769983380348436484),(101,127007418941623),(103,9408812372221721239721),(104,1515673),(105,2089050),(106,12416639145),(107,14295441557),(108,14295474325),(109,17114652855),(110,1515689),(111,1058463022971158618),(112,1548475),(113,1532083),(116,103366442500244),(117,171527639466008),(118,103366442500260),(119,1499315),(120,1515703),(121,17114259606),(122,72846008726417827861626970),(125,12282282137),(126,106664910143639),(128,1040448624126091416),(129,14295793817),(131,124806919127188),(132,14295720089),(133,1736788),(134,13356163230),(135,56826413423918640950165658),(136,15772115119),(138,1040456320841744532),(139,17114292378),(140,1040456322788032680),(142,1966192),(143,1490998),(144,13825925273),(145,71032767697063558201680036),(148,1022658461953292552515971489796),(149,1013428677709881513),(150,1035928530884771993),(151,1917034),(152,940872817863784683876055998468),(154,5),(155,1892515),(156,12550742179),(157,102815881248916),(158,1835104),(159,1376296),(160,129206912041109),(161,873801142919979098),(162,120960776315042),(163,990910679573176482),(164,15772475579),(165,129208120254647),(167,15827743316089871400992),(168,14765695129),(169,7859186777094421291157),(170,1058470721297547448),(172,1851579),(173,1720444882751250463),(174,72544035616009244175040664),(175,72846045628913724291244184),(177,15503966358),(178,563009333156814868),(182,16175128729),(183,4612172461069321281586),(187,1917027),(189,1612349146650714147),(191,4694826836850793144905114580868014365527465988),(199,129206509404355),(200,9371981919625543401554),(203,12483739699),(218,1053965466496311332),(231,4686036005156035502171),(235,15503991006),(239,195720250761257),(243,1058467972988395610),(253,227054654545955),(254,309519165776215360380472844292),(255,1612358492499599401),(259,1058472920320860250),(261,100067035119783),(266,4612194985665333264454),(268,129208119910569),(270,4686036005155095937084),(271,8560329682882506670243),(275,119989835609852520901795844),(276,29319919523413264909443097),(286,8633923006042299736223),(289,132506655146191),(293,104575551798932478733279283),(296,104576769284041344838918215),(311,100617260753065),(320,309519166034514816707214950404),(325,1765480880501809182),(357,15100919966),(361,1917037),(368,571996610686721521227194974366),(375,1747438439814627332),(388,130857656180902),(392,9408897950511454011578),(395,14966972506),(403,1783467236833591300),(405,1823999633479925764),(412,229263878889564),(416,4686036005156035461182),(420,224855362748446),(421,1004406083547447455),(425,132506655146197),(445,121510330736730),(461,948299853193923863182257569851),(465,217708537167902),(486,38387453493360439895416858),(496,1751936541212688388),(508,1022595298863129988764430721109),(531,1787965338231652356),(537,14056990994651775721527),(547,378345254753460293),(554,1711436584387567645),(562,1148547113099706555),(571,208922913775708),(591,1711436585461620827),(617,1823994135250616324),(647,314460346836157933512206548996),(649,2080894),(666,1513262256791076940),(668,8486524692189158899862),(699,1787979085415464964),(722,562164749229097570219685738814962668101636),(733,213861655527428),(768,4612194985665668808784),(785,37782916796577929981739082),(805,264946674236686412472698241028),(872,11476992165),(892,4686036005155968368732),(897,37782916783066031587999818),(899,1148548762367074473),(932,14130701413051953242153),(939,140203773485214),(1043,3449189),(1049,231453774987314),(1055,127008827957397),(1057,1523770),(1058,213860246675522),(1064,12987079838376688607257),(1065,572019282264277054),(1067,3219755),(1082,3449143),(1088,3383611),(1091,3383643),(1094,1148547113099706558),(1097,3416411),(1106,208915598680141),(1120,3449173),(1121,7748648061243099940566988172492855),(1135,3514721),(1150,3481963),(1156,3481969),(1212,38387564232380472663433271),(1214,127006143865001),(1217,1720444883153936415),(1253,819753550150434983),(1305,13577366650333441122352),(1359,1720444884026351671),(1364,1531292598890307604),(1373,8781708649255677542556),(1383,103366643867802),(1389,1630365194897940522),(1397,195720318345252),(1405,15503892630),(1411,3383679),(1433,3416445),(1447,210015244378174),(1451,855785096552456355),(1456,140203236434094),(1477,1720444883825385534),(1495,102266259726501),(1496,208915598762076),(1506,1711436585126076501),(1510,11437260581316170539030),(1528,4685914399168258334775),(1532,3449191),(1535,13208364209366475661353),(1552,3121505),(1554,132507057873052),(1566,15503966421),(1579,15772180658),(1580,11585127268431583174682),(1583,4612194985665668710460),(1591,14497136735),(1595,1058450378654703779),(1598,1711436585126076507),(1612,1720444883153903647),(1631,1720444882952609847),(1632,131957099831405),(1633,195720318378052),(1644,1630365194897940554),(1659,11437260581316170539046),(1665,14020088508102268952661),(1671,1711436585126027349),(1682,13208440772759499759657),(1683,563012082405703748),(1693,195721459228708),(1696,12986944728738600050713),(1698,208915598368813),(1704,1720444884227645487),(1705,14093884491596361588791),(1730,15503646873),(1732,125736254805352517990801458),(1742,11437553315291949621270),(1774,14094370921041806483550),(1803,1711436585058967637),(1814,132506654990502),(1828,1878069771338784859),(1832,8523395661787611512982),(1836,7342702750563246543845719276347490),(1902,1711499815500619836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475392 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x42c037801b013d 0x1cf4422401b827a 0x2ffc34985470082 0x24cc5fc88331666) (w 0x4fc100805d126a 0x65c00a810b0036 0x144c4218003023e 0xe09e80910cbe)) (q (w 0x104c567815f0099 0xe200ac10901c2 0x54c11e802b01ea 0x3a41bd80bd028e) (w 0x37409c80a100fe 0x6e00180e101c6 0x11dc05285e3000d 0x197c09782d3000a))) (q (q (w 0x249c45288fb0122 0x2fe449a81350086 0x4fc06f812f1a4a 0x24400a811f0036) (w 0x1e001813d0a26 0xffc47e80ad077d 0x1423b8b8b1252 0x38c048812f05a6)) (q (w 0x6e07080890086 0x24cc599808908ed 0x1c08585dd0036 0x10c289813d0006) (w 0x2ebc04940038fae 0x31c3a384c30dce 0x19406e82ed04de 0x1e077807f0e1e)))) (q (q (q (w 0x144c09780050df1 0x41405140058086 0x81467b834d01d6 0x324177887d07c2) (w 0x392445284551a8a 0x24d449988751666 0x101465f854d0a96 0x1c08f81970322)) (q (w 0x184c00280910456 0xc09e85d10a26 0x1e02181351086 0x143c49581a3029d) (w 0x260c3d880330262 0x10c09a870b0e1a 0x115401680468037 0x24cc49c8b3311be))) (q (q (w 0x4d4386870b0036 0x4a41d1401b8086 0x260c3d88aeb0496 0x24844998827110e) (w 0x197c63e8e49124e 0x1cfc39e86130ba2 0x1cfc00d8043026a 0x210c30985d10e7a)) (q (w 0x94400d402b8086 0x7fc0bd868f0aee 0xf4c5fc8893064e 0x1c3438589351266) (w 0xac0e787ad043a 0x210c30985d10cbe 0x27a00dc043026a 0x4f4048801b0042))))) (q (q (q (q (w 0x2a00dc13f0a26 0x40c0a880ab09f6 0x47c0cb8025013e 0x1da4003813f0036) (w 0x144c001813d0122 0x140c25f40079086 0x1c3445480c70c46 0x11a405c842704de)) (q (w 0x2aa402a83030602 0x27c46088330452 0x197c03780230032 0x3bc2a286130ba2) (w 0x10c289813d0216 0x2ac55d400b826a 0x14e43a380ed0392 0x3dc0908001025a))) (q (q (w 0x607880ef01f6 0x874419839d0799 0x197c04f802b0046 0x210c09e86130ba2) (w 0x4d4021810b0a8a 0x644005813f0002 0x210c003810b0a8a 0x1436180910ed2)) (q (w 0x4f42e885130c26 0x1b9a000c0430006 0xa436880130012 0x7c33b81550246) (w 0x1e05980e10222 0x3644998ddd0275 0x1bb461287111c92 0x1eb2004c0430c26)))) (q (q (q (w 0x1624003400b8e92 0x4fc005871f0012 0x197c00a811f0166 0x18a003c13d0c26) (w 0x24845e288a50e1a 0x1c08583f9117a 0x41cb80e301c2 0x4f42e88613000a)) (q (w 0x4d400185130122 0x3962000c7d70086 0xd0449483ff11fa 0x38c08585dd178a) (w 0x1f1c00040038086 0x3542c480ce8003 0x4f4068803c800b 0x1f5c00085130212))) (q (q (w 0x4541a940078086 0x1c06b800101a2 0x37401e40078f8e 0x10c000813d0a26) (w 0x3c408c80b08013 0xce2005c0090002 0x4040a28d890b96 0x264021811f0b12)) (q (w 0x210c20281970002 0x27c09f811f06ca 0x16ec5f84013800e 0x39417783270aee) (w 0x22946a2845503f2 0x21d45998347179a 0x184c65f89351266 0x10c09a8365080a)))))) (q (q (q (q (q (w 0x2c08f81970026 0x210c2898007013e 0x1f5c004813f027a 0x9a005c0150013) (w 0x56409b8afb0ce6 0x2c07080138292 0x1f5c00080070012 0x2a472840078f8e)) (q (w 0x32c0608e2d062e 0x87c6c28007012a 0x3c407780010d5e 0x2e0b680008013) (w 0x58c351883f020d 0x2a7c0ea86110e3e 0xc442181b5197e 0x47c24386af01ba))) (q (q (w 0xbc23b8921160e 0x42c09e85dd0002 0x34c0048513000e 0x16c6ce40158086) (w 0x1aa200cc001197e 0x19d438f8143021e 0x210c07080590006 0x4fc00e83650032)) (q (w 0x248443a8b07002a 0xb4c0bb8477124e 0x144c243802f025e 0x4f42ee80d3023e) (w 0x435780070216 0x10c004800b013e 0x2403880008013 0x401d82d28013)))) (q (q (q (w 0x32c08a82428017 0x2d40788001012a 0x10c003810b02ca 0x2005c00b0012) (w 0x12a00ac2d3005e 0x1ce458384bb1932 0xbfc17e87030e76 0x5bc30981cf1242)) (q (w 0x4bc0bb85131c2e 0x1514000802f0f8e 0x1c08580090baa 0x4f400a800b023e) (w 0x600080710086 0x403a4007823a 0x3f40c780c68013 0x3c4077803f16ae))) (q (q (w 0x349c23180f3083e 0x4f42e880910cbe 0x10c00480d30f92 0x15e4256400b800e) (w 0x1243ab87bb0af6 0x2c03c80f701fe 0x24432f8d2708c6 0x4f42e8841f01e6)) (q (w 0x10c00480d30f92 0x502005c0070002 0x1624061857318ae 0x7f4693810b08c6) (w 0x34c3e4813d0ba2 0x10c003865f023e 0x2440058009026a 0x248430a85a48017))))) (q (q (q (q (w 0x175409e80610502 0x3fc08582cb0a8a 0x3cc13780051086 0x330406980ef001a) (w 0x10c0038135025e 0x14cc22340058002 0x180410a8d270a62 0x1c09e85d103fa)) (q (w 0x47c3e481350086 0x240698005002b 0x4bc39086671982 0x402180910016) (w 0x118c0ae4005800e 0x17443008d270a5e 0x330400480d3027a 0x2c09787210cce))) (q (q (w 0x1c02180010122 0x1b407f810d0f92 0x54002800901e6 0x199c660800901a6) (w 0x244005812f0e42 0x160008043000e 0x2600387010085 0x2e0028219006d)) (q (w 0x1a200ac2190009 0x1435b8671008a 0x10c219849e8033 0x5400c401b800e) (w 0xeac1e8825e8033 0xa2c0bf885718b2 0x32fc0fd815b169e 0x101400d8d51153e)))) (q (q (q (w 0x220400a811f032e 0x343c4938921160e 0x210c00c810b0a8a 0x2c28980090d86) (w 0x14400381350086 0x2e0028017000a 0x560028207015d 0x1e4200bc0770009)) (q (w 0x1433880198186 0x79a00ac015002e 0x1ec065809d062e 0x5e002800101e2) (w 0x31bc1b28597013d 0x5c08f8cbf1186 0x249c4908875160e 0x44243813d178a))) (q (q (w 0x1c04005813f0ce2 0x1c02180050216 0x5e00a88430a26 0x52c09e86130135) (w 0x1c09a80430216 0x18440eb401d800a 0x47c00d8cbf027a 0x24845838843003a)) (q (w 0x42c38080171a1e 0x10c0028513002a 0x560028149000e 0x6400bc0db0009) (w 0x6600280150ce2 0x108421c89cb01d9 0x19c55d888d0542 0x188c05b84f30c22))))))) (q (q (q (q (q (w 0xc4410584b30dca 0x1d4433884870612 0x5c00c810b0a8a 0x1c04069813d0016) (w 0x10c0008005002a 0x6600a87c9000e 0x11941a58c7705c1 0x19c407081110832)) (q (w 0x6407180150016 0x2e00a8017000a 0xc5c61e4015825e 0x5e00280f10196) (w 0x340c2ee8c2110a1 0x1f4008813d0502 0x2fc07b809f0a26 0x10c07880cb062e))) (q (q (w 0x409a8007002a 0x5c085800b000a 0x660408004802f 0xf4c45b853518bd) (w 0x95c25b864b0692 0x336430e861304b2 0x248447e85a50d9a 0x15142ea8d0f1252)) (q (w 0x32c00c85030216 0x5dc289807d01e2 0x10c0038843002e 0x4d400280010012) (w 0x13200bc00b002a 0x5e00b800512fa 0x22bc25e850512f1 0x3b746a283d300ae)))) (q (q (q (w 0x214c599845309be 0x1014499839b0682 0x47c289807d1aa6 0x540008177002e) (w 0x10c09a8009000e 0x42400940198016 0x6442180e1002e 0x4409e4013800a)) (q (w 0x1f40bb80130006 0x6442180e10a26 0x140008009002a 0x16a442940038016) (w 0x354c202839b0682 0x5c08f851300fa 0x5400381770006 0x400580090086))) (q (q (w 0x4240458bb08023 0x1f400181cf027a 0x4442180170a26 0x10c0028009002a) (w 0x34ea009c00b0002 0x23f458381df001e 0x24a449088271212 0x4ac09f8013124e)) (q (w 0xc0e7813d0b36 0x44421851300fa 0x10c0048007002a 0x5ba007c00b0002) (w 0x23f40bb8cd9044e 0x18741d18d0f1252 0x47c2ea83410816 0x3c085805f0c36))))) (q (q (q (q (w 0x144c001801700fa 0x240218015026a 0xe000800b000e 0x23c09e400f81a6) (w 0xc002849f0023 0x4e0038043001e 0x40298707012d 0x118c000c003000a)) (q (w 0x249c413871f1986 0x4e00a80090026 0x118c09e85d11a4d 0x3c0bb800100a6) (w 0xc00280070086 0x18546a040018016 0x3614025813d013e 0x210c0cb8303011e))) (q (q (w 0x14007810b0baa 0x13a00bc0430006 0x106409287bb0c22 0x240218545022e) (w 0x1c7c00b8003001e 0x24ac46f87270e4a 0x5bc0dc8d2708d2 0x249c4138d3b02ee)) (q (w 0x4c08585d508ee 0x540058009000e 0x2009c00f0086 0xc0028b610eba) (w 0x3c30a82808003 0x540218135000e 0x151442185a50022 0x11dc00981771242)))) (q (q (q (w 0x4d4000810b0baa 0x2400a8003000a 0x160058043001e 0x39c09380bb014d) (w 0xd4039832b09a6 0x97408f885d10b2 0x6dc25c8397001a 0x33641548287000a)) (q (w 0x23f469d8a3315b6 0x138423488271212 0x180469389271252 0x42c2a285d508ee) (w 0x3c00981770002 0x540058003026a 0x48043000e 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h100 h105 h107 h114 h122 h123 h125 h128 h188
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
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475392 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,(R Z4045 u60 60),Z907,Z907⟩,Z1545,Z2367⟩,⟨⟨(R u71 Z311 71),Z3589,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1063 6),(R Z4166 u60 60),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1775 100),(R u50 Z2560 50)⟩,⟨⟨Z521,Z3824,Z521,Z521⟩,(R u57 Z1234 57),Z1952,(R u50 Z2764 50)⟩,⟨⟨(R u7 Z703 7),Z3947,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1411,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3427,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z942,Z4071,Z942,Z942⟩,(R u96 Z1569 96),(R u107 Z2409 107)⟩,⟨⟨(R u1 Z379 1),Z3645,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1102 70),(R u100 Z1839 100),Z2639⟩,⟨⟨Z578,Z3873,Z578,Z578⟩,(R Z1291 u58 58),(R u71 Z1997 71),Z2807⟩,⟨⟨Z746,Z3976,Z746,Z746⟩,Z1440,(R u100 Z2264 100),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z141,Z3486,Z141,Z141⟩,⟨Z980,Z4117,Z980,Z980⟩,(R u128 (R u96 Z1629 96) 128),Z2435⟩,⟨⟨Z437,Z3710,Z437,Z437⟩,(R u71 Z1144 71),Z1880,(R Z2695 u114 114)⟩,⟨⟨Z622,Z3900,Z622,Z622⟩,Z1328,(R u100 Z2054 100),Z2829⟩,⟨⟨Z814,Z4003,Z814,Z814⟩,(R Z1477 u125 125),(R (R Z2323 u105 105) u125 125),(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3546,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1028 u5 5),(R Z4144 u60 60),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1687 u105 105),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z473,Z3763,Z473,Z473⟩,(R u96 Z1191 96),(R u6 Z1918 6),Z2745⟩,⟨⟨(R u70 Z668 70),Z3929,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1377,(R Z2142 u58 58),Z2854⟩,⟨⟨(R u50 Z860 50),Z4023,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1510 96),Z2343,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3382,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,Z4052,Z919,Z919⟩,Z1550,Z2377⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3598,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1071 6),(R u107 Z1783 107),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R Z549 u44 44),Z3829,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u121 Z1251 121),(R u7 Z1967 7),Z2768⟩,⟨⟨(R u71 Z717 71),Z3957,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,(R u107 (R u100 Z2251 100) 107),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3437,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z950,Z4075,Z950,Z950⟩,Z1573,(R u107 Z2414 107)⟩,⟨⟨(R u65 Z396 65),Z3665,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1113 7),(R u100 Z1847 100),(R Z2645 u123 123)⟩,⟨⟨Z590,Z3877,Z590,Z590⟩,(R Z1295 u58 58),(R u71 Z2003 71),Z2811⟩,⟨⟨(R u96 Z771 96),Z3980,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1453 u61 61),Z2281,Z3211⟩⟩,⟨⟨⟨Z188,Z3505,Z188,Z188⟩,⟨Z998,Z4121,Z998,Z998⟩,(R u1 Z1647 1),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z450,Z3733,Z450,Z450⟩,(R u71 Z1152 71),Z1886,Z2713⟩,⟨⟨Z633,Z3906,Z633,Z633⟩,(R Z1345 u59 59),(R u57 Z2074 57),Z2836⟩,⟨⟨(R u65 Z830 65),Z4007,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1481,(R (R Z2328 u105 105) u125 125),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3566,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z4154,Z1037,Z1037⟩,(R u50 Z1701 50),(R u57 Z2502 57)⟩,⟨⟨(R Z496 u43 43),Z3780,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1202,(R u6 Z1924 6),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z676 70),(R Z3933 u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1398 u32 32) u60 60),Z2158,Z2859⟩,⟨⟨Z873,Z4028,Z873,Z873⟩,Z1514,Z2351,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z4058,Z926,Z926⟩,(R Z1558 u32 32),Z2382⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3613,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1077 6),(R u100 Z1828 100),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z553 u44 44),Z3837,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1258 121),(R u7 Z1974 7),Z2783⟩,⟨⟨(R u71 Z726 71),Z3968,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1419 96),(R u107 Z2255 107),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3454,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z962,Z4084,Z962,Z962⟩,Z1579,(R u107 Z2419 107)⟩,⟨⟨(R u65 Z411 65),Z3689,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1122 7),(R u100 Z1851 100),Z2680⟩,⟨⟨(R Z602 u5 5),Z3881,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1307,Z2019,Z2815⟩,⟨⟨Z787,Z3985,Z787,Z787⟩,Z1459,(R Z2299 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3512,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z4135,Z1003,Z1003⟩,(R u1 Z1655 1),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z457,Z3746,Z457,Z457⟩,Z1158,Z1895,(R Z2726 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3910,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1362,Z2117,Z2843⟩,⟨⟨(R u65 Z837 65),Z4011,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1490,Z2332,(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3572,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z4158,Z1045,Z1045⟩,(R u100 Z1721 100),(R u121 Z2525 121)⟩,⟨⟨(R u107 Z504 107),Z3787,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1216,(R u70 Z1940 70),Z2755⟩,⟨⟨Z686,Z3937,Z686,Z686⟩,Z1403,(R (R Z2166 u105 105) u122 122),(R Z2882 u52 52)⟩,⟨⟨(R Z895 u114 114),Z4032,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u96 Z1519 96),Z2358,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z4062,Z933,Z933⟩,(R u96 Z1564 96),Z2392⟩,⟨⟨Z368,Z3635,Z368,Z368⟩,(R u70 Z1093 70),(R u100 Z1832 100),Z2623⟩,⟨⟨Z563,Z3854,Z563,Z563⟩,Z1269,(R u71 Z1988 71),(R Z2801 u114 114)⟩,⟨⟨(R u71 Z732 71),Z3972,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1431,(R u107 Z2259 107),Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3470,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u52 52),Z4088,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u128 (R u96 Z1620 96) 128),Z2424⟩,⟨⟨Z425,Z3697,Z425,Z425⟩,(R u7 Z1129 7),Z1866,(R u100 Z2690 100)⟩,⟨⟨Z613,Z3885,Z613,Z613⟩,(R Z1319 u122 122),(R u100 Z2038 100),Z2820⟩,⟨⟨(R u1 Z800 1),Z3993,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1466,Z2304,Z3257⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3521,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1019,Z4139,Z1019,Z1019⟩,(R u65 Z1673 65),(R u128 Z2473 128)⟩,⟨⟨Z466,Z3758,Z466,Z466⟩,(R Z1184 u32 32),Z1905,Z2736⟩,⟨⟨Z656,Z3921,Z656,Z656⟩,(R Z1372 u123 123),Z2135,Z2847⟩,⟨⟨(R u50 Z849 50),Z4015,(R u50 Z849 50),(R u50 Z849 50)⟩,(R Z1502 u32 32),Z2339,(R u128 Z3311 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3579,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1055 u69 69),(R Z4162 u60 60),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1746,(R u121 Z2532 121)⟩,⟨⟨Z512,Z3803,Z512,Z512⟩,(R u57 Z1226 57),(R u70 Z1947 70),(R u50 Z2759 50)⟩,⟨⟨(R u7 Z695 7),Z3942,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1407 96),(R u107 Z2203 107),(R u128 Z2887 128)⟩,⟨⟨Z900,Z4040,Z900,Z900⟩,Z1525,Z2362,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,Z4046,Z911,Z911⟩,Z1546,Z2368⟩,⟨⟨(R u71 Z312 71),Z3591,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1065 6),Z4167,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u107 (R u100 Z1777 100) 107),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z527,Z3826,Z527,Z527⟩,(R u57 Z1235 57),Z1958,(R u50 Z2765 50)⟩,⟨⟨(R u7 Z704 7),Z3948,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1412 96),(R (R u107 Z2221 107) u123 123),(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3432,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z945,Z4072,Z945,Z945⟩,(R u96 Z1570 96),Z2410⟩,⟨⟨(R u1 Z385 1),Z3651,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1103 70),(R u100 Z1841 100),(R Z2641 u123 123)⟩,⟨⟨Z579,Z3874,Z579,Z579⟩,(R Z1292 u58 58),(R u71 Z1999 71),Z2808⟩,⟨⟨Z752,Z3977,Z752,Z752⟩,(R Z1450 u61 61),Z2265,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3491,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z981,Z4118,Z981,Z981⟩,(R u96 Z1634 96),Z2437⟩,⟨⟨Z440,Z3712,Z440,Z440⟩,(R u71 Z1146 71),Z1881,Z2700⟩,⟨⟨Z625,Z3902,Z625,Z625⟩,Z1333,Z2061,Z2833⟩,⟨⟨(R u65 Z821 65),Z4004,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1478 u125 125),(R (R Z2325 u105 105) u125 125),(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3550,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z4145,Z1032,Z1032⟩,Z1693,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z474,Z3775,Z474,Z474⟩,(R u96 Z1194 96),(R u6 Z1920 6),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3930,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1378,(R (R Z2143 u44 44) u58 58),Z2855⟩,⟨⟨(R u50 Z863 50),Z4024,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u96 Z1511 96),Z2345,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3384,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z4054,Z921,Z921⟩,Z1552,Z2379⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3602,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1073 6),Z1784,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R Z550 u44 44),Z3830,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1252 121),(R u7 Z1968 7),(R u50 Z2770 50)⟩,⟨⟨(R u71 Z720 71),Z3961,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1416,(R u107 Z2252 107),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3443,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z4076,Z951,Z951⟩,Z1575,(R u107 Z2415 107)⟩,⟨⟨(R u65 Z399 65),Z3666,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1116 7),(R u100 Z1848 100),(R Z2646 u123 123)⟩,⟨⟨Z596,Z3878,Z596,Z596⟩,Z1298,(R u71 Z2004 71),Z2812⟩,⟨⟨(R u96 Z777 96),Z3981,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1454 u61 61),Z2283,Z3231⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3508,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,Z4122,Z999,Z999⟩,(R u1 Z1649 1),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z451,Z3735,Z451,Z451⟩,(R u71 Z1153 71),Z1889,(R Z2721 u61 61)⟩,⟨⟨(R u6 Z635 6),Z3907,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1346 u59 59),(R u57 Z2081 57),Z2838⟩,⟨⟨(R u65 Z832 65),Z4008,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1486,Z2329,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3568,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,(R Z4155 u60 60),Z1039,Z1039⟩,(R u50 Z1710 50),(R u57 Z2503 57)⟩,⟨⟨(R Z498 u43 43),Z3783,(R Z498 u43 43),(R Z498 u43 43)⟩,(R u96 Z1204 96),(R u6 Z1925 6),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z677 70),(R Z3934 u60 60),(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1400 u32 32) u60 60),Z2161,Z2862⟩,⟨⟨Z876,(R Z4029 u60 60),Z876,Z876⟩,Z1516,Z2354,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3390,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z4059,Z928,Z928⟩,(R u96 Z1561 96),Z2385⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3620,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1086 70),(R u100 Z1829 100),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z554,Z3839,Z554,Z554⟩,(R u121 Z1260 121),(R u7 Z1976 7),Z2787⟩,⟨⟨(R u71 Z727 71),Z3969,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1420 96),(R u107 Z2256 107),(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3456,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z963,Z4085,Z963,Z963⟩,Z1586,(R u107 Z2420 107)⟩,⟨⟨(R Z417 u105 105),Z3690,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1124 7),Z1852,(R u100 Z2681 100)⟩,⟨⟨Z609,Z3882,Z609,Z609⟩,Z1312,Z2025,Z2817⟩,⟨⟨Z792,Z3986,Z792,Z792⟩,Z1460,(R Z2300 u61 61),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3515,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z4136,Z1004,Z1004⟩,(R u1 Z1658 1),(R u128 Z2464 128)⟩,⟨⟨Z459,Z3749,Z459,Z459⟩,Z1163,(R Z1900 u69 69),Z2727⟩,⟨⟨(R u6 Z650 6),Z3911,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1365,Z2122,Z2844⟩,⟨⟨Z840,Z4012,Z840,Z840⟩,Z1491,Z2333,(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3574,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,(R Z4159 u60 60),Z1048,Z1048⟩,Z1724,(R u121 Z2528 121)⟩,⟨⟨Z506,Z3789,Z506,Z506⟩,(R u57 Z1220 57),(R u70 Z1941 70),Z2756⟩,⟨⟨(R u7 Z688 7),Z3938,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1404,(R (R Z2167 u105 105) u122 122),(R Z2883 u64 64)⟩,⟨⟨(R Z896 u114 114),Z4033,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1520 96),Z2359,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z4066,Z935,Z935⟩,(R u96 Z1565 96),Z2396⟩,⟨⟨(R u1 Z373 1),Z3641,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1095 70),(R u100 Z1833 100),Z2624⟩,⟨⟨Z566,Z3861,Z566,Z566⟩,Z1274,(R u71 Z1991 71),(R Z2802 u114 114)⟩,⟨⟨Z735,(R Z3973 u60 60),Z735,Z735⟩,Z1433,(R u100 Z2260 100),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3471,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z977 u52 52),Z4089,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u128 (R u96 Z1623 96) 128),(R u107 Z2425 107)⟩,⟨⟨Z428,Z3701,Z428,Z428⟩,(R u7 Z1130 7),Z1869,Z2691⟩,⟨⟨Z616,Z3895,Z616,Z616⟩,(R Z1320 u122 122),(R u100 Z2043 100),Z2821⟩,⟨⟨(R u1 Z804 1),Z3994,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,Z2306,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3522,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1022,Z4141,Z1022,Z1022⟩,(R u65 Z1676 65),Z2483⟩,⟨⟨Z468,Z3759,Z468,Z468⟩,(R Z1187 u32 32),(R u6 Z1909 6),Z2738⟩,⟨⟨(R u70 Z661 70),Z3923,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1373 u123 123),(R (R Z2138 u44 44) u58 58),Z2849⟩,⟨⟨(R u50 Z854 50),Z4016,(R u50 Z854 50),(R u50 Z854 50)⟩,(R Z1505 u32 32),Z2340,Z3317⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3581,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1056 u69 69),Z4163,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1758,(R Z2537 u114 114)⟩,⟨⟨(R u107 Z513 107),Z3805,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 Z1229 57),(R u70 Z1949 70),(R u50 Z2760 50)⟩,⟨⟨(R u7 Z697 7),Z3943,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1408 96),(R u107 Z2214 107),(R u128 Z2890 128)⟩,⟨⟨Z902,Z4042,Z902,Z902⟩,Z1526,Z2363,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3378,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z913,Z4047,Z913,Z913⟩,Z1547,Z2372⟩,⟨⟨(R u71 Z313 71),Z3593,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1067 6),(R u100 Z1778 100),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z533,Z3827,Z533,Z533⟩,(R u121 Z1246 121),(R u7 Z1962 7),(R u50 Z2766 50)⟩,⟨⟨(R u7 Z706 7),Z3949,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1413 96),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2908⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3433,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z947,Z4073,Z947,Z947⟩,Z1571,Z2412⟩,⟨⟨(R u1 Z386 1),Z3661,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1105,(R u100 Z1842 100),(R Z2642 u123 123)⟩,⟨⟨Z580,Z3875,Z580,Z580⟩,(R Z1293 u58 58),(R u71 Z2000 71),Z2809⟩,⟨⟨(R Z760 u32 32),Z3978,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1451 u61 61),(R u100 Z2269 100),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3500,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z990,Z4119,Z990,Z990⟩,Z1640,Z2439⟩,⟨⟨Z443,Z3713,Z443,Z443⟩,(R u71 Z1148 71),Z1883,Z2707⟩,⟨⟨(R Z627 u69 69),Z3903,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1339,(R u57 Z2070 57),Z2834⟩,⟨⟨(R u65 Z824 65),Z4005,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1479 u125 125),(R Z2326 u125 125),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3563,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z4146,Z1034,Z1034⟩,Z1698,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z477,Z3776,Z477,Z477⟩,Z1196,(R u6 Z1921 6),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3931,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1383,Z2154,Z2856⟩,⟨⟨Z866,Z4026,Z866,Z866⟩,Z1512,Z2346,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z4055,Z924,Z924⟩,Z1553,Z2380⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3610,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1074 6),(R u107 Z1786 107),Z2594⟩,⟨⟨(R Z551 u44 44),Z3833,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1255 121),(R u7 Z1971 7),(R u50 Z2771 50)⟩,⟨⟨(R u71 Z721 71),Z3963,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1417,(R u107 Z2253 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3445,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z4081,Z952,Z952⟩,Z1576,Z2416⟩,⟨⟨(R u65 Z405 65),Z3668,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1118 7),(R u100 Z1849 100),Z2678⟩,⟨⟨Z599,Z3879,Z599,Z599⟩,Z1301,Z2005,Z2813⟩,⟨⟨(R u96 Z781 96),Z3983,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1455,Z2289,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3509,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1001,Z4132,Z1001,Z1001⟩,(R u1 Z1650 1),(R Z2459 u64 64)⟩,⟨⟨Z453,Z3737,Z453,Z453⟩,(R u71 Z1155 71),Z1890,(R Z2722 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3908,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1348 u59 59),(R u57 Z2083 57),Z2839⟩,⟨⟨(R u65 Z834 65),(R Z4009 u60 60),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1487,Z2330,(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3569,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z4156,Z1041,Z1041⟩,(R Z1715 u36 36),(R u57 Z2505 57)⟩,⟨⟨(R Z500 u43 43),Z3784,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u96 Z1207 96),(R u70 Z1935 70),Z2753⟩,⟨⟨(R u70 Z679 70),Z3935,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1401 u32 32) u60 60),(R (R Z2164 u105 105) u122 122),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z882,Z4030,Z882,Z882⟩,Z1517,Z2356,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3405,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,(R Z4060 u60 60),Z929,Z929⟩,(R u96 Z1562 96),Z2386⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3632,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1089 70),(R u100 Z1830 100),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z555,Z3840,Z555,Z555⟩,(R u121 Z1261 121),(R u7 Z1977 7),Z2788⟩,⟨⟨(R u71 Z729 71),Z3970,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1421,(R u107 (R u100 Z2257 100) 107),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3458,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z973 u52 52),Z4086,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1614 96),(R u107 Z2421 107)⟩,⟨⟨Z421,Z3691,Z421,Z421⟩,(R u7 Z1126 7),Z1858,Z2682⟩,⟨⟨Z610,Z3883,Z610,Z610⟩,(R Z1317 u122 122),(R Z2033 u36 36),Z2818⟩,⟨⟨(R u1 Z795 1),Z3987,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1462,(R Z2301 u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3517,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1009,(R Z4137 u60 60),Z1009,Z1009⟩,(R u1 Z1659 1),(R u128 Z2469 128)⟩,⟨⟨Z460,Z3754,Z460,Z460⟩,Z1170,(R Z1901 u69 69),Z2729⟩,⟨⟨(R u6 Z651 6),Z3917,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1370 u123 123),Z2124,Z2845⟩,⟨⟨Z845,Z4013,Z845,Z845⟩,Z1499,Z2335,(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3575,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z4160,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1730 100),(R u121 Z2529 121)⟩,⟨⟨(R u107 Z507 107),Z3792,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1223 57),(R u70 Z1944 70),Z2757⟩,⟨⟨(R u7 Z691 7),Z3939,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1405,(R (R Z2168 u105 105) u122 122),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z897 u114 114),Z4037,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u96 Z1522 96),Z2360,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z4068,Z937,Z937⟩,(R u96 Z1566 96),Z2398⟩,⟨⟨(R u1 Z376 1),Z3642,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1099 70),(R u100 Z1835 100),Z2627⟩,⟨⟨Z576,Z3866,Z576,Z576⟩,Z1275,(R u71 Z1993 71),(R Z2805 u114 114)⟩,⟨⟨Z739,(R Z3974 u60 60),Z739,Z739⟩,Z1434,Z2261,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3472,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,Z4114,Z978,Z978⟩,(R u128 (R u96 Z1626 96) 128),(R u107 Z2427 107)⟩,⟨⟨Z431,Z3707,Z431,Z431⟩,(R u71 Z1139 71),(R Z1874 u5 5),(R u100 Z2692 100)⟩,⟨⟨Z618,Z3896,Z618,Z618⟩,(R Z1321 u122 122),(R u100 Z2048 100),Z2823⟩,⟨⟨(R u1 Z806 1),Z3997,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1471,Z2311,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3524,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1025 u5 5),Z4142,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1679 65),Z2488⟩,⟨⟨Z469,Z3760,Z469,Z469⟩,(R Z1189 u32 32),(R u6 Z1912 6),Z2739⟩,⟨⟨(R u70 Z664 70),Z3927,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1374 u123 123),(R (R Z2140 u44 44) u58 58),Z2850⟩,⟨⟨Z856,Z4017,Z856,Z856⟩,(R u96 Z1508 96),Z2341,Z3318⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3582,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z4164,Z1057,Z1057⟩,(R (R Z1768 u36 36) u43 43),(R u50 Z2548 50)⟩,⟨⟨(R u107 Z516 107),Z3806,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u57 Z1231 57),(R u70 Z1950 70),Z2761⟩,⟨⟨(R u7 Z700 7),Z3945,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1409,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2892⟩,⟨⟨Z903,Z4043,Z903,Z903⟩,Z1532,Z2365,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z4048,Z916,Z916⟩,Z1549,Z2374⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3596,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1069 6),(R u107 (R u100 Z1780 100) 107),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z539,Z3828,Z539,Z539⟩,(R u121 Z1249 121),(R u7 Z1965 7),Z2767⟩,⟨⟨(R u71 Z714 71),Z3950,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1414 96),(R u107 Z2250 107),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3434,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z949,(R Z4074 u60 60),Z949,Z949⟩,Z1572,(R u107 Z2413 107)⟩,⟨⟨Z391,Z3663,Z391,Z391⟩,Z1110,(R u100 Z1846 100),(R Z2644 u123 123)⟩,⟨⟨Z584,Z3876,Z584,Z584⟩,(R Z1294 u58 58),(R u71 Z2002 71),Z2810⟩,⟨⟨(R u96 Z768 96),Z3979,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1452 u61 61),Z2276,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3501,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z992,(R Z4120 u60 60),Z992,Z992⟩,(R u1 Z1644 1),Z2444⟩,⟨⟨Z448,Z3715,Z448,Z448⟩,(R u71 Z1150 71),Z1884,Z2712⟩,⟨⟨(R Z628 u69 69),Z3905,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1344 u59 59),(R u57 Z2072 57),Z2835⟩,⟨⟨(R u65 Z828 65),Z4006,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1480 u125 125),(R (R Z2327 u105 105) u125 125),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3564,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z4153,Z1035,Z1035⟩,(R u50 Z1699 50),(R u57 Z2499 57)⟩,⟨⟨Z486,Z3778,Z486,Z486⟩,(R u96 Z1200 96),(R u6 Z1923 6),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3932,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1389,Z2156,Z2857⟩,⟨⟨Z872,Z4027,Z872,Z872⟩,Z1513,Z2348,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z4057,Z925,Z925⟩,(R Z1555 u32 32),Z2381⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3611,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1076 6),(R u107 Z1789 107),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z552 u44 44),Z3835,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1257 121),(R u7 Z1973 7),Z2782⟩,⟨⟨(R u71 Z723 71),Z3967,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1418 96),(R u107 (R u100 Z2254 100) 107),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3446,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z956,Z4082,Z956,Z956⟩,Z1578,Z2418⟩,⟨⟨(R u65 Z408 65),Z3670,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1120 7),(R u100 Z1850 100),(R u100 Z2679 100)⟩,⟨⟨(R Z601 u5 5),Z3880,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1303,Z2011,Z2814⟩,⟨⟨(R u96 Z784 96),Z3984,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1457,(R Z2297 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3510,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1002,Z4134,Z1002,Z1002⟩,(R u1 Z1653 1),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z454,Z3739,Z454,Z454⟩,(R u71 Z1156 71),Z1892,(R Z2725 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3909,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1356,(R Z2086 u43 43),Z2840⟩,⟨⟨(R u65 Z835 65),(R Z4010 u60 60),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1488,Z2331,(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3570,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,Z4157,Z1043,Z1043⟩,(R u100 Z1720 100),(R u57 Z2506 57)⟩,⟨⟨Z501,Z3786,Z501,Z501⟩,Z1212,(R u70 Z1938 70),(R u50 Z2754 50)⟩,⟨⟨Z682,Z3936,Z682,Z682⟩,(R u96 Z1402 96),(R Z2165 u105 105),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z894 u114 114),Z4031,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1518 96),Z2357,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z4061,Z931,Z931⟩,(R u96 Z1563 96),Z2390⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3633,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1091 70),(R u100 Z1831 100),(R Z2620 u59 59)⟩,⟨⟨Z556,Z3841,Z556,Z556⟩,Z1263,(R u7 Z1978 7),(R Z2800 u114 114)⟩,⟨⟨(R u71 Z730 71),Z3971,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,(R u107 (R u100 Z2258 100) 107),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3469,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z974 u52 52),(R Z4087 u60 60),(R Z974 u52 52),(R Z974 u52 52)⟩,(R u128 (R u96 Z1617 96) 128),Z2422⟩,⟨⟨Z424,Z3696,Z424,Z424⟩,(R u7 Z1127 7),Z1860,(R u100 Z2683 100)⟩,⟨⟨Z612,Z3884,Z612,Z612⟩,(R Z1318 u122 122),(R Z2034 u36 36),Z2819⟩,⟨⟨(R u1 Z798 1),Z3988,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1465,(R Z2302 u61 61),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3519,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1013,Z4138,Z1013,Z1013⟩,(R u65 Z1670 65),(R u128 Z2471 128)⟩,⟨⟨Z463,Z3756,Z463,Z463⟩,Z1176,(R Z1902 u69 69),Z2733⟩,⟨⟨(R u6 Z653 6),Z3918,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1371 u123 123),Z2126,Z2846⟩,⟨⟨Z847,Z4014,Z847,Z847⟩,Z1500,Z2337,(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3577,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z4161,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1744 u114 114),(R u121 Z2531 121)⟩,⟨⟨(R u107 Z510 107),Z3801,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u57 Z1225 57),(R u70 Z1946 70),(R u50 Z2758 50)⟩,⟨⟨(R u7 Z694 7),Z3940,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1406 96),(R u107 Z2201 107),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z898,Z4039,Z898,Z898⟩,(R u96 Z1523 96),Z2361,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z4069,Z939,Z939⟩,(R u96 Z1567 96),(R Z2404 u43 43)⟩,⟨⟨(R u1 Z377 1),Z3644,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1100 70),(R u100 Z1837 100),Z2633⟩,⟨⟨Z577,Z3868,Z577,Z577⟩,Z1277,(R u71 Z1994 71),Z2806⟩,⟨⟨Z743,Z3975,Z743,Z743⟩,Z1439,(R u100 Z2263 100),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3483,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,Z4115,Z979,Z979⟩,(R u128 (R u96 Z1628 96) 128),Z2432⟩,⟨⟨Z433,Z3708,Z433,Z433⟩,(R u71 Z1142 71),(R Z1875 u5 5),(R u100 Z2693 100)⟩,⟨⟨Z619,Z3897,Z619,Z619⟩,Z1322,(R u100 Z2049 100),Z2824⟩,⟨⟨(R u1 Z811 1),Z3999,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1476 u125 125),Z2317,(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3545,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),Z4143,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1682 65),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z472,Z3762,Z472,Z472⟩,Z1190,(R u6 Z1914 6),Z2742⟩,⟨⟨(R u70 Z667 70),Z3928,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1375,(R (R Z2141 u44 44) u58 58),Z2853⟩,⟨⟨(R u50 Z858 50),Z4021,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u96 Z1509 96),Z2342,Z3319⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3585,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1060 6),(R Z4165 u60 60),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u107 (R u100 Z1774 100) 107),(R u50 Z2551 50)⟩,⟨⟨(R u107 Z519 107),Z3823,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u57 Z1232 57),(R u70 Z1951 70),Z2762⟩,⟨⟨(R u7 Z701 7),Z3946,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1410,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u128 Z2893 128)⟩,⟨⟨Z905,Z4044,Z905,Z905⟩,Z1534,Z2366,Z3373⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
