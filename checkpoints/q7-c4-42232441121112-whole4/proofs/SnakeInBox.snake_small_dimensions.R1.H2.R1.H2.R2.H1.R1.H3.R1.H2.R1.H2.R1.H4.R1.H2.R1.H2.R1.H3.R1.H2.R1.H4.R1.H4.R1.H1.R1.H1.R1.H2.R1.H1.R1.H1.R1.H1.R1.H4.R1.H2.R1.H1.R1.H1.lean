import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277149) (lf 286739) (lf 286739)) (lf 8560118009301034107016) (lf 1613893) (lf 17114603743)) (node (node (lf 117110136348821) (lf 128655343566906) (lf 117110136348821) (lf 117110136348821)) (lf 1466419) (lf 129206509478091) (lf 131407277777063)) (node (lf 4093911069) (lf 66524279021593) (lf 123159329751240) (lf 13503516619794991923246)) (node (lf 1351717) (lf 16980091061) (lf 122610379350219) (lf 141304224751841))) (node (node (node (lf 630813) (lf 109961363914776) (lf 630813) (lf 630813)) (lf 1053937981860438178) (lf 116561924391109) (lf 53332622934096)) (node (node (lf 12282175639) (lf 1736788) (lf 12282175639) (lf 12282175639)) (lf 12550824099) (lf 5436448837) (lf 136355079848104)) (node (lf 1302559) (lf 136901614280857) (lf 50583239688212) (lf 679987)) (node (lf 98967590600869) (lf 12819325103) (lf 51133398294557) (lf 3244301))) (node (node (node (lf 3422724115) (lf 126455112319016) (lf 3422724115) (lf 3422724115)) (lf 12684992677) (lf 1035941177416278210) (lf 1859683)) (node (node (lf 88520954912905) (lf 139653010145376) (lf 88520954912905) (lf 88520954912905)) (lf 103915996995733) (lf 8707854109071898132676) (lf 131407411765419)) (node (lf 14966579355) (lf 103916399648923) (lf 14899937430) (lf 68726792364093)) (node (lf 127005875314855) (lf 12819341497) (lf 121510733455565) (lf 3162395))) (node (node (node (lf 29139004497941) (lf 139650057355316) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 128107668971721) (lf 7315677221)) (node (lf 102814874558611) (lf 105015642742935) (lf 14966972619) (lf 139104127639757)) (node (lf 15100813465) (lf 68723570860061) (lf 123709622493337) (lf 8523726942)) (node (lf 97318121824421) (lf 1153025970560958624) (lf 9298154428528259072156) (lf 3178813)))) (node (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 46734412161093) (lf 14967070927)) (node (node (lf 954862087519248530) (lf 139650460008506) (lf 954862087519248530) (lf 954862087519248530)) (lf 3557187603) (lf 120410416439491) (lf 1071984270166999238)) (node (lf 3394471143134332141588) (lf 136901614297269) (lf 5704933395) (lf 131407411994799)) (node (lf 29140078370853) (lf 139100905971869) (lf 122060556427466) (lf 1157564759124410592))) (node (node (node (lf 1679533) (lf 126454038577176) (lf 1679533) (lf 1679533)) (lf 3020251173) (lf 1468216364308684866) (lf 123710025212113)) (node (node (lf 819742003801809042) (lf 123159932829786) (lf 819742003801809042) (lf 819742003801809042)) (lf 31339638579221) (lf 7315497029) (lf 61030076801067)) (node (lf 2080595991) (lf 136901614182553) (lf 121510330671253) (lf 2039929)) (node (lf 56628003282983) (lf 12819292319) (lf 68725987057749) (lf 3162383))) (node (node (node (lf 3025491222364862709779) (lf 138549740404776) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1433647) (lf 43985364631560) (lf 811043)) (node (node (lf 7969822190145161576596) (lf 139653412798566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163571364) (lf 6376005711) (lf 1071986469458493610)) (node (lf 8191210140627843104918) (lf 105015911211163) (lf 15101272277) (lf 68726725247036)) (node (lf 127005875364007) (lf 17248542897) (lf 139103053766813) (lf 3211553))) (node (node (node (lf 10182836931263069331474) (lf 123157516910646) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040452267) (lf 8560226109437932765320) (lf 7248560164)) (node (lf 120407194820755) (lf 855785096552431766) (lf 16040845519) (lf 130307833036972)) (node (lf 2886000675) (lf 11658900734477227884572) (lf 136904298930377) (lf 141304358887647)) (node (lf 128105521160359) (lf 5033730115) (lf 69825498701915) (lf 3309887)))) (node (node (node (node (lf 40134926082057) (lf 3309935) (lf 40134926082057) (lf 40134926082057)) (lf 102815948431523) (lf 11953868503918762827842) (lf 140202699612319)) (node (node (lf 30238650343447) (lf 128656283091016) (lf 30238650343447) (lf 30238650343447)) (lf 3959840787) (lf 981897982156300482) (lf 1071983720075411622)) (node (lf 14832345243) (lf 101717107875993) (lf 1744981) (lf 140203773452463)) (node (lf 10773132750418941878306) (lf 34638576148511) (lf 122060489179290) (lf 3219847))) (node (node (node (lf 148439304618014) (lf 138548666662936) (lf 148439304618014) (lf 148439304618014)) (lf 7315234853) (lf 127007083520195) (lf 141302345474257)) (node (node (lf 252219172996694024) (lf 136354072559706) (lf 252219172996694024) (lf 252219172996694024)) (lf 31339638464533) (lf 14832738507) (lf 495454789460115498)) (node (lf 6375596055) (lf 34638710399003) (lf 118761551593620) (lf 136904835801273)) (node (lf 10846928735012546469922) (lf 105015911309487) (lf 68725718556749) (lf 3293455))) (node (node (node (lf 10403111059) (lf 116560312827956) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 110514274869385) (lf 7181459523)) (node (node (lf 1269787) (lf 139653681234026) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 6375989319) (lf 8389501035)) (node (lf 1297054836638056472) (lf 855787295844155546) (lf 15101272265) (lf 140754468831452)) (node (lf 1035927981531660455) (lf 17248526513) (lf 139103322218701) (lf 3309863))) (node (node (node (lf 99516071190675) (lf 136351656640566) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 1663051) (lf 60480052543558)) (node (lf 981871590655615122) (lf 31339772813337) (lf 1513254010252525640) (lf 1957999)) (node (lf 11476967587) (lf 16980091067) (lf 9150593986187708924056) (lf 140754602934462)) (node (lf 128105521160357) (lf 5570617411) (lf 69825364451407) (lf 3342663)))) (node (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (lf 129204361715875) (lf 117111747322053) (lf 1843297)) (node (node (lf 100615582834835) (lf 119860995244116) (lf 100615582834835) (lf 100615582834835)) (lf 12148170899) (lf 5436448843) (lf 136904835670185)) (node (lf 12684861589) (lf 12416622745) (lf 50583239802948) (lf 1144045712696787118)) (node (lf 99517413531813) (lf 69823216672815) (lf 68725987057755) (lf 3211529))) (node (node (node (lf 13825851550) (lf 102265856147496) (lf 13825851550) (lf 13825851550)) (lf 12684992683) (lf 13893165251) (lf 9445746397716005191840)) (node (node (lf 101715094462613) (lf 128657893703776) (lf 101715094462613) (lf 101715094462613)) (lf 270245118056103956) (lf 15906513101) (lf 130307900334251)) (node (lf 12819112095) (lf 279256166205636634) (lf 14564253847) (lf 136904768684216)) (node (lf 100616656707747) (lf 140200551866527) (lf 123709890978005) (lf 3277077))) (node (node (node (lf 1220629) (lf 128654940913716) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 128106595147913) (lf 15772442819)) (node (node (lf 10404224882845128286226) (lf 138555109113976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 252231819058266134) (lf 14027448519) (lf 68726792478765)) (node (lf 123705863954585) (lf 33539064504365) (lf 14564270233) (lf 139104060407996)) (node (lf 252227970163589156) (lf 855787295642878112) (lf 9298167940976811344076) (lf 3309867))) (node (node (node (lf 117110136283283) (lf 116560715481146) (lf 117110136283283) (lf 117110136283283)) (lf 11879702701) (lf 12175256455500821782594) (lf 131407277777123)) (node (lf 2214830107) (lf 66524279136281) (lf 123709085573321) (lf 69826438324303)) (node (lf 12013854883) (lf 139100906021037) (lf 423388948615282714) (lf 17249067261)) (node (lf 6789194545579406164104) (lf 13624729795) (lf 123710025195727) (lf 3178833))))) (node (node (node (node (node (lf 548883) (lf 3342685) (lf 548883) (lf 548883)) (lf 1400875) (lf 4899512387) (lf 15101321375)) (node (node (lf 810733705035423890) (lf 1523770) (lf 810733705035423890) (lf 810733705035423890)) (lf 3691421747) (lf 120410282221763) (lf 128108608413863)) (node (lf 4093878293) (lf 12416639157) (lf 123159329734856) (lf 13503584176538449985582)) (node (lf 29139809902627) (lf 16980091053) (lf 122610379350171) (lf 17249050873))) (node (node (node (lf 147339658756124) (lf 116558433779736) (lf 147339658756124) (lf 147339658756124)) (lf 1053944578930204834) (lf 1630279) (lf 53332622934048)) (node (node (lf 10671546515) (lf 136353669906516) (lf 10671546515) (lf 10671546515)) (lf 12550824083) (lf 6241787981) (lf 1925227)) (node (lf 2214846487) (lf 12416524441) (lf 121510599237829) (lf 6577340466)) (node (lf 1368103) (lf 12819325087) (lf 68725718605901) (lf 3260685))) (node (node (node (lf 5570207763) (lf 128654135607336) (lf 5570207763) (lf 5570207763)) (lf 15906218149) (lf 1646665) (lf 843875)) (node (node (lf 119307817394325) (lf 128658296356966) (lf 119307817394325) (lf 119307817394325)) (lf 99517816152213) (lf 1695823) (lf 129207851638955)) (node (lf 12819095703) (lf 103916399583387) (lf 14497136790) (lf 8389492828)) (node (lf 100617059360931) (lf 17248542909) (lf 139103053766869) (lf 3195163))) (node (node (node (lf 46731190542357) (lf 102266795671606) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 128107668906121) (lf 6644342821)) (node (lf 120407060603027) (lf 855785096552530086) (lf 16040714443) (lf 139104127639725)) (node (lf 1008894837821505688) (lf 68723570810925) (lf 136903762026697) (lf 8523726910)) (node (lf 92919941079177) (lf 1153024871049330848) (lf 9298167940976408625308) (lf 3277117)))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (lf 10994736881380318609451) (lf 5167980613) (lf 17114587355)) (node (node (lf 954862087519273109) (lf 116561655005256) (lf 954862087519273109) (lf 954862087519273109)) (lf 3959873587) (lf 129206509461699) (lf 1071984270166999206)) (node (lf 10805813403) (lf 12416639145) (lf 6107586627) (lf 140203773485263)) (node (lf 3020234789) (lf 9298010295745849426076) (lf 122060556427418) (lf 3162371))) (node (node (node (lf 13691617436) (lf 128653061865496) (lf 13691617436) (lf 13691617436)) (lf 4094009387) (lf 1468229558850871362) (lf 141302345490641)) (node (node (lf 1253401) (lf 126458467762266) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 7315628109) (lf 495455339820105802)) (node (lf 4228112411) (lf 9150418326558640242840) (lf 120960776315076) (lf 141303956185305)) (node (lf 56628540153895) (lf 17114325175) (lf 53332555767837) (lf 3211535))) (node (node (node (lf 10134659219) (lf 139649252048936) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 43985364615176) (lf 7181492323)) (node (node (lf 7969822186296669536392) (lf 1917034) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163571348) (lf 7449747535) (lf 1062978719843958954)) (node (lf 1318945) (lf 102816351084699) (lf 14564368585) (lf 141304224653533)) (node (lf 819750800968704162) (lf 17248542881) (lf 123709890928845) (lf 3277089))) (node (node (node (lf 10182981046451145187346) (lf 126456051843126) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12819226791) (lf 8560262138234951729288) (lf 6577225764)) (node (lf 120409073901723) (lf 855784546461073558) (lf 8781650092566125297862) (lf 1135037413930401964)) (node (lf 6644097059) (lf 12685107381) (lf 123709622395033) (lf 141304358887615)) (node (lf 128104447402121) (lf 5570601027) (lf 53332690034719) (lf 3350935)))) (node (node (node (node (lf 145138219417609) (lf 3342703) (lf 145138219417609) (lf 145138219417609)) (lf 129204227498147) (lf 112713432342723) (lf 17114587343)) (node (node (lf 1252017190694215698) (lf 1638472) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12282405043) (lf 1053955576194228418) (lf 136904835915977)) (node (lf 10805813397) (lf 136901614297257) (lf 51132995625029) (lf 1144045712696983758)) (node (lf 95119098552483) (lf 69823216705591) (lf 1810525) (lf 3227907))) (node (node (node (lf 1433759) (lf 139648178307096) (lf 1433759) (lf 1433759)) (lf 7315365933) (lf 13893181639) (lf 141302345474209)) (node (node (lf 252219172996677640) (lf 138553095848026) (lf 252219172996677640) (lf 252219172996677640)) (lf 270246767524986916) (lf 15906480331) (lf 131407546245347)) (node (lf 6375858207) (lf 33539064487963) (lf 120960574849172) (lf 140754200363224)) (node (lf 10847144912193109426215) (lf 105015911309471) (lf 68725718556701) (lf 3326223))) (node (node (node (lf 12013723795) (lf 119858847760436) (lf 12013723795) (lf 12013723795)) (lf 4228243499) (lf 128107132035271) (lf 15772475619)) (node (node (lf 50031738724379) (lf 2031736) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 7449731143) (lf 7315742797)) (node (lf 1297089471455674396) (lf 846779546229620890) (lf 16711950553) (lf 140754468831420)) (node (lf 1035927981531652258) (lf 17248526497) (lf 139103322218653) (lf 3162411))) (node (node (node (lf 117108257235091) (lf 138550679928886) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 58829979623499) (lf 60480052543526)) (node (lf 981886983952629915) (lf 66524279136309) (lf 1513262256791076940) (lf 69826438324327)) (node (lf 12013838499) (lf 103916399665325) (lf 1794139) (lf 140203706269886)) (node (lf 128104447385737) (lf 13356277955) (lf 69825364451359) (lf 3162443)))) (node (node (node (node (lf 11275534473) (lf 92369177608216) (lf 11275534473) (lf 11275534473)) (lf 129205167055019) (lf 112163609419970) (lf 53332690051153)) (node (node (lf 10268893331) (lf 123159530176596) (lf 10268893331) (lf 10268893331)) (lf 12550856883) (lf 5167996997) (lf 136355080093896)) (node (lf 14832345237) (lf 16711622837) (lf 50583239802900) (lf 1144045712428351662)) (node (lf 94569275629730) (lf 69823216672799) (lf 53332555816989) (lf 3227913))) (node (node (node (lf 1204243) (lf 116559507521576) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 127007486173379) (lf 9445746397716005126304)) (node (node (lf 88520954929289) (lf 1835104) (lf 88520954929289) (lf 88520954929289)) (lf 270246767524872212) (lf 14832738501) (lf 130307900137643)) (node (lf 14966595743) (lf 270248416591036442) (lf 14966907031) (lf 1153058409375531192)) (node (lf 127004935774371) (lf 140200551833775) (lf 123709890977997) (lf 3211543))) (node (node (node (lf 29138736029715) (lf 1474612) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 128107132035269) (lf 15772442787)) (node (node (lf 10404368998033204142098) (lf 139654620758136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279253966913847318) (lf 14966989007) (lf 8389501005)) (node (lf 15100813471) (lf 33539064504349) (lf 16711884953) (lf 1153060608667254972)) (node (lf 252224121671548936) (lf 1153025970829459632) (lf 8265136760400524181660) (lf 3178801))) (node (node (node (lf 99516339658901) (lf 119859250413626) (lf 99516339658901) (lf 99516339658901)) (lf 11879702697) (lf 12175328513094859710530) (lf 128108608643271)) (node (lf 4093878299) (lf 31339638497305) (lf 123709085556937) (lf 69826438324271)) (node (lf 15235080355) (lf 139100906021021) (lf 423388948615217178) (lf 141304358969569)) (node (lf 8560118009301034123428) (lf 15235342531) (lf 140202833862875) (lf 3342673))))) (node (node (node (node (node (lf 548899) (lf 3277151) (lf 548899) (lf 548899)) (lf 58827831861283) (lf 46734412128323) (lf 140202833862863)) (node (node (lf 954848893111279762) (lf 136351925076026) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959857203) (lf 129206375243971) (lf 131407143526567)) (node (lf 6241361941) (lf 101717107974313) (lf 6107603027) (lf 140203773485287)) (node (lf 2751766563) (lf 16980091037) (lf 121510733373595) (lf 17249050849))) (node (node (node (lf 1417373) (lf 119856968712216) (lf 1417373) (lf 1417373)) (lf 1053944579064422562) (lf 56629748359235) (lf 53332622835744)) (node (node (lf 12282159251) (lf 138552693194836) (lf 12282159251) (lf 12282159251)) (lf 6863008549520194945170) (lf 7315529805) (lf 61030211084363)) (node (lf 4228128799) (lf 16711622825) (lf 121510599237781) (lf 1859763)) (node (lf 25841275035683) (lf 17114325179) (lf 68725718605853) (lf 3293453))) (node (node (node (lf 1812127763) (lf 1376296) (lf 1812127763) (lf 1812127763)) (lf 15906349229) (lf 43985364631620) (lf 876643)) (node (node (lf 119307280490633) (lf 1884262) (lf 119307280490633) (lf 119307280490633)) (lf 101716973625493) (lf 5436465227) (lf 1071986469458690250)) (node (lf 14966579351) (lf 105015911276715) (lf 122060287819926) (lf 8389492796)) (node (lf 127005338427555) (lf 12819308705) (lf 121510733455517) (lf 3277083))) (node (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 8560262142083443769540) (lf 7315431461)) (node (lf 120409073885339) (lf 855785096552530070) (lf 14966972615) (lf 138554371817676)) (node (lf 2617548835) (lf 68723570810909) (lf 119311307448473) (lf 8523595838)) (node (lf 128104447402149) (lf 1597507) (lf 1826911) (lf 3309885)))) (node (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 5704851525) (lf 14967070879)) (node (node (lf 1237015) (lf 119860189937736) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 129207314800843) (lf 1044962122311188646)) (node (lf 10537361557) (lf 12416639129) (lf 6107586579) (lf 140203773485231)) (node (lf 3557105701) (lf 1564735) (lf 999920078253801626) (lf 3187075))) (node (node (node (lf 385055) (lf 1245208) (lf 385055) (lf 385055)) (lf 7315234859) (lf 113812943986883) (lf 141302345490593)) (node (node (lf 252219172996694036) (lf 128657491050586) (lf 252219172996694036) (lf 252219172996694036)) (lf 33538661834773) (lf 14027432139) (lf 495455339820105770)) (node (lf 6375596059) (lf 1531963) (lf 990910679573102740) (lf 141303956185273)) (node (lf 56628540137507) (lf 17114325167) (lf 68725987057741) (lf 3244303))) (node (node (node (lf 10403094675) (lf 100067638165556) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 114912455614661) (lf 6913024067)) (node (node (lf 7969822190145161576584) (lf 136355146301546) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 828761849185206420) (lf 6375989323) (lf 1071985919098699946)) (node (lf 53328528793625) (lf 855787295844221098) (lf 16711885013) (lf 141304224522429)) (node (lf 1035923583082487970) (lf 12685090977) (lf 139103322218709) (lf 3227941))) (node (node (node (lf 10182981059645553156114) (lf 128655075131446) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16040452263) (lf 8560262142083443769480) (lf 7248314404)) (node (lf 120409073868947) (lf 1515577) (lf 53331750412361) (lf 1135037413930401964)) (node (lf 3615787041520735256611) (lf 12685107373) (lf 136904298930329) (lf 140754603065566)) (node (lf 97318121808009) (lf 6644342851) (lf 69825498701903) (lf 3227973)))) (node (node (node (node (lf 145140366901257) (lf 3252619) (lf 145140366901257) (lf 145140366901257)) (lf 129205167038635) (lf 117111478853827) (lf 17114587295)) (node (node (lf 1252030385236402194) (lf 138551887888456) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 12550840499) (lf 1053962173398221003) (lf 136904835915945)) (node (lf 12684894365) (lf 136901614297241) (lf 51132995624981) (lf 1144045712696983726)) (node (lf 99517145063587) (lf 69823216705583) (lf 53332555817045) (lf 3350935))) (node (node (node (lf 1695903) (lf 98967321215016) (lf 1695903) (lf 1695903)) (lf 11879686315) (lf 127007486189767) (lf 9445746397716005191888)) (node (node (lf 88520954929301) (lf 139652607492186) (lf 88520954929301) (lf 88520954929301)) (lf 270246767524986900) (lf 14027432133) (lf 131407546245323)) (node (lf 10805829787) (lf 34638576115739) (lf 990910679573102740) (lf 140754200363192)) (node (lf 10847144912193109418018) (lf 140200551866551) (lf 105180088500219139439820828) (lf 3195157))) (node (node (node (lf 12013756563) (lf 123157382692916) (lf 12013756563) (lf 12013756563)) (lf 7449468971) (lf 114912455614601) (lf 15504007363)) (node (node (lf 50031738740763) (lf 2064508) (lf 50031738740763) (lf 50031738740763)) (lf 279253966913945638) (lf 7449862223) (lf 7315742765)) (node (lf 10805829789) (lf 855786745484361882) (lf 15101272217) (lf 140754468700348)) (node (lf 1384489) (lf 17248493729) (lf 139103053717709) (lf 3195179))) (node (node (node (lf 99516339626131) (lf 139650191573046) (lf 99516339626131) (lf 99516339626131)) (lf 167129056133164) (lf 58829979639883) (lf 56631426072614)) (node (lf 981886983952621714) (lf 31339772715033) (lf 114912858317001) (lf 61030076833871)) (node (lf 15235063971) (lf 103916399665309) (lf 51133398278171) (lf 141304359002361)) (node (lf 128105521225897) (lf 13624713411) (lf 12913153249393756454942) (lf 3195211)))) (node (node (node (node (lf 13423018121) (lf 100065759117336) (lf 13423018121) (lf 13423018121)) (lf 129205167022243) (lf 116561655931074) (lf 53332690051105)) (node (node (lf 100615985504407) (lf 126458065109076) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 6241755211) (lf 136355080093864)) (node (lf 14832607389) (lf 101716973658265) (lf 46734747664404) (lf 811091)) (node (lf 98967322140834) (lf 11732412989545260630046) (lf 51133398294605) (lf 3178765))) (node (node (node (lf 1543675923) (lf 119858042454056) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 15503777987) (lf 9445746397715736690848)) (node (node (lf 101715094462601) (lf 136354475212896) (lf 101715094462601) (lf 101715094462601)) (lf 101716973740197) (lf 15906480325) (lf 131407411962059)) (node (lf 10671579287) (lf 279255615845777434) (lf 14899937478) (lf 1153058409375531192)) (node (lf 100617059377319) (lf 140200551833759) (lf 139103322218715) (lf 3227927))) (node (node (node (lf 46730922074131) (lf 136351522422836) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 128107668906181) (lf 1053968771877191842)) (node (node (lf 102815008792731) (lf 139654889193596) (lf 102815008792731) (lf 102815008792731)) (lf 279253416822489110) (lf 16040730831) (lf 8389500973)) (node (lf 10805813401) (lf 68723570860085) (lf 123709622493385) (lf 2089087)) (node (lf 252227970163589128) (lf 1153025970829459616) (lf 9298167940976811344028) (lf 3211569))) (node (node (node (lf 117108525703317) (lf 123157785346106) (lf 117108525703317) (lf 117108525703317)) (lf 11879686313) (lf 113813212455107) (lf 128108608643239)) (node (lf 6241361947) (lf 66524279119913) (lf 114912791199944) (lf 69826438291535)) (node (lf 12013887651) (lf 12685058221) (lf 414381199000682522) (lf 17249067257)) (node (lf 8560118005452542083208) (lf 15235375299) (lf 123710025195679) (lf 3162451))))) (node (node (node (node (node (lf 141841429446674) (lf 3318163) (lf 141841429446674) (lf 141841429446674)) (lf 10994520702001000833058) (lf 5704818755) (lf 140202833862815)) (node (node (lf 954862087250813074) (lf 138550948364346) (lf 954862087250813074) (lf 954862087250813074)) (lf 3557187619) (lf 129207314784459) (lf 131407143297191)) (node (lf 6241624093) (lf 101717107974297) (lf 5704933443) (lf 131407411994831)) (node (lf 3557072931) (lf 139100905971885) (lf 122610245001371) (lf 17249018081))) (node (node (node (lf 1679517) (lf 123155503644696) (lf 1679517) (lf 1679517)) (lf 1417261) (lf 56630151028807) (lf 53332488618016)) (node (node (lf 12282224791) (lf 139652204838996) (lf 12282224791) (lf 12282224791)) (lf 1482805) (lf 6241755205) (lf 61030211084331)) (node (lf 6375612447) (lf 16711622809) (lf 119311307415701) (lf 1851570)) (node (lf 30239321546787) (lf 12819292335) (lf 53332555767885) (lf 3326221))) (node (node (node (lf 5570224147) (lf 136350717116456) (lf 5570224147) (lf 5570224147)) (lf 8707709976289488486564) (lf 40136872591368) (lf 811075)) (node (node (lf 6789122479188201341064) (lf 138553901154406) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 5436465223) (lf 1071986469458690218)) (node (lf 14966841503) (lf 105015911276699) (lf 14899789974) (lf 8389361724)) (node (lf 127005875298467) (lf 17248542905) (lf 139103053766861) (lf 3178785))) (node (node (node (lf 46732801187861) (lf 119858981978166) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 7969930299079227113608) (lf 7248560196)) (node (lf 102815008776339) (lf 828762948696850582) (lf 16040714439) (lf 138554371817644)) (node (lf 2885984291) (lf 11658617006051033448476) (lf 136903762026649) (lf 69826371108926)) (node (lf 128104984289447) (lf 4765294659) (lf 53332690034767) (lf 3277119)))) (node (node (node (node (lf 13020446866) (lf 3285391) (lf 13020446866) (lf 13020446866)) (lf 129204361732267) (lf 5704884293) (lf 140202699612367)) (node (node (lf 30238247673875) (lf 123158724870216) (lf 30238247673875) (lf 30238247673875)) (lf 3959840803) (lf 129207314768067) (lf 1071984270166769830)) (node (lf 12684861595) (lf 16711622839) (lf 12470404363979179180050) (lf 140203773452495)) (node (lf 3557138469) (lf 34638576148527) (lf 120960977551514) (lf 3195139))) (node (node (node (lf 647199) (lf 136349643374616) (lf 647199) (lf 647199)) (lf 4094009381) (lf 13490512067) (lf 141302345474265)) (node (node (lf 252215324504653832) (lf 1785946) (lf 252215324504653832) (lf 252215324504653832)) (lf 29140480991253) (lf 13758980293) (lf 486447590205374506)) (node (lf 4228112407) (lf 34638710399019) (lf 120960776315028) (lf 141303956054201)) (node (lf 56628540203047) (lf 17114325151) (lf 68725987057693) (lf 3260687))) (node (node (node (lf 12013707411) (lf 102266661453876) (lf 12013707411) (lf 12013707411)) (lf 7449485359) (lf 128106595147973) (lf 6913024035)) (node (node (lf 7969822190145161560200) (lf 138554169589866) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846776247694688404) (lf 7449731147) (lf 1941613)) (node (lf 53328528777241) (lf 855787295844221082) (lf 14564368537) (lf 139104127525053)) (node (lf 1035927981128999074) (lf 17248526521) (lf 123709890928797) (lf 3227943))) (node (node (node (lf 86321931657363) (lf 1490998) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 8560262142083443753096) (lf 1892455)) (node (lf 837756402579759250) (lf 31339772813353) (lf 53331750395977) (lf 138554371571884)) (node (lf 11208532131) (lf 12685107357) (lf 136903761928345) (lf 140754603065534)) (node (lf 128104984289445) (lf 5033746499) (lf 69825498701855) (lf 3227975)))) (node (node (node (node (lf 145140367032329) (lf 3187075) (lf 145140367032329) (lf 145140367032329)) (lf 102816082649251) (lf 117111747289283) (lf 9371954918371161129118)) (node (node (lf 87421443301523) (lf 139651399532616) (lf 87421443301523) (lf 87421443301523)) (lf 12148170915) (lf 1679437) (lf 128108608430249)) (node (lf 14832378013) (lf 12416622761) (lf 46734814781461) (lf 1076488969238724782)) (node (lf 99517413499043) (lf 69823216705567) (lf 53332555817037) (lf 3178761))) (node (node (node (lf 1695919) (lf 100066832859176) (lf 1695919) (lf 1695919)) (lf 11611234469) (lf 15503794375) (lf 8302034753247350751392)) (node (node (lf 84122774184073) (lf 126458870415456) (lf 84122774184073) (lf 84122774184073)) (lf 252230719546621972) (lf 14832771277) (lf 131407546245291)) (node (lf 10805829783) (lf 279256166205636650) (lf 14967054535) (lf 140754200232120)) (node (lf 96218610196643) (lf 140200551866543) (lf 105181121531399715726917660) (lf 3227925))) (node (node (node (lf 801725406134829203) (lf 126455917625396) (lf 801725406134829203) (lf 801725406134829203)) (lf 4228243495) (lf 128107668906183) (lf 15504007331)) (node (node (lf 50031738707987) (lf 2080894) (lf 50031738707987) (lf 50031738707987)) (lf 279253966913945622) (lf 14027448523) (lf 68726792478797)) (node (lf 10805829785) (lf 1548349) (lf 16711885001) (lf 1153060608667254972)) (node (lf 2066251531580122365960) (lf 17248428193) (lf 139103053717661) (lf 3244331))) (node (node (node (lf 117108525670547) (lf 109963645616186) (lf 117108525670547) (lf 117108525670547)) (lf 97318524526761) (lf 58829979607107) (lf 60480052314150)) (node (lf 1286173) (lf 66524279136297) (lf 123709085573325) (lf 61030076833839)) (node (lf 11476983971) (lf 139100906021045) (lf 423388948615282762) (lf 141304359002337)) (node (lf 128104984289417) (lf 15235326147) (lf 15101321435) (lf 3244363)))) (node (node (node (node (lf 13423149193) (lf 102264782405656) (lf 13423149193) (lf 13423149193)) (lf 837765199746654370) (lf 116561924366530) (lf 53332555735073)) (node (node (lf 10671562903) (lf 128657088397396) (lf 10671562903) (lf 10671562903)) (lf 12282388627) (lf 7315497035) (lf 128108541313192)) (node (lf 8117414157133615939732) (lf 136901614280873) (lf 414377900465750036) (lf 811059)) (node (lf 98967590576290) (lf 12819325111) (lf 68725718605909) (lf 3195149))) (node (node (node (lf 1812111379) (lf 123156577386536) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 15503843527) (lf 9445746396616225063072)) (node (node (lf 119309428007063) (lf 138553498501216) (lf 119309428007063) (lf 119309428007063)) (lf 101716973740181) (lf 15906611405) (lf 131407411962027)) (node (lf 12819095707) (lf 105016045559963) (lf 122060287819926) (lf 2072701)) (node (lf 127005338443943) (lf 9371806279240076607646) (lf 123709890977949) (lf 3277079))) (node (node (node (lf 46732801122323) (lf 138550545711156) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 128106595131529) (lf 7315677253)) (node (lf 120407194837147) (lf 101717107859607) (lf 13893198023) (lf 13429788191944845393964)) (node (lf 15100813469) (lf 68723570860077) (lf 136904298930389) (lf 69826438225983)) (node (lf 252227970163572744) (lf 1153025970829394080) (lf 9298167940976811278492) (lf 3309873))) (node (node (node (lf 117110136316053) (lf 126456320278586) (lf 117110136316053) (lf 117110136316053)) (lf 97318457409704) (lf 120410416455883) (lf 131407277777095)) (node (lf 2214830101) (lf 66524279119897) (lf 123159329751244) (lf 69826438291503)) (node (lf 8338730055520019054755) (lf 12685058205) (lf 423388398255423514) (lf 17249067233)) (node (lf 8560118009301034123400) (lf 1017924579749298371) (lf 15101321423) (lf 3277139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb3246fc07f0a61 0x70434648e1832a 0x2396050854291c7 0x239e1fb83f50d89) (w 0x1eaa474c7ab0061 0x1c018878f1032 0x23b60d681af11d7 0x10b4477c48907fd)) (q (w 0x23c6206888e885b 0x1d8a479c4370a79 0x1c9447148f58726 0xa541b5834e91c7) (w 0x23e6307858891ef 0x1b8401548fb891a 0x19d445b48fd8dc6 0x1ea440b87f891ff))) (q (q (w 0x1e2c40b879c9203 0x241600389038046 0x241e32c848f0d95 0x17c3c5c78b000d) (w 0x1e443cf49098f1a 0x24363d5890b8046 0x1b3412284b30055 0xdec47e490f8d8e)) (q (w 0x244e2e3802a9223 0x240e003818f1205 0x1c9a48ac78f000d 0x23c444d49178ca6) (w 0x24660d582d491e3 0x162a48dc3a3069d 0x51c2c5491d81da 0x16428d491f869e)))) (q (q (q (w 0x209c03288549243 0x249610683509247 0x163a493c4b30ea1 0x8ec01549298966) (w 0x1914358492b8966 0x24be1378038925b 0x24c632286d10d55 0x24ce0dd86950d19)) (q (w 0xe249ac21d0d99 0x24ba49bc71109ce 0x15342a0492f89ce 0x1e3c32380069273) (w 0x12c4493493b8f22 0x24f62828722924f 0x19aa49fc6430cd1 0xbbc15b4941881a))) (q (q (w 0xd7415949438506 0xe043a94945850a 0xb9a4a4c779128f 0x18f24a5c2930612) (w 0x25363bf85510c02 0x1fba4a7c54b0a85 0x10dc34647ef902a 0x254e21b894e92a3)) (q (w 0x1d424aac30f0e6d 0xc3c39a49578ef2 0x1f3a4adc78312b3 0x190c33547cf902a) (w 0x257e2cc874692bb 0x1ce24b0c60b0a8d 0x1e0c39b4963863e 0xa4c18282e692cb))))) (q (q (q (q (w 0x25a61c1802a92cf 0x151a4b5c5b90b15 0x18042a0496d8c1a 0xb924b8c54912df) (w 0x15024b9c2930606 0x17a43b249758bca 0x25e61d288f692ef 0xada4bdc77d0e69)) (q (w 0x155c399497d8506 0x260618d873492ff 0x1ce24c1c5e50ec9 0xada4c2c54d064a) (w 0x153439b4987850a 0x262e2a687389313 0x154c4c6c7870e65 0x1a541928734931f))) (q (q (w 0x264e20b852a9323 0x18244cac48d0b21 0xa4c18482e4932f 0x266e14d82e49333) (w 0xd3a4cec377069d 0x11f41ff499f86e2 0x267e14d899e88fb 0xd3a3e1c8190f85)) (q (w 0x13543b149a1852a 0x1a644b149a38eca 0x1f0640b87c0934b 0x15124d3c4190a55) (w 0x17dc2a049a9886e 0x26b618d87369357 0x1894265c4cb0ec1 0x9ac01c49af8bda)))) (q (q (q (w 0x259e0e089669363 0x1a224d9c6ff0ec5 0x1c3c3b649b5886e 0x266e1cf899a936f) (w 0x19c24dcc6430ce9 0xeac4b949bb8c86 0x26fe37e8760937b 0xd524e0c3810ea9)) (q (w 0xc2439c49c381da 0x271e1f98440938b 0x1b1a4e4c0ed0b21 0xd7419c49cb8e4a) (w 0xc43ca87b2939b 0xa541b582c88f2b 0x273e13d83d88f67 0x132a4e8c295122d))) (q (q (w 0x68c33b44cb8992 0x1ebc40787e68cef 0x1ce23f3c031073a 0x68c17349d38ab6) (w 0x275e190873493ab 0x1a424ecc3210e6d 0x58406649db8346 0x277e219854493bb)) (q (w 0x1bc43b149e18bfe 0x279621d869113c7 0xb224f3c1b905cd 0x6dc0fe49e982de) (w 0x27b613e820093d7 0x150a4f7c4370a85 0x1c744a049f18a9e 0x1a224fac51d13e7)))))) (q (q (q (q (q (w 0xe0416549f7886a 0x277619189dc93f3 0x244a4fdc3ab0ee1 0x4405949138b92) (w 0xe0c48949fd85f6 0x1d524ffc7510ea6 0x12ec20f4a01870a 0xac2e986ec9407)) (q (w 0xebc49746ed897e 0x18e2502c76d0ee2 0xb8a503c15f0ba6 0xe144b44a098616) (w 0x282e0e081fe92d3 0xb32506c0530151 0x107a507c16f05be 0x1fca508c3f5095e))) (q (q (w 0x201c40847f3902e 0x284e01887010f62 0xad250ac40d0ccd 0x1b443a14a1780ca) (w 0x1e2e3c6878a9433 0x1d0a3c6c38d0699 0x19428d4a1b8b52 0x1e763ce8022943b)) (q (w 0xad250fc08d0a8d 0x127c23c4a2180c2 0xb5a511c6b10d5a 0x24340184a258506) (w 0x1e442038914921b 0x1e3e40c878e8f23 0x1d1248ac28b0e45 0x103c3334a278da2)))) (q (q (q (w 0x2412514c6450da6 0x19d2515c5070a12 0xe041674a2d8356 0x28c62058666945f) (w 0x1c9a519c6f30ce5 0x19143344a358cba 0x28e62498590946f 0x1a3251dc5bd0ea9)) (q (w 0x71c3484a3d838e 0x29060a68624947f 0x1d92521c31f0e69 0x103428c4a45871a) (w 0x29263678668948f 0x2572525c18d056d 0xd5c3a34a4d831a 0x24005865c949f))) (q (q (w 0x294614187228cbb 0x294e32181ad0ce5 0x19b252ac0a10199 0x6ac3394a57831a) (w 0xada52dc64314b3 0x155c39c4a5d80ca 0x1a4c2ab846c94bf 0x1b3c3334a61886e)) (q (w 0x2996522834e94c7 0xd52533c55b13b1 0x63449f46bf8d7e 0x29ae32e872694d3) (w 0xb3a536c4010a61 0x1645364a6f80f2 0x29c6367875294db 0xaca539c29b0699))))) (q (q (q (q (w 0x196c49a4a758506 0x29de3258670926b 0x1d1a53cc4370d39 0x1fc0674a7b86ba) (w 0x29fe38d86c494fb 0x1d0a516c6431459 0x164c3a34a818d9e 0x2a1604682d69507)) (q (w 0x28e2543c17d0e4d 0x27ea51cc00b01da 0xe4c3b24a898ef2 0x2a3637987609517) (w 0x1ebc40787cb02a1 0x1eb40184a8f8062 0x2a462828a468f5b 0x76a549c2990e4d))) (q (q (w 0x190c3914a958022 0x2a66192869e952f 0x1db2542ca850a81 0xc8c1ec4a9b8ef2) (w 0x2a7e2068520953b 0x151a550c7050ed9 0x2a8e005843d0152 0x1dc2552c05501dd)) (q (w 0x1b0c1aa4aa78ef2 0x2aae03c82ca9553 0x23ca556c1010c45 0x1e1c31e4aaf8a96) (w 0x2ace3be87369563 0x250a55ac77d0ee1 0x29da4a1c065031a 0xa6c3934a778de6)))) (q (q (q (w 0x2ae63ba876c956f 0x203255dc2850565 0xe943b9480d902e 0x2afe1fa8492957b) (w 0x163a3d4c8170f51 0x19144614ac1821e 0x50c2a34ac38c86 0x2b1e2a68732958b)) (q (w 0xef4564c6150ee1 0x2b361b887549597 0x218a567c54d0a5d 0x1dba568c2850506) (w 0x141428c4ad3875a 0x2b5e3218a1495ab 0x2b661d4809d05c9 0xb3416481190109))) (q (q (w 0xf3c1e182e295b7 0x17442e9802a95bb 0x175c2ea802a95bf 0x28f632b8a3c95c3) (w 0x2ab62d78aad0e8d 0x2b8e0a181471271 0x91408789270055 0x1d54572c58b0b12)) (q (w 0x943744ae78b86 0x71c1754ae9804e 0xa2c1c9833895d7 0x2bbe0e082e295db) (w 0x19a433686470821 0x1b9401486e695e3 0x1b9e36786c68dcb 0xd541a6810f121d))))))) (q (q (q (q (q (q (w 0x2bd6321867295e7 0x14f257bc48b07fd 0x1a6439d4af98872 0x2bf634c8a5e95f7) (w 0x58a57fc3570e89 0x1dca580c1350216 0x10bc29e4b038c16 0x2c1e34c8738960b)) (q (w 0xd32584c2950699 0x17a43b04b0b843a 0x2c3e10a8350961b 0x240627889010061) (w 0x1cea588c5e91519 0xf62589c6990aae 0x68c16c462d8c5a 0x2c5e3828772962b))) (q (q (w 0xd3258cc5990e85 0x67a58dc17902ee 0x15bc39d4b1d82e2 0xdc43a94b1f8d32) (w 0x2c8e02c82b49643 0xd323f6c8150fd9 0xfc421449cb9396 0x2c9632186710e46)) (q (w 0x2c9e04684230a89 0x1a594c5e50a8d 0x287c16c478f8f1e 0x2cae2ad8736943f) (w 0x2262596c5530e6d 0x201c3d24b2f8b32 0x41415a47a58046 0x2cce1b287471663)))) (q (q (q (w 0x18603083650569 0xe6c59ac5ef0ec9 0x96c12c82d4966f 0xd8c2d680229673) (w 0x2cee3a2874306ca 0x16bc59ec3650e8d 0x2d063008770967f 0x8825a1c5fb0ee1)) (q (w 0x1ea40184b458476 0x2d1e10a834c8f53 0x2b25a4c8fd0ea5 0x1b5c0114b4b80b6) (w 0x20643cf8b3b0db2 0x2cfc37c80310f56 0x1eae08583dc8f3f 0x151a59dc6bb0b1d))) (q (q (w 0x640674b4d89ce 0x194c38386c4969f 0x68c16a4b51891a 0x2d5621f869096a7) (w 0x119a5abc3711475 0x640664b5989ea 0x2d7614d8aee96b7 0x1eca55fc4af157d)) (q (w 0x1e0c5904b5f8636 0x2c7611b8b1c9643 0x281a499c6571265 0xa544ce4a078f0a) (w 0x2b661868ad8933b 0x2c7a575c29d15d5 0xa745074b1f8652 0x29ae02a8a6a941f))))) (q (q (q (q (w 0x8a003c793000d 0x1e8401147938f46 0x8e3d380228f43 0xc23d1c7af0061) (w 0x1ff428740318f62 0x143e3ff850e8f4f 0x1e9a3d7c8170fa5 0x20643da47a7902e)) (q (w 0x1ed640c87d48f63 0x1e6a3e9c8190fe9 0x20543db479b902a 0x1ef640a87bc8f6f) (w 0x1a3e6c8150f99 0x203c3c94007902a 0x1e8e40787a28f27 0x8a018c8070061))) (q (q (w 0xe7c4cf40238fd6 0x1fae0c5893e8fab 0x1fd6362823b0d99 0x1ce23fec48f07fd) (w 0x201e2b187ff8d26 0x121c2c0841b0a55 0x9040cd480f891e 0x1e440ac2cd0596)) (q (w 0x17143fa802a902f 0x6344a248198b02 0x1b143fa86ee933f 0x2d8e01380ee96c3) (w 0x1a2c34884570d41 0x2414c881696cb 0xfd420b8b60902f 0x8fc11a86c696cf)))) (q (q (q (w 0x2941724b6984fe 0x20662e0881896d7 0x2db6298811b0a55 0x2dbe5b685df0a55) (w 0x19645b8c65b001d 0x2dd6077858e96e7 0xb2c16882970335 0x1c9c0ba82c896ef)) (q (w 0x19543444b79852e 0x2df620a846696f7 0x1c9a5bfc41908cd 0xa5c3934b818cb2) (w 0x150a5c2c65b1707 0xcc0a2871b0cfe 0x21d25c3c4e90c2e 0x2e2642588c9145a))) (q (q (w 0x199a5c5c6d11195 0x1b443334b8d8c8a 0x23425c8cac3171f 0x5040774b93971a) (w 0x2e5e545886e972b 0x2e4e5c986d111a1 0x2072519c64b1465 0xffa5ccc81f1516)) (q (w 0x87a5cdc4e509c2 0x13845cec6cd0fea 0x2a2c46d4b9f806e 0x1a425d0c871110a) (w 0x9b40bf4ba3838a 0x4ec0b14ba584d2 0xc0400881de8277 0x2ea6368886c974f)))))) (q (q (q (q (q (w 0x2eae17c82f71035 0x2eac41b83011039 0x2e665cc88329757 0x2eb6040837f0595) (w 0x11b2579c21d15e5 0xe25d7c4db09ca 0x22c25d8c6130c2a 0x150a5d9c8bd0b32)) (q (w 0x1b225dac53107e6 0xa2c16a4bb7841e 0x20d417988369773 0xbdc17e884c906b) (w 0x169c4864835906a 0x23aa5ddc623135e 0x1924310803f098a 0x146c2bc85770c8e))) (q (q (w 0xe54262c5950e46 0x2aea5dec765072e 0x3e42bc4bbf86ae 0x132c3d187cb02a2) (w 0x14142ca86210c46 0x2f063e3815081f3 0x2f0e41380f91049 0x14625e2c0651495)) (q (w 0x1e742d38bc7881e 0x19c02f83590f16 0xadc55d86470c92 0x1f2a5e4c2850e46) (w 0x1eb25e5c1510f26 0xe1447e4bcd8f7a 0x2f463a88755179f 0x1c8a5e9c3270e6d)))) (q (q (q (w 0xbf45e44bd5850a 0x20f44588bd7831a 0x23f44b4875297b3 0x2f442eb85d517b7) (w 0x2f7e349873297bb 0x2f744684be18ac6 0xf417d806a97c7 0x1e741ac82b91576)) (q (w 0x2f96142859b0b2e 0x20aa5f3c7b70f41 0x159c5e94be997ba 0x35e06b890497d7) (w 0x159c5f6c3150e6d 0x2fc6322872297df 0x2432466cbdd1199 0xd6c5f9c397072a))) (q (q (w 0x1d8437c86d30daa 0x1b4c4854bf58eca 0x230a5fbc66911d2 0x2f744654bf997ba) (w 0x2ff65ee889097f7 0x1cf25ffc39305ad 0x2a2c439473d864e 0x300e2ca851a9803)) (q (w 0x143428580d511d5 0x301e0d58a32980b 0x242c058818917c9 0x187e3d8859b0c3e) (w 0x1ec61ac81890565 0x185a5f2c0a105c9 0x254c4da84e9028a 0x13bc3104c09955e))))) (q (q (q (q (w 0x14aa606c5971817 0x142c3914c0f8a9e 0x1502609c6511823 0x305e2a78c158142) (w 0x13b40a681a50f51 0x188c035841102da 0x1edc3f682050c42 0x1e843ce80070b26)) (q (w 0x1b3c369850d0eb6 0x304c33487230cd6 0xd5c1ad83590c8a 0xbf415b82b317c6) (w 0xa14425818d0a22 0x19ac53682b6834b 0x30660c6864514db 0x1cdc1768c1b850a))) (q (q (w 0x69446d8be30a9a 0x69643088dd1096 0x2e9c3d4824b03b5 0x20cc44b879d0022) (w 0x152c36986d506b6 0x29b433482b30a9e 0xa14425818d05fa 0xbb45364c1d8c8a)) (q (w 0x236c60fc54d0e6e 0x212c0c68645183a 0x179c2f58be3050a 0x237445a8861034a) (w 0x1d6c2c9857a834b 0x1b3c35283570662 0x19140c686690566 0x143a3adc2fd050a)))) (q (q (q (w 0x19ac15b80430806 0x19140c687a30e46 0xe5437c875b111a 0x14443b28761072e) (w 0x29b2287c2fd050a 0xbf460d475b831a 0x1e72287c50f0a96 0x1b541f5835b0f4e)) (q (w 0xacc15b80430da6 0x63439186690cd6 0xbf428785e90c8a 0x234a021c2850a22) (w 0x19141428a6d0a9a 0x2624469450f831a 0x10e021850f05da 0xbf43348bf51575))) (q (q (w 0x3002287c18d0c8a 0x22362a68737061e 0x17a42878be391b2 0x10e0d280431166) (w 0x1be43d683970ec9 0x2fd62f48b0d0df6 0x5b2600ca8b106d 0x14340038187040a)) (q (w 0x191414287231826 0x1bec3e781b31837 0x30041698b0d17ea 0x10c41e85e91622) (w 0x2f744214043834a 0x307a0d9c0431092 0x2334321818d050a 0x2fd62a689549623)))))))) (q (q (q (q (q (q (q (w 0x2a2c58888d910e6 0xdc16f81ca9623 0x5145c386170d22 0x341f98bb50a7a) (w 0x2b3c29885d50836 0x29b415b864100b2 0x2f7c39b82ed0a9a 0x634142854d158e)) (q (w 0x2c445f188cd17f2 0x22cc5ee88ac85bf 0xb7e16f88ad8bd2 0x12a436f80231015) (w 0x6343218a690cd6 0x1004538866c9017 0x233615b80590a62 0x2c43d687bd0129))) (q (q (w 0x9cc1ef814b135e 0x2fa40088ba700b6 0x23342a7854b17fa 0xbf41598357056e) (w 0x1c742bc48cd831a 0x1642978a6d0b26 0x13bc30f4a71856e 0x189431188e90f52)) (q (w 0x9cc1ef814b135e 0x20c444a8011174e 0xd5c288854f0a96 0x187e17e82850566) (w 0x19ac47484a91215 0x190c53489bf1623 0x187c5384bb5831a 0xe5419888cd1166)))) (q (q (q (w 0x1d94545838d072e 0x63417e82850566 0x10c0d982df115a 0x14340034043834a) (w 0x10e021885a834b 0x15341428c19107d 0x2f7445c41b385da 0x6ce2a687370366)) (q (w 0x2e9c60d824b0f51 0x209c44787a10f3a 0x17cc2a7854b0da6 0x143c53686690be2) (w 0xd645ee88b90c8a 0x22f417e8abb06b6 0x21540c682850366 0x230445f883f1152))) (q (q (w 0x19440d40438086 0x17a42828bbc8367 0xb7e142883b107a 0x187e2828595148d) (w 0x2094456c55b17a5 0x29c62d38c0a919b 0x2ef628385090f15 0x28744aa83271731)) (q (w 0x28745e14b998e6e 0x28725cccb990ab6 0x2e625e1c5950a0a 0xcb445085050b2a) (w 0x2e663b28395072e 0x10e430b80330399 0x2f8e2a18541087a 0x228c5f4cbc301f1))))) (q (q (q (q (w 0x1d941ca83971732 0x2fe617d8bc49733 0xc3c39b855b104a 0x2e6444c88b110ce) (w 0x23325ccc2851516 0x22c42f4828517f2 0x23365cc85e91132 0x19a2595c30f1655)) (q (w 0x164c36785790e3a 0xcc444f8bd10ea6 0x63455d850f06ae 0x2264452876505fa) (w 0xe5c5f44b9985be 0x19aa5fec765072a 0xadc28bc71d0a2e 0xa140c68bd91803))) (q (q (w 0x2ff45ecc2fd0e52 0x1ec25ccc2df1732 0x2ff617e87b1850a 0x30662d585a71215) (w 0x2e642f48bd91131 0xb7e02182df119a 0x2874466c8ad1065 0x2e6645385950a0a)) (q (w 0x14145cc8bd711b5 0xb7c42588a7116a 0x156c41342df8086 0x2e6617682fb0e6e) (w 0xadc03288ad104d 0x20fc0c68b99050a 0x2f5e02182df1136 0x1e2c3ce859d178d)))) (q (q (q (w 0x191c324806700be 0x6343918bfd056e 0x22f417e8505050a 0x226c41f88a917ae) (w 0x131216fc04305be 0x1d9406a8395066a 0x165428285e90af2 0x2184428885510a6)) (q (w 0xad2021c04305be 0x2b3c39b805905da 0x2b0206ac3570a9a 0x12f420d802b07ea) (w 0x170c29785330ac6 0x1345ca42df848a 0xac493858f066b 0x91457382df0232))) (q (q (w 0xb7e2e187550ea2 0x1d52262c4e1157d 0x35614285c301aa 0x2f442e385c917b5) (w 0x2b06572875090a7 0x156c4114ae58eaa 0x208e17682fb0e6e 0x229206ac0d51141)) (q (w 0x2fbc418488d911a 0x2b9e17782fb10e6 0xa141878bff10e5 0x24e4046873715ce) (w 0x237444685e50a9a 0x10c06a88a51092 0x163c19a853281ab 0xe144b48927097a)))))) (q (q (q (q (q (w 0x1d543a8832d15ca 0x63455d43358b86 0x2b9e200866c911b 0x2fda5ebc2fd11a5) (w 0x2c425ecc6450df6 0x6343218a690dfe 0xcd619a88a09623 0x7245edc43d0d21)) (q (w 0x123c3fa86cd043e 0x1c9c14e829f001e 0x233c40588c70ca6 0xcb4446850f06b6) (w 0x21cc3b086f117fa 0x212446c82fd1516 0x2c9455788c68a1f 0x9d44188ba7112a))) (q (q (w 0x1e543ed87f1182e 0x23d41ca88730f52 0x276c0ed480b8ec6 0x20c40078011087a) (w 0x225460b829d053e 0x2d942a04895955e 0xb5c16a808d0346 0x194c393889510e6)) (q (w 0x2f6458888cf118e 0xd6c40586f10ebe 0x2ff4142818d111a 0x179442488d905fa) (w 0x202e45285ed0bde 0x35419a88dd0a1e 0x19c15a40d58086 0x1b1a19ac28506b6)))) (q (q (q (w 0x23f4287c65b0426 0x137c1fc8493001e 0x27c04d80ef0b22 0x22562ad85410a7a) (w 0x2112500c5c91401 0xc3c40e4b25831a 0x8fc4894bf7864e 0x1943aa8bf707b6)) (q (w 0xa1455d82b706ae 0x23d41c689ff1837 0x20b2592cb250ec6 0x155c5ef4895912a) (w 0x307e206866c983b 0x306a610cbbf0ea5 0x30843b2838d1516 0x2efe5df87549837))) (q (q (w 0x244c2e386f11129 0xcb45df8a0114ba 0x63460d85e5050a 0x256244ac845164a) (w 0x21b456188910d26 0x19a4206864511fa 0x6343678a010cda 0x211444a82ef13fe)) (q (w 0x2c962658620912b 0x1f1c3e487a91832 0x2ce45e68092977f 0x101428c4bcd85ae) (w 0x17c28d44058a0e 0x30045e44c1b8a12 0x1a5e4c285031a 0x1e7460c84051836))))) (q (q (q (q (w 0x30863d487ad11d2 0x1e7460c840f0a41 0x1c8a611c7a911d2 0x95448643ed87da) (w 0x93c12c81d8984b 0x10344f98518849f 0x5413a81d693e7 0x189c19e84ef02d2)) (q (w 0x1f0c60c815101b6 0x1e5c3e387db0f3a 0x93c61087a911d2 0x1d8c3b285ef0bda) (w 0x19402f87b1066a 0x2eea613c285056e 0x21125ddcbbf02a2 0x103428e4bbf9792))) (q (q (w 0x30ae21f80389853 0xe24f7c55913dd 0x30be2a38c2d8c12 0x22545eb4c319856) (w 0x2844f74895977e 0x225644a8844977f 0x20ca5e4c2fd1791 0x236c14288ad178a)) (q (w 0x23325e2c84b1792 0x2f2446d8bc505f6 0x35402188951096 0xba40d1816c912b) (w 0x17b418680a11842 0xe541978bbb10e6 0x309c1c683970726 0x1ec419a80ab050a)))) (q (q (q (w 0x102400a432f8e3a 0x5ac13981d70a32 0xd5c197872307b6 0x21cc186838d050a) (w 0x1e743cb8c210726 0x17b44748c190f52 0xe541cb83351776 0x1ec4055818d184e)) (q (w 0x25d20b5c18d1576 0x22b446c41d7811a 0x15cc0b5884884e7 0x5ac17e827282d7) (w 0x5dc10f416b9092 0xbec032898684e7 0x11404a432f831a 0x141c284878e919b))) (q (q (w 0x5ac197883091b3 0x35444a884911ba 0x28dc45c40d58086 0x6344ff88530d9e) (w 0x2256253851c82d7 0x35445f816b107d 0xc345f240438086 0x5ae324893a81ab)) (q (w 0x1c8c335828f0f21 0x10dc2a3416b82d6 0x1e74202878e8f23 0x146a202c06300ba) (w 0x23a460c840511b2 0x10c42d44058f52 0x24ee2f68b248087 0xcea4bac5a914f5))))))) (q (q (q (q (q (q (w 0x1ebc32880db0412 0x1e8400387230f82 0x60c02f85150f3a 0x2aec19a82b50956) (w 0xd7453d874517fa 0x25d445e82fd050a 0x19461ca83970ae6 0x19463288975107d)) (q (w 0x209a3e0c18711b1 0xa141ae88ad142e 0x19444ba883f1732 0x156c60a46518086) (w 0x2c9603382b8930f 0x2232354c6a90411 0xd7445e8bc585fa 0x1ec43ce4bc9907e))) (q (q (w 0x1ea453d85b10b66 0x2f2441f8b991346 0xd7412a83369733 0x2e645e4c763050a) (w 0xd7409683389733 0x25d45cc8765050a 0x2302328c0430ca2 0x1946021865112ea)) (q (w 0x23a426581510c49 0x242c47485ed0f92 0x2e661ca83970f62 0x30ce451854f105d) (w 0xcec06d88cd1695 0x1f143df890b045a 0x17b430e87a311d2 0xe541c98397050a)))) (q (q (q (w 0x16b45e586248c3b 0x1efe2f6893b0996 0x3a466c5e5182d 0xa7414f852b07e6) (w 0x27c605082e513e2 0x228c17d882f05da 0x62415c4b4b85fa 0xbf46198b4a8313)) (q (w 0xe3453d859305f6 0x267c17e839310e2 0x23a25a5c0430ca2 0x267a3dfc90b0f7e) (w 0x2fac40e4bcb9046 0x2f2c1c982fb17ea 0x1944021899f1696 0x16b411887be903b))) (q (q (w 0x29ec59f87451576 0x61c1044b4b86ba 0x1ebc3cf80db0676 0x1e4c3ce87610f8a) (w 0x16b4118805b0c3a 0x2cfc3a28abb056a 0xa141ae8b4b14f6 0x27c230ec395072e)) (q (w 0x29ec2c989f18a9e 0x20ec5a5c8371036 0xbb417f8393071a 0x302a5e5c5730c3a) (w 0x2fd44234c0b8b5a 0x207441d88371796 0x207632880430726 0x2f2e1ae8bc51145))))) (q (q (q (q (w 0x23a25f3cbe700d5 0x16b43d8890b1792 0x2cfc2f685ef14f6 0x2f2c41187651793) (w 0x21c4466882e9047 0xe9c01c4bcb9312 0x27c4306860917eb 0xcc0e84c33982e)) (q (w 0x2f2c3b241d182fe 0xbb417782fd05f6 0x3092411c823133e 0x2aec19b87630462) (w 0x29ec3a285ad050a 0x17b42f78b3f06ba 0x233440d4bcb8eca 0x211a466c83505fe))) (q (q (w 0x1d9417688cd1312 0x2074411883b1796 0x200240ec6510086 0x209a2dac5b50f26) (w 0xbf417d88bd17d6 0x207441f889b133e 0x2c2400c6510086 0x212a40ec12f024a)) (q (w 0x208e4008043133e 0x4a6094804501b5 0x21d446d8bef1065 0x208c17782fd05f6) (w 0x1944400884b114e 0x20062cc8a7a8ca3 0x2f02411c9751132 0x24ec31187a901fe)))) (q (q (q (w 0x22664cf804281ff 0x20fc5e0c8011079 0x19440218899184b 0x2ece5d98a7a9133) (w 0x3a597c5a9165d 0xb9414e829f17c6 0x2eca5f1c0a105d2 0x226417e80430ca2)) (q (w 0x219c5f788249767 0x10c4118bb31002 0x226417d82ef0ca2 0x22f459588269047) (w 0xbf4177882310d2 0x10c612889905f6 0x1b6c48540438ca2 0x208e1c98a848ca3))) (q (q (w 0xd7c44cc6dd0e89 0xd7c252890c950b 0x1d1c3a186211276 0x2cae3b28395072e) (w 0x2ffa021c04310b5 0x1b743f54bb38516 0x132c26984488fd7 0xe5c1ca88e88997)) (q (w 0x1d14116833697df 0x1564449422d86be 0x13bc41680a10a82 0x242c3e381510c4e) (w 0x17bc2f28bef0f52 0x1ec25ffc3950bda 0x3a5ebcbff17ae 0x3442c88bff87f2)))))) (q (q (q (q (q (w 0x224063814b0212 0x3dc172829d053e 0x7c18680a10a8e 0x179405085410ab2) (w 0x426033835b071a 0x20ba612c2fd0669 0x4265eb8c250212 0x2f5e17e818d184d)) (q (w 0x426084857311a6 0x2282613c0591495 0x30945dd41098212 0x1d941ca839717fa) (w 0x30c421e896c984b 0x2bac14f81c9001e 0x30c605082e505d2 0x4244508c2511a5))) (q (q (w 0xba433b88408213 0xe343af830d1862 0x179405085470846 0x42608488448cef) (w 0x2ff415b81830809 0x101603282fb050a 0x2886142835b1441 0x2114197c32f1141)) (q (w 0x234c49d8404986b 0x22843b28395072e 0x42661a8108880b 0x2f5c61ac39310dd) (w 0x292a61bc57311a6 0x23d45e682d7007a 0x219417e8c398726 0x17bc1428c371146)))) (q (q (q (w 0x236261bc32f0bda 0x287447482b702ca 0x2f345dc8b3900ca 0x20d41c988f51836) (w 0x30dc423883b106e 0x59614285ef0bda 0x20dc43284051849 0x4240b28a8b1742)) (q (w 0x2fbc5eb4109865a 0x234c2f68bfd1832 0x20da0b2c8a10ae6 0x23a2202c3930cee) (w 0xce411582551832 0x101433bc763067a 0x19da202c5ed0bde 0xad41ac8c1917de))) (q (q (w 0x101440d82ff00ca 0x211c41d858b01a2 0x17942f785ed02ca 0x2eea0b2c593050a) (w 0x1d941ca839717fa 0x2cc2202c5ab11a6 0x1014450467786b6 0x4240b28845065e)) (q (w 0x5962f488ae8213 0xe5c61280f91161 0xad207cc765072a 0x3e4450440586b6) (w 0x2fa441d40f9865e 0xe5c1ca80f9107a 0x3e608481650eca 0x4263d188050be9))))) (q (q (q (q (w 0x21ba07cc0f91175 0xe4c197c82d182e 0x2312402c5e50beb 0x224c5dc8aaf0356) (w 0x6345ec4835865e 0x189c27788349663 0x1e8c48587cb02a2 0xcf41ad825511d2)) (q (w 0xa1440287630672 0x2ff42f685ef0bca 0x162c068884505fa 0x21ca5d0c5e50b86) (w 0xbf460b854f1046 0xa145d088491062 0x30e443348238bca 0x20f44128c1705fa))) (q (q (w 0x17a42f282851046 0x19da411c5ed0bde 0xc2154677850a 0x2ee45e684450356) (w 0x1fbc253832f106a 0x95447487ad1216 0xa144028763067a 0x34430d85ed0bde)) (q (w 0x2ff42f285930b16 0x124a222c2fd0cee 0x3bc3ac803511fa 0x12bc03e807306ae) (w 0x14ac2978aed07ea 0x206c60b854f106e 0x162c0688589065a 0x309c297461b8bca)))) (q (q (q (w 0x164c222861a900b 0x153c17e8804888b 0xa14222883d104a 0x1e2441185930bd2) (w 0x1d62222c0f90086 0xd5c249861b91fa 0xfd425782b5006a 0x164086804d01de)) (q (w 0x14ac297858b0b12 0x43404148058b86 0x10042a38533014a 0x13bc224844b0846) (w 0x2fcc40dc0ab0022 0xe4c2f6889310de 0x152c2f285c30b16 0x1794142832d100a))) (q (q (w 0x17a445782ff1442 0x6ac215482397fa 0x112c43781dd07ce 0x13bc40d82750892) (w 0xc448587ef0fbe 0x17bc2f288e90f5a 0x224c00882ff0bda 0x170c2c582550a96)) (q (w 0x162c068833d0bca 0xa1419685c3100a 0x22bc17f8a210bca 0x3e45fe88230ec6) (w 0x202c42284450bd2 0x95646980f90a22 0xad21f3c5f50ec9 0xa141ad867701fe))))))))) (q (q (q (q (q (q (q (q (w 0x3fe3b28395072e 0x4440d84cb17e5 0x20a215c54b1126 0x1c02222c10d009a) (w 0x20440c68b1117b2 0x10ac3b044498062 0x21bc17e8a2117fa 0xf9c4028a8b0eca)) (q (w 0xa1419685c30b16 0x2ed446243e785fa 0x10ae3b28395072e 0x10aa277c1c305c5) (w 0xbf45108bfd155e 0x132c6068bf28857 0x22bc21588930022 0x1d943b08bfd1442))) (q (q (w 0x3e41f385f505fa 0x1a421f3c2550eca 0x10f401c842b8392 0x1c9c14f829d001e) (w 0x1be446588c50ca6 0x11242fac6f1137e 0xe5c3b0860d0c12 0xbf45108bfd072a)) (q (w 0x1126545876510de 0x2312265c0110995 0x514265889312a6 0x1d8426189bf0c2e) (w 0x30140c18aba8cef 0x12642bb857b0662 0x2fbc48585970c42 0x288422488af0cee)))) (q (q (q (w 0xbf43b2839517fa 0x130c30685f48893 0x188a24cc86f0ec2 0x1f2c0a886250946) (w 0x3fc5cc84990f46 0xbf41ca83971516 0xc345f140ff8eca 0x20b443780ff0a9e)) (q (w 0x11243b2838d1516 0x3e607c825507ce 0x211207fc1410b1d 0x1be459840f981f2) (w 0x10c07c878882a3 0x12742bf40f991a6 0x1c2401c42558af2 0x16c04a43e78e0e))) (q (q (w 0x25600889fd0162 0xa74224c65b0e4d 0x3e607c88ba8933 0x3e224ec29f0e4d) (w 0x18745e544a3933e 0x3e42518bc10ae6 0x1d941c68b4a8947 0x233417f82f305da)) (q (w 0x17d625180f905fa 0xbf42fa89751075 0x20fa251c0f90946 0x3e41ae84a3178a) (w 0x17d64cf88468947 0x20bc17685931865 0x17d4177887105f6 0x29ec25180f9108e))))) (q (q (q (q (w 0x200445845f581f2 0x128c07c88bd0bea 0x228c4ba88bc8beb 0x3e607c84a30bea) (w 0x235207fc0ff0b11 0x137c24944a38f06 0x2b3c222858a8beb 0xfcc227841a8c3b)) (q (w 0xa141ac81888cef 0x3e425180428313 0xd662ab88f28087 0xc9c251c56f0ffd) (w 0x1fbe17d899e8f97 0x206446547ff8086 0xb9446287250de6 0x305c4f880a11862))) (q (q (w 0xe34545886f105a 0x20163b086f10eca 0x14bc02c81891215 0x20120c4c5930b5a) (w 0x3e43ff8a8b17ee 0x201640088ae8fff 0x29ea3ffc0430ffe 0x2ac2f2861d0b26)) (q (w 0x17b40c48bee8c3b 0x6262a68a7b0b5e 0x179419782ef1791 0x17a4457861d0312) (w 0x3e607c80430ffe 0x29ec0c4c5a91141 0x187617d8a16865f 0x211402180f9065d)))) (q (q (q (w 0x4bc02440439176 0x3e62e1852e8093 0x235a097c54b0a55 0x1e6c3d040438086) (w 0x1e6e1ae8bc4865f 0x162c3ffc4450a65 0x10e021885a9017 0xfd440dc4af0835)) (q (w 0x1d12412c52b1047 0xa74277482f86be 0x20d61b0874689df 0x1e1446a483d8b5e) (w 0x21c62a888f290cf 0x252433c8670085 0x155452a409582a6 0xf7a451c161061a))) (q (q (w 0xd5c5b4803902b6 0x194c348888d0392 0x1be446288cb086e 0xe3417e84c30dfa) (w 0x2236378839310de 0x146a0a8c15117f5 0xadc0c188d9112a 0x2fcc0a888a100ca)) (q (w 0xe5c142888d17de 0x1d8417e8a210f62 0x2b7c27d863e82a3 0xc341ee838312d2) (w 0x54441681610ad6 0x1d941c6839310de 0x1e720a8c8d311aa 0x1ec419a82b71212)))))) (q (q (q (q (q (w 0xd6c5924183850a 0x17dc31c47b1850a 0x544021488d8b7a 0x2934462415190ce) (w 0x17340978aaf0802 0x76c1258274912b 0x1f7400a81db83be 0x145c02f816b0f32)) (q (w 0x22840c682b700ca 0x110c1428bfd112a 0x179446988d505fa 0x5ae2e68754802b) (w 0x56c07780511355 0x2d241c18ade83bf 0x77c2c5424b97a2 0x77e50385bd111a))) (q (q (w 0x56021801502a1 0x1eb43e387bd0129 0x20b451084cb0f52 0xe5c1ca886f1146) (w 0x18643b28a8b0ec2 0x234c17e8893003e 0x5462e6852e812b 0x167432386490305)) (q (w 0x54445089f31282 0x16419681df115e 0xbf4142818d056e 0x20b403288a08307) (w 0xadc0c185550a92 0xbf404a85e5031a 0xa1446988d51126 0x5600a88670086)))) (q (q (q (w 0x180c04ac5ff0071 0x2f442e9824a8307 0x5600a884483bf 0x154c39b830f172d) (w 0x92e00a80430f0e 0x18e431f84db09f9 0xd5c0b588a08997 0xa1415b8abb00ca)) (q (w 0x1e1c39b8327105a 0x255443782ef031a 0x14ba28bc5530f0e 0x172c33b459d8b72) (w 0x14f43e3cacf0a62 0xadc02c8065114a 0x22b439b883105da 0x1e1c2f28285131e))) (q (q (w 0x92c28b8553031a 0x13f200ac0150086 0x136c25a873308b6 0x173429a863f0c72) (w 0x54422424b8f02 0x543cd88d2802b 0x14d63c389548a2f 0x1e1c456479b90de)) (q (w 0x267c177879a8fbb 0x1fbe3f7882c8f37 0x2faa3cdc79b0ada 0x1e6c28b48678f0e) (w 0x14d200ac0150086 0x8a410445178aa6 0x54422422982ce 0x225602580828f37))))) (q (q (q (q (w 0x14aa458c5050af1 0x157c4aa48bd8802 0x23ce27389c6919b 0x24262a184e5138d) (w 0x4ba4f8c5f1137d 0x1c945ce49f38832 0x16c14482b493fb 0x70418981fc940f)) (q (w 0xb5c12b82d894ab 0x134409988e89623 0x195432b800e964b 0x2d2e09e80a89663) (w 0x22b25b4c77f1681 0x1c3c3b94b998efa 0xc643d94b9d8c26 0x2ed61ae82b49743))) (q (q (w 0xb8a592c90b1649 0xa1c3914bbb8612 0xd8c44c4bc18c92 0x240e0c389029133) (w 0x92a5e2c3b50699 0x18fa125c1150232 0x92c01584b9079a 0x17343a88755048a)) (q (w 0xf3638f82b28497 0x190445ec8bd0ccd 0xd4c1338b449793 0x5a41034bcb9342) (w 0x4d431b425184a2 0xd3c11c835497af 0x2f6611d83528473 0xaa5f1c0e50b1d)))) (q (q (q (w 0xde41bd8be9897a 0xb7c2e187550ea2 0xe1c1c4802a97df 0x2fee03f82ca97ef) (w 0x14ba5fec18f146d 0x13842c74c258a92 0x30c638389fc984f 0x30ce20784071209)) (q (w 0x1cd255ac3a51569 0x1cac31b47358f06 0x19244824c378c76 0xca439b4c398c8e) (w 0x191c324878a9877 0x30fe3c389ac987b 0x50c0634c418aa6 0x51c0a083509887))) (q (q (w 0x311e0c68668988b 0x189a51bc18d146d 0x19942904c49829e 0x197c28c4665856e) (w 0x198c28e465f8e46 0x1d0a625c7230cc7 0xebc5644c4d8cbe 0x313e10d86c69593)) (q (w 0x31461cc8b390ec5 0x314e0de83a705d1 0x1d12613cc270b15 0x1e143aa4c5586ba) (w 0x316613d827098af 0x17b43b04c5b837e 0x317e2ac854098bb 0x2812630c7851475))))))) (q (q (q (q (q (q (w 0xbfc50b4c638ef2 0x2cd61cb8b34942f 0xd32632c26304fd 0xdc41a64c6786d6) (w 0x31ae0328bb498d3 0x1b3c636c3570ead 0x1dfc303877098df 0x19043934c71875e)) (q (w 0x1e4c3f1836698e7 0x31de3be876e98eb 0xb3a63cc3e908f1 0x1f8a63dc2cd0782) (w 0xd3a3f1c3690f26 0x1d942bc838d01a2 0x94c1054c7d8bd2 0x82e0d6816d05aa))) (q (q (w 0xb5a63fc54b0a59 0x362048c39b0122 0x129c3a140d9807e 0x320e36d8a571903) (w 0xe6c16b81310ec9 0x1d84267857e990b 0x322637c87a8990f 0x1a42541c3571505)) (q (w 0x154c39d4c8b8396 0x1d944d18108991b 0x324634a8738991f 0x324e10d83b706a9) (w 0x19c264ac2650d8d 0x86c1aa4c9789a2 0x326e0df868e9933 0x146a64ec3b70699)))) (q (q (q (w 0x1d1a64fc5050b3e 0xddc1674ca18b3e 0x189c26484f09947 0x131e26384f28993) (w 0xa34279c5090e45 0x32960ad8636851b 0x732653c5930e85 0xed43b94ca984d6)) (q (w 0x2842aa89aa9957 0xc34050899a995b 0x4940938764995f 0x1c2c30787729963) (w 0x162427486c49967 0x295634a8a54996b 0x275265bc425088d 0x1bcc3b149d5811a))) (q (q (w 0x292c38f89409973 0x1e241ee4a4b831a 0x32561368c949977 0x73265ec3ab16d1) (w 0x29c1754c95992a 0x33062f98764997f 0x32da661c5a50e8d 0x18342a04cb78022)) (q (w 0x194c3848c4e998b 0x23363c388cc989f 0x2f7a525c0651495 0xc2c1744bdf8ad2) (w 0x61c14382b6998f 0xc2c1cf8b5c9993 0x62c0c2890496bb 0x77e3c281de9997))))) (q (q (q (q (w 0x240e20784071205 0xb2c167831f0335 0x194c3828690999b 0x29d61798a74999f) (w 0x58a668c11101e1 0xa043914cd3822e 0xe0408b875499ab 0x336625f86e899af)) (q (w 0x23d266dc237043d 0x14942334cdd8de2 0x337e08d85db0a52 0x3ba670c6f10d21) (w 0x15940414ce3821e 0x339e259849299cb 0xd42674c4bd0835 0x1d52675c11d0222))) (q (q (w 0x4640414ced8ef2 0xb5437889da99df 0xf3216ac39311ea 0x12cc37743cd8cc2) (w 0x276e14b829513fa 0x1de4678c71115a5 0x33d61d7877099e7 0x188c27681011219)) (q (w 0x28c2276cc0b0c42 0x6fc3454a318db6 0x23f41c487549817 0x4ac12d890099ef) (w 0x22c43b2893b0c42 0x2c3428c840f081a 0xa3c3914cf98bd2 0x33f608580ee99f7)))) (q (q (q (w 0xaa0d2c50b0349 0x14aa67fc4bf023a 0x3a42c54d018a9a 0xd438c4d038c1a) (w 0x1c8a682c26f077e 0x1a544b14d078cc2 0x3426151800e92c7 0xdd40154d0b8542)) (q (w 0xa54164837586e6 0x343e10e86ca9a1b 0xb92688c00b0109 0x206a654c2e71952) (w 0xddc584481b91ce 0x345603f852e9a27 0x33a268bc2950e4d 0xfdc20d4d1987ee))) (q (q (w 0x3476076858e9a37 0x1d0a68fc3f7083d 0x1a943b04d218b3e 0x1b4433446a58aee) (w 0x349605285469a47 0xd4a693c6db0e85 0xfec2204d2981da 0x34b61e781f89a57)) (q (w 0x300a0a6c14d0c45 0x123c2c44c038a0a 0x34c61858aee9a5f 0x10262d884090a31) (w 0x1102699c5b30e8d 0x5bc0cf4d3587f2 0x66a69bc20103fe 0x6041644d3982de)))))) (q (q (q (q (q (w 0x289c69dc66906ae 0x2eea69ec6d10c8a 0x12943134bbb8526 0x2c0414d3f8956) (w 0x350e32186669a83 0x2bd26a2c1810cd1 0x351e37f876304ae 0x28226a4c3710eb1)) (q (w 0x107c2374d4b8756 0x353e006841e9a9b 0x33b26a8c16f15b5 0x246a84ced8702) (w 0x354e1d2876e9aa3 0xb8a6aac559019d 0x8743634d578372 0x356e1bb87589ab3))) (q (q (w 0xb8a6aec1710335 0x1df45f54d5f8756 0x358e18b82c89ac3 0x20a6b2c5ed137d) (w 0xc1c1734d678012 0x2ee26b4c2930142 0xc0c6af4d6b8726 0x35b603980569abf)) (q (w 0x2d2a4fbc9f70071 0x5c466d4b4b80a2 0x34d626f8d3499b7 0x2f12139c26504e5) (w 0x15240a84bc58536 0x314e1858c5282a3 0x2e8a687c65b1a1d 0x13a45cf4ba38cae)))) (q (q (q (w 0x2d9e1fb8b66973f 0x1e6a635c28518d5 0x1d7400a479b854e 0x176401385dc802b) (w 0x1c4c01b87148bb3 0x1c4e086802a8bbb 0x2ff238ac29f16d5 0x1a8c5c846d58daa)) (q (w 0x1e6e3ae879a96d7 0xb5200ac1d50029 0x29c2a042d58516 0x2ff613680389723) (w 0x24ba6b7c0190401 0x1b145c54d718286 0x12d420f4d738d9e 0x18f26bac46b08da))) (q (q (w 0x9bc38b4d7782c2 0x35ee1d780389af3 0x1dc43b6826f0e16 0x35fe386876e9afb) (w 0x184c6c0c70b0ed9 0x2b4e3868ad29b07 0xb8a6bfc3bb1afd 0x12ec2f14d85837a)) (q (w 0x28442c885890222 0x135c25684fe9b0f 0x44425b85e29b13 0x362e6c485910b12) (w 0x114622884550981 0x2cbc44d859f1151 0x1dc46b8876c88ab 0x2cbe02880ee9153))))) (q (q (q (q (w 0x178a6c6c77d1151 0x4440774d8f804a 0x20e26c8c5910b12 0x12c42494d93831a) (w 0x213c145884c9b2b 0x2e3e3228b8e909b 0x15dc12d84cf1425 0xe2267c7650ec2)) (q (w 0x11c44984d97875a 0x36662a9853c9263 0x366e05180e900ad 0x28226cec1bb03f9) (w 0x10c4274a09837a 0x4f40288cfc9b3f 0xe4c14582dc99fb 0x36860a1805685bb))) (q (q (w 0x365a6d1c0a3001d 0x4b406c4da5875e 0x1e7206cc57d0aee 0xa2c5f847af8f5e) (w 0x36a6219853c9b4f 0x2cba6d5c0e506a5 0x141467c4b2f827a 0x1c443b94cf98b2a)) (q (w 0x36be150800e9b5b 0x8824a8c69712a1 0x12426d8c00d0916 0xb2a6d9c4df07f2) (w 0x33dc3a84db58236 0x36de5fb8b4899ef 0x87a6dcc5c70b92 0x1b2432d8dbb84ce)))) (q (q (q (w 0x9a410f4dbd8d8a 0x163a6dfc6cb0d8a 0x173c0154dc18b82 0x157420d4dc38b96) (w 0x25ba6e2c52f0a66 0x9b40e5496f8aa6 0x372602580a89b8f 0x16246e5c111165d)) (q (w 0x138c6e6c59112c2 0x1a346b8868a9b9f 0x15640544d7185ce 0x2dda6e8c53d0a8e) (w 0xb426e9c07b0632 0x13f26eac2450486 0x375e31c863d096e 0xb3a375cae10dd5))) (q (q (w 0x2fdc3a98dd98486 0x348e3228d229bb7 0x377603f81170a5d 0xaa6efc54f0a61) (w 0x1a3a6f0c5c50b82 0x8cc1594de3886a 0x23b26f2c18f127e 0x33426f3c5070a12)) (q (w 0x33461a9834d027e 0x36ea6f4c23318e9 0x8441a64dbb8692 0x1d8c4d18a129bd7) (w 0x37be1d2834c9bdb 0xaa6f8c37915c1 0xaa1bdc37b06f2 0x3c21b7c36f06da)))))))) (q (q (q (q (q (q (q (w 0x1dba6f9c353027e 0xe344bb4df58e22 0x86610c80389bef 0x2f726fcc1950591) (w 0x90c66c4dfb8f06 0x17545fb4cd99382 0x1ce26fec7530ea2 0x37fe34c85630626)) (q (w 0x14f2700c379168d 0x15bc34f4e038a9a 0xaa4ebc9d713b2 0x162c2c480e5090e) (w 0x340408c8be89c0b 0xdf40154be9959e 0x167c2be4e0786fe 0x2b644f089b09c13))) (q (q (w 0xa4c6b480a117ca 0x7041734e0b8ad6 0x383e03d82ca9c1b 0xaa644c6fb1911) (w 0xf6c1ee827d022e 0x97413f4e11864a 0x12fc11f802b19d6 0xa8c2de80f09c27)) (q (w 0xd441a68b01026a 0x45c193802b0476 0x1e0c70983df07b6 0x97c13f4e13897e) (w 0x1ec0cd82d09c2b 0x1c3c38880389c2f 0x7241dd82e29c33 0x15846e1852e9c37)))) (q (q (q (w 0x387e11e827e9c3b 0x2ba54ac3011529 0x66a057c3010022 0x2b6e56d8085004a) (w 0x9c08984fd0c6d 0xa4c1828d849c43 0x389638587729c47 0x131e22384c70895)) (q (w 0x151a713c11b0109 0x2bba714c1c91856 0x36fa715c293060a 0x1f343d04e2d891e) (w 0x38be59886908f9b 0x34c25fac3a917e9 0x2945984e319ae2 0xd3a71ac9531c67))) (q (q (w 0xc2c7064e37873e 0xea41d38c2a9c73 0x38f65fe868c9c77 0x3a1dec3bd197d) (w 0x1c3c6f14cbf887a 0x38fe13d81f89bc7 0x20a720c1bd05d1 0x36a2041c53116da)) (q (w 0xc341744e438a96 0xa740074e458142 0x392604d80569c8f 0x72a725cbb1155d) (w 0x43c0794e4d84d6 0x35e06980d69c9f 0xb42728c07f1bbd 0x2b845fb8e538332))))) (q (q (q (q (w 0x394403f852f0976 0x153c68a4e558a9e 0xa6414b8cbe9caf 0x194c38289b49cb3) (w 0x397605185469cb7 0x1c8a72fc7250599 0x12ec7034e618522 0x36760ca8d9c9cc7)) (q (w 0x383e0158e071c1d 0x163a591cb230a65 0x328a732cc27157e 0xe9c1f04ca3852a) (w 0x12ec31f4e6784f6 0x1bdc3394e69896a 0xe444744e6b8352 0xa41c5438f871e))) (q (q (w 0x17145674e6d804e 0x36ae1ba8daa9cdf 0x19aa738c2950889 0xc740424e738c8a) (w 0x162273ac2c9059e 0x195c3934e778c12 0xe343b28b929cf3 0x343c2c488d50bca)) (q (w 0xcfc3ac83a50802 0x28dc42d433f984e 0x14f273dc8cb108a 0x39fe20d8e7d88ba) (w 0x137c2c3800d08fe 0x231a19fcc27067e 0x3a0646e88cf1466 0x235c4628a331195)))) (q (q (q (w 0x2124526885e9d07 0xc7c6fc4a4d918e 0x3a1e5c988dc9d0b 0x3a1a744c31917f5) (w 0xf0c3a84e8b8eca 0x1174227853c9d1b 0x3a4618182c89d1f 0x25a43ac4e939c0e)) (q (w 0x3a5e32586729d2b 0x32c06681130111 0x1a440bc87268113 0x273614289cc9d33) (w 0x3a6e46a8b8b0ccd 0x309a74ec19502fd 0x2420d802701de 0xcfe01a833f001a))) (q (q (w 0xaa74fc10d01dd 0xa747498081032e 0x3a8e02188829d43 0x117422786090a79) (w 0x4fc2c6433f867e 0x245ba4ea5828e 0x107c5088ea5004e 0x5442e4ea7801a)) (q (w 0x9bc13386c6802b 0x3aa61d0803890bb 0x23522c6c58d01d6 0x51c7544eab9716) (w 0x3a9c19f8a110b1a 0xedc1dc80388b1b 0x3ab610b817e9d4f 0x3992757c65b10b9)))))) (q (q (q (q (q (w 0x2420d802701de 0x3992758c033001a 0x1174004852f1d3e 0x3abc2c680331d62) (w 0x51c09f858a8b1b 0x3abc2c680389d5f 0x3abc754458d867e 0x107219fc58d067e)) (q (w 0x10822c6c44f07e6 0x2d8a758c45b096a 0x2d8e20e84210016 0x38ba759cb8b0e89) (w 0x235a717c54300a2 0x3a7a75ac5e50eca 0xe3475a4eb7809a 0x28442c483ad1d6b))) (q (q (w 0x3aee2f28e8a9d73 0xe275ec3031029 0x39de5088ea51cee 0x39da75fc29313f1) (w 0x1a546454e779d72 0x3ae60ce82469917 0x12bc1fa84df1cfd 0x14ba73fc589157e)) (q (w 0x183c6cb4ec188ba 0x365e732813f1cfe 0x3aca51bc6d1146d 0x3adc7324e7f86ae) (w 0x220c5da885a9d87 0x29421c800e976b 0x3b162a0853d0072 0x14bc22e88230b11)))) (q (q (q (w 0x100475d8eaf1d86 0x365e6cb8e77071a 0x213a73bc5491d89 0xa4c1664d939b26) (w 0x3b0e65f85429d77 0x365e6cb8e8d0eb1 0x30b2746c3f5001d 0x3b474685890742)) (q (w 0xcfc7578d971cca 0x3b1670382ce9b2f 0x221446d8015108d 0x14f42ad8b4a802b) (w 0x6243a348478a8e 0x221614c8a6e8313 0x29be01c84e11a39 0x3b1e48e8e8d0b11))) (q (q (w 0x3b261378bb71b79 0x13a468f80291b79 0x3b2401c8589173e 0x253a765ca111d4a) (w 0x1174227852f0096 0x3b24473881b001e 0xcfc6cb8ecb04de 0x208c75b8ec09037)) (q (w 0x30b2760c5890b16 0x3abc760881b1d5e 0x206e19f8d971d96 0x3b2e13788e7001d) (w 0x3b3636483490b1d 0xe2767c6930e35 0x3b367668ed189d2 0x3a9468e85891d96))))) (q (q (q (q (w 0x206c6cb833f1422 0x34bc48e800e9d4b 0x206c6cb833f1d97 0x3b561d0881a9da7) (w 0x3b3675788231d99 0xcfc7668415001d 0x3b4c76a8a6f1b2e 0xcfe7528eaf1036)) (q (w 0x3ba40dc375059d 0x23526cbc111027e 0x2b0c3334ea58e86 0x18f41e287369d9b) (w 0x18f67558ecc878b 0x18f2769cd970b21 0x182c75a4ed58d26 0x3b5e3c188ac9d6b))) (q (q (w 0x164276cc78312a9 0x280c0058d971d6a 0x16426cbc33f1422 0x3ad601a813f157e) (w 0x164c76dceab1d49 0xcfc76fc5c31dbb 0x2cbc2c84ee19b2e 0xdc1df4ee38a8a)) (q (w 0x3b9e291853c9dcb 0xcfc6cb84bb0cee 0x3ba618182ca9b2f 0xe2775ce070595) (w 0x51c2c086091d92 0x365e770833f1b2e 0x15a770cb85001d 0x50c09f800f053e)))) (q (q (q (w 0x3af61498ebc9ddb 0x35da63dc29918f5 0xa4c7494d778efe 0x3bbe137876c9d27) (w 0x3b92778c3051d75 0x4741674ee5806a 0x29ec42d4ef38236 0x3bde14c800e9deb)) (q (w 0x3bd44414ef9852e 0xe413786909deb 0x3bee0a386091362 0x222277ec5bf0055) (w 0x123c7694eff8086 0x2e1477b4ed38016 0xbdc48c4ef78e4e 0xb4414c80849e03))) (q (q (w 0x1df44d64f038592 0x3c1e274871a9e0b 0x91a784c5810d8a 0x123438d4f0b842a) (w 0x217410a86c70d96 0x3c3e501833e9e1b 0x14f240dc2951035 0xe946cb4f118c16)) (q (w 0x3c44497876c9e27 0xa840ce4f158c16 0x3c665a585449e2f 0x3ad278dcd0b0e4d) (w 0x30b45574eb5828e 0xe8425d841b0d3a 0x365c19f8f0f0746 0x1c94694800e9e3b))))))) (q (q (q (q (q (q (w 0x3b6c10a8f0d0cb6 0x37841b685c30b26 0x3c746cb841b0d2e 0xcfc7878f130976) (w 0x3c4e10a86ca9e1f 0x13aa77dcefb0a79 0x17741d080390c12 0x365c75a8efb1e22)) (q (w 0x3c3c1fb83f307ea 0x12ec210845d1d62 0x51c7684eb5867e 0x239c1a485911da3) (w 0xfdc1fa86cb10ba 0x105477d869a9e3b 0xfcc19f8eb50a46 0x365c7878f1d07ee))) (q (q (w 0x99c13082469d6b 0x3c3e14a8f169df7 0x107c20d85c31da9 0xcfc25d8eb50802) (w 0x3c5e6168e029dab 0x3b3c27489c9001d 0x380a4e4c6c904de 0x3c3432d89c90b02)) (q (w 0x37843498215074a 0x365c33b841f0836 0x3b5419f84bb1d6a 0x164c5908eda9393) (w 0x272478e8eb5067e 0xc6c165433f9b2e 0x231437988ca9393 0x365e01a8abe8de7)))) (q (q (q (w 0x280a75ac5891d82 0x184401c4ecf8b72 0x170c5014ed58c1e 0x106c25d85889e1b) (w 0x2ea45c64f1d9046 0x2e3c4404ba990da 0x21ca5c7cba90726 0x2e3c5d4c8870726)) (q (w 0x150a5c7ce871d16 0x163c0138e87965e 0x3a2e501841f1422 0x3c7e2c48eb51421) (w 0x3c86393867d05d5 0x3c8e2c78a6b1729 0x3e4792c1411d6d 0x113c74340f99cca))) (q (q (w 0x107c508858f004e 0x219207cc45d01f2 0x70c01c4e878726 0x21320e1c2e3001e) (w 0x3c942c7484d95a2 0x2945b84ad18b12 0x150a5b8c5430e4e 0x16242c78b9500a2)) (q (w 0x196c10c86c69e4f 0x3cae1c989189e53 0x150c796c04b001d 0x3cc61ae833a9e5f) (w 0xf7c1ed831919a5 0x14bc3088eb69e67 0x3c4279aceb51cca 0x3ce62278f3788ba))))) (q (q (q (q (w 0x3c845c74f3b8d42 0x1794790cb2f154a 0x9c2c4858f01fe 0x1004501841f1422) (w 0x138c55f4f3d8d3a 0x3994792852e9e7f 0xa5c73c4f259d6a 0x3cf476e8f249e83)) (q (w 0xcfc350845d1e76 0x10742c68f369e77 0x2e8c1118c589e6f 0x1a6c38881bf0052) (w 0x117429b8ed50836 0x3b7479b8eb51e6a 0x1a5c79185888447 0x107c20e8a11004e))) (q (q (w 0x31662fb853c8a6f 0x3c8276ac1990591 0x117420d869b004e 0x399479285e50282) (w 0x88c20085371d6a 0x88e19f8f3b1dba 0x14de3b98f3f0b11 0x3ad638881bf0d21)) (q (w 0x1634013845d1e4d 0x3c8620f841d1422 0x1b2c07f82191b7d 0x280c20f8a110052) (w 0x9ca791c65316a2 0xf9c3638691041e 0x2d4429e860d0072 0x3c9e22e844f0ca6)))) (q (q (q (w 0x3cde11186a10d3a 0x370438481410071 0x208c20d8f1d0d8a 0x1a5c5a886531e46) (w 0x2d4479c869a96a3 0x391a791c2231e6e 0x34b41234e47853e 0x9f40be819302f2)) (q (w 0x3cee019871a9a5b 0x3c794826307bd 0x2d44747869a9e7b 0x3a7a1c2231e6e) (w 0xbcc15a4f459e52 0x87a7a3c86f10b6 0xe27a4c6c9006e 0x196c7974f3d9e7a))) (q (q (w 0x1dc0898f3c9e97 0x235a79ec02b0232 0x1b1c7a6c6f10ec2 0x3cf47a585e5041e) (w 0x2eda79ec6090072 0x14bc6f085811e9a 0x10642f2833f1e7a 0xe422e844f1d16)) (q (w 0x5745a74bb78c12 0x21fc545886a9e7b 0x3d3654588829e97 0x1e245db4f4f90de) (w 0x2d4434d8f431e46 0x3d0c30682231e6e 0x16247608a108447 0x1b2a5dbc2231d9e)))))) (q (q (q (q (q (w 0x2eda791c6c504d2 0x2f5a5dbc2230bee 0x3c742c5845d08b6 0x88c7678bb70bfa) (w 0x88c7868f208447 0x7433e81f8976f 0x240cf854f0e4e 0xe041c183cf07a2)) (q (w 0x117455280ef0d42 0x3c947328751021e 0x88c7868bb70eb2 0x19f407c869a8cfb) (w 0x3e61118f0d1e3e 0x3e45a88f270d41 0x3a2c20c8e9481f3 0x3e434d845d089e))) (q (q (w 0x3a5207cc2231e1a 0xd407f8abf090e 0x3e61118f0d01f2 0x88e01c8ba3001d) (w 0x2c020c8c7cd0321 0x19f61ed83df0646 0xf623e6c0650a39 0x43c3d54b5183ce)) (q (w 0xce41298208821f 0x183c55f42098676 0xb22129c58b0b1e 0x5fa19dc293060a) (w 0xbdc79547ab8432 0x9e41234bb78516 0x32d2786c20f17af 0x1f42974cb5891a)))) (q (q (q (w 0x32ec0fa83de9e3f 0x3c8609e854683eb 0x2162028c051001d 0x216a793c8810f36) (w 0x162a795c8830f36 0x15140af8f37965e 0x113c22e85f70c6e 0x381c6b1415f88b6)) (q (w 0x3d0e27284409ac7 0xe27a8c5f70b11 0x1dec5a1409d813a 0x163c07f8aa49687) (w 0xb2419080849ea7 0x16a445d4f55859e 0xc9c0b14f5791aa 0x184463283db07be))) (q (q (w 0x26b43b8876f1cda 0xa422e86990efa 0x2d0c20f841d004e 0x2052736c33f01f2) (w 0xc2475d872702ea 0x1cac3b74ebb8526 0x14bc535870d1eb3 0x183c5688b950072)) (q (w 0x9c25d8dc10c22 0x3ce4411841b1e3a 0x39b619f80f91cda 0x1dd416f8a030ea1) (w 0x19e47ac4f3981f2 0x3d4c56887270a5e 0x106c20e80270976 0x3ce473686931046))))) (q (q (q (q (w 0x29fa33cc0f9067e 0x3ada53fcf23196a 0x2b447328abf006a 0x3ce60ba819a9cdb) (w 0x107422e858d1d15 0x3b3c7708e6c9d17 0x3a2c2af859d00f2 0x3cac46b4f5981f2)) (q (w 0x19e434c8f591eb7 0x208c5684f5981f2 0x157c2ce8ecf1eb2 0xb8a2cec0f91d16) (w 0x2e147974f598392 0x3a2c22e852f089e 0x1174745852f1cda 0xb440cb800e889f))) (q (q (w 0x205c22785291bc2 0x3e434c831b1c0e 0x1a647518e8b0832 0x113e2ce867901f2) (w 0x15342cecad10a5d 0x3d7605a83d88cf3 0x208c20d84bb0cf1 0x3e607c8e8b089e)) (q (w 0x113e3628f230e35 0x18d233ccead0071 0x6dc01c4e8b8efe 0x351c4864ead8cf2) (w 0x3d865088f509ebf 0x3a227b1c5a9113d 0x30fa7b2c29506d6 0x8741aa4f678abe)))) (q (q (q (w 0x37ae1b68dea9ed3 0x9c27b5cf571141 0x71401c4f6d83ca 0x19e615086570cf2) (w 0x3dbe27284e90d21 0x3dc632b82a10e4d 0x3c7b9c2a30e4d 0x3dde68e800e9eeb)) (q (w 0xd527bcc3790eb1 0xaa7bdc03901d6 0x16242c584af01ca 0x3b1c2628f769efb) (w 0x3df27c0c0f91eff 0x1d826f5c2a11bd6 0x85c6164f7d8de6 0x23547598357069a))) (q (q (w 0x3fc1b88c2d8542 0xcfc7c08deb098a 0x3fc616875901f2 0x3e0419f8deb098a) (w 0x2dac46e44c581f2 0x36bc1a64c2d91a2 0x2474702821506da 0x37ae26280f9067e)) (q (w 0x3da27c0c14500ad 0xd0c3654f698542 0x3e0453743438b1e 0x86c0158119001e) (w 0x3da46848355042a 0x2c2a537c3430b0e 0x161c5544b0b8542 0x161c7b44aa98e4a)))))))))) (q (q (q (q (q (w 0x34241a74d0f9a1e 0x3e46f58d0f0b0e 0x343c7bb84c5067e 0xcfc07c84c51bd6) (w 0x3e0e5548f769f03 0x3e0c1a184af14dd 0xcfc6f58d0f1f02 0x1b2a1a1c4c501f2)) (q (w 0x3df461644c58696 0x32d4791803894df 0x3db41234c2d81fe 0x8345eb4cb5841a) (w 0x19f2687c36d17af 0x18b41ed467d8f12 0x17e401c8bd703e2 0xd320f8c27d0cfa))) (q (q (w 0x7c41068bd71e1e 0x9ec2fb867c83e3 0x7c401584130d42 0x3943048039067e) (w 0x7c41a0872683e3 0xfd42c780ff07ee 0x20ea0f8c60b0686 0x1a42316c851031a)) (q (w 0x88433ec26504d2 0x7c66a481f09077 0x9ec1ec830b171d 0x2e3e2f285f90072) (w 0x7d65c7878903e9 0xf7c6328e150d21 0x1a74350815f0f12 0xfdc1f9840103ea)))) (q (q (q (w 0x2e54085802519c6 0x30b407f833f0016 0xfd42c781f107ee 0x1d620afc60b0686) (w 0x57c2c780ff19c6 0xd0c1fa800b03e2 0x7c632288ce82bf 0xd0c1fa815f0b11)) (q (w 0x7d65b1858e82bf 0x2d8e1b78bd70055 0x2e3e1a6825d07b5 0x295e5c68a571085) (w 0x21625ebc69514dd 0x2e3a42cca57171a 0x295e14a836b0636 0x21926f5cf631171))) (q (q (w 0x2162787c8690b52 0xfdc2008727052a 0x57c2008bd71d56 0xfd42f283f7185a) (w 0x104c5b148598686 0x2d8e006819d0d3e 0x43a42cc60b10b1 0x2f5e5ca872b0e62)) (q (w 0x1c62792c58f1e4a 0x6646b14f6389d2 0xfd40058f249edb 0x182430680389e4b) (w 0x7d601981f49f03 0x3c940fa869314dd 0x57c19f84011f02 0xd0c1fa83f7185a))))) (q (q (q (q (w 0x3cd20fac8590bca 0x2e54013842117ae 0x31943b74a6f84a6 0x29bc34c877d07be) (w 0x2e5467180250216 0x21640fa82530c22 0x30b40af800b067e 0x57e1a183f507ee)) (q (w 0x3fc393834119c5 0x16220fac7590b1e 0xfd41fb81f502be 0xd520afc3430016) (w 0x8e20fac2a10422 0x160c6f081f51a12 0xcfc07c84bb083e 0x3c8c7c040f982be))) (q (q (w 0x3e41fb815f0b02 0xd061b7835084a7 0xd0e1298edd02bd 0x235a42cc3791249) (w 0x29be2f289259efa 0x3d3c3b086f10855 0xfcc53785e511ae 0x3e47c0885907ee)) (q (w 0x57c2c183431226 0x3e6129860b067e 0x94e1ef872d07b1 0x216a1a1c78313fd) (w 0x211446a88830fde 0x1fbe25d84208e5b 0x14f242cc6930841 0x148c07c84bb0cee)))) (q (q (q (w 0x66416649ff82be 0x2d043178f10859b 0x9dc1b78cb4972b 0x1a742ee84eb0072) (w 0x3ac7588677067e 0x16fc0158f130b22 0x347c50880f91b0e 0x3b8c0af84bb13fe)) (q (w 0x2844210845d0cee 0x27fc07c8d870b7e 0x19dc5ca815f0976 0x12ec4ff80f91b0e) (w 0x2d8a5cac33f02be 0x13ac01c878714ae 0x3ac0158f130bba 0xcfc6c385910b7e))) (w 0x347c508867701f2 0x2e5434c841f1d62 0x27fc0af84bb0842 0x14af)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,218257487577106),(10,9372062984418702459000),(17,224855228514332),(24,222656339492894),(33,1144037462735388731),(36,24785303817050211028729875),(40,106663500800151),(48,4611938249146934468633),(65,7969952814327376576658),(68,534854176828936405283429826696),(72,4685725226541284319257),(74,123710024827038),(78,927842140230459543),(87,4464440851152175808532),(106,104465887019161),(107,27505866598602031528951835),(108,698225990808482368784529850389),(124,1062977620131143877),(127,120960977551519),(132,3542202753600092225566),(135,1153025970560802971),(148,1270064574820999191),(151,120960574890180),(157,1008928922883293336),(166,436900847075713049),(168,139103322153108),(175,1062977619929817285),(178,119855291048031),(181,1153060607929000124),(193,15101321390),(196,116556621946940),(200,22971509232241996432949276),(210,218259165700130),(217,6198790602642570936341),(225,510089936098419493731738828946),(232,4665513812750333788452296886345887),(235,14496292887),(237,11215872622586547699720),(239,16980467937),(248,138554169589859),(250,855786745148760218),(260,737844302162181460226912567322),(261,405634195730033641538971163176512285605923),(268,1058459173606678686),(273,71939609590682877617750162),(276,1342130966160039973),(278,562984042241605677),(284,855786745484386458),(293,77380587629357580984950969),(295,499930348118155300),(296,1342104577746755623),(297,9187527991886756577440),(298,423388398255448090),(313,102266125508775),(326,53881774465043),(358,6789217068525815144596),(362,69823804902848700724215863),(366,571989591960371222),(367,9445872513348911407290),(407,145690391314460),(410,382838407678042141),(413,846777347407683748),(415,1062977619862528191),(416,918838790138970266),(417,139104932954331),(428,136904701624521),(439,13691756731),(442,112162871140533),(445,139101912670395),(455,1765453939111059511),(478,1148518522240155807),(482,77380439947316950984163519),(486,490946789235949621),(499,131407411994782),(502,45084607799346),(514,2176968031417273655316),(516,562996688169050185),(533,8781690634857772146863),(534,8338914723448055431363),(546,98966449619093),(548,15772041379),(551,76775497467204114939756746),(552,71334740848004541286244489),(554,1008926177526521949),(574,8338860679152814031043),(588,15772082339),(590,15168102547),(593,1121523314298650777),(610,71335294344902343807885467),(611,12396644404883387613192),(612,101553347943871697564270624),(613,77379554481080115448578208),(615,314468810276265557482871078942),(630,2535541389237231457416395994005534),(631,855785096552505507),(633,53881774424083),(647,1071986469458256035),(651,16711950519),(666,136904298922167),(667,77077655076579184211435710),(710,128107333345477),(718,8117553799512148492474),(730,29017651170518961221894172),(748,1135030266232520916),(750,139654017663206),(762,1053954476615459010),(781,1139539913106489500),(782,3136216737648679919641),(783,53332421550153),(790,954862088324022309),(798,138554170458180),(808,1769983380348567580),(814,128658297348243),(815,490942942623186994),(817,445903097857089556),(818,32946623168244965777489940),(827,128106796474565),(828,8523323606392395554974),(830,1040455772025512107),(850,38387416644909388329082962),(852,90069069184355891866329122),(863,72241988714110318246510746),(874,7181082669),(882,16913375466),(883,1071985919098437741),(885,8744810654761462890668),(886,1067481769648562348),(889,128658296529007),(905,112161730027669),(906,104465954168979),(918,1135009372759720088),(922,139104932921528),(926,1153058409375531161),(941,65289853013548929068187689),(965,213859441066002),(966,846779546229620799),(967,216058464321554),(968,127008492822678),(969,220457182003228),(970,224855362748446),(973,92367500042293),(974,213310356422684),(975,314474553006008669839607316510),(976,217708402933788),(977,220457316237342),(978,222656205258780),(979,14351972259497553444882),(980,213860246470686),(981,581900130373797246123438792862),(982,217708537167902),(983,164382088986652),(984,382838407476576285),(985,102816686710948),(986,3219755),(987,3252501),(990,3252503),(991,2576175533992838726853761161199640),(992,1769961388371255333),(993,3219739),(995,75264229467177692486492308),(997,136904701452441),(998,382851052867067929),(999,3252519),(1001,3219787),(1002,139100771770522),(1006,16711950489),(1009,4575134837390646280220),(1011,2877975834164675854366),(1013,68726389317673),(1014,3252549),(1015,121510263587013),(1017,3187019),(1018,1071985919098699949),(1022,8670987648569087393987),(1023,8117526766917053014168),(1024,563003285842649141),(1026,981853444753547317),(1027,1121523315104096440),(1029,67103500542409780936212632),(1030,3187055),(1031,71032620136623418419798216),(1034,6789217068525479542932),(1035,959367887847751827),(1036,71939757254721205549359317),(1037,918837140468826260),(1038,283757564930498568),(1041,13624737989),(1042,990910679573160136),(1047,68726724976685),(1050,68725651234845),(1053,70730683861140239514165410),(1054,68725986779165),(1059,1121518366294982811),(1062,102266796671027),(1065,140754468823259),(1068,9187528014428355788997),(1070,1062978719843868847),(1075,136904298897561),(1080,127008694321353),(1090,959370086870974611),(1094,9445872500154771898528),(1098,810733705035440277),(1100,8389042221),(1105,123707340300424),(1108,1153061707239186583),(1110,17181909145),(1112,423388948615307290),(1118,990910679572381794),(1126,136904298897591),(1132,216059739791394),(1135,972894630655205529),(1136,6789217068525546659988),(1137,8560329690579088072873),(1138,118760544854169),(1139,1071986469458452675),(1140,215509513912350),(1141,2877989338365145890834),(1142,31132717844420014532444178),(1143,8338914723447854104771),(1144,1008922878186094661),(1145,1076486768202145989),(1146,69826370822199),(1147,104466155479194),(1148,1148538865957069002),(1149,1148547112361484495),(1150,139104127639708),(1151,8486511134105437519910),(1152,2988723862498156331038),(1153,3136257270044453732370),(1154,2804202360970796040210),(1155,1062978719374139562),(1156,8486506695383976550550),(1157,216059135492124),(1158,2878034374362090684444),(1159,8781708649255677542556),(1160,1139541013624758459),(1161,139103053766828),(1162,53881573171255),(1163,15772475570),(1164,3800308533151081578537),(1165,846779546229530778),(1166,999920078253678739),(1167,66499000599488435621978266),(1168,81919790981202),(1169,8264952076524132671509),(1170,139653682085982),(1171,140754468577483),(1172,1067474072664383642),(1173,130305752391836),(1174,60480320782378),(1175,131404995747998),(1176,111608819728491),(1177,1121523314097201315),(1178,1071985917487964323),(1179,1148549312122773662),(1180,136904097570966),(1181,69825498677327),(1182,53882177364018),(1183,7248601124),(1184,53881774612516),(1185,382836208453361689),(1186,562982392772861988),(1187,140754468831413),(1188,140204713017525),(1189,1121496924677259414),(1190,1148541613997891744),(1191,117111478861974),(1192,1040455772226789542),(1193,127007888842902),(1194,140754200232119),(1195,140204713017564),(1196,140754200363191),(1197,139104932921527),(1198,6912770084),(1199,68725987041340),(1200,140202431004822),(1201,1121523315305259177),(1202,139104932790456),(1203,1040432131384615062),(1204,16980213949),(1205,1013431976647631002),(1206,120409812099222),(1207,140204444491926),(1208,140202833780886),(1209,104465887043734),(1210,563003285439995957),(1211,69825498669118),(1212,140200283381914),(1213,140204444549304),(1214,252231819259576340),(1215,140754200363209),(1216,140754200363189),(1217,14966317118),(1218,136904768659625),(1219,136904097325209),(1220,140754200207544),(1221,136904768659640),(1222,136904768757976),(1223,16712007905),(1224,140754200354985),(1225,990910679573176515),(1226,1058467972921286810),(1227,129207314800794),(1228,1121500773102297238),(1229,102816686727318),(1230,1139515171880214682),(1231,562982392772861993),(1232,855787295844245658),(1233,8523472958),(1234,1121515067961417897),(1235,990910679573176521),(1236,1040453574210429078),(1237,123709756735638),(1238,140754200232117),(1239,69825498570784),(1240,113262516822174),(1241,69825901084719),(1242,1071984270166999241),(1243,1153061707843354831),(1244,6912786470),(1245,7382818886),(1246,140200014946454),(1247,69825901346895),(1248,140754468700341),(1249,8080529691030267969683),(1250,1121523865061089461),(1251,1035941177416278213),(1252,1121499673456427156),(1253,71939794188723605458084010),(1254,562984042241630234),(1255,7010609525906390458528),(1256,129208119943349),(1257,136904768422041),(1258,828762948695810071),(1259,9445854488502490955929),(1260,1153058408301502617),(1261,623993719630913865353629384876),(1262,8302007703607811686536),(1263,999917878425231510),(1264,1013428677307342998),(1265,16040058942),(1266,69823804943418487947124798),(1267,6789226075724801400982),(1268,6936804533563976638627),(1269,70124486727690471777525896),(1270,8560118007651766665352),(1271,127007083143318),(1272,69825901322319),(1273,120960574922953),(1274,382846105064603668),(1275,71939646596776409353797790),(1276,1139511872942653588),(1277,140754602934455),(1278,71939757146614470708412578),(1279,1062977619862659269),(1280,140754468692125),(1281,121510263562434),(1282,140754602934471),(1283,270246767524782099),(1284,855784546461147305),(1285,70126220762173494508462216),(1286,819753549076562071),(1287,6752323574330410852500),(1288,14228742341),(1289,4095654622004349616158),(1290,59380205264969),(1291,4464494904794943995929),(1292,8389484636),(1293,68726725288021),(1294,414377900465627161),(1295,8191246112243277250598),(1296,265743167897444377),(1297,817073675336435017756311044138),(1298,279253966913970198),(1299,8389484604),(1300,7181344845),(1301,3136320333084090449948),(1302,56629546901545),(1303,1139510223473770644),(1304,68726054035529),(1305,69826169856038),(1306,1053968769662468258),(1307,68726657818665),(1308,70730351788226115544768659),(1309,1153060607929049276),(1310,1044962120432017571),(1311,8781690634857772146851),(1312,436900846270406681),(1313,1153058409375244457),(1314,12818833502),(1315,50583239802953),(1316,15905603620),(1317,3136275286093304504345),(1318,9298194940031231033412),(1319,12684599388),(1320,53881573138485),(1321,60480052191267),(1322,9187518980837935972488),(1323,628949710991521569249382932667),(1324,495452590436704297),(1325,60480052191273),(1326,3136198723250170396697),(1327,136904768561336),(1328,1121523314768552072),(1329,15905603652),(1330,6936818042711980367966),(1331,140754199945369),(1332,59380540547113),(1333,128658296758419),(1334,65289853013548929068187684),(1335,139653682086111),(1336,436900846606327881),(1337,855787295844262058),(1338,544968543952085028),(1339,69826169856070),(1340,1117020814183030952),(1341,68725651234869),(1342,65289853400927223680278664),(1343,628944875251336109587426926794),(1344,15905824860),(1345,14832607357),(1346,8389091373),(1347,15168004259),(1348,140204712902839),(1349,69825297080375),(1350,69826169856094),(1351,2877899259225504448536),(1352,50583642480713),(1353,15168086163),(1354,4464440851153048338457),(1355,6912884786),(1356,1121524415756566713),(1357,140204713033950),(1358,7010609521507941220505),(1359,50583239729172),(1360,1153061708111864030),(1361,8523395668385687912600),(1362,837767947586076827),(1363,140204712902846),(1364,71032767728592055201939643),(1365,7859159753297432559763),(1366,68725987065885),(1367,127008492921033),(1368,9187491980683802968224),(1369,140204444418232),(1370,140204444467387),(1371,15168135351),(1372,1148557009912447198),(1373,270248416993779748),(1374,140203706269883),(1375,128656686538949),(1376,9445872498505571590333),(1377,15705358435),(1378,122059079803039),(1379,140754200363221),(1380,17181958303),(1381,140754602614943),(1382,140754468700347),(1383,136903963353236),(1384,990912328102264981),(1385,140754603040943),(1386,50583642480708),(1387,59380540809289),(1388,100617260621977),(1389,4300326452619072284963998948040850),(1390,1157529020365422758),(1391,139103322218668),(1392,139103053717676),(1393,136903493410975),(1394,1153060607727730907),(1395,13221330980),(1396,15906717853),(1397,1040435979809480854),(1398,571990141984759834),(1399,8523251547150365376681),(1400,11953976594708134690852),(1401,71939757254703061325463715),(1402,7382818854),(1403,8670987641972017627331),(1404,122060287893699),(1405,9445854480807251869865),(1406,136902688047273),(1407,12684599404),(1408,123156108107928),(1409,140203706245310),(1410,122060287844547),(1411,1121515067961442473),(1412,855787295844245674),(1413,1058450378654703779),(1414,69826371133531),(1415,8670825501939333439642),(1416,252231819058339862),(1417,1153058407294894249),(1418,752131927787847702),(1419,1148547113099706558),(1420,68726725288027),(1421,855787295844130979),(1422,12080996517),(1423,1153058407294771353),(1424,139104932954299),(1425,66498779274518520949809202),(1426,28714792440736857998065692),(1427,122060286779415),(1428,13288783967),(1429,38388006895683750760767516),(1430,140754200305848),(1431,102265051635863),(1432,15504007314),(1433,562980743304069149),(1434,69825498406943),(1435,69825498374175),(1436,499930348655099951),(1437,8744815157811736830106),(1438,68725651185693),(1439,68725986730013),(1440,140754602959038),(1441,1148554809278423230),(1442,1067481766225600674),(1443,8670825501939333480621),(1444,1153060608599883932),(1445,100065961246871),(1446,131406539382934),(1447,65289410679062857581273236),(1448,70426939602078055414423712),(1449,752135226389880882),(1450,1071983720075485350),(1451,1153060607929049275),(1452,65289632134584929007206536),(1453,65289410679062857581273238),(1454,127006143865001),(1455,136901748498596),(1456,9298230999068712730826),(1458,74962182506741867878875302),(1459,9298230999067840258243),(1460,17114603710),(1461,126452226678852),(1462,118761551593629),(1463,76170591758970140204040388),(1464,8670942601027673055410),(1465,15772442770),(1466,66499000662538279307149458),(1467,6936804533563573993620),(1468,103366442524835),(1469,1071984270166769859),(1470,65289853509024612403929224),(1471,65289853509026811628535944),(1472,15772180658),(1473,15168086179),(1474,15772065955),(1475,76775608138658059206213848),(1476,9371981917425580884038),(1477,15704498285),(1478,7248633924),(1479,77378263064863823443148975),(1480,122060287697055),(1481,1144042956669296708),(1482,76171477283759818544996549),(1483,100064081723451),(1484,17114800281),(1485,1017936125225369795),(1486,140203236384958),(1487,8670987650768714547362),(1488,102816485245081),(1489,1071983718196175011),(1490,8818561578617231671459),(1491,4464440855001540362265),(1492,9297996782744386895935),(1493,819747501359702073),(1494,959367887847833757),(1495,8560293671679284551816),(1496,17114587310),(1497,571989592027619350),(1498,6862999512076115132436),(1499,4686017986905946644521),(1500,279255616248537126),(1501,1121500773102297254),(1502,213860716535842),(1503,127007083389081),(1504,5503361059),(1505,436899197338689561),(1506,1148521271623344298),(1507,50583239802957),(1508,1022438076189417580),(1509,586854307718535750471763902618),(1510,2251540603391880423469506143387666),(1511,139104127639741),(1512,140754468823260),(1513,140754200232089),(1514,53881573171253),(1516,8744603470484557111450),(1517,1071983720075387046),(1518,140754468823253),(1519,1153058409308496073),(1520,1153058409308397769),(1521,990912328102273181),(1522,855785096552530073),(1523,25390246315180194898550802),(1524,9187546022779618304172),(1525,140754200207513),(1526,1153058408301519001),(1527,9445872513348911407301),(1528,7181320242),(1529,38386272807148185243189276),(1530,13825990839),(1531,139101912670389),(1532,382835108740407321),(1533,7859159753297432559769),(1534,131405465313438),(1535,111613786210450),(1536,3136320322089578283044),(1537,53332421550100),(1538,27506124907062259125338139),(1539,572015983460802601),(1540,628943666177924526870420431049),(1541,8781695141208057569449),(1542,436900847008981065),(1543,120960574849177),(1544,53882177216562),(1545,58829979541554),(1546,122060287697049),(1547,122060086370457),(1548,1769967986112372780),(1549,50583239565331),(1550,140754200355017),(1551,59379332751396),(1552,1967604204936899590316472741904412),(1553,240186060172929849473211006996),(1554,123709823819924),(1555,120960977592474),(1556,46734747705364),(1557,127006949097630),(1558,8707921672962920112330),(1559,986397181723525270),(1560,581901641568073349944506171554),(1561,3136257265096450080786),(1562,100064081469499),(1563,75264229467180991491211424),(1564,445898147504554002),(1565,1153058408301404313),(1566,26106159122),(1567,136904298922165),(1568,16711950517),(1569,57732997009081030029770888),(1570,1004406083547381919),(1571,59380205002793),(1572,436899746758762521),(1573,382851051658977300),(1574,563000536661114930),(1575,1062978720179380399),(1576,571987942693027887),(1577,100617059377302),(1578,68726724976693),(1579,139103322210492),(1580,123709756735686),(1581,8781690615065019236521),(1582,69826371133519),(1583,122059280818326),(1584,139103322202300),(1585,140204712902855),(1586,131403519197352),(1587,855786745685754026),(1588,1139515171880190122),(1589,4612068856835065946137),(1590,1153060608667254845),(1591,1153060607592603709),(1592,17114603679),(1593,1458275),(1594,2804179850670448672796),(1595,140204444598462),(1596,12175256455500821782597),(1597,860287045637144723),(1598,465521978620982868001753358418),(1599,990909029500354708),(1600,68726725124165),(1601,68724644552745),(1602,571987942693027871),(1603,4685896383120481574938),(1604,1751970081485447198),(1605,5050909321196418182810300444950690),(1606,1153058409375604920),(1607,4685905389768638054430),(1608,1121523315305283753),(1609,9408897926320587399322),(1610,71335294362929935181734050),(1611,495452590437032015),(1612,8670825501388973662362),(1613,8781695141206178521257),(1614,9408686257138100986026),(1615,68725584338964),(1616,68725584339004),(1617,1139513522209980564),(1618,8302034753247350751391),(1619,14832083052),(1620,69520023853916902279889046),(1621,1148548761762881719),(1622,123709756465305),(1623,12550856857),(1624,8523096095),(1625,1148547112294277310),(1626,39549320100205198233345256197312585897),(1627,3800358079344857653273),(1628,69826169856062),(1629,628949711434202872629452800160),(1630,17114603703),(1631,127006948999314),(1632,69825095778335),(1633,68725584134173),(1634,120411020058774),(1635,855784545857093782),(1636,30789882634260),(1637,2804202359321729925138),(1638,75262569062031781549850772),(1639,1148547113099509926),(1640,66801195160903945496641682),(1641,1008927823371681944),(1642,12013289554),(1643,1153060604975784093),(1644,9445872506752848011429),(1645,102266259726501),(1646,131400162828343),(1647,4543806986609470246422481086881928),(1648,1040455772025438319),(1649,851282594758877330),(1650,65592084932391524614971538),(1651,1067481768373346498),(1652,130305551278274),(1653,995399983804268701),(1654,140204712886453),(1655,851279295821291666),(1656,140754603008175),(1657,140204712976559),(1658,140754602934431),(1659,1153060608600146101),(1660,69825498669141),(1661,53881573171235),(1662,102265387180183),(1663,130306960498860),(1664,136903963353284),(1665,120960977199251),(1666,9372022478411073536182),(1667,59928887050277),(1669,13020651699),(1670,918837140670292132),(1671,1062952328142102692),(1672,954870333856481429),(1673,1139515171880214698),(1674,990910679572979865),(1675,15168135349),(1676,130307363242181),(1677,124808261599429),(1678,990912328102273171),(1679,124808798503109),(1680,68726725238869),(1681,8389484580),(1682,122059079737491),(1683,8389361741),(1684,8080520683831013228691),(1685,1035952722691031239),(1686,77682191579682167781089416),(1687,1058467972988494019),(1688,1040435979809603753),(1689,68725181480989),(1690,126457461932231),(1691,70124486750212318741995656),(1692,94569275646117),(1693,6789217068521452486717),(1694,828761849184886891),(1695,59929893904416),(1696,878300893853974677),(1697,7248601156),(1698,11073847394),(1699,8523669551),(1700,139104060407995),(1701,1148518522240180390),(1702,574469468045031985667647225992),(1703,116561924366499),(1704,64079857656643871671869592),(1705,140754603065531),(1706,7416419867933875011720),(1707,7010591510958326489251),(1708,8781713157805590405283),(1709,1139540462862295221),(1710,94569476980901),(1711,1148518522441580710),(1712,140204444393625),(1713,918833841732657316),(1714,69825901371471),(1715,810737553594581141),(1716,100617462005913),(1717,571989592027619366),(1718,7859114700806605160595),(1719,70125113957525223174865049),(1720,574474002033287802400930152614),(1721,1071980969685131373),(1722,70125667485961969869537416),(1723,9408852909568317587609),(1724,1076488969238724799),(1725,140201558532270),(1726,140754603040990),(1727,1153061708111470767),(1728,1153061708111790287),(1729,140754603040975),(1730,7010591510958326538409),(1731,9298167941526634266821),(1732,15034097867),(1733,9298167941526634266833),(1734,1148554809076932759),(1735,9298167940976408625325),(1736,8191340768108593004690),(1737,837768498012176421),(1738,1053963822665654466),(1739,128656485163167),(1740,136904298971334),(1741,986386185600532627),(1742,70126220762172394527023240),(1743,9371954898027645567028),(1744,7047457964312231051411),(1745,106663500832919),(1746,17114448063),(1747,58829375496247),(1748,122060287893705),(1749,66196215737755668879589533),(1750,1148544913472209071),(1751,106665178718354),(1752,7637866384454172639403),(1753,119860459299015),(1754,8154307658476785385629),(1755,9445872505651323117724),(1756,9445872505652464279733),(1757,860282098304696475),(1758,71939794188730202729169068),(1759,71335294344902343740719266),(1760,986405430141468826),(1761,123709890928812),(1762,8302025742198999892116),(1763,1076460377775333538),(1764,819742003801809045),(1765,121508518387863),(1766,9408839397119228428474),(1767,77077839544019370745839802),(1768,8191259701116008644754),(1769,6936791017816621031577),(1770,1067454278904684692),(1771,77379554490087314837536928),(1772,8744603467186022228116),(1773,77380587426671405947003028),(1774,7969952806079764340889),(1775,117111142949012),(1776,121510733455532),(1777,9408884439712907468966),(1778,463901551501918253),(1779,31132976175410885589000222),(1780,4021732515179359797276),(1781,8634085149369223168093),(1782,4685950432361981526046),(1783,1148521271623303338),(1784,1139532216055341243),(1785,539799590273130441112164728978),(1786,1153061707843092655),(1787,105011884073051),(1788,6936804533563976655011),(1789,139104932946133),(1790,1153060608667197621),(1791,1121513418693992617),(1792,9335110951675620638893),(1793,136904097571014),(1794,8670969634721742938284),(1795,13691756725),(1796,4612095892728226332698),(1797,8301940157861751857305),(1798,8523224525002509721750),(1799,7527100343922682331289),(1800,77380439929292655125037225),(1801,626472924255425520687281299624),(1802,97318323159207),(1803,465521072037501322492722258073),(1804,140203773452446),(1805,9408879910273146044591),(1806,1013427025690697876),(1807,97318457376933),(1808,557140121178950018838637551765),(1809,855784546662473897),(1810,1148547112495603902),(1811,995412076083191954),(1812,8523395661787611512982),(1813,1040435979809628329),(1814,584378731273516566066379456674),(1815,8781690629360213868699),(1816,574474002033256276653447127206),(1817,127008828219543),(1818,1040456322788171959),(1819,846779546565230746),(1820,1040432131183288470),(1821,127006949236919),(1822,72241878051680066983215262),(1823,6789190041979778793608),(1824,7010591510958125162646),(1825,122060086567113),(1826,104465886920857),(1827,13020618931),(1828,801725406336155795),(1829,1148544912868319406),(1830,860287595661549730),(1831,981888635099136155),(1832,117111143178393),(1833,6936804533563641110676),(1834,9335011869184880877721),(1835,120960574726297),(1836,127006949154995),(1837,1148547113166889161),(1838,122059079540883),(1839,1022418282630906004),(1840,53881573171219),(1841,121509256863925),(1842,1053963273782206618),(1843,9445561728687785975968),(1844,9445746394416463519904),(1845,481941791554527273),(1846,8634067138823836876949),(1847,1121516718033969300),(1848,842271547012087957),(1849,7181205540),(1850,524943402849046212464709173394),(1851,68010268667058955740266654),(1852,15503605923),(1853,128654941421676),(1854,1049460772458512581),(1855,15705022589),(1856,9372081025208846090278),(1857,139653682085926),(1858,9187325324955051434147),(1859,7822239212209657339963),(1860,959370086871089305),(1861,9408852909568586088656),(1862,111613651992722),(1863,128108004450501),(1864,846777347407757476),(1865,112162468438180),(1866,139104060408012),(1867,60480321019942),(1868,1071983720075411619),(1869,138554169376836),(1870,68310987331315434731651235),(1871,837756402512601234),(1872,7859231810341714550933),(1873,1144037463138140328),(1874,16912318556),(1875,140201558532283),(1876,113262516986014),(1877,16913350765),(1878,559611164336586054877685506206),(1879,120960977461407),(1880,128107333427397),(1881,15704498236),(1882,9408879933363896836265),(1883,102265185853589),(1884,584364524697841972512619298978),(1885,1121496924677275796),(1886,824258248886730900),(1887,1139511873076895892),(1888,576947161807529617883995259038),(1889,1040450272051249298),(1890,918833841732616340),(1891,8191345281054807646370),(1892,8707921659766834151599),(1893,8670969634721742938274),(1894,128658296373316),(1895,1013431426891686082),(1896,131406606360750),(1897,71032583252144118314819770),(1898,6936804533563976687785),(1899,16980582553),(1900,139104932790455),(1901,16913350748),(1902,16913350877),(1903,128657693302997),(1904,129205636866194),(1905,67103463635404787455312028),(1906,1144028117624897718),(1907,999920627606929605),(1908,846777347407757460),(1909,918835491201499284),(1910,7158196988744320671892),(1911,1153061707239121071),(1912,824258248953856148),(1913,995395035397914781),(1914,102266662002780),(1915,129207784456373),(1916,13020602547),(1917,8707723493685574607012),(1918,1013431426891743404),(1919,9371954898027645567102),(1920,4464575970687882510377),(1921,64080005244108909296451736),(1922,140204444418229),(1923,1144045712428490926),(1924,5152316418058945409741850786095278),(1925,71335294173757310892351652),(1926,8707921652069178908836),(1927,8265096208206829166646),(1928,140202431152326),(1929,8707921672961711890605),(1930,9445881504055290224798),(1931,9187464954137028182174),(1932,8191327255110419177624),(1933,15168192699),(1934,999919527222878402),(1935,990910679572783257),(1936,122059079540891),(1937,1062978719843958959),(1939,8633913994994082898026),(1940,8781713157804248031390),(1941,102266662355071),(1942,106663500767381),(1943,972886384183623829),(1944,4611951759945816686618),(1945,633893008114329787857198514334),(1947,8191345281054069194903),(1948,124806113853605),(1949,1144045712428351647),(1950,65289410679062857379946644),(1951,131407344656581),(1952,15503630499),(1953,1035950523265114306),(1954,71939794188732401953521810),(1955,6715425557287683899412),(1956,589330793994100344802803810466),(1957,8486340043501166444638),(1958,102263104978999),(1959,102266796236894),(1960,123709823869130),(1961,8117553791813754970268),(1962,616558219569349973360910762130),(1963,138553498247253),(1964,8523251547150365376687),(1965,139650460450984),(1966,57430913236225699318259861),(1967,38387195153366215794343964),(1968,1013430877135995077),(1969,1144045712696926382),(1970,117110539198617),(1971,136904298897589),(1972,1058450378587398298),(1973,138553499222109),(1974,918833841732690089),(1975,1040455773703495846),(1976,15503679651),(1977,15168135315),(1978,124257834590370),(1979,8117553791814291906722),(1980,1139540462862295213),(1981,66196289538246061134823594),(1982,128658296528990),(1983,70730278001244872233148578),(1984,14967070894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458785 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fc07781351561 0x284407c8d870b22 0x107c005845d1d62 0x57c25d8421172a) (w 0x361a52bca5713fe 0xcfc5ca8a571686 0x32d252bc9ff01f2 0x1774275803904ee)) (q (w 0xde478980eb0d3a 0x3ac468f8677067e 0x3e452b85911226 0x27fc508815f0976) (w 0x108422e86771dc6 0x12ec07c8a570b92 0x2a9c4ff8a1102be 0xd0c07c8a57067e))) (q (q (w 0x39f4210427794ae 0x57c25d867701f2 0x12ec33b80f91dce 0x3ac2c840f982be) (w 0xc6c40a415f8072 0xd4c1338220867f 0xa46c749ff9342 0x2ac6244803894af)) (q (w 0x9d25a1c489001d 0x37823edc7a90fb6 0x1bfc3d44b638472 0x2f5e2dc852a972b) (w 0x3bf265acd350a8d 0xc647074d098b76 0x18ec23086389a3f 0x18d41e986368c77)))) (q (q (q (w 0x10b6216800e9b1f 0x342408e84b10bc5 0x8e41a785911bc2 0xaa707c0ed123a) (w 0x162c2c480e50906 0x3b9e21783fe9cfb 0x113a77ecde10a65 0xffc3628f2589ce)) (q (w 0xa8c6944f35891e 0xd1c24485909a53 0x2d0e5a188f89f07 0x222e44585a9111d) (w 0x38da7c2cde10b15 0x1bcc3b14e378536 0x3e261b78e369f0f 0xcda093c1270161))) (q (q (w 0x49a7c5c35d050a 0x20477e41278262 0x3e36549800e9dfb 0x1ffe7c28de10ffd) (w 0x115e2a384570a81 0x237a7c7c099001d 0x154429f4f918aca 0x23d4437453f8bee)) (q (w 0x14ca7cac8831f27 0xc044154f9780f2 0x3e6e5fa82e49f33 0x16227cec42f001d) (w 0x24c650c85931262 0x3e7e29985650889 0x33241ce88d914a1 0x23a419a80670fd2))))) (q (q (q (q (w 0x4cc12b8b250062 0x28cc36a8a291972 0xb8a19aca7709a2 0x2c921cec2930606) (w 0x32e411784a7020e 0x28645138a771a8e 0x199a3f4cd2316d6 0x1d1a519c40f0db6)) (q (w 0x16a45568b2b1bd2 0x8dc6ae4b259436 0x1004531827696d7 0x298e2ae8bd684ef) (w 0x23a42788cb10c49 0x1896011890b0ff6 0x34ca5ebc5ad1a4d 0x121c2604d2786ca))) (q (q (w 0x357624389689a67 0x4cc33884d10211 0x13463218d470ebe 0x320636d8c811a85) (w 0x199a7d0c2150055 0x1bfc57a4fa38956 0x19643fe41a98352 0x2fd438a81c28ffb)) (q (w 0xc0c1498433085e 0x40427886268387 0x1ea43df87470ff2 0x3e962f685ef0b52) (w 0x762268c4d10ec5 0x93c3b1824d04ae 0xd340728fa0849b 0x16cc41a424f869e)))) (q (q (q (w 0x3e8641e8bf2906b 0x199a7d3cbf70eb1 0x1fe4278840f094a 0x188c3108cb10f52) (w 0x19642478ee69f53 0x3eae6f08e049dcf 0x29027d6c1a30739 0x242c3fd88e909e2)) (q (w 0xa8c70747fb8046 0x196c1508af29483 0x183410d803895e7 0xa8c707899706aa) (w 0x8e47c24faf81da 0x164c50c4fb181d6 0x3ed66848e049f67 0x36ae14a8dab0055))) (q (q (w 0xa8c7078da10071 0x3ede59f8f5e9b43 0x3ee632c848f0fe9 0x3eee191816107c5) (w 0x64e0c98213048d 0x38b2677ccef0a65 0x14ca716c00d0cb2 0x3efe0868fbd9046)) (q (w 0x358a7e0ce7d001d 0x358e0148199052a 0x3e843ce8b950ec5 0x2e562f685ef107a) (w 0x148428c80671455 0x2b5c36e8b949457 0x39225cac6431466 0x2a147d04e4980e6)))))) (q (q (q (q (q (w 0x3f0e157851c9f43 0x1026518871d0811 0xa6c1cf836f049d 0x355e14e8d56849f) (w 0x1b74334822f0e89 0x355c38a800e9f8b 0x19aa7e4c30b1f8f 0x151a3e0c7230f82)) (q (w 0x19747b94fcb965e 0xc5c0cc81f89f9b 0x3f4600480849f9f 0xd32600cc010e45) (w 0x70c29e4fd3841a 0x99e133834e9fab 0x26e27ebc2a106a5 0x39843c54fd98846))) (q (q (w 0x152c2984e61977a 0x159468a4fdb80f2 0x3f7e5828ef89fbb 0x114c29f8cfd0b15) (w 0x18ee2a8863b0c6a 0x33f608981150595 0x220c0d1821d02fd 0x2ecc16d8b73032a)) (q (w 0x33c437809b1e5a 0x58400c8e0b13ba 0xcba0bfc551062e 0x2b47e2801700c6) (w 0x7540bf882d024e 0x3ab2056c1310886 0x1eaa093c935091a 0x3a7c16e89970346)))) (q (q (q (w 0x2dcc0ca81271106 0x33c437809b1e5a 0x58400c8e0b13ba 0x21ba093c551062e) (w 0x49c41682f91faa 0x4840988cb1015a 0x15447ef8ee70212 0x1d7c2f286190ae6)) (q (w 0x2b632186f10dfa 0x2dca093c2f31449 0x2adc14d839f1c1e 0x2734441812710de) (w 0x216c084812d0262 0x134437e875f015a 0x320446582771a8e 0x1a6c34e85730fd2))) (q (q (w 0x2284321861911a6 0x3ebc00740ad8bca 0x3f1c7a7412795e6 0x4b63788ee7024e) (w 0x3b9c18581271e9d 0x1d94378838d025a 0x190c13b87611efa 0x2b634d869d015a)) (q (w 0x2b4321827714c5 0x200c2db40ad8d36 0x23520bfc023025b 0x6dc71f40ad815a) (w 0x2b605688c4836f 0x39444508fc51f49 0x23540558c8104ee 0x3a2216dc8c50c86))))) (q (q (q (q (w 0xcbe7288fdd1cc6 0x231445d8d4705b5 0x16bc62442db8886 0x1ea43fc879d09e2) (w 0x17bc6408fc51a8e 0x22ec41686430bda 0x110c16d88d5118a 0x2c9472888a085b7)) (q (w 0x190c1538c8104ee 0x26fc3fd44d1918a 0x32045568fc51a8e 0x22ec32184d1105a) (w 0x134622188d5118a 0x394419784151df1 0xb6e16d84d0865f 0x17bc64088991f6d))) (q (q (w 0x49c44144d18bda 0x2fcc3788ee7071a 0x1d847be8765137e 0x320413b8899167e) (w 0x1344462864311aa 0x22ec42d88c511aa 0x2b634d80ad05b6 0x3922093cdd51bc1)) (q (w 0x3eaa16dc0ed0546 0x2b446b44d18fea 0x13c66dc8cf6815b 0x2f94304860d1361) (w 0x16de1498c151ad2 0x3c34749819303a5 0x1d2c0cc827d1f9e 0x13c41c085c71226)))) (q (q (q (w 0x1ec0ae8d5489e3 0x64278875911fa 0x3c0a278c3170702 0x170c48985c90332) (w 0x36aa3afc3170702 0x3a3d5c0e51676 0x1eac03a8ad1091e 0x1d6437088fd0dc6)) (q (w 0x1b3c6a247ab8702 0xe043af87590fd3 0xb4414b87aa9007 0x3b9a3d5c3810592) (w 0x200c3208f8d15ce 0xc5c3d58181032a 0x13c43af87590d9e 0x2b434e869b0702))) (q (q (w 0xf6c3a5824689e3 0xa5c0e9826b04ca 0x9f47e78e930592 0xe042e389130332) (w 0x9ac1ec47ab862e 0x9f47e780c303a6 0x12cc1fc86e908ce 0x1fc0078d891422)) (q (w 0xb4414c8f53052e 0x1fa45d0833b0592 0x643d5875915d2 0x2b0c1c08c61062e) (w 0x200e5618d448fd3 0x3a3409749cd8d9e 0xa647a98297010a 0x27343d982c905a2))))))) (q (q (q (q (q (q (w 0x1d7c3ac8ae9062e 0x1a741c084f10fd2 0x1c6a278c0ad0d36 0x1c8428d47e989c6) (w 0x5842b5888c939b 0x17bc480488d8f0a 0x14843118627081e 0x32c06680590296)) (q (w 0x240604d800e8c4f 0x143c07c86271dce 0x170c48988a10dc6 0x1892287c4430b26) (w 0x308c6a185ef081e 0x1f44508669031e 0x3dc0ae80cf00b2 0x143c3ac86cf11fa))) (q (q (w 0x190c19180190886 0x1bc444688bb10b6 0x143e2ac86ff0dfa 0x362427f84dd0d91) (w 0x108c0fc8467163a 0x9f457a86710346 0x1d6432185c71226 0x265c27f462581f2)) (q (w 0x9dc338842308ce 0x23f40ae80cf021a 0xc8c00c86250dc2 0x1564287888d0c86) (w 0x2b441e98b4e8a1f 0x3e426084610ea2 0x25a45e785c7090e 0x143e191850f06e2)))) (q (q (q (w 0xcd460a82f310dd 0x18963218a8d0bca 0x22842e182770a55 0x232c42d86430c4a) (w 0x1a6c05684f10a1e 0x143e34d85590d3a 0x3e1a312c0ed001d 0x143c4624627871a)) (q (w 0x1d2c13e83da8a1f 0x143c469488d9226 0x288410a88828a1f 0x14840c08903048e) (w 0x19450e87211802 0x216c41688a105fe 0x277610a8d28848f 0x13c4007803b048d))) (q (q (w 0x170c2c986430a1e 0x64c34d80f91dce 0x25a434e891304fa 0x1b1201dc0ad0b8e) (w 0x91e6c484ff09ba 0x240c3d085a70a41 0x61c0c7835b000e 0x300415a85070a12)) (q (w 0xbfc03282850e46 0x20b445d88a11106 0x2dc45a54a2590b6 0x114c23087250a86) (w 0x121c6998a7f0b1e 0x2b434d8ee71d2a 0xee01d80f90a1e 0x1e7400b814f0165))))) (q (q (q (q (w 0x23645de840f0f32 0x19450e8cc90a42 0x16f444e8227116e 0xbfc2c985c31226) (w 0xec46240179052 0xbfc19a87608077 0xcd6450882d1196 0x2314229c6f310b6)) (q (w 0x143c27880ad0b86 0xcd2230c03b1586 0x1e143ab43358de6 0x20a609783348f33) (w 0x2b0c23088c510b6 0x13c434d80f90076 0x5c42b403b8a1e 0x244c3718ac308a6))) (q (q (w 0x306a00bc1d50b86 0x103c4818023025a 0x350c531818f1142 0x1cfc2b98277127e) (w 0x3dc42d86190c86 0x13c401d86cf11fa 0xda2011c69b015a 0xcb43d28a070fca)) (q (w 0x2284512840f1206 0xbfc47e80f70e7e 0x1b3c4168669031e 0x5c13b8d43025e) (w 0x1b3c42d86430886 0x2b4278850f0076 0x8e011869b0d3a 0x399422e84450a5d)))) (q (q (q (w 0x216c32183351052 0x143c01d80170046 0x1a6c22180ad09e2 0x199a00bc8c50d3a) (w 0x8e321893f1206 0x14ca00bc01711a5 0x2fdc25e84b315a2 0x170c3aa875106ee)) (q (w 0x8c14484f28077 0x2b63218c008047 0x235a011c6430045 0x182c3b64017802e) (w 0x33c0f982d0825b 0x9477e4335863a 0x196c54386c686d3 0x19642478c2c881f))) (q (q (w 0x213c53a886288a7 0x13c6579800e88c3 0x115c65a44f3876e 0x182c0a1813f0b22) (w 0x1f966f588ce8a1f 0x1342414c58316c5 0x3adc29944d1891a 0x4fc75b484f8b16)) (q (w 0x164242bc58b0a66 0x290400749038962 0x118c0fc4a258772 0x3e43648531163a) (w 0x118c22f853095cf 0xb2c573824303f2 0xeac1e383c303a6 0x3bc004827d0ee6)))))) (q (q (q (q (q (w 0x17146f08aa51d6e 0x1a6c34e88fb0b22 0x5c3858037006a 0x1dfc52b445f891a) (w 0x196c10f846391f6 0x1c2c01b86c50d92 0x87e22f848d002e 0x1bba573c4bf0b11)) (q (w 0x117c10f8ae708c6 0x3a9210fc017091a 0xeac5a5858b0b26 0x14f427185590ee6) (w 0x5c22b84331b9a 0x87e10f8eab0d36 0x117e1d6850f0071 0x196c35a8d2d0e4d))) (q (q (w 0x4f400785911f0a 0x2c0c38680390146 0x3c44773845908be 0x117e2a584571d1e) (w 0xf62231cec1109d 0x36943b94ae784fa 0xc2c72382e2963b 0x1a7422f8016964b)) (q (w 0x1dca22fc21f0d36 0x2c7400b4b3b827e 0x3aac6534b1d843e 0x2c7438b803308c6) (w 0x117e46a845f043e 0x3a725b1c3171dd5 0x2bd477a81a3052e 0xc5c0ca82d09837)))) (q (q (q (w 0x196c3608c1a985b 0x28c09e800f0b22 0x115c7478ee70072 0x1b062c9870d0de2) (w 0x306e2c5813d08ad 0x1a7446286c10072 0x87c00b8b1d0e1a 0x19433246c18d36)) (q (w 0xbe4616885f0046 0xa2c07b811b023a 0x3c43985e31062 0x39745928487013e) (w 0x221c7738dcd0a8e 0x68c2118593114a 0x2bd433882771836 0x1b0446380390c86))) (q (q (w 0x2c74378870d0ed6 0x87c34d869d002e 0x3dac3a1402388be 0x8c22f821f9d56) (w 0x50c066402391aa 0x1dfc01142778272 0x373c01c4023802e 0x117e137850f125e)) (q (w 0x1dc2287ceab0e85 0x4b6096845f88be 0x1dca011c023002e 0x12343fa46658756) (w 0x1dae52b858a8d83 0x373a3fac4b10b15 0xcc38b485f89ce 0x66419d4b1d806a))))) (q (q (q (q (w 0x306e2538fa2964b 0x31260118a9b002d 0x14aa630c0a30071 0x1de422f4d2d9f3e) (w 0x8e01180171892 0x2c24480ef0b21 0x170c427445f806a 0x34ce27184929893)) (q (w 0x1642011c02311a5 0x35e26aac5891b96 0x36963b6877110be 0x35526d5c5c315c9) (w 0x372e29e8db99a6a 0x21e26e7c5531356 0x2c0544e0f9d0e 0x398e0c089409c93))) (q (q (w 0x380a743c40d1719 0x3cb26dcc9391b72 0x3aec3938ca90cb2 0x3a3e1848b850526) (w 0xb226e5cdcb0a81 0x35f266accd51cc6 0x15a461f4d7d8efa 0x2e14796833e9d2b)) (q (w 0x14f42178fdf08ae 0xcfe34f80230aae 0x14f422b80a70385 0x3a76011869f0aae) (w 0x235c4228c0710dd 0xcfc74e8e9f9196 0x79475b8ef0867f 0x11044a58591006a)))) (q (q (q (w 0x3c69280a51a6a 0x1a6414987270cb2 0x1d9274ec023170a 0x21bc45d8393172a) (w 0x2e5646b88a11126 0x3a96453840d112d 0x220c6e78e9d1729 0x2e56011833f0d32)) (q (w 0x3aac4508ad71125 0xcfc34c8b951d3b 0x3cb440a433f8046 0x115c6c6853c972b) (w 0x3ab6011869f0aae 0x1a646e5872b0259 0x8c756cead025b 0x14aa19fc8d5067e))) (q (q (w 0xf62760c5b90abe 0x164411f8eeb9602 0x123c79a82bf0582 0x3c32c8b811da6) (w 0x14ac6f08ec1170a 0x158c7c8853100f2 0x3b8215fc0230d3e 0x1bbc1228243110a)) (q (w 0xafc07c8419082a 0x10bc23342bf8d3e 0x2de4007845f09fe 0x6c76083691c0e) (w 0x1e429585c11f22 0xafc37280f90a62 0xcfc011869f0ac6 0x158c78280230636)))))))) (q (q (q (q (q (q (q (w 0xafe19f80230d3e 0xa6403c82cd1bc1 0x36e419f42c19f2e 0xafe01182bf0d32) (w 0x3cac46e8a7b1111 0xb362c98f2b10c2 0x12fc377433f857e 0x35545a68dbc86d3)) (q (w 0xea41d38039091a 0x295c1b48e2d1f8e 0x1a646e780230626 0x1c6a430c023067e) (w 0x1b2c27181f904c6 0x5f40b9840f02f2 0x36fc0298cb482f3 0x38b43938179001e))) (q (q (w 0x372c2ad801d06d2 0xe2c77283dc82f3 0x151c0888b011a56 0x372c2ad8d550b22) (w 0x47413d83e282fb 0x39740158cd30072 0x5f42468d350962 0x196c0078dcb0ab6)) (q (w 0x3d220bec3691c5a 0x35542a38d2b09ce 0x5f40bc440f8cb6 0x295c6e587310e56) (w 0x5e60118699057e 0x74a0bec0351e75 0x1a646e7488584d6 0x21840bc8023169b)))) (q (q (q (w 0x1a64751433f867e 0x218615f80231d3a 0x10cc21784931aa9 0x1a7c2b48d991356) (w 0x21842dd8b4d0046 0x18ea19fc023067e 0x8c34f8ea30f0e 0x3494007463b857e)) (q (w 0x16243938d350cb6 0x1a6472388619a5e 0x211a5a6cd2f0046 0x34ae2c585891a6a) (w 0xcfc31d4ed38046 0x3a7419f8b4c8c77 0xcfe011863b0d32 0x1a6474e81791da5))) (q (q (w 0x373c19f80230c76 0x3ab4011863b0d32 0x4d423141798046 0x298c22d8c3712d6) (w 0x36e40bc41358b72 0x4d4751433f8046 0x5e415f833f0d32 0x24e47018d8d0046)) (q (w 0x4d6462802302f2 0x2120bcc05f1871 0x1bcc7ca42bf809e 0x375415f82c8867f) (w 0x244c4eb82bf8486 0xc6c50083811382 0x3cda31dc3430f06 0x275e24980270b8e))))) (q (q (q (q (w 0x298e011863b0269 0x244c4ec80c51ba9 0x1e0c4e0875f0f56 0x298c062c31f0686) (w 0x14623d5c1350046 0x207c2068bf90e42 0x367c43c883910ee 0x1e0c429481f8086)) (q (w 0x2d36021887e94c7 0xa74393865b13ad 0x14f41fc84df001e 0x115c2ab80a51aaa) (w 0x275e01181350d3e 0x22341f183a902c5 0xc4c1a1896904fa 0x30de48985c90b8e))) (q (q (w 0x261c6e5872b15ca 0x8c4eb8699026a 0x8c4eb86991b9e 0x164c2ad881e930f) (w 0x261c3d58d2b1b96 0x214c67347ab8046 0xfe426f83430f06 0x115c2ab8d550a7a)) (q (w 0x115e01181350f56 0xf8c77281391361 0x90c44681f90f57 0x171c1a1896904fa) (w 0x1cac2ad801d1226 0x1a646958dcb0e62 0x261c09a802308ae 0x28ec2de8ac088af)))) (q (q (q (w 0x4d422b8781130f 0x29465444578046 0x2fdc121875293af 0x164251dc5c71226) (w 0x58a560c00b1a66 0x30e639b83e30ade 0x6c233845f1405 0x8fc61c8731064e)) (q (w 0x13742c489130e9e 0x214c1d78d7909c6 0x2ae41a18a051402 0x4d401187750ee2) (w 0x115a398c69f08ae 0x261c0118731025a 0x8c09a84570eea 0x3e447e8e6c825b))) (q (q (w 0x14bc2c5852b021a 0x4b416f85c30e56 0x225a011c023026a 0x2484165412d948e) (w 0x1ce209ac2810e42 0x1cae2ad84578652 0x1cc6026810d0109 0x12c42f18e071b69)) (q (w 0x3c14c8727081e 0x155c52b83691c5a 0x103e5c280230e72 0x103c695829310c1) (w 0x8c39c85571d3a 0x22842d48ef4881f 0x103e46288d5081e 0x214e18d83251d45)))))) (q (q (q (q (q (w 0x103e429840f1175 0x4fc0a18cb50b21 0x3692430c5570072 0x103c490c77d1afa) (w 0x280e17d8a4a881f 0x11bc23683f31d9d 0x15b439e46318c62 0x1dec454473d8f0e)) (q (w 0x28162a985411b32 0xc945a582cd0b15 0x1cf4620873b061e 0x154c2a08a050f0e) (w 0x1b2a166c40f0046 0xb2a207cf2319b6 0x1c34430473b80e2 0x1db46d287711b06))) (q (q (w 0xb3401187750e66 0x22343d581fa8e7b 0x90c2e38969064a 0x1eae4898343047e) (w 0x216c4168bf91089 0x1ccc2ab881e90c3 0x1cf416680230f56 0xcfc46b473d8b26)) (q (w 0x1cf4521863a867f 0x1cf645682cd0046 0x256439e8ae50599 0x1cf61668023130e) (w 0x1cf23d5c4b30dd1 0x822166c2cd0f06 0x6bc74b473d807e 0xc8c6b746f78dee)))) (q (q (q (w 0x261e1228cfe92b3 0x36c224dc49b18f1 0xc0c75f4a05806e 0x2b962e1852a9497) (w 0x335a5fcc1c91855 0x12fc3754c398796 0x31e61858e668dd7 0x2fa251fc657147d)) (q (w 0xa5c7424be9848a 0x335e1428f30996b 0x13ca673c27d1f9d 0xc1c2db44f38e1a) (w 0x33fe3058dcc8b6f 0x39aa6b7c3071c15 0x14a47364d7d8c96 0x2f2e14a8bca9b1b))) (q (q (w 0x376a6cfc0251ba5 0x1d3c7094db18052 0x36d608d8e208e9f 0x27fa6dcc6571d31) (w 0xe845c749ff852a 0x22364c3888c971f 0x275a696c5c31a59 0x18bc31849d7853e)) (q (w 0x92e2af824a8c5f 0x3682318c783186d 0x261c5f44c3781da 0x36862828e0897d3) (w 0x367a6e6c31d1ca9 0x1d3c5904d9f86fe 0x275e00489d68e9f 0x18c2125c7810495))))) (q (q (q (q (w 0x1bec3cf46318b7a 0x373e033851a8f3f 0x5662b581590c71 0xa926e9c4dd0ed9) (w 0x338a6edc00b001a 0x2bea535c58f14d6 0x338e3cd8afb864a 0x4d2704c3111c81)) (q (w 0x2c4a09ac723149e 0x31431d4a4f863e 0x7f412f81d2818b 0x9841ee463b8402) (w 0x1bc45794b1387c6 0x382e3b28761071a 0x1b22709ca5706d1 0x164452b83690692))) (q (q (w 0x32cc246870b11f2 0x123c36643498c1e 0x86c279865911f3 0x123c0af44f38e1a) (w 0x15bc34c84569c43 0x18447108a2488af 0x39060758f690066 0x13cc15180ed1925)) (q (w 0x324e1dc8e4089e7 0x16ac720c14f0c45 0x399e14d82e29cab 0x2892735c2390441) (w 0x3c246c34a258c22 0x123c53f8f351e46 0x1bbc1b489289cdb 0x3a1664980389253)))) (q (q (q (w 0x24747e04e9789e6 0x3ab6246858e9d33 0x3afe1f183a319a5 0xb9a767c11502c5) (w 0x12f42104ed39362 0x279e05089e69dfb 0x1622494c2451251 0x682781c53d1a6a)) (q (w 0x2d2c2c841a18482 0x14f42a083f90483 0xa6c1d88d849e13 0x11ac1fb8d749b0b) (w 0x3a7674e88c49e23 0x36562c88d950b15 0x26c44cc4f319696 0xc544eb80889e6f))) (q (q (w 0x252a044c5b70142 0x11642a145b79e6e 0x28418a89d30112 0x12d427f40898aae) (w 0x9024a5c46d08d6 0x90629e85411a6a 0x150478484331e61 0x36147c049d38a7a)) (q (w 0xa842244f098626 0x3cc642385908893 0x1d1c3a286d10fc9 0x3cee05380389e6f) (w 0x3cc27a4c09b0a85 0xd4a1fec3fd07f6 0x3b4c5f2426784ce 0x1772769c0a1062a))))))) (q (q (q (q (q (q (w 0x12dc25d84eb0ffa 0x162407286310bc6 0x3c24484390b22 0x3c246c28d570072) (w 0xe7c38a829b17ca 0x18c6187899b014e 0x1d3e3c1874f1599 0xd5c45d81891d01)) (q (w 0x7345c08265069a 0x1c5455b817b001e 0xa6c1878e670346 0x6261cf86310e9e) (w 0x244c446827d1d7d 0xd0c1b88acd115a 0x3cd2318c3250f06 0x265c01c43fd87fa))) (q (q (w 0x3ebc07683a30742 0x34ac70983fd001e 0xff62248d870312 0x3a74318832515fa) (w 0x22361928afd0c62 0x241c3678a1b11a9 0xe8410d8faf001e 0x34ae22488bb0072)) (q (w 0x183430486311142 0xc9457e888d1d3a 0x26ec46246318c62 0x298c46b86f3111b) (w 0x26ec2118c2e9377 0x298c7e680a90742 0x22b4318874f0746 0xff44ddc1890f06)))) (q (q (q (w 0x18243068d2a87fb 0xff64dd88a107fa 0x18343048ea91f5d 0x3ebc1d08c36985f) (w 0x10bc224800f1e5a 0x155c29e85410866 0x1b3c50d8a4c986f 0xa5420088a11176)) (q (w 0x19642478ee71e46 0x11240078f811702 0x18c41fe8c37185e 0xd5c79b43fd9376) (w 0x30be2ad853c949b 0x212443981ab1d01 0x3aac695ca1b118e 0x18c40c488a11176))) (q (q (w 0x1b320c4c3fd1376 0x9437743fd84da 0x3d4c4ddc0270c63 0x19642478e6d1c26) (w 0x1c54277800f1702 0x18241878039074e 0x298c0c482cd0c1a 0x17947a788d69cdb)) (q (w 0x39b67368189059a 0x1d541c187ab14d5 0xf8c192881e94d7 0x164c4898987047e) (w 0x2804456813b14d6 0x3a743c18343018a 0x39b40c482cd0c1a 0x20e46038862903f))))) (q (q (q (q (w 0x3bfc0218f27169a 0x28060c68c0090c7 0x3144aa8afb10c5 0x155c0c48e6d0f06) (w 0x9c5ba40c5903e 0x119c6c484ff096e 0x6c277800f085e 0x34ac04489d7074e)) (q (w 0x214c57e873901f2 0xe445d8eab0dca 0x207c2ab80c51142 0xb3430686091cda) (w 0xe943b840898312 0x182c55a82cc818b 0x1e045ab40898112 0xcc01a8e208313))) (q (q (w 0x29047b4800e89df 0x3f0240fc4ef01d6 0x214e48e8217041a 0x270a431cd091cf9) (w 0x17f440f49c38546 0x99c6948dae93af 0x232c32586ac94d7 0x9741a64b4d918a)) (q (w 0x90461b89d296af 0x6243c388ad0a6a 0x2242fb8553059a 0xa42dd8e048113) (w 0xb361898d848483 0x274e34584e70d19 0x2dd627184df0d11 0x30de3468bfd0d11)))) (q (q (q (w 0x1a2c0e281771ef5 0x36be38c8c8a9a57 0x1a32702ce3d0445 0x1c62710c695037e) (w 0x38f6346868904da 0x211a736cc1f1121 0x1c9c55b82a1197e 0x207c62780389cfb)) (q (w 0x178c41d8cea9d03 0x3c65f83ff0962 0x1e0c566483b94ae 0x3afe19281fe9d3b) (w 0x1d3c77fc7831321 0x6fc13d81fa9e13 0x2cc40444f27864a 0x23be21d88ee9e6b))) (q (q (w 0x162469786b509e1 0x29040448e811c26 0x20ec73e858a89e3 0x290479a84f11b0e) (w 0x2247b880891e12 0x156c55b80a889e3 0xd421f853d0a8e 0x3c245208f3509e2)) (q (w 0x2ffc61b44f18112 0x20ee2c4858b01d6 0x1a2a5ffc26f0e31 0x384e61b89b1125e) (w 0x13c473ec3a31d51 0x240e4818a389d03 0x3dcc3938f83001d 0xd4a278c4f11d02)))))) (q (q (q (q (q (w 0x244c1bd8a398422 0x28fa754c2a10b8e 0x24d279ac4e309be 0x39e40444f738e0e) (w 0x13c62788f7b8542 0x2c827b9c48d1ee5 0xdc1bd8d29168a 0x164448e84b10ca6)) (q (w 0x195c32a800f01da 0x3e0e74084f10112 0x178c110811d1a51 0x16442588f8314ae) (w 0x194c00780ed123a 0xdc27886550cae 0x2472278c0891d02 0x2d82481c0ed1206))) (q (q (w 0x3c24780390e12 0x275a694ce131482 0x2241208d290746 0x3dd24ebc4f10312) (w 0x123c5b044ef89de 0x261c6274d29801e 0x277648e89dd0072 0x2774694867f1b31)) (q (w 0x6241208fb509de 0x3dc404489d709e2 0x38440ce42418112 0x1b943c38d0f06de) (w 0x34240af80331c26 0x3c41d83f90b76 0x22471e8d171206 0x13be12084f10312)))) (q (q (q (w 0x36bc1068efb06a1 0x16442c583f91a12 0x345c0ce81890dca 0x3e24481800f0d2a) (w 0x343c1b6803901d6 0x67400788630052 0x1b9434a8d171206 0x624120808909de)) (q (w 0x348c736418989e2 0x6267bd81888483 0x3662277c0eb1b29 0x2240c48863887e) (w 0x280c449418989e2 0x2224ebc82d108a 0x240c59849dd90c6 0x2240c4865313ba))) (q (q (w 0x9a4345418989e2 0x97c34544f184ca 0x39ac1aa49dd84c6 0x342665f8c369407) (w 0x161c247892914d5 0x313c384821b0d9a 0x216625e88589253 0x29ae27284e90d11)) (q (w 0xe427889c31a11 0x2240c48a6b1c26 0x17dc28084c09387 0xc940ff8451083a) (w 0x161c1b786e50342 0x7141aa834d0b06 0x270c00682a10cf2 0x13c44ee8c371a2e))))) (q (q (q (q (w 0x6245358e130072 0x120c1a041a18112 0xe8433e83ff0b0e 0x11462fb8188883b) (w 0x23bc01c8cbf0839 0x2934133441d8016 0x3c07686090072 0x114446a841d1a16)) (q (w 0x68437280f90312 0x6860448f710112 0x3aa42728c8b14d5 0xe842c180391ec6) (w 0x6847848e9d073e 0xe20d0c1890112 0x72a20eca6b1252 0x24a434a8f6f156e))) (q (q (w 0x1074494803914c6 0x2240c481a114c6 0x10747b98038883b 0x298c0c480891252) (w 0x6860c4860d0342 0xcc00782a31405 0x120e4938d1c883b 0x3c241ab8f3711a9)) (q (w 0x3b401c83a104ce 0x1c940c486091662 0x114404481a10ca6 0x1ce405e801a88a3) (w 0x10dc2ab8f110a86 0x3ac0a3841c817b 0x195432b865308a2 0x62604481890342)))) (q (q (q (w 0x686387843b0d11 0x34aa21dc3b71b59 0xa8401c8ea70e22 0xc8425144518cae) (w 0x6243058ab48947 0x1624088845e89e3 0x2ee4437445f8b22 0x1c2436645019106)) (q (w 0x19e656d88148b0f 0x24a621e8c2f1545 0x2166044885901f1 0x270e5ba83f9186d) (w 0x38c2399c7810e65 0x302a526c1c10626 0x184467a4a638e12 0x182c3b846118efa))) (q (q (w 0x1df401c8adb875a 0x15345594bb98c22 0x122455a8d909817 0x18445dc860f001e) (w 0xe43078994985f 0x182c6ca499595a6 0x1c9c02a89950016 0x322e3be8611185e)) (q (w 0x309c3b685c11581 0x1544ca8c8b0c1e 0x1c9c308877d185e 0x2b063be8ada932b) (w 0x2b6e3b684e31b21 0xa8456080390c1e 0x1df439389950012 0x2ad456d49958c22))))))))) (q (q (q (q (q (q (q (q (w 0x18443be8bb90c1e 0xe4569865c9583 0x2b044ca86110efa 0x183c55a89208cbb) (w 0x184401c465d8cba 0x24863be865d19e2 0x24844cac60f136d 0x2bea32ec77d0cba)) (q (w 0x2fbc67749218ac6 0xee2e1803b0eaa 0x3e255acbef15c9 0x159c61d4ac19a32) (w 0x208c68c86cc95b7 0x2ee641186c915cb 0xc8446f80f90e71 0x1fc19081270ace))) (q (q (w 0x14c2093c5671a2a 0xa945c048df80e6 0x1892152c00b001a 0x123426885910cb2) (w 0x2f22268c60f0e16 0x148c697460f9f66 0xa6c4144bc99e3a 0x8961128eb897df)) (q (w 0x2dea617c29d1cf1 0x4fc6ca859107f2 0x8dc1a94c3b8ee6 0x322e14a881b06e6) (w 0x57e32a81a102bd 0x124c6ca8027165d 0xdbc1a64cef9aaa 0x2a760ab8a9c99e3)))) (q (q (q (w 0x2d0e5ba86571685 0xe267ac7791b55 0xed414d870f1f62 0x682684c43b1956) (w 0x208c0af41a18caa 0xf620afc43b1e3a 0xe268ec36d04f2 0x322a477c65511de)) (q (w 0xeb46d64d2980f2 0x36ae3bb8daa9a57 0xb046d6cef511a9 0x3b546d642c19b22) (w 0xb061608b750e4a 0x89600488170449 0x3644007865716e9 0x23bc01c82c1044a))) (q (q (w 0xebc1e183c70792 0x1dcc3b686e51a56 0xb0601a8c3a844b 0x34ac61dc13f0071) (w 0x36be58b88fb0b16 0x37843608d2b1af5 0x38c63828b170ca6 0x1c3c55e4daf9b5e)) (q (w 0x162c21d80eb0072 0x2d2c2a34e6b8c16 0xe4296843f0a9e 0x2c0c09f83ab1d6e) (w 0x118a736c60b0b16 0x34ac736867f1e42 0x16242c588231cd6 0x2af2231cedf0c16))))) (q (q (q (q (w 0x3ac228467f8c16 0x3812228c58b1076 0x20ee38788ef126e 0xf6417682d910dd) (w 0x1a3404681370346 0xa0465f82350a8e 0x8e40fa836f0682 0x170441d83b901d6)) (q (w 0x240c59884511bc2 0x34240af867f0e1e 0x57e231860b0876 0x182c1608d2b0071) (w 0x164c1128de083eb 0x68478e88571892 0x182c58182c103ea 0x33d20d0c15f08c6))) (q (q (w 0xa5c3ff41f58c16 0x153c69980290e4e 0x25b42a0843d001e 0x213c681813d1662) (w 0x182c2c4858b1046 0x57e76f81a102be 0x36ba0d0c0e91b29 0xd320afc15f0c16)) (q (w 0xa8401c82171d4e 0xb0603f82d0844b 0x213c14d8add1789 0x1dc45a58bfd04d2) (w 0x3c0c2a3854f1606 0xdc0198abf075a 0x182c2c48d350b16 0x138c332445182be)))) (q (q (q (w 0x153c09e80391696 0x34d42c58f030a8e 0x11440af860b0b12 0x2c7459d44519dbe) (w 0x1ffe2c98ef488c7 0x1dca41dc77917b9 0x215e386884f875a 0x3de2477c60b08a2)) (q (w 0xe2481c5c30dc6 0xdb440f8b0b09a2 0x11447d58903074a 0x202a481c8ef0c16) (w 0x372c2a78bc90ffe 0x202e228815f0c16 0x162c220813d12c1 0x202c46a49379a5e))) (q (q (w 0x1342405c90303ea 0x1346385848d126a 0x3c35e80e90b21 0xa4c24c8b811dee) (w 0x1af630584510cca 0x2a941e38b63102d 0x3c2e285c10a4a 0x265c246845f1966)) (q (w 0x231222fcd8311f6 0x117c01c481782be 0x182c0af8b851b96 0xebc581445f88a2) (w 0x339c52c8844926b 0x1bc400e886f0c86 0x1af46f081d3126a 0x205c22f8035126e)))))) (q (q (q (q (q (w 0x240c6e58b850a9e 0x11440af88ef1016 0x3394299415f8c16 0x2cc439344518a56) (w 0x1a7400d846888bf 0x1af621883fe88d3 0x128625384a10c41 0x2a947d38bf71bb1)) (q (w 0x129e7d38ae90dd2 0x235442d835d1105 0x36e467a863c9017 0x3b1c55f8f3f09be) (w 0x24740af84510802 0x182c2c580e50b12 0x205e11a83d888a3 0x8e2228cedf08a1))) (q (q (w 0x3a1dcc3b901d6 0xe2477c5c31f2e 0x23bc55e8a250e1e 0x10ec39386570caa) (w 0xdac112443b852a 0x14cc389847f1d32 0x8962c580eb0b12 0x2af2429c8531939)) (q (w 0x214c55888ef9a66 0x3ac112802906e6 0x114414a85890b16 0xedc7e942258c16) (w 0x13747b6846890a7 0x10b400783fb157a 0x10ec0af8f910072 0xee42e0865d0c16)))) (q (q (q (w 0x8946f0837310a6 0x37ba1dcc451052a 0x10b614a83730422 0x10b41dc80ed1a51) (w 0x11441128de10b82 0x10544778588844b 0x206a1dcc15f0832 0x3aac1dc85291a8a)) (q (w 0x57c112841903ea 0x114414a8c730c16 0xee61918b5a844b 0x10b60af860b155d) (w 0x10b42318eb718fd 0x57c305858b044a 0x36e221dcedf085b 0x342498d3309be))) (q (q (w 0x164c1128dac88a3 0x3652216c42d0b86 0x3a6a32ec4df07f2 0x3e420086890c82) (w 0x137c0fa8f3f0dca 0x182c2c4842d157e 0x7d421684010c7a 0x10b42c98dac885b)) (q (w 0xbaa0fac22503ea 0x1a146ca8cef1876 0x1994695870f0caa 0x16246cb84a6885b) (w 0x129e6c685c30b16 0xf1c342c2990595 0x2afc3b68b431c0e 0x14de2c485371e7e))))) (q (q (q (q (w 0x246f18b630395 0x57c6c88039154a 0x2e0c007481b8b22 0x164440d80e91662) (w 0x31ec0f181ca9037 0x1dcc6f18e8d08da 0x3cfc55f84510cba 0x148c40d8d890b0a)) (q (w 0x363420a85370b8a 0x129c69586e501f2 0x1c9a0f1c15f0832 0x78e0f18293085a) (w 0x106425384010c79 0x182c11281f503c6 0x3a2a0f1c15f0876 0x162421d8abf09f2))) (q (q (w 0x78c2dc85fb0aba 0x123c7a241e382be 0x9c0128b610dde 0x8960de8d4a83eb) (w 0x1f474b8b2f0a81 0x78c47d85650a5a 0x10b60af858b1a5a 0x162c216844518fd)) (q (w 0x3ba216c15f0c16 0x3b82077c03309e6 0x78c697842d1f2e 0x2dc2a0442d8c16) (w 0x1594298846f0877 0x78a228c02302be 0x134474244a790ae 0x12346c844f983c6)))) (q (q (q (w 0x13fc228452d806a 0x170c2e084f90a5a 0x10b425381e31c62 0x152c0af442d8c16) (w 0x1502216c42d0106 0x10b4721854b18c2 0x10b630584a702be 0x78c0af8ee71dc1)) (q (w 0x261c6ec4451885a 0x10b47ed8450894f 0x19dc111442d82be 0x1c1447d8eaf1c26) (w 0x78c7188b170ca6 0x88e0af8419082a 0x78c228c8570071 0x1bc444644f98c16))) (q (q (w 0x152c29e89350846 0x10b4305822309f2 0x1344296422382be 0x88e0f1860b0446) (w 0x152c2a080a308a1 0x88c0f1815f1c86 0x196c0fa40a38c16 0xcc38680ef001e)) (q (w 0x57e638803881df 0x16e447d8d2f01de 0x28c2fd896b1b56 0x3a422840ef83c6) (w 0x16e44b588fb01de 0x28e0f180a30bf6 0x1642074c2650699 0x1a5c64d40ef8cba))))))) (q (q (q (q (q (q (w 0x2674076845e83c7 0x91408a838a81db 0xf6c1f0836f1c0e 0x7d63bc8ad2822b) (w 0x88e329869514c5 0xe2e30583b7154d 0x232a1f0c42f1ba1 0x182c216c8d51262)) (q (w 0x13cc1c58b030de2 0x1de46d2438b876e 0x182c1c58cf3076f 0x1bc421641f583ea) (w 0x215c0fa860b109e 0x2c1f041f58c16 0x195c0dd89d28717 0x81e10386ae87c3))) (q (q (w 0x312216c2370441 0x195c40a44518ef2 0x1dcc378893089a3 0x182c0fa8039075e) (w 0x13ce05188a5113e 0x13e643782f310b5 0x14b656186731189 0xe2228c60b08a1)) (q (w 0x14de1da8cb3103e 0xebc31ec60b154d 0x206e3858a9a8cbb 0x2a5a0bbc1770395) (w 0x3bc4b0481f8516 0x224a427c143027e 0x215e75588cb1d0e 0x25b409e8edd0b15)))) (q (q (q (w 0x18f42798857086e 0x182c0fa8039109e 0xe44278b030e2e 0x2c5a279c60b03ea) (w 0x7d42798039075e 0x27c62f463d8c16 0x7d432e8038913f 0x295c1b48e2c8cbb)) (q (w 0x227c4b089370882 0x23be64980a3013e 0x240e05185711b95 0x47408d8c2d1b59) (w 0x4f42c585930bc6 0x25b4234800f090e 0x22342118e5d19fe 0x3b9c58186f11b16))) (q (q (w 0x18f41d788ef1206 0x361c0fa80391926 0x13cc051865d0c16 0x13cc3bc899489e7) (w 0x182c22883b68c7b 0x13cc305881b0c7a 0x13cc273867e876f 0x22846e8885688a3)) (q (w 0x28c22883a51482 0xedc27980350c16 0xedc27980a30692 0x14b40d18d4a8693) (w 0x32ac378829b08d2 0x2842f185710976 0x16444b0853d01ca 0x138c27384dd0b12))))) (q (q (q (q (w 0x14dc1da8cab173a 0x13cc0fa860b0692 0x23521a4c0a3076e 0x28c1db821f843e) (w 0x295c1b48dbc88a3 0x28c228848d11f6 0xd2442f8b03076e 0xe21a4c60b09e6)) (q (w 0x2240fa860b136e 0xd243be83490146 0xede7798f548147 0x28e1a486110145) (w 0x3bbc5a043498efe 0x15541da8b4a88a3 0x3c5442f89610b22 0x213c01c892f09c6))) (q (q (w 0x17ec1a48b410eda 0x143a0fac1f50146 0x154469a43b58e7e 0x4fc4d589610b22) (w 0x2d0422880390286 0x17ec55080a30bf6 0x36040fa83490146 0x7d405185fb0692)) (q (w 0x3b614a80ec8147 0x1b540c3849b040d 0x2e3442d87b50fa6 0x1b3c07688e90cd2) (w 0x2cdc6a483a10df2 0x15cc7a78b970ec2 0x235c45d886f0b86 0x92446586450146)))) (q (q (q (w 0x179430686090072 0x30642068fa883eb 0x191436a82830f82 0x1be459b86fb11d2) (w 0x3b442d42078ec2 0x3d3c3b2838d040e 0x28c46b886f0bca 0x7d445d88a11196)) (q (w 0x179405185f7124a 0x48c16b40ed91aa 0x2dc2a24123824a 0x25bc4548d98824b) (w 0x81e121802a83eb 0xa541658d0d0102 0xd262e88bf685af 0x11461c087830ea5))) (q (q (w 0x33a234c5051169 0x20419085671bba 0x10408189048937 0x1e840d285b489e7) (w 0x306c15583650e46 0x1b543228a19144e 0xada155cd23030e 0x16e17f828900b6)) (q (w 0x6e60ca81b903f9 0x143e7038e530055 0x11b4235815d096a 0x14b61918019169e) (w 0x9ec0ff89b107b1 0x74a29bc0370066 0x14dc0ff83d905c2 0x178e22a87468ba3)))))) (q (q (q (q (q (w 0x17ee0df827b03fd 0x182e7038ae70055 0x1ec236846b096a 0x55c0078b4f0862) (w 0x36742ac80970286 0x25e34b83230032 0x1fc26e8f111369 0xe421a852d08da)) (q (w 0x6434b85fb012e 0x174204bc5590646 0x104c703802b04fa 0x10cc6ba446d9e5a) (w 0x340ca89eb0072 0x11b4217846a8ba3 0x1ec05a85d11e5a 0x1564191801900fe))) (q (q (w 0x26c7ce446d812e 0x14b413d8959032a 0x10cc01c45d18ab2 0x11b429685d10c23) (w 0x39d2236c09f0ab2 0x14b60ca82970702 0x22ba00bc0a3002d 0x1746450851d0a0a)) (q (w 0x15641918b4f00b2 0x100434c8097002e 0x3a31ec32f08da 0xaa32ecef911c2) (w 0x3420981d319ce 0x6da32ec0370cba 0x143c209800f032a 0x2d40ae865d0072)))) (q (q (q (w 0x25c19180190c7a 0x18f604f80a10136 0x119c27a8e070591 0x6540db80390866) (w 0x182a32ecef9001e 0x19fe191807b016a 0x19fc5a7815d0a1d 0x235237dc5590646)) (q (w 0x351472f45e38bc6 0x178a3dac641016a 0x1ed41ec85e386ae 0xffc13d86591d56) (w 0x13ec27a84ad0072 0x197421784670df6 0x156419180190c7a 0xcbc04f809b002e))) (q (q (w 0x13d62368699012e 0x339c30b84fb1a3d 0x136c01c89b1075a 0x1c941fb838b08ce) (w 0x1a6400b85590032 0x27c050809708da 0x135c24a43f7885e 0x135e75883ff095a)) (q (w 0x18f6191807b1e79 0x6646738efb03a5 0x119c2098e070056 0x3421783f709ae) (w 0x11b434c80170032 0x18f4050832f012e 0x184c29e44d78ab2 0x115622a88d48df7))))) (q (q (q (q (w 0x177427585ff1db6 0x35dc2f18e7489d7 0x6dc01c84eb0c26 0x654758858d1422) (w 0x135c77c800f0cba 0x5c19180190dca 0x25c197809f0136 0x156431e846d0d32)) (q (w 0x10cc37d44d789ea 0x2d62275c3ad0072 0x874015800f0826 0xdac14a8353042a) (w 0x163601c83bf0866 0x121421783f707fd 0x654015800f0826 0x9ec13581f919ce))) (q (q (w 0xc8c00c84eb0b1a 0x156431e80f10142 0x25c2368699002e 0x13d426b809f0136) (w 0xfde25f85da83f3 0x33b429e87530c02 0xaa26bc3810ef2 0x74c2338ce70826)) (q (w 0x3eea275c03709b6 0xe430b827b0f0a 0x27c050801909d6 0x3c21784d70702) (w 0x18f40fc809b0a5a 0x11b434c8017065e 0x10bc6e88559012e 0x18f40fc852d001e)))) (q (q (q (w 0xcbc04d80a1013e 0x66431d40978ab2 0x6540db803883f3 0x3e7404b8542836f) (w 0xc8c0658071036e 0x25c1dc81570032 0x119c20085d088db 0x136c34b8699002e)) (q (w 0x1642368baf09ca 0x6419180cb00fe 0x25c4ef446d812e 0x3e742a244d788da) (w 0x55c23684d7036e 0x6406583b900e2 0x3a04bc0970646 0x1c941ff41b780e2))) (q (q (w 0x135e2ac809688db 0x39021fec27307f9 0x109c47544eb8b36 0x7044a84427884a) (w 0x16362b388de89eb 0x2c49c8f430a85 0x174629880830096 0x14bc00585d50835)) (q (w 0x380a2eecdc90152 0x178e01a8145138e 0x24e231dc54d0bba 0x174431d863d9212) (w 0x2b6c34a831f0626 0x15344908ac70e6e 0x18ee2a6863c863f 0x28e231eced50055)))))))) (q (q (q (q (q (q (q (w 0x164c68042a18542 0x1bee685834e8cbb 0x178c6e447b586f6 0x14f40a285dc8f83) (w 0x1e0c18f45dd8a86 0x206e0a2853c863f 0x18ec4e380351b91 0x226c4788518909f)) (q (w 0x217e787887290af 0x12e40a804b0cf1 0x177a33cc50510ad 0x12ec2ef4815804a) (w 0x126c0938e511a2a 0x133423d449b8ace 0xc01f8da11162 0x1060208c4c8007))) (q (q (w 0xab4266cc3d0e45 0x1e4c3dc804100d2 0x8cc08184a90f3a 0x141465087430a32) (w 0x1e1c2b48afa8083 0x11d437a86aa80d3 0x1c8417f82b4855b 0x1aae6e3868c88eb)) (q (w 0xa4c4b38e331499 0x1e0c24d48578d2a 0x283465f881a8937 0x12a40dc293052e) (w 0xc6c5dd8973038e 0x237e522888d8526 0x291c60e8cf9112d 0x146a470c5950a0a)))) (q (q (q (w 0x5142a148eb80c6 0x30da477ca6b186e 0x237247dc53b028a 0x26a2481c8a70b52) (w 0x12ec56749098aa2 0xf9c47c491d8a62 0x14ac2c083fe9243 0x14142cf8a46924b)) (q (w 0xee62ac83b89263 0x24d649d8a8f0c45 0x1f8a250c4a10a31 0xadc15981030466) (w 0xe1e1c387528fc7 0x2b4c6c18ac90071 0x252a4acc77d126f 0x37cc689494b975e))) (q (q (w 0x2daa4b0c29506ee 0x5c4666496b9922 0x2b8401583b70236 0x12fc14a8cd10476) (w 0xede1bb87530eaa 0x25b6012811b1999 0xac5e5804d1b61 0xa54004896d1692)) (q (w 0xddc3a98755097e 0x25be2e1818892db 0x1d544b683b70146 0x1c4a1dbc78306ee) (w 0x25b6295852f097a 0x14aa4cac08111f9 0xc6c4b24997897a 0x1d542e98b489353))))) (q (q (q (q (w 0x274e2a987329357 0x96e3b0825b0ec9 0x3324159810317cd 0x72a4efc1870002) (w 0x75c5d949eb82de 0x2846040802a83af 0x163a512c30717c9 0x211251ccad11ce2)) (q (w 0x8d413f4a4194b6 0x229c2cf88b4948f 0x1654282812c94b7 0xe8c1ef412d916a) (w 0x37c2c74a8f86de 0x2a6e3a188dc81bf 0xda4550c4bd0a65 0x37540aa88fd0a1e))) (q (q (w 0x2a843774aa5862e 0xc5c6ea836986d2 0x3c24589fc9543 0x42c61689a10532) (w 0x23f45e78c3913f2 0xc5c01c87071542 0x19dc299410b954a 0x194c3708ae10d22)) (q (w 0x1c240df83691baa 0xefa1b4c3171baa 0xb5c0f783d9027e 0x2b8452582d1023e) (w 0x20ec47e8bcf0dc2 0x37541b4810b1542 0x4fc1ec410b862e 0x2ff40aa8369823e)))) (q (q (q (w 0x2b94346870703c2 0x336c299841507e6 0x30b416b8299001e 0x1b8457089f905a2) (w 0x375432988fd179e 0x1bba552c10b062e 0x2a82553c3171baa 0x194c0858a63154a)) (q (w 0x1a1c00e81fc8217 0x12cc4ed83ff0d7a 0x7f63298a630052 0x1054015801d13d9) (w 0x1ad43444687897a 0x7421886bd13b7 0x7f4015827d0402 0x194c18b800f0d0e))) (q (q (w 0x20447e807f00f2 0x7f608582c3052e 0x56c1ec81470a79 0x4524f6c5250bbe) (w 0x1e22550c3e30272 0xf62552c52b0a92 0xebc58b8c710276 0xe44f68aa1154a)) (q (w 0x3c3fe846d0916 0x9f467381bf0d06 0x1fc47e802b003a 0xa5c18b810b0102) (w 0x381c34a86970532 0x12545cd876c8277 0x1ff639280a30ef2 0xf641ed878502c5)))))) (q (q (q (q (q (w 0x162a4f6c0351dca 0x1254076875f1f96 0x1a0423687fd13da 0x1fc00e8ce70d06) (w 0x1cfc007850f04fa 0x4ec3728ae90dd2 0xa5414b83171c0e 0x4ee34b82990526)) (q (w 0x3c3afccbf07fd 0xa5c4f6c7250ffb 0x4ec550c4b30532 0x1fc00e8ce68277) (w 0x1bbc5b3810b0d02 0x1a5c25e841b0dca 0x42e4ca810a8d03 0x143c03f85270bb9))) (q (q (w 0x19dc340810b15d2 0xc5c34b813b097a 0x1fc343410b8526 0x2ba4374850f0486) (w 0x125209dc317097a 0x1a245ba87190146 0x740df84310d7a 0x1ba413e820103f6)) (q (w 0x1ba4287824300fe 0xc5c09d8ae91542 0xa6414b8725001e 0x18f2085c10b03fa) (w 0x4ee18b8bad1c0e 0x1b920fdcbf51c55 0x26020fec10b122e 0x19543af44318f06)))) (q (q (q (w 0xe041648195001e 0x12cc25f8f9703fa 0xc5c085813b097a 0x7f634a84308217) (w 0xafe57482bf0dd1 0x194c01c89c31861 0x5540f08368892b 0x3c65f84950d1a)) (q (w 0xb2c61682950532 0x23f41c0831705a2 0x2b120aac65314c6 0x3e5446b4369828e) (w 0x32fc34486818de2 0x1de414b82950526 0x1d2c0aa80750ca6 0x556329872711fa))) (q (q (w 0x151c2a084370ae1 0x60432086688d0f 0xc5c36782c90e4e 0x29ac55146bd8702) (w 0x3be465f8e3d006a 0x1af439282930532 0xe0418b815516f2 0xbe441641558ef2)) (q (w 0x29422f46bd90de 0xb2222fc29312ce 0x4dc1ec81ef1036 0xe0418b80a90286) (w 0x1d7e14b8ec28287 0x1d7c16481951d85 0x50e1c083170286 0x27e4393867b1e5d))))) (q (q (q (q (w 0x50c004800b0532 0x55434b857108be 0x7f408583170f0a 0x117e25f89c082ab) (w 0xb2403a82430056 0xe0418b829913f2 0x7841f1407582aa 0x1c9465f81170d1a)) (q (w 0xb441658c2d0a1e 0xc5c4e084bf1c4e 0x7860aa83810216 0x15c44d5845f057d) (w 0x1d40f086970286 0x7f41c0810b062e 0x1c1c574407582aa 0x29459880850d22))) (q (q (w 0x38ac5258e3b03f6 0x42c03a81c112ce 0x4e47728e1280eb 0x195c0db89f88287) (w 0xb220aac7250caa 0x78618b838119b2 0x55c77289b119cd 0x9f41f183db0182)) (q (w 0x270425f850f0056 0xc5c57481e1052a 0x3eea0f0c0750702 0x2ba401585db04fa) (w 0xe040518ced097e 0x35c40f783e283fb 0x38ac525833b016a 0x78414981c112ce)))) (q (q (q (w 0x5541c0810b03fa 0x259a0f0c31700ea 0xb0c39341fd8142 0x1a441b489b0857f) (w 0x34147728369997e 0x7f418b82bf0f66 0x2a7401c41fd80e2 0x150a22fc1bf03ce)) (q (w 0x12cc305867f0186 0x5540fe8cbf07fe 0x3c0f08779062e 0x1ec77e80710a5a) (w 0x30e085807509ae 0xa6477c8cbf08d9 0xb2c61687ab1dfa 0xe0408580c31baa))) (q (q (w 0x30e18b807509ae 0x7bc0f68c430929 0x7861f183dd04f6 0x7b424a813d018d) (w 0x161a063c27b03de 0x4fc1df80f5091e 0x47c06383d91b76 0x3c0f087790e96)) (q (w 0x30b452582950532 0x57403d8d1f05a2 0x30c37088fd0dc6 0xc5c1c0807502aa) (w 0x30b44f682ca80eb 0x79434840c3862e 0x1a1406140c78d12 0x42c26b8efd062e))))))) (q (q (w 0x1d44dd850f0966 0xe8c1a640c3862e 0x78632982be81eb 0x784164846d1ded) (w 0x3bf435a8653062e 0x786061810b09ae 0xebc1f185550f11 0x117c01c827702ae)) (q (w 0x1a540df81e703d6 0xc5c0f086890d22 0xb220f0c0750ca6 0x3c24581e588da) (w 0x1c1c06386910376 0x3bf4329831703c2 0x30c038810b09ae 0xc7887a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6693504686254801415542853827993619),(3,218257487577106),(10,9372062984418702459000),(11,136355080093915),(17,1049465171914481850),(24,222656339492894),(29,77380587629354282248241298),(32,4612100399626589503509),(33,1144037462735388731),(36,24785303817050211028729875),(37,524942193923226597285644402839),(40,106663500800151),(45,544964694386090003),(48,4611938249146934468633),(52,136904298799273),(58,1139541013356257449),(65,7969952814327376576658),(68,136904634491092),(72,4685725226541284319257),(74,123710024827038),(75,972888032578707609),(78,927842140230459543),(81,2089179),(86,3800412115942376882212),(87,4464440851152175808532),(94,75264192600717190078472360),(97,71637378054705079504806036),(98,140754602934459),(99,586854611536446677113590063257),(106,104465887019161),(107,27505866598602031528951835),(108,698225990808482368784529850389),(111,990912328102043805),(116,7010609527555859275943),(118,1053964923049525372),(119,1053964373293850778),(122,846779546229620895),(124,129758010237125),(127,120960977551519),(132,3542202753600092225566),(133,1067480119575486633),(135,1153025970560802971),(138,77380550681814691420242096),(145,252231819058225183),(146,8191327255108472971401),(147,1121516718034165913),(148,1270064574820999191),(150,9371927884122838278229),(151,120960574890180),(154,55617265986631460559954002),(157,959378882964111529),(161,628943666177924508726330835105),(166,436900847075713049),(168,139103322153108),(170,9335092957617874968729),(172,77379554490089513524912281),(175,140202833723566),(178,119855291048031),(181,1153060607929000124),(187,819750801170038951),(188,29924050324257314389065749),(190,139654017630367),(191,37480242601799905119141916),(193,15101321390),(196,1144051209248342203),(200,22971509232241996432949276),(201,71335294173751263377039523),(208,70730351788226114873450643),(210,218259165700130),(212,69825900961833),(217,6198790602642570936341),(219,873797844385079445),(220,70124486763725866201800840),(225,905332938790838430),(232,4665513812750333788452296886345887),(235,7969565449225964552247),(237,11215872622586547699720),(239,16980467937),(241,8781690621113876734121),(242,500187624931366537391318147236),(248,138554169589859),(250,1153061709051338974),(252,4706088536082561945644639861358728),(253,1040444775902650537),(259,130305819451548),(260,737844302162181460226912567322),(261,405634195730033641538971163176512285605923),(268,1058459173606678686),(271,138554170409172),(273,1121525515335098537),(274,1148518522240229545),(276,1342130966160039973),(278,562984042241605677),(284,855786745484386458),(288,8633977015148269445156),(291,8707921672963188465868),(293,1139547610023633081),(294,571987942156083236),(295,1058466322647048375),(296,1342104577746755623),(297,9187527991886756577440),(298,423388398255448090),(301,8523595823),(307,846779546229661850),(313,102266125508775),(326,53881774465043),(336,846779545894019226),(338,1058453127299514548),(341,563008783736537141),(342,3984978661712818036815),(352,7859159753297432445081),(358,1121499123834806441),(362,69823804902848700724215863),(363,71636714043979869497786549),(365,986405428933107859),(366,571989591960371222),(367,9445872513348911407290),(399,139104932765865),(407,117111478722713),(410,576945347238037414245242708116),(413,846777347407683748),(415,1144042963649118390),(416,918838790138970266),(417,139104932954331),(420,1139534415615467701),(428,136904701624521),(436,71939609680759268010377362),(439,13691756731),(442,112162871140533),(445,139101912670395),(451,1153060608666935469),(453,999909631282561182),(455,1765453939111059511),(462,104465887043750),(474,15704498268),(475,139104932552885),(476,905316444572688534),(478,1148518522240155807),(482,77380439947316950984163519),(486,490946789235949621),(496,1044962121035882659),(499,131407411994782),(502,45084607799346),(507,8744765618765524795548),(510,71032730740510171787002023),(514,2176968031417273655316),(516,68725181620297),(519,8707921672961711882405),(526,70729318639943150436868250),(531,31132533399492327435911186),(533,8781690634857772146863),(534,1053937981793280162),(536,139104932921525),(541,999917874800926857),(546,98966449619093),(548,15772115107),(551,76775497467204114939756746),(552,139104932954293),(553,1062978719441445059),(554,1135030266031145053),(555,136902687924377),(560,56221766037637544307802148),(561,9408893446363412684955),(564,1144034160575946835),(566,909835989534924979),(570,4464485897595689050132),(574,8338860679152814031043),(577,77380587498749892517912723),(586,4766940730859032116776687470133406),(588,15772082339),(589,77682671397712058498883720),(590,15168102547),(592,3579091739247865643085),(593,1121523314298626201),(595,8744752085973725454484),(610,71335294344902343807885467),(611,12396644404883387613192),(612,101553347943871697564270624),(613,77379554481080115448578208),(614,213860514938898),(615,314468810276265557482871078942),(616,69823841733316148160954516),(619,110513066680473),(629,436900847008587801),(630,2535541389237231457416395994005534),(631,70730351788226114873680031),(632,136903896236219),(633,22972025817643301749407765),(634,1040455772226904233),(636,100067638714425),(640,837769590410248230),(647,7527100343922078220436),(651,16711950519),(666,136904298922167),(667,70124634342178756970676360),(671,1013430326172106902),(707,8671010170415783207082),(710,1121513418358202515),(718,8117553799512148492474),(730,29017651170518961221894172),(731,9187406390848056967318),(744,616563660768700034604783272088),(748,1135030266232520916),(750,626462949731875413265007165592),(753,75264118732661257533644951),(762,1053954476615459010),(765,8560329682881969725576),(775,8375794704090026311787),(776,110514274680990),(781,1139539913106489500),(782,3136216737648679919641),(783,53332421550153),(786,986394983572717723),(787,128658297053311),(790,954862088324022309),(791,77682044212921552598540424),(792,138554371571869),(797,9187514493733063663766),(798,61662153604879651886669980),(808,1769983380348567580),(814,136903493451869),(815,490942942623186994),(817,445903097857089556),(818,140203706269879),(827,128106796474565),(828,67707668218679194840424533),(830,1040455772025512107),(832,139654017269942),(835,74961924220797439194628246),(850,38387416644909388329082962),(852,90069069184355891866329122),(853,591805464999363104327379255458),(862,100065759666233),(863,72241988714110318246510746),(864,8781708649257691111597),(874,7181082669),(882,16913375466),(883,1071985919098437741),(885,1067481769380061356),(886,1067481769648562348),(889,128658296529007),(891,58830784749615),(893,873802793932513434),(905,112161730027669),(906,104465954168979),(917,136904768299161),(918,1135009372759720088),(920,116558635663509),(921,1139547610493493464),(922,139104932921528),(925,6936804533563976523923),(926,6044420523312590522178867751460883),(935,1139547607674609832),(941,65289853013548929068187689),(949,76170591776986187913601178),(965,213859441066002),(966,846779546229620799),(967,216058464321554),(968,127008492822678),(969,220457182003228),(970,224855362748446),(972,1139540463198109884),(973,92367500042293),(974,213310356422684),(975,38388006958741292705030174),(976,217708402933788),(977,220457316237342),(978,222656205258780),(979,14351972259497553444882),(980,213860246470686),(981,130307833028780),(982,217708537167902),(983,164382088986652),(984,382838407476576285),(985,102816686710948),(986,9334971342286396809370),(987,3252501),(990,3252503),(991,2576175533992838726853761161199640),(992,5050889508110016689906998893011093),(993,3219739),(995,75264229467177692486492308),(997,136904701452441),(998,382851052867067929),(999,3252519),(1001,3219787),(1002,139100771770522),(1005,351307712057147422),(1006,16711950489),(1009,307042075775525145592115642404),(1010,9298212978621948969053),(1011,2877975834164675854366),(1012,1144045712428327086),(1013,68726389317673),(1014,3252549),(1015,121510263587013),(1017,3187019),(1018,999919527558471834),(1021,1967626487858455394483502059847705),(1022,8523413686633427648658),(1023,121508518592637),(1024,563003285842649141),(1025,128658296840300),(1026,981853444753547317),(1027,1121523315104096440),(1029,138550948823101),(1030,3187055),(1031,71032620136623418419798216),(1034,9298167940976811278509),(1035,7010609525906256257184),(1036,71939757254721205549359317),(1038,283757564930498568),(1039,56630352240695),(1041,13624737989),(1042,990910679573160136),(1044,67405768890801585246396594),(1047,68726724976685),(1050,68725181472797),(1053,140204713009365),(1054,68725986779165),(1059,1121518366294982811),(1062,102266796671027),(1063,5050889508110016698922446498234517),(1065,9408686257138100986029),(1067,1121523313090666665),(1068,1121524415018467525),(1070,1062978719843868847),(1071,9298167936026592124982),(1072,810740302104666162),(1073,1121523315909574863),(1075,136904298897561),(1080,127008694321353),(1090,1035932929870848162),(1093,8265096218102433816648),(1094,616563962852477393534115446936),(1098,810733705035440277),(1100,8389042221),(1103,122059280867481),(1105,123707340300424),(1108,1153061707239186583),(1110,17181909145),(1112,423388948615307290),(1118,990910679572381794),(1126,136904298897591),(1132,216059739791394),(1135,5050891983687236544400094653309022),(1136,77380624522849018951983189),(1137,8560329690579088072873),(1138,118760544854169),(1139,1071986469458452675),(1140,215509513912350),(1141,414377900465430553),(1142,31132717844420014532444178),(1143,8560329705974935519430),(1144,1008922878186094661),(1145,1076486768202145989),(1146,69826370822199),(1147,104466155479194),(1148,8781708649257691013290),(1149,8560329705974935437463),(1150,139104127639708),(1151,8486511134105437519910),(1152,106663500783767),(1153,9372081013107238641757),(1154,2804202360970796040210),(1155,1062978719374139562),(1156,1040455223880523926),(1157,216059135492124),(1158,2878034374362090684444),(1159,8781708649255677542556),(1160,1139541013624758459),(1161,139103053766828),(1162,53881573171255),(1163,15772475570),(1164,3800308533151081578537),(1165,846779546229530778),(1166,1121515068766920852),(1167,66499000599488435621978266),(1168,71032915316055443223429278),(1169,8264952076524132671509),(1170,559616303452082198746467172547),(1171,140754468577483),(1172,9187519002280157692062),(1173,130305752391836),(1174,60480320782378),(1175,131404995747998),(1176,68725584339017),(1177,1121523314097201315),(1178,314466089898014486895758901272),(1179,17181958379),(1180,136904097570966),(1181,69825498677327),(1182,53882177364018),(1183,7248601124),(1184,53881774612516),(1185,382836208453361689),(1186,562982392772861988),(1187,140754468831413),(1188,140204713017525),(1189,70125962683414991662006408),(1190,1148541613997891744),(1191,117111478861974),(1192,1040455772226789542),(1193,127007888842902),(1194,140754200232119),(1195,140204713017564),(1196,17114800363),(1197,139104932921527),(1198,6912770084),(1199,68725987041340),(1200,76472601713314080195051666),(1201,1121523315305259177),(1202,139104932790456),(1203,1040432131384615062),(1204,16980213949),(1205,9187518998980884521125),(1206,8744747601617900372123),(1207,9372085537054207467707),(1208,140202833780886),(1209,104465887043734),(1210,563003285439995957),(1211,69825498669118),(1212,140200283381914),(1213,140204444549304),(1214,252231819259576340),(1215,140754200363209),(1216,140754200363189),(1217,14966317118),(1218,136904768659625),(1219,15906611389),(1220,140754200207544),(1221,136904768659640),(1222,136904768757976),(1223,16712007905),(1224,140754200354985),(1225,990910679573176515),(1227,1067474072463122637),(1228,1121500773102297238),(1229,102816686727318),(1230,1139515171880214682),(1231,562982392772861993),(1232,855787295844245658),(1233,8523472958),(1234,1121515067961417897),(1235,990910679573176521),(1236,139104932790453),(1237,1153060608600187068),(1238,140754200232117),(1239,69825498570784),(1241,69825901084719),(1242,1071984270166999241),(1243,1153061707843354831),(1244,6912786470),(1245,16913375389),(1246,140200014946454),(1247,69825901346895),(1248,140754468700341),(1249,8560329705973593170078),(1250,1121523865061089461),(1251,1035941177416278213),(1252,1121499673456427156),(1253,71939794188723605458084010),(1254,50583239548948),(1255,7010609525906390458528),(1256,129208119943349),(1257,139104932921569),(1258,828762948695810071),(1259,900812294652076085),(1260,1153058408301502617),(1261,71637525826843544401830086),(1262,1044962122311016623),(1263,207996898256790618663836475416),(1264,1013428677307342998),(1265,16040058942),(1266,69823804943418487947124798),(1267,6789226075724801400985),(1268,6936804533563976638627),(1269,819750800968704165),(1271,127007083143318),(1272,69825901322319),(1273,120960574922953),(1274,382846105064603668),(1275,71939646596776409353797790),(1276,1139511872942653588),(1277,140754602934455),(1278,71939757146614470708412578),(1279,70729097265500169176367258),(1280,3615944675205281366057),(1281,70729171052474814881349786),(1282,932356736383549611),(1283,270246767524782099),(1284,855784546461147305),(1285,70126220762173494508462216),(1286,819753549076562071),(1287,6752323574330410852500),(1288,959378882964062357),(1289,4095654622004349616158),(1290,59380205264969),(1291,4464494904794943995929),(1292,8389484636),(1293,68726725288021),(1294,414377900465627161),(1295,8191246112243277250598),(1296,265743167897444377),(1297,817073675336435017756311044138),(1298,855784546662498457),(1299,8389484604),(1300,7181344845),(1301,27808430139939960274649122),(1302,56629546901545),(1303,1139510223473770644),(1304,68726054035529),(1305,68726054101069),(1306,1053968769662468258),(1307,68726657818665),(1308,8117553791813284987029),(1309,9445872497955748356261),(1310,1044962120432017571),(1311,1071983718196240547),(1312,92366359552055),(1313,1153058409375244457),(1314,12818833502),(1315,97318457401512),(1316,15905603620),(1317,139100503318676),(1318,75264192600716638376313001),(1319,1153058407294869673),(1320,53881573138485),(1321,60480052191267),(1322,9187518980837935972488),(1323,1135030266232471725),(1324,495452590436704297),(1325,9371927890719908274269),(1326,3136198723250170396697),(1327,136904768561336),(1328,1121523314768552072),(1329,8671014676765800259753),(1330,6936818042711980367966),(1331,140754199945369),(1332,59380540547113),(1333,1044962122311393487),(1334,65289853013548929068187684),(1335,139653682086111),(1336,436900846606327881),(1337,855787295844262058),(1338,544968543952085028),(1339,69826169856070),(1340,1117020814183030952),(1341,68725651234869),(1342,65289853400927223680278664),(1343,628944875251336109587426926794),(1344,15905824860),(1345,14832607357),(1346,8389091373),(1347,15168004259),(1348,140204712902839),(1349,69825297080375),(1350,69826169856094),(1351,9445651802879423676575),(1352,50583642480713),(1353,15168086163),(1354,4464440851153048338457),(1355,6912884786),(1356,1121524415756566713),(1357,1144052852273807452),(1358,7010609521507941212313),(1359,50583239729172),(1361,8523395668385687912600),(1363,9298226478423634944148),(1364,71032767728592055201939643),(1365,7859159753297432559763),(1366,68725987065885),(1367,127008492921033),(1369,140204444418232),(1370,9445872513348911431893),(1371,15168135351),(1372,1148557009912447198),(1373,270248416993779748),(1375,128656686538949),(1376,1049463522445557957),(1377,15705358435),(1379,140754200363221),(1381,140754602614943),(1382,140754468700347),(1383,136903963353236),(1385,140754603040943),(1386,50583642480708),(1387,59380540809289),(1388,100617260621977),(1391,139103322218668),(1392,139103053717676),(1393,136903493410975),(1395,7010609525906256240800),(1396,15906717853),(1397,1040435979809480854),(1398,571990141984759834),(1399,8523251547150365376681),(1400,11953976594708134690852),(1401,1071985916682657955),(1402,7382818854),(1403,8670987641972017627331),(1404,122060287893699),(1405,1153058408301666473),(1406,136902688047273),(1407,12684599404),(1408,123156108107928),(1410,122060287844547),(1411,1121515067961442473),(1412,855787295844245674),(1413,1058450378654703779),(1414,69826371133531),(1415,8670825501939333439642),(1416,252231819058339862),(1417,1153024871049322656),(1418,752131927787847702),(1419,1148547113099706558),(1420,68726725288027),(1421,855787295844130979),(1422,131407344877727),(1423,1153058407294771353),(1424,139104932954299),(1425,66498779274518520949809202),(1426,846777347407716521),(1427,122060286779415),(1428,13288783967),(1429,38388006895683750760767516),(1430,140754200305848),(1431,102265051635863),(1432,15504007314),(1433,562980743304069149),(1434,69825498406943),(1435,69825498374175),(1436,499930348655099951),(1438,68725651185693),(1439,68725986730013),(1442,1067481766225600674),(1443,8670825501939333480621),(1444,1153060608599883932),(1445,100065961246871),(1446,1053968764024750122),(1448,70426939602078055414423712),(1449,752135226389880882),(1450,1071983720075485350),(1451,7010609527555859292335),(1454,127006143865001),(1455,136901748498596),(1458,74962182506741867878875302),(1459,9298230999067840258243),(1460,17114603710),(1461,11476992165),(1462,118761551593629),(1463,76170591758970140204040388),(1464,8670942601027673055410),(1465,15772442770),(1466,1044962122311262411),(1467,6936804533563573993620),(1468,103366442524835),(1469,1071984270166769859),(1470,65289853509024612403929224),(1471,65289853509026811628535944),(1472,15772180658),(1474,15772065955),(1475,76775608138658059206213848),(1476,9371981917425580884038),(1477,15704498285),(1478,7248633924),(1479,9445579745285922767023),(1480,122060287697055),(1481,1144042956669296708),(1482,58639691468378040452792471),(1483,100064081723451),(1484,17114800281),(1485,1017936125225369795),(1487,8670987650768714547362),(1488,102816485245081),(1489,1071983718196175011),(1490,8818561578617231671459),(1491,4464440855001540362265),(1492,9297996782744386895935),(1493,819747501359702073),(1494,959367887847833757),(1495,8560293671679284551816),(1496,17114587310),(1497,571989592027619350),(1498,6862999512076115132436),(1499,4686017986905946644521),(1500,1071985917353828522),(1501,1121500773102297254),(1502,213860716535842),(1503,127007083389081),(1504,5503361059),(1505,436899197338689561),(1506,1148521271623344298),(1507,50583239802957),(1509,71637488735172821102379162),(1510,2251540603391880423469506143387666),(1511,139104127639741),(1512,140754468823260),(1513,140754200232089),(1514,53881573171253),(1515,8389402701),(1516,8744603470484557111450),(1517,1071983720075387046),(1518,140754468823253),(1519,1153058409308496073),(1520,1153058409308397769),(1521,990912328102273181),(1522,855785096552530073),(1524,136905104203965),(1525,140754200207513),(1526,1153058408301519001),(1527,67405768890801585246396599),(1528,7181320242),(1529,38386272807148185243189276),(1530,13825990839),(1531,139101912670389),(1532,1040440927611838622),(1533,7859159753297432559769),(1535,1144045712696787135),(1536,3615944675205281366052),(1537,53332421550100),(1538,27506124907062259125338139),(1539,572015983460802601),(1540,628943666177924526870420431049),(1541,140204444393656),(1542,436900847008981065),(1543,120960574849177),(1544,53882177216562),(1545,58829979541554),(1546,122060287697049),(1547,122060086370457),(1549,6577430605),(1550,140754200355017),(1551,59379332751396),(1552,1967604204936899590316472741904412),(1553,240186060172929849473211006996),(1554,123709823819924),(1555,120960977592474),(1556,46734747705364),(1557,127006949097630),(1559,15503646883),(1561,3136257265096450080786),(1562,100064081469499),(1563,8560329705973794521246),(1566,26106159122),(1567,136904298922165),(1568,16711950517),(1570,1004406083547381919),(1571,59380205002793),(1573,382851051658977300),(1574,563000536661114930),(1575,1062978720179380399),(1576,571987942693027887),(1577,100617059377302),(1578,68726724976693),(1579,139103322210492),(1580,123709756735686),(1581,8781690615065019236521),(1582,69826371133519),(1585,140204712902855),(1586,131403519197352),(1587,855786745685754026),(1588,1139515171880190122),(1589,4612068856835065946137),(1590,1153060608667254845),(1591,1153060607592603709),(1594,2804179850670448672796),(1595,140204444598462),(1596,1153022121666224288),(1598,465521978620982868001753358418),(1600,8389451853),(1601,68724644552745),(1602,571987942693027871),(1603,4685896383120481574938),(1604,1751970081485447198),(1605,7527113854721228750996),(1606,1153058409375604920),(1607,4685905389768638054430),(1608,1121523315305283753),(1610,71335294362929935181734050),(1611,495452590437032015),(1612,8670825501388973662362),(1615,68725584338964),(1616,68725584339004),(1617,1139513522209980564),(1618,8302034753247350751391),(1619,14832083052),(1620,69520023853916902279889046),(1621,1148548761762881719),(1622,123709756465305),(1623,12550856857),(1624,8523096095),(1626,1121499673456353443),(1627,3800358079344857653273),(1628,69826169856062),(1629,628949711434202872629452800160),(1630,17114603703),(1631,127006948999314),(1632,69825095778335),(1633,68725584134173),(1634,120411020058774),(1635,855784545857093782),(1636,30789882634260),(1637,2804202359321729925138),(1638,75262569062031781549850772),(1639,1148547113099509926),(1641,1008927823371681944),(1642,56826302738912110654931017),(1643,562982392571445274),(1646,131400162828343),(1647,4543806986609470246422481086881928),(1648,1040455772025438319),(1649,77380439906773003491827765),(1651,815246651652620424),(1652,130305551278274),(1653,995399983804268701),(1654,140204712886453),(1656,918838790139035818),(1657,140204712976559),(1659,1153060608600146101),(1660,69825498669141),(1661,53881573171235),(1662,828761849185181853),(1664,136903963353284),(1667,59928887050277),(1669,13020651699),(1671,1062952328142102692),(1672,954870333856481429),(1673,1139515171880214698),(1674,990910679572979865),(1675,15168135349),(1676,130307363242181),(1677,124808261599429),(1678,7010605022306763120800),(1679,918833841732681881),(1680,68726725238869),(1681,8389484580),(1682,122059079737491),(1683,68725181423645),(1688,1040435979809603753),(1690,126457461932231),(1691,70124486750212318741995656),(1692,94569275646117),(1693,6789217068521452486717),(1694,828761849184886891),(1695,59929893904416),(1696,878300893853974677),(1697,7248601156),(1699,8523669551),(1700,139104060407995),(1702,574469468045031985667647225992),(1703,116561924366499),(1704,64079857656643871671869592),(1705,140754603065531),(1706,999919527357005975),(1707,855785096552456355),(1708,8781713157805590405283),(1709,1139540462862295221),(1710,1139539913039503549),(1711,1148518522441580710),(1712,140204444393625),(1713,102816485318825),(1714,69825901371471),(1715,810737553594581141),(1716,100617462005913),(1717,571989592027619366),(1718,7859114700806605160595),(1719,1013420429359358105),(1720,574474002033287802400930152614),(1721,1071980969685131373),(1723,9408852909568317587609),(1724,1076488969238724799),(1725,140201558532270),(1726,58830784684073),(1727,1153061708111470767),(1729,140754603040975),(1730,842274297670394025),(1735,8302034753247350751421),(1737,837768498012176421),(1740,136904298971334),(1741,986386185600532627),(1743,99517077889177),(1744,562999986905235482),(1745,106663500832919),(1747,58829375496247),(1748,122060287893705),(1753,119860459299015),(1754,68010268680582400750887061),(1755,9445872505651323117724),(1759,71335294344902343740719266),(1760,986405430141468826),(1761,123709890928812),(1762,8302025742198999892116),(1764,819742003801809045),(1766,1139527815861182617),(1767,414377900465627165),(1769,1153061707239268559),(1770,1067454278904684692),(1771,77379554490087314837536928),(1773,878304194133917875),(1775,117111142949012),(1776,121510733455532),(1778,463901551501918253),(1779,31132976175410885589000222),(1780,4021732515179359797276),(1781,8634085149369223168093),(1782,4685950432361981526046),(1784,1139532216055341243),(1786,1153061707843092655),(1787,105011884073051),(1788,6936804533563976655011),(1789,139104932946133),(1790,1153060608667197621),(1791,1121513418693992617),(1792,9335110951675620638893),(1793,136904097571014),(1795,13691756725),(1796,7010587002960048496790),(1797,1058448727709048926),(1798,8523224525002509721750),(1799,7822257256847622438975),(1800,77380439929292655125037225),(1801,8560329705973794463902),(1802,97318323159207),(1803,465521072037501322492722258073),(1804,140203773452446),(1805,9408879910273146044591),(1806,1013427025690697876),(1807,97318457376933),(1808,9187519004479382216873),(1809,855784546662473897),(1810,1148547112495603902),(1811,995412076083191954),(1812,8523395661787611512982),(1813,1040435979809628329),(1814,8707921669112951423148),(1815,8781690629360213868699),(1818,1040456322788171959),(1819,103366643867802),(1820,1040432131183288470),(1821,127006949236919),(1823,6789190041979778793608),(1825,122060086567113),(1826,104465886920857),(1827,13020618931),(1828,878301993499820183),(1829,1148544912868319406),(1830,860287595661549730),(1831,981888635099136155),(1832,117111143178393),(1833,6936804533563641110676),(1834,436900846605934617),(1835,120960574726297),(1836,127006949154995),(1837,1148547113166889161),(1840,14352008288843187314722),(1841,90716286656585),(1842,1053963273782206618),(1843,855786745887121574),(1844,9445746394416463519904),(1847,1121516718033969300),(1849,7181205540),(1851,68010268667058955740266654),(1853,128654941421676),(1854,13825990843),(1855,15705022589),(1857,139653682085926),(1860,959370086871089305),(1862,111613651992722),(1863,9187537021075908370600),(1864,846777347407757476),(1865,112162468438180),(1866,136904298799285),(1870,139104932823227),(1871,1144042960427745383),(1872,7859231810341714550933),(1873,1144037463138140328),(1874,1144030867007455301),(1875,140201558532283),(1877,16913350765),(1878,1058466873409659034),(1879,120960977461407),(1881,15704498236),(1882,9408879933363896836265),(1883,102265185853589),(1885,1121496924677275796),(1886,824258248886730900),(1887,9187523480589272662152),(1888,1121520016971964612),(1890,918833841732616340),(1892,8707921659766834151599),(1893,8670969634721742938274),(1894,128658296373316),(1895,1008910231185637528),(1896,131406606360750),(1897,9187406390847855640729),(1898,6936804533563976687785),(1899,16980582553),(1900,139104932790455),(1905,67103463635404787455312028),(1906,1144028117624897718),(1908,846777347407757460),(1909,67706856507945140240998552),(1910,7158196988744320671892),(1912,824258248953856148),(1914,102266662002780),(1916,13020602547),(1918,130306356609221),(1919,139104932913321),(1920,4464575970687882510377),(1921,8486502193984647659720),(1922,140204444418229),(1923,1144045712428490926),(1925,71335294173757310892351652),(1926,8707921652069178908836),(1929,8707921672961711890605),(1931,9187464954137028182174),(1932,8191327255110419177624),(1933,15168192699),(1935,990910679572783257),(1937,1062978719843958959),(1938,628945781982616828904289681607),(1939,9187523510826245103780),(1940,8781713157804248031390),(1941,102266662355071),(1942,106663500767381),(1943,972886384183623829),(1944,9187478468234713809078),(1945,633893008114329787857198514334),(1946,1040445327000658083),(1947,9298212978621949124668),(1948,124806113853605),(1949,113261980008599),(1950,65289410679062857379946644),(1952,15503630499),(1955,6715425557287683899412),(1956,118760544608403),(1957,8486340043501166444638),(1958,102263104978999),(1959,102266796236894),(1960,123709823869130),(1961,8117553791813754970268),(1963,138553498247253),(1964,8523251547150365376687),(1965,139650460450984),(1966,57430913236225699318259861),(1967,38387195153366215794343964),(1968,1013430877135995077),(1969,1144045712696926382),(1970,117110539198617),(1971,136904298897589),(1972,1058450378587398298),(1973,138553499222109),(1975,1040455773703495846),(1976,15503679651),(1979,8117553791814291906722),(1982,128658296528990),(1983,70730278001244872233148578),(1984,14967070894),(1986,999919528095088794),(1987,128658296528958),(1989,562984042241630250),(1991,873798943896707223),(1993,100064081854523),(1994,102266796236910),(1996,8633760840166997958697),(1997,927842690590458006),(2000,38388006895674953594036283),(2005,8670969634171584471212),(2006,104465887043623),(2012,1071985918628880557),(2014,990909029634605204),(2015,8117526770766685905051),(2017,3136315825087020687397),(2018,8389410861),(2019,873802793664045225),(2020,106665380077737),(2024,954852741670437013),(2027,846779545692692634),(2028,13355507750),(2031,999917878022414515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2458785 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c00782971bf1 0x1c618b80c300e2 0x23544578c9f1141 0xd5c3a288d48187) (w 0x1c4063c0750d9e 0x79e34a872a83c3 0x3fc25f8e27154d 0x1c9c0078495091e)) (q (w 0x1d408581891526 0x26043be82230ca6 0x18c404241eb8d2a 0x90c37741ef8532) (w 0xc5c55381ef0592 0x78406380750216 0x3334549808483df 0xa40138cb50ca6))) (q (q (w 0x7f621e83fe810b 0x12f404282990ff9 0x32d4329810b03de 0x276a042c1e1018e) (w 0x21432984b31b66 0x1a540638cb503d6 0x29ac61b408583c2 0x42e121819a818f)) (q (w 0x78604085cf0a5d 0x17fc2a188fb0a79 0x7ae32a843d0a7a 0x195c0e28ba50d15) (w 0x7be3018ca4838b 0x3042111c137023d 0xe543b142778c9a 0x8747eb42bf8dfe)))) (q (q (q (w 0x117e67e8162877f 0x232203bc077001d 0x125645b88ab12ee 0x4b2259c283152d) (w 0xc943b2812d95fa 0xdc4708838d074a 0x17643c18b21097e 0x4b2296c8a109e2)) (q (w 0xe94192852d0bd2 0x2c8425f83711c22 0x13c42ec88a10f06 0x2bf456b888e825b) (w 0x1254367812d064a 0xdc4708838d074a 0x1e0c4c88b21097e 0x22bc27885d91142))) (q (q (w 0x2ba43a9412d89e2 0x14b65488892892b 0xc9457e84f1115e 0x18c61c08cd48c17) (w 0xd2667b83491355 0x2592326c8e31c19 0xec464c467f864e 0x1cae3838b548d0b)) (q (w 0x1d7e36384e30d95 0x1b23fec29506a5 0xf605880b3007a 0x2dda036c6070071) (w 0x2c608d831b149e 0xf741f1826104fd 0x181e39882ca8167 0xb2a036c60500d9))))) (q (q (q (q (w 0x14f2302c07b060e 0x2b2c01c481b9296 0x2c2455cd831afe 0x2f442288b490dc6) (w 0x1252058c7830702 0xfdc3a943898712 0xe043cc43f78eaa 0x1256355868888a3)) (q (w 0x1aae0b0856b0c7d 0x9fa471c06d13f5 0xd3213fc29b16ae 0xa6c1ec827f046a) (w 0x23ee2ac88e484ff 0x3d6417181c70441 0xd5c06883508443 0x1dc24c0c7470af2))) (q (q (w 0x4344b049959af6 0xddc6518353009a 0x1df46a949ab852a 0x11a623488a69363) (w 0x72a1d7c3af07bd 0x72e347868902f6 0x270a02bc057001d 0x6943d049c38caa)) (q (w 0x229e70788a693b7 0x17740a28dc90a61 0x1cda2eec53d0a86 0x1252125c55f0496) (w 0xa661498299197e 0x2a8a4f6cbb11ec5 0x27b64f68719006a 0x1b124a8c1bb12a1)))) (q (q (q (w 0x5145c3861709c2 0xe24fdc53d0a86 0x1db2527c70b0e1a 0x120c01d4a918c02) (w 0x2ad43aa856706f6 0xee051896f09e2 0xb7a241c5c31d39 0x2dea16fc4830f06)) (q (w 0x3d447514483887a 0x1d544e08969124e 0x28c0c487831322 0x2f4a493c2df0112) (w 0x4e4669456d8ada 0x3a8a09cc3e307b6 0x8fc4c881390636 0x6241a1878312d2))) (q (q (w 0x244c16f80890146 0x3b5c49385c70b7a 0xa6614b829885bf 0xb7c10f43438e4a) (w 0x22434a8a430f0e 0x98c00e8ebe843f 0xf840dd868b0e32 0x10dc05180890d2a)) (q (w 0x224598800f1266 0x1a340e089ec8377 0x1a5465f84831c42 0x6ec051800d1662) (w 0xd40d041bb8112 0x2dd479841a18016 0x1a364c8808887c3 0x249e34a829f1499)))))) (q (q (q (q (q (w 0xf82499c60d0341 0x24cc01c8c2b14d6 0x6ec0448695124e 0x211c3ff858a87c3) (w 0x235401c8c2b0c12 0xf843928aef1266 0xb7c13d868d0792 0x87c04480a30312)) (q (w 0x67a1f0c3250376 0x211c00e82010ed6 0x10fc1ac88631a4a 0x22434a82df0c12) (w 0xc940dd8009043e 0x1e1c4c8468d87c2 0x17ec6cd80388ed7 0x22c7a98afd003a))) (q (q (w 0xa40128a570926 0x28c0c482df033e 0x2410f80890d2a 0xd62045c3250016) (w 0x3c9c00e80390c1a 0x1dac346808b0402 0x22434a832507c2 0x8f40cf408b8376)) (q (w 0x30bc00e8a551416 0x67e34a831315fa 0x22c0ddc1e70111 0x156c04f8cc48117) (w 0x159c1948c90843f 0x1644746808287c3 0xc9464840838342 0x2cc2249c54d0343)))) (q (q (q (w 0x23522fdc7251556 0x2614045468d85be 0x1a346538d008ed7 0x1dac07c82df1d56) (w 0x22e04582df0dca 0x14bc73284190e25 0x1a7a346cde10a56 0x2f0c450476b8116)) (q (w 0x22bc0c48ef48fff 0x1cd446a8f6b1786 0xa9c4508619105a 0x16542964735864a) (w 0x6ec431c8af108f 0x6ee1948afd1142 0x1a540448bc3115d 0x22840dd882d0e6a))) (q (q (w 0x32fc29d8aea8377 0xa7414f83688653 0x30540a38ed3125e 0xda62ad88e5087e) (w 0x3b4a194c7150651 0xca40a383690e4a 0x156c60a88e5087e 0x19ec7a44315862a)) (q (w 0x2ef445043299662 0x1643ce8723159e 0x12ac1e68593020a 0x1d143a382b5030e) (w 0x5e21b4c8990566 0x348428f87230db6 0x1034457859f0a0a 0x5e644c88a10312))))) (q (q (q (q (w 0x32c5b3813707cd 0x16478d8ddf019e 0x63451b82b71196 0x1ce4422801f0652) (w 0xd94405817907c2 0x216c141889306d2 0x259446a831510de 0x1b920bcc55b064e)) (q (w 0x249433e80f91242 0x3c6c65f89291e2e 0xc5410f82db1ee2 0xc9c39c832912ca) (w 0xbbc0bc41898ab6 0x21bc42d81e7108a 0x398c1684179862a 0x1c7402c80cf07a6))) (q (q (w 0x276419085190a42 0x156c4b1840d003e 0x22840bc8c411eae 0x18cc53e41e79126) (w 0xc842ad8d150936 0x87c3c181e6843f 0x5e44ec8963003e 0x26c59841798ab6)) (q (w 0x1f2c5cc817883cf 0xb4017870082f3 0x1d542eb8b48805f 0x1df40dd88ba85b7) (w 0xc8658f80691bfe 0x2844cd85351d45 0xa9c2b78329864e 0xc9c55943218642)))) (q (q (q (w 0x32a41e189e886d3 0xa4c0508d6917ca 0xc8442d8bed08ae 0xc9c2b7817906d2) (w 0xda65d08f4c8643 0x3c20e7c16f039d 0x1cec1b587fd01ea 0x367c2b9836916d6)) (q (w 0x2a2c441829506d6 0x21bc61f88bb0bd2 0x235c42d80970642 0x25e193856f1566) (w 0x300464189df13b5 0xacc1b183650e46 0x115c42282ef031a 0xc8443782830c86))) (q (q (w 0x25c0558179118a 0x25e456878311aa 0x1d6a159c4571089 0xacc141864305de) (w 0x49c42d88c50ade 0x25c45781790112 0x21bc6ff83288567 0x28c04481270566)) (q (w 0x5e42b78097115e 0x2b044cd80f2812f 0xc9c2c680991ada 0x3aac307409995b2) (w 0x159c04c8b731196 0x21bc39388d5012e 0x34046b98ca68133 0x314c7c08b8707f2))))))) (q (q (q (q (q (q (w 0x28460a88e50c76 0x233434f8d610ace 0xa7414f800f0e4a 0x25c0bc886f0132) (w 0x20647a9409991aa 0x49e3928023101e 0x164c6f08a811e25 0x2d468e429f891e)) (q (w 0x18ec20b8713068e 0x14bc295858f1f02 0x3c247829f1e06 0xc9c2b384490546) (w 0x3374093429f8e4a 0x235446b829f1106 0x25c2b38d610132 0x3c944fd409982f2))) (q (q (w 0x177c25884bf0d8a 0x2e1c479853c824f 0x2d9c67486c4853f 0x14ac411829f0547) (w 0x219c3928099024e 0x5e404b85671ac2 0x3aac58c88ae8133 0x1632093c8d50ed6)) (q (w 0x1c9a04dc09b0c76 0x25c0bc809b16e6 0x219c45d81270132 0x259204cc09702f2) (w 0xa8a04dc3270ace 0x159c39c41279046 0x37dc129429f864e 0x4740fb88af1176)))) (q (q (q (w 0x14bc06785c51b86 0x264012807d02ba 0x235c04d829f0d3e 0x25c0bc83271ac2) (w 0x87c53340998ace 0x171429741f7803e 0x167c296421f80fa 0x22445788a111aa)) (q (w 0x19fc0bc8099012e 0x375457040978ab6 0x1fc67683191bfa 0x5e61308e1e8133) (w 0x1c94173817b1951 0xe6459c876684a7 0x33b425f875284c3 0x45c11f802a853f))) (q (q (w 0xa8e25f83dd07b6 0x1c743a185130ccd 0xb8c12f88e28567 0x1bb437585da85df) (w 0x28ec12188fd097e 0xe044e087530236 0x2b3415187528643 0x2d32151c39f06e2)) (q (w 0x21bc14082210de6 0x8ec36782030506 0x15fc12a847a8407 0xf9426180070fee) (w 0x22bc00780390bd2 0x2c2c10d80dd01c2 0x1a8c37088fd049e 0xa1c39087590406))))) (q (q (q (q (w 0xe7c63483710512 0x1e1445d87d501a2 0x21bc151877911ae 0xa0414288830506) (w 0x22842f488b08407 0x164c4898ae1115e 0xf645f28b008443 0x235c1018221046a)) (q (w 0xa8c3c287791176 0xe7c3ea8c6901a2 0xa0c441886f06e2 0x2582101c281050a) (w 0x2b842e18079046e 0x2734450411b8236 0x8862c980590236 0x27e42c980591399))) (q (q (w 0x2284140820310b6 0xb243c2832084ab 0x1b7a151c9f90702 0x20242f484a90d4a) (w 0x1c46b86690cd6 0x3c09c83e50ef2 0x3a84113823d115e 0x2b842e18e8900f2)) (q (w 0xa8c45d82550baa 0xa2c148828f10de 0x1c7c2c982211106 0x6044fc873f0e42) (w 0x80c42d83810592 0x29243ac42218502 0x88416481810e3e 0x80c42d83810502)))) (q (q (q (w 0xe438389f68407 0x5842b586368443 0x38e071800e84ab 0x3a110ca630441) (w 0x2302148c49d0932 0x5e41ee42a39206 0x2e04007417987c6 0x1df44aa43299526)) (q (w 0xd965d8853c86c7 0x238a1b4c0971059 0x44c26543cd9afe 0x1512089c5cf184a) (w 0x67a1e9c4330ab2 0x24054419f90ae 0xf9600480f08153 0x3c2004c009010d))) (q (q (w 0x134007400b8016 0x14e029800e809b 0x3a027c04f001d 0x1cc007405580aa) (w 0x1be037800e80e7 0x3a043c0a5001d 0x38400740a581ce 0x3e03c800e81c3)) (q (w 0x1a1203cc2931449 0xa4c30240e78536 0x1076052841c81e3 0xab214ec29d13cd) (w 0x1dac00b42ad8c96 0x127677c8b9488af 0x29fa231c14108c5 0x391c5b844cb8146)))))) (q (q (q (q (q (w 0x14b63ba876e8a27 0x14f229ac5551829 0x136627e84d90bfe 0x3cb227ecdc30a55) (w 0x1dc22b5c6550cae 0x1c84600406d80da 0x10464f456f8e3a 0x5362f7814c8083)) (q (w 0x16362f78cb10c45 0x179429d8ce10ec1 0x18166408f5e8b9f 0x183e301809f1211) (w 0x18ce1d5830b07b5 0x10dc40d862b1b31 0x6c60e8a610d26 0x60a33ec557134a))) (q (q (w 0x6f66b48535037a 0x15be0c3856f1781 0x18ea33fc5e91e9d 0x10dc62c4685810e) (w 0x1b7e77c87268d4b 0x3a375cb85001d 0xa4c61787270caa 0x7de25181f68e27)) (q (w 0x157c4c643e187c2 0xa4632982908947 0x1e1c40d81a10035 0x6862ab8c1d086e) (w 0x321238ac78117bd 0x54a39ac2f30506 0x19400941539962 0x12ac25285210896)))) (q (q (q (w 0x61c5de87970f3a 0x19ac50a818d031e 0xb8a009c40d0e3a 0x1bf464b42e39ae2) (w 0x12ec20d444b937e 0x1ea409580488dfb 0x1502024c76504b6 0x56c1d7412b810e)) (q (w 0x152421f853c82b7 0x14409e800a875f 0x1cec09e83e48e77 0x1cee1d58078827b) (w 0x3e6a3adcbf500f1 0x106429847678526 0x27c0f380c68ed7 0x1020f3c5430a7a))) (q (q (w 0x172c56740418b3e 0xb8432a86908ee3 0x1622170ca3f010e 0x93226fc4e509be) (w 0x3ac47b4775831a 0x1fde2d28b3c8f2f 0x3b02404c30b1b09 0xc1c5fd480f81f2)) (q (w 0x206e454853c9033 0x96633a82590ce1 0x2e4233ac4bb1a35 0x17fc72148a98c06) (w 0x1d0c200865c9163 0xe7c733465d8cce 0x23ce59b879e91c7 0x1b2490c655010d))))) (q (q (q (q (w 0x18040fa406d9bea 0x2c68541f58ef6 0x249608c83508ef7 0x14c2493c6531e35) (w 0x24a66e48e490836 0x154c6cc85430c06 0x19ec21e86de925f 0x359c02787269267)) (q (w 0x2db433d843d12ab 0x2b1c7b387dd0ba2 0x19ec4aa49618aa6 0xfcc33b884f004e) (w 0x2b1c7b387dd12c2 0x1f1e2a987c6909f 0x2b1c3e38517109d 0x35046b38f2e8f8f))) (q (q (w 0x24bc6e48770909f 0x36642a186030a2e 0x1e1c3ee85530f8e 0xda45e1885a8ee3) (w 0x275454a47c7915e 0x439e40af815e 0x2e2c5c6406b80d6 0x305c62980948e7b)) (q (w 0x2562b080a11152 0xe22b0c0eb123d 0x99c2c5858f09c2 0x101c33545618ac2) (w 0x10f442c846c923f 0x1c9c77c8299091e 0x194c36f42998ca6 0x154c39f8f6a8dbf)))) (q (q (q (w 0x19e444d48598a9a 0x24be56a88a08cf3 0x224c497840d1141 0x22bc2a6855710b2) (w 0x150c3018e4890b3 0x2aa2497c5531b32 0x163c61380391d5e 0x1264765862501ce)) (q (w 0x23d444140e7956e 0x2e0407349559712 0x126434240e78536 0x3a3c79549618522) (w 0x235c68089611bfe 0x39ba4b0c2910146 0x2e042478f531472 0x24e24b0c09712c2))) (q (q (w 0x1bc43b085e51aaa 0x28c46b848f1f72 0x11046ff872c92c7 0x24e4272860d0b6e) (w 0x25c2a680870a26 0x37844b182910932 0x93a148c9610b86 0xa44073c0e70b82)) (q (w 0xa463898eba849f 0x31da220c5571e09 0x1c4e37885b78756 0x2314534844110b5) (w 0x1bcc75588d7108a 0x1d22396c6930d32 0x22842a68f051016 0x22bc2cc89150a0a)))))))) (q (q (q (q (q (q (q (w 0x7d445d88d50146 0x220c46588c50c96 0x1bc437988d71362 0xe3c069890a9017) (w 0x3c1442d8f8b19ae 0x22bc46288cb0dea 0x235c4d888830146 0x2282069c6f10de6)) (q (w 0x34c2a686f5927a 0x202c36b86d90d4e 0x22bc465864b11aa 0x220c14588c50146) (w 0x1bc437988d71362 0x1bcc46b871310de 0x1a9e58c88ba81a7 0x157c45046d79d56))) (q (q (w 0x2e3442d840d187e 0x211445786d7146e 0x3aac34a872d1126 0x1b5e46588d501a6) (w 0x1d0c2c98d011bd5 0x1b9407c8eab0c32 0x111a389c6d7119e 0x442fb8d990846)) (q (w 0x111e448840d1086 0x228422387dd1055 0x1a5438988b9101e 0x34c36b86e50e5a) (w 0x103432e88a081a7 0x3aac3968893171a 0x34e06988d50c8a 0x4e2223c54d1351)))) (q (q (q (w 0x4e65708987047e 0x2ec236bccf31761 0x14b62968ab9075a 0x1c4e46b80d30de2) (w 0x1a54396c09713ad 0x1c4c45086f30d26 0x202e5f888ca8fbb 0x224c43783090c61)) (q (w 0xa2c38f86f30d26 0x1f7442d83b71106 0x1c4c450880b01a6 0x141422388a08c63) (w 0x1f7606982df115e 0x216c0c682fb14d9 0xda4422854d0fba 0x1c8438e86f30d2a))) (q (q (w 0xb7c45785051142 0x216a17dc71301a6 0x3b644d4886f14a2 0x34c46586450a9a) (w 0x2b1a069c2fb0c62 0x297a17dc0d30f06 0x195c00746318636 0x23cc42d47138caa)) (q (w 0x262c187831b10de 0x34c25188bb1196 0x103439e88ca8947 0x25c379867d1126) (w 0x1ce233ec4a31142 0x128c278885901a6 0x22c061473d861e 0x19439f873d1e56))))) (q (q (q (q (w 0x22841b4867d10b6 0x1945da40c38946 0x1cf61b482f10506 0x1cf42788c9f115d) (w 0x216c03280c310de 0x128c45083690cfa 0x2354069895a8187 0xbec46a44a38186)) (q (w 0x10c443042fb8186 0x216a33ec0970516 0x19f444183b70e5a 0xbec45084a310de) (w 0x128e06188d501a6 0x1bc425180bd1369 0x2f617d86f301a6 0x2f40dd843110b5))) (q (q (w 0x34c4e988bb05f6 0x2f606188d50eba 0x235c069831b12f5 0x31ac45040c3817a) (w 0x26c43be8883158e 0xda443782f106d2 0x1bc429688d510b6 0x34c05e88d70186)) (q (w 0x2f437888d70b6e 0x30e37e8530817b 0x153456786750a61 0x6ee00782ca81a7) (w 0x232217dc4011719 0x138c24844319a86 0x10a248c6c70d96 0x4fc1f244a38f0e)))) (q (q (q (w 0x16de039852e8a5b 0x380c2a181451251 0x97c1ec46758a9a 0x19f605c863a84bf) (w 0x22bc37ec5e91175 0x1cf61c6888c8e5b 0x2c41c4c38907ed 0x4d2058c3810f06)) (q (w 0x22bc46285050c86 0x2c4450845511aa 0xc6c31886930112 0x137c2a340b19d2a) (w 0x314c1728f8117ea 0x170c3ac41358616 0x3432d849089bf 0x1f7603985308c63))) (q (q (w 0x16e407585fd0b15 0x3d6404e82e49017 0x37c2478056813b 0x1d5206fc11d0232) (w 0xb6a08ec7511222 0x33ea3aac11d1be2 0xa4c748480f8c92 0x254c0a280a890c3)) (q (w 0x27cc4b4488d955e 0x23ce075891a919f 0x245643a82f71095 0x14c248dcb81001d) (w 0x2c1a494c4151a82 0x36428f493d8ac6 0x366485849f0952 0x127e01480250bc1)))))) (q (q (q (q (q (w 0x22821f5c3eb07d9 0x1ec43d743ed8a0a 0x191c33080d70412 0xd741428bd51782) (w 0x1d2436886db0dba 0xd7445083ed0b3e 0x6cc31640d7915e 0xad44a282a7133e)) (q (w 0xc94193835d050a 0x187442241b385da 0x6cc646869506d2 0x35c044835d050a) (w 0x29ea06bc8a10f0e 0x35e06b873f1ed6 0x281c114802d01b5 0xe4c1788f8b128a))) (q (q (w 0x1f643e2886f15da 0x22bc3d28793049e 0x22ec1b4895f0b5e 0x12ac44c8a271d66) (w 0x35c1ae8c550e8e 0x1cdc192879a805b 0xb43c380d70abe 0x35e40288ba805b)) (q (w 0x28c016c02d11ad 0x6cc0fa80d68367 0x28c06b402d805a 0x6940b38cd681af) (w 0x206c4b842f18aea 0x2b4a193c6010a92 0xd7475980d70efe 0x15d61ae8eb287db)))) (q (q (q (w 0x15d43bf8d8302bd 0x2a4206bc0d707da 0x22821f6c77f0e0a 0x341a2bac8af1942) (w 0x1d1c62a828505e2 0x17c26642f186ba 0x1ee43ec806b0a2a 0x1a8c3c987a50f3a)) (q (w 0x12ac0828b8b1132 0x234c62a874705fe 0xd7415c8abb005a 0xbc43d042b9850a) (w 0xd743a384ab0b4a 0xbc615c8c550462 0x186415a85150b6a 0x12ac33087230462))) (q (q (w 0xae41ae874718aa 0x2cd406d44cd850a 0x1f143ec81870412 0x1843c987a50b6a) (w 0xae4118828505fe 0x31541ae87470956 0xbfc50b8a07144e 0xa14469882d05e2)) (q (w 0x4d2030c02d06ba 0x114c7a38e470142 0x1f645138eb300d6 0x2cfc3c987a50f72) (w 0x184055828512ea 0x164c15c82310d9e 0x31541ae87470956 0xcb406b82a71eb6))))) (q (q (q (q (w 0x3d1a035c2f1115e 0x22842da8105012a 0x12ac15c8231050a 0x3d6c62a835d0e8e) (w 0x22ec19680d7054e 0xac46568f46812b 0x22ec04a8d27099a 0xa9c17888af00d6)) (q (w 0xd7403082b9050a 0x18401688d280c3 0x342a016c0d711ae 0x370c4d34061891e) (w 0xc5c3d9406b8056 0x35e2648622812b 0x3ba206dcef90275 0x105429841358526))) (q (q (w 0xac605383e68413 0x24ba087c10f0279 0x105429542b9887a 0xd762f48f7c85e3) (w 0x3a42264c2931abd 0x391a266c2930702 0x384015451585e2 0x17863bc876e8b5f)) (q (w 0xaa30ec5b1178d 0x85405280dd090a 0x328443d40dd843a 0x35da316c879110e) (w 0x141406c46618aaa 0x286423d40d98f86 0x3ec28f857d07d2 0x1f4c06c80210206)))) (q (q (q (w 0x8cc2cf850511d2 0x17c42f98d211942 0x566301815881b3 0x2ec214ec3110539) (w 0xdac14a80c5171e 0x1a4c3e581a0818b 0x10dc2ac81e68343 0x180443841e78d2e)) (q (w 0x193451e89208a3f 0x10dc34b830b09ea 0x344c5b58ca28c9b 0x1e4e5c58b188e93) (w 0xb3a1d7c5ff075d 0x13423d7cdc9141a 0x135c42247b18ad6 0xb245bc819a8f73))) (q (q (w 0xe47038b128f87 0x56435585ff09f6 0x5660b083190c72 0x82231cc49f0165) (w 0x8fc059420980fe 0x1f2e3a986ab87c6 0x82677c85650411 0x15963dc82f710dd)) (q (w 0x18da3dcca4507b9 0x1aaa402c4fb0b76 0x1de41fb875302ba 0xc640b087ca90f3) (w 0xf623e5c38109ae 0x21ee1d08b0904ba 0xcdc19e80fb0251 0xcde3c287ca8253))))))) (q (q (q (q (q (q (w 0x1f2e12d8aad1269 0x24861c08d9f0c35 0x7c6391874703e1 0x21e2497c25d148d) (w 0xe1a43cc3810632 0xe1e1c080b30d56 0x68c5cf8f6f067d 0x23404f82d90c2e)) (q (w 0x3be47ef842f0a86 0x1c941408295052e 0x5d434842978ab2 0xf4c274819b0d3a) (w 0x27ac2328467016e 0x5d62ac80370866 0xcfe6328bff07b1 0x34e45b586910d96))) (q (q (w 0x135c18c8155086e 0x1a7423249358702 0x5947be49458ab2 0x113c4a284231712) (w 0x3ce445d84d70e52 0x12ec2588175126a 0x1ec2ed8029096e 0x1d6414b89f90592)) (q (w 0x21bc2b283190e52 0x135c19788790702 0x10dc19f869082cb 0x12f425c81751006) (w 0x90c68f8f391a72 0xe0439489f90592 0x2484367832f10f2 0x135c18c83870e96)))) (q (q (q (w 0xf6411f86e882eb 0x185c5cd8ee5097a 0x3f7c2178543013e 0x5d439282951df2) (w 0xe042ac874b1242 0x135c1c3832f10f2 0x25520b2c1650632 0x344c0bac2710de2)) (q (w 0xf5c0e781b702e2 0x108c21b842f0796 0x185c01c854507ee 0xcbc43c855910de) (w 0xb240ab815d09ae 0xc644fc80b50702 0x554348433f82ca 0x27ac5d784e90d3a))) (q (q (w 0xcfc01b843307a6 0x27e416480c1016a 0x156426b83190e52 0x159414b81650702) (w 0x135c197887910de 0x9e476483d882ab 0x23f443d89130b02 0xc640768f811242)) (q (w 0x6da0b2c3810e7e 0xb244898197160a 0xe0418c85591fbe 0x162412187aa867f) (w 0xb2419f87591242 0xc6403d81651fbe 0xcfe1c0855909ae 0x3b40b285c91241))))) (q (q (q (q (w 0xc6419f89f91fbe 0x59639f855909ae 0x2dac085890701d9 0x27e45bc8ef91fbe) (w 0x3b61c0873f05a2 0x252c2178b79036d 0x2c240ba433f8ab2 0x73c1e583d716d6)) (q (w 0xb2401c84230642 0xcfc7ef83d30a8a 0x30405a89ef002e 0x28c0b2815701da) (w 0xc64394838102aa 0x3b62ac886f09ae 0x235a0aac36b171d 0x2e3a0b2c0a31e9a))) (q (q (w 0xc640b2836b052a 0x3b4394878910de 0x5967c085e50146 0x34fc41e822d0f7d) (w 0xa2c1c988d51436 0x228445d88830bde 0xe412488d71e9e 0x52c19780ab0866)) (q (w 0x3b40ab80a310de 0x73e2ac853c82eb 0x10cc0ba81550071 0x1e240b28fdf039e) (w 0x3b42ac83190e52 0x18920aac1570146 0xe841338b09042e 0xdac21784330072)))) (q (q (q (w 0x2d41654175852a 0x85e2ac8fdf0a8a 0x1aa2116c0bb0a85 0x1c8c576833d0456) (w 0xc402380450fb2 0x314464284d5179a 0x23d454583931766 0x28b441c40458516)) (q (w 0x45e6422b90fe 0x11464284d50493 0xa2c47a8a8b0726 0x108c115cb890456) (w 0x2cbc3fa433d88ca 0xcfe01385451dc6 0x12e60db89010191 0xcfc21184370455))) (q (q (w 0x1e240b280b306d6 0x135c18c80ab0052 0x28c2ac886f0aca 0x2ce0aa80ed0e52) (w 0x3be411588f302e9 0x2ac2118437085e 0x28c437856509ae 0x5d670b802a82ab)) (q (w 0x381c0aa81650a79 0x1ee2059c5590166 0x59639488d70f12 0x1ec08f8e2f0d39) (w 0x1da413c8e150056 0x2ec41d683dd07b2 0xc6439485e502ca 0x156426b853d0bb2)))))) (q (q (q (q (q (w 0x59605980ed065e 0xf641f183ad0f11 0x1ec01c802b04f2 0x116406680cf013e) (w 0xc6439481650866 0x150a0b2c0ed0ab2 0x2d42a1433f827a 0x29e410b43dd85a2)) (q (w 0xf7411e83da842f 0x185c3b28433071a 0x235c3c482170bca 0x156426b83190e52) (w 0xf8e0ab80b301da 0x68c16c828b1105 0x23409e827111ee 0x15641ee8543046e))) (q (q (w 0x29e413c831902ba 0x9e41d683db0ed2 0x135c18c87291762 0xf8c10b815d0056) (w 0x1ca40b2815d0056 0x21bc2b284d70632 0x31943b941658166 0x11bc05d83d904f2)) (q (w 0xe41d6841f09fe 0x227c1c585410866 0xcbc26b83190a7a 0x353c0cd42178ab2) (w 0xb4429d846504e3 0x13fc015807b0192 0x135c18c83d904f2 0xeb43098559065e)))) (q (q (q (w 0x2ec4a542799762 0x15a05dc5590a86 0xe2e77c82d1032e 0x3cc1c580c11a99) (w 0x10bc29d8ef910a6 0x57401584ff0176 0x184c5d8861504f2 0x15641978319042e)) (q (w 0x55c0a38cba8177 0x32ea060c3190c2e 0x150404f80390742 0x1ca418c80ab0456) (w 0x24040cb82d0842f 0x5740158541016a 0x10bc21980c1042e 0xc643948423086e))) (q (q (w 0x1564437856509ae 0x2cc0b280bb01da 0x3b9210bc1cf0183 0x4f41ec829706a6) (w 0x1594012823d046e 0xc6416880b310de 0x2dc23282d104e2 0x27c30b8baf09b6)) (q (w 0xcbc2ac84d70632 0x30405981650176 0x3042ac8543042e 0x185c1168bae827b) (w 0x30410b813d02ae 0x2cc2ac81650176 0x30618c8b788177 0x4f60ab809f0191))))) (q (q (q (q (w 0xa426b80c10335 0x12b40f240c18176 0xb220b2c41308ce 0x2dc0b281e59df2) (w 0xb4405d85590a86 0x79205dc3190182 0xc6406080bb085e 0x3062828a968177)) (q (w 0x23143a388b3114a 0xa2c060416588aa 0x1c14139890e83cb 0x19040228a9b199e) (w 0x1c8c0f8880f0cbe 0x1d1c45988a50a0a 0x10dc145835708aa 0x2ac316828b02ca))) (q (q (w 0xdac1bf837d06ae 0x159407680b30176 0xcf2059c32f10de 0x135c05584bb0d3a) (w 0x13ec4a687290ab2 0x159443780b302c2 0xa2c1988f008177 0x23242348a5b0af2)) (q (w 0x3d3c42588b51112 0x1d1c7a78a5a81db 0x2ec31b85e501da 0x135c27d894d11aa) (w 0x584197855910de 0x235205dc0b3066e 0x127c68f41658aea 0x3b42f282551fbe)))) (q (q (q (w 0x2ec2ac84d702ca 0xcdc0b0894d11aa 0x3b6437832f0166 0x1564314862b02b1) (w 0xc6431c815882cb 0x5842ac832f09ae 0x2c9c5d94159866e 0x1dfc46b88830456)) (q (w 0x381c076816502b2 0x159426b80ab0176 0x2ee059855910de 0x1d9401c821b0f19) (w 0x179430185ff1efa 0x5d440b834c81db 0x3df43b28e0b071a 0x59614a836b0632))) (q (q (w 0x22bc46281a901b1 0x22840b288d5108a 0x58419784d711ae 0xdac0ac877f065a) (w 0x36605983370176 0x11a452d892f1301 0x3b41ec88b511ba 0x17942ff80390742)) (q (w 0x36427d81ef0c6e 0x584197855909ae 0xdac0ac877f052a 0x2cc19b83190176) (w 0x36424f87c281b3 0x135c05d836b052a 0xc640598337065e 0x11ac3178f608177))))))))) (q (q (q (q (q (q (q (q (w 0xb2c16480b702f2 0x3f7c70381550a7e 0x2ec2fb8017100a 0x156419784d70e52) (w 0x2de18c80b302c2 0x97a05dc437039d 0x1bc43488ba31c9a 0x584165856b0ec2)) (q (w 0x150c18c84d70166 0x36605b8559086e 0x1d843788b150d21 0x23406c87250502) (w 0x17fc01c88d70a86 0x21bc2b280bb0bca 0x156405b84370c1e 0xb5431640bb8166))) (q (q (w 0x36439287b081b3 0x1a9421b88d70a86 0x135c05d835706d6 0xcdc197886f0aca) (w 0x2cc2ac80b70632 0x1dfc70c876c8177 0x2dc30780bb0c02 0x344479640b38166)) (q (w 0x1a5c3298220816f 0xe043bc838881b3 0x3d3c21840ed8146 0x5667a588c882ab) (w 0x37120b2cdc31849 0x6420bacdc31422 0x10344a086670462 0x6942cd87a082f3)))) (q (q (q (w 0xaa0d4c57f0af6 0x8e42438f6901be 0x13ba06fc0eb069e 0x3fa0e7c0350c1a) (w 0x51c0a2882901be 0x232206fc1cf1a16 0xe8c11c414795ea 0x3ac68580df1f0a)) (q (w 0x378410a834081bf 0x3ac24780ff1b82 0x1f8a07fc3a301be 0x2e429841cf8da6) (w 0x1cbc3c440bf817e 0x2a3c1ec80bf0106 0x37c006880b0292 0xd42c88abf06da))) (q (q (w 0x8d407f80a30b86 0x162c2e083411f0a 0xe8c3cb80eb0c1a 0x20c09b85468107) (w 0x3ac07f860d01de 0x37e1d98a028107 0x3be7c080ef1c05 0xe207fc1070b69)) (q (w 0x273a06fc29b01be 0x52601b830b17ea 0x28320f8c65b0d95 0x17544b44217828a) (w 0x2252110c9570ea6 0x23a2115c5411b6a 0xe0462b422d8fa6 0x1d2c78f88fc8463))))) (q (q (q (q (w 0x194c38386cc846b 0x8f6007852e8473 0x206212ac31d1ca5 0x654778425f8526) (w 0x346c2ea852e84e3 0xa5e014881484f3 0x11ea18ecc450c2d 0x19dc33a422d845a)) (q (w 0x178c31d43318976 0x391c0438ca8866f 0xdfe3e0863a867b 0x24621c4c9690f31) (w 0x1f3c0d8438b85ea 0x118c3bd41b18f5a 0xe8e0518341069a 0x342a1d9c29518cd))) (q (q (w 0x10e422743dd88da 0xc9439b43e387f2 0x2b3a209c7870abe 0xfda1bfcd0106fe) (w 0xe041c38cf7022e 0x38da08bc7830636 0xc3c4cd839f021e 0xc6c3be80c4821f)) (q (w 0x1d4c57483f6818b 0xfde00f88a2870f 0x18c220fc3231e79 0x175457085c30426) (w 0xe0403a87588863 0x10dc30680c6889f 0x357430d4455955e 0x11662e1821f0b3a)))) (q (q (q (w 0x10a20fc07d083d 0x337a231c83b03be 0x2402232c073085e 0x11946ef80cb082a) (w 0x11962ea8431048e 0x32a234c8cf0c35 0x119432c80731202 0x107c47e84690862)) (q (w 0x77c23183230032 0x1f7200cc32d08b2 0x196432d807304f2 0xe45cf854084f3) (w 0x83e4808491041e 0x83c1f988e50549 0x83e1918ddf027a 0xa9220fc43915ed))) (q (q (w 0x1512152ca9d0752 0x3c8c5738db3016a 0xa9401c861710ba 0x83c2948073083e) (w 0x1754218874d04fa 0x20ec0ef8bdd15c2 0x2d6191827908b2 0x12bc0398a870d95)) (q (w 0x14ac2978969082e 0x3a8c13c80b50eb2 0x20ec0ef8d49016b 0x220a107cbdd046a) (w 0x119a00cc54f0032 0x377c123831d024a 0x10542178659083e 0xf1c06441258a9e)))))) (q (q (q (q (q (w 0x1cc480834d0796 0x10c410a81251a16 0xdc457085d50b86 0x20ec0ef80191a92) (w 0x665ee854f046a 0x36cc245831d0a79 0x2d410a8f130922 0x2b842ea85c30e9a)) (q (w 0x8d400c8279041e 0x2f7441d81df0a9e 0x22bc58688d68033 0x20ec46b40b59176) (w 0xf441e78d368193 0x94c23041258706 0x2cbc02180151b26 0x121c6e081250996))) (q (q (w 0x20ec6fd81df002e 0x25a41e7838506ae 0x565ee874d179e 0x37943d4840b0f39) (w 0x359417f82bf1a86 0x22ec41688c5166a 0x220c42d82851126 0x1d6407b86cf11a6)) (q (w 0x77c2e180150c36 0x32400c801d1bf6 0xa146f28bf2802b 0x359417f84eb181a) (w 0x1cb444188af12ee 0x224c45d882d118a 0x64064801511a6 0x5642d8dfb03be)))) (q (q (q (w 0x3945f180610ac1 0x12200bc5c30c36 0x1643c581a50512 0x63c299879d0f42) (w 0x24fc2008403030e 0x1cb460689bf1a86 0x22bc44988bb118a 0x352430d86cf01ee)) (q (w 0x541b8885b002e 0x2432024c1df0192 0x5344f884eb0dfe 0x1cb445780b5181a) (w 0x224c45d882d118a 0x1242c98ae1044e 0x32400a8371002e 0x560ef883b0032))) (q (q (w 0x20409d83c70e91 0x2f7447e86e1175a 0x46c4fc4049852a 0x85470089ab078e) (w 0x5c0248d4915c2 0x5e1c08bdd052a 0x1b1c365885d0fd1 0xf1c4fc800f0cb2)) (q (w 0x1d64218883b17ba 0xb141ec40498702 0x58c01c8f0d04c6 0x1b1c365817d09c6) (w 0x2a52030c00f0cb2 0x20cc42588750356 0x2d646d88971192 0x2d4064c72d1e9d))))) (q (q (q (q (w 0x1847628a4b0302 0x37ec744813b0092 0x5c26f843103be 0x175457085d71076) (w 0x12600a83810eb2 0x14c41ec854f19a5 0x3c3413182c3057a 0xfd4271803910ba)) (q (w 0x3be436386cb02fa 0x20ec0ef80490e4a 0x541c0875915c2 0x18618c82c08093) (w 0x8dc26680c911ad 0x137c3ac8ae10092 0x5c1c0883b03be 0x2d2c5944049802a))) (q (q (w 0x10041f9811f02aa 0xb442998ef907aa 0x151a05ac0811d8a 0x14dc5a589fd1e0e) (w 0xff40e940c9823e 0x4ec06483d703fe 0xfd4006810b062e 0x14cc68c841b07e6)) (q (w 0x1a6c367801d016a 0x373449040b58102 0x1b8c0408a4b016a 0x1243a588fd0dc2) (w 0x20ec00a8381002e 0xed200acdfb17ba 0x19c48240498b26 0x295c716405f80be)))) (q (q (q (w 0x262454c8ac680cf 0x2a4724849c816b 0x3de0b781cc8193 0x4ea08dc26502ed) (w 0x34042e885c10526 0x52478b41258a9a 0x19dc5f489bb02c6 0x1a1407c8337082e)) (q (w 0x22c4c28499024a 0x5ec07481cc81f3 0x3a6471839f06da 0x19aa092cea1010d) (w 0x3d0400741498822 0x150c0a280c882ab 0xd3a064c9330a7a 0x3a7c46240a5814a))) (q (q (w 0x7d4399869903be 0x1f5a0a2c7150ad2 0x3b640a2416f800e 0x15b20bbc8d50ad2) (w 0x1f3442d417b8f02 0xb7c4578505081a 0x5ee0bd882d1126 0x22820e6c3251659)) (q (w 0x31043c0824b02f6 0x43a0bbc8d502ee 0x33a201dc03b06e2 0xd845f9410f9a82) (w 0x74e73087f882f7 0x16a4107ca1d1059 0x2c442d80970a0a 0x6842888089115e))))))) (q (q (q (q (q (q (w 0x25d445d42279176 0x1444278888310b6 0x3be40338452846b 0x194c27880850e4e) (w 0x19e04482990112 0x8d403380bd1f29 0x235c39f851109e2 0x22bc113884680cf)) (q (w 0x1f1a033c8bb00ce 0x67c45d85110112 0x20b2042c067012e 0x224457885b1786) (w 0x3bd20cfc8bb0a22 0x16a41da8653156e 0x3a8a113c0671176 0x19c113819f195e))) (q (q (w 0x1cf43b14085810a 0x2f403388d70a22 0x235c2f488af0532 0x144404288571176) (w 0xc5446f8067062a 0x21446b851110ae 0x1a7c4e2419f80ce 0x89e04480b110b2)) (q (w 0x53c3ce86dd15ad 0x188c53887a906d2 0x35943b28395072e 0x2bf44418893118a) (w 0x22bc2f482270c16 0x214184819f0112 0x22ec46b85110b52 0xb842a3406780ce)))) (q (q (q (w 0x16a404b820e810b 0x28c45785051176 0xd4a044c85b00ce 0x28c431414f8a5a) (w 0x22422088bb00ce 0x250c422406780ce 0x216c4378097105a 0x19c28b85110162)) (q (w 0xed2034c06700d2 0x263c34f82b9124e 0x220c27888af0b3e 0x7d446b885b0f36) (w 0x73403380690a22 0x1e1c2b680670f0e 0x145c033406980ce 0x3104033406980d2))) (q (q (w 0x6dc268406780d2 0x112034c6570caa 0x2c42044cd6b034e 0x1c345d840978506) (w 0xdac1cf827e8163 0x37a20cfc161060e 0x1d0c3a38b2b094a 0x24f20e6caad0c42)) (q (w 0x1c4c39341f5864a 0x8d63c18be0844f 0x190c4dc82590361 0x91e77c8328846f) (w 0x57e387871102bd 0x57e0af877f1521 0x1f9a125c58d0f95 0xaa129c58d1276))))) (q (q (q (q (w 0x14ac297841900ee 0x9c2a4811284b3 0x98e32780068227 0x2ca132c10318e9) (w 0x112c30242799ade 0x264c11e427f8c86 0x38741be82548533 0x4dc3b342a580fe)) (q (w 0xa4c5fa83d908be 0x90c37642b98606 0x1e140ef89470462 0xb066428c8e857b) (w 0xe42408a050b5d 0x37610d821501ba 0x32e454681330fcd 0x35f4325844b180e))) (q (q (w 0xc261418c50858b 0x2ecc048808f11d9 0xc8e1378ed0862b 0x8f2194c7311945) (w 0xbc412c433785e2 0xbc60d183bc84b3 0x185a1b4ce590a79 0x2ec20bec4e902fa)) (q (w 0xdf65e28cab0436 0x35a1c1c6d9105d 0x66a06bc521081a 0xa5416782cb062e) (w 0x40406b439586d6 0x1fe41b380210206 0x26ca010c2330fc2 0x1de449b40d78732)))) (q (q (q (w 0x175c11d83a28203 0x2b343a98ae10baa 0xdc441d8779074a 0xd9e6f387228207) (w 0xe3473e8b530e55 0xa6c48b43998ca6 0x29c1f38bda8747 0x2fd46988cc71c8e)) (q (w 0xef632981c10e56 0x26521e7cc511bd9 0xf463bc8cf3136e 0x1a4424181e916a1) (w 0x1e7c3b041e9887a 0xf5e1d28b1687ab 0xbe2f7802f0ec1 0xf561ea85ed11d1))) (q (q (w 0x2b821fec289000d 0x100e3ac89cb042a 0x112205c71d0cc5 0x1164d1828b0492) (w 0xa4c5fb80f10c79 0x21c71482ea8493 0x245c32b8655083a 0x3562208c29b156e)) (q (w 0x3544654441d8cb6 0x962218c29305ce 0x11cc482444195c2 0x53c1a6445388ee) (w 0xee3c1803a829f 0x235422cc0671141 0xcf2230c03b08bf 0x3841a9433d8cb2)))))) (q (q (q (q (q (w 0x1182231c6590d72 0x1e4c45d4465919a 0xb5e1ba82d688d3 0xa6c5c08449010d) (w 0x22bc45d8599076a 0xdd6187899b08ca 0x3df209bc13702c5 0x159c2db41639c16)) (q (w 0xdd401d88d488cb 0x18941fd8f168077 0x1c9c0418d571406 0xc4c01d829b08c2) (w 0x2fba166c39f059a 0x20c78b8e030762 0x115a189c4610076 0x2b0468083130cf6))) (q (q (w 0xec23087271316 0x3a434643138536 0x1c9c1898563100e 0xb3401d829b08c2) (w 0x118401d80e7061e 0xd4c39286c08077 0x16441b782150646 0x3ab424685c11bc2)) (q (w 0x149c79740e79cfa 0x149479740e98982 0x24e426d84e501d2 0x1de03b8f2d0056) (w 0x1d92074c54d1239 0x1b0c03b81650e5a 0x3c6c1a982150d72 0x39c73e838d1a16)))) (q (q (q (w 0xf1203bc3a511ae 0x2c6445d855f0f0e 0x1b2c19184dd0d9e 0x196424583450d9a) (w 0x39f407388af1702 0x2622073cdfb11aa 0x39c03b83c30782 0x27842ef40778892)) (q (w 0x153456780d301d2 0x1440268dfb1cfa 0x1c9c5c0862501c2 0x14603b83470892) (w 0x14bc29985631771 0x342c5b3853080ef 0xdbc2ef834d0abe 0x14403b8ceb1bf6))) (q (q (w 0x12fc25886c881a7 0x1de03b80d301cf 0x1112069c36f1395 0xd442ef829510ce) (w 0x34c12288fd069a 0x14467580e70056 0x111449240d380ee 0xfd429585671a82)) (q (w 0x1c9414a8d0b0d9a 0x34e069807700a2 0x34c5c0804d06a9 0x1de0288af300ee) (w 0x34e5c0862506a9 0x34c39288f91a15 0x1de0288af300ee 0x309c7bb834b1701))))) (q (q (q (q (w 0x3eac6f0803909c2 0x34e10d82150106 0x38402680e90055 0x1445798b81042a) (w 0x2a0c1a7416580ee 0x85457088d502ca 0xdfa0b2c07700a2 0x594232854d04b2)) (q (w 0xec5c087270ca6 0x1445798077042a 0x12fc25886c482cb 0x37ec5b3852b16de) (w 0x12145b6802a848b 0x265a12cc6c511ce 0x60c12242cd897e 0xac5b683f30a7a))) (q (q (w 0x342c2a68259059a 0x86c06981650e4a 0x1445798077042a 0x94675896c80ef) (w 0x150c05c8f5c81a7 0x14ac56783f3088a 0x160c14b40b98a9a 0x10541f987710a7a)) (q (w 0x2fc7ae41658a9a 0x1dc414b85831272 0xf74298842f088a 0x23f411f80b902ca) (w 0x3c6c1a880d30056 0x1ad45f487271a2e 0x14435982cd0d6e 0xcfa05cc54d00ee)))) (q (q (q (w 0x342c789890707f2 0x8541a683510e4a 0x1442a680b906da 0x196424284c4817f) (w 0x5f2026c04d1702 0xe404f89390162 0x37046a08dc3087a 0x34041ee841f1e46)) (q (w 0x196420b8485052a 0x3a402680771702 0x112405c80bf0056 0x342c35f8f1a8163) (w 0x3a402680b101a7 0x1dc02880bf0056 0x185a026c0b90892 0x38741b2809f09d2))) (q (q (w 0x150c29e821f00fa 0xfd41f986751e46 0x940138659082a 0x34a03ec54d16da) (w 0x2e4026807d01c2 0x1dc028803b0892 0x1d345878ae0809b 0x44474e40518eaa)) (q (w 0x2c8448888fd077e 0x151c2ad8a0c80ef 0x1c94231407d8a7a 0xd6477e846c8163) (w 0x122c36640b9887a 0x342c3a783451cfa 0x4b403b89110162 0x23f43c1811d009a)))))))) (q (q (q (q (q (q (q (w 0x34e3858ea6817f 0x13c438d831d0171 0x1adc35a8d0b009a 0x13a4273807c8173) (w 0x9bc06980b9006a 0xec05f86b706a2 0x1e0c08e81111222 0x23f4058872711fa)) (q (w 0x117c59080771222 0x1344504077809a 0x13603b817700ce 0x1343c18371070d) (w 0x23540bb807789e2 0x19d203ec8a100ce 0x3a4298841b07e6 0x124c03e40b98a9a))) (q (q (w 0x2d2c4b58350817f 0x17941c689390a9a 0x235c05e87610ec6 0x3145af836b0636) (w 0x2fc03e81f7009a 0x6843b840c58076 0x30ac2ee40d380fa 0x1d3c76b8ae30742)) (q (w 0x1f42a680bf0076 0x2352088c07d046a 0x134069811108d2 0x37847bf852a81a7) (w 0x3bc2a18d0f087a 0x62405c84451b92 0x1b94041854d0076 0x3dc40ce804d05be)))) (q (q (q (w 0x68406280bf00fa 0x3a7203ec0d3115e 0x19c46a8177025a 0x1a9c45740839142) (w 0x104c0268b8b0116 0x20e041831f11aa 0x150c21783f30ba1 0xec14a8d0b141a)) (q (w 0x2b0c32e403b80fa 0x13475588d500fa 0x22e46a80671142 0xec494814f1469) (w 0x2b8c57480b50476 0x2c840bb838715c2 0xdc43c18e9d0e9e 0x1cfc16f83b71dae))) (q (q (w 0x20c03e804d0116 0x154c03b845e8077 0x10b201dc03b0a9a 0xc944b2404d82e2) (w 0x340433e837e80ef 0x174203ec54d0a5e 0x3a8a03ec07d0662 0x1c9403440838076)) (q (w 0x14f410b854280d3 0x6a42cb857a8117 0x2fe161891a816b 0x3f7c2178217129d) (w 0x28c45740c59df2 0x2fac1f084a281a7 0x3be01d88831ac2 0x1a5407782910191))))) (q (q (q (q (w 0x32618d898b0a9a 0x256405e8a411189 0x2f8457d836310de 0x220a05ec5630efa) (w 0x220a077c03b19c6 0x235c077803b0946 0x3be0fa856310b6 0x20b40fa838b1089)) (q (w 0xe4c14580ef065e 0x235c01d888310de 0x3a4a088c1a1118a 0xdc26d80f716fe) (w 0x2df4092411d8c2e 0x136c4e4894f16fe 0x2fd41e18e430866 0xcbc00d8563135a))) (q (q (w 0x472092c29303ea 0x70c7018e83049e 0x2eec4cc81a3014e 0xcbc00d8111024a) (w 0x6840fa80ef1ece 0x2f64498563017a 0x3be2ab8ed908bd 0x1dc4d481450085)) (q (w 0x155c01d888308be 0x25fa03bc0bd01de 0x30445040ef8efa 0xa2c05188af118a) (w 0x3bc349803b1106 0xd8a05ec0bd00ee 0x1dc05e886f0aae 0x22bc30f80779126)))) (q (q (q (w 0x22b44918c28817b 0x2f43c188af0a0a 0x1dc033817711aa 0x2b1c466807c817b) (w 0x1dc221898917d6 0x214203ec5530f0e 0x220c0bb80c1805a 0x1f405e803b01df)) (q (w 0xdfc29480b880fb 0x153403b84430ba2 0x1f603e88ba8223 0x26c46a880110b5) (w 0x22bc01d88830222 0xec77a409b80fa 0x22bc03e88d50b32 0x22842a6809b1db2))) (q (q (w 0x6cc42d407d817a 0xec16f88d51106 0x124c021407d80fa 0x1f43b8803b1106) (w 0x2ed204dc0770886 0x213417680590076 0x35841b18ab30172 0x110c2a6803b0136)) (q (w 0x1b5c1e8409b80ee 0x235418f80430173 0xec44187710136 0x26e03e80770886) (w 0x2e446a40bd88b2 0x30205ec07d017a 0x220c46a809b00ce 0x3bfc04140c18076)))))) (q (q (q (q (q (w 0x1f6060807d017a 0x5dc04d806701dd 0x310403ec03b00fa 0x22e477f81168107) (w 0xb7c041807d116e 0x26c47088c48137 0xc6c66a86430c8a 0x141403b83810f06)) (q (w 0x19c46a82df115e 0x3b204dc07d1142 0x19c46a809b12b2 0x19e041807d1142) (w 0xec4c580230e59 0x1f40338f670636 0x19a011c5e511ae 0x3d3a041c07d088e))) (q (q (w 0x16640e6403b8076 0x22ec01d80f9115e 0x8c15380770886 0x235c0418f6711aa) (w 0x1f4033866f0156 0x1dc221898b0d3e 0x19bc03e80670636 0x1f4033831b1816)) (q (w 0x7cc70380608047 0x1fc24d80e9003e 0x15344d68739105a 0xc6c03b84430046) (w 0x8e03e80671ece 0x231403e80c900cd 0x8343fe40238046 0x18c619403b86e6)))) (q (q (q (w 0x204a031c5190a36 0x292033c7030f2a 0x152c67440779a16 0x393a03ec52f0a66) (w 0x15c17282cb027e 0xa4c5c080870dd6 0x20e5c280a3060a 0x26e00780c30479)) (q (w 0x1a6a051c0230d41 0x8c2b840a58046 0x3060118788817b 0xcaa061c02311a5) (w 0x8c5b240c98046 0x8e011868681d3 0x3822077c08705d5 0x195407740f98142))) (q (q (w 0x3be39286570392 0x151a088c591115d 0x391c21e8bdb0646 0x70470682e90e4a) (w 0x4762c488ae822f 0x2542092c0a1022d 0x17544f9412d8cae 0x37610e80dc828b)) (q (w 0x161a092c3110249 0xc5c287414f8ca6 0x2663bc809882cb 0x6e20b8c381053d) (w 0xc0c3b34177860a 0x56e3bf815a82fb 0x107a0c4c65517b5 0xc1c12441a18cb2))))) (q (q (q (q (w 0x6ce1d38a088353 0x322a0dcc1831ced 0x157403541f38052 0x7d626c850280d7) (w 0x302209cc74b0271 0xd7c0bd41f788aa 0x31610480c482f7 0x3e82104cf470185)) (q (w 0x1cfc79b420d97ae 0xe2cf8002842f 0x7a210ec65907c5 0xbcc18441e98caa) (w 0x8d614982ee843f 0x1954006843d0929 0x91624388ae847b 0x22ba124c48f115d))) (q (q (w 0x1824457424f88fe 0x9be24688ae84b3 0x22ba148c5b9115d 0x16f445742978b76) (w 0xb0e2df88ae853f 0x22ba16fc5f7115d 0x17f445742e98bf2 0xbbe30688ae85d7)) (q (w 0x22ba179c5c7115d 0x3ac45743098b86 0x39607288ae81d7 0x22ba187c585115d) (w 0x171445743118b92 0xc6e2e088ae8627 0x22ba18ec489115d 0x38c457431f8b02)))) (q (q (q (w 0xc8e31288ae81c7 0x22ba192c58b115d 0x15cc079432b8b1e 0x2e2b9800a81e7) (w 0x176a198c57307c9 0x15cc2ef433f8ae6 0x5c63bc8170868b 0x4e2110c7790441)) (q (w 0x152c06241398b9a 0x87621e821c818b 0x8d21a3c28713bd 0xa4408e42358606) (w 0xd3e0c185348697 0x1e66b4826b00f1 0x15440c18da90071 0x195c0e382e284d7))) (q (q (w 0x1c145d88664838f 0x7241dd839c85c7 0x3aac171c85b05c6 0x3e3c706806886ab) (w 0x195c32a8293060e 0xb8c11080ec860f 0xb8e1aa86cf10b6 0xd54171877700d9)) (q (w 0x2ec4544406d8756 0x26f40538a4e85c7 0xb8c7558bb10cca 0xcf464a42e390b6) (w 0x1c3479484c90606 0xcc01b86cf1d56 0x178219ec3bb1c46 0xe7219ec33d0776))))))) (w 0xb8c1dd833d04da 0x136c06d10b6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,817078208771333556521991839763),(3,218257487577106),(4,954862087989035157),(5,878288799226093659),(7,959373385405841557),(9,382851602958426140),(10,1139539913777782984),(11,1139539912636719285),(12,1139539912636661913),(16,960674417293122320165440536628),(17,8523404690430362845334),(22,8389091381),(23,13503588677389030006815),(24,222656339492894),(29,842272647866065050),(30,683368291194011359987143745544),(32,68725584338968),(33,1144037462735388731),(34,314470319957642904091991719960),(36,15705284733),(37,524942193923226597285644402839),(38,128654538793125),(39,106664641708181),(40,76473229055752567178879130),(41,106664641708183),(42,106664641708187),(43,7158138430403755819156),(45,544964694386090003),(47,25692477869176789232009237),(48,959370086870974617),(49,27808430166948362624114706),(51,4649079464412796272670),(52,8523418180336443785369),(53,1013427027637010588),(54,1148544910854299700),(55,873787398689071253),(56,71637525822316302254284953),(57,959373384130699413),(58,1139541013356257449),(59,7158192487895150117023),(60,100617462079641),(62,1067474072261640340),(65,77077691929516240870482089),(66,8781690632658748956855),(67,106664910143639),(68,4685738737890257870872),(69,972886383378456728),(72,4685725226541284319257),(74,102816485286052),(75,252231819259666454),(76,1148557007496061081),(77,7969952816527339593890),(78,69823066997088299727077529),(81,15638003880),(82,15638249672),(84,819744752983539863),(86,3800412115942376882212),(87,3732416506927949220889058504548372),(88,71637525804301904147398813),(89,905323592807555193),(90,29319919523408865856339994),(91,7822149156164592656533),(92,17114833127),(93,9371851313037259776121),(94,1008925627771322520),(95,8670929080880995778709),(96,141304291885280),(97,120),(98,959377233763803315),(99,8560329705974935371934),(100,833265998702641304),(105,2089050),(106,104465887019161),(107,69825901027375),(108,1058472919515340958),(109,959378883836551337),(110,1058457525413044379),(111,70729761348287922366070938),(112,873801142919995547),(113,873787398689087578),(114,102814874558554),(115,1071985918763180202),(116,8781690634859047092390),(117,102815008776282),(118,9408979016955490631861),(119,1040456321244520623),(120,846777347407585433),(121,837756402579759195),(122,846779546229620895),(123,1035923583082487973),(124,855784546259771545),(127,29017651170518961222033452),(128,17114833131),(129,1148557008637173947),(132,3542202753600092225566),(133,130303403532450),(135,71636234397104355530702997),(136,122059347935322),(137,1153045213960798365),(138,77380550681814691420242096),(139,1040432681274646678),(141,100067035119783),(142,122060556288090),(145,252231819058225183),(146,127005875314841),(147,76171108344370895294890181),(148,85232590976020240381853719),(149,999917877552668834),(150,127007083274403),(151,120960574890180),(154,103366375415956),(155,1008894837687255191),(156,9335119975919050490008),(157,959378882964111529),(158,972878685253345428),(161,628943666177924508726330835105),(162,139102516781257),(163,1144040757645918246),(164,97926607328967565196673060),(166,572010485164269593),(167,1058472919582498986),(168,139103322153108),(169,1297106518113787932),(170,1040448624931545237),(172,9371981919625543467102),(173,1148541612655509663),(175,17114652897),(177,1035930729572196446),(178,918833841128571028),(181,1153060607929000124),(183,164381417816082),(184,140204712763573),(186,8301994212053134778540),(187,8560113508450185797768),(188,242661940177835235316827701276),(189,38388006810105460289937467),(190,113261980065942),(191,37480242601799905119141916),(193,15101321390),(196,130857387450534),(200,22971509232241996432949276),(201,71335294173751263377039523),(207,8301877106917078532249),(208,129206509404355),(210,218259165700130),(212,9334971336238478729369),(216,23576045938032805247467550),(217,100617260753065),(219,873797844385079445),(220,8301994200506920353950),(221,64382458077957500022702242),(222,1013410533620392089),(225,905332938790838430),(226,8560329679583434801315),(227,8560329682882506670243),(229,71939646596761014915940520),(230,4686035998008270356532),(231,307042076919223278162107842596),(232,4665513812750333788452296886345887),(233,12433546905177393946658),(235,7969565449225964552247),(237,11215872622586547699720),(239,16980467937),(240,1013428677709832349),(241,8781690621113876734121),(242,463920795102961719),(243,127007083274393),(244,71939609541138883267600544),(245,1044962122244227267),(247,1013430876934635679),(248,1062978718233084067),(249,842272647731691668),(250,118761283223752),(251,76775349875234927596445897),(252,4706088536082561945644639861358728),(253,1040444775902650537),(254,1040455772294119619),(257,16980049971),(259,130305819451548),(260,819754092254871572),(261,405634195730033641538971163176512285605923),(262,4686035998007196377147),(263,684597726600118325),(267,1053965472335110204),(268,1058459173606678686),(270,1144044063496396995),(271,572023676820955183),(272,140204713017557),(273,66497856770734982150938772),(274,1148518522240229545),(275,1040448624059105429),(276,1342130966160039973),(277,557140121031331026952810332309),(278,32039412254177979615526942),(280,139103322210485),(282,77380661308228241097924785),(283,31132717862433863353253918),(284,1058472919918264490),(286,1044962120230682792),(288,8633977015148269445156),(290,129206375243866),(291,1058470170266607778),(292,129206240960602),(293,4686035998008270356504),(294,571987942156083236),(295,113813212455002),(296,1342104577746755623),(297,38386973855480580177051694),(298,6936791018366443921556),(300,14966972506),(301,8523595823),(303,959370087005331609),(304,4685896363877215911983),(305,1787985683559235602),(306,2804179850670448672789),(307,846779546229661850),(309,123708548432030),(310,140200014356532),(311,129206509461594),(312,824258248953847956),(313,102266125508775),(315,56630956286002),(316,1013420429224910969),(319,4686036001303449288732),(326,53881774465043),(328,123709890928730),(331,123709890863194),(332,8117540287063461896354),(334,100616656674969),(335,139103322218586),(336,846779545894019226),(337,9372081019710080008285),(338,1013427026294808729),(341,563008783736537141),(342,486447590541058127),(344,1076489519061459095),(345,68726725189715),(348,67707446803754949526552728),(350,139103321890981),(351,69825901060143),(352,314465787518850528159203737646),(353,123709890469978),(354,572015983460827177),(358,130306625151181),(362,69823804902848700724215863),(363,8744716069821694279861),(365,1153060608600088764),(366,571989591960371222),(367,15101321306),(368,8781690619464139595927),(372,123710025097306),(373,123710024704090),(375,14966579290),(376,1148518522240098343),(377,139103053652058),(381,13221331051),(387,1040456320774742169),(388,139103053717594),(391,121509659238490),(392,139103053258842),(393,121510330343514),(394,21103583714413311185912600431264325657),(397,121510330736730),(398,113813078171738),(399,122610379219034),(400,1153060604975816853),(401,873801142919979098),(402,122060555894874),(403,140754602959061),(404,76472380352385195277770904),(405,120959836307546),(407,117111478722713),(408,734173611150237787),(410,576945347238037414245242708116),(411,8117540287063193460898),(413,846777347407683748),(415,8265136757101452034139),(416,918838790138970266),(417,1044962119291134120),(418,9298167940975871361115),(419,25390246369237135664635928),(420,1153060608600187061),(421,1013431976244887642),(423,123707340472473),(430,1053968765165510747),(434,140202229678254),(435,255045269911666698585484091422),(436,1040453574210265267),(439,13691756731),(445,139101912670395),(446,9408911463508419764407),(449,68726657867821),(452,1139540463198109900),(455,1765453939111059511),(458,842272647664648340),(460,71032915158411854750343218),(462,104465887043750),(465,129208119943351),(471,127008694247631),(473,104466155479210),(474,15704498268),(476,905316444572688534),(478,129208119910569),(479,1058449279075770522),(486,1153061708111814839),(487,314468810276121422501169741854),(489,999912930219860118),(490,970583378806678856914597953566),(491,1148547113099706555),(499,131407411994782),(501,4631060530),(502,140203505017057),(507,1013419879603437721),(510,1787965339506991138),(513,626469599672591155348932886715),(514,2176968031417273655316),(516,68725181620297),(517,54431530131476),(519,8707921672961711882405),(520,1040453572465483959),(526,1071986469458370723),(531,31132533399492327435911186),(533,8781690634857772146863),(536,569516497928940579173858214038),(541,999917874800926857),(544,9335025395928023793826),(546,98966449619093),(549,69825901379663),(551,1139537714083176617),(552,1139540463198109877),(553,32342123319906909152313362),(570,4464485897595689050132),(574,8338860679152814031043),(588,15772082339),(592,3579091739247865643085),(595,8744752085973725454484),(601,56630352207925),(604,65289152424652422851592345),(611,12396644404883387613192),(612,140200014946470),(614,139100503318692),(615,314468810276265557482871078942),(619,110513066680473),(629,436900847008587801),(630,2535541389237231457416395994005534),(633,22972025817643301749407765),(634,1040455772226904233),(636,100067638714425),(638,1013428677709955244),(640,837769590410248230),(649,1058464672977010871),(650,8117540287063193477299),(655,140203236532425),(666,123709957791897),(693,127008827957397),(695,46733002711075),(710,69825498677279),(730,29017651170518961221894172),(743,8523413698176286384255),(750,76472528043441822908203160),(762,1053954476615459010),(765,8523418196279832281269),(770,38388006922696549210505244),(771,64080005244108910235967640),(776,110514274680990),(781,1139539913106489500),(782,68725181661261),(783,53332421550153),(787,128658297053311),(793,9445881487010645278889),(806,127007083389097),(808,1769983380348567580),(816,1148541614937473177),(818,140203706269879),(828,8265096218100487651419),(831,837769594772660315),(832,139654017269942),(851,123153691803739),(853,9445800422217419653280),(862,100065759666233),(874,7181082669),(879,129208120000693),(882,16913375466),(883,1071985919098437741),(885,1058463023441027221),(889,128658296529007),(890,116554809958450),(891,58830784749615),(893,873802793932513434),(894,123153825914971),(905,1040456322788008085),(920,116558635663509),(922,572023676820955167),(925,140200014946457),(941,113261980065945),(943,1062978719843999914),(949,972894631259349140),(954,571987942558785577),(965,213859441066002),(967,216058464321554),(968,127008492822678),(970,224855362748446),(974,213310356422684),(976,217708402933788),(977,220457316237342),(978,222656205258780),(979,14351972259497553444882),(980,213860246470686),(982,217708537167902),(983,56826228951972104599961751),(985,102816686710948),(986,9334971342286396809370),(987,3252501),(990,3252503),(991,2576175533992838726853761161199640),(998,382851052867067929),(1001,3219787),(1002,139100771770522),(1005,351307712057147422),(1009,307042075775525145592115642404),(1010,9298212978621948969053),(1013,68726389317673),(1014,3252549),(1015,121510263587013),(1017,3187019),(1019,68725584076829),(1021,1967626487858455394483502059847705),(1022,846779546430947482),(1023,954816453423833113),(1028,102816619552937),(1030,3187055),(1031,5503410211),(1037,1153061707239325847),(1038,283757564930498568),(1039,56630352240695),(1041,13624737989),(1042,990910679573160136),(1050,68725181472797),(1053,140204713009365),(1054,68725986779165),(1062,102266796671027),(1063,7969885251535262384277),(1071,9298167936026592124982),(1072,103366375415972),(1080,127008694321353),(1090,1035932929870848162),(1093,8265096218102433816648),(1094,8523355139287576502424),(1098,810733705035440277),(1100,8389042221),(1107,9371900854832250650687),(1108,123709555138719),(1109,140754603040951),(1112,123709354008777),(1118,990910679572381794),(1132,216059739791394),(1140,215509513912350),(1141,414377900465430553),(1142,31132717844420014532444178),(1143,8560329705974935519430),(1144,1008922878186094661),(1146,69826370822199),(1147,104466155479194),(1149,110514207645849),(1150,139104127639708),(1151,8486511134105437519910),(1153,9372081013107238641757),(1156,1040455223880523926),(1157,216059135492124),(1158,2878034374362090684444),(1162,9371765736944067092537),(1163,15772475570),(1164,3800308533151081578537),(1167,53881774563364),(1169,8264952076524132671509),(1171,129208120000699),(1172,65289853477496115269173400),(1173,130305752391836),(1174,60480320782378),(1175,11879669928),(1176,68725584339017),(1179,17181958379),(1181,69825498677327),(1184,53881774612516),(1185,382836208453361689),(1188,140204713017525),(1193,127007888842902),(1198,6912770084),(1199,68725987041340),(1203,1040432131384615062),(1204,16980213949),(1209,104465887043734),(1211,69825498669118),(1212,140200283381914),(1214,252231819259576340),(1217,14966317118),(1230,1139515171880214682),(1232,855787295844245658),(1233,8523472958),(1239,69825498570784),(1244,6912786470),(1245,16913375389),(1246,140200014946454),(1249,1044962120767660190),(1251,1035941177416278213),(1254,50583239548948),(1256,129208119943349),(1262,1044962122311016623),(1265,16040058942),(1266,69823804943418487947124798),(1272,69825901322319),(1273,120960574922953),(1274,382846105064603668),(1276,1139511872942653588),(1279,70729097265500169176367258),(1280,3615944675205281366057),(1286,819753549076562071),(1287,6752323574330410852500),(1289,4095654622004349616158),(1291,4464494904794943995929),(1293,68726725288021),(1295,8191246112243277250598),(1296,265743167897444377),(1297,817073675336435017756311044138),(1300,7181344845),(1301,27808430139939960274649122),(1303,1139510223473770644),(1304,68726054035529),(1305,68726054101069),(1307,68726657818665),(1316,15905603620),(1317,139100503318676),(1319,140203773485214),(1321,60480052191267),(1324,495452590436704297),(1326,3136198723250170396697),(1330,6936818042711980367966),(1332,59380540547113),(1334,65289853013548929068187684),(1335,139653682086111),(1337,855787295844262058),(1338,544968543952085028),(1339,69826169856070),(1346,8389091373),(1348,140204712902839),(1349,69825297080375),(1352,140754603065569),(1359,50583239729172),(1367,127008492921033),(1371,15168135351),(1377,15705358435),(1382,140754468700347),(1391,139103322218668),(1392,139103053717676),(1396,15906717853),(1398,571990141984759834),(1400,11953976594708134690852),(1402,7382818854),(1404,122060287893699),(1407,12684599404),(1408,123156108107928),(1413,1058450378654703779),(1414,69826371133531),(1420,68726725288027),(1421,855787295844130979),(1422,131407344877727),(1425,66498779274518520949809202),(1426,846777347407716521),(1431,102265051635863),(1433,562980743304069149),(1434,69825498406943),(1435,69825498374175),(1436,499930348655099951),(1439,68725986730013),(1442,1067481766225600674),(1443,8670825501939333480621),(1445,100065961246871),(1454,127006143865001),(1460,17114603710),(1461,11476992165),(1466,1044962122311262411),(1472,15772180658),(1474,15772065955),(1476,9371981917425580884038),(1477,15704498285),(1478,7248633924),(1481,1144042956669296708),(1483,100064081723451),(1488,102816485245081),(1491,4464440855001540362265),(1492,9297996782744386895935),(1493,819747501359702073),(1494,959367887847833757),(1496,17114587310),(1497,571989592027619350),(1499,4686017986905946644521),(1502,213860716535842),(1503,127007083389081),(1505,436899197338689561),(1509,71637488735172821102379162),(1512,140754468823260),(1515,8389402701),(1516,8744603470484557111450),(1518,140754468823253),(1522,855785096552530073),(1528,7181320242),(1529,38386272807148185243189276),(1530,13825990839),(1532,1040440927611838622),(1535,1144045712696787135),(1536,3615944675205281366052),(1537,53332421550100),(1538,27506124907062259125338139),(1539,572015983460802601),(1542,436900847008981065),(1543,120960574849177),(1545,58829979541554),(1549,6577430605),(1551,59379332751396),(1552,1967604204936899590316472741904412),(1553,240186060172929849473211006996),(1554,123709823819924),(1556,46734747705364),(1561,3136257265096450080786),(1562,100064081469499),(1566,26106159122),(1571,59380205002793),(1573,382851051658977300),(1574,563000536661114930),(1575,1062978720179380399),(1576,571987942693027887),(1577,100617059377302),(1581,8781690615065019236521),(1582,69826371133519),(1585,140204712902855),(1588,1139515171880190122),(1590,1153060608667254845),(1591,1153060607592603709),(1594,2804179850670448672796),(1596,1153022121666224288),(1598,465521978620982868001753358418),(1600,8389451853),(1601,68724644552745),(1602,571987942693027871),(1603,4685896383120481574938),(1604,1751970081485447198),(1607,4685905389768638054430),(1615,68725584338964),(1616,68725584339004),(1619,14832083052),(1623,12550856857),(1627,3800358079344857653273),(1628,69826169856062),(1630,17114603703),(1632,69825095778335),(1633,68725584134173),(1636,30789882634260),(1637,2804202359321729925138),(1639,1148547113099509926),(1651,815246651652620424),(1654,140204712886453),(1656,918838790139035818),(1659,1153060608600146101),(1660,69825498669141),(1661,53881573171235),(1669,13020651699),(1671,1062952328142102692),(1672,954870333856481429),(1673,1139515171880214698),(1674,990910679572979865),(1677,124808261599429),(1679,918833841732681881),(1680,68726725238869),(1681,8389484580),(1683,68725181423645),(1688,1040435979809603753),(1690,126457461932231),(1693,6789217068521452486717),(1694,828761849184886891),(1696,878300893853974677),(1697,7248601156),(1699,8523669551),(1700,139104060407995),(1707,855785096552456355),(1709,1139540462862295221),(1713,102816485318825),(1714,69825901371471),(1715,810737553594581141),(1716,100617462005913),(1717,571989592027619366),(1719,1013420429359358105),(1724,1076488969238724799),(1735,8302034753247350751421),(1744,562999986905235482),(1745,106663500832919),(1747,58829375496247),(1755,9445872505651323117724),(1759,71335294344902343740719266),(1761,123709890928812),(1764,819742003801809045),(1767,414377900465627165),(1769,1153061707239268559),(1771,77379554490087314837536928),(1773,878304194133917875),(1778,463901551501918253),(1781,8634085149369223168093),(1782,4685950432361981526046),(1788,6936804533563976655011),(1792,9335110951675620638893),(1795,13691756725),(1797,1058448727709048926),(1801,8560329705973794463902),(1805,9408879910273146044591),(1807,97318457376933),(1810,1148547112495603902),(1813,1040435979809628329),(1818,1040456322788171959),(1819,103366643867802),(1820,1040432131183288470),(1821,127006949236919),(1823,6789190041979778793608),(1826,104465886920857),(1829,1148544912868319406),(1832,117111143178393),(1834,436900846605934617),(1835,120960574726297),(1837,1148547113166889161),(1840,14352008288843187314722),(1844,9445746394416463519904),(1849,7181205540),(1853,128654941421676),(1854,13825990843),(1855,15705022589),(1857,139653682085926),(1860,959370086871089305),(1865,112162468438180),(1872,7859231810341714550933),(1874,1144030867007455301),(1881,15704498236),(1882,9408879933363896836265),(1883,102265185853589),(1886,824258248886730900),(1890,918833841732616340),(1894,128658296373316),(1895,1008910231185637528),(1898,6936804533563976687785),(1909,67706856507945140240998552),(1910,7158196988744320671892),(1914,102266662002780),(1916,13020602547),(1920,4464575970687882510377),(1925,71335294173757310892351652),(1929,8707921672961711890605),(1932,8191327255110419177624),(1933,15168192699),(1937,1062978719843958959),(1941,102266662355071),(1942,106663500767381),(1945,633893008114329787857198514334),(1946,1040445327000658083),(1949,113261980008599),(1952,15503630499),(1959,102266796236894),(1964,8523251547150365376687),(1965,139650460450984),(1970,117110539198617),(1973,138553499222109),(1982,128658296528990),(1987,128658296528958),(1993,100064081854523),(1994,102266796236910),(1996,8633760840166997958697),(2006,104465887043623),(2014,990909029634605204),(2015,8117526770766685905051),(2017,3136315825087020687397),(2018,8389410861),(2019,873802793664045225),(2020,106665380077737),(2024,954852741670437013),(2028,13355507750),(2031,999917878022414515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2458785 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195412c832301bd 0x2adc208865701de 0x195c32a807281bf 0x111421e815480e7) (w 0x8a0aac54f0a8e 0xb8e32a8307010e 0x5b2183c5ab11d5 0x19141028187035a)) (q (w 0xbbc12c803882db 0xcf66448762840b 0x6dc2b582050045 0xac19181f30076) (w 0x1c9c18882f30caa 0xee6ad82951e82 0x24b451183ef14ed 0xd5647487d30c8a))) (q (q (w 0x99e3fe82670099 0xd660058331036d 0x99a0e6c5e90399 0x6b416e42678e62) (w 0xd8e1fc85f4835b 0x1ac4128816902dd 0x1424283811d08e2 0xbac192416f8e3a)) (q (w 0xbd40ee425181d6 0xb0c01541dd8022 0x19540fe42f5852e 0xdce67d8e6083fb) (w 0xb921bac3230649 0x2112172cf591e76 0x136c27f42fd85fa 0x2abc00d8467096e)))) (q (q (q (w 0x152c0978e51086e 0x4be072832a8037 0x8141bfc2450239 0x17a42cc824a870f) (w 0x7ae2aa81ea8717 0xba613782e90239 0xac1d8c0e50649 0xeee13786c4876f)) (q (w 0xcaa1dcc09f0771 0xefc08f806f0492 0x1be0ae831101ca 0x53a1e0c4f90185) (w 0x6420a7c0390432 0x199c3368649045e 0x1b14122802a8433 0x194c38383ba8787))) (q (q (w 0xe41b780768777 0x9bc12482451cfa 0x313c329841d0d8a 0x19c40d7842680ef) (w 0xd021e2ca530ce6 0x8547898e7d061e 0x4740a0814e861f 0xeec1228dbf0656)) (q (w 0x196419183528283 0x1d7c187414f8e4a 0x55c1dc4341829e 0x92432c86c486a7) (w 0xb743de80928773 0x268216ec8ed0f5a 0x313c73e803901d6 0xeca1e8c36b0776))))) (q (q (q (q (w 0x9a65ff871904d2 0x1c9432d86590375 0x3be46fc800e8377 0x1ab437c847887bb) (w 0x23bc29e43e18d5e 0xf96137811c87c7 0xb5c1ba8d6700f9 0xc94127831d01ca)) (q (w 0xf1c1848205023a 0x352473e83a1159a 0x3adc7de424f8612 0x179408e8325027e) (w 0xc241c6824f0eca 0x93e5578f86827f 0x186c124810d00f9 0x1d64192811d049e))) (q (q (w 0x3efc30d407d8612 0x5547c3410d8612 0x4fc2228d13165e 0x24ac29585330a9e) (w 0xc9408e8ae91046 0xc9403e810d0612 0xc243ac85e5023a 0x39f43da407d92ee)) (q (w 0x39409784e10492 0xc243ac861b0dc2 0xcac4958350821b 0x1f603e8764827f) (w 0x14ac29981550de5 0xc942578245165e 0x1d943b185e5023a 0x1f44b48371070a)))) (q (q (q (w 0x50203ec9770612 0x186c47e865306e2 0x1d620a0c029004e 0xac570852f0232) (w 0x17ac47441558dd2 0x740528200849f 0x15c77680f285af 0x14cc20b80871f8e)) (q (w 0x9e013829304e2 0x3c293853908f9 0x206c2a040f38532 0x2d2c1118a0c84e3) (w 0x2e0437582ce8447 0xc7614c802a859f 0x3d21a8cd43116d 0x2f2c0058033168a))) (q (q (w 0x12d40fa400b801a 0xce390857c801b 0x84415080f50661 0x84679a823881eb) (w 0x1102087cae9021d 0x186c1df8239804a 0xde46b384408543 0xa8622282a10232)) (q (w 0x2f643ac43318a5e 0xdd61bd8d0b02aa 0xcaa1bcc8250239 0xdd21bdc5331046) (w 0x105420c82a1088a 0x46416d42a18a56 0x3ef2087c10f11fa 0xc9408e854f088a)))))) (q (q (q (q (q (w 0x1bc4201411986f2 0xb6e3b28761071a 0x2f2a1bac28707f9 0x30a21bccfd10e62) (w 0x1c8c4498941055e 0xe1645088cb0c8a 0xde21e1c8fd0785 0x129c07a800b036e)) (q (w 0xddc14a8adf053e 0x3d60c188708017 0xd9a0f1c43703c6 0x21bc280828b190a) (w 0x10ac07a43679106 0x242207ac653086e 0x60a158c0f50562 0x3d607a82b10e12))) (q (q (w 0x373a158c2df0a79 0x1e721fac5050b42 0xfd461943f98daa 0xa1c14486d50cd6) (w 0x634282864517e2 0x30cc7e1866a87eb 0x31b415a43fb8512 0xff61bb8752856b)) (q (w 0x33dc18882f31b6d 0x1046179837e8807 0x3d0414982e30e4d 0x234055802285c7) (w 0xfe2046cbb3008a 0x3f642a343f99452 0x104e6b480a10346 0xb8c39380ef0409)))) (q (q (q (w 0xabc73940ef8526 0x1c8c1448c330a3a 0x1b54322856f177a 0x169c250428987f2) (w 0x105e46c88e8855f 0x190c6b2856f0e46 0xc94188802a8837 0x63c48f441d8822)) (q (w 0x106c3d68c2106ea 0xdd6321844b0ade 0x8b2033c4d500cd 0x15dc12d89f107d2) (w 0x163426782af0a32 0x1654116c5e90a0a 0x232c6d3886e855f 0x220c40f88c4883f))) (q (q (w 0x3cb40f989fe884f 0x179c127442b9696 0x194c1a18726849f 0xefc0ca8328885b) (w 0x102c15b432986ee 0x98c39142b780be 0x24c04b426384ee 0x188a049c7bb11d2)) (q (w 0x24a04bc5eb0246 0x173411840938f1e 0x1524557822a8247 0x43c15a422b875e) (w 0x8ac3018dc912a6 0x1524295815100b2 0x1734566884d0782 0xf8a115c85b0f0a))))) (q (q (q (q (w 0x39a40fa844d08b6 0x8ac0b080730c7e 0x152429581510f0a 0x31bc10440738b9a) (w 0x16403988c51a86 0x1524295840102a2 0x1e142e68acd109a 0x43c3a840738246)) (q (w 0x173429581510f0a 0xe40e48e45073a 0xebc5fa85491152 0xe245748894821f) (w 0x3914087814512a6 0x2fd401c81c9073a 0x5442e681df075e 0x81a087c5491152))) (q (q (w 0x11442668081059a 0x2062a481510b9a 0x17fc0b089c7109d 0x44c00686350c7e) (w 0x1502089c5490a56 0x2ba406a889514de 0x514458838917ea 0x43c04081130a2a)) (q (w 0x1e142e681510a92 0xff2039c07303be 0x174c0ef87850016 0x63452487568017) (w 0xc2c441884506e2 0x19145f88203050a 0xc3410740818f0a 0x2042c98bf10406)))) (q (q (q (w 0x206450885b1196 0x2b3206ac29f0461 0x220a005c7850016 0x354282800b1b4e) (w 0x822087c0731142 0x28ac02f83f9020e 0x15bc51486d5177a 0xb7c4388893081a)) (q (w 0xa0c5f885050a0e 0x232c08783c110b6 0x43e03988a110de 0x2c282841f1105) (w 0x2e03988a101aa 0xb7c0b7835b0411 0x3a0c02f879d053e 0x14142838a290f16))) (q (q (w 0x2fc4146856f031e 0xf0442d82831802 0x228443788cb0016 0x43c3798ac300e6) (w 0x41c0bf400b91ae 0x14141018722821f 0x11d206ac0d50606 0x28a436a8a9f021e)) (q (w 0x21c4416889300ca 0x20428282df0a6a 0x186439f80d510b6 0x43e46586451142) (w 0x20b40b08c79069d 0x5ba089c2ff05fa 0x3a0c02f83f9080a 0xb7c51486d5177a))))))) (q (q (q (q (q (q (w 0x1414283856f053e 0x216c08980810e42 0x191408786f301aa 0x1cc3c288a11196) (w 0x2312005c8d70016 0x17e437885b0966 0x2a039c1b31089 0x301c422400b83be)) (q (w 0x20643788cb118a 0x2674026825d1dd5 0xe4c44180950766 0x21bc45d807d071a) (w 0x13618b83810016 0x14cc2228d410df5 0x1b3c5748b8d0802 0x242a06ac3711a92))) (q (q (w 0x17a447484eb181a 0x3542c983091276 0x1f41c683931106 0x22ec39a86d5043e) (w 0x232c42d882d1126 0x46206ac00b10de 0x13406a410f8612 0x149434185dc809b)) (q (w 0x339c0cc81650402 0x2b842eb85d504fa 0x5400e8317089e 0x43408c40d5809a) (w 0x52c0f4411386e2 0x2c3450986f1135e 0x22ec0488399043e 0x1a8c437885b105a)))) (q (q (q (w 0x2c08983c10cde 0x3c6c1b887270502 0x13400a865301aa 0x151c5a5805081ab) (w 0xb6c0d085e51cfa 0x177406a874b0a46 0x2f741b88f1b087a 0x13602680150ca6)) (q (w 0x22ec441839300f9 0x2c026805190de 0x1d2c37e82da809b 0xdc4005854b0662) (w 0x44e02680d597ba 0xc2408683b10c35 0x14ba086c3710226 0x2992089c54b0542))) (q (q (w 0x254c5578b4b0bca 0x4641ae88ba8233 0x55401289291a16 0x2c1b8854b028a) (w 0x46418481128233 0x2922026c04d021a 0x6042278d491586 0x5c6b1809515c2)) (q (w 0x1360058051009a 0x22a04ac6fd1e9d 0x249c393810d887a 0x23c43e641138ca6) (w 0x216c41685051786 0x39f463441199142 0x92413786bb1a16 0xdc43ac861b025e))))) (q (q (q (q (w 0x9f40c983408247 0xbcc47e802b042a 0x4be09183710622 0x1aec35a83cb18b5) (w 0x1074195811f040a 0x13e3718055009e 0x88c01185e5172d 0x186c441804f0012)) (q (w 0x1c9c4b48ddb0eb2 0x46409786530282 0x265e8800b009a 0x4741928d351e31) (w 0x13c2f28f4e809f 0x23208fc0bd00ab 0x2a2c47a83930bca 0x4bc004811e811b))) (q (q (w 0x26005804d0232 0x8c102831f1e45 0x194c3938ddb00a6 0x34d45a5811080a7) (w 0xffa08fc53d0a82 0x47a0a0c249043a 0x2f47a7811f8bca 0x2c0268119025e)) (q (w 0x25a413e819300a6 0xc4417988fd0056 0x13408c812f0012 0x22140ff40098016) (w 0x23dc1e48113014a 0xca44fc87310642 0x2f400e82950f66 0x2418b800b009a)))) (q (q (q (w 0x25dc11688a680a7 0x23c41a841138cf2 0x1d647a786cf0bd2 0x1340898593089e) (w 0x241c086a30016 0x50477c411380a6 0x1d422787ef0e4e 0x3f440fc41418ca6)) (q (w 0xc4417981650056 0x740a080a500aa 0xc5c005804d017a 0x2608980530012) (w 0xc4477c8ed50785 0x194c03a844f0772 0x4a029c3170702 0x224c41683851caa))) (q (q (w 0xc945a5802280ab 0x216c45d80550bca 0x2d2c1b1811080eb 0x1542f280230a7a) (w 0x22ec05e807505e6 0x15203ac00b10b6 0x2f44508075023e 0x464004885b1176)) (q (w 0x27e202ac00b009a 0xe0414a87b304ce 0x13e227804e80eb 0x9f40cc802305ad) (w 0xac6888fd11e5a 0x13c18882f302ca 0x1d47a785e50bd2 0x2445d8055062e)))))) (q (q (q (q (q (w 0x26005804d017a 0x248c1418c4b14b9 0xf04434882710aa 0x15628282af009f) (w 0xf9419280eb0071 0x4ba08cc2050227 0x13400588a100aa 0x1414027411f8d46)) (q (w 0x3d3a027c67f1136 0x9240884141823e 0x1e4406c8b4b1b46 0x87c20d40d9825a) (w 0xf04437885b118a 0x17bc45080d90297 0x13c45d81410bca 0x13408f884d0012))) (q (q (w 0x1be4611404f8016 0x297472a8761045e 0x9840328a170122 0x232c42d882d0506) (w 0x105a08fc3c110de 0x194391821f1992 0x216c41686450506 0x17b41e0886f1196)) (q (w 0x228445d811f0bde 0x13e027804d0016 0xe3409786fd0ec9 0x1d44fc873111ee) (w 0xc5c005804d052a 0x1c241024065809e 0x3d3a029c05301b2 0x190c1b3407580ca)))) (q (q (q (w 0x17a42f68053118a 0x22ec441839305f2 0x1d443788a1105a 0x13c004800b009a) (w 0x2dc0b2405380ca 0x4b4011831105e6 0x17a47ca86f3089e 0x14c7a788bb0bca)) (q (w 0x134004804f00ca 0x8f478d40098016 0x2406a80a3002a 0xb6c47e80b1002e) (w 0xc2409140239c16 0x8e1b88023009b 0x23dc70087310729 0x154450404f852a))) (q (q (w 0x382c3b2838d009e 0x13e00580230d46 0x38043fe83c70c0d 0xc44179802b042a) (w 0xdc414a84030246 0x216c4a1882c80a7 0x15643788451142 0x24011804f00a6)) (q (w 0x2c37e804c8047 0x2402a804f8046 0x15437e805280ab 0x8e0058023009e) (w 0x39ec101818d039d 0x324465884510b6 0xcb40048bab0e7e 0x165463e404f8046))))) (q (q (q (q (w 0x42c51740538a0a 0xec5748f4106f2 0xee029829506e2 0xecc5b58227145d) (w 0x22ec14a807d071a 0x21140058c07118a 0x15401d88a080ab 0x211445d8c07118a)) (q (w 0x13c14a886f1196 0x2400583710046 0xee051842c8047 0x28c0fe845d0115) (w 0x3be41a18249087a 0x17a446286530e4e 0xe4c0218a8b1e02 0x211445d88830516))) (q (q (w 0x8c004800b10de 0x24403e808c809f 0x220c040828b0726 0x13c437882d1176) (w 0x2c0048bab0046 0x8e1b8806e8013 0xeec179830f0055 0x13e47e86531a92)) (q (w 0x22ec00c82af1141 0x231202ac6a30016 0x2114027818d015a 0x13409780231142) (w 0xf0442d828300aa 0x27d2011c86f0012 0x27e40c0840d00b2 0xa545d088931142)))) (q (q (q (w 0x8c05d8319002e 0x61c53640178012 0x143459b80930a9e 0x1d8437c8c130e46) (w 0x17a414186450156 0xc2460740239176 0xc243ac86cf05f6 0x216c465800b0046)) (q (w 0x10342d58a2a8047 0xa242b786d51452 0x2804422404d9126 0x2cdc0a5804d03ce) (w 0x216c14180231142 0x21bc1b880090782 0x232c322800b1176 0x25044504023802e))) (q (q (w 0x2e847b288930302 0x232c32280230176 0x52a00bc009002e 0x228454585ef011a) (w 0xa2c45d80090032 0x5c1e0886f1106 0x5c02840238016 0x17bc0a5404f8016)) (q (w 0x22840268a8b03ce 0x216c01188cb009e 0x22ec00483c11eb6 0x5c441828b0016) (w 0x141c16e402390de 0x190c15f8723051a 0x1640b2404f8516 0x164c18882f30a42)))))))) (q (q (q (q (q (q (q (w 0x211402788c5089e 0x2284022840d05ee 0x17bc2f680511f2a 0x2ec44987650bd2) (w 0x22ec44183930046 0x24055801710de 0x105407040098016 0xe8c30d8533002a)) (q (w 0xdc45858e0115c2 0x5e14d87d5073e 0x3f1c6ab82391251 0x144a011c30b0a96) (w 0x110421980251252 0x8c2a5849917ea 0x2c340874023802a 0x1c942e781890de2))) (q (q (w 0x1f41c68d311f8e 0x704185864d022e 0x14c45040518012 0x14e1b8829b025e) (w 0x196436284e90821 0xc8c01c88fd0056 0x86c06e80eb01ca 0xa6c5858e0118d2)) (q (w 0x1561b8839f0faa 0x23ec1a98c530c21 0x2c45d40658142 0x300c102841c80df) (w 0x6cc05f88a10e62 0xe0459280590526 0x1bc52584cd032a 0x1d7c108810a80df)))) (q (q (q (w 0x387a03ac65316d6 0x1d45fa82b91eb2 0x2fa03ec3030526 0x292c00a81451d42) (w 0x2e140254015899a 0xc0c14980150862 0x32bc6df401580fa 0x65425881b70cb2)) (q (w 0x13345258b250352 0x24078861b11fa 0x2fd404e404b8702 0x3dc6b4407580ea) (w 0xcfc124407980f2 0x66c32c80290d96 0x347a03ecb6b036e 0x1f40cb81f10962))) (q (q (w 0x23f430d804b16d6 0xe0400580f104be 0x242668a4b0526 0x15ac4f28f2c8097) (w 0x259c0fd81c1071a 0x2efc03c407d9c56 0xef4011407989ae 0xafc59a83748047)) (q (w 0x228402988831442 0x241de88c50046 0x22ec416885b05fe 0x14445040238016) (w 0x22ec004864d009a 0x20b442d82ff0016 0x6c2026c0231196 0x95c099835502d2))))) (q (q (q (q (w 0xd747c38f7d1aca 0x232c37988c51d06 0x754011804d00a3 0x2c45d800905a6) (w 0x15400b87fe8047 0x13ac2298032802f 0x14cc06f85930bd2 0xce3ea80d1073e)) (q (w 0x13617f83070511 0x14cc019835d0611 0x1c84143804d1142 0x39cc36984010fc6) (w 0x5c4658e7b0daa 0x6343ea805b088a 0x8c4228f2b0086 0x2439f885b05fe))) (q (q (w 0x5e005882d1176 0x142011c00900de 0x7540ca802300fa 0x292c00588bb05a6) (w 0x8e0048017099a 0x8c1c0800b0029 0x560048017099a 0x3bc17183a70409)) (q (w 0x22ec00d88a11806 0x6e52580590016 0x6c74186271f59 0x292c02c80af1126) (w 0x232c0c08e730802 0xc0c14984cd002a 0x21144168009002e 0x61c4a040158046)))) (q (q (q (w 0x2cd46b28893046e 0x15042a385590846 0x314c67c8643040a 0x28445088c51106) (w 0xb4c00c83bd195e 0x2c45d81d510b6 0x14200bc009002a 0x75445d82d3024a)) (q (w 0x2400a800b002e 0x2c6578f2a8017 0x224a005c009002a 0x2284322894100f2) (w 0x12c12f81811196 0x540058381099a 0x2fd417240098012 0x10dc17780c68017))) (q (q (w 0x5632980d90d2e 0x42a004c00911ad 0x5e0308e8902e6 0xc640ae807b019d) (w 0x6e05c80088033 0xd5c4b484bd1645 0x22011c16b0b9a 0xd6c22940338202)) (q (w 0xe3c12780b50672 0x143437b878f180a 0x304c0b68de5055a 0x220c32182830e46) (w 0x34c11081030d9e 0x6c46280331196 0xf04004885b10de 0x231432186f51176)))))) (q (q (q (q (q (w 0x216c43782830036 0x882021c00901a6 0x21bc14187790046 0x10c00483c110b6) (w 0x6c46286430dea 0x216c069886f0506 0x1de445540238012 0x31e476786328087)) (q (w 0x2c7438b80f904f6 0x1dbc27480b90086 0x32f454487790756 0x29a2011c0090046) (w 0x228446282210d9e 0xcc42288cb07ea 0x216c01180d30036 0x26409c401b8012))) (q (q (w 0x3cca011c94919da 0xce5d88615075a 0x2c742928a0d1d89 0x1db463182710a8e) (w 0xe043bc80b90066 0x8fc04c883b02e2 0x25246768ae10486 0x6c00480230606)) (q (w 0x8c49b80ec8047 0x8e00d80090ef2 0x137433087af0a8d 0x18045488c631af2) (w 0x1de41a4815f16d2 0x8fc0ad82bd099a 0x244a48ced15be 0x30c011801b0702)))) (q (q (q (w 0x17b437c87608013 0x8e0c281d88037 0x7f2019c2df10e1 0xb7c2a040438492) (w 0x87c3ba88368097 0x2ef41fd8722809b 0x22646938a330f3a 0x314c1a740518ade)) (q (w 0x349c1fd40538142 0x1562b787231132 0x1924323861d056d 0x1c8402a405b8e3a) (w 0x16c02840558e3e 0x2732028c89900aa 0x21f202ac5a90552 0x208202dc827195e))) (q (q (w 0x31340098877195e 0xb402d85a900aa 0x3f1a009c2ff1a4e 0x15655b839f0cb2) (w 0x14402dc00911a9 0xbfc029882c80df 0x216c03783c105fa 0x14442d406f9142)) (q (w 0x20b4032801280a3 0x1441e082ff05fa 0x4e037885b00b6 0x2282028c50504c5) (w 0xf2009c0c30026 0x1e843e487b702a6 0x8bc2da403d9216 0x19608386691836))))) (q (q (q (q (w 0xf3a01ec0110079 0xaea037c393190a 0x94a03cc105020e 0x52203ec97704b6) (w 0x141a38649174e 0x93413a81d9036a 0x1fb44228081831a 0x1e943d087d10fbe)) (q (w 0x16c3fb86dd0db6 0x216c33780130a22 0x17c4267408b85a6 0x69c3a088e9034a) (w 0x2040ec8a750e6a 0x1f4448586d1031a 0x1f7c13a87a10fda 0x1b743fb86db0f4a))) (q (q (w 0x22c02d804d108a 0x216c33780130a22 0xfc2f88c86809b 0x30f439a897d11d2) (w 0x311c040824d0e3a 0x1f443ce890b031a 0x1e843f687a50fbe 0x1d0c2d285a31132)) (q (w 0x16c3378511108a 0x235c42d8013009a 0x10f47058da2807f 0x23a429e85410be2) (w 0x313c48580390306 0x14aa026c6cf0db6 0x1d8437881e3024e 0x168c48588e90be2)))) (q (q (q (w 0x152402687430b26 0x21bc10f8735075e 0x220c4658b5d0ca6 0xb400985110556) (w 0x2430c88990fee 0x1cd449d88e8809b 0x2f5c437825b1216 0x22ec5ae85990bd2)) (q (w 0xb401f804d1106 0x16c42d88990fee 0xbac089403f91ae 0x13603b8c4f07ce) (w 0x1b3c3a180790b69 0x226464188cb009a 0x3d6c422818d0556 0x186442d851111aa))) (q (q (w 0x24009803f0522 0x2f5c641883e80f3 0x2bc400887be8103 0x1d8437880770d9e) (w 0xbc0ed87a90bda 0x1e8440687df0fda 0x934465879d0f4a 0x28dc44c8081167e)) (q (w 0x3d6c42288bb031a 0x4c288807911aa 0x2401f885b0cde 0x1b3c0268b8a805f) (w 0xc8c12486cc80f3 0x2c2c09f823b07ce 0xe344dd86ef04a2 0x232c6f68641009a))))))) (q (q (q (q (q (q (w 0xd5c33782ab00ca 0x1d0c3a280ff092e 0x1864016888300f2 0x314439a80091132) (w 0x220c5ae886f0506 0x4c1488511005a 0x1bc462e404d80b6 0x2cdc10f80770f52)) (q (w 0x2ccc016879d1106 0x1b6c1de886f0506 0x22ec3678b8b0dba 0x1c2410d8c5a80ef) (w 0x37b4465838d0232 0x21bc59b821f07aa 0x220c485859316ba 0x22645eb8b3f0e86))) (q (q (w 0x22ec03b866f005a 0xfc42d804d00b6 0x1d92017c8d7005e 0x232a01fc39303ae) (w 0x4c28882ab07da 0x186402d802f10b6 0x313c5d883d6809b 0x166458c83b50d9e)) (q (w 0x34c01688831176 0x13402d802f10b6 0x68c5d88a1e805f 0x1363298ccf1d6a) (w 0x6740dc8d0f09f9 0x1cd42f9886f02c6 0x22643fb827f0242 0x311c367802d1106)))) (q (q (q (w 0x6344ae84010c86 0x1de0098549108a 0x152403b82910a55 0x21140c6895d0802) (w 0xbc02d885b118a 0x330203bc8d70026 0x112c640860517e6 0x330a03cca850c86)) (q (w 0x6e2040c07906c2 0x1cd40b1886f1012 0x1fdc13f81210be6 0x22e01688831132) (w 0x9241228d0b19e1 0x46408e821b0742 0x232c045829105be 0x1864155802d1106))) (q (q (w 0x216c46b88c50a22 0xbc009807700b6 0x22e3bf832680ef 0x51a03bc0770026) (w 0x462046cb39035e 0x164c2cc801100e6 0x20b40a687fb103a 0x3df414d8765195e)) (q (w 0x9fc39a886f0bde 0xb444c8b3f1106 0x190c22588bb1902 0x216c46a88d71a8e) (w 0x23140048077005e 0xaac45c4073805e 0x2bd2048cb8b1632 0xdf43788a4f05e2))))) (q (q (q (q (w 0x61c10540938536 0x17c4378721034a 0x1e941ab87d90126 0x2f5c77a87470f42) (w 0x190c7e2802d0b32 0x1a8c42d80d30fee 0x4c28880911176 0x1dc039885b01a6)) (q (w 0xbc462805b005e 0xbe36e86508027 0x212202fc009110d 0x2437240738012) (w 0x24600486ee80ef 0x22fa049c00911b9 0x2446340998012 0x2b600488a4813b))) (q (q (w 0x21ca058c0091061 0x2406040b58012 0x2e60048ba8816f 0x1f92060c0091ed5) (w 0x2408a40c98012 0x356004885e81a3 0x49a06cc0091205 0x2415140dd8012)) (q (w 0x38600489ba81bf 0xf7a004c0090689 0x38dc1a68b01125e 0x3961cf829b195e) (w 0xaa075c39f14e5 0x1f2076c3130636 0x226a03ec5e90b32 0x2cd413f40ef8b32)))) (q (q (q (w 0x2fd47e440f1907a 0x220a07bc42f0866 0xb602d802d195e 0x216a03ec07d10f9) (w 0xf04009402d805a 0xbfc416402d805a 0x4e42d802d0026 0xac2016c2df0a69)) (q (w 0x226a07cc55101ee 0x40658c87430b3e 0xeda081c3971981 0x41616f82f506fe) (w 0x34c2085c36d168d 0x4c061410f8756 0x14f2089c2a70027 0xa4c0d980f7040a))) (q (q (w 0x230207bc0130a96 0x16642d288b700f2 0xdfc44040798e8e 0x6cc69e831b040a) (w 0x4c18282930276 0x22e47e280f0822b 0x4c69e88c311a2 0xdfc08fcac3022f)) (q (w 0x4ec0d9831b040a 0x48600983050526 0x1f44444115822a 0x4c0ca80be80fb) (w 0xd5c19d82cb023e 0xb4c08a807d00f2 0x1e600983050526 0x12645c0800f1d79)))))) (q (q (q (q (q (w 0x20e41628881001f 0x4c149887f1112 0x4c149800e80fb 0xa4c181811f001f) (w 0x73203ec07d0026 0x1e403e41158b32 0x1f618d838680f3 0x59203cc07900b5)) (q (w 0x1fc72b83130636 0x3f4576411f8026 0x23d207ec8690b6a 0x17b41458c510e02) (w 0x1e940ac886b1022 0x12ac07e883d01e2 0x3f654287470e8a 0x3c413f8c8510d1))) (q (q (w 0x31444864123950a 0x2f5c59a81258bda 0x48c45b815910d6 0xd840dd87270502) (w 0x144454280fd06ae 0xc5c46b80130d46 0x43d340fd8026 0xfac0c8879d0e46)) (q (w 0x199c3348c1b0502 0xd7c1b08511022e 0x2b0c1da81130e8a 0x75403c80fd1716) (w 0x27ca000c013062e 0x17a40ac40fd8636 0x446b8081116e 0x19aa000c0791106)))) (q (q (q (w 0x1f141f581290452 0x1e8c02283150fb2 0x2cd46b58bb30062 0x25dc3b189a31972) (w 0x2e4321828b01ae 0x17c0498099016a 0x2edc4344031813a 0x11654280f1107e)) (q (w 0x20f459a828b0249 0x22dc435815917ae 0xe3a04cca85008a 0x296448c890b09a6) (w 0xa2c5eb883d0fd6 0x23044258b890c86 0x220c04c88c910ea 0x603c80310002))) (q (q (w 0xb7c4548eb70649 0xdfc12480da80f3 0x4c14882df0696 0x2e65c58ecc8133) (w 0xa4429584010132 0xf7204cc0010a92 0x14f427b84391b1e 0x60c01c85cb004e)) (q (w 0x22a414981b30276 0x9e00983050a92 0x21aa06dc0010132 0x2640408549007e) (w 0x235c06d80011106 0x6546e1831c8133 0x16a06dc0130332 0x1e429740998132))))) (q (q (q (q (w 0x231203cc5490522 0x403c88830102 0x196c0e8407991ae 0x3f7c75b81970426) (w 0x9241928175066e 0x2e41a5837f1046 0xb7c297852b0802 0x2e600985490522)) (q (w 0x23c4748c130f1d 0x17c46288a13034e 0xa2c47a8d6b1766 0x210443581590112) (w 0x2e444181030102 0x603c80990002 0x1f6c3d68023000d 0xe4426983f1008e))) (q (q (w 0x23416c8a590e46 0x190c0d587eb1232 0x22244258b890516 0x1e400088c910ea) (w 0x23a2000c05b0132 0x2cd46b282bf005e 0x22844628a1b107a 0x235c00088831176)) (q (w 0xdca011c05b000f 0x3fc203879d0566 0x1d0c3a28d4306c2 0x3a4a023c6431f8a) (w 0x80413e82f506fe 0x29444989410302 0x740238b8b1142 0x60c441808101f2)))) (q (q (q (w 0xa4c00081bd0366 0x190c18180230c32 0xac2023c0131902 0x4c2a888a90386) (w 0x32dc0c281d280f3 0x442068941098e 0x228441680791126 0x220c040802d108a)) (q (w 0x18640008c81008e 0x4646b86430046 0x327c407805d00c5 0x2312011c5050b3e) (w 0x422008c05b0022 0x99464f402d990a 0xb02023c1131942 0x17643288a70516))) (q (q (w 0x20402e8c3506cd 0x190c6a3844b1106 0x1c30c80110002 0x31444d1802c80bb) (w 0xe4c1458159005b 0x102031c87f10d6 0x22740318a850046 0x44000805d10fe)) (q (w 0x1e46b80070c32 0xe4c145802d1515 0xa2c39185050047 0x2b405a86430c32) (w 0x27402f80930062 0x600380110002 0x2fd43b285e507c9 0x44c08a4007871a))))))))) (q (q (q (q (q (q (q (w 0x35bc02983f68023 0xe0c436402d8026 0xc63b188f517e6 0x332029c01110d1) (w 0x4c0b083190aaa 0x17e7e28c7480bb 0x293c06e40638226 0x164c25d83b51a36)) (q (w 0x153c72b8e51027a 0x228203cc01300fe 0x22606980818082 0x4c03f8a0f1d79) (w 0x2c62046c4c9137a 0x22ec08980d304da 0x10640128008811f 0x2fc18b85310336))) (q (q (w 0x1c9c5c281bb066e 0x34c2a580c5059e 0x257c1da83570026 0x22ec04780d30b32) (w 0xfa46d040098002 0x14414784f30666 0x1e743d087f30006 0x141464f85190952)) (q (w 0x20f44af88a10466 0x2e2c35188bb0b32 0xe44188c50202 0xf1459c806709d9) (w 0x109c145850d012e 0x1d74462886f0c86 0x1a8c58c895f0466 0x40698599076a)))) (q (q (q (w 0x23c00488931176 0x406988830006 0x39fc1ed400380b6 0xc0c1d583cd046a) (w 0xa004c0130efe 0x21ba012c0010116 0x231444188a103ca 0x24012800101a6)) (q (w 0x375a000c0010006 0x18042aa86611ba6 0x16a001c1610efe 0x62c63a40018002) (w 0x194c27a800e804b 0xeec00540518002 0x2e00983030526 0x19e46b80111175))) (q (q (w 0x4005800101ea 0x10dc16a886e8017 0x194c00088d71106 0x2e000800b0117) (w 0x220c2a5803f10dd 0x38d4393403f91ae 0x14ba049c0130526 0x152c0628227194e)) (q (w 0x45c580930026 0x3041da40978016 0x2c04b80330133 0x167c1da40ad8002) (w 0x2c04b80ad1142 0xa4c03a82c88017 0x25ca03ac0130606 0x2dc00386ab026e))))) (q (q (q (q (w 0x13d4181803311ae 0xd5c03a80130ca6 0x13d43a185930e8a 0x38400086530d9e) (w 0x22c00040078016 0x1e0058077000e 0x1d0c2cf80511141 0x2c03b80070d9e)) (q (w 0x167c450403f807e 0x1b3c01f874300a3 0x392a003c0070016 0x4c14983031c36) (w 0x2c00481008017 0x2608980d300da 0x223419b89170091 0x2cc009854b018a))) (q (q (w 0x4c00080070012 0x2e2c28f81008017 0xfe06986971cb6 0x333c080811b0dcd) (w 0x34c1f686530e0a 0x2e2c0af81008093 0x10dc01f804900db 0x1c004800b01a6)) (q (w 0x79c00a40078002 0x2e145806e8013 0x59200ac6df0025 0x2c437403f8e62) (w 0x1be20682188093 0x23044478a850079 0x16942d1883f104e 0x3ba01ec1130b32)))) (q (q (q (w 0x12444140758b3e 0x1a8c000866f11ae 0xe40df8e3e8093 0x14ac00e800d03de) (w 0x36c1d783171cae 0x36009854903c2 0x12600083bd0091 0xa0421e804d10dd)) (q (w 0x1243938f41048e 0x4c00083bd0ca6 0x228430f88ba8093 0x1c01d404d9126) (w 0xee00980010092 0x22043228c1b00c5 0x2e2c1da8745020e 0x20ac05788428093))) (q (q (w 0x348c00982931122 0x218409a818100b2 0x21b202cc0130606 0x3224018400b8016) (w 0x306c59a801b0f3a 0xd7c083864500ca 0x4337800b0037 0x162005c03b1716)) (q (w 0x1d0a018c01304be 0x2e01d8b8b0016 0x89a01ec0070079 0x1524612809b021a) (w 0x47a08e57007a 0x4c2c98511000e 0x38ec042403d8062 0x1967528b9280b3)))))) (q (q (q (q (q (w 0x4d409d819501e5 0xa4c71c81fb10c2 0x1de00983170bf6 0xd5c00088cb0036) (w 0x164c28880491d66 0x235c01d8b8b0e86 0x6c018800a8037 0x124759835711ae)) (q (w 0x2e01d80070a22 0x3403b809511ad 0x3acc1ab8001007a 0x1245c587430b26) (w 0x2e005803b000e 0x38ac1c689e300b1 0xea45fc400d8026 0xa4c17389730a8e))) (q (q (w 0x47200dc0130606 0x6c05380871386 0xc0c00680a3038e 0xb7c011886f0526) (w 0x4c30c88d70002 0x224c204806e801b 0x7540898b8b1142 0x1d0c2c9800c8037)) (q (w 0x1c04c80491716 0x2c028803b0016 0x1e01d8b8b0e86 0x2e2c000815f0d4d) (w 0x600380d30076 0x44c3a382650a41 0x1e745f9833c800f 0x6000805a8017)))) (q (q (q (w 0x2a006c0c50025 0x37ac2d6835f166a 0x20f41da874501b2 0x3cec0be400b9716) (w 0x39c1bf40238026 0x2b0c00588fe8063 0x59401482730062 0x139c0db805701c6)) (q (w 0x68c2a384230872 0x130c6b480a1053a 0xa4c0d982050046 0x12ec728400b8026) (w 0x4c2a7813b1a2a 0xf612c8af88077 0x352024c5ed0419 0x1d8a02bc24b1516))) (q (q (w 0xbdc43440498092 0x3e644214059907e 0xa4c1768d3d001e 0xc04058400f8026) (w 0xbe4058406f80e6 0xbdc05a4077816a 0x2c441407380e6 0xa4c01d805b00ce)) (q (w 0x13c462400b8026 0x17b42f7811f1142 0x21bc1c9876512ee 0x2ac46b88831176) (w 0x4402d400b8016 0x20f40178a1a8023 0x231415f88e900b6 0x8c26180f71142))))) (q (q (q (q (w 0x220c59a82930366 0x4c46b88bb0022 0x216090805a809f 0x21405e803d0255) (w 0xa4c0d98023040a 0x5dc46b88bb0022 0x220c009801d014a 0x2c35e800b009e)) (q (w 0x38ec170400b8002 0xe343b186f1007b 0x235c1498e2b1c72 0x4ea027c0130016) (w 0x340fb87130ed6 0x3600986970a96 0x3403380090131 0x2c00080bb00ee))) (q (q (w 0xcd2004c013009e 0x59421e80c702ba 0x1c9477c83691c0e 0x394401d813d0976) (w 0x4c03f854f1cae 0x10840218014801b 0x194c34086c4802b 0x2bfc0384043848a)) (q (w 0x26400a80430d9e 0x2c006804f00ce 0x4c004800105da 0xbe4029400980b6) (w 0x2435e400b8716 0xa62004c04f0002 0x29400e81770a92 0x4ec01485cb00d6)))) (q (q (q (w 0xb414982ed175a 0x3600980010012 0xb0c14b803f0221 0x7600982e904de) (w 0x3e1c75985b102f5 0x224c498801d076a 0x16c45088d70986 0x60c011803504d6)) (q (w 0x3400982930366 0x360048883005a 0x7635e82a50025 0xa600680090002) (w 0x320409881ad02f1 0x20d415f8c8f0c86 0x44c4988a8b0726 0x16c01ac8c511ae))) (q (q (w 0x1af445084d71126 0x754000888310de 0xa400680090c32 0xebc004400d8026) (w 0xa6009800d03f6 0x1a3c378876311ad 0x7ec0e08697086a 0xfe0098e2b071a)) (q (w 0xef401e89e300c9 0x38ac1c682931c72 0xa4006803f0026 0x74004402980b6) (w 0xdfa00ec0010052 0x4c26b8015052e 0x6c759401585be 0x22840208835002a))))))) (q (q (q (q (q (q (w 0x220c055800d0012 0x16c009801d09ae 0x2600080290d7a 0xed2006c32f0025) (w 0x1cc00b8061081e 0x12ec0508e071a36 0x394406585931046 0x7c03f854f1cae)) (q (w 0x2400082ed001a 0xc04422400d8026 0x3c0374015905a 0x24000800d1756) (w 0xe344c183d2801b 0xa4c5f280a10eb6 0x235c00082ed0176 0x104c462400f8026))) (q (q (w 0x38ec34440178026 0x1794378801700d2 0x2f941c687650ec6 0x235c00082ed0526) (w 0x4c00780090146 0x6e02288d6802f 0x8fc355814301a1 0xc43638e070122)) (q (w 0x2314034868b0236 0x179402486f10036 0x164005809900ae 0x3c051801700e6) (w 0x235c004800105da 0x2ac0068883016e 0x2400080150026 0x224c17b80348017)))) (q (q (q (w 0xb413c807310de 0x2400088831142 0x4c0058619001a 0x71416383d8801b) (w 0x4c01c8e1313ba 0x72c3788f92801f 0x27c0078037087e 0x7ac02e80cf0972)) (q (w 0x2c0b085550686 0x220c176800d00d2 0x28c00f8001122a 0x4c00480170176) (w 0x260048001002a 0x1bc404786730139 0x20c5d88ac30cca 0x68c11280d3004e))) (q (q (w 0x24149810f0992 0x2bfc319400b8026 0x3e03a83b4801b 0x3c3bf82350019) (w 0x3894136800b01a6 0x8941d580231762 0x44c00980090526 0x34ec3a2400b80b6)) (q (w 0xeb41ec400d8026 0x57400c836503da 0x381c0b283f300c2 0x394401d84bb1df2) (w 0x4176854f1cae 0x1af4009807f0012 0x34a007c00b0002 0x240018009009a))))) (q (q (q (q (w 0xe00984d7001e 0x1af2007c0890011 0xe00080030016 0x1e2005c08d0025) (w 0x2c059800105da 0x2e00980030012 0x2e00580ab001d 0x4005873b00e5)) (q (w 0x5400980030012 0x17a000c0010006 0x2b0c3a28c1b020e 0x41968b8b076a) (w 0x28c463a40038226 0x41c6f586451f8a 0x44c1da82171116 0x1b6c20680068013))) (q (q (w 0x1d0c1198001065a 0x1c41e840078e8e 0x1ea2005c01306d6 0xcb4462802101ae) (w 0x44c2d4893b0002 0x1d1c00ac86f001f 0x16a450d858d195e 0x3d9446b88a11176)) (q (w 0x2a00bc0130002 0xcb4004801700ce 0x4c26b80011eca 0x95421d82008013) (w 0xb7c082819904fa 0x4c18c836b0aaa 0x4004800b014a 0x902004c01309ae)))) (q (q (q (w 0x16cc2d88c75045e 0x245c583b51d66 0x47b288a1065a 0x204009811309ae) (w 0x4c0008f650156 0x47b280ab0112 0x3aa004c05b0026 0xdac1cf83db125e)) (q (w 0x1a005c0130632 0x228444988bb0b52 0x3d9405b800b0176 0x2e00980090002) (w 0x26e414684251995 0x10340d5864312ba 0x1d140128c1e802f 0x5c46283d10d9e))) (q (q (w 0x4196884510de 0x5e00981130812 0x3acc12080250431 0x1c2d980171716) (w 0x10242068001065a 0x3d9445088930226 0x4005819f0176 0x2ac04080130012)) (q (w 0x1e00980011eca 0xf6403d815706b1 0xecc5b5892f05a2 0xdac0698979074a) (w 0x16a005c0130632 0x4004800b000e 0x2616f811c800f 0x4a005c3170025)))))) (q (q (q (q (q (w 0xdac00940178332 0x6e14a80128033 0x4a00ec2d10025 0x7cc009401f8606) (w 0x8e08981908043 0x4a012cd630025 0xecc009402790c2 0xb67a080128053)) (q (w 0x4a018c3950025 0x274400940358dd6 0xe61678012806f 0x86201dc2690025) (w 0x89c009403d8226 0x4e2158012807f 0x1c9a020c65b029d 0x3b41bd40438036))) (q (q (w 0x103401e40218042 0x41c45088930b62 0x17cc1cd8764807b 0xd40128030808b) (w 0x6c39386590cb6 0xc65c580258002 0xd63a185931179 0x2b0c000801b0019)) (q (w 0x36012800b0062 0x1d1a005c00b00a9 0x22ec060814d001e 0x5c13e8f0a801f) (w 0x41400740178032 0x1c46b882d10de 0x5c005800d1142 0x11a005c0010d9e)))) (q (q (q (w 0x1d1c28c82330952 0x14142cf8001065a 0x34450800b001f 0xe8410d80288017) (w 0x5c6538118802f 0x2c69080258002 0x1d12005c00d1142 0x1d0c2d985b100c6)) (q (w 0x2b0c5c58001065a 0x2e00688a10016 0x3e2cf800f0e85 0x2c014c8a101a6) (w 0x2dac013400b801a 0x1d7a006c01901d6 0x42c10a8e7d0082 0x1b3c189802b004f))) (q (q (w 0x5c012807d0232 0x96000801b0032 0x22ec072814d0029 0x400c882d016e) (w 0x56003874311ae 0x1b3c00a80270209 0x4642c987470e86 0x400d8019002e)) (q (w 0x5600580251142 0x4645d801111ad 0x3ec28583ef0af9 0x26e40ee87470852) (w 0x1f6c01781ab0b4a 0x190c01a8fc5108a 0x35c3ca87f111d2 0x20b4462804513e2))))) (q (q (q (q (w 0x34008854910de 0x5400580070002 0x3c450400d91ae 0x360018015001a) (w 0x2c2c085819b0071 0x3400d8019074a 0x34014800b0002 0x401b80038006)) (q (w 0x195419180208017 0x6c021803f005a 0x140b383e0801b 0x306c3ce80230fe6) (w 0x37c6918645045e 0x160838b8b0192 0x3f432a836f0025 0xb4021809312a6))) (q (q (w 0x2c0008007001a 0xfc612400d8006 0x1d0c2c985991176 0x2e2c00180010036) (w 0xf2006c00d0016 0x3acc1da80050066 0x2284007800b1716 0x160ea8003001a)) (q (w 0x7c3988b6b0039 0x1c0008e3701d6 0xec58d80e8801f 0x2a45ba8e130096) (w 0x270c191800f0cae 0x2412880a3064a 0x1c060803305be 0x3acc1ab80010b26)))) (q (w 0xc006800b076a 0x2c1da8051000a 0x2c0364001801a 0xc00080d3001a) (w 0xc300b6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h50 h52 h56 h58 h59 h61 h64 h96 h105 h107 h114 h120 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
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
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3746,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1003,Z1693,(R u107 Z2414 107)⟩,⟨⟨Z466,Z4085,Z466,Z466⟩,Z1216,Z1881,Z2627⟩,⟨(R u6 Z647 6),Z1395,(R (R Z2062 u72 72) u120 120),(R Z2829 u56 56)⟩,⟨Z845,(R u96 Z1520 96),Z2304,Z3302⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4020,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1053 u69 69),(R (R Z1745 u66 66) u114 114),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u107 Z510 107),(R (R Z4119 u56 56) u120 120),(R u107 Z510 107),(R u107 Z510 107)⟩,(R u121 Z1260 121),(R u6 Z1918 6),(R (R Z2699 u114 114) u120 120)⟩,⟨Z686,Z1417,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨(R (R Z897 u66 66) u114 114),(R u96 Z1562 96),Z2336,Z3375⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4042,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1100 70),(R Z1795 u67 67),Z2488⟩,⟨⟨Z564,Z4146,Z564,Z564⟩,Z1301,Z1952,Z2742⟩,⟨(R u71 Z727 71),Z1460,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3178⟩,⟨Z933,(R u96 Z1614 96),Z2360,Z3441⟩⟩,⟨⟨⟨Z433,Z4062,Z433,Z433⟩,(R u71 Z1144 71),Z1842,(R u50 Z2548 50)⟩,⟨Z612,Z1365,(R u71 Z1999 71),Z2787⟩,⟨(R u96 Z784 96),Z1491,Z2262,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z978,(R u96 Z1638 96),Z2380,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1027 u5 5),Z1704,(R u107 Z2419 107)⟩,⟨⟨(R Z472 u66 66),Z4089,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1226 57),Z1889,(R Z2641 u123 123)⟩,⟨(R Z656 u142 142),Z1405,(R u57 Z2074 57),Z2845⟩,⟨Z856,Z1526,(R (R Z2323 u105 105) u125 125),(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4026,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1063 6),(R (R Z1768 u3 3) u43 43),Z2463⟩,⟨⟨(R Z521 u67 67),Z4132,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1272,(R u6 Z1924 6),Z2713⟩,⟨(R u7 Z697 7),Z1421,Z2161,Z3052⟩,⟨Z905,(R u96 Z1566 96),Z2341,Z3382⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4046,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1110,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z576,Z4157,Z576,Z576⟩,(R Z1317 u122 122),(R u7 Z1967 7),(R Z2750 u125 125)⟩,⟨Z735,Z1468,(R u107 Z2250 107),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z942,(R u96 Z1622 96),Z2365,Z3470⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4069,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1152 71),Z1848,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨Z619,(R Z1373 u123 123),(R u71 Z2004 71),(R (R Z2802 u114 114) u120 120)⟩,⟨(R u1 Z804 1),(R Z1505 u32 32),Z2266,Z3245⟩,⟨Z986,(R u1 Z1647 1),Z2385,Z3611⟩⟩⟩,⟨⟨⟨⟨Z161,Z3824,Z161,Z161⟩,Z1035,(R Z1715 u2 2),Z2424⟩,⟨⟨Z480,Z4108,Z480,Z480⟩,(R u57 Z1235 57),(R Z1900 u69 69),(R Z2646 u123 123)⟩,⟨(R u70 Z668 70),Z1409,Z2117,Z2850⟩,⟨(R Z866 u2 2),Z1546,(R (R Z2328 u105 105) u125 125),Z3320⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4030,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1076 6),Z1775,Z2475⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4137,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1283,(R u70 Z1940 70),(R (R Z2726 u61 61) u181 181)⟩,⟨(R u7 Z704 7),Z1431,(R (R Z2167 u105 105) u122 122),Z3098⟩,⟨(R Z919 u3 3),Z1571,Z2346,Z3388⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4052,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),Z1829,(R u57 Z2505 57)⟩,⟨⟨Z580,Z4161,Z580,Z580⟩,(R Z1321 u122 122),(R u7 Z1976 7),(R u50 Z2758 50)⟩,⟨(R (R Z760 u8 8) u32 32),(R Z1478 u125 125),(R u107 Z2254 107),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z949 u67 67),(R u96 Z1628 96),Z2369,Z3505⟩⟩,⟨⟨⟨Z450,Z4074,Z450,Z450⟩,Z1158,Z1852,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨(R Z628 u69 69),Z1378,(R (R Z2034 u8 8) u56 56),Z2806⟩,⟨(R u65 Z824 65),(R u96 Z1511 96),Z2275,(R (R Z3260 u123 123) u125 125)⟩,⟨Z992,(R u1 Z1655 1),Z2396,Z3651⟩⟩⟩,⟨⟨⟨⟨Z187,Z3868,Z187,Z187⟩,Z1043,Z1730,Z2435⟩,⟨⟨Z503,Z4114,Z503,Z503⟩,(R u121 Z1252 121),(R u6 Z1909 6),Z2693⟩,⟨(R u70 Z676 70),(R u96 Z1413 96),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2856 u120 120)⟩,⟨Z882,Z1552,Z2332,Z3352⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4034,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1091 70),(R u107 Z1783 107),Z2484⟩,⟨⟨Z556,Z4142,Z556,Z556⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1947 70),Z2733⟩,⟨(R u71 Z720 71),(R (R Z1451 u61 61) u157 157),(R u107 Z2205 107),(R (R Z3102 u122 122) u123 123)⟩,⟨Z926,Z1576,Z2356,Z3417⟩⟩,⟨⟨⟨Z421,Z4058,Z421,Z421⟩,(R u7 Z1129 7),Z1835,(R u121 Z2531 121)⟩,⟨⟨(R Z601 u5 5),Z4165,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1991 71),Z2762⟩,⟨Z772,Z1486,(R u107 Z2258 107),(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z973 u52 52) u148 148),(R u96 Z1634 96),Z2376,Z3524⟩⟩,⟨⟨⟨Z457,Z4079,Z457,Z457⟩,(R u96 Z1191 96),(R Z1874 u5 5),Z2621⟩,⟨(R u6 Z635 6),Z1385,Z2042,Z2820⟩,⟨(R u65 Z832 65),Z1516,(R (R Z2299 u61 61) u173 173),(R u96 Z3294 96)⟩,⟨Z998,(R u65 Z1679 65),Z2410,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3749,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1004,(R u50 Z1696 50),(R u107 Z2415 107)⟩,⟨⟨(R Z468 u66 66),(R (R Z4086 u56 56) u120 120),(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1220 57),Z1883,Z2630⟩,⟨(R u6 Z650 6),(R u96 Z1402 96),(R (R Z2063 u72 72) u120 120),(R Z2830 u56 56)⟩,⟨Z847,(R u96 Z1522 96),Z2306,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4021,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1055 u69 69),Z1746,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u107 Z513 107),Z4120,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1261 121),(R u6 Z1920 6),Z2700⟩,⟨(R u7 Z691 7),(R u96 Z1418 96),Z2154,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z898,(R u96 Z1563 96),Z2337,Z3376⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4043,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1102 70),Z1799,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z566,Z4153,Z566,Z566⟩,Z1303,Z1958,Z2745⟩,⟨(R u71 Z729 71),Z1462,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z935,(R u96 Z1617 96),Z2361,Z3443⟩⟩,⟨⟨⟨Z434,Z4063,Z434,Z434⟩,(R u71 Z1146 71),Z1845,(R u50 Z2551 50)⟩,⟨Z613,(R Z1370 u123 123),(R u71 Z2000 71),Z2788⟩,⟨(R Z787 u72 72),Z1499,Z2263,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z980,(R u96 Z1639 96),Z2381,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1028 u5 5),(R u50 Z1705 50),(R u107 Z2420 107)⟩,⟨⟨(R Z473 u66 66),Z4102,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u57 Z1229 57),Z1890,(R Z2642 u123 123)⟩,⟨(R u70 Z661 70),(R u96 Z1406 96),(R u57 Z2081 57),Z2846⟩,⟨(R u50 Z858 50),Z1532,(R (R Z2325 u105 105) u125 125),Z3317⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4027,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1065 6),(R (R Z1772 u3 3) u43 43),Z2469⟩,⟨⟨Z527,Z4134,Z527,Z527⟩,Z1274,(R u6 Z1925 6),(R (R Z2721 u61 61) u181 181)⟩,⟨(R u7 Z700 7),Z1425,(R (R Z2164 u105 105) u122 122),Z3095⟩,⟨Z907,(R u96 Z1567 96),Z2342,Z3384⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4047,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1116 7),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u57 Z2499 57)⟩,⟨⟨Z577,(R (R Z4158 u56 56) u120 120),Z577,Z577⟩,(R Z1318 u122 122),(R u7 Z1968 7),(R Z2751 u125 125)⟩,⟨Z739,Z1471,(R u107 Z2251 107),Z3198⟩,⟨(R Z945 u67 67),(R u96 Z1623 96),Z2366,Z3472⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4071,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1153 71),Z1849,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨Z622,(R Z1374 u123 123),Z2005,(R Z2803 u120 120)⟩,⟨(R u1 Z808 1),(R u96 Z1508 96),Z2267,Z3246⟩,⟨Z987,(R u1 Z1649 1),Z2386,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3825,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1037,Z1720,(R u107 Z2425 107)⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R (R Z4109 u56 56) u120 120),(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u121 Z1246 121),(R Z1901 u69 69),Z2681⟩,⟨(R u70 Z670 70),Z1410,Z2122,(R Z2853 u120 120)⟩,⟨Z872,Z1547,Z2329,Z3321⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4031,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1077 6),(R u107 Z1777 107),Z2477⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4138,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1941 70),Z2727⟩,⟨(R u7 Z706 7),Z1434,(R (R Z2168 u105 105) u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨(R Z923 u3 3),Z1572,Z2348,Z3390⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4054,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1124 7),Z1831,(R u121 Z2525 121)⟩,⟨⟨Z590,(R (R Z4162 u56 56) u120 120),Z590,Z590⟩,Z1322,(R u7 Z1977 7),(R u50 Z2759 50)⟩,⟨(R (R Z763 u8 8) u32 32),(R Z1479 u125 125),(R u107 Z2255 107),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z950 u67 67),(R u96 Z1629 96),Z2371,Z3517⟩⟩,⟨⟨⟨Z451,Z4075,Z451,Z451⟩,Z1163,Z1860,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨(R Z630 u69 69),Z1379,(R (R Z2035 u8 8) u56 56),Z2817⟩,⟨(R u65 Z826 65),Z1512,Z2276,(R (R Z3263 u123 123) u125 125)⟩,⟨Z993,(R u65 Z1670 65),Z2398,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4015,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1045,(R (R Z1742 u66 66) u114 114),Z2437⟩,⟨⟨(R u107 Z504 107),Z4115,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1255 121),(R u6 Z1912 6),(R (R Z2694 u114 114) u120 120)⟩,⟨(R u70 Z677 70),(R u96 Z1414 96),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2857 u120 120)⟩,⟨(R (R Z894 u66 66) u114 114),Z1553,Z2333,Z3353⟩⟩,⟨⟨⟨Z368,Z4037,Z368,Z368⟩,(R u70 Z1093 70),Z1784,Z2485⟩,⟨⟨Z558,(R (R Z4143 u56 56) u120 120),Z558,Z558⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1949 70),Z2736⟩,⟨(R u71 Z721 71),(R (R Z1453 u61 61) u157 157),(R u107 Z2214 107),(R Z3103 u123 123)⟩,⟨Z928,Z1578,Z2357,Z3424⟩⟩,⟨⟨⟨Z424,(R (R Z4059 u56 56) u120 120),Z424,Z424⟩,(R u7 Z1130 7),Z1837,(R u121 Z2532 121)⟩,⟨⟨(R Z602 u5 5),Z4166,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1993 71),(R u50 Z2770 50)⟩,⟨(R u96 Z775 96),Z1487,(R u107 Z2259 107),(R Z3210 u122 122)⟩,⟨(R (R Z975 u52 52) u148 148),(R u96 Z1635 96),Z2377,Z3545⟩⟩,⟨⟨⟨Z459,Z4081,Z459,Z459⟩,(R u96 Z1194 96),(R Z1875 u5 5),Z2623⟩,⟨(R u6 Z641 6),Z1389,Z2048,Z2821⟩,⟨(R u65 Z834 65),Z1517,(R (R Z2300 u61 61) u173 173),Z3296⟩,⟨Z999,(R u65 Z1682 65),Z2411,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1022,Z1698,Z2416⟩,⟨⟨(R Z469 u66 66),Z4087,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1223 57),Z1884,Z2633⟩,⟨(R u6 Z651 6),Z1403,(R u57 Z2070 57),Z2843⟩,⟨(R u50 Z849 50),(R u96 Z1523 96),Z2311,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4023,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1056 u69 69),Z1749,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u107 Z516 107),Z4121,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1263,(R u6 Z1921 6),Z2703⟩,⟨(R u7 Z694 7),(R u96 Z1419 96),Z2156,(R u121 Z2943 121)⟩,⟨Z899,(R u96 Z1564 96),Z2339,Z3378⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z4044 u56 56) u120 120),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1103 70),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z568,(R (R Z4154 u56 56) u120 120),Z568,Z568⟩,Z1309,(R u7 Z1962 7),(R Z2747 u125 125)⟩,⟨(R u71 Z730 71),Z1465,(R (R u107 Z2221 107) u123 123),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z937,(R u96 Z1619 96),Z2362,Z3446⟩⟩,⟨⟨⟨Z437,Z4066,Z437,Z437⟩,(R u71 Z1148 71),Z1846,(R u50 Z2560 50)⟩,⟨Z616,(R Z1371 u123 123),(R u71 Z2002 71),(R (R Z2800 u114 114) u120 120)⟩,⟨(R u1 Z795 1),Z1500,Z2264,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z981,Z1640,Z2382,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,(R u50 Z1707 50),(R u107 Z2421 107)⟩,⟨⟨Z474,Z4104,Z474,Z474⟩,(R u57 Z1232 57),Z1892,(R Z2644 u123 123)⟩,⟨(R u70 Z664 70),(R u96 Z1407 96),(R u57 Z2083 57),Z2847⟩,⟨(R u50 Z860 50),Z1534,(R Z2326 u125 125),Z3318⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4028 u56 56) u120 120),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1067 6),Z1773,Z2471⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4135,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1275,(R u70 Z1935 70),(R (R Z2722 u61 61) u181 181)⟩,⟨(R u7 Z701 7),Z1428,(R Z2165 u105 105),Z3096⟩,⟨Z913,(R u96 Z1569 96),Z2343,Z3385⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4048,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1118 7),Z1826,(R u57 Z2502 57)⟩,⟨⟨Z578,Z4159,Z578,Z578⟩,(R Z1319 u122 122),(R u7 Z1973 7),(R Z2752 u125 125)⟩,⟨Z746,(R Z1476 u125 125),(R u107 Z2252 107),Z3200⟩,⟨(R Z947 u67 67),(R u96 Z1625 96),Z2367,Z3491⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4072,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u71 Z1155 71),Z1850,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨Z625,Z1375,Z2016,(R Z2804 u114 114)⟩,⟨(R Z814 u145 145),(R u96 Z1509 96),Z2268,(R (R Z3258 u123 123) u125 125)⟩,⟨Z989,(R u1 Z1650 1),Z2390,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3854,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1039,Z1721,(R u107 Z2427 107)⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z4111,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R u121 Z1249 121),(R Z1902 u69 69),Z2682⟩,⟨(R u70 Z673 70),Z1411,Z2124,(R Z2854 u120 120)⟩,⟨Z873,Z1549,Z2330,Z3328⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4032,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1086 70),Z1778,Z2482⟩,⟨⟨Z554,Z4139,Z554,Z554⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1944 70),Z2729⟩,⟨(R u71 Z714 71),Z1440,(R Z2169 u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨(R Z924 u3 3),Z1573,Z2351,Z3413⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4055,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1126 7),Z1832,(R u121 Z2528 121)⟩,⟨⟨Z596,(R (R Z4163 u56 56) u120 120),Z596,Z596⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1978 7),(R u50 Z2760 50)⟩,⟨(R u96 Z768 96),(R Z1480 u125 125),(R u107 Z2256 107),(R (R Z3207 u122 122) u125 125)⟩,⟨Z951,(R u96 Z1632 96),Z2372,Z3519⟩⟩,⟨⟨⟨Z453,Z4076,Z453,Z453⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),Z1866,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨(R Z632 u69 69),Z1383,Z2038,Z2818⟩,⟨(R u65 Z828 65),Z1513,Z2283,Z3291⟩,⟨Z995,(R u65 Z1673 65),(R Z2404 u43 43),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4017,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1048,(R (R Z1743 u66 66) u114 114),Z2439⟩,⟨⟨Z506,Z4117,Z506,Z506⟩,(R u121 Z1257 121),(R u6 Z1914 6),(R (R Z2695 u114 114) u120 120)⟩,⟨(R u70 Z679 70),Z1415,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨(R (R Z895 u66 66) u114 114),(R Z1555 u32 32),Z2334,Z3372⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4039,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1095 70),(R u107 Z1786 107),Z2486⟩,⟨⟨Z561,Z4144,Z561,Z561⟩,Z1297,(R u70 Z1950 70),Z2738⟩,⟨(R u71 Z723 71),(R (R Z1454 u61 61) u157 157),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R Z3104 u122 122)⟩,⟨Z929,Z1579,Z2358,Z3425⟩⟩,⟨⟨⟨Z425,Z4060,Z425,Z425⟩,(R u71 Z1139 71),Z1839,(R Z2537 u114 114)⟩,⟨⟨Z609,Z4167,Z609,Z609⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1994 71),(R u50 Z2771 50)⟩,⟨(R u96 Z777 96),Z1488,Z2260,Z3211⟩,⟨(R (R Z976 u52 52) u148 148),(R u96 Z1636 96),Z2378,Z3546⟩⟩,⟨⟨⟨Z460,Z4082,Z460,Z460⟩,(R u96 Z1200 96),Z1879,Z2624⟩,⟨(R u6 Z642 6),Z1390,(R (R Z2060 u72 72) u120 120),Z2823⟩,⟨(R u65 Z835 65),(R u96 Z1518 96),(R (R Z2301 u61 61) u173 173),(R u96 Z3297 96)⟩,⟨Z1001,(R u65 Z1685 65),Z2412,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3756,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1025 u5 5),(R u50 Z1701 50),Z2418⟩,⟨⟨(R Z471 u66 66),Z4088,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u57 Z1225 57),Z1886,Z2639⟩,⟨(R u6 Z653 6),Z1404,(R u57 Z2072 57),Z2844⟩,⟨(R u50 Z854 50),Z1525,Z2317,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4024,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1057,Z1752,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u107 Z519 107),Z4122,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1269,(R u6 Z1923 6),Z2704⟩,⟨(R u7 Z695 7),(R u96 Z1420 96),Z2158,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z900,(R u96 Z1565 96),Z2340,Z3380⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4045,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1105,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z574,Z4156,Z574,Z574⟩,Z1312,(R u7 Z1965 7),(R Z2748 u125 125)⟩,⟨(R u71 Z732 71),Z1466,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z939,(R u96 Z1620 96),Z2363,Z3469⟩⟩,⟨⟨⟨Z440,Z4068,Z440,Z440⟩,(R u71 Z1150 71),Z1847,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨Z618,(R Z1372 u123 123),(R u71 Z2003 71),(R (R Z2801 u114 114) u120 120)⟩,⟨(R u1 Z798 1),(R Z1502 u32 32),Z2265,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z984,(R u1 Z1644 1),Z2384,Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3823,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1034,(R u50 Z1710 50),Z2422⟩,⟨⟨Z477,Z4105,Z477,Z477⟩,(R u57 Z1234 57),Z1895,(R Z2645 u123 123)⟩,⟨(R u70 Z667 70),(R u96 Z1408 96),(R Z2086 u43 43),Z2849⟩,⟨(R u50 Z863 50),Z1545,(R (R Z2327 u105 105) u125 125),Z3319⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4029,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1074 6),(R u107 Z1774 107),Z2473⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R (R Z4136 u56 56) u120 120),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1277,(R u70 Z1938 70),(R (R Z2725 u61 61) u181 181)⟩,⟨(R u7 Z703 7),Z1430,(R (R Z2166 u105 105) u122 122),Z3097⟩,⟨Z916,(R u96 Z1570 96),Z2345,Z3386⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4049,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1120 7),Z1828,(R u57 Z2503 57)⟩,⟨⟨Z579,Z4160,Z579,Z579⟩,(R Z1320 u122 122),(R u7 Z1974 7),Z2753⟩,⟨Z752,(R Z1477 u125 125),(R u107 Z2253 107),Z3204⟩,⟨(R Z948 u67 67),(R u96 Z1626 96),Z2368,Z3501⟩⟩,⟨⟨⟨Z448,(R (R Z4073 u56 56) u120 120),Z448,Z448⟩,(R u71 Z1156 71),Z1851,Z2594⟩,⟨(R Z627 u69 69),Z1377,Z2022,(R (R Z2805 u114 114) u120 120)⟩,⟨(R u65 Z821 65),(R u96 Z1510 96),Z2269,(R (R Z3259 u123 123) u125 125)⟩,⟨Z990,(R u1 Z1653 1),Z2392,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3866,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1041,Z1724,Z2432⟩,⟨⟨Z501,Z4112,Z501,Z501⟩,(R u121 Z1251 121),Z1905,Z2683⟩,⟨(R u70 Z674 70),(R u96 Z1412 96),Z2126,(R Z2855 u120 120)⟩,⟨Z876,Z1550,Z2331,Z3351⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4033,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1089 70),(R u107 Z1780 107),Z2483⟩,⟨⟨Z555,Z4141,Z555,Z555⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1946 70),Z2730⟩,⟨(R u71 Z717 71),(R (R Z1450 u61 61) u157 157),(R u107 Z2201 107),(R (R Z3101 u122 122) u123 123)⟩,⟨Z925,Z1575,Z2353,Z3415⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4057,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1127 7),Z1833,(R u121 Z2529 121)⟩,⟨⟨Z599,(R (R Z4164 u56 56) u120 120),Z599,Z599⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1988 71),Z2761⟩,⟨(R u96 Z771 96),Z1481,(R u107 Z2257 107),(R Z3208 u125 125)⟩,⟨(R Z972 u148 148),(R u96 Z1633 96),Z2374,Z3521⟩⟩,⟨⟨⟨Z454,Z4078,Z454,Z454⟩,Z1190,Z1869,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨Z633,Z1384,Z2039,Z2819⟩,⟨(R u65 Z830 65),Z1514,(R (R Z2297 u61 61) u173 173),Z3293⟩,⟨Z996,(R u65 Z1676 65),(R u107 Z2409 107),Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4018,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1051 u69 69),(R (R Z1744 u66 66) u114 114),Z2450⟩,⟨⟨(R u107 Z507 107),Z4118,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1258 121),(R u6 Z1915 6),(R (R Z2696 u114 114) u120 120)⟩,⟨Z682,Z1416,(R (R Z2142 u58 58) u170 170),(R u57 Z2927 57)⟩,⟨(R (R Z896 u66 66) u114 114),(R u96 Z1561 96),Z2335,Z3373⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4040,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1099 70),(R u107 Z1789 107),Z2487⟩,⟨⟨Z563,Z4145,Z563,Z563⟩,Z1298,(R u70 Z1951 70),Z2739⟩,⟨(R u71 Z726 71),Z1457,(R u107 (R Z2218 u105 105) 107),Z3158⟩,⟨Z931,Z1586,Z2359,Z3427⟩⟩,⟨⟨⟨Z431,Z4061,Z431,Z431⟩,(R u71 Z1142 71),Z1841,(R u50 Z2547 50)⟩,⟨Z610,Z1356,(R u71 Z1997 71),(R Z2777 u56 56)⟩,⟨(R u96 Z781 96),Z1490,Z2261,Z3231⟩,⟨(R (R Z977 u52 52) u148 148),(R u96 Z1637 96),Z2379,Z3550⟩⟩,⟨⟨⟨Z463,Z4084,Z463,Z463⟩,(R (R Z1212 u72 72) u120 120),Z1880,Z2626⟩,⟨(R u6 Z644 6),Z1391,(R (R Z2061 u72 72) u120 120),Z2824⟩,⟨Z840,(R u96 Z1519 96),(R (R Z2302 u61 61) u173 173),(R u96 Z3300 96)⟩,⟨Z1002,(R Z1687 u105 105),(R u107 Z2413 107),Z3703⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
