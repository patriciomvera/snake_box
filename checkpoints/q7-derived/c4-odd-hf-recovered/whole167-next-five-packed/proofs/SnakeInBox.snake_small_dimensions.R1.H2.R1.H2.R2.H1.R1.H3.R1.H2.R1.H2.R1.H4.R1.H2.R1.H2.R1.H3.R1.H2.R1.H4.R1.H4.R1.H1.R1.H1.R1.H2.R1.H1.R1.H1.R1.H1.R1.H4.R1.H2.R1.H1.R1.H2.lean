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
private def s2438096 : Store4 := (node (node (node (node (node (lf 286739) (lf 7315365933) (lf 0x6d833c19a0cb) (lf 0xee07603ac1940aa)) (node (lf 87421443301523) (lf 0x3c01a80c8048014) (lf 46734814781461) (lf 8523726910)) (node (lf 4228128799) (lf 0x5f82ec15609b) (lf 0x6f036c19409a) (lf 3277119)) (node (lf 56628003266595) (lf 15235342531) (lf 0x1c20de06e03601a00a0) (lf 0x7503800d4060))) (node (node (lf 630813) (lf 7449468971) (lf 13758980293) (lf 7449960495)) (node (lf 88520954929301) (lf 0x5f82dc14e097) (lf 14966907031) (lf 3162371)) (node (lf 0x1bc0be050027c134096) (lf 12685058205) (lf 0x7083741aa09d) (lf 3342685)) (node (lf 0xb605702a014e0a2) (lf 0x6a83341920c5) (lf 15504007331) (lf 0xb605702a014e0a2))) (node (node (lf 10134659219) (lf 3288719401) (lf 14027448523) (lf 0x7f83bc1d60af)) (node (lf 0x6d827c13a09b) (lf 66524279021593) (lf 16711884953) (lf 3326221)) (node (lf 2886000675) (lf 12819292319) (lf 0x70837c1b60cf) (lf 0x7002a00c0028)) (node (lf 97318121808009) (lf 13893165251) (lf 0x7783a41ce0e3) (lf 97318121808009))) (node (node (lf 99516071190675) (lf 3959840803) (lf 6510223437) (lf 6577340466)) (node (lf 4093878293) (lf 12416524441) (lf 51133398278171) (lf 3178785)) (node (lf 29140078370853) (lf 17248526521) (lf 1843297) (lf 0x7f02d80fc036)) (node (lf 0x7582b41560a3) (lf 0x7483441920c5) (lf 0x7c03a41cc0c8) (lf 0x7582b41560a3)))) (node (node (node (lf 1597587) (lf 15906218155) (lf 0x6d833c1960c3) (lf 893035)) (node (lf 10671562903) (lf 0xbc05c02d4164094) (lf 46734747664404) (lf 0x8083fc1de0bf)) (node (lf 6375596055) (lf 0xbc05d82c815409a) (lf 53332555816989) (lf 3342661)) (node (lf 0x24c06601700a004e022) (lf 4899512387) (lf 0x2000e106e03601a00a0) (lf 1884262))) (node (node (lf 1679517) (lf 11879702699) (lf 14832771277) (lf 8523735119)) (node (lf 0x6c82e4132097) (lf 0xbe05c02dc14c096) (lf 14497136790) (lf 3227907)) (node (lf 0x1200108078038018) (lf 34638576148511) (lf 0xdd06d035019809c) (lf 3252619)) (node (lf 26940786663461) (lf 0x6a03301900c5) (lf 7315677253) (lf 26940786663461))) (node (node (lf 12013723795) (lf 11879702701) (lf 14966972619) (lf 0xfe07783a81cc0ae)) (node (lf 0x6d82ec13e09b) (lf 0x7c82e416e0b5) (lf 0x7c83641aa0c9) (lf 3260687)) (node (lf 11476967587) (lf 0x5f82ec16e0af) (lf 17114603743) (lf 0x5b02d006c034)) (node (lf 0x1700b00548298148088) (lf 0xe6067032018e0c2) (lf 0x74839c18e0a7) (lf 0x1700b00548298148088))) (node (node (lf 99516339658901) (lf 12148170899) (lf 0x70834419e0c9) (lf 0x8083e41d20d9)) (node (lf 10537361557) (lf 1531963) (lf 0x5e02e016c0a401a) (lf 3227943)) (node (lf 0x24803401600a004a022) (lf 0x10005f02f01600a0) (lf 0x6102f01700a0020) (lf 0x7003200c0048)) (node (lf 0x7582ec15e0ab) (lf 0x748364192089) (lf 1925227) (lf 0x7582ec15e0ab)))) (node (node (node (lf 0x8400a0030009) (lf 15906218149) (lf 0xea06703301960c2) (lf 892973)) (node (lf 12282159251) (lf 1499191) (lf 0x6e835418a095) (lf 0x8003fc1bc0be)) (node (lf 12819112095) (lf 33539064504349) (lf 53332555767837) (lf 3342663)) (node (lf 0x7382a414e0a3) (lf 46734412161093) (lf 811075) (lf 0x7f03a80fc06a))) (node (node (lf 1433759) (lf 11745452199) (lf 0x1d80dc06803341940c4) (lf 69826438324303)) (node (lf 0x1b00b8050026412c088) (lf 31339772813337) (lf 14564368585) (lf 3178761)) (node (lf 15100813471) (lf 69823216672815) (lf 69825498701915) (lf 0x5b026006c018)) (node (lf 0x380148098048008) (lf 0x146027012008e042) (lf 7248560196) (lf 0x380148098048008))) (node (node (lf 29138736029715) (lf 1466419) (lf 16040845519) (lf 7449976913)) (node (lf 0xda05d027813809b) (lf 0x5c82dc152099) (lf 0x708364192099) (lf 3227925)) (node (lf 12013854883) (lf 0x7f82fc17609f) (lf 14967070927) (lf 0x7002d00c0034)) (node (lf 1400875) (lf 43985364615176) (lf 0xee074039c1c40a6) (lf 1400875))) (node (node (lf 0xb404e026012a092) (lf 12550824099) (lf 0x70034419c0c8) (lf 0x8003e41d00d8)) (node (lf 12684894365) (lf 34638576115739) (lf 0x6f83741b60cb) (lf 3244331)) (node (lf 99517413531813) (lf 5033730115) (lf 0x8083841be0dd) (lf 0x7003500c0054)) (node (lf 0xea05d02b81560a2) (lf 0x1d00d80648318188088) (lf 0x6e03601ac09402a) (lf 0xea05d02b81560a2)))) (node (node (node (lf 11275534473) (lf 3288719399) (lf 6241755205) (lf 1957999)) (node (lf 18143619751945) (lf 0x3e01c00dc064016) (lf 0x6c0354188094) (lf 17249067257)) (node (lf 14966579355) (lf 12685107357) (lf 0x7083741b609d) (lf 3293515)) (node (lf 0x5b82bc14e0a3) (lf 0x288054026012008a042) (lf 6913024035) (lf 0x5b82bc14e0a3))) (node (node (lf 1543675923) (lf 16040452263) (lf 7449747535) (lf 0x7f83bc1d60e7)) (node (lf 50031738740763) (lf 66524279136281) (lf 16711950553) (lf 3195149)) (node (lf 0xe00508278138098) (lf 12819325103) (lf 69825364451407) (lf 0x7f02600fc018)) (node (lf 92919941079177) (lf 0x73832418e0c3) (lf 1892455) (lf 92919941079177))) (node (node (lf 46731190542357) (lf 3557187603) (lf 5436465225) (lf 7248412720)) (node (lf 4093878299) (lf 12416622745) (lf 1794139) (lf 3162395)) (node (lf 0x1c40b205502981480a3) (lf 12819341497) (lf 0x7f837c1b609f) (lf 0x5d02d8074036)) (node (lf 0x25406a01d00b805802b) (lf 0x68832418e089) (lf 0x7c83a41ce0c9) (lf 0x25406a01d00b805802b))) (node (node (lf 30238247673875) (lf 29140480991253) (lf 6107586627) (lf 0x10007c83a01b00b8)) (node (lf 14832607389) (lf 0x3e01d80c805401a) (lf 0x6f03701b60ca) (lf 3309873)) (node (lf 98967590600869) (lf 13356277955) (lf 0x8083841ba0d9) (lf 0x7003680c005a)) (node (lf 4094009387) (lf 58829979639883) (lf 0x7783ac1c60cb) (lf 4094009387))))) (node (node (node (node (lf 548899) (lf 11879686315) (lf 0x6d83341960c3) (lf 0xec07583881940aa)) (node (lf 0x5b826412e093) (lf 0x3c01c00d4048014) (lf 51132995510293) (lf 8523595838)) (node (lf 6375612447) (lf 0xbe05e02ec1640aa) (lf 1810525) (lf 3350935)) (node (lf 56628540137507) (lf 15235375299) (lf 0x2000e106f03701b00a0) (lf 0x7c03800f0060))) (node (node (lf 630829) (lf 4228243495) (lf 14832738507) (lf 8523735143)) (node (lf 84122774184073) (lf 0xbe05c02dc1640a6) (lf 14899937478) (lf 3187075)) (node (lf 1318945) (lf 0xbd05d02d015809c) (lf 0xe006e83681a80cc) (lf 3277151)) (node (lf 0xe605702a014e0a2) (lf 0x66032018a0c2) (lf 15772442819) (lf 0xe605702a014e0a2))) (node (node (lf 10403094675) (lf 3288703017) (lf 14966989007) (lf 0x7f83bc1ce0cf)) (node (lf 0x6d82ec13a09b) (lf 12416639157) (lf 0x7083641aa0c9) (lf 3162383)) (node (lf 6644097059) (lf 17114325175) (lf 0x7f83841be0db) (lf 0x7502a00d4028)) (node (lf 0x7482e41520a5) (lf 0x73833c18e0c3) (lf 0x74839c1c60c7) (lf 0x7482e41520a5))) (node (node (lf 0x6a826412a093) (lf 12282405043) (lf 6510223433) (lf 1859763)) (node (lf 6241361941) (lf 16711622825) (lf 52232909905995) (lf 3211553)) (node (lf 3020234789) (lf 0xbe05e02e01600a0) (lf 53332555735073) (lf 0x7302e80cc03a)) (node (lf 0x7582ec15a0ab) (lf 0x7483641920c5) (lf 0x7c03a41cc0a8) (lf 0x7582ec15a0ab)))) (node (node (node (lf 1597603) (lf 11879686309) (lf 0x75833c1960c3) (lf 7315742797)) (node (lf 12282175639) (lf 0xb805a82c8148094) (lf 50583239688212) (lf 0x8083fc1be0bf)) (node (lf 6375858207) (lf 0xbe05d82c815409a) (lf 51133398294605) (lf 3162439)) (node (lf 0x24c06601b00b804e022) (lf 46734412128323) (lf 1859683) (lf 0x7f03980fc066))) (node (node (lf 1679533) (lf 11879702695) (lf 14832738501) (lf 8523735087)) (node (lf 88520954912905) (lf 0xbe05b82c814c096) (lf 0x6f036018c096) (lf 3260675)) (node (lf 0x120030008403c01c) (lf 69823216705591) (lf 0xe006e835019809c) (lf 3187075)) (node (lf 26940786647049) (lf 1630279) (lf 7315677221) (lf 26940786647049))) (node (node (lf 12013756563) (lf 11879702697) (lf 16040714443) (lf 0xef075039819c0ae)) (node (lf 0x6d82ec136093) (lf 12416639145) (lf 0x6c8354192099) (lf 3293455)) (node (lf 12013838499) (lf 0x5f82ec16e09f) (lf 15101321375) (lf 0x5d02d0074034)) (node (lf 0x1d00b80548298148088) (lf 1646665) (lf 0x77839c1c60a7) (lf 0x1d00b80548298148088))) (node (node (lf 0x6a8274132095) (lf 12550856883) (lf 0x70834419a0c9) (lf 0x8083e41d20b9)) (node (lf 12684861595) (lf 34638710399019) (lf 0x5e02e016c09401a) (lf 3309863)) (node (lf 95119098552483) (lf 0x10005f02e01600a0) (lf 53332622835744) (lf 0x7303200cc048)) (node (lf 0x7582ec1560a3) (lf 0x1d00d8068032418c0c4) (lf 61030076801067) (lf 0x7582ec1560a3)))) (node (node (node (lf 0x840120030009) (lf 15906349229) (lf 0xea06d03381980cb) (lf 15906717900)) (node (lf 12282224791) (lf 34638307680295) (lf 0x6e03601aa0c4) (lf 0x10007f83b81bc0be)) (node (lf 14966595743) (lf 0x13c01e80e805801c) (lf 0x2b806002e816809801c) (lf 3162443)) (node (lf 0x5b82bc1520a7) (lf 5167980613) (lf 811043) (lf 2031736))) (node (node (lf 1695903) (lf 12819226795) (lf 1695823) (lf 69826438324271)) (node (lf 0x1b00b80500264128088) (lf 66524279136309) (lf 16711885013) (lf 3211529)) (node (lf 10805813401) (lf 69823216672799) (lf 53332690034719) (lf 0x5d0260074018)) (node (lf 0x3801800a404c008) (lf 0x146033013808e042) (lf 7248560164) (lf 0x3801800a404c008))) (node (node (lf 46730922074131) (lf 3691421747) (lf 0x1dc0de068033c1940c6) (lf 7382859856)) (node (lf 1286173) (lf 0x7c82e416e0a9) (lf 0x7c83841b2099) (lf 3211543)) (node (lf 15235080355) (lf 0x7f82fc16e0af) (lf 17114587355) (lf 0x7502d00d4034)) (node (lf 58827831877675) (lf 0x74832418e0c5) (lf 0xe8073838818c0a6) (lf 58827831877675))) (node (node (lf 0xd404e026012a092) (lf 12550824083) (lf 6107603027) (lf 0x8003e41d00b8)) (node (lf 14832378013) (lf 0x3e01e00ec06402a) (lf 0x6f83741b609b) (lf 3309867)) (node (lf 94569275629730) (lf 5570601027) (lf 0x8083841be0d9) (lf 0x7303500cc054)) (node (lf 1417261) (lf 0x1d00d8068032418c088) (lf 0x6c035818809402a) (lf 1417261)))) (node (node (node (lf 13423018121) (lf 4228259887) (lf 7315497029) (lf 7449960551)) (node (lf 0x3800c8058028008) (lf 0x3801b80c804c016) (lf 0x6e0354188094) (lf 17249067233)) (node (lf 12819095703) (lf 0x5e82ec16a0ad) (lf 0x6e836c1aa0cd) (lf 3342667)) (node (lf 0x7382bc14e0a3) (lf 0x66832418a0c3) (lf 7181459523) (lf 0x7382bc14e0a3))) (node (node (lf 1812111379) (lf 16040583343) (lf 6375989323) (lf 0x7783ac1ce0cf)) (node (lf 50031738707987) (lf 31339638497305) (lf 15101272217) (lf 3244301)) (node (lf 2617548835) (lf 12819325087) (lf 69825364451359) (lf 0x5d02a0074028)) (node (lf 0x7482a414e0a5) (lf 13893181639) (lf 60480052543558) (lf 0x7482a414e0a5))) (node (node (lf 46732801155093) (lf 3959873587) (lf 6510223439) (lf 811091)) (node (lf 2214830101) (lf 16711622837) (lf 52233044189267) (lf 3195163)) (node (lf 1351717) (lf 17248542909) (lf 17114587343) (lf 0x7302d80cc036)) (node (lf 0x5d82bc15a0ab) (lf 0x7483641920c7) (lf 0x7c83a41ce0a9) (lf 0x5d82bc15a0ab))) (node (node (lf 30238650343447) (lf 0x3c01c00d4064024) (lf 6107586579) (lf 2089087)) (node (lf 0x1b80bc0500274134094) (lf 0x5e82ec16609b) (lf 0x6f03701b609a) (lf 3178813)) (node (lf 1368103) (lf 13624713411) (lf 0x8083841ba0d1) (lf 0x7c03680f005a)) (node (lf 3288703013) (lf 58829979607107) (lf 0x75838c1960ab) (lf 3288703013))))) (node (node (node (node (lf 0x810108044012) (lf 11611234469) (lf 0x7583341960c3) (lf 0xee07583881940aa)) (node (lf 10268893331) (lf 99517816152213) (lf 50583239802948) (lf 69826371108926)) (node (lf 2080595991) (lf 0xbe05e02ec16409a) (lf 53332555817045) (lf 3178821)) (node (lf 56628540203047) (lf 0xe206503181880c3) (lf 0x2000e106f03701a00a0) (lf 1835104))) (node (node (lf 0x86013005801c) (lf 7449468967) (lf 15906480331) (lf 7449927759)) (node (lf 0x5c826412e095) (lf 0xbe05c02dc164096) (lf 0x6f036018c096) (lf 3195139)) (node (lf 53328528793625) (lf 1564735) (lf 0xe006e83681a809c) (lf 3318163)) (node (lf 0xe605b02b814e0a2) (lf 0x6a032018a0c2) (lf 15772442787) (lf 0xe605b02b814e0a2))) (node (node (lf 12013707411) (lf 0x13001880b8058028) (lf 16040730831) (lf 0x7f83bc1ce0af)) (node (lf 0x5d827c136093) (lf 0x5c82dc16a0a9) (lf 0x7c83841b20d5) (lf 3211535)) (node (lf 0xc40320150098048023) (lf 17114325167) (lf 0x70837c1b609f) (lf 1376296)) (node (lf 0x7482a414a089) (lf 15503777987) (lf 0x7783a41ce0c7) (lf 0x7482a414a089))) (node (node (lf 0x6a827412a093) (lf 12550840499) (lf 0x2a00600288138098048) (lf 1851570)) (node (lf 6241624093) (lf 16711622809) (lf 52232909905947) (lf 3277089)) (node (lf 3557105701) (lf 0x10005f02f01700b0) (lf 53332622934096) (lf 0x7502e80d403a)) (node (lf 0x5d82bc1560a3) (lf 0x74832418a089) (lf 0x7483981900a8) (lf 0x5d82bc1560a3)))) (node (node (node (lf 13020446866) (lf 12685025453) (lf 0x75836c19e0cb) (lf 7315742765)) (node (lf 0x5b827c12e093) (lf 0xbc05a82c8148094) (lf 0x6e83641aa0c5) (lf 0x8003fc1dc0de)) (node (lf 10805829787) (lf 1548349) (lf 51133398294557) (lf 3211591)) (node (lf 96218610196643) (lf 5167947843) (lf 843875) (lf 0x7c03a80f006a))) (node (node (lf 13691617436) (lf 12819243183) (lf 15906480325) (lf 69826438324327)) (node (lf 0x1b00b8050026412c094) (lf 1515577) (lf 14899789974) (lf 3293443)) (node (lf 10805829785) (lf 69823216705583) (lf 1826911) (lf 3219847)) (node (lf 0x700300148098048008) (lf 56630151028807) (lf 6644342821) (lf 0x700300148098048008))) (node (node (lf 0xb204d0258128093) (lf 11879686313) (lf 14966972615) (lf 0xfe07783a819c0ae)) (node (lf 0xba04f0270136092) (lf 12416639129) (lf 0x7c83641aa099) (lf 3326223)) (node (lf 15235063971) (lf 0x7f82fc1760b7) (lf 0x7f83841be0cf) (lf 0x6a02d00a8034)) (node (lf 0x1d00b805802a414c088) (lf 43985364631620) (lf 0x77839c18e0a7) (lf 0x1d00b805802a414c088))) (node (node (lf 0x6a82d4132095) (lf 12282388643) (lf 0x6883381980c8) (lf 0x8083e41b20b9)) (node (lf 14832345243) (lf 34638710399003) (lf 0x5c02d814809401a) (lf 3162411)) (node (lf 99517145063587) (lf 0x10005e02e01600a0) (lf 53332488618016) (lf 1638472)) (node (lf 0xba05702b01560a2) (lf 0x1b00d00648318188088) (lf 0x6e03601ac0c404a) (lf 0xba05702b01560a2)))) (node (node (node (lf 0x840120050009) (lf 0x1d80bc05802b41540a4) (lf 5167996997) (lf 15906717868)) (node (lf 0xb604f026012e092) (lf 34638307581975) (lf 0xdc06c0354188094) (lf 0x7f83b81bc0be)) (node (lf 10671579287) (lf 12685107381) (lf 0x7083741b60d5) (lf 3195211)) (node (lf 0x7382bc1520a7) (lf 5704851525) (lf 7181492323) (lf 0x7f03e00fc078))) (node (node (lf 1695919) (lf 16040452267) (lf 5436465227) (lf 69826438291535)) (node (lf 1269787) (lf 31339772715033) (lf 14564368537) (lf 3227913)) (node (lf 15100813469) (lf 0x27c03f01d00d805c01e) (lf 69825498701903) (lf 0x7002600c0018)) (node (lf 0x3801800a4048008) (lf 0x67832418e0c3) (lf 6577225764) (lf 0x3801800a4048008))) (node (node (lf 46732801122323) (lf 3959857203) (lf 1712209) (lf 7382859824)) (node (lf 2214830107) (lf 0x7c82e416e099) (lf 0x7c8364192099) (lf 3227927)) (node (lf 12013887651) (lf 0x7f82fc16e09f) (lf 14967070879) (lf 1474612)) (node (lf 0x25403a01700b0056022) (lf 0x64831c18a089) (lf 0xee074039c18c0a6) (lf 0x25403a01700b0056022))) (node (node (lf 0xd405a027012a092) (lf 0x1740b605a02cc144092) (lf 5704933443) (lf 0x8003e41b00b8)) (node (lf 12684861589) (lf 0x3e01e00ec06401a) (lf 0x6e836c19609b) (lf 3178801)) (node (lf 98967322140834) (lf 6644342851) (lf 0x8083841be0d1) (lf 1736788)) (node (lf 3288703019) (lf 0x1d00d80680324188088) (lf 0x6e035818809402a) (lf 3288703019)))) (node (node (node (lf 13423149193) (lf 7449485359) (lf 7315628109) (lf 8523735147)) (node (lf 0x38010006402c008) (lf 0x3e01b80c804c016) (lf 14967054535) (lf 17249018081)) (node (lf 14966579351) (lf 0x5e82ec16a09d) (lf 0x6e836c1aa09d) (lf 3244369)) (node (lf 0x7382dc14e0a3) (lf 0x6a832418a0c3) (lf 15772475619) (lf 0x7382dc14e0a3))) (node (node (lf 1812127763) (lf 0x1dc0be05802bc1540a6) (lf 6375989319) (lf 0x7783ac1ce0af)) (node (lf 0x23403a00f0070036012) (lf 66524279119913) (lf 16711885001) (lf 3260685)) (node (lf 2885984291) (lf 17114325179) (lf 0x2bc06002f816809c01e) (lf 0x6a02a00a8028)) (node (lf 0x7482c41520a7) (lf 0x73833c1920c7) (lf 60480052543526) (lf 0x7482c41520a7))) (node (node (lf 46732801187861) (lf 3691405347) (lf 53331750395977) (lf 811059)) (node (lf 4093911069) (lf 0x5c82d4152099) (lf 52233044189211) (lf 3244315)) (node (lf 2751766563) (lf 17248542905) (lf 17114587295) (lf 0x7502d80d4036)) (node (lf 0x7582bc15a0ab) (lf 0x6c832418e089) (lf 0x74839c1920a9) (lf 0x7582bc15a0ab))) (node (node (lf 0x11600f006002e012) (lf 0x3c01c00d4064014) (lf 0x2a405a02a014c084012) (lf 69826438225983)) (node (lf 1302559) (lf 0x5e82ec15609b) (lf 0xde06e036c19409a) (lf 3277117)) (node (lf 30239321546787) (lf 15235326147) (lf 0x8083841ba0a1) (lf 1785946)) (node (lf 4094042157) (lf 0x29405a0270130096042) (lf 0xee07603ac1c40ca) (lf 4094042157))))) (node (node (node (node (lf 1335443) (lf 12684992683) (lf 0x75836c19a0cb) (lf 1941613)) (node (lf 0x5b827c132097) (lf 0xbc05c02d41640a4) (lf 50583239802900) (lf 0x8083fc1de0df)) (node (lf 6375596059) (lf 0xbe05e02ec15409a) (lf 53332555817037) (lf 3227973)) (node (lf 0x24c03601700a004e022) (lf 1613893) (lf 0x2000e106f03601a00a0) (lf 0x7503980d4066))) (node (node (lf 1417373) (lf 7449600047) (lf 14027432133) (lf 7449927727)) (node (lf 88520954929289) (lf 0xb805b82c814c096) (lf 14899937430) (lf 3219847)) (node (lf 53328528777241) (lf 34638576148527) (lf 0xe006e836819809c) (lf 3285391)) (node (lf 1384489) (lf 0x6a033018a0c2) (lf 0xea073038c1840a2) (lf 1384489))) (node (node (lf 10403111059) (lf 97318524526761) (lf 13893198023) (lf 0xfe07783a81cc0ce)) (node (lf 0x6d827c136093) (lf 0x5c82dc16a099) (lf 0x7083641aa099) (lf 3244303)) (node (lf 11208532131) (lf 17114325151) (lf 15101321423) (lf 0x7f02a00fc028)) (node (lf 0x7482e41620a9) (lf 15503843527) (lf 0x7783a41ce0a7) (lf 0x7482e41620a9))) (node (node (lf 0x6a82d412a093) (lf 12148170915) (lf 0x68833c19a0c9) (lf 2039929)) (node (lf 10805813403) (lf 0x7c82e4152099) (lf 0x5e02e016c0a404a) (lf 3227941)) (node (lf 3557138469) (lf 0x10005f02f01700a0) (lf 53332622934048) (lf 1523770)) (node (lf 0x7582bc1560a3) (lf 0x7483641a20c9) (lf 0x7c03a41900a8) (lf 0x7582bc1560a3)))) (node (node (node (lf 40134926082057) (lf 12684992677) (lf 0x75836c1960c3) (lf 893005)) (node (lf 10671546515) (lf 0xbc05c02d4148094) (lf 0x6e83641aa095) (lf 0x8003fc1dc0be)) (node (lf 10805829783) (lf 33539064504365) (lf 53332555767885) (lf 3227975)) (node (lf 0x5b82a414e0a3) (lf 5704818755) (lf 876643) (lf 1917034))) (node (node (lf 0x87013805c01e) (lf 16040468655) (lf 15906611405) (lf 61030076833871)) (node (lf 0x1b00b804c8258128088) (lf 31339772813353) (lf 15101272277) (lf 3350935)) (node (lf 0x70828413e099) (lf 69823216705567) (lf 53332690034767) (lf 98966247473176)) (node (lf 0x3801800a404c024) (lf 56630151012419) (lf 7315431461) (lf 0x3801800a404c024))) (node (node (lf 1220629) (lf 97318457409704) (lf 16040714439) (lf 0xfe077839819c0ae)) (node (lf 0xda04f0270136092) (lf 16711622839) (lf 0x7c83841b20c9) (lf 3195157)) (node (lf 11476983971) (lf 0x7f82fc1760af) (lf 0x7f83841be09f) (lf 0x6d02d00b4034)) (node (lf 0x1d00b805802a4148088) (lf 43985364631560) (lf 0xee074039c1c40c6) (lf 0x1d00b805802a4148088))) (node (node (lf 0x6a82d413a095) (lf 12282388627) (lf 0x70034419c0cc) (lf 0x7c83a41b20b9)) (node (lf 10805813397) (lf 34638576115755) (lf 0x5e02d814809401a) (lf 3195179)) (node (lf 99517413499043) (lf 4765294659) (lf 0x70837c1ba0d1) (lf 0x6d03500b4054)) (node (lf 0xea05702b01560a2) (lf 0x1d00d00648318188088) (lf 0x6e03601ac0c402a) (lf 0xea05702b01560a2)))) (node (node (node (lf 0x6482a4132089) (lf 3288719403) (lf 7315497035) (lf 15906472108)) (node (lf 1253401) (lf 0x3e01c00dc064026) (lf 0x6e03601aa094) (lf 0x8083fc1f20e1)) (node (lf 12819095707) (lf 12685107373) (lf 0x7083741b60cd) (lf 3244363)) (node (lf 0x7382dc1520a7) (lf 5704884293) (lf 6913024067) (lf 2080894))) (node (node (lf 13825851550) (lf 12819226791) (lf 6376005711) (lf 69826438291503)) (node (lf 50031738724379) (lf 66524279136297) (lf 15101272265) (lf 3178765)) (node (lf 15100813465) (lf 12819325111) (lf 69825498701855) (lf 1245208)) (node (lf 97318121824421) (lf 13490512067) (lf 7248314404) (lf 97318121824421))) (node (node (lf 29139004497941) (lf 3557187619) (lf 53331750412365) (lf 7382630448)) (node (lf 1946378261) (lf 12416622761) (lf 0x1f00e006c8350190098) (lf 3277079)) (node (lf 15235113123) (lf 0x1fc0bf05d02d815c09e) (lf 0x7f837c1b60cf) (lf 0x7f02d00fc034)) (node (lf 0x25406a01700b0056022) (lf 0x7483441920c7) (lf 0xee073838818c0a6) (lf 0x25406a01700b0056022))) (node (node (lf 1237015) (lf 1482805) (lf 5704933395) (lf 0x7c83a01b00b8)) (node (lf 14832345237) (lf 0x3c01d80c805401a) (lf 0x6f836c19609b) (lf 3211569)) (node (lf 98967590576290) (lf 5570617411) (lf 0x8083841be0a1) (lf 0x7f03500fc054)) (node (lf 3020251173) (lf 1663051) (lf 0x7783b41d60cb) (lf 3020251173)))) (node (node (node (lf 368669) (lf 4228243499) (lf 14027432139) (lf 7449960527)) (node (lf 0x380100064028008) (lf 0x5c82dc14e097) (lf 14967054487) (lf 0x8083f81f00e0)) (node (lf 14966841503) (lf 12685058221) (lf 0x7083741aa0cd) (lf 3277139)) (node (lf 0x7382dc15e0a7) (lf 0x6a833418a0c3) (lf 15504007363) (lf 0x7382dc15e0a7))) (node (node (lf 5570224147) (lf 1450033) (lf 7449862223) (lf 0x7f83bc1d60cf)) (node (lf 0x23405a00f0070036012) (lf 66524279119897) (lf 14564270233) (lf 3293453)) (node (lf 3422855203) (lf 12819292335) (lf 15101321435) (lf 0x6d02a00b4028)) (node (lf 0x7482a414e089) (lf 15503794375) (lf 56631426072614) (lf 0x7482a414e089))) (node (node (lf 0x22805400e006002a012) (lf 3691405331) (lf 5436448841) (lf 679987)) (node (lf 6241394717) (lf 0x7c82e416a099) (lf 51133398278219) (lf 3277083)) (node (lf 3557072931) (lf 17248542897) (lf 0x1fc0e006f836819c09e) (lf 1490998)) (node (lf 0x5d82b41560a3) (lf 0x74832418e089) (lf 0x7c83a41920a9) (lf 0x5d82b41560a3))) (node (node (lf 0x11601b007802e012) (lf 0x3801a80c8048014) (lf 1744981) (lf 8523726942)) (node (lf 2214846487) (lf 0x5f82ec16609b) (lf 0x6e036c19409a) (lf 3309885)) (node (lf 56628540153895) (lf 13624729795) (lf 0x2000e106f03701b00d0) (lf 0x7f03680fc05a)) (node (lf 7315267629) (lf 0x29406a0270130096042) (lf 0xee07603ac1c40aa) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa2a3ccc06d0931 0x65c2e9479b82da 0x1e7e04584a88f3b 0x1e861be837b0bf9) (w 0x1b123d1c6c5005d 0x1401786a50e5a 0x1e9e0c181850f4b 0xed43d4c4090709)) (q (w 0x1eae1df84a2876b 0x1e723d6c32b0d01 0xc54182479d8cc6 0x155c27c47af84ca) (w 0x1ada3d9c40d0f63 0x1ed601286a10e56 0x1ee602e87b7800a 0x180a3ddc5a50019))) (q (q (w 0x123dec5a3081e 0x186c2de46a18d42 0x1ae635386b88f7f 0x1b1636287c1804a) (w 0x1f0e320863f006d 0x181410984250059 0x9cc00647c58bfe 0x1ed23e4c2710f8f)) (q (w 0x19923dac00502ce 0xcec18247cb8b3a 0x1f3e06584fa8f9b 0x1f461a8834f006d) (w 0xda3e9c42509fd 0x18242f747d58476 0x7ac30247d78b1e 0x191422780368fb3)))) (q (q (q (w 0x1f5622787d48fb7 0x1c4e389872b0e09 0x129a10bc21703a9 0x164400247dd8966) (w 0x1982353c6a70d4a 0x16342d947df88e6 0x1f8e1ca85b48fc3 0x1f9612982af04fd)) (q (w 0x1f9e13182c9054d 0x1a6c25b85490b0d 0x1fae25884a88fd3 0x1c3a3f6c5950cc1) (w 0xefc2e9470f8e52 0x1fc61df87ea8fdf 0x1ba23f9c2cf0ce9 0x16342da46e98e52))) (q (q (w 0x1fde1d685ba8feb 0x13ea3fcc5530959 0x155425647fb8a2a 0x1ffe2a484a68ffb) (w 0xb0c1524801895e 0x14b4253480384c6 0x201e2988682900b 0x19ca404c33d0f5d)) (q (w 0x94c13f480b8d32 0x203e2968682901b 0x12cc408c2e30ced 0x205612a827e9027) (w 0x19da40bc4b30ce9 0x1a7433848198966 0x19ca40ec4b91037 0x1a6440fc5db05c6))))) (q (q (q (q (w 0x208e1cf84929043 0x1544412c40d0a01 0x20a613582a4904f 0xc1236dc72d0db5) (w 0x10fc340482b84ca 0x1cac36c482d8d06 0x20be1d084928db3 0x129a418c3bf0955)) (q (w 0xb6c33a48338a7e 0x10e621c867e906b 0xda41bc5350ad6 0x18dc3404839846e) (w 0x20f61df85ce9077 0x20a241fc6430d19 0x188c2de4829866e 0x16342df48418b1a))) (q (q (w 0x21162c685ba9087 0xd0c40148478c46 0x212e31a867e9093 0xc2a426c6230cfd) (w 0xb2433b484f8196 0x214e1bc83c890a3 0x140242ac65f0911 0x118c2b548578196)) (q (w 0xbc35786cc90b3 0x99418a82868d5f 0x216e12583628d9b 0x1c0221cc4370871) (w 0xbc19a86c90e4e 0x1c062608676866b 0x19d242ec59d0b9d 0x5ec2e8485f85be)))) (q (q (q (w 0x5ec2eb48618b16 0x21961dd84aa90c7 0x6340e548678a8e 0x21ae12681ce90d3) (w 0x1f8a436c3bf0951 0xd0c348486f8cb6 0xaec007809e90e3 0x21d621583a690e7)) (q (w 0x73243bc2cb0545 0x12404a4879832e 0x51c14f828a90f7 0xdec21083a6853f) (w 0x21fe1ca85b090fb 0x1a82440c05b04f9 0xc9418146a18d46 0x88611081d48d47))) (q (q (w 0x92441c05b090d 0x17742e746b78d6e 0x221e03b84ac910b 0x9f2444c3430d1d) (w 0x105c1fe488b80ae 0x17ca20bc5f50bde 0x8861b885ed0442 0xba2f9c1fb0cb1)) (q (w 0x1cb435245f58d8a 0x1b1630485b08d4b 0xe5c2d8488d8b1e 0x1eda447c58f0c16) (w 0x16fa448c47508ee 0xe4c2d845bf82fe 0x225631685bc9127 0x199244bc4630ca5)))))) (q (q (q (q (q (w 0x163c2d948998b4e 0x227620885009137 0x174a44fc61d0cfd 0x6742eb48a1833a) (w 0x229619286829147 0x9fa453c3950909 0xeac1f648a982ca 0x1fd60b287f49157)) (q (w 0x22b600380090b4d 0x22be2c681830b79 0x17f2458c08b0161 0xb3405848b38b3a) (w 0x5942db48b58116 0x22e62318564916f 0x163445dc17f0b79 0x22fe02d827e917b))) (q (q (w 0x16c2460c4bd0ced 0x130442f48c38c0e 0x23160b287e090bf 0x1262463c8ad0cc9) (w 0xc0a464c04f070e 0x94c13d48cb84d6 0x1f662d287d8919b 0x233e30d85950b75)) (q (w 0x19da468c3bf0bc5 0x1b405948d3859e 0x235e32785fc91ab 0x19922dfc58d0b7d) (w 0x32c44e48d982aa 0xcac34148db8012 0x237e316867e91bb 0x4a2470c5031171)))) (q (q (q (w 0xbc36487270dca 0x1b1e363802e91c7 0x229a472c6091135 0x9a433248e788e6) (w 0x23ae00781b091d3 0x1792476c58d0cc1 0x1f2433248ef85c6 0x23ce192868091e3)) (q (w 0x118c47ac3950799 0x23e6170836291ef 0x12b247dc6390d19 0x23f600483c5012a) (w 0xc2a47fc04b0199 0x11c44e45fb8bf6 0x19c144489d8012 0x240e25887aa9203))) (q (q (w 0x1a42482c69d0b0d 0x5943f249078d32 0x9ac33247e580b6 0x242e30885b29213) (w 0x1a52486c25504f5 0xdec208490f867a 0x1b0e39586c29223 0x244e2c6858f0f0d)) (q (w 0x19c248ac11b0959 0x157434849178966 0x246e25984969233 0x1d6612a82530eb1) (w 0x121248ec3450d1d 0x163443f491f88e6 0xd0404382a49243 0xd841ad82a2810f))))) (q (q (q (q (w 0x22862d088a09247 0xbd2492c19d0555 0xa8a493c25b0656 0x1cac3854929832e) (w 0x184c01586148e17 0xc0c07587c48c27 0x16342de46158616 0x24b620583849257)) (q (w 0x19e2497c3c10945 0x177c46049318bbe 0x43407381389267 0x24de1d58846926b) (w 0x24e633f852d0946 0x128a49dc5530d29 0x14b4251493d876e 0x177c33b493f896e))) (q (q (w 0x250e13283029283 0x19fa4a2c1eb0605 0x14c446f49478a62 0x15de2bb836291bf) (w 0x1a524a4c17b0535 0x18e434a494b8c32 0x253e0a48176929b 0x254610d8219052d)) (q (w 0x1c1a42ec3bf10b9 0x1ae437b47078e52 0x12aa35cc245004a 0x9124a9c0770756) (w 0x2556329865703fe 0xa6a352c6a50009 0x8fc32b4887910e 0x2566260867492af)))) (q (q (q (w 0x1afa4adc65b0b61 0x175a35fc0250e4a 0x14dc341495d8b3a 0xa5a4b0c33312bf) (w 0x1a42113c227044a 0x150c34849638a92 0x1b0e361802e92cb 0x259e0fe81fb04f5)) (q (w 0x12b24b4c0e706cd 0xeac2e9496b889e 0x5c059496d82f6 0x25c60dc83ee92df) (w 0x10342ce863b0bf9 0x25d61e385d692e7 0x2c24bbc46707d9 0x9ac4944979802e))) (q (q (w 0x5b40b881ee92f7 0x2446210891092fb 0x253a0fac1f5042d 0xb340434217840a) (w 0x24961368924810f 0x231a14fc26d053d 0x163c3ef48c78096 0x1aa635480048fbf)) (q (w 0x12355c6ab0009 0x1af401240058d5a 0x1aee35d80248d5b 0xba012c6c10049) (w 0x1b2c01746bd8d92 0x11f638f847c805f 0x1b3a360c72b0dd9 0x1cb437746c98e5a))))))) (q (q (q (q (q (q (w 0x1b3e39687148d97 0x1b4235ac7290d69 0x1ca436a46d18e52 0x1b9e39486e68dab) (w 0x1aaa354c7290d51 0x1c9c35646ab8e4e 0x1af639386bc8d5b 0x12376c7250e31)) (q (w 0x1c9401740058e4a 0x963818024805f 0x1bbe2fe82090c09 0x19da381c40f0709) (w 0x1c6626487158bb2 0x101c27883a30925 0x83c0b9471f881e 0x19c392c28b0512))) (q (q (w 0x17f437786168e4f 0x1cae01480cc8e53 0x179a396c4ff0e52 0x253e2e885d707b6) (w 0x1c9e00382690e4d 0x25fe1bd839f0e51 0x124a4c0c0910549 0x13fa4c1c49901ee)) (q (w 0x5341434985819a 0x173a4c3c2670cca 0xe741f649898b3e 0x26362d186649317) (w 0x16944c7c2670cc9 0x1e2c2df87609323 0x3c1e747618e8e 0x163c2d8499388c6)))) (q (q (q (w 0x265e08c80cc932b 0x1d724ccc61b0bd9 0x22523aec8dd113e 0x1bbc0f648958b2a) (w 0xd4224899b8c0a 0x267e0cd85d6933b 0x6d2089c1130271 0xa224d0c2c1001e)) (q (w 0x17d24d1c06f0642 0x18524d2c46108b6 0x11341f9461583d6 0x157401b49a78886) (w 0x18024d5c55b1353 0x96c14b49ad83ba 0x20dc28785f4935f 0x10d43d249b18ace))) (q (q (w 0x16442c985650076 0x198424384e909ce 0xcbc19687a58a0a 0x35427449b38d06) (w 0x10e435e86e50252 0x11cc28285650ace 0x26d602d88a881ab 0x143c4dbc3970909)) (q (w 0xc3c35086b71373 0x16442c9805d00aa 0x954330827f121a 0x4a435686e49377) (w 0x26fe36a86c6937b 0x19824e0c2e50ce9 0xaf44dd49c384aa 0x1cfc3bd89bb82ca))))) (q (q (q (q (w 0x27162ec86708ef7 0x243401c82bb00bd 0x141c35b830f0502 0x1aea01cc2550a12) (w 0x13344e042818da2 0x271e05d87b68da3 0x272626682d50ce9 0x17d24e5c58f0cc1)) (q (w 0xc442fac32f065a 0x19fc318860b0c1a 0x182c3e046318d06 0x195a305c5b30f46) (w 0xcac14c42418482 0x273e46e875e939b 0x62a4e8c505090d 0x62e0da81b30276))) (q (q (w 0x1f0404e81610071 0xe636485090ac6 0x6ce187816104f5 0x157a2b1c08b0549) (w 0x1fc441e8451023a 0x11742b246c99206 0x11e433049d38a0e 0x129a2cdc59b13ab)) (q (w 0x276625a89d78116 0x23262da88c904fd 0x276e231861d0ca5 0xaf42d986311219) (w 0x273a318c1650b1e 0x12cc4e7c675059e 0xeca4efc79313bb 0x14c43be49e186de)))) (q (q (q (w 0x13a24efc9df13c7 0x125c46485030cb6 0xe24f2c27f009e 0x159c3d186c308ba) (w 0xda409188370ad6 0x1db400789a1047e 0x11fc25a84b10e6e 0xaf412a827b061a)) (q (w 0x1e8c20d87c08073 0xe44f2445d8b6a 0xcbc19682ed0efa 0x95413d8683064a) (w 0x277c4f18165057a 0x1aa201cc7970e8a 0xe43aa42ed88f6 0x11cc4d940398f0a))) (q (q (w 0x95439e873f0a62 0x1cfe28288a68e7b 0x1a8241bc4c11381 0x220a4d0c47508ee) (w 0x68a4d9c50508e6 0xf141e0855f0062 0x3524e0c4a9094e 0x188c3d640d59366)) (q (w 0x1cdc167895893bf 0x14c446e89b30ebe 0x25663ba877d0f26 0x1a0c196832f01a9) (w 0x196c24085b481ab 0x5943bd848184fe 0x1dee15e866704aa 0x26ce39e877501aa)))))) (q (q (q (q (q (w 0xaf40d9c2550365 0x144428787c093cb 0x14c43bd876e8a1f 0xe439e89591366) (w 0x220c41b87388e7b 0x1ce63bb850508e6 0x11cc39c89bb0f29 0x1cf43a387770efe)) (q (w 0x130439a47398072 0x1cf615682bb0cea 0x9fc02d88370e69 0x1d040b2873d04aa) (w 0x1cf630e87ac8e6b 0xe439c87350ee1 0x1dbe28589b68e6b 0x17402a86a10d6e))) (q (q (w 0x279413f85910b26 0x11cc12a81650cc2 0x1de439a8783057a 0xe439c87710e82) (w 0xcb417887a48e6b 0x14c427486830172 0x1d443a7850508e6 0xe439a87570e9a)) (q (w 0x2e64ee87748073 0xaec3af89c90e6d 0x27343af42f1855e 0x19d41788255059e) (w 0x14b425987dd00ee 0x1dd43a287970172 0xbc60b2890c8173 0x18cc3054735861a)))) (q (q (q (w 0x18dc22e460b8b1e 0x11760b2858d118a 0x18ce30784610ca5 0x67c39cc3c50bad) (w 0x103c377860503da 0x1994136826f001a 0x1e3c31187890b3a 0x19fc30c82e90c62)) (q (w 0x18c63c988dd0ebe 0x1d123a0c00f07a1 0x18cc3e046318c62 0x1d36340832d0f46) (w 0x3c1e288630361 0x9b41378737001a 0x1d3e481876d13b2 0x1dc0bd894f094d))) (q (q (w 0x1d3c3af8299052e 0x1e3c3c4859d0cca 0x186433e860b08ba 0x59417883110e9a) (w 0x1e4c15e89e504aa 0x14d429b852d0e8a 0x2e43cb86310eea 0x17413e40398072)) (q (w 0x17fa05cc2550622 0x27120f0c5a503c2 0xe542db42f1897a 0x182e2ce85fe88bb) (w 0x1b0c28784390ac9 0x1f2318c6e10dc6 0x1b8e14c8227137e 0xe2e23a838b0909))))) (q (q (q (q (w 0x1d3623b8055090d 0x1adc287838b0d52 0x1d3e36186c70f46 0x6ba1bac3750cc1) (w 0x12120d7c21d044a 0x15b23a8c39510de 0x1adc287812908c2 0x1b8636187a30dc2)) (q (w 0x1a0c29b8535035e 0x16c0d980b90d02 0x26c20d7c25504fe 0x1222094c6310252) (w 0x18743c64631872a 0x1dde1e380368eaf 0x21123bcc4bf10d9 0x154401b477b8756))) (q (q (w 0x1e0e3bb84ad0eff 0x5123bcc08b0ef1 0x22c3a782a902f6 0x4a43af8535059a) (w 0xcbc195832d05d6 0x25c12a81af064a 0xbae32d81b30172 0x6b424283910025)) (q (w 0x19841b28143047e 0xc9412a830d05d6 0x1d3c195875f059a 0x143c36186b70d62) (w 0x2e409485350f46 0x5940d7832d065e 0x59448681b3012e 0x50e03b88048253)))) (q (q (q (w 0x1d120d6c8370f25 0xaf40d641298252 0x7b2094c7450252 0x16c40a41ad829e) (w 0x1a920d7c1650576 0x1cda175c47508ee 0x1d143cb8129035e 0x1a9a01cc7850072)) (q (w 0xe2c35241298b26 0xe2e02c80530d6e 0x143c1c582eb090d 0x1f8a1c5c6c30f46) (w 0x187434046a78b1a 0xe601c87548f1b 0x75a3cac4c113ad 0xc23e45eb8bd6))) (q (q (w 0xa0402f447d8002 0x41401e80be80bf 0x9bc4e0800c817f 0x22c15482a504da) (w 0xa062968794820b 0x1e8a3d2c25b1399 0x902402c32f065a 0x2fc49342418c56)) (q (w 0x1e0c1e287fc902b 0x2494137819f001a 0x1e0e04582a50552 0x21b612a83111115) (w 0x143a437c1d705f1 0x1c8c29e48838366 0x27841e8453d8d7a 0x2552391c00f079e)))))))) (q (q (q (q (q (q (q (w 0x10c038488b88c6 0x66415148c581d2 0x253e0cf85d6921b 0x13fa082c4b50209) (w 0x1a7c01c49558232 0x256605b84e88073 0x21cc04e805100fd 0x1694332407f801e)) (q (w 0x25624d9c26d1363 0x9bc33249598a12 0x26ee22d83fe936f 0x1d7a082c3250209) (w 0x255427c49bf859e 0x34207872d12ab 0x1674332826f04da 0x227c311878f0f12))) (q (q (w 0x1cb633f86190ebe 0x9bc136840f0019 0x1e242ce86650dde 0xb444f86230f1e) (w 0x1cb428d851d0ebe 0x13ea396c67f0c32 0xe8a4e0c91b118a 0x12644e6c37907a6)) (q (w 0x270428d851d00e2 0x1f7425186770122 0x25c4df875f0966 0xcac174872d0a5a) (w 0x1d7c3ca87369383 0xba44e0872d0a5a 0x1db2396c0390656 0x188c3c489031326)))) (q (q (q (w 0x14b425186810756 0xbe23cac4b30d06 0x164c09481d70076 0x1b2c0b288c904fe) (w 0x6cc315861d0f46 0x1cdc4ec875f055e 0x14b429b84b30f2a 0x9543418681105a)) (q (w 0x1e5638583b08d97 0x1b2e01c872d0d95 0xaec43681b30f81 0x1c643b689d30e5b) (w 0x18a431188050f12 0x2374341867f137e 0x4143af47198a62 0xb9429888dd0d06))) (q (q (w 0x1b2c3be87190e6e 0x220c45c41058072 0xaec33f8629100a 0x1c5626a87148d97) (w 0xdc137808d0549 0xef40ce819f001a 0x17642e785d10772 0x1b2c3c18736811b)) (q (w 0x1e242ce808d0eda 0x26fc30c86230f1e 0x19fc44f83250ebe 0x1b82046c68311ba) (w 0x1eb431581b30172 0x1cdc140875f055e 0x23429b8535035e 0x6be1728714811b))))) (q (q (q (q (w 0x2343be853101a9 0x1d1401c81050eea 0x1cb43d140398f0a 0x3562588492811b) (w 0x416230841b0ca5 0xe8a01cc0390f2d 0x1b2e1bd82818842 0xe43aa46e18926)) (q (w 0x1c663bd84a28073 0x2432121c2430cb1 0x18ac340477b84da 0x16cc02881288f07) (w 0x220e0b2860f04fe 0x1cb615e82550e5a 0x62c11f873506c5 0x1cdc0098137059a))) (q (q (w 0x1b1c35a86e90e5a 0xaf43118629100a 0xc941e587930ebe 0x19fc196832b065e) (w 0x12dc3d5418b8d06 0x17d239ac52d0e5b 0x211a3d5c8051106 0x1cd43c487ab087a)) (q (w 0x279415e825510da 0x1cdc26889d68e6b 0x14b4195875f0e6a 0x240c4da87748e6b) (w 0x1eae15e852d04aa 0x5ec04589af0ebd 0x13441df85d70956 0x1e242ce87ab0e6e)))) (q (q (q (w 0x186430e86230f1e 0x1e4c15e87350d02 0x62e01c818b0a5a 0xaf4436812b00fd) (w 0xb3425d88b080ff 0x1fc39b8735826e 0x18a435e86d70dca 0x19fc197832d0ebe)) (q (w 0x742b0868311ba 0x1d0203fc76d0f26 0x17d422f86530836 0x10f41e7441b8cfa) (w 0x40c04644398872 0x1dc1e7809d08be 0x12bc25184a70756 0x4aa046c00f0a5a))) (q (q (w 0x21cc08186bd0dca 0x18ac046877500b6 0x21b421c841b0d02 0xaf40d98561001e) (w 0x1bcc01e886e811b 0x89430e802f0dc6 0x1eb40be882d0212 0x1d7c1958299135e)) (q (w 0x1cdc09b84bb116a 0xaf40d9807f011a 0x7412a87930eda 0xe44285848480ff) (w 0xe40c5807e811b 0xe5c30788b680ff 0x2dc28587b68257 0x2ee27784e70176)))))) (q (q (q (q (q (w 0x1e0a0bec3951119 0x1fc3a2418b865a 0x227c311878680ff 0x59447241b38cfe) (w 0x12e434e89ce844b 0x125a1c8c07f0072 0x147c4e6441b8a2a 0x128c21cc91b0932)) (q (w 0x9fc027805b0eea 0x20dc33a8737055a 0x1a742968255103a 0xe41c884b902ca) (w 0x93a03fc74500fe 0x1a743f9420d841a 0x142e34e88368723 0xe422fac69d0da1))) (q (q (w 0x7dc0eb46d78972 0x4dc1b346e5827a 0x1e1e02080708e83 0x19fa3d5c47309d1) (w 0x11cc3f648058a72 0x207626287f28fdb 0x21be254844d10a5 0x266a439c1370165)) (q (w 0x16543df48838cc6 0x65c16981ca8f7f 0xa64111829a9163 0x243608587a2916b) (w 0x266e2cf85a10019 0x1a524dac1150129 0x124a4dfc55b0c86 0x1bdc12249c1895e)))) (q (q (q (w 0x273e1b783b08def 0x274e2c982570cc1 0xe623dac15f0f69 0xd3418149dd882a) (w 0x279632e827a93c3 0x4342c049e78b66 0xc14103830a93d3 0x27ae0368288840f)) (q (w 0x13fa4f6c1671135 0x18ec44149ef8892 0xe5c1c787b693e3 0x241e19e890693e7) (w 0x1602439c4d310e5 0x12224fac5850cd2 0x164c35049f78cb6 0x1a7441a49f98b22))) (q (q (w 0x16ca4fec4b913f7 0x12ec05949ff82ca 0x280e0b2889a9403 0x122a093c1270ad9) (w 0x9fa502c27f0b5e 0xd1c48c44838906 0x281e0f485fe9233 0x282619882270d01)) (q (w 0x282e0c9833f0551 0x25924f7c9ef09f5 0x19fa506c33d0d36 0x129a507c6290a6a) (w 0x254432b4a11897e 0x257e197895e9427 0xc0a50ac22f049d 0x153c3484a17862a))))) (q (q (q (q (w 0x199250cc3470d36 0xdc41fe4a1b8b16 0xa2c1ac828c87fb 0xc4c35686fc86b3) (w 0xc9405a83048d5b 0x13a6298868309d2 0xa6237ec4b10929 0x2876199807b80f6)) (q (w 0x1a0a50fc03b0179 0x288619982990212 0x1f5a511c1a10bad 0x20b429e4a258c3a) (w 0x176c33b4a278d06 0x7a41a7830a9453 0x28b637481889457 0xc2a517c43d0b75))) (q (q (w 0x6542ea4a3183d2 0x28d61a783029467 0x121251bc4630cad 0x27dc43f4a39871e) (w 0x11dc33049f7872a 0x68a51ec25f1477 0xd3434a4a3f846e 0xb3404588289483)) (q (w 0x40408186829487 0x18fc2ab86948207 0x13e422885fc948b 0x22c62ed88b0948f) (w 0xe261c485910b69 0x1f8a524c62d0d01 0x292e0b288a90cba 0xaaa526c69f06cd)))) (q (q (q (w 0x14ec3414a4f8126 0x294e2aa84a694a3 0x281e2ce863d140d 0x292a40ec69d1039) (w 0x133c4e24a5580b6 0x295e16582a8938b 0x29660af825704fd 0x25ee165833712f5)) (q (w 0x1ede0b1815d0f6d 0x1ed61cb838f0f69 0x175a52dc1410311 0x243252ec59d0c72) (w 0xacc4664437886e 0x24360798138919b 0x22e252fc0eb0199 0x132c0384a618a5a))) (q (q (w 0x299621683a294c7 0x299e07c80ed060d 0x1eb414b861910c5 0x16ac4f248638656) (w 0x220c212861694d3 0x2472441c26704ca 0xd1c3484a6b8c8a 0x29be0ca85d094db)) (q (w 0x332130c2610cc1 0x11e41764a7181ce 0x10bc07c802c85db 0x29d6259849294e7) (w 0x29de13c85ab0cc1 0xb210dc21b0f05 0x180a3c1c31b063a 0x28fc1524a7983d6))))))) (q (q (q (q (q (q (w 0x1e841404a3f854e 0x29ee30485ec8503 0x39c0b981b706c5 0xa8c1818305029e) (w 0x9c19b82c3051e 0x6dc07487ae836f 0x1b424b41b7866e 0x29fe132866494fb)) (q (w 0xe8a540c37d14c9 0x32c27f4a8386fa 0x2a1e1be83a6950b 0x512544c0910959) (w 0x29dc2da41d983b2 0x32c1844a778b62 0x2a361c083c89517 0x2742547c3610391))) (q (q (w 0x16c42a49d188e6 0x13e242ac2bf1102 0xb2c4944881881e 0x18ac19886809523) (w 0x2a5616a86769527 0x1ada54bc37f0791 0x256c2424a998c22 0x2a6e2c685b092b7)) (q (w 0x24aa54ec15b0b65 0x2a7e31b86810446 0x21da550c6990ce1 0x18243294aa38686) (w 0x164c09d85b2954b 0x2aa637a8244954f 0xfd2555c2530535 0x2c1d34aad874e)))) (q (q (q (w 0x2ac60c782a2955f 0xa3a559c1eb0bfd 0x2ad60ad848b009e 0x5ca1d7c3af0b75) (w 0xd0c15141498292 0x11740d583d0956f 0x2ae616b82868357 0xa9a55dc00700e1)) (q (w 0x2af6131808b058e 0xa8a55fc32b135d 0xb0c55b48f391e6 0x2b0612d829a956f) (w 0x2a5a4dac0471369 0x8c40d64a97888e 0x278613589e0835b 0x282a1b8c37113b9))) (q (q (w 0x169453c49dd8596 0x267e2d0899e9417 0x29ea4cec4511339 0xdf44bf4a798b1e) (w 0x29ee13b807e92ff 0x2ea03fc67b00fd 0xa429240bb88e6 0xd432445238a46)) (q (w 0x3a401645258c8e 0x192613789808c8f 0x29ea4c0c60d13d9 0x69c03f467b8cf6) (w 0x218e12d886280ff 0xda4f6c093094d 0x5c0e74a7b8472 0x2b1608d87d49587))))) (q (q (q (q (w 0xfc41f98427074d 0x2b2609b8586958f 0xda565c23b0c95 0x8ec31f8acd868e) (w 0x1a3a567c6910d1a 0x18fc3464ad18c82 0x247256ac55b15a7 0xd4c568491d8c82)) (q (w 0x2b5e0c982a295a3 0x13e4076842b0a55 0x11ba56cc87d0a02 0x14aa56dc441083e) (w 0x140427c80ed0852 0x57c3dc4add95b6 0xf642184adf88ea 0x23dc3b543d587aa))) (q (q (w 0x1a44562868c87b3 0x23de02380cc8ed7 0x14aa570c6990ed5 0x3b40664ae3804e) (w 0x1042572c50109f2 0x96c3a44ae78846 0xd1401b474b8e96 0x2bae25c84a295d3)) (q (w 0x21da576c1910395 0x11c53848778326 0x96c14e4a71822a 0x46c026429d8656) (w 0x2bc6047800c95df 0x2972574c34715d1 0x41c50f4af38756 0xf32083c4ed09ce)))) (q (q (q (w 0x1d221c9c45f0726 0xeec25144e78572 0x23de08a88f68e93 0xaaa50fc6450d29) (w 0x17743f74af58122 0x2bde2ed85d08fdf 0x7b257cc0f70511 0x17f430085a50466)) (q (w 0x17f411a81ec95f7 0x146c27f4afd8c06 0x147c290802c95ff 0x1ffe25c87fe8a43) (w 0x252580c2390341 0x3b447b4b038082 0x14043fc84f9160b 0x1742584c44b160f))) (q (q (w 0x2b1615385d3158a 0x128c25684bf0129 0x84c108828e9617 0x161c214846c961b) (w 0x3cc24b45878b06 0x12d424c4b0f80da 0x147428d802c9623 0x2c561de85d49627)) (q (w 0x59c3f0820104f5 0x11d423b87a6962f 0x2c6619e830288ef 0xc6618c83170059) (w 0x20120f3c1e7006d 0x5b414348058c52 0x2c7625984a29637 0x13e406184070059)))))) (q (q (q (q (q (w 0x10b40164b1f89f6 0x2c8648d8a7501ea 0x2c8e190831f0059 0x158c04388671071) (w 0x13441318abd0116 0x219e0cb82a6810f 0xb2592c0690511 0xd941b3824d01e6)) (q (w 0x8ac12740f385c6 0x1a40b9828e964f 0x2cae4d584ac9653 0x190c596c645006d) (w 0x131c2908496965f 0x2cce105824e9663 0x1602475c2c111d5 0x2cd601480ef08da))) (q (q (w 0x12b259bc63f0d29 0x2cee0cf8b398eee 0x168401b864312e9 0xb144944b3d833a) (w 0x103c57e492984c6 0x1b9e37386ba967f 0x2d0631e863b006d 0xda5a1c99b0bad)) (q (w 0x2d1e1a08b45867e 0x240c25884431315 0x2d265628a909317 0x2d2e3f880911335) (w 0x219a5a6c3370609 0xcfc3bb4b4f8596 0x29ec2e94b518682 0x293e1aa8a4e96a7)))) (q (q (q (w 0x266c5aac7390019 0x2d5e5278af5165e 0x325acc093165d 0x190c58a4b5b878a) (w 0xdc1e08b2a962b 0x2d7612581c89657 0x124a5afc5dd1629 0xee43ce45718ae2)) (q (w 0x15cc2b84b618bba 0x26ac0c982a88ae3 0x15ce04589d905a2 0x1c624c898300e1) (w 0x325b1c4b10e91 0xa842eb4b6584da 0x1ddc006859f1656 0xd4c1aa8689167a))) (q (q (w 0x24945ad84ac9657 0x2cae595869516b2 0x9bc34a85cd15e9 0xd543bb4b3d9512) (w 0x2cf65448b3d06a6 0x2cae59e8b2b10e1 0x2cac2ad855d1659 0x67c57a48899112)) (q (w 0x267a596c26f006e 0x67c1558b570942 0x198c1368b54967b 0x156c596819f167a) (w 0x1a2c34389a90aba 0x1a2e595855b1112 0x222639b89930f09 0x26ac48149938e8a))))) (q (q (q (q (w 0x2cae11b81a09353 0x2c4205bc0b7138d 0x1acc00849c780da 0x2cb60b8828e8d67) (w 0x2d6a59ec4b514f9 0x20f25aac26904ce 0x12b25acc59d0c72 0x10ac5914b67811e)) (q (w 0x2bb60b68aec96d3 0x2c960168b231649 0x2dae4f7891109fd 0x1d342458adf0909) (w 0xcfc1b54adf8fc6 0x151c01b4b6d8496 0x2725b8c54b16df 0x27609285670212))) (q (q (w 0x42619383290f45 0xca6014802b0645 0x2dce08d81150615 0x16d25bac88d0f1d) (w 0x23943c74b778b1e 0x2dee2d0866496f3 0x2df61c38a0b16e9 0xe8c5bfc3e30945)) (q (w 0x111c27b800b0802 0x1e225bec9ef16fa 0x2e063cb878f112a 0x1e243a287f50ea9) (w 0x2e0e16c89ea8feb 0x128a5c2c6830f2d 0xa1a5c3c3e307a6 0x2e2e5918b898586)))) (q (q (q (w 0x186c5c6c5951175 0x2e462ca85bc971f 0x2bc05880ef00e9 0x175c0a8866480eb) (w 0xa406689ee9727 0x2df400580070746 0xe43b34b7d8066 0x2e5e07480cc972b)) (q (w 0xf8c1e985510945 0x45c27e4b7d96fa 0x1c4c24b99823e 0xe9c43e8b990052) (w 0x8cc2ff4b9b8016 0xce401b4b9d8476 0x13f627e80c9173f 0x2e7a5d0c6090f1d))) (q (q (w 0x2df443e84fd023e 0xd4401b44fd9736 0x5660f281589737 0x2daa5d1c5a51739) (w 0x1c1d18029019a 0x2daa5d2c0310016 0xf8c0038497172e 0x2e8c27e8031174a)) (q (w 0x47c08b84fa89fb 0x2e8c27e80369747 0x2e8c5cf44fd96fa 0xe9227ec4fd16fa) (w 0xea25bec3d306f2 0x1caa5d2c3e1084e 0x1cae1d283a90012 0x2d0a362c6c50f1d))))))))) (q (q (q (q (q (q (q (q (w 0x2e5a5d3c4a9008e 0xe1c5ba4b978086 0x2eae16187249753 0x288a5d6c88d0ec9) (w 0xf8c24b4a238bb6 0x1e3c3168788975f 0xa2e131828a8c5b 0x1db25d8c37b0019)) (q (w 0x1fc3aa49939326 0x1d9c3cb8bb38e8a 0x2ece5d98766976b 0x12b425184c11369) (w 0xdc2248a84976f 0x1f3c5d884f88893 0x8ec4d68afa9773 0x2a1c0158afa9777))) (q (q (w 0xdc27c899d08a2 0x2ef643e8b991776 0xf4c24b80410fd5 0x1e84140800d07c6) (w 0x2ea45de823b1776 0x2e5c5d7428189fa 0x2efe27c84fb0d96 0x2efc1408ba30efd)) (q (w 0x13f45d48bbd1746 0x8ec3d0800c8503 0x180418084fe977b 0x2f0e2ec864e9783) (w 0x2f045e2c451006d 0x2a1427c8bbd1783 0x2ea427e887d1732 0x1f3c0064b998502)))) (q (q (q (w 0x2ea427e8bbd9102 0xce41404bc78502 0x2e8c3658bc09793 0x2f041ce800c9783) (w 0x2f242248ba909fa 0x2e645d18281178e 0x13f63c1828c8503 0x1e0e07681170199)) (q (w 0x2e665d089130b61 0x24442804bc18bb2 0x14025e3c033022e 0xd5a5e4c4ab11ee) (w 0x12342514bcb806a 0x2f3e5918288979b 0x1b2c28e848d1791 0x27345bf842b0752))) (q (q (w 0xda5e8c2810856 0x47c27885511776 0x2eee5d4828117a2 0x2eaa5e8c9910019) (w 0x9a41ac4bab84c6 0x2f4e163828a86b3 0x2e2a564c69b1591 0x8ec3464b8b84c6)) (q (w 0x2f5e162828a97ab 0x325e5c0331795 0x2f6e1338bd984d2 0x20e401b823b0bad) (w 0xb25eec11f0aa2 0x26445ec4bdf8a32 0x1a6441a4bd98cca 0x17f4228864e97c3))))) (q (q (q (q (w 0x10343274be389e2 0x2e740f185ff0c06 0x2f9e43a828097cb 0x128a27ec26509f9) (w 0xcf45dd4be98aa6 0x2fa43ea868c97d7 0x9c40ba4bed8aa6 0x2fc6138800c97df)) (q (w 0x240a5e3c11f178d 0x10ac1d185e30efe 0xa045f3833b0672 0x2a2c0064bf39776) (w 0x78c5f285a50cc6 0x177458983171732 0x2fcc5dd83870746 0xa045f38beb0856))) (q (q (w 0x2fae0f1860297cf 0x114a5eecbdd0945 0x149419c80370aa2 0x2eec5e38bdd17d2) (w 0x2f9c1be837906f6 0x10ac1d483e3174a 0x47c5e24bf38502 0x1e841808501178b)) (q (w 0xdf41bd8603173a 0xe745ee85e0973b 0xde41408bf3091a 0x2eec5f38b9d06fa) (w 0x8cc116821497bb 0x2fbe1328bee97cf 0x2f741c38bc10745 0x2c725f9c2810856)))) (q (q (q (w 0x215c006477f8efe 0x180411d8bc308a2 0x215c2788b1c90af 0x78c19e8be50b4a) (w 0xe9c1d18b130bb2 0x10ac5ee8bbb139a 0xea242bcbf30502 0xa0421583871782)) (q (w 0x2eec42b8b9d17ba 0xa0419c877e8503 0x2e745e3837917ba 0x2442140cbbb10ae) (w 0x215e27c8bbf0066 0x1d525cec51510e9 0x10ac27c4bbb82ca 0x20ca5e0c6cb0746))) (q (q (w 0xcac3af4bc3895e 0x1e5c5c28bc78ece 0xa447b84a8970b 0x21d41d3887d09fe) (w 0x2f9608c8b9697bb 0x323a5c7590e95 0x2f9427f41e183c2 0x2443dd475989f2)) (q (w 0xb23ddc4a90cca 0x78606080c703c2 0x2fce2d281e70bfd 0x12a45fac0410019) (w 0x125c2ac8b9697ef 0x2fa25fcc85716d6 0x24425fdc3d307c6 0x2f9424b4bfd8896)))))) (q (q (q (q (q (w 0x128a42bc85716d6 0x5c41434be58a7e 0x1a545fe84f897ff 0x19140ca85d69803) (w 0x25540f38afc9807 0xe9c43e802b0c06 0x79e2ce897310ea 0x17fc2eb81dd0359)) (q (w 0x128c2aa80371682 0xf8c1e9859d12e6 0x21d65d485e70bc6 0x2bfc31e8119006d) (w 0x1b2c1d18bc10bfa 0x17744b9859d03ce 0x79c5fd85e083cf 0x2d92602cba910ea))) (q (q (w 0x2a3c10a4b6584de 0x9340aa816b02a2 0x2a3e063800c82d7 0x345f9822f06d1) (w 0xc432781e0980f 0x79c5c385e083c3 0x32604cba910ea 0xd40f64bf397e6)) (q (w 0x301c01b4c0b8c02 0x30362d28bf6980f 0x3d403280ef180d 0x19fc3cb4065805a) (w 0x7742ff80ef8c32 0xdc0328c0d0a5a 0x3bc4d640658aa2 0x19424b8b1309e2)))) (q (q (q (w 0x2f741d0852d0502 0x154401b83e307a6 0x3be099896e80cb 0x188c3b188dd0eb5) (w 0x301434f806483bb 0x21d40f385e11812 0x19660485551752 0x79e15982bf0e61)) (q (w 0x2e7427c8bbf10f9 0x8d4301473180ca 0x14fc398475b8bfa 0xf844f4473180ca) (w 0x15145e084fb07c6 0x1960328b9d0e62 0x1cc601b899f0019 0x21d624480e30909))) (q (q (w 0x18440b4c6e702d1 0x24d2373c5b50b62 0x26b61b2836905c2 0x75a4b4c0eb12d1) (w 0xbde17b82f5043e 0x7fe32b81ff0ca5 0x13ec27f85571221 0x7842aa84fa93d3)) (q (w 0x92410a41e18066 0x291e2068a46980b 0x71e52681c706d1 0x12b20eec1dd0cfd) (w 0x11c0064c07822a 0x4d447b84fa9813 0xf8c29f85810956 0x1d9209ac3e107a6))))) (q (q (q (q (w 0x2ae23aec75d113e 0x11341e447659646 0x303629f84f89573 0x23fa4b2c69712c9) (w 0x4e2607c4ff12aa 0x28541b2836905ca 0x1a4434783290ab2 0xf8c2ef8699106a)) (q (w 0xe9c1d280290056 0xca6140806512ca 0xa2c332814d0e49 0x1a3a0a6c2630592) (w 0x231c320828b8cd2 0x1d644cb8037092e 0x10ac57f85590aae 0x1b2c1d18bc10052))) (q (q (w 0xa04032832917f6 0x125c2e0828a8653 0x10ac60787590cca 0x1b2c1d183a50052) (w 0x19414083290bb2 0x1d6c52388d68517 0x24440198b968653 0x1d7a2e0c75916d6)) (q (w 0x20d63b3878913be 0xe941f18b7d17b9 0x20d641a879691af 0x19446b828b103a) (w 0x2f76365875896fb 0x2f725fdc19f0545 0x131420d8b7d0bb2 0x2df603288d7173a)))) (q (q (q (w 0x125c1e9899117ed 0x125c2e088d707c6 0x321e9c3e311ae 0x1244589828f02de) (w 0xb6c591872707a6 0x235c1d080650bbe 0xa2c03285df172a 0x1d6424b428b96fa)) (q (w 0x1b2c1d1842b0966 0x19603288d70516 0xa2e2fe875b0c9d 0x15fa0acc159006d) (w 0x21f460643d38d36 0x99418a8b828eb3 0x2df626289fa91af 0x1e5a5eec1eb0615))) (q (q (w 0x280c3c74bf78c3a 0x1d12501c7450eaa 0x6ec11e4bbb9776 0x5640cd80369823) (w 0x175a0acc2710b42 0x1992609c44d08a2 0x199260ac5a104e2 0x30660068c1784e6)) (q (w 0xc2a542ca850019 0xc0a60dc0370192 0x2c7c0f1831717e2 0x2ea403282810f9e) (w 0x307e08e804c983b 0x180a5eec27117b9 0x112217ec4ff05fa 0xb407a800d183e))))))) (q (q (q (q (q (q (w 0x1f1c18581e303d2 0x112617e84f717ba 0x17ea4a2c2711289 0x2f722fdc66309ee) (w 0xc12505ca0b09ee 0x307450584f70f8e 0x2a145d4828100ca 0x1945d48c1d1416)) (q (w 0x17ec5424c1f8502 0xbf42108448950b 0x30745058c1f150a 0xbf65d480650502) (w 0x1e5a0abc1570cc9 0x1d6c01b44218366 0x304a224c955148e 0x304410a4a0b8342))) (q (q (w 0x76c6024a4783b6 0x26b2602c317150b 0x15dc1b249ad8d3e 0x150401b8a850386) (w 0xc0a0e1c24d135a 0x70c0ed8a8517de 0x92c29f89ac8387 0x70c016839b0bce)) (q (w 0x30c2a880370502 0x70c17d86648387 0xdec27f895506fa 0x175a0e1c55305fa) (w 0xbee0f78231046a 0x92c1b182cb1709 0x15de2968541006e 0x71e2bb869f038d)))) (q (q (q (w 0xda450a8b270bad 0x178c2f381350d3e 0x297c1be8379038e 0x244cb80e7004e) (w 0x13fc0e189550502 0x4d62a982fd06f6 0x13e20e1c58f0f1d 0x4d617e837b026a)) (q (w 0xb20e3c72b09fd 0xd922bbc319150a 0x1d0a395c3030452 0x10823a1c995116e) (w 0x26543a949ad8bb6 0xb6c39547438e86 0x1e123a9c265062a 0x26563c7876d13b6))) (q (q (w 0xe1c33282650e85 0x4d44d68ba106fa 0xdec296837d0892 0xe6c2bb474385fa) (w 0x15de00581750bca 0x25a23a1c5530e85 0x25a64cb86690cde 0x193242bc4ff10ae)) (q (w 0x5c43b249ad88a2 0xdec00488568ecb 0x15442aa803690af 0x71e01881c693b7) (w 0x10824cacba11329 0x276c42b81c70bb2 0xdf422481350502 0x1d0c29682fd06f6))))) (q (q (q (q (w 0xea44b48bf8838f 0x10864f489970052 0x1a641b48a150d1d 0x9c07384210bbe) (w 0x27a42ac899714be 0x241408743038e 0xdec1be8449026a 0xbf41bd84f905fa)) (q (w 0x9c40ef830a81cf 0x4d43e38206826b 0x10ac1d384f31626 0x196073828100ca) (w 0x39c278875b13b5 0xc1a032c06506fa 0x1945d441c78632 0xbf62ec83a880cb))) (q (q (w 0x19421589cd0945 0x2fa21bdc0e7091a 0x291a210c9630af2 0x114c01b82470632) (w 0x273414085e30a4a 0x2fac28080c9174a 0x19456c8519005a 0x10ac1bd8a8710fa)) (q (w 0xf8c4e68bc901ce 0x2b6428c887d0752 0x39c215837b00ca 0x19456c89cd0842) (w 0xa04073842b06f6 0x1a743a98576848f 0x2fac2928453006e 0x140428c80c9005a)))) (q (q (q (w 0x2734032828115b2 0xe9c5d28a8710fa 0x10ac1d482470bbe 0x2412210c37b01ce) (w 0x140428c80cd021a 0x2e9443e806515b2 0x91c1d3800907c6 0xdec073842b0752)) (q (w 0x259456c43e38842 0x194140824707c6 0x12ec47e424786f6 0x2dfc1d442818946) (w 0x39c21589cd00ca 0x10ac4e68065179a 0x324280406581ce 0xac57140e7806e))) (q (q (w 0xf8e204803686f7 0x2c4a210c4090019 0x14542494449840e 0x149654b84ac88a7) (w 0x2c922bbc51717bd 0xf9c2c1468f85b2 0xed400643e78b0a 0x3e4211852a876b)) (q (w 0xc142808b130aee 0x1d0e06587cf040e 0xb23a9c8cf0f1d 0x13ec27c80c30806) (w 0x1f1e1db83848807 0xa2a42bcb130935 0x103c1c285fd089e 0x21f61398a8a8517)))))) (q (q (q (q (q (w 0xbfe17f84090a01 0x13ea210c4210f61 0x9ac5a648cf9626 0xc5c104830291fb) (w 0x241618c88fc8413 0x129a42bc06f10ad 0x321edc4ad07b6 0x132c3cc40838106)) (q (w 0x14fc25b84a492cb 0x25a6033849a894b 0x324cbcb470549 0xb0c15149e9876e) (w 0xddc1d84a4784c6 0x10ec1fe4377887a 0x526102814894bf 0x91e1c388c3048d))) (q (q (w 0x10c2229c4c308a5 0x78c01648c3880e 0x2a1e20e85b0950b 0x2a12381c5a30e05) (w 0x2a1618283030186 0x2eba149c2930cc1 0x2a2e589885700de 0x1f1e2d1840f0f8d)) (q (w 0x291a571cb13163d 0x9cc3a14a4782f6 0x16941388614964b 0x15540f480368c2b) (w 0x9cc3a188270616 0x81c4674b4d8196 0x15dc58f4b7f8192 0x1d0c5778036970b)))) (q (q (q (w 0x24843ba474384e6 0xb8409b836c9243 0x2c2d18b3e95df 0x2ebe201800c967f) (w 0xa1a4e0c5151381 0x2f3618d817104ca 0x122c242805d1121 0x22461ca8ade8917)) (q (w 0x9ac19b83191509 0x270636589c095bf 0x2ac25efc515181a 0x19240064ab184da) (w 0x2fae1658ab19562 0x2fbe16b81710391 0xc0a240c4810cc1 0x8cc1824bf983b6))) (q (q (w 0x30361d588428467 0x304603384b10931 0x2f6a60ec4cb14f9 0x29c427d493d927a) (w 0xf9c2bf83d7094a 0x1c8428943d7896e 0xeac49f43e7804a 0x2d72289c5e1108e)) (q (w 0x295c3af418d831a 0xc940bd8077052a 0x1e24289884c852b 0x128c1db8bea8a27) (w 0x30745b48b828aff 0x2b744554721938e 0x12fc2968247108e 0x24f439087890b1a))))) (q (q (q (q (w 0x22ae29684bf002e 0x1c3c373838f0761 0x6141c586c7003e 0x23ca1c5c58d115e) (w 0x2c4c24946e784c6 0x1d9c3ba84b1179a 0x1b9c3af87ad0716 0x18cc423884102f6)) (q (w 0x1cdc29a8537048e 0x69c2c686230f0a 0x1e2416b82770796 0xe745ed438b9156) (w 0x1e22373c9c70e42 0xe2e1c58721909a 0x1c3c42383770cc1 0x94c49581850d8e))) (q (q (w 0x163431185350a6e 0x1e243c287550ebe 0x12fc1e5852d13ae 0x1784289838b0e42) (w 0xdbc53b484d8bc6 0x541d883770136 0xa5436386b50e1e 0x211c0d386810446)) (q (w 0x14d429b82bf1256 0x188c3c287370eaa 0x1c841e587890b1a 0x17842f1884d0716) (w 0x2c4a04dc5130f26 0x1bbc5714223961a 0x26e04d8796852b 0x158c2a885551071)))) (q (q (q (w 0xe2e13189d7157a 0x21f2289c0cb0019 0x1ed42d8484d83c6 0x1be2455c58d0fc2) (w 0x96451d48af8dda 0x183c24548f39156 0x1ed602a87b48917 0x9fc4d085af0911)) (q (w 0x24fe30786b714b2 0x189c49582190ca9 0x23ce2c688f29477 0x1a32538c0850019) (w 0x7141474a778aa6 0x215a0e2c2dd0166 0x23642ff4857804e 0x185400648d98b4a))) (q (q (w 0x14925b4c34f16bb 0x46c08b850107b6 0x13cc2244b838aa6 0xa5620682948893) (w 0x2f3627d8b970935 0x13ec24d8117172d 0x3076211850097d7 0x307e1a88b250019)) (q (w 0x126410b83e90391 0x126210bc0650c02 0x8440e483e907ca 0xd6c0d28289042e) (w 0x93434a834306ba 0x23fc5cb80cd000e 0x1ecc280851d1626 0xd401985e10bc6)))))))) (q (q (q (q (q (q (q (w 0x85e206809b0c7e 0xf963d9869b06f5 0x17f430085a503da 0x103404d863f006a) (w 0x10bc27c41ed842e 0x30841f286169843 0x26c206821703da 0x130c5cb849483db)) (q (w 0x2de210bc5150ff6 0x6940e483e582b6 0xd0c1ae8b0b000e 0x112c1f4869506be) (w 0x26c1dd8b070946 0xd401985e10bc6 0x2e0c01b41ed83da 0x5ac33243e9868a))) (q (q (w 0x140446785a50bee 0xdc0478115001a 0xf7c1f4893b0c82 0xf6c5c38be90f8e) (w 0x2efc5e643e98962 0x2efe1268362970f 0xa8a5f4cae90d29 0x308e1658c2196ca)) (q (w 0x17842f183e90135 0x45c34a43e983da 0xdc438983fc984b 0x17b43298633086a) (w 0x11fc1e584d90d8a 0x186c3c2878f1742 0x244c2f087890f1e 0x192c34a46c587d2)))) (q (q (q (w 0x1fec10b8031022e 0xfa430980650d8a 0x85e0f685e10136 0x26a1f4c2d7179d) (w 0xa3a362c1ed17d2 0xf6a389c2d702da 0x28125e7c4fb022a 0x1c4c3aa88f300b6)) (q (w 0x34c07b80f90572 0x1d7c295873704b6 0x308c2038089001a 0x1f1c58384ad16ce) (w 0xeac28187750ece 0x16ec1238bcf02f6 0x1e2401b858d1256 0x1b1430c86410d12))) (q (q (w 0x7b42f085e30136 0x22bc12241ed842e 0x195421a83fd03a6 0x223c2f685ef0ca6) (w 0x1dd430d8a3b16ea 0x2e843c487670f1e 0x69c26c81ed1226 0x2c20e9c2170bc6)) (q (w 0x74a0f6c1110236 0xda0e9c09b0d36 0x8ec5c187d51612 0x26c10bca770d22) (w 0xd0c34a41d383a6 0xff620686ee848f 0x13ea21ac5951331 0x227428086898846))))) (q (q (q (q (w 0x113c5844047808e 0xcc018864a8d8b 0x106620c8a86913b 0x1402457c08f006d) (w 0xcc0048409019a 0x2666225841091e7 0x1ed20e9c1d30f25 0x2a3c27d47b580ba)) (q (w 0x13e45828500940b 0x1a443628aca950f 0x2a5c5434a8f8d1a 0x20cc584c4a3160b) (w 0x2404a4b838972 0x1f745828b1c979f 0x28fc2d18bf4960b 0x2644131814d0cca))) (q (q (w 0x2c242534be98592 0x2b3e34c8ace9613 0x2f5a611c4cf13f5 0x140401981bb172e) (w 0x24454b83c90fce 0x19942d1800d1512 0x74c4c885df04c6 0x309e5fa872497af)) (q (w 0x12f41ed8ae10945 0x85a1edc1d30bca 0xf6c2ef8b090cd2 0x1c621edc1d3042f) (w 0x188c0e985e5097a 0x30a61ed87198f2e 0x2f5c615c7ad0ebd 0xf6c3cb86230ece)))) (q (q (q (w 0xeac575899497af 0x30a42ef8bd7108a 0x74c1ed87970c46 0x1f9c0bd87be87b7) (w 0x145426284928f7f 0x18b430d87908fcf 0x30a6217861697af 0x1034543896b15f5)) (q (w 0x2ac41a0833f006e 0xb4c1bd8c29167e 0x1c642ef8b8303a6 0x8bc327496b83a6) (w 0x544301844b0392 0x5560aa814b11b2 0x3457e80490a49 0x30a459f866502aa))) (q (q (w 0x12658484c10036 0x2a341918bcb06cd 0x140425680ed126a 0x55658484c1150e) (w 0xdc07c824b06d9 0x108c5b3802d121a 0x13040aa840d152e 0x2cfc2d2800d1612)) (q (w 0x113c60541559852 0x169454384ad151a 0x19a40aa80488a4b 0xf6c1bd8b090cde) (w 0x1e5a024c1d30bbe 0x177c5c141558c46 0x25ac02481d30c07 0x26543cb464f8e32)))))) (q (q (q (q (q (w 0x19a42ef8b948cd3 0x2a1a337c3db03a6 0x20cc1dd83b70822 0x74c2f284cf15d6) (w 0x193c33785170c06 0x1a741eb460383a6 0xf6c0e985e5172a 0x1694544800c87af)) (q (w 0x220427c8665152e 0x74c2ef8b650c9f 0x2a5c5db466f9102 0x74c38cc4fb09f2) (w 0xf5e30183d691b3 0x177c33486030cdd 0x177c5c181d307ae 0x2362301c1d307ae))) (q (q (w 0xf5c2ef86690092 0x177c5c1860303a6 0x74c10b81d307ae 0x1fec0868b868093) (w 0x145422983e113ea 0x74c5828048821b 0x177c0868b94842f 0x74c02483db042e)) (q (w 0x1243ee8b1d15c2 0x28fa024c78903a6 0x2664280410d8122 0x85e46381d38012) (w 0x13041ebc2e70ced 0x10c074807287b7 0x14ac5918af880e7 0x9a433285250846)))) (q (q (q (w 0xdec6148b3f001a 0x26440248677097a 0x1c64131864e81d3 0x19dc25e866901d2) (w 0xeec5a240e98092 0x129c251857f0126 0x140c44843e1897a 0x10340f08b4488a7)) (q (w 0x220427c88c31562 0x181c308860f08a6 0x1db444b8ad915ba 0x1dd43cb83e1132a) (w 0x5543aa858d1856 0x3a45ca87670f2e 0xb8c5ca40e98f12 0x3a43c241e185b6))) (q (q (w 0x2b3c54740e983c2 0x3a607483e18d32 0x2e72229c2bb14a9 0x15ec1fa83f306f2) (w 0x2bac34b876a8a4b 0x20d22bdc4b9094e 0x15ec34e8679059e 0x3a607480490972)) (q (w 0x2a522bdc6190cad 0x6042de44d389a6 0xebc35041818c4e 0x183c3a786b70c4a) (w 0xebe58b88ab02be 0x1a822bfc2e11585 0x1f0435b87a30302 0x193e1098a728c07))))) (q (q (q (q (w 0x1dda337c41514bd 0x98c0db474f833e 0x22461658b6c836f 0x2c82451c5a11145) (w 0x12bc5f248ab8426 0x231e0138a8a9187 0x2fba46cc5b917ad 0x19045b4490d849a)) (q (w 0xe2e163838a92d7 0x21a4fac553160d 0xeec4c54087858e 0x170624885c09317) (w 0x1fa0c0c5990301 0x3dc59a407f84ee 0x28fe2d08b928b33 0xa02395c3390e55))) (q (q (w 0x9bc0864281878a 0x14962bc8524821b 0x24fa2bcc0cb0e85 0xc740db47438c22) (w 0xc761378af4836f 0x432455c64f1155 0x59c3f0410d800e 0x174243493f8c22)) (q (w 0x174288848694ab 0x134409785828a23 0x297e222868c825f 0xd9a498c2e31261) (w 0x1852539c36d045a 0x1a0c33f83250c32 0x2a261bd8c288c2b 0xdec61483010c01)))) (q (q (q (w 0x103431f87b10a02 0x1812180c557148a 0x7a44b585a3081e 0x103c07347b18c82) (w 0x13542ef83d692d7 0x15644b58c1e87af 0x13560648bdd0062 0x1ec413980cb1455)) (q (w 0x13561a884d48f63 0x1adc00981610369 0x9ac15140138d62 0x6d610381ee82c3) (w 0x2b62515c559183d 0xca4145875b17c6 0x30a43e94329881e 0x135401b47d38c2e))) (q (q (w 0x1aa2546c7b11517 0x1f3c5d74a8f84be 0x1a161928684952b 0xa9a4bec97d0291) (w 0x10b41d44ac39072 0x1f4e10987d2959f 0x14020bcc20f02f1 0x129c1bf820f936a)) (q (w 0xd2456b4ae18946 0xdf45634ad784d6 0x2b9c27d4af587e2 0x2be64da8ae78a02) (w 0x22c16a810d00e9 0xf7c25440758716 0x22c16a870100ea 0x5f43c04075897a))))))) (q (q (q (q (q (q (w 0x109c237438b8ed2 0x83a380c3f307e2 0x83e25184a7152e 0x129c57083bb15f1) (w 0x9c44d847698946 0x26c65db85008f03 0x1db2570c093006d 0x1cdc3aa874508a6)) (q (w 0xe044d844538eea 0x8cc18443838706 0x1a9e35387888467 0x22c16a8ac30ac5) (w 0x344c68b809363 0x5ec324890902a6 0xcdc13582cf02c2 0xa2e1c1828a9587))) (q (q (w 0xcec19c8827006d 0xa2c0068b4d0196 0x2b6456187191512 0xb8c499828b8f02) (w 0x7bc21181c68707 0xcc01880c901ce 0x24cc1c186688e33 0x225c3b6438385c6)) (q (w 0x1814303861915f3 0x342d1840f0f7a 0xdc19c81e9169a 0x24cc3dec7810f0a) (w 0x2bf62aa855105c6 0x1d7c39b82b1117d 0x1d543af82530eaa 0xe0c57e86688563)))) (q (q (q (w 0x1ef21c1c2e31266 0xa2e14585510aaa 0x15542a88b9f1699 0x2d3419c85788f7b) (w 0xedc3c0800d17ea 0x12f425184a70776 0x9941c387f48af3 0x1e04006898d0f8e)) (q (w 0xe0c14585790f7a 0x1ef61b082328517 0x1d143af817f1701 0xe0c561817f8f12) (w 0x9c30b428b8516 0x2a2460783838052 0x26342d1840f0652 0xcfc324877b001a))) (q (q (w 0x15542a882cf006e 0x1e5a194c28b01d2 0xa2c074852d03ba 0xca633481dd8652) (w 0x11bc21480291309 0x341db83ed15b6 0x43419f80190ef6 0x19dc032817f00ea)) (q (w 0xdc30981e11266 0x15440ee8329097a 0x1d614580e90aaa 0x1d42a9890701d1) (w 0xc4019896a80eb 0x2c945ee800c821b 0x2eba0eec10d0192 0x7863e781e503b6))))) (q (q (q (q (w 0x213a145c5770805 0x15140ee432984e6 0x8cc43e8bf08807 0x17be2ca85ee909f) (w 0x1da24b5c2290605 0x20dc1c8820f0af2 0x14fc25c80e90d3a 0x145c58f407580ea)) (q (w 0x111c2e740e98056 0x29ec2e7420f8896 0x53c60d43918ba6 0x288a2bcc5d10336) (w 0x2d4c39847698c9a 0x173c11c864c906f 0x2d6c5db42398ba6 0x2616332890904e2))) (q (q (w 0x288e0ee8a07006d 0x108c29582fb14cd 0xdec0068b5b070a 0x299e4cd807485f7) (w 0x2d723d4c3c30f51 0x2a2427c88810bee 0x288e59280751446 0x2b6417d898509f5)) (q (w 0x1d45928a671446 0x25217dc075182a 0x128c25684c11212 0x299c17d8033078e) (w 0x3217dc075164a 0x13ec064839106fe 0x8ec326498589f2 0x20e43ea85d08c9b)))) (q (q (q (w 0xcec5cf4a238722 0x236a561c2fb14cf 0xbfc00648db983a 0xbec5618c170cca) (w 0xbfe31d87d885f7 0x2bf61388b7b00e9 0x103417f42fb85f6 0x7bc07c887c85ff)) (q (w 0x1404211837b0a56 0x167400680cb0f9e 0xd417d859f0b42 0x1f3a17dc0751586) (w 0x1ca2211c0cb11b6 0x3420780370c7a 0x100a43eca23164a 0x1d4074887d0676))) (q (q (w 0x43460c440385f6 0x342078728821b 0xdc3278a0690fb 0x2baa426c7cf109a) (w 0x434426887d0b8a 0x100c17d80e9170a 0x3a603a8c1500ea 0x301418c80f302e9)) (q (w 0xc451186130d3a 0xdfc28b857701ce 0x29fc211800d130a 0x3a417d80750472) (w 0x76c5f3830681e7 0x13ec1bf85770ed2 0x29fc0ba86130a02 0x2414211800d0bb6)))))) (q (q (q (q (q (w 0x301418b80370192 0x5d4006828b0056 0x184c2ed8a7f0846 0xbec074807501e6) (w 0x32457340e995fa 0x4361e38aea81e7 0x3a617d807501d2 0x266a086c10d00e9)) (q (w 0x3a42ce810d0846 0x1742074c2fb00ea 0x1742086c231046a 0xc2a0bac22f0456) (w 0x2d6c1c841b5836a 0x103c3e9884e83b7 0x18f40f4860509ee 0x10b417e422f940e))) (q (q (w 0x113422885ce8473 0x43419481da8517 0x3a41458a23006e 0x11c421841db80ea) (w 0x7341ea83a50a7e 0xc64309817905c6 0xc2c18184f309ee 0x2c13881590336)) (q (w 0x5d41c88a7f03b6 0xa2c5118037021a 0x3a2086c07501d2 0x176433481598a7e) (w 0xda086c075021a 0x6820bac28b045e 0x8bc2ed8c131212 0x4340ba822f006e)))) (q (q (q (w 0xda0bac07501d2 0x1d4117817505fe 0x3a42aa810d01d2 0x3413981b4821b) (w 0xca400641758062 0xca20bcc9ad046a 0xdc2ea800d0462 0x19342ea417982f2)) (q (w 0x19da0bcc1791072 0x1ddc06586710f7a 0x15440bc800d093a 0x16842cf866301d2) (w 0x5e603a810d0b3a 0x16740bc85d90cd1 0x5660ac8075021a 0x564064811f02e9))) (q (q (w 0x4342cf85a10b3a 0x173a074c07501d2 0x287a086c6430786 0x19142bc4159869e) (w 0x168413880370fa2 0x66e16f871482f3 0x3a60748553120d 0x140427c80ed11e5)) (q (w 0x1d411c806483b7 0x83c1bf8390845f 0x65c1698b488473 0xbee31e8a6e84e7) (w 0xbf634c855914d9 0xbfe1a285530d21 0xc1e17e8699006e 0x34204890715c9))))) (q (q (q (q (w 0xca617e83070aae 0x247401b85571049 0xf0e3098064874b 0xe94004855315cd) (w 0xbf419486650096 0x146c0e943d58d32 0xf542ab89ef0d1a 0x1a64194804b074a)) (q (w 0xbfa025c66505fa 0x112c57243298d32 0xdc2ab83a58d1a 0x12c00382710652) (w 0x12e17e86990cca 0xc1c2ab89070749 0x22b2183c2fd0d32 0xbf434c8037123a))) (q (q (w 0xf82025c3070096 0x12e0258557120e 0x12c53582fd006d 0x155c41f43078d32) (w 0x12e34c804b060e 0x19da183ca8100c9 0x133416f879900ca 0x29f403682df0446)) (q (w 0x168c2894223899a 0x18fc20682950a02 0x181c54d42958aae 0xe961368b7a8653) (w 0x2b9c280837f1311 0xc221eac695022e 0x99427e831b040a 0x167c08680e687c3)))) (q (q (q (w 0x2b9c01488f681cf 0x23e2201ca870822 0x16842104431825a 0x2dfc01b4421841e) (w 0x29041a6826b0c86 0x167c086447182b2 0x2f0436580e6821b 0x1ea401b40e782b2)) (q (w 0x19c1f0449d8b3e 0x13ce1a28a1e87c3 0x1e1227bca790f1d 0xf9410a455795f2) (w 0x1c2bbc1f10ab3 0x15da2bcc61315ca 0x184c2bc820f0b42 0xd1c1ad835f006e))) (q (q (w 0x83e34a868d09e6 0xda1eac03307a9 0x13ec2798579822e 0x2b322eac94d0f66) (w 0x167458983fd09e6 0x17541fec639129a 0xdc321890e8bab 0x154c27d81590192)) (q (w 0x12d44da84ac8c9b 0x2e5c01b8495078e 0x13ec49d81170686 0x301c5c346718aa6) (w 0x193427986710b8a 0x154c27c84fb0d96 0x155e30c85568c9b 0x19c62a98ba1121e)))))))))) (q (q (q (q (q (w 0xdc1e38a3f0aed 0x29dc1a3835b06be 0x13cc3098b131276 0x2e8433885570aa6) (w 0x1f4449d45778c9a 0xf1c1e287db0806 0x2f0c3fd88c3022a 0x154c487464d8aa6)) (q (w 0x261406481788ce3 0x1f6c41b417989f6 0x1d7a24ec643093a 0x5ec1b182ad0536) (w 0x12b42e98077021e 0x71c1288b5b0406 0x32410381350632 0x2c4c28d849d06a2))) (q (q (w 0x190c211899b02f2 0x56423880e70ce2 0x39e32685770aa6 0x154c1ea84f3006d) (w 0x2fac1078b12826b 0x24ec09a810d1782 0x39c32685770aa6 0x39e3268ba10aae)) (q (w 0x1d12086c0c715cd 0x175209ac75513fe 0xc0a073c0e70aa6 0x9c401b81e50fa2) (w 0x83e036828e82f3 0x9c6135892313c1 0x1e3c231861b0ca5 0x2e843c487850eda)))) (q (q (q (w 0x3092211c0e707ab 0x270427c4471913a 0x108e2a984230a2a 0x190424ec3450d29) (w 0x15de2a984230aaf 0x7744a28295006d 0x108c571833d062e 0x264a2eac5770aa6)) (q (w 0x1c1d581a5039a 0x209c206878313ea 0xd7c1ae80370f66 0x91c49d868d068e) (w 0x6c02485770846 0x17542a98b09096a 0xeb4361464d81ce 0x18cc2dd82190d6e))) (q (q (w 0x7fc51b858d1256 0x1cdc15f886d08c6 0x1d543c2876d0ece 0x4543fc421981fa) (w 0xeb644084fb0792 0x18fc01b82190f11 0x2c2425a864d0c32 0x154c21180e70baa)) (q (w 0x1f6414a42198aee 0x2a1214ac63f081a 0xc6c0158265067a 0x864211855315c6) (w 0x17e406385008bab 0x26cc4c68bd9001a 0x154c211824704c6 0xd741f487268bf3))))) (q (q (q (w 0x147428d848f11fe 0x10340ed8a45001a 0x76e56a87b3104e 0xda31fc0e70f11) (w 0x39c4c88b0903b6 0x22f20edc4230aa6 0x243449d87450c32 0x2c4c3af81a515d2)) (q (w 0x76c01983ad0bf2 0x264458484b50036 0x39e211855301ce 0x18fa0edc3471275) (w 0x15dc10c85d501ce 0x155c01b40e797be 0x39c02587928433 0xd14320869281cf))) (q (q (w 0x124c531849a8847 0x1e2430d8aa48aef 0x178c00c83ee8bab 0x17e61dc838487df) (w 0x269231fcba11405 0x28fc5cc464d824a 0x2ee44888bfd088e 0x1f3c0738577070e)) (q (w 0x154c27d80c309f2 0x1c5610183628aef 0x71c1fb81d10be1 0xdc1a880c90a02) (w 0x5645d0851b0f1e 0x15dc48786430c32 0x5778aa6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,0xca8108044012),(9,0x184026012007003501800a4038018),(18,0xcc813005801c),(23,0xca813805c01e),(28,0xfe07002d015003b),(35,0x1d40de06d833812e093),(36,0xe907303781b60ba),(37,0x7f83e41b60d5),(47,0x15009802c00e006002a012),(50,0x7603a41b60c5),(56,0x1b00d506202d0130092),(57,0x6a026c130095),(58,0x7c83981b60d4),(61,0x7c03801b80c803e019),(63,69822948220969),(65,0xc205b8288132097),(67,0xe106482dc16a099),(70,0x5b02a814809a049),(77,0xfe07c03a41cc0db),(78,0xc205c01c007c032008),(91,0x16c09804201d80b004401b),(92,0x5501d80e006a01d),(93,0x2f016c0aa04a02100ec058022),(95,0x11a02d0070036017),(106,0x6e03541920c4),(115,0x7f836c1aa0c8),(116,0x7c836c1a80bb),(119,0x3601920b80548274132094),(121,0x3a81bc0db067030817609f),(129,8523096095),(130,60479649718341),(131,0x8d01700b605202500e8038015),(132,0x18802700fc076037),(134,0x3a81bc0db067030813e093),(137,0xe006f8284138098),(147,0x6102e014003a019),(148,26374594578),(149,46734411997225),(151,0x4001c20de06e032413e099),(154,98967321673826),(161,14496292887),(164,11476992165),(166,0xf905b82d4150094),(170,17046560871),(171,11946778787),(172,0xff07383781760af),(176,0xbe05d82e016e0a6),(180,0x13006802c014009404401c),(181,0x4041d80b305682a4146088),(186,0x3a81840be05d828813e09a),(188,0x1fe0ce05e02ec14609e),(190,7181344841),(191,0xfe075039816c0a8),(192,6912598051),(197,8523309103),(198,0x1700af0548290146088),(205,0xf9073832416a099),(213,0x1b00aa0500248110062029),(214,0x5d02b01560a7),(215,0x7c839c192099),(217,0x7503980fe05e),(218,0x3a817c0bb05902b814409a),(219,0x5d82dc16a09d),(225,1917027),(226,0x7483601780b50548280132094),(227,0xcc05f02ec15409a),(233,0x3bc1d40de06d8330134093),(236,0x25406a03100e806402e0160098048023),(237,0x7f83b81b609f),(238,0x1d60de06d82f817609f),(240,0x1bc0dc06d82ec15e0ab),(243,0xb604c01e4072035),(246,0x1b00bf05c027c132088),(250,0x12a01d00c4056022),(255,7382630445),(259,0xbe05d82c815a09a),(260,0xed05f02ec1640ad),(262,0x5e82c415c0a8),(263,0x1aa0bc05c02d4148099),(267,0x3bc1d40e606f036c198093),(268,0xff075837819c09e),(269,8523227183),(272,0x12a03601ac0c404502180e8058022),(273,0xf906d835416a099),(274,7181082665),(275,0x6f01c00dc06402f),(279,0xf9074836c1a80c5),(281,0xbc05d82c815e09a),(284,0x1d00e7071032c18609e),(288,69824357457961),(289,59378996977705),(291,0x7f83b81bc0b7),(304,53881573171235),(312,0x2020ff05d82dc1540a6),(313,0x3e41d00e707102dc1640a9),(320,0x1ce0e106f030c16c09e),(325,0xe807383881be0cf),(329,0x6202900fc06e027),(330,0x1fe0eb06d835419e0bb),(334,0x7f01d80dc04c016),(335,0x16e0b5053828c12e094),(344,0xb605a02600aa024),(373,0xc481540a6022),(374,0xc6816c0a6022),(376,0x8003e41ce0c9),(379,0x9501a807803b01900b004401a),(381,0x1d60e8073838815e0a9),(382,0x7f83e41b609f),(383,0x8003fc1b60af),(384,0x3fc1d60e006d835019e0bb),(387,0xe9071836c1900c5),(396,13691756731),(398,0x5f02dc14c093),(404,15905644612),(410,0x9c03f01d00d805c01e),(428,0xbf05a8290128093),(440,0x14402a012c090045),(442,45084607799346),(443,0x14602f814c090047),(445,0x7003741a80ad),(449,1941661),(452,4899495972),(453,0xea07003200c0055),(456,0x1d00e7071033818c09e),(457,5167980614),(466,15503646883),(470,0xff07583981bc0dc06d833819009f),(471,0x3381880c205501c00d406402e0128078038012),(474,0x3881b60cf0648310144092),(481,0x7503a41b60c5),(489,0x1fe0e106f03701b00d0),(490,0x7503981c00c8),(491,0x7c8324152099),(492,0x1cc0c803301840aa046),(493,0x7c83a0152099),(496,0x3541980bb05a82b4134093),(497,0xdb065830c15c09e),(498,1917093),(499,0xc005d02d013005801c),(500,0xcc05a82c8152094),(503,0x7c03981a00c90630310150098),(510,0x3fc1d60e706f03741b60d5),(513,0x3a81bc0db0670308174097),(523,0xa501b80d606202d013808402a),(524,6577430605),(525,0xe106d83601aa094),(528,0x7f83a01ce0dc06d833c196092),(529,0x10007f83ac1bc0af),(536,0x17c0bc05802a413e099),(538,59380809392202),(539,0x18802f814407e02e),(540,0x3e41d20e106c035418e094),(548,0x37c1ba0db06a82f81760b2),(553,0xd406402d0150098),(558,59379332751396),(568,0x1fe0ea073037813e09b),(571,0x19c0aa05302700dc04e01e),(574,0x19002d01500a6023),(576,0xc405501c00d4064024),(577,0x1740aa04501c00d4064024),(581,0x1b40b805502200d4058022),(590,0x7f83b81bc0af),(594,0xe106d832418c096),(617,0xf9074038416e099),(618,0x1fe0eb06d833817609f),(627,0x16c0b403c80e4068019),(628,0x5e02ec16407f03081700b6052),(633,0x7f839c1bc0af),(635,15704375370),(638,0xcc05d82d4148094),(645,16711950489),(647,0x18903081740aa02c),(648,0x6102a814806a01d),(649,0xdb06102ec14409b),(656,0x7083741aa0ac),(657,0x7003741b40d4),(658,0x4041d00e106e836c192088),(670,0xc005f02d013805c01e),(683,0x7f83ac1bc0af),(684,0x1d80ea05e02c015a0aa),(689,0xbe05c02dc164099),(696,0x101070837c1aa0c4),(697,0x1fe0d505f02dc152099),(699,0x3fc1d40e706d83541760b4),(700,0x6702fc15c09b),(701,16039673904),(703,0x1d00c905802a4148099),(707,0x4001c20de06c03381900a0),(716,0x3841bc0d8067032013a095),(717,58829979541554),(735,56629546901545),(736,0x1d40db06a8314174095),(746,15435915344),(757,0x4a80de06301700b0056022),(759,0x6e03601ac0ce02a),(761,59378996977701),(762,0x7c83841aa099),(764,0x1ce0e206503241880c3),(765,0x3ac1c60df06d832c17c0bb),(769,0x6703101380980420160078038012),(773,0xee07603ac1ce0aa),(777,1941738),(778,0xeb05d828c0fe05e),(790,0x7503980fe06f),(792,46734747705364),(793,7382769741),(799,15704948904),(803,0x6602b0136095),(804,0x5f02e016e093),(806,0x1840a202e0160084038019),(807,15906611389),(820,0x7f03a81c00c8),(823,0x14a02f8168096045),(824,0x7f83b81b60bb),(829,92367500042293),(834,0x5f81fc0dc05e),(836,0xde06d833419609a),(837,17114652855),(839,0xcc05a82c8158099),(848,0xc28108044012),(849,0xbc05d82c815403f),(850,0xc48108044012),(851,0x730154092024),(852,0xc68108044012),(853,0xc88108044012),(854,0x4c01e80e805801c),(855,0xcc813805c01e),(857,0xc400a0030009),(858,3252489),(859,0xc2013005801c),(860,0x9803101700b005001c),(861,0xc6013005801c),(862,0xc8813805c01e),(863,0xca813005801c),(864,3186987),(865,0xc2813805c01e),(866,0x1fe0ef06f036c19e0ba),(867,0xc6013805c01e),(868,0x7f03a01ce0e207003681aa0c9),(869,13624737989),(870,0x5d82e016a0a4),(871,3219787),(872,0x8003e41aa099),(874,3252503),(875,16711950519),(876,3186971),(877,3219739),(880,0xdc06c03541960c8),(881,0x6f02700f80700370190078030012),(882,0x12a03500b8056025),(883,0x6a832416a099),(884,3252519),(886,3318091),(887,0xee07583881940ad),(891,0x18801880b8058028),(894,0xdc06a8324188094),(896,0x3a01c00d8067032418c088),(897,0xeb06d83181880c3),(899,3252549),(901,3187015),(903,3252551),(905,0xbc05a82a4146094),(906,0x17c0bc05c02b41560a0),(908,0xea06f03741b60be05d82b014409f),(911,0x3ac1be0db06c03541960c8),(912,15436079198),(913,0x5180cc0500270124052019),(914,0x1700b505902a0144094),(916,0xee07583881980ca),(917,0x2000bc05d82e01640af),(918,0x7383841bc0c9),(920,0x3b81ce0ce063030813c092),(922,0x7082dc132088),(924,0xee07383881860a6),(926,69826169495607),(927,0x6102d81540a4049),(928,0x2000e105f02f0170099),(929,0x1b40aa03801a80c8038014),(932,0x6f036019e0c9),(933,0x5d02d8168033),(934,50583239565331),(935,0xe706382dc14e09e),(936,50583239729188),(937,15704318022),(939,0xf807501fc0f006f),(940,0xe106e036c1a80c5),(941,0xec07583881940af),(942,0xea05d02d80fe05e),(944,0x1fc0e605b02a00fc046),(946,0xcc05a82c815a0a9),(949,0x10007f837818e097),(951,50033483989069),(955,0x73831c15c09e),(956,0x73832416e099),(957,0xbe05c02dc15e0a3),(959,0x1f20db06a831815c09e),(960,15772115107),(961,0xdd05f82e8136092),(963,0xb404e026012e095),(966,8523702334),(970,0x185027012008e042),(973,0x1700b505902a4146094),(974,0x1d00e706302dc1660a9),(975,0x6c031816e099),(976,0xee07603ac18a0c3),(977,0xc4013805c01e),(978,0x7f01d80e006e016),(979,0x19c09c04201b809c03c012),(981,0x5e02e016c0aa01a),(982,69826370822199),(983,0x5f02ec16a09a),(984,0xff075836c1760af),(985,0xff07583701b60cf),(986,0x5502280d404a015),(987,0x980420148094038012),(988,0x2a8130084035016008802a012),(989,0x1d60d8063030816e0b2),(991,0x1f20b705a82580d6067),(992,0xc4813005801c),(993,0x7f83bc1d609e),(994,0x1dc0eb07102f415409c),(995,0xeb06d83241880c3),(996,13020651699),(997,15772475570),(998,0xbc05d82c813e09a),(1002,0x77831c17e09e),(1003,7382851626),(1006,0x7c83781aa096),(1007,58829979689010),(1008,7248601124),(1009,53881774612516),(1010,0x5501b80d4052019),(1011,0xf9070836c1aa0c4),(1012,0xff07083401920a0),(1013,0x6a832418c096),(1014,0x6b033816c0aa032),(1015,0xe707103241520a6),(1016,0x738354192096),(1017,0x8003e41b00b7),(1018,0x7302d0150044),(1019,0x6e033818809e049),(1020,0x7f836c18c096),(1021,0xe106f036c1aa09a),(1022,0x6d831813e096),(1023,0x7f83e41c2096),(1024,0x7f83841aa096),(1025,0x5f02dc16a096),(1026,8523571279),(1027,69825498669118),(1028,0x7f82ec16a09a),(1029,0x7f83e41d00b8),(1030,0x3801b80d4048014),(1031,14966317118),(1032,0x7c83a01b00a9),(1033,0x7c83a01aa0a9),(1034,0x8d01fc0b403c01d80dc038017),(1035,0x8003e41aa0b8),(1036,0x7c83a01aa0b8),(1037,0x7c83a01c20d8),(1038,0x7c83841aa0b7),(1039,0x8003e41ce0a9),(1040,0x7f83e41ce0a9),(1041,0xdc06c035419a0c3),(1044,0x5d82e016e096),(1045,0xbe05e02ec16a09a),(1046,8523472958),(1047,0xdc06c035419a0c9),(1048,0xe706f0360192096),(1049,0x70836c1b0096),(1050,0x7f03981740b6),(1052,0x6702fc14e09e),(1053,69825901084719),(1054,0xee074039c1c40c9),(1055,0x10007f839c1bc0cf),(1056,8523669542),(1057,6912786470),(1058,7382818886),(1059,8523669574),(1060,0x7f82dc16a096),(1061,69825901346895),(1064,0xf9074036016e0b5),(1065,0xe6067032018e0c5),(1066,0xf205502200f006a019),(1067,0xdb06a831016a09d),(1068,53332622778400),(1069,0x17c0bc05c02bc1520a0),(1070,0xee07583a01ce0c9),(1071,0x8003e416a099),(1072,0xee074039c0c6027),(1073,0x39c1c40c603f80ec070037),(1074,0xde06c033c192096),(1075,0x1ce0b805b82c8152096),(1076,0x3a01700af0548290146088),(1077,0x1d00b805682a4148088),(1078,0x3b01c00d403a019),(1079,0x1cc0df06c032018a096),(1080,0x8003fc1bc0b7),(1081,0x1f20e105c0264128088),(1082,46734747664413),(1083,0xbe05b82c815e0a9),(1084,0x3a01ce0b805b82c0152088),(1085,0xb60598278130097),(1087,59380205264969),(1088,0xeb06f03701b60c3),(1089,0x3b81da0eb05a82cc15c0ac),(1090,0x1dc0e7071032418c0a9),(1091,0x1bc0c601c00dc064026),(1092,0xe004c012408c029),(1093,0x26006e030812405c028),(1094,876612),(1095,7181344845),(1096,0x10005b82bc1520a0),(1097,59380205199433),(1098,69826169856038),(1099,60480388079689),(1100,0xea07303081640a2),(1101,7248633892),(1102,0x7783a81cc09f),(1103,8523702366),(1104,0xe8073831816e0a3),(1105,0xee073831816e0a3),(1106,12818833502),(1107,50583239802953),(1108,0x3801a80c8052014),(1109,0x7c83b41aa0bd),(1111,0x6702b812e093),(1112,0x1f20e705b82a4148088),(1113,0xee07603ac1ce0ca),(1114,0x3801b80c805e016),(1115,59378191736873),(1116,53332622934089),(1117,0x6e033818806e029),(1118,60480052191273),(1119,0xaa03801a80c8048019),(1120,0x7c83a01920b8),(1122,98966449619093),(1123,0x1d20db06a832416a09d),(1124,0x3601aa06201c00d4064024),(1125,0xbe05e02ec16e0aa),(1126,0x7901e00dc06a024),(1127,0xde06d835415809a),(1128,0xf8074832418e0a8),(1129,0x7c83a01b00b7),(1130,0x3601aa0b805a8280132088),(1131,0x6a82ec16a099),(1132,0x7f03a80de067),(1134,69825297080375),(1135,0x7f035819c0c205b),(1136,0x6e81840bc049),(1137,0x9c02e0108078038018),(1138,876580),(1139,50583642480713),(1140,15168086163),(1141,0xf20490148098048019),(1142,6912884786),(1143,0xf907483981900b9),(1144,15168192699),(1145,0x1bc0db067830c17409c),(1146,46734613487686),(1147,0x5d0270136097),(1149,0x10007f83ac1ce0de),(1150,0x5e02ec16e09a),(1151,0xba059827813809b),(1152,0x1aa0bc05c02d4164093),(1153,0x7383781aa0c9),(1156,15168135351),(1157,6577037348),(1158,0xb505682a414c088),(1159,0x7f83b81bc0bb),(1160,0x7503381960c5),(1161,15705358435),(1162,0x6f031817e09f),(1163,0x8003e41d00d5),(1164,17181958303),(1165,0x7c83701aa094),(1166,0x8003fc1d60af),(1167,50583642480708),(1168,0x6a01b00ce049),(1169,0x10105e82dc1640a6),(1170,0xe705f02dc146096),(1171,0x7f01e00ec06e01a),(1172,0xe705f02dc16a0a9),(1173,7382818854),(1174,0x1d60e206783181880c3),(1175,0x6f036019e0c3),(1176,0x10007c83601920a9),(1177,0x7c83241700a9),(1178,0x700284136098),(1179,13355704423),(1180,0x6c01fc0dc067),(1181,0x7f83b81b60be),(1182,0xde06c032416a0b3),(1183,6912647213),(1184,0xf906c03241700a9),(1185,0xbe05e02ec16a0aa),(1186,0xeb05f02f01760a3),(1187,69826371133531),(1188,0xa701c00dc064016),(1189,0x7f837817c06f),(1190,0xff075839c1bc0be),(1191,0x1dc0e7071031816e0af),(1192,0x3801b80c806202f),(1193,0x6f036008e017),(1194,0x6e036c19409f),(1195,11879170128),(1196,0xc205e02d814807601d),(1197,59379802611780),(1198,0xee075839c18c0a6),(1199,69825498406943),(1200,69825498374175),(1201,0x8003fc1c20be),(1202,0xd5064831016a099),(1203,0x3801a80c806202d),(1204,0xdc06a831016a093),(1205,0x17c0bc05d82c81620af),(1206,0xe8073838808e027),(1207,0x3601920b80548280132094),(1208,0x7403401920c606202a414e0a5),(1209,0xec075839c1b60cf),(1210,0xee073838819e0a6),(1211,0x36019e0cd0648318188088),(1212,0x3601920b80548280132096),(1213,0x7382ec16e0a9),(1214,0xea05a82b81560a5),(1215,0xee075835418a0c3),(1216,7181082669),(1217,0x6c035418809d),(1219,0x5e02e016a0a3),(1220,0xee074039c18c0c3),(1221,0x1ce0d50678324186088),(1222,15772180658),(1223,15168086179),(1224,15772065955),(1226,0x75038019007f),(1227,0xce05c02dc164096),(1228,0xef07503301960c2),(1229,15504007314),(1230,0x1d60e206f833c1740a2),(1231,0xee073831815e0a3),(1232,0xc281540a6022),(1233,0xd505c02d416409d),(1234,0xc205101700b003c01c),(1235,0x1d00df06c033c192088),(1236,0xff07383541920ae),(1237,17114587310),(1238,0xfe07783a81be0ae),(1239,0x3e01d80e006e026),(1240,0x1f20ce05b82c813c099),(1241,15772082339),(1242,0x5b026c130097),(1243,15168102547),(1244,53332018872397),(1245,0x5280d40610288130096042),(1246,0x9802c0108078038018),(1247,0x7f839c19e0be),(1249,53881573171253),(1250,0x10007c839c1c20c9),(1251,0x6a831016a099),(1252,0x10007c835416e099),(1253,7181320242),(1254,0x74833018e0c5),(1255,0x146027012008e045),(1256,53332421550100),(1257,5503361059),(1258,53882177216562),(1259,0x6f036016e099),(1260,0x6f035416e099),(1261,14967070894),(1262,0x5b82bc152096),(1263,69825901060151),(1264,0xff05e02ec16e0aa),(1265,0x6d01fc0c205f),(1266,0x6301e00e006a024),(1267,0x6c01e00e006a024),(1268,0x64831c144092),(1269,0x1aa0bc05c02d4164099),(1270,0x6f036016e09f),(1271,0x6e036c19e09a),(1272,0x75839c19e0ca05d02cc15c0a2),(1273,0xaa0450160088038012),(1274,0xff06d832818c0ba),(1275,59379332751380),(1276,26106159122),(1277,0x7c83841b00b5),(1278,16711950517),(1279,59380205002793),(1280,0x1c20b80500264128088),(1282,0x1bc0dc06d830814409f),(1283,0xec075839c1760af),(1284,0x7f01c00dc06402f),(1285,0x7383881be0cf05b02b81500a2),(1286,0x7f83841b60bb),(1287,8523620431),(1288,0x6f0324132096),(1289,0xdc05001c00dc06402f),(1290,0x7782c41580a8),(1291,0xbe05d82d41640aa),(1292,17114603679),(1293,1458275),(1294,0xfe03801b80c803e019),(1295,0xff073837817c0af),(1296,0x7f01c00dc06401f),(1297,0x1d00e7071033817e09e),(1298,8523702314),(1299,0xfe06002d00f805c01e),(1300,0xf907383601700a9),(1301,0x1fe0db06102ec14409f),(1302,0x31a06601700a004e022),(1303,0x6e03381880be04f),(1304,0x1d60be05d82c815e09a),(1305,0x1dc0e8073831815e0a9),(1306,0x1fe0bc05d82c815e0aa),(1308,50583239802947),(1309,7248601135),(1310,53881774465043),(1311,0x77039c18c0a3),(1312,0xff07703781760b7),(1313,12550856857),(1314,0xff075836c19e0be),(1315,0x5f02dc16a027),(1316,69826169856062),(1317,0xaa04901c00d4052014),(1318,0x3f81f00e005f02f01700a0),(1319,0xff05b82c814c09f),(1320,69825095778335),(1321,0x6d836013e096),(1322,0x5c02a814806a01d),(1323,0xbe05b82a414c096),(1324,30789882634260),(1325,0x24c06601700ac050027),(1326,0xff075839c18c0a6),(1327,0x10007f83781a20cf),(1328,0x6f81840b8049),(1330,0x76832018a0c2),(1331,13825990843),(1332,0x6d03180f0070035),(1336,0x610288132097),(1337,0x10005e02e015e0a0),(1338,0x7c83701aa0c4),(1340,7382851658),(1341,0x77833814e09e),(1342,0xdc06c035416a099),(1345,0x7183301900c5),(1348,0x7683801ba0d4),(1349,0x1fe0eb06d83381760ae),(1350,0xff075836c19c0bb),(1351,0x18d02100dc066022),(1352,0xe705f02dc1640a9),(1353,8523276335),(1354,0x1bc0dc06d82ec1580a2),(1355,0x73032c1900c7),(1356,0xc201b409801c),(1357,7248601156),(1358,11073847394),(1359,8523669551),(1360,0x7f83e41d00d8),(1361,0xff05b82c81520a6),(1362,7382851664),(1363,7248076835),(1364,0x18401880b8058028),(1365,0x3801b80d404c016),(1366,0x7403601a80d00660324184088),(1367,0x6a033018a0a3),(1368,0xc205f02e016e0a9),(1369,0x1dc0ec07583881760a3),(1370,0x2f01700b502e0154088025),(1371,0xff05b82d41640a6),(1372,0xe606f832018e0c2),(1373,0xb40518270130095),(1374,0x5b82d414c099),(1375,0x7f01d80e006e026),(1376,0x3b01c00dc04c016),(1378,0x74039c1c40bf05c02dc1640a6),(1379,0x3a01b00d40648318184088),(1380,0x1fe0e106f03601a0099),(1381,0xef075039819c0bf),(1383,0x7683501900c5),(1384,0x10007f83ac16e0af),(1385,0x10007f83ac1bc0cf),(1386,0x8003fc1d60cf),(1387,0xbb05c02dc15e0a9),(1388,0xe006f036c1a80c5),(1389,15034097867),(1390,0xe006f036c1a80d1),(1391,0xeb06d83301760b7),(1392,0x6702dc15c097),(1394,0x1bc0db06502e813c092),(1395,0x1d40de06d833818409a),(1396,17114448063),(1397,0x7c83841bc0c6),(1398,0x3a01ce0b805a82a4146088),(1399,0x2000e105e02c0152099),(1400,0x61028813e097),(1401,0xff075839c14c047),(1402,0x3a01c60d806a032418c088),(1403,0x1f20ee07383881520a6),(1404,0x6401b80d8061),(1405,0x3b81d80eb06502fc1740ac),(1407,0xdb06a833419409a),(1408,0xef05b02a014e0a2),(1409,0xb604f026012e095),(1412,0x1cc0de06d83601900ba),(1413,0x1bc0c906302d813c092),(1414,0xed05c02d415a094),(1415,0x1b00d505a828413a099),(1416,0x6a8310132094),(1417,0x6e836c1aa0ac),(1418,0x1fe0e8073833c1920a6),(1420,0xff05e02ec1640aa),(1421,0x1780b805a82c81520a3),(1422,0x7c83781aa0c6),(1425,13691756725),(1426,0xde06d82f8176093),(1427,97318323159207),(1428,0x5e02e016a0ac054028813a099),(1429,0xbf05b02a014e0a2),(1430,0x1780b805a82b4152094),(1431,0x7f83bc1ce09e),(1432,0xe106a82b0132094),(1433,97318457376933),(1435,0xff075837819e0be),(1436,0xe706f02b813c096),(1437,0x1ce0de05b829c13c096),(1438,0x6e035416a099),(1439,0x1d80eb06d830c1740ac),(1440,0x7783ac1ce09e),(1441,0xee073831814c092),(1443,13825990839),(1444,0x74039c1c40b805b82c81520a6),(1445,0xe707183541920b7),(1447,0xe705b82c8152096),(1448,0x73831c17e0b7),(1450,0x73831c16a0b3),(1451,0x3fc1ce0be05b82c814c0a2),(1452,0xff07583a01ce0c9),(1453,0x73831c144092),(1455,0x1fe0e706783241520a6),(1456,0x1ce0c906182dc1660a9),(1457,0x6f035419e0c9),(1458,13020618931),(1459,0x6f031813e093),(1461,0xea06e036c18a09a),(1463,0x70837c15c09e),(1464,15101321390),(1465,0xbb05902a813e097),(1466,1916996),(1467,7181205540),(1468,1916964),(1470,0x7c83841aa0b5),(1476,0xbc05b82d41640a4),(1477,0x6602dc16a0a4),(1478,0x6e035819c06e029),(1479,58830784749609),(1480,60480321019942),(1482,0xfe07002e81680a8),(1483,0x5d0278136095),(1484,15705358404),(1485,0xff06702fc1760ae),(1488,1917037),(1489,0x6e036c17e09f),(1490,0x7483501a20c5),(1491,0x1dc0e706c031814c09b),(1492,1917125),(1493,0xb705a82a0144094),(1494,0x7502e808803a),(1496,0x658314144092),(1497,0x5d02d015007f),(1498,0x7f02e81680a8),(1501,12080971813),(1502,0x1d60de06e036c1760a2),(1503,0x17c0bc05c02b41520a0),(1506,0x77837c17e0ae),(1507,0x5d02d80fe03f),(1508,0x3781b60d8065031817409c),(1509,0xfe06782fc1740b6),(1510,0x3781b80db06a831017409e),(1511,0xc305b0278130097),(1512,0x75830816a092),(1513,0xb705a8290132094),(1514,0x10007f837817e0af),(1516,0x7583881840b5),(1517,13020602547),(1518,0xeb05f02ec14609a),(1520,0x7f83e41b00b5),(1522,0x70836c1b00c6),(1523,0x1d80bf05e02bc15a0a4),(1524,0x1f20eb07302dc16a0a8),(1526,0x2000ff06d836017e09e),(1529,0x3b81d80eb067030813c092),(1530,0x61028812e095),(1531,17046560875),(1532,0x17c0bc05d82c815e0ad),(1533,0x1ce0be05c02dc1640af),(1534,0x7783a81960c5),(1535,0x1780b805a82c815a0a9),(1536,0x3fc1d40de06e036c18a0be),(1537,0x1fe0e7071031815e0a9),(1540,0x610288136097),(1542,13355507750),(1544,0xd5064831016a093),(1545,0xe7071037c19e0a6),(1552,0xc205f02e016e0a6),(1553,0x7c83841920b5),(1555,0x3081700b505902a0144097),(1556,15906611372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdbc1cc87950e09 0x223422d84610ea6 0x1e143c4861b0ca6 0xf2c23f8ba10f1e) (w 0x15de2bb836f81ce 0xd461a880c9040d 0x243c5158643006d 0x56433285a10b3e)) (q (w 0xc540bc45f184ca 0x126c3238401152a 0x5e627d80c909f2 0x243a0f0c1e11469) (w 0x7841f184019332 0x3240bc802b0636 0x15dc13284f909f6 0xd3c5fc41798aa6))) (q (q (w 0x11143b283ee83c3 0xed40068381121e 0x17c40738965006e 0xd4428d804b0aa6) (w 0x5e4589831b03c2 0x2c62025c57704ca 0x77e132831b03be 0x77c02580cb07c1)) (q (w 0x15dc0bc8b130a36 0xe7420084f88097 0x13f2065c0e70742 0x2e840658491153a) (w 0x154c073804b0742 0x12e2bb82651436 0x240a065c2e112f1 0x1bf20bcc0e70aa6)))) (q (q (q (w 0x12c0bc8471172e 0x77e073855309f6 0x174c2bf83dd00e1 0x18fc2ee824d02d6) (w 0x2d9413a814b02a2 0x1e0c33285f90d22 0x12c3098b131336 0x77c27a80e70aa6)) (q (w 0xd7c1ad85588297 0x7c4321883f0d2a 0x52c00380c7006e 0x13cc02586131626) (w 0x13da0a5c1df0aa6 0x199413a82470c32 0xfdc025800d0b3e 0x5462a9814b0a02))) (q (q (w 0x10444cc8447147d 0x25c410a416b8016 0xd7c1ad8b5f0bba 0x1a3434a84470c7e) (w 0x54400481d30822 0x146c589816b03e2 0x77c279804b0c26 0x52c2808adb01ce)) (q (w 0x2b9a0a5c36f0aa6 0x52a0a8c44706fe 0x10d43c4414b9752 0x11c45e641d38f1e) (w 0x77e025855309f6 0x23cc00685a711d1 0xd141a38987006e 0x1a3434a835d06b6))))) (q (q (q (q (w 0x8561fb84f683e3 0x227410b827595ca 0x215c2a981f10c32 0x77c28d804b0296) (w 0x15e4155417982f2 0x167c2e58ae70806 0x77e12384f30c86 0xd740f8c2690511)) (q (w 0x244434684211646 0x85e27c8c0117fa 0x1c58a83e90341 0x39c572803711fe) (w 0x263c00642478a02 0x140412380c71336 0xd640dc81a0848f 0x1a5458a8bb107e6))) (q (q (w 0x2ff4488816b02a2 0x12341238adb09ea 0x17041ce82170a3a 0xe84279861300ca) (w 0x77c332416b81ce 0x2e620b5c16b04c6 0x12c0a5816b070e 0x2834025c1790aa6)) (q (w 0x52c50c8b968297 0x39c3fd84c3092a 0x52e02585430a2a 0x52c488846907a5) (w 0x14542a184c309f2 0x1cba025c0e70096 0x2fca0a5c1e709ce 0x9c3948617081e)))) (q (q (q (w 0x64c551416b8052 0x2a3447b84a682f3 0x1ecc265849500d6 0x1ae07384fb0096) (w 0x13ec03588c50df9 0x332035c0e70aa6 0x2f42066c0310f62 0x12c440806b12d2)) (q (w 0x28c253406b8aa6 0x132c24c83f50327 0x12a0dcc04901ce 0xa5454541df8aae) (w 0x21143c441e78096 0xcc2068ae4842f 0x91c23781b8848f 0x12c1fe851b03ce))) (q (q (w 0x1ae2a9806b03be 0x1ac03884b101cd 0x12c445784a680d7 0x77c073806b16c6) (w 0x1f1c5e8406b8aa6 0x3044035804b01ce 0x1cc2035c0e700d6 0x1ecc5d18a23139a)) (q (w 0xff44a6859d0c72 0x39c1d0839d0096 0x154c10c804a8373 0x79e30c821683bf) (w 0x12c425181db0756 0x1ac2a981b903be 0xa54123406b81ce 0x1ae025855300d6)))))) (q (q (q (q (q (w 0x12c4253808f0431 0x1ac02580e716c6 0x16940b5406b8aa6 0xc432080cd001a) (w 0x33650c8036811f 0x14543d98881011e 0x12c03585430ff6 0x23c0638218811f)) (q (w 0x150c28a87fb0f66 0xaaa025c04b00d6 0x1ae1a9819904da 0x1402047c2310605) (w 0xa643af40c782a2 0xe2c3b840e78e96 0x5ae2ee8a3282a3 0x2c8c10980f10645))) (q (q (w 0x3c61b2836b0632 0xbea0ccc58d075d 0x2c2a0dcc59d0bb6 0x5643c441db876e) (w 0x2c2c57c41df8aa6 0x244c5d085bb0756 0x186459281590433 0x1ec40ef893b0062)) (q (w 0x9c43c28553069e 0x24ec3488a7b046a 0xd3c01880350aa6 0x11c1d587f882b3) (w 0x1e1448982190b76 0x13cc01a80310f12 0x11e2a9849d0c32 0x29ec023831d04e9)))) (q (q (q (w 0x13cc24e86191596 0x154c01a81590062 0x76a023c5530aae 0x187c55241598012) (w 0x6160c2892a83b7 0x1e220efc5a10e49 0x1e3a10cc9130b7a 0x77401b42359722)) (q (w 0x6820eec34d148a 0x96c476414f829e 0x61631381848343 0x13ec005837b0e31) (w 0x12c01b80c915ce 0x91e2a980471736 0x46c08b80c70ff1 0x2e8457c815084e3))) (q (q (w 0xefc10a89f482a3 0x12c49d861902a2 0x154c023803704e2 0x9c449d864b048e) (w 0x8562a98047006e 0x85401b83471299 0x2842123c553008e 0x30a459f42758112)) (q (w 0xeb41e4829586f6 0x12c04482750ff2 0x135c584431b89aa 0x1d340cc431d8096) (w 0xac43aa82b3116a 0x1c4c3a587850ebe 0x14ac06980f901ee 0x1dc08a84fb0a06))))) (q (q (q (q (w 0x1ff41f7800d080e 0x85c1d58b6713ea 0x2b7407e87890eea 0xc743e3893b0c32) (w 0x135412383470636 0x154c56c8047006e 0x24ea069c2150096 0x1fe41d5835503ce)) (q (w 0xdc12380d30126 0x113c33840d3808e 0x2c2c0a840f781a6 0xcf449d8b250c32) (w 0xcc2a9804b01ee 0x34c025830101a6 0x8640bd8aa281ef 0x290430c826b07de))) (q (q (w 0x22c29584d70856 0x14043fc84a30186 0x112c227844509f2 0x7741a68a41137e) (w 0x34c023855301ee 0xf1c1ea40f78096 0x179a07ec0d30776 0x2d0c00685cf0322)) (q (w 0x12c26b80851336 0x39a0a8c4a30ff2 0x2c0c43d82890296 0xc940198151097e) (w 0x1dc49d835b06ba 0x27d420484a30ff2 0x154c362868d01fa 0xfdc0e980d301ee)))) (q (q (q (w 0x3dc5d080fd13ea 0xdec6148afa81cf 0x12c073840d0f66 0x34c07b86c51276) (w 0x1b1449d83430aa6 0x1e4c07b855301a6 0x154c41f803681a7 0x34c0258075008e)) (q (w 0xa8a023c0d30d32 0x12e0ce88a10cd6 0x11e06982fd008d 0x39e17f80d38d36) (w 0xa5a07bcbd512c5 0x26d207ec66110c2 0x1fe428084bb069a 0x1f542258bed0d8a))) (q (q (w 0x258c3468271006e 0x39c023854301a6 0x140425b8a9681cf 0x46c08b88330ff2) (w 0x150c4b180f7006e 0x11c2a188fb008e 0x34c56980e701a6 0x11e07380470a86)) (q (w 0xa62069c75d0f21 0x29e2073c10101fe 0x2e3439d40f78c3a 0x3fe31687ad0ec6) (w 0x1e2c2ca88d91175 0x2baa07fc0ff0e8e 0xda08bc7ff0ed6 0x2ca0a5c4a70112))))))) (q (q (q (q (q (q (w 0x1bc16f84cd161e 0x964028827e82a3 0x63c0e54199857e 0x2cb4016418f82da) (w 0x4cc21381d39646 0x5c4b783f307e2 0x20e41b141dd85c2 0xd4018824b039a)) (q (w 0xd8c15081a483cf 0x7320f3c1e7039a 0xb20e6c1950496 0x109c10acb23177e) (w 0xee403483f307e2 0x46c096800d12de 0x5c57684bf0102 0x20f2040c5dd05c2))) (q (q (w 0xfcc036844515ea 0x20401b83bd03ba 0xb8400b85dd039a 0x9340f34081897e) (w 0x2fd41cd8b23005a 0xdc1dd8ac68237 0x736005816d10d2 0x2fd408d83b707e1)) (q (w 0x1b403480a1039a 0x20425f82e1002e 0x5b404289e88237 0x12fc0ee824b0afe) (w 0x79e1dd8036839b 0x12fc08d81dd039a 0x11c04d411b8112 0x1224239877c8137)))) (q (q (q (w 0x25bc02781cd8eea 0x20404d84bf05c2 0x1b9c08d83870bbe 0x2f6c3cd800c83bb) (w 0x694486802c8433 0xd410c800b0736 0x340b6818c8433 0x86401b81d30736)) (q (w 0x5c0ee80a10266 0x22c042808105c2 0x2c8c14341dd8112 0xdc1dd83ed08ce) (w 0x2f6c006816d031a 0x1a405082148433 0x4cc0e9421585c2 0x12fc170821512de))) (q (q (w 0x168c2ea878e842b 0x115410a841f070a 0x77410c83b707da 0x21425f82e1002e) (w 0x1a3a0eec0810112 0xd14486855f08d6 0xfb422180371072 0x5c331837d02b2)) (q (w 0x46c2ef809b097e 0xedc044808b0102 0x107c2208412842b 0x3ba123cba5070a) (w 0x692077c2e100d2 0xb40b8890d17ce 0x91c1f6839b1646 0x5c00583b7042a))))) (q (q (q (q (w 0x20408d85df0136 0x12fc077808b0dce 0x91e2ad84a2834b 0x184c0d28ba90431) (w 0x22404282e1002e 0x91a0d2c1dd097e 0x8661a280370776 0xb4006839b12ed)) (q (w 0x99418481e303d6 0xdc1ab83bb062a 0xedc10a8384848f 0xb4006839b080a) (w 0x8dc0e4890d02da 0x5c10c82470496 0x3bc067808b05c2 0x46c2ef809b097e))) (q (q (w 0x69404480850102 0x63401b408183ba 0x20425440ef82da 0x2bc03080ef13d2) (w 0x32c096801705c2 0xe1c0e6411b8102 0x17742ef809b07da 0x46c4d3844d0886)) (q (w 0xb84057806d009e 0x219208dc081002e 0x12aa0c6c11b0102 0x46c0c680ef13d2) (w 0x2bc0658061025a 0x5e04082e1002e 0x5a040c6630709 0x176c1394017897e)))) (q (q (q (w 0x14143ba40af8b3a 0x5a2077c77d0f0a 0x195455381fb0352 0x65c3f7411b8fc2) (w 0x6363078a9882d3 0x243ee8ab90951 0x10624c80710082 0xcc08e88531639)) (q (w 0x12cc43787dc834b 0x7365ff802c8353 0x19fa0eec1a51605 0x2c0a10ac79702aa) (w 0x8660d488530066 0x122411bc3950ed9 0x9c64f18796848f 0x149a14cc4c50835))) (q (q (w 0x88c4e38a7d0856 0x24c20a8c4cd02a2 0x17b2158c69d099e 0x174a17ec3f90c5e) (w 0x16424342ff9602 0xe4408e84a880b3 0x4741c843018516 0x247c3be431b8942)) (q (w 0x12dc418431d846e 0x124c2788384869f 0x32e25f80ca86a3 0x1ab21abc8030071) (w 0x9fc13d80e10402 0x2b5448c803686b3 0xd7634c835b923a 0x240c1afc9a70e01)))))) (q (q (q (q (q (w 0xdbe25983bf0bb2 0xda1bec42d0925 0x176c33d435586aa 0xe060d6860486ff) (w 0x296413d80e100bd 0x1e9202fc15f0002 0x1ec3d141438286 0x195422c89510212)) (q (w 0x158a03dc25b0ca6 0x80c127438b858e 0xefc0b58036875b 0x30a20b5c55b0aba) (w 0x18ec2ce89730dde 0xebe206855109f2 0xed61df8c031351 0xda21dec0e50e85))) (q (q (w 0x13fa1e4c3190676 0x10b424d40c18182 0xb5c5868c290c2e 0x173400d81ca87a7) (w 0x109444183850bf2 0x72e2ce82fb0056 0xe74016801b10d5 0x17dc2e743d5885a)) (q (w 0x73c00d83b90bf2 0xf540e5802d049a 0x19c2ce82d7001a 0xa14133806f00da) (w 0x47c25141cb87a6 0x123c293813106c6 0xdb408880f08263 0x124c257869e81e3)))) (q (q (q (w 0x286408983628223 0x3c40888347129a 0x20420580370262 0x6542e4800d0e06) (w 0xb400d824d121a 0xb5c1e9806f00da 0x176c2ee826904ce 0x220a037c6131646)) (q (w 0x17242e281c90496 0x32078c61305ae 0xa1400d80f10102 0x1094217849b00da) (w 0x9a4133806f0056 0x6c486406f8bba 0x25fc1e985c700da 0x10b41d186130c2e))) (q (q (w 0x184a037c06f0bba 0x732037c06f0396 0x3c616b89a31646 0x184a088cb471251) (w 0x27c2037c06f0f96 0x4c62ce80370472 0x19920e4c11f1229 0x72441c41cb850a)) (q (w 0xda0e4cb5b0bae 0x7360ca81bd0862 0xa240068b5b0101 0x175a11cc2d70e26) (w 0x8e20ddc5cf0376 0x5c56782d703e2 0xe0c0e9842500de 0x16740e541f185ae))))) (q (q (q (q (w 0xa1c0408bd88397 0x17dc2ce82d70396 0x7c40378017159e 0xdb425d869e8397) (w 0xdc0f6812d068e 0x6540de81bf039a 0x72c2e785d70bb6 0xa1a0cac59d05ae)) (q (w 0x3420581bd8102 0x18ec0dd85d70322 0x2b3c2ce82d7032a 0x7c4030806f002e) (w 0x99c58d406f878a 0x7c4030806f001a 0xf141c2406f85ae 0x18e41c08a5c832b))) (q (q (w 0xa2c1c841bb8b3a 0x72e5058036837f 0x736254831b0945 0x167c1e284a30a8e) (w 0x7c62cb89d483db 0x8e631b832d0d01 0xb210ac2150f11 0x3b6182820901da)) (q (w 0x46e49f86110235 0x28c2104c79d10cd 0xb2c414424b8692 0xcb631d89748637) (w 0xd1e352838d0f81 0xe062c685930311 0x66414180e513e5 0x16c15f8a590b5e)))) (q (q (q (w 0x215432f83bc81cb 0xafc30880e50912 0x153c01b40e580b6 0xdb4116824e8333) (w 0x15340cc428386ce 0xe161af84a28333 0xe362b3864d0ac9 0x162217fc2ff0b9d)) (q (w 0x21c21c8c13709a2 0x25ac12743b98332 0x80c181424f84d6 0x93e1358363049e) (w 0x3b21dec4bf0f3d 0x19ba076c42f0c9e 0x1bcc376802f0a76 0x320eac43b03aa))) (q (q (w 0x2d6c17f404d809a 0x1a32134c26304d2 0xf144c442ff8a92 0x9a6133826887a7) (w 0x24cc33443d58cc6 0x24019810c87bb 0xf8640f8074821b 0x11c1f0869d07b9)) (q (w 0x82c0bb43dd85c6 0x294a0bbc8b110f2 0x28a21f0c4c10112 0xf8e26682e785ce) (w 0x4342808bb100e1 0x4361718a2880e3 0x5de2ed82d302ed 0xf74169c4b30219)))))))) (q (q (q (q (q (q (q (w 0x198c480899a87d3 0x14b449b8b1c87df 0x6cc3c480470f2e 0xfa41ee80470f2e) (w 0x2dac1d0864687d3 0xfce5898493092e 0x7d4299847b12b1 0x1b0436186a1004a)) (q (w 0x288a012c7050e12 0x128449241f5823e 0xa8459d43f996b6 0x2d441a085d3037e) (w 0x9b413781c887fb 0x275c08f89b10faa 0x726260879f078e 0x26c2137c64907f1))) (q (q (w 0x9bc08f81c90cc6 0x13044eb879f078e 0x15f446a41c985aa 0xb7c2608a7d02a2) (w 0x216042899a82a3 0x9be439804f1495 0x1b2c4bf8a650bf9 0xb94266867687f3)) (q (w 0x100e0368bd28803 0x54600e815110bd 0x2cca202c0771555 0x1bbc0dd422d845a) (w 0x13442c041bb8b3a 0x26cc006440b826e 0x5543404411936e 0x8b41b344138f2e)))) (q (q (q (w 0x2634006422d86da 0x26ac251441b91d2 0x85613882148843 0x2321dccad10771) (w 0x12fc255408d88e6 0x23ac3b644278776 0x1c04a442d8e8a 0x1e00380ce812b)) (q (w 0x32004c009019d 0x11400640438086 0x186030800c808b 0x32031c0630019) (w 0x31400640918122 0x36033800c818b 0x22ca033cb6116c9 0x98c1c540cf8c72))) (q (q (w 0x92e135824a8717 0xbf20bac0c502e9 0x18e40dd42fd8b2a 0x10c65ed8c268377) (w 0x11c2025c26d0095 0x2d943dd41198232 0x4c60058130888f 0x1e1208dc0230235)) (q (w 0x12ec4eb444b88c6 0x113e08e8b40889b 0x2fd222cc61b0bdd 0xd1a233c59f0b42) (w 0x4a42d985b102be 0x6263758188868f 0x1202234c1990d21 0x9fa238c65b0cbe))))) (q (q (q (q (w 0xd3a246c25900aa 0x1172247c54b0112 0xdaa248c61102c6 0x274a166c137059a) (w 0x6a224dc15f08e2 0xefc5f2449d8122 0x13465ed8664899f 0x3226ac067015d)) (q (w 0x167c00644e79322 0xe9613183a50cca 0x206a0a8c19b02a1 0x1674208419b898a) (w 0xe1408680188823 0x12f417883bf0d3a 0x98c00d8176821b 0x9cc26a84d304da))) (q (q (w 0x1a744e241778bb6 0x9ce2d6848284db 0xbc615982531441 0x28ba1c2cac50545) (w 0x16da241c84b0c6a 0x131635b818d02ce 0x128a269c091094d 0x2226ac4af078e)) (q (w 0x1a278cc09022a 0x1ebc08ac4f1022a 0x6dc16183371052 0x13c60cc8692836f) (w 0xe2a279c3430715 0x98c4cb44f5968e 0x22404281be89ef 0x246a042c4a90946)))) (q (q (q (w 0x167c2eb44fd8a3e 0x14ae45180910542 0x128a2a1c0c90f5d 0x152c4f6454d8ed6) (w 0x58619b81608a9f 0x45a2a9c59f0121 0x23c208bc6970a92 0x15660f685578b3a)) (q (w 0x2c0c5e783a30931 0x2bac254854b0747 0xf1426845778972 0x11433245798b86) (w 0x170c1e280459576 0x2df428580411306 0x1e3a2bec4b9122e 0x170c022457f944a))) (q (q (w 0xde44e682190052 0x245c5be850b0afa 0x86625c8438808b 0x245c10c86d70089) (w 0x15dc58184fc808b 0x2bac254854b0dae 0x1a7428584b9008a 0xe40748766808b)) (q (w 0x141c22b85648433 0x27745b744398a5e 0x131c045854f13b2 0xf14117808088af) (w 0x19945ed8269081e 0x167426840818b3a 0xdc5d185fa845f 0x144c12584ff13de)))))) (q (q (q (q (q (w 0x92e48489b3177a 0x92a134c1550f11 0x2b7a125c26b131a 0x532125c24b0a36) (w 0x186c3c7414d874a 0x131e2ec83a58f12 0x12cc5f082250ea9 0x21fc3ba84d18e8a)) (q (w 0x131c0e1876d17ee 0x1e3c1d28ba10bb6 0x13f616d88c0898f 0x3227fc61d0f1d) (w 0x1e5a2bbc59f0b42 0x15f626384ff1016 0x43417182db08a5 0xe942be82e5098e))) (q (q (w 0x245c34c879688a7 0x114e27f84c708a6 0xda263c00d0511 0x13fe181834b0692) (w 0xe8a2bec69d0071 0x12cc58e84a9023a 0x8ae11583628747 0x1e122c4c5e511a5)) (q (w 0x176403a8595842a 0x126227ecc2309fa 0x38404f406380c6 0x151427d409f81ba) (w 0x1322cbc5150192 0x3e407a80c1081e 0x7f44fc80128183 0x59415e86ad1216)))) (q (q (q (w 0x1bcc11086a881eb 0x8862c786bf0d76 0x76a245c48b12b5 0x164c13041db88b6) (w 0x164e1318b8884c3 0x2d2217bc31105ed 0x19e2ee819700ce 0x116e22d852f0ac9)) (q (w 0x322d7c0c90f99 0x13244a045b7931a 0x121428889f28b83 0x9c29445c38e9a) (w 0xdcc1ba45298056 0x5de2ce817686e7 0x20020fac28b03e9 0xa2e2a484af0a9a))) (q (q (w 0x3e607c84450b09 0xdd634d8ad50199 0x153634d863905fd 0x152434d842306e9) (w 0x108e3a785d086eb 0x2042267c4b7099d 0x148441745858bbe 0xb5c36645cb805a)) (q (w 0x174e10d82448b9b 0x17562ce8b410bad 0x175c251844f0951 0x1262227c59d078a) (w 0x24c5a045ed873a 0x17de13187ca8be3 0x2ada2fdc39d0925 0xb843a0460584c6))))) (q (q (q (q (w 0x185e25d8ac885c3 0x4ba313c25d151d 0x6bc086412f8a96 0x12fc042410d8bb2) (w 0x154a042c5dd077e 0xb2c0b482091142 0x13520d7c3bf0bba 0x119c0ef42098a8e)) (q (w 0x154e00b874489ab 0x18be143898702e5 0x11ac01b8b2314e5 0x160c09783910a8e) (w 0xa0a097c13705b2 0x1b42f643918a52 0x1d7a265cbdb0996 0x154e2a982b7856e))) (q (q (w 0x16022c1c8a506cd 0xd8a2f6c46b0a2e 0x18d6192867d12ae 0xbcc17c80d9017d) (w 0xbce0e18660817f 0x34a114c2290759 0x5ec4ce8c1301fe 0x1dc044829b0abe)) (q (w 0x24f41db852d0952 0x944132826717b6 0x1caa069c4bf0cc6 0x23743b340ff862a) (w 0x1caa133c0470f2e 0xb64133831504ca 0x11c333869f0ebe 0x20d2133c9db0a5a)))) (q (q (q (w 0x128a1d6c047077e 0x3fc01b4637897e 0x24f431b83bb075a 0xb64333869f04ce) (w 0x3fe0968047097e 0x8cc4a181e50a25 0xedc1dd80370672 0xa221d6c265062a)) (q (w 0x12fc49e84ab0142 0x190605384a88c7f 0x249c17c81f90bd5 0xfc01e86f30cc2) (w 0x288421f86e3005e 0x237419587a51412 0x1cea01ec25b0f5a 0x1b8a01fc7630b7e))) (q (q (w 0x288421f80018002 0x1eb446e832b007a 0xfe3b0803f04b6 0x12ac5e488f70d11) (w 0xefc01f40298052 0xa0c18a80290756 0x25c015869f04ce 0x1d7c2a9801705b2)) (q (w 0x3fc3338047097e 0xfc2d783ac8053 0xeac1df83b717b6 0x1d7c2a98017012e) (w 0x2ca401640ff808e 0x3fc13384a28507 0xa625f80291646 0x199c3cb869f0b05))))))) (q (q (q (q (q (q (w 0x3ec5d385e284cf 0x924593802d00d2 0xd141b383630d0e 0x199c29682671356) (w 0x5c251852305b2 0x3ee01486e7097e 0xd8c1b683450d3d 0x1a401b802d0492)) (q (w 0xf7c05880b30112 0xb6433380fb0776 0x28425440b1897e 0x234431f40fb851e) (w 0x3ec105836484cf 0x157c34183bb064a 0x1e5c34f82670a5a 0x12fc00b82d90cce))) (q (q (w 0x2eb21b6c12d0052 0xe1c3d0829b04b6 0x29c41f687af02f6 0x1dc0538115047a) (w 0x12a4102821102de 0xb6409984bf01f6 0x1a1c23788d10492 0x26ac124834506ca)) (q (w 0x5c16c86670ab6 0xdb41338133005a 0x199c0588133005a 0x1d7c2a9801705b2) (w 0x285434a40b18052 0xfd405383630492 0xdc1a283a708de 0x9d40ac84a70776)))) (q (q (q (w 0x1b9c00b82d90946 0x2abc0b940fb897e 0xa3c25083eb02b3 0x11bc0168069015a) (w 0x5c16c83630492 0xd142ad84bf0dce 0x29c1af42119356 0x132053c4bf0952)) (q (w 0x1365ed828f02de 0x34402680ab1559 0xedc2508bdb03c2 0x4cc016846f014e) (w 0x156c4d5855d0422 0x12fc37382d901f6 0x4b408f8a4c809b 0x2932053c2d90abe))) (q (q (w 0x129c04480370672 0x199c16c8097007e 0x29c40b7828e8157 0x4cc01684a70142) (w 0xedc1dd80a70156 0xb6433383ab077e 0x12fc3af8553002e 0x28601480b1009a)) (q (w 0xc245e540a78c6e 0x81408a836301a6 0x154c00b80270416 0xb6414780290ebe) (w 0x28c1f5828f02b2 0x2242af89a70886 0x1b9c25f801705b2 0x28401480b1009a))))) (q (q (q (q (w 0x28425f84a9014e 0x157c32089a68157 0x28405380ab025a 0xa425f80b1009a) (w 0x28616c8986809b 0x29e09680890159 0xac00b80a102e5 0x107c0de40a1809a)) (q (w 0xa1a055c39b07da 0x28c05580ad97b6 0xa3c02684bf0952 0x2b2026c2d90142) (w 0xb64050804d076e 0x1dd423988ec809b 0x1f12050c7890efa 0x1e5c52e8639035a))) (q (q (w 0xbcc130858b007a 0x1df43ba84730cc2 0x96c05083bf04b6 0xc8418f80970ece) (w 0x154c014804d062a 0x1e5a014c6e70ebe 0x1fa43b3878913be 0x4dc3af846b009b)) (q (w 0x4dc02640a18052 0x4ba026c75f0052 0x2ae25f856f0aea 0x5c16c8391025d) (w 0x2b609b84bf0dce 0x1d9c01f89530f49 0x2ac056869b0f2e 0x25c0508b23009a)))) (q (q (q (w 0x12fc3af8553002e 0x7a4351403f8052 0x151c0d98683006e 0xc0a026c52d0a96) (w 0x185419282830e2a 0xc5416c81b30d06 0x9a434040a184ca 0x115405086350157)) (q (w 0x5c3cb804d0816 0x2b434d8265026e 0xa416c803f062a 0x160402687968143) (w 0x4dc25f80a108d6 0xc54056869b04ca 0x18ba026c029007e 0xc54132804d0a52))) (q (q (w 0xb643738017007e 0xfc42928758807f 0xa2414380a3045a 0x24f459180ff094a) (w 0xfc29f809b0bda 0x12fc37380170cce 0xfe16c8029026e 0x8aa026c3bf0c6d)) (q (w 0x18642eb899f1656 0x4dc14484670cfe 0x12a416c80170052 0x26e01f84bf077e) (w 0x19fc30c89490bad 0x1dc04d866304a2 0x151c01b87970952 0x1d7c2a9804d0a5a)))))) (q (q (q (q (q (w 0x12fc01f83bf091e 0x218c3b3404d8052 0x26c33184d48137 0xc541df87970952) (w 0x1d7c2a98017009a 0x13625f803f05b2 0x152434d8b2f0d19 0xa401f848f009a)) (q (w 0xfe31188bc8053 0x19cc33a84bd0bc9 0x28635586de8137 0x13ac17685090d75) (w 0x1a1415240a389de 0x2f74060802c815b 0x3241828207080e 0xcc2aa80f28163))) (q (q (w 0x112405889548183 0x3043e4811f023a 0x233c19d82068163 0x2c606487c90162) (w 0x2bfc58981e3038d 0x2c4064840f12aa 0x29424c40c18676 0x19b434f40a58152)) (q (w 0xf241b180a500e2 0x2c400585970242 0xcc2808911062e 0x233c10180c1008e) (w 0x155427d851b038e 0x2e19d85430192 0x31c005810f0959 0x2e06480c10aaa)))) (q (q (q (w 0x1c64ed80c71639 0x250c151823112f9 0xcdc18a82c30b26 0x5b42e640a584ca) (w 0xb2c5a3885a8153 0x114c3ab40b1806a 0x1e12060c6190c16 0x47443d40c7895e)) (q (w 0x34e0bd860481a3 0x1e1a079c35306a9 0x1e8a07dc4a70b32 0x167c2fc40ff8d9e) (w 0x47e0068496821f 0x6a2090c2dd1659 0x1c3c363412f834a 0x7740d441598e46))) (q (q (w 0x1b1c374818682db 0x6961328a1682df 0x5b653a816d1235 0x4600886b50d8d) (w 0x1cd20d4c6290f45 0x941b841b3803a 0x10d42f786330caa 0x182422c40258c36)) (q (w 0x18e2d28062837b 0xa9a0e3c2ed0cc1 0x22a2041c2d10106 0x15540df41dd857a) (w 0x24b20f0c903077e 0xb6410742038782 0xdec0d680c0840b 0x140c440c19512))))) (q (q (q (q (w 0x62602a87b8800b 0x22020d6c0eb0229 0x83e0748207852a 0x11c077831d0ee9) (w 0xaec0d84117822e 0x6c63a287551776 0x8463c4882109a1 0x45a106c20d06cd)) (q (w 0x45e1ae878f0422 0x248440b88ef122d 0x16e434c835d1742 0x10c208bc76d022e) (w 0x68a04ac095179e 0xb3c04d4147828e 0x45c2ec85df0d32 0x1d7c5c7878e8137))) (q (q (w 0x1e242ef87450136 0x26e08b835d0bb2 0x2a820a7c231029d 0x26e08b84bd0136) (w 0x22e208bc4cf00e9 0x1e14108c0ef04e2 0x26c03a82108457 0x171c22742118f0a)) (q (w 0x9fc027849912fe 0x23242c581c311e2 0x1334368857d0ece 0xabc5dd84010136) (w 0x5443aa82530e8a 0xfc3c441518ebe 0x26c3cb875f02a2 0xa7c056403f8e8a)))) (q (q (q (w 0x27ac13887251246 0x2e54111826300da 0x26c3cb82691486 0x20743c289c905aa) (w 0xfe01f81c9007e 0x225a056c5210929 0x1dfc38f875b0c0e 0xf8442283ab0946)) (q (w 0x198c13484cd07d2 0x17d404d87890f0a 0xfc1eb876d07c6 0x26c2fa8785042a) (w 0x8520a8c03f07c6 0xc1c03141c98136 0x7241f4898d0cca 0xf8c0a885f50f0a))) (q (q (w 0x133401f83d707b6 0x146c49b83a2807f 0x1e2401f879702da 0x3c2031c09b0796) (w 0x29d4020851b04c6 0x2c43bf40418966 0x273445583830272 0x1274032812f073e)) (q (w 0xfa440989b30082 0x158425980630b12 0x1e12020c3cb007e 0x1061e58041008a) (w 0xe1c14c84e70fe9 0x1db415887e7073a 0x1940cd40638082 0x18e3f380630c26))))))))) (q (q (q (q (q (q (q (q (w 0x1c4105833f06c5 0x146c089831f1716 0x124c02488f71626 0x1efc03288c7014a) (w 0x184c26482c910a2 0x1e2401f878f02fe 0x18c04d80410eda 0x18e45d875e8093)) (q (w 0x1634134804917d2 0x1263a2809b0f12 0xc5c0a9808f0345 0xfcc1678161066e) (w 0x1d7c135824b1212 0x1d140248bb5117a 0x1db4264878904d2 0x13242c2809b0082))) (q (q (w 0x1652020c0410eda 0x10417185c1008a 0x1042ca40498136 0x22f43af40418136) (w 0x1e241348041103a 0x10604d80490e8a 0x9c402788e11235 0x1db4022878504fe)) (q (w 0x9b41b740498136 0x1cdc15a804880cb 0x94c5dd8745007e 0xeac44440498eaa) (w 0x146c581891a80e3 0x2c03883a30952 0x1db42598bb30092 0x1d7c04d8797008a)))) (q (q (q (w 0x252005c745007e 0x15e425184a9023a 0x12cc00582db1032 0x10401f801900ca) (w 0x2d1c31d89ac8017 0x6c2024c33f0a56 0x1d140078c1302f6 0x113c1e140718b3e)) (q (w 0xdc2af819f06a2 0x12c048859f00e2 0x128c254811d0092 0x64032876d008a) (w 0x206425987f30e6e 0x104005814d059e 0x308201fc09b007e 0xfc1e28b510b92))) (q (q (w 0x10400582cf1032 0xf42005c04105a6 0x1f943aa89fb0896 0x1dd411b8745001e) (w 0x84201fc76d0016 0x2c51486750d3a 0x1db401f804185c6 0x19da01fc75f0e6e)) (q (w 0x69c3fa82df0bca 0x2c3ba803f046e 0x1140208744808b 0x27ec3aa40418eda) (w 0x2c3b684d90456 0x142c4ca40458136 0x1d54022877d0102 0xfc005809b0f2e))))) (q (q (q (q (w 0x19e2022c1a70082 0x1d9c13b857d06fe 0xfc04d879705ca 0x12602281a70082) (w 0x1db4005826f0ee9 0x8ac17281a7003a 0xabc04d876d0016 0x3a43af803f008a)) (q (w 0x1d12022c00b0092 0xfc020804505ce 0x12e40058210807f 0xfa020c03f0eda) (w 0x30450240458972 0x1eb430c8af70322 0x1d9c3af8667041e 0x167404d879701d2))) (q (q (w 0xdc4ed800b07ba 0x1041ee83af0372 0x114115800b008a 0x1063b6800b0136) (w 0x1df4022c0ef11cd 0x1263b6800b0eea 0x12403a80811329 0x1f943aa809b0f2e)) (q (w 0x1d7c02087450e6e 0xfc25c800b0eea 0x20201fc03f0982 0x26c3cb8995015e) (w 0xfc131800b00ea 0x7d452b404193fa 0x6e41038131023a 0x176c057859d02ee)))) (q (q (q (w 0x1d41ee8411032e 0x10410c404981d2 0x2c04d803f0092 0x10436b803e8083) (w 0x11602287748083 0x10401f86d70455 0xfe3b6800b0136 0xfa020c0c50609)) (q (w 0x23b43c4404984da 0x1b5c3af82530092 0x1df423984fd0eaa 0x1dd404d803f022e) (w 0x1d410a40498016 0x26c0248785021a 0x2f2005c03f0016 0x41a01dc03b01ae))) (q (q (w 0x1840ef403f87fe 0x1be2024c5a10b3e 0x14cc122804b805e 0x141c32c8565043a) (w 0x10e4319860f08c2 0x94c45a40658046 0xc5419b824e80e3 0x9203ac137058e)) (q (w 0x9621a82fd07f6 0x332040c5770cc9 0xbfa047c6430c8a 0x1982047c08f0d36) (w 0x2561c785ad0c4e 0xc0a04dc13b02dd 0x41435c40a5835a 0x97414b40af8caa)))))) (q (q (q (q (q (w 0x28b436340b1954e 0x306411811e817b 0x1b4598831f0241 0x3a61298a08819b) (w 0x1e9450e80790f4d 0x43611d8bc4820b 0xc2a025c04b0ba5 0x44e13584ff035a)) (q (w 0x12b208bc5fb023d 0x5ec527411f8126 0x4c65aa84a2825f 0x26aa09dc0eb000d) (w 0x5364f08a4103d2 0x1aca0a8c3311075 0x122c1e880e50a1e 0x2a6c0b2816702be))) (q (q (w 0xe542c684630fc6 0x59613587ca81cb 0x2d940498b410e71 0xcb45a38a9114ae) (w 0x2fa0b6c59d032e 0x26f42b5417794b6 0xcf44a6417f934a 0x22c2ad84268323)) (q (w 0xf2079c38b01e6 0x6416825b0002 0x5d40488b3b0555 0x24243e585a10b3e) (w 0xc20b403d84d6 0x2aca001c1870282 0x1e0404841758b4a 0xdf20c3c26b131a)))) (q (q (q (w 0x11142c0419b885e 0x198c02441ad88a2 0x128c06884a88093 0x28c28384ea8363) (w 0x6e614285b68147 0x24f41db80d10fd5 0x11c3be40d197b6 0x77e05b80a28393)) (q (w 0x1020fac20d06d5 0x4ec18540418f92 0x3bc3d5413b8606 0x3be023877d0eea) (w 0x45209dcb730275 0x4560da81ef004e 0x10c5d08bab0269 0x54c0da81a30b3e))) (q (q (w 0xd341558a1b0cca 0x292021c31b04d6 0x4ea052c1b5022a 0xd3402180a502ae) (w 0x4d2021c26b008e 0x6dc1358aa31742 0x8c40f28b571226 0xd3413580470226)) (q (w 0x22052c043006a 0xc0c185889901d6 0xaac0358231033e 0x11c0218031014a) (w 0x2232018c34d04d6 0x10e3c78775046e 0x11e3c481a10ebd 0x13b2035c7a71085))))) (q (q (q (q (w 0xcfc1ab40a587fe 0x2c2f340eb93ba 0x45600585e08227 0x1e4a09dc00b09ad) (w 0x2c34f41538016 0xb0c16580388017 0x14043be41578546 0x1ce408684ac8343)) (q (w 0xaa43318b65078a 0x1df2086c19710ce 0x22c08641a389f2 0x167417d410d85a2) (w 0x6de16b81d2836b 0x13da0c7c2c5031d 0x168c10141d38586 0x7be19f887683cb))) (q (q (w 0x172a041cb650105 0x10b40a942038986 0x7860f086c8840f 0x342022c4d90089) (w 0x136411540d18996 0x3a615980e88417 0x1df2106c4070ef9 0x15443be420f881e)) (q (w 0x856206877c8423 0x1df210cc5150ef9 0x14643be421d8a2e 0x8ae29f877c8447) (w 0x1df2116c5410ef9 0x15543be42318a8a 0x326064877c8477 0x1df2061c0c30ef9)))) (q (q (q (w 0x146c3be423d8a3a 0x926204877c848b 0x1df2125c5130ef9 0x1364004424f89f6) (w 0x1e26c80068013 0x149a128c4d90abd 0x12c4068425d89b2 0x91e239824681a3)) (q (w 0x17a133c65d04e5 0x7c08d405f84ae 0x95e5b8844c8237 0x12dc5b88749006d) (w 0x16840ce838484db 0x9be15f8736833b 0x118c42c84db0ad9 0x1a940c086ae84e3))) (q (q (w 0x9ce1d8870d0e22 0x23c2103c2070e6d 0x84401b42758b42 0x1c03042778476) (w 0x3240d040078012 0x324118824e80c3 0x874111802c8343 0x6562cf81948447)) (q (w 0xa0e5fd8ae10549 0xa163af80310ecd 0x240a143c2bd0e89 0x110c23742898a5a) (w 0x240c00c83ed0852 0x12c406a89c7077e 0xa5610681a281ab 0x86c025429984ee))))))) (q (q (q (q (q (q (w 0x14d433e865703fe 0x18ac0bf404b8a6e 0x196432b86110c1e 0x37c0808363047e) (w 0x12c45c88590246 0x1802025c32508c6 0x16042368441035a 0x40611681a281bf)) (q (w 0x30c1274123842a 0x8542fe40c3805a 0x9341098aee82ff 0x22604480ca835b) (w 0x54c3af82b30ea9 0x52e5b8814a8197 0x5fe2ce863b02fd 0x2a4c4b081a90cfd))) (q (q (w 0xdc18c80408353 0x854107820d14ce 0x281c2ce81750bfa 0x19fc21b86808083) (w 0x12ec0a541759526 0x12ec503814a83ff 0x22609680888297 0x1b1c14e86d500f9)) (q (w 0x324415420d8f4e 0x5fc5038a67006e 0x168c2634213862a 0x1e1210dc6630b4a) (w 0xc04251423f93a2 0xa7610a81a28537 0x5aa087c39d021d 0x5ae48189a90c8a)))) (q (q (q (w 0x1fda14fc5330f45 0xa32151c58d0c4a 0x402152c98d09ce 0x1b840d141018492) (w 0x24459c41a38456 0xf42cf83490696 0xd4128403d9212 0xf1413a8a70806b)) (q (w 0xf2124c4a3094e 0x9ea01ec9090b42 0x83c087427581c2 0x24400c898a821f) (w 0x24c451888504a2 0x240c1df87791696 0x183c44940198fe2 0x1ae139806a84a3))) (q (q (w 0x92093c509024d 0xbdc35d402582be 0x95417680b70de2 0x166286805884e7) (w 0x3f41c081a70225 0x1dba07ec2970cc2 0x8c401b429788e6 0x117c20e86588463)) (q (w 0xaae5b8872c8553 0x1f040c683971535 0x19a157c7a30d86 0x253c15540678b3a) (w 0xd3a155c59d077e 0x2572158c2ab0be2 0x18f45b842b3877e 0x2952155c2ab0562))))) (q (q (q (q (w 0x1ada158c4730a1a 0x12b215ac88f1302 0x2af4045817b181a 0xa4e23b82928577) (w 0x1eaa15ec1630b65 0xaf2163c4870076 0x2dda15ec58f0c1a 0x9644f9848904f2)) (q (w 0x163c24d89a10cc2 0xb1a12cc2b51302 0x28e4313427988e6 0x28413c42b58cbe) (w 0x11cc242838f13a6 0xec05240a18e9a 0x96c15a86dd0e2e 0xe3c24382970cc2))) (q (q (w 0xa7a01dc473090a 0x17c05140a58a5e 0x136c27084df0832 0xad61588258853f) (w 0x10120c1c18303b1 0x1f403841d982f6 0x159a038c6d30f46 0x1c403ec53301ce)) (q (w 0x240c07d40718d4a 0x289a07dc209095e 0xb1e0c58a210656 0x4a426280950919) (w 0x19843d186c30d8e 0x7dc17781d48593 0x1f5c4e5813d043e 0x223407b878d113e)))) (q (q (q (w 0x27e2167c61d11ca 0x15624484c500aa 0x782168c1290b61 0x6c20f0c5dd0b3a) (w 0x16742ab8665078a 0xb4e2ee885c8363 0xa7412780c9006d 0xcac0bb40c984ee)) (q (w 0x277c55f87a504b6 0x11cc28284e882ef 0x6a436d8278853b 0xb220d4c50512c2) (w 0x14e414b82b108e6 0x9e617882531526 0x9620d4c5310351 0x57417542c98172))) (q (q (w 0x83216ac751114e 0x8e43308a3d08ea 0x1dca106c25b0b1a 0x12fc1d5884707b2) (w 0xb6e04589d7095a 0xef404489dd03cd 0x276416d40898116 0x22c4ee894704ee)) (q (w 0xb6e1928a4683cf 0x5ba16ecb470505 0x259c35c416f88fa 0x94c44b8659044e) (w 0x118c1cc42df88c6 0x1a8435d8705024e 0x1944e5847b05da 0xa7c03840658b36)))))) (q (q (q (q (q (w 0x94c2cd89cb08f6 0x226c0af89810b1e 0x2ca038c1db0c12 0x2ce16c813300d2) (w 0x1f04028816704fd 0x144402a40518252 0x16c202ac6611372 0x2be2c6811b015e)) (q (w 0xf208dc51104b1 0xb243b382470456 0x1e3c39b82bf00b6 0x16e115872c807b) (w 0x6220b3c20f0329 0xe244f2841d0402 0x292c45b87e30ea2 0x7220cac7451776))) (q (q (w 0x270c3994201856a 0x22c4ee825684b3 0x1e1408d878e84af 0x25ec3af411b8cbe) (w 0x7f40c4427f8ece 0x16444dc89f90026 0x22fc238848d00ba 0x126c0ee827b0902)) (q (w 0x4e3c287451776 0x16c15582b50f1d 0x198413384c48313 0x94c46e80a10d86) (w 0x9e440280e905e2 0xa5c23987970ebe 0x16c0c480a18562 0x17407a40e98eaa)))) (q (q (q (w 0x279409581dd091a 0x19843a28bbb0cf6 0x1d7c39b8253010a 0x9ba02ec3cb0f2e) (w 0x65c2d0859f0106 0x3a4065828702d2 0x5b40ca40838eaa 0x126c021876d046e)) (q (w 0x83c030828081d3 0x8ac33287670f92 0x167412980a1058e 0x158402187970ebe) (w 0x186041875501d2 0xa1c0b6810d0079 0x20c3aa80610196 0xa4c05c8334807b))) (q (q (w 0x2a7c085843d055e 0x85c33f858d127e 0x1e5c3c4892b0d02 0x22439b406184d2) (w 0x20e0658287057e 0xa1c15f82570e6d 0xf43aa80610196 0x226100878e807b)) (q (w 0x222050c08f0079 0x22601e875506ea 0x13c419180f90c95 0x22441b3824d0332) (w 0x244c12c8137059a 0xafc1dc80310686 0x22415680cb050e 0x11cc34d87550142))))) (q (q (q (q (w 0xf63ba803d0392 0x4c5d981650235 0x1e5c07483cb035e 0x172009c03d0eaa) (w 0x154330823700a2 0x1e8c17589b90a22 0x1d7c12989611526 0x1e143cb8a0f0026)) (q (w 0x4e01e87550936 0xc3c36e8717007d 0xe3c48589e50d52 0x1d3424285c30f6a) (w 0xac415a829708b6 0x126c239850513a2 0xfc0e48012807f 0x4e01e87850eaa))) (q (q (w 0xa1c15f810d0e6d 0x1dd43aa80130196 0xfc0e480608027 0x3943b680830f0a) (w 0x1d5400987850f12 0x4e0a98775007a 0x1afc37f807f0625 0x2c405e403d81c2)) (q (w 0xfe1958abf105a 0xd6412982ab0ebd 0x1b6408340518c1e 0xc4c01e86fb082a) (w 0x1254281852103e6 0xe1c0ee804f01c2 0x22dc4f3865b0cba 0x4c2618051026a)))) (q (q (q (w 0x8943c78bbb0cf6 0x227a01ec7550e8a 0x16ac0e340558512 0x21b402b805114b2) (w 0x15643b34051831a 0x1b1c3618051007e 0x1d7c1298a9305e2 0x16e4042873702d2)) (q (w 0x17740d384c30eaa 0x1e3c2ce8805007a 0x108a01ec01300aa 0xfe2ce854f1682) (w 0x251406281e90eed 0x233418683050606 0x299c3e4803f0ebe 0x31c10481ed039a))) (q (q (w 0x8943c7859d0ac2 0x44c3a28bbb1766 0xfe01e87550026 0x3dc44f84e3059d) (w 0x50c34140518f1e 0x7ac5b940578656 0x2dc401b84a715e2 0x1760f681b50f92)) (q (w 0x2dc407d81e30159 0x1674503814b0bfe 0x6b401640618412 0x6c40cd82490ae2) (w 0x16741fc80610706 0x128a030c16d0026 0x18431e85c516e2 0x1d7c02b876700ba)))))))) (q (q (q (q (q (q (q (w 0x4c063820902da 0xf4028803f0ac2 0x47401a81ca807b 0xd648187f10032) (w 0x1424081815911c5 0x1db445c844b10b2 0x1d145d98615006a 0x16743c285310b72)) (q (w 0x5b416f875e806b 0x141c08186c3031a 0x1db445c88590a12 0x1e3c01a81a705a6) (w 0x14c430c8bf70c56 0x4c3c28947100a 0x1db201ac03d0eaa 0x3fa01ec03500b6))) (q (q (w 0x87c21d866f0216 0x15fc07b889f0f1a 0x68a01fc78f16ea 0xf2c10c8561018e) (w 0xf601a8013007a 0xfc009810f0aad 0x222202bcbb3006a 0x1db43a2820712da)) (q (w 0x1f041ac824280bb 0x233440687a301c2 0x290c3af82531442 0xa6c1d583930482) (w 0x44c225805d096a 0x2eec5d980570eda 0x4c3aa80390e8a 0x283c01a803f0b3a)))) (q (q (q (w 0x15ea01cc03d0f0a 0x181c30880410ba6 0x7c01182de8083 0x1d9c02086590ba6) (w 0x1bac37c86df02ee 0x2a4c510802f0d7a 0x283c0b6875f04a6 0x7843b6844b034e)) (q (w 0xfc01e87850072 0x1e5c00980350eaa 0x270c12982848047 0x26ac0c840358cc2) (w 0x15244814039940e 0x8942a6878e807b 0x2e82020c7550e8a 0x287c0ff40578a9a))) (q (q (w 0x21b417a8737064a 0x15240e480b70622 0x2aac45a800480c3 0x1843b380310ebe) (w 0x1dc3b682510d76 0xbb41048801007a 0xd432f847b08f2 0x1e3c2d9898102be)) (q (w 0x69c0e485b90386 0x4c02080570a9a 0x44a002c0230eaa 0x1a2c0a785d10566) (w 0x18e42ce86070bfe 0x1d543a282250f1e 0x1fc40ec82b28083 0x44c588805c80af))))) (q (q (q (q (w 0x13c345875f00ae 0x22dc32e838703ba 0x167431c8041026a 0x1d145dd82250f1e) (w 0x1401187550026 0x434038875e8083 0x57c32f80650e6e 0x2dd42d980351302)) (q (w 0x7245d081c30f1e 0x42417c4035834e 0x77c05b843d0f82 0x20341ac83cd01c2) (w 0x16442d58a690b52 0x15e12989d30cc2 0x2640bd8af3079d 0x57c52c805f028a))) (q (q (w 0x9cc01c876680bb 0x196c23c827100ba 0x1d7c225825300ae 0x7441da868b0eda) (w 0x184406785ff07ee 0x72423f86070c1e 0x18e42ce85e90f0a 0x5ec4d588868073)) (q (w 0x15e2ce8a5d1806 0xb7c4a6850914c1 0xeac1e3839315d2 0x1db43af825300ae) (w 0x167401c83b50d16 0x1e1402081a7006a 0x724009847f000a 0x2032002c0230eaa)))) (q (q (q (w 0x24e2011c25304ea 0x1e243cb84af04d2 0xe60028013006b 0x4c020c69b0515) (w 0xca43d040398072 0x186431681e5070e 0x5ec049892b006e 0x2ac456b81611052)) (q (w 0x94c3af82cb066e 0x16344e186610ece 0xc44a405d8f12 0x1c6c3c7862d11be) (w 0x120c36386e90d5e 0xcac0b740038f12 0x2e543b381a700ba 0x1af44a385bd0d02))) (q (q (w 0x1d540aa867f0a6e 0x2a7c3c2801308fe 0x143cb858d0906 0x222c1bb405d8072) (w 0xcd412988bb0cc2 0x1bd4388805d05d2 0x85c29b86c30d5e 0x1e140aa867f0d02)) (q (w 0x2a7c2c684830eaa 0x1e2401c8797000a 0x4bc495405d800a 0x9ac0a686190f86) (w 0xd840c3882880c3 0x60a030c35b00c2 0x1afc17686f302be 0x196129858d0d76)))))) (q (q (q (q (q (w 0x27fc1a386f70cb1 0x194230860f00e3 0x94c0c2866108f6 0x7242f480610ebe) (w 0x1963b3893f0b1a 0x28ec4ff80af0b79 0x1fe2c68ba1074a 0xa8c13881250f45)) (q (w 0x60402f85b50732 0x1f04139870702be 0x1634330893f0d76 0x1c2041c25503e2) (w 0x20c230860f1476 0x19412a866108f6 0x72423f807f0bd2 0x28a032c93f0b1a))) (q (q (w 0x35c038c5691376 0x1fe284802101b6 0x9f406c80dd00e1 0x1a9438b80a500fe) (w 0x7c40af847b05da 0x94c0c280230cc2 0x16342f480610ebe 0x7242848021127e)) (q (w 0x16cc44b80248047 0xe945ba878f1476 0x9649f858d1742 0x19840f8805f04e5) (w 0x8c3b3825510da 0x24fc2c680650042 0x11fc0e480250bd2 0x1402e87550026)))) (q (q (q (w 0x143c480390f0a 0xc6c0f78ae08043 0xcdc465402384d6 0x32c22b8286804b) (w 0x1e1413481e68073 0x15cc009405d8f2e 0x195a02ec05d0686 0x17e3e086b902ea)) (q (w 0x17602e80cb0041 0x1743aa82870041 0x8c4d58b3680bb 0xb2c56b80310686) (w 0x1cdc15f80208047 0x17602e875500c3 0x1960d08123006d 0x1743aa80390041))) (q (q (w 0x4e3aa80610026 0x2ed2010c0cb0009 0x1a2c009810d1486 0xafc00240398026) (w 0x1d5400980390e6e 0xe61138a12800b 0x1600980050041 0x30a009c32f14a1)) (q (w 0x861158223052a 0x54a02ec3431521 0x345d54005800a 0x1413189b3131a) (w 0x1861228298801b 0x7bc0308269128d 0x143cb826301e2 0x257c14881a70006))))) (q (q (q (q (w 0x55a001c7970ece 0x24ac340817b064a 0x18b2038c00504c6 0x1e5c3c48071001a) (w 0x1e142c68a9f0006 0xe3c487670f2e 0x2cf411e8245036d 0x16d2006c00500da)) (q (w 0x1b7c1b980bf0dca 0x1af400081050de6 0x257c55f87a5005e 0x201c340882d1492) (w 0x2f1c2c6825b02a2 0x1d9c3cb87850ebe 0xe00180018f12 0xa030c061007d))) (q (q (w 0xb6c3404003806a 0x1e243cb82691256 0x288429e4035800a 0x96c46e8a09105a) (w 0x96c33084730656 0x1dd43af858d0ac2 0x1e243b387970002 0x6ca000c0350006)) (q (w 0xe002808704ae 0x1201ac7ed0ee9 0x1dec0a3407181e6 0xd0c3028bab0806) (w 0x1b416c80170052 0x1f0c394407f800a 0x1b2c2158b751506 0x12d44e380a7070e)))) (q (q (q (w 0xb64000807f167a 0x11a03fc00500da 0x724239823700e2 0x1dd42398505090a) (w 0x1d9c00081c900fe 0x9c12e40718f0a 0xb5c24c81730742 0x264410d81170372)) (q (w 0x12c406882a50cca 0x111a013c0050392 0x252c1d5898d093e 0x5ec4958843074a) (w 0x98c1a186051092 0x9a03fc0050f12 0xe1c1d08b751646 0x1f40354027800a))) (q (q (w 0x9c249850308b6 0x1e140e483cb0962 0x17cc485406b8ebe 0x49c09286030c22) (w 0x112c151825104e2 0x11ec23c806b0eda 0x1fc3af804704b6 0x1e243c281c90b1a)) (q (w 0x1c341d8884280d7 0xe3c30286a502f6 0x1e24023804504c2 0x140e4877508e6) (w 0x8fc242845b00a6 0x1ac3ba84730a0a 0x1d9c39b87850392 0x161a022c00100e2))))))) (q (q (w 0x152425d861714be 0x8d2023c1370d36 0xd412d875f01a6 0xdd41d2878f0082) (w 0x400287890392 0x62000c767008a 0x1fc415580931682 0x98c0bf82dc8033)) (q (w 0x1201ac0050586 0xb1403340418bee 0x8bc0024045800a 0x24431d83d280cf) (w 0x6741fe88030506 0x1ae002859d0586 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,0x7302e80f2038),(1,15100993689),(2,180),(3,0x2d413c09c04d826412a05b),(4,0xc304f027013605b),(5,17249059040),(6,0x6a82a413205a),(8,0x9c02e0140078030009),(9,69825095753759),(11,0x6482d4152099),(12,0x3f81d60e706a832416e05b),(16,0xeb07082ec15805a),(17,0x7f82ec16e0a9),(18,0x5e02ec16e0aa),(19,0x1fe0e006a832418a0b6),(20,0xc905b02d4132079),(23,0xca813805c01e),(24,0x7f83a81760b7),(26,0xec075839c16e05a),(28,0x5001c00dc06402f),(29,0x3501880b805b02a813806e01e),(30,0xff07383841aa0c9),(31,15704514650),(32,15772475575),(33,15705211080),(34,0xeb073832416e0a9),(35,0x7f8384190099),(36,0x1ce0e305c02d4150099),(37,0x5e02e00fe06102480fc050018),(38,0x1fc0c905b02d4132079),(40,15704514651),(42,0xe706a83240fe06b),(43,0x7f83ac1ce0c605480e006e032),(44,0x5b02a814803a019),(45,0x73838419205a),(46,0xff07382dc1640a9),(47,0x3f81b809803701700b005001c),(48,0xd506682b80fe05a),(49,0xb6037019c0c4029),(50,0x1d60e106e02ec15c05a),(51,15772475586),(53,0xeb074039c16e0b2),(55,0x3b41d60e705e02d4152099),(57,0x6a026c130095),(58,0x1c20bb05b82d4150099),(61,0xc401b80d804901d80e006e019),(64,0xe706a82d4164095),(70,50033483948105),(71,17114652897),(74,0x31a055029011406e025),(77,0x13806c02e014009c04a01e),(78,0xc205c01c007c032008),(79,0x3d01c0074032008),(82,0x188030817c0b602e),(83,0xd805c027c132094),(84,0x5d82d41520a3),(85,0x7f03980fe03e),(89,0xd805a8274132088),(91,0x16c09804201d80b004401b),(93,0x2f016c0aa04a02100ec058022),(95,0x4680b403e01d80c8054017),(96,0x1b80d806a833416a0a2),(99,14564368480),(100,0xeb06e02ec15c05a),(102,0xe106a82d4152099),(106,0x39c1c00d5064831016a0a8),(111,0x1d80eb07083781b80d806603201540a0),(115,0x3801b80c804201f),(117,0x1fc0e005b82bc12c03b),(118,0xed06e82f81760b2),(119,0xff07003500bc01a),(120,0xd506602d41640a9),(123,8523702346),(126,0x24c0ee07383200a403e01c00dc06402e),(128,0xe106e033c18605a),(132,0x18802700fc076037),(136,0xe706702dc16a0a9),(137,15638003880),(138,15638249672),(140,0xff075039813e09b),(143,0x6f031816e09f),(144,0x1780b505682a4132094),(148,26374594578),(152,0xe706f036016a0b3),(157,0xe006c8350190098),(164,11476992165),(167,0x5b02ac1500a7),(169,120),(179,0xeb073831018605a),(181,0xff07383541920a9),(182,0x75839c16e0a9),(188,0xff05b82c815e0a9),(190,7181344841),(197,8523309103),(198,26039132188),(199,0x1d00b705a82a4146088),(200,0xff075839c1bc0bb),(201,0xde06c026412a089),(208,0xe106e02ec13e05a),(210,0x5f02ec16a0aa),(212,0xfe06102d8154074037),(213,0x1b00aa0500248110062029),(215,0x73832416e0a9),(216,0x1d60e706c02ec16c098),(219,0xcc05a82a4138094),(221,0x1fe0eb073832818c0ba),(222,7181492266),(223,0x1d00e7071037c18c09e),(225,1917027),(226,0x7483601780b50548280132094),(228,2089050),(233,0x6702dc16a096),(234,0x7f02f812c08a03a01700b0056022),(237,7181443151),(247,0x5b82c815e0a9),(250,0x2000be05c02b81500a0),(257,0xe106a832415809c),(258,0xd505e02d4148099),(260,0x7383841aa0cf),(261,0xfe07003500b6049),(262,0x3f819c0aa04e01d80dc03c018),(264,14966972506),(265,0x1d80eb07382ec16a05a),(266,0x75833c19605a),(267,15435939910),(268,0x7083741aa05a),(269,0x1d60e306a82f01700b5),(270,0x70837419a05a),(272,0x6c035813008a03a0160088038012),(273,0x70837415805a),(276,11879669928),(277,15101321306),(278,0x70837c19e05a),(280,0xe106f833815c05a),(281,0xbc05d82c815e09a),(283,13422469189),(284,69825901060143),(285,14966579290),(287,0x70016c0aa014),(291,0x64016c0aa014),(293,0xc205d828813605a),(295,0x6f037013405a),(296,6577299529),(304,5503410211),(308,17047535727),(310,0x70832415c09e),(312,0x6102d814c092020),(315,14966702170),(319,0x7382a4074036),(329,0x3381880aa04e01f80dc04e01e),(330,0xeb06f037019a05a),(331,6107603021),(334,0x2f01760b203f81840b6055),(338,0x1d60d505e02d41640a4),(340,51132458672176),(341,0xeb07383841920b7),(345,0xee075839c1920a6),(347,0x5b01e4072029),(349,0xde05b82d4132067),(350,7181017129),(360,0xc481b0088012),(362,0x18902e0154092029),(368,0x2000e105f02f0152099),(374,0xc6816c0a6022),(410,0x9c03f01d00d805c01e),(449,1941661),(452,4899495972),(454,0x1840bc05c01700b0038019),(466,15705358447),(490,0xe807382d41660a8),(498,1917093),(499,0xc005d02d013005801c),(503,0x1ce0e306a82f01700b5),(521,17046495294),(525,0xeb07102d41640a2),(528,0x7f836018c0ae),(531,0xde0678324132096),(549,15033049161),(558,59379332751396),(564,0x10007f838417c0ae),(584,46734143496233),(617,0xde06c030816e0a2),(633,0x7f82dc16a099),(634,0x6702dc16a099),(661,0x1dc0e706302fc16e097),(678,0x7f83ac1ce0e1),(689,0xbe05c02dc164099),(703,15704514602),(713,0x5e02dc16a0a4),(742,0x5d82d41520a4),(746,0xeb073831814c09e),(770,0x7f82dc16a0a6),(792,46734747705364),(837,17114652855),(848,0xc28108044012),(850,0xc48108044012),(851,0x730154092024),(855,0xcc813805c01e),(859,0xc2013005801c),(862,0xc8813805c01e),(865,0xc2813805c01e),(867,0xc6013805c01e),(887,0xee07583881940ad),(901,3187015),(912,15436079198),(917,0x2000bc05d82e01640af),(918,0x7383841bc0c9),(926,69826169495607),(927,0x6102d81540a4049),(935,0xe706382dc14e09e),(936,50583239729188),(956,0x73832416e099),(966,8523702334),(977,0xc4013805c01e),(978,0x7f01d80e006e016),(982,69826370822199),(983,0x5f02ec16a09a),(987,0x980420148094038012),(997,15772475570),(1007,58829979689010),(1013,0x6a832418c096),(1025,0x5f02dc16a096),(1026,8523571279),(1027,69825498669118),(1028,0x7f82ec16a09a),(1031,14966317118),(1034,0x8d01fc0b403c01d80dc038017),(1046,8523472958),(1050,0x7f03981740b6),(1056,8523669542),(1082,46734747664413),(1103,8523702366),(1107,50583239802953),(1117,0x6e033818806e029),(1131,0x6a82ec16a099),(1134,69825297080375),(1146,46734613487686),(1150,0x5e02ec16e09a),(1157,6577037348),(1171,0x7f01e00ec06e01a),(1172,0xe705f02dc16a0a9),(1173,7382818854),(1175,0x6f036019e0c3),(1178,0x700284136098),(1187,69826371133531),(1196,0xc205e02d814807601d),(1199,69825498406943),(1200,69825498374175),(1213,0x7382ec16e0a9),(1233,0xd505c02d416409d),(1237,17114587310),(1239,0x3e01d80e006e026),(1251,0x6a831016a099),(1253,7181320242),(1255,0x146027012008e045),(1275,59379332751380),(1280,0x1c20b80500264128088),(1287,8523620431),(1293,1458275),(1296,0x7f01c00dc06401f),(1331,13825990843),(1342,0xdc06c035416a099),(1348,0x7683801ba0d4),(1353,8523276335),(1359,8523669551),(1364,0x18401880b8058028),(1370,0x2f01700b502e0154088025),(1375,0x7f01d80e006e026),(1376,0x3b01c00dc04c016),(1392,0x6702dc15c097),(1425,13691756725),(1435,0xff075837819e0be),(1438,0x6e035416a099),(1447,0xe705b82c8152096),(1448,0x73831c17e0b7),(1450,0x73831c16a0b3),(1452,0xff07583a01ce0c9),(1464,15101321390),(1466,1916996),(1468,1916964),(1488,1917037),(1507,0x5d02d80fe03f),(1517,13020602547),(1531,17046560875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438096 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x200c25683410e9d 0x141618263054e 0x47a038c0eb04ee 0x7d203ec3bf0476) (w 0x2c1508139033e 0x1c43bc807d0baa 0xb0c02283bf00b6 0xfc01a8383000a)) (q (w 0xd63b380010f2e 0x16e30c817b0565 0xd43af87ad157e 0x1e5c3b38001007e) (w 0x15400c878e806b 0x6600080350f2e 0xe3409481631215 0x14c4282895900a6))) (q (q (w 0x1de43c2823f0e6e 0x198202ac4730556 0x70c2bf878d05de 0x1543d140718f1e) (w 0x1dd40c588050026 0x11cc03880450e8a 0x1d9c00080190eea 0x1e3a00cc0350f2e)) (q (w 0x1cf43d68abf00b6 0x1d9c00080190ebe 0x10401f40198f2e 0x44a01ac0010f2e) (w 0x14131806b02da 0xd402880010083 0x205201ac7970032 0x5040eb81f9003e)))) (q (q (q (w 0xbe200fc25b017e 0x3f427282ed0282 0x1b7c37586f3003e 0x186435e802f0d8e) (w 0x2afc3d28a21105a 0x96c39e88dd0f5a 0x62c01a875f178e 0x643cb87670002)) (q (w 0x1dd43ef878e8033 0x7242ee816b16b2 0x2940f980ba803f 0x1fac094802d0eea) (w 0x1e41938383084a 0x2b044d785ff00ee 0x1e140bd814f07ee 0x153431c82b30376))) (q (q (w 0x9842c581c30b22 0x1d7c12d81c90cc2 0x352016c3bf0ece 0x11cc3ba803d004e) (w 0x40148737005a 0x96c00f80050392 0x400c868b0ebe 0x2d5402b401f8ece)) (q (w 0x142c581c30cca 0x15c5aa87ca804f 0x7ec5544029800a 0x2de40ed86590d86) (w 0x39c014878f1742 0x1e1422582710072 0x7240138661011e 0x1a2c3af825b034e))))) (q (q (q (q (w 0x6400f876d0ece 0x286c33040278002 0x187c08482f48053 0x1cdc007807b013e) (w 0xe1c35280b7138e 0x2dd415e815d0f6e 0x1f2c3c78ba116f2 0x11ec23c82510eea)) (q (w 0xf54014865b08e6 0x72401387450226 0x64345875f04b6 0x7c3b687670002) (w 0x2b840e94001800a 0x10ac4e3400f800a 0x1425a80f114fa 0x7e108892e8033))) (q (q (w 0x1cda013c22d0461 0x1cda014c7450582 0x1d12016c75f0572 0xc94055402f856e) (w 0x1e5c00082ad0ac6 0x1e2201ac00504c6 0x14dc0068775041a 0xcac34188070a6a)) (q (w 0x1e5c3b387850ebe 0x1c82006c035012e 0x26c2da40358a62 0x85c2c68841139e) (w 0x8e4357871104d2 0x7bc00784330f12 0xf2c1318291034e 0x1e5c3c2876712be)))) (q (q (q (w 0x104c3c44039800a 0x1e5c03080f0807b 0x116002826303de 0x11409d801f09a5) (w 0x98c0f7800f04ee 0x63c3cb8785006a 0xe4002801b022a 0x4006802d001a)) (q (w 0x18645a8852a801b 0x24a45a783250d02 0x14006879704c6 0x4026802c803f) (w 0x71201ac005003e 0x6dc1e281bf0266 0x198c5ed81311646 0x271c00c80a70856))) (q (q (w 0x1403684b5167a 0xea40b380668073 0x62c00883d0808b 0x8dc225895f105a) (w 0x1e145e387750eda 0xab404b80390ece 0x343cb81a70002 0x40168035003e)) (q (w 0x12bc060400d803e 0x80c08a801b031e 0x268c078802b0a3e 0x340018263055a) (w 0x26a001c0050002 0x104c11c892b0216 0x1db413487210d4e 0x10cc13687890f2e)))))) (q (q (q (q (q (w 0x69c0f7800f0066 0x143ba82630522 0xe00687670006 0x4601680cd0009) (w 0x32001c0031069 0x1400181110412 0x8dc0208b748037 0xc00d81af0eea)) (q (w 0x6c008800c8037 0x87414a40118002 0x8ac0028017008a 0xbe40fc8926803f) (w 0x21d436184dd0d6e 0x11cc009808d114e 0x2dd4549882d003e 0x8dc3b6825b0d06))) (q (q (w 0x1e5c3af8bc70eea 0x6c008800d0ece 0xb400280170006 0x109a001c0010036) (w 0x22c27a8325101e 0xab402682630ac6 0x3600287970002 0x4600282bb0f11)) (q (w 0x440248b510b9d 0x1a0c340852d0c32 0xab41318563064a 0xc08987970002) (w 0x40178005001a 0xc00080290006 0x18ec10a86ee8007 0x46013824e801b)))) (q (q (q (w 0x2cdc3c483a51255 0xd0c0bc89ab001e 0x98c02e860502f6 0xd8a009c0050006) (w 0x2cc21081c1068a 0x6dc1bc82050266 0x642158bdb1646 0xab425a8b3d138e)) (q (w 0x1403680030002 0x4e009802c8033 0x1e1200cc0190002 0x11c00dc4730e7e) (w 0xc0e487750eda 0x4c00280170032 0x13cc01740138002 0x1400980030002))) (q (q (w 0x600980010052 0x1418a806f0425 0x4840c981ce8007 0x8ac0108171049a) (w 0x1416c83150976 0xb82009c003022a 0xc01e40198d36 0x25c3c2820b0096)) (q (w 0x1db40d382d9062a 0x1e5c00088d7002e 0x5c0094003800a 0xecc47a4013800a) (w 0x17c38586290ca2 0x9fc308818d1526 0x1a9c22e83890b72 0x21d4027828f02b6))))) (q (q (q (q (w 0x4c239808d048e 0xba43cb8b750006 0x8dc0d382d9062a 0x235c3ba80170eda) (w 0x6a001c0050002 0xc0e4833d0032 0xc5400b87750eda 0xe002800111ae)) (q (w 0xcdc1b282290049 0x4e00282d9062a 0xd8c034812d000d 0x6940a48229051e) (w 0xc540e48809067a 0xb52003c00505b2 0x2a4c06487a30a06 0xfc507876d12c2))) (q (q (w 0x4c395804d0ebe 0xc5413287850016 0x235c3ba874505b2 0x400180070f2e) (w 0x6ac1544017800a 0x37a00cc60f08be 0x12ec115829503d2 0x38c4fb860700ca)) (q (w 0x4281801907ce 0x1db43ba84910ac2 0x6455a87508033 0x134021876d046e) (w 0xc5400b813700ea 0x1c3ba874505b2 0x1400088d70006 0x6a4009875e802f)))) (q (q (q (w 0x1dd417487850016 0xc003879711ae 0x4e00280170002 0x1db4318804f1401) (w 0x4dc03a804d003a 0x1dd400b84730026 0x235c16c8003000e 0x12001c0050002)) (q (w 0xc54002400785ae 0x5e13280048027 0x1200cc28f0009 0x1ebc002401b851a) (w 0x7e1618004803b 0x12010c9a30009 0xfbc002402781e2 0xbe40480048057))) (q (q (w 0x12019c5930009 0x69400240358b9a 0xf605480048073 0x12020c0c10009) (w 0x86c00240438836 0x11e1528004808b 0x12024c2130009 0xccc34140058102)) (q (w 0x464004404b8a76 0x8401780450b4e 0x7240098007007a 0xe2004c0170cca) (w 0xca010c33903d2 0xce00980250292 0x167400b803d0085 0x11601980008087))))))) (q (q (q (q (q (w 0x7c03981490031 0xc00088fd004a 0x5c11980108033 0x1c01586648023) (w 0x6a00fc013002e 0xe400f8149000a 0x251c3c24005867a 0xd9c00382288037)) (q (w 0xe400e893506d2 0xc0058413064a 0x1e0e480010026 0x4045bc8021006d) (w 0xf401a824b02b6 0x4c10c80110342 0x1d1401980628017 0x1634003800b0023))) (q (q (w 0x724000878904d2 0x5c3e5803e800f 0x1c0e487970002 0x9c28f8040800f) (w 0x31c0088017007a 0x1e5c134801b0ac2 0x1e242c680070002 0x2600480008017)) (q (w 0x1d7c45d80470749 0x243a280330292 0x1e242c68013002e 0x4005833d0072) (w 0x2fdc3e5878e8013 0x1c00080170036 0xd2005c7970012 0x46000804307ca)))) (q (q (q (w 0x11406381b100a1 0x1e5c00585610022 0x2400380030002 0x5c0098009000a) (w 0xa4c19a40058002 0x42c21e8841153e 0x1c8413484130b76 0x143ba800105d2)) (q (w 0x1e3c4858d0f2e 0xa740248a890191 0x4c3cb80170f0a 0x1dd40008021000e) (w 0x345334009800a 0x12403280ed0446 0x2e2ce8021002e 0x4009897b0031))) (q (q (w 0x14c0c682d0801b 0x1cdc11b824710ea 0x143ba84730006 0x1b0c3d18b710e5a) (w 0x1d7c0258a93100a 0x84004800b001a 0x1c0008797000a 0x7dc09e81d4800f)) (q (w 0x3dc44f878d043e 0x1e3c5bc8b750afe 0x1e5c00082e9000e 0xec007875e800f) (w 0x14b42978533166e 0x1dd43c280ef0a0a 0x11a2004c78f0392 0x1e3c01080090d36))))) (q (q (q (w 0x401780b5067a 0xcf418181d1037a 0x163400080170026 0x2e23980588013) (w 0x1400380090f11 0x2d429680ee8013 0x4017808f0322 0x2600280070012)) (q (w 0x119436385050139 0x195432c861f0c42 0x1c740fd86b1002a 0x97c11086a10f6e) (w 0x1d7c09f838f012a 0x2de45ba817d1396 0x243c780311742 0x11cc00082e90016))) (q (w 0x1dd40018737052e 0x1600381c9000a 0x1401480230059 0x54c00380030002) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2474100 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 0x7303680cc05a) (lf 155653) (lf 155653)) (lf 0x1d00b805802a414c0a4) (lf 0x6783341960c3) (lf 7449747505)) (node (lf 270353) (lf 3959873587) (lf 0x2a405a02a014c084012) (lf 3195163)) (node (lf 88520954912905) (lf 12416622745) (lf 69825364451407) (lf 12483338298)) (node (lf 11476967587) (lf 5033730115) (lf 0x77839c18e0a7) (lf 92369177608216))) (node (node (lf 172037) (lf 0x7582ec1560a3) (lf 663629) (lf 0x8003e41d00b8)) (node (lf 10403111059) (lf 3825639475) (lf 14899937478) (lf 3195197)) (node (lf 0x6d827c136093) (lf 0x5f02ec1640aa) (lf 0x7f837c1b609f) (lf 17046741118)) (node (lf 0x49006802c0140094044004) (lf 0x5100a804c0240114084004) (lf 61030076801067) (lf 0x6a02a00a8028))) (node (node (lf 0x420090018008002400c004) (lf 0xec05802b41540a4) (lf 7449731143) (lf 0x8003fc1bc0be)) (node (lf 0x6a82d4132095) (lf 0x3e01c00dc064026) (lf 0x7083641aa0c9) (lf 3178833)) (node (lf 4228112407) (lf 69823216672799) (lf 0x10007083781a00a0) (lf 14228185172)) (node (lf 0x5b82a414e0a3) (lf 0x73833c1920c7) (lf 15906717900) (lf 0x7f02d00fc034))) (node (node (lf 1679533) (lf 12819226791) (lf 5436448841) (lf 3195149)) (node (lf 12282175639) (lf 66524279136281) (lf 14899962010) (lf 1105925)) (node (lf 0x1200108078030010) (lf 0x7f82fc17609f) (lf 802884) (lf 12080783412)) (node (lf 31338833158153) (lf 0x74832418e0c5) (lf 69826438324271) (lf 0x7c02e80f003a)))) (node (node (node (node (lf 1204357) (lf 0x7303800cc060) (lf 1204357) (lf 1204357)) (lf 0x1d00b805802a4148088) (lf 0x7583341960c3) (lf 655408)) (node (lf 1319057) (lf 3959840787) (lf 5704818709) (lf 3178789)) (node (lf 0x1b00b8050026412c094) (lf 0x7c82e416a099) (lf 0x70837c1b60cf) (lf 14228168788)) (node (lf 12013854883) (lf 13356277955) (lf 0xee074039c18c0a6) (lf 0x640260090018))) (node (node (lf 1220741) (lf 1417261) (lf 15906480331) (lf 0x10007c83a01b00b8)) (node (lf 1220629) (lf 3825639445) (lf 0x6f036018c096) (lf 3350935)) (node (lf 0xda04f0270136092) (lf 0xbe05d82c815409a) (lf 1843297) (lf 10201653272)) (node (lf 0xac0540294144084) (lf 0x6a83341920c5) (lf 0x7783b41d60e3) (lf 0x7502a00d4028))) (node (node (lf 0x190098048022410c084) (lf 7449485359) (lf 14966989007) (lf 17249067257)) (node (lf 0x1a80b404e0254124084) (lf 0x5f82dc14e097) (lf 0x6c8354192099) (lf 3277149)) (node (lf 10805829783) (lf 12819325103) (lf 843875) (lf 15033491552)) (node (lf 0x7382dc1520a7) (lf 15503777987) (lf 7449960551) (lf 0x6d02d80b4036))) (node (node (lf 1302673) (lf 1450033) (lf 0x68833c19a0c9) (lf 3326221)) (node (lf 0x16c09e04c025c124086) (lf 66524279021593) (lf 6510305365) (lf 1187845)) (node (lf 15100813471) (lf 12819308705) (lf 1892455) (lf 14227767313)) (node (lf 0x3801800a404c008) (lf 0x7483441920c5) (lf 0x7f83bc1d60e7) (lf 0x7003200c0048)))) (node (node (node (node (lf 1335431) (lf 0x7503980d4066) (lf 1335431) (lf 1335431)) (lf 0x5d82bc15a0ab) (lf 0x75836c19e0cb) (lf 6577340466)) (node (lf 1543675923) (lf 12148170899) (lf 0x6c0354188094) (lf 3211559)) (node (lf 0x11a01d0078036012) (lf 0x7c82e4152099) (lf 17114603743) (lf 15033475168)) (node (lf 0x1c40b205502981480a3) (lf 15235342531) (lf 0x74839c1920a9) (lf 0x7302600cc018))) (node (node (lf 188423) (lf 401453) (lf 0xec06803341940c4) (lf 8523726910)) (node (lf 46732801155093) (lf 0x5c02d41640a4) (lf 16711885013) (lf 3293509)) (node (lf 10805813397) (lf 0x9e00e806802c) (lf 53332622835744) (lf 12080701492)) (node (lf 56627600613411) (lf 0xd4066032018a084) (lf 0x7783ac1c60ab) (lf 0x5d02d0074034))) (node (node (lf 1286289) (lf 7449600047) (lf 16040714443) (lf 3162371)) (node (lf 30238650343447) (lf 0xbe05c02dc14c096) (lf 0x7c83841b2099) (lf 3162479)) (node (lf 12819095707) (lf 12819292319) (lf 7181492323) (lf 15704580202)) (node (lf 0x7382dc15e0a7) (lf 44535120453701) (lf 8523735143) (lf 0x7c02d80f0036))) (node (node (lf 1433735) (lf 11879702697) (lf 0xd10670330190090) (lf 3260687)) (node (lf 0x3800c8058028008) (lf 0x7c82e416e0b5) (lf 794709) (lf 10201636888)) (node (lf 0x1c00a104f0270130090) (lf 0x5f02e01600a0) (lf 60480052314150) (lf 15033573472)) (node (lf 0x5c82c41520a7) (lf 0x1b00d00648318188088) (lf 0x7f83bc1d60af) (lf 0x7f03200fc048)))) (node (node (node (node (lf 1597603) (lf 0x7f03a80fc06a) (lf 1597603) (lf 1597603)) (lf 0x7582ec15a0ab) (lf 0xea06d03381980cb) (lf 0x8083e41d20d9)) (node (lf 0xa403200d0058028013) (lf 12550824099) (lf 14967054535) (lf 3309867)) (node (lf 0x5d8274136093) (lf 0x5f82ec1660ab) (lf 14967070927) (lf 15704563818)) (node (lf 3557072931) (lf 5704818755) (lf 0x7483981900a8) (lf 98967321215016))) (node (node (lf 1237127) (lf 15906218155) (lf 6376005711) (lf 0x8083fc1be0bf)) (node (lf 0x6a827412a093) (lf 0x5c02d4148094) (lf 15101272217) (lf 3162443)) (node (lf 4228128799) (lf 69823216705591) (lf 0x8083841b20a1) (lf 12483354682)) (node (lf 56628540203047) (lf 0x67832418e0c3) (lf 0xee07603ac1c40aa) (lf 0x7002d00c0034))) (node (node (lf 1417349) (lf 16040468655) (lf 0x1dc0de068033c1940c6) (lf 3227907)) (node (lf 0x5b826412e093) (lf 31339772813337) (lf 6107586635) (lf 3252619)) (node (lf 14966841503) (lf 0x5f82ec16e0af) (lf 15772442819) (lf 17046757502)) (node (lf 0x1cc0b6057029c144086) (lf 0x500248118088008) (lf 8523735087) (lf 0x6d02e80b403a))) (node (node (lf 1695919) (lf 3691421747) (lf 5704933443) (lf 3162391)) (node (lf 84122774184073) (lf 0x5c82dc152099) (lf 1826911) (lf 12080685108)) (node (lf 3422855203) (lf 0x10005f02e01600a0) (lf 0x7783a41ce0c7) (lf 15704662122)) (node (lf 0x7482c41520a5) (lf 0x1d00d80680324188088) (lf 0xfe07783a81cc0ae) (lf 0x7503500d4054))))) (node (node (node (node (node (lf 286739) (lf 0x7503680d405a) (lf 286739) (lf 286739)) (lf 0x1d00b00548298148088) (lf 0x6d833c19a0cb) (lf 901200)) (node (lf 401425) (lf 3691405347) (lf 1744981) (lf 3178785)) (node (lf 0x6c8284132095) (lf 16711622837) (lf 69825364451359) (lf 13422362629)) (node (lf 12013838499) (lf 5570601027) (lf 0xee074039c1c40c6) (lf 98966247473176))) (node (node (lf 303109) (lf 0xba05702b01560a2) (lf 630853) (lf 0x8003e41b00b8)) (node (lf 12013723795) (lf 3557187621) (lf 0x6f036018c096) (lf 3277117)) (node (lf 0x6d82ec13e09b) (lf 0x5f02ec16409a) (lf 17114587343) (lf 1187847)) (node (lf 99517145063587) (lf 0x66832418a0c3) (lf 60480320979018) (lf 0x6d02a00b4028))) (node (node (lf 0x420090028008002400c004) (lf 1433647) (lf 7449862223) (lf 0x10007f83b81bc0be)) (node (lf 0x6a82d413a095) (lf 0x3e01c00dc064016) (lf 0x7c83841b20d5) (lf 3211601)) (node (lf 6375596055) (lf 0x27c03f01d00d805c01e) (lf 0x2000e106f03601a00a0) (lf 14630469639)) (node (lf 0x7382a414e0a3) (lf 15503794375) (lf 15906717868) (lf 0x5d02d8074036))) (node (node (lf 0xcc0560270120084) (lf 16040452263) (lf 6510223437) (lf 3244301)) (node (lf 10671546515) (lf 31339638497305) (lf 0x6f036c19409a) (lf 1089543)) (node (lf 0x120030008403c010) (lf 0x7f82fc16e0af) (lf 802852) (lf 12215001142)) (node (lf 0x700300148098048008) (lf 0x7483441920c7) (lf 69826438291535) (lf 0x7f02e80fc03a)))) (node (node (node (node (lf 1335429) (lf 0x7503800d4060) (lf 1335429) (lf 1335429)) (lf 58827831861283) (lf 0x75836c19a0cb) (lf 811091)) (node (lf 1450129) (lf 12282405043) (lf 46734747664404) (lf 3195173)) (node (lf 0x1b00b804c8258128088) (lf 12416524441) (lf 0x7f83841be0db) (lf 14630469637)) (node (lf 15235080355) (lf 13624713411) (lf 0xee073838818c0a6) (lf 0x6a02600a8018))) (node (node (lf 1351813) (lf 3020251173) (lf 14027432133) (lf 2089087)) (node (lf 29138736029715) (lf 3557072917) (lf 14899789974) (lf 3178821)) (node (lf 0xda05d027813809b) (lf 483381) (lf 6510338129) (lf 11274616839)) (node (lf 0xb40540294144084) (lf 0xcc0640314184084) (lf 0x7783b41d60cb) (lf 0x7c02a00f0028))) (node (node (lf 0x1900a8048022410c084) (lf 7449468971) (lf 16040730831) (lf 17249067233)) (node (lf 0x1a80b404e026012a084) (lf 0xbe05c02dc1640a6) (lf 0x7c83641aa099) (lf 3162463)) (node (lf 12819112095) (lf 12819325087) (lf 876643) (lf 15435874311)) (node (lf 0x5b82bc14e0a3) (lf 15503843527) (lf 8523735147) (lf 0x7002d80c0036))) (node (node (lf 1433745) (lf 3288703017) (lf 0x70834419e0cd) (lf 3162383)) (node (lf 1253401) (lf 12416639157) (lf 794715) (lf 1089553)) (node (lf 10805813401) (lf 17248542905) (lf 60480052543558) (lf 14228267092)) (node (lf 0x3801800a4048008) (lf 0x7483641920c5) (lf 0x7783ac1ce0cf) (lf 0x7303200cc048)))) (node (node (node (node (lf 1597575) (lf 0x7c03980f0066) (lf 1597575) (lf 1597575)) (lf 0x7582bc15a0ab) (lf 0x75836c1960c3) (lf 1859763)) (node (lf 1812111379) (lf 12550856883) (lf 14497259668) (lf 3227943)) (node (lf 0x11a02d0078036012) (lf 1531963) (lf 15101321375) (lf 15435874309)) (node (lf 1351717) (lf 0xe206503181880c3) (lf 0x7c83a41920a9) (lf 0x7502600d4018))) (node (node (lf 319495) (lf 368677) (lf 1695823) (lf 8523595838)) (node (lf 0x22805401a0054024004) (lf 0x5c02d4164094) (lf 14564368537) (lf 3162439)) (node (lf 87971467575444) (lf 1564735) (lf 0x8083841be0d9) (lf 12214255623)) (node (lf 56628003282983) (lf 1630279) (lf 0x7783ac1960ab) (lf 0x6402d0090034))) (node (node (lf 1417361) (lf 11879702699) (lf 14966972615) (lf 3187075)) (node (lf 0x22c01e00c005c024006) (lf 0xbe05b82c814c096) (lf 0x7c8364192099) (lf 3285391)) (node (lf 14966579355) (lf 17114325175) (lf 15772475619) (lf 16643981319)) (node (lf 0x16c0ae054029c144086) (lf 44535120437257) (lf 7449927759) (lf 0x7f02d80fc036))) (node (node (lf 1695879) (lf 11879686313) (lf 0xe00688338198090) (lf 3293455)) (node (lf 0x38010006402c008) (lf 12416639145) (lf 794701) (lf 11274616837)) (node (lf 1335331) (lf 0x8002f81700b0) (lf 0x7783a41ce0e3) (lf 15435874321)) (node (lf 0x7482c41520a7) (lf 0x1d00d00648318188088) (lf 0x7f83bc1ce0cf) (lf 0x6d03500b4054)))) (node (node (node (node (lf 0xc2051024810c084) (lf 0x7f03e00fc078) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 0x5d82bc1560a3) (lf 1679437) (lf 0x8083e41d20b9)) (node (lf 10134659219) (lf 12550824083) (lf 14967054487) (lf 3178801)) (node (lf 0x6d8274136093) (lf 0x5f82ec16609b) (lf 17114587355) (lf 16643981317)) (node (lf 3020234789) (lf 5167980613) (lf 0xf807483981900a8) (lf 0x5b02a006c028))) (node (node (lf 1368199) (lf 11879686309) (lf 7449747535) (lf 0x7f83bc1be0bf)) (node (lf 0x6a82d412a093) (lf 1499191) (lf 16711885001) (lf 3195211)) (node (lf 6375612447) (lf 69823216705583) (lf 0x10007083781b00d0) (lf 13422362631)) (node (lf 0x4980cc02e014009c044006) (lf 13490512067) (lf 0xee07603ac1940aa) (lf 0x7302d00cc034))) (node (node (lf 1679493) (lf 11745452199) (lf 1712209) (lf 3350935)) (node (lf 10268893331) (lf 66524279136309) (lf 0x5e02d814809401a) (lf 3187075)) (node (lf 0x1bc0be050027c134096) (lf 0x5f82ec16e09f) (lf 15772442787) (lf 10201735192)) (node (lf 1384489) (lf 40136872591368) (lf 69826438324327) (lf 0x7002e80c003a))) (node (node (lf 0xce0570278120086) (lf 3959857203) (lf 5704933395) (lf 3211543)) (node (lf 0x5c826412e095) (lf 0x7c82e416e0a9) (lf 69825498701915) (lf 12214255621)) (node (lf 6644080675) (lf 0x8002e01600a0) (lf 0x7783a41ce0a7) (lf 16644186232)) (node (lf 0x7482e41520a5) (lf 1663051) (lf 0xef075039819c0ae) (lf 0x7c03500f0054))))) (node (node (node (node (node (lf 548899) (lf 0x7c03680f005a) (lf 548899) (lf 548899)) (lf 0x1d00b80548298148088) (lf 0x75833c19a0cb) (lf 901168)) (node (lf 663569) (lf 3691405331) (lf 5704933445) (lf 3211553)) (node (lf 0x1700a004c8258128088) (lf 0x5c82d4152099) (lf 0x2bc06002f816809c01e) (lf 13422862408)) (node (lf 15235063971) (lf 6644342851) (lf 0xee074039c1c40a6) (lf 0x5b026006c018))) (node (node (lf 565253) (lf 0xea05702b01560a2) (lf 14027432139) (lf 0x7c83a01b00b8)) (node (lf 12013756563) (lf 29140480991253) (lf 14899937430) (lf 3162431)) (node (lf 0x6d82ec136093) (lf 0x5f02ec15409a) (lf 17114587295) (lf 1187975)) (node (lf 99517413499043) (lf 0x6a832418a0c3) (lf 60480320978986) (lf 0x7002a00c0028))) (node (node (lf 0x6482a4132089) (lf 3288719399) (lf 14027448523) (lf 0x7f83b81bc0be)) (node (lf 0x16809c04c0254124084) (lf 0x3801b80c804c016) (lf 0x7083641aa099) (lf 3162451)) (node (lf 6375858207) (lf 0x27c07e01f80e805c01e) (lf 0x10007083601a00a0) (lf 14630838362)) (node (lf 0x5b82bc1520a7) (lf 13893165251) (lf 15906472108) (lf 0x6402d8090036))) (node (node (lf 647199) (lf 16040583343) (lf 6510223433) (lf 3260685)) (node (lf 12282159251) (lf 66524279119913) (lf 14698496154) (lf 1106053)) (node (lf 10805829785) (lf 0x7f82fc16e09f) (lf 6577225764) (lf 12483436602)) (node (lf 0x3801800a404c024) (lf 0x7483641920c7) (lf 69826438291503) (lf 0x6a03200a8048)))) (node (node (node (node (lf 1597573) (lf 0x7c03800f0060) (lf 1597573) (lf 1597573)) (lf 0x25403a01700b0056022) (lf 0x6d833c1960c3) (lf 811059)) (node (lf 1712273) (lf 12550840499) (lf 0x6c835418a095) (lf 3227941)) (node (lf 0x1b00b8050026412c088) (lf 16711622825) (lf 0x70837c1b609f) (lf 14630821978)) (node (lf 12013887651) (lf 15235326147) (lf 0x7c83a41ce0c9) (lf 0x6d02600b4018))) (node (node (lf 1613957) (lf 368683) (lf 15906513101) (lf 69826438225983)) (node (lf 46730922074131) (lf 0x3801a80c8048014) (lf 15101272277) (lf 3195205)) (node (lf 10805813403) (lf 483373) (lf 6510338081) (lf 11275395112)) (node (lf 0xb40560294144084) (lf 0xd40640314184084) (lf 0x7783b41d60ab) (lf 0x7f02a00fc028))) (node (node (lf 630829) (lf 4228243495) (lf 13893198023) (lf 17249018081)) (node (lf 1237015) (lf 0xbe05c02dc164096) (lf 0x7c83841b20c9) (lf 3277151)) (node (lf 14966595743) (lf 17114325179) (lf 811075) (lf 15436144742)) (node (lf 0x7382bc14e0a3) (lf 0x1cc0ce064031c184086) (lf 7449960527) (lf 0x7302d80cc036))) (node (node (lf 1695889) (lf 0x26003101700b0050010) (lf 0x70834419e0c9) (lf 3211535)) (node (lf 18143619768329) (lf 0x5c82dc16a0a9) (lf 745557) (lf 1187973)) (node (lf 15100813469) (lf 17248542897) (lf 60480052543526) (lf 14630920282)) (node (lf 97318121824421) (lf 0x7483641a20c9) (lf 0x7783ac1ce0af) (lf 0x7503200d4048)))) (node (node (node (node (lf 1335443) (lf 0x7f03980fc066) (lf 1335443) (lf 1335443)) (lf 0x5d82b41560a3) (lf 0xda06703301960c2) (lf 1851570)) (node (lf 1812127763) (lf 12282388643) (lf 0x6c0354188094) (lf 3162411)) (node (lf 0x5d827c13a09b) (lf 4228341803) (lf 0x7f83841be0cf) (lf 15436128358)) (node (lf 29139809902627) (lf 1613893) (lf 0x7c03a41cc0c8) (lf 0x7c02600f0018))) (node (node (lf 581639) (lf 11879686315) (lf 5436465227) (lf 0x8083fc1de0df)) (node (lf 99516071190675) (lf 0xb805a82c8148094) (lf 15101272265) (lf 3211591)) (node (lf 1302559) (lf 34638576148527) (lf 0x8083841be0d1) (lf 12214919222)) (node (lf 56628540153895) (lf 0x28c04e024011c084006) (lf 0x75838c1960ab) (lf 0x6a02d00a8034))) (node (node (lf 1679505) (lf 11879702695) (lf 16040714439) (lf 3195139)) (node (lf 0x22c03600f005c024006) (lf 1515577) (lf 0x1f00e006c8350190098) (lf 3309935)) (node (lf 12819095703) (lf 17114325167) (lf 15504007363) (lf 16644104312)) (node (lf 0x1cc0ae054029c144086) (lf 43985364631620) (lf 7449927727) (lf 0x6402e809003a))) (node (node (lf 1433759) (lf 0xb105702b0150090) (lf 0xe00688330190090) (lf 3326223)) (node (lf 0x380100064028008) (lf 12416639129) (lf 696397) (lf 11275378728)) (node (lf 2617548835) (lf 0x8002f81700a0) (lf 0x74839c1c60c7) (lf 15436226662)) (node (lf 0x7482e41520a7) (lf 0x1d00d80648318188088) (lf 0x7f83bc1ce0af) (lf 0x7003500c0054)))) (node (node (node (lf 1089541) (lf 0x7582bc1560a3) (lf 5167996997) (lf 0x7c83a41b20b9)) (node (lf 10403094675) (lf 0x1740b605a02cc144092) (lf 14564253847) (lf 3211569)) (node (lf 0x6d82ec13a09b) (lf 0x5f82ec15609b) (lf 14967070879) (lf 16644087928)) (node (lf 3557105701) (lf 5704851525) (lf 0x7c03a41900a8) (lf 0x5d02a0074028))) (node (node (lf 1630343) (lf 15906250925) (lf 6375989323) (lf 0x8003fc1dc0de)) (node (lf 99516339658901) (lf 34638441930791) (lf 14564270233) (lf 3293515)) (node (lf 2080595991) (lf 69823216705567) (lf 0xe106f03601a00a0) (lf 13422878792)) (node (lf 0x4980cc036017009c044006) (lf 0x73832418e0c3) (lf 0xec07583881940aa) (lf 0x7502d00d4034))) (node (node (lf 1417373) (lf 12819226795) (lf 5436465225) (lf 3227913)) (node (lf 0x5b827c132097) (lf 31339772715033) (lf 0x6f836c19609b) (lf 3219847)) (node (lf 1318945) (lf 0x7f82fc1760b7) (lf 0xea073038c1840a2) (lf 11275477032)) (node (lf 26940786663461) (lf 43985364631560) (lf 61030076833839) (lf 0x7302e80cc03a))) (node (node (lf 1187857) (lf 3557187619) (lf 6107586627) (lf 3227927)) (node (lf 88520954929289) (lf 0x7c82e416e099) (lf 69825498701903) (lf 12214902838)) (node (lf 2886000675) (lf 1597507) (lf 0x74839c18e0a7) (lf 17046683665)) (node (lf 0x7482e41620a9) (lf 0x29405a0270130096042) (lf 0xfe07783a819c0ae) (lf 0x7f03500fc054))))) (node (node (node (node (node (lf 0x204042011004800c004) (lf 0x7f03680fc05a) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 0x1d00b805802a414c088) (lf 0x6d83341960c3) (lf 7382630448)) (node (lf 1187977) (lf 3959840803) (lf 46734814781461) (lf 3277089)) (node (lf 0x1b00a004c8258128088) (lf 0x7c82e416a0a9) (lf 15101321435) (lf 14227767301)) (node (lf 11476983971) (lf 5033746499) (lf 0xe8073838818c0a6) (lf 0x5d0260074018))) (node (node (lf 1122437) (lf 0xea05d02b01560a2) (lf 13758980293) (lf 0x10007c83a01b00b8)) (node (lf 0xb204d0258128093) (lf 3825639461) (lf 14497136790) (lf 3277119)) (node (lf 0xba04f0270136092) (lf 0x5d82c815409a) (lf 0x1fc0e006f836819c09e) (lf 10200743943)) (node (lf 99517413531813) (lf 0x6a833418a0c3) (lf 58830449360938) (lf 0x7302a00cc028))) (node (node (lf 0x150098048022410c084) (lf 4228259887) (lf 14027448519) (lf 0x8083fc1f20e1)) (node (lf 0x1a809c04c0254124084) (lf 0x3e01b80c804c016) (lf 0x7c83641aa0c9) (lf 3195229)) (node (lf 10805829787) (lf 12819325111) (lf 1859683) (lf 15033171975)) (node (lf 0x7382bc1520a7) (lf 0x73833c18e0c3) (lf 1957999) (lf 0x6a02d80a8036))) (node (node (lf 0x21c04e0170078020006) (lf 0x1dc0be05802bc1540a6) (lf 0x5400c00510270130090010) (lf 3293453)) (node (lf 12282224791) (lf 66524279119897) (lf 0x6f036c19409a) (lf 139269)) (node (lf 0x70828413e099) (lf 0x1fc0bf05d02d815c09e) (lf 557092) (lf 13422960712)) (node (lf 0x380148098048008) (lf 0x74832418e089) (lf 0x5b80fc06f035019809c02e) (lf 0x6d03200b4048)))) (node (node (node (node (lf 1204359) (lf 0x7f03800fc060) (lf 1204359) (lf 1204359)) (lf 0x25406a01700b0056022) (lf 0x75833c1960c3) (lf 679987)) (node (lf 1204243) (lf 12148170915) (lf 14497259716) (lf 3162407)) (node (lf 0x1b00b80500264128088) (lf 16711622809) (lf 15101321423) (lf 15033171973)) (node (lf 15235113123) (lf 13624729795) (lf 0x7c83a41ce0a9) (lf 0x7002600c0018))) (node (node (lf 73735) (lf 3288703013) (lf 15906480325) (lf 8523726942)) (node (lf 46732801122323) (lf 99517816152213) (lf 14564368585) (lf 3227973)) (node (lf 10537361557) (lf 434221) (lf 6510223393) (lf 12080021511)) (node (lf 1368103) (lf 0xd40660314184084) (lf 0x7683ac1c60ab) (lf 0x5b02d006c034))) (node (node (lf 0x10c02600b0020004) (lf 7449468967) (lf 14966972619) (lf 0x8083f81f00e0)) (node (lf 30238247673875) (lf 0xb805b82c814c096) (lf 0x708364192099) (lf 3318163)) (node (lf 10671579287) (lf 12819292335) (lf 811043) (lf 15704342535)) (node (lf 0x7382dc14e0a3) (lf 1646665) (lf 7449960495) (lf 0x7502d80d4036))) (node (node (lf 1302663) (lf 11879702701) (lf 0x70834419a0c9) (lf 3244303)) (node (lf 0x38010006402c014) (lf 0x5c82dc16a099) (lf 745549) (lf 10200743941)) (node (lf 15100813465) (lf 17248493745) (lf 56631426072614) (lf 15033171985)) (node (lf 0x7482a414e0a5) (lf 0x1d00d8068032418c0c4) (lf 0x7f83bc1d60cf) (lf 0x7c03200f0048)))) (node (node (node (node (lf 1597587) (lf 0x7c03a80f006a) (lf 1597587) (lf 1597587)) (lf 0x7582b41560a3) (lf 0xea06703301960c2) (lf 2039929)) (node (lf 5570224147) (lf 12282388627) (lf 14295793812) (lf 3195179)) (node (lf 0x6d827c13a09b) (lf 0x3e01d80c805401a) (lf 0x7f83841be09f) (lf 15704342533)) (node (lf 2751766563) (lf 4899512387) (lf 0x7c03a41cc0a8) (lf 0x7f02600fc018))) (node (node (lf 1122439) (lf 11611234469) (lf 5436465223) (lf 0x8083fc1de0bf)) (node (lf 0x6a826412a093) (lf 99517749035156) (lf 16711950553) (lf 3342663)) (node (lf 2214846487) (lf 34638576148511) (lf 0x8083841be0a1) (lf 12482723847)) (node (lf 56628540137507) (lf 0x28c066027011c084006) (lf 0xee07603ac1c40ca) (lf 0x6d02d00b4034))) (node (node (lf 1286277) (lf 12819243183) (lf 16040845519) (lf 3219847)) (node (lf 87421443301523) (lf 31339772813353) (lf 1794139) (lf 3342703)) (node (lf 14966579351) (lf 17114325151) (lf 15504007331) (lf 17046683655)) (node (lf 0x1cc0b605702a014e086) (lf 0x500248118088008) (lf 8523735119) (lf 0x6a02e80a803a))) (node (node (lf 1695903) (lf 1466419) (lf 6107603027) (lf 3227925)) (node (lf 88520954929301) (lf 16711622839) (lf 0x15c03001680a804c) (lf 12080021509)) (node (lf 2885984291) (lf 0x8002f81600a0) (lf 0x74839c1c60a7) (lf 15704342545)) (node (lf 0x7482a414e089) (lf 0x1d00d8068032418c088) (lf 0xfe07783a81cc0ce) (lf 0x7303500cc054)))) (node (node (node (lf 73733) (lf 0x7582ec15e0ab) (lf 5436448837) (lf 0x8003e41d00d8)) (node (lf 12013707411) (lf 1482805) (lf 14966907031) (lf 3309873)) (node (lf 0x5d827c136093) (lf 0x5d82cc15609b) (lf 0x7f837c1b60cf) (lf 17046683653)) (node (lf 3557138469) (lf 5704884293) (lf 1925227) (lf 0x6402a0090028))) (node (node (lf 40134926082057) (lf 15906218149) (lf 6375989319) (lf 0x8003fc1dc0be)) (node (lf 0x6a8274132095) (lf 34638307581975) (lf 16711884953) (lf 3342667)) (node (lf 4228112411) (lf 69823216672815) (lf 0x10007083781b00a0) (lf 14227767303)) (node (lf 96218610196643) (lf 13893181639) (lf 0xee07583881940aa) (lf 0x7c02d00f0034))) (node (node (lf 1679517) (lf 16040452267) (lf 6510223439) (lf 3178765)) (node (lf 10671562903) (lf 66524279136297) (lf 14899962058) (lf 57349)) (node (lf 53328528793625) (lf 0x7f82fc1760af) (lf 6644342821) (lf 12080021521)) (node (lf 26940786647049) (lf 43985364615176) (lf 69826438324303) (lf 0x7502e80d403a))) (node (node (lf 139273) (lf 3557187603) (lf 6107586579) (lf 3162395)) (node (lf 0x5c826412e089) (lf 12416622761) (lf 69825498701855) (lf 12482723845)) (node (lf 11208532131) (lf 4765294659) (lf 0x77839c1c60a7) (lf 17046839422)) (node (lf 0x1700b00548298148088) (lf 0x29406a0270130096042) (lf 0xfe077839819c0ae) (lf 0x7003680c005a))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2076093800900c5 0x161a40fc1a30569 0x38425348218392 0xe341c585b69047) (w 0x209e3368066904b 0x1b7433648298cae 0x20ae00380670caa 0xe4a416c1b70372)) (q (w 0xf0c250482f881a 0x20ce19c86309063 0xc8a410c6131041 0x147c26f4835851a) (w 0x202241cc411106f 0x1b6c360483b8ade 0x1b6c32f46c18cd6 0x1c41ec04f0ca2))) (q (q (w 0x15642ad801a907f 0x156420985bc9083 0x211632880069087 0x1982423c5c90ad9) (w 0x212e02788498cae 0x17bc03d466d8cda 0xa6c00d484d8be2 0x67c41e484f8532)) (q (w 0x154c30a483d800e 0x214e0da82c090a3 0x138242ac34b0645 0x2a41564857824a) (w 0xd84292864490b3 0xd841af807a90b7 0x217e2e4880890bb 0x1034031821100f5)))) (q (q (q (w 0x218608e8123080e 0x86c031840300f5 0x48c430801b042a 0x1ea430c11d024a) (w 0x152c2d1486384ca 0x70c2c7858690cb 0x21a62a585a490cf 0x218a435c2210b7d)) (q (w 0x1b6c355486388aa 0x12c425246ab8d72 0x19542a6800690db 0x15242b146578cae) (w 0x9e416b82ac90df 0xa2c17882ce90e3 0x12d4288854290e7 0x12bc25348758c96))) (q (q (w 0x21e623b848a90ef 0x161a43dc5510c21 0x182c2b2487d8786 0xab437b487f8916) (w 0xf0c43b48818606 0x221617b86229107 0x221e01180210559 0x1b64349488984f6)) (q (w 0xa5c14a801a8d27 0x8c2a485649117 0x223e389888d804a 0x18c2448c51b0955) (w 0xc1c31248938ba2 0x7c23283de912b 0xbb41674897804a 0xf6c38148998516))))) (q (q (q (q (w 0x227620984e69137 0x12aa44fc8770e05 0x7c0f348a18a3a 0x221c37b48a38046) (w 0x229628884a4910f 0xbac16648a7895a 0x13e425248a98516 0x22b627d86329157)) (q (w 0x1882457c34d1069 0x9e415648b18c92 0x187a459c0230042 0xc0c31048b58976) (w 0x22e627c8632916f 0x12c445dc30d0c49 0x940108878917b 0x22fe258862290f3))) (q (q (w 0x9840ea817f0561 0x1b8414588731152 0x12c431248c185ee 0x2316326861e9187) (w 0xc3431048c7896e 0x232e32488c98b1e 0x139a466c3a7091d 0xb32467c5190822)) (q (w 0xb32468c28b05e2 0x78c37948d38526 0x2356200839283c7 0x1ea340c6dd0d01) (w 0x110c31848d78a46 0x164c44a48d98c66 0x19fe36d867e91b7 0x123a46ec8b90949)))) (q (q (q (w 0xf0c25448df8752 0x238e278870691c3 0x8c01088810c45 0x239628384a49103) (w 0x18ba473c8790e16 0xc0c31148e989f2 0x23b621d862e91d7 0x19a477c4fd0a62)) (q (w 0x1ea478c5d70bb2 0x72444c48f384c2 0x23d61e185829133 0x18f247bc3d70e05) (w 0x23ee29188f98be6 0x15b2469c34711a5 0x15ba47ec5490ba2 0x15242b548ff8a92))) (q (q (w 0x22a2481c5d11203 0x178c317490586a6 0x24262e8862e920f 0x1c4a485c1250651) (w 0x129c27c83c31212 0x11941eb490d90da 0x129c1d9890d0e06 0x19343878025003e)) (q (w 0x1c3c47186490e3e 0x1c3a486c0cd0c9a 0x243e25b84b111c6 0xe241e6490d921a) (w 0x1bec13c88809223 0x243447586f7110a 0x230437b4881921e 0x1bcc16e82e30df6)))))) (q (q (q (q (q (w 0xecc44d858d0b26 0x9400f84a70c4a 0x334440890f05aa 0x230623285309103) (w 0x239e45388e70e0d 0x196e033865b0ce9 0x18ac44085290c9d 0x1b9c36f88f08ceb)) (q (w 0x10e425a88f691e3 0xcfc03388ab087e 0x19ac47886310c5e 0x1c3c0b186830ca6) (w 0x1b9c01286df0cea 0xb8407a80d1019a 0x7c01088810e36 0x23c60da88a28ceb))) (q (q (w 0x226a47bc28d0561 0x9400f83b30786 0x243613883709137 0x1ec47886f305fe) (w 0xf0c31c85250e26 0x12bc43b83bf094a 0x13c438388970e06 0x19d438f864b0e1e)) (q (w 0x8400f80f502ba 0x1bdc06686e90dc2 0x19d6440871b05c2 0xf5a370c28d10a1) (w 0x12ac2a083b308b6 0x78a1ebc4b50e06 0xddc1ba826905fe 0x8c00f8333057e)))) (q (q (q (w 0x1c1c25688dc83c7 0x194c365850510f2 0x14b438781630d06 0x78c31886330886) (w 0x34407a815d0dce 0x220438d82e1019a 0x1bdc33a801f0042 0x225c44d889e83c7)) (q (w 0x13c4383888d0e26 0x7c1eb88e6857f 0xafc3878511004a 0x8400f80f502ba) (w 0x19d40f1871f05c2 0x78e06688810e36 0x1a0a15fc43911d9 0x3540b186790db6))) (q (q (w 0x18cc07a81430a5a 0x8400f80010dbe 0xd4c38f83330dce 0x1bec06686f71152) (w 0x724447400183c6 0xb3c00082e90de6 0x33437b828b05d6 0x220438d81e30df6)) (q (w 0x1c6c17388b28003 0x6bc45140d59102 0xd1c17982d30de6 0xab437f827711a6) (w 0xb9c01180211112 0x1c6c00080d50df6 0x1a82000c0cd1102 0x1b4c35340d58dba))))) (q (q (q (q (w 0x78e03383430ce2 0x160a1ebc1af059d 0xc24311452d8aa6 0x19e60d7858a8ceb) (w 0x143c341c3bf0951 0x1a9e2e386308d43 0xecc012801f07b5 0xb3a365c4a70e06)) (q (w 0x6fc10246e78382 0x129c1e1888e8dff 0x437780cd097a 0x220613982088e07) (w 0x1b2e38180cd0d95 0x94011802110fd 0x1bbc36584b30e0e 0x131408446cb8002))) (q (q (w 0xf0c25347038182 0x222625984a690ff 0x1902446c3c10b05 0x12c43fe489786a6) (w 0x19041ab88629137 0xbcc165489f8c7a 0x22ce0e482069147 0x28c07448dd85e6)) (q (w 0xe2c21383ae8147 0x1ae636d86b891cf 0x1d9a476c39d0ac1 0x194c42248f1896a) (w 0x243e256876a908b 0x832489c3330641 0x20a4330424b8496 0x245627887709053)))) (q (q (q (w 0x13a48bc34d06ed 0x16442c149198cbe 0x33c068882c9237 0x247639186e900fa) (w 0x12aa48fc2ff0ec1 0x9e41614921819a 0x1f434e826c9247 0x181420f884b048a)) (q (w 0x1ba403e856d0c06 0x12c43b5492583b6 0x12ec3b3839d124f 0x181411789249253) (w 0x1de42a585c90ac2 0xb1413c891e924b 0x168c12585a6923f 0x194434a80070702))) (q (q (w 0xa140d086890ca6 0x23c2125c1790502 0x19a344c90f073a 0x194c48c466d8cda) (w 0x8bc12481bb0d1e 0xe6c23286090c06 0x5d410185910ece 0x22c043807d035e)) (q (w 0x76c0c987230dd2 0xb5448f42038eea 0xb1413c824a91e3 0x12cc117875b05c2) (w 0x23b4232876b0c12 0x23c410485910ece 0x1ba404580870406 0x76c0c9854b0e46))))))) (q (q (q (q (q (q (w 0x80e34487710eea 0x173c3ad80d10cd9 0x1dac30184b30b9a 0x1f4476839b08ca) (w 0x8bc2a587230dd2 0x16441e183f28497 0x1822478c08d010e 0x23c43b384650496)) (q (w 0x1dd434487710406 0xbcc0ff4203872a 0x21c10187630392 0x1dd40c987790116) (w 0x152c2b04203924a 0x80e10187790497 0x1dec2c7830d0411 0x21c49287750406))) (q (q (w 0x20fa101c1930116 0x1c8c374807d015a 0x152c49485608d13 0xa4406348f18ef2) (w 0x14437682b10572 0xa3c148801a921f 0x1d9c476876a923f 0x243c492c4bd0966)) (q (w 0x1d8c0678006921f 0x2a4145865101e2 0x197c24b82b10ca6 0xfc1cd8397009e) (w 0xba448784af0ece 0x15841ca89250eb6 0x152c39186e900fa 0x65c0cd81930ef2)))) (q (q (q (w 0x23c43bd819d0ec2 0x1d8a328c2030eba 0xb5407882eb019e 0x1f424b80a9107e) (w 0x15ba329c7230dd2 0xe5424b465f836a 0x23c63bc854b0ac2 0x92c1cd83970ca5)) (q (w 0xfc3bc88f1091a 0x1d743b084af0ece 0x12d448a46538eb6 0x194c3b588ed0ece) (w 0x66c0ce87790a96 0x1944101875d032e 0x6743b086510602 0x1582101c2030eba))) (q (q (w 0x176c2b646518736 0x21c0e481fe8ca7 0x119430448f18116 0x24962328602921f) (w 0x1de4494c54b0ac5 0x172c317492b8406 0x24be0e78586925b 0x1882498c1cf0b15)) (q (w 0xccc3194933860e 0x24de0ce82ac926b 0x24e600a80170ab9 0x24ee2a481b70ad9) (w 0x1d6c49ec0e10219 0x1de42a985b6927f 0x25062e885cb0eea 0x21c16a82e7127d))))) (q (q (q (q (w 0xbd4086493f8112 0x224043894381c2 0x251e0ce8566928b 0xab24a4c1b50ad9) (w 0x12ec312494b8162 0x163425d83f6929b 0x234043894f8786 0x19d625f867492a3)) (q (w 0xfc22d8c5b10651 0x6744374953872a 0x24e649c861492ab 0x255e13f847f0c21) (w 0x18fa4acc0bb056d 0x15b4199895b8b8e 0xa4c190495d8582 0x21ae2ad886a92bf))) (q (q (w 0x25862e485510ad5 0x1d924b1c3c30b2d 0x3040874965868e 0x1d843ad84b312cf) (w 0x21c16a82db05c2 0xccc1b849698112 0x3ec04d80e892d7 0x197a4b6c0690e4a)) (q (w 0x18e41bd465f8a92 0x18e6045808906e2 0x21c18484cb12cd 0x33416149678112) (w 0x30405d80e892df 0x18ca4b8c0690e4a 0x176c31749738672 0x25de051861492eb)))) (q (q (q (w 0x1852337c66f00cd 0x24fc3b149798522 0xfc0f3493f92d2 0x25ee0e1858492d3) (w 0x18424a0c5c71281 0x25bc252497d8a92 0x2106420861492ff 0xc8a4c0c84f0c29)) (q (w 0x3a405189838142 0x261e1998630930b 0x23b24c4c30b06e1 0x3a4255498b8a92) (w 0x222a4c6c0170792 0x49a445c6ed0e4a 0x1a4028898f814a 0x1dd42a987789323))) (q (q (w 0x180a4c9c5d10b96 0xaca4cac6450b8e 0xccc4b749978176 0x2666257883092df) (w 0x188a4cdc6490c79 0x1924320499d8c92 0x2c40ce8870933f 0x2686149861490e3)) (q (w 0x247a4d1c5e91335 0x158248fc6ed0e4a 0x1b6c36849a58a92 0x269e1a686448da3) (w 0x26a6014802d092d 0x19aa4d5c38b082d 0x152c408466b8db6 0x55425549ad8a92)))))) (q (q (q (q (q (w 0x26c6258861e935f 0x21744d9c5250c81 0x12c4249485d80f6 0x9ec13c87c2936b) (w 0xa40168494936f 0x26ee1aa863e9373 0xb32479c03b11e5 0x180a4dec35101ba)) (q (w 0x270623289bf8b92 0xb4a497c557125d 0x21043fc49c3839e 0x27160e482ca9083) (w 0x158c2b3854d0741 0x18140ee8562938f 0x1fdc2f487f90a96 0x1aca4e4c5c7036a))) (q (q (w 0xed434d86b38db6 0x10dc117826d1397 0x15ac301860506fe 0x1fdc2a485630ac2) (w 0x1cfc4e487a10b22 0x27262e387e50ed2 0x17062e080610b85 0x1fe22e1c5490ad9)) (q (w 0x171c426856d0aa2 0x1d043b585230c8a 0x273e2078392939b 0x7243fb85db1081) (w 0xa4c16588d301ca 0x170c3a0870905e6 0x71403d89cd0ffa 0x234c07387410ed6)))) (q (q (q (w 0xb2c0d781c90fee 0x1282420c2f30526 0x164c31349cd878a 0x274e2c9894c93a3) (w 0x27560a3812d02e1 0x146c4ebc4eb0fe5 0x192c4edc7f513b3 0x277e28d864493bb)) (q (w 0x8024f0c9dd0c89 0x9a412281af1392 0x27842e386050ada 0x15241e785630326) (w 0x276a4f1c8410f8e 0x276e4f186410a22 0x12824f1c3bb0941 0x18bc4f2c4b509f2))) (q (q (w 0x260a4f4c64f13cf 0xecc4f449838536 0x27a63fe85d11206 0x27a24c2c1491309) (w 0xdca4f5c9d313b6 0x17444f6c60504d2 0x276e4ed87fd13d6 0xdc24f5c28d0641)) (q (w 0x192c3b5832313aa 0x27c6110832093df 0x12aa4f9c4fb0c5d 0x19124fac3b311d2) (w 0x19a46bc85b11ae 0x12ec31346c18d82 0x27e6138837293ef 0x18fc320845710ba))))) (q (q (q (q (w 0x27f64ea832293f7 0x119c0a2833f0d81 0x14a43178631057e 0x1ff43b4873f0c9e) (w 0x235c31a84a08d83 0x12f40228207038e 0xdc24ffc5910786 0x28064208741130a)) (q (w 0x184c2c186350955 0x1dac4ff8a0113de 0x1fdc2c883c30e82 0x112403d49ef93b6) (w 0x71c25384a101be 0x12f4022820707ee 0x25324ffc5910786 0x27fc5004a038b22))) (q (q (w 0x1dac3a089db0fee 0x280629b837093ff 0x253432784b50952 0x16441e189ef13fe) (w 0x12824a6c9db0fee 0x37c1fb807b0892 0x1d043b584bd008a 0x27fe0d782c493df)) (q (w 0xc8c30982770b0e 0xb844c180e9029e 0x280c3fd89ef0f16 0x21043e38741019a) (w 0x276c3fb85910786 0x235a4c1c94d04e2 0x14b43fc49ef8c6a 0x23a449685c71407)))) (q (q (q (w 0x12ac27c89ef0ffa 0x1dac4a682711306 0x276c3fb83c30b22 0x172c501494d8e82) (w 0x1ff41e189ed0b8e 0x276c3fb859113f6 0x25364a6876b0e82 0x160a4c1c5e90c89)) (q (w 0x89419049db8766 0x6240c3832093df 0x10ee21d860893f7 0x27a2356c6dd0d59) (w 0x27242b649e98c96 0x90c4ee86450b8e 0x152442087c7079e 0x27224eec5910fee))) (q (q (w 0x235c2e3856d0372 0xf3c3a0876b13ba 0x1fdc2a488410f8e 0x117c4e548d78b22) (w 0x180c0cf837f04da 0x152443785610c0a 0x23f448185d10372 0x27a43fa88d70ffa)) (q (w 0xf3c0ed87690e7e 0x21043e382ff0f6a 0x16443fb894d061a 0x91c12282c091af) (w 0x1b7434e826d1393 0xcbc231804f0cc2 0x27842e386050c06 0x1da4383864b0fea)))))))) (q (q (q (q (q (q (q (w 0xbfc3da827903b6 0x198616a88410f8e 0x1fdc3fc83c30a59 0x14b62e385d10b96) (w 0x14b430184210d81 0x1f1c1e786610ffa 0x235c4a6830d1082 0x1abe36c86ae8cc3)) (q (w 0x1b0602783a10cc6 0x212602788490d39 0x3344fa48d784da 0x180a4e5c2c50ae2) (w 0x1b7435a83b508be 0x15ac23e80070caa 0x25740db887b12ae 0x1fe42fa87f70aa2))) (q (q (w 0x1fd4426885d0fe6 0x144429285230a36 0x1cfc3b5863f0c82 0x9e44ad87410e0e) (w 0xe8436786b088bf 0x180c136841f0d3e 0x27f41bb441f8c0a 0x1fdc2c8852c8cab)) (q (w 0x198422f87fd0ba2 0x253416a82ff0f6a 0x14b642087c7079e 0x1584197837f083d) (w 0x1da438385491206 0x272c0dc845f0ffa 0x198422f87fd04f2 0x253416a82ff0f6a)))) (q (q (q (w 0x76c42087c7079e 0x248416241b98a5a 0x161c0d788e9083f 0x19563b586550c26) (w 0x184c2a9855713dd 0x9c413981f10b0e 0x7c44f3865483e3 0x1fdc2c883c30a5a)) (q (w 0x198422f87fd0372 0x1f1c13c83cf0616 0xb5417f87b51082 0xf244c041b9929a) (w 0x163c2a9858303e3 0x17442e587f70ff2 0x1d0438486490ffa 0x23243fb445f8b8e))) (q (q (w 0x171c31f87fd0ba2 0x24943fa445f88be 0x117c0dc87e50c9a 0x195625b86228a5b) (w 0x14b418689250fea 0x117e0dc87e508be 0x14b6302832f04d9 0x1fd423289d91329)) (q (w 0x198632581b90fca 0x14e40b789850949 0x6a29cc3710a6e 0xc841918221023e) (w 0xf2c1e4807b109e 0x14e413881f30b16 0x172c3fb87f90aa6 0x1dac38485c70ba2))))) (q (q (q (q (w 0x14e2358c8410e82 0x193c42085398e82 0x181235ac45f0cc2 0x1ac435a884d84d2) (w 0x117c33087fd0c9e 0x13c36786668d63 0xcbc23088488ccf 0xc82296c6030a5a)) (q (w 0x13842098861109e 0x13e427d87f309be 0x1d043b587090a62 0x47c071815a8d6b) (w 0x1ec00d851302d2 0xf2c1e481c70386 0x1fe42a985830b0a 0x171c2e885cb0fee))) (q (q (w 0x56e3a0876b0e12 0x56c420884d0a71 0x19843fe845f0c9e 0xaf447e45398d62) (w 0x19843fe42bd8c62 0x1ac6315864e8cc3 0x7d42a981f10b15 0x172c0ad87f70ff2)) (q (w 0x1d0438485c70ba2 0x18c419f852c82b7 0x1c1c358815b03e3 0xbfc3da81db0ed2) (w 0x1f9429c88410f8e 0x7d6330845f0372 0x18ca22fc5530b15 0x14e61a0852d89fe)))) (q (q (q (w 0x1986128824f0581 0x1ac619784f3009d 0x1fd4424c5110c81 0x7d44ad8924909b) (w 0x213e0dc87e50ffa 0x213242ec50b0c81 0x21363fe81f5109e 0x1ad2427c2690c11)) (q (w 0x1fe4427837902ba 0x119442681f50b96 0x119430181b90fca 0x19a35ac1b90fca) (w 0xf2c22c466b8cd6 0x172c3fc84050a1e 0x11663fb846b0b8e 0x1ea235c1f506e5))) (q (q (w 0x5b40b4806308b2 0x1d043b5870906ea 0x9c442681f50ba2 0x1ad43fa846b04e6) (w 0x11640fa89ec88b3 0x116641486b083eb 0x11ae2eb85d90a72 0x1cfc235815b0fe9)) (q (w 0x21043e387690e0e 0x21340fa82ff0f6a 0x11ae10c832082b7 0x1da4383815b03e1) (w 0x21043e3884d03b6 0x1f940fa82ff0f6a 0x177c22c415b8372 0x7c609683748373)))))) (q (q (q (q (q (w 0x261a0fac045021d 0x56c1a687fd0ba2 0xc742df44598fee 0x13ec3f988cf0822) (w 0x1fe42e383330c66 0xd241a5807b0b96 0x1fe42a987410ed6 0x56c1a687fd0b96)) (q (w 0x17ac2db46b188b2 0x18c235ac4110aa6 0xd343fe83330d62 0x108430146b182b6) (w 0x12ac25c89769053 0x13e42a987410942 0x1ec19986330796 0x1d043b583490696))) (q (q (w 0x56c1a687fd068e 0x1ff42e587f908b2 0x1fd4318815b069a 0xd343fe83330d62) (w 0x6bc160415b82b6 0x1ac61e5858a88b3 0x137a420c46907e1 0x114086484d8822)) (q (w 0x248614989c490c3 0x26aa473c02d11cd 0x2244ea494d884e 0x6ae01581aa92af) (w 0x6b20d4c02b0351 0xb41d841ad8056 0xeae01683aa8763 0x7521d7c02d075d)))) (q (q (q (w 0xec0ec41d58076 0x32e01480ca83b3 0x75a0e9c03b03a5 0xe407441d78076) (w 0x218e01e886281d3 0x1220b8c08902e1 0xdc0234049806e 0x9d60458274808f)) (q (w 0x31a064c0290191 0xa406240c78052 0x11c60468470818b 0x11d2239c08d08e5) (w 0xdc0254475811a 0xeb601683ac8097 0x28a1e6c03d0799 0xf448840a38072))) (q (q (w 0x256e18188f69223 0x102021c01f0085 0x155c4334041803e 0x119e042846690cf) (w 0xeda1d0c0250741 0xd41da43b7806a 0x6f601981bc876b 0x6820ddc0330375)) (q (w 0x20c13641a18046 0x2ce01080b284db 0x5820b1c08102c5 0xc406940818102) (w 0x58617a89bc81a7 0x227a4aec2951385 0x4c4c6489f807a 0x24e6052893892ef))))) (q (q (q (q (w 0x1a416c0331059 0x199402740078cb2 0x198e331804e8cb3 0x19a027c669009d) (w 0x19cc03346658ce2 0x1206362848080cf 0x1a52334c6db0d1d 0x1b6c35246718db6)) (q (w 0x120636d84808ce7 0x1a5a345c6dd0d15 0x1b7435d468f8dba 0x1a5e36e86c68d2b) (w 0x19da32ec6d90cb9 0x1b6433e46778db2 0x1a3636c868c8cfb 0x1962003c6d9000d))) (q (q (w 0x1b4c33246598da6 0x1a9636786bc8ccb 0x13a033c6cf00cd 0xe400d404f8d52) (w 0x1ce039801a8073 0x6a01bc0370035 0xf400d403b8076 0x1be037801a807b)) (q (w 0x6a038c0710035 0x1d1400d46a98e4a 0x1af639c801a8d77 0x6a362c72d0035) (w 0x1ca400d46c78e9a 0x1b4e398801a8d9f 0x6a36cc73d0035 0x1d6400d46db8ea2)))) (q (q (q (w 0x1c963aa801a8dbb 0x6a394c7490035 0x1d0400d472d8e6a 0x3e007807a8037) (w 0x1ea008c01100f5 0x1b9403d40138026 0x10e017804280f7 0x10a020c02f0081)) (q (w 0x1fc020404380fe 0x12601380488083 0x12a023c027008d 0x9c01b404b804e) (w 0x1fe37686a8806f 0x1aea03dc6ed00f5 0x1c0435e46a98e1a 0x1af637a86c48d77))) (q (q (w 0x1b3a362c7150d8d 0x1be436946c78de2 0x1b4e38286d88d9f 0x1b7236cc7190db5) (w 0x1c7439246db8e42 0x1b9638887288dbb 0x6a386c6fd0e59 0x66c437401b8e12)) (q (w 0x16dc11c85be8e4b 0x1cb62c686248e53 0xeac2474731898e 0x16dc39485c48e6b) (w 0xf401d858a8e73 0xac01482b88e7b 0x1d1602f81268e83 0x16142c583e50b39))))))) (q (q (q (q (q (q (w 0xe2c1d387388e93 0x1aa427586e48e9b 0x1d5607282cc8ea3 0x640c684150b7d) (w 0x1d6609384e4831b 0xac2025c0870095 0x6161478615030a 0x160a42fc85f1015)) (q (w 0xe941f849818aaa 0x26361d483f0930b 0x18524cac5590c29 0x26f62ad89ab851e) (w 0x1eb440a865f0fa5 0x272e01f83dc9387 0x92c36c49d588ca 0x27764d6856093b3))) (q (q (w 0x49a4f0c24b1031 0x17242d149e782a6 0x25cc49687ce93d3 0x27d6275880293db) (w 0x154432949fd9016 0xf401c84a68ca7 0x114c22783929407 0x16fc3948222940b)) (q (w 0x281e03c844f0e53 0x5c2504c1cd0b15 0x13ac403414d829a 0x7aa506c80f1417) (w 0x1e02507c2e9007e 0x1e12508c2e105be 0x2846508879b05d2 0xfda509c0c30565)))) (q (q (q (w 0x4a50ac44908a6 0x16ea50bc5230a4a 0xa041604a198426 0x1e6416d879a9437) (w 0xb7c17287ae943b 0x15243fb4a1d943a 0x20432c8686943f 0x288e33e866e9443)) (q (w 0x200a512c30f0c45 0x15242a588010bd2 0x3c00886a8944f 0x187a3b6c76d0026) (w 0x28ae2638a298b1a 0xf72516c09509b5 0x132c5124a2f88ca 0x28ce2a586109463))) (q (q (w 0x28d619e833b0cd9 0x18a251bc3390585 0x11943f64629861e 0x194e0da86529473) (w 0x7ac0f481750379 0x28f607082cc9477 0x23d422b81570a4d 0x129251fc9991106)) (q (w 0x290e2598a4181c2 0x29163b9874b0cd9 0x291e23285cb0c05 0x289223fc47f000d) (w 0x11ec4224a25897e 0x17444194a4988f2 0x182c24385649497 0x2022526c2ad090f))))) (q (q (q (q (w 0x172c4194a4f8ba2 0x294e227894c94a3 0x162a231c4630c05 0xfc1ef4a558792) (w 0x4c007803a94af 0x156c10b85b894b3 0x297625d8a2894b7 0x34a52fc39d0acd)) (q (w 0x288e16186611446 0x7921c2c3850c21 0x205a530c249049e 0x172c40b4a638a96) (w 0x73c1e58a5894cb 0x21fe25e887e94cf 0x73c255851914b1 0x38443f4a6994ce))) (q (q (w 0x22ae06688aa90ff 0x202a535c1870445 0xbd451e4a6d8b96 0x195e2a7865694df) (w 0x12aa538c3c30b15 0xe741ed4a738786 0x29de2e5863094eb 0x1eea53cc5cb0f79)) (q (w 0x16841074a7b8ba2 0x29f6278880e8b43 0x8400f800101e1 0x13cc51085308003) (w 0xea00fc4fd057e 0xa5414b848f0712 0x384166888905a2 0x212c00f88269443)))) (q (q (q (w 0x28862598a20803f 0x75e0c8807503ad 0x1b2253fc0110d79 0x3ca364c4f70cb2) (w 0x44a540c1410272 0x275a089c13d012a 0x13c43dc413d89e2 0x4c00886ce93af)) (q (w 0x25fa541c761001e 0x1ebc50e82810672 0x25fe27c84b31486 0x2882542c32d1095) (w 0x18cc3d7833305ea 0x1ed437c897f12e6 0x25fe3c187bf13ae 0x7a44cc803f0f65))) (q (q (w 0x9242f2824f0f76 0x2886542882683d3 0x1d7c39786f70676 0x288417481e8950b) (w 0x13f42798a850c62 0x1cbc37b84f909fe 0x18ba0f4c7990ebe 0x13cc51087c10bae)) (q (w 0x7a4319833d0676 0x1cbc37b87b912fe 0x1f044eb87b50ebe 0x28da0f4c32b0f7e) (w 0x28bc39d497f8502 0x2a449b4a21805e 0x6560ca82ac946f 0x141633286cd0a09)))))) (q (q (q (q (q (w 0x2882332ca370925 0x9b430446cd806a 0x4bc04e80c49443 0x2a160e582ca946f) (w 0xbc019819d03cd 0x2a260e8858a950f 0x1392545c4210a61 0xfc1ed4a8d82a6)) (q (w 0x2a462ad8614951f 0xa5c30a4a93852a 0x2a3654684de952b 0x2a5e1c483e10755) (w 0x19b254cc44708e5 0x12ec4184a9b82be 0x134e269872c953b 0x9ac302472d861e))) (q (q (w 0x2a862a48814953f 0x125a551c4af091d 0x271a552c4e1146e 0x2a9e356884b0336) (w 0x292e3dd8a4b0f5d 0xe2c554c4270755 0x28d2556c48f1557 0x175c37b832d09e6)) (q (w 0x1f043dc872f0ebe 0xcac3e0862f0656 0x13cc54d8530955f 0x2abc3194a9b88ca) (w 0x2a12557c32b0f82 0x13cc48c4a85852a 0x2ace3358ab1865a 0x1d7c39786f70676)))) (q (q (q (w 0x18c255ac4fd09fe 0x2ad45598ab78bb2 0x1ee455784ff09fa 0x1f043af872f0dee) (w 0x12d44184aaf8656 0xbd425c893c9063 0x5a41bb493d82de 0x2240468544956b)) (q (w 0x4de09b81628a8b 0x2ada55cc39d0495 0x2342a04abb8676 0x20c3034abd8112) (w 0x25a43c54607810a 0x144c2878a58957f 0x24b42e888109583 0x6744944ac38c5e))) (q (q (w 0x11c2563c7cf158b 0x13bc51a4ac9888a 0x2b3632688849597 0x28c2567c64d1449) (w 0x12dc5664ad18c9a 0x5dc115820e95a7 0x2b5604d80c48457 0x21ea280c5010c5d)) (q (w 0xe542474ad788ee 0x2b6e261888495b3 0x2b7625384531221 0xe256fc16f021d) (w 0x1ca2570c0110026 0x154442347298c26 0x72417d8204908f 0xb0c12682c495c7))))) (q (q (q (q (w 0x2b9e0a2882695cb 0x2ba62aa85570db1 0x2122575c14f01d1 0x17cc3224aed8c96) (w 0xc0447b4aef8a46 0x227e44f84a095e3 0x1582579c24d11f9 0x17442a4860307a2)) (q (w 0x10fc1bf83b487a3 0x181c32d86b70ac2 0x18c457981450a92 0x18bc21f83d1006a) (w 0xbc416543b58ba2 0x17441da856a87a3 0x9f430843b58a92 0x66441e46b78a9e))) (q (q (w 0x4400786e4907b 0x10741d04af38ee2 0x2bde1ae832095eb 0x2a9e2338aa70d85) (w 0x151c57ccad90ac1 0x51e0a3853c95f7 0x24a257ec0c10565 0x12b42494aff833e)) (q (w 0x2c0e25889b89603 0x1ca2582c44f09c9 0xe6441f4b078bd6 0xc341024b09873e) (w 0x267e1a6899e9617 0xfe2586c5e90c7d 0x9c02d83f51532 0xed43624a99805a)))) (q (q (q (w 0x2c462788710961f 0x231e5818709118e 0x2c42589c60b0915 0x1b12588c625096e) (w 0xd5403d4b159316 0x227a58bc5250a46 0x2c543844b198a22 0x3400580091606)) (q (w 0x2c6e4a386bc962b 0x2c0048b150b1e 0x1c241ce88c7001a 0x25543624b159606) (w 0x1b4c2c9858d0d7a 0x2c00488c7162a 0xc4431148c7801a 0x15342a78844962b))) (q (q (w 0x231c18186f8963b 0x2c8632688ea963f 0x2c7c3a04b23896e 0xc92463c8c70df2) (w 0x158a58fc15902a6 0x12241564b25833a 0x2ca64a3819d164f 0x1842595c55f0915)) (q (w 0x152c4ec8b2d890a 0x3400580090e32 0x2cc6291807a965f 0x6a4d9c3571365) (w 0x2c00484f11352 0x87c2dc4b33801a 0xcfc3308630966b 0x2ce63a086f8966f))))))))) (q (q (q (q (q (q (q (q (w 0xb0c4258143104d 0xcb44b98abb11b2 0x1bac371801d0672 0x26a438484f504ee) (w 0x7141a782d09677 0x2c1658284e0967b 0x2ce259fc5f500f5 0x49a59cc2d50656)) (q (w 0x142c32084e106ae 0x1aa459d87210c96 0x1c2414584ed0dfa 0x15c19589a90df2) (w 0xc4c006800b0012 0x2ce659c8b330e22 0x2cee1a6864b10b9 0x14fc2a084cf1591))) (q (q (w 0x116c3044ac982de 0x2d061bb854104d2 0x71c5a1c27104cd 0xf3401f86f50bda) (w 0x129237ac00d0e0a 0x1ec37ac6f5096a 0x3d4255844d082e 0x2bac0588b4102ba)) (q (w 0x137c02d8ac90d8e 0x1384091831f0636 0x26a438484ed0d52 0x1b3c46386dd05b6) (w 0x1aec14986fd051a 0x24006800b1672 0x3c409b80f49593 0x113420b807b0dea)))) (q (q (q (w 0x1b1c57580b10956 0x212c342852900b6 0x1bac197801d09ea 0x48c18f831b09be) (w 0x1c2427686a909c2 0x231c36e82db1352 0xa4c37e828d0d9e 0x340058b390d76)) (q (w 0x12e429e41378012 0x2cba37ac05b08e2 0x171c1334b2f84ee 0x116c1628603035e) (w 0x41c29e836f019a 0x9dc0148027021e 0x1aa4270831f0636 0x2b244d4870909da))) (q (q (w 0x1bf416d813702de 0x1aec14686cf0526 0x2446386dd1672 0x1bd236ec00b001a) (w 0x104403d86dd099e 0x137c091813702de 0x1c2427686a909c2 0x2c59c86bb1352)) (q (w 0x209a09bc009001a 0x18cc2ec85d70682 0x2cbc09b84f90c5e 0x212c3548b3b0e42) (w 0x7427a84ed065e 0x26a438486eb0dc6 0xa4c37e828d0d9e 0x340058b390d76))))) (q (q (q (q (w 0x12242b041378012 0x1aee59987108913 0x13f43174137826e 0x12f425246dd8bae) (w 0x14b619e852c8deb 0x3a2463c25904e9 0x6c44f84ab0966 0x2427386a908ee)) (q (w 0x21ec376800d0016 0x18dc380881d0502 0x1bf43768057069a 0x1b14228845508ae) (w 0x3400587190012 0x17bc02d80590be6 0x137c3a8471980f6 0x21ee006800b0012))) (q (q (w 0x115c38c86410c96 0x185238cc07b08a2 0x17c4005855d026e 0x1c6638c85f5001a) (w 0xd5c32585170c81 0x2b262a38614913f 0x3402d841710f5 0x12ac25783cc90f7)) (q (w 0x6c0a789b9165f 0x2c00484f109c2 0x17a43a88077001a 0x2bb4292871110f6) (w 0x2438c835700ee 0xada38cc00d0016 0x21ee09b80290056 0x2cce32c86a30661)))) (q (q (q (w 0x1d4243dc87b0df1 0xd5c325881d09c2 0x16c322863d069a 0x34376805900ae) (w 0x16638c800b0012 0x24005800d0ea1 0x20761c083fc8ddb 0x18fc325851b0dd9)) (q (w 0x16458b80590e32 0xa40138ade80b3 0x1c664dc801a8ddb 0x1c06380832b10f5) (w 0x6a43dc30f0dd9 0x12bc24849b99606 0x1c44278801b15bf 0xa4006800b0012))) (q (q (w 0xc2c3764b03805a 0xfd41e18b0e8ddb 0x9c006800b0012 0x16445874b17805a) (w 0x2c0c25a8b17161f 0x2c0e006800b0012 0xd0458bc0d10585 0x664524848a9673)) (q (w 0x2c4156839d1232 0x1bac371801d09ea 0x1b1c19787191683 0x3400580090dda) (w 0x2c0c38282db04f2 0x2d0425c86f08ddb 0x9e419784ad0e12 0x1bb416d8b030e0a)))))) (q (q (q (q (q (w 0x1bb602c87210dfa 0x211406780ab0131 0x7430886b70a9a 0x1aea38cc2790dc6) (w 0x53c08346bb8dda 0x87c0b784c500f6 0xc8419187110866 0x2b94199801f104e)) (q (w 0x211442580910586 0x153400d84230db2 0x2ca44a3854b0a9e 0x2c00e8009164a) (w 0x1b8c0148027001a 0xab419781370dd6 0x1bc416d819d04f2 0x1b8e2118946820f))) (q (q (w 0xd0416181430c65 0x2c0e3058b248ddb 0x41c05581110e32 0x1b8c48c867f0dda) (w 0x1bac00e832f055a 0x67416d82790626 0x41e2ef866a803b 0x2435d801d0d79)) (q (w 0x164390800d0016 0x276200ec7010dfa 0x446006800b0012 0x21a233fc1d30b15) (w 0xadc37c46bb8b96 0x4dc014802b003a 0xc342c78b10803b 0x1bac43886bc8dd7)))) (q (q (q (w 0x16439083b50e2a 0x7438e895b0d9e 0x24006802b0e02 0x21ea02cc6fd0016) (w 0x1bc4278871109a2 0x26e400e871d00b2 0x24006801d0e3a 0x2364282401d8016)) (q (w 0x163c31240598c66 0x1e2a680068dd7 0x1bc610f835f0651 0x15aa37ec5f3167d) (w 0x71c2c44701887e 0x1c661af83208e23 0x1c761ce8b1311d9 0xa16142847b0c21))) (q (q (w 0xdc223dc1690a79 0x752434c2f502de 0x9840ea487b84c6 0x2c461ae86449373) (w 0xbd4589c0e111a5 0x4e409d86329653 0x137c22b85b68273 0x2d0615a86f8967f)) (q (w 0x21ea571c58f15c5 0xfca37ec00b0dfa 0x55c598487b8b1a 0x3341eb4b318c8a) (w 0x4dc564856287af 0x243a086cf033a 0x15923a0c00d0016 0x18c25a2c3970a9a))))) (q (q (q (q (w 0x193c1ba4b478bb6 0x233c27686a89693 0x3400580090222 0xd3c1a8812700f6) (w 0x2400e8057068e 0x15e3828709073a 0xac5a080b10e39 0x38436381370052)) (q (w 0x7409b8057059a 0x1c24006800b0012 0x2bb2014c7051352 0x23f4362405786a6) (w 0xac10281c9035e 0x9c006800b0012 0x1d0435e402b803a 0x446006800b0012))) (q (q (w 0x240888b0f0055 0xae014800d0016 0x171c00e81c51661 0xb2c0d782cd0ada) (w 0xd4c4e286c50a92 0x4dc00e802b0e42 0x44600680090016 0x18fa354c64913ed)) (q (w 0x1aa42c681d504c6 0x4dc1a982cb0c92 0x1ea354c00b003a 0x15ec322815715de) (w 0xb34165859703a2 0xa408886a9026e 0x74015872106a6 0x1aa623983f280f7)))) (q (q (q (w 0x126c32285810be6 0x2a64016802700b6 0x1e41d986a88e0b 0x1c1436281d511fe) (w 0x2c02d80090c96 0xd4c0168027001a 0x1bf2013c1af003a 0x9c31f864102ae)) (q (w 0xb34165811100f6 0xa4015872106a6 0xb4a013c01d026e 0x255435e402981ce) (w 0x7417586cf05e6 0x24006800b004e 0xb628186328057 0x129202dc3cd0955))) (q (q (w 0x214436c407b8a3a 0xac38a8137158a 0x9c00e82f30d7a 0x26006800b0012) (w 0x9c00482eb0df1 0x17b459a4009803a 0x193456d400b8aa6 0x762668a28801b)) (q (w 0xd4c013c2f305a1 0x66413e82ac8057 0xbcc1a389208223 0x66c0cb883e826f) (w 0xe7c1cc883c8d53 0xc5c0be81ba8d7b 0xadc18381a882fb 0x1cf436246f98566))))))) (q (q (q (q (q (q (w 0x162a37ec5c70ba2 0x2b9a382c5530bd2 0x2437e47098872 0x1c5611b82228dfb) (w 0x1c8600484b11405 0x12aa3a0c4c90189 0x20f60048039007a 0x1b0247ec42f0755)) (q (w 0x18441c184f309e2 0x18e00480629353 0xf239ec0090e79 0x24501403d8012) (w 0xee004803a93ef 0xe2039c00900e5 0x2403740398012 0x1c6004807080df))) (q (q (w 0x2962501c00914d1 0x245334a298012 0x299e0048ae094b3 0x1b1a004c0091581) (w 0x1d6c0088013001e 0x2ec06181288d8f 0xb042e3867894d3 0x159a33cc3391066)) (q (w 0x171254cc0250046 0xa3c14687290852 0x220c0ab80e88e53 0x4c3864ac19332) (w 0x1c363b18011001e 0x190256dc5f51375 0x19cc48c4ae186ae 0xd0e195832f0686)))) (q (q (q (w 0x1842573c1c70b09 0x4b40934aef850e 0x11f623e847e961f 0x138223fc4b1091d) (w 0x1f32598c51d0242 0x2d062a98b35876a 0x2ada44ac58f1129 0x196c36b4ab7848e)) (q (w 0x2d2e11085bc8daf 0x26e616789b90599 0xdc2554c8251551 0x61c09681a903da) (w 0xae416583210646 0x2d3602e834705d6 0xd1c5a6812f1069 0x159430682ac969b))) (q (q (w 0x2d460608492969f 0x6525a9c28d0c29 0x27ec0e9419584fa 0x9ec4b2876296ab) (w 0x144455e496584f2 0x2d5e1c688fc957b 0x245e0458089122d 0x13925acc38d0755)) (q (w 0x264c3174b5b824a 0x2d761c683ae9327 0x14443b684eb0ee1 0x1ac034806d0a36) (w 0x1dfc27c899296bf 0x80c2b1499396be 0xdfc41f4b5f8a8e 0x1d740ff81af0ade))))) (q (q (q (q (w 0x25540cf81990846 0x1f437485630ac2 0x151c391808b010e 0x15642ad807f011e) (w 0x12aa1bfc5530eea 0x6b41bf483f81ca 0x1a4029806d1506 0x1db21bfc55b00d6)) (q (w 0x13843b58b6189da 0x1a4036809d0176 0x21ba5b1c99300d6 0xdfc5b182b50326) (w 0x15642ad807f0c26 0xada1bfc5530eea 0x184c02982ff0352 0x156c03f8b6306fe))) (q (q (w 0x15821bfcb5f0ab2 0x2cba5b1c547072a 0x125c04d85590aa6 0x2d8c2ac807f1326) (w 0x2cbe0368b5f0ab6 0x215c5b1c32b0ec9 0x2cbc3b584ed0eda 0x156403f837f1506)) (q (w 0x1a40368b5f0ab6 0x1daa1bfc99300d6 0x14f448a4b2f89e2 0x264c044808d06fe) (w 0x2d7e2a385609327 0xdfc4c98afb0ed5 0x264e092832686ff 0x57e068815f01e5)))) (q (q (q (w 0x23404485070a79 0x10e02180f496cb 0x18525b3c41309bd 0x110c301491f923e) (w 0xa344c844398872 0x26461bf84e10c2a 0x153c27a82330d11 0x23b438e85670a9a)) (q (w 0x2d945b04689873a 0x1a403684b516c3 0x1a243b34b6980d6 0x192c55e468996d2) (w 0x1a26344875a957b 0x18125b4c2f31389 0xcfc3184b6b8462 0xccc353433f8bb2))) (q (q (w 0x1a40368b6096db 0x1a2634484b900d6 0x1a243b584ad0a89 0x2b2e1968aca8a8b) (w 0x2d8611185ff0b71 0x2b2c391807d03c5 0x1dfc391807d0dd2 0x2a025b7c5450c96)) (q (w 0x2da43ae82e9007e 0x2dbc19e87650526 0x21c3b1893d0eb6 0x1ac0368b650eda) (w 0xccc2ec85d700d2 0x18bc2e887750c66 0x1dac256853d09f2 0x1dec044808d0d12)))))) (q (q (q (q (q (w 0x1514325877f0c9a 0x123c3a6807e96df 0x1b402a818d0536 0x636344876b06fe) (w 0x18525b8c4ef1095 0x2dbc4b98765031a 0x18bc49685c70ef2 0x12b429e8b6509f2)) (q (w 0x1dac1bf808d0112 0x1514325877f0d12 0x18bc20a8940831b 0x17143ba83c3130a) (w 0x21c0298055076a 0x1b43bf8b6509f2 0x224046853d157a 0x1dac0c687670982))) (q (q (w 0x7640ff418d8d12 0x25c431281ad0b1e 0x641c484a712da 0x11fc25889b50756) (w 0x21c035805300aa 0xe3c1e645458116 0x1fc09282228d13 0x49a4a0c06b00a6)) (q (w 0x1444a080150442 0x64c158494180d2 0x152c4b8c56312db 0xf4614583d0957b) (w 0x1dd248ac18d1229 0x25464a88b65876a 0x249a39ac0170e69 0xe5452b4927922a)))) (q (q (q (w 0x163c3ae8b6f88fe 0xc0c4b386250eb6 0x2d9448a876b124e 0x1d9c0c6877108ca) (w 0x251c3ae496792a2 0x3141ca89430a8a 0x21c02889b508fe 0x2a0c02a87350112)) (q (w 0x259c036806b00d2 0x254448a876b124e 0x1cd60c985628a8b 0x1db41bf8413123d) (w 0x1a4035806d09d6 0x49a48fc18d0ee2 0x13944a0801716a6 0xdfc028891f0b7e))) (q (q (w 0x1ac03684eb0eda 0x247e0c6877100d2 0x171c301852b0c5d 0x247e0c68771123e) (w 0x158c2b0820315b1 0x1de42a589150ed6 0x25ac1614203923e 0x224043810d019a)) (q (w 0x19943ae49158116 0x1d8c13c89150616 0x2240438943127e 0x80c54185450ef6) (w 0x1996036806b00d2 0x2a41b8896f0209 0x22c0448087055a 0x12cc332491584f2))))) (q (q (q (q (w 0x9e453787628ccb 0x82248fc27712ca 0x7a40d688f10b2a 0x234c0648765002a) (w 0x25140708105097a 0x21c029805105ea 0x634315808b0112 0xb02064c2030a8a)) (q (w 0x1d740ff81af12d6 0x21c48a8193033a 0xb6c48f808b0112 0x1ac03482031506) (w 0x4162a2877b00da 0x20457288ef104d 0x195c33d868501a6 0xab405784870c22))) (q (q (w 0x414185875d033a 0x3243b182db0a72 0x1dc4391807d0dd2 0x3ac2a2877b031a) (w 0x2a0c332891f0ed6 0x1b403580690406 0xbcc1a383708193 0x209a082c08b0112)) (q (w 0x1d8c4b28b39067e 0x13cc425810506ee 0x22403e86e90c9e 0xcbc31587230116) (w 0x2a0c0c6877105ce 0x1b403580690406 0x170a082c5450ef6 0x7a62f28631049a)))) (q (q (q (w 0x1b7406481050eb5 0x4160c687710eca 0x121e0c686dd0ee1 0x5cc55d80ab1055) (w 0x6b43b382ad168a 0x237447885910326 0x1f402986e905e6 0xb9c391808b010e)) (q (w 0x2a0c13d80c90eb6 0x1b403580690406 0x1dec08284870a5a 0x19960c687710a8a) (w 0x1a04349811302f9 0x13ec33088270cde 0x25cc41982c31436 0x1dd433287630672))) (q (q (w 0x9ec0ed872300fa 0x80c54182e70a5a 0x1d6c036806b00d2 0x1dec08284870192) (w 0x5f60c687710a8a 0x1594089822b062d 0x209c1c186810d1e 0x13ec33085db123a)) (q (w 0x25cc41982c31436 0x14b4391807d0672 0x121c064875b05ce 0x1524308818d0ee2) (w 0x80c541827b02fa 0x414036806b00d2 0x1a22115c5450ef6 0x1294255820907ca)))))))) (q (q (q (q (q (q (q (w 0x49c00a80e5035a 0x13ec3b684e109be 0x14c028806d09f2 0x22c043806b00d2) (w 0x15a4484818d0ee2 0x5f4115876305e6 0x41610181050626 0xab430880ab000d)) (q (w 0x198c35b819d0e46 0xcbc082875d0dc6 0x2a0c064875b05ce 0x1b403580690406) (w 0x1ba403e85450ef6 0x1c3068b24800f 0x80c54181050eba 0x2c0c036806b00d2))) (q (q (w 0x80c54181050eba 0x1e036806b00d2 0x29c2064c0cd1105 0x1dfc49487790bd2) (w 0x1812082c37f000e 0x16442e3875d03ba 0x4141e185870b16 0x1dea082c37f035e)) (q (w 0xb74170875d1196 0x24ac4a9824a82fb 0x21c2c585e90ef2 0xdfc003877f011a) (w 0x2d8c54140878786 0x80e2e38924811b 0x4143b3818d0ee2 0x163c4e5875c8457)))) (q (q (q (w 0x8ac2c583b30b0a 0x1d9c23281af06fe 0x9ee0c68771020a 0x10e416ec6d70bcd) (w 0x1f406880ed0a62 0x121e0c687710e46 0xb76391807d05b9 0x15162a781750ac5)) (q (w 0x6ec34882311095 0x180c304824f0a8a 0x76c2b4807d0dd2 0xf541cd85850b3a) (w 0x8ac2c583b304f6 0x1dc423281af06fe 0x4160828767031a 0x105428d894109c1))) (q (q (w 0x8ae2db85b9071e 0x6ec334869b04d9 0x24a411788d6849f 0x1de203ec07d0dd2) (w 0xfc1cd807d0456 0x160c1d983dd07aa 0x180c30485c70492 0x1c3bf837f00da)) (q (w 0x17140c6877108ca 0x2142029c05300aa 0x15a424382c504ee 0x167c0c6877108ca) (w 0xb7202ac77f02fa 0x1dc41ee844102be 0x1dfc0be8055031a 0x11940828569000e))))) (q (q (q (q (w 0x1562cf818d0ee2 0xac2c5849f0c89 0x17a41bf81c906a6 0x182412480548057) (w 0x1dfc01587630c06 0x6343b88465000e 0x185c1e780530b3a 0x173c03e86088057)) (q (w 0x119412586030736 0x16740ed818d0ee2 0x1de430b83cf00a6 0x232c3bf402b8056) (w 0xc0c1bd4053800e 0xd343b2832b0ec2 0x1dfc324808b0112 0x156015877b000e))) (q (q (w 0xc0c03ecac51505 0x1b458683790ef2 0x22c044806b00d2 0x1d74003877f0c92) (w 0xac3bd805500a6 0x14e495848e8057 0x1d8c0be80c90589 0x41442882771116)) (q (w 0x1c3bf802b0ece 0x164414581d280ab 0x125c2c1845f018a 0x641d283bd132a) (w 0x1ac0288055002e 0xac3b380eb06fe 0x156003877f0bd2 0x3240afc2790589)))) (q (q (q (w 0x1d844bc8ac08193 0xdfc3b1817d0192 0x414003877f01d6 0x14a064c02b0ece) (w 0x25e403f4053874a 0x1d7403e837f00a6 0x32404381cf0392 0x1a403680550ef2)) (q (w 0xae015876700d6 0xeba029c3af07f1 0xac59740558032 0x1d92015c18d0ee2) (w 0x27c062407d922e 0x14428d86151322 0x1dac3b6849706fe 0x1a403684f109d6))) (q (q (w 0x6343b880eb00d6 0x1dd42a48561072a 0xae003877f0056 0xb2a028c34d0c7d) (w 0xcac03e407f8382 0x1a454180070efe 0xdea03ec06d00d6 0x22c044807d0602)) (q (w 0x16e203ec02b0eb6 0x18e44c840878442 0x1b418084eb0eda 0x1dfc3b8806b00d2) (w 0x634015875b000e 0x1ac034808d0193 0xd341b8408d80da 0x1dfc0458089011a)))))) (q (q (q (q (q (w 0x12443b54089800e 0x13c43a483950152 0x1de42f48947055a 0x25545aa854b0eea) (w 0xcac13c8765164a 0xbd43ae8763033a 0x22416a836b0616 0x1a403680c91506)) (q (w 0x6343b8837f00d6 0xac3ad80070efe 0x6040d4402b80fa 0x1ae1a982ca80d3) (w 0x1dfc015864900f9 0x19245184007800e 0x8cc11881e48057 0x1f617f82b080db))) (q (q (w 0x1c22044c4fd120d 0x5c093408b9096 0x31600a80c4811b 0xa2c07082ef059d) (w 0x41619c8a1a8193 0x28a2035c2eb00d5 0x1c479417d8022 0x4c008873c831b)) (q (w 0x2234115c007001e 0x3c00986c484f7 0x2ba216ec0070022 0x28457543798aa6) (w 0xf560c0871486ff 0x29aa22fc44d0d11 0xa4c57b448784b6 0xe061c08af48c73)))) (q (q (q (w 0x2d2a332c2f31679 0x155c50446698ab6 0x1a2604287088cf7 0x291236bc457140d) (w 0xe343a646e98e26 0x1af601186bc8e13 0x2a9a354c0230d51 0x1e42fc4715810a)) (q (w 0x4bc03145f78bee 0xa5c3aa45f9800e 0x1d362cf89dc8e47 0x5f233cc2810cf1) (w 0x39c252417d800e 0x1d6e131817c8eab 0x218a3aec0450411 0x10ac1d7476182aa))) (q (q (w 0x17ea3b1c3f507ee 0xc3c1ba476584ca 0x1dae2f8863e8ecf 0x1dc629185ef0c79) (w 0x1daa3bac5f11375 0x55c3ad476b86c6 0x1dee0e282ca8ef3 0x11ca3bfc8e709bd)) (q (w 0x137c415c445084a 0x1fd427687fe9117 0x3c533488d827a 0x1d8431e48cb800e) (w 0x49a46ec0070c82 0x192446e48ef8142 0x23ce0ce879c91e3 0x24563ce89550fb9))))) (q (q (q (q (w 0x245e3d882810f5d 0x219248ec3551505 0x12dc250491f87f6 0x38c09080a6924f) (w 0x24fe0e182049257 0x1ec2451c1c51145 0x2845874941955e 0xa041634943829e)) (q (w 0x38c03742c78672 0x24761ab891c928b 0x25460da81b70341 0x1eba4a9c2811465) (w 0x176c3de496585c2 0x259e1df84a08bb7 0x1912477c14f11dd 0x394169496b8bea))) (q (q (w 0x21f62c8887c92df 0x264600c840f0449 0x26ee226838f0829 0x88a4e5c3b50f81) (w 0x16dc2dd855b04ba 0x16dc12f8222940f 0x26c15942238b7a 0x21ce14b887305e2)) (q (w 0x124c24b84c10755 0x229625b88a49413 0x3a2514c26303a5 0x114426f4a338136) (w 0x161c3b08584948b 0x29fa3b0c007059e 0x3a2535c0070026 0x29be25084ab097a)))) (q (q (q (w 0x1252538c23f0571 0xf42c44a7f8966 0x5f400780130022 0x1c0314a83800e) (w 0x218e003886280c7 0x11a024c0070091 0x1c50b4047800e 0x4e0038012942f)) (q (w 0x42007c007001d 0x1c5014011800e 0x29660038a589407 0x299a553c0071631) (w 0x1c0044a67800e 0x2610a8320800f 0x42560c5f50c7d 0x2dc4413421d843a))) (q (q (w 0xcb431988d90a06 0x175c2804ad99576 0x2b2e56c8acb0a03 0x128256cc1a30561) (w 0x102c0314ae58962 0x2ba627084df023a 0x28f40b086a10319 0x133c14580c901c2)) (q (w 0x2bae0e482ce8d43 0x41a57ac0bd0565 0x95413a41078bc2 0xa4414786da95ef) (w 0x1fdc09b87a09607 0x12aa586c7d70f8e 0x17d44654b0f942e 0x13142494b198be6))))))) (q (q (q (q (q (q (w 0x2cf62c88588965f 0x3c24b4c2e912d1 0x6a25a5c2e9007e 0x2d5615880c700ba) (w 0x2d8e2ab85550071 0x17c09884710a79 0xa2c176877a96cb 0x2dce2f7864496e3)) (q (w 0x2dd60e88a590955 0x2a0c11585750955 0x442f986b096ef 0xf25bcc1cf0aae) (w 0x2dee1e483cb001e 0x2df614582ed1389 0x232a5bfc68d0cc5 0x162a5c0c5ed0bd6))) (q (q (w 0x445bd4b8396c6 0xd3c46582ce970b 0xd440c6828b05d6 0x3c00986da970f) (w 0x12bc22489849713 0x1d845b449859332 0x2e360728b629717 0xd1c1914b8f9106)) (q (w 0x2e4e1798aea9723 0xf2c1a8834f1709 0x39c1a882d2970b 0xa61b28028972b) (w 0x2c645b18a550071 0xa601482d312de 0xf25cbc0e71631 0xf145874b998792)))) (q (q (q (w 0x9c40ff4b0f8026 0x16441de88209737 0x14ce299848e973b 0xbe450b81c505a1) (w 0x259a50bc0e11486 0xbd41684a43895e 0x299c5bb4b9f81c2 0x2c3c164858a94cf)) (q (w 0x2dec53380730aaa 0xd8c1b2863716f2 0x25745cc84aa8c6f 0x18de31b8645172e) (w 0xa5c322858112dd 0xd945bd4a67907e 0x5441f8a6706c6 0x299c31b889694cf))) (q (q (w 0x3c0e8896e8c6f 0x127c33d4a67852e 0xa60e882d30052 0x184c14a8b990b15) (w 0x148c53381d10052 0x148c0be40298a4a 0x2c3e06d80a694cf 0x2de62c58b631121)) (q (w 0x74a533c52514cd 0xf0c59e4b9784c2 0x2e862ce8588967b 0xae253fc0c114fd) (w 0x12cc5a84ba3834e 0x2e9e30982b4974b 0x24fa5d4c2890c21 0x2bd4031493f8346))))) (q (q (q (q (w 0x2c144a684e495eb 0xddc17a81709757 0x445c44bad86e6 0x2ebe289850f1713) (w 0x15b60d985dd0ad9 0xcd619a8337104d 0xca22eec4ed1001 0x1b225d8c155029e)) (q (w 0xde43624bb38842 0x1bf637e85d10b96 0x137a5dacac50f41 0x155c30a4bb78a32) (w 0x2eee31989e09773 0x27825dec4f90666 0x2ef426f4bbf9586 0x2ef61a683950cd2))) (q (q (w 0x2f061d583eb0941 0x113426e80190806 0x1f025decb05177a 0x2f0e3d6881512aa) (w 0x2b625e2c3070561 0xc0457e4bc7860e 0xfac1f084a09793 0x2f3617582b09797)) (q (w 0x17245e7c5511291 0x162c0c4861497a3 0x17c0938b048313 0x2ef400c80150756) (w 0x4bc0934bbd80ee 0x30c0d2806297a7 0x1f725eac295179a 0x2abc5ebc7e3076a)))) (q (q (q (w 0xf8428c84a097b3 0x138a5decbbd07d6 0x15925edc15902a2 0x543ac4bdd8326) (w 0xebc4738bdb00be 0x9742dc47598032 0xd240084bdf84ca 0x2f8e271812317c3)) (q (w 0x239c5f1815917c1 0x423acc759177a 0x6425f1c35f06c2 0x156c5ef4be58436) (w 0x17c0938baa97bf 0x1d400c80150756 0x124c5e98baa97cf 0x1d45f383eb002a))) (q (q (w 0x13823accbdf0eb2 0x2f9e0ac8bdf82a2 0x2ef45f387590021 0x2ef45f38be08eb3) (w 0xe241d647598eb2 0x10ac1d84bbd87c2 0x5c3a24be187d2 0x43a5f4c3ad0762)) (q (w 0x2fae050837f17a6 0x2e0e25380a11705 0x2fb65c184f9177d 0x7fa5e9c09d17a5) (w 0xe545f64bef8326 0xfac1308265177a 0x137c1aa807517d2 0x2eea5f6c8e709ca)))))) (q (q (q (q (q (w 0x2ae43f84bf189f2 0xaca5f9c7fd1032 0x1d141d74bf585d6 0x13923a2c013001e) (w 0x2edc3a24bf791ce 0x2fde4738bdb17ee 0x2fda5fcc24b0fbd 0x27625f6c34917da)) (q (w 0x20dc0098bf7801e 0x20de4738bdb072a 0xccc1ca8bf109bd 0x1d645f6883711ce) (w 0x19fe2c7867e906f 0x109c1c5844d1781 0x124a5e0c4df129a 0x17c1d58bed87d6))) (q (q (w 0xd54009800f024e 0x5445e98bc10a3e 0xaca5e0c8371756 0x2f4c5d54bfb85fe) (w 0x3941e2803c97fb 0x12945ffc4a11196 0x300e55584de9803 0x2f9c5fe849307d6)) (q (w 0x4c00789f697fb 0x2fc45fe4c058a32 0x2f0441b8333072a 0x1f4c16d87c0906f) (w 0x176e2ed87ba9783 0x1ec25f8c4ad1801 0xa2c15a4bfd91e6 0x2ec5cc84a69803)))) (q (q (q (w 0x301e5a884931466 0x30264a6838b00e5 0x13e428c86331711 0x302426f8349069a) (w 0x2f9c41b8bab024a 0x1bba41bc7590666 0xcac3e040018002 0x29e653c87c08ddf)) (q (w 0x1f8a605c5fd0455 0x303631986ef8dde 0x12ac25084bf06fd 0x20544e0880e981f) (w 0x2562608c8190fe2 0x113c5ad49598522 0x302426f4c13801e 0x22e436d4c0990ae))) (q (q (w 0x99450c8a06982b 0x239c3a284e4982f 0x281e0308a068e8b 0x137c36b845716ba) (w 0x239c5ed8c170e8a 0x206c1da88128e8b 0x124c04d887696bb 0x2aa403883eb07c2)) (q (w 0x1d141328c17104a 0x2fb260bc759106e 0x137c2708aab17a6 0x2aa450383aa9833) (w 0x1745ac8222940f 0x2aac272812700be 0x2aa41f58c049553 0x305c3ac883717ce))))) (q (q (q (q (w 0x2f4c5f68a069553 0x5c0078b0508ae 0x1d145f38c191552 0x1d1660b8759106e) (w 0x3052503c84d001d 0x20940384aa9801e 0xc742724b0584ca 0x4c60a431d8b76)) (q (w 0x2c1418e863b08ae 0x239c5ed8b5b09be 0x1d1441b87590666 0x2c161a687448c77) (w 0x16e25accb6d0db5 0x8645828b5916be 0xe545b3885715d2 0x2d663a288370eb2))) (q (q (w 0x2aa25b6c3490e89 0x2aac18e84570026 0x305218ecbe70666 0x1d64199831d074a) (w 0x2d645b68c13106e 0x2c1431d8be70e8a 0x150c1b48622863b 0x4c0088bf686d3)) (q (w 0x1d1603c83668c77 0x29a3acc9bd00dd 0x5540a8806f052e 0x2aa61458bf4906f) (w 0x3002582c28b1799 0x1dc3a24b5985da 0xa3c14889f68e8b 0x2f6e28c801096db)))) (q (q (q (w 0x18544de829100dd 0x2fd632488ea97db 0x12825fbc28d056d 0xa640d54c018a36) (w 0xa6c14c89f6980b 0x14644654c138c2a 0x305e10c85bc982b 0x306e12e82570481)) (q (w 0x129a602c28d1809 0x204260acae5182a 0x253260ec5d10b96 0x307e26f8c1900ee) (w 0x18ea610c00f024d 0x1f3a611c51f0a42 0xce45fc4c258496 0x27845dd8c25984a))) (w 0x17c47784a69777 0x309e1d788e709ca 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(0,10201006085),(3,0xe106f82b814e0a2),(4,0xbe05d82c815a0a3),(5,0xec075839c1760af),(6,0x7c83841aa0b7),(7,0x6702b813c093),(8,0x6702b814609e),(9,0x67030c15c09e),(13,0xd40610288124054),(14,0x10007c839c1c20c9),(15,0xfe06102600b805801e00c004000c004),(19,0xbe05b82a414c096),(20,0x3fc1dc0e706f82f816e0af),(21,0x7f83e41aa099),(22,69825095778335),(27,0x610288124089),(28,0x61028812e092),(29,0x61029c144092),(30,0x638308144092),(32,0x840120030009),(33,0x4200900380140080032014),(35,11275534473),(36,13423018121),(37,13423149193),(39,0x19902600b0020004),(40,0x8003fc1dc0bb),(41,0x7403601a80d00660324184088),(42,0x6a033018a0a3),(43,17114603703),(44,0x3f81800b403e0170078020006),(45,0x1cc0de0670320184096),(49,13691617436),(51,0x32a04e0170078020006),(52,94569476980901),(53,0xff05b82d41640a6),(54,30789345812518),(55,0x61028813e092),(56,0x6102bc144092),(57,0x678308144092),(61,0x6d836013e096),(62,99517749076132),(63,0x17c0b805b82c81520a3),(64,0x90008403c018),(67,0x1dc0ec07583881760a3),(68,69825901371471),(69,0x5f028813007e02e016004000c004),(70,0xc305d027813809b),(81,0xb60598278130097),(89,0x11402a00d002a012),(98,0xb40518270130095),(99,0xd404e026012a092),(100,0x5b82d414c099),(101,0xd405a0270130095),(105,0x11600f006002e012),(106,3219773),(116,0xb604f026012e092),(130,0x7f01d80e006e026),(131,0x6140fe06f0358078020006),(136,30789882634260),(137,0x8d0168036017),(155,0x7382ec16e0a9),(156,8523096095),(158,14631469153),(163,0x1c20de06c034013e09b),(166,0xe006f8284138098),(173,0x6a02ec152054),(175,0x3801b80d404c016),(176,0x5b82c813e099),(177,0x90018004201e),(184,0xe00508278138098),(190,0x6702b814e09e),(194,12349513891),(196,0xee073838818c0a3),(198,0x6702fc14e09e),(202,0x3801a80a4046014),(208,0x24803401600a004a022),(212,94569275629730),(213,98967322140834),(214,98967590576290),(220,0xfe06f035818406a02e00f004000c004),(221,0x24c06601700a004e022),(222,0x24c06601b00b804e022),(233,0xb605702a014e0a2),(234,0xe605702a014e0a2),(235,0xe607102d81640aa054029014609f),(236,0xe605b02b814e0a2),(241,0x2700fc0740360170078020006),(244,8523669551),(248,0x10005f02e013a09b),(250,0x3601920b80548280132094),(257,16039813193),(270,0xeb06702ac14609e),(273,0x3b01d60e206502e81580a2),(277,0x1dc0e7071033815c09e),(293,876612),(295,0x19806202e01600a004e022),(310,0x13001880b8058028),(314,97318457409704),(317,0x3b81d00e7071032415c09e),(322,53881774465043),(350,0x7f037019c072037),(351,8523489359),(355,0x7f01d80dc04c016),(366,0xe606702b813c066),(398,0xec074836c18a0bf),(410,0x62009c03f01d80dc020006),(415,8523276335),(417,0x2600fc06c0350170078020004),(436,0x4001f20e106f03601a00bf),(444,0x73838c12406a),(447,0x5b026c130097),(448,0x14402a012c090045),(450,45084607799346),(464,0x288054026012008a042),(469,0x66032018a0c2),(470,0x6a032018a0c2),(471,0x6a033018a0c2),(472,0x6a03301900c5),(474,1040487),(475,0x146033013808e042),(486,0xe6067032018e0c2),(488,0xf905f02dc16a0a6),(490,0x5d02b81560a5),(491,0xb805b82c804e017),(527,0x1bc0c601c00dc064026),(540,778319),(541,7449731120),(556,0xa701f00e006e032),(559,0x73032c1900c7),(561,7382769741),(563,0x2a00600288138098048),(565,0xeb05f02ec1640ad),(568,0x6883381980c8),(569,0x70034419c0cc),(570,0x7003441980c8),(573,0xe106f03601a009f),(574,0x31a05b029808800c004),(575,16711852228),(576,0x30a05a02a014c084012),(579,0x5d02b01560a7),(580,6577365013),(617,0xf90738324170099),(640,8523571279),(642,0x30017c0b404e0170078020006),(662,69825498406943),(665,0x101070837c1aa0c4),(668,69825498374175),(674,319523),(694,0x6b033818805e029),(720,0x4a80de06301700b0056022),(728,0x3bc1d60e305f02ec16409a),(736,1941738),(737,7382818854),(749,0x1d40e605a01fc0de034),(750,0x7303680cc055),(763,0x7f03bc1d40e6),(764,0x6602b0136095),(771,901137),(788,0x10007c83a01b0099),(795,0x7f839c1bc0b7),(796,0x7f82ec16e0aa),(797,0xea06702b813c044),(808,6577299529),(809,0x7f035819c06e029),(810,0x8003e41c20b8),(811,0x189031804800c004),(812,0x19102600b0020004),(813,0x33204e0170078020006),(814,3252489),(815,56629546901545),(816,0x6f01c00dc06402f),(817,0x18c02600b0020004),(818,0x5b82bc152096),(819,0x19502600b0020004),(820,0xec07583281760a3),(821,0x30a04e0170078020006),(822,0x27013005c02c00f004000c004),(823,0x31804e0170078020006),(824,3186987),(825,3187007),(826,0x8003e416a099),(827,3252501),(828,0x39c1c40c603f80ec070037),(829,0xee073831815e0a3),(830,3252503),(831,0xf907703a41ce0e206302d815c0a2),(832,3219739),(833,0xde06c033c192096),(836,0x31005f02880fc05c006),(837,3219749),(838,3252517),(839,3219755),(841,3252519),(842,3219787),(843,3219805),(848,0x1c20c905c02dc16a099),(850,3318091),(851,16040058942),(852,0x1300840290128048020006),(853,2711877),(854,3219781),(855,3252549),(856,0xee073838819e0a6),(857,3187015),(858,0xec075839c1b60cf),(859,5503361059),(860,3187019),(861,8523702314),(862,0x15408a0350128048020006),(864,0x2a013009004502100b0020004),(866,0xe60610288124066),(867,0xce0570278130018),(868,0x1800b405402600b0020004),(869,188421),(870,13422567431),(871,0xc205a0288124034),(872,3187055),(873,0xc80610288124048),(875,0x1d60e206f833c1740a2),(876,0xea061028812406a),(877,0xfe061028812407e),(878,8523620431),(880,0x75839c1760b5),(881,5167816745),(882,0xe00610288124060),(883,0x1700b705902a4146096),(884,0x3980cc04e02600b805801e),(885,0xf907383601700a9),(886,0x7f01c00dc06401f),(887,0x7f02e816807e),(888,0x1fe0eb05d82c815e09a),(890,0x6f0324132096),(892,0x1f20b505902b0144094),(894,0xc205102480fe06f),(895,0x3a01700af0548290146088),(896,0x6e03381880be04f),(897,0x3841aa0b805a8280132096),(898,0xff075839c18c0a6),(900,0xee075835418a0c3),(902,0xce05b02b813c036),(904,0x1dc0e8073831815e0a9),(906,0x3001500a204e0260120052004),(908,0xff05d82c815e0aa),(910,5704851476),(912,0xf906a8308144092),(913,0x5f02e016e093),(914,6912581673),(916,0x3b81da0eb05a82cc15c0ac),(918,0x7c839c192099),(920,0xf907383541920b8),(922,1351778),(924,0xee07583881980ca),(926,0x1dc0e70710308144092),(928,0x3641aa0c905a027012a092),(930,0xfe06782fc1740b6),(932,0x3e01dc0e707103641500a6),(934,15435915332),(936,0xe006d0308144092),(938,0x6f036016e09f),(940,0xeb06102d413e092),(941,0x77833814e09e),(942,0x3a01920b805802a4148099),(944,0x74039c1c40bf05c02dc1640a6),(945,0x3a01b00d40648318184088),(946,0xef075039819c0bf),(947,0x10007c82f8140099),(949,0x10007f83ac16e0af),(950,0xda06702b813c05a),(952,0x8003fc1d60cf),(954,0x8003fc1d60af),(956,0xef06f833814e097),(957,0x17c0b805b82c815e0a9),(959,0x6f036c1a80c5),(1038,0x29405a0270130096045),(1039,0x1700b505902a4146094),(1040,0x1d00e706302dc1660a9),(1041,0x6c031816e099),(1042,0xee07603ac18a0c3),(1043,0x31004e0170078020006),(1044,901197),(1045,15034097867),(1046,0x67027010806e02700f0048020004),(1047,0x1c40db06783181880c3),(1048,0x7383841bc0c9),(1049,69826370822199),(1050,0x5f02ec16a09a),(1051,0x1840bf05b828813e094),(1052,0x7f83ac1b60cf),(1053,0x1cc0e0031018008c026),(1054,0x6f0308144092),(1055,0x6f031816e093),(1056,0x36019e0cd0648318188088),(1057,0xec075836c1860aa),(1058,0x30a042011004800c004),(1059,7181492262),(1060,0x8003fc1c20be),(1061,0x18902600b0020004),(1062,0x7583781b60cf),(1063,1450064),(1064,15772475570),(1065,0xce03e01c00dc064029),(1066,0x5d82c813e09a),(1067,0x6f036c176093),(1068,0x9501c00d4064024),(1069,0x7f83b817609f),(1070,0x10007f83841b60be),(1071,0xea07303800de060),(1072,0x3601920b80548280132096),(1073,0x77831c17e09e),(1074,7382851658),(1075,0xf907383181520a3),(1076,0xe105f02dc160099),(1077,0xee07583281760a3),(1078,0x7c83781aa096),(1079,843812),(1080,0x5501b80d4052019),(1081,0xf905b82d414c093),(1082,0xff07083401920a0),(1083,0x6a832418c096),(1084,6107602949),(1085,0x3e41ce0d00648318188088),(1086,0xe707103241520a6),(1087,0x73832416e099),(1088,0x1d00b805682a4148088),(1089,0x738354192096),(1090,0x8003e41b00b7),(1091,98959805005829),(1092,0x6a8318132096),(1093,0x7003781b60d1),(1094,15034171604),(1095,1884165),(1096,0x7f836c18c096),(1097,8523669566),(1098,0xf9073836016a0a9),(1099,0x8003fc1bc0b7),(1100,0xe705b82d4152096),(1101,0xfe07c83640fc054),(1102,0xeb06f036c18609a),(1103,17114603679),(1104,0x6d831813e096),(1105,0xbe05b82c815e0a9),(1106,0x7f83e41c2096),(1107,0x7f83841aa096),(1108,0x5f02dc16a096),(1109,14496292887),(1110,69825498669118),(1111,0x7f82ec16a09a),(1112,0x7f83e41d00b8),(1113,0x3a01ce0b805b82c0152088),(1114,0x8003e41d00c9),(1115,0x8003e41d00b5),(1116,14966317118),(1117,0x7c83a01b00a9),(1118,0x7c83a01aa0a9),(1119,0x8003e41aa0b8),(1120,53332622778400),(1121,0x7c83a01aa0b8),(1122,0x7c83a01c20d8),(1123,0x7782c41580a8),(1124,0x8003e41ce0a9),(1125,0x6702b813c097),(1126,0x6c035419a0c3),(1127,0x75836c19e09a),(1128,0xf905f02dc16a096),(1129,0x5d82e016e096),(1130,0x1c40cf06683181880c3),(1131,0x13006202e01600a0020004),(1132,8523472958),(1133,0xf906c032416a0a9),(1134,0x10007f837818e097),(1135,0x6c035419a0c9),(1136,0xe706f0360192096),(1137,14227873797),(1138,0x70836c1b0096),(1139,14228742341),(1140,14966317166),(1141,0x8003e41b00b5),(1142,6577365065),(1143,0x5d0270136097),(1144,0xff07c837818e097),(1145,0xba05400e806a025),(1146,0xee074039c1c40c9),(1147,0x5d82e016a0a4),(1148,0x10007f839c1bc0cf),(1149,0x8003fc1ce0cf),(1150,0x76832018a0c2),(1151,6912786470),(1152,7382818886),(1153,8523669574),(1154,0x7f82dc16a096),(1155,69825901346895),(1156,8523669598),(1157,0x1b60be05d82c8154093),(1158,0xbe05c02bc1520a0),(1159,6510157872),(1160,0xe6067032018e0c5),(1161,0x5d82c815403f),(1162,0xe605d02a0074035),(1163,0xba05b02d0068033),(1164,0x18402600b0020004),(1165,0x1dc0e7071032418c0a9),(1166,0xff06702fc168034),(1167,13624000619),(1168,0x1ce0be05d82e016e0a9),(1169,0x3e01c00dc06a016),(1170,7382769737),(1171,0x7c83841bc0c6),(1172,876580),(1173,0xdb059027c128093),(1174,8523702366),(1175,0xe8073831816e0a3),(1176,0x1dc0e7071031816e0a3),(1177,0x10007c83a016a0a9),(1178,12818833502),(1179,0x3801a80c8052014),(1180,0x750398136093),(1181,60480052191267),(1182,0x7082dc132088),(1183,0x3a01ce0b805a82a4146088),(1184,0xfe07002e8168034),(1185,0x5d0284136097),(1186,0x61028813e097),(1187,4563836969),(1188,0x6e033818806e029),(1189,0xaa03801a80c8048019),(1190,0x7503381960c5),(1191,0xf90738340192088),(1192,0x4900ce03701a00b004e025),(1193,58829375496247),(1194,6912647209),(1195,0x700284136098),(1196,0x6a82d4148093),(1197,0x7c82ec16a0a4),(1198,0xe705f02dc146096),(1199,0x5f02ec16e0aa),(1200,7181492294),(1201,0xf8074832418e0a8),(1202,0x16c0b403c80e4068019),(1203,0x6f036019e0c9),(1204,0xf20490148098048019),(1205,0xff073837817c0af),(1206,0x5c02d4164025),(1207,0xbe05b82c814c093),(1208,0x5c02d4164062),(1209,69825297080375),(1210,69826169856094),(1211,0x1ce0de06182d813c098),(1212,15168086163),(1213,0x1dc0e807383881520a3),(1214,6912884786),(1215,0x7f01d80e006e016),(1216,0xee074039c18c0c3),(1217,0xff075839c1bc0be),(1218,0x39c1aa0cf0648318186088),(1219,12818833518),(1220,0xbe05802a4140099),(1221,6912909385),(1222,0x3601aa0d0066832418c088),(1223,0xba059827813809b),(1224,0x19e0cb06182b81580ab),(1225,0xdb05d82c8154093),(1226,15772180658),(1227,0xd505c02d4164093),(1228,0x7383781aa0c9),(1229,0x7f83e41dc0de),(1230,0x7f83e41b00b8),(1231,0x7f83e41bc0bb),(1232,15168135351),(1233,0xff07c83ac1ce0de),(1234,843844),(1235,0x7f83b81bc0bb),(1236,0x31018409004501900b0020004),(1237,15168086179),(1238,15705358435),(1239,0x6f031817e09f),(1240,0x8003e41d00d5),(1241,17181958303),(1242,16711852180),(1243,0x5d02d806a033),(1244,0x3981700b705902a0144096),(1245,0x6d03301960c7),(1246,15772065955),(1247,7181492304),(1248,58830785093705),(1249,0x1fc0e605b02a00fc046),(1250,0x1ce0be05c02dc1640a9),(1251,0x2880540260120048004),(1252,0x3801b80c806202f),(1253,0x7f02d00ce034),(1254,0x6f036019e0c3),(1255,0x1d60e206783181880c3),(1256,0x2000f906c03241700a9),(1257,0x7c83241700a9),(1258,0x610248118052019),(1259,0x7002d00aa034),(1260,0xea0610288124044),(1261,0xee074039c1c4047),(1262,15705358404),(1263,0x7f83b81b60be),(1264,0x7f03a80fc044),(1265,0x6f03601920c3),(1266,0x70832418c05f),(1267,0xdf05d0270136092),(1268,58830785101898),(1269,0x5f02ec16a0aa),(1270,0xea05b01fc0bc03b),(1271,0x3a817c0bb05902b81580a2),(1272,0xeb05f02ec1640a3),(1273,69826371133531),(1274,0x7503680d4061),(1275,0x6c0308144092),(1276,0x10005f02e015e0a9),(1277,0x5f02ec14e0a3),(1278,0x7503801b406a),(1279,0xa701c00dc064016),(1280,0x2020e106f82f81700b0),(1281,0x39c1b60b7057029c13c096),(1282,0xe206f833c1880c3),(1283,0x1d60de06d82b813c093),(1284,0xe106a8330184094),(1285,0x7f03680fc061),(1286,0x7f03801b407e),(1287,0xf204901800a4048019),(1288,0xb605402600f2039),(1289,0xd505c02d416409d),(1290,0x1d00df06c033c192088),(1291,0x3fc1aa0c305f02dc152099),(1292,0x1dc0ec075832815e0ad),(1293,0x3e01d80e006e026),(1294,0xb605a02a00f2039),(1295,0x7303500c6054),(1296,0x13002800b8058028),(1297,0x1bc09c03e01c00dc06401e00c0048020006),(1298,17181909145),(1299,0xff07783680c605a),(1300,0xef05b02a014e0a2),(1301,0x10007c839c1aa0c9),(1302,0xbc05b029012802e013),(1303,53331213467656),(1304,0x8003e41aa099),(1305,0xb604f026012e095),(1306,0x7f027013007e03b016004000c004),(1307,98966449619093),(1308,0xea06401a80c2051),(1309,0x93019807003601800b8052008),(1310,0xbe05c02dc164099),(1311,0x7f03a01ce0e207003681aa0c9),(1312,0x6f036016e099),(1313,0x6f035419e0c9),(1314,0x7783781b60cf),(1315,69826169806921),(1316,0x30a055029808800c004),(1317,0x1cc0b605a01fc076034),(1318,0xaa05301c00d4064024),(1319,0xe607001fc0de060),(1320,69826169495607),(1321,0x75037c1960c5),(1322,0xee07383881860a6),(1323,0x500248110052019),(1324,0x1ce0c705b82b814e09e),(1325,0xee07603ac15a0a3),(1326,0x8003e41ce0c9),(1327,5704851492),(1328,0x6f01c00bc052024),(1329,0x7c03a80f0063),(1330,0xf807501fc0f006f),(1331,0x7f837c15c0a7),(1332,0x1b40d505a8278136095),(1333,0x19c0ae0540278124028),(1334,0xea07001fc0de060),(1335,0x1bc0c906302d813c092),(1336,0xed05c02d415a094),(1337,0x738378192096),(1338,46734143701000),(1339,8523702334),(1340,0xfe07502d00de034),(1341,0xe605a01fc0de034),(1342,0x7f03800fc055),(1343,0x6a831016a099),(1344,0x3f01c007c032008),(1345,0x1dc0e8073833815c09e),(1346,0xbe05c02dc15e0a3),(1347,30789882683399),(1348,0x1dc0e7071031816e0af),(1349,53332622811168),(1350,14698496159),(1351,0x490230110052019),(1352,15772041379),(1353,15772082339),(1354,15168102547),(1355,0x74833018e0c5),(1356,5),(1357,0xc205e027012405c02c00c804000c004),(1358,0x7c839c1bc0c9),(1359,7382343721),(1360,0x7f03980fc063),(1361,14295834820),(1362,0x1bc0db06a8310168098),(1363,0x8003fc1c20d8),(1364,12282405012),(1365,13624737989),(1366,0x6c03541960c8),(1367,0x7f038016803b),(1368,0x18403080ec020004),(1369,0x30813807602e00f004000c004),(1370,0x10007082f816009f),(1371,8523227183),(1372,7181344841),(1373,8523309103),(1374,0x5c02d416406b),(1375,0x6a02600a804901c00a404c024),(1376,0x10007f839c17c0af),(1377,0x7503980fe05e),(1378,7181082665),(1379,0xea05b00d806a029),(1380,1458275),(1381,0xfe05b01d804000c004),(1382,0x7c83841b00b7),(1383,16711950489),(1384,0x7c83841aa099),(1385,16711950519),(1386,0xb404e026012e095),(1387,0x6b033816c0aa032),(1388,0xb805a82c81520a3),(1389,0x8003fc1ce0af),(1390,0x1cc0df06c032018a096),(1391,0x6a8324188094),(1392,0x8003fc1bc09f),(1393,0x1f20e705b82a4148088),(1394,0x7c83781aa0c6),(1395,0x1dc0e8073838815e0a9),(1396,0xeb06f036c1760ac),(1397,0x1ce0b805b82c8152096),(1398,17114603710),(1399,53881573171235),(1400,0x5d82d4148099),(1401,0x1c00ce06102b813c060),(1402,0x1980b805a82c8158099),(1403,97318323159207),(1404,14497259618),(1405,15235481813),(1406,0xd505c02d4164099),(1407,7181082669),(1408,15101239444),(1409,0xfe06102d416607e),(1410,12282405028),(1411,0x75839c19e0ca05d02cc15c0a2),(1412,0x2a8114058022009004000c004),(1413,0x1f20e80548298148088),(1414,0x1a806602a00e806c028),(1415,0xb204d0264128093),(1416,0xff07703781760b7),(1417,0x5d82e016e099),(1418,0x10007c8360152099),(1419,0x7c03801b80c803e019),(1420,0xff077839c13c097),(1421,0x1840a80510248088035),(1422,0x185031804800c004),(1423,0x6f82ec15409f),(1424,0x7c83841b00b5),(1425,16711950517),(1426,6577102889),(1427,0xaa04501c00d4064024),(1428,12550856857),(1429,0x6302a814804a014),(1430,53881774579762),(1431,0x708354132094),(1432,14698143891),(1433,0x9803a01a00b0020004),(1434,0x7302d80fe036),(1435,0x7f01c00dc06402f),(1436,0xfe03801b80c803e019),(1437,0x7f83841b60bb),(1438,0xee07383241520a6),(1439,0x1d80eb071036c19e0ca),(1440,0xeb07182d80fe036),(1441,0x1dc0be05782a81520a6),(1442,4899495972),(1443,69826169856062),(1444,0x1fc0f807002f81700a0),(1445,0xf2049014806402c014),(1446,0xbb05b82d416409d),(1447,0x4401c00d4048014),(1448,0x6c035416a099),(1449,15168135349),(1450,0xd405c02d41640a8051026012a092),(1451,0x76838c1900c5),(1452,0xb705a82a4148094),(1453,0x6d8328176093),(1454,0x7f03e01cc078),(1455,1859652),(1456,0x1fc0ec07583981c40ce05d02b81580a2),(1457,0x73838c12e092),(1458,0x3841bc0d8067032013a095),(1459,0x7583781b60c3),(1460,0xe705f02dc1640a9),(1461,901165),(1462,0x6c030816a0b3),(1463,0x1f20d50280124052019),(1464,0xbe05b82d415e0a9),(1465,0xff075837819e0be),(1466,0x1ce0de05b829c13c096),(1467,0x3b81ce0de06702b813c096),(1468,0x3fc1dc0e706d831814c092),(1469,0xe706382b814409e),(1470,0xe705f02dc16a0a9),(1471,0x12502600b0020004),(1472,0xef075839c13c097),(1473,0x1dc0e706c031814c09b),(1474,0x73831c17e0b7),(1475,0x6702fc16e0b5),(1476,0xfe06702b813c07e),(1477,0x74039c1c40b805b82c81520a6),(1478,0x73838c16e097),(1479,0xe707183541920b7),(1480,0x5d82dc16409a),(1481,0xe705b82c8152096),(1482,0x5b82c814c09f),(1483,0xbf05b02a014e0a2),(1484,0x73831c144092),(1485,0x1700af0548298148088),(1486,0x1ce0c906182dc1660a9),(1487,0x5f02dc14c099),(1488,0x3e01dc0e706403181500a6),(1489,0xb805a82b4152094),(1490,14295670937),(1491,0xe305c02d4148094),(1492,53881573171219),(1493,0x75036c18a09a),(1494,0x4001c00be05b82c013c09c),(1495,0xfe070837c15c07e),(1496,0xbb05902a813e097),(1497,0x1800b405402880b0020004),(1498,0xd405401ac0a8035),(1499,14698537162),(1500,15503605923),(1501,0x1fc0ea05d02d80bc044),(1502,0x74835018e0c5),(1503,0xfe07503980bc044),(1504,0x1fc0b605a01f80f2039),(1505,0xfe07302d015007e),(1506,0xf905a82c81520a4),(1507,0xf905a82c81520a3),(1508,0x6a82d4164099),(1509,0x7483781920c5),(1510,0x5b82d41640a4),(1511,0x6e035819c06e029),(1512,58830784749609),(1513,0x5d0278136095),(1514,0x1aa0cc05b82d4146095),(1515,0x7f039817403a),(1516,0xfe07303801740b4),(1517,0xdf06d82b814609e),(1518,11073765444),(1519,0x6f036c17e09f),(1520,0x7483501a20c5),(1521,0xff06702fc1760a3),(1522,0x3881760b205782981480a3),(1523,14698406047),(1524,0x1a80c806282e813c09b),(1525,0xd805d02e016c0a004f026c12e088),(1526,0xeb071030816a09f),(1527,0x1700b00548298110025),(1528,0x3841bc0d505b82b814409e),(1529,0xfe075035019007e),(1530,0x7f83e41b00b5),(1531,0x5d82d4148094),(1532,0x7502e808803a),(1533,99517749076116),(1534,0xba05a02a0074025),(1535,0x3781b00b7057028813c097),(1536,0x7f836c1b00c6),(1537,0x6f036c1900c5),(1538,0x5d82cc1500a5),(1539,0x39c1b00d505b02d414409e),(1540,0x1d40de06d83141760a2),(1541,0x3f81d40e7071033815c09e),(1542,0xfe05d02d00bc03e),(1543,0xf906f031816c09b),(1544,0x1fc0ea073038019007e),(1545,0x7103601840bb),(1546,0x3e41b60d806a831815c09e),(1547,0x1d80eb07103281760ad),(1548,0x3a41bc0db06a831417409e),(1549,0xec05f82bc15a0a4),(1550,0x7503980fe06f),(1551,0x3a81d20de06d835418a0ba),(1552,0x19c0ba057027813809b),(1553,0x1fe0ea06f836c15c044),(1554,0x1d40ba05b01fc08803f),(1555,0x36c1b00d406303141840ba)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2474100,get4 yy_s2474100 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2474100 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30a630a857705a5 0x30ae272893913cd 0x232a616c15317a5 0xb3416580390396) (w 0x245e4db8916985f 0x1ba4dbcbd3056d 0x30b42724a5b94b6 0x296c0314c3189be)) (q (w 0x16e208bc1170242 0x214a090c55b043a 0x26c4fb4a5b8672 0x14845e94c33894e) (w 0x30d660f8bab0926 0xf8461bc3eb1801 0x2eea61dc59d1873 0x13e4477898f1852))) (q (q (w 0x17c26f84e5151a 0x165c1ca83af11ce 0x30fe228894c987b 0x307c5d58c2d0925) (w 0x310e1478bb89883 0xfac61d8c411879 0x30da61dc31d0b3a 0x2d0a61bc3ad177a)) (q (w 0x71c030867b044e 0x308c1d585950bea 0x307c61a83eb0932 0x137a113cc37072a) (w 0x239c02f85911856 0x1ee2611c3af075a 0x30946064c2b8656 0x141c2504c0d97f6)))) (q (q (q (w 0x30de0d382b0984b 0x263c6148c0d13c1 0xeac2ca805f11de 0x13e40a983eb091a) (w 0x308c60f8bab1882 0xc7461d8227072a 0x17d40e3858a844f 0x307e19587bc981b)) (q (w 0x8741114c238fbe 0x239c03085bd151a 0x30a62a986b5075e 0x16e42c58213090d) (w 0x220c28e88cb1702 0x30a42a986b50942 0x16742cb83eb07c2 0x54c6104487844e))) (q (q (w 0x16dc272805f0bda 0x154c55583ab1806 0x1eea614c5910d6a 0x30f63ee8c3b8656) (w 0x121c6148c390b29 0x9641bb4c45844e 0x45a623c0710242 0x165208bc0750bfe)) (q (w 0x89c2438c291796 0x31264d282dc9797 0x2d86623801116c1 0x2d82623c55b1865) (w 0x311c03180b90262 0xb741da8b8896c3 0x2a8655085609897 0x84c2dc85c70c5e))))) (q (q (q (q (w 0x312c5b08c4709f2 0xc741ca84930a32 0xfac1f08c270752 0x5ac0fa42139852) (w 0x1f744b987cc96c3 0x84a626c5d1188f 0x16545e58c450c9e 0x147411384871852)) (q (w 0xb9c3c242139796 0x3064473422785b6 0x97c2de448789be 0x141c2434bcb8b6e) (w 0xfa40a344878426 0x143460184e107d6 0xad20a3c213090e 0x13c4404421385fe))) (q (q (w 0x121e04d8038856b 0x30a6115867b0e79 0x682622c2810fa1 0xc2c4ab4b7f96fe) (w 0x25324abc37306ee 0x313e27084e50a3e 0x3146208850909bd 0x3144286811709c1)) (q (w 0xa2c17682b0822f 0xe401d802698a7 0xa0416f8a5a98ab 0x315e137824094b7) (w 0xdda59fc411167d 0x138a0fecb4903fa 0x53c25544e3829e 0x138e0ab84e298b3)))) (q (q (q (w 0x1f6c62dc4f10fad 0x317e050803898bb 0x5b60b688ef09c1 0xfac283853d0952) (w 0x1f7a1f4c3e907c2 0x137a630c9ed125a 0x3744654c638a0e 0x2176323885c81bb)) (q (w 0x263e2728a8d131d 0xadc1588309018d 0xad615a87f698cb 0xdcc1bb830f02e1) (w 0x190431f8521118e 0x17c03085930c92 0x51c42e83af075a 0xbc4159485d863a))) (q (q (w 0x186431f4c678516 0x124c49c85f118d3 0x147c61889e71842 0x300c02f84e50a42) (w 0x1ec228fcaab0756 0x30e428f4915922a 0x147e18e814710ba 0x1854249857318d1)) (q (w 0xeb402f898f1862 0x147c2c68aab0756 0x2c8228fc147063a 0x1dc5e9485d89a2) (w 0x24e66188bab129a 0x309a525c32b1495 0x30861d683eb177a 0x312a525ca4b1229)))))) (q (q (q (q (q (w 0x45c62889bd00e2 0x2ec1d4851f1272 0x51c61084c30926 0x1eb44a387c0822f) (w 0x164c08b800d1496 0x51c610851f072a 0x292e5558c30822f 0x30842618493022e)) (q (w 0x7441654117828e 0x45c2c68a4a984f 0x51c61084c30926 0xf844de8c32822f) (w 0x24e461083eb0926 0xf861f58c210926 0x1c4039806f1895 0x147c1f08bd89273))) (q (q (w 0x30c424943e1822e 0xdc2618c4b10a3f 0x2aac6184c3981ee 0xf860a38c2107c2) (w 0xdd413a807502e1 0x1864265861d06e6 0xeac02f80610a3e 0xf842c6858f1556)) (q (w 0x51c18e8c21022e 0x16dc5e585fe822f 0xf865f28010828f 0x234417884e3185d) (w 0x147e325853a89c7 0x318a0f4c1e90cd9 0x1bc62445ff91ce 0x2d0a5f2c07100e6)))) (q (q (q (w 0x1464625821b037e 0x30042fb84df151a 0xe542cb8be50cd2 0x2ef418e88e716b6) (w 0xa345dc45f7822e 0x6c27886e49843 0x17dc2ff8c211863 0x17de08b88e716b6)) (q (w 0x3192625c4f10ff1 0x60614683210302 0x16340c08c011271 0xeb45de805f0bee) (w 0xc744738b5b075e 0xfac1d64181822e 0x2403141818302 0xe542ca83a917ca))) (q (q (w 0x124c06180bb051a 0xeb608b8181063a 0x84409180730c75 0xc8441a82150432) (w 0xa341ca83a900c6 0x2df46108c068bef 0x17dc5558a8d0b3a 0xc7408b83ad0176)) (q (w 0xeb60c084930186 0x17de2e3862f0db5 0x15242b28193056d 0x18ee14686690d8a) (w 0x26b45ee82130b35 0x2f22109c28d0c76 0x1c44f7459b851a 0x18410988511842))))) (q (q (q (q (w 0x123455583ab16b6 0xc741ca83ad07d6 0x84e08b8181051a 0x15721d6c4c31641) (w 0xc8430a82150432 0x30c14683a900c6 0x138c1bf84a6842b 0x300c2728519079a)) (q (w 0xa3418e82151556 0x2ec5a881170426 0x276210ac1810926 0x85430a8bb90aa6) (w 0xa341ca84930176 0x84c25881170302 0x88419441818302 0x1cc0378c0a8427))) (q (q (w 0x2c6c367421580e2 0x157614c821489c7 0x155c1f081cd0021 0xe544ec43e18532) (w 0x114c22b858a8c77 0x155c14c86148d9f 0x2eac092863b13b3 0x17a44ef49ef822e)) (q (w 0x215c2714b1b863a 0x1b6c37e862e89c7 0x2eac14d86149757 0x6041ca84e309f2) (w 0x27bc58d81170aa6 0x16dc27c85f68303 0x16445558c0316b6 0x2c6c08b85530302)))) (q (q (q (w 0x48c194418193de 0xa64110801109c7 0x27bc35a800b0302 0x18a0c0c117063a) (w 0x137c2708427023a 0x294c5ad863a8bef 0x1ad608b863b9812 0x2614c80090bed)) (q (w 0xa64190821b17b5 0xc740048a53151a 0x3122004c1170d6a 0x864190829900e2) (w 0x138457484110246 0xc741ca885709be 0x17de0048181022e 0x27c2109c2990425))) (q (q (w 0x137410946b58532 0xa6c5f246698cd2 0x19a41ca84dd0646 0x60418e81170bee) (w 0x2d6c5f249ef8012 0x17dc334839513de 0x60418e81170012 0x45e18f85bc8013)) (q (w 0x4a0c0c18f0c29 0x63e5468b3f1796 0x255a18fc21118ad 0x28041b945f78c9e) (w 0x1424009831f03f6 0xc820fdc2730bee 0x7ec108831f180a 0x9c428385f683f7))))))) (q (q (q (q (q (q (w 0x7ec03183a30b3a 0x47428c8013063a 0x241c584e5151a 0x6743d041fb8a36) (w 0x97c2c545f78f6a 0xbcc5dd466984b6 0x1424009827106e2 0x193c0fe495789f2)) (q (w 0x2bdc2c541fd92ae 0xfa43278377118e 0xe540fe85970b3a 0x4b402e838d0712) (w 0x2a3418e801713ce 0x13940fd838d031e 0x7ee28d80090716 0x137a0fec2df0f8d))) (q (q (w 0x7ee004838b03f6 0xdca4abcbe909c9 0x1ea24f7c32104a6 0x2efa4f8c24b128e) (w 0x92c3de4a018b1e 0x312c40549f193e2 0x1f2c27887c694a7 0x185414689f09637)) (q (w 0xe54500838d072a 0x13e41c6818f03f6 0x280628d80090716 0x279c30c861d03e1) (w 0x2cfe2728c410c3b 0x30525adc4570bf9 0x5c59f4bab8962 0x14740094b3f8716)))) (q (q (q (w 0x1d44ab4bbb8a32 0x255c2c68bbe92af 0xc741ca8bbb167e 0xe2c1c6818f03f6) (w 0x255e50084f90012 0x17c1d8861d1869 0x18fa30ecc4f13ce 0x164c3248377118e)) (q (w 0x279c02e812d0c3a 0xc745008957189e 0xe340c781fb002e 0xe2c26f80090716) (w 0x14e437440098012 0x186c1b8412d8f9a 0x16341d841fb86ee 0xf401c84a8863b))) (q (q (w 0x255e2a8856e8c3b 0x279e25084b912ed 0x2806009812309cd 0x20d4193825d0449) (w 0x2efe2068012967f 0x16e00988cb00b5 0x2bd25edc45f0955 0xfb429f4af58602)) (q (w 0xfec26f43ed8a82 0x474203806297bb 0xe4a5f4c4e109be 0xa6c4c94c018776) (w 0x1f9427887e89327 0x2e461498b909807 0x18c211cc2390641 0xb7c3e14c05983a))))) (q (q (q (q (w 0x4ec0794c078f3a 0xb941748782982b 0x30560a18c149843 0x30d63da82db0f8d) (w 0x31063d982db0f89 0xf9625583e50949 0x128a06cc0d90071 0x2462251c507096a)) (q (w 0x28e43014c4b89ea 0x2ec24b4a399016 0x315e1748792989f 0xf2632cb870599) (w 0x247c26f4c698776 0xa2c17582ca923f 0x31b621e881c98d7 0x1a21cfc39f0ac1))) (q (q (w 0x13042474069846e 0x31c609c853098df 0x18a639c4231349 0x1c8c6174c758432) (w 0xa2c1df83bb170e 0x9340f24c2f85d6 0x7965308631048e 0xc8c190811d18e9)) (q (w 0x93621b856a848f 0x1ec2530c00f14d5 0xa4c1234a6b9652 0x104c6004247868e) (w 0x87c0074c018ab2 0x215c46783290a3a 0x138263ac1250536 0x5bc1bd4c778246)))) (q (q (q (w 0x1cc20b4c798616 0x1b665f486d898f7 0x69c63ec28d00f9 0x2c3e05b8b0e98ff) (w 0x122a640c32d1469 0xa5403f42a5854a 0x320e119856280ff 0x315603f872318a9)) (q (w 0x69c0ff4c8585e6 0x29343084c8785fe 0x2bce0098af2949b 0x1282644c2110641) (w 0x9741914c8b985e 0xa24143884484bb 0xa261cc84850c22 0x2112646c3b311fd))) (q (q (w 0x2d425d4ca491752 0x215c49c4c8f8992 0x32460d381a317d2 0x13824f1c9e316d9) (w 0x14ec1f184a31286 0xaca1f1c4b507da 0xb6c49141318262 0x1ad463a893887db)) (q (w 0x1c8c03f803c9247 0x30044918c4d0942 0xfa24a1c507096a 0x278c03e8c6f1922) (w 0xecc4f2407d8982 0x2e6a1f4c5951206 0xfa448441bf837e 0xdc41a48bd287d3)))))) (q (q (q (q (q (w 0x9c40b78045021e 0x3bc30684889207 0x1f32077c2e10dda 0x240c3c880ef1916) (w 0x4ec16e807d0fee 0x141427081350286 0x135c60e85d918a2 0x13e43a587730a52)) (q (w 0x3be17f8439096a 0x8c455b84210115 0x22e30286030c62 0x102c3ee82470f99) (w 0x318c0a1832b07da 0x18b407785050f76 0x10e40458c1d0bb2 0x1d2c3b9852909ae))) (q (q (w 0x239c4a1408b8e26 0x2b0c319833318c6 0x141c17f807d0c5e 0x2d9c199892280fb) (w 0xcac56186330fba 0x141c03e87bb01df 0x16542cb83e90116 0x8c4374407d96ba)) (q (w 0x13cc30486030492 0x202427e84ff0a56 0x242415a408b876a 0x18c5b68c368277) (w 0x123c06183a9074a 0x22c09d84af0926 0xccc4fc413b85fe 0x146428e863305ba)))) (q (q (q (w 0x13cc09640ef81de 0x3bc19785d905e6 0x20243dd862f0dba 0x165c09d808b076a) (w 0x1f603e864f0b2a 0x8cc59982891231 0x108c59686c88117 0x3be3e0819f0546)) (q (w 0x8cc211808b0d91 0x1c7c3be84d7053e 0x2a8429485490eae 0x3bc03e881510de) (w 0x1df426b8aa110de 0x1f440a85490e3e 0xdf41d0408b8a52 0x198c15886af1606))) (q (q (w 0x2a843f1832d09e6 0x13c42b1819311ee 0x1c7c3be83cf05fe 0x3be40788150a92) (w 0x2c3a096c2a31351 0xb0209dc1250536 0x7043e98bc11226 0x88414c8191035e)) (q (w 0x67c09641438ab6 0x1df41e78aa110de 0x165407787c10e3e 0x1524045880f0b2e) (w 0x2e2203ec07d102a 0x31d4467834b0692 0x22e60086db024a 0x3be3d882e70f0d))))) (q (q (q (q (w 0x1812123c6a50d3d 0xa262ea85c3048a 0x18f21d0c0db0071 0x104c0c743e98a36) (w 0x1ad4038418f8ab2 0xf945ed43ed86be 0x146c0aa815109ce 0x13845e984968913)) (q (w 0x240e42b806e91cf 0xd4c489c37f09c1 0x128422884bd0c8a 0x1f41f283bf09be) (w 0x122446549238b2a 0x53c270494386aa 0x277c2f888cb1353 0x158a4a1c3e51286))) (q (q (w 0x4401b854917de 0x4c00782dd02fa 0xd541ab836d06d6 0xb7660c88e682fb) (w 0x1f21b5c27306e1 0x250e49185951286 0x19124f2c1510c89 0x5f62cb807d02fa)) (q (w 0x1d416e49f99246 0x250c49189f90bf6 0xbfc0d182b89287 0x3c0088c309607) (w 0x13840a783e4961f 0x27e42f88b67161e 0x1654491894300fa 0x171c48f8a5293f3)))) (q (q (q (w 0x27e44a1892302fa 0x91e123826c82fb 0x248e0a581550219 0x5f603e864b02f9) (w 0x12241f28a451195 0x1f41f4864104ca 0x19120bec17d0b2a 0x15444f443e986a6)) (q (w 0x6462d981909287 0x225a050c0a109c1 0x1d42fd49e98c96 0xe4c03949f980ee) (w 0x1582587c45508a2 0x114420b4b2d8846 0x2fbe325863c97b7 0x1efa600ca450ec9))) (q (q (w 0x30043204c1985ae 0x117c26f4c018c7a 0x12dc626c4a11863 0x31be00b80e898c7) (w 0x121a618cc3115c9 0x319c30a89b90ab2 0x322e17889bd0516 0x32462cc84cd1641)) (q (w 0x12841f280e7185d 0x324e0be85990976 0xecc64983b51385 0x5f42cc84bb0942) (w 0x1ff41ce87f09927 0x164c1da8aa1192b 0x3042550c17d1926 0x121c1594c11876a)))))))) (q (q (q (q (q (q (q (w 0xf9447884a0992f 0xf960be85990976 0x12243b8826500b5 0x18643208c010c7a) (w 0xf961f28593189a 0x1866550848982fa 0x11c2478c1af108d 0x30062228aa1884a)) (q (w 0x123a64cc4c3091d 0x5f42cc8c9b898e 0x25644de8938993b 0xea41d285c5047e) (w 0x25662cc8c9d0012 0x327660e85c91031 0x16642638bf51925 0x30c2649c61902fa))) (q (q (w 0x186264fc17d0b26 0x5f464985931862 0xa5414b89388c33 0x30c62c98c629273) (w 0x16645ec864d07c5 0xe21f1c61902fa 0x117c2ad84ab107e 0x18665b384df0c2a)) (q (w 0x2d9c0be85931272 0x137c22f8c0e9273 0x32860be8c9389c2 0x328e3fe88ed0fe1) (w 0xf8c2c989391821 0xf8c2c98c6302fa 0x164c650493982fa 0xf9449c817d07c6)))) (q (q (q (w 0xf9615a83e382fa 0xf940be8c311921 0xf8c19587dc82fb 0x5f61f1817d0f76) (w 0x25644088c1d123d 0x327c1f1881502fa 0xf8c3ee8c3b02fa 0x2494407417d8912)) (q (w 0xf960be862087c7 0x122625f83110c49 0x4be04e812f018d 0x3044649828b0c31) (w 0x2f640be86250976 0xc0c5ec4619856a 0x20241da880e8c43 0x186631086189273))) (q (q (w 0xf9630c864907c9 0x1e9230cc32b0f69 0xad427887b912aa 0xc0c18689150c32) (w 0x134431443e587ca 0xed43fe44d18c9a 0x189c17b89128c43 0x12dc252864d09a2)) (q (w 0x16f21f2c3e502fa 0x189a1eacbcb07aa 0x174c41346298622 0x1d76185875c92b3) (w 0x264240ec41d1039 0x14445d7499180f2 0x107620e8c6c975f 0x2a9a52cc1d114b1))))) (q (q (q (q (w 0xa2c5a64aa78c96 0x6561728194969b 0x2f1a498c5571261 0x12b46124bc7851e) (w 0x2f662b48c9c9797 0x280a608c273190d 0x146c26f41d183a2 0x1a8617786a09407)) (q (w 0x26122b6c5510ad9 0x232c5bb4985877e 0x6262ab818896ef 0x2faa014c5f50051) (w 0xa3459f4beb829e 0x27be1a489ee967f 0x279a2aec6130ab9 0x2a644e349e78792))) (q (q (w 0x1c5654c8714938f 0xa24b7c29712dd 0xa6c2ae402986c6 0x6e62f081b88abb) (w 0x21ba096c0230259 0x59c29f45e1833e 0x6414e4167899e 0x17243fc429d802e)) (q (w 0x30ee008801a9863 0x3c00980110da5 0x3c0098c3a98c7 0x274618689d09877) (w 0x31b61bd825706e9 0x321e31983330d69 0x1564648c4130b7d 0xfb62f8821f07da)))) (q (q (q (w 0x240c500c4131401 0x48c10980750a42 0xa6c09286f09207 0xd8448143ed87da) (w 0x1bc614982ca86c3 0x1b62310c6210fed 0x63416746d990ae 0x324e21783b09207)) (q (w 0x1dea373c0e10dcd 0x1d8a3bdc29306b2 0x202a64ec3f5071a 0x11ca64fc7e91572) (w 0x32861fb83f50856 0x2a42652c9130949 0x303c2734a918532 0x32a607388ca994f))) (q (q (w 0xc9a655c0db094d 0x240c51e425d84ba 0xc82481c0e105fa 0x62c0ea8cad84b6) (w 0x32c62788938995f 0x32c43104cb382b6 0x1d3c3bb866c9963 0x1742e2466d8e2e)) (q (w 0x1eea65bc05f196b 0xd3432049cb9396 0x146c4cf83e49973 0x1dc50043e59962) (w 0x84c0374a0180ea 0x84e500812310ae 0x1e42500cb350fa5 0x2fa40384cbb876a)))))) (q (q (q (q (q (w 0x84642b821b0422 0x84a485c29b1215 0xa6403842138a1a 0xc824c9c25d1326) (w 0x4bc1934cbd84a6 0x20544c587f0997f 0x28945668ca49983 0xf9428384b70c9a)) (q (w 0x2b360308ae8944b 0x161a574c2fb0ef5 0x160a22ac58508aa 0x160a652c451089a) (w 0x1b4a661c5870eb6 0xde436d86e5148e 0xfca1bcc5570aaa 0x302401e80371056))) (q (q (w 0x2a0a369c85709be 0x16140e6818709c6 0x1b6e536880e89c7 0x161a372c5cb0ff1) (w 0x17f2415c58f038e 0x98e2c3858304c6 0x222c01e803710f5 0x15542ab83790efe)) (q (w 0x21ee52f87ec806f 0x268414c8b99181d 0x155c41e4a6d8c2a 0x4441e4cc58aaa) (w 0xc341034cc78026 0x71c13882009993 0xdc5124201861a 0x20be1e3882e806f)))) (q (q (q (w 0x215c01b8a6d09c1 0xe3c01e4037944a 0x137c27081231986 0xec01e858694db) (w 0x333613285fc9997 0x330c0c688630b09 0x33461e38392999f 0x334e228844d1261)) (q (w 0x2892435c5eb10d5 0x21aa66ac2991772 0x17b439c486b8822 0x215c66584130026) (w 0x335c1a5821299af 0x84e01b8a25159a 0x1cf639e84130e71 0x215c39e8579124d))) (q (q (w 0x28941098037159a 0x1fb2109ca2513b2 0x215c536473d8b96 0x31dc6054acd944a) (w 0x6ac10a8be9063e 0x17042c78b5310ae 0x6ae1098a25159a 0x6aa109c92910f5)) (q (w 0x6743cf41ab99aa 0x6ac1e58926863f 0x207201bc037144a 0x215c66241ab8d7e) (w 0x161201bca25006e 0x161243dc25b04be 0x330a566c25904aa 0x104c4c94cd59732))))) (q (q (q (q (w 0x17b410f85bf09ba 0xc76217831c9327 0x335e22984570b05 0x302c43d890b19a9) (w 0x289401b8cd7199e 0x335414c832099ab 0x335c6678c0b10f6 0xc9243dca25006e)) (q (w 0xd24334839309ba 0x3356283803689bb 0x20bc0098b9909b9 0x97460544dd802e) (w 0x157410a81250a32 0x1704004803709ba 0x28944ec8a2510f6 0x27dc4c9801089bb))) (q (q (w 0x330c1e4849918ea 0x74a2aeccd7199e 0x264c2c786cf1342 0x80e1018c62905f) (w 0x16344178af30456 0x1374283855d1326 0x42115ca25006e 0x28944c9822b10d6)) (q (w 0xdc28e84dd006e 0x1bc14d83228457 0x97c485807089bb 0x96c485455d96b6) (w 0x1574541858900e2 0x63466685888abb 0x49412e455d8aba 0x14642ae803d16f6)))) (q (q (q (w 0x155c2aa8613006e 0x1576512822b0aa6 0xde4092825d001d 0xdc2ae858d0a32) (w 0x3354512822b0c26 0x189407f804686f3 0xf0c25d8c9d094e 0x48c0ac84dc81ff)) (q (w 0x8ac2aa855706f2 0x25aa01bca25006e 0x80c541422b86be 0x17d4271420395e6) (w 0x155c14c801117c6 0xc2618484d286f3 0x134e01b851b133d 0xaca26ec5ed0b7d))) (q (q (w 0xc7400444e396aa 0xe3c661431d944a 0xbec5c5455d994a 0x17b4573482f8392) (w 0x19242908ae090d7 0xd5428d86408a43 0x242e258899c90f7 0x131c4e84993861a)) (q (w 0x2b865ab8008933f 0x16fa573c4cb1629 0x2aac2dd8aab16ae 0x2c562658b508b77) (w 0x26025a8c2951771 0x8dc1934b55871e 0x23ba5abc28d17ee 0x137c20b84e100be))))))) (q (q (q (q (q (q (w 0x26260b2898891df 0x25aa5dccc2b0fb5 0x219451c496b86aa 0x15542ab806e9473) (w 0x442f989a697ef 0x215c0918bbf107a 0x146c27084df0456 0x12cc1bf84aa9817)) (q (w 0x2f4c5bb84910796 0x13844ef815106a6 0x316416e41518a36 0x302c4b581510af2) (w 0x146c26f84e11556 0xb7628d89a682a3 0x1384536812306f1 0xb742f98857198a))) (q (q (w 0x2a920a8c1510a36 0xf42598615051e 0x331445084a50792 0x2aac4738b31029e) (w 0x54428d84df09c2 0x86c5f18320807b 0xae20a8c2990022 0x18e447342dd8182)) (q (w 0x12cc4ef837f04be 0x25341aa8c4d0956 0x117c270807900ea 0xde601e851b09be) (w 0x232c1bf845107d1 0x313425584b3029e 0x146c26f845f09c2 0x27921bcc379007a)))) (q (q (q (w 0xd54322445f93f2 0xde44f2c5f111cf 0x20e402d49f98a36 0xf340a7889080b7) (w 0xf3603b8b6709c2 0xde428d803d00b5 0x29b61ab89de80b7 0xf44fc83cd00b5)) (q (w 0x190a01ec51b06f2 0x125a02dc3550be2 0x1c21bcc48f0e82 0xfca1e6c5550aae) (w 0xe4a1f9c597008e 0x168c6114643877a 0xe04355881c8e83 0x11340c489dc8703))) (q (q (w 0xe54604894d187e 0x137c42b803d06f2 0x62628d84e1023a 0x15544d385730da5) (w 0xa3401e86150aae 0x1b644a186c486f3 0x17e4201815117d2 0x137c1fd8497189e)) (q (w 0x1c620a8c4e10246 0x2f6c4d342118422 0x1841088bbf0ae7 0x137c270812302a2) (w 0x146c0c48379051a 0x6261af8c8882a3 0xea41d2857309bd 0x54628d8151007a))))) (q (q (q (q (w 0x17c203806f024d 0x8461858860824f 0xde601e851b1331 0xde422f8bd315bd) (w 0xf428d84e102a2 0xe545af858282a3 0x113461f85c10012 0x146c26f8151129a)) (q (w 0x5460a8839513ba 0x5421bcc2910565 0x227c5e9445f9676 0x1384260849108be) (w 0x117e0a8850b007a 0x117c4a6846d0a3d 0x54428584c109be 0x25943c14151807a))) (q (q (w 0x4b44d24227844e 0x147e07c84a488bf 0xf22b9c9011879 0x30a2355c48f095e) (w 0x20e45f38ccf152e 0x5444c185530bd2 0x1b1601e83a9074a 0x5445f289e50021)) (q (w 0x146c36283a5072a 0x15ca369c03d0d56 0x128453683b30b8e 0x5443698361095e) (w 0xf4355851b0d8a 0xd860a8851b109a 0x6346678a970b15 0x154c2f4883917ce)))) (q (q (q (w 0xf41d481511306 0x38c4f2800e8ae7 0xf452184af094a 0x38e28d836102a2) (w 0x171411f89b709c1 0x17c40388121051e 0xea4426807507da 0xd860a8803d074a)) (q (w 0x15cc1ca87591891 0x54401e83a5109a 0x1aac071851b06c2 0x54428d89e4807b) (w 0xd844958a0686c3 0x146c01e82910176 0xb4a01ec15101c6 0x38e1b181cb052a))) (q (q (w 0x1e920a8cc9f0fe9 0x72e40587b9158a 0x21aa1b0c5910e21 0x137a2b9c5530b1e) (w 0x1a2c0d046ab871e 0x1a2e28d896a8343 0xad2362c3bb14dd 0x1b4e28d803d0456)) (q (w 0x247a36cc4f511ad 0x8ac1f6880b10be 0x29bc60147118a36 0x15ac30183b308ca) (w 0x215c1158719935a 0x1b4c4ef80750b8e 0x146c1af803d07da 0x277c12f86390e22)))))) (q (q (q (q (q (w 0x10d41fe422b86be 0x258435c84f3070e 0x1fe455889430c06 0x1c1c3b487f50fee) (w 0x18145e886d8870f 0x1c3c3e5880b065a 0xecc44843ed8c0e 0x26b438c856b0142)) (q (w 0xe1c03a82b507da 0x171c4b58c5d09ae 0xf428d822b11ce 0x38c03840a18486) (w 0x1d02071c07911de 0x26b451c83f316e2 0xfec4a680e30d56 0x2845cf896f09be))) (q (q (w 0x239c2e387650eb6 0x8ac03a896b1116 0x146c4f2851b00f2 0x38e4a882c08143) (w 0x2892115c0170d89 0x28601e80a10d16 0x11521c3c39d0fdd 0x247a1f6c5570386)) (q (w 0x30ec1ab86450b8e 0xf43fc851b0142 0x61e0c381d2886b 0x331a22ac32d1895) (w 0x13c40a8456b801e 0x18e64d488a08c0f 0xf421a86070786 0x17ec28d80a10ad6)))) (q (q (q (w 0x2842b58bdf13be 0xd5c4c144358a36 0x146c05084350ad6 0x17ee06f86f4886b) (w 0x18e2303c9010569 0x277c2e386070766 0x2842b5843506ae 0x137a21ac03d0a36)) (q (w 0x113621a851b089a 0x31ec2c181c30b39 0x135406d8cc516f2 0x181e2508891007a) (w 0x224430384bd1225 0x280c20684030942 0x10d428d8a45089a 0xad44a18a528807))) (q (q (w 0xf450183fb0806 0x277c1a984351072 0x100e28d8435148a 0x137c0078127082d) (w 0x23e4009801109c2 0x134c51280a10a36 0x100c3248403007a 0x1f5a050c4030a42)) (q (w 0x268c05041278c32 0x100c28d803d144a 0x21ec050c64b007b 0x2f7c522856a8807) (w 0x142c05088490c7a 0x190201ec403007a 0xe1c3fd40a186ba 0x100e6308818870f))))) (q (q (q (q (w 0xf428c849904c5 0x11362e58864886b 0x20cc3ee8bcf0f39 0x2f644a44499983a) (w 0x12643d688150aa2 0x1f0c19587ae8933 0x229446e89268a17 0x148635e848a8a37)) (q (w 0x5d4122822f049d 0x129406f856a82eb 0x112c22b8542849f 0x198c23e86c88a87) (w 0x152c59682a30c22 0x181e494819915fe 0xb9c13f80ab0559 0x68c0e082048157))) (q (q (w 0x18e65d180628383 0xfdc1fa816b0856 0x1a2e185804503ea 0x9c4103818d06e1) (w 0x762355c07900ea 0x1aac10383710592 0x7b60f685868d57 0x1af60e38271040d)) (q (w 0x10ac362c36b00c5 0xef405e83f707ea 0x5540b2806f03ea 0x11449f84bd01ae) (w 0x23d206bc5910616 0xfdc060844b193a 0x35c46583c10d16 0xc2c02285910d7a)))) (q (q (q (w 0x9cc35540d7897a 0x55624383a300c6 0x1bfc00883bf0ec5 0xfd21e0c0190346) (w 0xf0424381550776 0x11406080bd01ee 0x55606b84bd0616 0x36c1dd849f1079)) (q (w 0x1a2c138875d0346 0xefc46543c1897a 0x12f40aa868b0782 0x11bc29e415581be) (w 0x1f601e807c8783 0xf021fbc52314dd 0x232c1fb8b490a1e 0xe8c24381a3037e))) (q (q (w 0x1140fa80bd0d8a 0x37c06d84bd0616 0x5545de859301c2 0x207c01c43c1991e) (w 0x304403143f796da 0xfdc00c83a303b2 0x68c0df43f780f2 0x232c31c83a30072)) (q (w 0xf0407b816b07ee 0x35c25e830b008a 0xf0606f80e101b6 0xfde5b68ad90071) (w 0xc2c05e80f70d89 0x7d40b586388d17 0x7d625e830b0d16 0x151c07b8735174d))))))))) (q (q (q (q (q (q (q (q (w 0x232c1c9827106e2 0xfc40fa8469084a 0x1141e083f70776 0x37c06d84bd0616) (w 0x149c2378af483eb 0x232c0c683551822 0xe3411583f10892 0x1f425e80450c26)) (q (w 0x38406b81550b26 0x10621e0c3bb01be 0x2f841c98425088a 0xc2c05e8b608833) (w 0x304460d81d8888b 0xfc41d18063034e 0x641dd83c10832 0x5542c9807d008a))) (q (q (w 0x11140708c8f01ae 0x148c25041d9897a 0x17040ec83f68833 0x7d425e80db0616) (w 0x232c1df841883b3 0xe8c42043f786aa 0x86411080630072 0xd9c1df828d064e)) (q (w 0xf041c943679196 0xe41d184090776 0x7fc60881a300c6 0xfdc1b3827104c2) (w 0x4a4070830b008a 0x164c03e84bd088a 0x37c06d80d702aa 0x4201cc1f503b2)))) (q (q (q (w 0x129a06bc1a3037e 0x2d406b8c690072 0x594022830b0216 0x20020aac0390422) (w 0x11dc40381bf876a 0xe5429186210916 0x16442c9807d07e2 0x55450a84530892)) (q (w 0xc2c08580c10152 0x1a0a0aac039008a 0x18720ecc1550072 0x76406b84a90776) (w 0x84405a816502aa 0xe418580450216 0x35e30983928073 0x6b201cc4bd0071))) (q (q (w 0x42e103820504e6 0x226a0aacca5082d 0x255440a41d98906 0x72443e41f58b1a) (w 0x55c4888ae4840f 0x2b74436426180ee 0x30dc03143678962 0xfde1308a328783)) (q (w 0x10663e584fb0f91 0xd9c48880771465 0x11a6288853a888b 0x14ee159809b09c5) (w 0x2fdc1e680731505 0x2814293461d8aae 0x1a2e2cc89b08d07 0x1aae32684cd13a1))))) (q (q (q (q (w 0x20ba362ca290b0d 0x163c1458899171a 0x22a40e7853a8da7 0xf46145830307a2) (w 0x14ee24f81571985 0x238236cc4f10ff9 0x2e0464846f5896a 0x1c46237898c8dff)) (q (w 0x4c007801113ed 0x12dc25d82028e33 0x13a43b642038e32 0x6c10184e9944a) (w 0x44009800f0e42 0x80e38c84b715e6 0x4c39084e90035 0x12dc5798011001e))) (q (q (w 0xe7452b44e98e32 0x80c274858f14c2 0x318c3638af308ca 0x1c6425d84bf096e) (w 0x3c00987210036 0x2ebc41e401b8022 0x80e0098011001e 0x1bf4274c8e90ad5)) (q (w 0x4c008800f0406 0x84625e82108407 0x44009800f0ea1 0x1bf2101c03d0406) (w 0x2e24008800f0026 0x13a45c4400f8406 0x15c2007c00f0406 0x4648385e3087e)))) (q (q (q (w 0x1dd43b889b30035 0x285465040138c92 0xf0c2c689990407 0x1bac034443f8962) (w 0x124c21785f889d3 0x1a465f456b891e 0xe743c445718566 0x1b1e217848e8bf3)) (q (w 0x189a1b2c365001d 0x18ca37ec3030c9a 0x1cca38cc62f04a2 0x1c86018803302be) (w 0x161a3a0c8ab12fd 0x2c5c413445988b2 0x181422e89c9066a 0x18a22ec2810c06))) (q (q (w 0xbbc51e47518186 0x18421782228eb3 0x9d23adc38d0032 0xd84007475d846a) (w 0x1d8e29185250786 0x12aa3b2c411176d 0x13b44034007800e 0x125a3b6c7fd0ed3)) (q (w 0xbfc53885c5085e 0xbfc53885c48eeb 0x160402482049073 0x10a439483930c86) (w 0x8162a9886b00c2 0xe9403180491101 0x16ac2c14581885e 0x1241de8643107b)))))) (q (q (q (q (q (w 0x81403182730412 0x154c17f8ccb0b02 0xa3c06180c10176 0xdca102c775055e) (w 0x193a2c0c37b0296 0xdc2420c48f095a 0xd5c4c1889f029a 0x103c00785811082)) (q (w 0x71c2be803b01ae 0x18c02482731822 0xbfc3ba80c30182 0x163c2c88291051e) (w 0x9c4394414d8b82 0xbfc2be857903fe 0x1c400741ff8b82 0x35c5f6807180e6))) (q (q (w 0xabc02485c103fe 0x18421484970182 0xa441478613029a 0x12460840738b22) (w 0x1c243ba857b0182 0x10bc1d585c10b8a 0x1702039c0730b22 0xf02039c073040a)) (q (w 0x1c20a6c2ff1426 0x2e1c5be406f80de 0x1cc42885c080e3 0x7fe494880280e7) (w 0x184c14782910429 0x3c2ae8b06840b 0x5644d742158aa6 0x12941e184d48783)))) (q (q (q (w 0xb843e9457d8956 0x1d1466745818f2e 0xabc30a414b8296 0x162c1e0818c8e53) (w 0x2624007418d9732 0x98a3bac1c703e6 0x98e5cc8583161e 0x21060378b9901ad)) (q (w 0xaca1a5c34b001d 0x210617f8b031082 0x7be2c181ef0b15 0x324c17f83791081) (w 0x18e421480730072 0x3a1bcc2ff196e 0x7b2420c5eb0bda 0x154c39441ed83f2))) (q (q (w 0xac406b8bec83f3 0x3c2a982ff03f2 0xe464985ab0bda 0x193a0fcc37900e6) (w 0x5941ab837b0972 0x7dc3ba800f1246 0x162c2c781c703e6 0x154c17f81f90b06)) (q (w 0x7de06b82b083e7 0x162c0e1803b081e 0xbfc0f985eb03de 0x1cc01c8c930aa6) (w 0xee1e48379016a 0xec037828f15b1 0xee17f8379016a 0x1fd20f9c58f0911))))) (q (q (q (q (w 0x104c54641f989f6 0x25e430a806f042a 0x15cc2a98073006e 0x8562c788b70c92) (w 0xde61488cb5018d 0xde4158823f0b89 0xec03982ff1072 0x1be44bc80c686f3)) (q (w 0x18402f8bc70aa6 0x16ae1e483928913 0x10bc244829100de 0x2f1c2a9807306f2) (w 0x26ec41e43798076 0xde4244c5530852 0x8562c78bc7042a 0x6a21bcccd71985))) (q (q (w 0x172c3c94729847e 0x30c24947758f2e 0x129c29d84a08187 0x20f6250850f1073) (w 0x11ea424c5550792 0x17b4133447b8a26 0x73600781cd043a 0xd5e1ab8355001d)) (q (w 0x17962f2833b0c61 0x2aca098c13102e1 0x2e4037484d89fe 0x215e292800e8173) (w 0x190647d86411582 0x2baa430c3b50fd5 0x1c2423f48219042 0x220617988d290f7)))) (q (q (q (w 0x16e42df84290829 0x1ac62f586b09117 0x22462dc84510b79 0x226e2a4854f0375) (w 0x9362e9824d0c05 0x3cc07a80910165 0x2ce14d806e8123 0x9d2079c517001d)) (q (w 0x3d61ba837b04ae 0x3ca12bc64d116d 0xa4403740f38a2a 0x80c250429b851e) (w 0x160a28bc0470a2b 0x17e43c546c58d8a 0x225e07988968bf3 0x22961a3832b0f39))) (q (q (w 0x22ae1498cbd04e9 0xdc445582350641 0xa4c51e42358526 0xcac3ce88a50f02) (w 0x1e6416a8a1d05ce 0x22961da87a68f03 0x742455c4bd1045 0xa2c06480e102c2)) (q (w 0x19c281841c82c3 0x10f410686990d4a 0x146324805083a3 0x16242c1818b03a5) (w 0x29e053806e883b 0x1fca21ec5550ab9 0x1e8c3db878d10e2 0x1faa352c7c90b13))))))) (q (q (q (q (q (q (w 0x28cc24a48b7873a 0x7e60fc87f29197 0xa2c1488b990d89 0x23865338b5a8d8b) (w 0x23842fe807712ed 0x21f60e1887c91c3 0x17be2f785f1001d 0x14fa2f8ccbb0f2d)) (q (w 0x18f2473c1690a26 0xf342ae48e98a22 0x11442fe8bdb00ea 0x11461e48980879b) (w 0xf345aa861d02a9 0xf36183881e82ab 0x15762aa855700dd 0x1f3c3e58a470f89))) (q (q (w 0x1b1614786c48c3b 0x15dc439481f8c26 0xa2c5a884e30c2a 0x31c31c44e385e2) (w 0x2f12439c05d00c2 0xc1c0d388730522 0x23be2e58a5290e7 0x274c30e48f99066)) (q (w 0x23e462e461d860e 0x226401e80370c3a 0x5414886f90136 0x2fca04dca2510e6) (w 0xc1c01e809b13a6 0x28942c789330c9a 0xf420381548137 0x8141e6806e8523)))) (q (q (q (w 0x163c3bf8262840b 0x4bc10280190aba 0x98e01e8a250136 0xa4402f80c70409) (w 0x28942c7803d02aa 0x31c13184e6818f 0x26c2ae84350136 0x26e512858f112a)) (q (w 0x17f412c80491991 0x163c1f681c30b0a 0x219c1e1803d144a 0x31e512855d00de) (w 0x20ac2c381c911c1 0x15742c78b9908a2 0x2894063803d0032 0x5566528ca6818f))) (q (q (w 0x20ba102c8c91449 0x55212cc58f052e 0x2cc40078b7b19ae 0x28942c78259002a) (w 0x303c2704155818e 0x3c5bd851904b3 0x55430989c51662 0x2894138820506da)) (q (w 0x55618680c7002a 0x14641e5883f04b1 0x3a102c0c7144a 0x274c02486bd1256) (w 0x17420b80cb131e 0xf401b81ad00c2 0x5404d8a250b1e 0x2a7201bc30d002e))))) (q (q (q (q (w 0x804024800f0a3a 0x55410280370412 0x31c512858f061a 0x22cc11d81ac806f) (w 0x274c5a8804915c6 0x289204dc58f05f6 0x32e01b80c783e6 0x1ee25f80df00f5)) (q (w 0x55626583110dd5 0x12c40d6c30d0dd5 0x1572100c0cb03e7 0x32a102c613132e) (w 0x2423f4259917a 0x32e06585c104b2 0x7d43d642598b32 0x25720fac5931396))) (q (q (w 0x2dd2131cb99093e 0xd442c383790592 0xa5c0c64291970a 0x5644818863052a) (w 0x12fc41183cb1482 0x98e3918262831b 0x5640c686131205 0x290441183cb04c6)) (q (w 0x99a0c6c2fd097e 0xf0c22c426380d2 0x15d465542fd8b1a 0x1bfc2e043118aba) (w 0x2eac24786690012 0x27646098b99094e 0x1894188807b0276 0x2d8a03dc4bf061e)))) (q (q (q (w 0x23f42db40db81b6 0x189209dcaab0e12 0x124a1b6c30f0996 0x12142b040bf817e) (w 0x95444b43cd8c16 0x17ac13d43ed8596 0xa64059427b801e 0x46e08d806e8167)) (q (w 0x2aec31786890c61 0x2aec42642998c06 0x9ea203c90909fa 0x2a4c037427b90d6) (w 0x1b644074417952a 0x1e3c27d878c886b 0x121627d880088b3 0x15764bc899500dd))) (q (q (w 0x225a2c3c6491109 0x12a230ec64b0ed6 0x26a312c3bf097a 0x54074409b8da6) (w 0x5600a812881d3 0x1ba00bc0170251 0xa5c037408f811e 0x27604e806e8253)) (q (w 0x1ba04fc09f00dd 0x49403740a5814a 0x2d605a806e824b 0x1ba05bc0b700dd) (w 0x47c03740e581ca 0x46608c806e823f 0x4a2037c0bb00dd 0xf451340bb852a)))))) (q (q (q (q (q (w 0xa5e5ce80ba8253 0x1b9a369c28b0eb1 0x96403e4295852a 0x1b9e14d8c9684b3) (w 0x22a126c5490499 0x23b43fb408b807a 0x12e452046f98fd6 0x111c28784a08dff)) (q (w 0x55c5c0444788e2 0x15542ab84868e47 0x182c3078a4c8eb3 0x7a663981e88ed7) (w 0x1dfe28980df0de9 0x208e1a982f306e5 0xf0c28a8535124d 0x11c52e894f0b1a))) (q (q (w 0x1f5a29ac4bb11b6 0x924335482b89da 0x119449286090872 0x6643b586b6905f) (w 0x1f544c587d68d6f 0x274448a476b8fba 0x12ec41fc64911d6 0x1a2a3b5cbd70ed6)) (q (w 0x1dac5eb8649079e 0x1f54263883e8d17 0x1a2e5eb876b0d16 0x1a2c5eb89930ed5) (w 0x1dae17d88be8d17 0x309241fc0e506cd 0x5b429f48638786 0x239428384b70c9a)))) (q (q (q (w 0x1f6c25b84ed0fb2 0x219e14d861482db 0x5b62418c5b02d9 0x5b43eb81f30d15) (w 0x26d4525847e90e7 0x1f5c3ed84eb0fb2 0x251c3d8488582da 0x1cc42478303072a)) (q (w 0x5b43eb868b098e 0x21ce43988850f3a 0x245c5fe88591601 0x163c31182d50f62) (w 0x1f5c43984c30c3e 0x130c590868b02da 0x187e0b687d710e6 0x187a345c9bd00dd))) (q (q (w 0x21cc00688730c9a 0x1ba0b6c16d0fae 0xa2c5a886150aaa 0x216626188c48c3f) (w 0x11a20bc553082d 0xf0c3268515035a 0x72439c4bb14ba 0x157c59348858c9a)) (q (w 0x1844151886e912b 0x131424848978a92 0xb6c13c86ec9167 0x58e09c8162917f) (w 0x1c02462c7610595 0x159a2f1c9070bc6 0x12920cfc919033e 0xf2c250470181ca))))) (q (q (q (q (w 0x5a470c4ad11b7 0x52472cc5f029e 0x20d40a7c8e5029e 0x2d34175834711a6) (w 0x23e619c873291cb 0x319247dcb870da5 0xd4400748fd8516 0xea424a4901869e)) (q (w 0x37c06d83789207 0x3a06dc4a70942 0x3a483c51d0a32 0x162a484c50f0a26) (w 0x24c407282c90aaa 0x24460ce81e48593 0x215a489c2f30ef5 0x12c45fa48578a46))) (q (q (w 0x247e0048c98922b 0x1282491c2ef15f9 0x144c3aa48dd91ba 0x24ae2878a428eab) (w 0x24ce2b0839508fd 0xd1c378493f8a96 0x25362aa80e48de3 0x115438e80ad1639)) (q (w 0x1ed43d9878311da 0x2abc25684b50972 0x1d7c39786f70c56 0x784376850a8f07) (w 0xf6c41384170c1a 0x29e42eb8a5f11da 0xf241ce82990bb2 0x218c25087b30766)))) (q (q (q (w 0x13b442587b70a0e 0x1cbc37b87b509ea 0xc4c31589cb0ebe 0x77c1ec41e1865a) (w 0x11841d985670c12 0x1edc3648bcb0846 0x1d7c39786f71596 0x1e643d984830a52)) (q (w 0x218c56587b68533 0x1bdc55781e10532 0x272c3cc875f0e5e 0x7863c1832d0c56) (w 0xa663c680b10fe5 0x1e6220bcab90f8d 0xd7c079475f8656 0x146a1afc63f0c7a))) (q (q (w 0x256228dc6470a22 0x154c60945d58baa 0x31bc1d584948c7f 0xf2443346479466) (w 0x27c30a47838aea 0x172c3e7409f818a 0x17c2ba809e818b 0x32641c48a97088a)) (q (w 0x2b4c4d883ad159e 0x28cc4da409f936a 0x129c2898ad3088b 0x2b3c25b809f124e) (w 0x229c3da409f8c9a 0x2d2c1eb89688aeb 0x8bc12488d687af 0xdd24a7c6030c12)))))))) (q (q (q (q (q (q (q (w 0xbd61a982f502de 0x49a4a8c09d09c1 0x49e278888d09a6 0x1554159851912a1) (w 0x2e141488901125e 0xf94145809b07a2 0x26c09384e305e2 0x12c444683e5097e)) (q (w 0xc7406b4127896e 0xa6c36284130792 0x219a06bc5530c2a 0xdc5b382f18aa6) (w 0x12418386bd120e 0x2c2a01bc3e50b1e 0xa7405281830386 0x15cc30a890709c2))) (q (q (w 0x134c1f2858f0aa6 0x8041f240a5911a 0x26c02480a5111a 0xde446803707ca) (w 0xf9404dc0d7155d 0xdc44684d302da 0x12dc25884bb097e 0x10d44198b1a806f)) (q (w 0x29644684d302da 0x39c00784330a09 0xccc19e88d1184e 0x2aec1458a77125a) (w 0x1dbc1f284d7155e 0x134c0b682f70e8e 0x172c0528127111a 0x12dc01b8a53086a)))) (q (q (q (w 0x1b6c41940378962 0x38a052c7cb101e 0x212c33183350d1a 0x15243ab877d165a) (w 0xa041da886f0ba6 0x1bb4426850481c7 0x1d2c40a8c470bae 0x2a6419580e30ee6)) (q (w 0xaec01e84d7065a 0x2f32071c2810cc2 0x49e145886f0326 0x23f40078a8518bd) (w 0x2d9c62884e11202 0x14b4319880909f2 0x1dcc3748a35026a 0xbac01e88150e96))) (q (q (w 0x108c4b685668307 0x2aec60e82eb0306 0xa2c09388150bae 0x2a641958a011396) (w 0xf45eb832d01c6 0x60e30f8c6681c7 0x123a100c03d17e5 0x1704004820103b2)) (q (w 0xf45ec88150b1a 0x2004275885e853b 0x172440a803d0a36 0x27d2183c58d183a) (w 0x206428d885f007a 0xc1e2c68c1d060e 0xc763f585c90fd9 0x26b440a890b0df1))))) (q (q (q (q (w 0x23b44858c3087a3 0x166418683d117b2 0xc1c18e8c1d135a 0xf465ec8814863b) (w 0x2ae453c83ad0ff9 0x1eb450687f1158a 0x172c18e83070b1e 0x266c56d885687cb)) (q (w 0x2b143dc44e38c92 0xc742e384e28ae7 0x27c3fc43e587ca 0x200c275880b09da) (w 0x294a1f2c30707ca 0x1704004852908fe 0xecc1ed44e387ca 0x1ea401f8507124e))) (q (q (w 0x1e4a2e9c7ed073a 0x247c37285d3159e 0x163c40c84e31016 0xf9401e85c1060e) (w 0xf9414e85cb063a 0xc1e2e58802853b 0x243a18ec52911dd 0x230c18e43e584d6)) (q (w 0x22f218ec29d0606 0x1b8c33644e3853a 0x175c2ec8a9b09fe 0x172c3bb87170e9e) (w 0x174c21f87ec8ba7 0x138c3d48047065e 0x1dd429485cb183a 0x294c315831d14f2)))) (q (q (q (w 0x1ba18ec5cb0a52 0x216221fc5550aae 0x172c18e880b053a 0x174e195816c89c7) (w 0x13b4401861f89a6 0x1b942e5862b14f2 0xc74405825709c6 0x294a12bc29d0b96)) (q (w 0x120c12b829d09a2 0xdb4372431d8b96 0x95e14e8257063a 0x27f427585c91001) (w 0xf4428d803d10be 0x22c45f9431d84ae 0xf4614e88c304ae 0x230c47a89d301fd))) (q (q (w 0xc7414e85c707a2 0x1f0443887ac81ff 0x21643cb87fd0fa6 0xc3418182570a36) (w 0x3fc187829d05ee 0x307c275857287a3 0x1a94028816d0ebe 0x95c2e3820117e6)) (q (w 0xbdc439830d0606 0xc7407f830f053a 0x24fc40c40ff87a2 0xa7407f89b10c92) (w 0x1bc15940ff84ae 0x95e59186ee8403 0x120c276880709a6 0xe54125429d94fa)))))) (q (q (q (q (q (w 0x24943f884c7091e 0xa7440787fd01fe 0x745e1431d9032 0x1934311830d013e) (w 0xa743fe831d0986 0x1ff41d6831c87a3 0x3a14ec3d1053a 0xc76190835b06b2)) (q (w 0x1eb21acc64d155d 0x1bf43e0835b92aa 0xf464428815099a 0xa7c1e8888503e9) (w 0x7d447587c083eb 0x7ea0fac64d099a 0x134c3b441fb82d2 0x95c0fa809f0ffa))) (q (q (w 0x95e05b849283eb 0x7d440783b3145d 0x1eb43cb87f1007e 0x129c0ab864687a3) (w 0xf6a266c4b115ca 0x55c22243db872a 0x12c41e88ae5094e 0x2ec428829c87a3)) (q (w 0x11161e8847f0712 0x111417b85991185 0x2eec506444587a2 0x154c4988a8901ca) (w 0x230c14e85991702 0x129c07381f505ee 0xf442228ae50962 0x289406b829c87a3)))) (q (q (q (w 0x13460fa8434888b 0x9541b843d187a2 0x134624184d084ab 0x13443fe8b151785) (w 0x1c2434144e387a2 0x2b9444485c702ae 0x1ec60983c9124a 0xc4414e832b02da)) (q (w 0x7d440784e306da 0x2c543e084bf0fe2 0xc461e884d10ffa 0x6d43e98c8b0539) (w 0x1b9a1e8c8150f5a 0xecc2e384a710f6 0x26f42a4856f0b86 0xc0c40a8a0d088a))) (q (q (w 0x7d418884bb053a 0xc2429a429d87a2 0x145a14ec311053a 0x7d41e184bb0e5a) (w 0x18520fac3110b1a 0xd6c40a43098166 0xa743e081f50623 0x24e427d81be83eb)) (q (w 0xa761da85dc837f 0x1edc1adc32b0fb1 0x309c06e82cc87a3 0x11162a78aee81bb) (w 0x21bc2f0854908bd 0xf3c3be8883102a 0x50c085445f8f82 0x15a4437807d0326))))) (q (q (q (q (w 0x164429d41439036 0x20542a987651332 0x152c09641438286 0x134640c89e11252) (w 0x3340af81af0286 0x2f0413c832f08be 0x1141858b130fa6 0x13ac403881b0efa)) (q (w 0x1f0419587e3079e 0xc2e3be84d08287 0x253c32e852f0085 0xcbc27982ab0cc6) (w 0xf3c3be871f05ce 0x22a021c1db0f82 0x151c1ca881510fa 0x10c2b1856710de))) (q (q (w 0x50c3cb832f0616 0xf3c27588071036 0x10e3e0832b0fc6 0x1534279832f0d81) (w 0x1eb2045c5630ace 0x1c7c045819d0086 0x1f041e784830efa 0xe942434043901e)) (q (w 0x220c5518493137a 0x15242a588151032 0x10c2578af9095e 0x2d2c06786a88087) (w 0xbac05487ad0fa6 0xa3447b82b705fe 0x22e0c9877d0eae 0xf742b48441076d)))) (q (q (q (w 0x1acc17481df01c6 0x22c3f18ab111ae 0xe541cb8a7f0f2e 0x158c2b08651045e) (w 0x13ac403877d0e3e 0x1b12045c24908ca 0x26f42ae81db0b3a 0x2064279823111ae)) (q (w 0x151c2a4854b102a 0x9243be871f0116 0x1fc41f1880f121e 0x2302045c81b0086) (w 0x2ac03284390102 0x2c74343819d0bce 0x246432c88d70da2 0x15242a5832f09e6))) (q (q (w 0x253a032c90f0492 0x1942b18b250ca2 0x11941f1808b0f82 0x1c7c3ab80430fe2) (w 0x10d440d880f0efa 0x72414b8b8a8087 0x48c42a40658b22 0x1f4c16f87ac8103)) (q (w 0x38e4ca806e8117 0x189a0a1c3830709 0x82c2d3422f861a 0x12b446e88a68417) (w 0x227c007430b8a22 0xe1632587710707 0xede32585e911d1 0x1444325805b0709))))))) (q (q (q (q (q (w 0xe1652c858480b7 0x10d21f1c4b510c5 0x289450541d983b2 0x117e40781f50b1e) (w 0x117c0ec88bb03e9 0x13462a48af888bf 0x6b440a845f03b2 0x27c0ecc1f503b2)) (q (w 0x8be11781f488bf 0x20542a4845f1945 0x193425b822e88bf 0x7640fa845f0b1e) (w 0x7660fa81d90d56 0x5320fac8df00c5 0x11145bf422f8536 0x117e43783cd065a))) (q (q (w 0xb3a271cab704d9 0x145e2a9858b1702 0x162c2508723094d 0x1252297c5530792) (w 0x2143044495874a 0x39c5c040838106 0x7c60f8814e810b 0x1aa29ac3a5091d)) (q (w 0x464031406b8516 0xdfc44e89448a77 0x18a2b7c8a10a3a 0x86408f81150812) (w 0x1d6415941158442 0x2df417688990ec2 0x23fa2b9c28b0392 0x1c9a2eec033006a)))) (q (q (q (w 0x59a323c0a901e2 0xbe414a41678a26 0x32e44f78856852b 0xf3c3664683851a) (w 0x163439688728d0f 0x193436687468d1b 0x1a962ee874b0d1a 0xb12314c58f0c51)) (q (w 0x9e4314872b05ae 0x12fc33a87330e5e 0x1a940198031031a 0x2a1a0c6c5dd0e96) (w 0x1c9c475872f05c6 0x1cfa0c6c6a5031a 0x1cac0c684b114ea 0x297439d802f006a))) (q (q (w 0x23242ee874b0d4a 0x6362ee874b0d4a 0x1d0a171c64b05e9 0x36a17ac03d09da) (w 0x36e2c883c3097a 0x191a17ac2f50e7d 0x29d225fc2b715e2 0x12fa314c02f006a)) (q (w 0x64c39b802f0062 0x57c162872f04ee 0xbd43ab8031058e 0x12fe017803303ce) (w 0xae2323c4ed0e7d 0x58439380f10152 0xc417586470e86 0x79c0c985dd0e96))))) (q (q (q (q (w 0x12fc399802f0066 0x12fc543872e897f 0x1c4568746897f 0x1e41e581cf0666) (w 0x23ec06486d30e86 0x1c9c39780e102c2 0xb7c17482e50e66 0x1d4c2ee874b097e)) (q (w 0x58617a8757031a 0x1d2c06d86290e75 0x584395873f0bba 0x2084497894c85eb) (w 0xf0c2c882f3040e 0x9dc0548bfa897f 0x1c8416280f10e5e 0x1cec25f873305c2))) (q (q (w 0xcc01780310c52 0x58439585dd0e96 0x6343a982f50e4e 0x155c3b040318e7e) (w 0xbd628788e082c3 0xbc01a83db091d 0x1d1c01884ad0062 0x20f201ac73b0d0e)) (q (w 0x17743a583c315f6 0x164401880350982 0xf6e01a85dd0e96 0x2c1451980a3056d) (w 0x3ac44189990a26 0x1cbc01a85dd0e96 0x79c0c98031150e 0xf6c395802f0066)))) (q (q (q (w 0x18a464787268c53 0x2a1c39780350062 0x23e21edc3db0e56 0x1cbc0c98b33160a) (w 0x1cac54381e700da 0x18cc27985c706c2 0xf448387570c5e 0xbc36f84eb0e86)) (q (w 0xf0c1ed87470066 0x1d2c01a899909f2 0xbe04180310bba 0x7245b481610215) (w 0x1c9c2c88045052e 0xb6c173872b0e66 0x17743a5872f05ca 0xb5401a818d0ea6))) (q (q (w 0x323c01a4033805e 0x15ca018c0330062 0x1c9c174872b0b22 0x1d4c2ee874b0062) (w 0xcc0178035031a 0x1cac01c87268063 0xc439982df05c2 0x1d4c01a802f0066)) (w 0x13b43d1402f831a 0xed43d640318f42 0xe43d38031007a 0x67))))))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(0,10201006085),(3,0x1c20c6057029c144096),(4,0x7603a41b60c5),(5,0xec075839c1760af),(6,0x7c83841aa0b7),(7,13825851550),(8,69825901223974),(9,17114800363),(10,0xda051827813809b),(11,0xda061827813809b),(13,0x7c833815c09e),(14,0x10007c839c1c20c9),(15,0xfe06102600b805801e00c004000c004),(19,0xbe05b82a414c096),(20,0xff073837c16e0af),(21,0x7f83e41aa099),(22,69825095778335),(23,7),(24,0x6d0350150028),(25,0x1cc0d406482d4132028),(27,17047691481),(28,0x6482d4152099),(29,0x1da0eb07382d4152099),(30,2089179),(32,0x840120030009),(33,0x7f03e01c007e),(35,11275534473),(36,13423018121),(37,13423149193),(39,0x19902600b0020004),(40,0x7f83e41dc0bb),(41,0x7403601a80d00660324184088),(42,0x6a033018a0a3),(43,17114603703),(44,0x3f81800b403e0170078020006),(45,17114685665),(49,13691617436),(50,0x1ce0e206482e016e0a9),(51,0x32a04e0170078020006),(52,11476992165),(53,0x7f82dc16a0a6),(55,0xd506102d4144095),(56,0xe706702dc16a0a9),(57,0xed073835416a0a9),(61,0x1f20e706d8354176099),(62,0x7c03a41cc0db),(63,0xbe05c02dc1520a3),(64,0x6d82ec16409f),(65,17),(66,0xef075839c16e097),(67,0x1dc0ec07583881760a3),(68,69825901371471),(69,0x1fc0b605401f80f2039),(70,0xc305d027813809b),(71,13020446739),(72,0x4500a803801a0080032008),(77,0xfe07c83ac1ce0e006d835015003b),(78,0x610288136095),(79,0x7c83841aa0c8),(80,0x10007f83781760b7),(81,0xb60598278130097),(82,0x1fc0ea07002d80c003b),(83,0x1840b2051026812c094),(85,0x7901a8090032013),(89,13020651699),(90,0xc205a8288132095),(91,0xd50610288132095),(92,0xd5061028813a095),(93,13020618931),(95,0x6c035413a099),(97,0x6c035416a09d),(98,0xea05b01fc0de036),(99,0xf906d8350152099),(100,0x5b82d414c099),(101,0x7c83a81b60a9),(105,0x11600f006002e012),(106,3219773),(107,0x3e41d60e706d835016a0a8),(108,0xc205b8288132097),(109,0x738324152099),(110,0x39c19c0be05c02dc164099),(113,0x1d60d505a82c8144095),(114,0x6102dc144097),(116,0xb60518278130097),(119,0x1740b404c01e4074039),(121,0x7f83841be0ae),(122,0x10005c02b01500a0),(127,16712024175),(130,0x7f01d80e006e026),(131,0x6140fe06f0358078020006),(136,30789882634260),(137,0x8d0168036017),(138,0x1d60cb05d82ac13e09b),(139,0x3b01d60e206502ec16609b),(140,0xc205d828813a09b),(141,0xdb061028813a09b),(143,0xc205d828813e09b),(144,0x1dc0ec075833814609e),(146,0xdb06102ec14409b),(147,12282404967),(148,0x7f83bc0c605a),(150,0x31018409004501a80b004a010),(151,0x6a026c130095),(152,0x3801700b5059028413c098),(155,0x7382ec16e0a9),(156,8523096095),(157,0x1dc0eb07103541900c5),(158,14631469153),(161,4631060530),(163,0x3f81d80eb073038819c0ca),(165,0x7f03a01ce0e205f82e816c0a1),(166,0xd506602d41640a9),(167,0x6d0270136097),(168,0xea0700350190060),(170,0xf90738354152099),(173,0x6a02ec152054),(175,0x3801b80d404c016),(177,0x9001fc0c0021),(179,0x100070832413e099),(182,16711630906),(184,0xe00508278138098),(186,0x6601880a004e025),(190,0xe907303781b60ba),(192,11946778787),(193,0xf9073835416e0b5),(194,12349513891),(195,0xb605702ac1500a7),(196,0xff05d82c815e0ad),(199,0x7603ac1b60c3),(200,0x7783ac1c40cb05902981480a3),(202,0x7901a80a4046014),(207,0x30804c02200d4020004),(208,0x31203401600a004a022),(212,94569275629730),(213,0x19802d0138096045),(214,0x7c839c1b00a9),(220,0x7f03781ac0c203500f004000c004),(221,0x24c06601700a004e022),(222,0x24c06601b00b804e022),(223,0x1fc0e607003680fe05f),(224,0x3a01700b705a82a4146088),(229,0xea07002d0150060),(230,0x3ac1ce0ce05f02c014609e),(232,0x1fc0be04b02280e805c02c0158088020006),(233,0xb605702a014e0a2),(234,0xe605702a014e0a2),(235,0xe607102d81640aa054029014609f),(236,17047691390),(240,0xb405401fc076034),(241,0x2700fc0740360170078020006),(242,0x7f01c00bc052024),(244,0x3f819c09c02c00f004000c004),(246,0x1ce0e206302c41520a5),(247,0x1dc0e707103181520a5),(248,0x2000da05f02e0136097),(249,0x7c839c1aa0a9),(250,0xd806a832415809c),(251,0x32818c0c406182e016a0a4),(252,0x1c00da06a01fc0be054),(253,0x1f20e907082f816009f),(254,0x1a80b603c8150072029),(255,0x7503680b4024),(256,0x1aa0c205c02d41640a2),(257,0x3a01c00df06c032418c088),(258,0xe707183541700b5),(259,0xe7071032416e0a9),(261,0x6b0310128076023),(264,0xc90548280132096),(265,0x7503200aa024),(266,0x1f20ed075839c16a0a9),(270,0xeb06702ac14609e),(273,0x3b01d60e206502e81580a2),(275,0xb605a02600f2039),(277,0xde064830c16c09e),(279,0xd5066030816a0a9),(282,0x17c0bb05c02dc1500a0),(284,0xed05f02ec1640ad),(291,0x14b01880b8058028),(293,876612),(294,843855),(295,0xde06c033815c099),(298,0xbe05c02bc14e0a0),(299,0xd806a8308144099),(300,0xea07483981b60c8),(302,0x5d82c815e09a),(304,0x3e41cc0d5064031413e097),(305,0x3b817c0b005782a014c0a5),(310,0x13001880b8058028),(314,97318457409704),(317,0x3ac1d00e7071032415209e),(322,53881774465043),(324,843823),(328,0xe8073838817e0b7),(330,0x5b82a4146099),(332,0x1b40d404c016806a015),(333,13020602547),(334,0x7303680fe055),(338,0xaa05202200d4066025),(346,0x7303801a8066),(350,0x7f037019c072037),(351,8523489359),(355,0x7f01d80dc04c016),(356,0x1dc0e706302fc16e097),(366,0xd505c02d4148099),(369,0x7f838416e099),(376,0x75839c1840b5),(378,0x7383841aa0cf),(382,0x7c839c1c40c901f00e006e032),(387,0xea06d01fc0de05a),(388,15168192699),(389,0x8003fc1c20d5),(392,0xfe07302a00fc035),(398,0xce05d82dc1640aa),(399,0xc8054012006a025),(410,0x62009c03f01d80dc020006),(415,8523276335),(417,0x2600fc06c0350170078020004),(421,0x6702fc1760ae),(427,17114448063),(428,0x10107f03e416803b),(429,0x6d02e80b4035),(431,0x10007f83b81c20bb),(434,0xff06702fc16e0ae),(435,0x1f20e606a832018a096),(436,0x4001f20e106f03601a00bf),(437,0xbe05c02b41520a0),(438,0x7c83a01aa099),(444,0x1d00e7071037c18c09e),(447,0x5b026c130097),(448,0xb4054027012c090045),(449,0x7f838419c0ae),(450,0x3b81d00e7071031c16e09e),(451,0xf806a03200f0045),(463,6577365069),(464,0x610288132097),(469,0x66032018a0c2),(470,0x7c83841aa0b5),(471,0x6a033018a0c2),(472,0x6a03301900c5),(474,1040487),(475,0x7f83ac1ce0e1),(480,13289119903),(486,696403),(488,0x6d02e816805a),(490,0x1d80eb07103281740a5),(491,0xb805b82c80f20490148090032014),(496,0x1ce0ce05d829014609e),(497,0x7383841b60c9),(498,53331213262889),(500,0x7f83b81bc0b7),(502,0x8003fc1c20be05c02dc1640b1),(505,0x7c03981a00c90630310150098),(507,0xf907303541900c505b026012e095),(513,0x1fc0ea05d02d80d405e),(515,0x1fc0ce06101d804000c004),(523,0xd405b01ac092036),(524,0x1c00da05b01fc0be036),(526,0x3b81d00e706302d815c0a8),(527,0x1bc0c601c00dc064026),(538,0x7f03801a807e),(540,778319),(541,7449731120),(542,0xe8073832c18609e),(543,0xe7071835416a095),(546,5503410211),(547,0xe106c03441980c8),(550,8523702346),(552,0x7703a01ce0c3),(554,0x18402a80ec020004),(556,0x1c00da04c01fc0be018),(558,0x188037012407603801b8064020006),(559,0x33815409803b01a00a0020004),(561,7382769741),(563,0x2a00600288138098048),(564,0x10007f83841b00d0),(565,0xeb05f02ec1640ad),(568,0x6883381980c8),(569,0x70034419c0cc),(570,0x7003441980c8),(573,0x7083601a009f),(574,0x31a05b029808800c004),(575,16711852228),(576,0x30a05a02a014c084012),(578,0x1cc0da03f81980c205f),(579,0x61028812e095),(580,0x1da0eb074039c1b40cb),(586,0xd806a8324186094),(588,0x3f81d40e605d02a00d6037),(593,0xe106d832418c096),(607,0x73832416e0a9),(614,0x3e41aa0cc064031816c098),(616,14497259623),(617,0x7c836c1a80bb),(622,0x1d60e7071032815e0aa),(625,0x13003f80c4058028),(628,0x1f20e706c02e01560a5),(640,8523571279),(642,0x30017c0b404e0170078020006),(645,0x5d02d8168036),(650,0x1d00e006c032418c088),(651,0x75839c18c0b805b82c814c09e),(653,17114800353),(655,0xde06c026412a089),(656,0x2a814806a02500a0048020006),(662,69825498406943),(663,0xeb07383601860a6),(665,0x101070837c1aa0c4),(666,0x6c03541920c3),(668,69825498374175),(669,0x1980c205d82b014409b),(673,0x2000ef070836019e0a0),(674,319523),(686,0xeb07102d41640a2),(693,0xed06c035415809b),(694,58830784684073),(695,0x3ac1b60c605b028813e098),(696,0x6a02ec1700b505902a014a098),(698,0x1fe0e105a02580a8034),(702,0x3e01ce0e006f0350130096),(704,0x1fc0b604c01f80f2039),(707,0x7f83e41b00b7),(708,0x3681a80b405402600b4037),(717,0x6a82ec16a099),(720,0x4a80de06301700b0056022),(725,0xe707103281880c3),(728,0x3bc1d60e305f02ec16409a),(733,0xee075832018a0aa),(736,1941738),(737,7382818854),(745,16711630901),(746,0x31006f0338078020006),(749,0x1d40e605a01fc0de034),(752,6912647213),(753,69825901379663),(754,69825901060143),(759,0x7f83bc1d609e),(760,0x7f0398130018),(763,0xd405a02a00a8025),(764,0xd4064026008a018),(765,0x6f032413e099),(767,0x70836c1a80c5),(771,0x1ac0c005401a804000c004),(780,0x6a02d00a803b),(782,0x7f83ac1c20b7),(783,0x7c836c1a8035),(784,0x7f03981a8054),(786,0xde0678324132096),(795,0x7f839c1bc0b7),(796,0x1980b805a82a4138094),(797,0x1d40db06283081760a2),(799,0xeb07383601840bb),(800,0x8003fc1ce0be),(801,0x1ce0e206503241880c3),(808,6577299529),(809,0x7f035819c06e029),(810,0x8003e41c20b8),(811,0x189031804800c004),(812,0x19102600b0020004),(813,0x33204e0170078020006),(814,3252489),(815,56629546901545),(816,0x6f01c00dc06402f),(817,0x18c02600b0020004),(818,0x5b82bc152096),(819,0x19502600b0020004),(820,0xe7071031815e0ab),(821,0x30a04e0170078020006),(822,0x3a80d404e02600b805801e),(823,0x31804e0170078020006),(824,3186987),(825,3187007),(827,3252501),(828,0x39c1c40c603f80ec070037),(829,0xee073831815e0a3),(830,3252503),(831,0xf907703a41ce0e206302d815c0a2),(832,3219739),(833,0x10007f82ec1700b5),(836,0x31005f02880fc05c006),(837,0xeb06a830816a095),(838,16711999689),(839,3219755),(841,3252519),(842,3219787),(843,3219805),(848,0xe106482dc16a099),(851,16040058942),(852,0x1300840290128048020006),(854,3219781),(855,3252549),(856,0xeb073838819e0a6),(858,0x7582f81760a3),(859,46733002711075),(860,3187019),(861,8523702314),(862,0x1d00e705c02bc152088),(867,0x7683601aa0cd),(868,0x1800b405402600b0020004),(869,188421),(871,0xe7071037c19e0a6),(873,0x5f02dc16a099),(875,0x1d60e206f833c1740a2),(876,0x7f03500fc061),(878,8523620431),(880,0x75839c1760b5),(881,5167816745),(882,0xea06a01fc0de054),(883,0xc205c02d4144097),(884,0x3980cc04e02600b805801e),(885,0xf907383601700a9),(886,0x7f01c00dc06401f),(888,0x5d82e016e0a6),(890,0xe70708378192096),(895,0x70837816e099),(896,0xde06c030816e0a2),(897,0x3841aa0b805a8280132096),(898,0xff075839c18c0a6),(900,0xee075835418a0c3),(902,0xce05b02b813c036),(904,0x3841b00d5066832418c088),(906,0x1800a80510270130090029),(908,8523595823),(910,5704851476),(914,6912581673),(916,0x7682a014a0a2),(920,0xf907383541920b8),(922,1351778),(924,0xee07583881980ca),(926,0xea06401fc0de048),(928,0x1b007f02f80ec070037),(930,0xfe06782fc1740b6),(932,0x3e01dc0e707103641500a6),(934,15435915332),(936,0xd506602d4158095),(938,0x70836016e09f),(940,0x73838c12e095),(941,0x1d60cd06503141860ba),(942,97318457401512),(945,0x1fe0ee073837c1920a9),(947,0x10007c82f8140099),(949,0x10007c835416e0a9),(950,0x7f03681a807e),(956,0xef06f833814e097),(957,0xbb05c02dc15e0a9),(959,0xe7070832413e099),(960,0xb405401e4072028),(961,0x74839c18e0b5),(1038,0x14a02d0138096045),(1039,0xe807382d41660a8),(1041,0x10007f82dc1600a9),(1042,0xee07603ac18a0c3),(1043,0x31004e0170078020006),(1044,901197),(1045,0x6a02e80b603a),(1046,0x67027010806e02700f0048020004),(1047,0x6140c205f0248078020006),(1048,0x7383841bc0c9),(1049,69826370822199),(1050,0x5f02ec16a09a),(1051,0x1840bf05b828813e094),(1052,0x1d00e7071036019c0c6),(1053,0x1cc0e0031018008c026),(1055,0x7c83981aa0c8062830816e0a2),(1056,0x7783ac1ce09e),(1057,0xec075836c1860aa),(1058,0x30a042011004800c004),(1059,7181492262),(1060,0xe807383841b00c3),(1061,0x18902600b0020004),(1062,0x7f030817c09c03b017004000c004),(1063,1450064),(1064,15772475570),(1065,0xce03e01c00dc064029),(1067,17114587310),(1069,0x7f83b817609f),(1070,0x7c838416a099),(1072,0x7303200fe048),(1073,0xe7070836c1b00c9),(1074,7382851658),(1075,15168192693),(1076,0xe105f02dc160099),(1077,0x1d60e8073838815e0a9),(1078,0x7c83781aa096),(1079,843812),(1081,0xf9074039c192098),(1082,0xff07083401920a0),(1083,0x6a832418c096),(1084,6107602949),(1085,0xf907703ac1aa0c3),(1086,0xe707103241520a3),(1087,0x73832416e099),(1088,0x5d82dc152096),(1089,0x738354192096),(1091,98959805005829),(1093,0x3b81d60e206d03381840aa),(1094,15034171604),(1095,1884165),(1096,0xec075838819e0aa),(1097,8523669566),(1098,0xc605502280e006a032),(1099,6912884789),(1101,0x12603180b8050027),(1103,17114603679),(1105,0xbe05b82c815e0a9),(1106,0x7302a00fe028),(1108,0x5f02dc16a096),(1109,0x64831816e099),(1111,0x7f82ec16a09a),(1113,0xe106a8310132094),(1114,0x8003e41d00c9),(1115,0xe606401980aa045),(1116,14966317118),(1118,0x7c83a01aa0a9),(1119,0x7f03c80dc06a01f),(1120,53332622778400),(1121,0x7c83a01aa0b8),(1122,0x3a01ce0e205c02dc1640a6),(1123,0x7782c41580a8),(1124,0x8003e41ce0a9),(1125,0x3601aa0c405b0278130097),(1126,0x6c035419a0c3),(1127,0x75836c19e09a),(1129,0x5d82e016e096),(1130,0x1c40cf06683181880c3),(1131,0x13006202e01600a0020004),(1132,8523472958),(1133,0x7383781b00cf),(1135,0x6c035419a0c9),(1137,14227873797),(1138,0x6d02ec16e0b5),(1139,0x8003841b009f),(1140,0x8003fc1dc0e1),(1141,0x8003e41b00b5),(1142,6577365065),(1144,11208056935),(1145,0xba05400e806a025),(1146,0xee074039c1c40c9),(1147,0x5d82e016a0a4),(1149,0x6702dc16a099),(1150,0xce05c02dc16a096),(1152,13825990839),(1153,0xd806a8334192094),(1154,0x7f82dc16a096),(1155,14967070894),(1156,15101321390),(1157,0x7f83e41aa0b8),(1158,0xbe05c02bc1520a0),(1159,6510157872),(1160,0x7f01c00d405e029),(1161,0x5d82dc15e0a9),(1162,0x7f83e41aa0b5),(1163,0x5d02d8168033),(1164,0x18402600b0020004),(1165,0x1dc0e7071032418c0a9),(1166,0xff06702fc168034),(1168,0x1ce0be05d82e016e0a9),(1169,0xd505b82d4164099),(1170,7382769737),(1172,876580),(1173,0x70835419e0c9),(1174,8523702366),(1176,0xee073831816e0a3),(1177,16711852130),(1178,12818833502),(1179,0x3801a80c8052014),(1180,0x7f03981c0060),(1181,60480052191267),(1182,0x7082dc132088),(1184,0xfe07002e8168034),(1185,7181492298),(1186,0x61028813e097),(1187,4563836969),(1188,0x6e033818806e029),(1189,0xaa03801a80c8048019),(1193,58829375496247),(1194,6912647209),(1195,58830784872486),(1197,0x7c82ec16a0a4),(1199,0x5f02ec16e0aa),(1200,7181492294),(1201,0xf8074832418e0a8),(1203,0x6f036019e0c9),(1204,0xf20490148098048019),(1208,0x5c02d4164062),(1209,69825297080375),(1210,69826169856094),(1213,0x1dc0e807383881520a3),(1214,6912884786),(1215,0x7f01d80e006e016),(1216,0xee074039c18c0c3),(1217,0xff075839c1bc0be),(1218,0x1ce0d50678324186088),(1219,12818833518),(1221,6912909385),(1224,0xcf065830c1580ab),(1226,15772180658),(1228,0x7383781aa0c9),(1230,0x7f83e41b00b8),(1231,0x10007c83541920a9),(1232,15168135351),(1234,843844),(1237,15168086179),(1238,15705358435),(1242,16711852180),(1244,0x3981700b705902a0144096),(1245,0x6d03301960c7),(1246,15772065955),(1247,7181492304),(1248,58830785093705),(1249,0x1fc0e605b02a00fc046),(1251,0x14402a0130090024),(1252,0x3801b80c806202f),(1253,0x7f0398168034),(1254,0x6f036019e0c3),(1255,0x1d60e206783181880c3),(1256,0x10007c83601920a9),(1258,0x610248118052019),(1259,0x7002d00aa034),(1260,15503679651),(1261,0xee074039c1c4047),(1262,15705358404),(1265,0xde06c032416a0b3),(1267,0x1ce0e106f030c16c09e),(1268,0x7f83841bc0b7),(1269,0x5f02ec16a0aa),(1270,0xea05b01fc0bc03b),(1271,0x10005d82e01640af),(1272,0x7502d0150044),(1273,69826371133531),(1277,0x5f02ec14e0a3),(1279,0xa701c00dc064016),(1280,0x7f039816c036),(1284,0xe106a8330184094),(1287,0xf204901800a4048019),(1288,0xb605402600f2039),(1289,0xd505c02d416409d),(1290,0x1d00df06c033c192088),(1291,0x3fc1aa0c305f02dc152099),(1292,0x1dc0ec075832815e0ad),(1293,0x3e01d80e006e026),(1294,0xb605a02a00f2039),(1295,0x7303500c6054),(1296,0x13002800b8058028),(1297,0x1bc09c03e01c00dc06401e00c0048020006),(1298,0x7c83981b60d4),(1301,0x10007c839c1aa0c9),(1302,0xbc05b029012802e013),(1304,0x8003e41aa099),(1305,0xb604f026012e095),(1306,0x7f027013007e03b016004000c004),(1307,98966449619093),(1309,0x93019807003601800b8052008),(1310,0xbe05c02dc164099),(1311,0x7f03a01ce0e207003681aa0c9),(1313,0x6f035419e0c9),(1315,69826169806921),(1316,0x30a055029808800c004),(1319,0xe607001fc0de060),(1320,69826169495607),(1321,0x7503801a806a),(1322,0xee07383881860a6),(1323,0x500248110052019),(1324,0xe706382dc14e09e),(1325,0xfe07903380ec06e029),(1327,5704851492),(1329,0x7c03a80f0063),(1330,0xf807501fc0f006f),(1332,0x1b40d505a8278136095),(1333,0xb705a0264074034),(1337,0x738378192096),(1339,8523702334),(1340,0xfe07502d00de034),(1341,0xe605a01fc0de034),(1343,0x6a831016a099),(1344,0x3f01c007c032008),(1348,0x1dc0e7071031816e0af),(1349,53332622811168),(1351,0x490230110052019),(1352,15772115107),(1353,15772082339),(1355,0x74833018e0c5),(1356,5),(1357,0xc205e027012405c02c00c804000c004),(1359,7382343721),(1360,0x6883381960c8),(1363,17114603736),(1364,12282405012),(1365,13624737989),(1366,0x6c03541960c8),(1367,0x7f038016803b),(1368,0x18403080ec020004),(1370,0x10007082f816009f),(1371,8523227183),(1372,7181344841),(1373,8523309103),(1374,0x5c02d416406b),(1375,0x6a02600a804901c00a404c024),(1377,0x7503980fe05e),(1378,7181082665),(1379,0xea05b00d806a029),(1380,1458275),(1381,0xfe05b01d804000c004),(1382,0xe807383881620af),(1384,0x7c83841aa099),(1385,16711950519),(1386,0xb404e026012e095),(1387,0x6b033816c0aa032),(1388,0xb805a82c81520a3),(1389,0x8003fc1ce0af),(1392,0xe9071836c1900c5),(1394,0x7c83781aa0c6),(1395,0x10007c8354152099),(1396,0xf905d82dc15e0a9),(1397,0x1ce0b805b82c8152096),(1398,17114603710),(1399,53881573171235),(1403,97318323159207),(1406,0xd505c02d4164099),(1407,7181082669),(1408,15101239444),(1409,99517145047188),(1410,12282405028),(1412,0x2a8114058022009004000c004),(1414,0x1a806602a00e806c028),(1416,0xff07703781760b7),(1417,0x5d82e016e099),(1418,0x7c835416a099),(1419,0x7c03801b80c803e019),(1420,0xff077839c13c097),(1421,0x70035016c036),(1422,0x185031804800c004),(1423,0x6f82ec15409f),(1425,16711950517),(1426,6577102889),(1428,12550856857),(1429,0x6302a814804a014),(1430,802893),(1431,0x708354132094),(1433,0x9803a01a00b0020004),(1434,0x7302d80fe036),(1435,0x7f01c00dc06402f),(1436,0xfe03801b80c803e019),(1438,0xee07383241520a6),(1439,0x1d40bb05a82b014409a),(1440,0xeb07182d80fe036),(1441,0x1dc0be05782a81520a6),(1442,4899495972),(1443,69826169856062),(1444,0x1fc0f807002f81700a0),(1447,0x4401c00d4048014),(1449,15168135349),(1451,0xbb05a82b4134094),(1452,0xb705a82a4148094),(1453,0xfe07783a81be0ae),(1454,0x7f03e01cc078),(1458,0x3841bc0d8067032013a095),(1459,0x7583781b60c3),(1460,0xe705f02dc1640a9),(1461,901165),(1463,0x1f20d50280124052019),(1464,0xbe05b82d415e0a9),(1465,0xff075837819e0be),(1470,0xe705f02dc16a0a9),(1471,0x2600d00580280128088020004),(1472,0xef075839c13c097),(1473,0x1dc0e706c031814c09b),(1474,0x73831c17e0b7),(1479,0xe707183541920b7),(1480,12550856858),(1481,0xe705b82c8152096),(1482,0x5b82c814c09f),(1483,0xbf05b02a014e0a2),(1485,0x1700af0548298148088),(1488,0x3e01dc0e706403181500a6),(1489,0xb805a82b4152094),(1490,14295670937),(1492,0xc281880aa04201d808800c004),(1493,0x1f20db06a831815c09e),(1494,0x4001c00be05b82c013c09c),(1496,0xbb05902a813e097),(1497,0x1800b405402880b0020004),(1498,0xd405401ac0a8035),(1500,0x7002e8168060),(1504,0x1fc0b605a01f80f2039),(1508,0x6a82d4164099),(1513,0x5d0278136095),(1514,0x1aa0cc05b82d4146095),(1515,0x7f039817403a),(1518,14899961931),(1525,0x6c02e81700b6050026c12e088),(1527,0x7f83b81c20de),(1528,0x3841bc0d505b82b814409e),(1529,0xfe075035019007e),(1530,0x7f83e41b00b5),(1532,0x7502e808803a),(1535,0x3781b00b7057028813c097),(1536,14027415752),(1537,0x700350190048),(1538,0x7503980fe03e),(1539,0x1740b605401e4074039),(1542,0x1fe0e7071031815e0a9),(1545,0x7103601840bb),(1546,0x5f01c007c032008),(1547,0x1d80eb07103281760ad),(1548,0x1f00b403c00e406e029),(1552,0xb404c01e4072029),(1555,0x1ce0be05c02dc1640af),(1558,0x6f82e8136095),(1559,0xc906382dc16a09e),(1560,0xea06a01bc0ce054),(1561,0xd80630308144095),(1562,0x1a80b605a01e40a8039),(1564,0x17c0b8058026412e095),(1568,0x1900b605a01e4090039),(1569,15503630499),(1570,0xf805b01e0076033),(1571,0x1cc0ba05b01fc0cc05e),(1577,0x5b82d41520a4),(1578,0xc205f02e016e0a9),(1579,0x1d409803c81a8072029),(1582,0x70035017403a),(1584,0xea05d02d80fe05e),(1589,0x5f02dc16a0a6),(1590,0x8002e015e0a0),(1591,0xc305b0278130097),(1592,0x7f03081780a001f),(1593,843853),(1595,0x6f036c17609f),(1596,0x10007082c0152099),(1598,0x5d82d41520a4),(1599,0x5d82d415a0a9),(1600,0x3f813809803f01d804000c004),(1601,802861),(1602,0x6102f816e0a9),(1603,0xeb05d828c0fe05e),(1606,13355507750),(1607,0x6a832416a099),(1609,0x7683501900c5),(1610,0xfe06a03200fc045),(1613,0x7c83541920c4),(1615,0xea07003200c0055),(1618,0xe8073838819e0cb),(1620,0x6702dc15c097),(1622,0xbe05d82c815e0a7),(1623,0x3981c60be05d82c81500a7),(1624,0x7f03981c00d4),(1625,0x1fc0e607003501760a9),(1627,1941661),(1628,0x8003fc1bc0bb),(1629,0x7302600fe018),(1632,0xfe07303200fc055),(1638,0xfe07783a819c0bf),(1639,0x1d00e7071033817e09e),(1640,0x1ce0e206783281880c3),(1641,0xe7067832c16e0a3)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2474100 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8427883e30f49 0x323c01980390062 0x192c288853e8063 0x143c636800e8067) (w 0x5bc180853f02ce 0x1160608494806b 0x1b61bd823d01e9 0x11614d84c90089)) (q (w 0x3d62678aa71401 0x23a456d85430e19 0x952085c64b113e 0x162c0e98161972e) (w 0xef414786130602 0xdc20b3c0390536 0x171c3028269130e 0x3d408587d302ce))) (q (q (w 0x5bc01882df0602 0xb7c0228b1b099e 0xd541ba40f58062 0x192c180816f01e6) (w 0x133c0b7864b0a7e 0x59e49a83748217 0x28020c6c4ed0f91 0x133c085825590c6)) (q (w 0x1f1c0c6803105be 0x952085c03105be 0x2f24085418d899e 0x2f2458d410b81ea) (w 0xc416f810b01ea 0x3d66478b1a8063 0x3d607a803d0319 0x1f242768c8f0f8d)))) (q (q (q (w 0x44c18b40f581ea 0x44e27687fc8217 0x100a0c6c2530eb9 0x6bc36b86cf0932) (w 0x33406f82c50a4e 0x278c1dd84f9094e 0x9dc146828f0536 0x3172129c4bd0c26)) (q (w 0x185c01e804312e6 0x95414689ee84ab 0x193c64780f50602 0x241c27c803d0c2e) (w 0x323c1e18cb084ab 0x12f4250428f807a 0x95612a828f052f 0x9744f5821b0249))) (q (q (w 0xeec1df800f0692 0x3dc159425d851a 0xa3e25e89e30952 0x16821b0c0fd094d) (w 0x1a643088317045a 0x288c0338097012a 0x25fc59b86ed0886 0xa0441989730672)) (q (w 0x1e7204ac083005e 0x288a04bc7dd0cbe 0x25437684430006 0xa0441989730672) (w 0x20c01789c3012e 0x254040825c812b 0xecc1e183bb0536 0x3d4018803901d6))))) (q (q (q (q (w 0x193c0b34081807a 0x165a04bc6170086 0x18c05e81331706 0xdc431a826f15ee) (w 0x25c42b835506ea 0x1284180861709f2 0x193a04bc4bd0072 0x9bc1b8837b06aa)) (q (w 0x37c05e800f00c6 0xefc1f3810d021e 0x12f41808617012e 0x43e0a784a6812f) (w 0x4ce15c80f7094d 0xdca0b3c963051d 0xefc19981330476 0x59c27c85270c66))) (q (q (w 0xc0430b80430c9e 0x59412a84bd0072 0xb141408bf8845b 0x20d40d78395104a) (w 0x53c13383a107e2 0x8fc0d280cd01fa 0x12f409984a7046e 0x258c137830102d6)) (q (w 0xd541b9863508e6 0x185c291885704de 0x5ac03180390602 0x5ac031822d02ce) (w 0xe41808617012e 0x25e12a80f50062 0xdc413788c70c89 0xebc23983f901fa)))) (q (q (q (w 0x12941df800f06aa 0xc0425085fb0456 0x4ce25e8c8f0072 0xfbc02ac0550351) (w 0x2f408482b9093e 0xdc4137847300c6 0x12f464780390602 0x42642b83550a46)) (q (w 0x12f425380fd0405 0xae40d280a681fb 0x40402941678536 0xa6c0c4812b02ce) (w 0x11cc07e83bb093e 0x1494084816b00c6 0xc04099852310ae 0x2d22029c4bd191e))) (q (q (w 0xc04293816502b2 0x3c1a48b4881fb 0x3ac04a84a501be 0xae204ac6170602) (w 0x129407b83a1034a 0x3f404a816b00c6 0xecc1e183bb077e 0xc401c83010c2e)) (q (w 0x25c02984bd01ea 0x3de14b809584aa 0xdc412983270e89 0x17411d8237029e) (w 0x95407a80310072 0xae402a83010572 0x285422480f907de 0xe418080df0a4e)))))) (q (q (q (q (q (w 0x25c0298c8f097a 0x129c07b809504aa 0x285202ac095097a 0x1540b2852706c2) (w 0x25c029809501ee 0x612029c255097a 0x18401c81a90602 0x10940fb405580a6)) (q (w 0xac204ac3a307e2 0x3e404a80978536 0xae402984bd094e 0x25a029c30100aa) (w 0xc0402a80530776 0x15623b897c80a7 0x188201ac4bd0069 0x192c647876d053a))) (q (q (w 0xfd201ac053006a 0x128c15980f90bfe 0x141c03e89e30102 0x12f46478617006a) (w 0xa5a01ac30100a6 0x19ec0b0407d8786 0x1d6431785c70b16 0xe4029816f0566)) (q (w 0x12f41e184a70602 0x27fc2c54081806a 0x184c13b862f0b8e 0x1db425380cd0102) (w 0x1f427c850f001e 0x1dfc64780f50062 0x12f401a88630786 0x2c6431e403180a6)))) (q (q (q (w 0xc4288864b0dea 0xd602980350efe 0x27cc20c88330fb1 0x20cc3ed40538c5e) (w 0x14e31780530832 0x171c1bf88350086 0x12ac1e080350c2e 0x15ba03ec8310786)) (q (w 0x17f42a9807d1356 0xd41e1807500ee 0x16444d581d280fb 0x1d42a988f50b16) (w 0xc1a040c07d0786 0x14c3ed8c6109f6 0x106422c82e112fe 0x29dc3ef405398c2))) (q (q (w 0x28440d78b3c812b 0x254062897f058e 0x92a04acc610c5a 0x1f3c32d844d0356) (w 0x2944198abb09fa 0x113204bc083005e 0x25404b87df17ba 0x10c630805309ae)) (q (w 0x12ac06681350102 0x185c418807d0786 0xdfc1e08835006a 0x14e01a83c30956) (w 0x1f6029822b10cd 0xadc03e85470e69 0x8ac14d80351466 0x2664418857d00a6))))) (q (q (q (q (w 0x9ea029c0350c2e 0x223203ec5910aa6 0x14c01e88311332 0x15dc13182b680a7) (w 0x814037851506de 0x155456d888d095e 0xd54288803d0c26 0x1d8c02383c30cf6)) (q (w 0x14c42b80350bea 0x220c05186148103 0x14c0408525006a 0x14c01e8511111a) (w 0x1d400c81d280a7 0x16fc22785271116 0x20433481868103 0x25662388148103))) (q (q (w 0x282204bcc450fc1 0x20c41640c58ea2 0x20c01781b881eb 0x3e6041891881ef) (w 0x198a07ec0831095 0x20c02741018106 0x4260418666809f 0x19a099c0830cb1)) (q (w 0x19aa033c02f0106 0x19ba0b0c083005e 0x209a0b3c02f0106 0x21120b5c02f0106) (w 0x20c00f4185805e 0x20c364401f805e 0x20c0178a348313 0x6e601786568357)))) (q (q (q (w 0x2a6a0e9c02f1491 0x2ac20fbc02f0106 0xbc34442038106 0xbc04186a88457) (w 0x8de0418342845b 0x2b2a129c02f08f9 0x41a12ac083005e 0x2c72083c02f0106)) (q (w 0xbc19a425d805e 0xbc28242638106 0x20c09642678106 0x9be0418b32825b) (w 0x9ee041802f1901 0x235a147c02f1751 0x20c22a42978106 0xc5e0418b7e853b))) (q (q (w 0xcd6041802f0c0d 0xd0e041802f0a41 0xd8601780831611 0xdbe041802f08b9) (w 0xe8e01780831099 0x746017808303a1 0x7a6041802f03d1 0x78e017808303c5)) (q (w 0xebe0178083080d 0xf060178083105d 0xf6e01780830ba9 0xbe017808300b1) (w 0x2eca02cc083033d 0x20c22f419f8106 0xf8e0b080f88107 0x1b21f3c18501f1))))))) (q (q (q (q (q (q (w 0x1934187816f18f2 0x1eac60c87d0861f 0x147463b43ef943a 0x1ef416d87ce87e3) (w 0x68c63e43f5902e 0xbcc480890c87f3 0x3fc532440380f2 0x106655b8604880f)) (q (w 0xd92051c1570145 0x2d9456a436386c6 0x15543214365894a 0x110e2f585be884b) (w 0x1bc249444f8aa6 0xc161828ba288ab 0x2d6222cc28b1245 0x148c521445d8346))) (q (q (w 0x986130836688bf 0x11ce05d80e51371 0x51a1b3c3f706cd 0x3fc4924147878a) (w 0x51a23bc7ff07ef 0x272414b4147871e 0x12564c5880088fb 0x20041da864903b1)) (q (w 0x130c18686228933 0x6b424c449f8c9a 0xd9c4da41ad8962 0x6b4464436788fe) (w 0x126407583668933 0x6b43b581ad133e 0x1e343248ae6835b 0xed40ec4499835a)))) (q (q (q (w 0x55440084990947 0x128a0aac1ad0f1a 0x55444681ad8a36 0x193401b86268933) (w 0x1264400858f061a 0xde0aa888d0a36 0x11da0aac4830279 0x175c0b544778a52)) (q (w 0x123c1ca83de8933 0x2c543c6803f07bf 0x119401b87a30962 0x1cc43f381550fe6) (w 0x20040aa87f30606 0x202251c1d9076a 0x14bc57280818af6 0x14a4265836d0792))) (q (q (w 0x154c01b81550fe6 0x12a60ec83b51002 0xc242548b6f0f19 0x119423b85531342) (w 0x20040aa87f30fce 0xdc3d181d9076a 0x7641da88010d1a 0x1e8a0aac4a307a2)) (q (w 0x200c01b8477958a 0x128c59187b68947 0x15c2254c1550ffe 0xc0c4ad885d075a) (w 0x5543ff8037051a 0x297c3718188897b 0x55438582fd0fce 0x12a41da88010aa6))))) (q (q (q (q (w 0x1f2416b832f04f2 0xdc3d1819d03b2 0x1d9a17ec4bd0f6e 0x1622254c64d02de) (w 0x1f240aa87ff013e 0x12a400e84bd006e 0xed440082fd0666 0x5543ff864d03b2)) (q (w 0xd1c0f88b90806f 0x193401b82f711a6 0x1ffa01bc1550ffe 0xdc1e881551646) (w 0xc0c3248682806f 0x128c48a87b682ab 0x146c3ff813d006e 0xde01b8013006e))) (q (q (w 0xb3a0f8c04b1279 0x24da06cc2f901b2 0x14741bc42fd85ca 0x12121e8c9990786) (w 0xb72242ca4f0ba2 0x2bc1f342dd8602 0x3a463786e687cf 0x61e12d81868947)) (q (w 0x32dc0b884031755 0x2413083a7152e 0x22f4549847f107e 0xd1c65740098196) (w 0x55c251425b8de2 0x55e3c184a1094e 0xb2448085eb16b5 0x1c640b54261869e)))) (q (q (q (w 0x47e08f83228947 0x1e9c3dd8ac51021 0x12f618686548953 0x1326276861f006d) (w 0x115c3bc44cf8906 0xbdc05086f111a6 0x2d9a028c0510c92 0x163c35e829b120e)) (q (w 0xc0c2a980d70c2a 0x120c0248151144a 0x133c3dc84ed006e 0x2894063809a8143) (w 0x120c269816d007a 0xda04dcc9f0142 0x26e346809b09da 0x26c51284831119))) (q (q (w 0x63c14d409b8906 0x28942a982150c2a 0xda050ca2501ae 0x13c404d40c789d6) (w 0x35e16484aa8137 0x1902014c02910ad 0x7840b641518c92 0x764276803709a6)) (q (w 0x1324241809b0a36 0x26c32684bd0906 0x63c591809a831f 0x155405a82b28137) (w 0x19c34f418f8aae 0x6f43498100842b 0xa0459c802e837b 0x1e343ec82e10672)))))) (q (q (q (q (q (w 0xcac12a87b6897b 0xbbc1a382348993 0x5bc019423582de 0xcbc07c40338972) (w 0x252c055827d030a 0x225430844cf85ce 0x2c4173848b0546 0xa8e01b88050fe6)) (q (w 0x1c2c1518399099d 0x1fcc058848b09ea 0x122a151c037100a 0x2b5c3fd44cf912a) (w 0x145604d87c68a0b 0xdb428a45219462 0x14fe58a851486db 0x15be28a802b1401))) (q (q (w 0xf2429780810941 0xac2658c1300f6 0xac3e98b4115a2 0x2061b685150ade) (w 0x14fc3d78ac70f35 0x15bc04085d28adf 0x2802040c53f0f5e 0x186c01580810dd6)) (q (w 0x1454265852106da 0xc344ce8a008103 0x14521b6c5150962 0xdb61b6858f117a) (w 0x129a290c43f0c29 0xe541d984b11196 0xfc2328a5707ba 0xdb43cd80810f0a)))) (q (q (q (w 0x27c3e543dd8f8a 0x163443943dd87ba 0x145404083dd0a7f 0x12dc32688e687bb) (w 0x1f1c25883de896f 0x1f1401f809b08ca 0xdb43cd80810f0a 0x14fc1ee84b70f96)) (q (w 0x1f22040cb350102 0xdb63e5803d09d6 0x20604087d30a36 0x1f2427584ad0f95) (w 0xa6c2ae43dd807a 0x17cc2fa838287bf 0xe0c32588e88707 0xea405c80628707))) (q (q (w 0x1e3225bc48f0926 0x8b415c80ad0602 0x153c2a687b7062e 0x23b411980a90556) (w 0x64c38584f50e3a 0x974056848a845b 0x9bc14086110abe 0xd43c684f501f2)) (q (w 0xf3415d870b053e 0xdc402822d0fce 0x133c14240ad8466 0x1edc15582790686) (w 0xcc2056c3cd015a 0x4cc0bc86a3051e 0xe642af861101f2 0xbbc15c80a90916))))) (q (q (q (q (w 0xa7c11981930e16 0x1f9c01a83cd09ea 0x4ce01b8805045a 0x5e63028463052d) (w 0x2c9414b86510259 0xaac487812c8557 0x1ffc197870b0512 0xaae2a485630a92)) (q (w 0x64c09982dd0fe5 0x4f609e87fe8267 0x29a44a485c710b5 0x31f445782b70f46) (w 0xb7658287c9051a 0xa040b08337162d 0xb8416e87d90406 0x1e3409e8b050f92))) (q (q (w 0x64c144824d0266 0x1c2c15587b70ac6 0x15243ff8037100a 0xd209ec3b5100e) (w 0xf340c442ab8d42 0x1c2c2a58b2d0c22 0x169c0bb820c85bb 0x3e433886b9103a)) (q (w 0x92c2a585cf0846 0xa0c160420d9252 0x2c4c1ad42838a8a 0x1e3416d87c905aa) (w 0xbbe01b880505ce 0x1eda19bc2a70ac5 0x21bc40042ef85de 0x23dc1a389210326)))) (q (q (q (w 0xdc40282e10f92 0x1e321a1c2ef05aa 0xb54146834315fa 0x64c4e3435b85de) (w 0xcb408086af18a6 0x120c385835b0fb2 0xa2c0a6841b079e 0xe43c682e10f92)) (q (w 0xd6e01b880505de 0x118e2a485e303d1 0x133e17782d515f9 0x180c487824904d9) (w 0x106c084869f08ca 0xd0c3ec814d065a 0x1c2c14584cf0f1a 0x1f9c17781db0ffe))) (q (q (w 0x2e943c6434386b6 0x20141a187c905c2 0xd0e446803705de 0x201417080390f19) (w 0x11643c6435b806e 0xb7c3e4888d099f 0xdc40287a305d2 0x1f221a1c2ef0686)) (q (w 0xba416f878d046a 0x145601b88050f46 0xe409b84950fcd 0x125617783430a2a) (w 0x8b63f3822d14bd 0x145424a87c906b6 0x9ba1adc2ef0686 0x15241cf886f0466)))))))) (q (q (q (q (q (q (q (w 0xb843e481371002 0x2014385835b0f1a 0x1454189829f006e 0x1f9a1adc2ef0686) (w 0x1e340998a5f0d42 0x1f9a099c34305de 0xd440ff8a5f00fa 0x20042228b7d062e)) (q (w 0x13d41968083079a 0xba43d1829f0e16 0xbbc01b88050266 0xa72041c35b0fb2) (w 0x8b2099cabb02c2 0xb843c682ef006a 0xdc40280830f92 0x8b646684548107))) (q (q (w 0x1f6443781371001 0x106c0c48233065a 0xb843e4828b029a 0x201438584c50f1a) (w 0x20c3f98529006e 0x2b6214ec2ef0686 0x53414e822d05aa 0xbbc14580830fe6)) (q (w 0x3060608b2e853b 0xa743e482e10f1a 0x20c3f98037100a 0x1f2214ec2ef0686) (w 0xba416f878d08b2 0x20c3f9829d0f46 0x20e01b880505de 0x20141eb88df0fcd)))) (q (q (q (w 0x1e34175828b006e 0x16f214ec4ad0326 0x3341688901081e 0x15640d780f181e2) (w 0x1f9c401803f12d2 0xbac04184c11252 0x3c21a1c037100a 0x24a40d788030ab2)) (q (w 0xbac041803f12d2 0x1f9a078c037100a 0x1a41a180f10a6a 0xa745ea806f0e52) (w 0xac43c680a90326 0xa2c3d18afd1552 0x52447e429d85d6 0xa2c48083710262))) (q (q (w 0xee44e7434385d6 0x8ec40185590686 0xa7407581a91252 0x8ee03783a50326) (w 0x240431984f91485 0x1ac40382cb0666 0xbac145823b02fe 0xbac14582b11552)) (q (w 0x21bc11881bc82ff 0x64c38581a902e6 0xaec20d8061048a 0x2c140c981e7141e) (w 0x1e8c0bf87e7007e 0x5ce01b88050106 0x69405480f100dd 0x18c5548069047e))))) (q (q (q (q (w 0x1f9c582819302e6 0xa2c50987a302fe 0x2cda078c4cf05d6 0xdc40284bd0502) (w 0x98461341738fb2 0xf0c41884a71212 0x5fe175828b096a 0xb2c13381af0021)) (q (w 0x1744199833d0c5e 0x1f64449833b1126 0xbac0bf880111ca 0x46294862b0516) (w 0x220c58085131465 0x10e4133417f9332 0x200c53b892d0682 0xe64143828e837b))) (q (q (w 0x62407c82dd04de 0x152c4948233165a 0x62211dc70b0496 0x1c2c5968233015a) (w 0x200443785490106 0x200c30e83b70f92 0x2b614f85290476 0x8ee05683b5100d)) (q (w 0x1fcc09984331951 0x2df461388a901e2 0xa2c3858333067a 0x14a4017423f85d6) (w 0x8ec400823f1576 0x1a122c0ad100e 0x2e1435889310592 0x1e2a9834f1202)))) (q (q (q (w 0x1e8c3c6803f1829 0x1f9c0038b7d0da6 0x171c18382450022 0x200411f86310c66) (w 0x2b440380830476 0x1c47287d8800f 0x14a437081bc800f 0x200400387c9067e)) (q (w 0x4605688070476 0x180c118842104dd 0x6f638583070c0a 0x1fca008c0110fb1) (w 0xc040b787030266 0x5cc46c86ed019a 0xc4c19c828112fe 0x201c04185290e16))) (q (q (w 0x4400387c9015a 0xd3450d87d8800f 0x3cc5f740118666 0xd241a540ad86aa) (w 0x9e4376802e82e7 0x18c41a385d90f92 0x14a438584c90fb2 0x201c19980070f6e)) (q (w 0xbe00382ef015a 0x192c195835f0fb1 0x180a056c0070f6e 0x20a420c80fd0456) (w 0x8ee385862f0c62 0xa64151819503a5 0x1e8c0c688690f1a 0x1f2414981370642)))))) (q (q (q (q (q (w 0x3e42418161117e 0x1edc294870b0312 0x65601b8805000e 0x8fe09b86e30f45) (w 0x19c34f86e31441 0x108411f87c9117e 0x175c2ec8801032a 0x1c3db823b0ba2)) (q (w 0x14ea033c037100a 0x45400784051322 0x1f6208ac21f0432 0x1c38584c900ce) (w 0x2b4403832f005e 0x78a017c0070f6e 0x194c5a38975028a 0x19e2b685510bc6))) (q (q (w 0x3a056c279166d 0x566132815908ae 0x1c3db832f0475 0x201a0cac02f0b8e) (w 0x207211dc1950706 0x18141268289048e 0x1784562824b0b46 0x8fc02d8802847f)) (q (w 0x171c00387b70252 0x20040ca8807005e 0xa4c18e40078476 0x4a629a8454805f) (w 0x158a0cac535096d 0x67407c80ab04ba 0x92c401423b865e 0x13f459b83a2847f)))) (q (q (q (w 0x1c3ff870b12e6 0x2692122c2810106 0x14b40f4413d827a 0x145a123c7d9065a) (w 0x18cc40184850796 0xa2c5ca8a770c62 0x1c63589010666 0x1ae175806b100e)) (q (w 0x2004478824d8f92 0x996078888c84c3 0x1f2413081c9000e 0x27543c64261849a) (w 0x1ffc1d98abd0602 0xa1e1e4829b000e 0xa1c3d182ff1579 0xa1e3f383c90536))) (q (q (w 0x200400389c10ffd 0x2002143c7e7050e 0xecc14383c312c2 0xa26247888c850f) (w 0x6f62cf8a510379 0x2e842c582ff0409 0x8fa14cc0530bea 0x250c4e084370702)) (q (w 0xa6440089bf12c2 0x223427881bd100e 0x98415d859f053e 0x1ffc01b8805050e) (w 0x98c50d4299800e 0x249407e826f0b9a 0x71c3f387a307ca 0x13cc423880100a6))))) (q (q (q (q (w 0x20c0de81af100e 0xaec14f870b0532 0x1ffc01b880504c2 0x5140b04299800e) (w 0xa0410181f70586 0x1f642e685cf0462 0x1f9c4578925121e 0x1e3425780cd06fe)) (q (w 0x215c5d284a10956 0x20c0de8807111a 0x98415d829f0e16 0xa6400387ff050e) (w 0x1c2c4728246828b 0x200400387ff0112 0x215c0e282648113 0x241407385ef07d2))) (q (q (w 0x1c1268089100e 0x22615d81451006 0x1aa0dec0071119 0x2240de80f10392) (w 0x9145a987d880d7 0x154c03587c9100e 0x79a044c1451006 0x184407687a302f6)) (q (w 0x12040c288c1181a 0x260c06784f910ae 0x1e340d78011058a 0x29fc52a83c90fce) (w 0x1c243ec820300a6 0x9dc14d828d06fa 0x120c04488510bd2 0x1f2400387ff0e16)))) (q (q (q (w 0xdc402808300d6 0x22340a288030aa6 0xbfc0d44011800e 0x14e14682b70566) (w 0x2004035c0070279 0xa4c42840118022 0x39c5c08a548113 0x24045b480270176)) (q (w 0x9e2a981c90d62 0xc2465b80170649 0x33e2a9821f0016 0x2bfc0bc85cd0419) (w 0x1f640678803158a 0x443db87ff0e16 0x215c1aa8243000e 0x1edc195806b1002))) (q (q (w 0x8ec3c640cf8022 0x1f2409b8b290f46 0x3f40b5853901db 0xcac19784f30fb2) (w 0x1c2c319862f04a2 0x201400887b70ffe 0x1ac4008037000e 0x201c293843301e3)) (q (w 0x33e27c8007019e 0x13e431785d701e1 0x3c4292880681e3 0x3dc31740cf819e) (w 0x201c36e84a281e3 0x260a07bc0070ffe 0x13cc07e413d869a 0xcbc3ff870b01ee))))))) (q (q (q (q (q (q (w 0x3de00380110f6e 0x1a4c51d823b0081 0x40430087a30cba 0x2a2c29888c1026e) (w 0x3dc29c81390f92 0x1f64385862f0e32 0xcbc3ff88070656 0x2014041806b1002)) (q (w 0x443db8037000e 0x5ac19f80ec8083 0xcac3ec870b01fa 0xdc402832f0dba) (w 0x201c27f80110f6e 0x200400380410ffe 0x1c3ff84f300d6 0x33c19587d9027a))) (q (q (w 0x443db806b1002 0x3c427e816a806f 0x1f2409b84768083 0x1f64020853901db) (w 0x13cc19780fd0656 0x1edc01b870b1006 0x1ffc03588010022 0x2b40764041800e)) (q (w 0x200419587d90082 0x443db808300d6 0x4b2020c0371006 0x24940ff823f0a96) (w 0xd3432285c7065e 0xdc4018041100e 0x1edc067832b0fb2 0x1e00387ff0022)))) (q (q (q (w 0x3a008c3951349 0x182c5954037877e 0x38429186248083 0x21a035c6d306c6) (w 0x76440d40838ab6 0x33e0b687e0810f 0x11ca076c09b02b5 0x24b2078ca910ab2)) (q (w 0x1fe42698ad303f2 0x3de02881d90136 0xbdc4d0885101e1 0x3c607b80ed0526) (w 0x3c207bc09b0c41 0x13ac0e5400d801a 0x239409b8089025b 0x24e209ec00d000e))) (q (q (w 0x34003814589d6 0x5240b8400d827a 0x5266438ac2827b 0x320b8c4cb04ad) (w 0xe445d5400d80a2 0xfc403f8323024a 0x3414980f10c2a 0x1461a38ae905f6)) (q (w 0x18544618ae108fd 0x36149800d01e2 0x1854006873104b5 0xbdc028829301e2) (w 0x1464678172801b 0x114c218848d1865 0x121c031886d0892 0x6fc31940b98172))))) (q (q (q (q (w 0x16bc2da80b91602 0xc2419385530432 0x1440b983330166 0xda205cc34d03b2) (w 0x13ac49c84c30c9a 0x16fc22181590896 0x26542ac840f0632 0xd340b98051000e)) (q (w 0x26d2028ca910172 0xc6c5488995013a 0x131c2dd405180a2 0xc9205cc493092e) (w 0xe2c24784cb146e 0x184c14680b30b7e 0xca2078c0b900a2 0x2e40788995013a))) (q (q (w 0xd9a05cc0510d6a 0x154c0b884b1032a 0x86400689950c2a 0x2e602886b50172) (w 0x2e605c887b0165 0x30e2078c05d0ad5 0xe2451b84a701f6 0x8f4258848f136a)) (q (w 0xc2419280f100c6 0x16a436385ad16a6 0x3c625880b900a2 0x305c421838f021d) (w 0xc8419286130166 0x14425880f10432 0x1564204811681f7 0x11fa087c09d132a)))) (q (q (q (w 0x45e07d8063074e 0x5c605985b10611 0x18c4da810f022e 0x2a4405c805101f6) (w 0x2fc26640f181e2 0x123c02f83a50712 0x4640b840bf8962 0x3454880f1017e)) (q (w 0x160a028c0b900a2 0x13ac00340b98cfe 0x26c3fa84d3017f 0x3ee0d680f180a2) (w 0x26c02886e10f69 0x6741878abe821f 0x1f940d7810f05ae 0x17142c6858b047a))) (q (q (w 0x16fc21484891376 0x1fdc2a980810b72 0x1e8400684d301f6 0x43e078809b00a2) (w 0xf1c18c81fb0035 0x87c2a983090c2a 0x2e42c280f1031a 0x43c110821f030e)) (q (w 0x26c07d87f70aa6 0x2ad205cc00d00a2 0x17ac00d818d02e6 0x3ec3fb80b90bda) (w 0x43e02880f10136 0x7403084710a81 0x5a458f837704ea 0x43c00d80f102e6)))))) (q (q (q (q (q (w 0x1fdc05c85eb0bda 0x193404d805101f6 0x26c028815b01e2 0x134c0fc862e8037) (w 0x54200ec01b01fe 0x2b143da4051869a 0x6c3fc801d1646 0x1440ec815b0f42)) (q (w 0x1460f9801d8136 0x12c41bf84e90649 0x18c427c833310da 0xc0c0ec80ff0c5e) (w 0x2c5400d815512b6 0x27a05cc00d003a 0x4b2078c01d0d1a 0x6c07880b900a2))) (q (q (w 0xf2431d848e80a3 0x1ec4da8a33094e 0x6c1f884b1001a 0x144003801d13b2) (w 0xc344ce8144801b 0x6c25880cb000e 0x76076800d093e 0x6c00689ad1265)) (q (w 0x5544aa87b48037 0x6c31087f70f42 0x3600e800d0136 0x63a00dc1030261) (w 0x28c253401d8c26 0xabc07140518942 0xeec051887680f7 0x1a051c29b13c6)))) (q (q (q (w 0xa431b40b9807a 0x28c458a83588053 0xae006816d0056 0x340b6832b0f65) (w 0x38e27e83a28197 0x12c4015818302ad 0x32c015c3031186 0x1eca065c1d910c2)) (q (w 0x4c3f68bf5158a 0x32c4ce830d0f3e 0x4464d40cb8962 0x274451580130952) (w 0x462638bf50c92 0x1a344e5800d0ba5 0x3c6564893281db 0x3b42638c8f0146))) (q (q (w 0x3ec14580f081f7 0x46065801101da 0x32e008868d01ed 0x1fe2076c6491169) (w 0x1543d087b5158a 0xa0401e80070952 0x23ac2c9800d02da 0x4c2c686490976)) (q (w 0x15600880cb01da 0x15404084bb0b0d 0x26c3f240558196 0x5b2008c01100aa) (w 0xf3c04f800d155e 0x24943dc40558022 0x44006816d0656 0x27c02a801301fe))))) (q (q (q (q (w 0x5d202ac011079e 0x26c30c409f83ba 0x156006816d00aa 0x291c3fc40cb9646) (w 0x443fa80550142 0x32c3fa80bf0196 0x21c00983f68143 0x1fd400886170142)) (q (w 0x6fa009c09b0196 0xc0c00688c302fa 0x76402a8013075a 0x25cc040409b89f2) (w 0x2fa050c00d02da 0xf3c49c80a10012 0x7641d6809b0022 0x154009856901d6))) (q (q (w 0x441e788c30b32 0x15a402a80130606 0x15400983031216 0x15448a80128137) (w 0x28458a85f08143 0x15a402a80130136 0x15401580128137 0xeb406388088057)) (q (w 0x26c01580550026 0x20cc2e3887a8137 0x26f404089b500de 0x2c5412c85990012) (w 0x2fd40ec802b0136 0x340b684b11186 0xeb41818011079e 0x16da004c0550026)))) (q (q (q (w 0x47a006c5b9022a 0x1740a740118166 0x4b2009c323044a 0x27458880f31552) (w 0xc8c0ea85550afe 0xf400386150316 0x2204149835d05a6 0x4e00983208057)) (q (w 0x16943d48b250f79 0x6041904055935a 0xf41ae802b0026 0xe3414440138526) (w 0x3944d0849b0a22 0xbc12f821b1622 0xae0098079007a 0x4c0158cad05a5))) (q (q (w 0x1672009c35d0526 0x242ca402b8012 0x1760048812807b 0x1efa040c0090f29) (w 0x243fd409b8012 0x28600484d4813b 0x193a05fc0090fdd 0x243e840c78012)) (q (w 0x3b600488168197 0x2032078c0090e35 0x243d540f78012 0x3fe004874881f7) (w 0xfca081c00916b9 0x241c3410f8012 0x4660048a62822f 0x10a04bc009012d))))))))) (q (q (q (q (q (q (q (q (w 0x241f740438012 0x4b600483f4823f 0x1a004c0090a09 0x564255413189ce) (w 0x184c05d83c914aa 0x53e0e48aeb05a2 0x7a0a8c4df000d 0x13cc19787190272)) (q (w 0x3840a7401f9182 0x53e3c080fa8273 0x33a0aacbc1010d 0x30d404e4157980e) (w 0x5a662080be82b3 0x21f2077c0ef019d 0x88408a416d8aae 0x4e617c8138822b))) (q (q (w 0x21aa0b8c55309b9 0x130438841758aa6 0x5ee17f863882f3 0x7020bec4270eb5) (w 0xbac47e418185da 0x6161a788a28307 0xc5a0c5c90917e1 0x941b0418f8046)) (q (w 0x2ee05d80d8832b 0x7d206cc02107cd 0x111c23a41ad8982 0x6fe1e88a3e837b) (w 0x9ea022c0450145 0x15640a340a389e6 0x2b616d80ac828f 0x1a0e0c28b07d9)))) (q (q (q (w 0x104c00341c58816 0x76628c800683ab 0x1a0eec411000d 0x142400341e78a0e) (w 0x7d6286800683e7 0x1a0fbc51d000d 0x47400341238246 0x7e62068006823b)) (q (w 0x1a08dc11b000d 0x13840034125824a 0x1e272800683f7 0x1052095c4d70255) (w 0x135c00b41ff89ae 0x5626b8014802f 0x32101c4d70a4d 0x12bc022400d8106))) (q (q (w 0x8363068894808b 0x7020a3c3c9028d 0x242437f41c185d6 0x24244b3800e8433) (w 0x73c462421b896a 0xcac07741cf8aae 0x39c5ff4225853e 0x13ac05c423f90ae)) (q (w 0x6d60da8956848b 0xb0c06684ed0ae9 0x245c3d783330172 0x2bb4288864b1972) (w 0x12e42a1863c819b 0xd54079816f0c96 0x89c06640f3923a 0x27a4576809b01e6))))) (q (q (q (q (w 0x9143dc40cd8a22 0x94c08040cd819a 0x91e2ab8c1281e7 0x9360a88c2d000d) (w 0x3a128c9011759 0x2d212bc1f703b2 0x54200ac017002a 0xb64040401787f6)) (q (w 0x48c0fa81fa84b3 0x9862aa85aa84b7 0xb32132caef051d 0x53a13acc271952) (w 0x552143c29f05ca 0x11b41ab8289876a 0xa3c43a8288851f 0x47c0b780db0f9a))) (q (q (w 0xed406d87cc8513 0x192c1ba428f823e 0x5bc144828f0fa6 0x32c113836d05aa) (w 0x89c06d811e8513 0xa261448a010196 0x1f0a147c1c502a1 0x192c1ba834d0656)) (q (w 0xb5427587cb02de 0x2e406582270f5e 0xa7631686028533 0x23040ae884f06e1) (w 0x5761998465053a 0xcbc27f83c101f1 0x1f2c0ae863309e6 0x5a43d786fb05aa)))) (q (q (q (w 0x57614c81550512 0x138c304846101f9 0x23640b0869b02d6 0x47c0ed86310bb2) (w 0xa240b4832f0df6 0xa7614c81550f5e 0xe841e581730d69 0x279c3e184a1094a)) (q (w 0xa7409a832b0972 0x89c3d78a77025a 0xa64500815d02aa 0x55431984f90196) (w 0x26412e412d8532 0x3e409f81410c16 0xa9c15082370ac6 0x182423087190552))) (q (q (w 0xbd412740998df6 0x18b4302413f9212 0xdc4134832f0132 0x5740b7812d0666) (w 0x89c16a829902aa 0xa240b480cb0f5e 0x4b60f981508133 0x4740fd415d83ba)) (q (w 0x7742db41f380c6 0xa261188296846f 0xa6627a8605067e 0x31c304826906f5) (w 0x31e214ec4650a52 0x10b423842a184e6 0x84606f82108547 0xa7614e84b90f71)))))) (q (q (q (q (q (w 0x18242ec84f30511 0x159a144c465124a 0xe6c34e854f0342 0x8c414b84e30ca2) (w 0x13e414e853c8343 0x1f0437b826f12e6 0x108422d87b902de 0x564262848e853b)) (q (w 0x8cc0318a5f085e 0x32dc16a829d0452 0x76c37b82890f72 0x26416d80cd0f82) (w 0x76c0d08609023e 0x3343e085d90dee 0x5a408f809905b6 0x10b41b585c4854f))) (q (q (w 0x18c427c83330a7a 0x1ee40b782a70c5e 0x76c37b81690512 0x26416d80cd0f82) (w 0x562154c2d5023e 0xa9c15484c50532 0x1f040ed82890f72 0xb6c37b811f019a)) (q (w 0x272a153c1690132 0xb6c06682a701b6 0x40a153c099023e 0xa9c154c11f01b6) (w 0xb0e02d85c0855f 0xb0c165c24501ed 0xabe15382af0587 0x9b2161c2a70585)))) (q (q (q (w 0xf2c15142d18bb2 0x13b40f384a10a7a 0xcac06742d38206 0x9cc1b8817305af) (w 0x87610e817085b3 0x3c1308491016e 0x171423d8429085e 0x27417a82a305b2)) (q (w 0x12e42e0810305a6 0x87400740b782de 0xa8e2758256843b 0xb4e03a80df094a) (w 0x1e41e582a30941 0xcac31f80ce8547 0xa8c00781c70a5e 0x26c2e0810305a6))) (q (q (w 0x12cc04e42a381ee 0x2dc07b82a309e2 0xa9c04d811f05aa 0x236a05bc2c3055e) (w 0x96404d42a38a1e 0xcda12cc099044e 0x8cc0c742a78232 0xabe2b085670a9e)) (q (w 0xa2205bc0b704b1 0x242412742c38dee 0x1eec53d82bc849f 0x26416d80cd0f82) (w 0xcfc0718972857b 0xb6c06687c10dee 0x4841d042d38132 0x128425283c901be))))) (q (q (q (q (w 0x29e427c84c505ea 0x1ee431889730b8e 0xaf405b825905a6 0xb6c06687c10672) (w 0xa7430441218132 0x5a414c85d9052e 0xb5427a84f101b6 0xaf437b825903b6)) (q (w 0xcb408f80cd0f82 0x4840ac809905b6 0xaf406d82588243 0xf2c5504299823e) (w 0x79c25081510a7a 0xaf414ec4b909da 0xb4e12c816f0532 0x4fa16cc2f502e5))) (q (q (w 0x131416c837104e2 0xb540b782d302b2 0x1ec415e811f04b2 0x48604c82db0242) (w 0x3343e081db0585 0x5a409087b9023e 0x48604c82db0532 0x4fe2a985eb046d)) (q (w 0xcfc29c84990c5d 0x5a62ec849882b3 0x3f211bc15901ed 0x3c42798237065e) (w 0x3416b423781ee 0x174402e855303f6 0x13ec27c85c7080e 0x5cc008800e801b)))) (q (q (q (w 0x20c2db81dd03aa 0x2fa008c00b0aa6 0x8dc0068083924a 0x26c0aa80f70132) (w 0x18c2006c0b70242 0x3f419f862f0456 0x2fc0788461065e 0x48404c809b0c06)) (q (w 0x2c127409982aa 0xa8c16b822b8972 0x101c2e8805d0972 0x9640aa800d0132) (w 0x36090809b016e 0x2bb204cc2d70135 0xa9c04d40b7869a 0x13ac07b41558242))) (q (q (w 0x93e02d82ca846f 0x36006812102aa 0x1c0a881530439 0x54e09f81c50446) (w 0x18ac00682a904b1 0x59410841558242 0x2e40198236838b 0x48412c8155010e)) (q (w 0x5562ab897a8243 0x59c163867d01a5 0x48c41a40d381ea 0x4fc0058173001e) (w 0x17f412f89ea81eb 0x33440924211999a 0xf5412682b8843b 0x156c2ac82008447))))))) (q (q (q (q (q (q (w 0x2b6403742018c26 0x177c1fe424d8536 0x3da12cc5a70b4a 0x7740a8425f89e2) (w 0xa8e1d284248533 0x315405388370255 0x117424b83a701ca 0x235202fc05f0516)) (q (w 0x8b4037848d093a 0x265434582b68257 0xaa61168062854f 0x6f2096c1f90259) (w 0x334c22741bd8856 0x1f2c4a9880a83f3 0x2aac00342bd8fb6 0x91c1d042c3892e))) (q (q (w 0x91e25084a50792 0x2612163c1d50545 0x246c10180e5008e 0x21fc5c780e71262) (w 0x80e44189990786 0xb4e3e284170f9d 0x20c216cc4610c11 0x154c03242dd9212)) (q (w 0xf0c54482dc80cb 0x21437a42dd8aa6 0x17b4484408585ba 0x1282042c2dd010a) (w 0xa942b242dd83ce 0x1132152c27f032a 0x1bda177c24b103a 0x940108023169e)))) (q (q (q (w 0x6bc64684aa8043 0x2cfa011c0c901c2 0x961bf848716ae 0x154c17bc81f0c29) (w 0x36402082ac85f3 0x12b44cc83648083 0x13e400b40d985ea 0x2ed2156c92d089a)) (q (w 0xbee3fc87b502b6 0x122c02c80af04b9 0x2be610814e80b3 0x6fa052c0a50fb5) (w 0x2920a7c5910aa6 0x142181cc6109f6 0x18fc30a83078792 0x51c1c9430d8aa6))) (q (q (w 0x48c007414783aa 0x95c187c29903f6 0x25140ea8130862f 0x5b4539807d06fe) (w 0x13ec492838080fb 0x172c226824b0dba 0x5b63d287a9125a 0x142125c02b05f1)) (q (w 0xf24015826107d6 0x185414d881f03aa 0x11e406942f98aa6 0x15242f28611050a) (w 0xc5453b40d38502 0xc661738792850b 0x22ac0e28665006d 0x7e4394403781c2))))) (q (q (q (q (w 0x7162a980691122 0x3760e2890101b9 0xde20e2c90104e9 0x1f42c883c303ee) (w 0x2ae405f407d8aa6 0x7e604180f683ef 0x3b218cc3190f79 0x177c317431b958a)) (q (w 0x9fc0ca431d89fa 0x122c106861104fa 0x2c6058811103a6 0x1e84195815b0fad) (w 0x2c407c4111964a 0xb9c19784f50002 0x1e4c55c87888163 0x79c41840b18162))) (q (q (w 0x9860ea8260832b 0x1e6a13ec1e70949 0x1842056c0ad1222 0xe7c07c81d3054a) (w 0x8620e9c6b7065e 0xa9210cc0e10cca 0x9fe35b8611065e 0x153c2a684f50081)) (q (w 0x1834307827e8083 0x221c02081d2854b 0x1f6a020c32f054a 0xcac278878f1652) (w 0x13b40ca41d385ce 0x9bc0ed81e0854b 0x13d452f8233055e 0x1f0415287b3073a)))) (q (q (q (w 0x104152c9cb0dee 0x155405d82248647 0x4dc10381c90aae 0xa941918121050e) (w 0x9c09c80b08177 0xa94191800d050e 0xdc2f840b18176 0xa94090828705ce)) (q (w 0xde15280410162 0xa1c17382190be1 0x2c41528041001a 0x13b405c400d806e) (w 0x136a006c00d006f 0xffc049c0930a06 0x5ac35c80b185fa 0x18342a6825d0a02))) (q (q (w 0x62407e80f90c16 0x1ff43718b2503ca 0x56c1db87a10bee 0xcd419787d70ff2) (w 0x1ed438385290656 0xb6c1958b0c8177 0x15a405d81c985ca 0x44205dc00d0f6a)) (q (w 0x343da80bb143e 0x10602089d6801b 0xcac62e40bb801a 0x2ec0908287026e) (w 0x5aa05dc00d13ae 0x2243e380ad0a72 0x1b7407e82fb02b6 0xcac3fe832f18ba)))))) (q (q (q (q (q (w 0x1fd427984eb0172 0x2ec3da8707001a 0x15a405d87b50392 0x1040e98120815b) (w 0x1882020c00d13ae 0x2b402087f5048a 0xc6c07d400d801a 0x162020c1370112)) (q (w 0x13d41e6827f041a 0x3404e809b01e2 0xcac02080ce80b3 0x5a415f86028083) (w 0x1bb419f808982d6 0x10404d40ad84f2 0x10602c800d0242 0x10408180370139))) (q (q (w 0x58c048400d801a 0x3f408086850cee 0x2cb411981888083 0xf4c38a40598ac6) (w 0x9ac2b3860903d6 0x13bc13780918466 0x2ee280825509d6 0x44624186f7032a)) (q (w 0x77c2e389db07b1 0x108c16c86030ace 0x2420b1c189033e 0x58c0268a9f0bae) (w 0x151c08887b30056 0x1e6405d852900b2 0x24600684830dee 0x1ad408a842f0439)))) (q (q (q (w 0x18c12885530022 0x63411487bd1082 0x9bc1568123023a 0xa4c1a38b910642) (w 0x2abc3dc894109e6 0x1e6405d8091018e 0x3424186f70f82 0x95409b87b08123)) (q (w 0x6843d941118dee 0x67c2a38609040e 0xcb40ed86f700b2 0x45609b87b11576) (w 0x38c36e80a30c65 0x4dc3d88abb022a 0x120c04881110dee 0x102048c7c1001a))) (q (q (w 0x42c4bf4041807e 0x13410783310672 0x1a3c06a869709ee 0x153c37680890d02) (w 0x13602c860d0a96 0x1abc11983e5138d 0x14e4557816704de 0x13429484f30dba)) (q (w 0x1bdc3e080bb067e 0x1ebc00684830f32 0xa0c0dd40d58122 0xa0419c8105166e) (w 0x41607e826f0d22 0xb04162862d1459 0x6e434983ff1136 0x1bb404481670d2a))))) (q (q (q (q (w 0x1814305860d0a9a 0x8cc11889290ac6 0x13bc08284ef067e 0x1ab44e3410b8a02) (w 0x14e408280890466 0xcfc026828909e6 0x1ebc06a81db0216 0x120c37b87c10122)) (q (w 0x22ca048c569001a 0xc3a06ac7970152 0x44005884103ea 0x13cc37187a48023) (w 0x42e18f89c6820b 0x180c304819d05a1 0x1b0c3578467138e 0x42407e81010d3e))) (q (q (w 0xcbc2808a9909de 0xbd41e188388223 0x120c1e78110822b 0x4762948091001a) (w 0x154c3aa88410709 0xce43a086328247 0x25141108bb082c7 0x2cc484800f094a)) (q (w 0x12420b3c84902ea 0x2c115890901b2 0xa84031400b85ea 0xc3436382470a66) (w 0x154c09d800b196e 0xbf2005c027001a 0x9741ff866d0126 0xe5c0f2860b0c1a)))) (q (q (q (w 0x1ea44f8819d164a 0x18e54c80f90d72 0x183412e80b102c1 0x2c940f28b450c16) (w 0x24e35c8a99033a 0x5a409188bf0f35 0x181417a84ad1072 0x18c2a9809309c6)) (q (w 0xcd407e80f90d3a 0x120c0888a9909de 0xac19785010a52 0x18e08e8091001a) (w 0x2c63ef81370f9d 0x12b4013800b0f85 0x5a445f800d0162 0x1a7427186050b8e))) (q (q (w 0x120c54c833501fa 0xcbc1958529001a 0x76c08e84ef0122 0x13ac088406380c6) (w 0x3e404987a481b3 0x2a6427580d9066a 0x36628084ef065e 0x3f409b80ad0f95)) (q (w 0x13ac387832f1772 0x120c03180d909de 0x18fa031c091001a 0x108c4f840ad895e) (w 0x342418a990312 0x5cc11c40d9865e 0x2cc39c85c503ba 0x180c3ce85c70022)))))))) (q (q (q (q (q (q (w 0x62420d84210dc6 0x14a4197832b1532 0x87c04640118aa6 0x3c2db85bf196e) (w 0x54400381f51082 0x154c00881d5025a 0x244241852901b2 0x31c2003c00d00c6)) (q (w 0x271c336846509fe 0x5b4177819d03ca 0x1abc35f86dd065e 0x2a642798101009e) (w 0x18c00684830396 0x460038091065e 0xb1c4e380ad11e5 0x4140068483079e))) (q (q (w 0x5a427f801e811b 0x42c14489250476 0x40407e86af011a 0x120c0828a990312) (w 0xcbc1958063001a 0x1e00880070122 0x175c27186ed0429 0x180c30480b10bb2)) (q (w 0x62419a860d0842 0xcac54c832f00b2 0x34241801183b6 0x14a400380630122) (w 0x7341a7850a803f 0x22fc047800f07c2 0x7740b0825d026a 0x64c39c869b03aa)))) (q (q (q (w 0x17642eb826909c6 0x180c30485670b8e 0x6240cf841b0846 0x120c54c832f00b2) (w 0x1c0ed8091001a 0x18c00f85530a52 0x14ac0ac80b0803f 0x1afc27182ef0c12)) (q (w 0x42402780fd0d3e 0xcac54c832f0dba 0x120c0ed801109e6 0x138c45f82148023) (w 0x18243e585d90bae 0x2ee40cf81370c06 0x562027c32f03b6 0x138c3e286090a56))) (q (q (w 0x3f43ea869f026e 0x13c27982890212 0xcac54c832f029e 0x7c00881db0906) (w 0x340488063000e 0xbf405580d4800f 0x2c941ca860d04ba 0x4638f819d128e)) (q (w 0x198414b843b0bcd 0x181200fc1090daa 0x7e13c801f08fa 0x443d681370fa6) (w 0x14a419a856901f2 0xcbc241871f0086 0xd12008c32b0fc6 0xb040af86730282))))) (q (q (q (q (w 0x4dc13687d30d36 0x1eb43068249013e 0x2cb430186090ace 0x4421084230dc6) (w 0x1c195832f0fc6 0x1e2b4800d0122 0x30340d78857083d 0x1142008c5530e0a)) (q (w 0x9741e7808f0056 0x1e940ce8b25138e 0x4dc00f87ca809f 0x17a435a804f03b6) (w 0xe0c5dc880b069a 0xcd408080f90d5e 0x84277832f09d6 0x18ac2b4800d0906))) (q (q (w 0x1e00380cd0172 0x2194318831503a1 0x6cc0d889a50e4a 0x176c2e1862f00aa) (w 0x1f043dd87bd0f32 0xcd43d4401f800e 0x7c4d68b250de6 0x1c294800d0906)) (q (w 0x8600389ca803f 0x3e428080930221 0xcbc3d386e30312 0x167c010888f076a) (w 0x120c0038529003e 0x840038311001a 0x7a40d5802c803f 0xcb42a485e318e6)))) (q (q (q (w 0x2804489818a8043 0x4d428188bf0292 0x1a7c271860502d2 0x76c277810901fa) (w 0xcac5eb832f111e 0x1ad4047402d902a 0x7540ee825d02e6 0x171c27187390d36)) (q (w 0x106c2a386030c12 0xb40c48059033e 0xcbc0ed88151022 0x223c19a832b17ae) (w 0x622016c4830a52 0x21bc596819901e6 0x13e2a4832f112e 0x7c4e5888f005a))) (q (q (w 0x14a4003800d0906 0xb6325830a803f 0x10a00fc01f001a 0x1f3202ac01f076a) (w 0x87c374802f117e 0x204418b80790486 0x13ac36e8bd7055a 0x154279832b065e)) (q (w 0x1c02189391396 0x914027402f803e 0xbc066800d0906 0x2022027c007111e) (w 0xbc05c804f09d6 0x32a200fc007003e 0xbe1498881030a 0x17b41a4821f1685)))))) (q (q (q (q (q (w 0x13ac18b404f838e 0x18e07b804f00ab 0x13e4041c9990105 0x18c0768407125a) (w 0x40c19580cf010e 0x754184406381ee 0x13ac02a821f02e2 0x3dc19580cf0aa6)) (q (w 0x3403180fb0636 0x7c02ac1030136 0x18e00f80f7048a 0x79c0a881951559) (w 0x15e4005408d895a 0x59c48485910942 0x3417a84ad009e 0x212429a802a8017))) (q (q (w 0x3e4592825d011e 0x1ad404684ad09de 0x2640b9800b01f6 0x3c4197810305ea) (w 0x34031801f0136 0x2c19a80ec8017 0x26c078800d0906 0x2e00f80630a52)) (q (w 0x168a027c34712bd 0x14b42314017802e 0xefc4808c84811b 0x2ca45eb408f8776) (w 0x13ac3ed40918656 0x2ca41d787b08127 0x2443dc87bb0dee 0x285c00640918086)))) (q (q (q (w 0x2460488353190a 0x2460488121003d 0x2abc00f828714d5 0xa1c00f40998122) (w 0x2660488099019a 0x24404c811f003d 0x7c1738cba8123 0x7a04cc0430122)) (q (w 0x2644e5409f815e 0xbc42b8b728133 0xbcc3bd801306a6 0x7c0668091044a) (w 0x4e048809f0132 0x24ec16280d107b5 0x89c00f402f836e 0x3a009c0910026))) (q (q (w 0x1bfa048c25b02ba 0x152419b409983ce 0xb72055c01f013f 0x272a056c4b5011e) (w 0x1e42055c0ab019a 0x1eec14382e70432 0x2ac009801f0242 0x1b7413d8a768027)) (q (w 0xc6454c8bb909e6 0x4dc09c802701de 0x10c009801f0242 0xa1c53580ae8157) (w 0x2ac557801f0242 0x1e09080068157 0x1c00980290155 0x13b43fa40078026))))) (q (w 0x4cc0f140ab89d6 0x18bc31985d71502 0x14dc1b940b18e32 0x9c41e484a10806) (w 0x1d54480800f18aa 0x1c00684ad05ea 0xb38026 0x0))))))
set_option maxRecDepth 65536 in
private def yy_delta2 : List (Nat × Nat) := [(0,10201006085),(3,15033860217),(4,0x1a8078035819c0b6032),(5,17047126072),(6,1736884),(7,13825851550),(8,0x7f83ac1ce0c605480e006e032),(9,15436513401),(10,0x2d413c09c04d826412a05b),(11,0xde03701ac0c405a),(13,0x7003641700b5059028413c095),(14,0xe707182e016a099),(15,12080586808),(16,0x7f033816c076004),(17,0xde05b82d4132067),(18,0x7503081760b605a8288130097),(19,0x75839c16e0a9),(20,17114652855),(21,15638003880),(22,17114603733),(23,0x6200ce03801b80c8046019),(24,0x1fc0c905b02d4132079),(25,17114603673),(26,0xc905b02d4132079),(27,2089045),(28,0x6482d4152099),(29,0x1da0eb07382d4152099),(30,15638249672),(32,0x1fc0c0054026012407003401600a4032004),(33,17047486590),(34,0xd506482d816a0b3),(35,11275534473),(36,13423018121),(37,13423149193),(38,0x7f03001680a803801b80d005c004),(39,12550856874),(40,0xd806302d8166098),(41,0xbb05a82b0144094),(42,0x7f0380168078),(43,17114603703),(44,0x6203001680a8004),(45,17114685665),(46,15436021862),(47,0xd506682e81700b705a82a412805b),(49,15033860152),(50,0x1d60e706482e016e0a9),(51,0x7f035819c074029),(52,11476992165),(53,0xff06482dc16a099),(54,0x10007682e01500a0),(55,0xd506102d4144095),(56,0xe706702dc16a0a9),(57,0xed073835416a0a9),(61,0x1d60d505a8294144095),(62,0x3ac1ce0c905b02a413005a),(63,0xbe05c02dc1520a3),(64,10201530392),(65,0x1ce0de06a81e00dc061),(66,0xeb07383841920b7),(67,17046683768),(68,0xc401fc05c01e),(69,0x1fc0b605401f80f2039),(70,0xfe06703080ec058004),(71,0x64831c16e0a9),(72,0xeb07082ec15c05a),(73,0x7002e80b603a),(74,0x1fc0e605d02d80cc05e),(75,0x5d02d80f0033),(76,0x7082dc13205a),(77,12080578612),(78,14228062292),(79,6912679989),(80,0xe006c8350190098),(81,0xfe06102700fc076004),(82,0x1fc0ea07002e816c060),(83,0x1840b2051026812c094),(85,15034122331),(86,0xe106482dc15205a),(87,0xb405402600f2039),(88,0x3f81780aa03801b0064010004),(89,0xb805b82d0152079),(90,0xc205a8288132095),(91,17114603707),(92,2089050),(93,0x1fc0b605401c00d0052004),(95,13422755912),(96,0x70835416a099),(97,0x6c035416a09d),(98,0x1c20d5066030816a0ac),(99,17249059040),(100,0x5b82d414c099),(101,12214796342),(103,12483231802),(105,0x7f033815409c03b01b8078030004),(107,0x1dc0e706f031817e0b7),(109,0x738324152099),(110,0x75839c1700b705902a014a099),(113,0xfe06102f80ec05c004),(114,0x6102dc144097),(116,0xb60518278130097),(118,15704457322),(122,0x1d80eb07382ec16a05a),(123,15033368672),(124,0xc20130058004),(125,11275272232),(126,0xc48130058004),(127,0x1dc0e707103641500a6),(128,0xc60130058004),(129,17047535736),(131,0x18503f81bc0d601e),(135,0x3981a00c90630310150098),(137,0x7f03500fc05b),(138,0x3a01ce0e207083601aa0c9),(139,0x6a03200f0045),(140,15704457315),(141,0xc2051027413605a),(144,12215287865),(146,0xc205d828813605a),(147,12282404967),(148,0xd806a832416a0a2),(149,0x71035419e0cd05a828812e095),(150,0x70833c18605a),(151,0x6a026c130095),(152,0x6f032813405a),(158,0xe00508270130097),(159,0xec075839c19e05a),(161,4631060530),(162,0x7f03981c005b),(163,0x3f81d80eb071031018605a),(165,0x7f03a01ce0e205f82e816c0a1),(166,0xd506602d41640a9),(167,0x3f81d60e707003541920a9),(168,14899822682),(169,0x7603ac1ce0e206682e815805a),(170,0xee074039c1520a3),(171,0xba05b02a0074039),(173,0x6a02ec152054),(174,0x75838419e05a),(177,0xd803f80ec070037),(185,13825990843),(188,0x1c20d5066832418c088),(189,0xcc05a82a4138094),(190,0xeb06683141860ba),(191,0x1ce0e106a832416c098),(192,0x1d00b705a82a4146088),(193,0x6702dc16a096),(194,0x5b82c815e0a9),(195,0x5b02ac1500a7),(196,0xc005a02a0130058004),(198,11879669928),(199,0x9803401600a004a022),(200,0x7783ac1c40cb05902981480a3),(202,0x73838419205a),(212,94569275629730),(214,0xe106a832415809c),(218,0x6b033811806e029),(222,0x6c03441900c5),(223,0x3f81d00e707103801aa0c9),(224,0x4001fe0e105f02dc16a0b1),(226,0xe706702e016e0b2),(231,0x1d00e705c02dc1640a3),(234,0x75832c18605a),(235,0xe607102d81640aa054029014609f),(236,14966972506),(240,0xb405401fc076034),(243,15101321306),(246,0x1ce0e206302c41520a5),(247,0x1dc0e707103181520a5),(248,0xe106402dc150099),(249,0xde06602ec15805a),(251,0x6401e00d6055),(252,0x7003200f006e),(253,14899429466),(254,0x1a80b603c8150072029),(255,0xce066032c18405b),(256,0xeb07183541700b5),(257,0x7f03b81ce0e006a832416e05b),(258,0xe707183541700b5),(259,0xe7071032416e0a9),(261,0x6b0310128076023),(264,0x1fc0ef07503381760b5),(265,0x7503200aa024),(268,0x7082dc152099),(269,0x70832415c09e),(273,0x7603ac1c40ca05d02e016a05a),(278,0xd806a833416a0a2),(279,0xd5066030816a0a9),(282,0x1c20bb05b82d4150099),(283,15033368667),(287,0x1fe0d805b82b8144097),(290,2089057),(293,0xeb073832016a0a8),(294,0x1aa0c205c02d4152095),(295,17114685560),(297,0x18d02d814c044004),(298,69825095753732),(299,14966702170),(300,0xa501fc0d606202d013008402a),(301,0x7082ec13e05a),(303,15033368661),(304,0xeb073831018605a),(305,0x18802700fc076037),(306,0x6140c40550290108076004),(307,0xc005f02d013805c01e),(311,0x4c01d00d0058004),(314,0x1ce0ce05f02e016e0b2),(317,0xfe04e02600fc076004),(318,0x70836012c05a),(322,69826169495595),(323,92367097372725),(324,0x7f0308124050004),(327,0x75837819a05a),(328,0xe8073838817e0b7),(330,0x5b82a4146099),(331,0x9803101700b0050004),(332,0x75837819e05a),(333,13020602547),(334,0x1ce0e10640280132055),(337,0xe706a83281920c3),(339,0xeb06a82d41640a4),(340,0x1b00d505a82b014409c),(341,0xe106482d4132079),(342,8523702362),(343,41786005684264),(346,0x7303801a8066),(350,0x1d40e005d02d80c0052),(353,0xd5064026812805a),(355,0x1d60e706a832418605a),(356,0x1dc0e706302fc16e097),(357,17114595448),(361,0xea06a032016c036),(363,12483231797),(366,0x70836018c05a),(369,0x7f838416e099),(376,0x75839c1840b5),(378,0x7383841aa0cf),(379,0xe8073838816a0a8),(380,0x3ac1ce0b605a82a013005a),(385,0x3f81d40e005d02d80fe05b),(386,0xb505682a4132094),(387,0x1ce0d806182d8166098),(389,0x8003fc1c20d5),(395,0x7582ec15c05a),(398,69826169806927),(415,8523276335),(433,0x7f833817e0b7),(439,0x6200dc04901d80e006e019),(447,0x5b026c130097),(449,17114652897),(463,6577365069),(469,0x66032018a0c2),(472,0x6a03301900c5),(474,1040487),(475,0x7f83ac1ce0e1),(486,696403),(491,0xb805b82c80f20490148090032014),(494,0xff06c835416c036),(495,0xeb071030816a0a2),(497,0x9c04c01700b003c004),(498,53331213262889),(508,0x5d82d41520a3),(515,0x7501fc0f006f),(526,0x3b81d00e706302d815c0a8),(538,0x7f03801a807e),(542,0xe8073832c18609e),(543,0xe7071835416a095),(552,0x7703a01ce0c3),(554,0xd806a830816a0a2),(556,0x6a82dc16a099),(559,0x7f835419e0c9),(561,0x7f03380b003c004),(563,0x2a00600288138098048),(564,0x10007f83841b00d0),(565,0xeb05f02ec1640ad),(573,0x7083601a009f),(576,0x30a05a02a014c084012),(607,0x73832416e0a9),(616,14497259623),(655,0xde06c026412a089),(656,0xe706a82d4164095),(662,69825498406943),(704,0x1fc0b604c01f80f2039),(717,0x6a82ec16a099),(736,1941738),(760,0x7f0398130018),(764,0xd4064026008a018),(784,0x7f03981a8054),(786,0xde0678324132096),(808,6577299529),(828,0x39c1c40c603f80ec070037),(837,0xeb06a830816a095),(848,0xe106482dc16a099),(851,16040058942),(858,0x7582f81760a3),(860,3187019),(861,8523702314),(869,188421),(876,0x7f03500fc061),(880,0x75839c1760b5),(882,0xea06a01fc0de054),(884,0x3980cc04e02600b805801e),(886,0x7f01c00dc06401f),(896,0xde06c030816e0a2),(914,6912581673),(926,0xea06401fc0de048),(934,15435915332),(938,0x70836016e09f),(1039,0xe807382d41660a8),(1041,0x10007f82dc1600a9),(1045,0x6a02e80b603a),(1049,69826370822199),(1053,0x1cc0e0031018008c026),(1056,0x7783ac1ce09e),(1060,0xe807383841b00c3),(1064,15772475570),(1065,0xce03e01c00dc064029),(1072,0x7303200fe048),(1075,15168192693),(1084,6107602949),(1087,0x73832416e099),(1089,0x738354192096),(1095,1884165),(1106,0x7302a00fe028),(1108,0x5f02dc16a096),(1111,0x7f82ec16a09a),(1115,0xe606401980aa045),(1116,14966317118),(1132,8523472958),(1137,14227873797),(1149,0x6702dc16a099),(1152,13825990839),(1153,0xd806a8334192094),(1154,0x7f82dc16a096),(1156,15101321390),(1170,7382769737),(1172,876580),(1173,0x70835419e0c9),(1180,0x7f03981c0060),(1188,0x6e033818806e029),(1208,0x5c02d4164062),(1209,69825297080375),(1215,0x7f01d80e006e016),(1216,0xee074039c18c0c3),(1226,15772180658),(1228,0x7383781aa0c9),(1234,843844),(1238,15705358435),(1247,7181492304),(1249,0x1fc0e605b02a00fc046),(1254,0x6f036019e0c3),(1262,15705358404),(1265,0xde06c032416a0b3),(1269,0x5f02ec16a0aa),(1270,0xea05b01fc0bc03b),(1277,0x5f02ec14e0a3),(1280,0x7f039816c036),(1288,0xb605402600f2039),(1289,0xd505c02d416409d),(1292,0x1dc0ec075832815e0ad),(1310,0xbe05c02dc164099),(1320,69826169495607),(1321,0x7503801a806a),(1324,0xe706382dc14e09e),(1325,0xfe07903380ec06e029),(1327,5704851492),(1351,0x490230110052019),(1353,15772082339),(1356,5),(1364,12282405012),(1365,13624737989),(1373,8523309103),(1374,0x5c02d416406b),(1382,0xe807383881620af),(1408,15101239444),(1409,99517145047188),(1410,12282405028),(1421,0x70035016c036),(1428,12550856857),(1430,802893),(1435,0x7f01c00dc06402f),(1460,0xe705f02dc1640a9),(1461,901165),(1464,0xbe05b82d415e0a9),(1470,0xe705f02dc16a0a9),(1474,0x73831c17e0b7),(1479,0xe707183541920b7),(1480,12550856858),(1481,0xe705b82c8152096),(1485,0x1700af0548298148088),(1490,14295670937),(1513,0x5d0278136095),(1515,0x7f039817403a),(1525,0x6c02e81700b6050026c12e088),(1529,0xfe075035019007e),(1536,14027415752),(1537,0x700350190048),(1538,0x7503980fe03e),(1546,0x5f01c007c032008),(1559,0xc906382dc16a09e),(1560,0xea06a01bc0ce054),(1569,15503630499),(1577,0x5b82d41520a4),(1579,0x1d409803c81a8072029),(1582,0x70035017403a),(1584,0xea05d02d80fe05e),(1591,0xc305b0278130097),(1598,0x5d82d41520a4),(1599,0x5d82d415a0a9),(1601,802861),(1609,0x7683501900c5),(1610,0xfe06a03200fc045),(1618,0xe8073838819e0cb),(1620,0x6702dc15c097),(1624,0x7f03981c00d4),(1625,0x1fc0e607003501760a9),(1627,1941661),(1629,0x7302600fe018),(1632,0xfe07303200fc055),(1639,0x1d00e7071033817e09e)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready2 : fits4 (runProg 6 (evenMask 217) (yy_bank1,get4 yy_bank1 0) yy_prog2).1 yy_delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank2 : Store4 := carry4 6 yy_s2474100 yy_delta2
set_option maxRecDepth 65536 in
private def yy_prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1f0459481e10f61 0x4840598287015e 0x1c1c1801f05aa 0xa3c0f940078026) (w 0x2dc067401383ce 0x2c04d80630656 0xd4c5b4400b800e 0x2c04f809a803f)) (q (w 0x152031c00700ba 0xa40904055800e 0xa603180550016 0x240413a829305ad) (w 0xb5404d800d05ea 0x2c09080630052 0x2e14f8007800e 0x61404782570941))) (q (q (w 0x3600384af0516 0x2af412b828f0fbd 0xbb4145814d030a 0x320c0464029800e) (w 0x2af440888191016 0x18e4d68055800e 0x5340c28257051e 0x1c44782ed0516)) (q (w 0x1ea014c029011f 0xacc03180070346 0xa2c014809318a6 0xa6003888f05da) (w 0x2a4c4ca806f1551 0x1e7403387df00f7 0x1c14587dd0fc6 0x1c145807a80cf)))) (q (q (q (w 0xa2c175806300f7 0xa40338007111e 0x18e5d280068053 0x23423186ed0f95) (w 0x2cdc3744067865a 0x1f34279852d09fa 0x9dc0338809012a 0x1c19682010c2a)) (q (w 0x1c17f8043111e 0x1844001848080cf 0x9dc0a1818f01f2 0x1542b08563165a) (w 0x26b4005832d0906 0x76c0148067111e 0x252001c00705fe 0x10c010880909f6))) (q (q (w 0xa45eb8003111e 0x1e9452d87ca8007 0xf8a02ac32d011a 0x14b41408b3709fa) (w 0x20243e6809509e6 0x19e447832d00aa 0x214c07e844104c5 0xa0427987251292)) (q (w 0x203c3d689c30a92 0x2f5c03388150fa6 0xe0148003111e 0x79c3aa8bd303f5) (w 0xa3c0ea822e8053 0x277400381e702a2 0xc256848f072a 0x12841e2824c80cf))))) (q (q (q (q (w 0x534484800f00be 0x12b43aa828b030a 0x19c02fc00705da 0x58c3e6408d8006) (w 0x2f5c0338021095a 0x86447808d0006 0x84033c4d11029 0xaa2010c003095a)) (q (w 0x23600381a70346 0xa625680290925 0x223c04dc25517ad 0x12b403380030052) (w 0x156c0eb40298006 0x278c5e981a5042e 0x7540fd80c50252 0x27740a8828f1556))) (q (q (w 0x79c249848f072a 0xc04d8007095a 0x19c0148021111e 0x1882001c003095a) (w 0xc658402189e2 0x3e41e682648053 0x320c4d281890732 0x30bc16e409b8a92)) (q (w 0x27e00384b50eaa 0x15241cf84ed0135 0xed43fe809b8fc6 0xa42948003111e) (w 0x2b445b82ae815f 0x2c0ed84ed09ea 0xfc60a80b0815b 0x3f43c887eb0112)))) (q (q (q (w 0x2aec27a8099013e 0xcb405687a704aa 0x20543fb87130576 0xc01480af0fba) (w 0x23643768266807f 0xa0404a8089966e 0x13b43ee87cd0672 0xfc00183b50fee)) (q (w 0x26a01fc0290a52 0xfc40a87fd0e3e 0xe01485290006 0xce4140808912e5) (w 0x18cc27c82988053 0x4a201fc3331202 0x7c2044c0070982 0x25600386a10432))) (q (q (w 0x18c204cc6fb04a9 0x754111409b84f6 0x12e4086409f800e 0x2b6003816f0602) (w 0x2c057cc8304dd 0x1ae03580068163 0xc05c80630155 0x91409388088167)) (q (w 0x91400140c5800e 0x4040178252819b 0x1524140861101fa 0x1e3c3e584ef065a) (w 0x24c06280cd1012 0x2cc00180b9111e 0x2ce0e08372805f 0x223c3ee85490161)))))) (q (q (q (q (q (w 0x33600180b909de 0x346001802d005d 0x1fdc3fc845b137d 0x12d402d84ed08d2) (w 0xbc001864b0172 0xcc00140d581a2 0x30c41b740d9805e 0x17e407e87f70fca)) (q (w 0x26b42b084ed05a6 0xcb444780b909de 0x34402b80cd01aa 0x16c06c8003005e) (w 0x1e2a001c02f0006 0x9ba017c78f09e2 0x21fc00140cd8336 0x80a068c0070062))) (q (q (w 0x220c04280e71082 0xa2c09f81c481ab 0x2aa06cc00705d6 0x1ec06c8003010a) (w 0x1840a940858006 0xb1c43340d98aa6 0x1c00180ef8aa6 0xf0c33c8b1a81e3)) (q (w 0x654001804318ba 0x3c404280f38aa6 0x53c00140f18006 0x4262608114820b) (w 0x10c40e1819102a9 0xea4237822d011a 0xbfc2a9814d1426 0x42e00384c10b22)))) (q (q (q (w 0x23413985b30481 0x6b41de82a31302 0x1304085829b0186 0x1c0018591020a) (w 0x12bc0b18098820b 0x2862085c0430126 0x6b463781ff0bda 0x5e448485130186)) (q (w 0xf0c4cc88831256 0x25fa086c0070982 0x44604c82550d96 0x414023810d0215) (w 0x3c404280d10006 0x13ac12a87da808f 0x19e404c41058086 0xf0c08980031056))) (q (q (w 0x21407880470006 0x1852023c0030aa6 0x216003828b171e 0x12bc02285210925) (w 0x3c60018085000e 0x317452982850d75 0x3c40ca8043021b 0x1f5a023c003008e)) (q (w 0x13b408ac7fd04aa 0x3c40008047023b 0xcfc026404781a2 0xc07785c0809b) (w 0xac2068c007008e 0x1c175828b01ba 0x1b409e88a881bb 0x65402180c7007e))))) (q (q (q (q (w 0x1c2a9820705d6 0xc2a9820701ba 0xa01fc047196e 0x1704068803f01e6) (w 0x1ec08a403f808e 0x170401f84ed1532 0x5fc0854047808e 0x11c01a803f0006)) (q (w 0x408e40d1800e 0xfc023803501a2 0xe0c0554035800e 0xd407880b9007f) (w 0xbb403240358006 0x36c03e4047800e 0x36404f822e80cb 0x1f600382ff0aa6))) (q (q (w 0x2e40a3817d0761 0x3461788006813f 0x154c03e809f10cd 0x27e0038003006a) (w 0x12e40b78beb0159 0xbda06dc0070602 0xd42a9809f0056 0xbe204fc0070006)) (q (w 0x1c039807b174a 0x324c130886681bb 0xc2a9809f01ba 0xaba04fc007006a) (w 0x1f5c06ec4f5073a 0x102077c00b0faa 0x1e3c40787e9065a 0x427584ef0f4a)))) (q (q (q (w 0x44404940018016 0x2e6a020c09f0086 0x6f423d800f038e 0xbfc5d2848f0092) (w 0x12b4061808d05ea 0x9c020808d800e 0x142020c0350006 0x9dc1e4801107ba)) (q (w 0x18540318c4307be 0xc01385530082 0x4440894011800e 0xedc0554041813e) (w 0x9c00880ef0082 0xc01a809f03b6 0x1062f584508023 0xc00880350495))) (q (q (w 0x1040724011800e 0x73c14888a904ea 0x106003855305d6 0x2c2028c7070229) (w 0x2a643ef854b165a 0x1e4c1eb87a88127 0x24a4003828b0fda 0x2c1455481930152)) (q (w 0x26a04fc00705d6 0xc7404dc0f9020e 0x152c02c8b2d0a5a 0x116404f4059865a) (w 0xd4000409f800e 0x115418385208003 0x2e9400084ad1602 0x1c24180031886))))))) (q (q (q (q (q (q (w 0x2e1406b4001813e 0x1fb4144880a8153 0x5340d1812a8187 0x2e4c0388b051552) (w 0x1c17f82050516 0x76c02c80c281af 0xd424180931532 0x38a02cc0430022)) (q (w 0x27c4f680a51576 0x24c54c804300b2 0xeaa02cc011006a 0xac424848f0836) (w 0x14a404684ad0312 0xcb454c800300b2 0x120c00880350126 0x35c181804280b3))) (q (q (w 0x24c0018001011a 0x602c8011006a 0x2df419986a70151 0xd4452c4059800e) (w 0xa2c16788a90956 0x542052c00705d6 0x29407380e5087a 0xbac02c802b039e)) (q (w 0x79c01482d30516 0x1c2948bf30006 0x1b9406e873c8053 0xa404940598016) (w 0x401a8bf3021a 0x13b402840298022 0x600080290153 0xaf40c784d90415)))) (q (q (q (w 0x202c19689290a96 0x13ac27780d70fb6 0x2e400880030706 0xa600581db0002) (w 0x4040cb82530579 0x202c04f832d1252 0x13bc38787db0f4a 0x405c801109d6)) (q (w 0xc1c18029006a 0xfc00140118002 0x600880010172 0xe02888790209) (w 0x36c29e8c010261 0x460b781e70972 0xa2c02080270055 0x1140034029800e))) (q (q (w 0x14b4383809a806b 0x13c452984f3065a 0x32a40c140418db2 0x10441d4045800e) (w 0x46c0bd828f135a 0xecc1e280b5014e 0x38414a81af0956 0x95c02284330192)) (q (w 0x106003828b030a 0x1463d282e90f1d 0x28a04fc1d91399 0x25cc58d40a389fa) (w 0x1f2c170878e814f 0x28e0518630816b 0x3263d282df0f95 0x35e3c382e10f85))))) (q (q (q (q (w 0x36e3e382e10f15 0x38e3d682e90f2d 0x2af403d8c570f51 0x1ee003828b05aa) (w 0x3c6003828b0389 0x2f5a079c2e10f89 0x10603180030082 0x188444780d30569)) (q (w 0x18cc27e84ff00c6 0x2f5c49c8a010672 0x10602080eb0086 0x24e4275800d0041) (w 0x28404f8700801b 0x6140228257011e 0x60449c84eb0516 0x2f5c0038049007a))) (q (q (w 0x17c2006c041001a 0x34010ca0105c2 0xb22006c0010082 0x18c42e38041970a) (w 0xa2c5be8b930666 0x23e003800d0086 0x6fc21f89030299 0x1c2c884af006a)) (q (w 0xc032810c813f 0x23c0068043013e 0xec413080d08143 0x34c01d80d881a7) (w 0x18c0218003021a 0xe00380a1001a 0x14b427e809b0185 0x24c6308a99065a)))) (q (q (q (w 0x1f2049c04309e6 0x36a03ec00700e6 0x24c275807d09e2 0x40508003016a) (w 0xe047800d03b6 0x1240c084ad0459 0x53403081ad007a 0x25414582d51426)) (q (w 0x3600380010006 0x57460284f504f5 0x3304219888f09da 0x11403b821b0c42) (w 0x34003828b030a 0x1a006c00317ae 0xc00080210182 0x21843f84045801a))) (q (q (w 0x18600580dc8093 0x8431080390092 0x11400681db0002 0x35c000400d800e) (w 0x1c417a80028043 0x2fca022c007001a 0x2e4c01380410d4e 0x1c5be83330516)) (q (w 0x106022800d097e 0x22458180190499 0x400182d5000e 0x660068003011a) (w 0x1c01c828f01a5 0x164419404583ce 0x2a6412a804505a6 0x3400181db01de)))))) (q (q (q (q (q (w 0x1c01c80190082 0x325427a82ae801b 0x640ed800d0ffa 0x36003800b0072) (w 0xabc1ce80f30bf1 0x11600580db09ea 0x182436185d708cd 0x2aec14b80fd0c0a)) (q (w 0xf3c27a832d1532 0x160406d8021008a 0x14a40208019001a 0xe00081db0006) (w 0x3665d82e91149 0x3c200cc07b1421 0x18c00c402185ea 0x189200cc0030002))) (q (q (w 0x38447d83331172 0xb54018828b147a 0x10600380430002 0x8e00380230569) (w 0x8c00e8b850b05 0x18cc31884f90b8e 0xb541458a3d0666 0xc01580430002)) (q (w 0x8e00380190082 0xdca022c0550085 0x171411e806d0296 0x16140c3828f0b72) (w 0x171c02282b5003a 0x29c47184f90146 0x8c06484eb021a 0x416a80410056)))) (q (q (q (w 0x317406380430006 0x1e82011c0070032 0x14401784f105d2 0xc00c80010046) (w 0x218416f80608047 0x254155808b1402 0x6400180010c42 0x8a017c0070046)) (q (w 0x2b341b84041812a 0x262007c00f199e 0xf2c20e85c71066 0x37c008800f00f2) (w 0x74011816f015a 0x22c0ab82d5005e 0xc4015804b0002 0x3e00380030082))) (q (q (w 0x2940e7812d01c9 0x143c14581950056 0x34054800701e2 0x8c00780e31422) (w 0x64001800105aa 0x360fe87a08007 0x3e3d082e90f15 0x7c05c805f0189)) (q (w 0x6600380030516 0x2ac32581c11045 0xc1a980190172 0x25c40034019800e) (w 0x2e427580b4803b 0xb400080190006 0x2e200fc0630006 0xcc011c0030156))))) (q (q (q (q (w 0x36a017c01f0006 0xc05c801f09da 0x66000802f0032 0x3200fc0630045) (w 0x18c00f82e309da 0x6400180b90002 0x2e42758050803f 0x400c801f0006)) (q (w 0x8c32580b28047 0x7c508835305aa 0x1c00180190002 0x2dc411f82cc8003) (w 0xa2c22f836300fe 0x2cb40574003800e 0x223c0008313135a 0x194413740198016))) (q (q (w 0x300c529854b1906 0x3d200fc00b1532 0x32ca011c0070076 0xbe00380010b36) (w 0x7c01780ab0045 0xe4000859b0626 0x147c104401f800e 0x4c0d38273060a)) (q (w 0x1c18084b903ce 0x400f8023007a 0x84a009c0070072 0x2a6427a826f0466) (w 0x166c0ad83130026 0x1c00580390002 0x42cd815b09da 0x166c0ad8037000e)))) (q (q (q (w 0x13a009c0070002 0xc041a38373031a 0x13cc137401f800e 0x1e843f287f507ca) (w 0x2c00083130e0e 0x9bc0cd87a48047 0x13d454c84f114be 0x300c00580010626)) (q (w 0x31c00f80310046 0x1c00980010b36 0x1f1c005804c803f 0x8e38387fd001a) (w 0xaba017c29d0091 0x41898a5f019a 0xbc00584f5073a 0x14a40118a9902de))) (q (q (w 0x7c11a80310b36 0x8e00380130002 0x1e843fe800d0175 0x8c276800b0e0e) (w 0x42cd801f046a 0x52006c0070026 0xae41b880bd02ca 0xd344f58069031a)) (q (w 0x1c18080b9115e 0x360008013001a 0x1a009c1e702a1 0xbfc003401585da) (w 0x8e1468006803f 0x1a017c2b3000d 0xadc00340318572 0xde14580068067)))))))) (q (q (q (q (q (q (w 0x1a01cc2eb000d 0x166c003403b920a 0x1066178006807b 0x63a022c00b04dd) (w 0x31fc00340498016 0x1460a68006809b 0x1a02ac073000d 0x1bc003405f840a)) (q (w 0x18e40f800680c3 0x1a036cb05000d 0x27ac003406f98fa 0x1ce621800680e3) (w 0x1a03bc3f9000d 0x1a2c003405380a6 0x1ee116800680f3 0x1a00dc01b000d))) (q (q (w 0xa9c003407f8dc2 0x22e07a80068113 0xaba047c211000d 0x148400340938016) (w 0x1e0128006812b 0x1852005c00b0175 0x2c3d040258046 0x1e402680528133)) (q (w 0x8c30a85590ab6 0x8c00e404d8002 0x13400f89ad0002 0xd2410f8070803b) (w 0x14e0008317009b 0x7403cc15b09da 0x223c058409b8002 0x26b4000831309ea)))) (q (q (q (w 0x400e815b0136 0x13c034806c803b 0xed400587a680db 0x1b4508888f0906) (w 0x14c00e800d0002 0x14c0a284ad00ce 0x19c276862080cf 0x222033c01900a6)) (q (w 0xd3435a846b0352 0x7400080670046 0x2e402d80aa803b 0x6600c8067003a) (w 0xb0a00ec00100fe 0x2540398555024a 0x96202dc023004a 0x12435c800502ee))) (q (q (w 0x152c1198b2d01f2 0x2a6452984351252 0x12602a808a800b 0x1e4418555000d) (w 0x16c0398025010a 0x6400e8001001a 0x1d4256801a80ab 0x5cc2fe807b06e2)) (q (w 0xe4c0f681ef0802 0xbc03083a70792 0x1dc028806f00be 0x640008023003e) (w 0x2c3d2401b803a 0x254580400b8086 0x28442758a990016 0x34000802300da))))) (q (q (q (q (w 0x6c02a84830032 0x6e00080790017 0x8c45f980590c09 0x13d40028045032a) (w 0xc4c0ad84ed0036 0x640058a990002 0x2643fe400583b6 0x14c007c4ed001e)) (q (w 0x14006800b1532 0x4bc03480308037 0x45c8804f0072 0xab4529401d801a) (w 0x27ec07f402f8086 0x3294667827d011e 0x49400e855701d2 0x96c01581fb087a))) (q (q (w 0xbc0ca81e70026 0x2c00d8001001a 0x1400780050032 0x16006800b1532) (w 0x8c00f805f0c29 0x1a404a80328017 0x8c1a680710016 0xfc00080050032)) (q (w 0x600c80050172 0x272002c04d0121 0xa005c00109e2 0x1a001c015095e) (w 0x1fc02d802500e6 0x12ac1d98a8e800f 0x36000808106fe 0x93a007c0010205)))) (q (q (q (w 0x2aa009c00f0002 0x61400180e70436 0xe05c80370076 0x2200ac001046d) (w 0x5405b8097005a 0x3b400780b90006 0xe000805d0026 0x4c07681170e99)) (q (w 0x192c18580098002 0xc05f892501ee 0x17400980ed0b92 0x43a001c001001e) (w 0x180c2b0845b072a 0x4c07685c90aa2 0x39c020800100ba 0xc007803b00d6))) (q (q (w 0x544a480ca802b 0x4c07685c90aa2 0x400180fb00ba 0x15c0da80ca802b) (w 0x2425684a10766 0x2fc49280f70a22 0x3c00180fb002a 0x17400980ed0b92)) (q (w 0x11c03240038002 0x1f400140098006 0x76c27a8092801f 0x3c000809d022e) (w 0xc02480098012 0x13c400280f6801f 0x24007809d0002 0x9c00140058002)))))) (q (q (q (q (w 0x154c084809e8013 0x3da007c0030b22 0x2400784eb011a 0x260018001000a) (w 0x24007c4ed0139 0xb2c002c001000a 0xc00283b70002 0xc16380d0800b)) (q (w 0x4e06a80028013 0xc2a980350c29 0x2142004c0090026 0xac001800500c6) (w 0x97a004c0050012 0x404e8013832a 0x27427680090006 0x7ea00ac0010012))) (q (q (w 0x3ec0148011001a 0x79c002804b022e 0x27405f84f101ee 0x2400a80010006) (w 0x4004809d09da 0xb2c002c00300fe 0xc00283b70002 0x1400080ec800b)) (q (w 0x3dc0ec80828013 0x21c203802101e2 0x1400180010072 0xc0008012801b) (w 0x4004809d03ee 0x2140fc400d801a 0xc00080390042 0x340438407001e)))) (q (q (q (w 0x21a006c0050002 0x2400680cb14a2 0xf4003400f8002 0x400780cf001a) (w 0x79c00b40078006 0x464003800b01ee 0x40048087080e 0x2dac0224007800a)) (q (w 0x1c043840709de 0x40028a99001e 0x3da003c0b9000b 0x1400184eb0706) (w 0x1000e 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready3 : (runProg 6 (evenMask 217) (yy_bank2,get4 yy_bank2 0) yy_prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  intro h32 h44 h50 h52 h56 h58 h59 h61 h64 h96 h105 h107 h114 h120 h122 h123 h125 h126 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h62 : occ 62
  · have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
    have u54 := (R u62 (R u56 (R u50 Z2764 50) 56) 62)
    have u190 := (R Z3876 u210 210)
    have u46 := (R (R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64) u190 190)
    have u30 := (R (R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64) u190 190)
    have u137 := (R Z3401 u205 205)
    have u14 := (R u46 (R u30 (R u6 Z653 6) 30) 46)
    have u94 := (R u30 Z1481 30)
    have u110 := (R u46 Z2329 46)
    have good : Claims4 f yy_s2474100 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4134,(R u1 Z5 1),(R u1 Z5 1)⟩,Z999,Z1879,(R u56 Z2869 56)⟩,⟨(R u7 (R u6 Z317 6) 7),(R u57 Z1229 57),(R Z2086 u43 43),Z3443⟩,⟨Z564,(R u96 Z1413 96),Z2396,Z3912⟩,⟨(R u65 Z824 65),(R u1 Z1647 1),Z2639,Z4015⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),Z1048,(R u46 (R u6 Z1920 6) 46),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u65 Z405 65),(R u30 Z1270 30),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3599⟩,⟨Z619,(R (R Z1476 u94 94) u125 125),Z2424,Z3938⟩,⟨Z866,Z1715,Z2713,Z4037⟩⟩,⟨⟨Z163,(R Z1105 u94 94),(R u7 Z1977 7),(R (R Z3260 u123 123) u125 125)⟩,⟨Z463,(R (R Z1344 u59 59) u155 155),Z2260,Z3689⟩,⟨(R u7 Z703 7),Z1553,(R Z2485 u110 110),Z3958⟩,⟨Z926,Z1778,(R (R (R Z2800 u114 114) u120 120) u126 126),Z4062⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1153 71),(R u56 Z2023 56),Z3373⟩,⟨(R u107 Z510 107),Z1385,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3896⟩,⟨(R (R Z760 u14 14) u32 32),Z1576,(R (R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58) u178 178),Z3984⟩,⟨Z965,Z1828,Z2821,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4141,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1003,Z1884,(R (R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨(R u71 (R u70 Z343 70) 71),(R u57 Z1235 57),(R u46 Z2135 46),Z3488⟩,⟨Z576,Z1417,Z2410,Z3918⟩,⟨(R u65 Z832 65),(R u65 Z1670 65),(R Z2645 u123 123),Z4020⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1057,(R u70 Z1941 70),(R Z3104 u122 122)⟩,⟨Z421,(R u30 Z1281 30),(R (R u107 Z2221 107) u123 123),Z3613⟩,⟨(R Z628 u69 69),(R Z1480 u125 125),Z2435,Z3944⟩,⟨(R Z894 u114 114),Z1730,Z2727,Z4043⟩⟩,⟨⟨Z189,(R u7 Z1120 7),(R u71 Z1993 71),(R u96 Z3297 96)⟩,⟨Z472,Z1365,Z2264,Z3746⟩,⟨(R u71 Z717 71),(R u96 Z1562 96),(R u57 (R u50 Z2490 50) 57),Z3964⟩,⟨Z933,(R u107 Z1786 107),(R u56 Z2807 56),Z4068⟩⟩,⟨⟨(R u71 Z301 71),Z1163,Z2038,Z3380⟩,⟨Z521,Z1395,(R u46 Z2330 46),Z3900⟩,⟨(R u96 Z775 96),(R u96 Z1619 96),Z2594,Z3993⟩,⟨(R (R Z976 u52 52) u148 148),Z1837,Z2843,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4153,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,Z1892,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u1 Z370 1),(R u121 Z1252 121),(R (R Z2165 u105 105) u110 110),Z3500⟩,⟨(R (R Z601 u5 5) u14 14),Z1421,(R u107 Z2414 107),Z3924⟩,⟨Z840,(R u65 Z1682 65),Z2683,Z4026⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u30 (R u6 Z1071 6) 30),(R Z1952 u110 110),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z437,(R (R Z1317 u94 94) u122 122),(R u107 Z2252 107),Z3639⟩,⟨(R u70 Z670 70),(R (R u30 (R Z1502 u14 14) 30) u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3948⟩,⟨Z902,(R Z1745 u114 114),Z2739,Z4049⟩⟩,⟨⟨(R u70 Z271 70),(R u7 Z1130 7),(R u71 Z2000 71),Z3317⟩,⟨Z480,(R Z1373 u123 123),Z2268,Z3818⟩,⟨(R u71 Z726 71),(R u96 Z1566 96),(R u57 Z2499 57),Z3970⟩,⟨Z942,Z1800,(R u56 Z2811 56),Z4074⟩⟩,⟨⟨(R u71 Z309 71),(R u96 Z1194 96),(R Z2060 u120 120),Z3386⟩,⟨(R (R Z551 u44 44) u140 140),Z1405,(R u62 (R u46 Z2341 46) 62),Z3904⟩,⟨Z787,(R u96 (R Z1634 u94 94) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4000⟩,⟨Z982,Z1847,Z2847,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4161,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1039,(R Z1902 u69 69),Z3095⟩,⟨(R Z391 u137 137),(R u121 Z1260 121),(R u107 Z2201 107),Z3524⟩,⟨Z612,Z1465,(R u107 Z2419 107),Z3930⟩,⟨(R u50 Z854 50),(R u50 Z1701 50),(R (R Z2696 u114 114) u120 120),Z4032⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u70 Z1093 70),(R u7 Z1967 7),Z3247⟩,⟨Z454,(R (R Z1321 u94 94) u122 122),(R u107 Z2256 107),Z3661⟩,⟨(R u7 Z694 7),Z1547,Z2480,Z3952⟩,⟨Z916,Z1773,(R Z2748 u125 125),Z4055⟩⟩,⟨⟨(R u70 Z275 70),(R u71 Z1146 71),Z2005,Z3321⟩,⟨Z503,Z1378,(R u46 Z2281 46),Z3854⟩,⟨(R u71 Z732 71),Z1571,(R u121 Z2531 121),Z3978⟩,⟨Z950,(R (R Z1822 u52 52) u164 164),(R u56 Z2815 56),Z4081⟩⟩,⟨⟨(R u71 Z313 71),(R u57 Z1220 57),(R u57 Z2072 57),Z3422⟩,⟨Z555,Z1409,Z2382,Z3908⟩,⟨(R u1 Z800 1),(R u96 Z1638 96),Z2626,Z4006⟩,⟨Z990,Z1851,(R Z2854 u120 120),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4135,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1000,Z1880,(R (R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z318 6) 7),(R u57 Z1231 57),Z2117,Z3469⟩,⟨Z566,(R u96 Z1414 96),Z2398,Z3915⟩,⟨(R u65 Z826 65),(R u1 Z1649 1),(R Z2641 u123 123),Z4016⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1051 u69 69),(R u46 (R u6 Z1923 6) 46),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u65 Z408 65),(R u30 Z1274 30),(R u107 (R Z2218 u105 105) 107),Z3602⟩,⟨Z622,(R (R Z1477 u94 94) u125 125),(R u107 Z2425 107),Z3940⟩,⟨Z873,Z1720,(R (R (R Z2721 u54 54) u61 61) u181 181),Z4039⟩⟩,⟨⟨Z164,Z1110,(R u7 Z1978 7),(R Z3261 u125 125)⟩,⟨Z466,(R (R Z1345 u59 59) u155 155),Z2261,Z3690⟩,⟨(R u7 Z704 7),(R Z1555 u32 32),Z2486,Z3961⟩,⟨Z928,(R u107 Z1780 107),(R (R (R Z2801 u114 114) u120 120) u126 126),Z4063⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u71 Z1155 71),(R u56 Z2025 56),Z3375⟩,⟨(R u107 Z513 107),Z1389,(R (R Z2326 u110 110) u125 125),Z3897⟩,⟨(R (R Z763 u14 14) u32 32),Z1578,(R (R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58) u178 178),Z3986⟩,⟨(R Z972 u148 148),Z1831,Z2823,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4142,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1022,Z1886,(R u57 Z2926 57)⟩,⟨(R u71 (R u70 Z344 70) 71),(R u121 Z1246 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3489⟩,⟨Z577,(R u96 Z1418 96),Z2411,Z3921⟩,⟨(R u65 Z834 65),(R u65 Z1673 65),(R Z2646 u123 123),Z4021⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u6 Z1063 6),(R u70 Z1944 70),Z3211⟩,⟨Z424,(R u30 Z1286 30),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3632⟩,⟨(R Z630 u69 69),(R u62 (R u30 Z1488 30) 62),(R u46 Z2437 46),Z3945⟩,⟨(R Z895 u114 114),(R Z1742 u114 114),Z2729,Z4045⟩⟩,⟨⟨Z190,(R u7 Z1126 7),(R u71 Z1994 71),(R u96 Z3300 96)⟩,⟨Z473,(R Z1370 u123 123),Z2265,Z3750⟩,⟨(R u71 Z720 71),(R u96 Z1563 96),(R u57 (R u50 Z2493 50) 57),Z3967⟩,⟨Z935,(R u107 Z1789 107),(R u56 Z2808 56),Z4069⟩⟩,⟨⟨(R u71 Z302 71),(R u56 Z1176 56),Z2039,Z3382⟩,⟨Z527,(R u96 Z1402 96),(R u62 (R u46 Z2332 46) 62),Z3901⟩,⟨(R u96 Z777 96),(R u96 Z1620 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3994⟩,⟨(R (R Z977 u52 52) u148 148),Z1839,Z2844,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4155,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1034,Z1895,(R u121 Z2943 121)⟩,⟨(R u1 Z373 1),(R u121 Z1255 121),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3501⟩,⟨(R (R Z602 u5 5) u14 14),Z1428,(R u107 Z2415 107),Z3927⟩,⟨Z845,(R Z1687 u105 105),Z2693,Z4027⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u30 (R u6 Z1074 6) 30),Z1958,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z446 u14 14),(R (R Z1318 u94 94) u122 122),(R u107 Z2253 107),Z3642⟩,⟨(R (R Z682 u94 94) u110 110),Z1534,Z2467,Z3949⟩,⟨Z905,Z1746,Z2742,Z4051⟩⟩,⟨⟨(R u70 Z272 70),(R u71 Z1139 71),(R u71 Z2002 71),Z3318⟩,⟨(R Z496 u43 43),(R Z1374 u123 123),Z2269,Z3823⟩,⟨(R u71 Z727 71),(R u96 Z1567 96),(R u121 Z2525 121),Z3973⟩,⟨Z945,Z1812,(R u56 Z2812 56),Z4076⟩⟩,⟨⟨(R u71 Z310 71),(R u96 Z1200 96),(R Z2061 u120 120),Z3388⟩,⟨(R (R Z552 u44 44) u140 140),(R u96 Z1406 96),(R u62 (R u46 Z2343 46) 62),Z3905⟩,⟨Z792,(R u96 (R Z1635 u94 94) 96),Z2621,Z4003⟩,⟨Z984,Z1848,Z2849,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4166,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1041,Z1905,Z3096⟩,⟨(R u65 Z396 65),(R u121 Z1261 121),(R u107 Z2203 107),Z3545⟩,⟨Z613,Z1466,(R u107 Z2420 107),Z3933⟩,⟨(R u50 Z858 50),(R u50 Z1705 50),(R Z2697 u114 114),Z4033⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u70 Z1095 70),(R u7 Z1968 7),Z3257⟩,⟨Z457,Z1322,(R u107 Z2257 107),Z3663⟩,⟨(R u7 Z695 7),Z1549,(R Z2482 u110 110),Z3955⟩,⟨Z921,(R u107 Z1774 107),(R Z2750 u125 125),Z4057⟩⟩,⟨⟨(R u70 Z276 70),(R u71 Z1148 71),Z2011,Z3328⟩,⟨(R u107 Z504 107),Z1379,(R (R Z2302 u61 61) u173 173),Z3866⟩,⟨Z735,Z1572,(R u121 Z2532 121),Z3980⟩,⟨Z951,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2817,Z4082⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z1223 57),(R u57 Z2074 57),Z3424⟩,⟨Z556,Z1410,Z2385,Z3909⟩,⟨(R u1 Z802 1),(R u96 (R Z1639 u94 94) 96),Z2627,Z4010⟩,⟨Z992,Z1852,(R Z2855 u120 120),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4137,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1001,Z1881,(R (R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z319 6) 7),(R u57 Z1232 57),(R u46 Z2122 46),Z3470⟩,⟨Z574,Z1415,(R Z2404 u43 43),Z3916⟩,⟨(R u65 Z828 65),(R u1 Z1650 1),(R Z2642 u123 123),Z4017⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1053 u69 69),(R u70 Z1935 70),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u65 Z411 65),Z1277,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3606⟩,⟨Z625,(R (R Z1478 u94 94) u125 125),(R u107 Z2427 107),Z3942⟩,⟨Z876,Z1721,(R (R (R Z2722 u54 54) u61 61) u181 181),Z4040⟩⟩,⟨⟨Z187,(R u7 Z1116 7),(R u71 Z1988 71),(R (R Z3263 u123 123) u125 125)⟩,⟨Z468,(R (R Z1346 u59 59) u155 155),Z2262,Z3697⟩,⟨(R u7 Z706 7),(R Z1558 u32 32),(R Z2487 u110 110),Z3962⟩,⟨Z929,(R u107 Z1783 107),(R (R (R Z2805 u114 114) u120 120) u126 126),Z4065⟩⟩,⟨⟨(R u7 Z296 7),(R u71 Z1156 71),(R u56 Z2028 56),Z3376⟩,⟨(R u107 Z516 107),Z1390,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3898⟩,⟨(R u96 Z771 96),Z1579,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3988⟩,⟨(R (R Z973 u52 52) u148 148),Z1833,Z2824,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4144,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1025 u5 5),Z1889,(R u57 Z2927 57)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u121 Z1249 121),Z2158,Z3491⟩,⟨Z578,(R u96 Z1419 96),Z2412,Z3922⟩,⟨(R u65 Z835 65),(R u65 Z1676 65),Z2681,Z4023⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u30 (R u6 Z1065 6) 30),(R u70 Z1947 70),Z3231⟩,⟨Z425,(R (R Z1293 u58 58) u154 154),(R u107 Z2250 107),Z3633⟩,⟨(R u70 Z661 70),(R u62 (R u30 Z1490 30) 62),(R u46 Z2439 46),Z3946⟩,⟨(R Z896 u114 114),(R Z1743 u114 114),Z2730,Z4047⟩⟩,⟨⟨(R u6 Z263 6),(R u7 Z1127 7),(R u71 Z1997 71),(R u96 Z3309 96)⟩,⟨Z474,(R Z1371 u123 123),Z2266,Z3754⟩,⟨(R u71 Z721 71),(R u96 Z1564 96),(R u57 (R u50 Z2496 50) 57),Z3968⟩,⟨Z937,Z1795,(R u56 Z2809 56),Z4071⟩⟩,⟨⟨(R u71 Z303 71),(R Z1184 u32 32),Z2042,Z3384⟩,⟨Z532,Z1403,(R u62 (R u46 Z2335 46) 62),Z3902⟩,⟨(R u96 Z781 96),(R u96 Z1622 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3998⟩,⟨Z978,Z1842,Z2845,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4157,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,(R Z1900 u69 69),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u1 Z379 1),(R u121 Z1257 121),(R (R Z2167 u105 105) u122 122),Z3517⟩,⟨Z609,(R u30 Z1430 30),Z2416,Z3928⟩,⟨Z847,Z1693,(R (R Z2694 u114 114) u120 120),Z4029⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u70 Z1086 70),(R u7 Z1962 7),Z3245⟩,⟨Z450,(R Z1319 u122 122),(R u107 Z2254 107),Z3644⟩,⟨Z686,Z1545,Z2469,Z3950⟩,⟨Z907,(R Z1768 u43 43),Z2745,Z4052⟩⟩,⟨⟨(R u70 Z273 70),(R u71 Z1142 71),(R u71 Z2003 71),Z3319⟩,⟨(R Z500 u43 43),Z1375,Z2275,Z3824⟩,⟨(R u71 Z729 71),(R u96 Z1569 96),(R u121 Z2528 121),Z3974⟩,⟨Z947,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u56 Z2813 56),Z4078⟩⟩,⟨⟨(R u71 Z311 71),(R Z1212 u120 120),(R Z2063 u120 120),Z3390⟩,⟨(R (R Z553 u44 44) u140 140),(R u96 Z1407 96),(R u62 (R u46 Z2346 46) 62),Z3906⟩,⟨(R u1 Z795 1),(R u96 (R Z1636 u94 94) 96),Z2623,Z4004⟩,⟨Z986,Z1849,Z2850,Z4115⟩⟩⟩,⟨⟨⟨Z35,Z1043,(R u6 Z1912 6),Z3098⟩,⟨(R u65 Z399 65),Z1263,(R u107 Z2205 107),Z3546⟩,⟨Z616,Z1468,(R u107 Z2421 107),Z3934⟩,⟨(R u50 Z860 50),(R u50 Z1707 50),(R (R Z2699 u114 114) u120 120),Z4034⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u70 Z1099 70),(R u7 Z1973 7),(R (R Z3258 u123 123) u125 125)⟩,⟨Z459,Z1327,(R u107 Z2258 107),Z3668⟩,⟨(R u7 Z697 7),Z1550,(R Z2483 u110 110),Z3956⟩,⟨Z924,Z1775,(R Z2751 u125 125),Z4058⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1150 71),(R u56 Z2017 56),Z3353⟩,⟨Z506,Z1383,Z2317,Z3868⟩,⟨Z739,Z1573,(R Z2537 u114 114),Z3982⟩,⟨Z952,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2819,Z4084⟩⟩,⟨⟨Z315,(R u57 Z1225 57),(R u57 Z2081 57),Z3425⟩,⟨Z558,Z1411,Z2390,Z3910⟩,⟨(R u1 Z804 1),Z1640,Z2630,Z4013⟩,⟨Z995,(R Z1874 u5 5),(R Z2856 u120 120),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1002,Z1883,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u71 (R u70 Z342 70) 71),(R u57 Z1234 57),Z2126,Z3472⟩,⟨Z575,Z1416,(R u107 Z2409 107),Z3917⟩,⟨(R u65 Z830 65),(R u1 Z1653 1),(R Z2644 u123 123),Z4018⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1055 u69 69),(R u70 Z1938 70),(R Z3103 u123 123)⟩,⟨(R Z417 u105 105),(R u30 Z1280 30),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3610⟩,⟨(R Z627 u69 69),(R (R Z1479 u94 94) u125 125),Z2432,Z3943⟩,⟨Z882,Z1724,(R (R (R Z2725 u54 54) u61 61) u181 181),Z4042⟩⟩,⟨⟨Z188,(R u7 Z1118 7),(R u71 Z1991 71),Z3296⟩,⟨Z469,(R (R Z1348 u59 59) u155 155),Z2263,Z3743⟩,⟨(R u71 Z714 71),(R u96 Z1561 96),Z2488,Z3963⟩,⟨Z931,Z1784,Z2806,Z4066⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1158,Z2033,Z3378⟩,⟨(R u107 Z519 107),Z1391,(R (R Z2328 u105 105) u125 125),Z3899⟩,⟨Z772,Z1586,(R (R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58) u178 178),Z3992⟩,⟨(R (R Z975 u52 52) u148 148),Z1835,Z2832,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1027 u5 5),Z1890,(R u57 Z2928 57)⟩,⟨Z368,(R u121 Z1251 121),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3498⟩,⟨Z579,(R u96 Z1420 96),(R u107 Z2413 107),Z3923⟩,⟨(R u65 Z837 65),(R u65 Z1679 65),Z2682,Z4024⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u6 Z1069 6),(R u70 Z1950 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z431,Z1303,(R u107 Z2251 107),Z3635⟩,⟨(R u70 Z664 70),(R u62 (R u30 Z1499 30) 62),(R u46 Z2450 46),Z3947⟩,⟨Z898,(R Z1744 u114 114),Z2733,Z4048⟩⟩,⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),(R u7 Z1129 7),(R u71 Z1999 71),(R (R Z3311 u120 120) u126 126)⟩,⟨Z477,(R Z1372 u123 123),Z2267,Z3756⟩,⟨(R u71 Z723 71),(R u96 Z1565 96),(R u57 (R u50 Z2497 50) 57),Z3969⟩,⟨Z939,Z1799,(R u56 Z2810 56),Z4072⟩⟩,⟨⟨(R u71 Z308 71),(R u96 Z1191 96),Z2048,Z3385⟩,⟨(R (R Z550 u44 44) u140 140),Z1404,(R u62 (R u46 Z2337 46) 62),Z3903⟩,⟨(R u96 Z784 96),(R u96 Z1631 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3999⟩,⟨Z981,Z1846,Z2846,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4159,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,(R Z1901 u69 69),Z3052⟩,⟨(R u1 Z383 1),(R u121 Z1258 121),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3519⟩,⟨Z610,(R (R Z1454 u61 61) u157 157),Z2418,Z3929⟩,⟨(R u50 Z849 50),(R u50 Z1696 50),(R (R Z2695 u114 114) u120 120),Z4031⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u70 Z1089 70),(R u7 Z1965 7),Z3246⟩,⟨Z451,(R (R Z1320 u94 94) u122 122),(R u107 Z2255 107),Z3651⟩,⟨(R u7 Z691 7),Z1546,Z2471,Z3951⟩,⟨Z913,(R Z1772 u43 43),(R Z2747 u125 125),Z4054⟩⟩,⟨⟨(R u70 Z274 70),(R u71 Z1144 71),(R u71 Z2004 71),Z3320⟩,⟨Z501,Z1377,Z2276,Z3825⟩,⟨(R u71 Z730 71),(R u96 Z1570 96),(R u121 Z2529 121),Z3977⟩,⟨Z949,(R (R Z1821 u44 44) u164 164),(R u56 Z2814 56),Z4079⟩⟩,⟨⟨(R u71 Z312 71),Z1216,(R u57 Z2070 57),Z3415⟩,⟨Z554,(R u96 Z1408 96),(R u46 (R Z2351 u14 14) 46),Z3907⟩,⟨(R u1 Z798 1),(R u96 (R Z1637 u94 94) 96),Z2624,Z4005⟩,⟨Z987,Z1850,(R Z2853 u120 120),Z4117⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1045,(R u6 Z1918 6),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u65 Z402 65),Z1269,(R u107 Z2214 107),Z3550⟩,⟨Z618,Z1471,Z2422,Z3937⟩,⟨(R u50 Z863 50),(R u50 Z1710 50),Z2700,Z4036⟩⟩,⟨⟨Z161,(R u70 Z1102 70),(R u7 Z1976 7),(R (R Z3259 u123 123) u125 125)⟩,⟨Z460,Z1339,(R u107 Z2259 107),Z3670⟩,⟨(R u7 Z700 7),Z1552,(R Z2484 u110 110),Z3957⟩,⟨Z925,(R u107 Z1777 107),(R Z2752 u125 125),Z4060⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1152 71),(R u56 Z2019 56),Z3372⟩,⟨(R u107 Z507 107),Z1384,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3895⟩,⟨Z746,Z1575,(R u50 Z2551 50),Z3983⟩,⟨Z963,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2820,Z4085⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z1226 57),(R u57 Z2083 57),Z3441⟩,⟨Z561,(R u96 Z1412 96),Z2392,Z3911⟩,⟨(R u65 Z821 65),(R u1 Z1644 1),Z2633,Z4014⟩,⟨Z998,(R Z1875 u5 5),(R Z2857 u120 120),Z4132⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    have checked2 : Good4 f yy_bank2 := spliceBase (depth:=6) (n:=217) (p:=yy_prog2) (a:=yy_delta2) baseGood checked1 yy_ready2
    exact refute (finish_target 6 217 checked2 yy_prog3 yy_ready3)
  · have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
    have u2 := (R (R Z3935 u62 62) u126 126)
    have u66 := (R (R Z3936 u62 62) u126 126)
    have u3 := (R (R Z3975 u62 62) u126 126)
    have u67 := (R (R Z3976 u62 62) u126 126)
    have u8 := (R (R Z4011 u62 62) u126 126)
    have u72 := (R (R Z4012 u62 62) u126 126)
    have u145 := (R Z3477 u205 205)
    have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u6 Z1077 6),Z1880,(R Z2750 u125 125)⟩,⟨Z501,(R (R Z1294 u58 58) u154 154),Z2126,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z694 7),Z1468,(R (R Z2328 u105 105) u125 125),Z3610⟩,⟨Z911,(R u65 Z1682 65),Z2483,Z4142⟩⟩,⟨⟨(R u6 Z262 6),(R u7 Z1126 7),(R u70 Z1938 70),(R u56 Z2810 56)⟩,⟨Z554,Z1365,(R u107 Z2214 107),Z3317⟩,⟨Z735,(R u96 Z1519 96),Z2368,Z3749⟩,⟨(R Z945 u67 67),Z1730,(R u121 Z2529 121),(R Z945 u67 67)⟩⟩,⟨⟨(R u65 Z396 65),(R u56 Z1170 56),(R u71 Z1988 71),Z2847⟩,⟨Z610,Z1395,(R u107 Z2259 107),Z3380⟩,⟨(R u1 Z804 1),(R u96 Z1566 96),Z2410,Z4040⟩,⟨Z989,(R u107 Z1783 107),Z2621,Z989⟩⟩,⟨⟨Z450,(R u57 Z1234 57),(R u56 Z2025 56),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u6 Z650 6),(R u96 Z1418 96),Z2283,Z3469⟩,⟨Z856,(R u96 Z1626 96),Z2435,Z4076⟩,⟨Z1037,Z1837,(R (R Z2694 u114 114) u120 120),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z1093 70),Z1889,(R u56 (R u50 Z2754 50) 56)⟩,⟨(R u107 Z507 107),(R Z1318 u122 122),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3246⟩,⟨(R u7 Z704 7),(R Z1479 u125 125),Z2333,Z3641⟩,⟨(R Z921 u3 3),(R u50 Z1696 50),Z2487,(R (R Z4156 u62 62) u126 126)⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1139 71),(R u70 Z1946 70),(R u56 Z2814 56)⟩,⟨Z563,(R Z1373 u123 123),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3321⟩,⟨(R (R Z760 u8 8) u32 32),Z1546,(R Z2380 u126 126),Z3854⟩,⟨Z952,(R (R Z1745 u66 66) u114 114),(R u50 Z2547 50),Z952⟩⟩,⟨⟨(R u65 Z408 65),(R u96 Z1191 96),(R u71 Z1999 71),(R Z2854 u120 120)⟩,⟨Z622,Z1405,Z2263,Z3386⟩,⟨(R u65 Z824 65),Z1571,(R u107 Z2414 107),Z4048⟩,⟨Z998,(R Z1795 u67 67),Z2630,Z998⟩⟩,⟨⟨Z459,(R u121 Z1252 121),Z2042,Z3095⟩,⟨(R u70 Z664 70),Z1428,(R (R Z2299 u61 61) u173 173),Z3501⟩,⟨(R Z866 u2 2),(R u96 Z1637 96),(R (R Z2459 u64 64) u176 176),Z4105⟩,⟨Z1045,Z1845,Z2700,Z1045⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u70 Z1102 70),(R Z1901 u69 69),(R u56 (R u50 Z2766 50) 56)⟩,⟨(R u107 Z516 107),Z1322,Z2161,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z720 71),Z1487,Z2342,Z3651⟩,⟨Z928,Z1704,(R u57 (R u50 Z2496 50) 57),Z4161⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1148 71),Z1952,Z2820⟩,⟨Z578,Z1378,(R u107 Z2251 107),Z3351⟩,⟨(R u96 Z775 96),Z1552,Z2385,Z4017⟩,⟨(R (R Z975 u52 52) u148 148),(R (R Z1768 u3 3) u43 43),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨Z424,Z1216,(R u71 Z2004 71),(R u56 Z2862 56)⟩,⟨(R Z630 u69 69),Z1409,Z2267,Z3415⟩,⟨(R u65 Z832 65),Z1576,(R u107 Z2419 107),Z4055⟩,⟨Z1004,(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2642 u123 123),Z1004⟩⟩,⟨⟨(R Z468 u66 66),(R u121 Z1260 121),(R (R Z2062 u72 72) u120 120),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u70 Z673 70),Z1440,Z2304,Z3521⟩,⟨Z882,(R u1 Z1647 1),Z2464,Z4115⟩,⟨(R Z1056 u69 69),Z1849,(R (R Z2724 u61 61) u181 181),(R Z1056 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u7 Z1116 7),(R u6 Z1923 6),Z2806⟩,⟨Z538,(R (R Z1345 u59 59) u155 155),(R (R Z2167 u105 105) u122 122),(R u96 Z3297 96)⟩,⟨(R u71 Z727 71),(R u96 Z1510 96),Z2359,Z3668⟩,⟨Z935,(R Z1715 u2 2),(R u57 Z2503 57),Z935⟩⟩,⟨⟨(R u1 Z370 1),(R u71 Z1155 71),(R u7 Z1968 7),Z2843⟩,⟨Z596,Z1385,(R u107 Z2255 107),Z3373⟩,⟨(R Z787 u72 72),(R u96 Z1562 96),Z2396,Z4031⟩,⟨Z980,Z1775,Z2594,Z980⟩⟩,⟨⟨Z434,(R u57 Z1226 57),(R u56 Z2017 56),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R u6 Z641 6),(R u96 Z1413 96),Z2276,Z3441⟩,⟨Z840,(R u96 Z1614 96),Z2424,Z4063⟩,⟨(R Z1028 u5 5),Z1832,Z2681,(R Z1028 u5 5)⟩⟩,⟨⟨Z477,Z1277,(R u57 Z2081 57),(R Z3103 u123 123)⟩,⟨(R u70 Z679 70),(R (R Z1454 u61 61) u157 157),(R (R Z2323 u105 105) u125 125),Z3550⟩,⟨(R (R Z897 u66 66) u114 114),(R u65 Z1670 65),Z2473,Z4132⟩,⟨(R u6 Z1065 6),Z1866,Z2738,(R u6 Z1065 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u70 Z1086 70),Z1883,(R Z2751 u125 125)⟩,⟨Z503,(R (R Z1295 u58 58) u154 154),Z2135,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z695 7),(R Z1476 u125 125),Z2329,Z3613⟩,⟨Z913,(R u65 Z1685 65),Z2484,Z4144⟩⟩,⟨⟨(R u6 Z263 6),(R u7 Z1127 7),(R u70 Z1940 70),(R u56 Z2811 56)⟩,⟨Z555,(R Z1370 u123 123),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3318⟩,⟨Z739,(R Z1532 u126 126),(R Z2376 u126 126),Z3754⟩,⟨(R Z947 u67 67),(R (R Z1742 u66 66) u114 114),(R u121 Z2531 121),(R Z947 u67 67)⟩⟩,⟨⟨(R u65 Z399 65),(R u56 Z1176 56),(R u71 Z1993 71),Z2849⟩,⟨Z616,(R u96 Z1402 96),Z2260,Z3382⟩,⟨(R u1 Z808 1),(R u96 Z1567 96),Z2411,Z4043⟩,⟨Z992,Z1784,Z2623,Z992⟩⟩,⟨⟨Z451,(R u121 Z1246 121),(R u56 Z2028 56),(R u121 Z2943 121)⟩,⟨(R u6 Z651 6),(R u96 Z1419 96),Z2287,Z3470⟩,⟨(R u50 Z858 50),(R u96 Z1634 96),Z2450,Z4084⟩,⟨Z1039,Z1839,(R (R Z2695 u114 114) u120 120),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1095 70),Z1890,(R u50 Z2759 50)⟩,⟨(R u107 Z510 107),(R Z1319 u122 122),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3247⟩,⟨(R u7 Z706 7),(R Z1480 u125 125),Z2334,Z3642⟩,⟨(R Z924 u3 3),Z1698,Z2488,Z4157⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1142 71),(R u70 Z1949 70),(R u56 Z2815 56)⟩,⟨Z564,(R Z1374 u123 123),(R (R u107 Z2221 107) u123 123),Z3323⟩,⟨(R (R Z763 u8 8) u32 32),Z1547,(R Z2381 u126 126),Z3866⟩,⟨Z963,Z1746,(R u50 Z2548 50),Z963⟩⟩,⟨⟨(R u65 Z411 65),(R u96 Z1194 96),(R u71 Z2000 71),(R Z2855 u120 120)⟩,⟨Z625,(R u96 Z1406 96),Z2264,Z3388⟩,⟨(R u65 Z826 65),Z1572,(R u107 Z2415 107),Z4049⟩,⟨Z1001,Z1799,Z2633,Z1001⟩⟩,⟨⟨Z460,(R u121 Z1255 121),Z2048,Z3096⟩,⟨(R u70 Z667 70),Z1430,(R (R Z2300 u61 61) u173 173),Z3505⟩,⟨Z872,(R u96 Z1638 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4107⟩,⟨Z1048,Z1846,Z2713,Z1048⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u70 Z1103 70),(R Z1902 u69 69),(R (R (R Z2800 u114 114) u120 120) u126 126)⟩,⟨(R u107 Z519 107),Z1333,(R (R Z2164 u105 105) u122 122),(R Z3261 u125 125)⟩,⟨(R u71 Z721 71),(R (R Z1505 u32 32) u62 62),(R Z2353 u62 62),Z3661⟩,⟨Z929,(R u50 Z1705 50),(R u57 (R u50 Z2497 50) 57),(R (R Z4165 u62 62) u126 126)⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1150 71),Z1958,Z2821⟩,⟨Z579,Z1379,(R u107 Z2252 107),Z3352⟩,⟨(R u96 Z777 96),Z1553,Z2386,Z4018⟩,⟨(R (R Z976 u52 52) u148 148),(R (R Z1772 u3 3) u43 43),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R (R Z976 u52 52) u148 148)⟩⟩,⟨⟨Z425,(R u57 Z1220 57),Z2005,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨Z633,Z1410,Z2268,Z3424⟩,⟨(R u65 Z834 65),Z1578,(R u107 Z2420 107),Z4058⟩,⟨Z1013,Z1828,(R Z2644 u123 123),Z1013⟩⟩,⟨⟨(R Z469 u66 66),(R u121 Z1261 121),(R u57 Z2070 57),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z674 70),(R (R Z1450 u61 61) u157 157),Z2306,Z3524⟩,⟨(R (R Z894 u66 66) u114 114),(R u1 Z1649 1),Z2467,Z4117⟩,⟨Z1057,Z1850,(R (R Z2725 u61 61) u181 181),Z1057⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u7 Z1118 7),(R u6 Z1924 6),(R u56 Z2807 56)⟩,⟨(R (R Z551 u44 44) u140 140),(R (R Z1346 u59 59) u155 155),(R (R Z2168 u105 105) u122 122),(R u96 Z3300 96)⟩,⟨(R u71 Z729 71),Z1512,Z2360,Z3670⟩,⟨Z937,Z1720,(R u57 Z2505 57),Z937⟩⟩,⟨⟨(R u1 Z373 1),(R u71 Z1156 71),(R u7 Z1973 7),Z2844⟩,⟨Z599,Z1389,(R u107 Z2256 107),Z3375⟩,⟨(R u1 Z795 1),(R u96 Z1563 96),Z2398,Z4034⟩,⟨Z981,(R u107 Z1777 107),(R (R (R Z2615 u52 52) u59 59) u179 179),Z981⟩⟩,⟨⟨Z437,(R u57 Z1229 57),(R u56 Z2019 56),(R u57 Z2926 57)⟩,⟨(R u6 Z644 6),(R u96 Z1414 96),Z2277,Z3443⟩,⟨Z845,(R u96 Z1617 96),(R u107 Z2425 107),Z4071⟩,⟨Z1032,Z1833,Z2682,Z1032⟩⟩,⟨⟨Z480,(R (R Z1291 u58 58) u154 154),(R u57 Z2083 57),Z3211⟩,⟨Z682,Z1460,(R (R Z2325 u105 105) u125 125),Z3598⟩,⟨Z898,(R u65 Z1673 65),Z2475,Z4137⟩,⟨(R u6 Z1069 6),Z1869,Z2745,(R u6 Z1069 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u70 Z1089 70),Z1884,(R Z2752 u125 125)⟩,⟨(R u107 Z504 107),Z1303,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z697 7),(R Z1477 u125 125),Z2330,Z3632⟩,⟨Z916,(R Z1687 u105 105),Z2485,(R (R Z4145 u62 62) u126 126)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u7 Z1129 7),(R u70 Z1941 70),(R u56 Z2812 56)⟩,⟨Z556,(R Z1371 u123 123),(R u107 (R Z2218 u105 105) 107),Z3319⟩,⟨Z746,Z1534,(R Z2378 u126 126),Z3756⟩,⟨(R Z950 u67 67),(R (R Z1743 u66 66) u114 114),(R u121 Z2532 121),(R Z950 u67 67)⟩⟩,⟨⟨(R u65 Z402 65),(R (R Z1184 u8 8) u32 32),(R u71 Z1994 71),Z2850⟩,⟨Z618,Z1403,Z2261,Z3384⟩,⟨(R Z814 u145 145),(R u96 Z1569 96),Z2412,(R (R Z4046 u62 62) u126 126)⟩,⟨Z993,(R u107 Z1786 107),Z2626,Z993⟩⟩,⟨⟨Z454,(R u121 Z1249 121),(R Z2033 u8 8),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u6 Z653 6),(R u96 Z1420 96),Z2289,Z3472⟩,⟨(R u50 Z860 50),(R u96 Z1635 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4085⟩,⟨Z1041,Z1841,(R (R Z2696 u114 114) u120 120),Z1041⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u70 Z1097 70),Z1892,(R u50 Z2760 50)⟩,⟨Z512,(R Z1320 u122 122),Z2154,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z714 71),Z1481,Z2336,Z3644⟩,⟨Z925,(R u50 Z1699 50),(R u57 (R u50 Z2490 50) 57),Z4159⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u71 Z1144 71),(R u70 Z1950 70),Z2817⟩,⟨Z576,Z1375,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3325⟩,⟨(R u96 Z771 96),Z1549,Z2382,Z3868⟩,⟨(R Z972 u148 148),Z1752,(R u50 Z2551 50),(R Z972 u148 148)⟩⟩,⟨⟨(R Z417 u105 105),(R u96 Z1200 96),(R u71 Z2002 71),(R Z2856 u120 120)⟩,⟨(R Z627 u69 69),(R u96 Z1407 96),Z2265,Z3390⟩,⟨(R u65 Z828 65),Z1573,Z2416,Z4052⟩,⟨Z1002,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2639,Z1002⟩⟩,⟨⟨Z463,(R u121 Z1257 121),(R (R Z2060 u72 72) u120 120),Z3097⟩,⟨(R u70 Z668 70),Z1431,(R (R Z2301 u61 61) u173 173),Z3517⟩,⟨Z873,(R u96 Z1639 96),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4111 u62 62) u126 126)⟩,⟨(R Z1051 u69 69),Z1847,(R (R Z2721 u61 61) u181 181),(R Z1051 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1105,(R u6 Z1912 6),(R (R (R Z2801 u114 114) u120 120) u126 126)⟩,⟨(R Z521 u67 67),Z1339,(R Z2165 u105 105),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z723 71),(R u96 Z1508 96),Z2356,Z3663⟩,⟨Z931,(R u50 Z1707 50),(R u57 Z2499 57),Z4166⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1152 71),(R u7 Z1962 7),Z2823⟩,⟨Z580,Z1383,(R u107 Z2253 107),Z3353⟩,⟨(R u96 Z781 96),(R Z1555 u32 32),Z2390,Z4024⟩,⟨(R (R Z977 u52 52) u148 148),Z1773,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨Z431,(R u57 Z1223 57),Z2011,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨(R u6 Z635 6),Z1411,Z2269,Z3425⟩,⟨(R u65 Z835 65),Z1579,(R u107 Z2421 107),(R (R Z4061 u62 62) u126 126)⟩,⟨(R Z1025 u5 5),Z1829,(R Z2645 u123 123),(R Z1025 u5 5)⟩⟩,⟨⟨(R Z472 u66 66),Z1263,(R u57 Z2072 57),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u70 Z676 70),(R (R Z1451 u61 61) u157 157),Z2311,Z3545⟩,⟨(R (R Z895 u66 66) u114 114),(R u1 Z1650 1),Z2469,(R (R Z4121 u62 62) u126 126)⟩,⟨(R u6 Z1060 6),Z1851,(R (R Z2726 u61 61) u181 181),(R u6 Z1060 6)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u7 Z1120 7),(R u6 Z1925 6),(R u56 Z2808 56)⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1348 u59 59) u155 155),(R u107 Z2201 107),(R u96 Z3309 96)⟩,⟨(R u71 Z730 71),Z1513,Z2362,Z3691⟩,⟨Z939,Z1721,(R u121 Z2525 121),Z939⟩⟩,⟨⟨(R u1 Z379 1),Z1158,(R u7 Z1976 7),Z2845⟩,⟨(R Z601 u5 5),Z1390,(R u107 Z2257 107),Z3376⟩,⟨(R u1 Z798 1),(R u96 Z1564 96),(R Z2404 u43 43),Z4037⟩,⟨Z984,Z1778,(R (R (R Z2616 u52 52) u59 59) u179 179),Z984⟩⟩,⟨⟨Z440,(R u57 Z1231 57),Z2022,(R u57 Z2927 57)⟩,⟨(R u6 Z647 6),Z1415,Z2280,Z3445⟩,⟨(R u50 Z849 50),(R u96 Z1620 96),(R u107 Z2427 107),Z4072⟩,⟨Z1034,Z1834,Z2683,Z1034⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R (R Z1292 u58 58) u154 154),(R Z2086 u43 43),Z3231⟩,⟨Z686,Z1462,(R Z2326 u125 125),Z3602⟩,⟨Z900,(R u65 Z1676 65),Z2477,(R (R Z4138 u62 62) u126 126)⟩,⟨(R u6 Z1071 6),(R Z1874 u5 5),(R Z2747 u125 125),(R u6 Z1071 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u70 Z1091 70),Z1886,Z2753⟩,⟨Z506,(R Z1317 u122 122),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3245⟩,⟨(R u7 Z701 7),(R Z1478 u125 125),Z2331,Z3635⟩,⟨(R Z919 u3 3),Z1693,Z2486,Z4153⟩⟩,⟨⟨(R u70 Z277 70),(R u7 Z1130 7),(R u70 Z1944 70),(R u56 Z2813 56)⟩,⟨Z558,(R Z1372 u123 123),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3320⟩,⟨Z752,Z1545,(R Z2379 u126 126),Z3823⟩,⟨Z951,(R (R Z1744 u66 66) u114 114),(R Z2537 u114 114),Z951⟩⟩,⟨⟨(R u65 Z405 65),Z1190,(R u71 Z1997 71),(R Z2853 u120 120)⟩,⟨Z619,Z1404,Z2262,Z3385⟩,⟨(R u65 Z821 65),(R u96 Z1570 96),(R u107 Z2413 107),Z4047⟩,⟨Z995,(R u107 Z1789 107),Z2627,Z995⟩⟩,⟨⟨Z457,(R u121 Z1251 121),Z2038,Z3052⟩,⟨(R u70 Z661 70),Z1421,(R (R Z2297 u61 61) u173 173),Z3491⟩,⟨(R u50 Z863 50),(R u96 Z1636 96),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4088 u62 62) u126 126)⟩,⟨Z1043,Z1842,(R (R Z2699 u114 114) u120 120),Z1043⟩⟩⟩,⟨⟨⟨Z161,(R u70 Z1100 70),Z1895,(R u56 (R u50 Z2765 50) 56)⟩,⟨(R u107 Z513 107),(R Z1321 u122 122),Z2156,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z717 71),Z1486,Z2340,Z3645⟩,⟨Z926,(R u50 Z1701 50),(R u57 (R u50 Z2493 50) 57),(R (R Z4160 u62 62) u126 126)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u71 Z1146 71),(R u70 Z1951 70),Z2818⟩,⟨Z577,Z1377,(R u107 Z2250 107),Z3328⟩,⟨Z772,Z1550,Z2384,Z4016⟩,⟨(R (R Z973 u52 52) u148 148),Z1758,(R u50 Z2560 50),(R (R Z973 u52 52) u148 148)⟩⟩,⟨⟨Z421,(R (R Z1212 u72 72) u120 120),(R u71 Z2003 71),(R Z2857 u120 120)⟩,⟨(R Z628 u69 69),(R u96 Z1408 96),Z2266,Z3413⟩,⟨(R u65 Z830 65),Z1575,Z2418,Z4054⟩,⟨Z1003,(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2641 u123 123),Z1003⟩⟩,⟨⟨Z466,(R u121 Z1258 121),(R (R Z2061 u72 72) u120 120),Z3098⟩,⟨(R u70 Z670 70),Z1439,(R (R Z2302 u61 61) u173 173),Z3519⟩,⟨Z876,(R u1 Z1644 1),Z2463,Z4114⟩,⟨(R Z1053 u69 69),Z1848,(R (R Z2722 u61 61) u181 181),(R Z1053 u69 69)⟩⟩⟩,⟨⟨⟨Z187,(R u7 Z1113 7),(R u6 Z1915 6),(R (R (R Z2805 u114 114) u120 120) u126 126)⟩,⟨Z527,(R (R Z1344 u59 59) u155 155),(R (R Z2166 u105 105) u122 122),Z3296⟩,⟨(R u71 Z726 71),(R u96 Z1509 96),Z2357,Z3665⟩,⟨Z933,(R u50 Z1710 50),(R u57 Z2502 57),(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1153 71),(R u7 Z1967 7),Z2824⟩,⟨Z590,Z1384,(R u107 Z2254 107),Z3372⟩,⟨(R u96 Z784 96),(R u96 Z1561 96),Z2392,(R (R Z4030 u62 62) u126 126)⟩,⟨Z978,(R u107 Z1774 107),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z978⟩⟩,⟨⟨Z433,(R u57 Z1225 57),Z2013,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u6 Z638 6),(R u96 Z1412 96),Z2275,Z3427⟩,⟨(R u65 Z837 65),Z1586,Z2422,Z4062⟩,⟨(R Z1027 u5 5),Z1831,(R Z2646 u123 123),(R Z1027 u5 5)⟩⟩,⟨⟨Z474,Z1269,(R u57 Z2074 57),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u70 Z677 70),(R (R Z1453 u61 61) u157 157),Z2317,Z3546⟩,⟨(R (R Z896 u66 66) u114 114),(R u1 Z1655 1),Z2471,Z4122⟩,⟨(R u6 Z1063 6),Z1852,Z2729,(R u6 Z1063 6)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u7 Z1124 7),(R u70 Z1935 70),(R u56 Z2809 56)⟩,⟨(R (R Z553 u44 44) u140 140),Z1356,(R u107 Z2203 107),(R (R Z3311 u120 120) u126 126)⟩,⟨(R u71 Z732 71),(R u96 Z1518 96),Z2366,Z3703⟩,⟨Z942,Z1724,(R u121 Z2528 121),Z942⟩⟩,⟨⟨(R u1 Z383 1),Z1163,(R u7 Z1978 7),Z2846⟩,⟨(R Z602 u5 5),Z1391,(R u107 Z2258 107),Z3378⟩,⟨(R u1 Z800 1),(R u96 Z1565 96),(R u107 Z2409 107),Z4039⟩,⟨Z987,(R u107 Z1780 107),(R (R (R Z2618 u52 52) u59 59) u179 179),Z987⟩⟩,⟨⟨(R Z443 u2 2),(R u57 Z1232 57),(R u56 Z2023 56),(R u57 Z2928 57)⟩,⟨(R u6 Z648 6),Z1417,Z2281,Z3446⟩,⟨(R u50 Z854 50),(R u96 Z1622 96),Z2432,(R (R Z4075 u62 62) u126 126)⟩,⟨Z1035,Z1835,Z2693,Z1035⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R (R Z1293 u58 58) u154 154),Z2117,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z691 7),Z1466,(R (R Z2327 u105 105) u125 125),Z3603⟩,⟨Z907,(R u65 Z1679 65),Z2482,Z4139⟩,⟨(R u6 Z1073 6),(R Z1875 u5 5),(R Z2748 u125 125),(R u6 Z1073 6)⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
    exact refute (finish_target 6 217 checked1 prog2 ready2)
