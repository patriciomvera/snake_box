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
private def s2475392 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 810740302977712260) (lf 98966247473176) (lf 810740302977712260) (lf 810740302977712260)) (lf 12685107357) (lf 123709890928797)) (node (node (lf 1433735) (lf 3375413) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 128657491050586) (lf 102816082649251) (lf 102816082649251)) (lf 15235342531) (lf 15772442787)) (node (node (lf 100615985488019) (lf 3506533) (lf 100615985488019) (lf 100615985488019)) (lf 132503030833321) (lf 6241755205) (lf 68726792478765)) (node (node (lf 1302559) (lf 15704563818) (lf 1302559) (lf 1302559)) (lf 31339772813337) (lf 1531274456545656852) (lf 1657386792662171696))) (node (node (node (lf 172037) (lf 3244303) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 119858042454056) (lf 127004935774371) (lf 127004935774371)) (lf 34638576148511) (lf 15101321435)) (node (node (lf 5570207763) (lf 3391803) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 131957099724906) (lf 7315234853) (lf 7315234853)) (lf 1468216364241534982) (lf 13208364209366475784230)) (node (node (lf 84122774184073) (lf 3457393) (lf 84122774184073) (lf 84122774184073)) (lf 12148170915) (lf 5436465223) (lf 1135039063399415980)) (node (node (lf 12819095707) (lf 12214919222) (lf 12819095707) (lf 12819095707)) (lf 12416622745) (lf 52233044189259) (lf 1085497268139327664))) (node (node (node (lf 9739988966106397196292) (lf 3490073) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26940786647049) (lf 16644472884) (lf 26940786647049) (lf 26940786647049)) (lf 17114325151) (lf 9371954918371161129118)) (node (node (lf 46731190509587) (lf 3342663) (lf 46731190509587) (lf 46731190509587)) (lf 3288719399) (lf 114362498449544) (lf 16175145129)) (node (node (lf 10404368998033204142098) (lf 3473789) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464596172608782372) (lf 14966972615) (lf 61030076833839)) (node (node (lf 15100813465) (lf 16912539772) (lf 15100813465) (lf 15100813465)) (lf 11584834534455804051498) (lf 999920078253801626) (lf 208915598770236))) (node (node (node (lf 1417373) (lf 3227943) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 126456320278586) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 104466222612640) (lf 1013431976714698912)) (node (node (lf 117110136348821) (lf 3359067) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 129207314784459) (lf 131407411962027)) (node (node (lf 4093911069) (lf 11274616837) (lf 4093911069) (lf 4093911069)) (lf 31339772698647) (lf 16175079633) (lf 131407411994831)) (node (node (lf 12013887651) (lf 14630920282) (lf 12013887651) (lf 12013887651)) (lf 855787295844221082) (lf 68725987057741) (lf 140203773386943)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 119856968712216) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021045) (lf 139103053717661)) (node (node (lf 1695919) (lf 3506485) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 139652607492186) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412128323) (lf 6644342821)) (node (node (lf 6715326495144419672198) (lf 3424615) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1466419) (lf 13758980293) (lf 68727060930637)) (node (node (lf 6375612447) (lf 2031749) (lf 6375612447) (lf 6375612447)) (lf 1405154423310975000) (lf 14765695124) (lf 132507192107241))) (node (node (node (lf 1220741) (lf 3424531) (lf 1220741) (lf 1220741)) (node (lf 100617059360931) (lf 131952670539816) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672815) (lf 15101321423)) (node (node (lf 82814444134824463330082835) (lf 3277117) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611234469) (lf 16644964464) (lf 11611234469) (lf 11611234469)) (lf 15503843527) (lf 1071984270166999206)) (node (node (lf 828746454143238280) (lf 3424627) (lf 828746454143238280) (lf 828746454143238280)) (lf 12282388627) (lf 6375989323) (lf 1957999)) (node (node (lf 14966841503) (lf 14630469639) (lf 14966841503) (lf 14966841503)) (lf 136901614280857) (lf 52232909905995) (lf 203416228479026))) (node (node (node (lf 237585) (lf 3277083) (lf 237585) (lf 237585)) (node (lf 10920724715757726105608) (lf 116560447045686) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200551866543) (lf 53332689952801)) (node (node (lf 46732801155093) (lf 3293515) (lf 46732801155093) (lf 46732801155093)) (lf 4228243499) (lf 127557309071496) (lf 61030211084331)) (node (node (lf 120407060603027) (lf 3383707) (lf 120407060603027) (lf 120407060603027)) (lf 11363464596172608667668) (lf 1712209) (lf 69826438291503)) (node (node (lf 2885984291) (lf 10201735192) (lf 2885984291) (lf 2885984291)) (lf 11584834533905444192282) (lf 53332555817045) (lf 16980476124))) (node (node (node (lf 253969) (lf 3424553) (lf 253969) (lf 253969)) (node (lf 32438613270563) (lf 138550948364346) (lf 32438613270563) (lf 32438613270563)) (lf 1597507) (lf 843875)) (node (node (lf 7822230220957885309060) (lf 3277149) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1450033) (lf 129207314768067) (lf 1071986469458690218)) (node (node (lf 85837127663781805736280084) (lf 12214255621) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11437260579666835947542) (lf 5704933395) (lf 140203773452495)) (node (node (lf 29139809902627) (lf 15436226662) (lf 29139809902627) (lf 29139809902627)) (lf 1548349) (lf 105180088500219139439820828) (lf 140203706269886)))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 131951596797976) (lf 56628003266595) (lf 56628003266595)) (lf 12685058205) (lf 9298167940976408625308)) (node (node (lf 401425) (lf 3424567) (lf 401425) (lf 401425)) (node (lf 3288703019) (lf 16644833376) (lf 3288703019) (lf 3288703019)) (lf 11953868503918561476612) (lf 195719646969892)) (node (node (lf 31338296188951) (lf 3391851) (lf 31338296188951) (lf 31338296188951)) (lf 3557187603) (lf 14832771277) (lf 139104396091627)) (node (node (lf 4228112407) (lf 1187975) (lf 4228112407) (lf 4228112407)) (lf 136901614297269) (lf 14966907031) (lf 132507191877809))) (node (node (node (lf 188423) (lf 3277077) (lf 188423) (lf 188423)) (node (lf 6715398561535624495238) (lf 100067638165556) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12819325111) (lf 140202833862815)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 17047683198) (lf 12685025453) (lf 12685025453)) (lf 15503843527) (lf 136905372803303)) (node (node (lf 32437673631771) (lf 3252619) (lf 32437673631771) (lf 32437673631771)) (lf 1482805) (lf 7449862223) (lf 62129856929839)) (node (node (lf 53328528793625) (lf 15436144742) (lf 53328528793625) (lf 53328528793625)) (lf 1531963) (lf 12765561280206010400794) (lf 16712007864))) (node (node (node (lf 630813) (lf 3211553) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 128655075131446) (lf 92919941079177) (lf 92919941079177)) (lf 9371806279240076607646) (lf 12986944728738600452128)) (node (node (lf 99516071190675) (lf 3244369) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 58829979639883) (lf 13355938164705535475754)) (node (node (lf 120409073901723) (lf 3506559) (lf 120409073901723) (lf 120409073901723)) (lf 103916265447573) (lf 12396716465226540220432) (lf 132507192090831)) (node (node (lf 6644129827) (lf 12080783412) (lf 6644129827) (lf 6644129827)) (lf 103916399648939) (lf 51133398294605) (lf 139104060407996))) (node (node (node (lf 385055) (lf 3195179) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 126458065109076) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033746499) (lf 7181492323)) (node (node (lf 30238650327059) (lf 3440993) (lf 30238650327059) (lf 30238650327059)) (lf 11216124826914795126800) (lf 1679437) (lf 1941613)) (node (node (lf 14832345243) (lf 14228168788) (lf 14832345243) (lf 14832345243)) (lf 105015642742935) (lf 51132995625029) (lf 8855513644349823500462)) (node (node (lf 3020234789) (lf 16107315312) (lf 3020234789) (lf 3020234789)) (lf 68723570860077) (lf 123709890977949) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 3293453) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 98967321215016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100905971885) (lf 69825498701903)) (node (node (lf 1450129) (lf 3211577) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 131956831289446) (lf 3288703013) (lf 3288703013)) (lf 14295867589) (lf 1612349146651181126)) (node (node (lf 10330428896601853558792) (lf 3309935) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3959840803) (lf 15906611405) (lf 139104127639725)) (node (node (lf 10805829783) (lf 11275395112) (lf 10805829783) (lf 10805829783)) (lf 101717107875993) (lf 1622166) (lf 1085498367919587504))) (node (node (node (lf 1237127) (lf 3277079) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 123157382692916) (lf 1384489) (lf 1384489)) (lf 12819292335) (lf 140202699612367)) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (lf 15906349229) (lf 15638077637) (lf 136904835915945)) (node (node (lf 50031738724379) (lf 3375485) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834789) (lf 16040730831) (lf 69826572574799)) (node (node (lf 10805829785) (lf 16107233392) (lf 10805829785) (lf 10805829785)) (lf 33539064487963) (lf 121510733373595) (lf 16712007864))) (node (node (node (lf 1417361) (lf 3457315) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 139650191573046) (lf 128105521225897) (lf 128105521225897)) (lf 12685090977) (lf 123710025113761)) (node (node (lf 117110136283283) (lf 3424597) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 120410416455883) (lf 131407546245291)) (node (node (lf 1286173) (lf 1089553) (lf 1286173) (lf 1286173)) (lf 828761849185206420) (lf 132506252353743) (lf 132507192058031)) (node (node (lf 15235063971) (lf 12483436602) (lf 15235063971) (lf 15235063971)) (lf 105015911276699) (lf 68725718605853) (lf 210015244632126))) (node (node (node (lf 1302673) (lf 3457325) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 138552693194836) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 15772475619)) (node (node (lf 10268893331) (lf 3375461) (lf 10268893331) (lf 10268893331)) (lf 11879702697) (lf 7315497035) (lf 8389501035)) (node (node (lf 12684861589) (lf 15033475168) (lf 12684861589) (lf 12684861589)) (lf 855785096552431766) (lf 1531274456545771588) (lf 1974385)) (node (node (lf 99517145063587) (lf 16912621692) (lf 99517145063587) (lf 99517145063587)) (lf 11658617006051033448476) (lf 139103053766861) (lf 3293443))))) (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 100065759117336) (lf 810742502000967812) (lf 810742502000967812)) (lf 16980091067) (lf 139103322218701)) (node (node (lf 1695879) (lf 3391797) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 131956025983066) (lf 129204361715875) (lf 129204361715875)) (lf 15235375299) (lf 1053968771877191842)) (node (node (lf 10671546515) (lf 3539301) (lf 10671546515) (lf 10671546515)) (lf 16174686381) (lf 7315497029) (lf 8389533805)) (node (node (lf 2214846491) (lf 16107044869) (lf 2214846491) (lf 2214846491)) (lf 31339772715033) (lf 121510330671253) (lf 13577312605488510795824))) (node (node (node (lf 303109) (lf 3260687) (lf 303109) (lf 303109)) (node (lf 100617059377319) (lf 123156577386536) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705591) (lf 123710025195727)) (node (node (lf 1812127763) (lf 3440955) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 16644915306) (lf 7315365933) (lf 7315365933)) (lf 1630403) (lf 128108608643239)) (node (node (lf 101715094462613) (lf 3482023) (lf 101715094462613) (lf 101715094462613)) (lf 12148170899) (lf 6376005711) (lf 1080994218401956012)) (node (node (lf 14966579355) (lf 12482723847) (lf 14966579355) (lf 14966579355)) (lf 16711622837) (lf 52233044189211) (lf 811091))) (node (node (node (lf 9740061023700435124228) (lf 3162395) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31338833158153) (lf 138550545711156) (lf 31338833158153) (lf 31338833158153)) (lf 105015911309487) (lf 1843297)) (node (node (lf 46732801122323) (lf 3162443) (lf 46732801122323) (lf 46732801122323)) (lf 4228259887) (lf 1044949476048404616) (lf 16712016041)) (node (node (lf 102815008792731) (lf 3506557) (lf 102815008792731) (lf 102815008792731)) (lf 11363464596172608782356) (lf 16040714439) (lf 69826438324303)) (node (node (lf 8264866511433774596240) (lf 17046683655) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11584834534455804051482) (lf 120960977551514) (lf 208915598639164))) (node (node (node (lf 1679517) (lf 3309863) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 128655343566906) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 104466222547104) (lf 123709957996704)) (node (node (lf 6641530511650192507012) (lf 3391835) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 120410416439491) (lf 131407411765419)) (node (node (lf 4093878293) (lf 11275378728) (lf 4093878293) (lf 4093878293)) (lf 34638307680295) (lf 8855446076609906966672) (lf 131407411994799)) (node (node (lf 15235113123) (lf 15033171985) (lf 15235113123) (lf 15235113123)) (lf 855787295844155546) (lf 68725987057693) (lf 17114710238)))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 123155503644696) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021037) (lf 8265136760400524181660)) (node (node (lf 927837191354318982) (lf 3522869) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 126458870415456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5167947843) (lf 7315431461)) (node (node (lf 1253401) (lf 3457383) (lf 1253401) (lf 1253401)) (lf 3691421747) (lf 14832738507) (lf 68727060930605)) (node (node (lf 2080595991) (lf 16912449541) (lf 2080595991) (lf 2080595991)) (lf 12416639157) (lf 14295793812) (lf 132507192107217))) (node (node (node (lf 1351813) (lf 3522835) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 16644374568) (lf 127005338427555) (lf 127005338427555)) (lf 69823216672799) (lf 17114603743)) (node (node (lf 10134659219) (lf 3277119) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 138554572243056) (lf 12684992683) (lf 12684992683)) (lf 1892551) (lf 1044962122311188646)) (node (node (lf 828750302635278472) (lf 3473779) (lf 828750302635278472) (lf 828750302635278472)) (lf 12550824099) (lf 7449731147) (lf 62129856929895)) (node (node (lf 8191210140627843104918) (lf 14630838362) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416524441) (lf 12765570287955625001034) (lf 1859763))) (node (node (node (lf 368657) (lf 3490077) (lf 368657) (lf 368657)) (node (lf 10920724719606218129416) (lf 119858981978166) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200551866527) (lf 1585320401457348688)) (node (node (lf 46732801187861) (lf 3342667) (lf 46732801187861) (lf 46732801187861)) (lf 7449468971) (lf 1663051) (lf 59930565173291)) (node (node (lf 120409073885339) (lf 3408255) (lf 120409073885339) (lf 120409073885339)) (lf 101716973740181) (lf 62128917192783) (lf 110620845065368920025317422)) (node (node (lf 3422855203) (lf 11274616849) (lf 3422855203) (lf 3422855203)) (lf 105016045559987) (lf 53332555817037) (lf 16980476092))) (node (node (node (lf 385041) (lf 3457321) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 139650460008506) (lf 58827831877675) (lf 58827831877675)) (lf 4765294659) (lf 876643)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (lf 62125695688745) (lf 981897982156300482) (lf 1071986469458493610)) (node (node (lf 10805813403) (lf 12214902838) (lf 10805813403) (lf 10805813403)) (lf 11437233557518980268054) (lf 6107586627) (lf 140203773452463)) (node (node (lf 2751766563) (lf 15704342545) (lf 2751766563) (lf 2751766563)) (lf 33539064504365) (lf 123709890978005) (lf 140203706269886)))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 16644243480) (lf 56628540137507) (lf 56628540137507)) (lf 16980091061) (lf 1826911)) (node (node (lf 663569) (lf 3473719) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 138553498501216) (lf 3020251173) (lf 3020251173)) (lf 13758931139) (lf 1603340847549022244)) (node (node (lf 31338296188949) (lf 3441003) (lf 31338296188949) (lf 31338296188949)) (lf 3959873587) (lf 15906513101) (lf 132507057873101)) (node (node (lf 6375596055) (lf 10200743943) (lf 6375596055) (lf 6375596055)) (lf 12416639145) (lf 1818822) (lf 132507057856689))) (node (node (node (lf 319495) (lf 3162391) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 102266661453876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819325103) (lf 14967070927)) (node (node (lf 12013723795) (lf 3178821) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 139654889193596) (lf 15906250925) (lf 15906250925)) (lf 15637995717) (lf 16175145191)) (node (node (lf 50029859676187) (lf 3449251) (lf 50029859676187) (lf 50029859676187)) (lf 33538930286643) (lf 14027448523) (lf 69826572574823)) (node (node (lf 53328528777241) (lf 15704342535) (lf 53328528777241) (lf 53328528777241)) (lf 34638710399019) (lf 12765570287405265141786) (lf 2039992))) (node (node (node (lf 630829) (lf 3244321) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 131953610063926) (lf 128104447402149) (lf 128104447402149)) (lf 12819341497) (lf 1585320401457250336)) (node (node (lf 117108257235091) (lf 3342673) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 58829979607107) (lf 13355938164155175485482)) (node (node (lf 120409073868947) (lf 3539327) (lf 120409073868947) (lf 120409073868947)) (lf 103915996881045) (lf 14027448525) (lf 132507192090799)) (node (node (lf 87650737709102135901454371) (lf 12214255633) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399648923) (lf 68725718605909) (lf 2089087))) (node (node (node (lf 647199) (lf 3244331) (lf 647199) (lf 647199)) (node (lf 10994736874783114616866) (lf 128657088397396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570617411) (lf 6913024067)) (node (node (lf 10256524826167014998022) (lf 3473761) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11216124826914660876304) (lf 5436448843) (lf 7584194667)) (node (node (lf 10805813397) (lf 14630469637) (lf 10805813397) (lf 10805813397)) (lf 855785096552530086) (lf 51132995624981) (lf 9372026984762365821102)) (node (node (lf 3557105701) (lf 2031633) (lf 3557105701) (lf 3557105701)) (lf 68723570860061) (lf 121510733455565) (lf 3195139)))) (node (node (node (node (lf 873787397950718084) (lf 3326221) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 100066832859176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100905971869) (lf 69825498701855)) (node (node (lf 1712273) (lf 3227961) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 16644882534) (lf 4094042157) (lf 4094042157)) (lf 954875284410613892) (lf 1612349146651181094)) (node (node (lf 10330428900450345598984) (lf 3375473) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3959840787) (lf 8707854109071898132676) (lf 139104396091597)) (node (node (lf 12819112095) (lf 12080021511) (lf 12819112095) (lf 12819112095)) (lf 136901614297257) (lf 14899789974) (lf 8892402629997261095088))) (node (node (node (lf 1368199) (lf 3375385) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 126455917625396) (lf 26940786663461) (lf 26940786663461)) (lf 12819292319) (lf 140202699612319)) (node (node (lf 29138736029715) (lf 3162439) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488486564) (lf 15637979273) (lf 15638257833)) (node (node (lf 50031738740763) (lf 3391869) (lf 50031738740763) (lf 50031738740763)) (lf 33538661834773) (lf 13893198023) (lf 69826572574767)) (node (node (lf 15100813471) (lf 2031623) (lf 15100813471) (lf 15100813471)) (lf 34638576115755) (lf 122610245001371) (lf 2072701))) (node (node (node (lf 1679505) (lf 3522851) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 116560715481146) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12685025441) (lf 123709890896033)) (node (node (lf 99516339658901) (lf 3473749) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 129206509478091) (lf 130307900334251)) (node (node (lf 1946378261) (lf 1187973) (lf 1946378261) (lf 1946378261)) (lf 846776247694688404) (lf 15101206733) (lf 140203907735759)) (node (node (lf 11476983971) (lf 14227767313) (lf 11476983971) (lf 11476983971)) (lf 105015911211163) (lf 53332555767885) (lf 210015244501054))) (node (node (node (lf 1433745) (lf 3178801) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 139652204838996) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 15504007363)) (node (node (lf 100615985504407) (lf 3391845) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849705) (lf 5436448837) (lf 7315742797)) (node (node (lf 14832345237) (lf 15435874309) (lf 14832345237) (lf 14832345237)) (lf 855784546461073558) (lf 1531274456545771540) (lf 62129856946225)) (node (node (lf 99517413499043) (lf 17046683665) (lf 99517413499043) (lf 99517413499043)) (lf 11658900734477227884572) (lf 139103053766813) (lf 3326211))))) (node (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (lf 103916399665325) (lf 139103322218653)) (node (node (lf 1433759) (lf 3424565) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 16644784218) (lf 129205167055019) (lf 129205167055019)) (lf 1017924579749298371) (lf 7315677253)) (node (node (lf 12282159251) (lf 3359079) (lf 12282159251) (lf 12282159251)) (lf 16174686377) (lf 7315628109) (lf 7584194637)) (node (node (lf 2214846487) (lf 16107217008) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 14765695172) (lf 1657386792661942320))) (node (node (node (lf 565253) (lf 3293455) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 126455112319016) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705583) (lf 140202833862875)) (node (node (lf 3422773267) (lf 3522875) (lf 3422773267) (lf 3422773267)) (node (lf 90673421238059478307651620) (lf 138554169589866) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15503777987) (lf 131407143526567)) (node (node (lf 101715631349911) (lf 3359091) (lf 101715631349911) (lf 101715631349911)) (lf 12550856883) (lf 7449747535) (lf 1135037413930401964)) (node (node (lf 12819095703) (lf 14227767303) (lf 12819095703) (lf 12819095703)) (lf 101716973658265) (lf 51133398278219) (lf 811059))) (node (node (node (lf 11342651529) (lf 3195163) (lf 11342651529) (lf 11342651529)) (node (lf 10920724719606218145828) (lf 139650057355316) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 105015911309471) (lf 53332690051153)) (node (node (lf 29139004497941) (lf 3195211) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 127556637982856) (lf 1117024664621465768)) (node (node (lf 120407194837147) (lf 3539325) (lf 120407194837147) (lf 120407194837147)) (lf 11363446580124630417428) (lf 16040845519) (lf 69826438324271)) (node (node (lf 1335331) (lf 17046757502) (lf 1335331) (lf 1335331)) (lf 11584834534455803985946) (lf 122060489179290) (lf 1711436585126035516))) (node (node (node (lf 1679533) (lf 3375401) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 131953878499386) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 104465954111648) (lf 123709823778976)) (node (node (lf 7822122132367603810436) (lf 3440987) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 129206509461699) (lf 129207851638955)) (node (node (lf 6241361941) (lf 12080021509) (lf 6241361941) (lf 6241361941)) (lf 34638307581975) (lf 6107603027) (lf 140203773485263)) (node (node (lf 8338730055520019054755) (lf 15033573472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 846779546229620890) (lf 68725718556749) (lf 17114710206)))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 126454038577176) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021021) (lf 9298167940976811278492)) (node (node (lf 139273) (lf 3359031) (lf 139273) (lf 139273)) (node (lf 1053944578930204834) (lf 128657893703776) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5704818755) (lf 195720318304324)) (node (node (lf 18143619768341) (lf 3539303) (lf 18143619768341) (lf 18143619768341)) (lf 3959857203) (lf 15906480331) (lf 8389501005)) (node (node (lf 4228112411) (lf 16912523388) (lf 4228112411) (lf 4228112411)) (lf 101717107974313) (lf 120960574849172) (lf 132507192107185))) (node (node (node (lf 1613957) (lf 3195157) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 138549740404776) (lf 127005875298467) (lf 127005875298467)) (lf 11732412989545260630046) (lf 15101321375)) (node (node (lf 10403094675) (lf 3309887) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 139654083887216) (lf 15906218155) (lf 15906218155)) (lf 13893165251) (lf 1071984270166769830)) (node (node (lf 828750302635262088) (lf 3506547) (lf 828750302635262088) (lf 828750302635262088)) (lf 12550824083) (lf 6375989319) (lf 69826572574827)) (node (node (lf 1318945) (lf 15033171975) (lf 1318945) (lf 1318945)) (lf 16711622825) (lf 12765570287955625000986) (lf 1851570))) (node (node (node (lf 630801) (lf 3522845) (lf 630801) (lf 630801)) (node (lf 97318121824421) (lf 123157516910646) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833775) (lf 12986944728738600452128)) (node (node (lf 83418980732527781374738436) (lf 3178833) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243495) (lf 58829979623499) (lf 61030076801067)) (node (node (lf 102815008776339) (lf 3441023) (lf 102815008776339) (lf 102815008776339)) (lf 103915996995733) (lf 62128917192781) (lf 132507192090855)) (node (node (lf 2886000675) (lf 11275477032) (lf 2886000675) (lf 2886000675)) (lf 105016045559979) (lf 68725987057755) (lf 16980345020))) (node (node (node (lf 647185) (lf 3522857) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 119860995244116) (lf 58827831894059) (lf 58827831894059)) (lf 5033730115) (lf 811075)) (node (node (lf 30238247673875) (lf 3375457) (lf 30238247673875) (lf 30238247673875)) (lf 62125695672361) (lf 1053955576194228418) (lf 1062978719843958954)) (node (node (lf 10537361557) (lf 12483338298) (lf 10537361557) (lf 10537361557)) (lf 11437260579116744491030) (lf 6107586579) (lf 9372026984762366017742)) (node (node (lf 3557072931) (lf 15704662122) (lf 3557072931) (lf 3557072931)) (lf 33539064504349) (lf 123709890977997) (lf 140203706269886)))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 138548666662936) (lf 56628540203047) (lf 56628540203047)) (lf 16980091053) (lf 69825498701915)) (node (node (lf 1187977) (lf 3522871) (lf 1187977) (lf 1187977)) (node (lf 4094009387) (lf 139653010145376) (lf 4094009387) (lf 4094009387)) (lf 14295802051) (lf 195720318058532)) (node (node (lf 10330320810210796666888) (lf 3457387) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3691405347) (lf 14832738501) (lf 132507057873069)) (node (node (lf 6375858207) (lf 10201653272) (lf 6375858207) (lf 6375858207)) (lf 12416639129) (lf 14899789974) (lf 132507057660081))) (node (node (node (lf 581639) (lf 3211543) (lf 581639) (lf 581639)) (node (lf 8486322024707362447494) (lf 116560312827956) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12819325087) (lf 17114587355)) (node (node (lf 12013756563) (lf 3195205) (lf 12013756563) (lf 12013756563)) (lf 12684992677) (lf 15638077639) (lf 132506789404841)) (node (node (lf 32437539397651) (lf 3187075) (lf 32437539397651) (lf 32437539397651)) (lf 31339638579237) (lf 14027448519) (lf 62129856897103)) (node (node (lf 10625473221738958618640) (lf 15704580202) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 34638710399003) (lf 122610379350219) (lf 16712007864))) (node (node (node (lf 9887797121271134814212) (lf 3277089) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160359) (lf 16644489270) (lf 128105521160359) (lf 128105521160359)) (lf 12819308705) (lf 1585320401323032608)) (node (node (lf 99516339626131) (lf 3375445) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 12175256455500821782594) (lf 131407546245347)) (node (node (lf 837756402579759250) (lf 1089543) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571364) (lf 15101206735) (lf 140203907735783)) (node (node (lf 11208532131) (lf 12215001142) (lf 11208532131) (lf 11208532131)) (lf 103916399583387) (lf 51133398294557) (lf 69826438225983))) (node (node (node (lf 647215) (lf 3260715) (lf 647215) (lf 647215)) (node (lf 10994736881380318609451) (lf 131955623329876) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5570650179) (lf 6913024035)) (node (node (lf 10256632915856606773254) (lf 3490145) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11879702701) (lf 5167996997) (lf 68727060930667)) (node (node (lf 12684894365) (lf 14630821978) (lf 12684894365) (lf 12684894365)) (lf 855785096552530070) (lf 46734814781461) (lf 9372026984762097385646)) (node (node (lf 3557138469) (lf 2031761) (lf 3557138469) (lf 3557138469)) (lf 68723570810925) (lf 139103053766869) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 102265856147496) (lf 96218610196643) (lf 96218610196643)) (lf 9298010295745849426076) (lf 69825364451407)) (node (node (lf 1204243) (lf 3277113) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 138553901154406) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 1612345298024710182)) (node (node (lf 10330428900450345582600) (lf 3408241) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12282405043) (lf 1695823) (lf 139104396091565)) (node (node (lf 14966595743) (lf 12080701492) (lf 14966595743) (lf 14966595743)) (lf 136901614297241) (lf 14899789974) (lf 1085498367919390896))) (node (node (node (lf 1630343) (lf 3408153) (lf 1630343) (lf 1630343)) (node (lf 31338833174537) (lf 128654940913716) (lf 31338833174537) (lf 31338833174537)) (lf 17114325175) (lf 17114587343)) (node (node (lf 46730922074131) (lf 3211591) (lf 46730922074131) (lf 46730922074131)) (lf 1433647) (lf 15638077577) (lf 16712081641)) (node (node (lf 50031738707987) (lf 3416479) (lf 50031738707987) (lf 50031738707987)) (lf 29140480991253) (lf 14966972619) (lf 69826438324327)) (node (node (lf 10805813401) (lf 2031751) (lf 10805813401) (lf 10805813401)) (lf 34638576115739) (lf 122060556427466) (lf 68726792364093))) (node (node (node (lf 1417349) (lf 3162407) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123428) (lf 119859250413626) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 855787295642878112) (lf 123709958095056)) (node (node (lf 117108525703317) (lf 3490133) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 120410282221763) (lf 130307900137643)) (node (node (lf 4093878299) (lf 10200743941) (lf 4093878299) (lf 4093878299)) (lf 846777897163456660) (lf 16174948557) (lf 140203907735727)) (node (node (lf 12013854883) (lf 14228267092) (lf 12013854883) (lf 12013854883)) (lf 102816351084699) (lf 68725987057749) (lf 1720444884026638398))) (node (node (node (lf 1695889) (lf 3211569) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 123159932829786) (lf 129204227498147) (lf 129204227498147)) (lf 15235326147) (lf 15504007331)) (node (node (lf 10671562903) (lf 3424613) (lf 10671562903) (lf 10671562903)) (lf 16174686383) (lf 6241787981) (lf 7315742765)) (node (node (lf 14832607389) (lf 15436128358) (lf 14832607389) (lf 14832607389)) (lf 1515577) (lf 1531270608053633044) (lf 62129856716849)) (node (node (lf 99517413531813) (lf 17046839422) (lf 99517413531813) (lf 99517413531813)) (lf 12685107381) (lf 123709890928845) (lf 3350935))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 116558433779736) (lf 30239321546787) (lf 30239321546787)) (lf 103916399665309) (lf 139103053717709)) (node (node (lf 1695903) (lf 3473717) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 138553095848026) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 7315677221)) (node (node (lf 12282224791) (lf 3408231) (lf 12282224791) (lf 12282224791)) (lf 8855234388183685070992) (lf 14027432139) (lf 7584194605)) (node (node (lf 4228128799) (lf 2031621) (lf 4228128799) (lf 4228128799)) (lf 1405154423445192728) (lf 120960574849172) (lf 1657386792527724592))) (node (node (node (lf 1122437) (lf 3326223) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 128654135607336) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705567) (lf 123710025195679)) (node (node (lf 5570256915) (lf 3178813) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 139653681234026) (lf 11879686315) (lf 11879686315)) (lf 1695943) (lf 1071984270166999238)) (node (node (lf 828750302635278484) (lf 3391859) (lf 828750302635278484) (lf 828750302635278484)) (lf 12282388643) (lf 5302214727) (lf 1135039063399170220)) (node (node (lf 14966579351) (lf 14228185172) (lf 14966579351) (lf 14966579351)) (lf 136901614280873) (lf 51133398278171) (lf 679987))) (node (node (node (lf 6198790635083801870468) (lf 3244315) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920688686960707141640) (lf 102266795671606) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 140200551866551) (lf 53332690051105)) (node (node (lf 46731190542357) (lf 3244363) (lf 46731190542357) (lf 46731190542357)) (lf 3154468903) (lf 127557309087880) (lf 1925227)) (node (node (lf 102814874558611) (lf 3359103) (lf 102814874558611) (lf 102814874558611)) (lf 11363464594523139899412) (lf 8781650092566125297862) (lf 69826438291535)) (node (node (lf 2617548835) (lf 10200743953) (lf 2617548835) (lf 2617548835)) (lf 11584825526706189451290) (lf 1810525) (lf 139104127525053))) (node (node (node (lf 918828892453732484) (lf 3408169) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 16644522042) (lf 1400875) (lf 1400875)) (lf 103366442483872) (lf 1859683)) (node (node (lf 7822230220957683957892) (lf 3490139) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8781505959783715651750) (lf 129207314800843) (lf 1071986469458690250)) (node (node (lf 6241624093) (lf 12080685108) (lf 6241624093) (lf 6241624093)) (lf 11437260579666835947558) (lf 5704933443) (lf 140203773485231)) (node (node (lf 1351717) (lf 15435874321) (lf 1351717) (lf 1351717)) (lf 855786745484361882) (lf 68725718556701) (lf 17114579134)))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 128653061865496) (lf 56628540153895) (lf 56628540153895)) (lf 12685058221) (lf 9298154428528259072156)) (node (node (lf 270353) (lf 3408183) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (lf 5704884293) (lf 195720318304292)) (node (node (lf 13745439023113) (lf 3359083) (lf 13745439023113) (lf 13745439023113)) (lf 3557187619) (lf 14027432133) (lf 8389500973)) (node (node (lf 6375596059) (lf 17046741118) (lf 6375596059) (lf 6375596059)) (lf 101717107974297) (lf 120960574849172) (lf 132507192074417))) (node (node (node (lf 73735) (lf 3227925) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 139649252048936) (lf 127005875364007) (lf 127005875364007)) (lf 11732696719070832476190) (lf 140202833862863)) (node (node (lf 12013707411) (lf 3350935) (lf 12013707411) (lf 12013707411)) (node (lf 11879686309) (lf 16913465468) (lf 11879686309) (lf 11879686309)) (lf 15503777987) (lf 1071983720075411622)) (node (node (lf 1269787) (lf 3539315) (lf 1269787) (lf 1269787)) (lf 6863008549520194945170) (lf 7449731143) (lf 62129856929871)) (node (node (lf 53328528793629) (lf 15435874311) (lf 53328528793629) (lf 53328528793629)) (lf 16711622809) (lf 12765570287955624935450) (lf 2040040))) (node (node (node (lf 368669) (lf 3178785) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 126456051843126) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833759) (lf 1585320401457348640)) (node (node (lf 86321931657363) (lf 3211601) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 58829174300739) (lf 13355938164705535475786)) (node (node (lf 120407194820755) (lf 3473791) (lf 120407194820755) (lf 120407194820755)) (lf 99517816152213) (lf 12396644407632502292496) (lf 140203907735787)) (node (node (lf 3422871587) (lf 12080021521) (lf 3422871587) (lf 3422871587)) (lf 105016045559963) (lf 53332555816989) (lf 139104060407996))) (node (node (node (lf 253959) (lf 3162411) (lf 253959) (lf 253959)) (node (lf 58827831861283) (lf 123159530176596) (lf 58827831861283) (lf 58827831861283)) (lf 5570601027) (lf 811043)) (node (node (lf 30238650343447) (lf 3408225) (lf 30238650343447) (lf 30238650343447)) (lf 11215841098488869093392) (lf 1053962173398221003) (lf 1071985919098699946)) (node (node (lf 12684861595) (lf 14227767301) (lf 12684861595) (lf 12684861595)) (lf 105015642841239) (lf 1744981) (lf 9372026984762366017710)) (node (node (lf 29140078370853) (lf 16107044881) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 139103322218715) (lf 3162371)))) (node (node (node (node (lf 1597587) (lf 3260685) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 139648178307096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 16980091037) (lf 53332690034719)) (node (node (lf 1319057) (lf 3178809) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 128658296356966) (lf 7315234859) (lf 7315234859)) (lf 117111747289283) (lf 1892455)) (node (node (lf 10330428900450345598996) (lf 3285391) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3691405331) (lf 15906480325) (lf 139104127639757)) (node (node (lf 10805829787) (lf 11274616839) (lf 10805829787) (lf 10805829787)) (lf 16711622839) (lf 1818774) (lf 1085498367919587536))) (node (node (node (lf 1122439) (lf 3227927) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 119858847760436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 17114325179) (lf 14967070879)) (node (node (lf 801725406134829203) (lf 3227973) (lf 801725406134829203) (lf 801725406134829203)) (lf 15906218149) (lf 15637995657) (lf 16712016103)) (node (node (lf 50029725442067) (lf 3219847) (lf 50029725442067) (lf 50029725442067)) (lf 31339638579221) (lf 14966989007) (lf 62129856897071)) (node (node (lf 10625756950164884652048) (lf 16107044871) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 33539064487979) (lf 122610379350171) (lf 16712007864))) (node (node (node (lf 1286289) (lf 3424547) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 138550679928886) (lf 128105521160357) (lf 128105521160357)) (lf 12685090993) (lf 123710025212065)) (node (node (lf 117108525670547) (lf 3391829) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 12175328513094859710530) (lf 131407546245323)) (node (node (lf 981871590655615122) (lf 1106053) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163571348) (lf 16174948559) (lf 132507192058063)) (node (node (lf 11476967587) (lf 12482723857) (lf 11476967587) (lf 11476967587)) (lf 105015911276715) (lf 68725718605901) (lf 210015244632158))) (node (node (node (lf 9961593105864873607174) (lf 3309867) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 16644735060) (lf 102816082665643) (lf 102816082665643)) (lf 6644392003) (lf 7181459523)) (node (node (lf 87421443301523) (lf 3514795) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849709) (lf 6241755211) (lf 62129722712109)) (node (node (lf 14832378013) (lf 15033171973) (lf 14832378013) (lf 14832378013)) (lf 828762948696850582) (lf 51132995510293) (lf 9372022478413690945710)) (node (node (lf 95119098552483) (lf 16912449553) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810909) (lf 121510733455517) (lf 3227907)))) (node (node (node (node (lf 73733) (lf 3211535) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 116559507521576) (lf 100616656707747) (lf 100616656707747)) (lf 1564735) (lf 69825364451359)) (node (node (lf 1812111379) (lf 3359035) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 139653412798566) (lf 4094009381) (lf 4094009381)) (lf 56630151012419) (lf 1612349146650951718)) (node (node (lf 88520954929301) (lf 3441009) (lf 88520954929301) (lf 88520954929301)) (lf 12550840499) (lf 5436465227) (lf 1135039063399416012)) (node (node (lf 10671579287) (lf 12214255623) (lf 10671579287) (lf 10671579287)) (lf 12416622761) (lf 1794139) (lf 1085498367650955440))) (node (node (node (lf 1122313) (lf 3424537) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 131953475846196) (lf 31339370061861) (lf 31339370061861)) (lf 17114325167) (lf 17114587295)) (node (node (lf 29139004465171) (lf 3227975) (lf 29139004465171) (lf 29139004465171)) (lf 3288719403) (lf 127557309087940) (lf 136905372803241)) (node (node (lf 10404224882845128286226) (lf 3441021) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638464533) (lf 16040714443) (lf 61030076833871)) (node (node (lf 15100813469) (lf 16912449543) (lf 15100813469) (lf 15100813469)) (lf 34638576050203) (lf 122060556427418) (lf 208915598770268))) (node (node (node (lf 1679493) (lf 3211559) (lf 1679493) (lf 1679493)) (node (lf 8560081976655523119240) (lf 123157785346106) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 104466222612656) (lf 123709958095008)) (node (node (lf 117110136316053) (lf 3539285) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 129206375243971) (lf 131407411962059)) (node (node (lf 6241361947) (lf 10201636888) (lf 6241361947) (lf 6241361947)) (lf 1499191) (lf 132506252353741) (lf 140203773485287)) (node (node (lf 15235080355) (lf 14630469649) (lf 15235080355) (lf 15235080355)) (lf 855787295844221098) (lf 53332555767837) (lf 1720444884026638398))) (node (node (node (lf 1302663) (lf 3309873) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 126458467762266) (lf 129205167038635) (lf 129205167038635)) (lf 13624729795) (lf 15772442819)) (node (node (lf 12282175639) (lf 3457381) (lf 12282175639) (lf 12282175639)) (lf 11879686313) (lf 7315529805) (lf 68726792478797)) (node (node (lf 8117414157133615939732) (lf 15704342533) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339772813353) (lf 12544200348022960848916) (lf 1657386792662171728)) (node (node (lf 774711505958748292) (lf 92369177608216) (lf 774711505958748292) (lf 774711505958748292)) (lf 12685107373) (lf 139103322218709) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b40aa807900cd 0xd6255ac029015a 0x89c3554ab783f2 0x2aee07f85989573) (w 0x2af623e847b0dcd 0x1efc55fc801127d 0x2b0e40f80769583 0x1dc3f98937103d)) (q (w 0x84c10a8ac5800e 0x2b262558592958f 0x2ae2565c4230fb1 0xff41f04ab98f56) (w 0x18e42de4acd863e 0x19a568c4e7159f 0x2232569c7190e2e 0x24d44084ad59292))) (q (q (w 0x1c56bc0550fde 0x19fc340801a95b3 0x19fc27486ec95b7 0x1fbe3f7800695bb) (w 0x1a6a56fc7f10186 0x1fd44094ae18e56 0x207c572c05515c7 0xae4286806695cf)) (q (w 0x6a574c6e90dde 0x2b4a575c32b065a 0x17e40334aed881a 0x1c0fa8ad695df) (w 0x2bc633c87ac95af 0x2bce3ff88830685 0x23fa57ac20f06cd 0x54c2df4af79006)))) (q (q (q (w 0x2bee05c834495f3 0x242a57ec0b90af5 0x2bfe449890b9246 0x1f8a580c3670d36) (w 0x9dc1f14b038eb6 0x2c1e1e985be960b 0x6a584c50d0f91 0xb940454b0b8cfa)) (q (w 0x2c3e4a4890e961b 0x1be43674b119272 0x1d343774b138cd6 0x19ac37986d0962b) (w 0x2c6614386ee962f 0x22ca586c5431619 0x9c258dc8c3126a 0x19b40034b1d857e))) (q (q (w 0x2c223fac7f50fe6 0x15943d44b098a16 0x2c86334868e963f 0x2204591c9491209) (w 0x83c1a2869d164b 0xd02593c30b06fe 0x21d2594c30d07de 0x12ac2cc4875922e)) (q (w 0x2cb620987ca9657 0xdda597c6b10f5d 0x119a598c31d0722 0x24c445f4b338826) (w 0x2cd625586aa917f 0x253259bc3a30f61 0xd144b24b399266 0xe5c3d94b3b8746))))) (q (q (q (q (w 0x8c0108344967b 0x227e404889e967f 0xe5c3d84b418782 0x218649888609687) (w 0x1f0a5a2c6690d21 0x18d42ce4b478b9a 0x2d2e4a489469693 0x1ed25a6caf7110d)) (q (w 0x24f446b4b4f874e 0x2d461d687b491af 0xd1446e88f71111 0x23fc49188da96a7) (w 0x1a445abc57d16ab 0x201640288dc96b3 0x19a5adc6c316a1 0x201c4454b5d882a))) (q (q (w 0x2d7e2f585be9117 0xdd25b0c30508cd 0x2d3a5b1c31d0716 0x1ffc4834b4f8d86) (w 0x2d9e47d869b16cb 0x1ed25b4c4371599 0x2b544404b6b8d86 0x2dbe49e893a96db)) (q (w 0x1f5a5b8c6070f91 0x2dce4408809128e 0x16025bac6b916a1 0x9244b04b778bba) (w 0x2dee251859896f3 0x17125bec4970b09 0x2e063198b7f89ce 0x1ea444089491249)))) (q (q (q (w 0x2e16401886a9707 0x2e1e18e839106e9 0x251c404891b0f01 0x2e2e19283749713) (w 0x1f6a5c6c30508c9 0xf825c7c809128e 0x2e3c4404b918806 0x2e4e3818b20971f)) (q (w 0x21125c8c3251721 0x50440f8845926e 0xc7c1f04b9580ee 0x1f6c29887d8972f) (w 0x1b0c10789609733 0x24d44214b9b92f6 0x2e6e5958b9a9087 0x166a5cec4990b09))) (q (q (w 0x1af43d74b9f8956 0x2e8e59c87d89743 0x19a420c8f71081 0x24f447d4ba58e3a) (w 0x2ea61d187b2974f 0x1eca5cdcb9b0f5d 0x2cee01180211676 0x220a5d5c6210b2d)) (q (w 0x1b0c5bc4883927a 0xfea5bcc023003e 0x14943eb43fb914e 0x2eb61c887b2914f) (w 0x22a5d7c49d0d31 0x220c41e4bb185c2 0x7c08e83491767 0x23b25dac0230042)))))) (q (q (q (q (q (w 0x2ee63eb8bb79696 0x1f8a5ddc4ab0d4d 0x2efe31e8bbd8ed2 0x1aa25e0cba710cd) (w 0x10c45c54bc3844e 0x19a4399869a9717 0x2f1e334869c978b 0x1ccc5e4c6690d31)) (q (w 0x2f3655f88d89797 0x2d8a5e7cabf1109 0x1c6c5d24bd1887a 0x2f5638d87a097a7) (w 0x2f5e01280231689 0x251c40488f90d21 0x2f6e5e787c297b3 0x21a25eecb4b11f1))) (q (q (w 0x1d1c3eb48699266 0x201e403886c97bf 0x1efa436c4130f99 0x2e6c4b44be18e06) (w 0x1ebc4358b3d16f2 0x200c4438b3a90d7 0x2cf44b4830b10d6 0x21ae0758ba912ca)) (q (w 0x25841c18b3d12d1 0x2cee1be87b50d86 0x21aa5bcc37d0f65 0x54c2e24b3b9676) (w 0x2f8e3d586e89737 0x209a5f2c3ef0785 0x11723fec0770ffa 0xd52413c39f060a)))) (q (q (q (w 0x2dda5f3c31f07fa 0x11725bbc0250042 0xe7c5b04be985f2 0x2e361cf8b8c96c3) (w 0x261a453c523114d 0x1c0c3e04b3b9676 0x208c48b88aa97d7 0x2fb603b842d1157)) (q (w 0x23e25f7cb2311f1 0x21ac4c34bf19292 0x2fce5a5893890d7 0x251c3ef4bf58f7e) (w 0x23e43998bf79012 0x261c5bc886a97f3 0x2fee33c86a690d7 0x236c40188ff0d21))) (q (q (w 0x2ffe1d487b297fb 0x4aa600c7570d4d 0x129c2cd4c038382 0x982603c629180b) (w 0xc1422f4c09843a 0x5dc28c8ba49817 0x303639487d6974b 0x1a9a607c6290cb9)) (q (w 0x104c1ab4c118952 0x300e1d58c029827 0x1faa60ac43d0fcd 0x1ea23f5c43f0eba) (w 0x243c49286cf0b52 0x17ec577490f9012 0x6640d2846295df 0x1f2c20a8aee982f))))) (q (q (q (q (w 0x105c3e64c198f92 0x1c6c57780671837 0x1e8260ecc190e3a 0x16402d809b0e4a) (w 0x26c33189e4983f 0x145424d4c21812e 0x1aac3ac82309847 0x309600c84af0d4e)) (q (w 0x1d643ab81070115 0x12bc61286a70b3a 0x19c3028724984f 0x12c46004c298a32) (w 0x1f9c2208b0c9803 0x181432f4c2b8fc6 0xe4c1b94c2d837e 0x1d6411586a8985f))) (q (q (w 0x2d7620b8b5c9863 0x119a059c0b30211 0xd141a3837d07d2 0x1f2c3048bd29867) (w 0x1c6c5b84c358f9a 0x126a5b8cc3516ba 0x230a61ac47b0a12 0x2d3434748c3926a)) (q (w 0x134c2668ad8986f 0x16b42d58139027a 0x23f261cc26b04de 0x30ee3468ac19582) (w 0x15ea61ec0c90685 0x1efa61fc943100a 0x1fc43f74c418df2 0x1fc65ab868c8fdf)))) (q (q (q (w 0x118a5abc0c90af5 0x1e6c4f84c43886e 0x20464088054988b 0x1a9a623c6130b7d) (w 0x10f43f24c498d76 0x313606283429897 0x1b4c36884f909a9 0x2b9e573807689f3)) (q (w 0x1a323f9c9370fe5 0x31463358c4f8de6 0x314e1b38ba31121 0x1a3262ac6f90f81) (w 0x315e33586fb091e 0x31662b3856915b1 0x1efa62dc20f0d39 0xe2c2334c5d8bba))) (q (q (w 0x318639e869a98bf 0x108c231840313b1 0x2afc47e4c63883e 0x319611d8780957f) (w 0x1e02633c31306d1 0x2afc62a423f847e 0x31ae39e869898d3 0x2024636c8f90d1d)) (q (w 0x1a0c3d64c6f928e 0x31ce27685c498e3 0x1a3a63ac66b0d1d 0x1f5a47dc7ff11f6) (w 0x1f3263bc72d18de 0x8b43554c798bde 0x31f611686ae98f7 0x31da63fc39713a9))))))) (q (q (q (q (q (q (w 0x1f5a63bc66b0de6 0x2db41b44c818e5a 0x320e394869896db 0x2643a787110f39) (w 0x120c2754c858136 0x16c37586e90b6a 0x78c3d6448380fa 0xf3414481e1190f)) (q (w 0x1f8c3e587c90906 0x120e03d80590fca 0x1302644c1f30689 0x2d12645c487093a) (w 0x323e2438c8d83e6 0x26444ad867b1615 0x5400b86829617 0x202449287a89923))) (q (q (w 0x1a6a649c30b124b 0x4aa64ac6690426 0x274264bc0ff072a 0x1adc3d74c999752) (w 0x327649989089937 0x24cc4484c9f929a 0xd9c651c94d1943 0x15fc6458698994b)) (q (w 0x202440088d51212 0x3243eb8947129a 0x26c04a839d1392 0x2d944934ca78e66) (w 0x2d9610787a90d36 0x329c4ea8ca98616 0x329e4f486690e66 0x329e65386bd13e1)))) (q (q (q (w 0x274465383ad1399 0x1ecc3d78c9b1752 0x18844f0856513ea 0x27f44ee86130b8e) (w 0x32ae107869a994f 0x32b636189cd0cd2 0x1eba657c0c90689 0x200448489f5195a)) (q (w 0x32c639987d7129a 0x25425586b7098d 0x32d64f48cb38136 0x1a32658c9f51962) (w 0x184c6584cb78de2 0x2ebc2634cb193fa 0x31da65cc09b012a 0x1a6c4e686f318ca))) (q (q (w 0x246c4848cb90d86 0x251c4a688091002 0x32e639986710fae 0x1bbc3d683250511) (w 0x1ec02c80190cfe 0x20044a687d69977 0x127434c8cbd9212 0x19a465d849b0982)) (q (w 0x1dd43998cb913da 0x16c4ad8cb313d2 0x26c04a807d00f6 0x32e64fe87790c26) (w 0x27d265dc7330fad 0x16d465889d51972 0x329c02d80570c16 0x32c65d089f4994f))))) (q (q (q (q (w 0x26c04c86b10f3d 0x26c04c879e9973 0x27a465c89f4997f 0x1b8637083e69983) (w 0x329e6538cb113e1 0x329c31586350c15 0x1a6a653c05b00ae 0x7cc1078341164a)) (q (w 0x1afc1cb89cd13aa 0x274418689f506fa 0x104c33887a113b2 0x27a41f487c70806) (w 0x1f843aa846508c6 0x26c04c80970e52 0x18ac3068c8513da 0x32c631a805700b6))) (q (q (w 0x1a3c661cbf11119 0x274410781f306ce 0x27d435f83a3139a 0x3304189866b06fa) (w 0x10dc23389d513b2 0x1bc43e3841f087a 0x32c465f879d0fca 0x27b404d8099012e)) (q (w 0x15c315860d190a 0x2c82642c05b0c6a 0x32443d64cb183e6 0x3306243858a997f) (w 0x1f92662c0d906b5 0xd9c34d841f0e52 0x3302446c88d120a 0x12746414cc18172)))) (q (q (q (w 0x121c4f684c10906 0x32c434886f10de6 0x19a404d809503e6 0x23fc4408809120a) (w 0x120e64c88871006 0xf7a401c6f10f95 0x4bc2d648ff864a 0xfa418583409907)) (q (w 0x1f841cb846313aa 0x27441be8099012e 0x22345f88cb09933 0x1f2c107830b0de2) (w 0xdf41cb845313aa 0x32643f2888d8cd2 0x120c5d489d103e6 0x32cc4f487b313e2))) (q (q (w 0x120c36189cc8907 0x1a0458c44838f5e 0x1cac33886989633 0x183424189f497e3) (w 0x15c02d862b0c6a 0x17fc3204483990a 0x329c03e80790bea 0x3fc1ce812a990b)) (q (w 0x2f8264cc097012a 0x1f5a653c7ff1276 0x33263df8cc797e6 0x27d2665cbf30f85) (w 0x1dd43734ccd967a 0x33464a4891a999f 0x4224a3c77f128e 0x1e44c881230156)))))) (q (q (q (q (q (w 0x32b4591893899a7 0x27a438187330f7e 0x335635e8cb313e2 0x316a66bc7af13aa) (w 0x335c4fa4c5b8cd2 0x32144fc89fd0b8e 0x1efa241cccd0906 0x1e723ffc7ff1276)) (q (w 0x1efa642c9ed0e9e 0x335e48288091272 0x1f0a60fc099183d 0x25c2334cd987de) (w 0xe5c2324cdb8132 0x337604c8097087a 0xd0266dc3a319b5 0x121c3464bdb97b6))) (q (q (w 0x1a64645868c99bf 0x2024400890511fa 0x2543df8939127e 0x27b439586f50136) (w 0x20063338b0b13d2 0x202600b815318e5 0x171c03e805b1002 0x1bd43df48018906)) (q (w 0x23d647b88f49917 0x33863ed8ca306d1 0x193a671c4230626 0xc743d64bb7976e) (w 0x2086410807699cb 0x26404b83a31665 0x339e3798c749667 0xa22674c3230f59)))) (q (q (q (w 0x248c4904ceb95d6 0x33be4a7878519db 0x1aa2678c41f06e5 0x198c3064cf38442) (w 0x26c04b805700b6 0x2ce44944cf58906 0x1ccc59cc7a90fae 0x25c6314cf78cd2)) (q (w 0x3ac2cb4c638132 0x224467dc36919f3 0x318c3ed894d1266 0xdf41cb89d50616) (w 0x185459989d10f66 0x1cf44f64cfd93c2 0x1e7465c871113d2 0x32e604d80990e52))) (q (q (w 0x107c6318c7f08c9 0x2792631c099012e 0x33d424185ff19fa 0x33f622987ca98ff) (w 0x16402d875f0e46 0x2eb465689d499ff 0x23f44848cb113a2 0x2742656c6c3139a)) (q (w 0x1b0c4e683a3111a 0x33fc4f487af0f66 0x22363f187e70f66 0x1f8c446878919f9) (w 0x27f43f387b30f5e 0x223667a848318fe 0x27d263fc49d0b25 0x198c305488d911a))))) (q (q (q (q (w 0x25c02b805b111a 0x1f62446c4830136 0x329c4834cf5883e 0x33f63af87e2994f) (w 0x15c67fc0b502a9 0x19e44f64d0180f2 0x340e399872d13d2 0xf92682c6e507cd)) (q (w 0x1dfa683c5c50dca 0x2c46394d098e06 0x7846754d0b802e 0x1eb437386e909d2) (w 0x3436458889499d7 0x2f2a0b0c1610c9d 0x31ca66bc70319ae 0x3082240cadb0902))) (q (q (w 0x198c3084c218c86 0x26c04b805700b6 0x1b942e24d0f8906 0x276440483e70f5a) (w 0x1f8a688c41f0846 0x1eb468585c50dbe 0x34565d489f49a27 0x344e2cb80b11a25)) (q (w 0x344603e805b1a21 0x1ca44048d0719d5 0x1f644ec86f107d2 0x254c66c87bf0f86) (w 0x225449e88b11276 0x27f46888369111e 0x4241c080b11a26 0x264403e805b1392)))) (q (q (q (w 0x1ec03c805912b6 0x2744185859701d6 0x12043d6480993aa 0x1f8c3948cac8903) (w 0x22564fa84830f5e 0x1ddc66a88011889 0x24fc499889513fa 0x27b439286f90f7e)) (q (w 0x2c2c56d815513d2 0x202407c87ad0902 0x256c4c8807d00b6 0x1ec03c805900ae) (w 0x34542c9809b0132 0x33344ea84830b2e 0x171c44689f513f2 0xf64669845c8903))) (q (q (w 0x11e42e2858b07a6 0x256c4c88aeb08fe 0x165c2c98099012e 0x1172400c88d0906) (w 0x108c228836906fa 0x25c03d80790fa6 0x22444ea830b0132 0x276466c893f1266)) (q (w 0x22565bc83689013 0x107c3f349ed8616 0x224440489fd13da 0x107466c893f1266) (w 0x2744240880113b2 0x165c0758d0f1a2a 0x120c02c80570b8e 0x33344ea89f913ea)))))))) (q (q (q (q (q (q (q (w 0x27a40f98b2680af 0x342c3d686670cf2 0x42405989cd0192 0x27441d783ad1392) (w 0x1f402d8b330f66 0x27744ea80791322 0x164c24e85970bea 0x120c44689f500ae)) (q (w 0x166499883e80af 0x15e4fa8b3d00ad 0x1eb2240c93311f9 0x1ffc48e4801864a) (w 0x24cc46c47ff8efe 0x20fe0f38b209013 0x15e2446caff06cd 0xc341a0489197fa))) (q (q (w 0x23f621b87ec91b3 0x2646014802d0b19 0x27b634c8bef0d19 0xd0256dc47b09d9) (w 0x24d440e4aeb969a 0x19a43358a96903b 0x2fbe4de808a9617 0x2bae0f98aeb1961)) (q (w 0x113c5fec63f0fcd 0x32b620187cc988b 0x3336186830b148d 0x2d425d9cbb30685) (w 0xb42c54b518d7e 0x10fc3f24cd58052 0x1f92683c75d19d7 0x24b2685c75d0892)))) (q (q (q (w 0x237646e8b1f11ee 0x2c0258fc03b1761 0x249c3d44b018ce2 0x10ec07d8374924f) (w 0xd540bc80e49763 0x18140334d0f86b2 0x181c0334d118c06 0x2e8c4844d138c12)) (q (w 0x31ee33e8c7a9747 0x1f0a4a3c9471595 0x24fc47885e302c2 0x6940d4859682c3) (w 0x5bc58480669a2b 0x345e2df85bd0572 0x1c8a68cc5f50f9a 0xf0a68dc06300c2))) (q (q (w 0x1a6a68ec3130846 0xdca484c9331212 0x24d445d4d1f844e 0x1c7c03287209177) (w 0xf7c0b78ae88e3f 0x3ac1bc472187ce 0x2dbc48e4d21840a 0x34963c08d238f82)) (q (w 0x1e7a693c6690d35 0x1c0c53a4d298ac2 0x34b627284849a57 0x70a482ccd11209) (w 0x1fb2668c19702d6 0x128c2c94d2f8c6a 0x34ce30985929a63 0x1f5a69acb6b14ed))))) (q (q (q (q (w 0xa1c1ef4d378c26 0x34ee39e87d69a73 0x1cdc03b88ab085d 0x1d7c3f6442f8e6a) (w 0x34f615483de9157 0x34fe0f3820504b9 0xf7a6a0c5cd0f7d 0x80a6a1c1dd03b6)) (q (w 0x5b40734d4583ae 0x100c3e54d47815a 0x22d649b88b49a93 0x22da5fdc4ab17f5) (w 0x124440a88b79262 0x2f8c1ef4d4b80aa 0x154571887c97c7 0x17346454ae385de))) (q (q (w 0x1fce3f980069a9b 0x34d669a83ad14ed 0x45a6a7cd230efd 0x248c479436586ca) (w 0x173453648f39242 0x354637a87c09243 0x24ee49e893b17d5 0x20626a9c7a30d19)) (q (w 0xd0a40cc05511d6 0xfdc1a14d5582ca 0x19e43574d57818a 0x356e30d87da9ab3) (w 0xb3c1b34d5d8856 0x178402a4d5f85a2 0x1f043df83f707ea 0x178c1fb87c29ac3)))) (q (q (q (w 0x359631587e69ac7 0xa2a6b3c6250fcd 0x136c3734d69855a 0x207640e80769ad7) (w 0x1f2a6b6c27f07bd 0x1c540334d6f95a6 0x2e943e64d718e26 0x2ec08b4ba58f96)) (q (w 0x1c0437f80549ae7 0x207c49b88131ac2 0x1bfe6b1874300ee 0x2442380c16b08c1) (w 0x24cc4424813927a 0x221636e85c2903f 0x12fa488c0450259 0x248c48a4d618956))) (q (q (w 0x35d62738546922b 0x139c33c87610dcd 0x1e6429c87a09aef 0x35ee0de84669af3) (w 0x198a6bec7110f95 0x1ae43da4d7f8c52 0x360e25886ae9b03 0x130263cc40318f1)) (q (w 0x139c3764d858aa6 0x362627385bc9b0f 0x347a6c5c0450255 0xb461a4d8d864a) (w 0x2b6e2848ada986b 0x33426a3c0291a8d 0xac1004cd1812e 0x7fe01581fe8403)))))) (q (q (q (q (q (w 0x126a101c02b0405 0xec119449b805a 0x8de01d82368467 0x8c2074c02901d1) (w 0xec11a42318076 0x42601c8108846b 0x70a586c03d1619 0xa4458e41c3812e)) (q (w 0x11e01b8046963b 0x39a183c099060d 0xa407240e78052 0x38e01480e281cb) (w 0x2ca2b1c09b0ac5 0xb461140b38072 0x363e1d18be69847 0x10a6a2c2a91a89))) (q (q (w 0x24c2a84043803e 0x10600f80408aa3 0x12422a7c0930a9d 0xd42504491804a) (w 0x86e019821a8943 0x86210bc033042d 0xc407a42198066 0xbbe04882ee81eb)) (q (w 0x6da066c0210199 0x23c0da41b7811e 0xbce04882f2836b 0xbc258ac6791629) (w 0xc407942f18122 0x30c633e8c3081e7 0x30aa5d8c3951761 0x2d465f4c2b807a)))) (q (q (q (w 0x2e9604b8ba4997f 0x3092563c033158d 0x4c6134c258026 0x27b633489ec984f) (w 0x1a217c733085d 0x1fe400347f78fee 0x1e3fd80068ff3 0x1523fdc81700a9)) (q (w 0x206c02a4815902a 0x205e411807680ab 0x2a203bc82500ed 0x20a4054481b9056) (w 0x208e42581688153 0x74a0b4c84d02d1 0x215c0e9482590b6 0x74e42c81d29053))) (q (q (w 0x1ea2152c8790549 0x24a43d4482b9256 0x213649687a89097 0x74a3d4c92f0f51) (w 0x248c15241d39246 0x215e47b88e6854b 0x2292411c8f71045 0x22c440d48599162)) (q (w 0x5a645881689037 0x2382412c8b11049 0x24f4450485b9292 0x228649e88e290f3) (w 0x2a2452c93d124d 0x24cc41440a99266 0x212e499884a9053 0x2172419c9351065))))) (q (q (q (q (w 0x24d4437485d926a 0x20b649b882c90df 0x2312438c93710e1 0x24c440748b1926e) (w 0x20be498882e901f 0x226a41bc931106d 0x24c43fb489b9262 0x1fee48b87fa8fef)) (q (w 0x232240bc917102d 0x23ac3fc48c591d6 0x1de47580768ff3 0x152003c8af000d) (w 0xe400d4055915e 0x20e041801a8073 0x6a01bc0370035 0xf400d403b8076))) (q (q (w 0x1fe03f801a807b 0x6a040c0810035 0x266400d48af9356 0x23864d8801a9193) (w 0x6a471c9950035 0x26d400d48e7933a 0x23de4e2801a91d7 0x6a48bc9bd0035)) (q (w 0x268400d49239382 0x24a64d3801a924f 0x22a00dc9b90035 0x44045400f801e) (w 0x4e009808a8023 0x10a045c9570115 0xbc0204043805e 0x10e04680428083)))) (q (q (q (w 0x11a020c08d0081 0xac6a24047804e 0xde01380369257 0x2e42045c95b0115) (w 0x25d4457492d8862 0x23264b188c8915f 0x238a470c97d11c1 0x259c47348e392be)) (q (w 0x23ae4c088ea91cf 0x245a47bc98f11ed 0x263449149179312 0x249e4b589269247) (w 0x6a494c9711251 0x19ec612401b930a 0x24c633d8c26925f 0x23ce32888f30f0d))) (q (q (w 0x1bba499c1f11641 0x121249ac6e7055a 0x1adc3da493789d2 0xd5c15a81fe927b) (w 0x255e06c894986b2 0x1c9a4c0c1f31651 0x1aba4c6c6e7126a 0x5524cac03d0076)) (q (w 0xec1bc499980c6 0x1f024cec32f0072 0x1c0c4c089a1979e 0xc8c4ab49a787de) (w 0x125c4c64957802a 0xa9c37449ab88f6 0xdd24d8c3070566 0x5ec2c249b5820a))))))) (q (q (q (q (q (q (w 0x18342c249b98b16 0x269c52049bd9372 0x19a4e0ca2b14ce 0x170a4e2c98913ea) (w 0x74c4494b9182aa 0xd7419081fe984b 0x19ec3534c2786ae 0x364624a84c09a8b)) (q (w 0x1eb26c9c67f0f59 0x365e3408d958642 0x28bc54f8c5b14b1 0x366621187da98b7) (w 0x366e38186f91541 0x23ac6cec66b0d19 0x368637c868c9b3f 0x36745534da39616))) (q (q (w 0x369e0d181549b4b 0x29426d4c72b0d9d 0x36ae6cc8a531902 0x36966d286f9154d) (w 0x280a630c67118c1 0x16626d6ca051b32 0x1a9a6d7c03d0072 0x24d41444db18d66)) (q (w 0x22429e8db38dde 0xa1c6b886e89b6b 0x36e662a8aa29b6f 0x29545338d991561) (w 0x36f611586ae9b77 0x2a226dfc19d0385 0x29426e0ca950b9a 0x36b450b4dc38df2)))) (q (q (q (w 0x38420883569b5b 0x15342a58ae69b8b 0x1c8614387209b8f 0x372629b8541098d) (w 0x372e31e863f0025 0x373654885cd1509 0xd9a6e7c2790dd5 0x19bc5624dd18626)) (q (w 0x375640488e49ba7 0x1fbc09d884f0369 0x193c04f815b0192 0x15ec336866f0b5a) (w 0x212c45088f51baf 0x25344a589511012 0x32260648c889bb3 0x231a6edc66d1ba5))) (q (q (w 0x2d926eec4d70fee 0x123c2bc4ddf8cd2 0x1fbc40885db1bc3 0x19bc06580c307d6) (w 0x22941a288d90cda 0x378e18688d71106 0x21526f2c0071181 0x1f226f3c1b50ff6)) (q (w 0x2c2424285170a2a 0x37ae452894a9bd3 0xc9c1194ded9b32 0x37c641b88209bdf) (w 0x1f243e6841715a5 0x2c3c61c86d09be7 0xebc3d94df590b6 0x37e618688a49bef))))) (q (q (q (q (w 0x1eca6fdcd0d06cd 0x2d743e54dfd873a 0x181c700cad31bff 0x194a304cdf30c12) (w 0x1822701c093011e 0x2a9a702c96b13aa 0x381e4c789fd0c12 0x38162118e0514a1)) (q (w 0x28f2704c13d15b1 0x1ac451d4e0b8c12 0x1f5c640873d147e 0x383e35887b09c1b) (w 0x26244fa86091545 0x109c2128ae69c23 0x27a43048a969c27 0x252c3eb4e1592fa))) (q (q (w 0x19c439e8b389c2f 0x386621183689673 0x37423dcc3af0f71 0x108c1bf820f1946) (w 0x386e52b8ca39b32 0x387606485c90af5 0x28c270fc17d0c15 0x2042710cd991686)) (q (w 0x4ec5624e239186 0x3182712c56d0ad6 0x7bc1a04e27841e 0x3fc1ba41ef87d6) (w 0x15140d386409c53 0x38ae5648b2b1776 0x165a716c56b1149 0x33041a24e2f81fe)))) (q (q (q (w 0x33065d388830d22 0x1a6c107839714b1 0x1adc5568a9f0e56 0x19ac66089070d7a) (w 0xdf43d7830d03e6 0x28bc5588e070f66 0x3302703ca451566 0xc346604e3183e6)) (q (w 0x2aa2719c1f30cd6 0x38d64c489f516e2 0x31dc719837d0f66 0xc0c3ce4e3383e6) (w 0x279c4d78ae69c6f 0x326c5d08a9893cf 0x252c3eb873d1c6a 0x38ce0f98c771c66))) (q (q (w 0x241c6358ac914fd 0x1ecc24e837d1982 0x2a1433581f30b26 0xc3471986130c2a) (w 0x2a741cb8e1a9c67 0x2aac5578b2f0f66 0x185470dc1f318ee 0x38ce7038e33150e)) (q (w 0x3ac70c83971435 0x327434c849d0b32 0x1cf43eb894d1942 0x38d61be866b061a) (w 0x1ecc71a8c9b1449 0x38cc51086151456 0x18245134e339c0e 0x38cc51689cd12c6)))))) (q (q (q (q (q (w 0x1f6c1cb8e049c6b 0x1ecc1be8cc11296 0x384433481f3061a 0x38e659e8a569c0b) (w 0x38166518e05155e 0x38567088c9b1c29 0x2abc71dcc9b1539 0x2a0270ace051c2a)) (q (w 0x25d44f08a870c12 0x38cc71a8e150c2a 0x12ac51d49759c0e 0x3744075820f0b32) (w 0x28c4189842306d2 0xdf44a68ca1072e 0x18543d987af1c1a 0x38362b687f693c3))) (q (q (w 0x382c50c89e11481 0x259c4e88a43146e 0x33e24bace0712ea 0x108c1b489e18c26) (w 0x252c1cb8a4d1b32 0x2a543358cc1111e 0xdf41868a2303e6 0x381c3048a8c9c0f)) (q (w 0x2a444f289790f66 0x25d64ba8a931472 0x27fa703c6b11685 0xebc2bd8e0b8192) (w 0x14ac6e94e158f66 0x4f409d8477084a 0x16b42d587db0fae 0x235442d8b4b124a)))) (q (q (q (w 0x25844e5830d1c2a 0x287c2e48565132e 0x49a23bca210c2a 0x11dc515412781fe) (w 0x1204401868e88ef 0x326c5384803929a 0x271c4c98de29ba7 0x1ecc6e980c9075e)) (q (w 0xc341a28b3f1296 0x19a43d1894d103e 0x207c46c83e91006 0x200e5bc81f3129a) (w 0x1fba70acdf71411 0x212a719c5670ad2 0x15942e486151bae 0x29dc4c389bb150a))) (q (q (w 0x2534404830d1006 0x254447a894b1142 0x375e59e8a489007 0x2d4c5ab4e359b32) (w 0xebc6d64b538192 0x1ecc1be8b53167a 0x38f61c28b529b5b 0xd0a6d6c1f31b59)) (q (w 0x216c44585ad076a 0x3245ab88d511be 0x17242b2830d070a 0x15942e48dac876b) (w 0x36b618683b11c6a 0x12b432080850465 0xec2cc8597095e 0xdd41bc83270652))))) (q (q (q (q (w 0xed450980ff072a 0x36b453b89891b76 0x36b63ed841f0762 0x2a1471acb3d1495) (w 0x2f2a6d6cd991b5a 0x29fc5418e3f893a 0x242c64d8ba10b26 0xe140648345110e)) (q (w 0x184c1868e1503e6 0x1ccc5654e158c2a 0x29b470a8a849c83 0x200e4018dad0c2a) (w 0x262c4df830d1bb1 0x36b630a85c90aca 0x376652b8dfd1429 0x36b43ed8d99076a))) (q (q (w 0x29e45438aaf0c2a 0x15d434843b59006 0x36b61a288038f46 0x2b920f7c30d03dd) (w 0x11da70ac5df0bb6 0x285a1dac975076a 0x7cc71e84779bee 0x17242b28a2f061a)) (q (w 0x7cc6f14e4394f6 0x2a247218ab09c8b 0x282a1dac975076a 0xd140648e439bee) (w 0x391e0f98b79061a 0x39264f289791be5 0x39242e38b571c85 0x2494402866b151a)))) (q (q (q (w 0xc3472388811112 0x1cb45654e499446 0x15947248a929c97 0x25d41da8a6f14fa) (w 0x39363a686a69c93 0xed61da8e491521 0x123c09e851f1bb9 0x19ac2d685ab0c96)) (q (w 0x23d42bc866d0cde 0x2544404884b1142 0x17242b2894d1296 0x392659e8a309bbb) (w 0x25946ee8e4f9b32 0x39226eec6151336 0x28e451b8ddd0626 0xed45228a41146a))) (q (q (w 0x318c5c743b592ea 0x145c1be80670686 0x16143d980b902f2 0xae41f489910b12) (w 0x2e3e2fa858892eb 0x170c6eec0ad1b4d 0x2e3c0bc80671612 0x1f2415c89911a32)) (q (w 0x2b6a68cc5f50f9a 0x2ad46234e518a7a 0x346402d858912ea 0x17d43e687c90572) (w 0x380202dc30d0762 0x25d66f985f90bf6 0x307453a8c7714e6 0x2ad64b889dd03e6))))))))) (q (q (q (q (q (q (q (q (w 0x17ec5698c7514e5 0xfa43e587cd0de2 0x2774240881f11b2 0x1f22623c1f312e2) (w 0x37fa68bc7cd1a2e 0x117a6ffc97113ba 0x107c5248e01872e 0x29d439687d91596)) (q (w 0x2b4c5e982b314e6 0x311c4a68dff0572 0x345c57785fb0bf2 0x27744b88ab50c26) (w 0x311e1658b94956b 0x16c50f8b791569 0x27f468c8a7a80b7 0x38ea02dc3b100b6))) (q (q (w 0x28b453c8e1b1c0a 0xdfc1c28dd8956b 0xe5c70c8a569bb3 0x37fe186894d1942) (w 0x2b0c358873b1555 0x19a405d87f3153a 0x33041a2866d0cde 0x2b2c1b4888f1106)) (q (w 0xe5c50a8a570846 0x26fc18681f31bee 0x1ecc6ec898b13ee 0x165c3d980eb1bfe) (w 0x184c30d86190f5e 0x28b45598dd9156a 0x16e1da805b14f2 0x145c2e18ddd0b19)))) (q (q (q (w 0x345c20b8b5d1612 0x26441d889cd156b 0x33062fa87cd0f92 0x1a526ecc1f311b1) (w 0x7cc63b4ddd83e6 0x345c60e86131552 0x264466089f51c22 0x1bec36849918bea)) (q (w 0x1c142a6877e9983 0x2ac44c88a769bff 0x381625786ae9323 0x9cc1e3809f0281) (w 0xf0a70dc84510e2 0xea729c34302b6 0x118a72ac013001e 0x26445574e57833a))) (q (q (w 0x15fa02dc3b500b6 0x289c0618df30b8e 0x19b433586890fee 0x204440a8e331096) (w 0x307451481ed1bfe 0x258c4b089cd1396 0x25341868809132e 0xd0a4c8c94f19da)) (q (w 0x396618683ed0196 0x2f4c5138c771451 0x1f343e585fb15a6 0x39644c888d907d2) (w 0x253440f8963139a 0x25d45134c778fae 0x31de5bc8c769cb7 0x1e0451387111451))))) (q (q (q (q (w 0x3976378829104d6 0x108c423889b070d 0x39741e383c10282 0x23641a380c30192) (w 0xfac57787c903ea 0x167c63b804f051e 0x207c4b189cd061a 0x33b44a58879129a)) (q (w 0x289a44dc7d7129e 0x2bbc1e0826b1be6 0x109c63b828f07d6 0x1f5c4a588791136) (w 0x226e4b189cd061a 0x3074514872d1cb5 0x226c63bc963139a 0x1a3c72c89909137))) (q (q (w 0x1bc44a68481103e 0x1f2c38c8a270cd6 0x2bbc14785f916ba 0x273444d86131a2e) (w 0x380450d499192c6 0x26443ec8acb083e 0x17e45ae87cb0566 0x226c3098d1715de)) (q (w 0x1ba244dc9cd12c6 0x2b4c4c8c68104fa 0x14ec23f84ed1b5e 0x3f407c81550b8a) (w 0x226a72dc5970b26 0x212a44dcb7918ee 0x371a63bc5670cee 0x39763c0877f05d6)))) (q (q (q (w 0x123c7018de70c9d 0x23d44a684810d2a 0xd1406486f112a2 0x1f343e585c703e6) (w 0x207c72c830d167e 0x379e44d87d7129a 0x207c6f383e91bb1 0x376644d87d7129a)) (q (w 0x19426f3c18b06d1 0x1e8c6f14e5f8a9a 0x1f2c3788e618d1e 0x1bc0f988d907d2) (w 0x2cfc0f78dd900d2 0x25344a58481103e 0x1be44d830d0fae 0x3246eccdf712bd))) (q (q (w 0x15c1a18aef1cc7 0x1f2c3e483e9082a 0x399e2fd8c1a9ccb 0x3972734c1f31135) (w 0x2b4c55089b313d6 0x3982735c6f1183a 0x19ac735895512b2 0x253c676894b0d1e)) (q (w 0xc340f78e59167e 0x1f3402b84810bf6 0x23641f487cb0de2 0x25aa730c94d103e) (w 0x10545778e6b967a 0x280a736c7cb0f92 0x257a737c3af072e 0x2bbc738c96b1bfa)))))) (q (q (q (q (q (w 0x1f34737845f0566 0x23641a283e90192 0x20e407a4e73861a 0x38f408b88170ad2) (w 0x6b44cf89d30192 0x117c23183971cde 0x171c3e38aef0566 0x2d0a737ce6d1a2e)) (q (w 0x25ac4be8e758d6e 0x21046588e6f1cef 0x39cc443888915ee 0x318c1868e6d0de2) (w 0x1f64565841f084a 0x186c30c8e691cc2 0x1be44d806f0c26 0x17602e8e5b1421))) (q (q (w 0x22045a58d991cd9 0x1f241f4805711b2 0x2b4c4d94e618f96 0x19ac7018de312aa) (w 0x23d459f868f0f46 0x252c4a88481103e 0x1bc4733830d129a 0x25f4703896a9bc7)) (q (w 0x38046d54e07983a 0x399c5778ad30566 0x39ac3e387db083e 0x221c57b8cb11c0e) (w 0x107c6cc86f11ce6 0x226c7308de30fb6 0x1a3c35b8b0a9c03 0x37ca6d5cdab1686)))) (q (q (q (w 0x381c57b8dab1cee 0xfa446c8aeb110e 0x378c6cc8e010f9a 0x226c73086f1061a) (w 0x253440f88d89b57 0x318c3e687db07d2 0x38f26d5cdab00ae 0x3cc10387f70ace)) (q (w 0x39b41b483670146 0xb2c40b88211072 0x25544ac83c30782 0x2bbc56a889f003a) (w 0x10542e380571102 0x1f2c3e48e6507d2 0x396c5074de3861a 0x1cb42fc8aef15a6))) (q (q (w 0x2bbc2fc872900ba 0xd143d18c3680bb 0x174700c0c91c7a 0x171c3788e67183a) (w 0x37dc700895e80bb 0x17637885c700ba 0xf0c700c12f0b7d 0xfa446c8881113e)) (q (w 0xc341d8805d0f9a 0x16fc68087ac80bb 0x15c65c89f11a06 0x18643ea8de300ba) (w 0x7cc6d586130c36 0x17644d83b100de 0x15c037cdd915dd 0x32e63e587c9082a))))) (q (q (q (q (w 0x2c2a507cdf7141d 0x39c45698a511cea 0x1bc4733868f0cd6 0x275464c89c89a03) (w 0x12040f98d011933 0xe1465c87d7129a 0xacc22f4d0386fe 0x345c6d5c7c715de)) (q (w 0x2d2c3ec841f1bb2 0x32640f98d0111f2 0xdf465c8d030c26 0x1ba65cc38506fe) (w 0x1be3e587c9082a 0x1cb4680cdf71421 0x376460e8ad3141e 0x32e41c2806f1cce))) (q (q (w 0xe141bf8c991136 0x9ca02ec05d1136 0x229c325406f98ee 0x357c6f880f29137) (w 0x12242bc4c9986d2 0x123c2c044898ace 0x207456188111c2a 0x207c6d68e449973)) (q (w 0xc344a6894b0902 0x340e4f989bb130e 0x261c5d388031c89 0x9126ecc9f31376) (w 0x2952162c2c5059e 0x223c64c82cf9c5e 0x30c0648a131bb2 0x27cc4dd830d068a)))) (q (q (q (w 0x27d44c48c189933 0x32c45648a9a9bb3 0x221c57b8dd90de2 0x184c30c861b1932) (w 0x7cc68187db0fb2 0x27141598c189933 0xe54230845f037a 0xfa406484f11426)) (q (w 0x7bc46c83451022 0x26244c3830d1cb2 0x45a4e2c9f313ea 0x38f40d9856901ea) (w 0x20dc5618e151972 0x9126ecc0c91042 0xa5c6588de38436 0x4bc1e3829104d2))) (q (q (w 0xa3c1f58aef0b7e 0x21047178a131bb2 0x2bdc5c2889f100a 0x271444388811112) (w 0x186440e807710c6 0x26244c3830d0c26 0x29544f989bb13ea 0x27164e28a549be3)) (q (w 0x37cc703c66b1545 0x193c2e38573124a 0x262406580c9036a 0x1df41254e4593ea) (w 0x192c02880410aa2 0x2b0c70a8cb91bb2 0x1df640e88cd1016 0x86c3a582ed0489))))))) (q (q (q (q (q (q (w 0x2494335866f0cd2 0x1fdc13483c68e97 0x1d2c2b385690282 0x39143be804f07d6) (w 0x213c4108987061a 0x1dc48c8863103a 0x27cc4dd8ac3108a 0x201442088f5113e)) (q (w 0x221c4408889170a 0x26ec2cf881d138a 0x340c6f887d713e6 0x3074554404f83e6) (w 0x37c43eb804f0e72 0x27d44c481f31a06 0x107c2138423084a 0x244125404f9932))) (q (q (w 0x13c515474b811a 0x36ac60c404f80ba 0x27d44c486131a2e 0x2aa45e28a9a8efb) (w 0x81472a8c1d045e 0xde431b8633064e 0x262407f8e2f06ea 0x29545098c9d13ea)) (q (w 0x1cb4551480b929a 0x307460c8aa915a6 0x24664fa89891cce 0x107c3be880b0fae) (w 0x8b42588e548efb 0x27163098e2e9017 0x166454d849d1791 0x246464e80ff1656)))) (q (q (q (w 0x284c4e287db129a 0xdfc1c2877d14aa 0x13e027837d00ba 0x28aa3bec0ff1655) (w 0x30da027c05d009e 0x32455383450cd6 0x285c3788ad303e6 0x263c7338df71832)) (q (w 0x31b202ec30d13fa 0x1745584919924a 0x19ac5c1405d945e 0xe1423b4c6d868a) (w 0x28bc558805d1933 0x13e02d83b5009e 0x252c1b489e10fb5 0x37dc557405d911e))) (q (q (w 0x36ae0ed82889a07 0x348408b4dd98d52 0x118417481ad048a 0x108c52b839708be) (w 0x38542444d21883e 0x2b0c41087f71022 0x357c0768207103a 0x2cf452b836906ce)) (q (w 0x1f6c3ec861b0c32 0x262c4fb89bf1a42 0x2e141f583ed07d2 0x22045a58ad5110e) (w 0xd144448841100a 0x7cc1c280c9061a 0x262e2118e3887d7 0x38f2690c0a301e9))))) (q (q (q (q (w 0x6cc32381410ad2 0x33e408b4d5f831e 0x186456188451abe 0x1f640c782cb0c26) (w 0x262c1e183c10fb6 0x2d2c44f89f7137e 0xd0c44488411102 0xe142cf8aaf07d6)) (q (w 0x1fca1f5c0c9061a 0x2d5c4c5c5670ad2 0x7cc1f54cf99c2a 0x28b45598d03142a) (w 0x13e1da805b009e 0x1a3c481888b1c8d 0x25d43788a8d0cd6 0x25e40f98a911832))) (q (q (w 0x29ba02dca2313ca 0x2a4c4f2805b1a32 0x13e1da83b1009e 0x25d43788c751479) (w 0x16e4e889671832 0x1fd21f5c66f0435 0x1acc5dd47f58cde 0x204424487f2951b)) (q (w 0x340e06380bd0913 0x4726afc4231c91 0x1e041208649018e 0x33b402d877f1cba) (w 0x25344a7848100b2 0x28f4500872d0fb2 0x25d46fb86f1147e 0x266c4b28c19183a)))) (q (q (q (w 0x2bbc147861b139e 0x27444b386131a2e 0x28c473a8a3a8483 0x1e0411d8dd1178a) (w 0x1bc451f8a3d0e5a 0x306460e897500b6 0x327467689d112ce 0x25344a784811942)) (q (w 0x16a120c2410fb6 0x253c2408ced047e 0x28f439687d9129a 0x30744ba86f1147e) (w 0x9044e889671832 0x28e450c8a411abe 0x2ad43e6405b9486 0x16c51a85f50f92))) (q (q (w 0x29144b389d11486 0x13e1d883b5009e 0x16e40e84891585 0x16c11fc6191135) (w 0x30c4dd89f30483 0x7bc59f834303d2 0xc341f788d91cb2 0x207c4048425084e)) (q (w 0x23d449c8b4b127e 0xed62ee8cd91286 0x1274257869f1535 0xc9c194899d040a) (w 0x3fc1ba83790b3a 0x262420f86130faa 0x10740ac81b48913 0x119440e82b1109e)))))) (q (q (q (q (q (w 0x192c0d6852508c2 0x1224292c64f0fae 0x26ec4f98a551426 0x23d41da837d070a) (w 0x24e44a18c9d1696 0xec42ee8cd9127e 0x108c213841f0f76 0xed65158a91084a)) (q (w 0x12264e389930481 0x24fc427c81f1301 0x17744ceccd91137 0x1fd4401884a956b) (w 0x2b0c0f983470186 0x8fc6fb89c71326 0x109c18683ef16ee 0x207c4048481084a))) (q (q (w 0x23d449c8b4b127e 0xe142ee8cd91286 0x7d41204d5f956a 0xd0c0618b4b03da) (w 0x109c18688d91cb2 0x265c4b089cb084a 0xd1c0f6898a8483 0x225c1c380c916ae)) (q (w 0xc3411f881d1586 0x9044cb89611396 0x207c5a588f51abe 0x24fc49c89431012) (w 0x109c1f785dd19b2 0x1eda120c4250846 0x269c54788978d7a 0x20aa6afca23072e)))) (q (q (q (w 0x2de46af4df19216 0x108c1da8241149a 0x30c2bd4241809e 0x7a44c543b58ad2) (w 0x50406583470af6 0xd0c06181409abf 0x1fda70ac30d1cb2 0x165c63b80ff133e)) (q (w 0x122443a827300ba 0x7a406488471092 0x39640f783431c2a 0x207c2cf830d11b2) (w 0x186c30987d90596 0x122640483b50fb6 0x205c56188491abd 0x21d60658346908f))) (q (q (w 0x205c424814103e6 0x167c717899f13a6 0x264c4234d5f876a 0xdfc1c28d5f138e) (w 0x207c2cf830d0912 0x186c30987d90596 0x20241da87db0c32 0x15ec0e4898a8913)) (q (w 0x21240a080cb068e 0x272c4cb88171586 0x167c5bb83b50912 0x24fc40f880916de) (w 0xb2c1e1894311ea 0xfbc186889f0782 0x1f6c30c861b0fb2 0x177466c89391696))))) (q (q (q (q (w 0x227c70a83c28913 0xc3449f8939103e 0x2d065a08880908f 0x20446afc1ef052e) (w 0x33643e085e50bce 0x205c40e8849108e 0x2042423c30d07de 0xf0c2f28e151086)) (q (w 0x21e472c81ef19b2 0x25344a5881f16de 0xfbc4238b991c2b 0x30c1a34847861a) (w 0x167c5bc88469c73 0x288c4f18977135a 0x213c45148479522 0xfbc16583c11c7b))) (q (q (w 0x38543ec4e45861a 0x25dc18683ef1c8a 0x167c4238b7913c6 0xf0a423ca911446) (w 0xc341f7818f1c7a 0x38f6427894c9c2b 0x211c5bc8e150fb6 0x9042448a231522)) (q (w 0x11dc5584241809e 0x28bc55a8477870a 0x9060278241152a 0x2b0c45381b50ca5) (w 0x12264a688f110a2 0x1224423c70f15c9 0x1f0466c85e1138a 0x109c2128d6307de)))) (q (q (q (w 0x502428c42314aa 0xd0c3fd809f1092 0x378a55ac30d03de 0x504178800303e6) (w 0x2b0c4248bdf0e72 0x2b943fd885f10fa 0x261c4dd88509c2b 0x1bfc3eb48519426)) (q (w 0x2b0c43b861904e6 0x7a45728819078e 0xfbc46c81ef156a 0x358c2128427061a) (w 0x25344518cd90bc2 0xa5c70083c69c8f 0x18645618e0195ca 0x109c18683ef0c26))) (q (q (w 0x38541e34e5b884a 0x2a6c33c86e904ce 0xc345728ac317be 0x109421184270b3e) (w 0x1f5c39488a30de2 0x1bfc551870f129a 0x10942138e5b0fae 0x33642f085c71ac6)) (q (w 0x253445183ef0f82 0x167c7238887170a 0x210408c46ff9376 0x7c59d8b3f1112) (w 0xc3442886ff0042 0xf1a37fc9f3109e 0x28404f884b0d9a 0x2b0c4188e1b019a)))))))) (q (q (q (q (q (q (q (w 0x226c37f46cd902e 0x2e42c489a48dff 0xc3459f83431c8e 0x24fc66c85c707de) (w 0x38566fb895c90a3 0x184c30c8ac31c02 0x1094213830d07de 0x386e6fb8a069c03)) (q (w 0xfbc3e08d63108d 0x3854423ccd90bc2 0x10942138e010912 0xfbc3e08d631146) (w 0x24fc66c85e10b8e 0x38066fb89928913 0x34846b944898912 0x2b9414b83c70282))) (q (q (w 0x2b0c5da88491072 0xc3430c8647102e 0x20e62128423084e 0x1ce45388e0f14e9) (w 0x211c5614d7397be 0x35ca423c425084e 0x1a426b9ca49072e 0x1614243824507d6)) (q (w 0x217443f82f103e6 0x108c38788111032 0x2f7c39c8d73084a 0x171c6b18423108e) (w 0xfbc3e08cd90bc2 0x2cec08c48478fae 0x211a42ec021003e 0x1f046b1859f1072)))) (q (q (q (w 0x217466c85e107de 0x211e05c85889073 0xc401789a50232 0x2e1442084891072) (w 0x2144443888915ee 0x24fc4a68cd90b8e 0x9ca244c59f1146 0x213c24446cb8d96)) (q (w 0x20e659e89d28913 0x122637f84230912 0xca42c284790075 0xdd42cc8379064e) (w 0x284c4c4837d01fe 0x1bfe2e38a77070a 0x108c52a841f19b2 0x23d437f852490a3))) (q (q (w 0x214449c89431696 0x1094213841f0f76 0x27144f989bb06fa 0x108c52a83851426) (w 0x13c1d882410912 0xc0c11682888dff 0x1e6435486e905aa 0x1ca454d86b30cf2)) (q (w 0x2a6a428c7d717be 0xc0c3d0485d8e7a 0x20c400180cc9677 0x1f02366c8170d9a) (w 0x2de42444d73957e 0x1226120804f0dfe 0x1bfe50d8b3d1455 0x357a244c4230912))))) (q (q (q (q (w 0x2ad41e14d5f861a 0x25344a5881f10f2 0x2b945618e450fb2 0x33643e085e11abe) (w 0x186430d830d07de 0x1f6405d8c469c2b 0x2d2c1a183c30782 0x24fc49c881f113e)) (q (w 0x186c18683ef1c2a 0x2f3c6ab4e478c32 0x1f6c70d8e471ac6 0x25bc2cf830d1c7a) (w 0x394a4d2c9a513b6 0x24fc49c881f113e 0x2de44d24d579ac6 0x38bc4ae49a594ee))) (q (q (w 0x15443294bb5976a 0x1cc0c182730dea 0x2ad4467887700e2 0xc341f78d568ca7) (w 0x46c02c88a2956b 0x38bc0a089930786 0x4018802f1092 0x2ad41868e150ff6)) (q (w 0xfbc3e08d5f0bc2 0x3364323861b0c26 0x3ac5d9811a9aaf 0x16242cb89c70172) (w 0x2ed46ab808d1c5e 0x184c2e3830d07de 0xf0a08dccd90c8e 0xda40a0888f10f2)))) (q (q (q (w 0x4018899f1092 0x2ad41868e150ff6 0x1f046af8cd90bc2 0x25a2000c61b07de) (w 0x191e4358b3f16da 0x162402e80b915e5 0x46c323800113a6 0x33642e3830d07de)) (q (w 0x2b9440c86528003 0xf0c1e081e91c06 0x21e447a8b3f11b2 0x25344a58951103e) (w 0x17846af80010fb6 0xc341f78cd90f82 0x26942cf889b156a 0x29544e28a128003))) (q (q (w 0x4448b411b8f66 0xd1c04f80cc8c8f 0x27cc40a882f03e6 0x178414b87b3130e) (w 0xfbc66c8d630f82 0xf0c1e08b6f061a 0x25344a5881f10f2 0xdfc1c2811b0fb6)) (q (w 0xc341f7800106fa 0x194e25985928003 0x28ac435c7af0b0a 0x26963098cd90b8e) (w 0xf043ec809f188d 0x227c5a583430786 0x269449f8939103e 0xc341f7861b0c32)))))) (q (q (q (q (q (w 0x269655a89971396 0x50462a807104e5 0x20643fd88771092 0xa4c0e4809f0bc2) (w 0xd0c66c83c30782 0x207c5b7887911b2 0x26943ed894d1296 0x272c18683ef156a)) (q (w 0x1ecc51549a592c2 0x2322579c37d138b 0x2bcc4d24b6d8022 0x13c2448001143e) (w 0x23a2000c2410b3e 0x2a42244c5e90ff6 0x17a62118a4d167a 0x23a61c28e431521))) (q (q (w 0x26961a1881f1145 0x12240af81650786 0x33643e085051abe 0x2e52579c30d07de) (w 0x56c04f8e45031e 0xf0c3ec87db1732 0x207c44f8b4b0686 0xfbc579893f1272)) (q (w 0x278c4bb89ad061a 0x451185e911d2 0x6120859f009e 0x171c18688470685) (w 0x326c6468a9e91d3 0x29ec2e38585090e 0x3364474888715ee 0x29ec5178ab107de)))) (q (q (q (w 0x4517804f1136 0x28c0a042418482 0x11dc12040a38316 0x2672000c001145e) (w 0x2fcc3ed418b8b9a 0x9062e6861519b2 0x38d20c5c18b1509 0x222c4a28cd90b9a)) (q (w 0x62e211818b1302 0x2d2c4a28e150fb5 0x277c4c088811116 0x2ad412089731352) (w 0x62e000804f0316 0xf0c3ed85a319b1 0x222c44f8b4b128a 0x29f42f489811102))) (q (q (w 0xc3402783ef0316 0x108c37f418b8002 0x288c51082410bd3 0x62e000804f0316) (w 0x282237fc5dd1241 0x248652588e99bfa 0x250c5a588f50a49 0x26ec4f98cd91272)) (q (w 0x107c1d887bb1b9a 0x408d8425084e 0xdf41bf8385009e 0x380c29249778316) (w 0x109c20f87bb0762 0x23d449c8b4b084a 0x24842e68cd91286 0x13c08d89771c02))))) (q (q (q (q (w 0xe141bf837d0002 0x37f4505411b8316 0x46c292ca4d1522 0x46e0c5838506fe) (w 0x90452588e91509 0xdfc1c2811b0a4a 0x27140c58001009e 0x267208dc18b06fa)) (q (w 0x28bc23b8a2f1b82 0x602780010236 0x46e561870d15c9 0x1ba418182fd1bb1) (w 0x28f451f86b10cf2 0x1ca43a187391476 0x23b45a587d717be 0x2b9456186190c9e))) (q (q (w 0x118422f81ad0e1a 0xfa41f883f30de2 0x25941d887c30f7e 0x107c2ee89cf1336) (w 0x28c41cb8425084e 0x37dc500418b8846 0x1fd40f586928483 0x32e424780bd1a06)) (q (w 0x11de5618ae5103a 0x14964b28ae50e1a 0x266c4e78ac30bba 0x12ac5908a3a91d3) (w 0x24860f8870f0b26 0x6cc0b48d21022d 0x23a408bc3f3018e 0x108c2ee86131242)))) (q (q (q (w 0x109c4e78821106e 0x2b0a4bbc99b084a 0x266c4e7823f0a4a 0x14962ee864f0366) (w 0x154413487331bc5 0x14c0f8870f054a 0x11941f482e90a4a 0x1f5c32581ad08c2)) (q (w 0x218446689770c9e 0x90411f8821103a 0x1644348b4b11ea 0x250c4a284811012) (w 0x62c49f89411272 0x108c2128a31072e 0x266c50c841f084e 0x2eea0c5c5dd139e))) (q (q (w 0x28f451f86790d62 0x1d243a2873b1476 0x225c51f49778e52 0x28e42ee839717c2) (w 0x25944bb811a9353 0x186430d89cf1336 0x82c02d411b9472 0xda46e880ed040e)) (q (w 0x1f644a688091942 0x26a451883130236 0x266c4b2861b0c32 0xfc43df818b139e) (w 0x9042ee87c307e6 0x16e51c8a191482 0x3c009801111cd 0x2f842a8497793a2))))))) (q (q (q (q (q (w 0x10e421d89770a3a 0x193c0d6839708c2 0x192c27f8ae5119e 0x26b64b289cf0bba) (w 0x4341038e330af5 0x28c418983691ba2 0x192c27f8811135a 0x202465088f50c9e)) (q (w 0x16c3ed894d12a2 0xfa41f883f30482 0x266c4b287c30f7e 0x29040c585dd139e) (w 0x17202dca391432 0x38bc086ca310626 0x28ec7078a3e935b 0x27161cb87490e76))) (q (q (w 0x273c4cd896508ee 0x186c2ee8a190236 0x248408b84779472 0xd7c4e28821106e) (w 0x17744e7899b1432 0x43451c861b0c26 0x2e6430989ad1402 0x1645a587d90fb6)) (q (w 0x25145b784811012 0x62c02d893f1272 0x290202dca391482 0xfcc08d410d8482) (w 0x45e3e187bf07e2 0xe0c51889a91481 0x46e50c805b021a 0x454121823d1051)))) (q (q (q (w 0x1e9c4c583bf1a42 0x6cc2bd81690f46 0x248447483f3018e 0xe0c2ee89650c26) (w 0x2b0c02c88090902 0x273c2128821106e 0xa920c5c99b084e 0x15ec174898b04d2)) (q (w 0x44c0f8870f08ca 0x149432783f1035a 0x109c2128ac30316 0x273c4cd8965083e) (w 0x8fc404848106fa 0x1c0c347418b8bba 0x1e8c4c581eb0aa2 0x31c0d9857b0caa))) (q (q (w 0x207423b88cd00a2 0x186c4e289211586 0x62c3ec87db0c26 0x120440488f5047e) (w 0x24fc4a08943128a 0x273c4cd89650236 0xe0c5188a390bba 0x290450c805b021a)) (q (w 0x252c5b789a88237 0x4341c18a310236 0x16e50c805b1482 0xef42958ddb1095) (w 0x216c2d685ab027a 0x1f02086c93f1272 0x62e1f8811b8e1e 0x8fc1f884ff15cd))))) (q (q (q (q (w 0x109c3e187bf0c96 0x290211ec7db084a 0x2b2c72442438002 0x2f7c51d4117822e) (w 0x2b9451f8ac30d62 0x109c212870d17c2 0xfcc08b87db1c42 0x25943e187bf07e2)) (q (w 0x386208bc9cf1336 0xe5c51882698626 0x165c3d980eb06fa 0x1c3c49942a58c26) (w 0x32841528e4e88ef 0x21aa08bc117127e 0x45c72785c70c26 0x291402d8a350486))) (q (q (w 0x28fa02dc001009e 0x83c51d8b2f17c2 0xe5c51884231ba2 0x45e5b787b306fa) (w 0xa9621384251585 0xf02292c7471929 0x14ae1f887c1052e 0x19dc3a184cf0d9d)) (q (w 0x1fbc56187bd04e6 0x81c10583c30792 0x374407780ed0146 0x21bc120838306d2) (w 0x14ac57288111086 0x2cf451883130846 0x204c08b85e10bc6 0x252c6508b6f10f2)))) (w 0x167c121805b129a 0x266c4b28a391432 0x40278a45139e 0xb7))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9371954894728304484405),(3,15089733908562725355524),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,1080970574069645424),(27,106663500726409),(28,873787398286360708),(29,873790147803627652),(30,896322989347455108),(32,17716936713),(33,17717067785),(35,92369178460297),(39,9371954894728305016891),(42,15089778950057228369924),(43,1810577),(44,3449113),(45,9371954916169587425339),(46,15348263060567642005554),(55,8539632281092913090847652800978978),(59,14942214005766452543494),(63,873787398823231620),(64,873794545850138756),(65,932351786366419076),(69,113261375897733),(81,1270064574820999191),(84,127242468005662085500534803),(89,819753549076562071),(102,10182981046451145187346),(113,810733705035423890),(114,954848893111279762),(115,954862087519248530),(116,954862087519273109),(121,1252017190694215698),(122,1252030385236402194),(132,819742003801809042),(134,34803245558262102119436304247691260422625706426372),(139,69292297443814417804980397134779416617),(141,208915598377005),(147,828762947488784532),(176,1891580569482674205),(180,130869614444426742494085140),(197,208915598368813),(218,1297054836638056472),(219,1297089471455674396),(225,1008894837821505688),(233,128451984121095870547787811),(247,11363460092572981370921),(255,94569275629730),(256,98967322140834),(257,98967590576290),(267,10846928735012546469922),(268,10847144907794660253730),(269,10847144912193109418018),(280,819750800968704162),(281,1035923583082487970),(282,1035927981531660455),(283,1035927981531652258),(286,34897589212001704645165698500718249831840373325828),(287,14094897809208430526543),(308,11437553315291949621270),(338,118479416146543790858043398),(354,10920972421984172711972),(359,136354341265462),(375,1369121227842879528),(376,1369155862660497452),(377,1369155862660481064),(387,1080961229026328744),(434,693265464647754940030610776084),(474,1531274456545533971),(501,10847144936932657971239),(509,14315231881091403317276),(535,279808000370303285935342747654),(571,1603350193733214249),(576,3449189),(577,14967087249),(580,1947341606001797778061369811271684),(584,1459212463857246274),(589,116561924366530),(592,179225630400578),(636,7343049350197241128486661276581930),(658,13208440770558865891363),(679,1513262256791076940),(680,1513271052884099148),(689,1080987069898670284),(756,756674560614948904),(772,1139539912636366980),(803,74961001748459372992938128),(809,15638184133),(869,90068995397379597028122658),(870,173205123418111601092545529812324290759693258857489891861448491014),(880,72241988714110318246510746),(895,981901275388715101),(896,855787295642722459),(911,138554573168874),(912,4827795385798881102874204188049540),(933,1333096278779002897),(958,15503646873),(980,237501088940082),(988,16712007833),(1013,140203907596463),(1015,14351864145614343290884),(1016,3984938119419493122068),(1017,14499438098204019703812),(1018,1769969080590188548),(1019,14647012050793696116740),(1020,14942159955973048942596),(1021,14794631044877875544068),(1022,15089787958356128956422),(1023,4612194985665668808784),(1024,15168135351),(1025,1603328202158407701),(1026,3514709),(1027,3547433),(1028,3449173),(1029,571988448961663563937520681092),(1031,3252489),(1032,14315015698961427202052),(1033,3416427),(1034,14610163604140780027908),(1035,14794640053176776130566),(1036,14942204997467551956996),(1037,130869245464505973024653331),(1038,14351918195407746891782),(1039,3449141),(1040,14610172612439680614406),(1041,129660688624812113319378964),(1042,130869835760325128897200163),(1043,8892186430823445373088),(1045,233103042428978),(1046,3219733),(1047,3252501),(1049,3186967),(1052,16710549521),(1055,195724143591527),(1056,3514649),(1057,3186971),(1058,3219739),(1059,14765694997),(1061,231453774987314),(1062,235302065684530),(1063,15532721492456215322665),(1064,63475667433069872775139966457408634959),(1067,3514715),(1068,3547451),(1069,3383643),(1070,1117019159948812395),(1072,3252519),(1076,3449129),(1078,16980345013),(1079,3186987),(1080,3219755),(1082,93090424327064095132254237),(1084,3416379),(1089,3416373),(1090,8744815157811736830106),(1093,3547445),(1094,13245041498890372005926),(1096,3615976216347537866788),(1098,11438102756095689113622),(1099,16712081592),(1101,14056981966559451193385),(1103,3383611),(1104,3416411),(1106,229254751731762),(1107,210015244394575),(1109,1148547113099706558),(1111,981891382267494490),(1112,3219787),(1114,3219781),(1115,3252549),(1117,3187015),(1119,3252551),(1121,3187019),(1122,3318091),(1124,873790697559441448),(1131,3416405),(1132,11363464597822077575204),(1134,1535781355110703154),(1136,1035934577795940454),(1137,873787398353469464),(1139,873797294629208116),(1141,1053948976305422442),(1145,279807093454717276362448961568),(1146,3514721),(1147,1144020968852832382),(1149,229255422951460),(1150,140203706269883),(1151,855787295844262058),(1154,3023207),(1156,1896075923175522342),(1157,3481959),(1159,1022571721894742168332818669618),(1160,828755250907390100),(1162,3481963),(1163,136352462291090),(1164,486442641329111076),(1169,1135013769598091388),(1170,227055728476210),(1171,873798394140835894),(1172,954869784503271508),(1173,12080996517),(1174,139100771770522),(1175,8892375605648234561704),(1176,72846340961485181808869520),(1177,1603340847884378153),(1178,1071985919098699949),(1179,8670987648569087393987),(1181,229256563925052),(1182,16711999672),(1187,38387564232380472663433271),(1188,6789217068525479542932),(1195,959367887847751827),(1210,1139539913039020164),(1211,927840490963058740),(1216,11363757331797856657449),(1221,14499523693536048365572),(1222,76171182144862937689981130),(1224,1071986469458256035),(1226,71939609680752668994322564),(1228,923340188796805266),(1230,4612100382032457539625),(1232,169882935984188),(1234,11621719013204542504980),(1235,4612194957624632320041),(1237,623994324130717185556929355971),(1240,72544330885527005354639528),(1242,855785096552530067),(1244,14295793821),(1246,9298167939327208292548),(1248,74960263815642729077940280),(1264,778263),(1267,4665206772184756009858194104090628),(1270,495455339551440964),(1287,136904902000664),(1350,132507124949218),(1371,6789217068525546659988),(1372,8560329690579088072873),(1373,13289054361),(1374,1071986469458452675),(1375,3121509),(1376,196271215050844),(1377,14462598659850004201478),(1378,1582191371073917402547305542893572),(1379,2089281327771555914135819929124868),(1380,1892574),(1381,1720444884026351671),(1382,104466155479194),(1383,1148538865957069002),(1384,1148547112361484495),(1385,9335119983611806351492),(1386,3383607),(1387,12629004730223369785420599748915675140),(1388,1541626551262151142884897198227460),(1389,128656686538949),(1390,1062978719374139562),(1391,963143042672901591944499609604),(1392,13208377722364716924966),(1393,188181697009966716149051817988),(1394,14499483139698522718212),(1395,1582216129875072045039775274549252),(1396,589330491430522965431245996164),(1397,32644797429120939409686569),(1398,76473302905766062459060356),(1399,9335047917222749143172),(1400,15772475570),(1401,4237311744856840440399504411406688898152267780),(1402,93695551328666912121307177),(1403,3481957),(1404,999920078253678739),(1405,11363865416539444756516),(1406,1531305793096949842),(1407,2941239),(1408,272379151208766884959312298022),(1409,140203907596495),(1410,7010609527555657932954),(1411,8191345281054270775475),(1412,16980222155),(1413,15705358435),(1414,1076469725167599760),(1415,3383659),(1416,3121515),(1417,1630371791967707210),(1418,1085496718316355754),(1419,1630365194897940522),(1420,1071985917487964323),(1421,2711877),(1422,1342104578082299938),(1423,927846537807249552),(1424,195720318345252),(1425,3383655),(1426,2941237),(1427,255045269358160792482652389396),(1428,11363757331797856657444),(1429,1892502),(1430,16980476085),(1431,16712081639),(1432,1121496924677259414),(1433,139104932503697),(1434,127558852821158),(1435,16712007861),(1436,4685954936513512489010),(1437,1085497268139327661),(1438,2039991),(1439,1387139475112869893),(1440,11400367093718708535338),(1441,16712007863),(1442,195719982514212),(1443,1711436584387829820),(1444,140202431004822),(1445,3383679),(1446,2924853),(1447,16711590057),(1448,16712081577),(1449,227806659927695040259314450457),(1450,2924885),(1451,12544200348022960726041),(1452,3615944689499939045396),(1453,2039977),(1454,1139522868595523716),(1455,1013431976647631002),(1456,1085470876437389472),(1457,104465887043734),(1458,33249260510079333622497321),(1459,1607845547023810598),(1460,140200283381914),(1461,16711614633),(1462,510089935508051612032952303656),(1463,3416445),(1464,1139543211171250308),(1465,169883070218334),(1466,16711999657),(1467,1531292599292960773),(1468,2039865),(1469,1597590),(1470,120960574922947),(1471,1058467972921286810),(1472,129207314800794),(1473,169881123831858),(1474,3481897),(1475,1121500773102297238),(1476,1724940787072729136),(1477,102816686727318),(1478,1085471975949017248),(1479,139102919499924),(1480,66499000662538279307149458),(1481,1603350194404778020),(1483,855787295844245658),(1484,210015244378174),(1485,999919527357014163),(1486,14765695181),(1487,15503966358),(1488,2040049),(1489,197370860912702),(1490,1139543209493667972),(1491,3416421),(1492,2039989),(1493,15101288598),(1494,16711606453),(1495,1612398075388420194),(1496,100617260621977),(1499,1724931989905834016),(1500,194072326029406),(1501,130857454854370),(1502,140203236507855),(1503,17114652879),(1504,2924841),(1505,8781695141208057634985),(1506,1612358493171146790),(1507,196819494158374),(1508,196819964190790),(1509,1612358493171146822),(1510,3121493),(1511,3121461),(1512,140200014946454),(1513,9335137999109827461252),(1514,9335137996364538552496),(1515,23891599365),(1516,210563053944868),(1517,37782326334113491792052260),(1518,3137893),(1519,1720444883556876367),(1520,208915598811228),(1521,71939794188723605458084010),(1522,94905288805022433649508378),(1523,102816686710948),(1524,7010609525906390458528),(1525,208915598811196),(1526,193137688850243785514731831302),(1527,1117005968963780752),(1528,1612350796187099206),(1529,3137917),(1530,210564866211932),(1531,1860056472475123774),(1532,13171547287910615859262),(1533,130857656189159),(1534,17114316959),(1535,16711590041),(1536,1085495069049110735),(1537,1013402835159793800),(1538,14899863702),(1539,15101190294),(1540,70124486727690471777525896),(1541,1085471976418902185),(1542,210022760964190),(1543,123709823779023),(1544,1071984270166999247),(1545,1139511872942653588),(1546,17114579127),(1547,103365905473687),(1548,1139540462794834052),(1549,16980344989),(1550,1139543211573903492),(1551,1135039612953886865),(1552,15101313169),(1553,121510263562434),(1554,93997598262078939068661795),(1555,6936804533563573993620),(1556,71637488901824698408632452),(1557,140202632339600),(1558,139103322226845),(1559,855784546461098150),(1560,1085495069048692899),(1561,93093782084845473007697940),(1562,14228742341),(1563,169881795051556),(1564,470968576149796767899684002923542193684484),(1565,563009333626634308),(1566,93090424327065744601137177),(1567,1715922041267961876),(1568,208915598762076),(1569,1148521271623286944),(1570,17114259615),(1572,1071983720075411625),(1573,17114710199),(1574,93089501971846011145134105),(1575,1603343596932317252),(1576,195720653922372),(1577,38387453335714659312222246),(1578,208915598762044),(1579,195720251088973),(1580,1724210337328127398455371941068804),(1581,108208232837426736717086790),(1582,1711436585126076501),(1583,846777347407741088),(1584,1612358492768493606),(1585,1139547604654219327),(1586,111225344864161877822070821),(1587,11437260581316170539030),(1588,196271215042620),(1589,13208440772759500111942),(1590,32341791192950138336477204),(1591,210563725279268),(1592,1053968769662468258),(1593,70730351788226115544826010),(1594,195720318378020),(1595,1896074272699867186),(1596,139103322202299),(1597,1044962120432017571),(1598,8781690634857772146851),(1599,1818695),(1600,1720444884228071518),(1601,12765845008632473411666),(1602,77077913394040010972471402),(1603,11946778787),(1604,93090424309049696622813209),(1605,1711436585461702748),(1606,1603338096756564009),(1607,1603389776151879721),(1608,128658297348243),(1609,1860040527677153333),(1610,1612349146650828835),(1611,100616052613256),(1612,9372067455024725663785),(1613,2040039),(1614,3449191),(1615,3137895),(1616,3449143),(1617,38387195225414464721821737),(1618,14130485214428430483494),(1619,197370726719580),(1620,33249260510079333622521897),(1621,13208364209366475661353),(1622,16980345019),(1623,93090424309049696622772249),(1624,1603340847884443689),(1625,16711999633),(1626,16711295078),(1627,195728975347780),(1629,1720444884228038750),(1630,197370860912734),(1631,128658296758419),(1632,13355938164155175510058),(1633,2924855),(1634,7859159751647963676819),(1635,209465488818270),(1636,4686036005156035477596),(1637,210564866080828),(1638,102266795630643),(1639,5152326321881675633144491138433198),(1640,123156108107928),(1641,833265996756328593),(1642,1745029),(1643,4686036006804967358534),(1644,1711436584052023349),(1645,136901815607441),(1646,140204444147857),(1647,195726291075170),(1648,38386863039904300606570518),(1649,4685896365526550503446),(1650,15168102581),(1651,195720653922340),(1652,15168086163),(1653,17114710191),(1654,3481969),(1655,1724940787072499760),(1656,828762948696850495),(1657,8781695141208057520291),(1658,210019539738734),(1659,4685981958111276711986),(1660,534980374957140320869804416960873074049028),(1661,11437981158905817260082),(1662,140203505017054),(1663,837767947586076827),(1664,136905304703000),(1666,71032767638504118662086810),(1667,17114734767),(1668,1657393389933281360),(1669,140203907309743),(1670,3547447),(1671,524942193923226595085950009476),(1672,9335065932720770252932),(1673,9335047913924214259844),(1674,1564831),(1675,9335052421375286444164),(1676,1139531116543688848),(1677,131957302050973),(1678,11585127268431583174682),(1679,8523251547150365376681),(1681,202868284817468),(1682,4612194985665668546608),(1683,196819964190758),(1684,1085498367651094704),(1685,1080980467190964308),(1686,8670987641972017627331),(1687,140203706245310),(1688,1818819),(1689,1622111),(1690,14228463700),(1691,210021687222382),(1692,8670825501939333480611),(1693,1720444883825385566),(1694,7010609527555859259557),(1695,8560118009301033082917),(1696,1711436585126076507),(1697,855787295844130979),(1698,1071984270166769859),(1699,116560313409685),(1700,16980476091),(1701,207996898736464508075831853060),(1702,14020088508102268952667),(1703,4612194985665668710460),(1704,1711436585461702716),(1705,195720318181444),(1706,93090719474970923953963037),(1708,1071985919434211494),(1709,1720444883153960991),(1710,1720444883153903647),(1711,269889669128291958693260795945),(1712,127558852673732),(1713,1711436584387518493),(1714,17114603710),(1715,140202833830078),(1716,1067481766225600674),(1717,8781713157805590569165),(1718,8670825501939333480621),(1719,9335110950574028357764),(1720,8892398125842777112708),(1721,196271215050812),(1722,71939757236704607144108230),(1723,1062978720179642575),(1724,1085497268139319472),(1725,846777896827855001),(1726,139104396075196),(1727,123709018464416),(1728,136904701313193),(1729,1071983720075485350),(1730,932357836096700552),(1731,8707921672962852905130),(1732,1058467972988494031),(1733,828755250907390102),(1734,8523251548799699968169),(1735,136901748498596),(1736,959381083128357000),(1737,15772180658),(1738,15168086179),(1739,15772065955),(1740,1720444882952609847),(1741,131957099831405),(1742,195720318378052),(1743,107603031895715890569510980),(1744,1603350194002083908),(1745,13135135749246232125508),(1746,13135225823437870047300),(1747,1004404981955256466),(1748,109411956125732189210689610),(1749,837765199746654375),(1750,881506398395621404264207106084),(1751,106663500726404),(1752,1085498367583994054),(1753,71939757254709658328088738),(1754,71939757254721204609564834),(1755,4888650044971483086125671260487812),(1756,1711504213547130940),(1757,14094456522971375124574),(1758,8781690634857772081315),(1759,1008928922883293336),(1761,1053942376752324662),(1762,959367887847833757),(1763,18777313034753681551403172248500092932),(1764,127558315794568),(1765,1148540513613627536),(1766,1117015867520950365),(1767,8781713157803979694253),(1768,11437260581316170539046),(1769,136903425572948),(1770,2842965),(1771,136903425425462),(1774,1603340845535633449),(1775,4058747612061388652585),(1776,1531274456545771597),(1778,12064467880474358890500),(1779,93694038668630720082337819),(1780,1139534964297613507),(1781,210563054059570),(1782,38387010757986372278476850),(1783,8486326531056171548839),(1784,197368914526258),(1785,1139539913106129028),(1786,37726237701609613682603340368872850858710633857028),(1787,2039961),(1788,1878054926186668085),(1789,15975159621799385645094),(1790,16711606425),(1791,1657386792662081613),(1792,16710303751),(1793,193520556818449),(1794,1071983720075387046),(1795,16644915299),(1796,123875410563966681466545386598760192196612),(1797,6198790602642570936341),(1798,119989245278008415965200388),(1799,136905372786872),(1800,139104865656938),(1801,21103076649220553042591711637287256068),(1803,228706942304350),(1806,102762273745468080341295129),(1807,8265136760400524181693),(1809,12212086874558538317828),(1810,15121652085187000624538223610226065412),(1811,13208440772759499759657),(1812,855785096552530073),(1813,9371990951566763622618),(1814,1878054926790713394),(1815,14899667097),(1816,126038375449184045097173033),(1817,14351949740946371952644),(1818,136903828127798),(1819,1085498367919390893),(1820,93090424327064095132254227),(1821,138555176222822),(1823,1612398076529352807),(1824,14093884491596093153335),(1829,14093884491596361588791),(1830,8892389116999288766662),(1831,115461603062463551764914228),(1832,128657827389637),(1834,62266099929281262238433412),(1835,1004407183126167711),(1836,11363577187812761837597),(1838,4103490942438558604681512558470662736918396932),(1839,106389641527148872808898592),(1841,1121469430443188245),(1843,16980336797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475392,get4 s2475392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28e451b86151c9d 0x252c65081168483 0x17345208241129a 0x286451c805b146e) (w 0x60278001148a 0x13e18683ed1899 0x16e18683ed1aa9 0x1dfc3c2829d05dd)) (q (w 0x906441805c822f 0x90e0b680ad01c5 0x922267c22906e5 0x14ae017803303e6) (w 0x170a33bc22f0d5d 0x135c2d947bd8346 0x20de09c85ac9053 0xc9c435c6810f59))) (q (q (w 0x2486647858491d3 0x1eb241bc5cf106d 0x1ef42de49a98652 0x26b6259858a8f7b) (w 0x12824e2c61318fd 0x14d42b148bb9176 0x2ad642d88ec8a6b 0x2eea5cac8bd0941)) (q (w 0xfbc5f54bb38d6e 0x311e0498dc6976b 0xd1a626c5cd19b1 0x267263fc0210046) (w 0xd0a647c3850b8e 0xe1461e4cb9979e 0x340e5e78cd8987b 0xfbc49dc93b1295)))) (q (q (q (w 0x355628485c29a43 0x355e0f98e390fe9 0xfbc49dc93b0fb5 0xf0c05c89a49b83) (w 0xc342e385a30b12 0x1b2e0e886ca934b 0x1dfa6e3c5650af1 0x20526ecc54d0a06)) (q (w 0x23d43284ddb901e 0x9141f5868e9bc7 0xfae176870703e2 0x385633a82090d35) (w 0x2f2a70cc20f1ba1 0x1f6270dc94d193a 0x31945904cef99de 0x1f02632cbc50e06))) (q (q (w 0x133a385c3f10e16 0xfcc3e144cf864e 0x33ba71cc5e31c43 0xf1a677c73b05d6) (w 0x384c139813507da 0x1a3c247866f0fea 0x814122877b1bba 0x227c1f584ab0d5e)) (q (w 0x221c4408af7170a 0x218406481f3068a 0x208453b867910e2 0x38445518a9b054a) (w 0x1ca439687330e72 0x26ec4c38385061a 0x108c212842713e6 0xfae2438c50826b))))) (q (q (q (q (w 0x2e162ff85851c22 0x207c5c28c8914ed 0x1f5c644c94d0902 0x4d61c2830d026a) (w 0xe1409a8c890fb5 0x377209ac30d0002 0x2042644c48f0e0a 0x7bc72c834515be)) (q (w 0xfb443a4adf861a 0x15243324875861a 0xbb43838d110f0e 0x153c6774e3d851e) (w 0x118410d841f00ea 0xd1c17483e9048e 0x1fbc02080c31866 0x2044406885f119e))) (q (q (w 0xdfc43a8e3d15ca 0x19bc6448adf06fa 0x190c0f9866d0cd2 0x27d44c48987061a) (w 0x284c0e089f31376 0x2ba416989b080eb 0x2a6c33c8465082e 0x1ccc551839508c2)) (q (w 0x32046dd841f0e52 0x27d44c487db0fae 0x17bc310865e8437 0x159403a884a9363) (w 0x2e1453b89b1150a 0x1204434881f19da 0x70410d894d129e 0x41d881351426)))) (q (q (q (w 0x1d65548aaf061a 0xbc209ac6711149 0x86e12582490582 0x1f32125c72d0fb1) (w 0x2c45d54adf8bfe 0x3442619c1bb02aa 0x32266f98d6f082a 0x17bc4d88c330b7d)) (q (w 0x24743bf4c33985a 0x1cb43798ba70a92 0x17fc7088b850cba 0x19ac3798918970b) (w 0x29dc2b28c891546 0x7cc6198a85170a 0x26244fa8aaf185a 0xec403a86131552))) (q (q (w 0x162203ac30d0002 0x120c3324b858bfe 0x163a241c0970136 0xa401689710bfe) (w 0x120e2418c2099df 0x30860e0839508c1 0x1f626ddc1f30e95 0x390e2128e3d8e76)) (q (w 0x391604980910f09 0x212a723caf71055 0x2f746404e498cd6 0x3222729cc511c9f) (w 0x28aa644cdf30c0a 0x2cf4529407580ea 0x326c54c8ca31be7 0x32043998a969cb7)))))) (q (q (q (q (q (w 0x328c4b54e618fae 0x328c5284e6592fa 0x120434786f3152e 0x32247308b0b129a) (w 0x120c59e81f31cca 0x7cc6734e619936 0x3245c28a7299cf 0x7cc1bf83450172)) (q (w 0x283e59e8a51141e 0x2cf452b8ca31c75 0x1d40008e5b1cc2 0xfa456f8a749947) (w 0xc341a288d90192 0x1ecc1d78a110482 0x2cf45298423061a 0x2cf4529837f03e6))) (q (q (w 0x19742898b5c9c77 0x292c2f78c190f9a 0x23e272dc48312d6 0x19ac3798ce7121e) (w 0x396c6448a510e5a 0x243e241861312d6 0xd146448e6319dd 0x283e24181f3141e)) (q (w 0x283c4408ad519f5 0x108c3098acb0e5a 0x33ee1868b3d121e 0x120440f8ce7141d) (w 0xdfc1868cfb129a 0x243e1868b3d121e 0x23e41d98b0f162d 0x33ee2408ce6941f)))) (q (q (q (w 0x1622487c90f1c75 0x26b42c94e3b8bd6 0x26b605c80c914f2 0x108c4d682410689) (w 0x1ecc52b8a1506fa 0xc3459e87af1bee 0x328c48781f30c26 0x1612120c0750002)) (q (w 0x39221f5c5ff07d6 0x28841f58a1f0aca 0xdf41b480eb1756 0x2cf450d84230f66) (w 0x25346508481061a 0x27346448a271902 0x12e43d743eb92c6 0x163e2ff858f0cca))) (q (q (w 0x22521f5c3eb1451 0x1f644a68ca113c2 0x289c50d872d0846 0x27341868c89167a) (w 0x2014426489592c6 0x28a444a83ea921f 0x403a8241145a 0x49e1ca812680eb)) (q (w 0x90609e81390199 0x16aa1f5c3b11381 0x2faa44ac93910b6 0xea4d6c88b128a) (w 0xc9c19485990946 0x284c07f837506f2 0xdf41c2898914aa 0x24ec20f842307d6))))) (q (q (q (q (w 0x270603a83ef1552 0x2aa25f5c1c1024d 0x254c72143eb87d6 0xf0c57288591586) (w 0x1c2c2d185d70bb2 0x18741f7830d19b2 0xb3c5094ca38c3e 0x184c1f5838506fe)) (q (w 0x37ca167c0751382 0xe1468043eb8846 0x1f6c4a6884f1383 0x14c248484f87d6) (w 0x22d43fa80bf0d9a 0xc341a38c7f1586 0x1a3c3368ddd103e 0x20a2029c48103e6))) (q (q (w 0x22c408682410a02 0x227c5618053105a 0xd1c63f893910b6 0x1e8c6ee881f061a) (w 0x12040f9868f0cda 0x2443c34053927e 0x1c0c70080530126 0xe14212842707de)) (q (w 0x32044a08ced134e 0x24e45a587d70e72 0x1c0c6ab868e80a7 0x10942138ac303e6) (w 0x24fc40f8c7f0902 0x1f5c39c830d07de 0x2ed402989391696 0x213c4d383851c02)))) (q (q (q (w 0x244381878680a7 0x250467680530126 0x213c49d884f176a 0x2694579405387de) (w 0x27bc4c183ef19b2 0x2704321889b14ea 0x63c1658ac2821b 0xf041e187d91732)) (q (w 0x2604440889f1696 0x17942f38d5f15ca 0xfbc1868cd90f82 0x1fdc43b806e8483) (w 0x63c165882100ee 0x1f645cc81e90186 0xd0c0f783c10786 0x207c44f8b4b1652))) (q (q (w 0xc34120893f1272 0x26dc08689c107de 0x14c1f589ef1306 0x1fd2086c9a700df) (w 0x13ec1528ae5017e 0x31fc1a3877f114e 0x33b45a5868f1bba 0x24e41768481103e)) (q (w 0x1f04692893f1282 0xfbc18681f30e06 0x2fe1c28e010faa 0x2fc4e38dfd13a5) (w 0x1bc029810d070a 0x57c24440bf8846 0x1c2c65183c30e12 0x2dbc43c8cd90f82))))))) (q (q (q (q (q (q (w 0x2b12086c3ef061a 0x744336818f013e 0x1a3c1a383c10786 0x24e4240881f113e) (w 0x7cc38187c1127e 0x4344a58e431732 0x38041f7830d0c86 0x25746fe896883a3)) (q (w 0x7446fb89c683d3 0x355c56141d183d2 0x7a45d989ae83d3 0x2e64333818f0e52) (w 0x1a3c1e18e430fb2 0x207c44f8b4b1642 0x1f0449f89390902 0xfbc18681f30e06))) (q (q (w 0x269c1c2837f03a2 0x7a64d68c7e83a3 0x2443818d230f0d 0xc340f481d10126) (w 0x14c03780bf07de 0x14e03a8001059e 0x1be0e4829304e5 0x21dc0378b791651)) (q (w 0xf041e1818f00ee 0x24fc49c881f113e 0x1f645cc872d176a 0x3704086894b1c86) (w 0xfbc18686431456 0x2fe4cb89611396 0x5042b287f51095 0x1bc1a388750186)))) (q (q (q (w 0x1dc561884910ee 0xf041e1818f102e 0x24fc49c881f113e 0x1f645cc872d176a) (w 0x2fc69087db1c86 0x25844e583ef061a 0x14c51485e9132e 0x30ca03ac00100ea)) (q (w 0x2ac07140bf8c42 0x2abc5b88a76821b 0x74603a898913ea 0x19920f4c5650b59) (w 0x158433242418abe 0xac420e817d0597 0xb3e0e0839508ca 0x2a8c2b281f318d9))) (q (q (w 0x262460e8c89150a 0x284c064838513ea 0x30f21f5ca551842 0x1e74509872916e6) (w 0x1994309845b0382 0x180c2af871b0cba 0x2abc1f583e916ba 0x40e8898913ea)) (q (w 0x108c20f8075061a 0x33041df85b083a3 0x396457285d1099a 0x244c1528b7903de) (w 0x212c30e888111ca 0x19c439e8b39124a 0x322471a8a510aca 0x25a44e98a4f183a))))) (q (q (q (q (w 0xc3459e896b133e 0xefe59784830846 0x33bc6eb848316e1 0x225a1dfc3bf0846) (w 0x108c52b83eb872e 0x1d400081d1077e 0xefe2ac8c0e83a3 0x17a652a8c211425)) (q (w 0x2a6a366c3851301 0x1bc43cb86b31242 0x25143eb87c10e52 0x22044458af71696) (w 0x197430986cd110e 0x29dc647856107de 0x1b36000807503a2 0x4211841f0bd2))) (q (q (w 0x205e3a686a88e17 0x1974709861310a1 0x17942f386f10e1e 0x33643e08db90b8e) (w 0x222c5a589450ac2 0x26ec4f98a551102 0xc341d88c3d130e 0x17a4414c3ef0846)) (q (w 0x108c20f80750002 0x4b22f4c70b03a2 0xb3c509470b8382 0x441486cc859f) (w 0x295416781d100ea 0x1eec2f48423083e 0x1d400083b103a2 0x44009803883a3)))) (q (q (q (w 0x17a63d58db2859f 0xd0a366c67115c1 0x2b0a414c0bb0622 0x213e296882d832a) (w 0x2f9a428c19f0211 0x30ac2c9489b8742 0x2f1448287809243 0x1ccc38182cd0586)) (q (w 0x24ee572884e920b 0x1404160816715c5 0x1f047228781053e 0x2f5c5e28c650f7e) (w 0x2dbc6768b210d1a 0x252c4a78481193a 0x1ccc3348703129a 0x25a623584a092bb))) (q (q (w 0x19142a749a58a5a 0x2bdc4a087bf09fa 0x233446089a50d1a 0x39143bf881d0ffa) (w 0x24140ca86690e06 0x1f5c29680350fb2 0x24ea27ec73312ba 0xe441b9493b806a)) (q (w 0xce44e989cf134b 0x212c4f9830906c6 0x22d43f984910ad2 0x140410281c7083e) (w 0x59c14f893b172a 0x1efc3e0846b0a02 0x2c843468bd7178a 0x24742408c9d16de)))))) (q (q (q (q (q (w 0xd429684fd123e 0x24143eb86690e06 0xd8e399895d0fb2 0x229c32288d30a9d) (w 0x1dfc0b3829f00aa 0x247c59087c11c8a 0x942808ba716de 0x27b466b8907193a)) (q (w 0x25743eb83630d32 0xd8e38186690e66 0x13f6337830f1149 0x393208dc3f50235) (w 0x814678454f8cf2 0x24160f68ad6916b 0x124249dce470d19 0x5e42c7495d89ea))) (q (q (w 0x1164332458f82ea 0xae42c780670a26 0x11662ff87c90f9a 0x207c34787a50681) (w 0x391c673458f8902 0xb746b449ad8cd6 0x9c24e0cb9707ca 0x2d9a0e6c2c7039a)) (q (w 0x6442174ad7841e 0x2b5434d836b06ce 0x32c410788f91646 0xf9a217c30b0cd2) (w 0xf92570c3e10556 0x22944474af3855a 0x24fc240868c9673 0x2dce2b28e1c96cf)))) (q (q (q (w 0x102c206851700cd 0x34642fa87cd0f92 0x106420d80669767 0x303e06f835697af) (w 0xcba610c1f518e9 0x2c00484130806 0x30ce29e85c2865f 0x2b62632c9251271)) (q (w 0x1f9a636c48f091a 0x1d7c3f24c75886e 0x131429a84c898ff 0x17e016802700be) (w 0x1f0229ac6b712f9 0x26841a14c8f927e 0x18f421f808a9343 0x398c1a24ca38c7e))) (q (q (w 0x2c844818cc19116 0x238400d81f30e06 0x1b0c35b86bd1192 0x2c00487af16f2) (w 0x33544b88309001a 0x25c41848cc096f3 0xcba660c37d19aa 0x32c437887cb072e)) (q (w 0x23840f98cc11206 0x1b0c35b87b31192 0x2c0068b791246 0x1fba197c7af0012) (w 0x259a5bcc66d0cde 0xcbe3d9832f0746 0x2c0a660c30504c9 0x68c1f14cd78c5e))))) (q (q (q (q (w 0xcbc48b4cef8352 0xcbe006800b0012 0x3306013802b1981 0xd14678c68b0b01) (w 0x34863a68a8c9a33 0x2ff22bbc5770689 0xa143744bfd8882 0x88c21c83789a47)) (q (w 0x357e21b8d669aaf 0xc1a6adc4271ab5 0x19c45b24d6785b2 0x256c4904db38e56) (w 0x256e1fe83de9243 0x22e04585451241 0xf7a6dcc3a306b1 0x375e21b8dc18806))) (q (q (w 0x2c341832f0f59 0x22c3b5800d0ece 0xa40158db88117 0x18c43f34db9865e) (w 0x2ff40454df38882 0x1fec45483f88117 0x22a623684d487f3 0xd6a045c08b0fc9)) (q (w 0x22a723c35908a6 0x245a045c9211946 0x3400580091b72 0xa4013870a9243) (w 0x23245d080529947 0x2c00487b3075a 0x245c198898f001a 0x36e6006800b0012)))) (q (q (q (w 0x259a724c5e50f7d 0x25b40458db91242 0x259e1d78ca29243 0x25b63d983ad0001) (w 0xf82494ccd51251 0x1f6c2d6841f025e 0x3bc1b44ca38c2a 0x27c09f40ef8856)) (q (w 0x377428087be99ab 0x64c3ed4db98e1a 0x20720c9c42b06d2 0x8c4357442b8e86) (w 0x1d3411886a89c9b 0x1cb458b4e5b850a 0x127435e84c49cc3 0xb401381f3164e))) (q (q (w 0xd8c4c286690192 0xeb435f8cc0804f 0xd8c4c2802712c6 0x25e45d588ae804f) (w 0x1efc07585dd0ba6 0x207c56a893f06d6 0x3400580091102 0x6dc1b28b98915f)) (q (w 0x1fec57288551586 0x82c1fb85dd0bca 0x22bc08d89a10f7e 0x2d2c4ac8955003a) (w 0x207c49f88891082 0xd144408ad501de 0xc2c1c080c903e6 0x19e472d86e8803b)))))))) (q (q (q (q (q (q (q (w 0x1be44c288eb0e9a 0x1adc00e86f10e06 0x9c4be8b751192 0x363c473808b131e) (w 0x3401589211312 0x764b5800b0012 0x6c02f83630a69 0x2c0048967112e)) (q (w 0x744af83af001a 0x24a44c4808b131e 0x760058009001a 0x23240f98c370689) (w 0x1ecc3d683ad0cce 0x2c00489710192 0x1bc4185832f001a 0x37dc471858b0702))) (q (q (w 0x239c4b5802d0052 0x26246a4802b1b1e 0x2c006801d1246 0xf9a00ec9210012) (w 0x1fcc427402785be 0xa1422483e68053 0xb643082188057 0x130202fc52d0d31)) (q (w 0xa141f3408b8b22 0xcbe061881a836f 0x15ea1b2c2250d59 0x1f0a29ac5650ba6) (w 0x148c2a8481b8ba6 0x15a4452484f8caa 0x6545f64855862e 0xe540e0845c915f)))) (q (q (q (w 0x2486170823291cf 0x2e2a494c4470fd9 0x25661ca895581fe 0x6260c381890fb5) (w 0x257e2de85450dcd 0x258e27387510dcd 0x35924b3c73d0fb1 0x1ecc4c4496b887a)) (q (w 0x25e61b1801a92e3 0x1f6a4bec10706f5 0xe5c48b49858c3e 0x74006800b0012) (w 0xc34575400992e2 0x3633c8d208017 0x7633c87631a45 0xde24b8cd031651))) (q (q (w 0xc3c1a249898726 0x10c46c6498f83da 0x7ac56c4b278726 0x1a6a5bac1f115b3) (w 0x2b625d5c20d058a 0xa2499cb211266 0x12344824029859a 0x246444905891e)) (q (w 0xd6c1d381fe95b3 0x1d7c35743a786ae 0x148c4164c378cf2 0x32260b88156905b) (w 0x118a660c1770385 0x1c743e54d0382e6 0x104c0bb87cc9a43 0x36be0048dae9b1b))))) (q (q (q (q (w 0x1f2272dc2a90511 0x1ca43574e638bfe 0x39a60b781549ccb 0x352a735c50d09d9) (w 0x358c23785e10bba 0x352e5b788a50f7e 0xf8a217c37f085d 0x2bb2736c17d02e2)) (q (w 0x245694aed8012 0x2ba60048ae895a7 0x2bba033c00900cd 0x2460e4aef8012) (w 0x2d760048b5c983b 0x2f4a5b8c00916e1 0x246144bd38012 0x343e0048d0e9853))) (q (q (w 0x34426b8c0091ae1 0x246894d118012 0x2e960048ba49a27 0xf24cac0091329) (w 0x2401d403d8012 0x20e00480828077 0x1fa01cc0090071 0x24040407f8012)) (q (w 0x1c8600487208103 0x39526dbc0091b6d 0x244054e558012 0x30660048c189017) (w 0x345a4bac00912e9 0x2422c4d178012 0x1826004860888b3 0xb3a6b7c0091add)))) (q (q (q (w 0x245eb42cf8012 0x260048bb297af 0x238a5d9c17901c5 0x27240088013001e) (w 0x30ce61985be91c7 0x39be01280230d29 0x1abc11886b50e4d 0x17a4286847f0d4e)) (q (w 0xc844ca831d063e 0x36ba738c3230cf2 0x1e82739c3210646 0x4c4934e75860a) (w 0x39de4ea8011001e 0x1f9a73cc76b19d5 0x8943544e7b8882 0x197273fc6b51cfb))) (q (q (w 0x106c3e64e818ac2 0x10345e94e8395a6 0x1f2a742c7cd0f92 0x18146888bd30816) (w 0x5ac0aa4e859d0a 0x38362b58e0c9d0f 0x3a2628c817d00cd 0x2292745c85712a1)) (q (w 0xb0c71e4e8d8d0e 0xcac19689268587 0x101420380669c7b 0x3a3e14386ec880f) (w 0xdd2748c01701c9 0x1b3a749c3771242 0xe6c3d84e958de6 0x2b4a74cc6bf1d2f)))))) (q (q (q (q (q (w 0xc143cc4e9b882e 0x1a443d283449d3b 0x3a8606f85889d3f 0x8c2751c31f0f59) (w 0x1afc1314ea59a86 0x81410789cd075a 0x2baa753c099012a 0x25c6214ea986fe)) (q (w 0x3212621c9d90132 0x26c04c86f10df2 0x3aae0a985c2990b 0x1a62756c47d0935) (w 0x174c3df4eaf993a 0x1be45608da29d63 0x3ad63818c3a9d67 0x1efa75bc8cf0aa1))) (q (q (w 0x1be43474eb98e1a 0x3af60a983e49d77 0x343a75fc1b10c9d 0x3032760c3590156) (w 0x13a42de4c0d9696 0x148c298877e9d87 0x14c61c98d1e8a47 0x3b1639d84290fb1)) (q (w 0x37be1ba8def06f1 0x1ba2763c5e70f85 0x7541014ec98eea 0x1eb2765c26504c6) (w 0x83c4844ecd87ba 0x3b3e38388109213 0xd52768c1d503fd 0x315434783e903ce)))) (q (q (q (w 0x2692769c6f90cd6 0x18543eb4ed5863a 0x27c435e879e9daf 0x26c04c87290e66) (w 0xfa466587d89db3 0x25c2328467083e 0x2c946934edb8132 0x7cc7538b25995e)) (q (w 0x27544e689c90616 0xe5c1d683af12ee 0x27c476d837d0746 0x1e403e83630bba) (w 0x3b6424189e500f6 0xc2c4468d268907 0xdf41cb89d51d4e 0x25dc6318ed9112e))) (q (q (w 0x1e424189f91666 0x1d24f2c07d00f6 0x100c4ec87b10d86 0x25dc04c809708ce) (w 0x1e424189f91666 0x27943e9807d00f6 0xc2c0f98b24812f 0x27544e689c9041e)) (q (w 0xdf41cb83ad075e 0x27e45998977012e 0x1e403e8ed90906 0x15e204bccb500f6) (w 0x12cc2cc44839aa6 0x16242c287b319a6 0x277402b8b3d0f5e 0x5c0714097812e))))) (q (q (q (q (w 0x25e04b89f493b3 0x1d243ec82cd1a4d 0x279620187d093bb 0x1a3a592c43d185d) (w 0x3ad20e3c66f038e 0xc2c1b54b338bba 0x32d600c849a98c7 0x27d2669c1d51a1d)) (q (w 0x21b44e84cb39966 0x27541c0897693a3 0x1e403e8cdd0826 0x5466949d580f6) (w 0x95612a87ae99a7 0x26404a86c304bd 0x79c12acb6b04aa 0x25dc6588b21139a))) (q (q (w 0x27a403d807900fa 0x1f2443686f11966 0x273212fc05713ea 0x2ea44bb8cb104aa) (w 0x79c03d807900fa 0x97c4fc87031726 0x9564fa8cb313d2 0x2643cf874f183d)) (q (w 0x1af404b89fd0136 0x26612a89f113ea 0x274212fc6f10f91 0x132436089cd1962) (w 0x25412f868d090e 0x32cc4f486690136 0x15c12a89f10132 0x26621b87e4812b)))) (q (q (q (w 0x2d6c4e6409b8e9e 0x33744bb8ccd15d6 0x1e403e84130806 0x1bc465989e900f6) (w 0x1f243e689d507d2 0x27d404b89fd00ae 0x956381842e80af 0x27f43818c8513e1)) (q (w 0x35cc04a425f812e 0x25602b89f904be 0x336c4bb83ef1885 0x1e403e809507d2) (w 0x27d404b89fd00f6 0xdca02bc05713f2 0x2e9c2414079843e 0xa1c374407b91ae))) (q (q (w 0x1fdc24f869880fb 0x25e5d784c0812b 0x7fa12fc4090fa1 0x2d3446c442f83ae) (w 0xdfc0f98ddd0907 0x15c6fb89c8893f 0xfbc3e0405793ea 0x272630c8bde92ef)) (q (w 0x273606483810685 0x3a4a4d0c3ef1341 0xc746878ec1002a 0x275600a80e293a3) (w 0xc7407f838f06ed 0x18542e6864a93d3 0x27d62118dd093e3 0x2c7a4fcc0111ca9))))))) (q (q (q (q (q (q (w 0x444ca49fd80ae 0x2c7e02b800f0026 0x4c4704b4d9822 0x2ebe02b8011001e) (w 0x396a428c0b110a1 0xb6c6d54c1183ae 0xa5e14b86ca983f 0x355a236c46d12b9)) (q (w 0x1a0474746cb8726 0x310e33e8dbc92bb 0x39fa416c0931059 0x19c46354c858eb2) (w 0x32ce2a28db498d7 0x279a66dc66b1d29 0x11f44d549e792f6 0x33763e980009357))) (q (q (w 0x241203ac33100e9 0x8c5ba49058046 0x14e3e9805296eb 0x1dba0e8c23903a1) (w 0x19a3b6c76d0112 0x26d23b7c05702da 0x1bf461049b58652 0x354e3638da29843)) (q (w 0x1d266ec33119b9 0x8e402940758fa6 0x74619881d080a7 0x27e26abc6ff0f7d) (w 0x41c2cb49f980ae 0x36ae17189f89b47 0x9926dac04504c5 0x7cc5a94dbd808a)))) (q (q (q (w 0x396e0d28b0c9cab 0x1314263850f0935 0x4c00789229cff 0x198a747c0570022) (w 0x1d9c3f24e958382 0x3b663b287e29d4f 0x1d9c6754edb8c7a 0x3a9e2268ea699d7)) (q (w 0xdca76ec1a71b55 0x37c45f84edf8446 0x5c428a86109be3 0x3b8661a85c50b7a) (w 0x3b8e29985070ac5 0x3b9607c80e70259 0x1bfc53785d314f9 0x3b9e334868c8dff))) (q (q (w 0xb3e02b800f059d 0x15c3f38e5b0fc5 0x3bae05881549dd3 0x552776c0610c21) (w 0x3bbe2e285bd02e2 0x952778c1f31439 0x29844eb8a471346 0x1efa779ca65143a)) (q (w 0x142c2764c6598ca 0x28cc1898a309deb 0x36863358da09def 0x20dc1f986491045) (w 0x2c7426a813d0182 0x21c4458898b0fe6 0x152c15f8c471586 0x1e0424681c90526))))) (q (q (q (q (w 0x3ad462b868f0efe 0x12044a186f90cd6 0x24e442d8ced127e 0x250448a8b171626) (w 0x2c4a324c5dd1882 0x331c62048238996 0x22944a587de9df3 0x2da77ec4231df7)) (q (w 0x98277fc103029e 0x177461d42618442 0x1b42780c6f90cd6 0x29409f4f0384ce) (w 0x3c161118c2e827f 0x19640df8d710f39 0xd8c51f465980ae 0x67c0588e869e0f))) (q (q (w 0x3c264a58aca9d0f 0x1fa785c1a5016d 0x2d743e74f0d8206 0x1e5c181855f1a22) (w 0x119a787c0570f32 0x195c2314f118606 0x1e8278ac7e71e27 0x63c66a4f178d82)) (q (w 0x204266ac5b10b56 0x1b046da4f1990de 0x3c6e25385929b6b 0x3baa78ec14b07c9) (w 0x1dac3f64eeb833e 0x3c86082837a9e3f 0xa2a59ac6bb1669 0x13aa791c01909ca)))) (q (q (q (w 0x1f22792c53b08fe 0x35ba741c0571d06 0x15c2fc85fb17ae 0x3ca616e82889e4f) (w 0x3cae37386eb0d02 0x349a796c5f30b85 0x1f763ee8f2f993e 0x15c2fe860100cd)) (q (w 0x3cce17182309e63 0xa6c0b1881d07f5 0xd041a2852f0322 0xd9c1b58bab048a) (w 0x201c4458d270d3a 0x23e44818b2315aa 0x83c33481f30d22 0x2ac084419186fe))) (q (q (w 0xfee0b88eea8537 0x14fc2e28b490b7a 0x1aac72d86a89e6b 0x2db272dc05706ee) (w 0x31025b6c0570026 0xe846134f378bba 0xadc1ae4f3981b6 0x15c2034f3b8572)) (q (w 0x2fc457f8368880f 0x145c28c858c9e7b 0x446e589169e7f 0x3d0602b863f0c7a) (w 0x3d0431f863d001d 0x18ec5f74f4180ae 0x191a5f7c0570c72 0xd6a323c0570026)))))) (q (q (q (q (q (w 0x2f5c3e58f43856e 0x19ec48b4f4580ae 0xad41014f478cfa 0x3aee3358eba9e93) (w 0x15c2fb85f300cd 0x3d3625486ac9e97 0x2b1a7a7c6b30eae 0x32227a8c5670ad2)) (q (w 0x32261f283df0342 0x2bb2151c2a307f1 0x15c5694aed80ae 0x2ba602b8ae895a7) (w 0x2c32033c05700cd 0x15c0234b0d80ae 0x2bbe02b8aee808f 0x2d7260ec0571839))) (q (q (w 0x15c6154b5d80ae 0x2dc602b8b709857 0x30a25e9c05717a5 0x15c4984c2980ae) (w 0x35c602b8d709263 0x344a688c0571a21 0x15c6e54d1380ae 0x4e02b80129b97)) (q (w 0x42007c057001d 0x15c390401180ae 0x36de02b8db68e43 0x3062405c0571015) (w 0x15c4ba4c1980ae 0x345e02b8d1692eb 0x182222cc05708b1 0x15c6b7460980ae)))) (q (q (q (w 0x2f5e02b8bd69adf 0x2b62004c0570011 0x15c7424ad980ae 0x3a2602b8e889d0b) (w 0x3a02bc0571d35 0x3ca274dc7510ea6 0x9ec1ef4f2987b6 0x3d562668ae69ea7)) (q (w 0x3d5e206840b00cd 0x3d6620083ff00cd 0x1b42141c2830021 0x252c409884b076e) (w 0x1c6c5eb43b7929a 0x35c27adc7cd0f92 0x32f46304f5d8c02 0x1b0c74b4cbd8e7a))) (q (q (w 0x35b62058d6c9d2f 0x16f40a584e100cd 0x103c0334f5f8b7e 0x301c4fe440f8822) (w 0x27a407f8e291762 0x89c1bb4bb1863a 0x3d8e06d83569ec3 0xa22215c7450855)) (q (w 0x78e37586e703c6 0x118417f817700cd 0xa2a144c3ad08be 0xb4c19583070e22) (w 0x19c0b88e6d07c2 0x55a7b2c5190566 0x33440cb832d0bde 0x19c15683e307be))))) (q (q (q (q (w 0x118c22f8177075e 0xc1a7b2c5191eca 0x2ee43284f6785aa 0x1da43b582ce9773) (w 0xabe15783069ed3 0x3dae354822f1699 0x7fa7b6cb6f1a81 0x343e68780e500c2)) (q (w 0x3dbe33e867b0071 0x3dc618e838d1dbd 0x3927b9c7650fd9 0x202c2ce4f7582f6) (w 0x3c01e480b845e 0xf7a7bbc4af0962 0x1d641674f799e06 0x1d841674f7b8eae))) (q (q (w 0x3dbc3574f7d8ec6 0x10e416783769eff 0x10ec4fe831d0716 0x3e0e082859c9f03) (w 0x3e16007801311ed 0x36427c3c2d70f39 0x3dba6c8cac90a6e 0x3e2e5958f89820a)) (q (w 0x25f27c6c43107c1 0x381401c497d889e 0xdec7908f691ede 0x12bc01e497d92fa) (w 0x3d363b48f4c9ed3 0xde27c7c2f904b5 0xe646e58f918446 0x38a6e5c0ff1c5e)))) (q (q (q (w 0x3542071c58b1372 0x1d743f24f9387de 0x3fc1ca83789f2b 0x3c1178f209f2f) (w 0x16446214f218652 0x25f6117837b12fa 0x1eac1938f690d5d 0x18f4790822f12fa)) (q (w 0x18f44fc497d8c7e 0x18fc31e82ce9e43 0x3c827cccac91656 0x30d42614f218c7e) (w 0x3e7617082309f37 0x162a704c1391c11 0x7f41ae4f9f81be 0x3e8e3d583589f43))) (q (q (w 0x103a7d2c5610cc5 0x7e41304fa78a2a 0x19c2078f6284c3 0x30cc56d85c29ec7) (w 0x348620c8d209f53 0x117c23183950385 0xc1435a82629f57 0x3ebe21c84649f5b)) (q (w 0x19c46f84fb185f2 0x3e160088f849be3 0x3ece10687410d35 0x3ed603180650839) (w 0x3ede54e85d314fd 0x3ee6379866b1275 0xf9a7ddc5f70b11 0x3c727dec1a5033e))))))))) (q (q (q (q (q (q (q (q (w 0x17ac7404f1d880e 0x3f0618f82429f7f 0x3927e1c0830c8d 0x3f161aa835b074a) (w 0x1a327e3c6330b79 0x1eb27e4c7db17ba 0xbfc15d4fcb8cfa 0x2a9465e8a9c9f9b)) (q (w 0x8d40f24fcf9566 0x2a6465e8aa0846b 0x95452c4fd1955a 0x270c5178a9f148a) (w 0x83c3ee49c393f6 0x290c18581909fa7 0x27dc54e8a2d14ae 0x83c65e4191937e))) (q (q (w 0x217642e8aa2937f 0x2abc4b38bdd1aa5 0x2a727eacaa31536 0x303a7ebcaa512ce) (w 0x36845574c0f8742 0x3f545584fd99546 0x3f6e1c583549fab 0x2d743e84fdd881e)) (q (w 0x3f86338869a9fbf 0x4a4095817301cd 0x1abc0ee87ac81cf 0x127e1f7849e83bb) (w 0x2f92628cc511549 0x366c3464be5861a 0x3f8c6288aaa9fc7 0x3f8e0008a6898a3)))) (q (q (q (w 0x19a7f2c16d02a9 0xc9c7ee80e103f6 0x3fa61b18a649fcf 0x3f8c0008a6b14c2) (w 0x12cc31985929fc7 0x6a40d085c09fd7 0x2d2c3ed8ab09fdb 0x2f643ed4fef91f2)) (q (w 0x18c00a8b9097b3 0x6424d8c351fda 0x3fce0298a409fe3 0x3fd617282dd0dd1) (w 0x83c47c8b230d99 0x2a9c5568a591b4a 0x3fde5178ab3153e 0x5447fcc4330021))) (q (q (w 0x1bcc55545c18b82 0x31427fdcd9b154a 0x3fdc3ed894d0902 0x6a47fc4c519616) (w 0x3fc47f58c350b82 0x112422580108b83 0x3ff614081e49fe3 0x3ea27ffc6811fe9)) (q (w 0x400600a85891fca 0x40025eccbd91561 0x3fda2e0c5c1010a 0x3ffc2e050018872) (w 0x6a40d085be8b83 0x3ffc2e080109fff 0x7ec15d45c19fd6 0x3fac7ff8ff8a007))))) (q (q (q (q (w 0x369455945c18b82 0x3fae1b18aa89b4b 0x2aaa7fccd9b0f81 0x4b2802caa5189e) (w 0x401e05888511fca 0xb5c17284b90f39 0x16640588f7ea013 0x2b47f24f7f9faa)) (q (w 0x107c2438f7e9fcb 0x3dfe17082e50966 0x402e35b86c318a1 0x402421f84391efe) (w 0x16f4309841f090e 0x2aa27bfcc350b86 0x25342408aa3189e 0x2c2c627cab10fb6))) (q (q (w 0x3dfe60c8f7ea013 0x2a8c5578f371521 0x1f6c4a58b6f14ee 0x403630986231562) (w 0x126a807c38b1291 0x2666009800f1332 0x2662808cc350b85 0x30d47f690111f8e)) (q (w 0x298c7dc8a649f8f 0x313c00087a30f4a 0xc746094c4f883e 0x313c35d90089f73) (w 0x3dfc7e34c4f883e 0x3f667f78fd89f8f 0x2ebc7f7c20f0d99 0x1adc361801b16da)))) (q (q (q (w 0x23e459186470d7a 0x3a3c47586f91b3e 0x2b3c73b8013001e 0x30d47f68487088e) (w 0x367e61a85bc959f 0x4034804c00f0c8d 0x30d47f6841f1b3e 0x3dfc35e9011959e)) (q (w 0x1f6a809c5c11f8e 0x121c80550159296 0x404c6cf84310c26 0x170420f8acf2022) (w 0xaea567cf7f1f8e 0x18cc0094d9f8402 0x3f1c4f28ace9eff 0x3f1e7f28588959f))) (q (q (w 0x2b3e5678fa90342 0xf2805c00114cd 0x164c1678105095a 0x36ba809c5972023) (w 0x405e3198013001e 0x3f225ecc1e717b1 0x3a3c475866b0df2 0x2aa47c98a409f93)) (q (w 0x3e4e5338aa3155e 0xd62778cef11465 0x107c7ec4359863a 0x184c7ec5019890e) (w 0x11ec041501b890e 0x4c7e4501d95b6 0x1cf43ef4fc99f0a 0x184c3198fc8a03f)))))) (q (q (q (q (q (w 0x40742de8433086e 0x3ea40a983cf0fa2 0x107c2438fff159e 0x1bd45324acf8b82) (w 0xc341e14fc994c6 0x290a810ca671482 0x29a45598a2d00a6 0x2ac47f98a2aa047)) (q (w 0x389c5164ff394ce 0x40965528a57153a 0x3aaa662c3231989 0x16f2813c00f0a7a) (w 0x3caa814caf9203a 0x170a6e7c2e51b9e 0x3caa4cccc351332 0x32cc2a28ead00ca))) (q (q (w 0x3fb46e789990b7a 0x3fac54d4999986a 0x1662659cab1155e 0x20425985890156) (w 0x2b3c4cc82e5157a 0x3f1c2df4feb8b82 0x17047ff90169f8f 0x26647ff8fc71fd6)) (q (w 0x3a4ccc5c1159e 0x2af40404d899b12 0xf6c2e14feb85ca 0x1adc3ba502b8dd6) (w 0x20c48b902d8d7a 0x40ac3f085450026 0x3fb475585bd1fd6 0x266456785c1186a)))) (q (q (q (w 0x3fae21b89988fc3 0x204041902d0c8d 0x6c35e86469fdb 0x1ba433c8baf06c6) (w 0x3a3c7f588f71fda 0x20c13f83cf0fa2 0x2be47af85bf0102 0x266456785c11d86)) (q (w 0x270c5564acf9ffe 0x40be21989989fdb 0x1adc00d8363175d 0x23dc4918fc30d7a) (w 0x409c2e084950106 0x3ffc4cc8acf205e 0x19a2e0cfeb0fc2 0x102c20683cf1aaa))) (q (q (w 0xf3e4cc85c10fa2 0x552206c40706b5 0x40122e0c1710342 0x1f865d38b6f0f7e) (w 0x6a431c843f0025 0x266600b85c10b8a 0x1eca567cb0b1875 0x2b3a61dc66308aa)) (q (w 0x17042e24d559ff6 0x30d461180171f87 0x1abc7ea4feb879e 0x40be17082e5083e) (w 0x2a72818cbf711f1 0x3554555900517f2 0x1b0c35b90011616 0x171c20f902f0d7a))))) (q (q (q (q (w 0x3fac0d48f7f0c26 0x12cc61a84871332 0xf3c28a8ead1846 0x2d745ec82ba9333) (w 0x2c2c16b82dd083e 0x184c17282e10d5e 0x33946274bd995de 0x4c22885451c6e)) (q (w 0x184c2f78aef17b2 0x2ca5ecc6350352 0x16643d6836f1bee 0x26642e281a917b2) (w 0x308c75680170b82 0x121c61a84b30972 0x2aa21b7c3cf0a2a 0x17122e0caaf1d6a))) (q (q (w 0x266604381a115b6 0x266456d800f1f85 0x2fe63ad8e3697b3 0x1f82627c1dd1c99) (w 0x1aec62747e19ff6 0x17043338b0b0ed2 0x2fe62e3843d17f2 0x14fc2e28cbf02a9)) (q (w 0x2f645fc86b70fc6 0x121c25984b9087e 0xf3c7a585f50bee 0x2f6631a836f1332) (w 0xd5a5fcc08908a1 0x3acc5344c4f8716 0x3e1a6aac00114c6 0x17d480c4e4d85ca)))) (q (q (q (w 0x184c5ec83cf06de 0x103c1ab4eb38ca6 0x355473983a31eff 0x121c24a86c30d6e) (w 0x160c2f585150b8e 0xf3c5ec836f0bea 0xb3c2cc436f9d66 0x6a42da86331b9e)) (q (w 0xdbc1e784b30ca6 0x2a6c70c8a5486df 0x2f666508a671456 0x1fa6aac0b700fd) (w 0xc748074dcf9b2e 0x443408d869c33 0x15140094d8784fa 0x391e1918e469d67))) (q (q (w 0x36ca7c3c38f06b1 0x7940404fc38626 0x3f7618e8fdc83cb 0x1f8a7f5c4550cc5) (w 0x21c5fc500185ca 0x5ec0be835a97f3 0xd541c780e4a01f 0x322c51e501986b6)) (q (w 0x28d2819ccd9147e 0x40d652d8a7b00ea 0x1efa81bc6330021 0x1aba7e4d0331f92) (w 0x18cc4fe801305ca 0x17c403350338352 0x40ee0008a6aa073 0x1eb46cb832300fd))))))) (q (q (q (q (q (q (w 0xd7419180e4a07b 0x3364520503f86aa 0x15143ba504194ce 0xaea821c5b50dce) (w 0xb3a1e5c3d70796 0x139c3ba5045834a 0x3fd413f86e90dda 0x412661183cea08f)) (q (w 0x164a206c31f0819 0x2c2c2e0504b8c6a 0x413e21b836ea09b 0x18cc80bc011202d) (w 0x414e22290518b26 0x35563d586811aa9 0x367a82ac32b0401 0x361e7ea827f1b0e))) (q (q (w 0xf9482bc153122d 0xc7c20682a903f6 0x10d41ff83031b0e 0x107c24386b30866) (w 0x3d2c2c1836f0a2a 0xf3c82485f5209e 0x26660d489989b0f 0x2b245958633059d)) (q (w 0x10d42198d870d8a 0x252c7eb4d8786de 0x2c2c55887e1159e 0x3af46d74fd79ff6) (w 0x9fc82386810f56 0x17d42e3841f1fae 0x121c35d8f4b07fe 0x413c6c386c106de)))) (q (q (q (w 0x151a6c3c3cf2092 0x112c00986390eb6 0x40bc0094fd78892 0x40360d4841f201a) (w 0x3fd455e87510025 0x11f424381a9201a 0x11ec23c84b91fae 0x3f52806c36f1b0e)) (q (w 0x40342e283db15ba 0x12e47eb841f090e 0xdbc6c3847b08f2 0x1bb27ebcc1d0d66) (w 0xf643d6500d84fe 0x107c21b901b0b8a 0x17d423e847b06de 0x40346c38fd7079e))) (q (q (w 0xdbc1e78fd71e96 0x3f5e6c3847d08f6 0x151a80dd0330b25 0x1db421980130c66) (w 0xdbc4cc901b2096 0x361c23e847908f6 0x3aca4ccc4b91fae 0x2af41ed85c50352)) (q (w 0x11f423d86ed1fea 0xdbc6c3899907b7 0xb7416b82ba9333 0x3ace18f90549b0f) (w 0x414a7ebcacf0321 0x3fec1d88fd70886 0x10340fd8c709faf 0x2c2c5b3501b863e))))) (q (q (q (q (w 0x1adc80d8fd6a05f 0x160c2fa8f4b0d86 0x171c24384b30936 0x14544cc86bd06de) (w 0x2e6c0414fd7879e 0x1bac172902d0a8a 0x2e6c2da85929737 0x9fc21b90470d02)) (q (w 0x12cc24d8f4b0d6e 0x14544cc86bd06de 0x40925cdcfd7079e 0x2c2c56787e1120e) (w 0x20046a48ff71ff6 0x1b0c35b84370b8e 0x26641e784870d7a 0xdbc5cd83db08fa))) (q (q (w 0xf2e75983ca86df 0x2a821e7c3a306ad 0x2a5a1edca990e7a 0xf6e1ed87330e5a) (w 0x3f1c3f0c08715b5 0x17ac61149998b7a 0x2e6e0078154959f 0x308a7e3c2fd0f39)) (q (w 0x7cc5214fd78bea 0x1f9c7ca8bee9fef 0x108c7ea501b86de 0x36727eaca6714aa) (w 0x298a6e1ca511b86 0x1cf45654da19b42 0x29a454e8aa514ae 0x369455f8c40a067)))) (q (q (q (w 0x36826d2caa71566 0x295a6d0cdc30846 0x3f626e1ca690846 0x2ac45338a550846) (w 0x3f567ea8ab09fb3 0x18c823ceeb0b31 0x412624d8c350b86 0x133c6d7504f9846)) (q (w 0x18dc2cc89b5059e 0xe2c00050538c66 0x1b047ea905314ce 0xdbc24384b30d66) (w 0x194c31086532036 0x16f44cc8c34a037 0x1eb4351837aa0a7 0x170c65f8da68d47))) (q (q (w 0x68e0d18fe4997f 0x411a5c7cfa9171e 0x30d42e180630966 0x3f5c8298b8f0936) (w 0x7cc50d4b8fa036 0xe411482cea037 0x3bda829c37506e6 0x3f941ad4ccd999a)) (q (w 0x41564c8807e9def 0x2e3c3a7836f0fc9 0x16f40d185c2a0b3 0x4143408038a0b7) (w 0x19a82ec5990f5a 0x5140a79055a0aa 0x1a0414186e8a0bf 0x418e0558daea0c3)))))) (q (q (q (q (q (w 0x139c83090658b32 0x12cc824858920b6 0x4448b5049971e 0x1d4c74d875120cf) (w 0xf1a74dcb8f2092 0x36482a504987de 0x1624313900b01c2 0x30d482c905f0b7e)) (q (w 0x3a6c3de84e10d82 0x400c03f5055971e 0x38406c840f00ce 0x41ae0dd82caa0d3) (w 0x41ac80590690b11 0x1b0482a878f0dc6 0x3a6c3de84e1186a 0x3302371d059171e))) (q (q (w 0x3a6e231845f0742 0x3d2c1818acf06de 0x415628a840f1846 0x305c0cb8d552079) (w 0x402c207905508c6 0x3d2c56786c10606 0x1b8c28a8c230b06 0x1b8e5c7836f20b2)) (q (w 0x412a5c7cbd91299 0x1a8c7ec4bd98966 0x1ef43098eeb19fe 0x30d403185bd0b86) (w 0x1b142438c230936 0xaae155835a8d47 0x16226aac53f15b5 0x26664cc8fa90346)))) (q (q (q (w 0x33a27ecc3211f95 0x3f642e089170cce 0x19ac75a45c18d8a 0x48118a6314ca) (w 0x26642e38acf0b82 0xdbc2438bd90d46 0x1aec82645c18dc6 0x32fc2de46a38b8e)) (q (w 0x126c61a80630d76 0x408e4bb8a38997f 0x294a5eecbdd1b41 0x18842c94da186c6) (w 0x41360fe8354a07b 0x17043518999197d 0x16f22e0c6e3090e 0x1a8e31a87ed1aaa))) (q (q (w 0x307a65fcabf12ed 0x3df437486af04f2 0x164c5958637059e 0x1b1425986791aee) (w 0x28fa13cc5c10dc6 0x417a2e0ca6519b2 0x20282ac0850eea 0x25e47c25059a0c2)) (q (w 0x3c7478baf0022 0x3a3e0de891092f3 0x3e165308d99149d 0x1ccc5298d9914c9) (w 0x2f646594f859f0a 0x9e637182790d76 0x1b8e37382df0dd9 0x3f7a82fc5dd1515))))) (q (q (q (q (w 0x3f5c259904f0932 0x310c4ca427984f2 0xc4c52a4995963e 0x118c1d58cd0a0d3) (w 0x380c4f1506d88be 0x340e0bc8d02a0df 0x9ca380c16f0e01 0xf1e1e383c30592)) (q (w 0xa763c2829d0efd 0x16fc2e1863915b5 0x36ac0f28774a0e3 0x188c2de41e58dd2) (w 0x41542df507389ce 0x107282ad0730c4e 0xe341aa50758562 0xec4c45077863a))) (q (q (w 0xa0c0f250798072 0xa0e17a82ba83cb 0x118a17ac4e712bd 0x1f5a12cc46104b2) (w 0x2c401c495f9f0a 0x298c03a8a3c8163 0x299403a8a3e9f0b 0x41f637a8780a0f7)) (q (w 0x41fe1b9812306f5 0x274618e8e2913a1 0x40ca840cc9f1595 0x16f2812d025193e) (w 0x3ec16750338c26 0xe546df8c1481f7 0x170c3de8cfea107 0xd541d480e4a10b)))) (q (q (q (w 0x417c54e43a986b6 0x2aac2ee8a8ea0bf 0x417e82f8a70a10f 0xd643d681d91291) (w 0x127a0ecc31d0722 0x3bcc51943598e06 0x1b8c17a8cce893f 0x3bce0438fe4999f)) (q (w 0x422682d8fa915b6 0xe0c2118ca51595 0x2804518820f0e66 0x1d451f8a3b1432) (w 0x2b2c1bf8ca4a117 0x295c6e1820f0e66 0x2a745558a2d1486 0x2742652cccd14d2))) (q (q (w 0xe8c18e89a51da2 0x2a543348b32934b 0x2acc54f8aad14f6 0x2cce259904e93a3) (w 0x3334652908b093d 0x365c0408978994b 0x2f64844905520e6 0x38ec06c8acf0932)) (q (w 0xd6452c504f9666 0x2acc5568a2f148a 0x19940e08ca514d6 0x12e4361904f167a) (w 0x9e45678bd9090e 0xdca1acc2790d7a 0x1adc1ac4acf845e 0x365c832435984f2)))))))) (q (q (q (q (q (q (q (w 0x422459985890966 0x25e2827cb330b12 0x4156040808300fe 0x160c7a5835d03f6) (w 0xe8c2078957209e 0x126413c86c317b2 0x9e43618fe31666 0x9e435e835917b2)) (q (w 0x1f2213cc2790d6e 0x1dd213cc2791fae 0x421acc6e70dc6 0xa044ad49579ffa) (w 0x31a46a94b338022 0x1ef43198b3297b3 0x3aac18f89170b7a 0x2cce13c836f186a))) (q (q (w 0xc7c1ef81d70751 0x412c82a4c6987fa 0x2ccc35e86b718d2 0x97c24d84b300c6) (w 0x9e41b78c351d56 0x9ec48b425f9846 0x1264203806707be 0x162406c80e1063e)) (q (w 0x2cce1b7827904be 0x31a618f83fd181d 0x1eb413d827f0d05 0x1264203806707be) (w 0x9e41b780e1063e 0x2ccc35b825f0b12 0x101c69e840c9667 0x2ccc28a85831e96)))) (q (q (q (w 0x9e41b7831f04be 0x2cce14383e684bf 0x1b4269ec3ff1ea5 0x421c53a4fd79026) (w 0x3fde7fb8a2c9ffb 0x286a663c3db198d 0x412e1858a5319ce 0x6c4758e5311ed)) (q (w 0x255c1158010a09f 0x184c827422b8cfa 0x1aba4abc4872052 0x1eb2827c5410a8a) (w 0x2e22839c67d0656 0x255a5c4cc810e5a 0x3ea40a986a320e6 0x1a8e359827906de))) (q (q (w 0x255e1b7875f1a5d 0x245c697c32d0f59 0x41ce35182790cf2 0x1f42843ceab122d) (w 0x422e13c8f5f0816 0xa1c008815107cd 0x35dc00e90730656 0x1a8e13c836f0d46)) (q (w 0x16fc284814b00cd 0x394484350738b7a 0x2aba846c2792052 0x41ca847caa317b2) (w 0xf6c3eb4d3d9a7a 0xf7c1409036a123 0xcac1b78d3c8503 0x2aca69ec279211a))))) (q (q (q (q (w 0x423a5eccaa717b2 0x1a8c243908f87d2 0x4234195836f0502 0x9e469e8e510f7a) (w 0x1a8c4f282788d47 0x34f619589168d47 0x3d7c13f83ff07be 0x1a8c13c836f15f2)) (q (w 0x54c0159026a11b 0x2cca813c63b065a 0xf543764b338656 0xcb448b50938b86) (w 0xf440408ec8a12b 0x41942c44ec9865a 0x12cc13c9087186a 0x34e61958d38a12f))) (q (q (w 0x1a8c13c836f212e 0x9fc2008066a12f 0x424c2dd909507ce 0x3412284d0930a12) (w 0x421c682c7ab0b76 0x16ec59945098a12 0x4234284908792ba 0x425c1b782790d46)) (q (w 0x4152351c6bd0a13 0x16ec1f086b7065a 0x19e476686ec8b77 0x16ec75585c320aa) (w 0xdbc13c8d390a12 0xf7437645bb8d46 0x16ee31a85ba9d9b 0x9fc5f18c752059)))) (q (q (q (w 0x2be47af80810106 0xdbc69c87d10b76 0x1eb22ddc50904f2 0x14f468286b71d92) (w 0xdbc13c90870a12 0x423633c90549d93 0x421c7648eab2126 0x1a32764c36f04f2)) (q (w 0x248c33487031ae6 0x255c81388e10036 0x16ec1f484871d92 0xdbc13c90870d46) (w 0x423437449238f92 0x1af42738081205a 0x1a0411581e492af 0x1af4273827912ae))) (q (q (w 0x1fb436f87ac83cb 0x5441ea82b503ca 0x16fc7af908b160e 0x16ec4918af90b7a) (w 0x796284827906de 0x232440089bf124d 0x1a0c47588f711c2 0x8ae35886bf1d56)) (q (w 0x8ac1958c8707bd 0x41522ddce510c26 0x1b7e7288eab0d6e 0x16ec36f832b0501) (w 0xa0631a8e510f7a 0x40a4839832b1ea5 0x9e41b787d10502 0x1b7a140c1e50a12)))))) (q (q (q (q (q (w 0x18d472886130456 0x8d640082348457 0x12045b78ff92009 0xf6c3eb894d1296) (w 0x121c3518b0b17b2 0xfa41158fcb0c26 0x79472885c307a6 0x16ee13c85090502)) (q (w 0x2cf40c88b671ff1 0xfa41d884870d86 0x445858d0b1ff6 0x8ac7e585bb0c72) (w 0xf4c3de850904be 0xa040f28e510b86 0x8ae13c8d4904f2 0x41fc0c8902f1ff1))) (q (q (w 0x162411a8bb303be 0x22461a8ffb0d86 0x3f2c20582b50d7a 0x41cc5838adb07aa) (w 0x2be42de85bf2052 0x79414083e90456 0xec412f836f090e 0x4a0f2c50904f2)) (q (w 0x8ae3de82f50dc6 0x413a11acf590575 0x7cc515425f8462 0xbd62ee8cc88503) (w 0x117a141c2770505 0x188c009828304ae 0x367212bc2ff20da 0xf565518aa91c9e)))) (q (q (q (w 0x9dc1418eb307bd 0x124c033425784ae 0x4c1b782570507 0x1eb212bc14b0c66) (w 0x1ef423e825707a6 0x95e0f2847b0b86 0x2a8c55486f307a9 0x28d40f98a1e87ab)) (q (w 0x118c17e80128a13 0xe2c7ea45bb8c46 0x118435986c12016 0x39a424385bb8b76) (w 0x5c6d3816b0f7a 0x11ec23e822b0b86 0x1a8e1b781e504ae 0x118c6b38f670d5d))) (q (q (w 0x11f423c82590d8a 0x369c0b580611cd2 0x1ef41b786a3002e 0x79423d85c304ae) (w 0x39a43e842598c6a 0x95c12c85c30f7a 0x9660f2847b002e 0x16f2351ce691ded)) (q (w 0x9660f2847b04b2 0xbf423146df8d7a 0xf7c169845e9193 0x36746ee8a2691c3) (w 0x23dc6ce8a3c91ef 0x188c313801291ef 0x249e2a287729247 0x255e31986370025))))) (q (q (q (q (w 0x170c6d3816b0cc9 0x26fe23d80170972 0x31448128bdd2121 0x1840728948960f) (w 0x3f8c18e8397134a 0x16644e88b0701fe 0x26644df86c30d6e 0x6400b836f090e)) (q (w 0x11f4115825908f2 0x1b7c30981e508f6 0x359c3f2499984ae 0x1840b586c308c6) (w 0x41c431d8da71cd2 0x5c1b782571332 0x11ec23e822b04b2 0x39a20b5c6df03ca))) (q (q (w 0x170c3de87ad07a6 0x5ac2de42578fa2 0x5c23d847d04ae 0xcb46d7416b83ca) (w 0xcac13d83e683cb 0x95c0f28ae084af 0x145424d85b71e96 0x95e0b5836f04f2)) (q (w 0x5ac2da86e312ad 0xf8a12cc25708fa 0xf5455842799eb2 0xf5655f8eba87a7) (w 0x3be224dc49504ad 0x6445518a9b0e7a 0xec45cb83e1064a 0x1acc36085bb0b8e)))) (q (q (q (w 0x121c31a86371b4a 0x16dc30985c706de 0x5f40bb825904ae 0x145424d86210c22) (w 0x18d41e945bb82d6 0x96430984870b76 0x1b7e2058b048b77 0x117c6df81250b31)) (q (w 0x11e428a8b5d08c6 0x255c17b85ef0bf6 0x5ac2dd8aef04ae 0x121c1e9412586de) (w 0x96431a81250c26 0x25c212bc6bd024b 0x28fc50881f3070a 0x9665148aab14ca))) (q (q (w 0x2a64529820f1fa1 0xb4c23142f79452 0x18440bb817d1cda 0xf4c36f8aee87a7) (w 0x3f8c1c88c2687a7 0x1840bd817d160e 0xf4c60c861113a2 0x166475682cf06b2)) (q (w 0x126c25986c30d6e 0x188431a86330c6e 0x14541b7848704ae 0x5ac2db85b50c26) (w 0xc0c11a4125824a 0x9fc69c820102d7 0xe42cd42019eb2 0x4943294235807a))))))) (q (q (q (q (q (q (w 0x95e5eb9018824b 0x2a6c5158c8d1481 0x4c0a885c486df 0x2a6c6358aa287a7) (w 0xf9416e828a8937 0x19477645b5972e 0x207443d82f08b77 0x26665708f4a8dbf)) (q (w 0x23224d2c5eb0b09 0x17b481c48c98866 0x27463a98d22937f 0x3d8a582c3251c79) (w 0x2dbc6a84b078742 0x2ece4df865e972f 0x26fc0be850b0c21 0x2b841f085c51e96))) (q (q (w 0x2fc25ecc15315f2 0x128c2424bdd893a 0x31467a5858c984f 0x1f62646cc9d0935) (w 0x150c1ac4bf597ea 0xd6627484850dce 0x348e7fa81a92011 0x1e726b3c32d1d79)) (q (w 0x18e4581475b8eb6 0x369e7a585be9b4b 0x1f626dfc3251f19 0x359c69e4e3d87b6) (w 0x170c36e84e907ca 0xf02734cf591a7b 0x3142755c3ef061a 0x32746354c5181c2)))) (q (q (q (w 0x3ab6291852d123e 0x253a2cac6210b29 0x132c3674eb3922a 0x3b265658a549d7b) (w 0x3642c64eed87b6 0x3d4e7c083749def 0x2e5a7b1c4a30079 0x16f21dbc94b076e)) (q (w 0x2dbc62085c71046 0x7cc75d48239026 0x38dc4df865c972f 0x1f5a7c6c5610c42) (w 0x241c4a58c6b138a 0x7047d24fd18e7a 0xc741c583729f4b 0x14b423984a09fab))) (q (q (w 0x2e9c5b78ed288e7 0x11c41dd86d29da7 0x10b423984a11056 0x1dc41088ad117e) (w 0x10b62968035032a 0x59c2938e231151 0x31545898501053e 0x120477c8ebb1aa6)) (q (w 0x252c4098b6f129a 0x14a445441678fae 0x123c386868c853f 0x824250869c8da7) (w 0xaa421748ad800a 0x121c65b8124885f 0x388e2f08eb8996f 0x146a75cc3f71d8d))))) (q (q (q (q (w 0xcc34e4ec789c2 0x17b428d4035806a 0x19a802c71309c2 0x6fc5d9500b84fe) (w 0x1c5471b4bb380ce 0x40962b08bb32033 0x349a814c5050d19 0x24da106c20d0e92)) (q (w 0x26d482949378cfe 0xc7425384a31f02 0x494802502d8716 0x52c80550058e26) (w 0xc7c805c3e107be 0x1964231502f880e 0x40e63a982fd0866 0x1542710c5e71c41))) (q (q (w 0x38e4709504f919a 0x41c65eb87d0a0a7 0x154424784ff0d19 0x192c0c4881d119a) (w 0x16e41f248cd8c9e 0x41fe2908698a0e7 0x1baa5b6c00f16d9 0x41ce7a5827f20e6)) (q (w 0x41cc10083030795 0x146a100cf591e96 0x13842ae84990be6 0x8042c243cb8e26) (w 0x8063eb87290796 0x41ce7a580e10b11 0x309a734c14b1cd1 0x400a613c67f09d2)))) (q (q (q (w 0x3d2c7af500384fa 0x245c2dc895ca117 0x9fc56e8d6707ca 0x544323508d937e) (w 0x1a0414389d107ca 0x3b0c2de891709ce 0x101c18f908d15f2 0x274655f8c5c8c8f)) (q (w 0x415a846c70d0da6 0x359c48b505792ba 0x348c14286810cfe 0x191c31386232012) (w 0x15848028407205e 0x29548408caa8c8f 0x1d4c80481bb18be 0x409418187290ea2))) (q (q (w 0x1584802840f1766 0x40243a98fc69767 0x299c5d986270c46 0x35d2323c5610c8e) (w 0x2ece3a88557094e 0x348e21984352011 0x1bac2dd8f291701 0x139c3a8895d2056)) (q (w 0x258c0094d759a46 0x415c0a882850cfe 0x40bc56683df09c2 0x3ca618f83fd1aea) (w 0x4bc45682730789 0x24e42df8c9d113e 0x38e41f98611127e 0x21c43638ae502b2)))))) (q (q (q (q (w 0x11dc38789d0878b 0x208445f83c4915b 0x2e8c10643c59586 0xf1633483c50e92) (w 0xe2c693820506e5 0x24fc52a8c9d063a 0x107c3ea90530846 0x18644f989bb130e)) (q (w 0x2e8e775859693a3 0xf1403184e10b8a 0x184c30c861b13a2 0x42344f989bb130e) (w 0x2a444568f2914ce 0x2abc53b86690c8e 0x192a4e8ca9b1456 0x40ae5488fc78aa2))) (q (q (w 0x1d1c6558f8114a9 0x38e402a88d32056 0x254464e8b6f11ea 0x107c3ed894d1296) (w 0x2a442ee89f3130e 0x120447a88cca0af 0x1d24829893f1286 0x26ec4c387d70fb6)) (q (w 0x2a4484685dd13e6 0x234c81548cd8cd2 0x2dbc47a8e3900aa 0x261c466894b12a2) (w 0x19a484685dd13e6 0x3f52466ca91115a 0x32ac6938a55040a 0x1d1c5ef894d193a)))) (q (q (w 0x1de45d99057119a 0x2a444568669211a 0x29541c589b4919b 0x40ae3ed8d99083e) (w 0x3f1c3a38e150129 0x38e402a881511a6 0x254464e8b6f11ea 0x274815894d1296)) (q (w 0x40243a99061122e 0x1de461386370c66 0x17744f989bb130e 0x23344568669211a) (w 0x2a447948a6713a2 0x19a45158a770c8e 0x25655781251536 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037462735388731),(3,15089733908562725355524),(4,139102919499973),(5,32644797429122588878479401),(6,16175161575),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,1062978720179380399),(19,8818399453978650075290),(20,15786022664454862465661105825210482692),(21,9408897926320587399322),(22,14647174186978827886626),(26,196819494387719),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,17716936713),(33,17717067785),(35,11275534473),(39,11363460092572981239833),(41,8855247873136459685929),(42,15089778950057228369924),(43,139104127639741),(44,3449113),(45,11363613216609780801565),(46,15348263060567642005554),(47,13208364209366475989071),(51,13691617436),(55,1342130966160039973),(58,1080956278068961333),(59,14942214005766452543494),(60,7010591510958326489251),(61,1878060424416108612),(62,8781713157805590405283),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,1004417079267483784),(74,2810231495170624690378555515021465243251703935),(75,108206535583824275447799906),(76,17114710203),(77,140203907702971),(81,1270064574820999191),(84,127242468005662085500534803),(88,106663500800151),(89,819753549076562071),(95,139103322202298),(102,10182981046451145187346),(113,959374484850278546),(114,954848893111279762),(115,64079857652126527008161928),(116,954862087519273109),(119,93696436745360302324047897),(121,1252017190694215698),(122,1252030385236402194),(125,927842140230459543),(132,819742003801809042),(134,810733705035440277),(139,111232391533909935881830440),(141,208915598319661),(146,129758010237125),(147,100616052613268),(154,1878059875398467634),(159,10404224894390134603803),(176,1891580569482674205),(179,38217881054354254337539384932663689220),(180,130869614444426742494085140),(181,72846488413821338616414372),(196,210015244001311),(197,208915598368813),(200,623991299749885082857206480954),(201,115463853326510728799469599),(209,122608030015637),(218,1297054836638056472),(219,8670825501388973662362),(225,1008894837821505688),(227,195720317820963),(230,1342104577746755623),(232,76775939702581303783628841),(233,128451984121095870547787811),(236,1121496924677275796),(238,1071983720075411619),(241,71939794188730202393526444),(242,106665178718370),(244,12765570287955625025562),(247,11363460092572981370921),(255,94569275629730),(256,4259770404338053588906097015266325555674341470),(257,98967590576290),(262,1612358492499599401),(267,10846928735012546469922),(268,10847144907794660253730),(269,752757008528485587979675664392),(277,71335294344912241560207555),(280,819750800968704162),(281,1035923583082487970),(282,122058811130002),(283,1035927981531652258),(286,34897589212001704645165698500718249831840373325828),(287,14094897809208430526543),(288,1085491220020043936),(289,98966449619093),(293,1720444884228071486),(298,2535581006037317224051904484605958),(299,5131974577962498742421677506003090),(300,623994322212008072021699067996),(303,571996610686834115616328450210),(304,70126220762172394527023240),(308,11437553315291949621270),(316,918838790138970266),(320,136350716567589),(321,108314982973596),(324,9187473956387943841961),(331,1342132618984276011),(333,819742003801809045),(334,1657386792661942317),(335,12175278980096028401733),(337,269893900405549592242462785540),(338,118479416146543790858043398),(341,6678523090535762395284),(343,1080961229026295973),(353,1720444884227596335),(354,10920972421984172711972),(357,132506252443808),(359,113261375897751),(375,1369121227842879528),(376,1369155862660497452),(377,1369155862660481064),(378,38388006954238242833809493),(379,628946084140262211876436181086),(387,1080961229026328744),(407,1072081766720310875290756890643),(428,5152326321881675633144492010799299),(433,69827377897575),(434,8781695141206178521257),(439,13135198799644706799684),(467,75262569062031781549850772),(468,616558219569349973360910762130),(474,1531274456545533971),(475,7768472397364624291697602515845179),(479,132506252443855),(482,466926856749280389094852389430347320443523632599274207664955104019068997941116932),(483,6369414459848786694579663816376346),(485,1085496717511139533),(487,1121499673456427156),(489,67103463590368790980288686),(490,209465354575908),(493,1080992568865448047),(501,16712081591),(508,188185324230183448801647394820),(509,121508518387863),(515,112162871140533),(518,918837140468826260),(519,13691756725),(533,117572721930475793989894150),(534,577179044096050906669410831209414005211152),(535,11476992165),(556,1139547610023633081),(566,178126521458757),(569,179226771349575),(571,1603350193733214249),(576,3449189),(577,13171245517045613633572),(580,1947341606001797778061369811271684),(584,1459212463857246274),(589,13208985778141923369030),(591,594280738954618922648581677114),(592,179225630400578),(615,855785096552505507),(636,7343049350197241128486661276581930),(638,229253677752355),(644,954862088324022309),(657,1657386792527847503),(658,13208440770558865891363),(661,1333096279584350215),(664,1040435979809603753),(666,1531292598890307604),(679,1085496718383702214),(680,1513271052884099148),(689,1080987069898670284),(699,762599174861357561160967536676),(711,15532644931812305838116),(714,123709756588182),(730,579412764798977389192006615194),(733,1135030266232471725),(736,114856808138313647308800092),(756,71939757146614470708412578),(772,16980467925),(804,20771479618803674140389415926234136580),(809,15638184133),(812,72846562340430115979526305),(827,8781690634857772146863),(849,56221729135165843711418514),(869,100617059377302),(870,1612350796187099174),(873,1603350193397997645),(879,277322144661395775843974905862),(880,72241988714110318246510746),(881,1062978719843958959),(895,1008926177526521949),(896,104465953955995),(901,1013411081496985736),(911,138554573168874),(912,71939757254703061325463715),(933,1333096278779002897),(941,9408924974858400030896),(950,1144046262788374758),(951,112161730027669),(958,15503646873),(980,237501088940082),(988,16712007833),(990,120960977551519),(1006,4685968447312394436646),(1008,128656485163167),(1013,140203907596463),(1015,14351864145614343290884),(1016,3984938119419493122068),(1017,14499438098204019703812),(1018,1769969080590188548),(1019,14647012050793696116740),(1020,14942159955973048942596),(1021,14794631044877875544068),(1022,15089787958356128956422),(1023,4612194985665668808784),(1024,15168135351),(1025,1603328202158407701),(1026,3514709),(1027,3547433),(1028,3449173),(1029,8523395661787611512982),(1031,3252489),(1032,14315015698961427202052),(1033,3416427),(1034,14610163604140780027908),(1035,8892389116999288766630),(1036,14942204997467551956996),(1037,1711436583985127484),(1038,14351918195407746891782),(1039,3449141),(1040,14610172612439680614406),(1041,15385584476995955048555),(1042,130869835760325128897200163),(1043,8892186430823445373088),(1044,11363464596172608577555),(1045,233103042428978),(1046,14462675240287337824262),(1047,3252501),(1049,3186967),(1051,104575662488404121520398365),(1052,16710549521),(1055,195724143591527),(1056,3514649),(1057,3186971),(1058,3219739),(1059,14765694997),(1061,231453774987314),(1062,235302065684530),(1063,871611341558262916287430230048),(1064,100065961246871),(1066,1878054926387961875),(1067,3514715),(1068,3547451),(1069,3383643),(1070,1117021365884412015),(1072,3252519),(1076,3449129),(1077,15772041379),(1078,16980345013),(1079,3186987),(1080,3219755),(1082,11363577187812560371741),(1084,3416379),(1089,3416373),(1090,8744815157811736830106),(1093,3547445),(1094,13245041498890372005926),(1096,3615976216347537866788),(1098,14056842373115293614154),(1099,16712081592),(1101,102816485245081),(1103,3383611),(1104,3416411),(1106,229254751731762),(1107,210015244394575),(1108,12175256455500821782597),(1109,1148547113099706558),(1110,4612149942521025634345),(1111,235232183842255729255432454150),(1112,3219787),(1114,828762948696006695),(1115,3252549),(1117,213860246675522),(1119,3252551),(1121,3187019),(1122,3318091),(1124,1085470876840091808),(1131,3416405),(1132,11363464597822077575204),(1134,1535781355110703154),(1136,7010609527556261953711),(1137,927837191354384408),(1139,8301890620464873996441),(1140,15772082339),(1141,1053948976305422442),(1145,279807093454717276362448961568),(1146,3514721),(1147,13135135721761327120452),(1149,229255422951460),(1150,140203706269883),(1151,855787295844262058),(1154,210470662604424519479910858758),(1156,15532653962653879164969),(1157,3481959),(1159,187473309876274),(1160,828755250907390100),(1162,3481963),(1163,136352462291090),(1164,486442641329111076),(1168,1035932928931324066),(1169,1013432526403297454),(1170,227055728476210),(1171,9372026984762365960366),(1172,1148548761762881719),(1173,12080996517),(1174,139100771770522),(1175,8892375605648234561704),(1176,8892375605650046607528),(1177,484580037162635844347011856612615077806084),(1178,1071985919098699949),(1179,1058466322244468931),(1181,486442641329258546),(1182,16711999672),(1187,38387564232380472663433271),(1188,6789217068525479542932),(1194,102816686727321),(1195,122610244935854),(1196,12550856857),(1197,855786745685754026),(1198,1062978718233223331),(1199,115461271246282647860666462),(1201,8892393622247847977167),(1203,1720444883825385534),(1204,179225630400581),(1205,17114603703),(1206,1144051209583624251),(1208,4612100382032457539620),(1210,16980467931),(1211,1711436585125765173),(1212,628949711139081997844359790750),(1214,77077802691065817855353007),(1216,11363757331797856657449),(1218,1720444882751307807),(1220,855784545857093782),(1221,14499523693536048365572),(1222,76171182144862937689981130),(1223,1387139475112747028),(1224,1071986469458256035),(1226,589329282504779927391449628818),(1228,66801232166983733471494298),(1230,4612100382032457539625),(1232,37782916625420250870333460),(1234,123709756711108),(1235,4612194957624632320041),(1236,15168102547),(1237,76171182144862936817508547),(1238,4169446090902021226537),(1240,139103322202272),(1242,104465954168979),(1244,14295793821),(1246,9298167939327208292548),(1247,123709890977964),(1248,586854307718535750471763902618),(1249,5152301546758361939615233331830842),(1250,778311),(1252,1720444883556900943),(1254,93090424327065194845323289),(1258,810737553594581141),(1260,878300893853974677),(1262,1720571878760570927),(1264,778263),(1266,139104060407995),(1267,569483248557709473859642834972),(1268,100617462005913),(1270,495455339551440964),(1272,12987079853770187432016),(1274,11437553315291949621286),(1276,113261375971486),(1278,113262516822174),(1287,107900798860221099312390203),(1350,132507124949218),(1370,2892123),(1371,6789217068525546659988),(1372,8560329690579088072873),(1373,13289054361),(1374,1071986469458452675),(1375,3121509),(1376,196271215050844),(1377,14462598659850004201478),(1378,1582191371073917402547305542893572),(1379,2089281327771555914135819929124868),(1380,1892574),(1381,1720444884026351671),(1382,104466155479194),(1383,8523251547150365376687),(1384,1148547112361484495),(1385,139104127639708),(1386,3383607),(1387,13171470721219056558121),(1388,16980467937),(1389,128656686538949),(1390,1062978719374139562),(1391,139103322153148),(1392,855786745484386458),(1393,188181697009966716149051817988),(1394,14499483139698522718212),(1395,1582216129875072045039775274549252),(1396,8781708649255677542556),(1397,32644797429120939409686569),(1398,1139541013624758459),(1399,139103053766828),(1400,15772475570),(1401,8744603470484557111450),(1402,93695551328666912121307177),(1403,3481957),(1404,999920078253678739),(1405,11363865416539444756516),(1406,1531305793096949842),(1407,2941239),(1408,272379151208766884959312298022),(1409,140203907596495),(1410,106665178718262),(1411,918833841732681881),(1412,16980222155),(1413,15705358435),(1414,131404995747998),(1415,3383659),(1416,3121515),(1417,1630371791967707210),(1418,1085496718316355754),(1419,1630365194897940522),(1420,1071985917487964323),(1421,2711877),(1422,1342104578082299938),(1423,8781690634858308944030),(1424,195720318345252),(1425,3383655),(1426,1148518522240180390),(1427,127006143865001),(1428,11363757331797856657444),(1429,1892502),(1430,16980476085),(1431,16712081639),(1432,1121496924677259414),(1433,1058450378587398298),(1434,127008760996006),(1435,16712007861),(1436,170980635459634),(1437,1085497268139327661),(1438,2039991),(1439,1387139475112869893),(1440,11400367093718708535338),(1441,16712007863),(1442,195719982514212),(1443,1711436584387829820),(1444,140202431004822),(1445,3383679),(1446,8781695141208057561246),(1447,16711590057),(1448,16712081577),(1449,227806659927695040259314450457),(1450,2924885),(1451,12544200348022960726041),(1452,3615944689499939045396),(1453,2039977),(1454,16980213949),(1455,1013431976647631002),(1456,1085470876437389472),(1457,104465887043734),(1458,33249260510079333622497321),(1459,209464213651524),(1460,140200283381914),(1461,16711614633),(1462,927837192025522216),(1463,3416445),(1464,16980517077),(1465,12544222869319833788441),(1466,188186834760201105790816354310),(1467,1531292599292960773),(1468,1751954682080706564),(1469,1597590),(1470,120960574922947),(1471,1058467972921286810),(1472,129207314800794),(1473,169881123831858),(1474,139103322153108),(1475,1121500773102297238),(1476,4685981960860928294960),(1477,102816686727318),(1478,1085471975949017248),(1479,948337031979757441085478518840),(1480,66499000662538279307149458),(1481,1603350194404778020),(1482,215509514117186),(1483,1603350194001715241),(1484,210015244378174),(1485,7600896323567142273179),(1486,14765695181),(1487,15503966358),(1488,2040049),(1489,122058274209947),(1490,139104395690145),(1491,3416421),(1492,2039989),(1493,886454532439454422123831173156),(1494,16711606453),(1495,1035941175671111782),(1496,1013411083510522009),(1497,1085496717712515279),(1498,1711436585461309493),(1499,1724931989905834016),(1500,38387453493361539474391072),(1501,130857454854370),(1502,140203236507855),(1503,17114652879),(1504,2924841),(1505,8781695141208057634985),(1506,1612358493171146790),(1507,196819494158374),(1508,196819964190790),(1509,1612358493171146822),(1510,3121493),(1511,3121461),(1512,140200014946454),(1513,139104396091548),(1514,9335137996364538552496),(1515,139101912670389),(1516,76170517976483149596999827),(1517,37782326334113491792052260),(1518,1612398075589779559),(1519,1720444883556876367),(1520,208915598811228),(1521,71939794188723605458084010),(1522,11585118262331840045082),(1523,102816686710948),(1524,7010609525906390458528),(1525,123707340300436),(1526,193137688850243785514731831302),(1527,1148554259388391598),(1528,1612350796187099206),(1529,3137917),(1530,4686036005156035461182),(1531,1860056472475123774),(1532,1144028117624897718),(1533,130857656189159),(1534,2089119),(1535,16711590041),(1536,1085495069049110735),(1537,1013402835159793800),(1538,14899863702),(1539,15101190294),(1540,70124486727690471777525896),(1541,1085471976418902185),(1542,227065191194718),(1543,959370086871089305),(1544,102266259726501),(1545,1139511872942653588),(1546,17114579127),(1547,103365905473687),(1548,16980476123),(1549,16980344989),(1550,16980517083),(1551,102266125508775),(1552,195720250826797),(1553,121510263562434),(1554,93997598262078939068661795),(1555,129207314710723),(1556,1067481769648562348),(1557,17114579143),(1558,139103322226845),(1559,855784546461098150),(1560,1085495069048692899),(1561,120960977592474),(1562,14228742341),(1563,1148547113099509926),(1564,470968576149796767899684002923542193684484),(1565,1121520017173250239),(1566,93090424327064095132295193),(1567,1715922041267961876),(1568,208915598762076),(1569,1071983718196175011),(1570,17114259615),(1571,2292152470062705267505270049783812),(1572,1071983720075411625),(1573,17114710199),(1574,14020088499305101877301),(1575,846777347407757460),(1576,8080633278769701159069),(1577,38387453335714659312222246),(1578,208915598762044),(1579,195720251088973),(1580,1724210337328127398455371941068804),(1581,108208232837426736717086790),(1582,1711436585126076501),(1583,846777347407741088),(1584,1612358492768493606),(1585,11437233557519181594646),(1586,4612172461069388365874),(1587,11437260581316170539030),(1588,117110539198617),(1589,1612358492768493638),(1590,1724175665335251888982071854546948),(1591,210563725279268),(1592,1053968769662468258),(1593,70730351788226115544826010),(1594,17114579131),(1595,1896074272699867186),(1596,139103322202299),(1597,1044962120432017571),(1598,8781690634857772146851),(1599,140203505017022),(1600,1720444884228071518),(1601,12765845008632473411666),(1602,1085494518957334697),(1603,11946778787),(1604,66801195160903945496641682),(1605,1711436585461702748),(1606,15533275531429326872646),(1607,230905831325756),(1608,128658297348243),(1609,1860040527677153333),(1610,1612349146650828835),(1611,100616052613256),(1612,9372067455024725663785),(1613,2040039),(1614,3449191),(1615,3137895),(1616,3449143),(1617,63477654977974575030106340879084773458),(1618,5111761500859175565757355905974399),(1619,197370726719580),(1620,33249260510079333622521897),(1621,13208364209366475661353),(1622,16980345019),(1623,93090424309049696622772249),(1624,1603340847884443689),(1625,1144052860462170342),(1626,116561924366499),(1627,1603409575146987618),(1628,14056689230934203318292),(1629,1720444884228038750),(1630,572015983461122086),(1631,1607853793696243765),(1632,1008927823371681944),(1633,2924855),(1634,959370086870974611),(1635,14057499976735543779422),(1636,4686036005156035477596),(1637,210564866080828),(1638,102266796671027),(1639,5152326321881675633144492078096586),(1640,123156108107928),(1641,64079857656643871671869592),(1642,7018411948854286449054533474811925),(1643,140203907621071),(1644,1711436584052023349),(1645,1630365194897940554),(1646,1008898684031033397),(1647,195726291075170),(1648,38386863039904300606570518),(1649,4685896365526550503446),(1650,15168102581),(1651,1603343596931948585),(1652,15168086163),(1653,17114685615),(1654,3481969),(1655,1004406083547381919),(1656,12544276913065117917204),(1657,8781695141208057520291),(1658,210019539738734),(1659,4685981958111276711986),(1660,534980374957140320869804416960873074049028),(1661,1896077572711030825),(1662,140203505017054),(1663,837767947586076827),(1664,136905304703000),(1665,104465417085077),(1666,71032767728592055201939643),(1667,17114734767),(1668,1657393389933281360),(1669,140203907309743),(1670,3547447),(1671,4300326452619072284963998948040850),(1672,139103322218668),(1673,139103053717676),(1674,1564831),(1675,139103120883931),(1676,6896781869252390906636369075257364),(1677,131957302050973),(1678,11585127268431583174682),(1679,8523251547150365376681),(1680,139104395632813),(1681,136353267835067),(1682,4612194985665668546608),(1683,196819964190758),(1684,1085498367651094704),(1685,1080980467190964308),(1686,8670987641972017627331),(1687,15168135315),(1688,1818819),(1689,1622111),(1690,14228463700),(1691,210021687222382),(1692,1058450378654703779),(1693,1720444883825385566),(1694,614089897011321410099218964634),(1695,8560118009301033082917),(1696,1711436585126076507),(1697,855787295844130979),(1698,1071984270166769859),(1699,116560313409685),(1700,16980476091),(1701,567611759402302399128500322556890023329796),(1702,14020088508102268952667),(1703,4612194985665668710460),(1704,1711436585461702716),(1705,1603407919570575428),(1706,131407344656581),(1707,14020507397294648033377),(1708,1071985919434211494),(1709,1720444883153936415),(1710,1720444883153903647),(1711,140202833830075),(1712,127558852673732),(1713,1711436584387518493),(1714,17114603710),(1715,986391685037899923),(1716,1067481766225600674),(1717,8781713157805590569165),(1718,9335110951675620638893),(1719,139103993036956),(1720,132507057873052),(1721,196271215050812),(1722,41875712501564989840624258310607462587),(1723,1062978720179642575),(1724,1085497268139319472),(1725,846777896827855001),(1726,139104396075196),(1727,123709018464416),(1728,136904701313193),(1729,1071983720075485350),(1730,932357836096700552),(1731,8707723493685574607012),(1732,71032583247640517277892755),(1733,828755250907390102),(1734,139100368937117),(1735,136901748498596),(1736,8523355142587185389704),(1737,15772180658),(1738,15168086179),(1739,15772065955),(1740,1720444882952609847),(1741,131957099831405),(1742,195720318378052),(1743,584364524697841972512619298978),(1744,8855256880340144021558),(1745,14899667103),(1746,140203907571919),(1747,999919528095088794),(1748,109411956125732189210689610),(1749,131405465313438),(1750,881506398395621404264207106084),(1751,13020446866),(1752,1085498367583994054),(1753,34156102471260893316792361),(1754,8892159402627806052505),(1755,72846562340430663319314588),(1756,14021128846211247677481),(1757,1333096279584350225),(1758,8560118009301034107033),(1759,103366643867802),(1760,1139515171880190122),(1761,9297996782744386895935),(1762,959367887847833757),(1763,1531274456948449348),(1764,127558315794568),(1765,9408717783985095516313),(1766,1117015867520950365),(1767,1058452577207967890),(1768,11437260581316170539046),(1769,136903425572948),(1770,2842965),(1771,1148557005751206058),(1772,13577312605487772573765),(1773,9777116656828877504516),(1774,1603340845535633449),(1775,4058747612061388652585),(1776,1531274456545771597),(1777,15827743316089871400992),(1778,12064467880474358890500),(1779,93694038668630720082337819),(1780,1139534964297613507),(1781,210563054059570),(1782,38387010757986372278476850),(1783,69520245219352135603650710),(1784,4169446102448839639090),(1785,17114603679),(1786,37726237701609613682603340368872850858710633857028),(1787,2039961),(1788,1878054926186668085),(1789,15975159621799385645094),(1790,16711606425),(1791,1657386792662081613),(1792,16710303751),(1793,193520556818449),(1794,1071983720075387046),(1795,16644915299),(1796,15121510078609214046209153087049875460),(1797,6198790602642570936341),(1798,14647124667723489001476),(1799,136905372786872),(1800,139104865656938),(1801,21103076649220553042591711637287256068),(1802,1612349146650714147),(1803,228706942304350),(1804,824258248886730900),(1805,1724948483855409222),(1806,102762273745468080341295129),(1807,8265136760400524181693),(1808,1711436583582261277),(1809,208915598680141),(1810,15121652085187000624538223610226065412),(1811,13208440772759499759657),(1812,855785096552530073),(1813,9371990951566763622618),(1814,1878054926790713394),(1815,14899667097),(1816,126038375449184045097173033),(1817,14351949740946371952644),(1818,136903828127798),(1819,1085498367919390893),(1820,1711436584387567645),(1821,123709756711060),(1822,14094393464882962882622),(1823,1612398076529352807),(1824,14093884491596093153335),(1825,1720444884227678255),(1826,202317723713553),(1827,860287045637144723),(1828,1711436585125978189),(1829,14093884491596361588791),(1830,1085497266528575663),(1831,1607854893543809118),(1832,128657827389637),(1833,572019282264440900),(1834,227806659927695040259314491417),(1835,1004407183126167711),(1836,11363577187812761837597),(1837,574474002033287802400930152614),(1838,4103490942438558604681512558470662736918396932),(1839,106389641527148872808898592),(1840,1630372891680661546),(1841,139104060448981),(1842,1040455772025438319),(1843,16980336797),(1844,614089897011321410100292706461),(1845,1067481768373346498),(1846,995399983804268701),(1847,23891640325),(1848,5111756551216446610158013136617644),(1849,13020602547),(1850,1085497268139327657),(1851,927841590474686518),(1852,17114652847),(1853,17114579103),(1854,8781695141208057569449),(1855,1044951675071643784),(1856,132506252460252),(1857,139103993299125),(1858,139104395993275),(1859,102265387180183),(1860,130306960498860),(1861,3137883),(1862,1878060973500547109),(1863,828755250706063508),(1864,954870333856481429),(1865,69520023853916902279889046),(1866,123709957996697),(1867,16711606441),(1868,136905372393641),(1869,67708000215087108846911646),(1870,1085498367919587497),(1871,107605761446326966176481300),(1872,120960574726297),(1873,15168135349),(1874,57430913249739798144680103),(1875,140203504623791),(1876,32644797429120389653872681),(1877,11585118262331840045098),(1878,38387564223372725196677199),(1879,1896075923175522374),(1880,1711436585126027349),(1881,3137899),(1882,563012082405703748),(1883,1765472632016846924),(1884,1711436583582212125),(1885,195721459228708),(1886,13356357000570459742306),(1887,12986944728738600050713),(1888,64079857656643871470452887),(1889,1058467972988494019),(1890,1720444884227645487),(1891,71335294317890093301997764),(1892,14094429465085767172155),(1893,70124486750212318741995656),(1894,71335294344902343807885467),(1895,117269973957713831009583108),(1896,94569275646117),(1897,15385413319322950934635),(1898,1121500773102297254),(1899,1720444884026663003),(1900,140203504943311),(1901,17114685647),(1902,1076482920313839767),(1903,7010591510958326538409),(1904,9298167941526634266821),(1905,131956429430987),(1906,524942193886252037747258876040),(1907,195720318345284),(1908,140202632339607),(1909,102265051635863),(1910,945861152270337761181204209723),(1911,8191340768108593004690),(1912,837768498012176421),(1913,113811936993429),(1914,1053963822665654466),(1915,990909029164687507),(1916,4686036005155968368732),(1917,38387453497865138430525490),(1918,314470019054511214022663528498),(1919,986386185600532627),(1920,563008783803654212),(1921,13356212885382383886434),(1922,855784546461147305),(1923,8855247873140889280564),(1924,1873567271356948535),(1925,7047457964312231051411),(1926,106663500832919),(1927,9335137999664952705249),(1928,1085470876638748832),(1929,8302039257394988941488),(1930,9408852909016816779440),(1931,1085497266528452777),(1932,11031495253841127014404),(1933,1818831),(1934,66196215737755668879589533),(1935,1148544913472209071),(1936,140202699243687),(1937,7637866384454172639403),(1938,119860459299015),(1939,1139539913173852341),(1941,71939794188730202729169068),(1942,986405430141468826),(1943,210563859537958),(1944,123709890928812),(1945,1076460377775333538),(1946,77077839544019370745839802),(1947,1711436585058967637),(1948,6936791017816621031577),(1949,1067454278904684692),(1950,2292177235513468507785855307759638),(1951,130306423758996),(1952,140204377366702),(1953,8744603467186022228116),(1954,9334971335138765807764),(1955,136354945851538),(1956,103915929772194),(1957,121510733455532),(1958,1148545463832141990),(1959,132506654990502),(1960,2089298664070889265111775794298884),(1961,7600887321317233541270),(1962,145655974592827369775372087065332959723524),(1963,139101912670395),(1964,13691756731),(1965,139104395952309),(1966,8892398125847408255189),(1967,8670969634721742938284),(1968,8523224525002509721750),(1969,13355991186),(1970,626472924255425520687281299624),(1971,1080961228892078247),(1972,127006948999314),(1973,8781695141208057634974),(1974,1878069771338784859),(1975,127008827957394),(1976,855784546662473897),(1977,1148547112495603902),(1978,995412076083191954),(1979,1040440927007817886),(1980,7342702750563246543845719276347490),(1981,1085498917339250839),(1982,1076489519061254295),(1983,918835491201499284),(1984,113262516953269),(1985,122059079737491),(1986,72544183090872744565268586),(1987,824258248618221716),(1988,127008828219543),(1989,15504007351),(1990,1085498367919530203),(1991,6789190041979778793608),(1992,7010591510958125162646),(1993,114857251139427585899315380),(1994,140203907334319),(1995,104465886920857),(1996,17114652846),(1997,8560244127685068505224),(1998,860287595661549730),(1999,117111143178393),(2000,6936804533563641110676),(2001,1022418282630906004),(2002,132506252460185),(2003,121509256863925),(2004,1053963273782206618),(2005,67706856507944590485209244),(2006,8892371076208338976904),(2007,828762948562706592),(2008,828762948495548576),(2009,13208350698567593484329),(2010,1135019818724311220),(2011,9298194960917522522197),(2012,1139511873076895892),(2013,120410818715796),(2014,842270998262964375),(2015,1085491220154376405),(2016,842271547012087957),(2017,34156102471260893585268777),(2018,524943402849046212464709173394),(2020,114856808354489731648561244),(2021,15503605923),(2022,8707709974640019710116),(2023,76776087758510867172016166),(2024,228706942279783),(2025,38387453520383135225143337),(2026,104465887043750),(2027,15385080012813586153514),(2028,15503630499),(2029,846777347407757476),(2030,112162468438180),(2031,139104060408012),(2032,1612349146919657510),(2033,628949711139082007739427618984),(2034,102265185853589),(2035,7859231810341714550933),(2036,8855274894738653503546),(2037,1013431975909253305),(2038,5152326320066331323638861588832314),(2039,13208377722364716572713),(2040,1148531167496462499),(2041,9372063014105919160488),(2042,1062978719843868847),(2043,1135006073419169829),(2044,1711499815500619836),(2045,138554573144173),(2046,9298240000219713241181),(2047,120960977461407),(2048,140202632274095),(2049,71335294173754012357468323),(2050,72846451650958474199302349),(2051,460569311917199240846988468360),(2052,136353267695774),(2053,71032472495102539003814066),(2054,8707921672961711890605),(2055,995395035397914781),(2056,8191178623127234265239),(2057,999899734268461214),(2058,228706942173246),(2059,1004423127252713630),(2060,1085498367852282029),(2061,819747494782476325),(2062,1053953926456688786),(2063,14093884488297558556734),(2064,94909827262577441050689562),(2065,114856217815451453128179771),(2066,72846562340430115912769740),(2067,77077691974570931257827475),(2068,1603335349655412804),(2070,109413689368734),(2071,8670956115124821647541),(2072,1607854893342375998),(2073,120960977551455),(2074,76775644937549720843518036),(2075,1004423125105139870),(2076,72846451614928575588163759),(2077,9371954898027645567102),(2078,15101288646),(2079,64080005244108909296451736),(2080,14020642490993509113948),(2081,42207857228854686786719680753169031342),(2082,113262516879511),(2083,108864134676635),(2084,94905288791508336031121434),(2085,107603253202604875472871475),(2086,6936804533563976687785),(2087,1747458233507364940),(2088,120409812222110),(2089,4237314471934369254643708635904362918973587460),(2090,76776087785532469634416786),(2092,589330793994095836804391616658),(2093,990912328102264981),(2094,1058454777103835314),(2095,9298194964223439454301),(2096,8781713157804248031390),(2097,106663500767381),(2098,108864671596693),(2099,9150512908747482054802),(2100,136351656140851),(2101,132506252443807),(2102,8264997132316985073819),(2103,193529079644177),(2104,1139540462862434485),(2105,986405428530610333),(2106,9298010295745849467036),(2107,846777347407683748),(2108,7158192485145163088018),(2109,8855274923878597517424),(2110,13577366650333441122352),(2111,13208364209366475874383),(2113,9408848385625510125724),(2114,8117553791813754970268),(2115,71335294331400890976002211),(2116,8634067138823836876949),(2117,8670969634171584471212),(2118,563003836001329229),(2119,9298276034515498934340),(2120,14094393464882962882654),(2122,1116999372766601378)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475392 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245a323cd970469 0x3d2c06c83032006 0x103c61385850b16 0x25609280950796) (w 0x3d62466c32d17b1 0x234e4ae8d3909c2 0x198c3a981bb2011 0x15843108f8d1766)) (q (w 0xbf4491909492bb 0x1e7481290872016 0x1f5c3ed8729083e 0x248e2b090051eb2) (w 0x1f6c49181d114cd 0x15440c486509247 0xcac39049d19586 0xa1400747218d02))) (q (q (w 0x2f645c083e70c6e 0x245c794c153065a 0x35d44698f8d984e 0x4944ae800114ce) (w 0x34e47c648d3812a 0x299c5d98f591a46 0x4943098fbf0002 0x4944d2495d8796)) (q (w 0x402c2188a549767 0x11bc42583090616 0x36e402a88b90922 0x2dbc1b784771ac6) (w 0x8044a6894b0902 0x261c5d98f591522 0x49454d866913e6 0x25741e5856f155e)))) (q (q (q (w 0x2545158a4111a6 0x2e440f83468403 0x17ac4918587129a 0x299c00083ef061a) (w 0x7cc469895d0402 0x49451580951482 0x179c4994095955e 0x354c3698c41091a)) (q (w 0x241c5d38b6f10aa 0x80637c86691c4e 0x3ecc4b3852d115d 0x26ec483894b0936) (w 0xdbe5518a9b13e6 0x1cf433483b11046 0x28ac5518a770402 0x261c4dd89f31536))) (q (q (w 0x22d44b343cb8c26 0x208c483894b18c2 0x295439e838b063a 0x27cc54d8aa30402) (w 0x80630989871376 0x8045208cbf1961 0x28ac54d83cb14ce 0x29dc5578aa30df2)) (q (w 0x1f5c64f849a8403 0x1cf44f9898702ce 0xdba0b3ca9b1546 0xec441189071c4e) (w 0x2a6c551873d0cd2 0xdbe2cf81670c26 0x171c6208b6f1fa1 0x21e5caa30b0a))))) (q (q (q (q (w 0xf2c10048af9f7e 0x167c557809502ce 0x25660e81251536 0x2b0a45ac9bf1ebd) (w 0x24fc5728c9d041a 0x186c62e908d115a 0x29dc45a8a910c32 0x26ec4c386131b4e)) (q (w 0x564378866913e6 0x26fc73448b58296 0x248e0c3865091a7 0x233c1068bdf13a1) (w 0x2b9464e8b4b11ea 0x22b449f89391286 0x2a4462e85dd211a 0x26ec4c38a7711a6))) (q (q (w 0x564378866913e6 0x2a6c5158aaf116a 0x22d47a58e68916b 0x1de438a8d710e26) (w 0x2abc515836f012a 0x22d6309902486df 0x42344568e130789 0x22d454886190c36)) (q (w 0x27cc4dd898714ee 0x184c5338aaf0cd2 0xf1483988ae878b 0x5645338a2b0c26) (w 0x107c5c78d98878b 0x119c2318a5506fa 0x22be533841118be 0x22d64df81bf0595)))) (q (q (q (w 0x233c3288bdf0aa1 0x250c5728b4b11ea 0x177484688ad1272 0x29da2a8c66918ba) (w 0x22bc0d6855120e6 0xf1445a8a910002 0x1c546b8871302b2 0x2a6c4f989870ef2)) (q (w 0x1e243c986f11456 0xdbc5338aaf012a 0x80432983ca812b 0x2abc04a81670c26) (w 0x25660e8a9b0b3e 0xc0413f81fd0575 0x3c740334167880a 0x5ec1ae4201863e))) (q (q (w 0x2f64785800e86df 0x13a449a43c5865a 0x70423343cb8cfe 0xaea329c3ab0aa3) (w 0x418213ec1f704fa 0x1a044b180110ea6 0x22be08d88108f13 0x9fc6b3827d122d)) (q (w 0x59e38a8166916b 0x16042bc80cb18b1 0x308455f811a91a7 0x25636080949267) (w 0xc141cf840f08bd 0x258e0c5905292bb 0xf1a19ec33d0af9 0x3d6480549bf83da)))))) (q (q (q (q (q (w 0x1e24e8c3250862 0xe4c6054079864e 0x23042394b8f96ba 0x1e44da907897b3) (w 0x295262cc3931817 0x2e3e20f8423171e 0x96a691cc911a5d 0x392697c39f03fa)) (q (w 0x36b44524d67802a 0x3af26bacba71106 0x2c3c47c4dad961e 0xbf43a986589b73) (w 0x39a618689248cb3 0x241a75ec2dd07c1 0xdfc7138f0b9aea 0x3c76185866903e6))) (q (q (w 0xf9272bc1a91cad 0x14bc2504f5f8656 0x14be1048e15178e 0x2ac27c6c0d90b15) (w 0x2840664095812a 0x29d41b18a788143 0x3efe6988e729f67 0x12d42ca8e870b7d)) (q (w 0xd5a2cac65f0cba 0x164a0b9c17302ea 0x96a743c65d096a 0x8747c7492b9256) (w 0x3a847d38c0e9f1f 0xd8c5474fa79f3e 0x3e9c24a8e729f8f 0xce46a54fa79f3e)))) (q (q (q (w 0x422a6a5cb6f0f82 0x2546595003926a 0x3c9e7938e82a00b 0x38a4319863713f9) (w 0x402e18e8e2f13d2 0x3b1a812c5630981 0x7f481f502b8ab6 0x104c2fa8aef0bf6)) (q (w 0x2214100503f873e 0x13a46d742018296 0x1c6410080d520b6 0x104c3e8871715a6) (w 0xd541ae8321110b 0xb8422f50538826 0x3f741aa8321046e 0x2bbc0fe82ff1a5e))) (q (q (w 0x415e1cf84130bf2 0x14345a590332121 0x7f4347806711f2 0x1bc454d866903ce) (w 0x252c4098cdaa067 0x421477690738996 0x226c83b835514ce 0x1f445518d1b2066)) (q (w 0x1142098f2720ae 0x1ccc80286c5074a 0xe9654d80951552 0x3ee4764cec914cd) (w 0x2b4c38b88850402 0x2d2c20987d10e32 0x79c0fc868f11f2 0x104c3e886f1073e))))) (q (q (q (q (w 0x2b2a100c39f20a6 0x299c52a908520e6 0x40cc5f3907706aa 0x1f441008aa31a36) (w 0xe94209839f207e 0x2a6c55486690e66 0x80680280950d8a 0x19a43998cb7012d)) (q (w 0x33b43bf8549012f 0x25344a78481193a 0x221664e8c60874b 0x20a4d8c1c11361) (w 0x1f448024cb782a6 0x16fc61a808a9ddb 0x4a2045c5630b86 0x13842e1905b1dd6))) (q (q (w 0x1f442018b5d082e 0x5b45c0808a9e4f 0x6f4096812b01ba 0x22e38b8ad30bf6) (w 0x295424e8e1b1595 0x3c2b186cb0982 0x4ac6a381b91702 0x245c53380f90252)) (q (w 0x2d7417f827d116a 0x1142fa85f915de 0x309c55487330756 0x11410081251e4e) (w 0x1b1480289b10756 0x11404580951536 0x1b1480289b10756 0x37e470b408b812a)))) (q (q (q (w 0x22d433f83589703 0x22d62018aef05fe 0x385e16d81db046d 0xba4240883f04b5) (w 0x32f45c4894d040a 0x117a41fc6f32122 0x25a70dcaef05fe 0x336c4898481193a)) (q (w 0x386c2de84cb1dc6 0x2b2c20f8a670806 0x38bc1d28a5512ce 0x2a8c379883f0c26) (w 0x2a6c55487330116 0x1b1402283ab1362 0x2fa045d005012a 0x49481587cf1eae))) (q (q (w 0x2fe3108e86812f 0x25a41fc2430b11 0x30b204bd0050bde 0x401404b8ad30c42) (w 0x165c2db80b6812f 0x34624d8c329020a 0x2b2c4a68809103e 0x346618680c90702)) (q (w 0x26c661389b1122d 0x9f45338d1914aa 0x3a45ae82ff116a 0x171c2fc8aef0bf6) (w 0x80452090050d8a 0x2a6c04a8aa90e66 0x22c5098a77024a 0x1ec02789049a33))))))) (q (q (q (q (q (q (w 0x25344a5881f1aea 0x295404e83811596 0x26ec61389b1122e 0x9f418685c713e6) (w 0x2d7417f80e914ce 0x2bbc2fd8d19116a 0x290480286c50bf2 0x2aa439986690402)) (q (w 0x29dc0928a9b012a 0x411a03dc08b1426 0x138476385c3096a 0x4948028eed16ba) (w 0x3a40318fde81d3 0x1ee03d900513ca 0x3a659089050d19 0x27947ef84e120b5))) (q (q (w 0x49403d85f50b1a 0x52c69e407ba00a 0x1dfc3228b56896b 0x37e4492891d11aa) (w 0x2b1245ac30d1702 0x402448b82bd038a 0x16fc27381450292 0x184c30c861b0b7a)) (q (w 0x7164f989bb130e 0x712074c66901d1 0x2d2c3eb86131d86 0x159c2b480e911f2) (w 0x26ec25a8a67116a 0x1bc4399866913e6 0x34dc2df41c582b2 0x162425d8243074a)))) (q (q (q (w 0xe9653b87330b0a 0x2b4c2fd8057038a 0x25c548807b0de2 0x284c1008a41200a) (w 0x2a6c04a8aa90116 0x7b43f9882c80f7 0x390c3eb87d90efe 0x253c48e8b210ad2)) (q (w 0x204c240884b18ee 0xc3466d8913122a 0x156c28d8a670996 0x29dc3e78b5d0806) (w 0x26ec4c385ef134a 0x1bcc54d87330cd2 0xc4401440979546 0x1f6424d8bc5061e))) (q (q (w 0x23545a58b23124a 0x261c3f8857b091a 0x1ccc33489f31376 0xa655186f31536) (w 0x2c5c2508c8d1225 0xaec4c58267117a 0x26ec4c381e703da 0x159c5518a9b0e66)) (q (w 0x3d44166842c838b 0x2c3c3ec849b178a 0x23e457b8b4b1646 0x186c01481c50d1e) (w 0x19a44f989870c32 0x2a8c3798a9b0e66 0x71c7198b56838b 0xbbc240880910f6))))) (q (q (q (q (w 0x34ec5c4894d0582 0x714216c6f3197a 0x2d7414782ff0192 0x17d42fc8aef14ee) (w 0x26ec4c382390b8e 0x20b20e2caa31536 0x1dfc0f682cd19f2 0x2c846108bc50fb2)) (q (w 0x202464e894f123a 0x244c48a88130902 0x184c2de84cb19b6 0x1ccc4f989bb130e) (w 0x21f225aca910de6 0x30840e382ef19f2 0x253416084811012 0x12d465e8d3b1712))) (q (q (w 0x1bcc4f989bb130e 0x7141d2c3a51522 0x8e409280971522 0x290454d90050d8a) (w 0x1bcc0458a130402 0x254554807b1546 0x40142f780be812f 0xe4c1f18ec8817f)) (q (w 0x1f6420f8e1b20da 0x2bbc15682b30f8e 0x7b46f284a0838b 0x120464e8b210936) (w 0x159c2b481c5129a 0x32421686190052 0x17d45778a77051e 0x26ec4c382390b8e)))) (q (q (q (w 0x2a8c3798a9b0e66 0x25c05f83a51522 0x284c03d8aa30de6 0x22c54d8aa91482) (w 0x25436282390402 0x30c4824029a00a 0x349c160878080f7 0x22e4858ced0e6e)) (q (w 0xe2014c0291561 0x18d43f1409581f2 0x2fe21b902e812f 0x8aa0e2c06118a1) (w 0x202100c67f09d2 0x1982115c4490e42 0x6942cb42c1837e 0x11343f243a58c6a))) (q (q (w 0x4c639442d8eba 0x7cc4e5449b9736 0x12ee2db8998896b 0x3aa22dbcda52011) (w 0x16da330c31307de 0x400a2dbc441087e 0x3abc49f475d89ce 0x21ee7f2858c905b)) (q (w 0x6847f248b58b7e 0x1fa4ccc5bf0b1a 0x1702466c44b119a 0xbfc22e45c197c2) (w 0x26c60d087ec934b 0x2f8654c905f17c1 0xd72628c39f1efd 0x4aa639c39f03f2)))))) (q (q (q (q (q (w 0xb3a646c19b034a 0xe942cb8b0d1e6a 0x1fb21d2c7e705ca 0x139c49a4cf9887a) (w 0x34de3388da89a33 0x1dc269ec5431e69 0x41da6d4c087010a 0x19a451d4de583fa)) (q (w 0x140628090289d0f 0x29245188b571405 0x3abe08182ce9d53 0x1712763c16f00cd) (w 0x21c00b84e302aa 0x3bb629f84ec9d93 0x4022793c7e30051 0x1ea79ac43f0882))) (q (q (w 0xe94014407b8196 0xfec2e243a59e4e 0xdfc52043fb8b7a 0x345e2fa8d169e4f) (w 0x1eb4749867f20c5 0xe446cb831d03b2 0xe4635e83a483b3 0xe927bfcfe914d5)) (q (w 0x3ba42c94fe99752 0x1cac5534ee98b2e 0x20c812500387b6 0x20424d5005807a) (w 0xe9224dc07f0106 0xe941cb90258f66 0x29ac4ce8a2ea053 0x32945228ca51566)))) (q (q (q (w 0x26761c88fe90b8e 0x2672330c7030cc1 0x40941be9029075e 0x1464393499d874a) (w 0xe94361899c994b 0x2aac3998ab2933b 0x40a61708236a04b 0x3fa41c885951fc5)) (q (w 0x16747c180388723 0x1b0c4ce83908b2b 0x280a1c8cee9074a 0x3921d2c37f070a) (w 0xadc79d8355015e 0x21b45778bff133b 0x30641d18e670826 0x399e48785789407))) (q (q (w 0x70a7c1c00114c1 0xbfc70d84670876 0x17ec2fc839b16ba 0x25d47354aef95de) (w 0x164c23f853b1832 0xe461c8859707f6 0x171260cc1051d25 0xd5a70dc0171dda)) (q (w 0x39ae18487a715fa 0x396056816d01c9 0x3fa61d183ad1fc5 0x2a4c5458fc71529) (w 0x40ae1c887ae9f8f 0x28d453a89a7143d 0x40ce7d98a7aa05f 0x39aa421c8430281))))) (q (q (q (q (w 0x1c8a735c94d1012 0x27c1e3503f8a1a 0x1d0410a8fe0a08f 0x1cdc108869a8e83) (w 0x1a6e1d58dbc8423 0x22a26dec2b91d11 0x22479148a989ea 0x3c8e1c58fb89d13)) (q (w 0x161214fc4f5053d 0x1a046db4fb98bea 0x3ec61c98fb09b6f 0x412263ec67d18f9) (w 0x1c7471b5049861a 0x409e8138af8a0a7 0x34ba801c6972005 0x1d9c1154d2f85fe))) (q (q (w 0x402e1c7900a8457 0x2682197c569065d 0xe3c5d849a1861a 0x36462538d909763) (w 0x5aa82bc5832111 0x19d4108416b80ca 0x14e19880528423 0x3ce233ac31f1381)) (q (w 0x1947a249c180c2 0x1f1e3e38f649e73 0x25f20eec67d03b9 0x4c4bc497d8ed6) (w 0x3d160cf900692f3 0x23822dac31f0b69 0x24436f48e18866 0x30661948c188dbf)))) (q (q (q (w 0x40120e8c7d303a1 0x54c1e24037806e 0x39767228e5c878b 0x3c9211ece030479) (w 0xb743778ff50a1a 0xb764fe86af163e 0x380e6908d111eb5 0x2efc3f1863f05b9)) (q (w 0x1d7c04b867918fe 0xb763bc9002812f 0x2702197c311065d 0x1f1c6a444118822) (w 0x25f6226897c8f8f 0x95a4e0c0151831 0x17bc5774257863a 0x30663e98fe295df))) (q (q (w 0x352a1dbc6f5076d 0x7d45904d4b8046 0x177c2bd47078e0e 0x15745ea4f658196) (w 0x3fd648a882a97ab 0x225a801c5130ac5 0x2d6c03a5005875e 0x3e461cc8f90a00f)) (q (w 0x3e522dbc5b70fcd 0x16dc6d28bef1e6a 0x2fbe1898dec8b6f 0x368452b4ded8cd2) (w 0x107c39487209b43 0x329282fc7db0fae 0x13a4377506d8b76 0x1d9c142822b0cfe)))))))) (q (q (q (q (q (q (q (w 0x233427483d28457 0x54459980850c76 0xcb40a9802a87a7 0x112c1e9402b8456) (w 0xcb60d9864e8457 0x112c3f348cd8bbe 0x42061928372a0e7 0x3b82843cae10515)) (q (w 0x333c1ac86e32086 0x40cc538435989d2 0x447f883d2999f 0xc5c3fb43d38056) (w 0x3fc627385c29dc3 0x39565178e55142d 0x2d5a819c2890f8d 0x32e43e1490f921e))) (q (q (w 0x410e0ba81c29973 0x165c23f88510b89 0x1bcc52950898b26 0x110c76f509194a2) (w 0x18dc80b4edf864a 0x11f473f50178c66 0x21c77a5093898a 0x214408485c50b7e)) (q (w 0x16fa84ac5972112 0x214477ac5c51dea 0x2e1e4fe8b86a12f 0x3fc1ce89c101cd) (w 0x2e1c59840e7a016 0x39c25b85989663 0x39e07f839d0f6a 0x425a1cecbe11539)))) (q (q (q (w 0x164c2cb9089094e 0xe6c76f9016896f 0x21ae195886a970f 0x2f866d7810916f5) (w 0xf92805c107059d 0x88c1314ebd9d7a 0x1afc3d042fb85f6 0x151c49b876d060a)) (q (w 0x184428885150a32 0x17142de814b15de 0x27e483c84e3095a 0x38a45c38edf00f2) (w 0x10c44da9081064a 0x1db61cb8b8b020e 0x11923e3c7c71959 0xb5416d83e719a2))) (q (q (w 0x420440081df0466 0x1db419283971c52 0xe04657476d8862 0x2f8481b9094926f) (w 0x37dc69184350866 0x2d6c3b689750f8e 0x3ca4219800e95df 0xf125c3c6370c66)) (q (w 0x8d48318f290866 0x165c25384a310d6 0xbd47f643c58b26 0x3f1c37887290322) (w 0xc7c3778487199e 0x13a461382850dc6 0x36bc4ab8d930cfe 0x184c3b683b110d6))))) (q (q (q (q (w 0x2bbc5ad83c5170e 0x27ac57341919742 0x12da17ac97f1366 0x1b8e0c8876d1bee) (w 0x28b452b820f1f9d 0x331c3df4957953a 0x24fc16e890892ff 0x1efc54f8a2f14b2)) (q (w 0xbdc4ab85dd12fe 0x3f1c5858ffb05ef 0x2d6c3b68ba1199e 0x1b8c309819115de) (w 0x18c03087268323 0x13a41ac906d210a 0x41546c9867f06b3 0x25e421c89b5099e))) (q (q (w 0x1db606483468dc7 0x28ec5228f071485 0xc8c1ac90549213 0x370c7e943598f56) (w 0x2acc5168a57204a 0x1d1c2504957953a 0x38cc1098c950d3a 0x140c5728811117a)) (q (w 0x2ddc2c0803520de 0x159c4048c9d11ea 0x36845f7894d12a2 0xfcc1f885dd12be) (w 0xe743e187bf1efe 0x17744af894b16de 0x316a1cecccf1f8e 0x12741ce8aad194e)))) (q (q (q (w 0x252433380b920ca 0x17741ac8d930f5a 0x1b8c7f189571b2e 0x333c7e38fe916d6) (w 0x18cc30989751742 0xd660c8902b0c6e 0x28cc50e8f1d148d 0x40ec0008f851f06)) (q (w 0x280c59e8b5b206a 0xe765d0819106b2 0x158c28880631721 0x415425184c11dc6) (w 0x270421c8047099e 0x1ed409282f701ce 0x3fec38f8fe916d6 0xe7466789791f8e))) (q (q (w 0x184c1ac8ba11616 0x64481586370c66 0x64663a902a81cf 0x293a073c0e70c6a) (w 0x284217bca591b42 0x27321acca0d06c6 0x1ccc629439d8616 0x83c62943f1841e)) (q (w 0x19c436845038616 0xd661ac8a148dc7 0x37dc59e83c5096d 0x39c310902b18f2) (w 0x1aa42a186aa81cf 0x14fc29d86a6878b 0x1aac6d586a68f6b 0x4c008823492af)))))) (q (q (q (q (q (w 0x12c6258859292eb 0xee01d803d0d55 0x25e63678eb30fb1 0x25fe39686f30cd6) (w 0x255c4fe8b0d0d51 0x26d613d83e49367 0x270629f853b18f9 0x273613f87150dd1)) (q (w 0x1aa24f5c1511de9 0xf9a354c2db05be 0x15143534a03a10e 0xa9c1454a158a82) (w 0x2c3666587d695df 0x39a5bbcc310021 0x112478f4b879936 0x2f8631a8c749723))) (q (q (w 0x17142de81711d91 0x316e3b186ee9863 0x255a63ccd0f1291 0x39f2653c7b508fe) (w 0x18ec73d4cc78ec6 0x4c00886828c77 0xf601e90508d07 0x332e0088013001e)) (q (w 0x343e31d8da51a0e 0xe0c486841f1bf5 0x23ac7f787e5041e 0x2ebc3b88e770036) (w 0x6e5b6801311c6 0x238e21f86350fcd 0x343c31d8df70036 0x6e5ad87ad0612)))) (q (q (q (w 0x36ba475c6351829 0x23ac00d8ceb0026 0x31d4777401b8c76 0x6c31c808309c6) (w 0x18e45bf401b8c76 0x3bd2271cceb001e 0x2d427180170c6a 0x23ae31d801b0f5a)) (q (w 0x30cc3f185f31c35 0x2d427188eb0c72 0x6e3d6863b0036 0x2d63f1853f1ddd) (w 0xcac47180110c72 0x18ec3d6801b002a 0x19fc675803c8037 0xf600d863b0d02))) (q (q (w 0x6c31d88e30d05 0x31d405a403d807a 0xf631d803d0c72 0x18ec0078ceb1921) (w 0x64200dc03d0036 0x332a00dc01b0c72 0xf600d8e790c76 0x6c01e86391779)) (q (w 0x260048fb88037 0x32da01ec72b1a9d 0x139c3ae85c50cfe 0x2e4a05ac6390eca) (w 0x19ec3d641918902 0x101415483e489c7 0x3baa206c31f081a 0xfec2768ef500c6))))) (q (q (q (q (w 0x2a8c37c8aae8c73 0x1d768118a5e8d07 0x1fa475c43f1e3d 0xaea5b6c67b0cfa) (w 0x93e17f845d049e 0x34644758441163d 0x1d7c45586791e96 0x2dfe31a8d16963f)) (q (w 0x11925d7c14f1de9 0x16da5dec46120ea 0x36a44d845b78036 0x1d9c21f87ec9363) (w 0x139c58c80b49923 0x304415540b58eca 0x20c37585e901b2 0x264404484e71862))) (q (q (w 0xaae1bf8a548107 0x161a2f4ccdf0b09 0x11c261499181a6 0x129424244c38d8a) (w 0x41c45eb8f429863 0x11b458d88a8996f 0x332e40986e29637 0x32da623c1b1188d)) (q (w 0x41c468d872319fe 0x337e174907c996f 0x2aac51f83ef14c9 0x124445d88b29a1f) (w 0x2c44589446b88d6 0x17142e384cb1916 0x1da480481510b7e 0x2aa45c888fd0e52)))) (q (q (q (w 0x2c4a47ec01b155e 0x3ad44a089151636 0x17a2588c66b1916 0x132c58989130902) (w 0x152c58885c70b7a 0x1cac411891d0efe 0x345c55788fd1536 0x2aa4548866b0de6)) (q (w 0x6c2b7859f1546 0x4c01b45e98c6a 0x2c6e1d58d8a91fb 0x21ea5c8c6351591) (w 0x16fc2f48b911362 0x14ec0ee487b8c6a 0x77600c84ed1dda 0x13b629d847f1de9))) (q (q (w 0x34dc01e851f1621 0x24545c88a9b0e56 0x299c7c983ef1282 0x2a8c5548a41155e) (w 0x21ec2e385f51ff6 0x17a400d856f0b3e 0x2dfc5b38f92807b 0x2a8c554866b0de6)) (q (w 0x17a400d803d090e 0x1eb4190849a807b 0x17140a78b6d1862 0x16fc4d888b48937) (w 0xdec0d08b9a90f7 0x19ec3528ef50c72 0x18e667c88eb0ed2 0x16fc2de87e1196d))))))) (q (q (q (q (q (q (w 0x1f8a3f0d0570bea 0x8c24d8c5bd1aaa 0x33fc00a8f4d18a2 0x2d9e2e28eef1736) (w 0x53c5b68d9500fd 0x8c25b3c5c516ce 0x40742638e4704a2 0x77427687ed1e9a)) (q (w 0x3b8c2dc8d5515b6 0x12544d885f716ce 0x23ac38f812520ae 0x18e2092c4990fc2) (w 0x35543d685bd0bee 0x4960928cf9063a 0x208c22e891d19bd 0x1eb4394834d0696))) (q (q (w 0x16346688f470fda 0x2aa42df8ef71332 0x6c7cf8d17155e 0x1b3c265849a83bb) (w 0x1ca43b489152012 0x17cc64587e31282 0x23ac33581dd0b8e 0x2aa468b8aaf1ff6)) (q (w 0x18d40e285e91546 0x1ffa0e2c03d0036 0x1bcc5578b110a96 0x1cac43d85c70bea) (w 0x15bc2cf81c51536 0x2a8c5488aa90c6a 0x16f20e2c01b0bd2 0x354c2e388f91b5a)))) (q (q (q (w 0x1bcc557872b1d6a 0x49458587e11536 0x2aa40e284870932 0x18d42f4803d1546) (w 0x4966af803d8036 0x161c0928df31fc9 0xf431285eb16be 0x2b6c2aa865c824b)) (q (w 0x17ac31285bd024a 0x13a482c403d807a 0x18c030898d0e4e 0x7161118b24824b) (w 0xdc06e83d31745 0x3b0c56889910b0e 0x3ee42de803d09c2 0x90c2c340378b7e))) (q (q (w 0xde31a85bf006e 0x556042802b02a9 0x22d205fc0bf0079 0xdc77b80bf1b9e) (w 0xf476185bd09c2 0x4842cb40378c6a 0x2fe1c8858b0992 0x23f2090cc910079)) (q (w 0xf405a83d30456 0x21c2738eee83bb 0x9442b180be84a3 0x2c7c2fa85f303ba) (w 0x18d401b8121007a 0x8ac007403781c6 0x3abc2cb40bf816a 0x18d409080371e36))))) (q (q (q (q (w 0x19a441687be806f 0x309c32341218e06 0x77601b8635007a 0x7721a5cdbd1e85) (w 0x3b9a01bc0371f1a 0x299c5578a9b197e 0x12cc4ca41dd9482 0x1d7c5688fff1366)) (q (w 0xf458f88ab0cf2 0x3244008434d892a 0x18d424a803d122e 0x7721c8c01b006e) (w 0x8ac5548aaf0e06 0x121c01e8b7f0722 0x6c01b8635069a 0x2d605a825083bb))) (q (q (w 0x77601e863503ba 0x3a05fc02b017d 0x3c6c2cb81031922 0x40e31a81dd007a) (w 0x77615c82b71989 0x1a8c1ad85830b7d 0xc8439382b9056e 0xac3b3808120c2)) (q (w 0x126468b80b5010a 0x4022015c03d092a 0x125405a801b1b9e 0x40c31a802b007a) (w 0x774393402b806e 0xf431a8c90816b 0x1d940418f4a83bb 0x77477f800f1b12)))) (q (q (q (w 0x36430480bf016a 0x40c31a802b0646 0xae01e80370932 0x55404086810249) (w 0x197a01bc0850ece 0xdc00d9067032e 0x345c2f58ad11d86 0xf4015862516be)) (q (w 0x53c6488b9a8037 0x2b4400d8149204e 0xac31285eb16be 0x11417d401b807a) (w 0xc9c1bd402b8732 0x171201bc44d0452 0x16dc00d403d89da 0x20666084628037))) (q (q (w 0x1072041c6bb06c9 0x3d6420782b902ea 0x3e6a05ac45f08ca 0xbb43c040bf9dc6) (w 0x85469341038dee 0x526154828a824b 0x8da0a7c67d1291 0x8c20aac69b03aa)) (q (w 0x1cdc092417583b6 0x7760078974824b 0x6940d0803d1691 0x8ae07e85968453) (w 0x18d4471863b03b9 0x94622387e683bb 0x238c80482290fcd 0x34f43f142298c6a)))))) (q (q (q (q (q (w 0x8a65f086350452 0x18d41148ed903b9 0x8a61c08cb883bb 0x6e0ee801b170d) (w 0x296a0eed00f0751 0x40046b242fba05e 0xd963848e48869b 0x118a1c8c2670dc5)) (q (w 0xda21ccc2b30572 0x336a0c2c187030a 0x268452041878e5a 0x25dc51b43a994ce) (w 0x24142be43d394ba 0x126e3018bd6883b 0x1222264c5651511 0xfdc45288151c1a))) (q (q (w 0x310462a85010672 0x7b46108b6f0cd6 0x19a244cba71d76 0x143c276c40f1f42) (w 0x244426384c5037a 0x11722c1c3ab008a 0x21417c826313fa 0xdc411b45878112)) (q (w 0xdc62c3826308ba 0x98a2c3c6ff0f85 0x19a2dbc22505f2 0x143c2f4c40f134a) (w 0x129406d84c7098a 0x6940dc807f1222 0xeac022826101ee 0x424c5dd407f8d76)))) (q (q (q (w 0x160c26380df0a72 0x16dc03f82cf0952 0x1fe1d580450d76 0x103c03382ff06e1) (w 0x39fa07bd0630926 0x7e46048011094e 0x128c26241a58032 0x47c0d2906301ee)) (q (w 0xeac02280df01b6 0x164411a40f780fe 0x1a6c0fc80f90946 0xb3a0d2c58305f2) (w 0x3dc2c181a5094e 0x104c7e240f781fa 0xa20d2c1f90642 0x423c1aa40298036))) (q (q (w 0xb3c659863d1ee6 0x39cc83181f91f1e 0x244406d85e90926 0x3f436083ab008a) (w 0x3dc24386c300fe 0x39cc55b803884c3 0x8dc697806686e3 0x2241b880190926)) (q (w 0xe40fc8f8e86e3 0xdc416784ed0926 0x114130811f037a 0x3fc07c807f0756) (w 0x103c1aa426181fa 0xb3c25384c10aa6 0x39cc01c81f91f1e 0x36c08f85e886e3))))) (q (q (q (q (w 0x6f427645838756 0x160e1d585831222 0x1dfc7fe8651151d 0x1ca447d88ef123a) (w 0x3e8c0f3825305ce 0x47e33381ad023e 0x2aa454d86cd1545 0x161c49f8c9d04a7)) (q (w 0xd4c12d8205155e 0x47c488845d07d2 0x2b347fd828d0c26 0x121417c867f1a62) (w 0x154c2838157059e 0x160c03180650ab6 0x6425184c10a92 0xeac022826106e2))) (q (q (w 0x3f407c80290d82 0x3dc361807f1f4e 0x19042ad8b06823f 0xb3c4fe843f1a5e) (w 0x11f469884c10a6e 0x1b0c01480450f56 0x128c07e807f01ee 0x141c29984ee84c3)) (q (w 0x3a3a146c4b9090a 0x8da06dc3ab01b6 0x19c0fe8d2f1b0e 0xa342608493081e) (w 0x11400c84a304c2 0x1fc07b86c30052 0x164a146c0db01fe 0xb3c65982e78c7a)))) (q (q (q (w 0xdc40fc84b31f1e 0x11438f828d0072 0x3f407c86c10756 0x47c07b86c300fe) (w 0xdc625382e6851b 0x361223ec43f059e 0xa1c03380390926 0xff418f83e504fe)) (q (w 0x11461678451094e 0x137c25182610909 0x7e403380390926 0xbe4170825b1a5e) (w 0xeac022847d08a2 0xa406d815701fe 0x3e403f80f70d86 0x47e08f828d01fa))) (q (q (w 0x18ac130c5190c15 0x104c43685930f96 0x13046978282851b 0x8de0448537046e) (w 0xb3c32082f90ca5 0x3f407f8045046e 0xe4251828d0826 0x36c08f80f9034a)) (q (w 0x3dc36180291f4e 0xe4251859300fe 0x3e406d811f034a 0x14443e8407f9f4e) (w 0x130436085532006 0x166a07bc493098a 0x6947b1411f80fe 0x4a406880df01b6))))))))) (q (q (q (q (q (q (q (q (w 0x47c03f80450756 0xa41468640823f 0x95c35d86c3046e 0x19c0fe82ff0d36) (w 0x36bc08f84a301ee 0x36c6018413034a 0xeac09480d101be 0x1fc58d81b9008a)) (q (w 0x7e47c7801081b7 0x3d8c03f859881ef 0xeac09480d101ee 0x1fc58d81b9008a) (w 0x1b0c31e8cb2823f 0x47c6e486c10d76 0x301206dc0db008a 0x8d208fc0db00fe))) (q (q (w 0x47c07b859b0946 0x2c6c06881b901b6 0x1fc1d580450252 0x1140aa826280ff) (w 0x1eac24240db8756 0x1a6c110820281ef 0x1fc18283ab1f5a 0x3234127411f808a)) (q (w 0x47c15b82a9056a 0x3eb434d89f90372 0x1141d585b7060a 0x1f242058d10823f) (w 0x172453c41298f96 0x55637f8a871526 0xd120d2c5cf0659 0x222c6318249021e)))) (q (q (q (w 0x23e44818ad5100e 0x1c0c2c7410f8616 0x89c59a420383e6 0x1f3438c8d10846b) (w 0x93e3828ece846f 0x26d212bd04d00cd 0x171c2c242638656 0x2acc81287d68507)) (q (w 0x25240558c78851b 0x2acc30a8a868157 0xad62c78c8e8553 0x293c52c87331dad) (w 0x277c00d89fa859f 0x134439f86ce865b 0x2a3407e8f7a88a3 0x3ccc355447d9656))) (q (q (w 0x31e063857a8973 0x21b45968d1b04c1 0x16440d389568a67 0x162c28a85888aa7) (w 0x161e2b084c08b07 0x4c00780111b5d 0x465768236801f 0x4e18286c11a51)) (q (w 0x8de2e4856516a5 0xdea2cdcad30fa1 0x4409445b7960a 0x17a65b180008023) (w 0x1a7a2dbc4310b6d 0x18965ef87470a5a 0xd3220cc4190f95 0x1c0c6a0434d8c56))))) (q (q (q (q (w 0x3b6c5fe800e8c6b 0x216c651463999d6 0x75c1d3463b9696 0x344c03381dd02f6) (w 0x146418f8c89055a 0x77620487cb0f9a 0xe9e030817b074d 0x19c33a80ad1e71)) (q (w 0xc7c00a83a71ade 0x10243e587cd0a32 0x7742fa8b86874f 0x77620487cd074e) (w 0x35ba1d3c5170b09 0x3a323c7cd0c0a 0xb443ed444f889e 0x318c4cf42d18fae))) (q (q (w 0x3a333c0310066 0x24e234fc63f0c7a 0x307c37746a390b6 0x1bde2b28c648d9b) (w 0x38a2382c9e104d1 0x3f042e14709871e 0xa9c1834737a0b6 0x12ac041800e8e7f)) (q (w 0x205a3b4c63d0c7e 0x12a46d847e18cf2 0x208e5ae8460902f 0x3f241e985cd0eb9) (w 0x1d5c00743d39ff6 0x10d4231475d8eb2 0x157c3cb482d9eb2 0x5142e1487b8e26)))) (q (q (q (w 0x1e6c28386e6828b 0x22ae3a686790e26 0x1c9c45ac5170b19 0x1ad41cf8f3b194a) (w 0x12542c648e38c12 0x304c63983231b5e 0xe7c79d80571a26 0x1c9c3a68e7091d7)) (q (w 0x3cfc1cf8f3b18a2 0x19e44718cc711d6 0x238e2868c308e4f 0x30c4475c6d70d4d) (w 0x19e401d8495094a 0x1c9e393832101b2 0x23ee233819b0169 0x1eac6d78f690909))) (q (q (w 0x121628683230642 0x1ed43b9801b09dd 0x8942528c310d4e 0xadc39182ff04ba) (w 0x2dc424a84850e46 0xc843d5803b073e 0x121635d87270646 0x103c61888fb194d)) (q (w 0xc843d5803b073e 0x1c9c38f83050646 0xec47184850d76 0x1aec19183210f56) (w 0xc8c35d803b092a 0x95a01dc7ab0642 0x95e1cf8dc5081e 0xc866d7803b09c5)))))) (q (q (q (q (q (w 0x972242c67b1861 0xc82271c6b5060a 0x145c28c8ef71f96 0x2aa201dc03b04ae) (w 0x172452643218e5a 0x146443644ef9496 0xd5406a82b700ce 0x104c1cf83231826)) (q (w 0x1aac126846681ab 0x13b43d58f6902ee 0x3dd41ae835718e6 0xec1cf886d0a32) (w 0x1fc06a86bb0826 0x93621a800e81ab 0xc8e3b08763001d 0x29ba355c43507bd))) (q (q (w 0x3c9447547278c2a 0x30da286c6790a1a 0x1b3633c875f0d9a 0x7fa3b9ca1512ad) (w 0x97c00747b5856e 0x238e289872284bf 0x180607086010b11 0x18a42cc85530b25)) (q (w 0x23ae33d84af0b26 0x129447dc495097d 0x110421f800e91fb 0x19ce3398e2c8883) (w 0x245e2e688951a81 0x70a4a4c2871ebd 0x2f3429a417382e6 0xa3454e49579d62)))) (q (q (q (w 0x3b0c57c8dae851b 0x24de185893692eb 0xa2206bc0d71b5d 0x32b46a487c70e2e) (w 0x185466442898806 0x26367ac90328e2f 0x191a4c8cd1b0f95 0x2c7224dce830936)) (q (w 0x1bcc5c48b171872 0x1fdc43988c709ae 0x16ac72280a50a4e 0x22844098ced03d2) (w 0x1f5c0e7894b129e 0x1ccc5e5884b006a 0x9464e8565178a 0x296334848d091e))) (q (q (w 0x2a220e7cab91ec1 0x110c0db46478b92 0x101c1a88582836f 0x26561c98b8a86a3) (w 0x1bb24ccc7611b05 0x37424d0c6e90a7e 0x2baa4d8c3131672 0xc7c1f249b387de)) (q (w 0x32c46618af4936b 0x122c57249e18616 0xdfc4f049f98fe6 0x1cd483f877e93c3) (w 0x1dfe44a87be8e6b 0x1d4e3a88753001d 0x347c7b08f891cb5 0x3a44ac2270d6a))))) (q (q (q (q (w 0xb5c18346318c62 0x18c216bc46108ce 0x387c3e5462f8c5e 0x3a2c2d646318f92) (w 0x2ade64f8caa942b 0x3b6c7538c45001d 0x264620d89909573 0x9863e682610f95)) (q (w 0x192a568c4130f9d 0x1a9a57cc64f188e 0x1cb44a344b98972 0x2c1e0e08664960b) (w 0xc0c5e98d1115a1 0x104c5b084670822 0x3052588c1c10742 0xbf47d74b1f8c5e))) (q (q (w 0x344420a8f10964b 0x2ce61b18a24882b 0x1c925a4c43f08c9 0x2d7e28c82b71ae2) (w 0xa7a5b3c4232061 0x21dc46280770c3e 0x407a294c52904e2 0x132453d48c58846)) (q (w 0x2db672a8a448993 0x291201cc1010071 0xa2a080ca6b061a 0x5c473683e103c2) (w 0x3e5431787e683c3 0x2de05b8dae96ff 0x335c5bf842d089d 0x2e6e0f982369723)))) (q (q (q (w 0x2e8e04380850eed 0x6e45f0c7530f39 0x159450f4bfd88b6 0x15945384c039442) (w 0x1c9c5364c0994fe 0x309e3018b5c8e4f 0x1eca618cdd50b55 0x13447aa445988b2)) (q (w 0x249e7908926986f 0x296c5028b731465 0x88459a4c4594ba 0x2a2c70e8a3a988f) (w 0x2dca628ca0d14fe 0x191c53d48dd91ba 0x31ce18582368c8f 0x1d9e3b28767001d))) (q (q (w 0x285a581c63d1605 0x1a8c2d6435986b2 0x285c6398a588d47 0x285e54a8a7b1512) (w 0x1f8a5a9c30b16a5 0x36cc51e4c798c56 0x14644c64c899432 0x323e6568d49086e)) (q (w 0x351264fc009170d 0x26b45174ca3895e 0x32965538a45155a 0x119c22f819b1981) (w 0x5c0438bae994f 0x171480e80e2975f 0x1d7435640e3975e 0x282c1c08a4c975f))))))) (q (q (q (q (q (q (w 0x34ec4e28c6a996f 0x3ea424c876e938b 0x1dbe7a585850b12 0x2c7430b856d106d) (w 0x21bc40e87ef00aa 0x3dba459c8b31172 0x7cc48c40f981f2 0x4ec57349198616)) (q (w 0x83431286de95cf 0x241c4a582450326 0x18961078867111e 0xc2c334837f1c61) (w 0x1c5e2e687168dbf 0x318a58ec0df1f0d 0x77c7494c6381d6 0x1f2a65fc7ab06ee))) (q (q (w 0x1b32661c41301aa 0x19a366c679126a 0x118422f81770566 0x15c434649358a32) (w 0x2d32662c7a30f7e 0x7925a6c00f0ec2 0x331c5a641e58656 0x2d362ee8b568657)) (q (w 0x26a64d488e91b5d 0x33266748d931b5d 0x335e34f9073001d 0xfc651083f114fd) (w 0x2c7a146c2a90519 0x174c50f4b1f9d4e 0x540844cdf9442 0x5600a81568213)))) (q (q (q (w 0x36ba00bc01702ad 0xca46d7409d813a 0x2b60568dae82af 0x36ba057c0af1b5d) (w 0x3446d7415382a6 0x34e0698dae81a3 0x36ba067c0cf1b5d 0x5346d74105820a)) (q (w 0x51e0a38dae829b 0x55a06cc0d91b5d 0xc743844157864e 0x6de19281b6864f) (w 0x16da194c98d1959 0x19c422845b786be 0x1b363af86cc88a3 0x4172384cba1171d))) (q (q (w 0x19a439a498d82ae 0x43e1c1810e8e6b 0x40825c7cf310b09 0x418a674c18f032a) (w 0x27e267cc67b0cfa 0x1fd4347868d03da 0x218e431821893f3 0x33fe3d187a71ae9)) (q (w 0x345e18880c30689 0x6d268fc61b1d7d 0x39943eb41b58312 0x3a691c6130b22) (w 0x151472b846305ca 0x30a4697c2c1037e 0x1e84388871d17a6 0xc142b086c10026))))) (q (q (q (q (w 0x10f41c9845e9853 0x18bc22087e69a7b 0x351461582e69a8b 0xe5423242e78c5e) (w 0xd341734c2b8382 0x7b467f84fc85cf 0x339c5ad8a1c869b 0x37dc62288db15ee)) (q (w 0x2e8453285331466 0xb9c31c8a6314be 0x2e8424f4a5f81ce 0x127e5d48b3d16b6) (w 0x243a52fca5f14d2 0x23542bd4c45999a 0x31166228a3299ff 0x257c07685a3065d))) (q (q (w 0x220449b8ba1083a 0x1ea42ea894d11aa 0x3114064884b124a 0x275c4d18a33199a) (w 0xd7c53085650cd2 0x37dc52d8a051752 0x39c52e8a5f14d6 0x107459e8a46883b)) (q (w 0x291c107810e883b 0x18245318b3d19ce 0x2ea45348a331de2 0x28145d08a65093e) (w 0x298450e841d1bee 0x12ac81e410f96b6 0x127e0df8eea883b 0x43a2d1ce730f59)))) (q (q (q (w 0x365c06c495f965e 0x26a633c89a89347 0x15da087cc9b021d 0x9d40e945778d12) (w 0x28160f686908d13 0xdca50ec10f14cd 0x1d1c02f4a339cb6 0x7d434a405f97be)) (q (w 0x3c5a34ac811049e 0x67c00b43018602 0x67c00a4a478162 0x1d5404c4a47948e) (w 0x1acc2ab87968eab 0x6fc181806694b7 0x297e207846108be 0x3d4a530cf81064d))) (q (q (w 0x10ec0074a63863a 0x3e43b94a658872 0x3e62cc859301fa 0x3cc2271c1f909c5) (w 0x40874a698606 0x1e646bc877694d7 0x18a4316800e8f33 0x31160a88acc97bf)) (q (w 0x20b26a7c557001d 0x1e460dd87910abe 0xe726aac62f0fc5 0x1d6a6afc30b1706) (w 0x38dc798475b8ab2 0xc142b08f169b07 0x38bc6e4800e9b0b 0x1140158c970372)))))) (q (q (q (q (q (w 0x1a0c5d08d9a8057 0x2c0c66b4c978f76 0x18b46d14cd79a16 0x23ee25188fa9a17) (w 0x1a7c78d822b001d 0x1efc24382828457 0xa0e5d38b6f0d1a 0xdf44d94d878cd6)) (q (w 0x1ecc4af8ccd1462 0x29624afccd71752 0x293c6c3895f1fa2 0x26ce5a88a1a92bf) (w 0x325c5288b2f12be 0x335e218908092bf 0x20026c3c67b0209 0x3245364d898cf2))) (q (q (w 0xe0c5184d8b9412 0x3a1d2c3a51402 0xb948224a018376 0x412c1858a509b2b) (w 0x16126d1c4811096 0x19c798865d0a1e 0x34045b98a3e8a1f 0x2bfc57a4da59506)) (q (w 0x334001904695ff 0x168e33c85a2819b 0x34126d6cb6f0c69 0x170c619800f1ffe) (w 0x23a44ba8153036e 0x409454e41b79002 0xc946c981b692eb 0x3a5c0ec907a836f)))) (q (q (q (w 0x7664d4801b155a 0x13a484287371f75 0x7666fb81d91b26 0x2c3430983fb0b2d) (w 0xf2c18e87291a1e 0x6c5568d9309d2 0x3a5c12c43cb9556 0x165c2a086371662)) (q (w 0x23a46fb8105131a 0x171c2fa8f4b0796 0x17cc4e841d983b2 0x7660ec81b7836e) (w 0x329a12cc2dd153d 0xb766898dbd0566 0x1f943f1843f0d3d 0x16621fdc7290797))) (q (q (w 0x326c1ed4737820a 0x26341fd8aac931b 0x26a63b48ac887f7 0x263439483cb04b1) (w 0x329212ccc9b07f6 0x3640a743cb8616 0xfee3d5867d0cf6 0x2aca4c6c0d906ad)) (q (w 0x2a224e8c01b193e 0x15bc3df85d3170e 0x1bd65538aad0dea 0x291452c83ad0795) (w 0x13245d48b3d0f66 0xf2e2b786f513a2 0x119c0cd8d8d0385 0x1bd61d1841308be))))) (q (q (q (q (w 0x3fbc36fc6df120d 0x2a7c53d8b3d14b2 0x2d6c5178ba9148a 0xf2c64d8aad154e) (w 0xf2c67d893e8797 0x2ea45228aa7155a 0xf2c5ad8a2e8797 0x1114221800e8797)) (q (w 0x24073444387be 0x1bb429f84ea8013 0x12f438544458dd2 0x19c0be81790cca) (w 0x11942308fb50562 0xac63dc83af0382 0x28bc3308ba11559 0xf2a25ec10f14b2))) (q (q (w 0x12f45598ba115b2 0x2e8400883ca897b 0x2acc1988fec8a7f 0xec429f8ba10e17) (w 0x2d0c5228697097a 0x12f664d8a9f166e 0x28bc55986610e15 0x29645568c9b153e)) (q (w 0x1af41e58ad9167a 0x3641ad44bd897a 0xd4618f868106a2 0x29120d0c1a10029) (w 0x20b225ec4bd1752 0x324c52c453f8376 0x6460c8893e8cc3 0x18d2385c1e50f59)))) (q (q (q (w 0xe5c50b41918322 0x2ab444b900506fa 0x2a2454f81f30322 0x32aa44bca9501ce) (w 0x219412289070ef6 0xc2c1078d751232 0x19a40f98a590cc2 0x37dc5b64661953e)) (q (w 0x132425e8a950c8e 0x2ea464d8a7b01ce 0x40421882888c8f 0x132453d86610c8e) (w 0x2e841e58aad01ce 0x291464d88971566 0x326451784bd1752 0x4065178ba9148a))) (q (q (w 0x25dc08781b71385 0x64457b8a891282 0x12f454a87031726 0x326c54f8a2f03e6) (w 0x4045d083cb155a 0x2aca0dbcba9148a 0x2e841e581b70c12 0x2fcc75841018202)) (q (w 0x2a0c30a8a8e836f 0xaa41b18a7e8513 0xa267e382890c2a 0x3ad42bf809f0fe9) (w 0x13d424684d6813f 0x63456188b1013e 0x1f5c3ed82d10e72 0x24e45a5893f1012)))))))) (q (q (q (q (q (q (q (w 0x27e2d687030f7e 0xd8c3818fb70f7d 0x1c3456086d28553 0x6434084448797) (w 0x12f653288e6888b 0x288451b805314b9 0x2b3c07d837480a7 0x51427480b681f7)) (q (w 0x1f320a2c17d02f2 0x16aa264c7c915da 0x14b625085270a5a 0x422323c31d1fb5) (w 0x4265648b2b034e 0xa2330c3ed078d 0x2d6c080477b8d6a 0x36244bc01b10cb))) (q (q (w 0x27642c548b19b26 0x248471448e7892a 0x3932490c31d13d2 0x7042a884651b7a) (w 0x1ad474e455185fa 0x1d4c6758d549387 0x21cc1e349d19be6 0x271c1c289ca942f)) (q (w 0x27ea517cdf716a2 0x2dbc5da4a4586c6 0x12d253dc9ef14bb 0x29ec5178b2916a2) (w 0x325a25ac9f31106 0xe145034a2f8d8e 0x142466f82b111b2 0x169c1e18b51083e)))) (q (q (q (w 0xc3419883b102aa 0x21e444183ef0f76 0x159453a8cd90aca 0x200c1a342b196de) (w 0x29ee4418ba703e6 0x2a0c53d8b511805 0x19a445282b114da 0x29ee1f7830d06c6)) (q (w 0x38241e388751e31 0x37e427e866d0d0e 0x21e444183ef061a 0x1be4386870f096a) (w 0x29c440d8a7e8cdb 0x1be65b783ef14f6 0xd0c510837d1b01 0xc345048d8b187a))) (q (q (w 0x2a0a53dca6d07de 0x29ec3dc86b1176a 0x1f1253dc88316de 0x260c4db85d30cda) (w 0x2dbc1f78a750562 0x1be453d8bb51c1e 0x382c28442b196de 0xd0c59483311302)) (q (w 0xeb4336c3ef061a 0x220c6fb82b106fa 0xeb41d7866c8563 0x30f451443ad86fa) (w 0x1edc35886b91a02 0xfbc18683ad176a 0xac4073888316de 0x19b41c28a1e875b))))) (q (q (q (q (w 0x1ac43dc8b5b140e 0x220c5b78bb514ea 0xac61d682b101ce 0x1bc1d6c0710281) (w 0x3aac59488290cdb 0x294c68e84230702 0x1fec0ec88771092 0x2d1c2f18a831032)) (q (w 0x3fe45478d011306 0x14145da811b18aa 0x2dbc1f789770f86 0xac425a88791106) (w 0x1ae61c08ce283b3 0x2fbc75580a70cd9 0x9cc755466d8846 0x2740a08071084e))) (q (q (w 0x184c33689b311d2 0x21241e3812f0b7e 0x1a1c40c87fb10ee 0xc3401181f303da) (w 0x358c5a384b510f2 0x80408d86c70a0a 0x1bc41f787c30b8e 0xd1a139cb6f12ee)) (q (w 0x220c1868273108e 0x1f0c2e381d90562 0x2dbc4bb8c9707de 0x292c74c8a2084e7) (w 0xd1c0668381070a 0x220c1f7830d11b2 0x2882336c56f10f2 0x20c433681f316a2)))) (q (q (q (w 0x25cc40c87fb10ee 0xac425a811b04e6 0x14146b18b4703b2 0x325c36383ef0f86) (w 0x288a139cb6f12ee 0x2932336c1f316a2 0xe141bf8a0b1bfa 0x3a643dc8cb68df3)) (q (w 0x236437c8a230d7e 0xfbc0ec82730cda 0xe044ff41d99106 0x9ce19883a51436) (w 0x38242eb870d0f89 0x19cc75582930392 0x28945108d1d0846 0x21e45b78a1b132e))) (q (q (w 0x9cc5948b3f096a 0x260444183ef061a 0x9cc1a180b91c76 0xc3459e8b511bee) (w 0xac4597888307de 0x2a0a0ecd00703b2 0x402149ca8f189a 0x2ed4556410196a2)) (q (w 0x4060ec8b6f0202 0xa4a0ecc1d9112d 0x7641738ba10e06 0x4060808b6f12ee) (w 0x2dbc1f78dcd0f85 0x11020ecc01b0202 0xa4e3a787e51db6 0x169c70681c92091)))))) (q (q (q (q (q (w 0x9b409c8ae68563 0x12d443c8eab17ca 0x4e608089871376 0x40455189d103b1) (w 0x26ec4c38ac4874b 0x117c7da80b48cdb 0x25dc51783a4816b 0x33ac7fc43a596de)) (q (w 0x1afe1f78b6f074a 0xfbc5b783a51ff1 0x1be676d8d44874b 0x7660ec86bf074a) (w 0x1be21d2c75f18f1 0x3aaa35fc62b1922 0xac474646f980de 0x1f0c4bb8879061a))) (q (q (w 0xa5a158cb6f07de 0x6347558be5075a 0x15cc06188a50282 0x1f0c4bb8879061a) (w 0x174c5b78eb907de 0x20c443b80cd078e 0x13f43fd88191092 0x12d443c830d0236)) (q (w 0x5944bb85050042 0xd1c5b783ef0f86 0x325c363888307de 0x3361868b6f12ee) (w 0x2ec4dd8b79115d 0x40425a88a5019a 0x5944bb85050042 0xfbc1a38b6f0f86)))) (q (q (q (w 0x1b2a066c883061a 0x30cc3c4800f020a 0x50454281810402 0x21242e3812f0b4e) (w 0x162453b41658ff6 0x2e408080cd0ae6 0xd1c5b787c30b8e 0x336441830d07de)) (q (w 0xc1453280b51b09 0xa5e058859c816b 0x1bc43cb8751192d 0xeb62ac8b6f12ee) (w 0x1bc40148d77192d 0x1e741828a2a8053 0x4e4551875303e6 0xa454285d91c26))) (q (q (w 0x1f0c37885050542 0x12d45b783ef12ee 0x147404380cd0046 0x15641d681011376) (w 0x4e63bd82808053 0xa0651586f11b09 0xa043e285c7108d 0x284c1a180c914ee)) (q (w 0xfbc18681011106 0xe4c05a428196de 0x29541c08280816b 0xcc41d88a2b016a) (w 0x40450980290f76 0x1ae2014c0cd03e6 0x29c0a080a319d2 0x21e419883b11a3a))))) (q (q (q (q (w 0x12d43fd88490202 0xfbc3e185050542 0x3340118b6f12ee 0xf1c04e81648147) (w 0x1a0c0f68c550402 0x29541c9825d043e 0x1a1c18288a50146 0x206443b81f31456)) (q (w 0x2a442cf81391ac6 0x21e41868a131b9a 0x1bc401181e7096a 0x14142e380cd0542) (w 0xa44bb83ef0f86 0x2aa45b781010f76 0x1be2014ca5d0202 0x29c0a08071031a))) (q (q (w 0x21e41868c55078e 0x206443b87fb1092 0x1f0c28284b50046 0x2dbc4bb82a107de) (w 0x107c5de4071819a 0x2a441e1837d0382 0x5642f1815f00b6 0x1eec18683310762)) (q (w 0x40443c888307de 0x22942b980a080b7 0x7cc34383870686 0x42c441830d0846) (w 0x16c3fd889d1062 0x141415084b50052 0x2dbc4bb83ef0f86 0x2292051c0cd0046)))) (q (q (q (w 0xc3434382b100e2 0x12d440a81011376 0x141406682a10046 0x2dbc4bb83ef0f86) (w 0x16c0518eab0392 0x21e45b783ef0f86 0x2ac4011c029019a 0x19a014c10103b2)) (q (w 0xe7c5f3405b85fe 0x28e13f83e480e3 0x29e0dd865b17c1 0x95a05ac84f0c9d) (w 0xc7462740cd9ce6 0x42e16182ee8203 0x3df209cc4950b15 0x1adc4f9415f820e))) (q (q (w 0x7665ae8d7c82cb 0x1c4437387970a0e 0x1f82100c6790e9a 0xc2c5cd421f840a) (w 0x277c4e989cf138e 0xdf41d789db13c6 0x2b6464f8b43166e 0x5944f987b10c12)) (q (w 0xa860b287e08503 0x7cc048808d048d 0x35c40a5850c8563 0x275c1f28b150dd2) (w 0x8141588867096a 0xa044fb86790542 0xa860b2874d139e 0xac44eb802910cd))))))) (q (q (q (q (w 0x2c5423f820503ca 0xa044fb854f0fc2 0x100457442ef82ca 0xeb643384b513ae) (w 0xa841d6821f0561 0x27dc0b2867905de 0x87e3a689cf0502 0x275a150c701148d)) (q (w 0xac443384b51b12 0x27dc0b287e1040a 0x1aa40ed82310502 0x59433c82390fc2) (w 0x420210fc21f139e 0x8144e983c514ca 0x91c4eb837d06fe 0x247443484b51b76))) (q (q (w 0x19e4048808d123e 0x27dc4e781f302ca 0x27bc38187870502 0x27dc0488093043e) (w 0x2cdc4f9408d8502 0x236046816582ca 0x339a10fc6f30f05 0xa064f78dbb1782)) (q (w 0x2e844f78259043d 0x24c3a58869123e 0x12403482f50122 0x12c036804d00d6) (w 0x27cc1be893c843f 0xbbe24a85848563 0x23417a8b2f0501 0x134035804900d2)))) (q (q (q (w 0x273c158804b00da 0x2472046c9f302ca 0x24c38187871b5a 0x278c3e9832d0122) (w 0x279c5228ba113de 0x1b4024804d011a 0x27bc034806b0096 0xb9c52241659742)) (q (w 0x13404689e702ca 0x1ac025806d0092 0x5965d089ef00d2 0xdf40f98ad9043d) (w 0x87e0b289f70f66 0x87e10f8ba9139d 0x3522140ccf51da9 0x32c44eb82b18de2))) (q (q (w 0x274c14089cf00ea 0x19a45e28cab040a 0x247c64e84810472 0x1ccc722891b1696) (w 0x5944fb8ba113de 0x124026808d13ce 0x1a4035804b00da 0x19a4655883880eb)) (w 0x27bc722891f193a 0x13404689e71742 0x1ac025806d0092 0x4980d2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1144037462735388731),(3,15089733908562725355524),(4,139104932905179),(5,32644797429122588878479401),(6,16175161575),(7,13825851550),(8,139103993340091),(9,132507124900009),(10,981874339568910491),(11,981891931754954907),(13,2089179),(14,1062978720179380399),(17,1878070871990951989),(19,8818399453978650075290),(20,229256563482677),(21,1085495065827418265),(22,14647174186978827886626),(26,196819494387719),(27,1148518522038804630),(28,873798943896756375),(29,1067480119575486633),(30,1053964373293850778),(32,17716936713),(33,17717067785),(35,11275534473),(36,136896579969041),(39,11363460092572981239833),(41,72543592795062385859616858),(42,15089778950057228369924),(43,139104127639741),(44,3449113),(45,112162065686684),(46,15348263060567642005554),(47,14094924830806597451855),(51,13691617436),(55,1342130966160039973),(56,102816485286052),(58,136897720819729),(59,14942214005766452543494),(60,855785096552456355),(61,25692219556204164505796614),(62,8781713157805590405283),(63,12148088985),(64,67708000215087108511219864),(65,1071983718196175017),(69,1914091971288031279),(74,106663500783767),(75,17114685671),(76,17114710203),(77,140203907702971),(78,13020446739),(79,258919540119640827959722346226534492574964952500060164),(80,10182981076687983411221),(81,8670816494189718904986),(82,8539208914063286591853024137355333),(83,72846488553453821007102113),(84,127242468005662085500534803),(85,524942193923226597285644402839),(86,106663500800149),(87,106664641708181),(88,106663500800151),(89,819753549076562071),(90,106397868842561390946910240),(91,7158138430403755819156),(95,72544109475050830102577288),(99,12544200348022960529433),(102,959378883836551337),(103,873787398689071253),(104,873797844385079445),(105,959373384130699413),(106,1139541013356257449),(107,959373384130732181),(108,959373385405841557),(109,70126183859674299409703065),(113,4746633558828481335659063636344984),(114,116558635663509),(115,136904634491092),(116,7220805245081456353340006162628614),(119,93696436745360302324047897),(121,1252017190694215698),(122,1252030385236402194),(123,909835989534924979),(124,127558852591769),(125,69823066997088299727077529),(128,103366375415956),(129,13577312605488443400233),(130,106664910143639),(132,127005808156824),(133,115463631965613179963539496),(134,810733705035440277),(135,16711630906),(139,111232391533909935881830440),(141,208915598319661),(143,8892375605648972652697),(144,4612194985665333264454),(146,1612350795918270511),(147,100616052613268),(148,139104060448955),(154,1878059875398467634),(156,14295785620),(159,10404224894390134603803),(162,4766908531723662293540040319647894),(163,873801142919995547),(164,1053937981793280162),(166,873801142920011931),(167,69823841733316148160954516),(169,986394983572717723),(170,1135030266031145053),(171,13020618931),(175,1076489519061459095),(176,1891580569482674205),(178,136897586602001),(179,8892389092256921264297),(180,130869614444426742494085140),(181,8892393595856011739300),(185,67706635115487758793293976),(186,819750801170038951),(194,11437233557518980227103),(195,1630372891680661578),(196,210015244001311),(197,208915598368813),(200,4612194981816639905828),(201,115463853326510728799469599),(208,981889733067243675),(209,122608030015637),(210,12986944728738532925465),(218,14094609578827983323160),(219,1724947384008138837),(225,1008894837821505688),(226,1148518522240229545),(227,195720317820963),(230,1342104577746755623),(231,70126220825224439517225110),(232,9150157052351189786665),(233,128451984121095870547787811),(236,139104396075212),(238,139104932552885),(240,579422738547701204470283468957),(241,71939794188730202393526444),(242,13020651699),(244,12765570287955625025562),(247,11363460092572981370921),(255,94569275629730),(256,1139543212648366311),(257,127244054709397895025958953),(262,1612358492499599401),(264,1612350795918204963),(267,10846928735012546469922),(268,10847144907794660253730),(269,752757008528485587979675664392),(271,136904297488401),(276,309512817329053221160864653332),(277,17114185881),(280,819750800968704162),(281,1035923583082487970),(282,127008761110697),(283,240187873819958729394325061657),(286,4259959620605676836568078430263458231425744900),(287,14094897809208430526543),(288,1085491220020043936),(289,98966449619093),(293,1720444884228071486),(294,113262516986030),(295,14315182367881767813124),(296,140202632241335),(297,13208985781440727531558),(298,2535581006037317224051904484605958),(299,959378882964111529),(300,136905305702511),(303,571996610686721521227194974366),(304,9335061427474560155804),(305,846779545894019226),(308,11437553315291949621270),(313,819747501359177781),(316,918838790138970266),(318,71335294173751263377039523),(321,1878118150991347810),(324,628949711139082007741574668383),(326,945862966101816062494175625313),(329,17114734827),(331,999907981947846811),(333,819742003801809045),(334,1657386792661942317),(335,1486240109874995269),(336,981889184720707735),(337,269893900405549592242462785540),(338,118479416146543790858043398),(340,940910600670008859013879308373),(341,1116992766971650089),(343,1080961229026295973),(344,16980074605),(346,4612172440176251281444),(352,1013431976714698909),(353,1720444884227596335),(354,10920972421984172711972),(357,132506252443808),(359,945862965289898050143017197622),(360,210015244501039),(363,8855283933277144285344),(366,76473302856244060489187480),(371,2089185),(375,14765695171),(376,1369155862660497452),(377,1369155862660481064),(379,9372081028507381448758),(381,594275298788421643018084974648),(384,1085497266528428201),(387,1080961229026328744),(400,1117024657506951275),(401,131407411994782),(403,104465887043737),(404,1139547608614158523),(405,8671014676765800210590),(406,8456454161),(407,15975263202939601338387),(414,102761830983068566870712357),(421,8744752085973725454484),(422,1878047777616207907),(424,581900432863578635952985645220),(428,9372081028507381202968),(433,69827377897575),(434,1711436585461522509),(439,8154307658476785270941),(440,2089167),(456,13356212885382383886439),(460,130304879992992),(462,11363577188362450542617),(466,140203505017057),(467,130306893586637),(468,74960263815619088436625428),(474,1531274456545533971),(475,948299853193923863182257569851),(479,132506252443855),(485,563003835665784909),(487,1121499673456427156),(489,7707939643711617854788926981963901),(490,209465354575908),(493,1080992568865448047),(501,16712081591),(504,38219726860096168174166929039683936306),(508,188185324230183448801647394820),(509,8523418196279563821224),(515,112162871140533),(518,7527113854721228750996),(519,13691756725),(520,99517077889177),(522,9335137992517120098464),(524,139104060088493),(526,15503991003),(533,117572721930475793989894150),(534,140203907276975),(535,11476992165),(544,17114448063),(545,7600905337914900496554),(546,8707921668563799457955),(551,1148531167496429742),(552,13355929156956256428111),(556,139104932864213),(565,378345254753460293),(566,178126521458757),(569,179226771349575),(571,1603350193733214249),(574,132506655146137),(576,3449189),(577,13171245517045613633572),(578,127007150604483),(580,8458074322074875739739718055673860),(584,1459212463857246274),(589,139103993340085),(591,1013412181545541783),(592,179225630400578),(600,15503966415),(603,1053964373293711512),(604,70126220951332925597876386),(605,67405768890801585246396594),(606,8301962678058911924377),(609,614090803521164625594140655768),(612,139103993299131),(615,855785096552505507),(625,72846303856305310170136739),(630,7527100343922078220436),(631,8265123229802445840438),(636,7343049350197241128486661276581930),(640,195719647174733),(641,314470019238834525277763575849),(644,954862088324022309),(647,1013431976244641948),(657,1657386792527847503),(658,13208440770558865891363),(660,172879228499638258845803380607088704225286),(661,1333096279584350215),(662,104584111088182681240395842),(663,13209336986883840090147),(664,1040435979809603753),(665,76473413581746148623417525),(666,1531292598890307604),(671,1013422078895194271),(679,1085496718383702214),(680,72846082662024456281907353),(681,8560329705974935437463),(689,1080987069898670284),(699,762600988545306953025147281458),(705,14295867540),(707,1085491218543575176),(711,15532644931812305838116),(714,999907981948018850),(717,1139539913106489500),(721,129208120000693),(730,70729097265500169176367258),(731,873801144329355414),(733,1135030266232471725),(736,14020606462196490149980),(756,76775054542658520262819899),(768,123709353795741),(772,16980467925),(786,566250962322759596926608412179355490615302),(791,140202833862830),(792,9335115473969026334924),(794,1711436585461620827),(796,2089195),(797,8377100688286760867958216534483026),(803,103366375415972),(804,20771479618803674140389415926234136580),(809,1013413282063917209),(812,8892389113150460780705),(816,52178243255080958149180773441946755098),(819,1396215943801511943),(822,614041835974208503625103327248),(825,1878057675569782834),(826,71637488735172821102379162),(827,8781690634857772146863),(833,138555110015085),(836,578529539658616447770048764928558920663075),(842,7870456373679777930733653311225860),(845,1044931881915941017),(847,17114587310),(849,14056842373115293614106),(852,1044962122311000235),(853,846779546229620895),(860,38386863026392951834222614),(863,17114685665),(869,100617059377302),(870,9408897950511454011578),(873,1603350193397997645),(879,13245721568272628228137),(880,72241988714110318246510746),(881,13355938164705535516714),(890,9335174020761698828440),(891,37782916801080430097506354),(895,1008926177526521949),(898,11437553335083360256055),(899,1603343596663513133),(900,76473450340096064543514683),(901,15168192699),(907,4686036005156035502171),(911,138554573168874),(912,1071985916682657955),(915,8265123246297402040404),(922,13578415989046484197455),(923,108864671768738),(927,1080961229026320552),(928,1612347497383387183),(937,132507192090782),(938,140203907670203),(941,9408924974859540881584),(942,132507192058014),(947,140203773485214),(948,1148548762367156393),(950,93090424327064095132254233),(951,128657559036076),(953,8560329705974935371934),(958,15503646873),(959,37782916783066031587999818),(968,8892407127548030836895),(972,628946386445522133719029514414),(980,237501088940082),(986,130303403532450),(990,120960977551519),(995,1139547607674609832),(1006,4685968447312394436646),(1008,1085496718383702182),(1013,140203907596463),(1015,14351864145614343290884),(1016,3984938119419493122068),(1017,14499438098204019703812),(1018,1769969080590188548),(1019,14647012050793696116740),(1020,14942159955973048942596),(1021,14794631044877875544068),(1022,15089787958356128956422),(1023,4612194985665668808784),(1024,15168135351),(1025,1603328202158407701),(1026,3514709),(1027,3547433),(1028,3449173),(1029,8523395661787611512982),(1031,3252489),(1032,14315015698961427202052),(1033,3416427),(1034,14610163604140780027908),(1035,1085498367583994063),(1036,14942204997467551956996),(1037,1711436583985127484),(1038,14351918195407746891782),(1039,3449141),(1040,14610172612439680614406),(1041,1139522868662960288),(1042,130869835760325128897200163),(1043,8892186430823445373088),(1045,233103042428978),(1046,918837140133249183),(1047,3252501),(1049,3186967),(1051,104575662488404121520398365),(1055,990909028090732696),(1056,3514649),(1057,14351972229807048187922),(1058,3219739),(1061,231453774987314),(1062,235302065684530),(1064,100065961246871),(1066,1878054926387961875),(1067,3514715),(1068,3547451),(1069,3383643),(1070,1117021365884412015),(1072,3252519),(1073,14905428604010761609250),(1074,17047691390),(1076,3449129),(1077,15772115107),(1078,16980345013),(1079,3186987),(1080,3219755),(1082,11363577187812560371741),(1084,3416379),(1085,8892402629447505420493),(1089,3416373),(1090,1896085269292834854),(1093,3547445),(1094,13245041498890372005926),(1096,3615976216347537866788),(1098,8892371076209278599337),(1101,102816485245081),(1103,3383611),(1104,3416411),(1106,229254751731762),(1107,210015244394575),(1108,1486237360290619461),(1109,8892389116999288594608),(1110,4612149942521025634345),(1112,8670929080881868193941),(1113,2121217031292210508619400947748094243642788652831612125188),(1114,1067474072261730452),(1115,3252549),(1117,213860246675522),(1119,3252551),(1121,3187019),(1122,115457101728133599696740407),(1124,1085470876840091808),(1126,12986944728738130272281),(1129,462799306858620840592785710223284575977476),(1131,3416405),(1132,11363464597822077575204),(1134,29622261658783013325389849),(1136,846779546632339631),(1137,1080994218401996972),(1139,959373935094497432),(1140,15772082339),(1141,127558852812995),(1145,279807093454717276362448961568),(1146,3514721),(1147,13135135721761327120452),(1149,127557644714179),(1150,1044962121438855363),(1151,855787295844262058),(1154,210470662604424519479910858758),(1156,9372081028507381432372),(1157,3481959),(1159,29622077164319029198209049),(1160,828755250907390100),(1162,3481963),(1163,37782916796577929981739082),(1164,3984938117768413618217),(1168,69520023853918551547330713),(1169,106389051217826614904086559),(1170,227055728476210),(1171,8855513644349353476263),(1172,1148548761762881719),(1173,55617229322867031479206024),(1174,139100771770522),(1175,8892375605648234561704),(1176,8892375605650046607528),(1177,68726657818669),(1178,1067474620473901240),(1179,11363577185613537116185),(1181,486442641329258546),(1187,38387564232380472663433271),(1188,1058449279075770522),(1194,102816686727321),(1195,563009333156814868),(1196,12550856857),(1197,855786745685754026),(1198,1085479673134489769),(1199,75264524655613617137229878),(1201,517250301749800934404749589343792422502404),(1203,1720444883825385534),(1204,179225630400581),(1205,17114603703),(1206,1144051209583624251),(1208,4612100382032457539620),(1210,9372081028507380973679),(1211,1711436585125765173),(1212,38387453542908282603651134),(1214,1148544913539260591),(1215,572019282264277054),(1218,1720444882751307807),(1220,855784545857093782),(1221,14499523693536048365572),(1222,64382458077957500022702242),(1223,1387139475112747028),(1224,1139542662825025693),(1226,102816619503766),(1228,1058472921193373862),(1230,586847658626514359212085313688),(1232,1062978719843999914),(1233,1058463023441027221),(1234,7010609525906256240800),(1235,4612194957624632320041),(1236,140203706343593),(1237,76171182144862936817508547),(1238,4169446090902021226537),(1240,29621708125842119395303462),(1242,846779546430947482),(1244,14295793821),(1246,9298167939327208292548),(1247,52178243255081260602010120081843200026),(1248,1040445327000658083),(1249,1085498367919579305),(1250,1720571878760603751),(1252,1720444883556900943),(1254,8892402629447102455981),(1258,810737553594581141),(1260,878300893853974677),(1262,1720571878760570927),(1264,3984960624771434192937),(1266,139104060407995),(1268,100617462005913),(1269,70730351788226114873680031),(1270,495455339551440964),(1272,12987079853770187432016),(1274,11437553315291949621286),(1276,65305546098163960627262069445190795268),(1278,113262516822174),(1280,123708883976353),(1281,70729171052474814881349786),(1282,1603335347977494563),(1287,107900798860221099312390203),(1290,14130629349410131820570),(1291,8032611661429480801512135193804826),(1294,1523770),(1305,70126220951325229083672742),(1315,119857237680279),(1325,1085498367919579343),(1327,8892344065607100465333),(1328,113261980065945),(1329,927842690590482582),(1330,13825990839),(1332,1085491220087218353),(1333,9372067508909453508776),(1350,132507124949218),(1370,2892123),(1371,14130701413051953242153),(1372,17114685623),(1373,13289054361),(1374,1071986469458452675),(1375,3121509),(1377,14462598659850004201478),(1379,2089281327771555914135819929124868),(1380,1892574),(1381,1720444884026351671),(1382,104466155479194),(1383,8523251547150365376687),(1384,139104060407989),(1385,139104127639708),(1386,3383607),(1387,13171470721219056558121),(1388,16980467937),(1389,128656686538949),(1390,1062978719374139562),(1391,139103322153148),(1392,855786745484386458),(1393,188181697009966716149051817988),(1394,14499483139698522718212),(1396,8781708649255677542556),(1397,32644797429120939409686569),(1398,1139541013624758459),(1399,1053939631262097570),(1400,15772475570),(1401,8744603470484557111450),(1402,93695551328666912121307177),(1403,3481957),(1404,479136349937748310581725045918251253547012),(1405,11363865416539444756516),(1406,1531305793096949842),(1407,108504892618946119511457833),(1408,272379151208766884959312298022),(1409,17114734799),(1410,38387564223372723652878391),(1411,123709823778969),(1412,16980222155),(1413,15705358435),(1414,4686036005155095937084),(1415,3383659),(1416,1139543211976859801),(1417,1630371791967707210),(1418,1085496718316355754),(1419,1630365194897940522),(1420,1071985917487964323),(1421,92919471218838),(1422,959367338091905177),(1423,140203504967863),(1424,195720318345252),(1425,3383655),(1426,1085468677548400800),(1427,127006143865001),(1429,1892502),(1430,16980476085),(1431,16712081639),(1433,1058450378587398298),(1434,127008760996006),(1435,16712007861),(1436,8486258948471169884200),(1437,1085497268139327661),(1438,2039991),(1440,11400367093718708535338),(1442,195719982514212),(1444,1148519071861825696),(1445,3383679),(1446,102763306790157805840408601),(1447,16711590057),(1449,227806659927695041359027404825),(1450,2924885),(1451,12544200348022960726041),(1452,3615944689499939045396),(1453,2039977),(1454,16980213949),(1455,9298244510966770606236),(1456,1085470876437389472),(1457,104465887043734),(1458,33249260510079333622497321),(1459,13171547286260744151095),(1460,140200283381914),(1461,16711614633),(1463,3416445),(1464,16980517077),(1465,12544222869319833788441),(1466,188186834760201105790816354310),(1467,8892375605648972603550),(1468,1751954682080706564),(1469,1597590),(1470,120960574922947),(1471,140203907621054),(1472,38387453497865138430500917),(1473,169881123831858),(1474,139103322153108),(1475,16711901396),(1476,4685981960860928294960),(1477,102816686727318),(1478,1085471975949017248),(1479,123709353918636),(1480,140203907621047),(1481,1603350194404778020),(1482,215509514117186),(1483,1603350194001715241),(1484,210015244378174),(1486,14765695181),(1487,15503966358),(1488,2040049),(1489,1144045712696983711),(1490,139104395690145),(1491,3416421),(1492,2039989),(1493,886454532439454422123831173156),(1494,16711606453),(1495,8892375605648435757214),(1496,123707340529817),(1497,1062977620265361621),(1498,1711436585461309493),(1499,1724931989905834016),(1500,38387453493361539474391072),(1501,130857454854370),(1503,17114652879),(1505,8781695141208057634985),(1506,1612358493171146790),(1507,196819494158374),(1508,196819964190790),(1509,1612358493171146822),(1510,3121493),(1511,3121461),(1512,140200014946454),(1513,139104396091548),(1514,1139543212446818480),(1515,139101912670389),(1516,224306748088391),(1517,37782326334113491792052260),(1518,1612398075589779559),(1519,15101321390),(1521,71939794188723605458084010),(1523,102816686710948),(1524,7010609525906390458528),(1525,123707340300436),(1526,193137688850243785514731831302),(1527,4685914399168258334775),(1528,1612350796187099206),(1530,4686036005156035461182),(1531,1860056472475123774),(1532,1144028117624897718),(1533,130857656189159),(1534,72846488553444473010659481),(1535,16711590041),(1536,1085495069049110735),(1537,981901278274281512),(1538,14899863702),(1539,15101190294),(1540,1035947775290556499),(1541,873802793664045225),(1542,227065191194718),(1543,959370086871089305),(1544,102266259726501),(1545,1139511872942653588),(1546,17114579127),(1547,103365905473687),(1548,623994323835519718789228068991),(1549,16980344989),(1550,16980517083),(1551,102266125508775),(1552,195720250826797),(1553,121510263562434),(1554,93997598262078939068661795),(1555,139103322218685),(1556,1139543211976917161),(1557,1013414382045364377),(1558,139103322226845),(1559,855784546461098150),(1560,12581102847218529484874),(1561,120960977592474),(1562,14228742341),(1563,17780270328602092265278209970992627716),(1564,470968576149796767899684002923542193684484),(1565,1121520017173250239),(1566,93090424327064095132295193),(1567,1715922041267961876),(1568,208915598762076),(1569,1071983718196175011),(1570,986392784549617823),(1571,127008760996003),(1572,1071983720075411625),(1573,17114710199),(1576,6896588785367528708635392838639698),(1577,38387453335714659312222246),(1578,208915598762044),(1579,195720251088973),(1580,106665380077737),(1581,8671010170415783207082),(1582,1711436585126076501),(1583,846777347407741088),(1584,1612358492768493606),(1585,11437661400033671946278),(1586,4612172461069388365874),(1587,11437260581316170539030),(1588,117110539198617),(1589,1612358492768493638),(1590,1724175665335251888982071854546948),(1591,210563725279268),(1592,1053968769662468258),(1593,240187873819958730494038016025),(1594,17114579131),(1595,1896074272699867186),(1597,1044962120432017571),(1598,1071983718196240547),(1599,140203505017022),(1600,1720444884228071518),(1601,12765845008632473411666),(1602,1085494518957334697),(1603,11946778787),(1604,4746529556447687467993549469286450),(1605,1711436585461702748),(1606,860288694569083016),(1607,140204713124027),(1610,1612349146650828835),(1611,15704498285),(1613,2040039),(1614,3449191),(1615,16980582619),(1616,3449143),(1617,130857454854339),(1619,8265136743905970487448),(1620,33249260510079333622521897),(1621,13208364209366475661353),(1622,16980345019),(1623,93090424309049696622772249),(1624,1603340847884443689),(1625,1144052860462170342),(1626,116561924366499),(1628,37782326334113491792052244),(1629,1720444884228038750),(1630,572015983461122086),(1631,8486524692189158899862),(1632,1008927823371681944),(1633,139103724544169),(1634,14021128846213328314451),(1635,8671014676765800259753),(1636,1058470169394167970),(1637,15385080012813586194474),(1638,102266796671027),(1639,9372081028507381694548),(1640,123156108107928),(1641,64079857656643871671869592),(1642,7018411948854286449054533474811925),(1643,102816686727334),(1644,1711436584052023349),(1645,1630365194897940554),(1646,1008898684031033397),(1648,38386863039904300606570518),(1650,15168102581),(1651,1603343596931948585),(1654,3481969),(1655,1004406083547381919),(1656,12544276913065117917204),(1657,8781695141208057520291),(1659,4685981958111276711986),(1660,127008827957397),(1662,140203505017054),(1663,1855533629716447252),(1665,104465417085077),(1667,17114734767),(1668,1657393389933281360),(1669,15100993695),(1670,3547447),(1672,139103322218668),(1673,139103053717676),(1674,1564831),(1675,11363577186163292930067),(1676,8781708649257691111597),(1677,131957302050973),(1678,11585127268431583174682),(1679,12987079838376688607257),(1680,139104395632813),(1681,115460939186895262470824063),(1682,4612194985665668546608),(1683,196819964190758),(1684,1085498367651094704),(1685,1080980467190964308),(1686,8670987641972017627331),(1687,72241619747713542335627421),(1688,1818819),(1689,1622111),(1690,14228463700),(1691,13355951675504417628234),(1692,1058450378654703779),(1693,1720444883825385566),(1694,1148521271354851497),(1695,8560118009301033082917),(1696,1711436585126076507),(1697,855787295844130979),(1699,116560313409685),(1700,16980476091),(1701,69288544848913867081115762030467653648),(1702,14020088508102268952667),(1703,132505178325150),(1704,1711436585461702716),(1705,1603407919570575428),(1707,14020507397294648033377),(1708,1071985919434211494),(1709,1720444883153936415),(1710,1720444883153903647),(1711,29621818896379103888711705),(1712,127558852673732),(1713,1711436584387518493),(1714,17114603710),(1715,954852741670437013),(1716,1067481766225600674),(1717,8781713157805590569165),(1718,9335110951675620638893),(1719,139103993036956),(1720,132507057873052),(1721,196271215050812),(1722,126034132639500296744484900),(1724,1085497268139319472),(1725,846777896827855001),(1726,139104396075196),(1727,123709018464416),(1729,72846562344933715472982224),(1730,132506990682281),(1731,1040456320774586519),(1732,129208119943351),(1735,136901748498596),(1736,1040448625804075144),(1737,15772180658),(1738,131405465510039),(1739,15772065955),(1740,1720444882952609847),(1741,131957099831405),(1742,195720318378052),(1743,584364524697841972512619298978),(1744,9298239977124264730678),(1745,1042418057261363043209350627381),(1746,841874491201748636660444962901),(1747,999919528095088794),(1748,1080995317913796767),(1749,131405465313438),(1752,1085498367583994054),(1754,8892159402627806052505),(1755,8892402629444485013660),(1756,2974053),(1758,15906611389),(1759,103366643867802),(1760,1139515171880190122),(1762,959367887847833757),(1763,1531274456948449348),(1765,9408717783985095516313),(1768,11437260581316170539046),(1769,136903425572948),(1771,1148557005751206058),(1772,13577312605487772573765),(1773,9777116656828877504516),(1774,1603340845535633449),(1775,4058747612061388652585),(1776,1531274456545771597),(1777,15827743316089871400992),(1778,846777347407716521),(1779,93694038668630720082337819),(1780,1139534964297613507),(1781,210563054059570),(1782,4685936917166395187255),(1783,69520245219352135603650710),(1784,4169446102448839639090),(1786,37726237701609613682603340368872850858710633857028),(1787,2039961),(1791,1657386792662081613),(1792,16710303751),(1793,139104395993269),(1794,1071983720075387046),(1795,16644915299),(1796,15121510078609214046209153087049875460),(1798,14647124667723489001476),(1800,139104865656938),(1801,21103076649220553042591711637287256068),(1802,1612349146650714147),(1803,126456052408487),(1804,824258248886730900),(1808,1711436583582261277),(1809,208915598680141),(1810,15121652085187000624538223610226065412),(1811,13208440772759499759657),(1813,9371990951566763622618),(1815,14899667097),(1817,14351949740946371952644),(1818,136903828127798),(1820,1711436584387567645),(1822,14094393464882962882622),(1823,1612398076529352807),(1824,14093884491596093153335),(1825,1720444884227678255),(1829,14093884491596361588791),(1831,1607854893543809118),(1832,128657827389637),(1833,572019282264440900),(1835,122608164405407),(1836,11363577187812761837597),(1838,500914421684394360923036200985188322295812),(1839,106389641527148872808898592),(1840,1630372891680661546),(1841,139104060448981),(1843,3615976216347537866802),(1844,1860040527677186101),(1845,115761584032634301682720819),(1846,995399983804268701),(1847,23891640325),(1849,13020602547),(1850,1085497268139327657),(1852,17114652847),(1853,17114579103),(1856,132506252460252),(1857,139103993299125),(1858,139104395993275),(1859,126455917600820),(1860,932356736383549611),(1863,828755250706063508),(1864,954870333856481429),(1865,69520023853916902279889046),(1866,123709957996697),(1867,16711606441),(1869,67708000215087108846911646),(1870,1085498367919587497),(1871,107605761446326966176481300),(1872,120960574726297),(1873,15168135349),(1874,57430913249739798144680103),(1875,140203504623791),(1876,841863306497923736609925775414),(1878,38387564223372725196677199),(1880,1711436585126027349),(1881,3137899),(1882,563012082405703748),(1883,1765472632016846924),(1884,1711436583582212125),(1885,195721459228708),(1886,846779546229661850),(1887,12986944728738600050713),(1888,64079857656643871470452887),(1890,1720444884227645487),(1891,112162871017627),(1893,70124486750212318741995656),(1894,71335294344902343807885467),(1896,94569275646117),(1897,15385413319322950934635),(1902,1076482920313839767),(1904,119988322814695694584037380),(1905,131956429430987),(1906,524942193886252037747258876040),(1907,195720318345284),(1908,2089182),(1913,113811936993429),(1916,4686036005155968368732),(1917,38387453497865138430525490),(1918,314470019054511214022663528498),(1920,563008783803654212),(1921,13356212885382383886434),(1922,855784546461147305),(1924,1873567271356948535),(1925,108504708255088173711245348),(1926,106663500832919),(1927,9335137999664952705249),(1929,8302039257394988941488),(1930,9408852909016816779440),(1933,1818831),(1934,38387342839913744695730217),(1937,139100503318676),(1939,1116991667460038697),(1941,71939794188730202729169068),(1942,986405430141468826),(1943,210563859537958),(1944,123709890928812),(1946,140204377227455),(1947,1711436585058967637),(1950,2292177235513468507785855307759638),(1952,140204377366702),(1954,56221839833642485253595272),(1956,103915929772194),(1957,121510733455532),(1959,132506654990502),(1960,2089298664070889265111775794298884),(1963,139101912670395),(1964,13691756731),(1965,139104395952309),(1966,8892398125847408255189),(1970,12544222866021097578525),(1971,1080961228892078247),(1973,8781695141208057634974),(1974,1878069771338784859),(1976,855784546662473897),(1979,1040440927007817886),(1980,7342702750563246543845719276347490),(1982,1076489519061254295),(1989,15504007351),(1992,7010587002960048496790),(1995,104465886920857),(1996,17114652846),(1998,860287595661549730),(1999,117111143178393),(2001,1022418282630906004),(2002,132506252460185),(2003,14295670937),(2005,67706856507944590485209244),(2008,100617059377312),(2009,9298239993616939147348),(2014,842270998262964375),(2015,14899650739),(2017,34156102471260893585268777),(2019,9372081028507381792864),(2022,8707709974640019710116),(2024,228706942279783),(2026,104465887043750),(2027,15385080012813586153514),(2028,15503630499),(2029,846777347407757476),(2030,112162468438180),(2031,139104060408012),(2032,1612349146919657510),(2035,7859231810341714550933),(2037,1013431975909253305),(2039,13208377722364716572713),(2040,1058466873409659034),(2041,9372063014105919160488),(2042,199567937781810),(2043,1135006073419169829),(2044,1711499815500619836),(2045,138554573144173),(2051,1121528257133895733),(2053,113261980008599),(2054,8707921672961711890605),(2055,995395035397914781),(2056,8191178623127234265239),(2057,999899734268461214),(2058,228706942173246),(2059,14967070894),(2060,1085498367852282029),(2061,819747494782476325),(2068,1035932929870848162),(2070,109413689368734),(2076,72846451614928575588163759),(2079,1080994218401947820),(2080,14020642490993509113948),(2081,1008910231185637528),(2084,11585118260682169860122),(2086,6936804533563976687785),(2087,1747458233507364940),(2089,1139543212849496237),(2095,14094370921041806483550),(2097,106663500767381),(2098,108864671596693),(2100,136351656140851),(2101,132506252443807),(2102,9298240007367345021140),(2107,846777347407683748),(2110,13577366650333441122352),(2113,9408848385625510125724),(2117,8670969634171584471212),(2118,563003836001329229),(2120,1080992565644075062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475392 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1245d0860904b1 0x3caa025c16513ee 0x19458486eb079a 0x23cc37887cb0c62) (w 0x184c02589db0b92 0x1ca412c87e50fc6 0x24404780930092 0x87c4f18ba113de)) (q (w 0x1d44fd801b065a 0x3f6a024c16513ee 0x27ca025c31d0826 0xbbc0ab40498092) (w 0x1a64dc88e6809b 0x36d2035c14700cd 0x1c6c5ae406d8756 0x1b203acd851852))) (q (q (w 0x17f4120406d860a 0x272c5ad89f2811b 0x376c02140498092 0x378200fc049003e) (w 0x207c3b6408f8bca 0x24666c83ef127e 0x24e5418ba11509 0x2a6c55186b30401)) (q (w 0x5965d086690cd6 0x49a100c6c11d39 0xd1c50980b917fa 0x182453b8711187a) (w 0x100c533830d07d2 0xaac5ae855d1742 0xfa449288810682 0x15942018a67061a)))) (q (q (q (w 0x29dc3bc8c1d0126 0x7cc0b28ba10c12 0x28ac3608e74824f 0x1c445d0855d024e) (w 0xc34487412796ba 0x290409387ca82cb 0x49e3888ba1165a 0x5340a184df00cd)) (q (w 0x28ea0a1c28704fe 0x3b8210fca3f1912 0xe147004281862a 0x1a7a155c9970a56) (w 0xff418f8c7511c2 0x3054216869e85eb 0x79c6c7810e865b 0xe0c1b582490626))) (q (q (w 0x201c019802f0062 0x26ec5ff89931a1a 0xbc5d6899e805f 0x266c01a890d132e) (w 0xbe4dd8b5b1376 0x2dac1be839b0ccd 0xd44868d0d1376 0x201c01782ab005e)) (q (w 0x19a44dd8035121a 0xbc64d89ae805f 0x1aec25580f8805f 0xce3158ac88063) (w 0x361a01ac75d1ed5 0xe4c11a81cf18f6 0x3a07cc4ab0d76 0x395c33141cf8fd6))))) (q (q (q (q (w 0xbe01789ba8557 0x2f7a1cdc1c10595 0xeb62b08e950aa2 0x4e673980df0271) (w 0xeb60e083ad0595 0xf0e23382b305ad 0x2d2c42d8c81013d 0x1c0c3bf87bf1272)) (q (w 0x12401785d30aca 0xf1609c8c0e813f 0x1062169c2d30e7d 0xb5e20982d70786) (w 0x24bc2cc867d0129 0x16621e3c47d0956 0x32d40ff43cd948e 0x73e58181ce885b))) (q (q (w 0x3c3223ece9120c5 0xcaa25ac67b0cfa 0x14ca195c6bb0cf2 0x37b452a44fd8036) (w 0x14165588a671536 0x299a25fc6c1097d 0x3cc42c44507a0d2 0x14ae1fe86aa8a1b)) (q (w 0x30e2299c049158d 0x20422a8c02f0092 0x12457245738092 0x18c602488148b4f) (w 0x206202ac04900a9 0x1243fd464f8092 0xbc02480768ccf 0xbc02487fc80ef)))) (q (q (q (w 0x124017881c8df3 0xbc02488208e03 0xbc0248ac28e23 0x1d2e01787ee8e7f) (w 0x38923a7c02f0fed 0x1fca3bdc02f0092 0xbc0034783805e 0x1e1e01787f8800f)) (q (w 0x384a11ec02f0479 0xa923c4c049005e 0x3972152c02f0092 0xbc3fa4797805e) (w 0x1ee60178e328f63 0x9523f1c02f1315 0x241212ac02f0092 0x2dd23f5c02f0092))) (q (q (w 0x38323f7c02f0092 0x1246fa47f3805e 0x1247a847f5805e 0xa8e02482a28fef) (w 0x1926024802f0c91 0x10ae01780490855 0x38223fcc02f16f1 0x234a3fdc02f0092)) (q (w 0x352a3fec049005e 0x1241fc48118092 0x12401780e887f3 0x124017807a81d3) (w 0x124017896280f7 0x20660248ae2902b 0x1226024802f0911 0x2076017804918d9)))))) (q (q (q (q (q (w 0x93a410c02f15f1 0x124294424f8092 0x1245f64529805e 0xbc3124829805e) (w 0x12401789f88c4b 0x1240178c369063 0xbc02488b29073 0x1a560248694908f)) (q (w 0xa02024c0490cd9 0x2ec3a7402f805e 0x1c042b942818c62 0x213e3a585728cdb) (w 0xebc0e086530785 0x225e5d28b608787 0x2952421c8430ae5 0x18c244eca2b1e4e))) (q (q (w 0x16cc2d787f30b9e 0x173e41b88388b67 0x170a457c5071249 0x4dc3c148b382a6) (w 0x22f438381ed00aa 0x51403341379182 0xf8457084e11666 0xc2c80d414582a2)) (q (w 0x23ce62a8aae91a7 0x27aa190c3211545 0x1ef2482c0870c6e 0x6a40d384bb028a) (w 0x2b820a2c90503ca 0x7940a28da7086a 0x325c3df414582a2 0x3d2c13f82788977)))) (q (q (q (w 0x54427487bd1e5a 0x162a3dec435028a 0x6ac22e80e30246 0x2b6c1ff81450032) (w 0xa9c3de80870b8a 0x16fc2f982791b4e 0x10d462281510c6e 0x21c0cc859c810f)) (q (w 0x5443de8637007a 0x1eac2528db0807b 0x38e2038ebc810f 0x2fa2091c1f900e1) (w 0x516044839314ca 0x34da190c2590641 0x327440986990a4e 0x3ab43eb894d1296))) (q (q (w 0x2ca203c6710e66 0x181c5ae41a7834e 0x113a3dec7c90f96 0xc0c653444d889a) (w 0x113e5e987cf1a26 0x19e4482c7610ddd 0x24f606c8588925f 0x1bd443682b31a25)) (q (w 0x12840768f3c8deb 0x169c31888bd0e9e 0x2606677864092c7 0x3fba37acdf70de9) (w 0x414749498395fe 0x22fc388498b82ae 0x9b41358838917f 0x1acc3ab85529327))))) (q (q (q (q (w 0x154e5468ac91656 0x6924cbcb5d1f99 0x2bd20d2c837156a 0x218410b499b8706) (w 0x106c1ab42178e22 0x2f43f7441b82f6 0xe7c5098a2b0af6 0x2c840f3835d0742)) (q (w 0x23e446a848d091e 0x29dc33488af1276 0x25c54d435d8a0e 0x1bc40808b6906ba) (w 0x5ec0ac85c70f96 0x15943e68d6f02e2 0x6c542860914ee 0x14f42a086cc8203))) (q (q (w 0x33f463f84371e6a 0x23541da80e886bb 0xeac50943b591f2 0x295448c890f1456) (w 0xc1a366ca9b0cd2 0x118c3668ea70726 0x6c542856508c2 0x22bc1da4307861a)) (q (w 0x15945338307087a 0x19a400d8a8514ee 0x1b643f243079536 0xd7418384371cda) (w 0x5640bb81011482 0x1bc43048d6f0e32 0x4063e685c70f96 0x5666d48e570fd1)))) (q (q (q (w 0xeac5158ad71961 0x420c52a81590386 0x346c39182b30732 0x2a6c39586710de2) (w 0x24d428c8aa31552 0x1a7c16c8e9a82b3 0x29043f287e71b52 0x3ba20accd6502b2)) (q (w 0x1f2c0ac843f1e82 0x1f9a080c1010f9a 0x39e45df8f411e6a 0xc7c4ad41018202) (w 0x3de07b81e482b3 0xe045ad8c9b07e1 0x2a140498df71412 0x107c2188a4b0616))) (q (q (w 0x28dc43285190652 0x7746478d49195a 0x3cbc3ec41c3950a 0xd8c64d8a7e860f) (w 0x3a0c0bb82608653 0x2e841d1841305ae 0x2ea4321896c86bb 0x1cfa1dac1c3021e)) (q (w 0xca454343f18e72 0x2a0a1dac865076a 0x28221dac3b51742 0xacc52583c3126e) (w 0x100c3e38d110862 0x339c481888b195a 0x28dc5368a8103e6 0x77422c81290022))))))) (q (q (q (q (q (q (w 0x2d6c51080931742 0x1352094c3b514fa 0x21bc4618271000a 0xfdc175851f0ae6) (w 0x354483e8d0909ee 0x247458b81871916 0x2bdc5d38b0f1282 0x1cb4673893311f2)) (q (w 0x21945ad8a2112e6 0xbae0948a870762 0x292c102839719ad 0x2cbc53f8e2718c2) (w 0x2e5c47c8b2310ca 0x2d6c51082eb1506 0xbae5408129150e 0xbac1e1cba9146d))) (q (q (w 0x2a0c194886485d7 0x36fa194c129150e 0xe5c5c584310542 0x9fc2228d9e8543) (w 0x3a21fc0650606 0x1e742ac855f0a7e 0x29b42438b8e888b 0x219c5d38d75168a)) (q (w 0x7cc334820f048a 0xdfc18583b514fa 0x2d6c51082a11496 0x29fa122cba9146e) (w 0xba41228459965e 0x10fc1da8a7d088a 0x2d6c1758ba90652 0x118c174824488c3)))) (q (q (q (w 0x1d3421a81bb14fe 0x29f419482eb0ea6 0xa145f1453f876a 0x10fc29f84610866) (w 0x2ea419482eb16b6 0x9143f08a7e887f 0x3a9423182e90f26 0x6fc464871516b6)) (q (w 0x29f4175843f1ae2 0x9161508329076a 0x91420f89e108b1 0xa84525843f0de2) (w 0x28dc5ad8a210652 0x1af43d042459752 0x1eda150c7130abe 0x1c3c31243298f1e))) (q (q (w 0xdfc1a08aeb1106 0x292a21fc1f30616 0x10fc17e823319ae 0x21ec6db86b114fe) (w 0x1de415084570652 0x2a1c4328b5b1442 0x2ea451b82eb0252 0x3d641da8a7d07d2)) (q (w 0x30aa150c2450802 0x292c66b84311ece 0xdf41c2837f1412 0xa845418703056a) (w 0x2a1c1da8a7d07fe 0x2ea451b81f30252 0x9141f48b5b1442 0x1de45d480528253))))) (q (q (q (q (w 0x24c0948b5b10ca 0x171c41f83e280a7 0x99c21b83e91bee 0xf4c6a88d570976) (w 0x2bdc5878941162e 0x28841988ce711f2 0xb9c3dd8a7d16b6 0x2a04541870300a6)) (q (w 0xbd2049cba104b2 0x24c1e141298746 0x13f2049c0530c72 0xb9c59686f506ba) (w 0xd041bf8e34848b 0x70c087830d03e6 0x2a0467389031116 0x2a1c1228a371442))) (q (q (w 0x2a0c5ad80530126 0x346c13042a19742 0xa841f482618f96 0x24c5438ba105ce) (w 0x1a7c77442a180a6 0x3fbc53f82eb9cf2 0x1f3416e83971496 0xe1446c83e90f96)) (q (w 0x222c1508df71412 0x339c47c89031646 0x70c0878a831502 0x91451b81f305ce) (w 0x14c5d08093150e 0x14c31c8b5b1442 0x1e04423846c8127 0x1cac69b86e31bfe)))) (q (q (q (w 0x91645f84a08387 0x65e0cb819f0255 0x67e2548557098d 0x1f42150c3ab1d1d) (w 0x1dca16ec41301aa 0xbd656484ab0c6e 0x34b206ec0dd0541 0x1e1c43142a1895a)) (q (w 0x30c065884e8653 0xd760b78a468683 0x8ca1d1c8710e7d 0x2ea452141d583aa) (w 0x3fbc4838ba719ce 0x2aac59e8a57154a 0x1adc54e86c3145a 0x5d21dac6bd0c72))) (q (q (w 0x1e0c5ca417585b6 0x2f2464a87350787 0x1eba1e9c907123a 0x107407343b5876a) (w 0x19a436f8caa8803 0x2ea452b8a43083b 0x28b454e8975167a 0x115e64d83b516b6)) (q (w 0x11664538701209d 0x314a22bcba108ad 0x31c2105c73b0416 0x5341f044619d22) (w 0x2a744ba8dde829b 0x2cf452b830b1936 0x15945168ba91486 0x29e41da840100a6)))))) (q (q (q (q (q (w 0x212a200cb5b08ae 0x19a4029894d0aca 0x29e454e80e7051a 0xed42008a9308ae) (w 0x290c74b8a570616 0x2945a244a9969e 0x25345d48ff70902 0xa24254805302aa)) (q (w 0x326c54e80e7051a 0x2acc55584011526 0x2e8422b8a79076a 0x222c57d8b84814b) (w 0x339c4d689031812 0x28ec54b830b03e6 0x5565278a251532 0x10d47f58555001d))) (q (q (w 0x1f743e386130866 0x21944c1820f199a 0x2ea456c815504b2 0x1ebc36187b306fa) (w 0x2e8464d800905ce 0x134c460852c851b 0x187c37c85a90b42 0x2f245d5818708a2)) (q (w 0x2c3c42d88070fbe 0x23e44818b4b1646 0xa345188ce703e6 0x2c2c02988650de6) (w 0x2ea456c815504b2 0x1ebc36187b306fa 0x2e8464d800905ce 0x24942d48186851b)))) (q (q (q (w 0x17fc2c243b5961e 0x2c5c3a085288803 0x244c4838e59030e 0x12346d188a512c6) (w 0x10042848c0318ae 0x23dc590848703da 0xed447c88811842 0x2c2c02988650c3a)) (q (w 0x1ecc1be815504b2 0x2e8464d800905ce 0x286c50c830b12c2 0x10063d786c30de6) (w 0x1e0c07784510e7d 0x8541098ca11026 0x25344a5856b0ada 0x10043ef8efb0fba))) (q (q (w 0x28644ff830b0de6 0x219414689611436 0x55412c8b0b00a6 0x1ecc1be8ba915b2) (w 0x2417387af0d86 0x28f2029cba11936 0x14c5138a510a06 0x2b640aa825910ca)) (q (w 0x1b0c3d9837d1752 0x326c00482e70f5e 0xc2c44640539742 0x294c51f8e27041e) (w 0x21940298aa11452 0xdf45d48ad902aa 0xb9c3d786c30f66 0x14e5d08c9b0012))))) (q (q (q (q (w 0x286c6588a0f15d5 0x294c52890911462 0x1f1c0878ccd0846 0x9640aa8053083e) (w 0x21945d08ba915b2 0x1b0c1738c9b0012 0x263d9837d0f5e 0x2f2470a84510785)) (q (w 0x15ac2b68b23161e 0x1bcc67389ad11f2 0x5563a7887280a7 0xebc0528b3d0011) (w 0x9ac42740098f66 0x1cfa146c4d3099a 0xeec3c187df0c3e 0x187c77d43af8636))) (q (q (w 0x31a152c2a50e7e 0x235415285a70baa 0x9bc13583af124a 0x134426984cd04da) (w 0x3662063c6cf0da2 0x3b72152c615176e 0x94466b8b8b0a8a 0x9460878099072e)) (q (w 0x12046588e971445 0xfbc12843979472 0x28e41cb893f0f8a 0x9465d08a8f0e06) (w 0xe5e2b786ff166e 0x28e448c8b5b1445 0x15941cb8a4d166e 0x2a2c7e380930cd2)))) (q (q (q (w 0x15bc3dd8c9b01ce 0xe5e5d08a8f0e06 0x28e412889191499 0x1b0c5118a8f0e06) (w 0x1bfc5d087bb1f8e 0x24c2b28a8b0cd2 0x15bc1cb86b701ce 0x1a1c4ab42519752)) (q (w 0x9cc064890f046e 0xc2c2b285dd06b2 0x24246fb87bb05ee 0x39c04987bb1752) (w 0x2d6c64d8ba10ade 0x7cc5a9423784a2 0x134c01742738706 0xeee74b8236872f))) (q (q (w 0x23546df885b1905 0x24241ac8c1916e6 0x39c04985650c2a 0x15bc3e183e9046e) (w 0x94443285dd0f76 0x19e440085c08803 0x8dc12885dd0976 0x12a64ac8a6a88af)) (q (w 0xeec11b84570802 0x12a465d8c508803 0x24c6d285650c2a 0x944432856f01ce) (w 0x24fc40483bb046e 0x326c20089391696 0x63441443bb9752 0x1f6c16889c90b5a)))))))) (q (q (q (q (q (q (q (w 0x100630a8b4b10b6 0x8de1dd83eb046d 0x8da1ddc97d0d3d 0x135c48b43eb85d6) (w 0x232c39f872b0c2e 0x1c3c1873507a6 0x22c18b848d091e 0x3ad40e58c9d19da)) (q (w 0x24fc4a08b6f18ca 0x177431a87030322 0x2e8451f44578aca 0x28ec4b28e8708ae) (w 0x6c04982511462 0x12a61f58b3d046e 0x1c0c63286391615 0x17745278a990616))) (q (q (w 0x6c049856504a2 0x2e841f58b3d046e 0x234c63243eb8952 0x12b633487030322) (w 0x37dc51482731421 0x9442ee84ad14a6 0x8dc00d80930aca 0xfac2548ba1167a)) (q (w 0x94642d81e8846f 0x115a11bcb5b046d 0x6841f242738cd2 0x8de5d4823687d7) (w 0x7cc3348b83126d 0x2a646fb8a111452 0x24dc1ac44578616 0x7cc49f8df7103e)))) (q (q (q (w 0xbdc22b8b390552 0x2e1c049856510ca 0x8dc5d482e71212 0x326c59e87bb0ade) (w 0x242211bcba116b6 0x15fa154c2e71936 0x222449288050d0a 0x231a17bc3451102)) (q (w 0xc1432944578e9e 0x12b68298d108953 0x297a165c5610596 0xe2c2af855914ca) (w 0x140e1d58d7a89fb 0x14fe26685d10b55 0x1cda2d0c07710fd 0x12ac3598c7b11d6))) (q (q (w 0x29dc2b281348b83 0x174633c8ea2826b 0xa8a342c31d15e1 0x1efc3e1823d09fe) (w 0x24fc4a681610c96 0x134c0e1416191e2 0x10020e1cd3708a2 0x3aa452c88d50002)) (q (w 0x2d6c6fb8ba90c72 0x29345258565149e 0x326c073800909de 0x339a11eca49046e) (w 0x2ea45188ea916aa 0x286c6fb823d14a2 0x13bc525856516b6 0x294c64d80e70012))))) (q (q (q (q (w 0x39e52482371742 0x293c3dd8ba11b41 0x327c52b423d9936 0x339c51842a3847a) (w 0x286c3048ba914a2 0x253424080e716b6 0x1f4c1518a4b059e 0x2e845298009149a)) (q (w 0x8f664d823d14ae 0xfa42318cc10f99 0x33343f28aeb05b2 0x323c22090911462) (w 0x286c6fb86091752 0xdf45d082e716b6 0x1a7c31f83710f66 0x326c52780e71dd2))) (q (q (w 0x257a151c23d14b2 0x7cc0c88a530526 0x2d6c50d8ba91462 0x292c64d8a4f01ce) (w 0x29641738a4d0036 0x39e1518a57047a 0x12ea11ece731991 0x66c3ae429396de)) (q (w 0xc1422f8b611d3a 0x95c04380cc8337 0x21e182874d1156 0x162424c80d700cd) (w 0xd741ef40d78b0a 0x1e046ec88188547 0x58e0b183f8859f 0x71e0e3831506cd)))) (q (q (q (w 0xf12016c02d0e21 0xf160e0808d081e 0x24f21a9c3530b11 0x66453144ef96fa) (w 0xc74532845d02e6 0x18b414d41998716 0xa6e5648b2b0b12 0x117a27fc70d0b4d)) (q (w 0x932343c305073e 0x6fc02d424d8866 0x16e5ae882308be 0x3c26d8e8900d5) (w 0x1ae142827f0286 0x12b43e782c117a5 0x3bc07685328287 0x151400742c184d2))) (q (q (w 0x34ba358c2e50352 0x1c6c5e98b5d0c0a 0x2a12366c78b0f1a 0xd741f340938126) (w 0x24f21aec3250886 0xbbc06b46df85de 0x1676083859c81af 0x35f237ac16f0029)) (q (w 0x41c0b946ff8826 0xe2c1938b6308ba 0x104c44b4173863a 0x73e73d81ce8e33) (w 0x73e0e78d070d3d 0x26d2215c42b1595 0x1b9429e853b052e 0x7fa14bc6810cfe)))))) (q (q (q (q (q (w 0xc7c1ad8357073e 0x34c404a453b87fa 0x41c7be8e048dcb 0x2994298898902ae) (w 0x89e33c82271332 0x1352298c3110e9d 0x129c007471b88ae 0x3fc31e8c048e6f)) (q (w 0x1f231ec327089a 0x169c75b407d8d02 0xddc6698e928e73 0x37fc2b94377863a) (w 0x1e2e68980d68e83 0xf7a3c6c8651561 0x51c1f243eb87d6 0x19a36dc67f0db6))) (q (q (w 0x393c5cb478f9ad6 0xa0e1418fd08f6f 0x1ac41f287ab1a31 0x3d2c2e28f5904fe) (w 0x9347f884e70be6 0xff44d183ce8fc3 0x41923f3c31f1b26 0x1fa683185970a82)) (q (w 0xa24185838119c1 0x14345d0890906b2 0x1fa405b80eb1bee 0x1c2c1f2867904fe) (w 0x9343f3841f03ca 0x10dc43287e10c12 0x3f1a05bcb3d01ce 0x14e437887171876)))) (q (q (q (w 0x241439486b10ea2 0x13941eb86ef0dda 0x1f840498d930cfe 0x219430480a5049a) (w 0x114c3d94289886e 0x3a05bc289016e 0x3f1a144c44b0892 0x21ac05b44498e2e)) (q (w 0x160c603860c816f 0x2b4304824d0b12 0x364c0a981470162 0x2de05b83d910d6) (w 0x7946b889ab0b15 0x18247ac83df17c6 0xf6605b85891cda 0x112e28c850b0dd5))) (q (q (w 0x2f8a1ecc58907b2 0x37dc12144539eb2 0xae41ef83e3063e 0x39b4225806708a6) (w 0x1612225c3d9016e 0x1eac0f286ef08f6 0x2b41f3444b8896 0x1c841ec844b1b26)) (q (w 0xf746c943d9816e 0x3c29e8c331166 0x9fc01e908b1e96 0x160c03343dd850a) (w 0x364c13f8147015a 0x112e1ec80b70e42 0x24241ac830b0451 0x268c06980991742))))) (q (q (q (q (w 0x364c59e80e70172 0x171c1f487ad0cf2 0x344c052844b07c2 0xf6405b872104fe) (w 0x9fc0be80670b06 0x2dc22583e107b2 0x1c841ec827f01ae 0x1e4c3d740d3816e)) (q (w 0x26ac55e80671a06 0x1b9a06bc609092e 0x16144de85190a16 0x1ebc3c984628453) (w 0x35c033858902ee 0x8a424b89ab157a 0x26e403340d78c12 0x5de3738abd09be))) (q (q (w 0x35a114c519074d 0x26e423c859317be 0xf440bb822900ce 0xf7406987ab03ca) (w 0x1c841ec827f050a 0x128c07b40d3816e 0x1eb4385849501af 0x5de06986d50dae)) (q (w 0x403456e847f0799 0xf7c1f187ab03ca 0x2dc0bb83ff04fe 0x19fc26f8ecc86b3) (w 0x35a1d3c0ad1b26 0x19c6c9849709be 0x1b8438540d786b2 0xe9c06b83cd83ca)))) (q (q (q (w 0x2dc1ac80670b06 0x35e0bb886b01a6 0xf320bbc4951371 0x21ac06b8177028e) (w 0x32b205bc0d3016e 0x2bb4569894902e2 0x1eac36d40d39a92 0x51e320859281af)) (q (w 0x5de0ba8f9d07c5 0xf5c12684e50ddd 0x2bb406b81e50f8e 0xd665698b5b01a6) (w 0x2b22144c7650511 0x2dc5c387751302 0x150c2c943a78db2 0xb9414483a70a8a))) (q (q (w 0x2e841ac86d907c6 0x2b4c264817115da 0x2bb456980d70f5a 0x342069cd4901a6) (w 0x3940b680170342 0x10bc4da83df0a56 0xc7c1fe8d8f079e 0x8dc05b8d35170e)) (q (w 0x97a06bc0d3014a 0x12bc0a385930112 0x2e1c59e86390e16 0x29411b80b71a6a) (w 0x1c5a0a3c67901a6 0x5b6394874d1a56 0x18e4432870b1c0a 0x8dc5378b870126))))))) (q (q (q (q (q (q (w 0x19e405b80d3014a 0x34d40a380850462 0x29411b8a71167a 0x2620a3c0b701a6) (w 0x3db44a541a18ebe 0x51c03e905f0de2 0x1c9c537809302da 0x8dc53881a110ca)) (q (w 0x2dc5c380d3014a 0x15445c8490828f 0x2dbc3398b451c46 0xfdc1fa8625174e) (w 0x29d404d8865087e 0x1424185837f04aa 0x287c0a380d7146a 0x8dc4b78a6f1a6a))) (q (q (w 0x39c1d880d3014a 0x2dc5c38093167a 0x2dc5d08fb28137 0x8dc00882e710ca) (w 0x2dc6e9809b0012 0x4604d8009046e 0x219204dc3b511f1 0x29464b8c9b0892)) (q (w 0x70a05bc01104b2 0x160c7ac40d3992a 0x4a41f383df0486 0x1a7c16f8df7086e) (w 0x2dea04cc09918ea 0x26406bc1e50166 0x2cf463a8df70c7e 0x35e59e80d68133)))) (q (q (q (w 0xffc13b824d07bd 0x12dc3b78633202e 0xf40088b3d01ae 0x26405b80931bee) (w 0x2a841418a98807b 0x3fec0528c9b1616 0x26c3db40998022 0x2ce41b18a9719ce)) (q (w 0xaa4049830b0132 0x1ebc5d48bb310ca 0x2cf4073803d05ce 0x2945ad8c9b1616) (w 0x28d201ec0110e3e 0x29c450f812904aa 0x8dc01e8a75199e 0x2cf407383b1014a))) (q (q (w 0x31c201ecb5b1936 0xab406b88e707d6 0x9846898d151a36 0x32b43e38d490012) (w 0x327c0ee8df70806 0x326c008803d0f76 0x9c2008cba116b6 0x75c0a4403d8746)) (q (w 0x1b444c986ce8133 0x2de0d385988137 0x172c2d740d78b26 0xd3c45841298b66) (w 0x3efc25180b6828f 0x377c4ff40b79ce6 0x5b600d80928293 0x5020d0c3bb1829))))) (q (q (q (q (w 0x9bc140414180e6 0xd1402784d3099a 0x222c66d8b1703de 0x339c47c8903161e) (w 0x28ec5128a9703e6 0x43c4bd8a99141a 0x31c2027c2590022 0x69e4ea80af815e)) (q (w 0x128c25989b90b16 0x34341b580eb0b32 0x1ebc655820f121a 0x18e40278b0b04b2) (w 0x2d6c64d87b306fa 0x37dc5d48011199a 0x39c5d0801b0126 0x239c0d341d7967a))) (q (q (w 0x326c31c89b90b16 0x14ca0d3cba91bee 0xda47f084510842 0x3ac5918b0f15aa) (w 0x166447c856d0ad6 0x121c2598ee71276 0x258451386f3034e 0x9643d7810f03ae)) (q (w 0xdf431c804f1616 0x33345ad8c9b0f66 0x24c6fb8ba90022 0x2cf40738ba10036) (w 0x28a420e8a3e834f 0x18e412c804f034e 0x37dc00d80931742 0x4459e8ccd01ce)))) (q (q (q (w 0xdf464d8b5b1752 0x2400041a78f66 0x4408787bb16b6 0x44803810e8013) (w 0x326c004890910ca 0x69c004cba91742 0x29411b82fa834f 0x14c53940a58022)) (q (w 0x25bc50f8a3514ea 0x87c6af814880a7 0x9841f480530aca 0x24c1be804f014a) (w 0x43c18982e70036 0x2c2c5d486c30022 0x1af431c82590d6e 0x1ecc0d380090f5e))) (q (q (w 0x2cf407340099bee 0x1ac37340098012 0x7940a640118dd2 0xf7c37a83e6809f) (w 0x18452340539f7a 0x2e5a052ca030516 0x2a445208d4d157e 0x245578aa31456)) (q (w 0x1d5470c8aa901cf 0x1a9405689290c5e 0x77c50182330cf6 0xdec00d80930f5a) (w 0x26540048325088e 0x280c05282a2815b 0x2946438052814b 0xc9400d8447015a)))))) (q (q (q (q (q (w 0xd7416f8c4a80a7 0x14c00d8089088e 0x31c40b78016814b 0xb6c11783df07ce) (w 0x214052837b006e 0x111c192801b00a6 0x23bc279864a8037 0xde3868f6d122e)) (q (w 0x16ac2d8818f027d 0x1b2c21c85e880a7 0x2b600486c4814b 0x284a087c0091535) (w 0x24520413f8012 0x5360048a768293 0x2aa20b7c009155d 0x2452a418f8012))) (q (q (w 0x75e0048aa2834f 0x2a420eec009130d 0x2451541df8012 0x87e0048e1083df) (w 0x3fca0e8c00903a1 0x2482042318012 0x9560048cb2846f 0x130a12cc0090d05)) (q (w 0x241d4425f8012 0x94e004825284c3 0x1412140c0091c0d 0x2402442838012) (w 0xa2600485068093 0x402151c00911e5 0x2444e41018012 0x4d600481348553)))) (q (q (q (w 0x252a004c00910b9 0x2011cd990046 0x61b9838b0726 0x166216dc10506f5) (w 0x3fc7c84095812a 0x1284290811685f7 0x159c3f1887d117a 0x1ccc0ee814d0506)) (q (w 0xb6a08bc78d021e 0x1eac33e822f0cf6 0x34ec7598b1685b7 0xf6c0c7810f03ae) (w 0xd3e3d588948627 0x24a1acc6b51786 0x16f4049435d8b8a 0xd663ae835886d3))) (q (q (w 0x311a1b5cbd316bd 0x181c5ce43738cfa 0x1ae143806a86f7 0x331a1d1c67918b5) (w 0xe7c27643a78cf2 0xed633c89988753 0x249a1ddc757102d 0x1d5c52d43cd85c6)) (q (w 0xf461c58a62879f 0x14aa1ebc3250885 0x19ec70243d9863e 0x67e359819e87b7) (w 0x3c12150c67f0541 0x19420643dd8872 0x96012881c87c7 0xaa08fc6bb023d))))) (q (q (q (q (w 0xe3c490402b8d82 0x860108340871f 0x14fa1a0c065132d 0xae44ce43eb8aca) (w 0x5f60be81e0881b 0x2420f0c031078d 0xbd47154091861a 0x21e360808685eb)) (q (w 0x205205bc139016d 0x39bc41841399c46 0x82e214820a878f 0x14ba0cdc39f0335) (w 0x178401b4005800a 0x10761488846806f 0x19ec00c84af0971 0x10fe27080928843))) (q (q (w 0x24a221c4e90125 0x18cc049444789b2 0x112e27380928893 0x24a229c5eb0125) (w 0x17bc04944798bda 0x11fe2f8809288f7 0x24a24bc6210125 0x189c04944b38c46)) (q (w 0x12e631b8092896f 0x24a261c5f90125 0x17d404944c989ba 0x5460a88092899b) (w 0x24a0a5c14b0125 0x17ec04944d98b72 0x137e2fb809289bb 0x24a270c5f30125)))) (q (q (q (w 0x16fc049415382a6 0x24e2e1809289cb 0x5a273c59f09d5 0x167c00a40178b3e) (w 0x13a62cf860a802b 0x1902275c59f0c1d 0x167c30644ed8b3e 0x12c631484b089e7)) (q (w 0x420a7c7ab029d 0x184206401180fa 0x5f6030817c881b 0x15da0f0c77d03c1) (w 0x19fc1a845058f4a 0x66e35a819a86a3 0xbca029c7a700a5 0xafc20e410b8216))) (q (q (w 0x10765ef8e2e85e7 0xb864f482e1064d 0xc9e5ef8f1b001d 0x28ca112c225175d) (w 0x4042116c67d045a 0xbca283c69f020e 0x1e04269846d0392 0x1b3c58b84511bfe)) (q (w 0x2284409891f0d1e 0x27b44838c9d174e 0x84437c42f397e2 0x128445e88c10f06) (w 0x75c379818e8423 0x7f468984608a13 0x41dc1ab841b03f2 0x11861c6831d0fa2))))))))) (q (q (q (q (q (q (q (q (w 0x1fea05ec0bd0049 0x228445281e90632 0x143426985aa8a1b 0x73c284450d9142) (w 0x14be5b8814c8a57 0x394456d8ef309c9 0xda40d180928a67 0x14e65328faa8347)) (q (w 0x96229ec2891df9 0x522297c5090a5e 0x16aa29fc30d165a 0x239421284270b9e) (w 0x15942e4884b1df6 0xf041f487ca8aef 0x1c2426187c88b07 0x252c43c85828b3f))) (q (q (w 0x160e137859f0fbe 0x82470a88251219 0x9bc0f6858303de 0x6cc09f45838cd6) (w 0x107c2908f970c9a 0x2f243ef82050942 0x242c5a588f51a4e 0x21d444388811112)) (q (w 0x14862ef856703e6 0x202440f8cf110e9 0x7bc2cf87df129a 0x22f42b985df0a42) (w 0x160c01087e30f72 0x15dc37d86f10ace 0x7740ef866b0dfa 0x16c61c2813e8a43)))) (q (q (q (w 0x8140128f971a2e 0x7cc5a28d2710ea 0x107c2c1859f03de 0x3bec44588f91216) (w 0x14843d48e691056 0x15dc0878b2d0292 0x1bc4284853f0012 0x1bf4295878d0a5e)) (q (w 0x7740eb81df0cd6 0x84c412452184b2 0x160e335826f03da 0x4fc3ee820500d9) (w 0x1ee42b983ed073a 0x52478e81ef0b06 0x254c37e86fb03ba 0x253440f84231df6))) (q (q (w 0x2cb40d3866b118a 0x1e3408780090a42 0x1424295852f0a7e 0x148637881d704b2) (w 0xf222c1c6f11659 0x207c43c88751086 0x1f7c0c0894d1296 0x37422cfc7290eba)) (q (w 0x7bc1548207184a 0x15942cf89c3034e 0xc13781ed17de 0x69c211866b03ba) (w 0xfb42b940038292 0x21e442a874b0782 0x167e4a6894b18ee 0x228c6868de70791))))) (q (q (q (q (w 0x1cfc3dc884b0f52 0x21d22d9c5a70ae6 0x7cc2d983ed1682 0x1d144e181ef0552) (w 0x167c3ef87290e86 0x69c211866b03ba 0xdb22cfc0030292 0xdfc098821901e6)) (q (w 0xfb472c8d1d073a 0x15cc40f8ca110f2 0x25344a5883510be 0x1f7c2b487e30f72) (w 0x167c13686c91df6 0x108c2c181490006 0x19ac0ee86f1034e 0x1a5c3c686fd0df6))) (q (q (w 0x21d434587fc8007 0x15cc404881f0bbe 0x3bec3ef87b9129a 0x21d2079c1df03ba) (w 0x202440f857f0d16 0x130c5ae41318196 0x1bc410cc7cb0f92 0x77c0ee86c90aee)) (q (w 0xdfe3c686fd0cd6 0x159409888e5106d 0x20e461841318b92 0x1df409f813116e6) (w 0x109c10c85650b92 0x77c0ee86f1084a 0x2fdc46a41318dfa 0x77c3be813f16e6)))) (q (q (q (w 0x1e343358efa873b 0x21240a084f88aef 0xf2402a86671196 0x207c43c881310ea) (w 0x1f7c0f6894d1296 0x15dc2b4856701e6 0x19ac0ee8131073a 0xc3c686fd0df6)) (q (w 0x1ce432840f386fe 0x1f3c0c185c70283 0xfa41f685a70e7e 0x227c47a83c10792) (w 0x1d0c0ee88811112 0xb6c00741838e8a 0xf3c3598bbb14ca 0x21d42d3873f0302))) (q (q (w 0x60c4e181ef03e6 0x77c0ee86f10262 0x1ca437e86fb0de6 0xdfc07987450e86) (w 0x359a079c0030f1a 0x1940ff8ed113d2 0x66c3e7817b09d2 0x104c0258f230432)) (q (w 0x12e4224800e8263 0x3cc09881488307 0x14fc2b785210006 0x964284852b0a5e) (w 0x862001c6f103ae 0xc0ef878d0c2a 0xe29582590de2 0x69a079c6b303c1)))))) (q (q (q (q (q (w 0x352450e41319e3a 0xe12c80030de2 0x2664da8ebd0131 0x2e7a0f0c4c300cd) (w 0x350c57741ff8c26 0xf7c66b88e108be 0x94446a42db8862 0x185450a87d684a3)) (q (w 0x18540b0437f8f4e 0x287400d81a682c3 0x54c1f3439d8616 0xfb6372859687cf) (w 0x78227cc0e50131 0xb2401e41e189ba 0xb261338158807b 0x108449884b90069))) (q (q (w 0x2ddc35483e68a43 0x399a1f3c1e5001e 0xf347cb452b890e 0xf3660a843d1896) (w 0x14be3788e6304b1 0x1b24565453f8006 0x1e322bbc84b129a 0x3c522bbc577039e)) (q (w 0x3444181875b0882 0x10ac3c6457f8f9e 0x4ec1f485730afe 0x15dc1e483c102ba) (w 0x1bf437d81dd0de2 0x212c4a687a910b2 0x108c5bf878c82bb 0x15940ae43c1883e)))) (q (q (q (w 0x1bc414082190782 0x14fc0a681a703ae 0xc2848289143a 0xe061c0813e82bb) (w 0x3a0aec15d04b1 0x35e43c8865b1192 0x34441818f0f0f42 0x5ba1e0c4030f9e)) (q (w 0x5760ae8c970562 0x1392158c2bd04e1 0x1e721e4c151096e 0x1f22215c2fd05c6) (w 0x1f3a29fcb5d0c06 0x10e417e853f1e26 0x574378825917be 0x12b412c453f8006))) (q (q (w 0x15de00185590eae 0x19722bfcc2704b1 0xc12c8b5d0abe 0x15fe001857f0a7e) (w 0x11fe23c847f00cd 0x3243388e6919fd 0x28742bb813f021e 0x10c45328149072a)) (q (w 0x75c2318c5f08ce 0x15940ae85c70afe 0x964688830308f6 0x15940b245778006) (w 0x594701814882cb 0x70409f8431143a 0x6ec3ae810f0ce2 0x8cc05885b682cb))))) (q (q (q (q (w 0x370400a801704ee 0xc241868a1d125a 0x52406481f305ee 0xdf41c9838b03de) (w 0x50c3ae816508be 0x6ec0e0865b027e 0x18142b283030aee 0x171c12c847b1a22)) (q (w 0x14fc001815d03ae 0x1f3c12c40b18afe 0x2c62bf86f10162 0xc058852f0299) (w 0x19403084ea8007 0x287409783e48163 0x774450850d03d2 0x402c1ba41438aca))) (q (q (w 0x2b440a4415d959e 0xc2844165870a 0x144429b85628467 0x12ac56480470982) (w 0x24a12cc5851f3e 0x8445e542778296 0x130471f878c8423 0x16042b2848702da)) (q (w 0x344433242f78af6 0xf0e1e18bc688bf 0xb8c06d8757023d 0x47e03686c1060a) (w 0x24c61a8ee30981 0x6aa096c12d1a8e 0x6e464681970972 0x10fc1b4419781fa)))) (q (q (q (w 0xb0c2d0810a8357 0x18643ea8785053a 0x12cc1b4410b8c36 0x111c1b4429d8896) (w 0x111e22586e685c7 0x194a20bc4170a05 0x2c6a284c2ff0572 0x110c049450d81fa)) (q (w 0x52c4a4817f019e 0x1c8c289845e819f 0xc412a417f8a12 0x3d142c884e488bf) (w 0x1140678b1b025a 0x43a067c0dd037a 0x159430a8cf70062 0x14260ef830b025b))) (q (q (w 0x53428484dd019d 0xdf4569805701ba 0x1e3422f818f0292 0x14a2067c2a9034e) (w 0x61c16180dd83da 0x2b2c3478c210da2 0x23e448a87811902 0x20ac49d891d1296)) (q (w 0xb0e18588a5124a 0x61c0f684571151 0x2e9c4098ee70d1e 0xc4087840707a6) (w 0x115e0ee85690ace 0x8145918bc5021d 0x99412d88f90d76 0x121c17f82b71b3a))))))) (q (q (q (q (q (q (w 0x13345ce858500ce 0x1143788457029a 0x22c14880d28a13 0x3274450881319da) (w 0x252c4a7810f0626 0x32045c48031129a 0x14242b286151ca6 0xc8468d82810586)) (q (w 0x77c22f80cf03ae 0x1bc40d382a906fa 0x1e340c7814903ba 0x7040bf871e819f) (w 0x30b417c8bde81a7 0x15e56980570a06 0xaa406780d308be 0x5fe35f80d2819f))) (q (q (w 0x1e0a281c639019d 0x22f41b08137065e 0x14b41298c950d1e 0x23e442b848f091a) (w 0x1ea449d8df1120e 0x172409a8925109a 0xc2c0ee856f0aca 0x4de0c7810f0e56)) (q (w 0xcbe1bd8b5d0201 0xa041758137029a 0x77c28181d70e3e 0xaa4067816d02fe) (w 0x33e0a486f1034e 0x52209bc22916b9 0x9920bfc1a70702 0x1143608ecb056e)))) (q (q (q (w 0xc1420b8bd284cb 0x33c182826486c3 0x33e1be82a902fe 0x19a1c0c11f0401) (w 0xbfc6884417887e 0x1b9a281c6530f9e 0x1d842234417882e 0x1cec1f844478cf2)) (q (w 0x144621b8d6487e3 0x144e2ed8dd90b01 0x9e2085c10b0fb1 0x9fc806824d09b2) (w 0x2c1c2ad8b5c89b3 0x1f22281c503184e 0x842bd452d819e 0x159450e826f04d6))) (q (q (w 0x134c11986d111aa 0x244c69b8d490043 0x1cac338884b124a 0xc2c06781d70466) (w 0x171c27881a70292 0x181c0a684c30aca 0x33c6a444f1821e 0x1e3430a82828a5f)) (q (w 0x5fc067850303be 0x13c429786390552 0x5342618565031e 0x5fc018852d0c0e) (w 0x3b9458d44f18552 0x385c495452d808a 0xa046f58c808a5f 0x69c0a4830b03ae))))) (q (q (q (q (w 0x4b609681de8a6f 0x10cc26c87ab1ad9 0x14fe26e80670112 0x1eac33f815307c9) (w 0x158c4d084d88ac7 0x158c4d0800e8aef 0x2d7429b82830a7e 0x33c1a081f70fa6)) (q (w 0x14de15484dd00ce 0x202464e880305ed 0x2ee44a685490902 0x140c0ef85370fae) (w 0x63c39981970b8e 0x14bc1a081e7021e 0x5fc02282ff0062 0x137403380cf06fa))) (q (q (w 0xfb20cbc2a909e2 0xd040fb81970c26 0xc4296852f035a 0x4b426e806705fe) (w 0x69c0a4830b06fa 0x33c2818045031e 0x53427882a902fe 0x6f40bd8910825b)) (q (w 0x5ee281816d09d2 0xdf40bd812d0f19 0x13c4154817f019e 0x2d743e880cf0f7a) (w 0x33da096c0cf09e2 0x117c154417b8aca 0x65e09687d302fe 0x96c2b682050785)))) (q (q (q (w 0x79c0f68c6508de 0x6443348ee70e6a 0xc4115810f05f2 0x25042408c9d19da) (w 0xdf43818635127e 0x69c0a4830b03ba 0x5fc1548045031e 0x4b40b781df0b9a)) (q (w 0x4b60cb878d02da 0x70411582f91691 0x5fc154837d025a 0x1432096c1970f1a) (w 0xa478441978372 0x33c1c0817e8373 0x33ca067c2a9025a 0x7d4347412d8cfa))) (q (q (w 0x85418341bd8e1e 0x1b9a0fbc4290e92 0x54a10ac4430cfe 0x8ae0a582151b6e) (w 0x1bda12dc0111599 0x19fc4c642a98ba6 0x97217bc7ab0d02 0x29c233425d8d82)) (q (w 0x11fc20783030e2a 0xf5462e430788f2 0xd0664b81df03ae 0x186c16384710489) (w 0x31ac02f86cf0dc6 0x2469d86711fc2 0x8cc0eb878d021e 0x5fc6398148848b)))))) (q (q (q (q (q (w 0x139a0bfc13f034e 0x646db8b1900c6 0xe7c21789b480c7 0xff418f835b06ae) (w 0xd5e2258368858f 0xda42728b091d8d 0xf0e3e487cd0572 0x9021eac4950909)) (q (w 0x522120c1c10c06 0xe541d081a71952 0x70423d84150aca 0x5221f6cb71029a) (w 0x156458884bd0262 0xfb43e786650f2a 0x2dc40a681c10e7a 0x9045ae84a903de))) (q (q (w 0x24b450e41318ce2 0x385437181a7075e 0x2c8c587820d1c4e 0x11a400b88f91696) (w 0x121c6118d9d1276 0x77428e85430982 0x1cf436382330ce2 0x2872120c14d0aca)) (q (w 0xc2423883af1b82 0x385436786e308a2 0x2c8c587892518d6 0x79c59088f91696) (w 0xaf417282df0576 0x2e8c2b282410eee 0x18140a683030e3a 0x17fc6888c27095a)))) (q (q (q (w 0x8cc33881dd08f6 0x158439e87d30d8e 0x4c403a804703de 0x2c50e4241821e) (w 0x27940b2814907d2 0x1d40f78ad10f9e 0x1b340df82ca8017 0x8cc120800b17a6)) (q (w 0x43c098813f0d8e 0x1d61868a1c8017 0x522098ce851439 0x249447c8e031962) (w 0x5342b286c70466 0x7bc338847b0bfe 0x344438e85610602 0x9c4238815482cb))) (q (q (w 0x83463586cf0dc6 0x32c447c8b23161e 0x380c0a4830f0622 0x1b1c11981dd0762) (w 0x5220aac73d0ce2 0x287418682418832 0xc040f7816502aa 0x344438e828f0ac2)) (q (w 0x1e8415383d682ab 0x43c3598561079e 0x344438e86031eae 0x1ad448c81ee82cb) (w 0x5940d383c1054f 0x8cc70182810292 0x1594688871d0d8e 0x43c23d85ff029a))))) (q (q (q (q (w 0x1c74787416582aa 0x1d740c0809a8577 0x33c72c82bb0e52 0x8cc0ee8331054e) (w 0x212c48981a7143a 0x1b1c14089251102 0x9040a685650512 0x11ec2ff8d110e3a)) (q (w 0x5960b28155021e 0x5940aa85c1021d 0x131c04a804682ab 0x158465180831886) (w 0x25625587590d66 0x5960d3853d1439 0x774367828d0da1 0x16b20c0c6c70466))) (q (q (w 0x122120c7a7077a 0x332c483428d9c2a 0x8cc024828d04de 0x5e43e8428d8d8e) (w 0xa9e0338d130b12 0x2b247cc876b0ed1 0x43c39582f28577 0x7740ef81d70466)) (q (w 0x1c8c15342cb9616 0xbce26480d8854f 0xc066c989a306b5 0x1aaa1d7c4ef00cd) (w 0x19d400b80851ad2 0x14cc2c240178032 0x1aac00a43bd8346 0x24ba00ac27b04c6)))) (q (q (q (w 0xef42c442639382 0xef601e8b1684f7 0x25241e0c0610f15 0x27543c543cf8b36) (w 0x90c1e781790816 0xa9c57987d082f3 0x5e41218f5703ca 0x5e62c284950932)) (q (w 0x8ae11581510ea5 0xf52121c43f0126 0x11c6c843cf8886 0x31f462484ed020a) (w 0x12ac3be8f8b020e 0x18c21eacb2b1592 0x1fcc3fd88730cc2 0xc3c29843d7861a))) (q (q (w 0x359c072867487db 0x148c0ca83bc8817 0x656640824b0e5a 0xef624b847b06d1) (w 0x204c09a8d370996 0x1056143804e826b 0x3a20bcad3082d 0x3442054419896e)) (q (w 0x11ec1a58015002e 0x56204831f1a22 0x20c00bcbdf1591 0x19dc00b40d18956) (w 0x2e7a00bc6790956 0x35620afc01702be 0x1d8c5ef434b8956 0x164a00bc01702be)))))))) (q (q (q (q (q (q (w 0x149c2d5415f892e 0xcf4348445f8c3a 0x1f2a19ec311004a 0x2f5c6b744678812) (w 0x11c674184dd0986 0x7820d5c4c30355 0x1a3a242cf5b1a42 0x7c633586fd03e2)) (q (w 0x6ac27284dd00cd 0x403c0b88098892b 0x102418f846717a6 0xf8c2da44099eb6) (w 0x318a1f1c85120c6 0x11a402444ad840a 0x12f67fa86d0896f 0x40fc5ae81a31169))) (q (q (w 0x2b6410c8adf0572 0x21b20d1c5ff195a 0x33e42c444c78bfe 0x3f7c68d810c8993) (w 0x3f547cb837b1656 0x12c4532800f045e 0x342c5c285ff15b2 0x2b6400a8466821b)) (q (w 0x11ec43640158c0a 0x5600a8cac89cf 0x1fe21e1c4970785 0x13c62be86950186) (w 0x17fc56f81370f91 0x1436532805a826f 0x2f7c56888e30cb9 0xc746f283dd1a22)))) (q (q (q (w 0x156c28645238826 0x37a2286c3930aaa 0x302c02d87ab0b22 0x2f7c21c83dd0d96) (w 0x3c6c53245278726 0x143432e860300b6 0x34a02dc5270726 0xbd202bc50300ae)) (q (w 0x95a069c6bb0cf2 0x370217ac37b016e 0x112c36e81e5049a 0x1f442cd82770886) (w 0x9f42bb42778806 0x2b4c033827f05fe 0x9dc20184dd0986 0x39cc826841684fb))) (q (q (w 0x35416e821509ba 0x3561cf84130cf2 0xc7c5f384f91825 0x1aec5fd42158826) (w 0x13940a8800e882f 0xd7227cc18306ae 0xcac4288f0d0886 0x60a195c373173e)) (q (w 0x35606a832b0ec6 0x1374261847d0751 0xea616e8373173e 0x2b346b680e50a75) (w 0x11f62018d39063e 0x2c5a0cac1eb0329 0x92c396841f0592 0x15942e4863a8497))))) (q (q (q (q (w 0x130c26c80668593 0x2b4c33c89e5088e 0x1e41e088e68987 0x6aa1e0c3931816) (w 0x19c33f86e70a8a 0x52c0a9800f15a6 0x1e414541ab82a2 0x33446e08145134a)) (q (w 0x100c218892d064a 0x1ac0d5428b8726 0x34e46b68dc1050a 0x100c218892d064a) (w 0x65c365873680d7 0x37020cbc0ff1576 0x60c24a41ab8862 0x268413187b4892b))) (q (q (w 0xaba131c679085e 0x98c5328199159e 0x51a0ccc38b063a 0x12c791837b1fce) (w 0x98c53280fa89b3 0xb840ea89e881f7 0x98e16a82ae83ab 0x9de13b84dd0985)) (q (w 0x1dca157ca6502b9 0xcac35d84ab0972 0x3ec0cc42d58cf2 0x34f207dc38b063a) (w 0xbec17c8fb12086 0xbac55c8da90ee2 0x305421e87e50a8a 0x27544ec80ae8333)))) (q (q (q (w 0x2d746de85170b1a 0xb643de8d1b0a72 0x30541e685450ee2 0x2be21e87e51b52) (w 0x287447c8b4b1c81 0x121c0bc86f11dce 0x63c2c285890fa2 0x105a16cc37b16ba)) (q (w 0x18545b988d5181a 0x1e340ef813f05aa 0x18240a48031029a 0x5ee30a817a85ab) (w 0x1c1c72c87b90e81 0x120440f884b19da 0x314c4a6894f0426 0x9f450e84231c82))) (q (q (w 0x77c0ee866902f6 0x1e3408787330616 0x33c0d382d5031e 0xb56304814d0292) (w 0xdfc50e812f1259 0x15942e4817b1702 0x19a40c787330c2a 0x247c4a6810a85c3)) (q (w 0x33dc425890f0c8a 0x842085c6690e66 0x2d2c59189c91ab6 0x129c15085948423) (w 0x11740a28a650306 0x78408a82ff035a 0xfa468f87d101ea 0x1a443b684870ae2)))))) (q (q (q (q (q (w 0x1bc441987b903da 0x774074824f003e 0x19a41c9835f0472 0x3240358a1d061a) (w 0x89c08787070ad2 0x253a07ac8e9031e 0x1a2c0248e430116 0x160468f81ed0c32)) (q (w 0x3242ef8875119a 0x20ec28980f5022b 0x2354476891b1102 0x15a42b3821111f2) (w 0x77409f80c90216 0xc340c787330472 0x43c170806b143a 0x1e34304814d044e))) (q (q (w 0x65c0a482d503be 0x21a412440f585aa 0x16ac26088e5007e 0x1bbc2658ee3186a) (w 0x19e41a5820502ea 0x3f42cc41458956 0x5fc25581450646 0x9dc30a85650b92)) (q (w 0x5240f781f303be 0x8c4304814d019e 0x2f1207ec78d01ea 0x43c10786691e16) (w 0xc2c304814d01fa 0x1e340c780cf034e 0x52407a81ef03e6 0x4fc46a8b7281fb)))) (q (q (q (w 0xc944ac806b0592 0x1e340a482310806 0x77c07e8609029a 0xf9450e406b81ea) (w 0x2d7407588510d72 0xdec59584ab01ae 0x252c4098b1704ce 0x77c0c786151902)) (q (w 0x35e09f81a70f1a 0x13342c4817904f5 0xc840eb814901ae 0x35e018806b0f1a) (w 0x32f445e82130f05 0x18542b6856b0942 0x101c0ef81dd0596 0x3d611981d7021e))) (q (q (w 0x1f4403083ab0a11 0x3d426682a705b2 0x43c161837b16ba 0x5240c781a701ae) (w 0x1e340eb83210466 0x1862b7806b0502 0x394c383826f0385 0x204c676808b0626)) (q (w 0x184c0c184811142 0x3c6c4a6894b129e 0x10e45328e3d143a 0x43c1e0841f0862) (w 0x77403080f9032e 0x8cc0ef8149031e 0x15bc3c6806b03ae 0x23d446687ea80c3))))) (q (q (q (w 0x394c4a589511aea 0x16408c40d79902 0x2fc0c3803f1226 0x3ac428835d0996) (w 0x370201fc4ab173e 0xca44fa40598866 0x328463b8a1d131e 0x253402c809d103e)) (q (w 0x20c16f87ab0cf6 0x12e43b98c81057a 0x237401f86130306 0xdcc255813f0192) (w 0x77434b80310d76 0x8e43c681df031e 0xfe0d3830b029a 0x35c1a6861b0091))) (q (w 0x15a42b3813f07a6 0x7dc20382c308ae 0xc2c01f810f02f6 0x5240ee80cf034e) (w 0x1840a682810466 0x1ac19081d703be 0x1fc18f0f1a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,76775054542658520934039611),(1,16175153261),(2,1612467893906513955),(3,1842008533760098308),(4,128658296529007),(5,9335137995266167136363),(6,16175161575),(7,13825851550),(8,8781713157805590405275),(9,132507124900009),(10,1139534415011471541),(11,129208120254647),(13,1148556459149582519),(14,1062978720179380399),(15,342297763620552713),(16,37637703914686886406763908695383292535163236999221),(17,4686035996356653801525),(18,3136257265096450080786),(19,8818399453978650075290),(20,229256563482677),(21,132503433453721),(22,30830486299436118354182174),(23,1787965339641208836),(24,15503532185),(25,17114652897),(26,8892375605650314944670),(27,4612122919274396926029),(28,873798943896756375),(29,1067480119575486633),(30,23576378033471526839533598),(31,76776124679017317713477801),(32,17716936713),(33,17717067785),(35,11275534473),(36,2877989338365145890834),(37,139100503318692),(38,120960574742707),(39,7158192487895150117023),(41,856739739850376759401481920540),(42,1842014031989407748),(43,1139542662220947609),(45,139103321907369),(46,15348263060567642005554),(47,14094924830806597451855),(48,76776124679017319793852585),(49,72846562340419668203036763),(51,13691617436),(52,959374485857140888),(53,9372085532107344707764),(54,132502493905049),(55,1342130966160039973),(56,102816485286052),(58,12482682931),(59,222656339492894),(60,855785096552456355),(61,382843905034723349),(62,1071986469458370723),(63,12148088985),(64,67708000215087108511219864),(65,1071983718196175017),(67,8892389116448324624553),(69,1914091971288031279),(70,1085491219550281888),(71,1531292598487629901),(72,37782326446705131743641625),(73,120959836307546),(74,132506655137967),(75,17114685671),(76,70729097265500169579045018),(77,60149798141751235799932432834730622980),(78,13020446739),(79,38388006967741344731799556),(80,10182981076687983411221),(81,8670816494189718904986),(82,9371954896378042433595),(83,72846488553453821007102113),(84,127242468005662085500534803),(85,524942193923226597285644402839),(86,131957033582760),(87,5172640919135237649580968480530612),(88,1135028616360730715),(89,819753549076562071),(90,106397868842561390946910240),(91,117110203654323),(94,25692219515670119061856277),(99,34897388199037962686445561363583082366148811104260),(102,959378883836551337),(103,12215287865),(104,130857387696297),(105,1144043513472352425),(106,626468692793520295266110079066),(108,959373385405841557),(109,70126183859674299409703065),(110,21103421447709748394294634281234161701),(113,7527113854721564467354),(114,116558635663509),(115,76170960720853417929351259),(116,107598382906339412232339474),(119,93696436745360302324047897),(121,16175128729),(123,909835989534859443),(124,15503646889),(125,4868360206518596101343747023110309),(128,140204713050300),(129,13577312605488443400233),(130,106664910143639),(132,127005808156824),(133,21103786600415719801335651348534067225),(134,9335133492216296284343),(135,1884262),(138,263428731430605572010899292967267177323546225779351570),(139,4103682881634031541742461359224244942940733474),(141,208915598319661),(143,1085498914051006617),(144,4612194985665333264454),(145,102816485286051),(146,1612350795918270511),(147,16980517099),(148,7017953911644213732114844082192388),(150,1071984270166532259),(152,139104395993146),(154,8458391270392524250981385372491826),(155,16980386005),(156,940872817863784683876055998468),(159,1245208),(160,479136183784248837468421668687070768627716),(161,4649961295812330651530511231687954487438835756),(163,8670929080880995778709),(164,1474612),(165,102814874558554),(166,1736788),(167,8523418180336443785364),(168,102815008776282),(169,873801142919979098),(170,9335137992517119631467),(171,13020618931),(172,104466155479210),(174,8523323608043005337778),(175,15101116506),(176,1039908021006615113566446321668),(177,22971841336692315527487492),(178,56221765798940719293644882),(179,8892389092256921264297),(180,130869614444426742494085140),(181,8892393595856011739300),(182,2089050),(183,2064508),(185,8264997132317454934192),(186,100067035119783),(187,56826413423918640950165658),(189,38387564200849228696297522),(190,8634071626479874457757),(191,55012766304932638669578276),(192,7342504655672929123519164234039314),(193,14966702170),(194,11437233557518980227103),(195,1630372891680661578),(196,210015244001311),(197,208915598368813),(199,1966192),(200,4612194981816639905828),(201,115463853326510728799469599),(202,520012608485546825750212538089488433618981),(203,12282306713),(204,1148549861408694441),(205,8892393620046274273449),(207,132506654990472),(208,17114652855),(209,1139542662221307994),(210,29319919523413264909443097),(211,1490998),(213,1139513522344313002),(218,14094609578827983323160),(219,1724947384008138837),(220,4686036005152746823733),(222,1603350193397735469),(225,2256104348320290904778213977706487876501900310215504707588),(226,1148518522240229545),(227,107605835413450544845873187),(230,1342104577746755623),(231,2089201),(232,571991791252185129),(233,128451984121095870547787811),(234,8486326532155280498841),(235,1917034),(236,139104396075212),(238,5),(239,1835104),(240,139103053381722),(241,71939794188730202393526444),(242,13020651699),(244,12765570287955625025562),(247,1376296),(248,195720250761257),(251,69825901027375),(255,15503376479),(256,132507124990121),(257,127244054709397895025958953),(261,38387563989156953713926185),(262,1612358492499599401),(264,8376949637234073241957949209985028),(266,76473192121717729059578008),(267,23576045938032805247467550),(268,16980475994),(269,752757008528485587979675664392),(271,16980287594),(274,72846340961471986327167134),(275,129208119910569),(276,15906545869),(277,8892393622245230207066),(278,8560329682882506670243),(280,1144046259231162536),(281,1917037),(282,127008761110697),(283,1711470125062791260),(286,1058470170266607778),(287,14094897809208430526543),(288,104575551798932478733279283),(289,72846488553451071154380890),(290,115465772828334772180533345),(293,115465772058179096544157803),(294,13825990843),(295,1747458785141817348),(296,12581102847218529509402),(297,1612420623699329062),(298,139654890127590),(299,959378882964111529),(300,72544072581563231969386664),(301,71939794188743396801601717),(302,8892159402627806052516),(303,72544035616009244175040664),(304,6862999512079604842516),(305,1080961228623634597),(306,72846525217233645398728857),(308,11437553315291949621270),(313,309519165776215360380472844292),(316,918838790138970266),(318,1139539910891741274),(320,1917027),(321,9371981919625543401554),(324,12483739699),(325,76473192175760924520816792),(326,18279055414909408562669486732063522834),(329,229263878889564),(331,71032767656525664064331957),(333,8523409192930545942680),(334,1058469622255837274),(335,1486240109874995269),(336,129206509404355),(337,208924121587772),(338,38386973855495973406957600),(340,4612172461069321281586),(341,8301971685257696772255),(343,1040444775969775794),(344,10995047629754472947746),(346,4612172440176251281444),(349,17114652841),(352,3456788386330035060783271328283228950782746628),(354,10920972421984172711972),(355,102816485163156),(356,1022595298863129988764430721109),(359,500914421684394360923958560714569323610116),(360,210015244501039),(361,131953275003048),(363,9335133466374819872928),(365,8633923006042702536882),(366,1139537714083176617),(369,999920077448519770),(371,2089185),(373,2089191),(375,14765695171),(376,1369155862660497452),(377,64382863973879465500647514),(378,1139527815928389801),(379,8670992148869508694197),(384,8670929084730360348836),(387,72846451614927475808051290),(393,8855491124145750261802),(400,131957099847791),(401,131407411994782),(403,15100919966),(406,17114734775),(407,140204713050325),(414,59157542074355938311269647907220111388),(416,1053965466496311332),(421,130857656180902),(422,1878047777616207907),(423,8892371099848845746345),(424,71032767683538465534156964),(425,990909028694925477),(427,1058467972988395610),(428,8892371076209278525598),(430,122059347935322),(432,1139543212782067865),(433,69827377897575),(434,1711436585461522509),(436,122060556288090),(437,1085497817156591772),(439,8154307658476785270941),(440,2089167),(441,15503532195),(443,569516497928940579173858214038),(445,16980287693),(447,38387453493360439895416858),(448,1085497264783564953),(455,8486326532155280474265),(456,13356212885382383886439),(459,119989835609852520901795844),(460,130304879992992),(461,132506252443801),(462,9408974513344721887283),(465,1058472919582498986),(466,140203505017057),(467,1058473471284469929),(468,626467483535794395298984558682),(470,132506252148889),(471,8117526758670178992284),(474,129208120107174),(475,948299853193923863182257569851),(477,132506655146191),(478,139103322062938),(479,132506252443855),(481,139103322210394),(482,1085491219550085273),(483,118790096345335697382801426),(484,1013430874988077146),(485,563003835665784909),(486,1148549862079783065),(487,1058472920320860250),(488,113261980065942),(490,76775571236162711860994139),(491,427412266969547655196163672719884716097540),(492,102816485294239),(493,130857387450534),(494,100617260753065),(497,4746564224816147030676105101246615),(499,40047699464045247918351818167210459226),(501,12765628835850292469837),(502,1787965339506991108),(504,1765480880501809182),(508,22971841336692315527544836),(509,8523418196279563821224),(512,8376949634211537309488239060926518),(516,1139543212580888757),(517,4807510496083836706063858986582165),(518,8744711555226547888280),(519,13691756725),(520,99517077889177),(522,71031550094847359164178591),(523,130857656180905),(524,1013432525530710106),(525,9335047897981899915421),(526,123707340472473),(528,1044962120230682792),(533,1085497266528444583),(534,7822338329890272903333),(535,11476992165),(543,129206375243866),(544,17114448063),(545,129206240960602),(546,72846562344933713190977710),(547,1062978720179544154),(548,14966972506),(549,129206509461594),(550,140201558532279),(551,626470505924134915615684264088),(552,13355929156956256428111),(553,123709890928730),(556,115457101750639501997621278),(559,104576769284041344838918215),(560,5132034008153062113255467483734168),(563,139104060137653),(565,378345254753460293),(566,178126521458757),(568,139103992979546),(569,179226771349575),(571,1603350193733214249),(572,123709890863194),(573,139103322218586),(574,76473229015207525947449496),(575,123709890592858),(576,3449189),(577,13171245517045613633572),(578,139104395632730),(580,126035128862781461175377924),(584,1459212463857246274),(586,9335110942878520787034),(587,15101321306),(589,139103993340085),(591,1013412181545541783),(592,179225630400578),(596,1085491217872265369),(598,11437733509854579318837),(600,15503990991),(601,123710025097306),(602,127008828022935),(603,7194581494808709414930),(604,14966579290),(605,208922913775708),(606,33249445018061265269309482),(607,1085481872694739113),(611,139103322153141),(612,1040456323258032279),(614,139103053717594),(615,855785096552505507),(620,1139539912636686517),(623,121510330343514),(624,121510330736730),(625,72846303856305310170136739),(626,122060555894874),(627,139103321890906),(628,8265136757101452034139),(629,9298154425229186924635),(630,9371954918370355429467),(631,990909029768667298),(632,484618584977394653929560391133286231146500),(633,9298167940975871361115),(636,1058466871261904986),(638,1085491219281666229),(639,14499703851815465615364),(640,195719647174733),(642,93090940984534540164202549),(643,1148518521971687575),(647,1013431976244641948),(648,17114603707),(656,72846340961487380832125018),(657,76473413581746696030167209),(658,13208440770558865891363),(660,2576101250941131395784070798860322),(661,7268458568388285448242),(663,569508035374402786927337349256),(666,1531292598890307604),(669,842272647664648340),(679,1085496718383702214),(680,7017978670445036409790575547867140),(681,16175128802),(689,71032767570948473843105882),(697,1747438439814627332),(707,1085491218543575176),(711,15532644931812305838116),(718,122059079737503),(721,129208120000693),(723,1769956437951479812),(728,83566709350441),(733,1135030266232471725),(736,132506655137975),(744,129208119943349),(768,123709353795741),(772,16980467925),(792,1783467236833591300),(794,1711436585461620827),(796,2089195),(798,140200014946457),(803,103366375415972),(804,309519166034514816707214950404),(807,1823999633479925764),(812,8892389113150460780705),(819,1805985234970443780),(822,23576857594774246886965252),(825,1878057675569782834),(834,129208119910581),(835,1085471976418877609),(836,578529539658616447770048764928558920663075),(845,1044931881915941017),(849,14056842373115293614106),(863,17114685665),(873,1603350193397997645),(879,120960574726306),(881,13355938164705535516714),(892,224855362748446),(895,139104396075189),(896,213860246470686),(898,11437553335083360256055),(901,15168192699),(904,217708537167902),(907,4686036005156035502171),(908,139104395632809),(909,222852783929093840212819329028),(922,13578415989046484197455),(924,33852911673072113168908292),(927,215509513912350),(933,1751936541212688388),(935,1787965338231652356),(937,132507192090782),(942,132507192058014),(947,140203773485214),(957,225330175238654026754770034692),(958,15503646873),(959,37782916783066031587999818),(963,1823994135250616324),(964,314460346836157933512206548996),(965,139102516510882),(966,2080894),(967,71939794188743397942329500),(971,61146779990770796011112817503074746372),(972,628946386445522133719029514414),(980,237501088940082),(984,216060678782980),(988,1751946989861617668),(1009,1769961388371099652),(1013,3136257270044453732370),(1015,2804202359321729925138),(1016,3984938119419493122068),(1017,1787979085415464964),(1018,562164749229097570219685738814962668101636),(1019,255041340828965974745089818628),(1020,213861655527428),(1022,6896247071901274332296635362852868),(1023,4612194985665668808784),(1024,15168135351),(1026,3514709),(1028,3449173),(1029,8523395661787611512982),(1031,3252489),(1032,8458074322377181040175263919734821),(1033,3416427),(1036,22971398560786952654913540),(1037,1711436583985127484),(1039,3449141),(1040,58488323967010291819058233144317779972),(1042,130869835760325128897200163),(1043,8892186430823445373088),(1045,233103042428978),(1046,918837140133249183),(1047,3252501),(1051,104575662488404121520398365),(1056,3514649),(1058,3219739),(1061,231453774987314),(1062,235302065684530),(1064,100065961246871),(1066,1878054926387961875),(1069,3383643),(1078,16980345013),(1079,3186987),(1089,3416373),(1090,1896085269292834854),(1093,3547445),(1096,3615976216347537866788),(1101,102816485245081),(1103,3383611),(1104,3416411),(1106,229254751731762),(1107,210015244394575),(1110,4612149942521025634345),(1115,3252549),(1117,213860246675522),(1119,179775386009630),(1124,1085470876840091808),(1126,12986944728738130272281),(1131,3416405),(1134,29622261658783013325389849),(1136,846779546632339631),(1139,959373935094497432),(1140,15772082339),(1141,127558852812995),(1146,3514721),(1149,127557644714179),(1150,1044962121438855363),(1151,855787295844262058),(1157,3481959),(1159,29622077164319029198209049),(1162,3481963),(1163,37782916796577929981739082),(1164,3984938117768413618217),(1169,106389051217826614904086559),(1170,227055728476210),(1174,139100771770522),(1177,68726657818669),(1179,11363577185613537116185),(1181,486442641329258546),(1187,38387564232380472663433271),(1194,102816686727321),(1195,563009333156814868),(1196,12550856857),(1198,1085479673134489769),(1203,1720444883825385534),(1204,179225630400581),(1205,17114603703),(1208,4612100382032457539620),(1211,1711436585125765173),(1212,38387453542908282603651134),(1215,572019282264277054),(1218,1720444882751307807),(1221,8486376073401455673506),(1223,1387139475112747028),(1224,1139542662825025693),(1226,102816619503766),(1229,93695551328666362029875225),(1233,1058463023441027221),(1234,7010609525906256240800),(1235,4612194957624632320041),(1236,140203706343593),(1238,4169446090902021226537),(1240,29621708125842119395303462),(1247,52178243255081260602010120081843200026),(1250,1720571878760603751),(1252,1720444883556900943),(1254,8892402629447102455981),(1262,1720571878760570927),(1268,100617462005913),(1272,12987079853770187432016),(1274,11437553315291949621286),(1278,113262516822174),(1280,123708883976353),(1282,1603335347977494563),(1291,8032611661429480801512135193804826),(1294,1523770),(1327,8892344065607100465333),(1328,113261980065945),(1330,13825990839),(1332,1085491220087218353),(1371,14130701413051953242153),(1373,13289054361),(1380,1892574),(1381,1720444884026351671),(1386,3383607),(1388,16980467937),(1396,8781708649255677542556),(1397,32644797429120939409686569),(1400,15772475570),(1403,3481957),(1406,1531305793096949842),(1408,272379151208766884959312298022),(1410,38387564223372723652878391),(1413,15705358435),(1414,4686036005155095937084),(1415,3383659),(1417,1630371791967707210),(1418,1085496718316355754),(1419,1630365194897940522),(1422,959367338091905177),(1423,140203504967863),(1424,195720318345252),(1425,3383655),(1426,1085468677548400800),(1427,127006143865001),(1429,1892502),(1430,16980476085),(1434,127008760996006),(1437,1085497268139327661),(1445,3383679),(1446,102763306790157805840408601),(1450,2924885),(1451,12544200348022960726041),(1452,3615944689499939045396),(1454,16980213949),(1456,1085470876437389472),(1458,33249260510079333622497321),(1459,13171547286260744151095),(1460,140200283381914),(1463,3416445),(1464,16980517077),(1465,12544222869319833788441),(1476,4685981960860928294960),(1478,1085471975949017248),(1480,140203907621047),(1481,1603350194404778020),(1483,1603350194001715241),(1484,210015244378174),(1486,14765695181),(1487,15503966358),(1489,1144045712696983711),(1491,3416421),(1493,886454532439454422123831173156),(1496,123707340529817),(1498,1711436585461309493),(1506,1612358493171146790),(1507,196819494158374),(1509,1612358493171146822),(1510,3121493),(1511,3121461),(1512,140200014946454),(1513,139104396091548),(1514,1139543212446818480),(1516,224306748088391),(1517,37782326334113491792052260),(1518,1612398075589779559),(1519,15101321390),(1521,71939794188723605458084010),(1523,102816686710948),(1525,123707340300436),(1527,4685914399168258334775),(1530,4686036005156035461182),(1532,1144028117624897718),(1536,1085495069049110735),(1539,15101190294),(1541,873802793664045225),(1543,959370086871089305),(1544,102266259726501),(1545,1139511872942653588),(1547,103365905473687),(1549,16980344989),(1551,102266125508775),(1557,1013414382045364377),(1559,855784546461098150),(1567,1715922041267961876),(1568,208915598762076),(1577,38387453335714659312222246),(1580,106665380077737),(1582,1711436585126076501),(1584,1612358492768493606),(1586,4612172461069388365874),(1587,11437260581316170539030),(1588,117110539198617),(1591,210563725279268),(1595,1896074272699867186),(1600,1720444884228071518),(1602,1085494518957334697),(1610,1612349146650828835),(1611,15704498285),(1614,3449191),(1616,3449143),(1617,130857454854339),(1621,13208364209366475661353),(1622,16980345019),(1623,93090424309049696622772249),(1624,1603340847884443689),(1628,37782326334113491792052244),(1630,572015983461122086),(1631,8486524692189158899862),(1633,139103724544169),(1634,14021128846213328314451),(1640,123156108107928),(1642,7018411948854286449054533474811925),(1645,1630365194897940554),(1646,1008898684031033397),(1650,15168102581),(1651,1603343596931948585),(1654,3481969),(1660,127008827957397),(1668,1657393389933281360),(1669,15100993695),(1675,11363577186163292930067),(1679,12987079838376688607257),(1681,115460939186895262470824063),(1682,4612194985665668546608),(1683,196819964190758),(1684,1085498367651094704),(1689,1622111),(1691,13355951675504417628234),(1692,1058450378654703779),(1693,1720444883825385566),(1695,8560118009301033082917),(1696,1711436585126076507),(1703,132505178325150),(1705,1603407919570575428),(1709,1720444883153936415),(1710,1720444883153903647),(1711,29621818896379103888711705),(1712,127558852673732),(1713,1711436584387518493),(1720,132507057873052),(1721,196271215050812),(1722,126034132639500296744484900),(1727,123709018464416),(1729,72846562344933715472982224),(1730,132506990682281),(1732,129208119943351),(1737,15772180658),(1738,131405465510039),(1739,15772065955),(1740,1720444882952609847),(1741,131957099831405),(1742,195720318378052),(1749,131405465313438),(1756,2974053),(1759,103366643867802),(1762,959367887847833757),(1763,1531274456948449348),(1765,9408717783985095516313),(1768,11437260581316170539046),(1771,1148557005751206058),(1774,1603340845535633449),(1777,15827743316089871400992),(1778,846777347407716521),(1783,69520245219352135603650710),(1784,4169446102448839639090),(1793,139104395993269),(1802,1612349146650714147),(1804,824258248886730900),(1808,1711436583582261277),(1809,208915598680141),(1811,13208440772759499759657),(1815,14899667097),(1820,1711436584387567645),(1825,1720444884227678255),(1829,14093884491596361588791),(1833,572019282264440900),(1835,122608164405407),(1839,106389641527148872808898592),(1840,1630372891680661546),(1844,1860040527677186101),(1845,115761584032634301682720819),(1856,132506252460252),(1871,107605761446326966176481300),(1872,120960574726297),(1873,15168135349),(1880,1711436585126027349),(1882,563012082405703748),(1884,1711436583582212125),(1885,195721459228708),(1886,846779546229661850),(1887,12986944728738600050713),(1888,64079857656643871470452887),(1890,1720444884227645487),(1893,70124486750212318741995656),(1897,15385413319322950934635),(1907,195720318345284),(1916,4686036005155968368732),(1917,38387453497865138430525490),(1920,563008783803654212),(1921,13356212885382383886434),(1926,106663500832919),(1933,1818831),(1934,38387342839913744695730217),(1937,139100503318676),(1944,123709890928812),(1947,1711436585058967637),(1956,103915929772194),(1959,132506654990502),(1964,13691756731),(1966,8892398125847408255189),(1970,12544222866021097578525),(1974,1878069771338784859),(1976,855784546662473897),(1979,1040440927007817886),(1980,7342702750563246543845719276347490),(1989,15504007351),(1996,17114652846),(1999,117111143178393),(2001,1022418282630906004),(2002,132506252460185),(2003,14295670937),(2014,842270998262964375),(2017,34156102471260893585268777),(2026,104465887043750),(2027,15385080012813586153514),(2028,15503630499),(2030,112162468438180),(2035,7859231810341714550933),(2044,1711499815500619836),(2053,113261980008599),(2057,999899734268461214),(2058,228706942173246),(2060,1085498367852282029),(2068,1035932929870848162),(2070,109413689368734),(2076,72846451614928575588163759),(2079,1080994218401947820),(2084,11585118260682169860122),(2095,14094370921041806483550),(2101,132506252443807),(2102,9298240007367345021140),(2110,13577366650333441122352),(2118,563003836001329229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475392 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123c47a88cd1031 0x2e2415f829112a2 0x7741898c811ca6 0x1660eb8233031e) (w 0x23b4440811501d1 0x159c10888f911aa 0x2874186810b0ad2 0x65c087813f0516)) (q (w 0x5240ee803f01f2 0x1840a682390466 0x63c3c6806b03be 0x375a030c32f007f) (w 0x34dc01084cb01ee 0x244c24e8487091e 0x24946f8893b04ce 0x15942e484bd1096))) (q (q (w 0x8cc0ef8061029a 0x5240cc81a70616 0x75c395816d0ce2 0xfc175810f0c72) (w 0xfe09b8021831e 0x3bea030c47b0785 0x34dc1608529007a 0x244c246829508a2)) (q (w 0x12f4425893b1abe 0x4fc07780610aca 0x4945e28c9500ae 0xc2c09a888f120e) (w 0x63c0ee80cf034e 0xa0419082330292 0x84173878d03ae 0x16c01f814d021e)))) (q (q (q (w 0x9c0b2403d8042 0x18b442880b31b2a 0x15943098bdf0c52 0x18456480d10b32) (w 0xa0419080310956 0xf401082e70f1a 0x3672013c03d01f2 0x121c50e861316ce)) (q (w 0x16146568ac9034e 0x9c0a685ff021a 0x8cc0eb8321007a 0x2b6401082e70f1a) (w 0x9b445f40218042 0x37c430e861f12d2 0xa240b2893b097a 0x542b28a1d0a46))) (q (q (w 0x75c119818f029a 0x4043c684e70642 0x126c140810f0826 0x9e09b80211986) (w 0xa942bd811313e9 0x253450e88091942 0x1ca410287d71d46 0x2cd409f86150aca)) (q (w 0x171c03f80d5082e 0x89c33c82dd034e 0x40401381df0f1a 0xf60a680210826) (w 0x5ec2e48e6b0fad 0x45a01fc7330c2a 0x32542b3800717b2 0x212c42a8ced1796))))) (q (q (q (q (w 0x25344a5894f193a 0x69c1448acb03ee 0x19a4399814d03ba 0x15e3c68a1d021e) (w 0x37941ee80e50929 0x9f402b831d1e46 0xf4087807f007e 0xe7c0c78239029a)) (q (w 0x40401381df0f1a 0xbd201ec0210826 0xf6010803d09b2 0x184c2e388cd1041) (w 0xea4136826b05ba 0x204c47a8565162e 0x25344a589511096 0x3e40d382891c96))) (q (q (w 0x287409f81d703ba 0xc840a6807f042a 0x9c0ef818f0f1a 0xf414084130202) (w 0xd7202dc021073e 0x379423080e5207e 0xfc30980571e46 0x85402d810f00b2)) (q (w 0x8e40a6807f027e 0x9c0ef839f031e 0x8420981010f1a 0x3f9c3c54027807a) (w 0xbd41bd8f231bca 0x860108413004e 0x1c745e981e11835 0x3b408c40278432)))) (q (q (q (w 0x24dc0fa87eb003e 0x222c2ed85df0afa 0x1ea448788051082 0x7e064830b109a) (w 0x77c09f830b11b9 0x5240a68281034e 0x305c72b8b9e807b 0x1e7c0418d4e807f)) (q (w 0x2f545ae803f0eba 0x8435a83050956 0x6ec21d8464807f 0x2b6400581d680af) (w 0x1e32005c03f0042 0x2e005805985ce 0xc143608bd503b1 0x2374145807480b7))) (q (q (w 0x5340ef813f007a 0x16c585800b0292 0x20201ec03f0042 0x1e643e78ba305ca) (w 0x1b045ea8b5d0402 0x7843e64061860a 0x1b045ea8b5d007a 0x16c030871d060a)) (q (w 0x840e7803f0016 0xd840cb83808017 0x845b8800b0042 0x402005c0210e32) (w 0x36e458b40218826 0x1ac19081d719ce 0x8c419281ab04ce 0x2c0f7818f0292)))))) (q (q (q (q (q (w 0x23a4055403d8f1a 0x3ec26c81d506ee 0x2c025838b0826 0x3f5201fc03d063a) (w 0x1f6420f817304c6 0xc84119828118de 0x104c02581e7007e 0xf6005878d007a)) (q (w 0x2bc09f8b730299 0x240440282eb079a 0x18e411982810d1e 0x5b4010814903e6) (w 0x77c00581ef007a 0xa3201fc027007b 0x11442b6856b084e 0x2c3c49287df041a))) (q (q (w 0x32c447c8b4b1646 0xc340eb810f0012 0x1863be813e80b7 0x16c5b8814d11ba) (w 0xc00581ef061a 0x942001c615024e 0x4fc0a68b730b92 0x24b44ac8b71025e)) (q (w 0xfc30a8003143a 0x1e32001c03d03be 0x5241408003065a 0x1a3a001c03d024e) (w 0x3714227403f8cde 0x13a202dc413181e 0x21b4596841b0a32 0xc741c5805b090a)))) (q (q (q (w 0x5fa001c03d0006 0x3c7408781f301e6 0x5340a4800b03de 0x75c0ef8027034e) (w 0x32c3cb403d8006 0x1244458103131e 0x159c481891d0c32 0x35d46ae87d70ad2)) (q (w 0x82c4d68ce718de 0x77c0ee818f0642 0x8cc0f781f30616 0xf43c681d70502) (w 0xc0d3800b019e 0xf63c6814d0292 0xf402dc12700d5 0x8cc1408918807b))) (q (q (w 0xc0d3800b03de 0x5b42b286390292 0x40201ec14d007a 0x912035c403039e) (w 0x2c8c58786131592 0x339c63788f91902 0x75c1408b71031e 0x1e3401e81df0466)) (q (w 0x52400581ef03e6 0xfa4241405b80b6 0x40450e81f319ce 0x2dc4035821f031e) (w 0x7bc0a4803d00b6 0xf6001800b019e 0x74a02dc6ff0811 0x4ec02487ef040e))))) (q (q (q (q (w 0x16ac2d684d3027a 0x23941f588370aa2 0x212c41587450e86 0x18541448a1d02ca) (w 0x9c02d85c90aca 0xc0d381dd007a 0x5340ef800b03de 0x204c781814280b7)) (q (w 0xc7c4a582ed091e 0x5946408b891ca6 0xc2e485650c2a 0x2c0f7803d0826) (w 0x16c0c7814d03be 0x1a3c6dc824a80d7 0x102c233407598de 0x79c44d835b1322))) (q (q (w 0x1d6209831f00ea 0x31dc42a81eb0e35 0x15344a6894b18de 0x2c14725897f0a96) (w 0x1d41448a1d0846 0x16c0c7832100d6 0x69c0ee803d0f1a 0x77c00581ef0006)) (q (w 0xa040eb8233029a 0x16c0e7802080b7 0x107c80a405b807a 0xe840f4847d1142) (w 0xc7c1638c13025e 0x1e3430a814d0b92 0x2bf420981270202 0x17242b282c911aa)))) (q (q (q (w 0x4043c6814d03be 0xc7c02d81270826 0x16c01e8471007a 0x1e04176879680d7) (w 0x1ec43fc83f1049e 0x20dc2d6813d0276 0x252c4a788a119da 0x159430a8bef1b32)) (q (w 0x1ac50e84710b92 0x49c0c781010f1a 0x77401e841300b6 0x2c0f78003034e) (w 0x2dc4001c14d03be 0x394c243825880b7 0x31bc64e823b04a6 0x63c6408b89129a))) (q (q (w 0xf43c6861500b6 0x77c00581ef0006 0x16e0eb82810466 0x21b2035cb710041) (w 0xc035805b099a 0xe0018609007a 0x4fa01ec3950759 0x2204657805b8736)) (q (w 0x1ae0f9830d1cd2 0x4c203ac919034d 0x7bc001815500d6 0x1ae0eb85650016) (w 0x7bc0018b9100e9 0xe1402d40758016 0x1d43c6815500d6 0x2c0f780030aca))))))) (q (q (q (q (q (q (w 0x75c119814d0292 0xc56c8281004e 0x69c0d58a1c804f 0x26b448c8e690612) (w 0x2c0f78ce711f2 0x16c2b283bc80b7 0x61c58b84cb04ce 0x2c3c11980030642)) (q (w 0x7bc0eb8ce711f2 0xa0402c818f0016 0x9c0a681490006 0x1f7a013c00315b2) (w 0x2c5c2d483470766 0x162419081870172 0x2d2c587888b00b2 0x339c4d688f91206))) (q (q (w 0xc345b8818f0346 0x52410f8a1d03e6 0x17fc56c8cad03de 0x9e001800b004e) (w 0x31a02cc0031c06 0x70447c813f161e 0x79c16b868f18de 0x8cc0ee804b0716)) (q (w 0xc84005828103ae 0x5450e849b0f1a 0x5342b280590042 0x2e001802709ce) (w 0x1242ea80c10af5 0x1234137826d0136 0x187c30e88d51226 0x2494425893b097a)))) (q (q (q (w 0x1594005828902ca 0x77400a814d143a 0x139c0eb82810466 0x126c010878d0642) (w 0x131c02c8003004e 0xd62001c003004e 0x2e182839300ae 0x14aa00ac4971591)) (q (w 0x57c6b085650ba6 0xc2c35984ab0ac2 0x69c0a4816f0502 0x34001814d0b82) (w 0x9e24b85968043 0x3a04332865917bd 0x35c4115404b8ac2 0x8ac6df40598296))) (q (q (w 0xcf202dc6f107d2 0xd34452811b1d72 0x1ae5d388d716de 0x361434881f303dd) (w 0x1fc446d86f115ee 0xd2434587c480eb 0x237c404888b127e 0x1d603a857c8103)) (q (w 0x20e75c85e7187d 0x4fc0648075004a 0xc3c3d3816f007a 0xc18581a70622) (w 0x26e5e687fc80eb 0x43c33480750291 0xfd40fa82b480eb 0x1d405fc70f015f))))) (q (q (q (q (w 0x1d6001814902de 0xfdc2f380810af5 0x4740f980428103 0xf409f80c9195e) (w 0x1cfc0c48193034e 0x277436985a7101a 0x252c47c888100be 0x249441e888f120e)) (q (w 0x19a40b781dd114a 0x14021403d8006 0xd3441e8907023a 0x18c440688bd0e9e) (w 0x6b41e580c90b4e 0x3e9433185c7027e 0x15a42b384971d02 0x5bc0ee803d0aca))) (q (q (w 0x1600185610cd2 0xfdc2f380cb1971 0x10e2f283ca807b 0x5bc0a4803d0009) (w 0x5240b780bf0006 0x2d5436940058006 0x1ee401285730b02 0x1d400240bf8ad2)) (q (w 0x26a002c78d021e 0x3ae42f380cb0102 0x14618787a700a2 0x1601080050299) (w 0x1d618283ab04c9 0x1e9c19b808302dd 0x35cc07440818006 0x2d6404080250e1e)))) (q (q (q (w 0x1e9c334814d02de 0xcdc19a8311061e 0x20608780030666 0x83410482f1048d) (w 0x22640128041070e 0x169c348880d10fa 0x32c06480c3067e 0x349a041c66903ba)) (q (w 0x1bc4394868f1a7e 0x1b046c28013060a 0xe6c09f838503de 0x15ec2e3837d0cd2) (w 0xd7c0a487790106 0x22944838867019e 0x249446a808f11f2 0xc0b7814d0cd2))) (q (q (w 0x26e2188a1c8107 0x249447c81bd0105 0xc334814902de 0x3c21c84ce8107) (w 0x9c25184a7020a 0x20c2b28d0b02be 0x141be80cf0102 0x43c0a681490f1a)) (q (w 0xc341ce40058042 0x73c00240218006 0x36ac5ef8f1a800b 0xe4c02b825d0446) (w 0x1f12013c3050026 0x165a040c343179e 0x1072041c3df0166 0x8d2059c1c1164a)))))) (q (q (q (q (q (w 0x6d405a40c3869e 0x2d5c7b2885311a2 0x3192063c7a707da 0x177406383450aea) (w 0x23d4349848d091e 0x1204404881f1696 0x12ec49f89391286 0x1de400682330502)) (q (w 0x5bc0ef85dd03ba 0x31e0f980030f1a 0x1faa061c3930185 0xd047808c650ad2) (w 0x177411981d70502 0x356001816f03be 0x69c185803d001a 0x52406381ef0186))) (q (q (w 0x31e0e7800302de 0xc4402880251121 0x102028c7a7061e 0x86c05a873f0362) (w 0x21f44678bab047e 0x23bc483894b101e 0x35d431885a710ce 0x7cc8468051007a)) (q (w 0x10633485dd115a 0x347c4ee84b71815 0x241c4a58431047e 0xc440358a1d11de) (w 0x17743d3830d061e 0xc1c9866902de 0x10c433f8c0a80a3 0xfbc05aca1d1002)))) (q (q (q (w 0x14401e8cb901aa 0x1774015813f0192 0x1e3402081ef0726 0x7740b781df021e) (w 0x1efa015c0030ef2 0x24fc25d87c300b6 0xd7c46a88090802 0x1141478eca80a3)) (q (w 0x15e47b2813f004a 0xc4450e8051169a 0x5243d3830d061e 0xc14360816f0bba) (w 0xaa028c0030726 0x221a015c149018e 0x263c109886f0d12 0x2fc2b986c703da))) (q (q (w 0x77484681f701aa 0xfbc01e878d0cd2 0x17741858cb907ea 0x7c001816f03be) (w 0x7e33481df0192 0x19545f1829311dd 0x26944b881ad143a 0x40a40f38f490a92)) (q (w 0x1e6c765852f043a 0x1b41d580db0d36 0x4fc08f8075008a 0xc1401581a7003e) (w 0x1e3402081ef0d82 0x17740a481dd0ef2 0x31c087816f03be 0x287200fc1cf0006))))) (q (q (q (q (w 0x7a015c95919ba 0x4fa00fc14d000a 0x255450e404192b2 0x7bc1c2813f19ba) (w 0x1e341be81490186 0x7c067800500b7 0x24545a5824480db 0x24fc4a08939193a)) (q (w 0x5bc2ee80758976 0x128435040bf8006 0x81445e8749018f 0x8fc12e87e30092) (w 0x252c0f381ed1a3e 0xa404888ef120e 0x19a40b785dd03ba 0xc2b38569027e))) (q (q (w 0x14448780bf016a 0x4fc1c281ef060a 0xdf40b785dd0292 0x43c334878d019e) (w 0x65c01540518006 0x77c0a6814900a2 0x143c6801f019e 0x7c067832d00da)) (q (w 0x7bc5cb81d6800b 0xc0b78b271b12 0x1ac28284f0803f 0x2e9c662888311ae) (w 0xd9438187bf1d72 0x5340a481dd16de 0xc0b78005031e 0x99c5878e608057)))) (q (q (q (w 0x36241ef88f903ae 0xfa42188325003e 0x1c0c5da87c1143a 0x7a028c00302de) (w 0x2fac09f401f8902 0x7c13080b90192 0x5243818051127e 0x342200fc00302de)) (q (w 0x1ae39f83f1114e 0x1b608d83650b4d 0x2461fa81f50b1d 0x169c1e38569011d) (w 0x12044048091011f 0xf4035806d127e 0x69c18581931d8a 0x1c0c0a481dd003e))) (q (q (w 0x7e001878d02de 0x7cc6ee8d170049 0x98459381ee804b 0x5241fb80cb0406) (w 0x1b6001816f0e06 0x223c48e894b003d 0x534002818f0056 0xf4047806a803f)) (q (w 0x84492402b9d8a 0x24e42b283a50502 0x7c0b685d30f7e 0x140c78703029a) (w 0x7e001816f0292 0x2e5c1928af103ad 0x5240b781ef0462 0x120407c8003019e)))))))) (q (q (q (q (q (q (q (w 0x63c0a48051127e 0x863c680cf000a 0x9200fc01f0066 0x207c24081f3007e) (w 0x9407c81ee804b 0x1efc49f809100da 0x7c0a681df0bba 0x524002818f0e06)) (q (w 0xaa01fc00302de 0xfc0d3830b1aba 0x12040a481dd0122 0x2504676893f1012) (w 0x17743df89391696 0x1c0c00f814d03be 0x1e340b78005031e 0xc40f7402b8006))) (q (q (w 0x1efc49f8091004a 0x4fc38181df0bba 0x5bc0d3830b007a 0x5b45b9803f0006) (w 0x24fc40481490056 0x63c38185dd0f7e 0x77c0a6816f000a 0x84012c003003e)) (q (w 0x5b45b980608043 0x202401280cf0042 0x77c2ee87bf127e 0x1c0c0a68149003e) (w 0xc0b78005031e 0x5b429a814c803f 0x2e4c03d800302de 0x1efc49f84811012)))) (q (q (q (w 0x19a438181491d6a 0x5340b685d3021e 0x9540c7800302de 0x160018005003e) (w 0x67c69482fd001d 0xe6c83580470eba 0x3c343ae401f8d66 0xa541fc40219656)) (q (w 0x3cc2012cacb0da2 0x1acc00f85611676 0xc681c8bde8057 0xf62a984c91655) (w 0x23f41b9802101a1 0x165a010c6b50ac2 0x4b47bb8bdf1e1a 0x23ac3a6854f074e))) (q (q (w 0x8940c1403f8d6a 0x2b242558b2b096a 0xb2028c6b50aa6 0x108c4fa8b99038e) (w 0x108c38287da805b 0x3ef2030cad51696 0x3c2cb8f0d050e 0x23ac1d381e517be)) (q (w 0x2cac256834a80db 0x1d740dd82aa80f7 0x3cc415c82b30f3e 0x1acc2b0801f0056) (w 0x15846c1804a803f 0x23e0258f5d0057 0xac053882d0ea5 0x3cc42fe87150606))))) (q (q (q (q (w 0x3d746c2402b8096 0x15ac1eb40a78096 0x2fe225835c816b 0xf8475e824d0306) (w 0x173420040c980b2 0x138438982428197 0x173426b85ae81a3 0x2e404040d58ad6)) (q (w 0x2062c2858b0b8e 0x19c22184df0125 0x9e41f0827f03ca 0x34606880591eb2) (w 0xc342f180c51971 0x1c3c27f40d787de 0x7d424083c681b7 0x98415a893f0176))) (q (q (w 0x77406b80db0f82 0x5bc0a48a1d07de 0x56c4df40bb8006 0x24e465c8bdb113e) (w 0x1c3c06d8d630bc6 0x28206bc3ef061a 0x212c44f904902b6 0xad449f893900de)) (q (w 0x2ec06b87c104c2 0x1dc39f882f10ee 0x17c4ee8d5b0e22 0xa41f789071296) (w 0x5bc0ee8a1d061a 0x1be00186690292 0x1641268449017d 0x11b474f40a181a2)))) (q (q (q (w 0x2e9c029833b0672 0x1fca029c8a11106 0x19cc4528491140a 0x22dc3348ba700a6) (w 0x1ce4491873e80a7 0x252c02f89dd0fb6 0x19a402988ef120e 0x199c42486310c2a)) (q (w 0x7746b187c301b6 0x17341d8878d0ef2 0x5bc386870f03be 0x35420040538006) (w 0x232c39f8d5d031a 0x1c3c2e6805501b6 0x2d2c3ed885b0e1a 0x31402040bb8c2a))) (q (q (w 0x4cc6ae8169034e 0x5bc1fb85cd035e 0x11644f840418006 0x106020800302de) (w 0x23d402f89dd0176 0x250c4a28c9d1696 0x1c34029893f1272 0x19a43bc816f03ba)) (q (w 0x77c3c683b10d8e 0x357406540538006 0x18c42d387f30e7e 0x2ee001816f03ba) (w 0x4a42b6818d0091 0x77427a848b122e 0x5bc6a0893910b6 0x10405d40bf8006)))))) (q (q (q (q (q (w 0x1a3c34681ed017e 0x1d243ed84810122 0x24fc49c89450e8e 0x350438b88ef1296) (w 0x28430a80531eda 0x15bc363806f0762 0x1de40ef814902de 0x106001878d0cd2)) (q (w 0x27746ad81ed042d 0x252c15a805f18c2 0xfbc0dc8aeb120e 0x14e334830d0052) (w 0x32f44a581cd1fad 0x2214489406f9a76 0x132c4bc8b13059a 0x186430d83690e7e))) (q (q (w 0x169c43b806f0c26 0x31046b185c70c9e 0x1c5c49986691c46 0x277406e87d680df) (w 0x354c3478b130dc6 0x120464e89151696 0x1bc49f89411272 0x75c004893300a6)) (q (w 0x1a5c33480410466 0x77c0a4816f03ba 0x1c92020c0030f1a 0xc30840538006) (w 0x2ee001816e80df 0x16ea05fc00304a9 0xc83640c58006 0x34600182a28197)))) (q (q (q (w 0x6a06ac00301cd 0xc275401b8006 0x37600184f281af 0x13a001c0030161) (w 0xed41ed8f77049a 0x19e46df81770d5e 0x104006810e809f 0x171c01e40b1800a)) (q (w 0xf605d80051882 0x15b416887430091 0x11bc02886150e2e 0x69c1858193124a) (w 0x36740f781ed0186 0x32845a58b971d76 0xf449f89390902 0x75c14081490176))) (q (q (w 0x10408780b10466 0xf63c681df000a 0x10603981b10281 0xc944ca83dd2015) (w 0x107c62c81a680a3 0xa44a587db0046 0x390c01640238176 0xd8c38181a71ab6)) (q (w 0x120407c878d0176 0x24fc447894b03de 0x63c5da8029134e 0x171c27c402d8176) (w 0x3672039c7bf1a82 0x252c63784811022 0x2c64998703129a 0x3204072c6131591))))) (q (q (q (q (w 0x75c14080b101cf 0x2ec0c7878d01a6 0x1c2a058c1df017e 0x1cc14283a30886) (w 0x118a039c6791a82 0x36fc1ef8cd105a6 0x34e218832512b2 0x35743cb872900f5)) (q (w 0x33b45a580d3034e 0x24fc4a089391942 0xb450e81dd00e6 0xfdc1fa83e903be) (w 0x1c0c0f781f3056a 0x1ce05d878d031e 0x24740d38d5d0f2d 0x339c6378ba701a6))) (q (q (w 0x1cc0eb82810642 0xad41f483f507ee 0x287405881ef03e6 0x77c0a481dd005a) (w 0x63c38180bf0f1a 0x73c016c0bb007a 0x1fcc3bd8a16807b 0x202039c30d18ca)) (q (w 0xdc402881a70616 0x7740398a1d0176 0x206363816d0176 0x18c430981851cbd) (w 0x1fcc3f681a70092 0x1ca4028856d0ad6 0xce41678a1d18ca 0x110404083f707de)))) (q (q (q (w 0x227c65081dd06e2 0x7b4048894311ea 0x327439a81ef090e 0x22c5c98ee71962) (w 0x250467689390cd2 0x1c0c31a893f0902 0x77c0b680bb0b9a 0x1440e181d680a3)) (q (w 0x22c5c98ee703da 0x33b424081dd0ade 0x24e442d8941122a 0x5b431a893f0122) (w 0x14605d870303be 0x32840d0807b034d 0x63c0b68635127e 0x77c087875f0176))) (q (q (w 0xb401e818f00a2 0x35203dc0050292 0x144087807b0576 0x63c016816d000a) (w 0x165a016c149007a 0x28432f84e5093e 0x1cfa01ec453092e 0x17c4ee8789130a)) (q (w 0x19a401489071296 0x1ee0158a1c80a3 0x7742ec80db00a2 0x1c0c0c7870d0e1e) (w 0x2d2028c10f0176 0x24e40f6884b113e 0x8dc1868971127e 0x52405d81dd143a))))))) (q (q (q (q (q (q (w 0x43c33480510056 0x1c3438786c70292 0x2ec381818f007a 0x1cfa028c005005a) (w 0x2e6406d861f058a 0x252c2ec87db0fb2 0xa44b881d110ce 0x116c32f408183e6)) (q (w 0x2f7c222804f1e62 0x740318011139a 0x1d340f78081143a 0x144258803f0cf2) (w 0x1bc4381818f007a 0xb40a480bb03ba 0x140405a4011800a 0x1204425889f00e6))) (q (q (w 0x17c4ee81f503da 0x252c15a893f1272 0xa41f78977120e 0x7ba00ec669061a) (w 0xad408781f3007e 0x2ec0ee83ef003a 0x52401e807b0d8e 0x760088005005a)) (q (w 0x89c49c8061034d 0x2ec50e8231176a 0xf60c7878d0292 0xfe25886bb00d9) (w 0x240c3f982071049 0xc2c0f9868f1232 0x1fe4177809c809f 0x18c443b8275009e)))) (q (q (q (w 0x175c2ec864f0ae6 0xec400a86c70b8e 0x169c27a8cd4809f 0x64c3d1806b108a) (w 0x216c3478ddd068a 0x207c6508ced1696 0x24fc4a089390902 0x82c02783f70f7e)) (q (w 0x34e46c481a70616 0x7bc0f982b507d2 0xf41d8824d007e 0x63c05f84b1002a) (w 0x77400880af003a 0xb43c681490176 0x27140874011800a 0x75c244894b120e))) (q (q (w 0x5240ee86430176 0x84016401d8ade 0xb400e801f000a 0x39c05f401d800a) (w 0x12244a5801d031e 0x142b7801103ae 0x190c0a480bb03ba 0x23fa008c78d005a)) (q (w 0x195c041401d8862 0x8615683ff0732 0x4201ec9cd0f1d 0x142c037403f839e) (w 0x5441ae84e502fa 0x13e600824d001e 0x9341f380850972 0x13a028cc010a42))))) (q (q (q (q (w 0x198a027cc850306 0x17e0dd85610c5a 0x3e940e088c917bd 0x197c534882c80c3) (w 0x18e31681bb011a 0x13b2035c1b70fad 0x299462c406d820e 0x2872037c4a3094e)) (q (w 0x60c07f8959014a 0x1146f740739c5e 0x2140ce81a90256 0x2aec2a0807309da) (w 0x1161be80ff1c5e 0x55c02684df11cd 0x1bc2c9818307ba 0x4fc1c281ef019e))) (q (q (w 0x26a026c149007e 0x1b2011cc590046 0x23ec2cc85930aae 0x185401186c100de) (w 0x4fc1c281ef009a 0xfc0678005008a 0x8e0ef878d0292 0x12fc28b82b700a5)) (q (w 0x29c6c2806f004e 0xfc06780050ac2 0x52409f838503de 0xfc067837d0166) (w 0xcb406740238046 0x33a011c023007e 0x73c01f802300b6 0x2c00f8004804f)))) (q (q (q (w 0xfc0678023004e 0x8e2d881488017 0x9e21e8dcb18b1 0xfe2e986a30f7d) (w 0x1161e4829d001d 0x164a026cb1f0035 0x3ac0ff405380de 0x1b600580be80b7)) (q (w 0x1afc2c98bdd03ad 0x2ec01489070c56 0x1cc2888a1c80e7 0x2c0c78149005a) (w 0xb2039c10f0022 0x4600880730066 0x10f41be80691815 0x33c0138011019e))) (q (q (w 0x7cc0f780050022 0x5b405d810f0322 0x121c0a4800b031e 0x2c0c786691d6a) (w 0x1b40b685cd021e 0x7ba002c1df0176 0x33c07c877d0046 0x3492002c0050022)) (q (w 0x10f43818c2b05d2 0x43c58f81d70e56 0x13450e83ef031e 0x33c002800b017e) (w 0x9e05d81490022 0x7bc002862b00a5 0x2c05f80270046 0x348a005c011019e)))))) (q (q (q (q (q (w 0xde401485931296 0x55c1178a1d095e 0x57400787ab064a 0x2ec2588d0b14ca) (w 0x2c002837d0292 0xcc3c68011019e 0xcc4002c0050016 0x364c06c8e188017)) (q (w 0x46002831d11d2 0x8e00281d51639 0x2013c5cd02c1 0x2e72000c205083e) (w 0x36ac12e402989c2 0xd4c0dd83bf0f3a 0x2e342af85fd0452 0xc141cf895d0d0e))) (q (q (w 0x3cc41d7402d800a 0x13600281fd03f2 0x8a4287842b17bd 0x18047ea8a5f00ca) (w 0x14e00284fd0716 0x143c2fe81fb1fb9 0x10e431483bf2026 0x1804685805314ca)) (q (w 0x112c2a34053800a 0x1b606d873e80d3 0x14685902d02bd 0xe84183865e80e7) (w 0x1ee00284970382 0x2c40d81630a69 0x9e00580268103 0x1632041cbb10009)))) (q (q (q (w 0x1f12042c51b05e6 0x18f4002408b87e6 0x1fe03f80048123 0xd4252803907a1) (w 0x8b433c854f0776 0x14359831d0716 0x7c01d8d84806b 0x2545ef401f800a)) (q (w 0xc8c1ea40399592 0x2565958017020e 0xe2c18e8447055d 0x3e2c3d6409b800a) (w 0xa6a04ec005063a 0x1a1400240a18b8e 0x1ad40ba8b14814b 0x8f41ed8ca30886))) (q (q (w 0x1d3433c80a51b2e 0x104400240a5800a 0x2be2d18004814f 0x22a058cce50009) (w 0x12e42ce408b8bb2 0x2dc00240b38956 0x1a63a88068816b 0x2de002900b07a1)) (q (w 0x3140b88d7103c5 0x1124225835d06ae 0x307c12e40898112 0x125c2298e80818b) (w 0x6ec04680cc819f 0x2fe481489fd0032 0x1804026802d04ba 0x262a00cc005060a))))) (q (q (q (q (w 0x29942678a5f0926 0x161c74083bf17be 0x17c8168083008e 0x10b41b7402d800a) (w 0xc28a840f01ae 0x17c8168587005a 0x14041804700a6 0x2fe41728a00805b)) (q (w 0x14207895d16c2 0x20e2598418809b 0x236002831d055d 0x336002822109c5) (w 0x1ca438b84e10109 0x142ae84990f36 0x214207819a810b 0x1ad401d8087192e))) (q (q (w 0xee00280cd060a 0xdd2042cfa70009 0x113403c8f710a0e 0x21e002831d06e2) (w 0x141fe831f0191 0x11421f80e28193 0x1418f80590126 0xe84002404588fe)) (q (w 0x34e1c680048127 0x1206ac39f0009 0x101400240d787fa 0x38e18f800481b3) (w 0x12073c00b0711 0xc7400240e986aa 0x37e06f800481d7 0x12070c0e10009)))) (q (q (q (w 0x2f4400240ef8716 0x3de413800481eb 0x1207ccbe70009 0x27a400240fb9d82) (w 0x4067cf800481fb 0x12081cfa30009 0x2d84002410b98d2 0x44e8168004821b)) (q (w 0x1208ac1670009 0x53c00241179da6 0x46e20680048233 0x12055c0ab0009) (w 0x2da4002411d84ae 0x4961fd8004823f 0x12093c3d10009 0xd44002412994c2))) (q (q (w 0x4b61ec80048257 0x12098c6470009 0xe3c002407180e2 0x4de0ac8004826b) (w 0x1209dcfd90009 0xf1400241238246 0x50629d8004827b 0x120a1c9a30009)) (q (w 0x1a1c00241458dbe 0x52e27780048293 0x120a7c2970009 0x17440024147828e) (w 0x556750800482a3 0x120abc2f70009 0xc04002415984b6 0x57612c800482b7))))))))) (q (q (q (q (q (q (q (w 0x9204cc0990009 0xf8c002400b8016 0x160ea8004804b 0x1eb20afc6810ac5) (w 0x334407b416181c6 0x1c40a3814081ef 0x4da038c1150246 0x4c208ac433050a)) (q (w 0x7606b801d085e 0x35c09684350829 0x56c217815e825b 0x4c607180d702c2) (w 0x9340a080e10079 0xf64e6815900fa 0x1f60f587f31249 0x48c08e85fd0295))) (q (q (w 0x28c022414781c6 0x26202cc0e300b2 0x33433d80f902a6 0x38c35a80d5009e) (w 0x36402c404f81ae 0xb8c05b4045808a 0x47427083dd0306 0x44b3405981d6)) (q (w 0x45c483894b1a4e 0x1e3400881d70012 0x2ec08780ef01d6 0x31a000ca1d00b2) (w 0x1be423482051182 0x109464e8c0b185e 0x2fd449f861b083e 0x8cc00484bb1df2)))) (q (q (q (w 0x14742ab806903ae 0x1bc1ee8183016e 0x77c08786690f1a 0x177405d80ef01d6) (w 0x4605d81df029a 0x287202cc7510111 0x2aa008c0010022 0x2dc5328127099e)) (q (w 0x3bc07580590252 0x40a685dd00ea 0x605d801103be 0x405a80290239) (w 0x38e46ad866c8023 0x2dbc4a684771c46 0x223c6508747174e 0x108c1c1899b18a6))) (q (q (w 0x2ec0ee81f7041e 0xa4042813e8053 0x1e34087801103de 0xa240d38a1d03be) (w 0x62c2b940118002 0x16605d81dd1c42 0x212c3fb8473178d 0x230402c893f193a)) (q (w 0x27243ed87010df2 0x10c0fb84231ab6 0x1a605d81dd0cd2 0x347c3dc85250e01) (w 0x212c5b788f500b2 0x25344a58951193a 0x19a40fb804300d2 0x10e05d81dd0bba))))) (q (q (q (q (w 0x16605d8e2300b1 0x53403f8043027d 0x1d1c45d404383be 0x32ac34e856700b2) (w 0x252c64e884b16de 0x7bc1078069129a 0xa24008814d0086 0x1e3450e8001034e)) (q (w 0x60ef810f0cd2 0x10c46df80f70039 0x52a008c10b01ae 0x38c091811d09c2) (w 0x178c005401d8002 0x8cc00484bb01a2 0x244c087866903ae 0x77405d893f1c46))) (q (q (w 0x75c7138c9d129a 0x69c00e81ef0262 0x77c3c6810f0022 0xe441ef400b8002) (w 0x259c4a0841f122a 0x75c11980090976 0x32405d80e3021e 0x32425d401d81ae)) (q (w 0x177400e894b16de 0x77c000800b029a 0x33c000c0bb0f1a 0x7603980008017) (w 0x4c74084790099 0x10e00e8001092e 0x1584025901908fd 0x224c4858cab0e52)))) (q (q (q (w 0x19a403d813f1336 0xeb409f40598846 0x2c04034c37d0706 0x108c02c81d70012) (w 0x10c0f7810f041e 0x287400e81a70512 0xb6a00ec0010f1a 0x11406b80e301de)) (q (w 0x3a0408d847e8087 0x238404180d51b0a 0x35c07180d50952 0x107c14f87de80b3) (w 0x99c00381371196 0x1b3c36881eb091a 0x21544a78ebb1aa6 0x241c4858ba71026))) (q (q (w 0x69c02c81ef1c4e 0x75c11980090086 0x2c0a6801d008a 0x43c334878d0002) (w 0x312000c0bb03ba 0x1d4426d86eb1822 0x35418283dd016e 0x3ac08e871300ca)) (q (w 0x75c0048ef8800f 0xa92005c0bb0f1a 0x37441b680e70222 0x15cc44c874b0426) (w 0x388c71c818b01b6 0x252c6508b6f1eda 0x36642b6856b129a 0x69c14482830846)))))) (q (q (q (q (q (w 0x2c0878239000e 0x77c2e6878d0c2a 0x2ec0ee8a1d0002 0x250c0d98de2800f) (w 0x1f6c22c81390f12 0x774386870f1ab6 0x104036401d8176 0x25445b788f51c72)) (q (w 0x1c3c386801d1296 0x1c4200ec0bb03ba 0x1f6c590824100fa 0x252c240885b1ab6) (w 0x35047b6893f1272 0x1d1c30a85cd0cd2 0x7405d81dd0e92 0x18542e687470e92))) (q (q (w 0x72020c0bb143a 0x385434c87f308be 0x32744508631041a 0x1c344a6894b07e6) (w 0x1c5c3eb8b0d0e1e 0x18542e686690082 0x7605d81dd143a 0x43c00e8023027d)) (q (w 0x760f7878d03be 0x554053851501b9 0xa24014813f0202 0x1c0f7801d034e) (w 0x40ef810f0ef2 0x135a003ca1d0f1a 0x231c05b89170a3a 0x2f43a783dd0e1e)))) (q (q (q (w 0x371c18d8319091a 0x202442581a50a6a 0x1fc0138037027e 0x159430a85cd0cd2) (w 0x1e340ef814d01d6 0x2ba200ec1dd0176 0x1d4407481db014e 0x4a40028135197e)) (q (w 0x3bc07580fd01fe 0x212c1dc837e800b 0x4fc0208027161a 0x77c30a85cd0cd2) (w 0x2ec0a68565143a 0x740f7800503ba 0x1c0a685650506 0x1b1c0878779143a))) (q (q (w 0x17343c686150016 0x1605d800103be 0x10bc007814f0dd5 0x19fc0ab812b025a) (w 0x1c406b8115007a 0x252c82f8140800f 0x35c438a8f6d01c2 0x7605d86150de2)) (q (w 0x1a011cab70fad 0x7bc0118729003a 0x19a400881a700e2 0x202003c1df0c2a) (w 0x24e462e8e230e1e 0x1c0a682c911aa 0x141d880e301ae 0x77c2e686150016))))) (q (q (q (q (w 0x774000878d021e 0x35400c40058176 0x1ca4047400780a6 0x242c7138cab03ae) (w 0x1c0f7899b1126 0x14c0d382890846 0x287408786690f1a 0x1e002813d027e)) (q (w 0x3ac02b83dd064d 0x4a005c30501aa 0x159433481650e52 0x3a0428c804c8023) (w 0x4430980131b0a 0x43c0a6878d0016 0x2e0008007000a 0x26c2008c0ef0059))) (q (q (w 0x69c211820f00d2 0x43c334878d0022 0x5342b28a1d000a 0x2c0f78001000e) (w 0x3a041b580fa800f 0x18a406a8d85180e 0x5240df824d028e 0x35c071810d0952)) (q (w 0x11542ac8d7e8017 0x3cc40b58021049a 0x121c13380e90b0a 0x3aec6a986d103ce) (w 0x389c4838ba71026 0x75c1198009034e 0x19a4015805300c6 0x43c0f780d701c6)))) (q (q (q (w 0x2c3c680bb027a 0x161a009c005000e 0x129c0df80670a2a 0x12c00786630006) (w 0x158406b81150062 0xac4007400380be 0x130401784a710e6 0x354c3688487091a)) (q (w 0xc545d3881308ee 0x69c7138b65120e 0x75c11980090022 0x17c03080470006) (w 0x35c1d886690ac2 0x5342b2810f03de 0x2c3c680bb03ba 0x40098005000e))) (q (q (w 0x107c48a8f788003 0x177462e8bf51282 0xe05d80e3029a 0x21a000c1cf0001) (w 0x24c01d400581a6 0x4f4000878d03be 0x4642a940078176 0x1c06f80010126)) (q (w 0x35401d4007839e 0x2ec00081df0f1a 0x3bc09280b08013 0xa4a005c0090002) (w 0x4240a2805d0b8e 0x405280bb034e 0xe0c50e84230512 0x1c09f81ef034e))))))) (q (q (q (q (q (q (w 0x1fcc3fc8bee801f 0x81c07685730c62 0x319c711818b1c72 0x252c6508b6f06ce) (w 0x108c30a8d99129a 0x3c05d81dd0706 0x4fc00581a70512 0x77c50e878d000e)) (q (w 0x2004c00903de 0x26004800f803e 0x4ec595867b0049 0x35c008c15102c2) (w 0x400380090016 0x202a003c1cf001e 0x2cc7a784490156 0x1df400380c3011a))) (q (q (w 0x3ac00086b3045a 0x3cc000400981de 0x1a9c67c81028017 0x79c3098729173e) (w 0x28741a08d991596 0x12ac35980d5009e 0x12ec49c8b4b034e 0x77c2ee8001001a)) (q (w 0x243c68007029a 0x9a2007c0bb02da 0x4e0008d9900b6 0x1ca40a981770d59) (w 0x35c02880030cfa 0x10841c18013143a 0x32845a5800f03de 0xa0425d893f1272)))) (q (q (q (w 0x12ac00681d70466 0x17740b681a70f1a 0x1acc003814d03be 0x24005813f0002) (w 0xe400040098176 0xd411940098012 0x4641dd400b8002 0x3bc00080c3011a)) (q (w 0x1c0a689570172 0x2e00580090176 0x3e119800d0001 0x2d2c2698d5d0091) (w 0xc543bf87450e86 0x185438b8939062e 0xa043c68f370552 0x400681cf03ae))) (q (q (w 0x53400485d30aca 0x3c00581a7000e 0x401c80bb03be 0x2fa003c18f0003) (w 0xa8405b40098002 0x3ac0e28079020a 0x121c07a843d01de 0x173408786691d6a)) (q (w 0x240b68b1f03be 0x1312005c0070176 0x11c3b387ed0b22 0x2c05680ff020e) (w 0x43c3348eb5090e 0x77c2e6843d01ea 0x2ec004816d163e 0x50a005c0070002))))) (q (q (q (q (w 0x121c05a858b1b26 0x17341398eb5029a 0x69c0b686bf03be 0x77405d80070cd2) (w 0x2e087800b0012 0x3ad42a5854d08d5 0x173413987ff0242 0x77405d800703be)) (q (w 0x140d382e7001b 0x19c46cd800902da 0x43c00581d70e56 0x1600380010176) (w 0x3ad42a4848704bd 0x5b40ef85cd0ffe 0x1cac3388d9b0012 0x4087800b03ae))) (q (q (w 0x44c4b580070176 0x2407a8091020e 0x15b40c0400f800a 0x3aec0458fc303d6) (w 0x2e9c5b78813143a 0x32ac00689070a22 0x240b6800f034e 0x75c39586711b36)) (q (w 0x140f7810f0016 0x1600080bb000e 0x2600387030175 0x2e00283cf015d) (w 0x1eb2006c0950009 0x340028679016a 0x11241ab400b8016 0x3bc04d808d0196)))) (q (q (q (w 0x3662006c0050002 0x2d2c00681a71a66 0x12ac0ef8c5d1272 0x140a68703002a) (w 0x28743c680070176 0x185404f400d8016 0x2ec0a6801703be 0x3e002800703ba)) (q (w 0x3c0d380e51b31 0x3ac449c8b4b143a 0x2c0a68703001a 0x1c05d80050f1a) (w 0x1404b800502a2 0x12006c1d70017 0x147c4a3400f813a 0xfcc02a88cb09aa))) (q (q (w 0x11d427b8ff90316 0xedc5fa897f16de 0xc8472584231296 0xa0400781a70f1a) (w 0x24003800d0002 0x4e00580bb03ba 0x35c007810b0021 0x460028013143a)) (q (w 0x44001801503bd 0x35c3c683210502 0x240068013143a 0xe00580050002) (w 0xedc5fa85a512fd 0x1e341908e4b0846 0xa04001800f034e 0x2405d800d000e)))))) (q (q (q (q (w 0x3102008c0010016 0x1c5c0ef810b0142 0x3c3c683210006 0x240068011143a) (w 0x2c00080bb000a 0x7c40ca8eba8027 0x120467689151696 0x4c49f89411272)) (q (w 0x1c5c0ef814703de 0x28743c683210006 0x24003800d0022 0x4600580010176) (w 0xa0466d83970551 0x1c447588941122a 0x174c5fa84290c3e 0x534035861d034e))) (q (q (w 0xc00783210022 0x2ec00681dd0f1a 0x400580070012 0x77a007c16d0007) (w 0x1431a80118066 0x1c05d800f0006 0xcc4d4815c8027 0x600180050002)) (q (w 0x12043948d9d090e 0x340048013127e 0x77c2e68eb48027 0xa040008033090e) (w 0x1400380bb001e 0x3afa000c00b0006 0x1240ef813f0c2e 0xa2418d80330efa)))) (q (q (q (w 0x3c0a685d3143a 0x5605d8003000a 0x4bc3f68613007d 0x2ec2b2811f086e) (w 0x54001800f0012 0x23d4398872f0e52 0x72c75a848d1286 0x120475d82810552)) (q (w 0x5342e984bb127e 0x2c00480070026 0x4e00780bb001a 0x147cc876b0001) (w 0x185c32440018006 0x2ec0ee8007001e 0x28743fa8011001a 0x4c14089390aca))) (q (q (w 0x40a685d30976 0x34001800503ba 0x2c05d800f0012 0x4cc06080a8800b) (w 0x1dc327878701e2 0x69c43b8873005e 0x13441d8801b04e2 0xafc14c80050392)) (q (w 0x3aec83e8b1719b6 0x12342408ced122a 0x3ad449f894109f6 0x15942e984bb0ffe) (w 0x4c1408001029a 0x2c00181dd001e 0x2405d8007001a 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475392 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3333,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z895 u114 114),Z4016,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u96 Z1510 96),Z2368⟩,⟨⟨(R u71 Z309 71),Z3563,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z4135,Z1041,Z1041⟩,(R u65 Z1682 65),(R u121 Z2532 121)⟩,⟨⟨Z512,Z3782,Z512,Z512⟩,Z1202,(R u6 Z1923 6),Z2762⟩,⟨⟨Z686,Z3930,Z686,Z686⟩,Z1378,(R (R Z2143 u44 44) u58 58),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3385,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z4039,Z928,Z928⟩,Z1546,(R u107 Z2409 107)⟩,⟨⟨(R u1 Z377 1),Z3591,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z4158,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1768 u36 36) u43 43),(R Z2620 u59 59)⟩,⟨⟨Z555,Z3829,Z555,Z555⟩,(R u121 Z1251 121),(R u7 Z1965 7),(R Z2801 u114 114)⟩,⟨⟨(R u71 Z726 71),Z3950,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1413 96),Z2278,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3437,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z963,(R Z4060 u60 60),Z963,Z963⟩,(R u96 Z1570 96),Z2432⟩,⟨⟨Z428,Z3651,Z428,Z428⟩,(R u7 Z1116 7),(R (R u100 Z1847 100) u108 108),(R u100 Z2692 100)⟩,⟨⟨(R Z602 u5 5),Z3877,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1291 u58 58),(R u71 Z2002 71),Z2819⟩,⟨⟨(R u96 Z784 96),Z3976,(R u96 Z784 96),(R u96 Z784 96)⟩,(R Z1450 u61 61),(R Z2326 u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3501,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z4084,Z1001,Z1001⟩,(R (R u96 Z1636 96) u128 128),(R Z2485 u128 128)⟩,⟨⟨Z466,Z3733,Z466,Z466⟩,(R u71 Z1153 71),Z1886,Z2739⟩,⟨⟨(R u6 Z647 6),Z3905,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1330,(R u100 Z2054 100),Z2844⟩,⟨⟨(R u65 Z835 65),Z3998,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1477 u125 125),Z2343,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z4023,Z902,Z902⟩,Z1514,Z2374⟩,⟨⟨(R u71 Z313 71),Z3569,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4139,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1698,(R u50 Z2551 50)⟩,⟨⟨Z521,Z3787,Z521,Z521⟩,Z1216,(R u70 Z1938 70),Z2767⟩,⟨⟨(R u7 Z695 7),(R Z3934 u60 60),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1401 u32 32) u60 60),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3405,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z935,Z4044,Z935,Z935⟩,Z1552,(R u107 Z2413 107)⟩,⟨⟨Z391,Z3602,Z391,Z391⟩,⟨(R u70 Z1089 70),(R Z4162 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1778 100),(R Z2642 u123 123)⟩,⟨⟨(R Z577 u108 108),Z3837,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u121 Z1258 121),(R u7 Z1973 7),Z2806⟩,⟨⟨(R u71 Z732 71),Z3961,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1417,Z2287,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3446,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z975 u52 52),Z4066,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1575,Z2444⟩,⟨⟨Z437,Z3668,Z437,Z437⟩,(R u7 Z1124 7),(R (R u100 Z1851 100) u108 108),Z2704⟩,⟨⟨Z613,Z3881,Z613,Z613⟩,(R Z1295 u58 58),Z2011,Z2824⟩,⟨⟨(R u1 Z798 1),Z3980,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1454 u61 61),Z2330,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3510,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1009,Z4088,Z1009,Z1009⟩,Z1640,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z473,Z3746,Z473,Z473⟩,Z1163,Z1895,(R Z2748 u125 125)⟩,⟨⟨Z656,Z3909,Z656,Z656⟩,(R Z1345 u59 59),(R u57 Z2074 57),Z2849⟩,⟨⟨Z847,Z4004,Z847,Z847⟩,Z1481,Z2351,(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z4028,Z911,Z911⟩,(R u96 Z1519 96),Z2381⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3575,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1060 6),(R Z4144 u60 60),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1715 u36 36),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z533,Z3803,Z533,Z533⟩,(R u57 Z1226 57),(R u70 Z1946 70),Z2781⟩,⟨⟨(R u7 Z703 7),Z3942,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1405,(R u107 Z2214 107),Z2895⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3417,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z945,Z4048,Z945,Z945⟩,(R u96 Z1561 96),Z2418⟩,⟨⟨(R u65 Z405 65),Z3620,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),(R Z4166 u60 60),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u107 Z1789 107),Z2678⟩,⟨⟨Z583,Z3854,Z583,Z583⟩,Z1269,(R u7 Z1978 7),Z2810⟩,⟨⟨Z746,Z3968,Z746,Z746⟩,Z1428,(R Z2301 u61 61),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3470,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,Z4072,Z980,Z980⟩,Z1586,(R Z2459 u64 64)⟩,⟨⟨Z450,Z3691,Z450,Z450⟩,(R u7 Z1130 7),Z1866,(R Z2722 u61 61)⟩,⟨⟨Z622,Z3885,Z622,Z622⟩,Z1307,(R Z2034 u36 36),Z2835⟩,⟨⟨(R u1 Z811 1),Z3984,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1459,Z2334,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3519,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z4117,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1653 1),(R u57 Z2499 57)⟩,⟨⟨Z486,Z3760,Z486,Z486⟩,(R Z1187 u32 32),Z1905,Z2753⟩,⟨⟨(R u70 Z668 70),Z3918,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1365,Z2122,Z2855⟩,⟨⟨(R u50 Z858 50),Z4008,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1490,Z2359,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3378,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z4032,Z921,Z921⟩,Z1525,Z2390⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3582,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z4154,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1730 100),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z551 u44 44),Z3824,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1234 57),(R u70 Z1951 70),Z2788⟩,⟨⟨(R u71 Z717 71),Z3946,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1409,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3427,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z4055,Z951,Z951⟩,(R u96 Z1565 96),Z2422⟩,⟨⟨Z421,Z3641,Z421,Z421⟩,(R u70 Z1103 70),(R u100 Z1837 100),Z2682⟩,⟨⟨Z590,Z3873,Z590,Z590⟩,Z1274,(R u71 Z1994 71),Z2814⟩,⟨⟨(R u96 Z771 96),Z3972,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1434,Z2311,(R (R (R Z3104 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3483,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,Z4076,Z995,Z995⟩,(R u96 Z1625 96),Z2470⟩,⟨⟨Z457,Z3710,Z457,Z457⟩,(R u71 Z1146 71),Z1880,Z2730⟩,⟨⟨Z633,Z3901,Z633,Z633⟩,(R Z1319 u122 122),Z2045,Z2839⟩,⟨⟨(R u65 Z828 65),Z3988,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1466,Z2339,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3531,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z4121,Z1034,Z1034⟩,(R u65 Z1670 65),(R u121 Z2525 121)⟩,⟨⟨(R u107 Z504 107),Z3775,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u96 Z1194 96),(R u6 Z1915 6),(R u50 Z2758 50)⟩,⟨⟨(R u70 Z676 70),Z3924,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1373 u123 123),(R (R Z2138 u44 44) u58 58),Z2859⟩,⟨⟨Z873,Z4012,Z873,Z873⟩,(R Z1502 u32 32),Z2363,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3335,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z896 u114 114),Z4017,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1511 96),Z2369⟩,⟨⟨(R u71 Z310 71),Z3564,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z4136,Z1043,Z1043⟩,(R u65 Z1685 65),(R Z2537 u114 114)⟩,⟨⟨(R u107 Z513 107),Z3783,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u96 Z1204 96),(R u6 Z1924 6),(R u50 Z2764 50)⟩,⟨⟨(R u7 Z688 7),Z3931,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1383,Z2161,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3386,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z929,Z4040,Z929,Z929⟩,Z1547,Z2410⟩,⟨⟨(R u1 Z379 1),Z3593,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),(R Z4159 u60 60),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u107 (R u100 Z1774 100) 107),Z2624⟩,⟨⟨Z556,Z3830,Z556,Z556⟩,(R u121 Z1252 121),(R u7 Z1967 7),(R Z2802 u114 114)⟩,⟨⟨(R u71 Z727 71),Z3951,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1414 96),Z2280,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3441,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z965,Z4061,Z965,Z965⟩,Z1571,Z2435⟩,⟨⟨Z431,Z3661,Z431,Z431⟩,(R u7 Z1118 7),(R u100 Z1848 100),(R u100 Z2693 100)⟩,⟨⟨Z609,Z3878,Z609,Z609⟩,(R Z1292 u58 58),(R u71 Z2003 71),Z2820⟩,⟨⟨Z787,Z3977,Z787,Z787⟩,(R Z1451 u61 61),(R (R Z2327 u105 105) u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3505,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z4085,Z1002,Z1002⟩,(R (R u96 Z1637 96) u128 128),(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z468,Z3735,Z468,Z468⟩,(R u71 Z1155 71),Z1889,Z2742⟩,⟨⟨(R u6 Z650 6),Z3906,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1333,Z2061,Z2845⟩,⟨⟨(R u65 Z837 65),Z3999,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1478 u125 125),Z2345,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z4024,Z903,Z903⟩,Z1516,Z2377⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3570,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z4141,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u50 Z1699 50),(R u50 Z2560 50)⟩,⟨⟨Z527,Z3789,Z527,Z527⟩,(R u57 Z1220 57),(R u70 Z1940 70),Z2768⟩,⟨⟨(R u7 Z697 7),Z3935,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1402 96),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2888⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3410,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,(R Z4045 u60 60),Z937,Z937⟩,Z1553,(R u107 Z2414 107)⟩,⟨⟨(R u65 Z396 65),Z3610,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4163,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u107 (R u100 Z1780 100) 107),(R Z2644 u123 123)⟩,⟨⟨(R Z578 u108 108),Z3839,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u121 Z1260 121),(R u7 Z1974 7),Z2807⟩,⟨⟨Z735,Z3962,Z735,Z735⟩,(R u96 Z1418 96),(R Z2297 u61 61),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3456,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z977 u52 52),Z4068,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1576,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z440,Z3670,Z440,Z440⟩,(R u7 Z1126 7),Z1852,Z2707⟩,⟨⟨Z616,Z3882,Z616,Z616⟩,Z1298,Z2019,Z2829⟩,⟨⟨(R u1 Z800 1),Z3981,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1455,Z2331,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3512,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z4089,Z1013,Z1013⟩,(R u1 Z1644 1),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z474,Z3756,Z474,Z474⟩,Z1170,(R Z1900 u69 69),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3910,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1346 u59 59),(R u57 Z2081 57),Z2850⟩,⟨⟨(R u50 Z849 50),Z4005,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1486,Z2356,(R (R Z3262 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,(R Z4029 u60 60),Z913,Z913⟩,(R u96 Z1520 96),Z2382⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3577,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z4145,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1720 100),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z539,Z3805,Z539,Z539⟩,(R u57 Z1229 57),(R u70 Z1947 70),Z2782⟩,⟨⟨(R u7 Z704 7),Z3943,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1406 96),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3422,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,Z4049,Z947,Z947⟩,(R u96 Z1562 96),(R u107 Z2419 107)⟩,⟨⟨(R u65 Z408 65),Z3632,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z4167,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1828 100),(R u100 Z2679 100)⟩,⟨⟨Z584,Z3861,Z584,Z584⟩,Z1270,(R u71 Z1988 71),Z2811⟩,⟨⟨Z752,Z3969,Z752,Z752⟩,Z1430,(R Z2302 u61 61),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3471,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z4073,Z981,Z981⟩,(R u96 Z1614 96),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z451,Z3696,Z451,Z451⟩,(R u71 Z1139 71),Z1869,(R Z2726 u61 61)⟩,⟨⟨Z625,Z3886,Z625,Z625⟩,Z1312,(R u100 Z2038 100),Z2836⟩,⟨⟨Z814,Z3985,Z814,Z814⟩,Z1460,Z2335,Z3211⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3521,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1027 u5 5),Z4118,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1655 1),(R u57 Z2502 57)⟩,⟨⟨(R Z496 u43 43),Z3761,(R Z496 u43 43),(R Z496 u43 43)⟩,(R Z1189 u32 32),(R u6 Z1909 6),(R u50 Z2754 50)⟩,⟨⟨(R u70 Z670 70),Z3921,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1370 u123 123),Z2124,Z2856⟩,⟨⟨(R u50 Z860 50),(R Z4009 u60 60),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1491,Z2360,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z4033,Z924,Z924⟩,Z1526,Z2392⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3583,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),(R Z4155 u60 60),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1744 u114 114),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z552 u44 44),Z3826,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1235 57),Z1952,Z2793⟩,⟨⟨(R u71 Z720 71),Z3947,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1410,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3432,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z4057,Z952,Z952⟩,(R u96 Z1566 96),Z2424⟩,⟨⟨Z424,Z3642,Z424,Z424⟩,Z1105,(R u100 Z1841 100),(R u100 Z2683 100)⟩,⟨⟨Z596,Z3874,Z596,Z596⟩,Z1275,(R u71 Z1997 71),Z2815⟩,⟨⟨(R u96 Z775 96),(R Z3973 u60 60),(R u96 Z775 96),(R u96 Z775 96)⟩,Z1439,Z2317,Z3158⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3486,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z4079,Z998,Z998⟩,(R u96 Z1627 96),Z2476⟩,⟨⟨Z459,Z3712,Z459,Z459⟩,(R u71 Z1148 71),Z1881,Z2733⟩,⟨⟨(R u6 Z638 6),Z3902,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1320 u122 122),(R u100 Z2048 100),Z2840⟩,⟨⟨(R u65 Z830 65),Z3993,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1468,Z2340,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3545,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z4122,Z1035,Z1035⟩,(R u65 Z1673 65),(R u121 Z2528 121)⟩,⟨⟨Z506,Z3776,Z506,Z506⟩,Z1196,(R u6 Z1918 6),(R u50 Z2759 50)⟩,⟨⟨(R u70 Z677 70),Z3927,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1374 u123 123),(R (R Z2140 u44 44) u58 58),Z2863⟩,⟨⟨Z876,Z4013,Z876,Z876⟩,(R Z1505 u32 32),Z2365,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3337,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z4018,Z898,Z898⟩,Z1512,Z2371⟩,⟨⟨(R u71 Z311 71),Z3566,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,(R Z4137 u60 60),Z1045,Z1045⟩,(R Z1687 u105 105),(R u50 Z2547 50)⟩,⟨⟨(R u107 Z516 107),Z3784,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u96 Z1207 96),(R u6 Z1925 6),(R u50 Z2765 50)⟩,⟨⟨(R u7 Z691 7),Z3932,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3388,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z4042,Z931,Z931⟩,Z1549,Z2411⟩,⟨⟨(R u1 Z385 1),Z3596,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1079,Z4160,Z1079,Z1079⟩,(R u100 Z1775 100),Z2633⟩,⟨⟨Z559,Z3833,Z559,Z559⟩,(R u121 Z1255 121),(R u7 Z1968 7),(R Z2804 u114 114)⟩,⟨⟨(R u71 Z729 71),Z3957,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1415,Z2281,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3443,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z973 u52 52),Z4062,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1572,Z2437⟩,⟨⟨Z433,Z3663,Z433,Z433⟩,(R u7 Z1120 7),(R (R u100 Z1849 100) u108 108),(R Z2695 u114 114)⟩,⟨⟨Z610,Z3879,Z610,Z610⟩,(R Z1293 u58 58),(R u71 Z2004 71),Z2821⟩,⟨⟨Z792,Z3978,Z792,Z792⟩,(R Z1452 u61 61),(R (R Z2328 u105 105) u125 125),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3508,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z4086,Z1003,Z1003⟩,(R (R u96 Z1638 96) u128 128),(R (R Z2487 u108 108) u128 128)⟩,⟨⟨Z469,Z3737,Z469,Z469⟩,(R u71 Z1156 71),Z1890,Z2745⟩,⟨⟨(R u6 Z651 6),Z3907,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1339,(R u57 Z2070 57),Z2846⟩,⟨⟨Z840,Z4000,Z840,Z840⟩,(R Z1479 u125 125),Z2346,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z4026,Z905,Z905⟩,Z1517,Z2379⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3572,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1055 u69 69),Z4142,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u50 Z1701 50),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z528,Z3792,Z528,Z528⟩,(R u57 Z1223 57),(R u70 Z1941 70),(R u50 Z2770 50)⟩,⟨⟨(R u7 Z700 7),Z3936,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1403,(R (R Z2168 u105 105) u122 122),Z2889⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3413,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,Z4046,Z939,Z939⟩,(R Z1555 u32 32),(R u107 Z2415 107)⟩,⟨⟨(R u65 Z399 65),Z3611,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z4164,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u107 Z1783 107),(R Z2645 u123 123)⟩,⟨⟨(R Z579 u108 108),Z3840,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u121 Z1261 121),(R u7 Z1976 7),Z2808⟩,⟨⟨Z739,Z3963,Z739,Z739⟩,(R u96 Z1419 96),(R Z2299 u61 61),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3458,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z978,Z4069,Z978,Z978⟩,Z1578,(R Z2457 u44 44)⟩,⟨⟨Z443,Z3689,Z443,Z443⟩,(R u7 Z1127 7),Z1860,Z2713⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,Z1301,Z2025,Z2833⟩,⟨⟨(R u1 Z804 1),Z3982,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1456,Z2332,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3515,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z4114,Z1019,Z1019⟩,(R u1 Z1647 1),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z477,Z3758,Z477,Z477⟩,Z1176,(R Z1901 u69 69),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3912,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1348 u59 59),(R u57 Z2083 57),Z2853⟩,⟨⟨(R u50 Z854 50),Z4006,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1487,Z2357,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z4030,Z916,Z916⟩,(R u96 Z1522 96),Z2385⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3579,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1065 6),Z4146,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1721 100),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R Z549 u44 44),Z3806,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u57 Z1231 57),(R u70 Z1949 70),Z2783⟩,⟨⟨(R u7 Z706 7),Z3944,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1407 96),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2901⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3424,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z949,Z4052,Z949,Z949⟩,(R u96 Z1563 96),(R u107 Z2420 107)⟩,⟨⟨(R u65 Z411 65),Z3633,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1100 70),(R u100 Z1831 100),Z2680⟩,⟨⟨Z586,Z3866,Z586,Z586⟩,Z1271,(R u71 Z1991 71),Z2812⟩,⟨⟨(R Z760 u32 32),Z3970,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1431,Z2304,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3472,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z986,(R Z4074 u60 60),Z986,Z986⟩,(R u96 Z1619 96),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z453,Z3707,Z453,Z453⟩,(R u71 Z1142 71),(R Z1874 u5 5),Z2727⟩,⟨⟨(R Z627 u69 69),Z3897,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1317 u122 122),(R u100 Z2042 100),Z2837⟩,⟨⟨(R u65 Z821 65),Z3986,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1462,Z2336,Z3231⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3522,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1028 u5 5),Z4119,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1658 1),(R u57 Z2503 57)⟩,⟨⟨(R Z500 u43 43),Z3762,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u96 Z1191 96),(R u6 Z1912 6),Z2755⟩,⟨⟨(R u70 Z673 70),Z3922,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1371 u123 123),Z2126,Z2857⟩,⟨⟨(R u50 Z863 50),(R Z4010 u60 60),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1499,Z2361,Z3320⟩⟩⟩,⟨⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨Z925,Z4034,Z925,Z925⟩,Z1532,Z2396⟩,⟨⟨Z368,Z3585,Z368,Z368⟩,⟨(R u6 Z1073 6),Z4156,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z553 u44 44),Z3827,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1246 121),Z1958,Z2794⟩,⟨⟨(R u71 Z721 71),Z3948,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1411,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3433,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z959,Z4058,Z959,Z959⟩,(R u96 Z1567 96),(R u107 Z2425 107)⟩,⟨⟨Z425,Z3644,Z425,Z425⟩,Z1110,(R u100 Z1844 100),(R u100 Z2690 100)⟩,⟨⟨Z599,Z3875,Z599,Z599⟩,Z1277,(R u71 Z1999 71),Z2817⟩,⟨⟨(R u96 Z777 96),(R Z3974 u60 60),(R u96 Z777 96),(R u96 Z777 96)⟩,Z1440,(R (R Z2323 u105 105) u125 125),Z3178⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3498,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z999,Z4081,Z999,Z999⟩,(R u96 Z1634 96),(R (R Z2482 u108 108) u128 128)⟩,⟨⟨Z460,Z3713,Z460,Z460⟩,(R u71 Z1150 71),Z1883,Z2736⟩,⟨⟨(R u6 Z641 6),Z3903,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1321 u122 122),(R u100 Z2049 100),Z2841⟩,⟨⟨(R u65 Z832 65),Z3994,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1471,Z2341,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3546,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z4132,Z1037,Z1037⟩,(R u65 Z1676 65),(R u121 Z2529 121)⟩,⟨⟨(R u107 Z507 107),Z3778,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u96 Z1198 96),(R u6 Z1920 6),(R u50 Z2760 50)⟩,⟨⟨(R u70 Z679 70),Z3928,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1375,(R (R Z2141 u44 44) u58 58),Z2869⟩,⟨⟨Z882,Z4014,Z882,Z882⟩,(R u96 Z1508 96),Z2366,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3339,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,Z4021,Z900,Z900⟩,Z1513,Z2372⟩,⟨⟨(R u71 Z312 71),Z3568,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z4138,Z1048,Z1048⟩,Z1693,(R u50 Z2548 50)⟩,⟨⟨(R u107 Z519 107),Z3786,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1212,(R u70 Z1935 70),(R u50 Z2766 50)⟩,⟨⟨(R u7 Z694 7),(R Z3933 u60 60),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1400 u32 32) u60 60),(R (R Z2165 u105 105) u108 108),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3390,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z933,Z4043,Z933,Z933⟩,Z1550,Z2412⟩,⟨⟨(R u1 Z386 1),Z3598,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),Z4161,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u107 (R u100 Z1777 100) 107),(R Z2641 u123 123)⟩,⟨⟨(R Z576 u108 108),Z3835,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u121 Z1257 121),(R u7 Z1971 7),(R Z2805 u114 114)⟩,⟨⟨(R u71 Z730 71),Z3958,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1416,Z2283,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z188,Z3445,Z188,Z188⟩,⟨(R Z974 u52 52),Z4063,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1573,Z2439⟩,⟨⟨Z434,Z3665,Z434,Z434⟩,(R u7 Z1122 7),(R (R u100 Z1850 100) u108 108),Z2700⟩,⟨⟨Z612,Z3880,Z612,Z612⟩,(R Z1294 u58 58),Z2005,Z2823⟩,⟨⟨(R u1 Z795 1),Z3979,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1453 u61 61),Z2329,Z3204⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3509,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,(R Z4087 u60 60),Z1004,Z1004⟩,(R (R u96 Z1639 96) u128 128),Z2488⟩,⟨⟨Z472,Z3739,Z472,Z472⟩,Z1158,Z1892,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3908,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1344 u59 59),(R u57 Z2072 57),Z2847⟩,⟨⟨Z845,Z4003,Z845,Z845⟩,(R Z1480 u125 125),Z2348,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z4027,Z907,Z907⟩,(R u96 Z1518 96),Z2380⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3574,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z4143,Z1057,Z1057⟩,(R u50 Z1710 50),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z529,Z3801,Z529,Z529⟩,(R u57 Z1225 57),(R u70 Z1944 70),(R u50 Z2771 50)⟩,⟨⟨(R u7 Z701 7),Z3938,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1404,(R (R Z2169 u108 108) u122 122),Z2892⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3415,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z4047,Z942,Z942⟩,(R Z1558 u32 32),Z2416⟩,⟨⟨(R u65 Z402 65),Z3613,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1095 70),(R Z4165 u60 60),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u107 Z1786 107),(R Z2646 u123 123)⟩,⟨⟨Z580,Z3841,Z580,Z580⟩,Z1263,(R u7 Z1977 7),Z2809⟩,⟨⟨Z743,Z3967,Z743,Z743⟩,(R u96 Z1420 96),(R Z2300 u61 61),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3469,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,Z4071,Z979,Z979⟩,Z1579,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z448,Z3690,Z448,Z448⟩,(R u7 Z1129 7),Z1864,(R Z2721 u61 61)⟩,⟨⟨Z619,Z3884,Z619,Z619⟩,Z1303,(R Z2033 u36 36),Z2834⟩,⟨⟨(R u1 Z806 1),Z3983,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1457,Z2333,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3517,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1022,Z4115,Z1022,Z1022⟩,(R u1 Z1649 1),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z480,Z3759,Z480,Z480⟩,(R Z1184 u32 32),(R Z1902 u69 69),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3917,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1360,Z2117,Z2854⟩,⟨⟨Z856,Z4007,Z856,Z856⟩,Z1488,Z2358,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z4031,Z919,Z919⟩,(R u96 Z1523 96),Z2386⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3581,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z4153,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1724,Z2594⟩,⟨⟨(R Z550 u44 44),Z3823,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1232 57),(R u70 Z1950 70),Z2787⟩,⟨⟨(R u71 Z714 71),Z3945,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1408 96),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3425,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z4054,Z950,Z950⟩,(R u96 Z1564 96),(R u107 Z2421 107)⟩,⟨⟨(R Z417 u105 105),Z3635,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u70 Z1102 70),(R u100 Z1835 100),(R u100 Z2681 100)⟩,⟨⟨Z587,Z3868,Z587,Z587⟩,Z1272,(R u71 Z1993 71),Z2813⟩,⟨⟨(R Z763 u32 32),Z3971,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1433,Z2306,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3481,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z4075,Z992,Z992⟩,(R u96 Z1624 96),Z2465⟩,⟨⟨Z454,Z3708,Z454,Z454⟩,(R u71 Z1144 71),(R Z1875 u5 5),Z2729⟩,⟨⟨(R Z628 u69 69),Z3898,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1318 u122 122),(R u100 Z2043 100),Z2838⟩,⟨⟨(R u65 Z824 65),Z3987,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1465,Z2337,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3524,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,(R Z4120 u60 60),Z1032,Z1032⟩,(R u1 Z1659 1),(R u57 Z2505 57)⟩,⟨⟨Z501,Z3763,Z501,Z501⟩,Z1193,(R u6 Z1914 6),Z2757⟩,⟨⟨(R u70 Z674 70),Z3923,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1372 u123 123),Z2135,Z2858⟩,⟨⟨Z872,Z4011,Z872,Z872⟩,Z1500,Z2362,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3384,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z4037,Z926,Z926⟩,Z1534,Z2398⟩,⟨⟨(R u1 Z373 1),Z3589,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4157,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1758,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z554,Z3828,Z554,Z554⟩,(R u121 Z1249 121),(R u7 Z1962 7),(R Z2800 u114 114)⟩,⟨⟨(R u71 Z723 71),Z3949,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1412 96),Z2276,(R Z2910 u128 128)⟩⟩,⟨⟨⟨Z141,Z3434,Z141,Z141⟩,⟨Z962,Z4059,Z962,Z962⟩,(R u96 Z1569 96),(R u107 Z2427 107)⟩,⟨⟨Z427,Z3645,Z427,Z427⟩,(R u7 Z1113 7),(R (R u100 Z1846 100) u108 108),Z2691⟩,⟨⟨(R Z601 u5 5),Z3876,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1283,(R u71 Z2000 71),Z2818⟩,⟨⟨(R u96 Z781 96),Z3975,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1442,(R (R Z2325 u105 105) u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3500,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1000,Z4082,Z1000,Z1000⟩,(R (R u96 Z1635 96) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨⟨Z463,Z3715,Z463,Z463⟩,(R u71 Z1152 71),Z1884,Z2738⟩,⟨⟨(R u6 Z642 6),Z3904,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1322,Z2051,Z2843⟩,⟨⟨(R u65 Z834 65),Z3997,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1476 u125 125),Z2342,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3550,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z4134,Z1039,Z1039⟩,(R u65 Z1679 65),(R u121 Z2531 121)⟩,⟨⟨(R u107 Z510 107),Z3780,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u96 Z1200 96),(R u6 Z1921 6),Z2761⟩,⟨⟨Z682,Z3929,Z682,Z682⟩,Z1377,(R Z2142 u58 58),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z894 u114 114),Z4015,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1509 96),Z2367,Z3331⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
