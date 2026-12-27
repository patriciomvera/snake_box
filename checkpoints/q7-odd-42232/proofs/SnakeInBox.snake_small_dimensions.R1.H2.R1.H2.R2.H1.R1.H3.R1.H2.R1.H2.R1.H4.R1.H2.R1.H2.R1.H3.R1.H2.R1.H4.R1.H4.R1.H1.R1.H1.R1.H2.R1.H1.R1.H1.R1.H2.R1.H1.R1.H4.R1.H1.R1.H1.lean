import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2476098 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (lf 102816082649251) (lf 129207314800843) (lf 1071986469458690218)) (node (node (lf 927837191354318982) (lf 1089576) (lf 927837191354318982) (lf 927837191354318982)) (lf 11363464594523139899412) (lf 14430150867) (lf 140203773452495)) (node (node (lf 1253401) (lf 12215001142) (lf 1253401) (lf 1253401)) (lf 103916399665309) (lf 52233044189211) (lf 210015244632158)) (node (node (lf 12819095703) (lf 116560447045686) (lf 12819095703) (lf 12819095703)) (lf 918844288368394372) (lf 843875) (lf 3195173))) (node (node (node (lf 303109) (lf 3457387) (lf 303109) (lf 303109)) (lf 15906218155) (lf 13758980293) (lf 68727060930637)) (node (node (lf 3422773267) (lf 15704563818) (lf 3422773267) (lf 3422773267)) (lf 104465886920854) (lf 12544200348022960848916) (lf 132507192107241)) (node (node (lf 32437539397651) (lf 16107315312) (lf 32437539397651) (lf 32437539397651)) (lf 8523341871) (lf 51133398294605) (lf 17249067257)) (node (node (lf 3422904355) (lf 136351925076026) (lf 3422904355) (lf 3422904355)) (lf 118210990497987) (lf 6644342821) (lf 3359035))) (node (node (node (lf 79790579942186610048679940) (lf 3539315) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819243183) (lf 7449731147) (lf 1957999)) (node (node (lf 83418980732527781374738436) (lf 12080021511) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 335897) (lf 1540278906820018198) (lf 9445818463007429755056)) (node (node (lf 981871590655615122) (lf 128653061865496) (lf 981871590655615122) (lf 981871590655615122)) (lf 1144019321196232862) (lf 139103053766861) (lf 3416479)) (node (node (lf 810742502000967812) (lf 131955623329876) (lf 810742502000967812) (lf 810742502000967812)) (lf 1477220814650114056) (lf 131407143297191) (lf 3342663))) (node (node (node (lf 1679533) (lf 3506557) (lf 1679533) (lf 1679533)) (lf 131953275027600) (lf 14027448521) (lf 110620845065368920025317422)) (node (node (lf 47830836371475) (lf 15704580202) (lf 47830836371475) (lf 47830836371475)) (lf 104466222637210) (lf 136903762043081) (lf 68726792364093)) (node (node (lf 14832345237) (lf 16912449576) (lf 14832345237) (lf 14832345237)) (lf 14161600707) (lf 69825364418591) (lf 3260687)) (node (node (lf 819750800901554310) (lf 139652607492186) (lf 819750800901554310) (lf 819750800901554310)) (lf 8560262142083443769480) (lf 61030211084331) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 1679437) (lf 1941613)) (node (node (lf 401425) (lf 12214902838) (lf 401425) (lf 401425)) (lf 12148048020) (lf 14698602707) (lf 8855513644349823500462)) (node (node (lf 88520954929289) (lf 13422960712) (lf 88520954929289) (lf 88520954929289)) (lf 139100905971885) (lf 12765561280206010400794) (lf 1720444884026638398)) (node (node (lf 2214846489) (lf 128655075131446) (lf 2214846489) (lf 2214846489)) (lf 1630279) (lf 7181492323) (lf 3211559))) (node (node (node (lf 1351813) (lf 3309935) (lf 1351813) (lf 1351813)) (lf 15906218149) (lf 15906513101) (lf 139104396091627)) (node (node (lf 14161191059) (lf 16644087928) (lf 14161191059) (lf 14161191059)) (lf 8120623157) (lf 121510599237781) (lf 132507192074449)) (node (node (lf 50031738740763) (lf 16912621692) (lf 50031738740763) (lf 50031738740763)) (lf 69823216705567) (lf 68725718605853) (lf 17249050865)) (node (node (lf 11476983971) (lf 117661166649416) (lf 11476983971) (lf 11476983971)) (lf 127008023060679) (lf 1603340847549022244) (lf 3522875))) (node (node (node (lf 368657) (lf 3424633) (lf 368657) (lf 368657)) (lf 12819226791) (lf 14027448523) (lf 62129856929839)) (node (node (lf 117110136283283) (lf 12482723847) (lf 117110136283283) (lf 117110136283283)) (lf 1531963) (lf 118761685926086) (lf 203416228479026)) (node (node (lf 6241361947) (lf 139648178307096) (lf 6241361947) (lf 6241361947)) (lf 516145) (lf 14832803997) (lf 3547567)) (node (node (lf 1368103) (lf 119861129461846) (lf 1368103) (lf 1368103)) (lf 128106595147973) (lf 1071984270166769830) (lf 3457353))) (node (node (node (lf 647185) (lf 3408255) (lf 647185) (lf 647185)) (lf 3557187619) (lf 16174948557) (lf 132507192090831)) (node (node (lf 87421443301523) (lf 16644104312) (lf 87421443301523) (lf 87421443301523)) (lf 1548349) (lf 16711885013) (lf 1711436585126035516)) (node (node (lf 2080595991) (lf 109963242962996) (lf 2080595991) (lf 2080595991)) (lf 8338874188302428700867) (lf 14832836817) (lf 3522835)) (node (node (lf 26940786663461) (lf 138553901154406) (lf 26940786663461) (lf 26940786663461)) (lf 58829979639883) (lf 13355938164705535475786) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (lf 3020251173) (lf 7315497035) (lf 8389501035)) (node (node (lf 1450129) (lf 13422862408) (lf 1450129) (lf 1450129)) (lf 3691405351) (lf 14698569875) (lf 1974385)) (node (node (lf 7969714099905612644488) (lf 14362484822) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1135011022429913244) (lf 121510733373595) (lf 17181958334)) (node (node (lf 10805813401) (lf 139650191573046) (lf 10805813401) (lf 10805813401)) (lf 56630151028807) (lf 7181459491) (lf 3195179))) (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (lf 3288719403) (lf 8707854109071898132676) (lf 139104127639725)) (node (node (lf 1220629) (lf 17046741118) (lf 1220629) (lf 1220629)) (lf 3691323417) (lf 990910679573217428) (lf 141303419314385)) (node (node (lf 102815008792731) (lf 98966247473176) (lf 102815008792731) (lf 102815008792731)) (lf 140200551866551) (lf 12839492372788972978204) (lf 3187075)) (node (node (lf 1351717) (lf 131954818023496) (lf 1351717) (lf 1351717)) (lf 127008023109831) (lf 1612349146651181094) (lf 3391811))) (node (node (node (lf 630813) (lf 3539321) (lf 630813) (lf 630813)) (lf 1450033) (lf 16040714439) (lf 69826572574799)) (node (node (lf 7822122132367603810436) (lf 14227767303) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11584834534455803985946) (lf 118211594469526) (lf 3080313)) (node (node (lf 10805813403) (lf 13422362664) (lf 10805813403) (lf 10805813403)) (lf 5033730115) (lf 139103053717661) (lf 3195149)) (node (node (lf 56628003266595) (lf 136353804124246) (lf 56628003266595) (lf 56628003266595)) (lf 128107132035269) (lf 136904835915977) (lf 3244363))) (node (node (node (lf 1433745) (lf 3539327) (lf 1433745) (lf 1433745)) (lf 3691405331) (lf 5839167571) (lf 132507192058031)) (node (node (lf 118208171548823) (lf 17046757502) (lf 118208171548823) (lf 118208171548823)) (lf 33539064504349) (lf 136903762026649) (lf 141304224522429)) (node (node (lf 6375596055) (lf 126455917625396) (lf 6375596055) (lf 6375596055)) (lf 46734412161093) (lf 14564335777) (lf 3162395)) (node (node (lf 58827831894059) (lf 138554169589866) (lf 58827831894059) (lf 58827831894059)) (lf 12175328519692063703115) (lf 131407546245323) (lf 3490135)))) (node (node (node (node (lf 873787397950718084) (lf 3506535) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 6241755205) (lf 68726792478765)) (node (node (lf 1812111379) (lf 14362386518) (lf 1812111379) (lf 1812111379)) (lf 12752183462) (lf 51132995624981) (lf 13577312605488510795824)) (node (node (lf 972865490711117960) (lf 15436226662) (lf 972865490711117960) (lf 972865490711117960)) (lf 4228341815) (lf 120960977551514) (lf 141304359002361)) (node (node (lf 2885984291) (lf 119859250413626) (lf 2885984291) (lf 2885984291)) (lf 98530627489893313900199942) (lf 15772442819) (lf 3195187))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 6376005711) (lf 1135039063399415980)) (node (node (lf 46731190542357) (lf 10200743943) (lf 46731190542357) (lf 46731190542357)) (lf 434201) (lf 1761367) (lf 9445818464107210014896)) (node (node (lf 120407194820755) (lf 116558433779736) (lf 120407194820755) (lf 120407194820755)) (lf 140200551833759) (lf 14832853149) (lf 3260675)) (node (node (lf 3557105701) (lf 117661971955796) (lf 3557105701) (lf 3557105701)) (lf 8486466157489772093574) (lf 128108608643239) (lf 3195205))) (node (node (node (lf 1417361) (lf 3391869) (lf 1417361) (lf 1417361)) (lf 7583703085) (lf 62127843418185) (lf 69826438324303)) (node (node (lf 47830433718291) (lf 14630469639) (lf 47830433718291) (lf 47830433718291)) (lf 105016045559963) (lf 119311441764505) (lf 17181909208)) (node (node (lf 10805813397) (lf 15435874344) (lf 10805813397) (lf 10805813397)) (lf 13624713411) (lf 52232909938719) (lf 3326221)) (node (node (lf 100617059360931) (lf 128657491050586) (lf 100617059360931) (lf 100617059360931)) (lf 128107668971721) (lf 131957033582792) (lf 3244369))) (node (node (node (lf 1695879) (lf 1089553) (lf 1695879) (lf 1695879)) (lf 1482805) (lf 6107619411) (lf 131407411994831)) (node (node (lf 6715326495144419672198) (lf 1187880) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8389107765) (lf 136903761928345) (lf 140754468700348)) (node (node (lf 10805829783) (lf 138550545711156) (lf 10805829783) (lf 10805829783)) (lf 97926090784102505085681668) (lf 140752254009504) (lf 3178785)) (node (node (lf 102816082665643) (lf 139654083887216) (lf 102816082665643) (lf 102816082665643)) (lf 129206375243971) (lf 131407411962027) (lf 3195229))))) (node (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (lf 129204361715875) (lf 129207314768067) (lf 1071986469458493610)) (node (node (lf 1187857) (lf 12080021509) (lf 1187857) (lf 1187857)) (lf 103915996881045) (lf 14698586323) (lf 140203773452463)) (node (node (lf 13745439023113) (lf 12482723857) (lf 13745439023113) (lf 13745439023113)) (lf 139100906021045) (lf 50033349713947) (lf 210015244632126)) (node (node (lf 855771900802187414) (lf 117659958689846) (lf 855771900802187414) (lf 855771900802187414)) (lf 954873085387358340) (lf 876643) (lf 3227941))) (node (node (node (lf 565253) (lf 3162479) (lf 565253) (lf 565253)) (lf 12685025453) (lf 14832738507) (lf 68727060930605)) (node (node (lf 82814444134824463330082835) (lf 16107044869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 450613) (lf 1531274456545656852) (lf 141303419363565)) (node (node (lf 50029725442067) (lf 16643981329) (lf 50029725442067) (lf 50029725442067)) (lf 8523341855) (lf 68725718605909) (lf 17249067249)) (node (node (lf 11208532131) (lf 138550948364346) (lf 11208532131) (lf 11208532131)) (lf 127007083520195) (lf 195720318304324) (lf 3391803))) (node (node (node (lf 684626317392527492) (lf 3252619) (lf 684626317392527492) (lf 684626317392527492)) (lf 11745452199) (lf 6375989319) (lf 62129856929895)) (node (node (lf 99516071190675) (lf 12080701492) (lf 99516071190675) (lf 99516071190675)) (lf 991273) (lf 1540282755446259734) (lf 811091)) (node (node (lf 1286173) (lf 131951596797976) (lf 1286173) (lf 1286173)) (lf 1144019320927797406) (lf 139103053766813) (lf 3449251)) (node (node (lf 94569074278532) (lf 136353669906516) (lf 94569074278532) (lf 94569074278532)) (lf 1477224663142154248) (lf 1071984270166999238) (lf 3375433))) (node (node (node (lf 918828892453732484) (lf 3539325) (lf 918828892453732484) (lf 918828892453732484)) (lf 131953275011216) (lf 16174948559) (lf 110621361574202983892762670)) (node (node (lf 47832446984211) (lf 16107044871) (lf 47832446984211) (lf 47832446984211)) (lf 855787295844155546) (lf 119311441666201) (lf 208915598770268)) (node (node (lf 14832607389) (lf 17046683688) (lf 14832607389) (lf 14832607389)) (lf 15235342531) (lf 12913148743045081579550) (lf 3293455)) (node (node (lf 1035923583015338118) (lf 128658296356966) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8560262142083443753096) (lf 59930565173323) (lf 3473749)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 5436448843) (lf 7584194667)) (node (node (lf 663569) (lf 12482723845) (lf 663569) (lf 663569)) (lf 103366241058964) (lf 14430134467) (lf 9372026984762365821102)) (node (node (lf 88520954912905) (lf 14227767313) (lf 88520954912905) (lf 88520954912905)) (lf 139100905971869) (lf 12765570287405265141786) (lf 141304358887615)) (node (node (lf 10625473221738958618640) (lf 131953610063926) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 47833655337027) (lf 6913024067) (lf 3227943))) (node (node (node (lf 1613957) (lf 3342703) (lf 1613957) (lf 1613957)) (lf 15906349229) (lf 14832738501) (lf 132507057873101)) (node (node (lf 10403111059) (lf 16912449541) (lf 10403111059) (lf 10403111059)) (lf 450601) (lf 121510330671253) (lf 132507192074417)) (node (node (lf 50031738707987) (lf 17046683665) (lf 50031738707987) (lf 50031738707987)) (lf 69823216672799) (lf 68725718556749) (lf 17249018097)) (node (node (lf 15235080355) (lf 119860189937736) (lf 15235080355) (lf 15235080355)) (lf 118211393151171) (lf 195720318058532) (lf 3350935))) (node (node (node (lf 630801) (lf 3449251) (lf 630801) (lf 630801)) (lf 16040452263) (lf 16040730831) (lf 69826572574823)) (node (node (lf 99516339658901) (lf 12483354682) (lf 99516339658901) (lf 99516339658901)) (lf 34638576115739) (lf 118761685926038) (lf 1859795)) (node (node (lf 4093878293) (lf 12080021544) (lf 4093878293) (lf 4093878293)) (lf 1441185969645944864) (lf 16980353229) (lf 3383707)) (node (node (lf 56627600613411) (lf 126458199326806) (lf 56627600613411) (lf 56627600613411)) (lf 114912455614601) (lf 1071983720075411622) (lf 3490121))) (node (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (lf 3557187603) (lf 16174948553) (lf 132507192090799)) (node (node (lf 100615582834835) (lf 16912449543) (lf 100615582834835) (lf 100615582834835)) (lf 4094124085) (lf 14564368537) (lf 1711436585126035516)) (node (node (lf 4228112411) (lf 116560312827956) (lf 4228112411) (lf 4228112411)) (lf 1613893) (lf 17248788697) (lf 3195157)) (node (node (lf 22542605918217) (lf 139653412798566) (lf 22542605918217) (lf 22542605918217)) (lf 58829979607107) (lf 13355938164705535475754) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 5436448837) (lf 7315742797)) (node (node (lf 1712273) (lf 14227767301) (lf 1712273) (lf 1712273)) (lf 34638307680295) (lf 8043744303020015894674) (lf 62129856946257)) (node (node (lf 972865490711134356) (lf 14630469649) (lf 972865490711134356) (lf 972865490711134356)) (lf 1135011022429847708) (lf 120410684874907) (lf 140754603065534)) (node (node (lf 725166411895472272) (lf 109963645616186) (lf 725166411895472272) (lf 725166411895472272)) (lf 56630687899719) (lf 15772475619) (lf 3244331))) (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (lf 4228259887) (lf 1695823) (lf 139104396091597)) (node (node (lf 46730922074131) (lf 1187847) (lf 46730922074131) (lf 46730922074131)) (lf 8120623145) (lf 972894631594852500) (lf 141303419314353)) (node (node (lf 102814874558611) (lf 100065759117336) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866543) (lf 14832853205) (lf 3195139)) (node (node (lf 2751766563) (lf 136352864600136) (lf 2751766563) (lf 2751766563)) (lf 7896134315035445444742) (lf 1612345298024710182) (lf 3424579))) (node (node (node (lf 630829) (lf 3187075) (lf 630829) (lf 630829)) (lf 3288719401) (lf 1071971074416656582) (lf 69826572574767)) (node (node (lf 7822230220957683957892) (lf 14228185172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11584825526706189451290) (lf 14564384981) (lf 141303956185305)) (node (node (lf 10537361557) (lf 14227767336) (lf 10537361557) (lf 10537361557)) (lf 5033746499) (lf 9298154428528259072156) (lf 3244301)) (node (node (lf 56628540137507) (lf 138552827412566) (lf 56628540137507) (lf 56628540137507)) (lf 114912455598217) (lf 136905372803273) (lf 3342667))) (node (node (node (lf 1695889) (lf 1105925) (lf 1695889) (lf 1695889)) (lf 3959840803) (lf 6107603027) (lf 140203907735759)) (node (node (lf 118209782161559) (lf 10200743953) (lf 118209782161559) (lf 118209782161559)) (lf 68723570860085) (lf 16711885001) (lf 139104127525053)) (node (node (lf 6375858207) (lf 128654940913716) (lf 6375858207) (lf 6375858207)) (lf 5167980613) (lf 140752254075088) (lf 3195163)) (node (node (lf 58827831861283) (lf 139653681234026) (lf 58827831861283) (lf 58827831861283)) (lf 120410416455883) (lf 131407546245291) (lf 3359067)))) (node (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (lf 11879686315) (lf 7315497029) (lf 8389533805)) (node (node (lf 3422724115) (lf 15435874309) (lf 3422724115) (lf 3422724115)) (lf 12752183446) (lf 1531274456545771588) (lf 13577312605488510795824)) (node (node (lf 1269787) (lf 15704342545) (lf 1269787) (lf 1269787)) (lf 4228341791) (lf 990912328639266970) (lf 141304359002353)) (node (node (lf 3422855203) (lf 126456320278586) (lf 3422855203) (lf 3422855203)) (lf 98531217785703672605851654) (lf 15772442787) (lf 3227955))) (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 7449747535) (lf 1080994218401956012)) (node (node (lf 46732801155093) (lf 10201653272) (lf 46732801155093) (lf 46732801155093)) (lf 991285) (lf 52232641470535) (lf 8892402629997261095088)) (node (node (lf 120409073901723) (lf 117657945423896) (lf 120409073901723) (lf 120409073901723)) (lf 860289795624386718) (lf 121510733455565) (lf 3293443)) (node (node (lf 3557138469) (lf 119860995244116) (lf 3557138469) (lf 3557138469)) (lf 1646665) (lf 131407277777095) (lf 3293509))) (node (node (node (lf 1679505) (lf 3416479) (lf 1679505) (lf 1679505)) (lf 7583703081) (lf 12396576851988690042896) (lf 69826438324271)) (node (node (lf 47830836387863) (lf 15435874311) (lf 47830836387863) (lf 47830836387863)) (lf 103916399583387) (lf 14564384969) (lf 16712007896)) (node (node (lf 12684894365) (lf 15704342568) (lf 12684894365) (lf 12684894365)) (lf 14161584323) (lf 69825364451407) (lf 3162383)) (node (node (lf 127005338427555) (lf 131956025983066) (lf 127005338427555) (lf 127005338427555)) (lf 8560262142083443769540) (lf 136355080093896) (lf 3342673))) (node (node (node (lf 1433759) (lf 1187973) (lf 1433759) (lf 1433759)) (lf 3557187621) (lf 5839151123) (lf 131407411994799)) (node (node (lf 7895918115861830975622) (lf 12080021521) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8389107757) (lf 9150562459341049888920) (lf 139104060407996)) (node (node (lf 12819112095) (lf 139650057355316) (lf 12819112095) (lf 12819112095)) (lf 117111478853827) (lf 140751985574048) (lf 3211553)) (node (node (lf 129204361732267) (lf 138555109113976) (lf 129204361732267) (lf 129204361732267)) (lf 129207314784459) (lf 131407411765419) (lf 3277149))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167055019) (lf 981897982156300482) (lf 1062978719843958954)) (node (node (lf 139273) (lf 12080685108) (lf 139273) (lf 139273)) (lf 12617949348) (lf 14295916739) (lf 9372026984762366017742)) (node (node (lf 88520954929301) (lf 12483436602) (lf 88520954929301) (lf 88520954929301)) (lf 139100906021037) (lf 12765570287955625001034) (lf 210015244501054)) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (lf 954875284410613892) (lf 811075) (lf 3309861))) (node (node (node (lf 1122437) (lf 3211631) (lf 1122437) (lf 1122437)) (lf 15906250925) (lf 15906480331) (lf 8389501005)) (node (node (lf 10134659219) (lf 16107217008) (lf 10134659219) (lf 10134659219)) (lf 3691421737) (lf 121510330785941) (lf 132507192107217)) (node (node (lf 50031738724379) (lf 16644186232) (lf 50031738724379) (lf 50031738724379)) (lf 69823216705591) (lf 51133398294557) (lf 141304224751857)) (node (node (lf 11476967587) (lf 139650460008506) (lf 11476967587) (lf 11476967587)) (lf 118211393167559) (lf 195720318304292) (lf 3440955))) (node (node (node (lf 900799099506311300) (lf 3375481) (lf 900799099506311300) (lf 900799099506311300)) (lf 12819226795) (lf 7449731143) (lf 69826572574827)) (node (node (lf 117108257235091) (lf 12214255623) (lf 117108257235091) (lf 117108257235091)) (lf 991257) (lf 12617996332616565440534) (lf 811059)) (node (node (lf 2214830107) (lf 136349643374616) (lf 2214830107) (lf 2214830107)) (lf 516157) (lf 14832804045) (lf 3482023)) (node (node (lf 98967120789636) (lf 138552693194836) (lf 98967120789636) (lf 98967120789636)) (lf 1477224663142137864) (lf 1071984270166999206) (lf 3408201))) (node (node (node (lf 253969) (lf 3359103) (lf 253969) (lf 253969)) (lf 3691421747) (lf 14027432137) (lf 132507192090855)) (node (node (lf 47832447049751) (lf 16107233392) (lf 47832447049751) (lf 47832447049751)) (lf 103366643761306) (lf 136903762043033) (lf 208915598770236)) (node (node (lf 1302559) (lf 100067638165556) (lf 1302559) (lf 1302559)) (lf 14161633475) (lf 12913288357382577569822) (lf 3326223)) (node (node (lf 1035927981061849222) (lf 131956831289446) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1663051) (lf 59930565173291) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 5167996997) (lf 68727060930667)) (node (node (lf 1187977) (lf 12483338298) (lf 1187977) (lf 1187977)) (lf 103366241058964) (lf 14430134419) (lf 9372026984762097385646)) (node (node (lf 119307817394325) (lf 14228267092) (lf 119307817394325) (lf 119307817394325)) (lf 851282596235411612) (lf 121510733439179) (lf 17181958382)) (node (node (lf 88521357631641) (lf 136351656640566) (lf 88521357631641) (lf 88521357631641)) (lf 56629748359235) (lf 6913024035) (lf 3309863))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (lf 8707709976289488486564) (lf 15906480325) (lf 132507057873069)) (node (node (lf 14161240211) (lf 16912523388) (lf 14161240211) (lf 14161240211)) (lf 450585) (lf 990910679573217476) (lf 141303419347177)) (node (node (lf 10404224882845128286226) (lf 17046839422) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911309487) (lf 68725718556701) (lf 1157564759124410608)) (node (node (lf 15235113123) (lf 126457259802696) (lf 15235113123) (lf 15235113123)) (lf 127007486173379) (lf 1892455) (lf 3522881))) (node (node (node (lf 368645) (lf 3473785) (lf 368645) (lf 368645)) (lf 16040583343) (lf 13893198023) (lf 62129856897103)) (node (node (lf 117110136316053) (lf 13422362631) (lf 117110136316053) (lf 117110136316053)) (lf 11584834534455804051498) (lf 972895731106496662) (lf 1851602)) (node (node (lf 6241361941) (lf 12214255656) (lf 6241361941) (lf 6241361941)) (lf 1597507) (lf 16980353181) (lf 3227913)) (node (node (lf 56628003282983) (lf 128657222615126) (lf 56628003282983) (lf 56628003282983)) (lf 128107668906183) (lf 136905372803303) (lf 3162443))) (node (node (node (lf 9961593105864873607174) (lf 3473791) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959873587) (lf 8855378520966094717072) (lf 140203907735783)) (node (node (lf 118207768879251) (lf 16912539772) (lf 118207768879251) (lf 118207768879251)) (lf 4094124061) (lf 136903762026697) (lf 141304224653533)) (node (node (lf 6375596059) (lf 117659824472116) (lf 6375596059) (lf 6375596059)) (lf 4899512387) (lf 14832836769) (lf 3277077)) (node (node (lf 1400875) (lf 131957099724906) (lf 1400875) (lf 1400875)) (lf 12175256455500821782594) (lf 13355929156955920744490) (lf 3424599)))) (node (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 6241787981) (lf 7315742765)) (node (node (lf 1204243) (lf 14228168788) (lf 1204243) (lf 1204243)) (lf 30239992635415) (lf 1744981) (lf 1657386792662171728)) (node (node (lf 972861642219094152) (lf 14630920282) (lf 972861642219094152) (lf 972861642219094152)) (lf 1135011022027194524) (lf 120960977617098) (lf 140754603065534)) (node (node (lf 1335331) (lf 116560715481146) (lf 1335331) (lf 1335331)) (lf 56630687883331) (lf 15504007363) (lf 3309867))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (lf 3154468903) (lf 5436465227) (lf 139104396091565)) (node (node (lf 46731190509587) (lf 1105937) (lf 46731190509587) (lf 46731190509587)) (lf 8120623129) (lf 990909030104334484) (lf 132506789224625)) (node (node (lf 120409073885339) (lf 102264782405656) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866527) (lf 14832853197) (lf 3219847)) (node (node (lf 3557072931) (lf 138551887888456) (lf 3557072931) (lf 3557072931)) (lf 8486430125394151096454) (lf 1612349146650951718) (lf 3457347))) (node (node (node (lf 9887797121271134814212) (lf 3219847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62125695688745) (lf 1712209) (lf 69826438324327)) (node (node (lf 7822230220957885309060) (lf 14362001415) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11584834533905444192282) (lf 119311441764553) (lf 140754200363224)) (node (node (lf 12684861595) (lf 14362001448) (lf 12684861595) (lf 12684861595)) (lf 97322144410151951708749891) (lf 52232909938767) (lf 3260685)) (node (node (lf 56628540203047) (lf 139652339056726) (lf 56628540203047) (lf 56628540203047)) (lf 128107668906181) (lf 1117024664621465800) (lf 3178833))) (node (node (node (lf 1302663) (lf 1089543) (lf 1302663) (lf 1302663)) (lf 3959840787) (lf 5704933443) (lf 140203907735727)) (node (node (lf 118209782145171) (lf 10201735192) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860077) (lf 14564270233) (lf 140754468831452)) (node (node (lf 86441664369572614550798358) (lf 131953475846196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 5704851525) (lf 120960776274080) (lf 3277083)) (node (node (lf 10994520702001000833058) (lf 136355548954736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 129206509478091) (lf 130307900137643) (lf 3391835)))) (node (node (node (node (lf 73733) (lf 3391851) (lf 73733) (lf 73733)) (lf 11611234469) (lf 7315628109) (lf 7584194637)) (node (node (lf 1812127763) (lf 15436128358) (lf 1812127763) (lf 1812127763)) (lf 12282282134) (lf 1531274456545771540) (lf 1657386792661942320)) (node (node (lf 32437673631771) (lf 15704662122) (lf 32437673631771) (lf 32437673631771)) (lf 8523341883) (lf 120410617757850) (lf 17249067261)) (node (node (lf 2886000675) (lf 128655343566906) (lf 2886000675) (lf 2886000675)) (lf 98531217821735768159698950) (lf 1053968771877191842) (lf 3277107))) (node (node (node (lf 1630343) (lf 3473779) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 5302214727) (lf 1135037413930401964)) (node (node (lf 46732801187861) (lf 327687) (lf 46732801187861) (lf 46732801187861)) (lf 3557105689) (lf 1540282755446358086) (lf 9445818464107209818288)) (node (node (lf 120409073868947) (lf 119856968712216) (lf 120409073868947) (lf 120409073868947)) (lf 1144019321196298414) (lf 139103053766869) (lf 3326211)) (node (node (lf 88253503491431971867082756) (lf 126458065109076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 44535120453701) (lf 131407277777063) (lf 3211591))) (node (node (node (lf 1417373) (lf 3441021) (lf 1417373) (lf 1417373)) (lf 132503030849709) (lf 12396716465226540220432) (lf 69826438291535)) (node (node (lf 47832447000599) (lf 15436144742) (lf 47832447000599) (lf 47832447000599)) (lf 105015911211163) (lf 16711885015) (lf 140754200363224)) (node (node (lf 14832378013) (lf 16107044904) (lf 14832378013) (lf 14832378013)) (lf 15235326147) (lf 69825364451359) (lf 3211535)) (node (node (lf 127005875298467) (lf 136354072559706) (lf 127005875298467) (lf 127005875298467)) (lf 7969930299079227113608) (lf 136355549880520) (lf 3375445))) (node (node (node (lf 1695903) (lf 10201636888) (lf 1695903) (lf 1695903)) (lf 33538661834773) (lf 6107586627) (lf 140203773485263)) (node (node (lf 7896026202252887867526) (lf 12080783412) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8389107741) (lf 1794139) (lf 2089087)) (node (node (lf 10671579287) (lf 102266795671606) (lf 10671579287) (lf 10671579287)) (lf 117111747289283) (lf 1153042465383121056) (lf 3277089)) (node (node (lf 102815948431523) (lf 139654620758136) (lf 102815948431523) (lf 102815948431523)) (lf 120410416439491) (lf 129207851638955) (lf 3342685))))) (node (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 1053955576194228418) (lf 1071985919098699946)) (node (node (lf 270353) (lf 12214255621) (lf 270353) (lf 270353)) (lf 12617949332) (lf 14295916691) (lf 9372026984762366017710)) (node (node (lf 84122774184073) (lf 13422362641) (lf 84122774184073) (lf 84122774184073)) (lf 139100906021021) (lf 12765570287955625000986) (lf 1720444884026638398)) (node (node (lf 2214846493) (lf 126456051843126) (lf 2214846493) (lf 2214846493)) (lf 954875284611965060) (lf 811043) (lf 3326245))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (lf 12684992677) (lf 14027432133) (lf 8389500973)) (node (node (lf 10403094675) (lf 16643981317) (lf 10403094675) (lf 10403094675)) (lf 3691421721) (lf 117112149942421) (lf 141303419363561)) (node (node (lf 50029859659795) (lf 16912449553) (lf 50029859659795) (lf 50029859659795)) (lf 69823216705583) (lf 68725718605901) (lf 17249050873)) (node (node (lf 15235063971) (lf 116561655005256) (lf 15235063971) (lf 15235063971)) (lf 127007486189767) (lf 195719646969892) (lf 3506491))) (node (node (node (lf 237585) (lf 3408249) (lf 237585) (lf 237585)) (lf 16040452267) (lf 7449862223) (lf 62129856929871)) (node (node (lf 117108525670547) (lf 12214919222) (lf 117108525670547) (lf 117108525670547)) (lf 8120508441) (lf 119311441748167) (lf 679987)) (node (node (lf 1946378261) (lf 138548666662936) (lf 1946378261) (lf 1946378261)) (lf 4228358193) (lf 16980353237) (lf 3514795)) (node (node (lf 98967590576260) (lf 139652204838996) (lf 98967590576260) (lf 98967590576260)) (lf 114912455614661) (lf 1044962122311188646) (lf 3424585))) (node (node (node (lf 385041) (lf 3383707) (lf 385041) (lf 385041)) (lf 3959857203) (lf 132505178579145) (lf 140203907735787)) (node (node (lf 84022336846697872777953286) (lf 16643981319) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104466155389082) (lf 14564368585) (lf 208915598639164)) (node (node (lf 2214846491) (lf 102266661453876) (lf 2214846491) (lf 2214846491)) (lf 15235375299) (lf 12913288357382309134366) (lf 3424531)) (node (node (lf 1035927981531652230) (lf 136354877866086) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 58829979623499) (lf 61030076801099) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 6241755211) (lf 62129722712109)) (node (node (lf 1319057) (lf 13422362629) (lf 1319057) (lf 1319057)) (lf 1499191) (lf 14698569923) (lf 9372022478413690945710)) (node (node (lf 720660063086346376) (lf 14362001425) (lf 720660063086346376) (lf 720660063086346376)) (lf 1135011022429913260) (lf 121510733439131) (lf 140754603065534)) (node (node (lf 10805829785) (lf 138550679928886) (lf 10805829785) (lf 10805829785)) (lf 47834058006599) (lf 7181459523) (lf 3162411))) (node (node (node (lf 73735) (lf 3408241) (lf 73735) (lf 73735)) (lf 1433647) (lf 15906611405) (lf 139104127639757)) (node (node (lf 945840594210685075) (lf 17046683653) (lf 945840594210685075) (lf 945840594210685075)) (lf 991287) (lf 8117540287063797563540) (lf 132507057856721)) (node (node (lf 10404368998033204142098) (lf 10200875032) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911309471) (lf 12839352759550854397980) (lf 3162371)) (node (node (lf 1017906985415508131) (lf 128656283091016) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 127008023044291) (lf 1612349146651181126) (lf 3547567))) (node (node (node (lf 368669) (lf 3506553) (lf 368669) (lf 368669)) (lf 8781505959783715651750) (lf 16040714443) (lf 62129856897071)) (node (node (lf 117110136348821) (lf 13422878792) (lf 117110136348821) (lf 117110136348821)) (lf 11584834534455804051482) (lf 118761685827734) (lf 2039929)) (node (node (lf 6241624093) (lf 12482723880) (lf 6241624093) (lf 6241624093)) (lf 4765294659) (lf 139103053717709) (lf 3178765)) (node (node (lf 56628540153895) (lf 131955757547606) (lf 56628540153895) (lf 56628540153895)) (lf 128106595147913) (lf 132506789404873) (lf 3195211))) (node (node (node (lf 1302673) (lf 3506559) (lf 1302673) (lf 1302673)) (lf 3691405347) (lf 1728595) (lf 132507192058063)) (node (node (lf 100615985504407) (lf 17046683655) (lf 100615985504407) (lf 100615985504407)) (lf 8389107771) (lf 119311307448473) (lf 141304224653501)) (node (node (lf 4228112407) (lf 119858847760436) (lf 4228112407) (lf 4228112407)) (lf 5704818755) (lf 17248788641) (lf 3277079)) (node (node (lf 58827831877675) (lf 136355146301546) (lf 58827831877675) (lf 58827831877675)) (lf 12175328513094859710530) (lf 13355938164155175485482) (lf 3473751)))) (node (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (lf 4094009381) (lf 7315529805) (lf 68726792478797)) (node (node (lf 1543675923) (lf 14362001413) (lf 1543675923) (lf 1543675923)) (lf 105015642742935) (lf 51132995625029) (lf 1657386792662171696)) (node (node (lf 972865490711134344) (lf 15435874321) (lf 972865490711134344) (lf 972865490711134344)) (lf 1564735) (lf 120960977617050) (lf 17114710206)) (node (node (lf 2617548835) (lf 117660227125306) (lf 2617548835) (lf 2617548835)) (lf 56630687948871) (lf 15504007331) (lf 3162419))) (node (node (node (lf 1122439) (lf 3359091) (lf 1122439) (lf 1122439)) (lf 4228243499) (lf 5436465223) (lf 1135039063399416012)) (node (node (lf 46732801122323) (lf 1187975) (lf 46732801122323) (lf 46732801122323)) (lf 434217) (lf 990910679573102740) (lf 9445818464107210014928)) (node (node (lf 102815008776339) (lf 109961363914776) (lf 102815008776339) (lf 102815008776339)) (lf 140200551833775) (lf 16980353243) (lf 3227907)) (node (node (lf 3020234789) (lf 139651399532616) (lf 3020234789) (lf 3020234789)) (lf 8486466154191170060422) (lf 128108608643271) (lf 3490115))) (node (node (node (lf 1286289) (lf 3375485) (lf 1286289) (lf 1286289)) (lf 7583703087) (lf 62127843434569) (lf 61030076833839)) (node (node (lf 1237015) (lf 14362402902) (lf 1237015) (lf 1237015)) (lf 105016045559979) (lf 136903762043093) (lf 17181909224)) (node (node (lf 14832345243) (lf 14630469672) (lf 14832345243) (lf 14832345243)) (lf 13356277955) (lf 69825364451415) (lf 3293453)) (node (node (lf 88858040197222780681601030) (lf 126458467762266) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 128106595131529) (lf 136355549880550) (lf 3211601))) (node (node (node (lf 1433735) (lf 1187845) (lf 1433735) (lf 1433735)) (lf 92484965266054652776169490) (lf 5704933395) (lf 140203773485287)) (node (node (lf 118209782210711) (lf 327697) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860061) (lf 16711884953) (lf 140754468831420)) (node (node (lf 10805829787) (lf 136351522422836) (lf 10805829787) (lf 10805829787)) (lf 5704884293) (lf 140752254075040) (lf 3490079)) (node (node (lf 10994736874783114616866) (lf 138554572243056) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 120410282221763) (lf 131407411962059) (lf 3490139)))) (node (node (node (node (lf 172037) (lf 3441003) (lf 172037) (lf 172037)) (lf 12684992683) (lf 14027432139) (lf 7584194605)) (node (node (lf 3422740499) (lf 15704342533) (lf 3422740499) (lf 3422740499)) (lf 104465886920854) (lf 1531270608053633044) (lf 1657386792527724592)) (node (node (lf 50029859676187) (lf 16107044881) (lf 50029859676187) (lf 50029859676187)) (lf 8523341879) (lf 1810525) (lf 141304358969585)) (node (node (lf 3422871587) (lf 131953878499386) (lf 3422871587) (lf 3422871587)) (lf 113812943986883) (lf 7315677253) (lf 3424565))) (node (node (node (lf 40134926082057) (lf 3506547) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 6375989323) (lf 1135039063399170220)) (node (node (lf 83417800140907063963435012) (lf 1105960) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120606761) (lf 1540282755446358038) (lf 9445818464106941382832)) (node (node (lf 837756402579759250) (lf 126454038577176) (lf 837756402579759250) (lf 837756402579759250)) (lf 1144019321196298398) (lf 121510733455517) (lf 3350935)) (node (node (lf 99517413499043) (lf 128657088397396) (lf 99517413499043) (lf 99517413499043)) (lf 1477224663142154308) (lf 128108608413863) (lf 3227975))) (node (node (node (lf 1679517) (lf 3473789) (lf 1679517) (lf 1679517)) (lf 97318457409680) (lf 14027448525) (lf 69826438291503)) (node (node (lf 30238650327059) (lf 15704342535) (lf 30238650327059) (lf 30238650327059)) (lf 104466222637226) (lf 14564384921) (lf 2072701)) (node (node (lf 12684861589) (lf 16643981352) (lf 12684861589) (lf 12684861589)) (lf 13624729795) (lf 69825364418639) (lf 3244303)) (node (node (lf 127005875364007) (lf 138553095848026) (lf 127005875364007) (lf 127005875364007)) (lf 8560226109437932765320) (lf 1925227) (lf 3391829))) (node (node (node (lf 1695919) (lf 327685) (lf 1695919) (lf 1695919)) (lf 29140480991253) (lf 6107586579) (lf 140203773485231)) (node (node (lf 7896026205551422750854) (lf 12214255633) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399665325) (lf 52233044189259) (lf 69826438225983)) (node (node (lf 12819095707) (lf 109963377180726) (lf 12819095707) (lf 12819095707)) (lf 117111747322053) (lf 1859683) (lf 3178789)) (node (node (lf 129205167038635) (lf 139654889193596) (lf 129205167038635) (lf 129205167038635)) (lf 129206509461699) (lf 1071986469458690250) (lf 3277151))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x280615782bb12c9 0xb0c4a64a03850a 0x281e0668288940b 0x2172504c0cd0965) (w 0x28363718a0b8e86 0x1d72507c75d00d9 0x14036873310aa 0x284e0e981d51423)) (q (w 0x1b9250ac3a90991 0xc943814a1785f2 0x286e20085149433 0x18be318862f00c5) (w 0x1b4250ec8530fa9 0x28863a58a1f908a 0x1cba50eca1d0eb5 0x288e00287d510a6))) (q (q (w 0x15439788530e9d 0x166c00c4a25800a 0x100c3024a278b32 0x1cbc0024a298b32) (w 0x28ae32185b08e5f 0x1d4602a87350ea1 0x1094031475d8eba 0x28b630086070456)) (q (w 0x18a517c3070c5d 0x123c00c4a318a82 0x1d2c3ee4a338922 0x28de3998004946b) (w 0x1fa251cc5930d99 0x1d144064a35946a 0x145a51ec5a31477 0xcd438b4a3f827a)))) (q (q (q (w 0x290e058849c9483 0x284a522c835102d 0x211a509c0e501c6 0x1c32523c80910b6) (w 0x1bd2524c6730e36 0x8840314a4b884a 0x81c00c4a4d884a 0x165c00c4a4f8806)) (q (w 0x294e38f870c94a3 0x206a52ac24d0101 0x295e42b881b90ce 0x160c3088a170bd2) (w 0x160c30885e894b3 0x160c30585ea94b7 0x297e103860694bb 0x7d252ac45114a9))) (q (q (w 0x135c2654a618462 0x16140024a638902 0x292a532c7350e66 0x11cc3644a4b8846) (w 0x29a627b86d894cf 0x16042d24a6b8e42 0x29be1ba85a694db 0x1b52538c8671021)) (q (w 0x29d62e68a738e56 0x1efa53bc473093d 0x212c43547bf9086 0x16ba53dc7ed14f3) (w 0x29f61cb84bd088e 0x1e823e5c7470f95 0x210c3c547a18e96 0x29fe2c085a68f17))))) (q (q (q (q (w 0x20c2540c3910b5d 0x2112541c8491096 0x2a1e2d78a8594e2 0x2114544c86710c9) (w 0x2a3642d87de9517 0x2a3e40688350fc5 0x1c9c36c4a91893e 0x1f963a387e49527)) (q (w 0x14cc28b4a95893e 0x134c2654a978906 0x1d044094a998902 0x2a7626e86da9537) (w 0x29de011801f14ed 0x216254fc4d70db1 0x2a8e4238aa190b6 0x1c3a552c3af09a1))) (q (q (w 0xbbc3734aa78cda 0x7c238849e9553 0x20b434b4aab8046 0xb82556c8650e96) (w 0x21943824aaf8606 0x2ace32887009563 0x2ad625e84450e01 0x1dca55bc61b14d9)) (q (w 0x111c381477390aa 0x214c3b84ab98e0a 0x2aee3a188488ee3 0x1b5255ec3a9099d) (w 0x192c3814abf8ba6 0x2b0e53c87029583 0x2022562c63500c5 0x10ec3804ac790b6)))) (q (q (q (w 0x2b2e26e86d89593 0x2192566c2490101 0x2b463818acf9442 0x1c32569c3a90b85) (w 0x192c2d84ad58d02 0x16042d94ad78b02 0x2b6e2c085ae95b3 0x282c3f04add8c96)) (q (w 0x2b163198ac495bf 0x29fe011802114fd 0x201a570ca9114dd 0x19743804ae39512) (w 0x2b9e30d86e295cb 0x132a574ca7f1135 0xbcc1674aeb8912 0x1b439f876495db))) (q (q (w 0x2b223b2c8030e7f 0x186c3724ac98872 0x16ba578c2ef15df 0x2bd62c48af38726) (w 0x21b257bc45f0861 0x2be640687030e8a 0x201a57dc5cd15d1 0x13dc36d4afd94e2)) (q (w 0x2c0643387e895ff 0x1fb2581ca350979 0x29ec25e47ed9096 0x2c1e18f8704960b) (w 0x215a584c66714a5 0x2c363718b0b9512 0x169a587caab112d 0x2c463f18745101a)))))) (q (q (q (q (q (w 0x211a589c31f0e05 0x77414e4b15951a 0x2c661d284ce962f 0x1b423e4c8350f91) (w 0x2b3c3824abb9576 0x2c7642386d09637 0x2c863ef8b1f8e82 0x2c845554b23893e)) (q (w 0x291c3684b219126 0x2c9e3208700964b 0x170a594c6c314dd 0x13d42bd4b2b874e) (w 0x1c5633a8714965b 0x4fa518c5431461 0x145426880ab0a86 0x15ea597c4890a3a))) (q (q (w 0x23c049891109ba 0x2cce33886be9663 0x154a59ac42b0709 0x2b1259bc4890902) (w 0x2ce637c86f70aa2 0xc3a59dc4830a2d 0xe12187c31100ba 0x1f32188c3590842)) (q (w 0xf9c51247cd90a6 0x1414092812b07d6 0x2cf60f781f30a0e 0x19843b188011051) (w 0x2a3c24d482980da 0x216259fc3750b46 0x2d0e3718b41963e 0x28344054b458c1a)))) (q (q (q (w 0x1b9a5a4c5a3168f 0x18443714b4b85f2 0x2d3e1c984bc969b 0x285a397c7310e5d) (w 0x168a398c74110b2 0xdd42d14b519522 0x2d5616388f896a7 0x2d5e23880bb0939)) (q (w 0x1525acca0d1091 0x182c5a9474f8e9e 0x29b25aec90916b7 0x24025afc1b10c12) (w 0x28844084b61855e 0x2d8e0e485b11443 0x17bc2f5841107d9 0x2d9e274890c96cb))) (q (q (w 0x3742604b6986ea 0x2db61c484c096d7 0x28da3aec75d00d9 0x1cca39ac73506de) (w 0x182c2d1473390aa 0x24325b7c583146f 0x138426b890906ea 0x2dce13686c896e3)) (q (w 0x1b325bac7250de9 0x28925bbc40706ce 0x21dc04180b30172 0x13cc48440839166) (w 0x1844372487796d2 0x2da605882889167 0xa225bcc471093e 0x24a44908b750952))))) (q (q (q (q (w 0x168c30486110c16 0x1b5a5bdc91d0b06 0x2dec4864b7d8e4a 0x11d40414b7b96f2) (w 0x147c251849b0107 0x182c494892116ea 0x168c30486110c26 0x139426b88f5121a)) (q (w 0x160c43b8b7b1222 0x20243ef81b1123a 0x6e447e81b3036e 0x147c2bc487791f2) (w 0x136c48483750946 0x2dee049808f0e52 0x160c30983770b45 0x248426d8b5c96ff))) (q (q (w 0x160c4868b6916f6 0x134c0dc88fd0362 0x23e440487df123a 0x2d4c26d890896bb) (w 0x24a430884d3121a 0x202448e858316ba 0x2d760e785b29013 0x22ca404c8091221)) (q (w 0x1ca437a4b7b85d2 0x2e0e28d89149703 0x13d45c2c2c711e9 0x24345bc83751212) (w 0x6e447e87df0362 0x21dc492880911f2 0x6c45038b849013 0x249447c81b911fa)))) (q (q (q (w 0xf02404c80910ee 0x168a43bc36d0716 0x19542d84b7986e6 0x2e1e1c985b2970b) (w 0x202a404cb1f1011 0x7a434b4a0b9416 0x2e2650588b2963f 0x23d25c5c4dd1221)) (q (w 0x249447c84f70582 0x2a442d448099012 0x2424486847106ea 0x16925c6c4f309d2) (w 0x21745c7c7431016 0x160c49486111166 0x16ba5c8c809123a 0x201c2d24b938caa))) (q (q (w 0x1d263a487ac972b 0x202448e85831719 0x167436647ad8162 0x4c00a80a9172f) (w 0x2dd42e684a901a2 0x182c49087250d82 0x21ec5c887ad0c12 0x2474049809100ae)) (q (w 0x2e5a254c2e90202 0x248439286c10b9a 0x1824308860b1252 0x1b0648e80930122) (w 0x128c239851f1705 0x20343a287e3093e 0x29c20386c10b52 0x34400980150152))))))) (q (q (q (q (q (q (w 0x244426b8b71121a 0x16c02b887b0952 0x202448e858300e6 0x2a42254c1010162) (w 0x2492360cb5306ea 0x1bd2254c4a9058a 0x1bdc49447ad8e36 0x12a4304891d0c22)) (q (w 0x2a46203851c8953 0x24a449087290951 0x12a648e86110c16 0x24425b8c5830b49) (w 0x1be25bac4dd171a 0x7742e34b838a6e 0x2e460ee85ca971b 0x160c5cccb250b49))) (q (q (w 0x20245ba4b9b923a 0x12725bac91d0b06 0x2dd44924b9d88e2 0x2c440484a91736) (w 0x2dd65928a6e8953 0x2e6e238837515c1 0x137c27a89111212 0x13ac48680b10b06)) (q (w 0x247440484a911ea 0x2e6e2c18b9a8953 0x1b325cfc6410e19 0x2e6c5b34ba186ba) (w 0x2d9e484891d1012 0x1c025cdc491027d 0x13cc5b34ba38c8a 0x2e960d386cc96cf)))) (q (q (q (w 0x24a25d3c4710935 0x15e4393828716f6 0x21743f1849b0a3e 0x202c40687430e8a) (w 0x11c41ba8a6f11fa 0x23d4484890d0176 0x23c27b84f309d2 0x202448e85830126)) (q (w 0x126a254cb670952 0x96c34b474586ea 0x1af25bdc8f916cf 0x24c04886670c52) (w 0x2eae06e84be9753 0x15c5d6c0ad0281 0x28ec5a94baf80de 0x2ec62c1860b109a))) (q (q (w 0x1bc45b811901f5 0x23d25d9c08f011a 0x1fc425f4b5596aa 0x2c0c5ce47478e8e) (w 0x2ed617486e69607 0x234162811711e9 0x16545284bb7811e 0x126a528c8b710f6)) (q (w 0xe4c1ba84bd146a 0x216c41c4a3588e2 0x2eee5b98bb98fd6 0x2ef600980150b39) (w 0x2efe3a588370d91 0x16c25e0c2eb059d 0x3420e9c58103a6 0x15c43d80f301ea))))) (q (q (q (q (w 0x2f1607981169787 0x2f1e3a58865160d 0x24725e4c5930bfd 0x15fc2f386410bfe) (w 0x1414364870107ca 0x179e3f9883710ca 0x2f2e43787e50935 0x21ac5e6c84b1029)) (q (w 0x2a6e54d8838979f 0x1b6a5e8c1cf0b61 0x18242d14bd389c2 0x1d043ef874497ab) (w 0x1d0c435870097af 0xb844824bd9902a 0x2f76567870097b7 0x2ac63a583171561))) (q (q (w 0xb9a5efc4e50db1 0x6e45364be18bf2 0x2f965de86cc97c7 0x23d407984d9022d) (w 0x23415782c51202 0x3241454be7811e 0x297e2cd8a5e97d3 0x2fae32185890b5d)) (q (w 0x2f16047808d1789 0x1b9a5f6cb0b0e01 0x33408c4bef9616 0x1d2c42b8ae697e3) (w 0x219c4164bf390ca 0x1a545fbc86517eb 0x2fee538885697f3 0x2d625fec58116b9)))) (q (q (q (w 0x21643714bff8c36 0x162448e47418e82 0x300633686671232 0x20443a588570dc5) (w 0x300e27486d48e97 0x1af4368860916b1 0x3ac0668bb2980b 0xb145db890111ea)) (q (w 0x35c25f4bb3855e 0x302617986e6980f 0x2fc2605c4e90db1 0x3036047808d09e2) (w 0x1a222fcc5f90415 0x22dc43d8a51144e 0x101a607c07300e2 0x4f428e82e70bf6))) (q (q (w 0x17ee3668c0f002a 0x2484608c61b0b45 0x324259836b0afe 0x2eca609c6cd181e) (w 0x1d0c4058c13166e 0x16c02b86e710ba 0x1d0e49489250a3e 0xb9c1038b451239)) (q (w 0x22dc43d8a330a1e 0x154c49489210a3e 0x154c2fd805b00ae 0x16c02b87170e86) (w 0x1c84391892500e6 0xc5437882e90ad6 0x17ee378805900ae 0x143c09e8c0f0d99)))))) (q (q (q (q (q (w 0x4c2fc86cc8e87 0xb843a18141175e 0x16402b871705be 0x1c62fd807100de) (w 0x1c22fcca570bd5 0x4f454840718e46 0x2d3448e45fb802a 0x28ce30686e28e87)) (q (w 0x2492548c4811429 0xcc44808721055e 0x205c2d7407180e2 0x12f43f78b45906a) (w 0x35c0874baf8726 0x1fa45ce84bf0162 0x211442d88670fbe 0xb1447a86d1108e))) (q (q (w 0x23428f8547121a 0x13ac5aa4c0f811e 0x15c02d8c0f0aa6 0x1b42607c91508f2) (w 0x24641c98a87950e 0x304e320866d1802 0x24845ffcbff0da1 0x30546098c04982b)) (q (w 0x24a448480930122 0x15ac28f84e70a8e 0x24546078557125a 0x1d7e3af806c980b) (w 0x2f5e3688bd7108d 0xb1447a84f51212 0x11e428f8c05121a 0x5c2494c05922a)))) (q (q (q (w 0x2c1438044938026 0x304e3258393181f 0x20245b8c60b16e1 0x19b433b8921123a) (w 0x30561c98ada9013 0x1c3432088091232 0x6e414288fc9013 0x17fc30486f30b56)) (q (w 0x172c0ee88f90386 0x246459384a90b26 0x28d41c4890107ca 0x155c25e8bab0a0a) (w 0x21944068809125a 0x20d43f487f31022 0x126c3ee87e310ce 0x154c47a890906ea))) (q (q (w 0x13a427b84f3121a 0x147c23c8c05124a 0x16402b887b00b6 0x1c0a379c56b122a) (w 0x2d5449247e9863a 0x1bcc4888b3109be 0x120426446f38ad6 0x203638e857a9013)) (q (w 0x126a432cbb311f9 0x15ea58ac6d1162a 0x20d44194b278e4e 0xc5c1658bda9663) (w 0x179c28387050236 0x212c43387f510d6 0x211c424884510b6 0xb2e368855708f2))))) (q (q (q (q (w 0x249415d8be710c9 0x147c5ff45e78e56 0x15ec2f389211252 0x179e3798093011e) (w 0xadc47a8c0d11f9 0x179c49288f90582 0x1c0453c883a8bcf 0x160432588658d92)) (q (w 0x2d5652287ee94f3 0x2ece38d866d0e19 0x24022f3c5470bcd 0xabc5db81191786) (w 0xb2c48882c511ea 0x1bc4376892d124a 0x154c2bd880d164e 0x147c48a86f30bce))) (q (q (w 0x23c046805700b6 0xb2e29b80578126 0xefa2a9c3170e05 0x190430045e786ea) (w 0xb2c5ff89288ddb 0x186c5a946f38a3e 0x19dc386480d8b02 0xebc07c84d0922b)) (q (w 0x164c48e4b27802a 0x2ede32586451232 0x1c3455480711209 0x211c42d88590a3e) (w 0x1d0a038c9290da2 0x216c42c80710cce 0x248428f86d1108e 0x2cba038c9290de6)))) (q (q (q (w 0xe245b0833116ee 0x213441a88170b5e 0x24643208c010da2 0x2ea45d987110e1a) (w 0x1cc02d80710e36 0x248402b848900de 0x324143406f8de6 0x24643208ada80e3)) (q (w 0x17fc52786008e87 0x16bc32a891d144e 0x24b443d88b70e86 0x1d0e1c489190b02) (w 0x189458a80830945 0x64484819506ea 0x24143a183af0752 0x3d40798aa911ea))) (q (q (w 0x15ac48684cb0992 0x122443d88b70a66 0x20d440b87df00ae 0x1b9c10c8609109a) (w 0x211c42d88590dc6 0x1c0a041c06f0a3e 0x20c35e8641068a 0x21ac37186e70c12)) (q (w 0x212442d884b10b2 0x24c048851f108e 0x24b449486f31242 0x2a42037cb6100de) (w 0x1bc368408389aa 0x1f1a037c9110596 0x1d2c56e44a39096 0x69c2ce46f38c36)))))))) (q (q (q (q (q (q (q (w 0x1b345288a2706c6 0x22dc15c88fd0512 0x3d45e188f510f6 0x137426584c9178a) (w 0x249402b84890a66 0x1b323a1c91100de 0x1d2e4908489176e 0xc7c3a58bf30e05)) (q (w 0x1cac3908921125a 0x24c047851f0af6 0x15c3a189011252 0x1d0e488806f124a) (w 0x24923a5c5fd0a39 0x1be3a1806f1716 0x1ba3a1cb4510d9 0x1c02037c0570a6e))) (q (q (w 0x1f1e3f8880510de 0x202a254c4a900dd 0x20cc5bd48179096 0x217c49688350c8a) (w 0x183428f86e30e42 0x247416589291242 0x2126299890c9067 0x12a436a872b1065)) (q (w 0x168c1ba88488953 0x1b8c42e884b1016 0x160c49480570a3e 0x11c459f48338c16) (w 0x182c419853d121a 0x174449089090b06 0x147c48e84a90b9a 0x20ba254c06f00ae)))) (q (q (q (w 0x1f82419c6950e82 0xdd424d8849941a 0x14cc4868471120b 0x242416589290c36) (w 0x147c2e685d11242 0x1afa488c05700de 0x100c2ff863f0e56 0x24762c985c30766)) (q (w 0x24123f0c84b0fc1 0x199449089058c36 0x16c28f83bb123a 0x24402c88b700e6) (w 0x11c448884b90126 0x14dc4948533121a 0x16603784a900ae 0xf841f183a30709))) (q (q (w 0x14cc02c890909e6 0x24c046887b00b6 0x1bca02cc91100ae 0x2484037851f0726) (w 0x16e02c8919125a 0x212c1b5880b0b45 0x1b8c1c4885d07ba 0x24242c0861b0de6)) (q (w 0x1cac496892100b6 0x23428f856b0e42 0x16e02c89190126 0x1f141e0803f11f1) (w 0xdd424d87df10b6 0x13cc47a89090726 0x11c402d857b09ee 0x24c047851f121a))))) (q (q (q (q (w 0x24a403780591232 0x16e2c08c1080b3 0x162037c25b0d3d 0x15e16580570a66) (w 0x126a02cc3310541 0x209c3b740739622 0x39e03680e70ec2 0x12d2165c8531045)) (q (w 0x12f2254c0270056 0x168a379c6c91772 0x101a3b7c5af15fa 0x28f441e47df86b2) (w 0x1d6e429875a9017 0xe4c3648a9b0b5d 0x16042c189e29047 0x14641b2840690f7))) (q (q (w 0x202c53348b78a2e 0x135c258480b86ea 0x9944be49098902 0xce4388490d84ce) (w 0x6e41ba80729223 0x24762708abe9233 0x1c3a490c4730e89 0x2b32494c6750666)) (q (w 0x20dc5b9492d8076 0x20e4364483790ce 0x28362c08b3e9073 0x342513c2ef1339) (w 0x28f6144828502be 0x293e02f80610619 0x29462a5854d00c5 0x299e2a8854f00c5)))) (q (q (q (w 0x2eb2548c32f14a9 0x1b3416f82e5065e 0x205656188149537 0x1c12561c5971719) (w 0xcae1958acd8ac2 0xcf619f807b0679 0x8ac0aa8a4b00c5 0x14f437c8b3b0a2a)) (q (w 0x17431d433f8906 0x7741504b1180be 0x2cfe0568be4965f 0x18de31b80610c71) (w 0xb9c16f81551459 0x2d16550882e8c73 0x16c25b0c6970dca 0x11e44dd4b738b02))) (q (q (w 0x20465fa881096ef 0x1b325bdc61b16c1 0x18344df4b8b8912 0x2ea610382de971b) (w 0x1c0250eca1d00d9 0x19dc38b4bad8caa 0x2ede10e82de9767 0xba442d88590dc9)) (q (w 0x2f0e58586e49773 0x26fa5e2c1a905bd 0x21543dc4bdb8c16 0x2f9e10282de8f73) (w 0x1eea5f9c51f0a29 0x1ccc00247bb9002 0x2fd61748b608e67 0x300635c84290d7d)))))) (q (q (q (q (q (w 0x2bba602c60d0dc9 0x168a42cc85b10b2 0x11e425e4c0d8d86 0x20043ab4c178aae) (w 0x884105475780aa 0x1d6e3ad806c9833 0x18a60dc1ff05bd 0x207260ec62b0c5a)) (q (w 0x155c4dd481d90b6 0x1e7e425879e983f 0x1322410c8351041 0x10042294c218912) (w 0x164c33c85fe9847 0xef434a4c258802 0x30a620085fe984f 0x172a615cbf70e05))) (q (q (w 0x18418a4c2d8762 0xc460158310985f 0x7023efc4210fbd 0xa40e241c18052) (w 0x70e01481c2838b 0xe021c3c02b070d 0xac1c243818056 0x78e01d81e2870b)) (q (w 0x71a0f2c03b03c9 0x9c06a41c78052 0x3fe01c80fe81ab 0x79a0f0c03b03c1) (w 0xe407e41e78076 0x3ee01c80fa81fb 0x295207cc03901f1 0x83c5304a55807a)))) (q (q (q (w 0x10e01b804294c3 0x98a0c9c08f0325 0x24413042638122 0x246048825e84c3) (w 0x342069c02701a5 0x24c23640d1804e 0xde01b804484bf 0xed2022c02b0705)) (q (w 0xf41dc4383807a 0xede01e83b6876b 0x2cd21d9c03d0765 0x7c05f402b8056) (w 0xee6045845c817f 0x116a00ec01d0081 0x8c1bc40418116 0xe6e01a839a86f3))) (q (q (w 0xe621cec0350739 0xcc0eb4399806a 0x6f601081bc83af 0x62a060c01f0181) (w 0xf4548418b810e 0x11763218af488b7 0x2c9a236c4910bf5 0xc450945fb8022)) (q (w 0x1dbe2c0876e9427 0x12548c5831015 0x1ce400247378e6e 0x1cee39d80048e73) (w 0x152002c73d0009 0x1d4c02a473d8eaa 0x1563ac80548ea7 0x1b23aac76100d9))))) (q (q (q (q (w 0x1da4051406d8ec6 0x28e3b380a28eb3 0x9da0bac77702e9 0x1e5c13b47618f36) (w 0x1d9e3cc82768ec7 0xd5213bc79d04ed 0x1ecc1aa47698f6e 0x1e5e3d883548eef)) (q (w 0x1b221aac7b506a9 0x20ec3644799907a 0x1e7641f86c88f37 0xd52364c8410d91) (w 0x20143f84355906a 0x1ece40287f68f63 0x1da20bac80502e9 0x1ebc3d44769900a))) (q (q (w 0x1d663d787588f53 0x1e8a3d7c8670fe5 0x216c3fa47a390b6 0x1e5e42d87968f6b) (w 0x28a3dbc85b1071 0x212c3bb40a39096 0x1e6e425879a8eef 0x1d8a3c7c8530f1d)) (q (w 0x21543b5476390a6 0x1e0642a87808ed7 0x1f3a3c8c8550f21 0x21543fc47cf90aa) (w 0x1d9e42a87668fe3 0x1e0a3a6c8430e99 0x210c39b47839086 0x1d8642187608e6f)))) (q (q (q (w 0x1cf239cc8270e71 0x209c3aa473d904e 0x1cee400873a8eab 0x1e1a036c80100d9) (w 0x1eac00247878f56 0x1563d58054800b 0x6201cc0390031 0x21cc00c407980f2)) (q (w 0xb601680188f57 0x6201dc03b0031 0x1d400c403d807a 0x1de03b801880eb) (w 0x623f9c8b50031 0x22fc00c47f59196 0x1fe646e80188fef 0x62400c8bb0031))) (q (q (w 0x233c00c48059186 0x20d64708018904f 0x6241cc8f10031 0x23b400c483b91d2) (w 0x20fe4638018907b 0x62420c8d30031 0x239400c484391ae 0x3600680808033)) (q (w 0x202007c00f0101 0xbc00e40118022 0x94021401d810a 0x9601280368087) (w 0xb200dc01b0f55 0x21e43f9402d90ea 0x20644687f4806f 0x1fe23d5c8810fed))))))) (q (q (q (q (q (q (w 0x21f440047f3913a 0x1fde44288048feb 0x20d23fcc891104d 0x22c441c48019142) (w 0x209e454883a900b 0x20fa41ac8ad1079 0x225442048399112 0x20f644c88429077)) (q (w 0x17ea00cc8a50031 0x6dc53645fb8916 0x70610e81c0907f 0x21062ff82210c0d) (w 0x1b6a421c40306d1 0x214e276884b8ba2 0xa2414382270385 0x70242dc0c910ab))) (q (q (w 0x210431f41c1834a 0xec2e548678bfe 0x17c09f4873807a 0x216e009885a90eb) (w 0xdf61ac837d10cd 0x6243cc4870d99 0x261243ec5990b36 0x24ca440c93d01ba)) (q (w 0x24ba442c2c10556 0x2214444c94d055a 0x960468024910b 0x23636681a70509) (w 0x1b32446c5950b85 0x17fa448c4850b32 0x1b3244ac6a70d5a 0x9c14448998b36)))) (q (q (q (w 0x2ff44c840278052 0x27b2014c96313d6 0x168a44ec61b0c22 0x229640088a18b06) (w 0x168a454cb0712f9 0x22c643d88ad8c22 0x17a245ac8a113e5 0x18444f948bb8c86)) (q (w 0xc7438248b5916a 0x2e12454c8a9117f 0x173c2e148c38b12 0x232e60e85fe918f) (w 0x233e1038c1d0c01 0x6ba469c1db0b95 0x262246bc2470496 0xacc49748dd8c22))) (q (q (w 0xb1c49942b5856a 0x18e215ac2b5129a 0x7ec30148e1840e 0xb0c15d894a83f7) (w 0x23a623c84be91cb 0x272a476c773141d 0x16043db48f18b02 0x1cdc3e84b27908e)) (q (w 0x2e161bb849a966b 0x10f41cd80050f81 0x1edc4344bfd806a 0x23b6476812c9863) (w 0x1ebc40d8b3d0bd5 0x30ce13387b6967b 0x160c4de8677137d 0x13e436c4c358b02))))) (q (q (q (q (w 0x30e618c8990986f 0x1b6261dc12b1449 0x173436b4c3d89e2 0xca4193875c987f) (w 0x310622883b28653 0x21962c4865510c9 0x1a72621c7cd0e9d 0x73c4614c4584b6)) (q (w 0x3126079829a988f 0x1d72625c0f30995 0x1cba626c91711b6 0x21c2627c47508ee) (w 0x19942e14c518f52 0x31562908b8498a7 0xcfa62bc58507dd 0x14f437a84830952))) (q (q (w 0x12a631786f6867f 0xf1262cc1b90b55 0x3401d4c5b807e 0x11c43cd4c5d8022) (w 0x318623884be98bf 0x163e23a858f0f35 0x126a631c3750b55 0x27ba594c3751652)) (q (w 0xdd424f4c658b06 0x2e565df8b9498cf 0x822634c47113a9 0x11dc3994c6b8352) (w 0x161c532447588ea 0x2b4e2e78ad294cb 0x25d2636c3750781 0x25c2637c9730c8a)))) (q (q (q (w 0x2b92638c9750c96 0x12f2639c55f160a 0x157c55a4c75888a 0x31de5228798956b) (w 0x122463cc4e51895 0x31f605e828098f7 0x31fe23d809d097d 0x12fa640c65513cd)) (q (w 0x1b9223dc09708f6 0x3c4134c839416 0x321e00787aa990b 0x14be297873d0ff5) (w 0x1fee4de864b1381 0x34008800f0fed 0x189c37248fd91fa 0x189c41f4c8985ea))) (q (q (w 0x32360ec82989917 0x1df2647c1df0b95 0xfc1e04c918eaa 0x141c207850a9927) (w 0x325e24886cc992b 0x32661ab83c90701 0x212a64dc09905a9 0x11c425e4c9d89f2)) (q (w 0x2bbe1798aee993f 0x2b92650cb010f85 0x1d0e32e83910e86 0xbcc42cc85910d1) (w 0x216642c87049947 0x32440c54ca585e6 0x329e2c089ea9923 0x32a624084d50959)))))) (q (q (q (q (q (w 0xe02655c4730935 0x16c2656c3590842 0x29b20e5c58d0396 0x2c7e56b861b163e) (w 0xbd617a86230dc9 0x97a50ac4db1429 0xbc463e4caf87f6 0x1543ed42f184ce)) (q (w 0x1eda658c04118fb 0x19143814cb38b12 0xd401884c0996b 0x32e624084b0996f) (w 0x1c0a65dc37516dd 0x1a72193c3270ca6 0x1a5265ec08b0112 0x28ec3cc4cbf9662))) (q (q (w 0x330e2c1879a9983 0x33165b78ae31745 0x331e15b88e512bd 0xeca5b8c1b916e1) (w 0x158a664c35f089a 0x2ec63345638eca 0x21ac40b8b708ecb 0x120c29984b09997)) (q (w 0x333e01f8c6c999b 0x254a668c22b0619 0x151c2bb4cd388e2 0xae44974cd58e4e) (w 0x1e7266bca9309ee 0x335c4b04cd98fca 0x331e6638cd7856e 0x141266dc7a910c5)))) (q (q (q (w 0xc9a66ec8570f5e 0x1d443d48a0f10e2 0x14042938529059e 0xbcc1338c0905ea) (w 0x2742280c55d0ab6 0x52429747a98abe 0xbd428082cf0c42 0x2a843d18c090dca)) (q (w 0x2572280c2f304ce 0xe3c60748718c36 0x1f846334c098ca2 0x8440fb4c0f90ba) (w 0xae40604cdf8332 0x337c1408099028e 0x1d54036876d0f2a 0x1e8416682cf02da))) (q (q (w 0x2bbc42e88570f3e 0xc9c3818ab90c8a 0x99c652850110d2 0x22f443f88f705e6) (w 0x11cc532879a8183 0xa0417880b7025e 0x283c3ba879519be 0xb3c0b6875500da)) (q (w 0x215c3cf87a1059a 0x2ae43228aef10ba 0x328c38283270e06 0x23dc17982670182) (w 0x257418e88bd10fe 0x141a060ccc7056e 0x156c380412f88e6 0xbc62ad8ae48503))))) (q (q (q (q (w 0xbce00780110071 0x283a280c5891455 0x20023cfc44302e6 0x3e2515c5950b2e) (w 0x1a0438b4aef82fa 0x2b5c40886969947 0x192c30d82390466 0x53c10a87508467)) (q (w 0x1b8c37282330f3e 0x28ec544885f0e06 0x11641de85a3100e 0x160430d86950d2e) (w 0x12b210ac0350c96 0x147c2408ca589a6 0x2034371836b1216 0x20bc40b8aa10b46))) (q (q (w 0x186c65e890f1062 0x1d443cf4cc78b02 0xdcc0a782330f3f 0x1b8c3728703042e) (w 0x2a2453685a314fe 0x20bc41688171542 0x192c2c0861b1062 0xd1c3724373806a)) (q (w 0x28ec544885f0e06 0x1a5c10a8a7f100e 0x331c325861b06e6 0x168a10ac3930c96) (w 0x21b440b8b31184e 0x186c10a870110d6 0x6f210ac64b0b02 0x53c3ab8785142e)))) (q (q (q (w 0x32f410b81970832 0x2b5c58f86e30dca 0x2cc453685a314fe 0x21b440b8bcd1542) (w 0x160430d886b10d2 0x104c02043738c96 0x10540204b1f8886 0x168c51d885f0dc6)) (q (w 0x1a543ad87d5163e 0x5cc2c0861b197a 0x85401a87030466 0x192c1b987010886) (w 0x1e7e01a879e963f 0x1e6c149829911fd 0x1ccc1bc84770527 0x7240cb83170f72))) (q (q (w 0x12ec14947b98832 0x1e7c3dc87bd0732 0x72420c814f042e 0x2b5c37186e5069e) (w 0x2a8453685a314fe 0x20c44178817179a 0xd410a8443163e 0xc5c38085810c36)) (q (w 0x192c1b987030466 0x1b941a38696842b 0x204c5e68aa11062 0xdcc38182150b5e) (w 0x85630d85810c96 0x1e6a119c59318a5 0x168a149c58704d2 0x10341bc43479982))))))))) (q (q (q (q (q (q (q (q (w 0xde619882de86e7 0xa64052832f01f5 0x56c66a44bb853a 0x18c21485728f73) (w 0x1bd437c822b0f72 0x105465847b98a8e 0x1b9437182fd05f6 0x4b404e84c4963f)) (q (w 0x20bc3f687b50a16 0x2d9c23c87711062 0x10ec21c852f0e9e 0x10540358435086e) (w 0xbf417786e3163e 0x1ae30d86e505f6 0x2d9c3b8cac7105d 0x160c32285a3184f))) (q (q (w 0x2cc4035869e98a7 0x96c434886d1542 0x91460c406b8c36 0x7d2658c2e105ca) (w 0x15d20cec235033a 0x87c173423582ee 0x6e44b14cc185c2 0x335640b85a2998f)) (q (w 0xc2c0314ce190ba 0xe5c5084ce38612 0x2d542d94ce5872a 0x17431e4ce78982) (w 0x334143463d80be 0x32e62698cb899d3 0x33ae0c9817b0e21 0x2892676cbbf10ad)))) (q (q (q (w 0x2c1a677c37706de 0x1ec45b54cf18aae 0x1b4c2ba4cf38f3a 0x33de0c28cf58af2) (w 0x1cba67cc6c3093d 0x126a67dc5850b0e 0x33f654687b70b3e 0x1b8a67fc66515a5)) (q (w 0x180267ecaa119fa 0x2d043724d01840a 0x341617786e49a07 0x2e72604c55f1811) (w 0x2e9a5cec14f0296 0x1c3220ac413082a 0x11cc24e4d078e3a 0x342e5df88449a13))) (q (q (w 0x1b9a686c39316d5 0xd441f64d0f9682 0x1b8a689c4411a23 0x16043794d158a56) (w 0x120c25a46f38726 0x346620c86e29a2f 0x158a32cc6590eb5 0x3fa68dc7051572)) (q (w 0xe3c25e40ff82f2 0x1c8c386438f8abe 0x81419982e69a3b 0x348612683429a3f) (w 0x16ba691c2430c01 0x8141734d258886 0x34a619982de9a4f 0x34ae23985230939))))) (q (q (q (q (w 0xa2a696c5230dcd 0x33e45a94d2f8606 0x10dc1dc4cf986ea 0x1eda698c3c50782) (w 0xb3a23bc27108ee 0x2d82699c2750636 0x204a69ac25b05f2 0x15fc2d882df1772)) (q (w 0x34de12481e29773 0x2baa69cc3310e2d 0x1c4269dc0f309be 0x1c5a69ec7170d4e) (w 0x11c42604d3f8cfa 0x3cc26f84cc9a83 0x351639386f49a87 0x17fa6a3c72b0dad))) (q (q (w 0x1eaa6a4c4010cd2 0x2c01387f7056e 0x1c42003c009000e 0x155c38240098e36) (w 0x9e191875c8017 0x13a46a5c7210db1 0x26c0cd87629a9b 0xee224cc499177e)) (q (w 0x155c25f47639592 0x353e32a87029593 0x348a564c4791591 0x62691c1e30496) (w 0x157c5724d51842a 0x355607b82a09aa7 0x29ba6abc5290dcd 0xe4c6674d59958e)))) (q (q (q (w 0x36c2ac8c60999f 0x35761c184d09ab7 0x15e26afc4f30da9 0x155c5d146a58d4a) (w 0x358e0be80fa9ac3 0x359631382fb0dc9 0x359e2c9867b1a01 0x357a6b4c0f70535)) (q (w 0x1640404d5f8ba6 0xe413282671072 0x28926b5c0070076 0x35be0db8d6d8366) (w 0x20fe536883f1ad9 0x29f41ca83f10ed1 0x35b638e86f48ed3 0x35c62b083230e0d))) (q (q (w 0x190432588730fe5 0x164c33b85ca9ae7 0x35de0ab81409aeb 0x35ca6bcc5931715) (w 0x8741044d73800e 0x35f60aa813e9af7 0x1b426bfc4210809 0x36062c18d0b9a16)) (q (w 0x21326c1c5570e01 0x10b41c04cbf997e 0x2886510845c9b0b 0x361e0b1815705c5) (w 0x18ba517c007145d 0x1c516462f800e 0x18e0038062945b 0x28c2526c0071499)))))) (q (q (q (q (q (w 0x1c5624a31800e 0x2ce60038b38958b 0x307251ec0071479 0x1c31c4c1d800e) (w 0x29460038a508c73 0x21ca533c00714cd 0x1c01e4873800e 0xee003803a807b)) (q (w 0xe203cc00700f1 0x1c03a4039800e 0x232e00388ca80eb 0x238203bc00700ed) (w 0x1c46748e1800e 0x31760038c5c919f 0x12a23dcc0070f71 0x1c17944a9800e))) (q (q (w 0x1e0038ce285e7 0x28f2671c2590eb9 0x3ea6c4c2890152 0x362e14c829d0302) (w 0x3c008800d0fe9 0x33c0a04d8d91ea 0x9bc39b4d8f8192 0x842d5447788ee)) (q (w 0x4441c4d918046 0x2406480800f001a 0x15ca5bcc62516f1 0x1be26c9c46b09ce) (w 0x2b126cac62f0616 0x365e37c86f5060e 0x14140b5814911d9 0xc1437b41498a16)))) (q (q (q (w 0x365c2a68a51158a 0x4b413987b691db 0x283c3ba873714ca 0x51c11e87550ebe) (w 0x1c14220816b0132 0x1dd63da8505025e 0x365e217816300c5 0x3666248848f1071)) (q (w 0x366e24084d70959 0x1d3a6cec7b310dd 0x1b8c373862105ee 0x368633f87169b3f) (w 0x18a6d1c73f1055 0xc040314da58456 0x36a61428da785fe 0xa24142815f1b49))) (q (q (w 0x36ae10386049b4b 0xa6a6d6c01501a1 0x26726d7c29d1a6e 0x36c64be89a5188e) (w 0xb7a6d9c60b0bd1 0xbbc4be4db58606 0x36e616188f89b6f 0x9da6ddc0cd0961)) (q (w 0x35c14d42778e72 0x36f65448ab28e73 0x30c623c8c310015 0x36126dfc26d18ed) (w 0x217c50b4dc186ba 0xd741c04dc39476 0x371e09e851a9b8b 0x2eba6e4c35d0709))))) (q (q (q (q (w 0x2f342d74dcb88e2 0x373e29186e29b9b 0x28ca5a4c61b1691 0x36e44924dd18a46) (w 0x36e629386e2924b 0xb926e9c6110b49 0x18a45c04dd5827a 0x1b4452385a69baf)) (q (w 0xa6c0d58d369bb3 0xd8c1c14ddb853a 0xa240528a3c9bbb 0x37863058b989bbf) (w 0x23d647a82c111f1 0x23f247cc0bb0d81 0x100c28a4de38576 0x379e24186cc9bcb))) (q (q (w 0x1a526f4c6450fd1 0x1c0a6f5c439088e 0x28fa6f6c3210cbe 0x2a2455a4a3f8922) (w 0x111c63a4ab59602 0x36c2b084be98eb 0x1cfc40185649bdf 0x200e15b88fc8acb)) (q (w 0xb9a6f8c48f0d99 0xcc414d4df38352 0xf9430485fe9beb 0x2c526fbc5050dc6) (w 0x96434b4df988e2 0x95c67146238c46 0x15c27b857499c7 0x249447a8093011e)))) (q (q (q (w 0x14ac1b8849a80af 0xbf429686e6811f 0x1d063a087ea8127 0x1c140b7c16f097d) (w 0x2496009813e91eb 0x37ee23c8557169d 0xe0a6fec6290de9 0x30ac5b34dff86be)) (q (w 0x16c2700c6451857 0xc7c2c081cf102a 0x381630f874e9c07 0xa12703c1a30385) (w 0x382e1748e098362 0x18442c188b30b4a 0x383e19187049c1b 0x126a708cbef0e05))) (q (q (w 0x2b1c2d14c0d981a 0x2e62709c8470b02 0x160c3058e158362 0x1c0c11c8b729c2f) (w 0x160c6f042398cbe 0x38663db87ea9bc3 0x16926d1cda30cc5 0x28f270dc587032e)) (q (w 0x303270ec0130346 0x1342606ca8d158e 0xba46814e1f8912 0x388e10386009c43) (w 0x1bea712c0b10519 0x6940e14e278606 0x38ae23889049c53 0x36ba716c4930d99))))))) (q (q (q (q (q (q (w 0x38be51e8ddf0026 0xa62718c0f30539 0x2a345d34e338662 0x154e2a982989c6b) (w 0x24b262ec00f18b9 0x3c439492d80ae 0x38de02b800d0022 0x38da6b1c0ab1ac5)) (q (w 0x443f94b2b9656 0x38e602b800f001a 0x2bba515c5931455 0x6946bd4aef8156) (w 0x37fe2268dfe9af7 0xdca635c24318d5 0x166c6d5437386a2 0x234e2cb88d29b57))) (q (q (w 0x2ff25c9c5891725 0x160c6d94bfd86a6 0x313644d8c4c9b67 0x3021bec35d06f9) (w 0xd467240c184f2 0x35be0108d6e99cb 0x1a1a23bc6c508ed 0x18a342c68500fe)) (q (w 0x22c2343c05702a6 0x182c62948b18bbe 0x38ee15b895898a7 0x38f601d80390541) (w 0x186c4e68667139d 0x15c62e4e3f8c22 0x390607b84ca98bb 0x2952721c24b18b9)))) (q (q (q (w 0x17fc44e4e458302 0x3441a4e478c12 0x392602b800f0022 0x1c3a725c24d0d11) (w 0x19f43864e4d8cfe 0x393619b8e4c9c9f 0x168a728c15f0629 0x341794e538b02)) (q (w 0x20344b44e5580ae 0x395e4ba896b12e2 0x15c3888e450e19 0x396e055813e9cb3) (w 0x4fa72ec61b133d 0x397e28e851502ae 0x398615182b71299 0x101a731cced0dc5))) (q (q (w 0x9b44b24e658846 0x11c45064e6792ce 0x39ae1c9876e9cd3 0xe4c5c94e6d86ea) (w 0x22b62c188ac9cdf 0x141411e84411051 0x2a243d787050e02 0x20a632a8e028883)) (q (w 0x22fa738caa11a09 0x39d66828e739616 0x296a73bc1a103ed 0x2fb45a64e7987ca) (w 0x39f61ba876e9cf7 0x32aa73fc4dd0991 0x2c2c6824e818fc2 0x215a742c7e91d07))))) (q (q (q (q (w 0x86c0484bc7978e 0x3a2610a89749d0f 0x1a5a5e3cbc70dc5 0x3a403a4e8b9662) (w 0x1cd613a873481d3 0x3a3630484550d6d 0x2e9a747c181015d 0x2dca748c85d0fc2)) (q (w 0x19cc3864e938392 0xce419b88fc9d2b 0x2c9e59386d09d2f 0x25ca74cca890015) (w 0xe942644e9b8caa 0x3a7e09a82e49d3b 0x25ca750c2ef12cd 0x5640c94ea38c1a))) (q (q (w 0x396e0be8e5a9d4b 0xa82753c6830e2d 0x4843ac4ea981ea 0x4863a88733016a) (w 0x1d6600b83ff0415 0x1174261cb550985 0x365437a4b558726 0x1c2544eab80ae)) (q (w 0x3ab602b85410a86 0x166c757c2450411 0x202758c5ff0c06 0x15c007800d0022) (w 0x17fc12382088103 0x14ec28d4eb38c0a 0x1c1c5e78b729d6b 0xa7405288548e0f)))) (q (q (q (w 0x15240314eb78026 0x1c5a75cc0570a8a 0x3aee19982df048e 0x34275ec0a501f1) (w 0x3af42658481091a 0x3afe0ab8e5a9d7b 0x122428e8e1f0a2a 0x1712761c44f1d83)) (q (w 0x15c14e85c71c8a 0x15c0088c869c8b 0x1a9635186a4990f 0x3b1602b862f0c01) (w 0x8ac763c2290519 0x58e0b183129d93 0x33a41448ecb844e 0x369e02b8da69d9b))) (q (q (w 0x27e248ec72b1239 0x10bc25a4ecf863e 0xa82768c6cb085a 0x446424ed39c86) (w 0x3b1c37b4c8580ae 0x50276ac057000e 0x3aec12382e702aa 0x1c5c26484511caa)) (q (w 0x2a6426980f501ee 0x160c6e94ed78902 0x3b360668ecc9ba7 0x12ca76cc15b19d1) (w 0x18a76dc48109b2 0x3b7602b853f0a76 0x44007803d0b91 0x172602b8c5d001a)))))) (q (q (q (q (q (w 0x3b7e4ef800b13fd 0xb9416f817f1aed 0x28be02b8a2e9aef 0x28b2317c0570c5d) (w 0x15c0314a2d80ae 0x295602b8a5480c7 0x2932021c0570085 0x15c5184a4d80ae)) (q (w 0x2b1602b8ac49463 0x307259cc0571671 0x15c31c4c1d80ae 0x294602b8a508c73) (w 0x299a22dc05708b5 0x15c0084a6780ae 0x3602b800c8023 0x232a007c057001d))) (q (q (w 0x15c47048cb80ae 0x233e02b88ce91c3 0x1ee219fc057067d 0x15c25447b980ae) (w 0xbce02b82f28953 0x23b2003c057000d 0x15c6ca48ed80ae 0x36a602b8da89b2b)) (q (w 0x365a6d2c0571b49 0x1b2c50a405780ae 0x91c3348c869b2f 0x1eaa770c5ff0c0a) (w 0x3b8677085990b36 0xb7a771c64515f1 0x155c5d74ee583fa 0x3b9e1618954975f)))) (q (q (q (w 0xaec4b64ee98902 0x22cc30885f89dd7 0x1ca447645f98b06 0x3bb61b584b691db) (w 0x28bc11584250c7d 0x3bbe3658a5f0c02 0x1d72778c31f1305 0xc140314ef387ce)) (q (w 0x1ac42bb4ef5860e 0x3be62a38d6c9def 0x3012101c203001d 0xf7277dc2ef1682) (w 0x31042e34efd8086 0x18cc0034c418b8a 0x3bfe37c86f50c67 0x272a780c60b1399))) (q (q (w 0x2992781c9cf0c96 0x2f64461412b8256 0xcdc7534bd98caa 0x3c1e16289409e0b) (w 0x306a784c71d0e21 0x135c4044f0b860a 0x1b6427c85d89e1b 0x12443f94f0f8dae)) (q (w 0x21046354f11891e 0x3c4e3658c6b8c0e 0x145409a83fb00c5 0x3c5e2418b3b1e2b) (w 0x8b278acf150a2d 0x8b2359c6b30d5a 0x100435982610c6e 0x1fc03e80630282))))) (q (q (q (q (w 0x3c6e29185089e33 0x196278ec0cb050d 0x122c26846598cb6 0x3c8619b82989e3f) (w 0x2caa551caa31551 0x70a595c5c503be 0x28f40688f2380ba 0x56412f85749e4b)) (q (w 0xd341f74f2780be 0x3a2e3068e8a869b 0x38dc2db86cb09a1 0x3c41e4f298b92) (w 0x30b2795c011001a 0x7742cb800f0d02 0x3cbe12d8b609e5b 0x3c7c268848d00e9))) (q (q (w 0x3dc19c8b2f0b82 0x3c7e3c187528b83 0x1afc35b82250121 0x19ec33c8e549e63) (w 0x3d424684d09e67 0x182c61385a49e6b 0x3400888049e6f 0x3cee12086bc9e73)) (q (w 0x116c196832f1e51 0xce46aa4f3d8762 0x3cfe1d7803c9aab 0x3d0619b83390021) (w 0x295226ac4d51d39 0x133c388870d0672 0xb3a74ec0f309be 0x182c6134cdb99b6)))) (q (q (q (w 0xce438b4f4396e2 0x30ee0928c3a9e8b 0x36ea76dc0cd1db5 0x2efa26ccee909b2) (w 0x9d439b4f4784ea 0x3d2e2358b2c9e93 0x2e9c24d84731391 0x19a43358e549e9b)) (q (w 0xc2431a86f69e9f 0x3ce60078f388c6b 0x3d460e686570b61 0x37927a9c81d1025) (w 0x1f2c3ce4de5891e 0x3d561c98471077e 0x3d5e4f4852313ad 0x3d663058583068d))) (q (q (w 0x3d6e0c0817d05cd 0x307474fcda71d3d 0x17fa7aec6010c56 0xa744804f5f885e) (w 0x28ac3f94f618552 0x35ce6b9864b0c8a 0x3c34284011b55 0x15d42b9817b0e16)) (q (w 0x120c1c24f63849a 0x1b340d38f189ecb 0xb7416c81350df6 0x5c0098f650a2e) (w 0x190c5bd4f6587e6 0x27bc4fa89fb05f2 0x944500897713ce 0x3342cb81a7045a)))))))) (q (q (q (q (q (q (q (w 0x1b342ba8ea50d0e 0x120c2738ccd05ba 0x112418883811676 0x1f400b83f30802) (w 0xf242294f678662 0x120c1c28045084e 0x1c2c7b38f698a2a 0xf542b9470b802e)) (q (w 0x2b542ea8f6787a2 0x2cec18845d58e16 0x17562ea82d90a32 0x1bea2dfc5bf035d) (w 0x1bea385c51905b2 0x1c2c1f98f6b9dea 0xf542e88f629edb 0xc4402284271ed2))) (q (q (w 0x5c7b685d5070a 0x69c78c870c8bab 0x145436683f3089e 0x120c16e82d9026a) (w 0x3db400985d51676 0x273c5b789cc8bab 0x3dbe2c18dd89ec7 0x3db47b8c72d0ae5)) (q (w 0x1141c283d5084e 0x27f27b6c5d5002e 0x213436889ef196a 0x3dce4038a3b1512) (w 0x14527bac5970d99 0x3db67b68f778906 0xe041ea8f650ae5 0x5c7b683f30892)))) (q (q (q (w 0x36ac34284529ecb 0x3de662989e29edb 0x109c1e485d11ed9 0x5c1c28311008a) (w 0x26c22eacf650baa 0x27b27b2c9e50726 0x3dee4fc89e517b2 0x3df603f82610459)) (q (w 0x258c4bd82a51321 0x263c15289789eff 0x2e947be4f8192c2 0xb7428a83f300c6) (w 0x120c59d82d9026a 0xafc4bd45d58baa 0x3e0e4fe8f7d92c6 0x3da27c2c1b91bb1))) (q (q (w 0x1a9c2b94f878ce6 0x109c02283d51ed2 0x5c2ea8311070a 0x3e2639185729ed3) (w 0xfcc224838107aa 0x27ba7c3c0171f0e 0x2b8c4584c819902 0x27bc4f389fb1a9e)) (q (w 0x6fc7c188e515c7 0xf542e785731e32 0x1004224838100c6 0xc5c1b5851507e6) (w 0xb7424180170026 0xb6437d8f87026a 0x3c662ea8f691676 0x22c44b981b912b5))))) (q (q (q (q (w 0x205c7c3c87b0b4e 0x3e3643587049f17 0x174c1c084211eed 0x3da42ea80171e32) (w 0x3c6609f85188bab 0x4c1c2831100be 0x3da62ea807d002e 0x3dde1ea83c90991)) (q (w 0x3e3e4cb84711329 0x3e464df85891379 0x3e4e4e08471139d 0x34a7cac5890b61) (w 0x3e5e08a811702b2 0x25b44b9845d12d1 0x5c1c04f9992e2 0x2bb61338aec9f37))) (q (q (w 0x12c27cecac71f0d 0x54c7cd8f9f87aa 0x145459d83f3027e 0x120c2ea807d0026) (w 0x2e1c4db45d59ed2 0x353a5c3c9d513d6 0x54c09f4f699512 0x3e8610a899e9f37)) (q (w 0x3e8e03e807f0681 0x3e9619c8337001d 0x27f27d3c17f0a31 0x27f27d4c9630586) (w 0x21ec6ec8ae395c6 0x190c1778b7a9f57 0x26944f989f904b6 0x3eb64b189ff13d6)))) (q (q (q (w 0x3e9c02f80131e31 0x3c6600b83850622 0x18027d7c2b712ed 0x258a7d8c24d048a) (w 0x29c42804fb38586 0x264445a81cf100e 0x27fc4f589f313f2 0x3de44f24fb592c6)) (q (w 0x8546a789ec9ef3 0x3de67bc89589f6f 0x169c4038a891f6e 0x27c47b489e89f6f) (w 0x21ec2d38fb7100e 0x6c47d585d31f6a 0xccc19681af11a6 0x1b2c007892d049a))) (q (q (w 0x146428a813b05ba 0x3da66d583170e16 0x27da7d5c2af1321 0x3ed644e89f10c16) (w 0xc4402283c91ed1 0x3c642ea801706d6 0xccc19a800e9e33 0x3ede10081ae9ed3)) (q (w 0x3ec27dccf9f0701 0x5fc59d4fbb8b36 0x274c51089f69f7b 0x3efe4da89f113d2) (w 0x263a5aac0dd16a9 0x1f7c28a4fc1855e 0x3eec2ea8f190906 0x175478c8fbd001e)))))) (q (q (q (q (q (w 0xf241ab80448bab 0x17c030831286af 0xf4421383868793 0x3eee45a89fe9e33) (w 0x34127e1c21513e9 0x2d6c4da4fc59416 0x2d6e4f889c513ee 0x27da7e3c89d0dc9)) (q (w 0x1da51bc9f1146e 0x34127e4c48f0922 0x29c7cd4fcb90be 0x17547e485149f37) (w 0x2dbc4fc4fcd8622 0x21d41c24fcf93e6 0x1e243ac011001a 0x14547e8c48f0922))) (q (q (w 0x3f4c43a85189fa7 0x3f341888fa70622 0x29c422e4fd58baa 0x27544f589b7100e) (w 0x3f5e4f989f91f76 0x14027ecc2a31319 0x321c71c8fdb839e 0x32142e985d10032)) (q (w 0x28ec538884d0da2 0x200430888a5100e 0x440068e49008a 0xdac1988fd31202) (w 0x22c2452c3111f4e 0x20042e786d1148e 0x123c0228835104e 0xc441b58a3f0a2a)))) (q (q (q (w 0x24041598c86948f 0x2dba159c00d190a 0x123c40080191ee6 0xdac5238a3f0a2a) (w 0x291e4528311062e 0x1145d0c48f1741 0x3f547e68a470ba6 0x35444024f738baa)) (q (w 0x1b342488f11106a 0x2e8402285d10b3a 0x62452c8a5148e 0x3dcc4524a47801a) (w 0x1c2c7e68fd50baa 0x3ee2385cfd50622 0x120c28a842106b2 0x229659d817f1f36))) (q (q (w 0x19544f44f118e16 0x3a6c4b84f7393e2 0x1f7c1ac80789d37 0x2cec09e8fb98a2a) (w 0x1c2c2418f110baa 0x3c4603f833a8e17 0x27025e0c2671781 0x269c4de893916aa)) (q (w 0x2d564df89b91302 0x3f364f9860d13f1 0x353c1c98bcf1725 0x3f766ef829c9fab) (w 0x25e27efc3931925 0x3f8e4b08fe1856e 0x3f964cd864b133d 0x257a637cc6f12f5))))) (q (q (q (q (w 0x1a2c71b4faf9f5e 0x266c6d8894e9fcf 0x13242728aee9b63 0x311c4b04fe989a2) (w 0x3fae4f8898f13d2 0x278c4e68fdf1281 0x27527efc9af12b6 0x26dc4fc89eb1442)) (q (w 0x12446e34fed93e6 0x3ee651f8fb89b8f 0x3ac27f7cbcf1a9d 0x3aca0fdc24d03f6) (w 0x146c1c286cb00c2 0x3f4c18888750022 0x7ee1888fa703f6 0x27f44fd8fc313cd))) (q (q (w 0x32b47cd8f9e90eb 0x3ac624185150a2e 0x175438588a503f5 0x1d4248851683f7) (w 0xb7430248a582fe 0x3e7e28a85190d96 0x3f0e2e985d10d19 0x7ec38583111f3d)) (q (w 0xabc39088269fe3 0x24046f385f70e1a 0x3ef424185150662 0x28fc6f2807700f2) (w 0x3fce2ea870b03f6 0x19047e18ad11909 0x201403b8079062e 0x33a416387f49feb)))) (q (q (q (w 0x1eac6c986b3038a 0x85400c85d3190a 0x3fd430085931c72 0x1bec7248ff3100a) (w 0x1e40ff82d9195a 0x3c5c59d851500ee 0x1c2c2ea8de5147e 0x3fc47de848303f6)) (q (w 0x17567ec897683f7 0x262c359c2a312e9 0x2a84372861b0e17 0x369c1454fbd90d2) (w 0x55c0bf813e9fb3 0x2a843718a369fe3 0x37e44fd4a37958e 0xd1a7f9c9c513a6))) (q (q (w 0x2e9c4e84ff584da 0x1f9442686d11386 0x27d27fbc80f1476 0x14727fcc9fb1692) (w 0x28ec4584ff19fe2 0x28da7fdc6111f96 0x2c944504a379f6a 0x3440086111ffb)) (q (w 0x14727ffc011001e 0x3cea800c4cf1cb6 0x226403a4f3b849a 0x5fc0578074a007) (w 0x16047fc50058302 0x6bc03b500793ce 0x26547c78b14a013 0x4036126870ca017))))))) (q (q (q (q (q (q (w 0x274c4f4845d13ed 0x25d2807c9f1136a 0x353c4de4f999f32 0x25d45198972a023) (w 0x26fc80889c6a027 0x271423889d2a023 0x405e29c8062a02b 0x123c00a84031fe1)) (q (w 0x2624306898a9fe3 0x406e0c08e54a033 0x180430284010d19 0x407e7d881ff203b) (w 0x211a810c02b03f5 0x40827cec6d11f3a 0x1c320fdc1fb0a66 0x27fa810cc2114aa))) (q (q (w 0x311a608c9f91822 0x7fc302502395fa 0x3ed47fb85a2a04b 0x27dc5a689eca04f) (w 0x2b1c42f882f0d2e 0x3fe2814c5a31476 0x7ea7fcc9ef0b06 0x2dbc4fa41fb9742)) (q (w 0x3fdc7b18df913de 0x27045b789be9ec7 0x8b27b1cff71ec6 0xe027fbc2450482) (w 0x21ec670502b8ba6 0x10ac2998384a05b 0x279432a89eca05f 0x192c32289e2a063)))) (q (q (q (w 0x2d345135031a062 0x3f044fd50338dce 0x40de006813ea06b 0x25e281cc53d0055) (w 0xc744ce503b8372 0x268418e8ae2a07b 0x410618e89a2a07f 0x32b41c0842b0a29)) (q (w 0x41162698aeaa087 0x411e4c488dd1141 0x2862456c8ad1339 0x27a44f8898f0caa) (w 0x282c5a650499346 0x3eee4f989ff1f76 0x46442d80ff0229 0x411c19288ac81ff))) (q (q (w 0x268c192898e915b 0xbcc62e82a0a097 0x408c45842f3801a 0x257c4fd898d13ce) (w 0xc944c0502393de 0x146411a813e864b 0xe40ec8e54846b 0x8d2826c29b0532)) (q (w 0x3c6418883d500be 0x12440158385008a 0x243473342358906 0x1eac15f8826921b) (w 0x19945e442bf8fee 0xe2733ccad0bb6 0x413e36680f50b36 0x1b32828cbcf0fd1))))) (q (q (q (q (w 0x380c48045f78bee 0x166c1018600a0a7 0x415e18f897ca0ab 0xd1a82cc44f0fbd) (w 0x8544c5505b88e2 0x1c5c82c8514a0bb 0x3d9e3968f66a0bf 0x62830c07b0d19)) (q (w 0x392471c800f00b6 0x418e82a807680b7 0x16e592800d00b5 0x38e40078d511e71) (w 0x329c6084b259c92 0x2c960068b249823 0xc442ba81771d61 0x145428b83d507a2))) (q (q (w 0x1812653d02f2086 0x329a6a8c5ff048e 0x29401c4235846a 0x38dc4698872994f) (w 0x40be13687b691a7 0x2c52832c26d1319 0x6f2833cb23029a 0xaac4c64f1f9e3e)) (q (w 0x235c7e4506992be 0x41b60ec82a0a0d7 0x41be4bf8b4f130d 0x7da838c39316b9) (w 0xb4e16982cf046e 0x2daa839c47b017d 0x41d64a1898b1eca 0x41de38b90590a31)))) (q (q (q (w 0xa8462e906d0075 0x272c5d5893ea0f3 0x390c804868c9757 0x15e2804c2030c02) (w 0x271a83dc51902ee 0x18346824c6998d2 0x27fc7e68d04a0fb 0xc744cd507f934a)) (q (w 0x2e1e5228b86a103 0x317261ccc391349 0x3a8c4ba508383b2 0x2ae05580389d47) (w 0x42164cf80c112e9 0x1a5a83cc49120f1 0x13ac6dd50878c1a 0x422e18e8992a113))) (q (q (w 0x73c2c48b870f31 0x258c4c88c6904da 0x2e1e4d289f313d6 0x41267f58bcf2091) (w 0x267a846c4890a29 0x1b8c513860d1552 0xbe44b3508f8dce 0x2d2c4b3509185de)) (q (w 0x1b42849c6e705de 0x192c3f44aa39546 0x2aa458587e8a12b 0x39ce7398aa8a12f) (w 0x2dea84cc7210e21 0xadc4b5509b84b6 0x215284fc953213b 0x428614486cd034e)))))) (q (q (q (q (q (w 0x428e4ac82b712e1 0x258c852c2ab1321 0x252c1558964a14f 0x411c50c8db0a153) (w 0x215c40b8bcd1512 0x1b2c28a4db190ba 0x42b615b897aa157 0x32b428a50af92c6)) (q (w 0x42ce0ef8298a163 0x380a85ac8171141 0x27dc4b0898f0c96 0x1d459250b793d2) (w 0x1a3285cc07700f2 0x1e485dc5ff1aa2 0x2fd416f50bd9b56 0x64105825b0c1a))) (q (q (w 0x3c6438e491002 0x1c5c753813b0c82 0x371c65185191766 0x234c8358fe697eb) (w 0x3ede7db800ea17f 0x3cba860c6451315 0x258c4f98fcd0c86 0x430e4ff89eb13f2)) (q (w 0x1462862c2db20ed 0x1da423b50c78276 0x291458087d30932 0x1d4c02a874f0f6e) (w 0x2134422884f036e 0x37642968b23108e 0x16046fc86d108e2 0x6c01b8835107a)))) (q (q (q (w 0x209c41d87f3005a 0x13f42ef8dab1dc2 0x114c841401b8592 0x15cc16d86a7035e) (w 0xa62016d0c70a32 0xc7c4c640379be6 0x26fc41489808933 0x260a3b4c9bd12a6)) (q (w 0x272c4aa89cd1052 0x20a611c875c8fe7 0x246c4f186270656 0x22c42d19047196e) (w 0x2c0455a8feb0042 0x419c5638a451512 0x211c42688451bb2 0x408c3b487f30da2))) (q (q (w 0xb471e432b90f6 0x4234237832b050a 0x14547c48fa91b8e 0x175c78c801b06ae) (w 0xe14204908d218e 0x7ec1888e271b8e 0xb61b5823504f2 0xcae23782990655)) (q (w 0x27bc41ec2c312b5 0x3ea41958514909f 0x42ac016432b9c0e 0x175c7c4801b0656) (w 0x9e41b5908d218e 0x3c640fd83111b8e 0x102403082351c4e 0x1d402d401b870a))))) (q (q (q (q (w 0xb6413807700f2 0x22c202dc2c312c1 0x1845fa432b9712 0x173c7b34409870a) (w 0x389c0fd83110812 0x11400d85cf046a 0x10260d485ca8037 0x42dc4098aa11f8d)) (q (w 0x93c0e481d90b62 0x430c13190311ef2 0x2c9410082df05d2 0x36ac43d868508a6) (w 0x389c84c90c72172 0x4ec83b42639b8e 0x174c2e882629713 0x3c641ab80610036))) (q (q (w 0xc441b58385008a 0x28f200dc23503f6 0xf54022426389ee 0x1eaa00dc02b0036) (w 0x7f441387f5058e 0xdfc6d3806305be 0x12c406480cf1b76 0x3ee2163c5db0906)) (q (w 0x18c16f81ff03fa 0x12c4067837f1b4e 0x8d400d85dd0906 0x173c8214dd983f6) (w 0x8d40fd82c71bb2 0x410a163c01b0906 0x6c24182c707aa 0x18c77290b8858f)))) (q (q (q (w 0x37661bf85d31b4e 0x109c2b9872b0bb1 0x8d47138dd90702 0x32406781fb2132) (w 0x6c16384e9199a 0x6462988049bb3 0x1b347ba87ab1456 0x42640648dd90b9a)) (q (w 0x7ec1b584e9199a 0xb1e00d8483058e 0x3f626ecc85f1f8d 0x3b745dbcda7176e) (w 0x6c163842b0956 0xb9a00dc23503f6 0xbe460242c7840e 0x37ce40e85ea8957))) (q (q (w 0x3edc2b986a708a5 0x38f686386cb178a 0x43140d785bd0e2d 0x328c7db4ee18d96) (w 0x1b2c5c48ee1178a 0x6bc16d85189713 0x16fa770c6cb0b7a 0x1b2c28c845305b6)) (q (w 0xc7c4c345bf9dc2 0x3b3e767898a9dc3 0x3d9e4fb864513fd 0xc4411a81fb17e9) (w 0xe1403080450b9e 0x1d47f34bf58906 0x3dc27f3c07700f2 0x173c1ea8f1917ea)))))))))) (q (q (q (q (q (q (w 0x3d0a5fac483008a 0x643d588010c82 0x2ecc5c487f710e6 0x1244365823503f6) (w 0x6c02281c70b9e 0x2e26241838500c2 0x1b2c7f385bf217d 0x36622dfd0c70922)) (q (w 0x1fdc01d82990552 0x2e242df8dab104e 0x173c0e38bf50df6 0x124411a801b03f6) (w 0xd5c1888f19008a 0xaa6241838500c2 0x3e143d545bf8bae 0x12441b588270fee))) (q (q (w 0x2fd618a8e3c9713 0x2e226ccd03b12c1 0xc4478c887b17ea 0x71c1ea805f06ae) (w 0xe14030801b008a 0x8d415485bf0906 0x1d47b042a983f6 0x1fdc01d803900f2)) (q (w 0xaa46d58d51104e 0x124436582350036 0x16fa154c4830622 0xaa611a82a911da) (w 0x3eda2dfc5d10089 0x1fde3658bc51eda 0x2e2615481fb2131 0xc54170813b0fed)))) (q (q (q (w 0x124411a81fb2172 0x17c1ab83111e32 0x6c02281c70ba6 0x16fc5c4838500c2) (w 0xaa46a284830552 0xd5e0fe81ae8553 0x165c7db81db001d 0x2e8c3228aac8fef)) (q (w 0x2fd67ba8fb89713 0x1b326a2c2a9046a 0x35166a285930552 0x8d478a83050df5) (w 0x173c7334e3d8552 0x3d8609d82e69ccf 0x18a7b6c31f1311 0x145428b8421026a))) (q (q (w 0xaa47dc82349ee3 0x27bc19589fa9f0b 0xaa40fd905e9fd7 0x411e8188700a077) (w 0x27ec4f3865514b1 0x3e0c472897713de 0xf940fe82df060a 0x6c0fd85151ee2)) (q (w 0x40ec11a8f850552 0xcac4ff4a599a8a 0x4d418a432b93e6 0x256432a895a9a8b) (w 0x238446b800e9f07 0x28fc11382bf0b36 0x145420081fb05be 0x3c540ff85170276))))) (q (q (q (q (w 0x6c52c82350552 0x29667e18cac857f 0x8d40fd8c1b1e29 0x164c85c4c1b8552) (w 0x100403b8a590c02 0x402252cc4212056 0x8d452c859b0fee 0x2966210902b0802)) (q (w 0x89c52c85f70e2d 0x3c5471e813b05b6 0x306c51f85150a2e 0xafc154823503f6) (w 0x3ee47728f708bef 0x17dc154823503f6 0x306e38f892894b3 0xa647c0902d1f8d))) (q (q (w 0x40ac7da86cd0356 0x3dc42108f75060a 0x296417485151f72 0x6c0fd836b0bee) (w 0x6e15f82a9046a 0x6a154cb071311 0xabc502401b9742 0x17de2388b4e857f)) (q (w 0x1c141548ba31d9d 0x281611f822c8553 0x26944ff82ef0655 0x296677b85748657) (w 0x256a5d0c58313e1 0x3b3a62cc8a118b2 0x22844b94e3d842a 0x21ec66a4c5998b2)))) (q (q (q (w 0x3b96068885499ab 0x41ea77bc4e914b1 0x14cc00d4f718e56 0x3ee65058dd29f0b) (w 0x25fa502c2431409 0x130a7e1c9510556 0x25aa261caf50726 0x40264a989bf1e86)) (q (w 0xe1a815c5d3070d 0xe4267502d8ba2 0x3ffc642503b807a 0x1c4c35884529fff) (w 0x118c22946b18ce6 0x16d41c989ae8e27 0x37e44df45b59f2a 0x2d2c4b9505f93de))) (q (q (w 0x1c442b58c20a0ef 0x417e82f89cca107 0x402a855c50f1981 0x402e7f98aa39546) (w 0x27344c181cf1f29 0x30e285fc9551396 0x28140f150c5863a 0x3e146e48b8a940b)) (q (w 0x25da864c01b0856 0x3fcc7ce8feb05f2 0x1da46fc87f29f3b 0x87450282992046) (w 0x3ea47ce8da705be 0x5c28f81fb06d6 0xe1429c8063204a 0x10ac8648dc90622)))))) (q (q (q (q (w 0x40fa502cf850036 0x42ea7cecfbb2016 0x5dc2bd8f9d112a 0x281409f900100fa) (w 0x372464c851f06d6 0x541c383d51e32 0x123c29c83110a3a 0x6c2158f85070a)) (q (w 0x1c8c38a8010912b 0x21ec81346b18d62 0xdac09d90250d62 0xc4428e8dc90a3e) (w 0x2254841853900c6 0x3e141c2848f1932 0x1ac60fd801b0856 0x1c8c7f98aa3200d))) (q (q (w 0x1ac409f81770af6 0x147429c88952106 0x326428f81fb06d6 0xe1c1ea8f190622) (w 0x10ac1c2848f002a 0x40a2358cf850036 0x16c40e4824f04a2 0x28dc8188f791026)) (q (w 0x1a147da887b1f76 0x1a14229801103f2 0x14e409d8063204a 0x147c0fd836b0a3a) (w 0x3c646e483111932 0x1ac48158385091e 0x9467c2801b0856 0x41248188db12065)))) (q (q (q (w 0x42ec0f18fbb053e 0x396c09f807d00f6 0x7ec1b5851d0a72 0x546e483110a3e) (w 0x40ac1c2848f002e 0x3e1400d842b0d62 0x7ec358909904a2 0x17ea128c01b0a6e)) (q (w 0x217214fc4c909be 0x417c7da86e3216a 0x3fcc29c8063204a 0xf542e7848f0992) (w 0xc446e48387070a 0x3264128851f06d6 0xe167c2801b0856 0xdac1c385cf1ec5))) (w 0x396c70f851f0a66 0x123c1ac851d02ae 0x2fdc42b1932 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,139101912670389),(4,140204713058494),(5,1720444882751512638),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1062977619929817285),(14,145138219417609),(18,1638537),(19,21103076649220552562976365720838914052),(20,13209012797537443102790),(21,121510263562434),(22,623996742056120855516371107908),(27,855786745819848858),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,1513254010252525640),(33,1245321),(34,116561655931074),(42,15089778950057228369924),(43,130306960498860),(44,1148520721598955670),(45,16912449657),(49,13691617436),(53,7768472397363775633364575540346884),(54,14942214005766452543494),(55,1657386792527724585),(56,117110606307475),(57,3615976216347537866788),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,927843789497942074),(65,127008023158985),(70,115461338865827),(71,12544348966810664149065),(72,11879694508),(73,208915598581789),(81,127242468005662085500534803),(85,106663500800151),(95,10182836931263069331474),(96,131949918642229),(104,954848893111279762),(105,954862087519248530),(106,954862087519273109),(115,1582161660512826952449269436645382),(116,873787398823288983),(124,819742003801809042),(125,963857191877664914),(126,963870386017198226),(127,534854782361766391465790046344),(144,324044966071572089839918787096436322206920767369691140),(149,118780614642323914401824772),(151,12765570287955625025562),(164,3858156880637391879129872562009310750438457350),(177,1135028614817333420),(183,12617996332616565383199),(186,129660762420795607546544150),(197,1297054836638056472),(201,88521290514584),(206,1342104577746755623),(222,10773132750418941878306),(224,12080996517),(225,11544076450),(226,12080947362),(227,12081004709),(229,1612349146650714147),(233,1612349146650828835),(235,10846928735012546469922),(240,100067236438178),(241,126455515504802),(242,126456052375714),(243,126456052433063),(253,1062977619862528191),(257,1058459173606678686),(266,69827377897575),(281,1085496718383702214),(282,1049459122922602682),(284,1720571878760570927),(296,1062977620600905925),(303,1080978823360118984),(304,16107577518),(305,9187455946386876694674),(315,1338782651207984607975840436764676),(320,1720444884026613839),(329,231452701007907),(335,69823399128561316433150110),(340,115461787800179096280883294),(345,1117005969500782750),(346,12215058553),(351,1491065),(355,1058450378587398298),(357,3187055),(361,6369414459848786694579663816376346),(376,1720444883556851791),(377,927845989125308574),(378,1711436585461309485),(391,138551150198964),(392,14228742341),(402,7822239212209657339963),(403,1720444884227678255),(404,21103076649220553042591711637287256068),(405,76776087758510871333027908),(414,139650796044470),(415,140754468692181),(419,486442641329258546),(422,12175729348854992699467),(426,128451984265228652957433923),(427,8338770589565932830883),(441,1459212463790161989),(444,1148521271623344298),(446,76171182144862936817508547),(448,112163609419970),(449,1035941177416278210),(450,76171477283759817806618811),(451,116561924391109),(455,12618144951404268740681),(460,12027664488512367419458),(461,12027736546106405347394),(462,12027736550504854511682),(473,963883583378350274),(474,1035945575865450695),(475,1035945575462789314),(476,1513271052884099148),(484,138552223965370),(516,8781690634857772048547),(522,1531271707766693965),(544,4605276765550311644441555680910001317462802438),(557,1076469725167837367),(558,13208377722364716834889),(566,8634062628077853696147),(570,14499523693536048365572),(571,1032561981787847661557481783300),(573,1540282755445858323),(585,981902380739748003),(588,1116992771669819455),(593,3449161),(596,1153060608599883932),(597,1711436585461702709),(605,7896048737294461632661),(609,33249408106556520653201430),(618,968391031967572169),(620,66498853138122536416911446),(640,1612350796187099174),(663,230284051237417362433687814148),(681,1720475674110582894),(689,235235811468354868127023104006),(690,311989605208896916046913601542),(711,1896074272699867186),(730,108207494832516212732911654),(735,9187528014428355731650),(736,77077839584549566758051999),(740,8781695141206715383966),(746,136351657132152),(755,1477227412391010374),(763,12618036868861838139465),(764,563010433741979690),(765,5030617008072452206837701742715066),(785,1657393389933281325),(791,139104127639708),(793,1139543212782231733),(794,1153060609002479789),(795,138554573168874),(796,8781708649255744790698),(798,138554371817629),(812,117572721930475793989894150),(834,1144046262788374758),(835,112161730027669),(850,1085498917742411936),(857,131953475846199),(864,3984938119419493163028),(868,237501088940082),(886,1062978719843696751),(889,3800452665383399792690),(899,4685968447312394436646),(901,131953610621040),(905,1085498365973184710),(919,14351864145614343290884),(920,229256563884085),(921,14499438098204019703812),(922,973046563097892129530435387396),(923,14647012050793696116740),(924,12752183319),(925,14942159955973048942596),(926,14794631044877875544068),(927,15089787958356128956422),(928,188574633656412),(929,4685936919366223913033),(930,1531274456545771593),(931,1932095923027591190),(932,3547457),(933,8670992152169519866010),(934,3252489),(935,14315015698961427202052),(936,14499483139698522718212),(937,14610163604140780027908),(938,14794640053176776130566),(939,14942204997467551956996),(940,7637866384454172639403),(941,14351918195407746891782),(942,1582216129875072045039775274549252),(943,14610172612439680614406),(944,119988027662287466500734994),(945,14094825751615399141452),(946,12544168821175697711129),(947,118779101842672837326028818),(948,8634112170970812768340),(949,3219733),(951,495455339551440964),(952,3023205),(953,3219739),(954,312071340344536793053234263152011549192619384494931972),(955,127243058445614023782727747),(960,3219749),(961,3252517),(963,3350821),(965,3252519),(967,3186987),(968,3219755),(971,126034132625999394608021571),(972,233103042428978),(973,231453774987314),(974,235302065684530),(975,1927017100693637863179502787624964),(976,3383611),(977,3416379),(980,9150548900707237093455),(981,106663500726312),(982,1148557009375559900),(983,3383643),(984,3514711),(985,3514715),(986,3416411),(987,229254751731762),(988,1153060609539637461),(989,3318085),(991,3252551),(995,188574767890526),(996,3481929),(997,3514697),(998,3187019),(999,3219787),(1007,128656686538949),(1008,3449173),(1010,3514709),(1012,210015244632123),(1014,3449175),(1016,3219805),(1017,8634112172070324396118),(1018,873787398353469464),(1019,8523323606392395554974),(1020,900826588974825544),(1021,8855473099851636269140),(1024,1053948976305422442),(1025,927840490963058729),(1026,1144020968852832382),(1028,118761685950662),(1029,3984938122718229372978),(1030,13134644792563941941321),(1032,3023207),(1034,197370860912702),(1035,3449189),(1037,3383659),(1038,3416427),(1040,3481963),(1041,33249260510082084213694514),(1043,1116999371088609400),(1044,4259929638372363518329334689455885696635027460),(1049,4612194985665668808784),(1050,1135013769598091388),(1051,1860040527677186103),(1052,873798394140835894),(1053,954869784503271508),(1054,15704465514),(1055,484580037162635844347011856612615077806084),(1056,1071985919098699949),(1057,71032730817084561135534275),(1060,187475122028636),(1061,136904701575369),(1063,16644915306),(1065,136904701550793),(1066,12148031636),(1068,4686036006804363132988),(1069,14295670931),(1074,4685954936513512489010),(1075,76171182144862937689981130),(1080,131949784834088),(1081,8781690634857503539346),(1082,9372081032906099441784),(1083,1477228511432826888),(1084,15168348307),(1085,15705358435),(1086,1080993118420090992),(1088,8043600154838470156311),(1090,1491096),(1092,12215058472),(1094,1071984270166769859),(1096,15772328131),(1100,15772303523),(1102,131957099831405),(1104,195720318378052),(1106,8117553787416043864223),(1108,1720477324451766366),(1110,881484036994646731914408919103),(1112,1603407919570575428),(1113,208915598762044),(1114,13135225823437870047300),(1115,8634067138824441004186),(1117,109411956125732189210689610),(1119,210015244501051),(1121,1612358492768493606),(1123,8892402627248079315142),(1125,8892402629447102578844),(1127,72846562340430663319314588),(1129,589329282504779927391449628818),(1131,1076484567500882083),(1134,1053942376752324662),(1136,8781708649255744790691),(1138,1474681),(1140,1540282755714834454),(1142,16980517051),(1144,126458199302230),(1146,115465033918152339079446559),(1148,32644613074284487991795737),(1150,927840490963058740),(1152,927841590474686518),(1154,4612194975768520573001),(1156,1121517267924459668),(1158,102266796671027),(1160,140754602614943),(1162,140754603040999),(1164,29622077164319030540410921),(1166,136905372655817),(1168,1531274456948449353),(1170,837759151493054619),(1172,1153061708514156719),(1174,113262516822174),(1280,12215287929),(1281,103366308167801),(1283,117110136406169),(1284,7969952822025031950489),(1285,3121509),(1286,3984960641266122113097),(1287,14462598659850004201478),(1288,1582191371073917402547305542893572),(1289,2089303614319446410256819423412228),(1290,127008023134409),(1291,208915598770229),(1292,1720444884026351671),(1293,1058466873409683663),(1294,12433456811741953523718),(1295,3375225),(1296,4464621031426389368905),(1297,12433402761948549922820),(1298,1541626551262151142884897198227460),(1299,1053944575775555645),(1300,1062978719374139562),(1301,127008827916394),(1302,8781708649255677542556),(1303,1139541013624758459),(1304,139103053766828),(1305,1711436585461702748),(1306,3800452668132514504777),(1308,15772475602),(1309,3481957),(1310,954862637811957906),(1311,120960977428627),(1312,140203705983135),(1313,1531305793096949842),(1314,3481959),(1315,72543150109230114912059504),(1316,140204713058511),(1317,140754468577483),(1318,130305752391836),(1319,112712626946228),(1320,16980353196),(1321,140204444623086),(1322,131404995747998),(1323,3121515),(1324,1085495618066645152),(1325,1630371791967707210),(1326,1630365194897940522),(1327,1071985917487964323),(1328,1342104578082299938),(1329,136903627808918),(1330,1769969080590188548),(1331,139103053717676),(1332,17181909145),(1333,17114800281),(1334,195720318345252),(1335,1603335349118509092),(1336,3383655),(1337,136905372795096),(1338,136905372786904),(1339,186923084324869),(1340,4685981958111276711986),(1341,3137879),(1342,108211478892380371997573199),(1343,23891599365),(1344,13208364209366475857993),(1345,3088753),(1346,3088743),(1347,544996034964373574),(1348,3383679),(1349,3137913),(1350,3416405),(1351,2924885),(1352,3984978655114875707442),(1353,16980582616),(1354,1932090974889607188),(1355,14698586266),(1356,14430150806),(1357,68312352435422232300568732),(1358,16712007895),(1359,140754200223957),(1360,3416445),(1362,1040449725517029526),(1363,1153061708514517182),(1364,208915598639163),(1365,186922815889413),(1366,1724940787072729136),(1367,1139515171880214682),(1368,227061969969246),(1369,1720444884227965007),(1370,1860056470931521615),(1371,1603350194404778020),(1372,210015244378174),(1373,3448953),(1374,1040450275608436886),(1375,1153058409979510985),(1376,1720444884228038718),(1377,1044962120432017571),(1378,139104396091548),(1379,3416421),(1380,1540300897656692758),(1381,17181909207),(1382,1720444882482872351),(1383,3137657),(1384,69827109437502),(1385,8892402627248079429833),(1386,140754603008207),(1387,1612358493171146790),(1388,196819494158374),(1389,196819964190790),(1390,1612358493171146822),(1391,3121493),(1392,29621818896386251586568212),(1393,628949711434247930611394707518),(1394,1720444883556876367),(1395,208915598811228),(1396,23892639749),(1397,120411020517526),(1398,11585118262331840045082),(1399,100065961246871),(1400,208915598811195),(1401,13208364209366475923529),(1402,13208364211565834723401),(1403,8707854108522142318788),(1404,196271349284926),(1405,1603418372716699653),(1406,2941285),(1407,16712007833),(1408,3383639),(1409,28413151353713250492006420),(1410,1724930340168548422),(1411,210015244501047),(1412,140204444623083),(1413,3137917),(1414,210564866211932),(1415,186931338715141),(1416,131957302050973),(1417,210015244632119),(1418,544986138151632964),(1419,127005875265686),(1420,972895730905194646),(1421,69827109306430),(1422,3407993),(1423,940872212773613520461909590020),(1424,116556353429509),(1425,544982289659494420),(1426,628949711139081997844359790750),(1427,66527366365234),(1428,13135613054937746448420),(1429,71939646596776409353871518),(1430,1153035867306328217),(1431,1040435979809480854),(1432,3481969),(1433,77380144830941916288123055),(1434,12212041833064035303428),(1435,9298154426878924521628),(1436,1153060609002741948),(1437,120960977641626),(1438,37726237701609613682603340368872850858710633857028),(1439,128658296758419),(1440,3121273),(1441,68727597793372),(1442,3121521),(1443,196271215050844),(1444,563012082405703748),(1445,208915598639157),(1446,208915598762076),(1447,12618036868861838114889),(1448,3984938119419493122068),(1449,1603340847549161545),(1450,39881586526911834102938031823738617940),(1451,12544200349122673680409),(1452,207266331328604),(1453,881489479153317591621227741282),(1454,13208332681418425950249),(1455,195728975896679),(1456,4612194985665668546608),(1457,752167665607172194),(1458,7343049350197241128486661276581930),(1459,1657386792662171689),(1460,12148047893),(1461,12617964804669589348377),(1462,1540340479806816278),(1463,195720653922372),(1464,1603343596931948585),(1465,196819964190758),(1466,544989436686442532),(1467,981901272838471763),(1468,1603350193397932105),(1469,563012083210747952),(1470,139104932995304),(1471,195720251088973),(1472,139104396083420),(1473,140754468692156),(1474,1531274456545771597),(1475,5152311464787040634829064499544190),(1476,4685981960860928294960),(1477,15168397527),(1478,8634031058344133632084),(1479,231454446207012),(1480,8781690634857772146851),(1481,1612358492768493638),(1482,486442641329111076),(1483,1053968770736341154),(1484,66527702040612),(1485,8080624266071344644251),(1486,1531271707766530077),(1487,17181958255),(1488,138554169589859),(1489,1720444884228071518),(1490,14094213283),(1491,1531274456680013892),(1492,1058450378654703779),(1493,846820508001719015980996902967),(1494,1720444883825385566),(1495,314470019238996674107950121033),(1496,1697919189106991177),(1497,140203505017022),(1498,208919893876828),(1499,7527127368819182772372),(1500,4604577453767412153719896683634726),(1501,1544788553761251383),(1502,128658297348243),(1503,227055728476210),(1504,1414164371814653978),(1505,210564866211900),(1506,855787295844130979),(1507,4686036004055584309303),(1508,1071986469458731210),(1509,1724929240522702916),(1510,3449191),(1511,3137895),(1512,13208364209366475661353),(1513,136904768676041),(1514,195728975347780),(1515,544986138151632969),(1516,572015983461122086),(1517,1053958868621434964),(1518,69827109437534),(1519,140754200223897),(1520,8818602137952919707802),(1521,1603340847884443689),(1522,128658297208979),(1523,1058450378654703791),(1524,959370086870974611),(1525,1612350796187099206),(1526,209465488818270),(1527,210564866080828),(1528,7969952806079697199240),(1529,120410617757789),(1530,70730683834130189172383931),(1531,3137905),(1532,1724940787072729168),(1533,3121511),(1534,30830375736082308503060484),(1535,68727597834332),(1536,9445818464106941358256),(1537,140754200363221),(1538,1711436585461702716),(1539,1540314091997552722),(1540,4685981949314378358857),(1541,17181909205),(1542,1878060424416108612),(1543,1715918192775864340),(1544,107603770026730503929839684),(1545,38387564200847579160395849),(1546,1612349146651091017),(1547,1540300897656692806),(1548,1067481766225600674),(1549,1148554810351902895),(1550,132507057873052),(1551,8043735249083731468372),(1552,120411020517574),(1553,8781708645408662216902),(1554,1062978720179642575),(1555,1607847196761096233),(1556,8781713157805590667471),(1557,4685981961960506769449),(1558,8781690634858913194150),(1559,1135019818724262044),(1560,4685914397519326462002),(1561,1878054926186668085),(1562,1148549310846885972),(1563,140754200109209),(1564,1144016572148334655),(1565,15121510078609214046209153087049875460),(1566,140754200207513),(1567,140754200436967),(1568,70126220951341722899071142),(1569,12212086874558538317828),(1570,1657386792661942313),(1571,13208440772759499759657),(1572,118210252169369),(1573,972895731106373785),(1574,569483248557709473859642834972),(1575,14351949740946371952644),(1576,3137851),(1577,572019282264227881),(1578,1531273906789957709),(1579,12175328524639866028107),(1580,1603410122284826692),(1581,12101424440460393652249),(1582,113261375971486),(1583,1896069325031907378),(1584,1540282755446382614),(1585,1603340846676647972),(1586,136355146301539),(1587,1531270608053674004),(1588,1144031967324389459),(1589,8781708649256550088871),(1590,1477227411921223688),(1591,9372026982009962094644),(1592,8855473082259450224692),(1593,4685936913318104653894),(1594,1540292101295194191),(1595,197368914526258),(1596,1121514518809600153),(1597,1121516718168400025),(1598,12433447803443052937220),(1599,1540282755445907475),(1600,9150639029325103300719),(1601,196271215050812),(1602,9150512897751291936888),(1603,927837191354335272),(1604,208915598368813),(1605,1603350193733214249),(1606,104465886994595),(1607,8781690634857772146863),(1608,193132549993065123368197554182),(1609,12101392913613734617113),(1610,12765570287405265166362),(1611,15168397459),(1612,128106796474565),(1613,94902964501753398823133203),(1614,136904701452441),(1615,1540282755446382662),(1616,2810185),(1617,140203236384958),(1618,990910129817403588),(1619,106663500767381),(1620,990910129817329860),(1621,1531274456948449348),(1622,13624737989),(1623,72544220132995625156960456),(1624,8744810636617775857818),(1625,1878059875398467634),(1626,1720444884228071486),(1627,188022327492615),(1628,120960709206164),(1629,1603343596932210761),(1630,202317723713553),(1631,1697919189308506192),(1632,104466155413658),(1633,231454378967090),(1634,572019282264440900),(1635,139646432878629),(1636,117661368910023),(1637,1724940786870951977),(1638,120411020501140),(1639,99135717629538678218235929),(1640,1067457028019355804),(1641,116554071695400),(1642,1896144101419352132),(1643,16711122997),(1644,187473309876274),(1645,14056698240332883968026),(1646,14056842373115293614154),(1647,1342130966160039973),(1648,209464213651524),(1649,2292105426830165765949484571869188),(1650,2089303612203088261587729672962052),(1651,31133455808773400576704534),(1652,117110606307481),(1653,1153061703145193624),(1654,209463542431794),(1655,1724175665335251888982071854546948),(1656,1720444882751512631),(1657,29621892683360896285032473),(1658,1121524415085543584),(1659,1121524415085543457),(1660,13135613063733839470612),(1661,1751954682080706564),(1662,15385147558010427162674),(1663,8892389116449197318345),(1664,8781713157805590405295),(1665,68727597793340),(1666,208915598770235),(1667,17114833134),(1668,1531274456948449300),(1669,66527030820914),(1670,103366957998188231062380569),(1671,68727597662268),(1672,12175256455500821782597),(1673,12175351037690066329669),(1674,1711436585125978189),(1675,990912328840544404),(1676,1711436585125912645),(1677,7748194932568920649095976520384518),(1678,17114734830),(1679,1148547110146531482),(1680,1144045709810909342),(1681,8707921675162345595042),(1682,13208364209366475989071),(1683,1058450378587496602),(1684,1148521271623278762),(1685,1531292598890307604),(1686,1711436583985127484),(1687,1139513522209980564),(1688,101561870416186148748034056),(1689,11584825526704914251795),(1690,4612194985665668489257),(1691,126456656355490),(1692,140203705983159),(1693,120410953146521),(1694,140203907686590),(1695,140203504820414),(1696,1540278907021344790),(1697,968389381894627481),(1698,76170407160909068781322395),(1699,16712081640),(1700,8892393622247847977167),(1701,17114800344),(1702,17114800341),(1703,1720444883825385534),(1704,1062978719843958959),(1705,1720444883556819023),(1706,1148536114761744543),(1707,1711436583984922653),(1708,1878054926388109348),(1709,12617982821817884336153),(1710,69521167673662057521627286),(1711,140754200436937),(1712,14093884491596361850967),(1713,117658147291287),(1714,25502392365),(1715,1062978720179380399),(1716,118210252169375),(1717,9408713264989821378611),(1718,140204713017564),(1719,188186834760201105790816354310),(1720,1720444884026581023),(1721,7158066364011812626543),(1722,1148547113099509926),(1723,8154442768665032343698),(1724,129208120205527),(1725,102266259726501),(1726,851282594758877330),(1727,981897982089142466),(1728,66527634800690),(1729,1720444884026613847),(1730,130305551278274),(1731,995399983804268701),(1732,954879131627323544),(1733,963870936712544402),(1734,927837191354384408),(1735,8043739782374401204373),(1736,23891640325),(1737,1153054010523689161),(1738,9445872506752915439797),(1739,127008828481737),(1740,138550545711141),(1741,1121517267924459716),(1742,3137883),(1743,7870515798429806254981881165643780),(1744,140203504681135),(1745,2555858464789129534723152861593606),(1746,130305819582628),(1747,112162871140533),(1748,112162736873636),(1749,1062978718233223331),(1750,954870333856481429),(1751,126456119443606),(1753,1630365194897940554),(1754,1139515171880214698),(1755,837769594638147638),(1756,1711436585126027341),(1757,8117540287063797440665),(1758,1860056472676450383),(1759,1616846147799179319),(1760,130307363242181),(1761,196271215050805),(1762,124808261599429),(1763,990912328102273171),(1765,33249260510085932840034377),(1766,1896075923175522374),(1767,1711436585126027349),(1768,14020088508102268903509),(1769,195721459228708),(1770,986391685037899923),(1771,139104396075228),(1772,1909658199104921660),(1773,126459072405654),(1774,1035952722691031239),(1775,954862637811957911),(1776,66528037658660),(1777,927840490963058809),(1778,129207382008003),(1779,15168397525),(1780,1720444884228071483),(1781,1657386792527847503),(1782,210015244574767),(1783,12618144951404268347417),(1784,15168397507),(1785,15385080012813586153514),(1786,140200283398294),(1787,63145348102836858871132214381618356306),(1788,544986138285875268),(1789,12618144960200965808201),(1790,1153060609002922204),(1791,126457461932231),(1792,4685981960860928032809),(1793,572017632728244265),(1794,117269973957713831009583108),(1795,11544092837),(1796,12617949221),(1797,12147204133),(1798,1711563583618261099),(1799,210015244501023),(1800,4686036005154961473596),(1801,207265190436932),(1802,90717830348898),(1803,90717830389867),(1804,188572821504050),(1805,195720317820963),(1806,954862638013374616),(1807,120410953269398),(1808,103912238424172),(1809,8781713157805590405283),(1810,103366241058837),(1811,1139540462862295221),(1812,11544125605),(1813,4612194975768654815305),(1814,1017933376916193443),(1815,8486457137644858278040),(1816,118209782268057),(1817,140200283398310),(1818,1878051627987542084),(1819,8781690634858308944030),(1820,1035941175671111782),(1821,15435874357),(1822,76775644802409292737863743),(1823,9408915955558946545750),(1824,972895731106373791),(1825,131405465313438),(1826,8560329705972787765414),(1827,8855509136350269907053),(1828,1135020367473262716),(1829,8855513644349823500479),(1830,1153061708111470767),(1831,140754603040975),(1832,1135011022027194517),(1833,195720318345284),(1834,113261375897751),(1835,881485852006824780469298503732),(1836,140754602746007),(1837,102265051635863),(1838,1080966173539803194),(1839,8080619771269689360530),(1840,1490997),(1841,4612172461069388365874),(1842,1053963822665654466),(1843,74962293209729257149620421),(1844,3984960641266256355401),(1845,4058770141606545268804),(1846,4058770141606545367113),(1847,13208440772759500021833),(1848,229256563884091),(1849,572025878461775931),(1850,572025879401316411),(1851,10994736877532027912235),(1852,1630414673927848043),(1853,4686036005155968368732),(1854,4058770141606411051078),(1855,136903627784390),(1856,1896066026765459524),(1857,210564866211899),(1858,572025879535648827),(1859,11879694507),(1860,8855247873140889280564),(1861,15680295474736330006576),(1862,9445818464106940571729),(1863,7748492785908349829267),(1864,1715922041402204228),(1865,196823789453415),(1866,140754603090127),(1867,9408767324130752495668),(1868,1860056471199998014),(1869,8634112153374935605300),(1870,1153061706769293465),(1871,8080592741425252483229),(1872,837768495126519860),(1873,8855491096657825472564),(1874,88521290481813),(1875,140203236245679),(1876,968378385771577491),(1877,1153060608600146101),(1878,9445872505652464279733),(1879,860289794953273506),(1880,70428046546350011233812638),(1881,71335294344902343740719266),(1882,8080633286467893411994),(1883,100617462005907),(1884,14832804012),(1885,140200350539951),(1886,65289927178883674611581077),(1887,121508518387863),(1888,986406529451737274),(1889,8818530073762952954042),(1890,9335124487216131555484),(1891,1067456477927940244),(1892,130304276013204),(1893,1135028614817333413),(1894,9298154425777734983833),(1895,1144046258962169919),(1896,1067477920552427668),(1897,8818471513222290849942),(1898,9445872488607349317780),(1899,77077064749239777877254327),(1900,959366237238042777),(1901,968391031027835033),(1902,121510733455532),(1903,115461787854213491823665214),(1904,1035927978377003071),(1905,1607854893543809086),(1906,7822234727856316022930),(1907,14362288214),(1908,117112149319766),(1909,117659824758870),(1910,990910679572709445),(1911,594283158614169680468738654371),(1912,963870384338944063),(1913,145655974592827369775372087065332959723524),(1914,139101912670395),(1915,9187564044325423325344),(1916,140204713017557),(1917,563016481458970683),(1918,7969930299079227113624),(1919,1153060609002799285),(1920,1053959968133062742),(1921,8855473100951147896918),(1922,140203236188335),(1923,128653061988458),(1924,17114833086),(1925,1139539911093215405),(1926,136903627808966),(1927,1153058409912516761),(1928,932350138709885086),(1929,8781708641010212880551),(1930,8670960626972128403628),(1931,8670960626972329730220),(1932,128107333427397),(1933,104576695492558151838416922),(1934,103366241001625),(1935,1541591888941272553707278082113540),(1936,140200014897318),(1937,11074289821),(1938,7822234727856047562898),(1939,72543666717160965317828757),(1940,71939609631219670968418454),(1941,963883581633183830),(1942,77077544364569200577241246),(1943,4612194985665668546601),(1944,9445818464106941382830),(1945,1076489519061254295),(1946,118210789040275),(1947,4169459615447818510372),(1948,1144027566728003710),(1949,9445818463005819003055),(1950,69823399079017871704514710),(1951,1040449724778561682),(1952,1148531167764930743),(1953,508967238213476393),(1954,140203705950367),(1955,1860040527677186067),(1956,119988322832710093093519364),(1957,1153054009248186521),(1958,12544767872495180750916),(1959,1085498917607686295),(1960,13208350698567593484329),(1961,2974055),(1962,255045269985485213823152980018),(1963,9298194960917522522197),(1964,508965587268436018),(1965,102815747006615),(1966,596759038692808011505621967018),(1967,8781708649257825312970),(1968,986392784549527711),(1969,74962256307222364193259588),(1970,8855473093253559672903),(1971,9372081028500267327595),(1972,1148531167496462499),(1973,1139540462862434491),(1974,1053942376886517823),(1975,66527634685988),(1976,75264524592566522634387615),(1977,9298212981914779746415),(1978,15503868067),(1979,1049456924771819717),(1981,76775645036653097337471014),(1982,139650057355385),(1983,139650192015486),(1984,138550680387708),(1985,1053968765165625384),(1987,13135135749249923260484),(1988,1148550410896343248),(1989,15533212478832164970564),(1990,230905965428798),(1991,963886880972759098),(1992,1053968770869780564),(1993,1080981572541087827),(1994,1612349146919657510),(1995,65289816489409283917758600),(1996,886437612311621326649788104756),(1997,102265185853589),(1999,71335294317890092899229883),(2000,8855274894738653503546),(2001,139651869827258),(2002,1148531167496429731),(2003,990912328102305951),(2004,17047683198),(2005,139650191573113),(2006,76776087785534671073788030),(2007,16644472952),(2008,1062978719843868847),(2009,17046683769),(2010,138554573144173),(2011,68311909709049317496742046),(2012,209465354575908),(2013,9372081025201866506308),(2014,14131286924439724204092),(2015,623994323983120708371173310585),(2016,138550679928953),(2017,13423263816),(2018,196271215050811),(2019,1711499815500619836),(2020,120410684645538),(2021,233104854581307),(2022,9372026982006338330733),(2023,13135225826743652696132),(2024,120410684907682),(2025,990912328437940386),(2026,4685954936513042653246),(2027,5152356033651507408390972999974980),(2028,918837140468826260),(2029,13208377722364716572713),(2030,7822243745501602414744),(2031,812159396418123070328561025092),(2032,138550545711145),(2033,16912908412),(2034,8855473085557985108026),(2035,628946084140266739667064602770),(2036,9187446938089251324059),(2038,628946084140262229470769823865),(2039,1616862092395864126),(2040,8670965130570749173946),(2042,3984938117769286082615),(2043,8707723493685574607012),(2044,76171477301774759427276868),(2045,1035896640953155643),(2046,66527702114372),(2047,614088989246838343731401171012),(2049,1058461374173405330),(2050,7748506314299954946196),(2052,8634031088580703404116),(2053,623996741096809094489383338052),(2054,140754602680495),(2055,886441239310459122617369034876),(2056,115461787773155301506318398),(2057,114856808354486429422420020),(2058,1135024768069632083),(2059,121510733381804),(2060,8855491097757337100342),(2061,113262516879511),(2062,5152326321881675633144492010619050),(2063,42207857228854686786719678552132247725),(2064,77380661281220939132428446),(2066,8707921672961711890605),(2070,9187528014428355788997),(2071,1878054926186668087),(2072,1080992568865448047),(2073,1711496513744511068),(2074,138555109589116),(2075,7600896323567142273179),(2076,1139532216458059970),(2077,972895730032459922),(2078,1053944575909773375),(2080,1135009369202589759),(2081,986403780538441922),(2082,120410953392278),(2083,14094393464882962882654),(2085,9297996782744386895935),(2086,7600932361161931997330),(2087,8670938104025115451543),(2088,197370860912699),(2089,510086308730547715104307994665),(2090,8781713157804248031390),(2091,837769594772381754),(2092,131407344656581),(2093,3984938120519206076466),(2094,8855256880340144021558),(2096,9372026984762097385631),(2097,589330793994095836804391616658),(2098,1116992771199557683),(2099,544982289659494429),(2100,16644489336),(2101,8818561601159636050084),(2102,855784546259722390),(2103,846820507485345285507434299446),(2104,108202661326189092441350185),(2105,846834406221133245058214199317),(2106,6937178365188342412731275467743314),(2107,14020579437296499900508),(2108,542281515644913593256714158230),(2109,9445723878067795476639),(2110,1711436585461702715),(2111,114857324944418279247003774),(2112,1035930177400258623),(2113,9408834893520473473214),(2114,1080966177230938224),(2115,13577366650333441122352),(2116,990909030104211609),(2117,900822188578897983),(2118,120960977658058),(2119,14020606488585171869788),(2120,102266662002749),(2121,1711470125062791260),(2122,1720444884228038715),(2123,572025879535517755),(2124,17114800318),(2125,563012083210747945),(2126,116560312827945),(2127,14228553812),(2128,14094344340),(2129,15436513382),(2130,139650191573033),(2131,17047142526),(2132,12215287860),(2133,8154447284909244899501),(2134,139650057355305),(2135,17047126142),(2136,990912328639250629),(2137,127006345191599),(2139,9298240003516234981500),(2140,76776087785532469634416786),(2142,42207857228854686786719669206484738194),(2143,108207494967681381460459606),(2144,8855256880339204530230),(2145,76776087785534671073296444),(2146,1144016572147818555),(2147,990912328102273183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476098,get4 s2476098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1c1ea872d0af5 0x17ec73385331e32 0x14740ab813f02ee 0x8d400a848f06b2) (w 0x94400d842b070a 0x147211ac01b0a6e 0xe1624780110276 0x147409d8fff1c91)) (q (w 0x11b41c2802b0906 0x3fe2015c42b06d6 0x3b04299836b2016 0x3a9c00d851f0056) (w 0x416434085bb1a7a 0x94411a8bb30e2e 0x3ddc7b1402b83f6 0x14f481c8387091e))) (q (q (w 0x8d45d98d3d0056 0x10ac28f81fb06d6 0x40b2015c2510036 0xac00d842b0a66) (w 0x2e4c4f7401b84a2 0xeac1c2402b93ce 0x4f40fe81f9007a 0xc520fdc4890a3a)) (q (w 0x1cdc3c94235844e 0xf561fe80108757 0x12b21fec3fd00f1 0x39546ae45fb8a66) (w 0x37fc26846b18022 0x225629a90168e2b 0x3402502cfb117cd 0x346424a378cd6)))) (q (q (q (w 0x15e41ec85769547 0x22525f3c89507b3 0x340609e8a3f1982 0x357628f83e50a29) (w 0x145409a83f700c5 0x17a26d8c48f0a2e 0x2c343814dc99aba 0x93c09d800e9ccf)) (q (w 0xcb40074f7785ce 0xe4c4e94f79865e 0xff47e94f85936a 0x25a4838894a87fb) (w 0x12644fe4f9d84ca 0x3f4e81887028933 0x1c04767864b1dc1 0x17d41724feb8e0a))) (q (q (w 0x14cc84445f58a32 0x104c1dc4ff38906 0x348a1dcc3c10786 0x7b43764ff98352) (w 0x1e9443582cd0e06 0x1cfc3ed83b88ddb 0x13441e684ca8773 0x3fe40ec901c879b)) (q (w 0x2f345c94ff99a46 0x3ffe6f584431062 0x16ba504c4831411 0x3ac01c458b8b16) (w 0x401e2778a08a003 0x1d3a797c2ef1e5d 0x21b2805c52d0a56 0x1f445b50179042))))) (q (q (q (q (w 0x408e3f48994a03b 0x409e4cd86551339 0x40a616182c5125d 0x40ae4fb8e85133d) (w 0x40b64f288c313d9 0x1fa412d8e8b10d9 0x3d41d0803c9d17 0x147c73c8514a073)) (q (w 0x42c2574e79969a 0x54400d819307ba 0x364c52c86ad02ee 0x2a5c23584e70a66) (w 0x2a8473c503f8906 0x6e46e94e79903a 0x416644a8572a093 0x67282fc5331b25))) (q (q (w 0xfb42f485ef0c2a 0x64a1f6c7670002 0x1d9e0bb85ef82a2 0xfb63e7879107d9) (w 0x41c65638aa11c19 0x85c20c814f0f3d 0x22cc5c982391a9e 0x2a246e988b1169a)) (q (w 0x21145638aa1148a 0x25843688847109a 0x253a3cfc8f710fe 0x211454487e911da) (w 0x1e7e3cf86d10caa 0x10f4621cc431a21 0x296c20c8217029e 0x39ec6e988b11166)))) (q (q (q (w 0x2074550886b102e 0x2f7285ac70110d2 0x1e7e32a82c30f3e 0x3bfa21fc43f1a21) (w 0x25625eec5370e52 0x1e7e3cf90bb8586 0x43261bb86250b45 0x432e2968b9d0dcd)) (q (w 0x43362b08a0f0ea2 0x38a2013c093004d 0x433e1428e29843a 0x434e18b90d19b6a) (w 0x2f561b58bd504a1 0x17ee24184e70bf5 0x375a3cfc79f109d 0x43342b1484f8a6e))) (q (q (w 0x2dcc2d780330886 0x2a8454686ff02e6 0x2134522823914fe 0x2b1c86488451512) (w 0x16ca221c581108e 0x394a53fc0350066 0x2a8456386251a32 0xfec29a84309a33)) (q (w 0x7fc0314dd78c56 0x107620e85a2a1ab 0x7360e6865f16e5 0xe8407a90552075) (w 0x122461084cb074a 0x210e2cc8842a1af 0x435c31686ad20b1 0x136c57580f71e9e)))))) (q (q (q (q (q (w 0x43344aa4f4f88d6 0x25342218f4f1572 0x21fc27e82af1aca 0x2a8454688f7117a) (w 0x291411c88471a32 0x1b444228a89109a 0x176c161896112a6 0x43243a844438f3e)) (q (w 0x18ac00d8dd6a0b3 0x213c22190baa19b 0x346401344438f3e 0x4d486a50d79542) (w 0x43666d382e105be 0x359411c90d70e09 0x2ad45508a451512 0x211c426884508e2))) (q (q (w 0x24bc69d86d112aa 0x21fc15782c5129a 0x25844a988f7117a 0x1bea11cc4430586) (w 0x10dc2d74443800e 0x321e0068c86a1af 0x8e63cf884f0471 0x42ea233c4672199)) (q (w 0x31401e42398472 0x40fc0c99055095e 0x1a9c0a881770036 0x296450d8de50d5a) (w 0x139c2998a971b26 0x9d467246a78906 0x6c2fd85da909f 0x5646664a598472)))) (q (q (q (w 0x307476e84e70afa 0x296431686ad0d5e 0x8e62ed879f0472 0x36aa3cfcedd1e2d) (w 0x375417288270a22 0x296644a81ff1452 0x28dc172813b1909 0x209c200859b040e)) (q (w 0x296451f8de51f3e 0x1dda413cda721b2 0xfc43998ce506de 0x2efc3e7827504e6) (w 0x27442b08471141e 0x4324155898d1e9e 0x215c223865f102e 0x13f4373909710ba))) (q (q (w 0x160449188e7114e 0x111e4d082ef0bbe 0x5b41688e77059d 0x1d5c3a88795141e) (w 0x296656387a31916 0x282e6458a0b1ac9 0xaac4e88f4f1319 0x1c0c32f8a0f0ac2)) (q (w 0xc7449188e71572 0x29647a787a8990b 0x2f3415581cd131a 0x1d44642886b10d2) (w 0xbbc223852d0a56 0x229c41389a1063a 0x282c2ef892311ce 0x119e23389fb1386))))) (q (q (q (q (w 0x1ea623590cd104d 0x209e197832d1545 0x1cdc1b783950eed 0x11c43db827504e6) (w 0x19742d747778b02 0x27443bb83f1087a 0xaac3e9898d1e9e 0x14b45e680550ea6)) (q (w 0x39cc312886b10d2 0x1ea44d08e75117e 0x229c27e8a0b08ce 0x16044af892311ce) (w 0x176c4e185df13f6 0x16ba233c23913ce 0x119a3bbc65d072e 0x119e00d85db0bf6))) (q (q (w 0x3eba013c321004d 0x166c47047a98472 0x119e23387a891c3 0x308440983890055) (w 0x195424484db1cf2 0x283a3d4c9e713de 0x230c7a881cb07da 0x21a45e6879b103a)) (q (w 0x2b8c6a7837710d6 0x19542c0892311ce 0x41621f6c9e713de 0x17e440f82fd102e) (w 0x204a571c6110bd6 0x7d40e581a11966 0xc84507879115c6 0x157c2b0847107da)))) (q (q (q (w 0x160449188e7114e 0x195470189fb1416 0x27420d0c9e713de 0x13f416481a10f52) (w 0x370c5f141a193f6 0x195474289a10342 0x27ec4f7861113ce 0x6864e1895f0bb6)) (q (w 0x42d43808bcf0055 0x27bc32a8923114e 0xe2481f43ed93ce 0x195473c88130056) (w 0x68424189ef13ce 0x27ec233802b87da 0x119e11c85db09fa 0x257c15b8bdd12ed))) (q (q (w 0x119e11c84670f53 0x22545f3815b0be9 0x18b460e85db026a 0x13f401584670d5a) (w 0xae11c89fb0bb6 0x14ac54487511909 0x282c682844710ae 0x270c4d08923114e)) (q (w 0x50c4af86a713f6 0x279c2ed8c1d1cea 0x26844fd84670c12 0x682015c2390056) (w 0x27ec01583ed20be 0x1ab411c85db09fa 0x8e43d4402b88ce 0x1c37c402b8056))))))) (q (q (q (q (q (q (w 0x8e62348dd68343 0x40921f6c2bb12d5 0x3a4a223c6cb0a1a 0x3a7c03144678c82) (w 0x352451b83848bb7 0x1812353c5990806 0x32356c5db07f6 0x36aa3d4cd011d1e)) (q (w 0x56c2bc4a3787f6 0x4d444a85f515c7 0x166420188408beb 0x2f9e0c884fa97bb) (w 0x101a642c1b11c49 0xaec4b94d4980f2 0x18ac00d82389b27 0x375e13f849e8473))) (q (q (w 0x1116222843b0bcd 0xf0a712c2bb12d1 0x22c042890f0726 0x14cc2418ca4810b) (w 0xf0e299908d195a 0x342652c19d16c9 0x11c44c04e8f8026 0x2b140aa8b3a9d27)) (q (w 0x2ce629e8b390dea 0x2e6e28a8b9b0a31 0x27442f48f5315e9 0x160428a83c307ca) (w 0x26cc299848313ce 0x3a7e1338bbe8787 0x2b1278bc24505c1 0x2522571c6af15c6)))) (q (q (q (w 0x6943564f4f858a 0x28da7cfc1c3034e 0x3d1c397503f8c56 0x41663a78f47989e) (w 0x36ea128cec904a1 0xac7d450b589de 0x273c10a89d28057 0x270410a89c4a19b)) (q (w 0x43767048b98a1b7 0x5660ac815b050d 0x42564fb90951345 0x25d2015c02b0bad) (w 0xaec4b850df8576 0x1543fe8530a1c3 0x401c1288edc8ffb 0x94624190b5019a))) (q (q (w 0x1d4c0cd87830379 0x24c3db82fb200f 0x3b72871caa10dca 0x21043cf4ec99d92) (w 0x3b76157898a8f3f 0x250a872c2af1311 0x3ab475550e7858a 0xa1c065862e9d5b)) (q (w 0x182486e50e98df6 0xbac13386eca1bb 0x18bc37d42eb863a 0x1fa4589897c8ddb) (w 0x43b609e8078a1d7 0x15062a08ef50ded 0x1be2877c1ff1ba9 0x150e3178543145e))))) (q (q (q (q (w 0xa1255dcabb103d 0x385e4f989f91c2e 0xac878c6671a39 0x3b60768038a1e7) (w 0x3da4008800d1075 0x123c42150f5866a 0x43de391802a9087 0x1b2c09e874b1ba9)) (q (w 0x43e6333870c8e97 0x345a6fec5371bf9 0x238403b50fb9f36 0xf3438a50fd8666) (w 0x3e6c0bf8d3c8e2b 0x147287fcb3b1a2e 0x1c560c0817f0e2a 0x19d4880c3391c91))) (q (q (w 0x1c3a881c70d1a7a 0x43fa387c675066e 0x14cc82f8515195a 0x43fe01590f70906) (w 0x3a5433a84db0d61 0x1c4438687152042 0x2bb404051058912 0x19d418b817f11fa)) (q (w 0x46c74a870d1a7a 0x3e946b54aed8f46 0x3a5469e890d1d2e 0x11bc2478491177e) (w 0x147c4228aed0a2e 0x2bb64238aa12066 0x15e40068be7027d 0x1aa433a817f1f12)))) (q (q (q (w 0x147c74a870d1a7a 0x1b444238aa12066 0x43cc87b90ff220a 0x4341434be78056) (w 0xf247c4857909f6 0x1c3474a84070d52 0x2f9c28b8519091e 0x21ec819851f15da)) (q (w 0x1b444238aa121e6 0x43fc01590f7220a 0x13ee5cf8c14821b 0x4344f489b513a6) (w 0x4414368884d148a 0x22da086c02b21ee 0x3a54675805f02a2 0x11ac1ec8f8909ea))) (q (q (w 0x2f9e5a0903295db 0x40d46b5ce952205 0x434576851f17ce 0x43687b90f30056) (w 0x2bb638686a10f59 0x26f44dc8c15134d 0x43429b8aec97cf 0x17b2086c02b21ee)) (q (w 0x7b43e685eb1a26 0x53c10b82df0e9e 0x374c011841905d2 0x2d3445888b30c22) (w 0xcd474a82b29a27 0xac69e83330662 0x438a086c10d21ee 0x85c0a7852f092e)))))) (q (q (q (q (q (w 0x21448342b38832 0xcdc5514e97922e 0xcdc74a8aa2a067 0x2e7c1e150358672) (w 0x417c87c89ef0c22 0xac391810d13f6 0x22cc87c89ee8787 0x2634136879b10ba)) (q (w 0x11c469e82ef206a 0x44144e883c31386 0x279c2c0802b0e46 0xf0e08689fb1342) (w 0x2bb451886350ba9 0xf0c015871b206a 0xf0e0158d3d021a 0x3a522eac4010f3d))) (q (q (w 0xccc19a8aa321ee 0x436086802b0786 0x344a1e1cdcd10b9 0x1e7e5638aa1103a) (w 0xae015810d1a79 0x3e6a086d0fb1675 0x2bb659d8d1702fe 0xcea5cfc4230a39)) (q (w 0x1aa433a857902f6 0x37360bb8f9a9a27 0x14cc54b8d170af2 0x5dc0a890369a2f) (w 0xcd46808074a06f 0x17c2178b9aa1c7 0x43de7cd84aea1e7 0x274c4c78471106d)))) (q (q (q (w 0x267a41bc9a3138a 0x289c2f486431a0a 0x43ee550881d0dca 0x1b8a758ceb10219) (w 0x5fc38b50ff9cba 0x3ed428f8b42a207 0x3d7e1fd8f5ea20f 0x44267c9902f1315)) (q (w 0x1b8c37382ef1cb9 0x44364238aa12217 0x443e0bd8181022d 0x4446516821f0625) (w 0xbcc889c0ef0535 0x4456157890085e7 0x186c88bcb411a09 0x443688686d0a233))) (q (q (w 0x2d0a88dc40110cd 0x934880511d9f6a 0x5445cd51018e22 0x37266e486e2a23f) (w 0x2102890c8371089 0x162445d51238802 0x44961d28c209177 0x3b0a893c3e51175)) (q (w 0x19f46144ec388a2 0x44a62b58aea9853 0x1a2207cc4df01f1 0x1e2895c07d00f6) (w 0xda6228844f06d2 0x101a344c44f0d11 0x16044b8512d8792 0x106620c841ca25f))))) (q (q (q (q (w 0x1c5a20ec5f11ad9 0x1f47885131866e 0x44ce6f0899e9e23 0x14542278e4b0e21) (w 0x44de2278518a26b 0x341c29b871d2269 0x35f489b8e4aa26b 0x44d42488b830e22)) (q (w 0x1c7429b8d072256 0x262c155895ca26b 0x44e62278406a26f 0x44ee4cf8b67129d) (w 0x44f612b864f16f5 0x1c5a62fcc5f13a1 0x336a819cf452066 0x9b41778d050632))) (q (q (w 0x14347af88668633 0x206c416450d8d96 0xae01585d699b7 0xbbc5b38b450dd1) (w 0x145475f851c8dd3 0x3afe8469129168b 0x2d727afcec31c95 0x416a894c26d18ee)) (q (w 0x261c308837504da 0x416e4de89cb135a 0x345a89fc14d0ff9 0x1c4268bc70d0d52) (w 0x283a7afc70d1ebe 0xe5c0ea8a130242 0xdbc2d785b103a6 0x1b241a38a4506ee)))) (q (q (q (w 0x9b42c084710f32 0xe4c3088e7c83a7 0x1fe4400883b0d93 0x260415589529427) (w 0x29145798fc2a283 0x11c48a051438f32 0x30344095143a286 0x26e485f8e3f06ea)) (q (w 0x38fe32089a913a6 0x266c4f1905b13d1 0x2374736505b90f6 0x4504136898f12fe) (w 0x253c155897ca28b 0x416c8a19145228f 0x174c689851f1c7e 0x344e320871f10f6))) (q (q (w 0x38e4795800d1425 0x35ac19c8fa51e82 0x441438885d31a26 0x1c3433a86411d2a) (w 0x6c68b802b0e3e 0xac38f870d0d42 0x2584155898e9427 0x295e52b8d049a27)) (q (w 0x17c29a83f31735 0x19544e34b9b80fa 0x19544db4d17937e 0x3a6c4bd4d6b935e) (w 0x40441ba88b49c7f 0x2914563886d0e06 0x3a6e43d8af31026 0x40464ea86551399)))))))) (q (q (q (q (q (q (q (w 0xe4c4ad91291311 0x35ac813865508e2 0x205457950279a2e 0x11c46df8c46a0b7) (w 0x26bc4d3899312fe 0x409c82d8c4792a2 0x36fe25c887b170e 0x2bac2648dff1689)) (q (w 0x441626e905b8912 0x2652894d13f093d 0x2b1c4568375064a 0x311c8258af31026) (w 0x21ec6df8b87204e 0x3bdc6e684b0864b 0x120c2998a9709d2 0x42fc57e88b0915b))) (q (q (w 0x27344dc901106ea 0x3e1a5c3c9a913a6 0xc945c34c4786ea 0x19545388028864b) (w 0x1844458876f100e 0x256c15589888053 0x2e1c1ba8028970f 0x36fe3088e848053)) (q (w 0x26bc4db89931ad6 0x450468980291b9b 0xc942448e7f0712 0xa60158a130ba6) (w 0x26fc4e38d171b7d 0xcaa192c9c5132a 0x201c53883931726 0x3a12195c3751162)))) (q (q (q (w 0xcac4ea89972022 0xadc71f432b8c22 0x6c46ac87c49163 0x1b6427b8e2f1fbe) (w 0x273481e8e9b1162 0xdd419589f312b6 0xcae6e6832510f6 0x22c65469129174d)) (q (w 0x16bc30986151026 0xe4c7b983750ede 0x22ac49389b508e2 0xcac4e989ff13e2) (w 0xa4882887b064a 0xac50985d309fa 0x27a41ba8ffa8053 0x266c4f189bd135a))) (q (q (w 0xa601585d30052 0x15cc25686af0035 0xa4241853309d2 0xc5c14c40298056) (w 0x21a44618d4f0392 0xa2192d0711026 0x329a014c02b0e56 0x42843668daf0b32)) (q (w 0x334c4aa432b9132 0xee0d1803a9427 0x6c45704cd39b16 0xdd414382850162) (w 0x34e29c80d295c3 0x353e5df880714dd 0x24bc6acc2670372 0x1bfc52c4dbf9262))))) (q (q (q (q (w 0x7345a7852d0dc2 0x2e9c46088fb182a 0x2c0457d8b790b46 0x2b1c5468c3314e2) (w 0x160466787c50f86 0x38ba52cc47106ea 0x13dc248848f19a6 0x33ca5bcc6d90656)) (q (w 0x29a44424ccf84da 0xaac4c14cd38e56 0x2de46694cf392aa 0xa439585d3220a) (w 0xaac4a74dcd8056 0x296415c894a9def 0x11c46398a691b7e 0x160439585df0726))) (q (q (w 0x255415b896c94b3 0x296684f8a591b7f 0x3e1e4a882b712d1 0x259a52cc5d314b2) (w 0x29647efc94f056e 0x174c01491051b9a 0x13c407f4a598056 0x22b452c40ff819a)) (q (w 0x99c6a74a598056 0x344a6a7c9791b32 0x274c2388d4f16f2 0x268c014872b220a) (w 0xac2c085d3136a 0xac4568a59138a 0x258c5bc90a494b3 0x353c6ac897a9a9f)))) (q (q (q (w 0x271c395910518d2 0x26942e989b712c6 0xa45848a590b02 0xa601588ad0056) (w 0x22b40148dcd2145 0xc944f640298056 0x6c45b448ad842a 0x2da6155898a94b3)) (q (w 0xd026a7cfc51019 0xa7414c81811f62 0x1cd42d14d599ff2 0x217450788170f36) (w 0x341432f865d0ac2 0x247c4e0902b1cea 0x273c4fc88a311c6 0x288c02047358b02))) (q (q (w 0x432413a806f06de 0x205c3cd8b311822 0x3414326885d10be 0x22bc47789c71e5e) (w 0x182439a821512c6 0x123c85c81951ab2 0xcac365846f0922 0x85489b47358b02)) (q (w 0x1cd639a90a71447 0x1cd4608cfa11349 0x1cd601485d90776 0x2f426e6cf2f12a5) (w 0x1cd27d0cb671022 0xac2ec84f31a96 0xdd47fa47358052 0x271c6a789b69f8b)))))) (q (q (q (q (q (w 0xa727fac61b042a 0x3fee19c8e431caa 0x262c5b591090fd5 0x273c7c98f651286) (w 0x2fec6825011933e 0x2fee30d899517ce 0x2dea6a7c61b1a9d 0x74c177902784b2)) (q (w 0x233448389a912fe 0x353e30d8d4f111e 0x22b601488ad1f59 0x1cd44568a231f59) (w 0xdd47eb48ad8052 0x3bf2511c9c7136e 0x112c2ec8f0f09e6 0x1c348958e4b14aa))) (q (q (w 0x392e01590990e42 0x22b277ec4f30db1 0x1cd431b801b1c96 0x18246ac47358052) (w 0xcac59886cb16ce 0x258484a90b710da 0xa44fb89ff0c96 0x187c30e88b0915b)) (q (w 0xdd460a8e6b1026 0x410470048b188e2 0x25844568fb513e2 0x22b601489f713fe) (w 0x19044588efd1369 0x274c45687210e1a 0x22ac49389f7138a 0xa401584fd0e6a)))) (q (q (q (w 0x22b61ba89b68e6b 0x329c42a4d59938e 0x166c896808c994f 0xe941d086cd194e) (w 0x13841e684c9168a 0x122401580290bb2 0x393c12686b0994f 0x1c447af870d0e2a)) (q (w 0x1cd238ad05b0da6 0x35c6d74735994e 0x3eb60078a469c97 0xac82d86d31ebd) (w 0x40ae241832a9faf 0x120c29984e90959 0x18dc84ac01b2097 0x1cd4014902b214b))) (q (q (w 0x190c4f9502b8056 0xac441c5105a062 0x3fc5f487ab0fea 0xf5c31f822b0452) (w 0x412c00d837f06f6 0x329c85284831132 0x1cd401580290bb2 0x38ac4ea4735a056)) (q (w 0x31a23fac9c7136e 0x99c3cd8f931582 0x215c40b8a891cae 0x20e6608909310ba) (w 0x4042560c07d20c1 0x2fa62c08c111fea 0x329e4fb864b13fd 0x27dc4da89d31162))))) (q (q (q (q (w 0x26c2458c8ab124e 0x40ae4e789c11cd2 0x42ba830d08513f1 0x41868308fe3042a) (w 0x105c2968c7d0ec5 0x20e47aa88690c4e 0xc741338c33068e 0x26c44ba858106ea)) (q (w 0x228c48f89c11f26 0x3fd460889cf13f2 0xa483047639822 0x3d9473e48398e6a) (w 0x433410a90db1362 0x27041ba89b098fb 0x40c473e4f658b46 0x3fd64fc89c11362))) (q (q (w 0x271c830ce7d136d 0x3fd67fa8215220a 0x393472783390d61 0x3f5c82d86d30e22) (w 0x3232358c4890056 0xe8472a903b066e 0x3d407b84c9074a 0x122435883cd09c2)) (q (w 0xadc4ba46b18056 0x252a7ebc95d0da7 0x2adc2d8826703d2 0x217440b8bcd0f36) (w 0x186c2c08d0516c2 0x3f7c6df847105de 0x40ee320909f1fae 0x1ac4390870d1fc6)))) (q (q (q (w 0x20e401587350052 0x1c8481d870c8d63 0x20e40148f810056 0xaa358c7350d62) (w 0x396238ac4890e2a 0x138426487358e42 0x1ac42448715079a 0xf36014802b1072)) (q (w 0x120c29990b12095 0x1c561e6802b0d63 0x33d454b81771d61 0x1c5429985fb07a2) (w 0x37321e6c02b079a 0x115467b43d1971a 0x2cc43a4806f0696 0x190442f88630a1a))) (q (q (w 0xbbc742825b1a0a 0x266c4ac832b2102 0x2794015861b13d6 0x1c561e689e90052) (w 0x1c544c382ab12b1 0x3cbc4ac4715879a 0x1c544f190310c1a 0xa44f289eb13d2)) (q (w 0x30238ac3cd1336 0x27ac1e6899b0052 0xf3438a8971079a 0x1c343208f2e8e2b) (w 0xac4cd89590e42 0xa44f2861b0e2a 0x2562014c3cd13d2 0x1be21e6c9711a6a))))))) (q (q (q (q (q (q (w 0x28c477f46338c66 0x29b238ac7250c6a 0x27cc3058b670ee2 0x2e363058e009073) (w 0x3bf267bc60b16cd 0x8a41424dcd8e4e 0x10a483d90f29c03 0x2e0c37a8007084a)) (q (w 0xac72cc7270a6e 0x31a448c4eb18052 0x24664bd89b712c6 0x97a66cccd90935) (w 0x14642bc840107b2 0xc3431d815502b6 0x1bd4571822b149e 0x3ac439385371706))) (q (q (w 0x36ba014c02b0052 0x11242bc43d981ea 0x5540ad88b70a32 0x124489c851c8893) (w 0x2d9c4a54ae3802a 0x2b8e59f8ae29d63 0x273259fc60b12e5 0x40ee4b689551e86)) (q (w 0x25a2815d02b13c9 0x25c44b5896d1cd2 0x16041ba8cd8a0f7 0x1b1c5218286a127) (w 0x42c627286da9487 0x346053815301a1 0x3d542d186411d19 0x1e6451d8375182a)))) (q (q (q (w 0x28f2746c4710b02 0x12442478d8b0076 0x145c06890a0947b 0x89c0314d8b947a) (w 0x30ce6198868a213 0x3a32894c0291a8d 0xe4c6674c7798ee 0x26dc4ea89491322)) (q (w 0x5e40c94ccf98d2 0xe2422a83da82f3 0x168c2d7869506d6 0x205c5e68b3109e6) (w 0x190442e885f17f6 0xbbc390870d0dca 0x436c2c0861b138e 0xa44ca89bd1382))) (q (q (w 0xab44c54bfba252 0xa436d4e8d9286 0x1b5289cc4f3225b 0x13cc36d513f8e42) (w 0x353c0b2833aa287 0x42643868641049a 0x16048088215199e 0x333c27b86dc999f)) (q (w 0x44e45fd91290052 0x1c8457f8be88dbb 0x44e489480290dba 0x2fa601486d68dbb) (w 0x1b6c2b584f71b15 0x1b745f487210ec6 0x1b7689c91290052 0xb342b082111899))))) (q (q (q (q (w 0x302484083271cea 0x1b1436b872113d6 0x2a243d08c630b46 0x14ac42e8857102e) (w 0xdd47158d050a5a 0x26b430d82ef08e2 0x44e436e89e51396 0x1b765fd91290052)) (q (w 0x13cc4cd913f1821 0x1c343208e6d1326 0x397460889970e42 0x44a401486dd1336) (w 0x436c4e346dd97f6 0x1b7426e912c8ec7 0x132c39a8e7e8dbb 0x1b5a39ac48909ba))) (q (q (w 0x2fee0148be98e42 0x31de238858118ed 0x2fec6a391431161 0x27144f4802909fa) (w 0x414456e4bfb8dba 0x333e4ff89f7194e 0x27a44d1802914e6 0x122473f838909ba)) (q (w 0x1b7636e8bfb0e6a 0x1812539cf110e2d 0x24c25fdcd511af6 0x14626a7c2a3055a) (w 0x22da2f7c5790bde 0x56c0aa857908c6 0x2e0c37a8a4f158a 0x1b7438a87250a6e)))) (q (q (q (w 0x1c5636e87251bfa 0x8ac52784490619 0x14dc72c8b830dea 0x1322562c6dd0893) (w 0x354627084cb2072 0x26026c5c4250c75 0x261a6fec939055a 0x21ec3db4bab9756)) (q (w 0x1fa46288bc09e23 0x1c9c5624c51863a 0x100412f4ac58dba 0x1b5428c857909e6) (w 0x293c317815502b6 0x14dc72c8b830dea 0x1b7438a8ac50e4e 0x7547ca425f8052))) (q (q (w 0x11c459341d58cae 0x193c0e885b08caf 0x15e115805683a3 0x34421acc3591afd) (w 0x1fc3ac46dd881a 0x1d66365906a8e2b 0x431221fc40d087d 0x166c4674a4f8592)) (q (w 0x2b162418eb4919f 0x135226cc4b909b1 0x165c5c844d58902 0x2e467f88de4964f) (w 0x4412688c4d31011 0x19fc87e4d7f8b5a 0x3b5e1988ed69d6b 0x41e27a8c5891ea1)))))) (q (q (q (q (q (w 0x1845db4f95891e 0x3fc61268ffa976f 0x3b520e8c58d03a1 0x584793458d80c2) (w 0x3bbe1038eee9dab 0x2c92793ce551e51 0xebc14f4b258022 0x31ce1cb8c72853f)) (q (w 0x36f23dcc4e90f71 0x1742fa4dbd8abe 0x3ca63628f9c8beb 0xaa23d4c13d0f51) (w 0x22c58f42a98dfa 0x20fe6c8883e963f 0x1dd2090c4750241 0x1c843864475803e))) (q (q (w 0x294477f47758cee 0x35fa77fc7290c6a 0x11cc78d4d7f8d22 0xa7e245829e9e37) (w 0x28f21ecc01307b1 0x1c9c3dc4a3d8912 0x3a2e3228e8a8f73 0x11d26cfc2f51b3d)) (q (w 0x6ec536447588e6 0x2f424e4f9d8c3e 0x404618d8bc09ff7 0x1e6281ad0350e21) (w 0xadc49747999042 0x414632189bea073 0x24ca41dc00f1075 0x3c3fc506b8572)))) (q (q (q (w 0x20ea3fcc00d0022 0x257241dc00d0022 0x186c4fc507997c6 0x431615c8948a103) (w 0x2afa86dc2b712a5 0x43f62798abf8e56 0x290a2fbca7b0bed 0x2a3455087b7176a)) (q (w 0x2c442a4a438fd6 0x2d764098b5c976b 0x18d451886330f59 0x3ac44ba46338e36) (w 0x1eb682e898e8c6b 0x28c6201820700e9 0x345c4d3831f1d35 0x3a6e4dc89bd1302))) (q (q (w 0x2afa82ece7910d1 0x16646f8510589f2 0x44a632088e09be3 0x44b63828701062e) (w 0x181a87ac33321e9 0x81475a85990806 0x100c1c24eb58cfe 0xb1c03d90e3070b)) (q (w 0x4f468f50e38276 0xcd48714d1f9d6a 0x15062a086f49d6b 0x325a871c2570d2d) (w 0x309c5f15139977a 0x3a5487a8710984f 0xeac0fa51458e3e 0x452619a87108757))))) (q (q (q (q (w 0x162a8a5c13505cd 0x3304105458b872a 0x395402c8900a29b 0x3a54724405998ba) (w 0x3f6c4088b66a29f 0x26444b18fcd1afe 0x20464ff89f913e6 0x27fa7e6c3fb1b4d)) (q (w 0x1d8c4de5151a16e 0x19ac1028f5c8ec7 0x2c0e2388b02a2a7 0x1b2c3a58fcd0a39) (w 0x40fc6d34fcd827a 0x19a4007813b05ca 0x166c10391531eba 0x26fc5c689529ebb))) (q (q (w 0x45564e089c7207f 0x27aa8abc28305c9 0x9c439b48119022 0x456e8388868a2b3) (w 0x1c7c74a91491e55 0x1604570515d9836 0x458671482dea2bf 0xc522a1c5430a81)) (q (w 0x2fbc7f5422b8456 0x13246ff85149fd7 0x93434651638912 0x36ac30082990802) (w 0x71a8b2c2071ff2 0xcbc5925167844e 0x2bbc28e5169865a 0x2cfe59f8974a2d7)))) (q (q (q (w 0x26244c58f431299 0xaac4a5516d92ca 0x380c4ad516f8546 0x33dc4ac517193c6) (w 0x45bc8b6517393ca 0x3fbc5c95175a062 0x25ec0d88e2e9fdf 0x27cc6bf8f431072)) (q (w 0x20e64f589f912c6 0x278a804d0091381 0x2cc456d9177a2e6 0x3d0c4b05179979a) (w 0x45ee4f8897913ee 0x399628e8e650a2d 0x45f614e892d0535 0x41de371861120ed))) (q (q (w 0x27c45378afd1185 0x3fa428e48c3936a 0x3448ab4afd8912 0x31ec71790a11c52) (w 0x380c4bf4fe98912 0x42864d68d6b12a2 0x2bf61b3836315f9 0x134278bcf1705c9)) (q (w 0x1d7201cc03d0072 0x455e44f88df1236 0x18fa8bfcd171379 0x25e28c0c05f00ba) (w 0x3a264b8897b1d12 0x21543668bbd1e49 0x431c27b8192977b 0x10a452585790ae6))))))))) (q (q (q (q (q (q (q (q (w 0x2e0c2a083071dea 0x460e39385418a6e 0x36c403a81a90531 0xb9c6608d01112a) (w 0x40728c2c13b065e 0xe128c3c575083e 0x1d21c2c07b00fa 0xe1409d8d01058e)) (q (w 0x22c645889e8a313 0x1eb64c887ad130d 0x217440b82a31cad 0x32bc2ba518b8dce) (w 0x32be0bd807d1f4e 0x30c8c5c2e92315 0x7fc85c8dd50f52 0x147c28688951132))) (q (q (w 0x1ec34684f7195e 0x22c48c287ad00fa 0x46241c284fd0ec6 0x3bbc172518da306) (w 0x145c4528a31231f 0xe1409d8a3f1f4e 0x1ea46d380d4914b 0x22640ff90b91baa)) (q (w 0x143429a8539112a 0xe148c4918d114a 0x1f403d868d2306 0x4ec8c390c68a1b) (w 0x2c4e8188b12914b 0x395a8c3c8571512 0x21ac40b879b04ca 0x69418b82850e06)))) (q (q (q (w 0x11bc03a82e105ca 0x431c28b901d07ee 0x1b8c174851f147e 0x288c81891871f8e) (w 0x22c4286889d10f6 0x4ec27e87630f5a 0x3e62286d183230a 0x2f34550900f142e)) (q (w 0x40c4381886b10d2 0x147420091689f33 0x226485c813d1a02 0x176457f51879be2) (w 0x8ac8c8ca3d231b 0x2ea409a8513217a 0x124485c86cb058e 0x2a8450b8e56a327))) (q (q (w 0x1c0c4358869102e 0x275473689b69caf 0x464472b519593d6 0x181c3048641232a) (w 0xc5c8b48401217a 0x124485c82072326 0x22c46f891870d96 0x464e27e91830ec6)) (q (w 0x2cc45b38c7d12b1 0x147c81586e310be 0x40c47da83670a2a 0x42e40d5829898fb) (w 0x13f43b188b118fa 0x464c5f291831446 0xf542ce4c7d8d9a 0xba428f808d0a2a))))) (q (q (q (q (w 0x21a45508fc70dc6 0xc5c1968f990e06 0x22c428686cd18fa 0x40c47da84fd0ec6) (w 0x2368c991831446 0x2f3459886952059 0xd5c42e885f0392 0xb7c17482271f8e)) (q (w 0x115422f806303fa 0x146409a904d08a6 0xedc24886cb2062 0xdc289850f091e) (w 0xc5c8c88f9888bf 0x123c24890b908be 0x1a147da8a23011a 0x1d8c458850d2326))) (q (q (w 0xed2046c4fd2306 0xe1c433884306d2 0x16642018de50a6a 0x3f348c54369a172) (w 0x28fc366851f0e96 0x1d8c458889906d2 0x38f4770436989fa 0x215c544870308bf)) (q (w 0x42f430491950dca 0x2ea4289864105d2 0x123c36582c711c2 0x144c78b474b8922) (w 0x34841a186071dde 0x124485c82070e96 0x22c41b486cb091e 0xda63d684fd0ec6)))) (q (q (q (w 0x21ac850837519a9 0x3ed4511845f1fa6 0x1d8c458808d06d2 0x236286918309fa) (w 0x379444a80572049 0x225478a43698806 0x24fc10a89428a1b 0x22c686689ca8e97)) (q (w 0x260a511cf530bd1 0x1c9c2a14c7d9d26 0x25fc153893699ab 0x2e263068b889c7b) (w 0x321a046c08d04bd 0x1da749c9010556 0x28fc10081f91b62 0x64c0ad82e09ea7))) (q (q (w 0x25227ccc5790ece 0x40964c8897b054e 0x1a3a816cf5305cd 0x38e2866c07d2312) (w 0xb7a829cc8720a6 0x462e048821b0446 0x26d2401c803190d 0x274c4e289e91cda)) (q (w 0x464e6a3808ca323 0x1af40f180571789 0x3ec23182a11f32 0x29a48c2918b1006) (w 0x29a28cacd010e56 0x109480e51978e56 0x15c42b68f710d7a 0x465c07e81830db2)))))) (q (q (q (q (q (w 0x3404395813b2312 0x307207ec08d232a 0xedc389456d8bea 0x30645268017001e) (w 0x3e6427b85728ae3 0x8ac2b882de8beb 0x1cac35e856d0c7a 0xdd41328f549ee3)) (q (w 0x38e448088fd0b02 0x118c79587f91076 0xb8a7aacf7108aa 0x3f404882230436) (w 0x18447b640fd8276 0x3f48c58f5485c7 0x3f604688ed232a 0x3ec15081ab03c5))) (q (q (w 0x42fa7aaca690d9a 0x203c53887e5174e 0x3a6c1ba8c47100e 0x3dfc82986692142) (w 0x22548558f551f02 0x1aa486685f50a3e 0x1cac68080fd0c82 0x3f604688ed2326)) (q (w 0x1c4c3668363076d 0xb9467a85110a1e 0x15c411583b78326 0x1cac534856d0c7a) (w 0x144623188ed230a 0x88c02e821b076d 0x118c28886bd0122 0x1cac53491851006)))) (q (q (q (w 0x28c436586008437 0x28fc863901d0a2e 0x15a436c43b78276 0x1cac23486af076e) (w 0x464c10d80fd0686 0x13dc44243b7811a 0x5ec1db857b0a23 0x464c395821b0686)) (q (w 0x271a10dc0fd011a 0x8b41748e111232 0xa746d781a30352 0x14d444a8ae301f6) (w 0x19a42f7887b0a3e 0x46147f18803089e 0x3f418b872b14d2 0x1a8435586a90c82))) (q (q (w 0x23447691930436 0x22643d48074876f 0x225427b80d5088e 0x33d42bd83850a72) (w 0xd0c03e817b0d1e 0x86c35486a1076e 0x2348c9872b01fa 0x1b340d38bbc81fb)) (q (w 0x29a45bc8a3d1c5e 0x24487780748437 0x436435e86a70686 0x3d7411c856d1b4e) (w 0x225452690c68123 0x330417386bd0602 0xe1609d918b05c2 0x11b46d481bf1dc9))))) (q (q (q (q (w 0x14d429c889509ee 0xe140bd8cf50af6 0x36a21c2c72b00fa 0x14d444a83b78452) (w 0xd0c8c585f50d7a 0x2463958091070a 0x369c09d90cf05c9 0xc7c7ea8800870b)) (q (w 0x38e479c890121b2 0x440078f2b0ff2 0x118c1c28343001a 0x86c8c9809108d2) (w 0x246046872b01fa 0x369c03a90ef1129 0x3d7411c884319ea 0x43341da868f02f6))) (q (q (w 0x1a8400d86a900fa 0x369c8b08da8870b 0xe141a185f50a6a 0x3f410d80910d52) (w 0x246046872b2326 0xb9c35c81350455 0xa84121823f05be 0x29a41968d0101f6)) (q (w 0x3f603d88ed0e56 0x90412e88950be9 0x8fe03d872b0d7e 0xe16470884300ed) (w 0x93c1158bc503c9 0x4d4031825d0d72 0x1b52223cf53205a 0x23b439584470ad2)))) (q (q (q (w 0x111e11f846901fa 0x1dc0e3859b1f6d 0x1ec03f88430c5a 0x285c71f8702838f) (w 0xdd47c5886b10ba 0x15b673089648ad3 0x71c29c84911e29 0x3a6a0e3cc1d0c5a)) (q (w 0x18240e390a10ad2 0xc5c12082490d72 0x8fc2348387088e 0x1cac07e8f811efe) (w 0x1fc1da808d11da 0x15c16f40fd8122 0x22540fc825d0d7a 0x71e03d872b0bea))) (q (q (w 0x26bc2da8e791025 0x7e64d689a91ad6 0x2f9a11fc817188d 0x2f3411f89bd1a2e) (w 0x147c0fc86e710ba 0xd9c16f851505d2 0x72412181d90b3a 0x3ec7ca82a10d9a)) (q (w 0x1fc3958a691fc6 0x23b4680809100f6 0x3ca44f141d9811a 0x2efc37288b311ba) (w 0x101c174851508de 0x93c0f28017178a 0x29c443d807f1ea6 0x79428f907683cb))))))) (q (q (q (q (q (q (w 0x311c42e88070fe6 0x3dfc8508e9b047e 0x3c641c281d91f02 0x34040e386b508d2) (w 0x1fc1da808d11da 0x15b207ec0fd0122 0x3f419681d9a2de 0x358c17340fd8122)) (q (w 0x7e653482a103cb 0x1c12127c72b0db1 0xb8c736425d9786 0x21ac38187f31dc2) (w 0x3dfc8508e9b047e 0x93412581f91f02 0x3f4320866b048e 0x24404688ed0e56))) (q (q (w 0x7e686782de81fb 0x7e46d38469038d 0x1ae41db85da838f 0x375403b423f9802) (w 0x3d7411c85991b4e 0x109428c4239a2a6 0xb8e6d382d900ae 0x15e41b3c4f70ecd)) (q (w 0xa1411488950ae6 0x71c79d82e31e2e 0x23404880fd0e56 0x25840e788c2870b) (w 0x27144f489ff131e 0x23c3ae41cf90f6 0x24c65b8aab1d2e 0x1fcc55c84710ac2)))) (q (q (q (w 0x1f943e5885f0e0a 0x203c51d8a891602 0x428474d8a6f100e 0x6c40e790a710f6) (w 0x369c2ed820d1fee 0x8e41c284690d5e 0xc5c1208245047e 0x24411788ed038e)) (q (w 0x23439580fd0436 0x11a429a85f4838f 0x91c12682df1b4e 0x24403d80fd038e) (w 0x208a046c08d0e56 0x23412f409184ca 0x7048a58234811b 0x706230857481fb))) (q (q (w 0x1b9442e917910bd 0xf74818838922f6 0x6c0848fb52186 0x143c11585751ff2) (w 0x118417486cd026a 0x31745e280370356 0xa6414d918503c6 0x13cc5348aff0e4e)) (q (w 0x340407d829a806f 0x279201bc037230a 0x4268bd8bb9079a 0xba47da90c32062) (w 0x3f2416f8df10d9a 0x72412180eb2172 0x1c9c14c829b191a 0x11942b941c794d2))))) (q (q (q (q (w 0x1c9c29b86f91dea 0x226403b41cf89e6 0xb9c09e904c8437 0x1ec03f82051be2) (w 0x7241218108846b 0x1fc7ca82a10d9a 0x42611a8fb500f6 0x40c4084913901f5)) (q (w 0x71c0e782351072 0xde046803700f6 0x8b438186091619 0x147c44a864103fe) (w 0x16646f28c2306d2 0x118485c81c5073e 0x166c07e81ae8213 0x34040848ba9040e))) (q (q (w 0x4261309189164a 0x1e6c59882651d61 0x3f4c435886d0e16 0x71643d8fb52062) (w 0x117c45884710212 0x1eb40f391511efe 0xdc04691830ec6 0xe7c1ea84528213)) (q (w 0x45d47bf41c788c2 0x79e01b87270a86 0x3f42cd88d711c1 0x3f66808de500ee) (w 0x15c8558a290435 0x340410280fd112a 0x11c40e2820505be 0x45447bf845f1162)))) (q (q (q (w 0xdc0f387630f5a 0x309c4b040378212 0x3f64f489f712f2 0x2cc437282f90c69) (w 0x1c0c434886d1542 0x25ec61389628213 0x3f408489eb13f2 0x297c8b286410c12)) (q (w 0x461c20086cb1fa2 0x40c408480fc838b 0x35fc69a41e79f6a 0x27e44ff897b12c6) (w 0x7147da81e713d6 0xc5c5348727164a 0x86e01b832d065e 0xcb459283170389))) (q (q (w 0x79c41c41c5865e 0x23410d81cf038a 0x404a0e2c037062e 0x3f4c4348aa11696) (w 0x86e0bd88a4839f 0x31c2116c61b0d65 0xc5c11681090546 0x33543d68f811efe)) (q (w 0x3dfa084c037038a 0x4248c181e783ce 0xde01b8317038a 0x33d2084d01f0a19) (w 0x381c6ef8289020a 0x369c17f853508ca 0x1b6c14c829b03f2 0x15d20e2c08d09e6)))))) (q (q (q (q (q (w 0x68c287829d020a 0xb8c14282e5050e 0x28f47e890bd040e 0x37c420086cb0922) (w 0x2e344f8422d8656 0x8d64ff89f712c2 0xec25d81050539 0xa141438a3f0aea)) (q (w 0x3f1c37182e90a3e 0xee7e988691542 0x2d9c082d071105d 0x258c4f98d7f0473) (w 0x8d401d89eb13f2 0x8b43428fb5038e 0xc5c196916908c2 0x13cc6e69185038a))) (q (q (w 0x3f6a01dc037011a 0x263c4f88b13179e 0x27a44ff89f712c2 0x71e2c485ea838b) (w 0x371c51b8de52171 0x44a4381422d87f6 0x215c6d88a892172 0x201211fc45f0dca)) (q (w 0x3e8432088e11be2 0x27ac4fc89630b02 0x371c1168609047e 0x14d48a887ad07f6) (w 0x2a245898810845b 0x45441168fc710ae 0xc0c6d382ff0f5a 0xec01b81f905d2)))) (q (q (q (w 0x124451890c6845b 0x4243568343112a 0x42e2084cfb1203e 0x166c2cc823f9f9a) (w 0x166430341098212 0xd0c52f82452172 0xfec8638dc71a42 0xedc31f42618a6a)) (q (w 0x42666a810904c2 0x1c9c29b83030df1 0x854701895c84c3 0x45c4598917306d3) (w 0x1eb48188fd310da 0x42413081c51022 0xdc01d822d062e 0xde04684f3157e))) (q (q (w 0x97a01dc74b128d 0x39f44f44037806e 0x117c72b408d936a 0x42483089ea8213) (w 0x181c3048641011a 0x461c85c8afd1452 0x460c3b183891132 0x13748b1889503f6)) (q (w 0x39fc6ff851d027a 0x42601b825f0912 0x2364ff8f730119 0x27aa0e2c45f039d) (w 0x1d8c04681c51fea 0x3fd471d408d9f6a 0x3a2441c903101fa 0x4240468c7b1f6a))))) (q (q (q (q (w 0xe2426e91630a3e 0x97c8c184891cfe 0xa8c3d6408d806e 0x351207ec489230e) (w 0x3ddc16f82e70446 0xc5c19681e68213 0x6ac7ad8e550212 0x2f9401e86cd035a)) (q (w 0xe941d080fd0d0a 0x132c73f8e89011a 0x97c8c1848909ba 0x1374127408d806e) (w 0x1b3444c823e81fb 0x2c4c82e91708213 0x454408488112062 0x1b341b18fe90f5a))) (q (q (w 0x39fc8c180fd011a 0xde01b825f0912 0x45f2046c73110d1 0xa9c6c640fd9caa) (w 0xcd419988fd00b2 0x41ec6a7906a8213 0x112c7da85ef0a3e 0xcd4084867d089e)) (q (w 0x39b2084c3310e1a 0x392479580190c36 0x43d4008800d1c72 0xcd419987f91ed2) (w 0x2d9c519895a835b 0x6c45c7883110ba 0x147c29a902b1b52 0x21ec7da85ef2322)))) (q (q (q (w 0x6b433e844f0896 0xcd439a8a690212 0x1c8438686412132 0x42601b825f2306) (w 0x38e472486c91001 0x1fe47b48011001a 0x451474a8b0922ba 0xcd419987350212)) (q (w 0x1c8438686412132 0x3bf401b825f2306 0x171a01bc0370e42 0x170a084c5c508a2) (w 0x170a0d6c44f089a 0xa620e2c5c71c86 0x6a47b041cf83ba 0x17220f3c5cb11a6))) (q (q (w 0x17140ed81a91ec2 0x7ee32289be83b7 0x88e470867b001d 0x144c16f84312211) (w 0x40b47a98759026a 0x11436681e70d16 0x1a2a116c0371fce 0x8fe2e385c30496)) (q (w 0x26ba12fd0c512f5 0xa8c4b9426198c6 0x440078038870b 0xe1e1ba89a88073) (w 0xe7e2f490170e05 0xe86322860b0b06 0x45b21c2c3851311 0x93434543b5a182)))))))) (q (q (q (q (q (q (q (w 0x24b452a85c4876f 0x2e7c23641c5838a 0x10c60fe82e4879b 0x111e227844d164d) (w 0x117e1ba858316a1 0x11b6200867914bd 0x28fa2a1c05f185d 0x258a1e6c13d079a)) (q (w 0xba40fc4569856e 0x34d412d88fd16f6 0x1d43d58fc90c36 0x30aa2b8c48f0922) (w 0x190430d8571062e 0x6441a88050f56 0x1b34247849110e6 0xda2b8d183006e))) (q (q (w 0x176e2b885b59eea 0x15d2111d1890445 0x4ec8c743c7878e 0x17be1038223038a) (w 0x40942facfbd0e05 0x34c08846359fc6 0x9431a84f7195e 0x34e0bd8181062e)) (q (w 0x25ea088c5f50ad1 0x34a088c1110bea 0xdc0e280132286 0xb8c51b8da68beb) (w 0xba42f786410bea 0x714197813b05ca 0x15c411182070bb6 0x3e7a0e2c0372306)))) (q (q (q (w 0x34c0d782e305fe 0xba477786410b7a 0x81c009813b05ca 0x17448c182231ef2) (w 0xdc2b881c51eea 0x3c33d88d281a7 0x3dd424483b301a6 0x4c00b81c50ba2)) (q (w 0x8d2069c0370ae2 0x1bfc15441c5863e 0xaa676787f50447 0xb8e4d88645135d) (w 0x25ac4b98cbb12d1 0x7144c745bd92ea 0x3db44f941c593fe 0x9822f7c11114b6))) (q (q (w 0x17d68aa82619ba6 0xed231ac85d102e 0xeca1c2c3850546 0x5c069823f2286) (w 0x176c01b84890ae2 0xed61db82de847f 0x2cc434a8ecf0be9 0x1b9442e885f102e)) (q (w 0x8b40e78455038a 0x172c44a8641076e 0x4c0d881a3044e 0x460c06986371f6a) (w 0xdc11f85d10766 0x176c2448571002e 0x22b462c422d85d2 0xe160888c6f070a))))) (q (q (q (q (w 0x369c13185350435 0x1b9442e8817070a 0x2c9c18b9155038a 0x1fdc03d868b03ce) (w 0x3ed400982e9045a 0x17441d980d32306 0x15c400b8037047e 0x172a0f3c5db0912)) (q (w 0x86e0d181a5076a 0x4ec345840905c9 0x79c10d87f700f6 0xdc11f85d10766) (w 0x12242b8801701a6 0x18b430040d38bb6 0x17346a341e783fe 0x34e01b80d30437))) (q (q (w 0x448c7e888950a29 0x8b623684010cf2 0x8fe4fc8b6712c5 0x6e44a842638e06) (w 0x205c62c85f506ea 0x3ed411a86e310ba 0x3f4436643b5a2aa 0xe148aa43b781a6)) (q (w 0x10261d88e7e870b 0x2702236c5b5076d 0xaf44ae41fb83f6 0xc7c4db45719286) (w 0x3b3c81d8e2b22da 0x2a2415481112012 0x3162088c6e510ae 0x14b42958d911886)))) (q (q (q (w 0x205c80485ef197a 0x217c4108b3110ba 0x356462c42a98dca 0x3b3c08882a90446) (w 0x205c18a820d070a 0x1b9442b8a8910ba 0x4461748fb5038a 0x1140888af71b4d)) (q (w 0x143c21986372286 0xd0c1738bc5026a 0x4240d681dd0352 0x1fc03e918309fa) (w 0x5c01b80d3045a 0x4262368489076e 0xd0c11381dd06ad 0x143c0fe90ab05ca))) (q (q (w 0x4d40884223912a 0x13f40d48bc505ce 0x144c57b80628223 0xb7c17081fd026a) (w 0x113422785ca8553 0x459c0d782db0a32 0x10cc1a181110552 0x5c2df85d10912)) (q (w 0x460c11681090c6e 0x1fc1db846d0446 0x44601b80d300fa 0x273a046cfb50119) (w 0x374c4b942a9a076 0x1c0c4358817011a 0x25ec69a8962811b 0x45ec7da808d13f2)))))) (q (q (q (q (q (w 0x3ed431a8a16811b 0x23611a808d18de 0xc5c16e81af0362 0x7742238519039e) (w 0x174411691830222 0xedc23682230212 0xdc069807d00fe 0xb6e1f98af68223)) (q (w 0xa1414381bf0d0d 0x7e41a184470a32 0x88c08882db1b4e 0x460c08485bf0c6e) (w 0x34c116807f00fa 0x11b41db8017006e 0x4462b889748213 0x15e42b983670a31))) (q (q (w 0x1afc35b8225112a 0x1cac3378463035a 0xdc06981090b9a 0x1b5c2b586da81a7) (w 0x2cc47da82628213 0x7e642b8a8910be 0x3662111c3b518dd 0x23411181f90dc6)) (q (w 0x4242e885b91d6e 0x28fc18b83430a3e 0x1f403f80791a02 0x164c7da85970b2a) (w 0x2368c1803701a6 0x39e44178b67190d 0x6441a88051ae6 0xf34515807700ea)))) (q (q (q (w 0x165c2ca86cb011a 0x34c2c991831f6a 0x23601b821b006e 0x34e12182470b89) (w 0x27e44f98cbb136d 0x45341734109938e 0x88e5f7870083f3 0x32ea112cbe90119)) (q (w 0x1fe45b3822d8ee2 0x183411285d1190e 0x4400688010032 0x19047b490f51c92) (w 0x1c3456a91830666 0xdc3ba87212132 0xccc7534225811a 0x3da434181da848f))) (q (q (w 0x17220edc597001e 0x1c7c60d8e950cda 0x23401b82250b9a 0x89419a9098844b) (w 0x19ec3034225811a 0xb6e792885484c7 0x26ba18ac7270891 0xd5e32289cd1c56)) (q (w 0x446a1b3c7270da9 0x370430343858cf2 0xed66568603195a 0x13c4504801b0db5) (w 0x120c6dd80cd1d92 0x166487643b789e2 0x19f420085d50a3a 0x111c6a443cd8906))))) (q (q (q (q (w 0x294a224ce5f07aa 0x1a04539446d8cda 0xbfc10e82e48a1f 0x2bb438845139fb2) (w 0x16fe2418a388b6b 0x101c732805f1cb5 0x18444fd45db968a 0x165c1fe45ef93de)) (q (w 0x2aec52d45f5835a 0x292a316caa31c92 0x2004320862d0e3a 0x17d40ed85c9080e) (w 0x28fc09d83e507aa 0x120c2998a970a2a 0x17720edc2471a9a 0x34720edc1db1a9a))) (q (q (w 0x16fc0ed85c98cda 0x182c65f86d083b7 0x17d638e833e8b7f 0x27c2316caed0e2d) (w 0x289a31ac9f71b66 0x207431a8fc714b6 0x295c6d946359542 0x27bc4fa89fb1342)) (q (w 0x190431a88470da2 0x32b42fa8fb50c5a 0x76c241851507ca 0x76e2e485331a9a) (w 0x35d22e4cb6712bd 0x2ecc0bf83b3125a 0x14cc54b8a1b1bca 0x1122316c48303b6)))) (q (q (q (w 0x1fc1d8850f1e6a 0x17545208f268893 0x143e33b8593048e 0x2a5c269818121ed) (w 0x120c8218533208a 0x18b45d9850f1722 0x2c4466841db83b6 0x8047b482de8a1f)) (q (w 0x384c3684201801e 0x113c72182988bab 0x12ba316cd390662 0x12be2998483195a) (w 0x145409d862d1401 0x18b62418533152e 0x3e242bc84eb0ecd 0x18f63918a970a66))) (q (q (w 0x118c203892907a9 0x1454391863d08d2 0x2a5c09d84830a66 0x1a1e16289468d0b) (w 0xad469c83311da5 0x14cc28a806307e6 0x358c09a813b0906 0x1a2e3168ff3152e)) (q (w 0xad469c8ebb0d11 0x14cc28a868b05fe 0x1a143168ff30906 0x44ac881462d83b6) (w 0x76c2578f9b0d13 0x120c2998515152e 0x43ec15d8ea2895f 0x43842c486d1108e))))))) (q (w 0x12bc2758f071f7e 0x14cc28a83e503b6 0x12be2fa862d0906 0x19d41ea817f0e21) (w 0x11a423184070e1a 0x2a5c25787230c7a 0xf5624185330a2a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725355524),(3,139101912670389),(4,140204713058494),(5,1720444882751512638),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,129758010237125),(14,145138219417609),(18,1638537),(19,517250301749771223843806740208948506312708),(20,128108541468858),(21,136355080093915),(22,623996742056120855516371107908),(27,136904634491092),(28,7933045820878230896786),(29,9298240003514221715480),(30,109414427410578),(32,1513254010252525640),(33,1245321),(34,116561655931074),(42,15089778950057228369924),(43,15906611389),(44,9408767321931125080118),(45,16912449657),(49,13691617436),(53,7768472397363775633364575540346884),(54,14942214005766452543494),(55,1657386792527724585),(56,117110606307475),(57,3615976216347537866788),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,927843789497942074),(65,127008023158985),(66,1477298332434505745),(70,1144051209248342203),(71,12544348966810664149065),(72,272377942098592433878585499701),(73,208915598581789),(81,127242468005662085500534803),(85,106663500800151),(95,10182836931263069331474),(96,131949918642229),(104,116558635663509),(105,1044962122311000235),(106,954862087519273109),(115,1582161660512826952449269436645382),(116,873787398823288983),(118,968380583385440407),(124,8006855301975992623250),(125,963857191877664914),(126,113261980008606),(127,75263528436841002149552264),(130,202872043053163),(132,107603769972684008659157118),(134,8117553797861740069022),(136,131953476173936),(144,39556270272407705249198692711207071965139292962820),(149,118780614642323914401824772),(151,12765570287955625025562),(164,3858156880637391879129872562009310750438457350),(172,12148023453),(177,1135028614817333420),(183,12617996332616565383199),(186,129660762420795607546544150),(188,88521156264087),(197,1297054836638056472),(201,88521290514584),(206,1342104577746755623),(208,1153060607593382069),(214,1044962122311262411),(222,10773132750418941878306),(224,990910679170490528),(225,11544076450),(226,9372081028507649884284),(227,13355938164705535516714),(229,1612349146650714147),(230,1612358492499599401),(231,127006345191587),(232,1612350795918204963),(233,1226688005017269344034630605483455217248813060),(234,1612347497383387183),(235,10846928735012546469922),(236,1491124),(237,1148544913271070920),(240,100067236438178),(241,126455515504802),(242,7896062250292635435159),(243,8892402629447102455981),(252,8633932013241286017178),(253,8855491114250145751124),(256,9408767322481753350302),(257,1058459173606678686),(266,69827377897575),(269,16712081639),(273,4686036005155095937084),(274,136903896236219),(277,1135037410910306460),(278,1661890392088027209),(281,1085496718383702214),(282,9372081028507649409086),(284,54708505532547635824386089),(287,13577947684505434046572),(291,140203236221103),(295,16712081624),(296,70428415481231485693239449),(302,4686036004055584063548),(303,139650057568382),(304,107603031922717144818294820),(305,8671010170415783207082),(315,1338782651207984607975840436764676),(320,1720444884026613839),(329,231452701007907),(335,1040449724510290078),(340,8855491115353214140502),(345,38091780366529832908910606573578911984484547166212),(346,12215058553),(351,1491065),(355,1058450378587398298),(357,3187055),(361,6369414459848786694579663816376346),(365,954862637677740178),(369,8855491107653075984456),(373,126945918981209020021825589),(376,1720444883556851791),(377,927845989125308569),(378,1711436585461309485),(391,138551150198964),(392,14228742341),(394,1139547610627662010),(396,563009331009085466),(402,6752323552337627799655),(403,1720444884227678255),(404,21103076649220553042591711637287256068),(405,1058472370363621557),(414,139650796044470),(415,140754468692181),(419,486442641329258546),(422,12175729348854992699467),(426,128451984265228652957433923),(427,4746613746042282038699577865633877),(428,119860593516741),(435,139104932921560),(436,8855009181260120383543),(441,1459212463790161989),(444,1148521271623344298),(446,76171182144862936817508547),(448,112163609419970),(449,1035941177416278210),(450,623994324020018706716565299404),(451,963880277192122437),(455,12618144951404268740681),(460,12027664488512367419458),(461,12027736546106405347394),(462,12027736550504854511682),(463,38387453542908282603651134),(464,572019282264277054),(469,1338782648789837784812605715562500),(473,963883583378350274),(474,1071985917353828522),(475,1121516718034165913),(476,54500619650197871383622213826284421126),(481,1715931938080702534),(483,8117540280465989607584),(484,138552223965370),(486,77077691956552683652341922),(488,70729982429955142781141051),(490,631420150276629187721726165113),(492,126458267099283),(502,116560313131092),(510,990912328437612690),(516,1121523315238387919),(522,1531271707766693965),(524,195719647174733),(526,9408979019705007964363),(536,846779545894019226),(543,1486240109874995269),(544,4605276765550311644441555680910001317462802438),(545,1139540462862434485),(546,1477241706377764937),(547,1040445327000658083),(548,42373889021485942711203463083947671710),(557,1076469725167837367),(558,13208377722364716834889),(559,3984978651816139497492),(563,196828621758567),(566,140204444623079),(570,4650225346454036132294450151205226163478855686),(571,1032561981787847661557481783300),(573,1540282755445858323),(585,981902380739748003),(588,1144050657008746559),(593,3449161),(596,1153060608599883932),(597,1711436585461702709),(605,7896048737294461632661),(609,33249408106556520653201430),(618,118211795869897),(620,8117535783462223683705),(637,13209021818475291271241),(640,1612350796187099174),(646,1058466323049701548),(647,8855504637147817132212),(648,16711884982),(649,7527113854721228750996),(663,230284051237417362433687814148),(672,1153060609539662011),(673,138552223965364),(681,1720475674110582894),(689,235235811468354868127023104006),(690,311989605208896916046913601542),(692,17046683701),(694,12215287862),(696,131951596798005),(709,1612349146651091011),(710,1153060604975882388),(711,1896074272699867186),(730,77380661285726187893063866),(734,107603253436816251594113076),(735,544997684701651024),(736,77077839584549566758051999),(740,13577920596936099741804),(746,66527702081604),(749,70730241067229275970027671),(755,1477227412391010374),(759,1135043461243666541),(762,140204712878293),(763,14130669882906021371977),(764,563010433741979690),(765,120410819076292),(785,1657393389933281325),(790,631420150276629187721726222457),(791,139104127639708),(793,1148557009375420597),(794,126039814934830806989652042),(795,138554573168874),(796,8781708649255744790698),(798,1148550410829209808),(811,544992185599828018),(812,117572721930475793989894150),(834,9408924973759626649787),(835,138548666663033),(836,9408920470160737034395),(850,1085498917742411936),(856,136903896244424),(864,3984938119419493163028),(873,131953475846185),(878,1486237360290619461),(884,37783101322573158881386537),(886,1139539913106489500),(889,3800452665383399792690),(899,4685968447312394436646),(903,1153061708514123951),(906,932356736383549611),(919,14351864145614343290884),(921,14499438098204019703812),(922,140204444442839),(923,14647012050793696116740),(924,12752183319),(925,14942159955973048942596),(926,14794631044877875544068),(927,15089787958356128956422),(928,188574633656412),(929,4685936919366223913033),(930,1531274456545771593),(931,1932095923027591190),(932,3547457),(933,8855473066866287550488),(934,3252489),(935,14315015698961427202052),(936,14499483139698522718212),(937,14610163604140780027908),(938,14794640053176776130566),(939,14942204997467551956996),(941,14351918195407746891782),(942,1582216129875072045039775274549252),(943,14610172612439680614406),(944,119988027662287466500734994),(945,9372081028507381694548),(946,12544168821175697711129),(948,8634112170970812768340),(949,3219733),(951,495455339551440964),(952,3023205),(953,3219739),(954,140204444573927),(955,13208440770560141221967),(960,3219749),(961,3252517),(963,3350821),(965,3252519),(967,3186987),(968,3219755),(971,126034132625999394608021571),(972,199567937781810),(973,231453774987314),(974,235302065684530),(975,8458334314571693918699694425063440),(976,3383611),(977,3416379),(982,9372081028507381448758),(983,3383643),(984,3514711),(985,3514715),(986,3416411),(987,229254751731762),(988,16980582613),(989,3318085),(991,3252551),(995,188574767890526),(996,3481929),(997,3514697),(998,3187019),(999,3219787),(1007,128656686538949),(1008,3449173),(1010,3514709),(1012,210015244632123),(1014,3449175),(1016,3219805),(1017,8634112172070324396118),(1021,8855473099851636269140),(1022,307037240588836579333829165060),(1024,1053948976305422442),(1028,118761685950662),(1029,3984938122718229372978),(1030,13134644792563941941321),(1034,197370860912702),(1035,3449189),(1037,3383659),(1038,3416427),(1040,3481963),(1041,33249260510082084213694514),(1043,9150512907099087233144),(1044,4259929638372363518329334689455885696635027460),(1049,4612194985665668808784),(1051,1022614642672521157640169947234),(1053,954876382378442836),(1054,15704465514),(1055,59152836567704570843141095777907113990),(1056,1071985919098699949),(1060,187475122028636),(1061,136904701575369),(1063,17115575191171628675101793922918252548),(1065,136904701550793),(1066,12148031636),(1068,4686036006804363132988),(1069,14295670931),(1074,4685954936513512489010),(1075,76171182144862937689981130),(1080,131949784834088),(1082,9372081032906099441784),(1083,1477228511432826888),(1084,15168348307),(1085,15705358435),(1086,1080993118420090992),(1088,8043600154838470156311),(1090,1491096),(1092,12215058472),(1094,1071984270166769859),(1096,15772328131),(1098,14832853164),(1100,15772303523),(1102,131957099831405),(1104,195720318378052),(1108,1720477324451766366),(1112,9298240003518382465110),(1113,208915598762044),(1114,13135225823437870047300),(1115,8634067138824441004186),(1117,13355951675504417628234),(1119,210015244501051),(1123,8892402627248079315142),(1125,8892402629447102578844),(1127,8892402629444485013660),(1134,1053942376752324662),(1136,1071985916682657955),(1138,1474681),(1140,1540282755714834454),(1142,16980517051),(1144,126458199302230),(1146,115465033918152339079446559),(1148,32644613074284487991795737),(1150,927840490963058740),(1154,4612194975768520573001),(1156,1121517267924459668),(1158,102266796671027),(1160,140754602614943),(1162,140754603040999),(1166,136905372655817),(1168,1531274456948449353),(1170,837759151493054619),(1172,1153061708514156719),(1174,113262516822174),(1281,103366308167801),(1282,8707921672960772366511),(1283,117110136406169),(1285,68726389317673),(1286,3984960641266122113097),(1287,14462598659850004201478),(1288,1582191371073917402547305542893572),(1289,117661971931176),(1290,127008023134409),(1291,208915598770229),(1292,1720444884026351671),(1293,1058466873409683663),(1294,12433456811741953523718),(1295,3375225),(1296,4464621031426389368905),(1297,13245257700263278166090),(1298,1541626551262151142884897198227460),(1299,1053944575775555645),(1302,8781708649255677542556),(1303,1139541013624758459),(1305,1711436585461702748),(1306,3800452668132514504777),(1308,15772475602),(1309,3481957),(1311,120960977428627),(1313,103672067316312970254524498),(1314,3481959),(1315,72543150109230114912059504),(1316,140204713058511),(1317,140754468577483),(1319,139650191056955),(1320,16980353196),(1322,131404995747998),(1324,12147007509),(1326,1630365194897940522),(1327,1071985917487964323),(1328,1342104578082299938),(1329,136903627808918),(1330,1769969080590188548),(1331,139103053717676),(1332,17181909145),(1333,17114800281),(1334,195720318345252),(1335,1603335349118509092),(1337,1148548760756240566),(1338,136905372786904),(1339,186923084324869),(1340,4685981958111276711986),(1341,3137879),(1342,108211478892380371997573199),(1343,196819494387719),(1344,13208364209366475857993),(1345,3088753),(1346,3088743),(1347,544996034964373574),(1348,3383679),(1349,3137913),(1350,3416405),(1351,2924885),(1352,3984978655114875707442),(1353,16980582616),(1354,1932090974889607188),(1355,14698586266),(1356,14430150806),(1357,68312352435422232300568732),(1358,16712007895),(1359,140754200223957),(1360,3416445),(1361,1117005968963780728),(1362,1040449725517029526),(1363,1153061708514517182),(1364,208915598639163),(1365,186922815889413),(1366,1724940787072729136),(1367,1139515171880214682),(1368,227061969969246),(1369,1720444884227965007),(1370,1860056470931521615),(1371,1603350194404778020),(1372,210015244378174),(1374,1040450275608436886),(1376,1144046262788341919),(1377,1044962120432017571),(1378,986405430141468826),(1379,3416421),(1380,1540300897656692758),(1381,17181909207),(1382,1720444882482872351),(1383,3137657),(1384,69827109437502),(1385,8892402627248079429833),(1386,140754603008207),(1387,1612358493171146790),(1388,196819494158374),(1389,196819964190790),(1390,1612358493171146822),(1391,3121493),(1392,6936790977129120153673),(1394,1720444883556876367),(1395,208915598811228),(1396,23892639749),(1397,120411020517526),(1399,100065961246871),(1400,208915598811195),(1401,13208364209366475923529),(1402,13208364211565834723401),(1404,196271349284926),(1405,1603418372716699653),(1407,16712007833),(1408,3383639),(1409,3468402264857574424596),(1410,1724930340168548422),(1411,210015244501047),(1412,140204444623083),(1413,3137917),(1415,186931338715141),(1416,131957302050973),(1417,14094393464882962882615),(1418,544986138151632964),(1419,127005875265686),(1420,972895730905194646),(1421,69827109306430),(1422,3407993),(1423,114852565035841494197010436),(1424,116556353429509),(1425,544982289659494420),(1426,76776087785532470439821470),(1427,1071983718196240547),(1428,13135613054937746448420),(1429,71939646596776409353871518),(1430,1153035867306328217),(1431,1040435979809480854),(1432,3481969),(1433,77380144830941916288123055),(1434,12212041833064035303428),(1435,9298154426878924521628),(1436,1153060609002791125),(1437,120960977641626),(1438,37726237701609613682603340368872850858710633857028),(1439,1080992565509857332),(1440,3121273),(1441,68727597793372),(1442,986403780672569495),(1443,196271215050844),(1444,563012082405703748),(1445,208915598639157),(1446,208915598762076),(1447,12618036868861838114889),(1448,3984938119419493122068),(1449,1603340847549161545),(1450,39881586526911834102938031823738617940),(1451,12544200349122673680409),(1452,207266331328604),(1453,881489479153317591621227741282),(1454,15348154993968733937705),(1455,195728975896679),(1456,4612194985665668546608),(1457,752167665607172194),(1458,7343049350197241128486661276581930),(1459,1657386792662171689),(1460,131953610063913),(1461,12617964804669589348377),(1462,1540340479806816278),(1463,195720653922372),(1464,1603343596931948585),(1465,196819964190758),(1466,544989436686442532),(1467,981901272838471763),(1469,563012083210747952),(1470,139104932995304),(1471,195720251088973),(1472,139104396083420),(1473,140754468692156),(1474,1531274456545771597),(1475,15704965226),(1476,4686036006805235810352),(1477,15168397527),(1478,572019282264178729),(1479,231454446207012),(1481,1612358492768493638),(1482,486442641329111076),(1483,1053968770736341154),(1484,66527702040612),(1485,120410416455866),(1486,1531271707766530077),(1488,138554169589859),(1489,1720444884228071518),(1490,14094213283),(1491,1531274456680013892),(1492,1058450378654703779),(1493,846820508001854151458145681490),(1494,1720444883825385566),(1495,314470019238996674107950121033),(1496,1697919189106991177),(1497,140203505017022),(1498,12148031509),(1499,855786745685713044),(1501,1544788553761251383),(1503,227055728476210),(1504,1414164371814653978),(1506,855787295844130979),(1507,4686036004055584309303),(1508,1071986469458731210),(1509,1724929240522702916),(1510,3449191),(1511,3137895),(1512,13208364209366475661353),(1513,136904768676041),(1514,13135131245652913725538),(1515,544986138151632969),(1516,572015983461122086),(1517,1053958868621434964),(1518,1071985918628880557),(1519,140754200223897),(1520,8818602137952919707802),(1521,1603340847884443689),(1524,17114800360),(1525,1612350796187099206),(1526,209465488818270),(1528,7969952806079697199240),(1529,120410617757789),(1530,70730683834130189172383931),(1531,3137905),(1532,1724940787072729168),(1533,8707921672961711882405),(1534,30830375736082308503060484),(1535,68727597834332),(1537,140754200363221),(1538,1711436585461702716),(1539,1540314091997552722),(1540,4685981949314378358857),(1541,17181909205),(1542,1878060424416108612),(1543,1715918192775864340),(1544,9372026955617991974970),(1545,38387564200847579160395849),(1546,1612349146651091017),(1547,1540300897656692806),(1548,1067481766225600674),(1550,132507057873052),(1551,8043735249083731468372),(1552,120411020517574),(1554,1062978720179642575),(1556,9408902456311715422415),(1557,4685981961960506769449),(1558,8781690634858913194150),(1560,4685914397519326462002),(1561,1724932538856071221),(1562,1148549310846885972),(1563,140754200109209),(1564,1144016572148334655),(1565,15121510078609214046209153087049875460),(1566,140754200207513),(1567,140754200436967),(1568,70126220951341722899071142),(1570,1657386792661942313),(1572,118210252169369),(1573,972895731106373785),(1574,569483248557709473859642834972),(1575,14351949740946371952644),(1576,572017629775437850),(1577,572019282264227881),(1578,1531273906789957709),(1579,12175328524639866028107),(1581,12101424440460393652249),(1582,113261375971486),(1583,127248593063336578107744306),(1584,1540282755446382614),(1585,1603340846676647972),(1586,136355146301539),(1587,1531270608053674004),(1588,1144031967324389459),(1589,8781708649256550088871),(1590,1477227411921223688),(1591,9372026982009962094644),(1593,572013783364026447),(1594,1540292101295194191),(1595,633898146454499650953439420466),(1596,1121514518809600153),(1598,963886880704323638),(1599,1540282755445907475),(1600,9150639029325103300719),(1601,196271215050812),(1602,103366240018453),(1604,208915598368813),(1605,1603350193733214249),(1606,104465886994595),(1607,8781690634857772146863),(1608,193132549993065123368197554182),(1609,12101392913613734617113),(1610,12765570287405265166362),(1611,15168397459),(1612,128106796474565),(1613,94902964501753398823133203),(1614,136904701452441),(1615,1540282755446382662),(1616,2810185),(1617,140203236384958),(1618,4036884103174352600383045021661798129329340455),(1619,9372081028500267327591),(1620,990910129817329860),(1621,1531274456948449348),(1622,13624737989),(1624,8744810636617775857818),(1625,1878059875398467634),(1626,1720444884228071486),(1627,188022327492615),(1628,120960709206164),(1629,1603343596932210761),(1630,202317723713553),(1632,104466155413658),(1633,231454378967090),(1634,572019282264440900),(1635,139646432878629),(1636,117661368910023),(1637,1724940786870951977),(1638,120411020501140),(1639,76776087785474189410484283),(1641,16712081590),(1643,16711122997),(1644,3615976216347537866802),(1645,3023211),(1646,14056842373115293614154),(1647,1342130966160039973),(1648,209464213651524),(1649,2292105426830165765949484571869188),(1650,2089303612203088261587729672962052),(1651,31133455808773400576704534),(1652,117110606307481),(1653,1153061703145193624),(1654,209463542431794),(1655,1724175665335251888982071854546948),(1656,1720444882751512631),(1657,14362787926),(1658,1121524415085543584),(1659,1657386792662163497),(1660,13135613063733839470612),(1661,1751954682080706564),(1662,15385147558010427162674),(1663,8892389116449197318345),(1664,120409275457683),(1665,68727597793340),(1666,208915598770235),(1667,17114833134),(1668,1531274456948449300),(1669,66527030820914),(1670,103366957998188231062380569),(1671,68727597662268),(1672,14430150854),(1673,16912924796),(1674,1711436585125978189),(1676,229256563843149),(1677,7748194932568920649095976520384518),(1678,17114734830),(1679,1148547112294113455),(1680,1144045709810909342),(1681,8707921675162345595042),(1682,13208364209366475989071),(1683,1058450378587496602),(1684,1148521271623278762),(1685,1531292598890307604),(1686,1711436583985127484),(1687,1139513522209980564),(1688,101561870416186148748034056),(1689,11584825526704914251795),(1691,126456656355490),(1692,140203705983159),(1693,120410953146521),(1694,140203907686590),(1695,140203504820414),(1696,1540278907021344790),(1697,968389381894627481),(1699,16712081640),(1701,17114800344),(1702,17114800341),(1704,9187446938089452658850),(1705,1720444883556819023),(1706,1148536114761744543),(1707,1711436583984922653),(1708,1144030867007455301),(1709,12617982821817884336153),(1710,120410616864843),(1711,140754200436937),(1712,14093884491596361850967),(1714,25502392365),(1715,1062978720179380399),(1716,118210252169375),(1718,140204713017564),(1719,188186834760201105790816354310),(1720,1720444884026581023),(1722,1148547113099509926),(1723,8154442768665032343698),(1724,129208120205527),(1725,102266259726501),(1726,851282594758877330),(1727,1144042955796766823),(1728,66527634800690),(1729,1720444884026613847),(1730,130305551278274),(1731,995399983804268701),(1732,954879131627323544),(1733,1080994218401947820),(1735,8043739782374401204373),(1736,23891640325),(1737,128654941036650),(1738,9445872506752915439797),(1739,127008828481737),(1741,1121517267924459716),(1742,3137883),(1743,960756323050513458860092686340),(1744,140203504681135),(1745,2555858464789129534723152861593606),(1746,130305819582628),(1747,112162871140533),(1749,1062978718233223331),(1750,954870333856481429),(1751,126456119443606),(1753,1630365194897940554),(1754,1139515171880214698),(1755,837769594638147638),(1756,1711436585126027341),(1757,8117540287063797440665),(1758,1860056472676393039),(1759,14362771542),(1761,196271215050805),(1762,124808261599429),(1764,7708211984172514195841321590939746),(1765,33249260510085932840034377),(1766,16980582601),(1767,1711436585126027349),(1768,14020088508102268903509),(1769,195721459228708),(1771,102761830983068566870712357),(1772,1909658199104921660),(1773,126459072405654),(1774,1035952722691031239),(1775,954862637811957911),(1776,66528037658660),(1777,927840490963058809),(1778,129207382008003),(1779,15168397525),(1780,1720444884228071483),(1781,1657386792527847503),(1782,210015244574767),(1783,12618144951404268347417),(1785,15385080012813586153514),(1786,140200283398294),(1787,63145348102836858871132214381618356306),(1788,544986138285875268),(1789,12618144960200965808201),(1790,116560447602772),(1791,126457461932231),(1792,130304745840813),(1793,572017632728244265),(1794,117269973957713831009583108),(1795,11544092837),(1796,12617949221),(1797,12147204133),(1798,1711563583618261099),(1799,210015244501023),(1802,90717830348898),(1803,76775645036630012224061561),(1804,188572821504050),(1805,195720317820963),(1806,954862638013374616),(1807,120410953269398),(1808,103912238424172),(1809,8781713157805590405283),(1810,109963243364424),(1811,1139540462862295221),(1812,1400997),(1813,4612194975768654815305),(1814,1017933376916193443),(1815,8486457137644858278040),(1816,118209782268057),(1817,140200283398310),(1818,1878051627987542084),(1819,8781690634858308944030),(1820,1035941175671111782),(1821,15435874357),(1822,900819991233364021),(1824,972895731106373791),(1825,131405465313438),(1826,8560329705972787765414),(1827,8855509136350269907053),(1828,1135020367473262716),(1829,126456119443479),(1830,1153061708111470767),(1831,140754603040975),(1832,1135011022027194517),(1833,195720318345284),(1834,113261375897751),(1836,1139547609620758709),(1837,102265051635863),(1838,1080966173539803194),(1839,8080619771269689360530),(1840,1490997),(1841,4612172461069388365874),(1842,8634062630277011226778),(1843,4686036005156035461182),(1844,3984960641266256355401),(1845,4058770141606545268804),(1846,4058770141606545367113),(1847,13208440772759500021833),(1848,229256563884091),(1849,572025878461775931),(1850,572025879401316411),(1851,10994736877532027912235),(1853,4686036005155968368732),(1855,136903627784390),(1856,1896066026765459524),(1857,210564866211899),(1858,572025879535648827),(1859,11879694507),(1860,9372081028507381432372),(1861,4686036006805235523625),(1862,131953610391664),(1863,954852741670437013),(1864,1715922041402204228),(1865,113261912899742),(1866,140754603090127),(1867,1477307135977652241),(1868,1860056471199998014),(1870,1153061706769293465),(1871,1860040527677186101),(1872,837768495126519860),(1874,88521290481813),(1875,140203236245679),(1876,968378385771577491),(1877,1153060608600146101),(1878,1153060608600137909),(1879,860289794953273506),(1880,13577614348312946507828),(1881,71335294344902343740719266),(1882,9408897943914652590239),(1884,14832804012),(1886,65289927178883674611581077),(1887,9482612860416698171578),(1888,986406529451737274),(1889,1076480721894891706),(1890,9335124487216131555484),(1891,1067456477927940244),(1893,1135028614817333413),(1894,9298154425777734983833),(1895,1144046258962169919),(1896,1067477920552427668),(1898,8855410046163217522837),(1899,9408821380522433798327),(1900,959366237238042777),(1901,968391031027835033),(1902,131953610137712),(1903,115461787854213491823665214),(1904,1035927978377003071),(1905,1607854893543809086),(1907,14362288214),(1908,117112149319766),(1909,117659824758870),(1910,990910679572709445),(1912,963870384338944063),(1913,145655974592827369775372087065332959723524),(1914,139101912670395),(1915,12482723895),(1916,140204713017557),(1917,563016481458970683),(1918,17181909193),(1919,16980517045),(1920,1053959968133062742),(1921,8855473100951147896918),(1922,140203236188335),(1923,128653061988458),(1924,17114833086),(1925,1139539911093215405),(1926,136903627808966),(1927,1153058409912516761),(1928,1878129702909657138),(1929,8781708641010212880551),(1931,103366643802266),(1933,12765709898993914953754),(1934,103366241001625),(1935,1541591888941272553707278082113540),(1936,140200014897318),(1937,11074289821),(1941,963883581633183830),(1942,77077544364569200577241246),(1943,4612194985665668538409),(1944,9445818464106941382830),(1945,1076489519061254295),(1947,4169459615447818510372),(1950,69823399079017871704514710),(1951,1040449724778561682),(1952,1148531167764930743),(1953,508967238213476393),(1954,140203705950367),(1955,8377598313280522735265044985069572),(1956,119988322832710093093519364),(1957,1153054009248186521),(1958,12544767872495180750916),(1959,139648178307193),(1960,1612347497383321641),(1961,990912327095541931),(1963,9298194960917522522197),(1964,508965587268436018),(1965,102815747006615),(1967,633902377990606257510164390074),(1969,74962256307222364193259588),(1970,107603253337730456816025698),(1971,9372081028500267327595),(1973,1139540462862434491),(1975,66527634685988),(1978,15503868067),(1980,927846539149631651),(1981,76775645036653097337471014),(1982,139650057355385),(1984,138550680387708),(1985,1053968765165625384),(1986,9298122893429356421191),(1987,13423247432),(1990,230905965428798),(1991,963886880972759098),(1992,1053968770869780564),(1993,1080981572541087827),(1995,65289816489409283917758600),(1997,102265185853589),(1998,1603343596663513133),(2001,139651869827258),(2002,1148531167496429731),(2003,990912328102305951),(2004,17047683198),(2005,139650191573113),(2006,8855365003568129228912),(2007,16644472952),(2008,1062978719843868847),(2009,17046683769),(2010,138554573144173),(2012,209465354575908),(2013,9372081025201866506308),(2016,138550679928953),(2017,13423263816),(2018,32644613074284487991844919),(2019,1711499815500619836),(2021,233104854581307),(2023,13135225826743652696132),(2024,120410684907682),(2027,16107602032),(2028,918837140468826260),(2029,13208377722364716572713),(2030,7822243745501602414744),(2031,12483723322),(2032,138550545711145),(2033,16912908412),(2034,8855473085557985108026),(2037,5152326320066331084924439690444860),(2038,628946084140262229470769823865),(2039,572015983460925502),(2040,1148549310444986551),(2041,120410818912409),(2045,12544200348022960726045),(2046,66527702114372),(2047,38387564223372725196677199),(2048,873798943896707223),(2049,1058461374173405330),(2050,7748506314299954946196),(2051,1541591891057040325497916963815428),(2052,8855491114253702512724),(2053,117270416607518954876960772),(2054,140754602680495),(2055,886441239310459122617369034876),(2056,1414162722144378906),(2058,1135024768069632083),(2060,8855491097757337100342),(2061,113262516879511),(2062,8634067138824306417818),(2064,77380661281220939132428446),(2065,14094267337698205089876),(2067,563012083210747949),(2068,1245305),(2071,1878054926186668087),(2072,1080992568865448047),(2073,9408956501155168837752),(2074,9445881519999886483576),(2075,927843789497966747),(2076,10200981528),(2078,1053944575909773375),(2079,8634031059443645055038),(2080,1135009369202589759),(2081,986403780538441922),(2083,14094393464882962882654),(2084,1603350194001715241),(2085,136903896244420),(2087,8670938104025115451543),(2088,8634031051746929598548),(2090,8781713157804248031390),(2091,837769594772381754),(2092,4605237288308995768375330607679298245719277572),(2093,8486488680986473726138),(2095,1153054010456580297),(2097,589330793994095836804391616658),(2098,1116992771199557683),(2099,544982289659494429),(2100,16644489336),(2101,100065759117365),(2102,855784546259722390),(2103,846820507485345285507434299446),(2104,229260322119787),(2105,846834406221133245058214199317),(2106,6937178365188342412731275467743314),(2108,13135162705971669426229),(2109,569517103424944615256062918708),(2110,1711436585461702715),(2111,114857324944418279247003774),(2112,1144046255204180077),(2113,9408834893520473473214),(2114,1080966177230938224),(2115,13577366650333441122352),(2116,990909030104211609),(2117,900822188578897983),(2118,120960977658058),(2119,14020606488585171869788),(2120,102266662002749),(2121,3800443657084633423922),(2122,1121526065225490645),(2123,572025879535517755),(2124,17114800318),(2125,563012083210747945),(2126,116560312827945),(2127,14228553812),(2129,15436513382),(2130,76171514195262914430722261),(2131,17047142526),(2132,12215287860),(2134,139650057355305),(2135,17047126142),(2136,136904768675993),(2137,127006345191599),(2138,8117526774615043907737),(2139,9298240003516234981500),(2141,15436030054),(2148,1603350193397997645),(2149,14021056788617881100317),(2152,1139515171947372725),(2153,1139514072368586815),(2154,1058458075168858268),(2155,13208364209366475874383),(2157,14227767349),(2158,1067456477927514210),(2159,131953475919984),(2160,126455917781094),(2161,1657386792662171695),(2162,128655075254378),(2163,131951596871792),(2164,9335110968168362188953),(2165,1720477324451766382),(2166,8080606256072827879579),(2168,17114734827),(2169,8744743091970220966046),(2172,140754603090155),(2173,8458359086670626748578516001636426),(2174,16712081609),(2175,14020606462192798892090),(2176,77380661429852370615328892),(2178,136905372541081),(2179,9298240005717875466361),(2181,1711499812279394396),(2182,1080966173539901532),(2183,972882533544042632),(2184,76171108344370893684162716),(2185,104465886863513),(2186,927841590474686585),(2187,68727597793339),(2188,68727597834299),(2189,623994324130717185557332091084),(2190,9298240005711432982620),(2191,66499000662538279508492443),(2192,933482959843973777847433003106),(2194,986407080080040137),(2195,13356357002219727183975),(2196,1058450378587398255),(2197,1080995317913796767),(2198,14094370921041806483550),(2199,126455917600820),(2200,140203705950383),(2201,8855274891438910292004),(2202,77078356133926475786838202),(2203,16107618416),(2205,13577884604422763151418),(2206,563012082740985903),(2207,140204444549336),(2208,14228570196),(2209,16712007881),(2211,12483739706),(2212,140754602647711),(2215,77380661429853467979268220),(2219,579387977797812130688010534940),(2220,119988322814695694584037380),(2221,210568624447595),(2223,6936790979877899223113),(2229,8080619771269420875927),(2232,8634112124236736577591),(2235,13577884630819095298150),(2237,9298240005715123994734),(2238,113261979877526),(2239,9371999958215322099796),(2240,138554573168797),(2244,1058466321707524255),(2246,1121528264047263897),(2251,16712081561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x439a234c2c5127d 0x1b4442390fb0c1a 0x3c1c34384690b12 0x118c3ef85b488d3) (w 0x3fcc23487230c7a 0x17d40ed862d07aa 0x120c299851507ca 0x1834511845c87ab)) (q (w 0x2512234c5890c86 0x40dc2bb82ad09d6 0x118c4c6870d0cea 0x1c8c31e8685206a) (w 0x27ec4e8846913ea 0xf544d989ef13ce 0x2a5c2fa81db1a9a 0x120c299851507ca))) (q (q (w 0x14cc28a8dff1a22 0x261a1eac1db0906 0x5f470f4463855e 0x11a66f285170706) (w 0x19f42008a5f0799 0x3794821810c879b 0xabc02c410d8906 0x286c0868d1f095f)) (q (w 0x43624183d50a66 0x2a5c08681392005 0x120c1ea85331bca 0x15de75a8aa2821b) (w 0xf546a68d1f079a 0x186c18c43cd821a 0x46c4fa83cd1342 0x40cc4c689fb152e)))) (q (q (q (w 0xf542998a1b0bea 0x16d66a6810d0906 0x35340868aa30cfe 0xf5424185331436) (w 0x3f2c5228c148c5b 0x26842da861b0c82 0x27ec4d989e713ea 0x76c23489d10bea)) (q (w 0x286c3168d4d021a 0xf5424183cd0a66 0xf7a086c3d521e2 0xf362eb81db8086) (w 0xf5622180071d8d 0x4fa1efcf531a51 0xfde02f83f700ea 0x11a6226835f1cc9))) (q (q (w 0x33322dac5fb0219 0xf840a881930216 0x1f4230844d0aea 0x18dc2da87df0036) (w 0x139c54b85f50a2a 0x6e08684830a66 0x219c31f840320c5 0x4fa085c05f00ba)) (q (w 0x27a209fc07b1a3e 0xf0c371415195b6 0xf0e4f3861b0b02 0x25822fdc0571d8d) (w 0x166c085462d90e2 0x1ec33f813f00ee 0xf46ba802c8217 0x6a016cc5d001e))))) (q (q (q (q (w 0xb403a84831132 0x42c6a685b506d6 0x120c2998a1b1bca 0x6e00d8a970bea) (w 0x139c00d80a71999 0x41b200dc10d152e 0x11a428e402d866e 0x6c391905e807b)) (q (w 0x11744de401b821a 0x42e4dc89c1134e 0x1bd2086c35d0089 0x3a7a09fc6f90a1e) (w 0x4484368435d8b06 0xdbc6b78dd288d3 0x16d601880e68a1f 0x11a64f8858908d1))) (q (q (w 0x26ca2faccbb1325 0xdd4591463d86ea 0x6c40588d2e8ceb 0x160c1ba8b751646) (w 0x7d42f646859362 0x11c41ae88008d0f 0x44007808111fa 0x23521aecf2b001a)) (q (w 0x1a2e01a80311a82 0x7c45b38cdb14b9 0x291a347c60b0c92 0x1a9e19c8fa51e82) (w 0x1a5c34a841519c5 0x1a5a354ccbd1556 0x82a307c2590c1e 0xb0c0eb421d843a)))) (q (q (q (w 0x1e243e98b6503e2 0x9d41398733000a 0xce441d4005977e 0x27040048a490d57) (w 0x1abe58f86948d5b 0x1ace09d833505c1 0x1aae56a86ab0e21 0x24fa35ac59710a9)) (q (w 0x38e416283392226 0x1ae619c91128d6f 0x268c1368ba11a15 0x11a623489e88d7b) (w 0xcc469f918900b1 0xce471b4059851e 0x1afe5d986770b26 0x1b2617a900b1b3d))) (q (q (w 0x387a01cc00d0071 0x12240c0817f007a 0x1c2e7618a728dab 0xec422483f31d81) (w 0x35521f9c07d0912 0xf0c4fa44498b82 0x341fb84068787 0xfde0068e651cbe)) (q (w 0x27121afc35f0765 0x43cc1c243b387a2 0x1afc19c8401184a 0x289a1c2c5931766) (w 0x445c4be43d19b02 0x101e7da82af131e 0x34142e0c58319d9 0x26844fd847104da)))))) (q (q (q (q (q (w 0x270c4f789d1131a 0x1a0c8988fb5080e 0x6c38e8723048e 0x147c17483de880f) (w 0x26221efca33180a 0xabc4c788ff0f3e 0xccc43d86d1108e 0x1c4e38e840709fa)) (q (w 0xabc4be9019222d 0x1c74391871308d2 0x257a389c4070036 0xf7c42e8bcd1fb6) (w 0x27d438e89fb131a 0x1c4c4f389ef0e46 0x33b46824731880e 0x183439889a104da))) (q (q (w 0x27ec4fa84710b12 0x27bc4e8898d13ce 0x1c7439187131386 0x38ca203c4070036) (w 0x3c82389d1310496 0x101e20391310496 0x122470f80f90991 0x1cc6123846281f3)) (q (w 0x2fac4098aa107bd 0x3e41c48fc10e62 0x1ec20383331a02 0x43943918edd0e3a) (w 0x1d665d886d08e63 0x176c57584df0569 0x122403d807f053e 0xf9428f908c853f)))) (q (q (q (w 0x2c7455090fb211e 0x439430684630b12 0x1cc47e0829f1dba 0xa7e203871d0e46) (w 0x18d442344638e26 0x118c72f83e50da2 0x44c4320824b1d52 0x1c8c03d829f066e)) (q (w 0xa7e20384890e3a 0x145c01e856b0991 0xe241e1403d8912 0xf94846851f2106) (w 0x19042c488210bd2 0xf7c38b89e710be 0x27bc3068333048e 0xa7c4fd872313ea))) (q (q (w 0x397a123c4070e3a 0x279c75488bb07ca 0xcdc8988ea70496 0xc6442f898d1042) (w 0x46c12389a11a0a 0x27ec4fa860d007a 0x101c244829f13de 0x91e03d87230e3a)) (q (w 0x1b92125c6830e19 0x1b444238aa11f6a 0x357445d429f8dbe 0x1834550881d1466) (w 0xf7e80687108787 0x9343884247848e 0x2d4c4da44079a0e 0x1af44c744639f6a))))) (q (q (q (q (w 0x1c7402d45db88e2 0x1e4c3e88ca48c6b 0x11c440e87b708ee 0x16242d88395072e) (w 0x11dc719898e88ef 0x23ac45584fd0592 0x211c4e989c5150e 0x16c40e48b310c1e)) (q (w 0x6c368884d148a 0x27c44f486430b12 0xabc002447793ee 0x29142d884771346) (w 0x21141cb8395103a 0x11c45438847109a 0x271427e89d30da2 0x162447588ab0036))) (q (q (w 0x27dc4f889e90c86 0x1144841908c800b 0xe5e1988d39089e 0x2b541239149095d) (w 0x3e9c525901c88ef 0x16c6388853702fe 0x35f428c8a4b116d 0x2b5423b800d1706)) (q (w 0x11de2d88537048e 0x113c28c82d91705 0x1af638885371a0e 0x1c4e2d88247095e) (w 0x18cc41d835d143d 0x11dc38991351492 0xd762d882470036 0x387c846844f1ca9)))) (q (q (q (w 0x1c442d88a5506ba 0xd761238d070a6e 0x392488083350bb5 0x271456a870d0e22) (w 0x1423bc01b13a6 0x176c8a4914e8bb7 0x176e123863506ba 0x11a4488914f0009)) (q (w 0xd7400d84770bb6 0x2bba002c2470c6a 0x387c28e84df0662 0x295422790211d86) (w 0x1c4438686d50072 0x91c31a80050912 0x301417486b2800b 0xabc4c58b4106bb))) (q (q (w 0x91c25790e50e46 0x6a47194469800a 0x4ec23482e703f2 0x11a612384af066a) (w 0xacc23bcb1f00dd 0x160c6f08cbb1142 0x28cc602860d158e 0xafa159caa10956)) (q (w 0x176e23486811a72 0x211c4268b310565 0x2a8459886ae8567 0x28843688847109a) (w 0x18344c388870c86 0xba45e283fc8c67 0x34045198c050a3e 0x18cc1988e331682))))))) (q (q (q (q (q (q (w 0x11a421985db055e 0x1b7c88e43fd800a 0x1abe161895c8c6b 0x1b421fec72307fa) (w 0x243c4dc89cf0566 0x6c27e83fd112e 0x1423484330e46 0xff63108d148567)) (q (w 0x439471984671a71 0x278c368884d148a 0x2652159c5db0566 0x119e306801b222e) (w 0xbec1e890072265 0x24c1fe888b1206 0x2d043068d05180a 0xb0c23384710e46))) (q (q (w 0xf4615980050576 0xf444cf82ef053d 0xf4600282b30e46 0xf444cb8efb139d) (w 0xf461598723000a 0x44006800f1001 0xf44513829e801b 0xa7e39180050566)) (q (w 0xec4651833101f1 0x1439186348567 0x3e4226908d0a3e 0x4ec01c813d072e) (w 0xa7c1238489007a 0x3cfc59782b487a3 0x4e45758e1f09be 0xfcc01c86d502fa)))) (q (q (q (w 0x24d215ac03d0912 0x449482d4467858a 0x1834682846688d3 0x267c1778fc688cf) (w 0x1b444238aa108ce 0x1a2401c870b1a76 0xf42448723056a 0xa7c002824707a2)) (q (w 0xe41cb90e4856b 0xf4601e84890276 0x262470f8b2f1e7d 0xabc36a817d0272) (w 0x119e24483f30072 0xe43858d3b1e0d 0xad41e884670d12 0x1c8c14f8489007a))) (q (q (w 0x2b54257429f848e 0x18cc4c142b5a292 0xcc438843d1855e 0x12bc21983d108cf) (w 0x3b7215ad149056a 0x119c8a484af1d2a 0x91c002829f056a 0xa7c23390e4856b)) (q (w 0x137c8b542b5856a 0x408422783d19c3e 0x1c44386803914aa 0x452423382b50912) (w 0x445a15ac29f048e 0x12be157897d11ba 0x12bc2edc91101f9 0x1415a829f048e))))) (q (q (q (q (w 0x4400783f6895f 0x24d41538966801f 0x146488f857887ef 0x18ce225844f00fa) (w 0x1b7c3868e95220e 0xad414f84af000a 0xa7e319870c800b 0x190452e81ed05cd)) (q (w 0x208419a813b0e2e 0x27d44f7835d10be 0x27ec1238aa30e46 0x330a15ac0050e3a) (w 0x2744238898d04da 0x6c682885d1386 0x27bc39189f50c1a 0xd76002871d13f6))) (q (q (w 0xd7481986410b91 0x2684682885f1662 0x1c8c4fa860d056a 0x1438e89fb13de) (w 0xc64597898c856b 0x4ec70f89a11e7e 0x46c344817d0272 0x183415a803d0daa)) (q (w 0x1c8c38e89f513f6 0x91c0028aa313de 0x18342e086e48273 0x1c3433689f505de) (w 0x9b42d889fb13de 0x24448a489a1131a 0x11c41238aa30272 0x6c00289c313a2)))) (q (q (q (w 0x27ec83e89f4856b 0x279c2c4879b10ba 0x274423889ef056a 0x9b42d8801b1386) (w 0x45244d08911131a 0x141238aa30272 0x3d2c63b89b286bb 0xa41568945031e)) (q (w 0x270c4e882b513ce 0x24444c6826d0036 0x2a8c09c91491342 0xa61ae8005048e) (w 0x4e401486d50e21 0xa600282471546 0x41a209cc45500dd 0x143c4504247800a))) (q (q (w 0x324215ac60d16fe 0x28720a2c167028a 0xad45bf8041030e 0x7c40a241679976) (w 0x59a15ac2cf059a 0x217440b806f0d1e 0x1834682885f1662 0xd2c16082b504ea)) (q (w 0x1e843a4895f04b6 0xbbc682885710c6 0xc5c12383311342 0x248c47386810e2e) (w 0x6c01484331386 0x27ec39189f50c1a 0x59e00289ef0e3a 0x1d3c0ca878f14c1)))))) (q (q (q (q (q (w 0x2c7c17d8fd10d36 0x71c6028d051b92 0x2174296852b08ba 0x398c409882f103e) (w 0x18342198cb30f36 0x656321858908e2 0x20c40e38a61210d 0x2fac4098bcd103a)) (q (w 0x1cbc1ca86430c1a 0x24c17d874f0f1e 0x239c123cc0507fa 0x654136826f04e2) (w 0x27ec4e8816713ce 0xa439189f50e3a 0x248c00d89c313de 0x1b7215ac005114e))) (q (q (w 0xd76729858b166a 0x162c0ea86230755 0x71c598885d179a 0x1834321885f1042) (w 0x20841ae88ba83ab 0x217442f8817179a 0x239c27e82b506bb 0x9c4321860d0866)) (q (w 0x59c4f3819504de 0x27d438e89fb13a2 0x270c4f780290e46 0x1445389230036) (w 0xde40f681c6856b 0x20bc4d082e9103a 0x96c5b38f2f16c2 0x190c15a898d12be)))) (q (q (q (w 0x27d4306816713ce 0x27bc38e89fb0e46 0x204c5f54167800a 0xacc1c489e70786) (w 0x1f4385813d01f2 0x27ec39189f50052 0x122400289ef0e3a 0x423201ec167007a)) (q (w 0x217c2b58821224e 0xfcc68289e708d2 0x59c01e83971342 0x1c744fa89fb0c1a) (w 0xa400289ef0e46 0x2b5435e9134807b 0x239c453824681f3 0xb244e889e71246))) (q (q (w 0x27bc4e189fb15aa 0xf434880f9000a 0x239c0ea801b0052 0x65413782710592) (w 0x27ec56a89d113ce 0xa401e869101f2 0x248c00d89c313de 0xa7a0b3c005114e)) (q (w 0x26841368e630a3e 0x18344f3858902ce 0x27bc34880f913f6 0x11c4014803d15aa) (w 0x6c00289c313a2 0xd720b3c005131a 0x654682827504e6 0x27440b384671342))))) (q (q (q (q (w 0x248c47388a709fa 0x279c32184331386 0x27ec306801b15aa 0xa401e869101f2) (w 0xf4207cc00513de 0x4084227845108ce 0x1224388870d1ebe 0x2b5403e869101f2)) (q (w 0x27d207cc029007a 0xa400280f91d2a 0x3ad488a4005807a 0x44644be40299a3e) (w 0xa401ecfc1055e 0x1c8c76e80050e3a 0x15ac6f2838281f3 0x59e5758e1f09b6))) (q (q (w 0x6565d983370d7d 0x1ada0eac67f2261 0x24e2123c1d5032a 0x20ec19c82c52226) (w 0x24ea14fc1d50036 0xb1432b8f2b0d72 0xa6214fc29f03aa 0x3d1419c864116c6)) (q (w 0x91c14f86c501fa 0x91e00280f903aa 0x12240b380f70071 0x91c0b3c1d5032a) (w 0x3eb207cc00501f2 0x2f7487640118022 0x297c7e8850d0a3a 0x44a123c4010cfa)))) (q (q (q (w 0x1454061856f0ad6 0x446c3658e5f168a 0xaec1628979128e 0x19f45cd84010e46) (w 0xa7e38e824700fa 0x446c3658bf317fd 0xa7c33e8b9b0802 0x3e412387230e3a)) (q (w 0x1b2c50d429f800a 0x2aa4304851f1852 0x211c55082b39a0a 0x122475f42b58da2) (w 0x267c15a89f686bb 0x1c7407c8247053e 0x3e9a07cc0050e46 0xa7e29b8d07083a))) (q (q (w 0x3ab420387111bc6 0x347c02c8028856b 0x147426d8dfe8053 0x176a02ccaeb1c3e) (w 0xad4014803d1c9a 0x6040bf80588053 0x122438883df0072 0x1407c8028807b)) (q (w 0x16687c8edc8053 0x244438686670021 0x3e401480591c9a 0x1407c8e4f000a) (w 0x1468f85768023 0x4483440298022 0x229c30d81d280b3 0x279c4fa892311ce)))))))) (q (q (q (q (q (q (q (w 0xbbc4fa8641204e 0x57c88840f982ca 0x213a0e9c2850512 0x2adc2d78c5f0336) (w 0x1b9451d8a4510ba 0x160430d913d1f96 0xbbc4fa8923114e 0x2a8c0b289d113ce)) (q (w 0x6540ea81670c82 0x270c00280592066 0x26844fd801b0e46 0xa6008871d0052) (w 0x26844c680f913f5 0x2a8c19a8339053e 0x1c34388867f0cce 0xf44e8801b1386))) (q (q (w 0x440148005122a 0xcec39183848053 0x1fc386871700fa 0xa4123867d1a0e) (w 0x1e5473b403d800a 0x46c39d820d05a2 0x14741b78275112a 0x168c3cd819b1436)) (q (w 0x186c89e8ab70d96 0xf44f3911b0b02 0x217442b88170f42 0x274417782b308e2) (w 0xc5c391835d13ea 0x26845cd89fb0e1a 0x10041238d070e2e 0x239c4e180290cfa)))) (q (q (q (w 0x142ef8011114e 0x2d9c4b040058036 0x3ed45d08837105a 0xc54236873513ee) (w 0x89438686410eea 0x14390801b006e 0x44ec3b885f48023 0x183436b899f0ba2)) (q (w 0x26543ba899d133e 0x1c3401b846d0c82 0x6c00282250e42 0xf61d989c08053) (w 0x256c4a888171975 0x1666828f2f10ba 0x16207cc5831f89 0xf47da81678ba2))) (q (q (w 0x1c3432080110052 0x89418a846d0e42 0x6c00280370eea 0x262c07c89b0832b) (w 0xf40ca89ed1f26 0x11b439a85d11f6a 0x1c343208775062a 0x1c8401b80110052)) (q (w 0x2fa4002801b044a 0x59c2e34011800a 0x20452a860d0d96 0x1aac006800f1c86) (w 0x4448891010d4e 0x8943ba83152132 0xdc56a824b08da 0x1c8438686410036))))) (q (q (q (q (w 0x18f44e14005800a 0x6f43c387da801b 0x10d42f4400f8082 0x6e3228db28023) (w 0xa626580f10071 0x1bd401cc54b000d 0x278201ec7270dee 0x3b6408c408188e6)) (q (w 0x289207cc0cf09e2 0x27520b3c09b0296 0x11c44e441959162 0x14044f741d588e6) (w 0x2b62106c9f513ce 0x127a123c6d1150a 0xe6a14fc9c718d2 0x318425e80e70002))) (q (q (w 0x639f87c108e2 0xa6a073ca59093d 0xdfc25b42b3980e 0x3343788007056b) (w 0x2ac442b431599d2 0x1bd41828a508677 0xde6393835d8dee 0x3c7a1c2c3cf0049)) (q (w 0x1a5c70d821303d2 0xd3c1cc41e994da 0xe341c88a10869f 0xe6e0798f96872f) (w 0xeae37c863114a1 0x38121d9c72714d1 0x147c6cd43c38c3a 0x330472882e0879f)))) (q (q (q (w 0x634065810e87a3 0x7545bb418d81de 0xfce18f898487bf 0x26aa203c5231f75) (w 0xf7c4dd89d908be 0xdd44da441d9392 0x11a6695849f08bf 0x2762257c8811391)) (q (w 0x415a280c9df0c22 0x26e2286cc39149e 0x10720eac3df03aa 0x5fc69043df8a02) (w 0x263a20ec2e505be 0x1824372450f9b6e 0x31a400281d48aef 0x215405282da8b63))) (q (q (w 0x170624286cc814b 0x27822e4ce350fd5 0x2a2445445db844a 0x26c67e462390ae) (w 0x9f467d87b68c67 0x1cf43b68633017e 0x8640a5841b0e9e 0x11cc69686e30936)) (q (w 0x12c20a5caa1151a 0x5740c942199dd2 0x1c020aec5730af6 0x2d2a13ec36f08ea) (w 0x136c55e441b95be 0x15ee215890888eb 0x18ce02e81ff1d89 0x3a4a31ac5470961)))))) (q (q (q (q (q (w 0x1cac60140fd81fa 0x11e42ab8c128caf 0x2b242ab87c68d13 0xeae51783aa8d1f) (w 0x52425e835307dd 0xd720a4c4790aae 0xe437b435d8756 0xee21d5c71d1ada)) (q (w 0x185c371469b807e 0x182c4d746a78a56 0x24dc156897e8d57 0x1ade65d89888d67) (w 0x24e44998fc51269 0x31041b085c68d73 0x5860b082868d7b 0x10bc6bb822100c6))) (q (q (w 0x1afe18186f70df2 0x18c65880a70b19 0x10bc00981610952 0x58618186f70df2) (w 0x1afc002853d0119 0x1c9c18186f902c2 0x16361ba893682c3 0x270235fc07f0685)) (q (w 0xadc4ab46d5a0a2 0x1be42a684a88e17 0x1cc619c80fc8e27 0x3f21b3c4dd06cd) (w 0x11e441147359c9e 0x1c0411e87048ecf 0x1e1e3d788568ee3 0x1e262ab8b050015)))) (q (q (q (w 0x1e7e0058a7b1591 0x18d23d4c4731cc5 0x78231ac0cd09d6 0x9b44c141e18346) (w 0xab449f47ab932e 0x1dd449f47c7930e 0x1f462c185811282 0x277a3efc3a7118d)) (q (w 0x19bc07e47f58aae 0x148c4f046718ce2 0x1fe627b8a748fef 0x27fa400c5231e99) (w 0x1dc07e48038dc6 0x1e2203ac07500f2 0x19144fa407788f2 0x18ee700863a80f3))) (q (q (w 0x123e248848f00e9 0x124633c867b01f9 0x1e264a486451281 0x33e06785490961) (w 0x26822a4c3af0991 0x20164fd89fd212e 0xb92408c7231d29 0x2b7c6954835840e)) (q (w 0x6fc18948379b9e 0x20e6144828710aa 0x166431c824303c5 0xa6414d80eb00ea) (w 0x1c0489683170c82 0x20ee39590470e0a 0x3794421ca3f00e9 0x31e0638074909f))))) (q (q (q (q (w 0x219e19a833301f9 0x360a438cb110ded 0x5fc1a148738c96 0x26b2440c2e505be) (w 0x22564d889b5042a 0x18ea452ca590941 0xab449b454b8a96 0x33d402b854a9153)) (q (w 0x19f42258b1119d6 0x13dc68387111fe2 0xe4389454b807a 0x9ec78f40399d56) (w 0x187c0f4427b833e 0x9ec2d341e99f3a 0x148429281e919de 0x45213dc19f0b02))) (q (q (w 0x349a456c4f1019a 0x122c03a48b7865a 0xcac75e48c3891a 0x54c068848109ae) (w 0x38a416f82e502fe 0x101226bc285050e 0x181e3008607084a 0x231e365848b0912)) (q (w 0x20d4469c0d1050d 0x1b3424088d79186 0x30b226bc4d70b26 0x113c30248dd8cf2) (w 0x1a9247ec6cb0c02 0x27ea480c17b00ae 0x1a9202dc6d700b6 0x182418b8e670a3e)))) (q (q (q (w 0x1c0a352c17b0c82 0x190430483171d06 0x242436b8fa89213 0x242635086a300b6) (w 0x242419786a51349 0x16e35086a300b6 0x240402d82e50679 0x199c33480fd02fe)) (q (w 0x16e314866b0be6 0x1e7a19ec07d0d7d 0x250c4c589cf01ba 0x258c21d806e8c53) (w 0x1a5221dc691047e 0x1b8a333c64d21ae 0x19ac07e46a199ba 0x165c62046698cd2))) (q (q (w 0x1ecc3d3466b802e 0x5c1b28eb28d47 0x1a4438786ac8d4b 0x1afe3908aca8d5b) (w 0x1e9e36b8dcd0bb1 0x271c3258eff1381 0x242626e913e9203 0x3aac38980570079)) (q (w 0x21c618588709223 0x142248ac6411459 0x32d2351c2d50d46 0x24664d889af2116) (w 0x25744a78de912b5 0x28262ab88be9403 0x25622c6c58d1271 0x18444ad4a1b842a))))))) (q (q (q (q (q (q (w 0x287e5c78830943b 0x232510c5831e6d 0x7d2511c6fd2096 0x1e4451081b70366) (w 0x29746d983e9141e 0x182c5b3882f103a 0xc8419188c111f6 0x314a510cf43171a)) (q (w 0x28844b78a2306d6 0xb0c7a1897712ce 0x272c2ab89d69443 0x20604089c69447) (w 0x28964d2826712f5 0x266c4c98a0d1329 0xfde1fb897c9453 0x2552057c0af00e9))) (q (q (w 0x28ae4ad89511cde 0x252a518c31d1331 0x1cc251bc94f04ce 0x2652480090e1e) (w 0x26244ad82b11281 0x25bc239896a947b 0x29061588984947f 0x22224b2d06b12c9)) (q (w 0xa8c49848898562 0xda444c9651112 0x2df42e687251672 0x22243928a68948f) (w 0x1c2e385896e9497 0x293627487250db1 0x293e4e58bd91399 0x294e49c84731279)))) (q (q (q (w 0x29564ab847312a5 0x295e4eb84731379 0x2f7c52982bd14a9 0x291c526872503aa) (w 0xf645d282da94a7 0x2f7c5298a3f1c5e 0x29340ea846f0e4a 0xb6e5be85cd148e)) (q (w 0xf6616d8a4d2281 0x11cc51fc2ab1309 0x293452a82db07b2 0x7ac51b42db948e) (w 0x1bcc56c83c114de 0x2b1c1c983750b02 0x1fbc52287c90fd6 0x36fc2ab90a3169e))) (q (q (w 0x23b45be85cd05b6 0xaf4534893c83d7 0x42ba1ecc95712de 0x291c39283d903d6) (w 0xadc160893083d7 0xf6639281eb17be 0x1f745df88ed146d 0x252c49780bb093e)) (q (w 0x2f7c1ba858107b2 0xf6616d872503d6 0x25c44ac82bd127d 0x2f7c5be85cd07b2) (w 0x7ae77f872503d6 0x7ac1ecceff1f0d 0xf620f5cb7d0ba6 0x1cc21eccb7d0ba6))))) (q (q (q (q (w 0x1c943878d3d1492 0x292a0f5c1eb16fa 0x7ae0f586f39dfe 0x1e72387c765125d) (w 0xadc4b7476584ce 0x24045d789c6925f 0x160484f89b90d5a 0x1c9452689bb137a)) (q (w 0xb6c5238b7d0b9a 0x7ae1ec86f303d6 0x7aa16dc2c11269 0x98a0f5c7251596) (w 0x164c1228c8f06be 0xf661f48ef284c7 0x1ab67d283b1164d 0x19f633e867f01f9))) (q (q (w 0x80e4618203118d 0x252a33fc5811015 0x24c2379c2b90582 0x2522392c6f32072) (w 0x426c4a5403b8076 0x25d2480c9751d42 0x141a51bc973171a 0xcf446347878f0e)) (q (w 0x1204246839a918f 0x94730839b89ca 0x941cd90a90e4a 0x3c4267439b8e4a) (w 0x123619a80fc81e3 0x92e3888ad50496 0xc32523c727067d 0x57e0af82270506)))) (q (q (q (w 0x291c002808d1cb1 0x17c5888442861b 0x16542cb80749493 0xc34393813e9497) (w 0x7ac5238005011a 0x291e5c68950861b 0x26441368d591eb1 0x27cc4fc89a50b62)) (q (w 0xc3629b830c949b 0x292a1f0c46107c1 0x3ee4459407180e2 0x16aa459c9f313fe) (w 0xe247864a539906 0x296e27486da94ab 0x2f4a52aca551725 0x2c5c4614a718ba2))) (q (q (w 0x2da4539c0f318f2 0x15bc5f84a8592ba 0x13962728a879b76 0x2a8e13281b91729) (w 0xa1a558c2b712b9 0x35c5644abb8616 0x2340c88838957b 0x148c05889db0232)) (q (w 0x3e4c1ba8ba7093e 0x29ac54289cf1382 0x29a439389f71362 0x25d464e84f7004a) (w 0x391c52941199562 0xba4320836b195a 0x33a40d8868f096e 0x292c14480d70ade)))))) (q (q (q (q (q (w 0x216c4568bf113b6 0x9408c83b7019a 0x327427b872713ee 0x2a144e78ab112ea) (w 0x4665348a6b13f2 0x944ed8abd0229 0x273c64e83b7019a 0x2c0453589f9150a)) (q (w 0x13dc7eb81190fba 0x22742c982ea90b7 0x34b44ed808d133e 0x25d450b82f90c12) (w 0x270442e8a6b13f2 0x94c0c5834a85d7 0x1d3c3a8875b0ef6 0xbbc45f852b0ac2))) (q (q (w 0x228c4cf910b063a 0x1f74544891f11c6 0x359404987e70e92 0x1102129c7e110ba) (w 0x155c291800b0646 0x94c04689db1c1a 0x3e4c55a82eb12ba 0x1c9c4fb885b1382)) (q (w 0x16b4080891f11c6 0x29ac4fc8a85139e 0x28ec3ee8a8914d2 0x4643f0885d0fc6) (w 0x1be42a884a8811b 0x28bc53386f48233 0x323208cc119060a 0x23f4300868d1ef2)))) (q (q (q (w 0x21f403a86cd040e 0x4c0758dae84a7 0x27dc3938c3681d7 0x133c1c2910e85d7) (w 0x3cc14d8b1922fa 0xe1627c90b1226e 0x20e425b83d701f1 0x147c29189c1019a)) (q (w 0xe144e785571ce6 0x267c06089750db6 0xe1617586df09f2 0x276c128c251006d) (w 0x13e404686db070a 0xe164cf80c112ea 0xe161c28a6b13f1 0x31246d78b191ef1))) (q (q (w 0x38b2254c4f901e6 0x6ac14480cd006e 0x6ae14e8daf0346 0x81c1298b5f035d) (w 0x205c83889ed10fa 0x5c4f2886b10d2 0xa5c8948b72835f 0x2f344f281af0392)) (q (w 0x21a483889ed10d6 0x22dc2308b24835f 0x41c1ad814107ba 0x6bc42a80190196) (w 0x13144f683890656 0x21ac43487ed20e2 0x29ac4fc85571076 0x6ac07780d701d6))))) (q (q (q (q (w 0x9444ed84790db2 0x12a44e784f90db6 0x23417586df070a 0x6689b895d0da6) (w 0x32b41be8d850bfd 0x41e27886da81d7 0x6600c808d2319 0x3fc24084e517bd)) (q (w 0x3e403140ff804a 0x16246598b5c8357 0x155c2fb800a835f 0x1b8c24b85a284a3) (w 0x32541f742538d86 0x136c58c42eb8a16 0x125e2388ab4870b 0x95619382551559))) (q (q (w 0x139664b889900e9 0x26f227cc62913b5 0xb044a445519eae 0x13e627c89f88bef) (w 0x1d2314c5571de1 0x1cd23bdc8791122 0x1c8484c83350666 0x393419c87348fcf)) (q (w 0x2d3c06e89368e6b 0x20e65d5906f097e 0x20ee05880d70229 0x3f9242dc0191285) (w 0x2c5243cc701117e 0x21f623985210826 0x11cc29083711629 0xd04126820286e3)))) (q (q (q (w 0x138c26742039f46 0x148c4a944e3874a 0x4c07d489d92ae 0x4e009814081f7) (w 0x1d200ac0150281 0x29c03a4095812a 0x5062438074814f 0x1d2054c0a900e9)) (q (w 0x4f403a40ad815a 0x30e0618074827b 0x1d2062c0c500e9 0x4dc03a40f581ea) (w 0x4ce0998074826f 0x50203ac0c900e9 0x19dc5e440c9890a 0x121e0028ed68283))) (q (q (w 0x1522525c8c31aa1 0x7c0b3448b8916 0x15262c0866682cf 0x3faa333c4b91071) (w 0x14c0f448398dfa 0x7a606486cc80a7 0x312a2dcc5b903ba 0x16dc6ee4a8589be)) (q (w 0x2ab60f5899e8b6f 0x1c42558c2b912cd 0x34aa55ec71d0e6a 0x1c0a0a5ca8d0296) (w 0x2b3255fc6530642 0x2afc3ae8acd8646 0x20a668c88288ebb 0x1d3c01386590e05))))))))) (q (q (q (q (q (q (q (q (w 0x3aaa353c0930d4e 0x6dc6314adf8a3e 0x2dc44a74ae38c3e 0x265c5ab87e31476) (w 0x2bb653486bf126a 0x147c2a38967132a 0x1c744ce86f5007a 0x2672577c1eb133e)) (q (w 0x7ac4cf871d15da 0x2bb62a389950a3e 0x259a57bc7e5174d 0x10bc02b8aed0c76) (w 0x15e24b3caef03d6 0x1c535842919d6 0x2c444b3813f0df2 0x259e0f5871d15de))) (q (q (w 0xdd4576caf7101d 0x26822fac9930bea 0x259e4a789670586 0x148c3258aad1345) (w 0x155c2c08a351b96 0x1844584899c955b 0x264c239899b141a 0x26540f589a30a46)) (q (w 0x28a2577c0371332 0x26542398e5d0a46 0x2af401e83f69453 0x2834304860b133a) (w 0x2ac21fbc99508e6 0x147c37a89671b2a 0x1c64535893507ee 0x2bbc4cf8a291346)))) (q (q (q (w 0xdc4cc899b1326 0xfdc2798d4a87ef 0x30446e689a287ef 0x268a37ac4f3049e) (w 0x13741278c111526 0x1bd44c98aad132e 0x26944cd8999132a 0x1ee41fbc03707ee)) (q (w 0x93c4cd8c111346 0xfdc6a683f709d2 0x1bd639a909887ef 0xb6a39ac55f1565) (w 0x1d7249ac94f14d2 0x1d7642f886d1aca 0x2b34070874710dd 0x194c5078cfb0ac2))) (q (q (w 0x168c89d87510e9e 0x1d7451d8b3115c6 0x14b42958e5d1812 0x1c9c39089a3134a) (w 0x240c4648375126a 0xfdc10d899f1116 0x253c4cb84951f1e 0x123c51c47479326)) (q (w 0x26746bc89988ebb 0x26944d18c530a46 0x86c4cf890906ce 0x26721b3c3f7129e) (w 0x1afc75589a518a6 0x253c10d899f0e4e 0x16dc5c546bf87ee 0x266424484090992))))) (q (q (q (q (w 0xd9c35f89a30a46 0x13744c9851f06ea 0xd9e1fb8fdf0e8e 0xd9c2dbc5d12285) (w 0x226403a436787ee 0x1d1e2408a388d7f 0x366c1b58c53133a 0x253c53a899f0a3e)) (q (w 0x1b641fb8721134a 0x23261b3899509d2 0x26541fb85950b81 0x33a416d490986ce) (w 0x17444a783810792 0x3f7c36c87270db6 0xfdc1b3899509d2 0x60407d49099212))) (q (q (w 0x266614c829d126b 0x32406685b98b72 0x232448484ad096e 0x13a48a38fdf0db6) (w 0xfdc28f8367132a 0x12b42dc80c886cf 0x58a2dcc6db1b36 0xa1c14486f1037e)) (q (w 0x1d20b1c0c9094a 0x12967ba86cd0b2a 0x1b642dc81630966 0x7744cc45b987ee) (w 0x16e627485b88de3 0x33425b81630965 0x58e2dc84f1187a 0x3e403187270791)))) (q (q (q (w 0x281c6748025044e 0xe022dcc853187a 0x70c00b86f10af6 0xa24143822710a6) (w 0x15ee1fb85b902c6 0x58c2bd84a70949 0x129e442816387ee 0x129c2bdcc9d01fd)) (q (w 0x58e7ef83f702c6 0x29d2253c59309c9 0x86c1fb44e589d2 0x242639380389193) (w 0x1f8442e90ff1346 0x23241b38fdf0936 0xdd42c1899d0d86 0x16dc0b189951326))) (q (q (w 0x24144d14a2987ee 0x23244cf83670e4e 0x58c4ca89931f1e 0x1b346c48fde9347) (w 0x1cc4ce81b10b26 0x268c53483750bea 0x23244cf836707ee 0x264c4cb8f8f1452)) (q (w 0xb6a0b1c163132a 0x25f40b1894f14e6 0xfdc2db83f71dee 0xb6e17c8d2c82c7) (w 0x2a17cc55d1c1d 0xd9e18b86d11516 0x2a021fbc4eb096d 0x391414c45f58cba)))))) (q (q (q (q (q (w 0x2b9432e8d249193 0x10ae21583809347 0x1d3c1e181bb0b55 0x26fc6e789d89453) (w 0x2ac0be801494d7 0x29d40be801294eb 0x29d6308894082fb 0x251e4b082c1128d)) (q (w 0x251c50e82c114e9 0x2a2e8cb8fb494eb 0x17ba549c72b1879 0x287453a82c31516) (w 0xb0c8cb85ee943b 0x29d47da8a1d12c2 0x23d62b088f4943b 0x2f5a0a5c5230295))) (q (q (w 0x45a53ac52308e6 0x2a2e07784f7031e 0x172a556c6df1439 0x2c9c07a82970b2a) (w 0x2ace6cb8ad29563 0x8ee2d9823b0b5d 0x11e42ac80db097d 0x16ce3958c0a81b7)) (q (w 0x168c371836b079d 0x1c421e7cac71542 0x2fdc6c1448d891a 0x3d6c5974ad396ce) (w 0x81c2238f7901fa 0x1b346b380c91b56 0x13c73b4ae58b26 0x1e4416782d10316)))) (q (q (q (w 0x1bcc0a28e8b0ef2 0x19441a5875b141e 0x240418e825b159a 0x1e843a483272122) (w 0x230442b88631512 0x3044b6894b11f6 0x33ea379c163210a 0x1f842d1849f0166)) (q (w 0x1bcc6824779902e 0x42140b18fe30c36 0x24065fe84c48de7 0x2832125c7210495) (w 0x2bde2918aef955a 0x2bf655685231cd1 0x2ab41ba8e910dd5 0x3d3454788a08dd7))) (q (q (w 0x2622547c3750c22 0x26264d789411a1a 0x2e5a547c523151d 0x30544f240ad815a) (w 0x2bd44ec4b05939e 0x1b7c2a885231392 0x2d54582890515eb 0x27346e889ce960b)) (q (w 0x2a843d886671392 0x2c365aa88131032 0x2c12577caef1395 0x148c3a04b05961a) (w 0x26c44d5860d0cce 0x2d5458289af1352 0xcc427b86b28e83 0x1f1a582c4f32132))))) (q (q (q (q (w 0xcc45828a3d08ba 0x92c84c87e709ee 0x42e08589be88bb 0x11744d48af515dd) (w 0x13a42d880050216 0x19cc3f386410dfa 0xccc07e87210e1a 0x92c26e9099066a)) (q (w 0x30544d8445d89e6 0x137422e89cf13ca 0x19cc320824b09e6 0xccc07e87210e1a) (w 0x273a22ed099066a 0x15445194a3da0ea 0x28ca577c6df13c6 0xe4c26084af09fe))) (q (q (w 0x37444d544ff947a 0x183445d84ff134e 0x28f4577881d1312 0x37444e644ff9542) (w 0x28f427f89c91372 0x204c40c8aa10f62 0x13dc002874108ba 0x137427485b109e6)) (q (w 0x1f9c198824b0dfa 0x1c8438686730c82 0x426419a833301fa 0x18241328a9088bb) (w 0x274c0b0837912da 0x27244dc89cd1306 0x137427984e91352 0x3ed422f8e6a84cb)))) (q (q (q (w 0x13fe4e289e9136a 0x39b45a880bb127d 0x28ce71e874186ea 0x26f44d380911301) (w 0x15e428f907b1466 0xde43048b1119d6 0x1413284ff02c2 0x13a42d884f309ee)) (q (w 0x112c19886fd09ba 0x1c8438686730c82 0x426419a833301fa 0x1f9c125887b08ba) (w 0x28f42c08bba8123 0x40ba125c9e51316 0x1bf426e84e90b62 0x9963f5809102c6))) (q (q (w 0x30541df86930b45 0x25fc199c3750726 0x1f2452282651302 0x13cc3f587ef158e) (w 0x263a132c58109d2 0x1adc7a6890d15be 0x2b1c54687b7101a 0x1b0222ec3750b02)) (q (w 0xf0460a81030d26 0x11743e28813077e 0x24cc1ba83930982 0x40e2c0898112fe) (w 0x40c40984fb1151 0x1bf42d8824b04ca 0x137427484f709e6 0x2440b180050e42))))))) (q (q (q (q (q (q (w 0x994081826d0f6e 0x58c12587210b02 0x13a437e85b10122 0x1426e84f709e6) (w 0x21ea081c4f70f8e 0xdd41368cd91612 0x26b44de89870aa2 0x58c37e85b1000a)) (q (w 0x2dac00e424b83d6 0x6be1c9826d035e 0x6bc4c08a8f131d 0x5c43af83b90e9a) (w 0x8ec74b8a7d095e 0x199c2c083930982 0x2c244c486b3196e 0x143e287eb1026))) (q (q (w 0x7ac34886fd0b62 0x996817897e835f 0x16c41368b091e21 0x40c12581af0dfa) (w 0x13dc279809102c6 0x20021dcc4dd09d2 0x26044c2898f06ea 0x6bc54682650772)) (q (w 0x40c0f5824b0b02 0x16c427984f7000a 0x2440b186fd09d2 0x148c554410389ba) (w 0x8ec57e8564835f 0x5c460a86d51d2e 0x32dc43d83930982 0x7cc7a4423b8b62)))) (q (q (q (w 0x17e4731875f072a 0x15642918beb0c86 0x269c4d589af227a 0x8ec4d8888f120e) (w 0x1bf42d88005196e 0x1baa11dc2ef10f6 0x8ec4d689bd0aa2 0x1fac409900f05de)) (q (w 0x8ee7da80050f8a 0x58c5638e7116b5 0x2cf2125cfb510f6 0x26b44d785230c86) (w 0x168c1ba88cd1356 0x205c3f08aab1d2e 0x42c682885d10ae 0x27945a789b084cb))) (q (q (w 0x204c11d900f04ca 0x3ed412587c50fd6 0x16c4002887b1d2a 0x13cc21981630dfa) (w 0x1bd404884dd09d2 0xcdc19c80fd0e42 0x1d9a11dd0990206 0x26ec7c8896b04ce)) (q (w 0x25a2125c9bd134e 0x1d02132c9370572 0x208c4f189e50c16 0x41ea1dcc87b04ce) (w 0x147c13283b9167e 0x1b5c2a5813f0496 0x8ec0f5870d0c82 0x1c8400281030dea))))) (q (q (q (q (w 0x13a42d884f309ee 0x2440b186fd09ba 0x1c840f587a68207 0x4fc57b89d2827f) (w 0x1bf42d887210dea 0x144e484f31352 0x40c4e584e91372 0x148c849413f89ba)) (q (w 0x19fa11dc7ab1396 0x8ec4e9803d0c12 0x13cc4d486fd0b62 0x13a44dc80051392) (w 0x24409f87ab1396 0x1d9201ec4dd0206 0x2ec2c08375152a 0x24ec4e5803d12da))) (q (q (w 0x13dc08189a91372 0x137427485b109e6 0xf604881630dfa 0x1f444a0860b0d71) (w 0x16c427984f7126e 0x24437e84dd09d2 0x252a081c03d0eea 0x40c4b282b1054e)) (q (w 0xf423684f70222 0xce456a80fc8207 0x1c840818111866e 0x36b2081c03d2132) (w 0x21546c480a91e46 0x1644d8413f8d9a 0x6be0d781628477 0x21740d78ba108c5)))) (q (q (q (w 0x11a43f187e11476 0x24e41608952835f 0x215405883df035e 0x13dc00285110de2) (w 0x1bf426e84e90b62 0x86c27987750122 0x1b5a048c03d0206 0x40c10d87210a96)) (q (w 0x352c2888091007a 0x246126901a807b 0x2a742ec8a7303b1 0x158c09585a28207) (w 0x19443298817141e 0x39d4742885d02da 0x18b4578831906ea 0x23dc45e896112a6))) (q (q (w 0x4ae155895110fe 0xd2c3628145059d 0x205c3d087490b46 0x215c43186510ca6) (w 0x186c1ba8b7b10ba 0x263c4c0825b15e2 0x253428788ff118a 0x40425c812b12fe)) (q (w 0x143439381630032 0x137436c803d14e6 0x176401e8a73214e 0x148c5a4412ba162) (w 0x35644f08581035f 0x42c2125c9ff13d6 0x231c47042658bb2 0x164c36688c3040e)))))) (q (q (q (q (q (w 0xa9c155895a854f 0xc7c7338cb50c82 0x1b8c42b8a89007a 0x2d9c32082a68673) (w 0xce44bf894d0d6e 0x217442f88171662 0xce630d803d0dc6 0x276415386411855)) (q (w 0x227429183f3171a 0x186c01e82250672 0x29cc09580192282 0x3c407e433984ca) (w 0xa9c33d86790b76 0x29cc85884dd007a 0x356420389e081e3 0x3c40e28339138e))) (q (q (w 0x4ac112826514e6 0x137436c8727007a 0x151464c8f0c81e3 0x3c42408dbb1db6) (w 0x3c626e81032162 0x33c531817919e9 0x151421384dd0902 0x1762067c0f11932)) (q (w 0x120406784b3094a 0xf3c43440cf89ba 0x1b6a095cb130207 0x120473f84dd019e) (w 0x5e610a8e3a819f 0x33e07880cf0e49 0x1aea0e2c5231209 0x892069c0d31d0e)))) (q (q (q (w 0x2f3c56b42659bce 0x15643af42a790e6 0x196414043398aaa 0xa1a140c2f90eb6) (w 0x22821dcc0b105d2 0x1c9c1ae43bf86ea 0x120c44c884e879f 0x101e65389e887bf)) (q (w 0x1292213c005214d 0x281c37882890192 0x169482481b118de 0x21746ac8817019e) (w 0x27fc3068b4d1f76 0x27ac2c189630ba2 0x10ce4f989f91afe 0x11764a482c112c5))) (q (q (w 0x41fa231c6f11769 0x28ec4f0885f044a 0x33c4e38cbb0a46 0x26dc4ff89f313f2) (w 0x28ec1748dd888db 0x271c2d88cbb15c2 0x27cc2c189b713f2 0xba40d888b2894b)) (q (w 0x31bc2528ce9140e 0x10cc236845d0ad2 0x35fc4f585d113fe 0xf44f5443393f2) (w 0x11b62e890310c86 0x40c4236803d13e5 0xf44fc446d8ba2 0x11b623685d12062))))) (q (q (q (q (w 0x2732252cd7f13d5 0xef44df8c17019e 0xf44f989af06ea 0xfbc0918508895f) (w 0x1cfc50787d314ca 0x227c46f82f922ae 0x48e2c286c31236 0x48c29482f922ad)) (q (w 0x12bc2d185ab036e 0x2a243d7806f08b2 0x215c40b87ed1662 0x27cc4d7885d10be) (w 0x1e22091c9ed007a 0xba467484af8582 0x25cc09186e514d6 0x27cc15b86510ca6))) (q (q (w 0x27b44f8895b13b2 0x429a091c03d1f6a 0x11b409186450866 0xb044ae4123807a) (w 0x48e09184c190b6 0x3e3227dcaa312f5 0x1d6c3bc83290ac2 0xca623886c905ea)) (q (w 0x205c3bc8ae30e9d 0x14ac296832910ba 0xca61ba8e2b08e2 0xe241e08e710f89) (w 0xca44e684891cfe 0x246c44f88df007e 0xdd400289f312b6 0xca61128163135e)))) (q (q (q (w 0x294c2b081b722ad 0x14ac2968a271cea 0x250407889cd06ae 0x8941ba81630652) (w 0x194c328909503f6 0x27c44d7895b13e6 0x3ed431b846d13da 0x59a194c123000a)) (q (w 0x23c43b86e51912 0x9cc3f287cb10be 0x22841a3880f1476 0x7ec7c9837516a2) (w 0x191448f88e30b06 0x3ed431b90950972 0xfc09180051ece 0x216c23689b112ba))) (q (q (w 0x892047c3290c8a 0x18dc047899f212a 0x23e19486450246 0x39fc0fd838918d9) (w 0x216c01f8637212a 0x12244ae846d1362 0xca4322808f139e 0x23e40787cb0246)) (q (w 0x22841ba90951381 0x11b432289b1011e 0x48c19486371f6a 0x23c2198426811f) (w 0x1ee4047c123000a 0x29340b084fa8247 0x27cc2c189f90c16 0x59e18680811322)))))))) (q (q (q (q (q (q (w 0x48c0b380f10bed 0x12942e88963011e 0x1374231412393f2 0x356412f86d916a2) (w 0xecc3dc89c70102 0x182c2c181230e4e 0x27e44f984a50ba2 0x48e01e808f061a)) (q (w 0x256a047c3b3011d 0x39c2d341678582 0x1302073cac7151a 0x2502091c1230c8a) (w 0x23c091816782ce 0x48e07a84cc811f 0x97e393808f0dad 0x296a194c389182d))) (q (q (w 0x29ec6f74357811e 0x1bf42574427959a 0x10ce27b864512b6 0x10ce219808f0db5) (w 0x1b02231c2b910b5 0x13cc17188550162 0x160c04786db03f6 0x3e4c36f8fb513da)) (q (w 0x6481886f106ae 0x23c36d84dd0866 0x148c5218ac883f7 0xd5e00c8e8c85c7) (w 0x31ba0fdc43303f6 0x216c37e81fb0572 0x1c9c36b41fb8866 0x7ec12f89f688db)))) (q (q (q (w 0x10ac259425f8866 0x165403a86b48857 0xac44c844338b2e 0x1bc421981e8894b) (w 0x13362e48c9e895f 0x13ee002830d13fd 0xf4047846d13fd 0x148c2ed446d84be)) (q (w 0x2bfc22e44ffa0fe 0x23e01e825f011e 0x1b7c24a84ff1005 0x13fe4f989f90c1a) (w 0x103c1f5852520b1 0x36cc24d81ef03e6 0x203c40d87e514ba 0x23bc65d8375100e))) (q (q (w 0x58c2c1892b115e 0x37344db451182c2 0x27e485789f30a22 0x27fc4f08081011e) (w 0x13ee24a84ff09f6 0x1c9c27d8c0b138d 0x27e4255897a89f7 0x12ae27d89ff13e6)) (q (w 0x12ac0478105047d 0x27fc4fc89f30c16 0x2d9c4fc410589f6 0x23c4b1860b047f) (w 0x217c59889f313f2 0xcb407e4105820a 0xda255c2df065e 0x150c255433f867e))))) (q (q (q (q (w 0x1814227840489f7 0x24545bd44ff8c02 0x20d2288c2e90602 0x152e3bd8207145a) (w 0x152c2a8c17f0025 0xb422aac77b11c2 0x1d440fb831b023a 0x1f543eb878f0eb6)) (q (w 0x1a7c0d984130082 0x1e8455b8c8b0b46 0x215c32688171662 0x3cbc89e885d10be) (w 0x16040b182ef1a0a 0x22da08ec25b0c36 0x30c0f18037002a 0x264414c88e1019a))) (q (q (w 0xaac18b82891292 0x61c17e834b0582 0x1d6c3a881650286 0x104c02087d50fae) (w 0x1a7c21d86410c9e 0x218c5988749047e 0x24ac45788ef10be 0x27fc30d810513d6)) (q (w 0x61e4b189f904b6 0x61c37282e90509 0x2adc64585a30362 0x177c08e861b0b02) (w 0xeec4ff89f9020a 0x23bc457892b12c6 0x1cac393856912f6 0x4762db89eb1dfa)))) (q (q (q (w 0x217c417843b08ed 0x22bc08e8a3b158e 0x27fc30d89630776 0x3bf439589f90e4e) (w 0x18142e08d84823b 0x190473589eb0b26 0x32b41b589b7076a 0x47408280cf13aa)) (q (w 0x81c0648a38830f 0x1d485741f7820a 0x27ac735864106fa 0x3ae406484b103ee) (w 0x27540c381ff040e 0x186c36f84e9019e 0x1a44082811d136e 0xd6c366418786d6))) (q (q (w 0x4740c3810d008a 0x2040e289e0808b 0x26dc06789c7044a 0x12ac20e40818d22) (w 0x81c12d8b7b05d2 0x1a4408289630ef6 0x1fdc715410d8c82 0x4340c3c9c7044a)) (q (w 0x164c33c808113aa 0x47434889b7020a 0x271c112824a821b 0x2f34418823e83ef) (w 0x7dc78689d5182a 0x4344f5868d08a2 0x258c30d86df0c82 0x43608e8691136e)))))) (q (q (q (q (q (w 0x1a442ec8a5b03ed 0x13fa0fbc6df023a 0x17c02e82070c7e 0x412c2aa877b1122) (w 0x43211fc1050dbe 0x27540c3823f0cf6 0x1140fb85930102 0x47434889b7020a)) (q (w 0x17642dc85f6808b 0x258c2b4897b0db6 0x13a4022811d0d22 0x474078845c8103) (w 0x6c40e9410d8d22 0x3cbc4bd8a530c82 0x35640b1856905de 0x278401b81050b26))) (q (q (w 0x271c4ea8e2b0a46 0x186c0228081021a 0x1b7c08e89b712c6 0x1bc409f40458d22) (w 0x1c9c48890ac8103 0x4144b1804513fe 0x23f427d40458d22 0x2244064820709fe)) (q (w 0x190444641058d9a 0x11410d89f8821b 0x6c42c08072827f 0xae44bd8e2f1ab2) (w 0xdc25289e10a46 0x16c44a4813f13d6 0x4744b184dd09ee 0x1144fc81eb13fe)))) (q (q (q (w 0x27e439586d9138e 0x1144fc85b3008a 0x34b41dc8d2a808b 0x34e069860080e7) (w 0x26e208ec48f0d99 0x3b3c27c413f983e 0x74e31483f2830f 0x7de29185571ce5)) (q (w 0x299211fcb0b1b9d 0x92e5a484a10132 0x92c206836f07dd 0x19440b58a0f0f9e) (w 0x1f8438087050ee2 0x1b8c42b8a8910ba 0x1ebc0b5c5070c36 0x1b8a18dc6a110ae))) (q (q (w 0xdf610a861b1eae 0x288c2ab821513bd 0x80c14c43b9832a 0x133c07980f71c3a) (w 0x333c11a83890992 0x80e02282c9063a 0xf7447e842d1b4d 0x11841d286cd09ae)) (q (w 0xa6418b8f79046a 0x38bc70e8e29034e 0x80c0b184a90086 0x1144f490b71496) (w 0x85402241a789e6 0x3c6c52b824a8407 0x1f5402083770816 0x1bc329875b141e))))) (q (w 0x1f8459887af16ce 0xdf442e885f10ae 0x236c2ae855b0c36 0x25644eb889b122e) (w 0xee40d382031eae 0x1d8c02280370776 0x34f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,31240734963913801979308961562466849871471302541318),(2,2089179),(3,139101912670389),(4,1153061709319905463),(5,1720444882751512638),(6,1117009269243183173),(7,1643068319514160961698552676130850),(8,109411845445267746617696335),(9,981874339568910491),(10,981891931754954907),(12,136905305038960),(13,1630372891680661578),(14,145138219417609),(18,1638537),(19,517250301749771223843806740208948506312708),(20,7969961829224957722777),(21,136355080093915),(22,1148518522038804630),(27,136904634491092),(28,140754468823221),(29,9372081028507381202968),(30,2089209),(32,1513254010252525640),(33,1245321),(34,17047691390),(41,61151708623732728287013357033615392772),(42,15089778950057228369924),(43,15906611389),(44,579416389288733685777194197051),(45,1085498917742534847),(49,13691617436),(53,7768472397363775633364575540346884),(54,14942214005766452543494),(55,1657386792527724585),(56,1040456322788065461),(57,14021056819406756864085),(58,959373385405841557),(59,572007186294161470),(60,9150665994297548857451),(64,69823804974953032328847512),(65,127008023158985),(66,1477298332434505745),(70,1121528264113987696),(71,136905305702511),(72,131405465510039),(73,208915598581789),(74,13020446739),(81,127242468005662085500534803),(82,954862637677740183),(83,106663500800149),(84,116011497177237),(85,106663500800151),(86,1053968769662337179),(87,7748506298356499398804),(95,10182836931263069331474),(96,131949918642229),(97,873797844385079445),(98,959373384130699413),(99,959373384130732181),(100,14295916706),(103,1121528263040737480),(104,116558635663509),(105,596759038729742039199466143952),(106,954862087519273109),(109,1540281106178498585),(115,15385399762888094793796),(116,873787398823288983),(117,623994324130717185556929380549),(118,968380583385440407),(120,1121528263040630937),(122,968380584794800279),(124,9187437914944326279304),(125,963859941059395735),(126,13825851550),(127,9187437925391364694169),(129,115763834675040477097328738),(130,5111751598851494458907069748011188),(131,136904768659609),(132,107603769972684008659157118),(133,886437612311621326650593574996),(134,1044962120432115823),(136,1153061707843100855),(140,1153060608600088763),(142,15168397474),(144,39556270272407705249198692711207071965139292962820),(145,65289927305006456960901282),(149,338961119039781621745892066631557757812791),(151,12765570287955625025562),(153,873801142919995547),(155,873801142920011931),(156,1657439569421631529),(158,986394983572717723),(159,8043744303014377939028),(160,1148547663124029642),(162,23575750731573682906464262),(164,2121229773485980881957366113818202117297943456858970914822),(165,1032479775053560347006257381380),(168,13209003790334295916614),(172,12148023453),(174,1153040265822584984),(175,103916332425365),(176,139104932552885),(177,16711630906),(179,15704719466),(181,258919540119640827959722346226534492574964952500060164),(183,12617996332616565383199),(186,129660762420795607546544150),(188,1035897741673111605),(190,119857237680279),(195,76775644964586711904616560),(197,1297054836638056472),(198,6752323569931961704584),(201,88521290514584),(202,9372081028507381710934),(206,1342104577746755623),(208,1153060607593382069),(211,42208100649957882785396111061933760607),(213,75263491502819907724320904),(214,1044962122311262411),(215,4612194979067458134084),(222,10773132750418941878306),(224,990910679170490528),(225,11544076450),(226,4612194975218764759113),(227,13355938164705535516714),(229,1612349146650714147),(230,1612358492499599401),(231,127006345191587),(232,1612350795918204963),(233,8043744286521703522367),(234,119861130461267),(235,10846928735012546469922),(236,1491124),(237,8560226109437932765336),(240,100067236438181),(241,126455515504802),(242,7896062250292635435159),(243,8892402629447102455981),(244,15168348322),(245,16980582641),(251,4686035994709265653819),(252,8633932013241286017178),(253,9187559541269309923439),(256,9408767322481753350302),(262,108208011521562439939194918),(266,69827377897575),(268,8117540287059636199510),(269,16712081639),(270,1053937981793280162),(273,4686036005155095937084),(274,136903896236219),(277,1135037410910306460),(278,1661890392088027209),(281,1085496718383702214),(282,9372081028507649409086),(284,54708505532547635824386089),(285,4868357721265689621921217565491259),(287,1724947384008138837),(291,66527366266918),(295,16712081624),(296,38387195211919061015928894),(297,14021128846213328314451),(298,38387564232380471254048809),(302,4686036004055584063548),(303,1121528264315101295),(304,107603031922717144818294820),(305,4827795387310923906688518142222511),(306,136904366055611),(315,1338782651207984607975840436764676),(317,2256099837304109972687403982880778324382570707791456026628),(318,567654461237022866989639338718088755544070),(320,963232807665753980870924042246),(329,231452701007907),(335,102768066577119801248350228),(339,4685981958111075426342),(340,8855491115353214140502),(345,12618428730958156587090),(346,8117540287063462060180),(351,1491065),(355,1058450378587398298),(357,3187055),(361,6369414459848786694579663816376346),(365,1711436583985127477),(369,3671430612813478667995286193455126),(373,7018530795329408935213364194852890),(376,1720444883556851791),(377,927845989125308569),(378,1711436585461309485),(380,210015244476447),(390,139104932937947),(391,138551150198964),(392,14228742341),(394,77682818935635852498739353),(396,563009331009085466),(397,285109649460610608586482771242345682529106684333309956),(402,6752323552337627799655),(403,1720444884227678255),(404,1540340482491244631),(405,1058472370363621557),(409,7261984150551355839013738349502537),(412,119687161433097691044380678),(413,209469783924830),(414,139651869827254),(415,1153060609539752155),(419,486442641329258546),(422,12175729348854992699467),(423,12027664488512367419461),(426,128451984265228652957433923),(427,136905305276528),(428,119860593516741),(430,140754468823227),(431,963883583579685063),(435,860257355937046615),(436,8855009181260120383543),(440,544985588395778121),(441,1459212463790161989),(444,139104932954299),(446,940910600670008859013879308373),(448,112163609419970),(449,1035941177416278210),(450,118211393167510),(451,963880277192122437),(455,12618144951404268740681),(459,17115291237433247915540746219387142148),(460,12027664488512367419458),(461,1121514518876848308),(462,12027736550504854511682),(463,38387453542908282603651134),(464,572019282264277054),(469,140204713017525),(473,16980582553),(474,1071985917353828522),(475,1121516718034165913),(476,5152356033651359780395182896062559),(479,1603340848153141321),(481,14315182367881767813124),(483,8117540280465989607584),(484,138552223965370),(486,614090803521164627243542544536),(487,139104932946107),(488,9298014799895232462997),(490,9335043405377388781716),(492,17780270328602092265278209970992627716),(495,1058466873409708219),(496,8560262141533687955592),(502,116560313131092),(507,990909029164458132),(510,1711436585461522509),(515,9372081028507380973679),(516,1121523315238387919),(522,1531271707766693965),(524,195719647174733),(525,187475121897525),(531,572004986935042073),(533,66801121486530287203008660),(536,846779545894019226),(537,127008828465333),(543,1486240109874995269),(544,4605276765550311644441555680910001317462802438),(545,1139540462862434485),(546,1477241706377764937),(547,1040445327000658083),(548,9408915964910835785887),(557,1076469725167837367),(559,1135017065582338117),(561,136905304703029),(563,140754602647735),(564,102767992727026588422127636),(566,1121528264315076719),(570,127008023060630),(571,7708226811039650114531746854019076),(573,1540282755445858323),(579,1148536116775182519),(581,127008090284227),(582,1153061706165346478),(583,14698569890),(584,131407411994782),(585,981902380739748003),(587,1860056470931546191),(588,1144050657008746559),(593,3449161),(595,1058472920723636418),(597,927844889882189994),(599,8523359649484340895896),(605,7896048737294461632661),(608,16712073328),(609,33249408106556520653201430),(614,3468402264857574424644),(618,118211795869897),(619,75264303209102596143227032),(620,8117535783462223683705),(625,968387732828266646),(626,136905372786901),(639,71335294344911141041881258),(640,1135035763588440154),(646,139650460467263),(647,1135009372893061174),(648,4766925862884544415831653765488688),(649,7527113854721228750996),(663,230284051237417362433687814148),(672,1153060609539662011),(673,138552223965364),(676,13578415989046484197455),(677,71939757254715705709002906),(680,981889733067243675),(681,1720475674110582894),(689,235235811468354868127023104006),(694,12215287862),(696,131951596798005),(699,208923115102268),(701,9187518997331482943641),(709,1612349146651091011),(710,954873082366435352),(711,1896074272699867186),(728,117661972283475),(729,16712081621),(730,193134968324319696343904960528),(731,16711999689),(732,9187518997331751379097),(734,107603253436816251594113076),(735,544997684701651024),(746,66527702081604),(755,1477227412391010374),(759,1135043461243666541),(762,13208440770560141156425),(764,563010433741979690),(765,1067474619869798548),(771,71939757254718455763452074),(775,1657386792662163501),(785,1715973724824395870),(791,139104127639708),(793,9335124487216131694765),(794,1139527817807437977),(795,138554573168874),(796,8781708649255744790698),(797,8855504637148823781557),(798,1117002666804420677),(811,136905372795093),(812,117572721930475793989894150),(820,132507192090782),(821,8560329699376321839267),(824,132507192058014),(826,544982289659535380),(830,140203773485214),(834,42041703640235380555970091312843759698),(835,60153611234756722313895573175625154594),(836,4685981958111075426377),(837,188030850342919),(839,572017631923200022),(845,446469076174420962374633225212215601266694),(848,37782916783066031587999818),(849,1866207013408813317691601699815450),(850,71335294344907292147138732),(851,4259959583221098845728643419258503898102546436),(852,500952138589626941808174621418806397075462),(853,1053952271551668296),(854,77077802691061419875950755),(855,16107118704),(856,136903896244424),(858,127008828203156),(859,107603031841645752912257078),(862,70126220951341723637317798),(863,8670929096825860694165),(864,3984938119419493163028),(868,960756323050513455011801989124),(873,131953475846185),(878,1486237360290619461),(884,37783101322573158881386537),(886,1139539913106489500),(888,1040449173949014168),(889,76171514195251916160008319),(899,4685968447312394436646),(901,14631207002),(903,102764302860292940756328488),(905,140754468823228),(906,932356736383549611),(914,1474712),(919,14351864145614343290884),(920,1148531167496429742),(921,14499438098204019703812),(922,1720444884227907663),(923,14647012050793696116740),(924,12752183319),(925,14942159955973048942596),(926,14794631044877875544068),(927,15089787958356128956422),(929,4685936919366223913033),(930,1531274456545771593),(931,129208120172757),(932,3547457),(933,8855473066866287550488),(934,3252489),(935,14315015698961427202052),(936,14499483139698522718212),(937,14610163604140780027908),(938,14794640053176776130566),(939,14942204997467551956996),(940,544997684500144201),(941,14351918195407746891782),(942,129208120205474),(943,14610172612439680614406),(944,119988027662287466500734994),(945,9372081028507381694548),(948,8634112170970812768340),(949,3219733),(951,495455339551440964),(952,210015244501039),(953,3219739),(955,13208440770560141221967),(957,129207784612002),(960,3219749),(961,3252517),(963,14056842373115293614106),(965,3252519),(967,3186987),(968,3219755),(971,126034132625999394608021571),(972,199567937781810),(973,231453774987314),(974,235302065684530),(975,572007186294095894),(976,3383611),(977,3416379),(980,37782916801080430097506354),(982,9372081028507381448758),(983,3383643),(984,3514711),(985,3514715),(986,3416411),(987,229254751731762),(988,16980582613),(989,3318085),(991,3252551),(996,3481929),(998,3187019),(999,3219787),(1007,8892402627248079364297),(1008,3449173),(1010,3514709),(1012,210015244632123),(1014,3449175),(1016,3219805),(1017,8634112172070324396118),(1018,9298140867695691423831),(1020,136905372786841),(1021,8855473099851636269140),(1022,307037240588836579333829165060),(1026,76776087821537072431087708),(1028,118761685950662),(1029,3984938122718229372978),(1032,17114734799),(1034,197370860912702),(1035,3449189),(1037,3383659),(1038,3416427),(1040,3481963),(1043,9150512907099087233144),(1044,38094646352575030115476774174121510233378448785412),(1049,4612194985665668808784),(1050,1058449279075770522),(1051,563009333156814868),(1052,594280738806797241837863796796),(1053,972861641278545941),(1054,15704465514),(1055,59152836567704570843141095777907113990),(1056,1071985919098699949),(1057,990912327565402274),(1060,187475122028636),(1061,136904701575369),(1065,136904701550793),(1066,12148031636),(1068,4686036006804363132988),(1074,4685954936513512489010),(1075,140201558532283),(1080,9445872508402115453085),(1081,14093884491596093415511),(1082,9372081032906099441784),(1084,14094393462680986837086),(1085,15705358435),(1086,544985588395810893),(1088,9371792768990950310058),(1090,1491096),(1092,12215287960),(1096,15772328131),(1098,9298240003517442941000),(1100,15772303523),(1104,195720318378052),(1106,102765372802976063173460005),(1110,9187437914944057819272),(1112,9298240003518382465110),(1114,13135225823437870047300),(1115,1058448729051619482),(1117,13355951675504417628234),(1119,210015244501051),(1121,14430134434),(1124,1044962122311065766),(1125,8892402629447102578844),(1127,8892402629444485013660),(1129,954866487243530392),(1131,581896806049302865661597753496),(1134,8671010170416655884454),(1136,1071985916682657955),(1138,1474681),(1140,1540282755714834454),(1142,16980517051),(1144,126458199302230),(1146,14094852773211485650975),(1148,32644613074284487991795737),(1150,1062978718837366954),(1152,465523227511552004791115300514372415275012),(1154,4612194975768520573001),(1156,139104932946101),(1160,1153060609539793077),(1162,8670987632074533601391),(1164,115461271264304743219978312),(1166,136905372655817),(1168,1531274456948449353),(1170,837759151493054619),(1172,1153061708514156719),(1174,113262516822174),(1175,119858847760425),(1178,963875334557728919),(1187,16912679036),(1203,1148557008905388090),(1228,963870936712634520),(1233,14094924830806597451855),(1280,14094393464880010092584),(1281,103366308167801),(1282,8707921672960772366511),(1283,117110136406169),(1284,1720444882751512635),(1285,68726389317673),(1286,3984960641266122113097),(1287,14462598659850004201478),(1288,1582191371073917402547305542893572),(1289,117661971931176),(1290,127008023134409),(1291,208915598770229),(1292,1720444884026351671),(1293,1035897741673111592),(1294,16913350765),(1295,202867143884836),(1296,54406347864620273301405737),(1297,8486484176281428344927),(1298,1144016572014116915),(1299,1053944575775555645),(1300,7870456373679777930733653311225860),(1301,108207494895616087150092328),(1302,8781708649255677542556),(1303,1139541013624758459),(1304,981886981871714367),(1306,3800452668132514504777),(1307,72544183063822002628755497),(1308,15772475602),(1309,3481957),(1311,119858981978153),(1312,981884780365029401),(1314,3481959),(1315,7379269648766084907070),(1316,9335133493865227919517),(1317,1121514518205620386),(1319,70730646913569858668642342),(1320,16980353196),(1321,563009331613106212),(1322,108208048302449044889624679),(1323,1035947775290556499),(1324,12147007509),(1326,1630365194897940522),(1327,1071985917487964323),(1328,1342104578082299938),(1330,1769969080590188548),(1331,139103053717676),(1332,17181909145),(1334,195720318345252),(1335,1603335349118509092),(1336,136904701567177),(1337,1121523315238166681),(1338,563016479982395465),(1339,186923084324869),(1340,4685981958111276711986),(1342,108211478892380371997573199),(1343,196819494387719),(1344,13208364209366475857993),(1345,3088753),(1346,118211594346649),(1347,77681453863061948499959944),(1348,3383679),(1349,1121496923200757896),(1350,3416405),(1352,3984978655114875707442),(1353,136905372639385),(1355,14698586266),(1356,14430150806),(1357,68312352435422232300568732),(1359,140754200223957),(1360,3416445),(1362,1040449725517029526),(1363,1153061708514517182),(1364,208915598639163),(1366,15704498285),(1367,1139515171880214682),(1368,71939609631215274062962839),(1369,1085498367583903945),(1370,1860056470931521615),(1372,210015244378174),(1373,139100368904340),(1374,140204713009335),(1375,210015244656687),(1376,1144046262788341919),(1377,1044962120432017571),(1378,986405430141468826),(1379,3416421),(1380,1540300897656692758),(1381,17181909207),(1382,210015244443679),(1383,3137657),(1384,69827109437502),(1385,38387564232380473401860137),(1387,1612358493171146790),(1388,196819494158374),(1389,196819964190790),(1390,1612358493171146822),(1392,6936790977129120153673),(1393,13134590733973237112873),(1394,8707921675711229157559),(1395,208915598811228),(1396,23892639749),(1397,120411020517526),(1398,1607835650345312324),(1400,208915598811195),(1401,13208364209366475923529),(1404,196271349284926),(1405,1603418372716699653),(1407,16712007833),(1408,3383639),(1409,3468402264857574424596),(1411,210015244501047),(1412,140204444623083),(1415,186931338715141),(1416,131957302050973),(1417,14094393464882962882615),(1418,544986138151632964),(1421,69827109306430),(1424,116556353429509),(1425,544982289659494420),(1427,1071983718196240547),(1428,13135613054937746448420),(1429,71939646596776409353871518),(1430,1153035867306328217),(1431,1040435979809480854),(1432,3481969),(1433,77380144830941916288123055),(1435,9298154426878924521628),(1437,120960977641626),(1438,37726237701609613682603340368872850858710633857028),(1439,1080992565509857332),(1441,68727597793372),(1443,196271215050844),(1444,563012082405703748),(1445,208915598639157),(1446,208915598762076),(1449,1603340847549161545),(1452,207266331328604),(1456,4612194985665668546608),(1459,1657386792662171689),(1462,1540340479806816278),(1463,195720653922372),(1465,196819964190758),(1466,544989436686442532),(1469,563012083210747952),(1471,195720251088973),(1472,139104396083420),(1474,1531274456545771597),(1475,15704965226),(1476,4686036006805235810352),(1478,572019282264178729),(1482,486442641329111076),(1484,66527702040612),(1486,1531271707766530077),(1489,1720444884228071518),(1491,1531274456680013892),(1492,1058450378654703779),(1494,1720444883825385566),(1497,140203505017022),(1499,855786745685713044),(1503,227055728476210),(1504,1414164371814653978),(1506,855787295844130979),(1507,4686036004055584309303),(1509,1724929240522702916),(1510,3449191),(1512,13208364209366475661353),(1514,13135131245652913725538),(1515,544986138151632969),(1516,572015983461122086),(1517,1053958868621434964),(1519,140754200223897),(1520,8818602137952919707802),(1521,1603340847884443689),(1526,209465488818270),(1528,7969952806079697199240),(1530,70730683834130189172383931),(1532,1724940787072729168),(1533,8707921672961711882405),(1540,4685981949314378358857),(1542,1878060424416108612),(1543,1715918192775864340),(1546,1612349146651091017),(1547,1540300897656692806),(1548,1067481766225600674),(1550,132507057873052),(1552,120411020517574),(1560,4685914397519326462002),(1561,1724932538856071221),(1562,1148549310846885972),(1565,15121510078609214046209153087049875460),(1566,140754200207513),(1567,140754200436967),(1570,1657386792661942313),(1572,118210252169369),(1574,569483248557709473859642834972),(1575,14351949740946371952644),(1576,572017629775437850),(1577,572019282264227881),(1578,1531273906789957709),(1579,12175328524639866028107),(1581,12101424440460393652249),(1583,127248593063336578107744306),(1584,1540282755446382614),(1585,1603340846676647972),(1586,136355146301539),(1587,1531270608053674004),(1589,8781708649256550088871),(1591,9372026982009962094644),(1593,572013783364026447),(1594,1540292101295194191),(1598,963886880704323638),(1599,1540282755445907475),(1600,9150639029325103300719),(1601,196271215050812),(1602,103366240018453),(1604,208915598368813),(1605,1603350193733214249),(1609,12101392913613734617113),(1610,12765570287405265166362),(1613,94902964501753398823133203),(1614,136904701452441),(1615,1540282755446382662),(1616,2810185),(1620,990910129817329860),(1621,1531274456948449348),(1622,13624737989),(1624,8744810636617775857818),(1626,1720444884228071486),(1628,120960709206164),(1629,1603343596932210761),(1630,202317723713553),(1632,104466155413658),(1634,572019282264440900),(1635,139646432878629),(1636,117661368910023),(1637,1724940786870951977),(1641,16712081590),(1643,16711122997),(1647,1342130966160039973),(1648,209464213651524),(1649,2292105426830165765949484571869188),(1650,2089303612203088261587729672962052),(1651,31133455808773400576704534),(1652,117110606307481),(1653,1153061703145193624),(1654,209463542431794),(1655,1724175665335251888982071854546948),(1656,1720444882751512631),(1657,14362787926),(1659,1657386792662163497),(1660,13135613063733839470612),(1661,1751954682080706564),(1663,8892389116449197318345),(1665,68727597793340),(1666,208915598770235),(1667,17114833134),(1668,1531274456948449300),(1669,66527030820914),(1671,68727597662268),(1673,16912924796),(1677,7748194932568920649095976520384518),(1678,17114734830),(1680,1144045709810909342),(1681,8707921675162345595042),(1686,1711436583985127484),(1687,1139513522209980564),(1688,101561870416186148748034056),(1689,11584825526704914251795),(1691,126456656355490),(1692,140203705983159),(1697,968389381894627481),(1699,16712081640),(1705,1720444883556819023),(1707,1711436583984922653),(1708,1144030867007455301),(1709,12617982821817884336153),(1711,140754200436937),(1712,14093884491596361850967),(1714,25502392365),(1715,1062978720179380399),(1716,118210252169375),(1720,1720444884026581023),(1722,1148547113099509926),(1724,129208120205527),(1725,102266259726501),(1728,66527634800690),(1729,1720444884026613847),(1730,130305551278274),(1731,995399983804268701),(1732,954879131627323544),(1733,1080994218401947820),(1735,8043739782374401204373),(1736,23891640325),(1737,128654941036650),(1741,1121517267924459716),(1742,3137883),(1744,140203504681135),(1745,2555858464789129534723152861593606),(1746,130305819582628),(1747,112162871140533),(1749,1062978718233223331),(1751,126456119443606),(1753,1630365194897940554),(1754,1139515171880214698),(1756,1711436585126027341),(1758,1860056472676393039),(1759,14362771542),(1761,196271215050805),(1762,124808261599429),(1766,16980582601),(1767,1711436585126027349),(1769,195721459228708),(1771,102761830983068566870712357),(1773,126459072405654),(1775,954862637811957911),(1776,66528037658660),(1778,129207382008003),(1780,1720444884228071483),(1781,1657386792527847503),(1782,210015244574767),(1785,15385080012813586153514),(1786,140200283398294),(1787,63145348102836858871132214381618356306),(1788,544986138285875268),(1789,12618144960200965808201),(1790,116560447602772),(1792,130304745840813),(1793,572017632728244265),(1795,11544092837),(1796,12617949221),(1797,12147204133),(1802,90717830348898),(1803,76775645036630012224061561),(1804,188572821504050),(1806,954862638013374616),(1808,103912238424172),(1809,8781713157805590405283),(1810,109963243364424),(1811,1139540462862295221),(1812,1400997),(1813,4612194975768654815305),(1815,8486457137644858278040),(1816,118209782268057),(1817,140200283398310),(1821,15435874357),(1824,972895731106373791),(1825,131405465313438),(1827,8855509136350269907053),(1829,126456119443479),(1833,195720318345284),(1837,102265051635863),(1840,1490997),(1841,4612172461069388365874),(1843,4686036005156035461182),(1846,4058770141606545367113),(1849,572025878461775931),(1850,572025879401316411),(1853,4686036005155968368732),(1856,1896066026765459524),(1858,572025879535648827),(1860,9372081028507381432372),(1861,4686036006805235523625),(1863,954852741670437013),(1868,1860056471199998014),(1870,1153061706769293465),(1874,88521290481813),(1877,1153060608600146101),(1879,860289794953273506),(1880,13577614348312946507828),(1881,71335294344902343740719266),(1884,14832804012),(1890,9335124487216131555484),(1893,1135028614817333413),(1894,9298154425777734983833),(1896,1067477920552427668),(1898,8855410046163217522837),(1903,115461787854213491823665214),(1904,1035927978377003071),(1905,1607854893543809086),(1907,14362288214),(1909,117659824758870),(1910,990910679572709445),(1914,139101912670395),(1916,140204713017557),(1919,16980517045),(1920,1053959968133062742),(1921,8855473100951147896918),(1922,140203236188335),(1924,17114833086),(1925,1139539911093215405),(1927,1153058409912516761),(1929,8781708641010212880551),(1931,103366643802266),(1933,12765709898993914953754),(1934,103366241001625),(1935,1541591888941272553707278082113540),(1942,77077544364569200577241246),(1943,4612194985665668538409),(1944,9445818464106941382830),(1945,1076489519061254295),(1950,69823399079017871704514710),(1954,140203705950367),(1955,8377598313280522735265044985069572),(1958,12544767872495180750916),(1959,139648178307193),(1960,1612347497383321641),(1963,9298194960917522522197),(1969,74962256307222364193259588),(1970,107603253337730456816025698),(1973,1139540462862434491),(1975,66527634685988),(1978,15503868067),(1980,927846539149631651),(1981,76775645036653097337471014),(1982,139650057355385),(1984,138550680387708),(1985,1053968765165625384),(1986,9298122893429356421191),(1991,963886880972759098),(1993,1080981572541087827),(1997,102265185853589),(2001,139651869827258),(2002,1148531167496429731),(2005,139650191573113),(2007,16644472952),(2008,1062978719843868847),(2009,17046683769),(2010,138554573144173),(2017,13423263816),(2019,1711499815500619836),(2023,13135225826743652696132),(2027,16107602032),(2028,918837140468826260),(2030,7822243745501602414744),(2032,138550545711145),(2033,16912908412),(2038,628946084140262229470769823865),(2039,572015983460925502),(2045,12544200348022960726045),(2046,66527702114372),(2047,38387564223372725196677199),(2048,873798943896707223),(2050,7748506314299954946196),(2052,8855491114253702512724),(2056,1414162722144378906),(2058,1135024768069632083),(2065,14094267337698205089876),(2068,1245305),(2072,1080992568865448047),(2078,1053944575909773375),(2079,8634031059443645055038),(2080,1135009369202589759),(2083,14094393464882962882654),(2084,1603350194001715241),(2085,136903896244420),(2087,8670938104025115451543),(2090,8781713157804248031390),(2098,1116992771199557683),(2099,544982289659494429),(2100,16644489336),(2104,229260322119787),(2105,846834406221133245058214199317),(2108,13135162705971669426229),(2112,1144046255204180077),(2114,1080966177230938224),(2115,13577366650333441122352),(2116,990909030104211609),(2121,3800443657084633423922),(2125,563012083210747945),(2126,116560312827945),(2127,14228553812),(2129,15436513382),(2130,76171514195262914430722261),(2135,17047126142),(2137,127006345191599),(2138,8117526774615043907737),(2139,9298240003516234981500),(2141,15436030054),(2148,1603350193397997645),(2149,14021056788617881100317),(2152,1139515171947372725),(2153,1139514072368586815),(2154,1058458075168858268),(2157,14227767349),(2158,1067456477927514210),(2159,131953475919984),(2160,126455917781094),(2161,1657386792662171695),(2164,9335110968168362188953),(2165,1720477324451766382),(2168,17114734827),(2174,16712081609),(2178,136905372541081),(2181,1711499812279394396),(2182,1080966173539901532),(2183,972882533544042632),(2184,76171108344370893684162716),(2185,104465886863513),(2197,1080995317913796767),(2198,14094370921041806483550),(2199,126455917600820),(2206,563012082740985903),(2208,14228570196),(2219,579387977797812130688010534940),(2220,119988322814695694584037380),(2221,210568624447595),(2223,6936790979877899223113),(2232,8634112124236736577591),(2235,13577884630819095298150),(2237,9298240005715123994734),(2238,113261979877526),(2239,9371999958215322099796),(2240,138554573168797),(2251,16712081561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476098 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80e3128b472191 0x73432f83211029 0x69e0d384c0839b 0x135c5b981c90975) (w 0xba44f68bcd050e 0x88c73d886b0f5a 0x257400c87011c06 0x114739816313ca)) (q (w 0x124c725422393ee 0x6540c3832b05c6 0x16044fb8019008a 0xdc4ed847313ca) (w 0x1b2c51641878ec6 0x20e4717832b1c52 0x61c26b82e90602 0x58c111864104be))) (q (q (w 0x276c4fb85231ce6 0x1d8c02280370032 0x186c18d837c830f 0x275c44d891711b6) (w 0x101c3258a571eae 0x4ba111c7630c8a 0x1d6c3a88525023e 0x10dc02087d50fae)) (q (w 0x73434e861d0c3e 0x27a40a8825b16ce 0x23ac493896113be 0x1ed4598837d1156) (w 0x21a44368bcd1542 0x61c111870110d6 0x11401b8763034e 0x74c38141518776)))) (q (q (q (w 0x16dc0a841878e02 0x69e311910a82a3 0x74e00b859b09fd 0x88e299813b1675) (w 0x7d2125d0b305e5 0xd446d985ed0c92 0x1d5c3a987950e6e 0x9cc5df425f8b06)) (q (w 0x1a7a179c58705c7 0x3f218dc6d11506 0x34dc62443519ace 0x854495437d9c62) (w 0x239c4538a1087bb 0x101e07a80ae87e7 0x43c08984f50049 0x169470586e4821f))) (q (q (w 0x1d5a205c80710ae 0x1b9c37182fd0c4a 0x14a42938756881b 0x164c67f440d881a) (w 0x10de07b8f32883b 0x2a6a21dc7270e25 0xa1478e82651c52 0x341447988ff1206)) (q (w 0xba42c982c10556 0xadc47d445d8dca 0x20bc550845d094b 0x173448f861b0d3e) (w 0x248a22ec0890116 0x249c22e84a98586 0x2424534872488bb 0x117416189230e4e))))) (q (q (q (q (w 0x1b6c27b88f288bb 0x12a422e84bb8582 0x23c116869c88bb 0x86c483890b123e) (w 0x2240458c9d019a 0x19c023806522ae 0x248c02480690096 0x23ca116c45d0586)) (q (w 0x1294144822d0582 0x182c50f8698845b 0x12ec2e6891f011e 0x8b40d880890116) (w 0x19422e91570b06 0x1a40258067008e 0x12b2045c4a90092 0x90c255422d86f6))) (q (q (w 0xa640d181e300fe 0x68c718445d850a 0x94448784a586fa 0x240c22e83311256) (w 0xba41a282ef050a 0x11c025808b189a 0x194033804900d2 0xaac47f82c111e6)) (q (w 0xc5c6248084868b 0x218c25187490696 0x244c1a28d2d10ba 0x241c549890b006e) (w 0xaac47988ff220a 0x21c15b88fb0582 0x12c0458c4d0112 0x19c0248069008e)))) (q (q (q (w 0xf41ee408580ca 0x11c025808b189a 0x194033804900d2 0x23fa042c085123e) (w 0x2b5c5e881c90aa6 0x2a244188bcd0b02 0x247c3258cbd105a 0x3134042892703d6)) (q (w 0x1a4023804b0116 0x24ac03280670092 0x11e47b84a9007a 0x1232024c13300c5) (w 0x12e68e89290ce6 0x1b2c35e40658e46 0x1a62958b8480cf 0x2160c3822521d5))) (q (q (w 0x2772043c7f513a5 0x2202044c9db03d6 0x22e03d807d0956 0x4dc09883f900c5) (w 0xe7a0c3c20703fe 0xd1632a8fef06a6 0x3e8c1a0824d04c5 0xf760528dae84c7)) (q (w 0x173c5998241154d 0x117613791588483 0xc401a858119cd 0x123646c84790066) (w 0xae2d686cf0056 0x1a2a251c2b71179 0xf402244a98972 0xc423c84c50aae)))))) (q (q (q (q (q (w 0xcc56c88190f62 0x12ee01588e7006a 0x12ec46c8bd52095 0x2b1c3d884a911a2) (w 0x160456c88131032 0xcc01a802b11ce 0x854475402b8b5a 0x13e632b80368977)) (q (w 0x238c25d8727067d 0x23bc01585ad09f2 0xd4123402b800a 0xac019c8e70066) (w 0x81c888402b891a 0x1c9c4754247945a 0x23bc39588e3042a 0x38ba19fc033007a))) (q (q (w 0x22e2246cbdf153e 0x23540198bdf0562 0x2332158c33f0056 0x13840d888d114de) (w 0x231436c848d153e 0x23542d688bd0562 0x204c563833f0056 0x128c01988c114fe)) (q (w 0xb0445c402b8b02 0x22f436d85d101e2 0xac46d872b09ba 0xb0445e403397be) (w 0xce01988b90563 0xf043e18b010951 0x2344017803506ea 0x238a017c03311aa)))) (q (q (q (w 0xbc01588db09ca 0x5f4799854a806b 0x3e445685b901de 0x164c46083b701fe) (w 0xd43488637056e 0xac46d8025117a 0xba19fc3bb005e 0x2b94047448d8f72)) (q (w 0x3fc46c85b90d1e 0xcfc15b88c1076e 0xeec01988d50062 0xac46d88bd0d22) (w 0xd415888b9005e 0xbe01e88ef091a 0x236c01785b71199 0x3dc796402b8056))) (q (q (w 0x285423a8f051186 0xac16188e6805f 0xc63388b2a8057 0x5aa015c02b1179) (w 0x215c54487af1746 0x11cc30d86a10dc6 0xce023802b0a46 0xd64ed85231381)) (q (w 0x26820b5cfa50531 0x29a449a42b1a0ca 0x32e219fc29d0532 0x13d40ed448d9d72) (w 0x36ac21181d283b7 0x9de01582768947 0x189c3d98861004d 0x80c1f786a10a0a))))) (q (q (q (q (w 0x16042ab8523072a 0x1faa254c0470056 0x2c0c64f84cd04fa 0xbe439f87d30952) (w 0x148c3828bad0ee2 0x11c0158c730aae 0x256410a895c84fb 0x12ee023874e8953)) (q (w 0x1d4a266c0470ea1 0x11c02a44e1808e 0x13e6023875680ab 0x1b227dc0470e79) (w 0x1d52036c02b008e 0x1cfa2a9c02b008e 0x1d6a2aac02b008e 0x1d7a2b2c0470056))) (q (q (w 0x283a2b4c02b008e 0x1cba2dbc02b008e 0xac39b45bb8056 0x172601587328b83) (w 0x14ba2edc02b0e75 0xac532452f808e 0x17de0158c4e8bdb 0x3392035c04700d5)) (q (w 0xac41f4623808e 0x11c59e4629808e 0x11c220462d8056 0x11c09044418056) (w 0x11c32c41218056 0xac67d46378056 0xac0238c3a8c9f 0xac02380268caf)))) (q (q (q (w 0x11c0158562804f 0x196602387fc8ac7 0x338a333c02b1e8d 0x16d2339c02b008e) (w 0x11c36445b5808e 0x1a2e01586a88cff 0x512347c0471e3d 0x1a6a0a2c02b008e)) (q (w 0x33ba34cc02b008e 0x234dc02b008e 0x522000c02b008e 0x368a0a4c0470056) (w 0xe5a350c0470056 0xf0a1cbc02b008e 0x11c13d43c3808e 0x11c029427b8056))) (q (q (w 0xac02386a680a7 0x11c01588288d4f 0x11c01583d88d53 0xac023828087b3) (w 0xac0238d1a8503 0x1ae60238a288d67 0x52e01580470295 0xce601580470671)) (q (w 0x97e023802b04bd 0x10321f9c04707e5 0xac22e4047808e 0x155c1dc89da8057) (w 0x1a244a843b9832a 0x25544ab895912ba 0x25bc6fd8968881b 0x159425d445d92da))))))) (q (q (q (q (q (q (w 0x1aee2dd84ba8d13 0x1af64b6847912dd 0x12ea361c5c10ad1 0x27ba30bc6190c2e) (w 0x2ab4371407980f2 0x1b266d38f168c33 0x5fc0aa82d91249 0x1e604780788dab)) (q (w 0x20742d7843d1175 0x1c044358869179a 0x1bae2c4864b1ffe 0x12da37ac59b0c09) (w 0xe24649470d89de 0xcde19b87308e27 0x1204033c1dd00cd 0x1d425847218192))) (q (q (w 0x7ac18a8f0e8e5f 0xf5c0d5431589da 0x7a20d5c10706fe 0x79414d43d7840e) (w 0x7c40f783d883cb 0x15a43c581d68e63 0xace3f682b28e67 0x276239bc2fd0999)) (q (w 0x23c510473b971a 0x1cf6348895713b2 0x261239fc6510b6d 0x255c32a83251c06) (w 0x5841e7873c864b 0xb2402286cf0112 0x255c6e190488113 0x22428089d913be)))) (q (q (q (w 0x276c04782388cab 0x255c19289d70436 0x22428089df008a 0x8e632a896f13b2) (w 0x54c00980150185 0x38a4172808b01a2 0x1b920a9c287050a 0x186c4d581d5181e)) (q (w 0x1cac4ed815101e2 0xc964dd89df14d2 0x1b342c98e2f1481 0xa0c192893d1b12) (w 0xba404489570162 0x276a141c23902a6 0x190436c872b2136 0x81c2498a2d09ba))) (q (q (w 0xa0c42a859b1132 0x255c0a982e90602 0xa0e11c808913be 0xba4180891516c1) (w 0xb940458d8e8a03 0x164c1eb8501050e 0x186c10a825b13ae 0x13a436c872b13b6)) (q (w 0x277c02289570506 0x22638582390112 0x86c2d98a691c5d 0x33419242398e56) (w 0xa2405882c1127a 0x23c797428392ae 0x276c31f861b0c06 0xcfa31fc9df12ae))))) (q (q (q (q (w 0x18fc39586d909ba 0x5c14e84050122 0x57c11388551c0e 0xc3c1e482831c52) (w 0x2247d182e902c6 0xecc160893c82bf 0x89c703463f92ae 0xc3c0af82830532)) (q (w 0x28fc17480890c7e 0x194c12a415f92ae 0xa0e160895684ab 0x544518843b0e75) (w 0x57c044804512ae 0x3214192430f8d22 0x1c9c4ef82ef14a6 0xdd4141893d14d2))) (q (q (w 0x26ec385830f1356 0xc3e0af808902c6 0x85438585b913ad 0x2e344ec843b13be) (w 0x22402289571462 0xa0c49e408982be 0x10ec4ec40898112 0x57c30d860b13be)) (q (w 0xa0c044830e8507 0x13740ea915e8113 0x26ac0af84950db2 0x86c4eb872b21fa) (w 0x26ea0afc08913b6 0x2244ed815f0b66 0x91a044c957125e 0xf4044415f8b36)))) (q (q (q (w 0x19b41208f30848f 0x1b2c25842418b9e 0x179c3498b528507 0x2dc05e86ba861f) (w 0xc962dd877e817b 0x16da21dc15502f9 0x23c8bd45e78f22 0x78e0d181e28c7f)) (q (w 0x258232ac4050c05 0x263c2bd8979054a 0x3fc2e990b6854b 0x41c01e89ff1f02) (w 0x81c54d42a5854a 0x460411581e904ca 0x1bcc31f8ae50b26 0x8d2132c03d13fe))) (q (q (w 0xc5c7bc8d8511fa 0x15bc24282e7096e 0x2a1c42a8e2902fa 0x281c45680f917e2) (w 0x9941db85b9019a 0x17442e68a73004a 0x30f408384f1007a 0x3ae425b40f9854a)) (q (w 0x1fb42628f850356 0xc5c23c8edf10d6 0xa644e9808701ae 0x6fc0d18e31053a) (w 0x334503808910aa 0xa9427889ff076e 0x3f8c07c89e9007a 0x10402a87da81f3)))))) (q (q (q (q (q (w 0x3e607c894684cb 0x77414c910f04c5 0x410411a8593023a 0xdc10d822509ee) (w 0x27fc0128d1301f2 0x1d744f84235807a 0x127c3f18a3b1976 0x8d437888550162)) (q (w 0x271422f89b5202a 0xdc689821b13ee 0x314c4f8423581f2 0x27fc4b082351af2) (w 0x27dc4e2845f007a 0x3f8407c80370436 0x20ec24f423592c2 0x203c58087e51592))) (q (q (w 0x251a152c473100e 0x2742da43b7a32e 0xbe43b88ac90a0e 0x1f745448b010f5e) (w 0x16da04ec473174e 0x193a242c2f90ee2 0x1fb4073849f08f6 0x121443588690fc2)) (q (w 0x148429284cd0976 0x30241528ae3013a 0x13dc07889d3010e 0x258401283b713ee) (w 0x11cc4a381011fc6 0x344c14782350112 0x27fc45589b508be 0x21e01e80f9138a)))) (q (q (q (w 0x149424e81470a0d 0x21a43da886b0fc2 0xddc2908ba6813b 0x21c0a88fe2846b) (w 0x21e1db80f9007a 0x177c51b831d1441 0x373404340f98c8a 0xf9c0f786ba854b)) (q (w 0x17a42f5827307d6 0x256a0f7c81b177e 0xede15e88f90b06 0x358436c84dd1275) (w 0x250c45088071512 0x7ac1ba83b71282 0xde430483cf008a 0x1c9c2a0808908e6))) (q (q (w 0xde604383b3007a 0x26c44d78a2112a1 0x40221dbc1eb011e 0xf3c04787b902c2) (w 0x3e44a543e783d6 0xf9c1bc897512e6 0xa9402281eb076e 0x21c1e781610592)) (q (w 0x1c3c4a840f9807a 0x140c00d89be86f3 0x21a43cd881d08e6 0x99c3f48c5110d6) (w 0xdd42c180e6876f 0x273c2ab870910d2 0x27b40478045063a 0x7ac186808908e6))))) (q (q (q (q (w 0x24443dc89c11596 0x1c9c0f589751362 0x3e40b182a5010e 0x24e2044ccd7007a) (w 0x1adc15689411976 0x21443588171bfa 0x1141d986d909ba 0x1c9c48881eb011e)) (q (w 0x2c46334085807a 0xecc2ec86f110aa 0x1b5c36c84dd03d6 0x112073c7e10e4e) (w 0x39c81f42ad8fd2 0x11418e82ad10d6 0x75401e81eb011e 0x244418686d909ba))) (q (q (w 0x1c940b180850e4e 0xc7452340858766 0xf44d7804502c6 0x2144b487271222) (w 0x3e466b80890f72 0x712042c087054a 0x2fb430c408988e6 0x51c09640e7811e)) (q (w 0x2ec49b40f98132 0x2ac4268412d92d2 0x1ab41d881479186 0x112407e41c5866e) (w 0x1c5a152c6810d06 0x12a0e2c2a5038a 0x1ebc097404b8e3e 0x81c2a882e4854b)))) (q (q (q (w 0x7c25042ad9752 0x24740a843b38046 0x5e423143cf807a 0x5e601e80451d12) (w 0x29c436f8495079e 0x155c01943e7923a 0x1f841d98dbf0893 0x148c2398ae710ba)) (q (w 0x54411282470032 0x1b7c24a83e721fa 0x8aa1d9c03d008a 0x46c2ff82e12302) (w 0xc5c320859307ca 0x360c07385050a0e 0x1ebc6df85570016 0x1b7c57388571512))) (q (q (w 0x894123852308e6 0xf9e01e8045092a 0x43f40a883b30e49 0xece01e86df092a) (w 0xecc0b180c10089 0x212c74443b3807a 0xf427981510766 0xece87e86df092a)) (q (w 0x1bca22fcc3f006d 0x11436f85d907ce 0x3c400c8aff007a 0xf9e1d98a690e56) (w 0x148c05d841b08d1 0x91c3a58e8908e6 0x11424a86df006e 0x2ee1f383b3007a)))))))) (q (q (q (q (q (q (q (w 0x25d220dc9050ae1 0x106c2918473120a 0x91c291847307ce 0x4b430d88368837) (w 0xf9c123841b1362 0x7ec02c412d8766 0xebc2538059955a 0x421426e839b1842)) (q (w 0x4b411281630de6 0x11424a86df0176 0x117a05dc3b3007a 0x4b605d872b092a) (w 0x189c69887370fad 0x316c6e78d2d082e 0x1f8c3f087c910ba 0x252c1ba803f0936))) (q (q (w 0xecc44189691262 0x11cc05d869107ce 0xfe09682470a46 0x2ca205dc2db048d) (w 0xae449b42db8372 0x205c3f0837905b6 0xf9c1d980bb10ba 0x4b4123852308e6)) (q (w 0x3bc08b403f807e 0x18a44d640bb831e 0xdd405980b912a2 0x126c2c6836f06ee) (w 0x20dc42e88170fc2 0x148c23984951b9e 0x25fc137869a825b 0x189c05980b90f36)))) (q (q (q (w 0x126c2c6859f06ea 0x205c3f08afb093a 0x148c23983b3092a 0x9f44d440b3848e) (w 0x2e6239888f135a 0x16044788ee10015 0xba423980b915c2 0x2cc42e886b1a5a)) (q (w 0xdc1238a69008a 0x86c1d9872b092a 0x91c096803d007e 0x29a424a821b006e) (w 0x292059c3b30e56 0x351c059917d01f6 0xfc3958a69092a 0x1cac565807b00fe))) (q (q (w 0xa7419f80a48167 0x1374669823903c6 0x29a410d8495049e 0x296059803f0e56) (w 0x1ca059c6cb0995 0x1ce01f8a8d1542 0x3a1205cc0a506ad 0xba40a940fb83f6)) (q (w 0x4b624a8aa11a5a 0x2c715831f12fd 0x155c0d3812d10d2 0xf405283b3008a) (w 0x33cc1238523007e 0x83c0de8c62825b 0xaac1a58fc30efe 0xbcc3a48565059a))))) (q (q (q (q (w 0x194c0a288170f42 0x215c431855f0ac2 0x39d4742831910ba 0x9b423882ef15e2) (w 0x6dc34441458c36 0x9740d3ca530ac2 0xecc0a2804483c7 0x1434679803f04f2)) (q (w 0x125401e822502c6 0x14b429581e2828b 0xdd47158c0904aa 0x25fc287894d0c36) (w 0x33cc2388145110e 0x4b411281630a1a 0x11405c88850202 0xecc36f8495007a))) (q (q (w 0x98c0e7811c8173 0xf407d8044823b 0x2a2c04040fb814a 0x4b6012803d023a) (w 0x3ea0a2c23f0015 0x2e401f8163025a 0x8941d98495006e 0x125430d8145048e)) (q (w 0x1620a2c03d008a 0xdc1128163025a 0xecc01e8045092a 0x16605c80a5007e) (w 0x11456480730fd5 0x1641234073807a 0xc5c14d80d700e6 0x3ea039c0b9028a)))) (q (q (q (w 0x8940b1812d155a 0xfc1d98495006e 0x177c22040b98172 0x155c3ee80e7146a) (w 0x2e412380351e9a 0x250c4d8842706ea 0x11423880730032 0x2941d98495007a)) (q (w 0x1f844528c62806b 0x373c291885d102e 0x186c1ba824703aa 0xd44e789a900b2) (w 0x29401f83b3092a 0x442c17484d6806b 0xd40788d2d0c32 0x148c01f83b3014a))) (q (q (w 0x1b7c3a2889480b3 0x2e6291892080e7 0x2e449b82c112a1 0x2e642e87e10766) (w 0x29401a80f100b2 0x6c46ef40598766 0xecc24a881704c2 0x3a3a073caad007e)) (q (w 0x143c07a82871daa 0x21ac7e38a1905d2 0xebc0fd80e710ba 0x58c26484091af2) (w 0xdc1128aeb0912 0x13740788059048e 0x125401e8045006a 0x29401f83b30dbe)))))) (q (q (q (q (q (w 0x3d346c18386806b 0x217442b87e11512 0xdd45e58d8280b3 0x373c30d89b1139e) (w 0x148c24a81d500b2 0x21743f0807280b3 0x34b41748ae080e7 0x1b7c44a80350afe)) (q (w 0xf402280a50766 0xdc123803f08e6 0x148c2398073092a 0xecc24a8037048e) (w 0x1ce01e8045014a 0x164c55680b91b9d 0x341205cc03500e6 0xdd411d40e790ba))) (q (q (w 0x15fc07388170b46 0x11405281fb155a 0x8940b18593007a 0x1cc05c8247092a) (w 0x91a039c3b3006a 0x3c401e804500b2 0x16603983b3014a 0x165c2ca80c30d69)) (q (w 0x125402c80370173 0x7ec01f8073006a 0xfe01e8045014a 0x1b6c01f85930bb1) (w 0x29401a807309ee 0x6b41af40358766 0x16601a90da807f 0x2f8c4ad8a551455)))) (q (q (q (w 0x43f410a907880e7 0x2f3440b805900e6 0x1145568a1710ba 0x3982039ce3b007a) (w 0x33c24088991496 0x147c3c38b4a814b 0x29c123828308f2 0x3302073c11b027a)) (q (w 0x147c75c8b4b0676 0x3f40c981c081eb 0x31406383d1065e 0x22dc1dc80f50962) (w 0x31613c86df152e 0x22c409e83b901cd 0x324a073c0450dbe 0x12b41b58c171942))) (q (q (w 0x2bfc07a874b081a 0x176412383b90726 0x22c40628a97112a 0x226436680e70dbe) (w 0x58c03980a51122 0x16427480450182 0x8ac54d40a5807a 0x32408282072302)) (q (w 0x1b7c05286cb0906 0x3040b1805904f2 0x3984039803d008a 0x38ec02c84e9049e) (w 0x2ea42a181d280b3 0xdd47fe4073840e 0x31602c8084814b 0x2b0c24588c30245))))) (q (q (q (q (w 0x1a52073c3a90b9e 0xb4c1f786e1086a 0x16ec285827510ca 0x12ec32b878f0f9a) (w 0x2cc42c581cb05ea 0x2f3455087a30f6a 0x192c435886910da 0x3d6294852710e6)) (q (w 0x3ee2b282fb0975 0x258a073c4db01cd 0x37da082c957000a 0x212091caa10f6a) (w 0x5164c0812d806a 0xf43d64107820e 0x15ec07f85d3062a 0x3fe2b68107028a))) (q (q (w 0x2212083c53d1bc9 0x9d40f740ff81fe 0x41c42141458f6e 0x32439741078a7a) (w 0xdfc06380628327 0x31e06484ad0962 0x390a060c0c11295 0x18143008ac1089e)) (q (w 0x27ac00289d6835b 0x16840158bbe839f 0x1c6c00441e386de 0x7ee38e84668013) (w 0x1aa2107c43b05bd 0x255a11cc5811346 0x159433f423b8586 0x2c9c0a3423f864e)))) (q (q (q (w 0x9b631284cc828f 0x3f41fa87150091 0x12610281ff030e 0xb9a0c3c3171969) (w 0xae6255827d8876 0x64a169caad1a09 0x90216dc0c9045a 0x31a120c46b0e46)) (q (w 0x43a2063c0c9045a 0x7fc528422d800e 0x81c46e84aa85eb 0x164c51c88c303ba) (w 0x91c11d89dc862b 0x91e2a987fe8477 0x138a18cc26b0b81 0xc9e624833701e6))) (q (q (w 0x21544618aa50185 0x3cf4624433b83ba 0x2c9a19fc0f309a2 0xcfc4618b2f1e7a) (w 0x166c711433f81e6 0xa7470e8dae86af 0xde632490e286bf 0x1804440844f0955)) (q (w 0x27f21c3ca050c0a 0x58c4d0439b808a 0xf4617884848767 0x22621f3c6df0109) (w 0x35c26143f58926 0x86c1af89bd22fe 0x29a46af89a7137e 0xb0449c435f8e56))))))) (q (q (q (q (q (q (w 0x29a415e89388813 0x21c01a89530e56 0x332c6b042bd87ce 0x26fc4a982bd1382) (w 0x21c02280351372 0xaf6112823b07ce 0xd7c4e0825b1711 0x26fc4a982bd12d6)) (q (w 0xd44dc8045027e 0xaf611283e7010e 0xd7e01a80f10811 0x93c1af8a710ec5) (w 0xd44a982bd09ba 0xaf601e83e7010e 0x25ac0628a730e49 0x3624714851086bf))) (q (q (w 0x96c51c8593062a 0xf3c07889c112a6 0x93c01a82bd06be 0x1d8c1f3808709ba) (w 0x21c01a84dd049e 0x1d8a1afc03d07ce 0x25aa206c087006a 0x70c31582b71b4a)) (q (w 0x103433481e70bfe 0x40042cc86cd06ca 0xd44a98daf01de 0x89415e835f07ea) (w 0x79e01e83e7010e 0x2172206c035213d 0x140437282d70566 0x10340a9861b05d2)))) (q (q (q (w 0x164c3fc89c104b6 0x4fc0ea895303ce 0xaf41af80351372 0x1141f38087044a) (w 0x2042064153807a 0xaf41af8593010e 0x21a040c15307ce 0xfd41ee41e780b2)) (q (w 0x54c11282bd06be 0x79c4b541538102 0x21c01a808102a6 0x90c15c408187ce) (w 0x3f4196829922fa 0x120472080cf09aa 0x2042d9808109d2 0x2cc450b8eb082a7))) (q (q (w 0x360c434886d1542 0x32411582ac83cf 0x1e45728a392302 0x2043678dbf03ce) (w 0xab634886df0476 0x6c45298eb91dd9 0x281c06682e905fe 0x13a415684af19d2)) (q (w 0x44b2156c61b0102 0x176406483bb00d6 0x3a2403c86db0656 0x314511889b15a6) (w 0x1b3c15689cb1436 0x13a436f823b092a 0x85434881530102 0x102a10ac61b008a))))) (q (q (q (q (w 0x245414242ad9512 0x68c18b87072302 0x26640f281c9035a 0xcac36580c907ae) (w 0x411a0d1c0450102 0xee40d189ed22b6 0x2042d9801913ca 0x54c36f8215008a)) (q (w 0x109c3e486988347 0x11741c987430fde 0x155c53489691262 0x44bc39590fd039a) (w 0x25c44a586bd12da 0x8ec06281a31d12 0x1b7c0a98215008a 0x257425786d2818b))) (q (q (w 0x85406284e5011a 0x45da046c08102a6 0x293c43682a71662 0x11423690471ef6) (w 0x212062c08703d6 0x9f45e2408d811a 0xf404641538352 0x1ce1158072811b)) (q (w 0x68e04086b10119 0x13b436d85d32149 0x23418680810346 0x68c29983de8347) (w 0x3a22040c081011a 0x2362748059049e 0x21c00286cd0b26 0x41e2418899020e)))) (q (q (q (w 0xb946d383fb1589 0x88c1a18107048a 0x12d2083c081000a 0xb946d384230842) (w 0x19f469041a38bfa 0x180c7688da68353 0xb5c14341ad85ca 0x6040d181a9035a)) (q (w 0x226436686bf015e 0x21a057c8910102 0x13a42ba41818aee 0x128c6d5841f0347) (w 0x1c0c4348aa10302 0x6a40bd8335008a 0x369c180854b0c82 0x3241eb883505d2))) (q (q (w 0xc5c04080af0d96 0x21a057c10702c2 0x164c057808d811a 0x4620b0c0c90d9a) (w 0xf40b041198e32 0x15c25141618f72 0x16c8c04181840e 0x20401e833d0c0e)) (q (w 0x41c103859b002e 0x20d451780af0456 0x5ec0d1405b82c2 0x3ec447e841f01fa) (w 0x60402d81d31b56 0x22642cd8207106a 0x460202dc10702c2 0x181c19e8b090232)))))) (q (q (q (q (q (w 0x13fc0bf80810352 0x22442cd855100be 0x16c16e88990906 0xd6421184b4815f) (w 0xa2c0464107880a 0x180c76880630452 0x164c16c8867020e 0x4cc0bf81a903d2)) (q (w 0x2bc064813d014e 0x20402d82dd1122 0x12d427683b4820f 0xcf20d1c28302c3) (w 0x41e0408107007a 0x18bc2a7833d0ca9 0x6a40d181070232 0x4f405381e90266))) (q (q (w 0x5fc44880af0192 0x16e040805b05ba 0x164c785803d0119 0x1b3402d8063176e) (w 0x2be02d88e10192 0x238406481610961 0x361c057410780b6 0x180a057c05b020e)) (q (w 0x41c057842f0846 0x224405382e6815f 0x2be02d88e1015e 0x41e05384e90505) (w 0x16c47081e91122 0x46605781ff1d72 0x58623c8e19097d 0x5fe05781ff1d71)))) (q (q (q (w 0x31c6e287b90a85 0x5fc2748193095a 0x22440f4811905c2 0x238405781ff0192) (w 0x2f8436640af80b6 0x1b32063c0af00b6 0x22640638891020e 0x3ae45db808c820f)) (q (w 0x164c33e81070f72 0x224436680a7026e 0x2bc02d8899018e 0x2ea40aa8072811b) (w 0x107c6d54073858e 0x15d40398da70852 0x5dc0c084e90f72 0x120c5d481550026))) (q (q (w 0x16c04680c9058e 0x20415580fe80b7 0xd402d895300e7 0x2d9c4a9405b810a) (w 0x1c0c306886d1662 0x16c4df808f1382 0x86c04080ff063e 0x4b4042803d008a)) (q (w 0x2042bd8884811b 0x2fd482540af811a 0x23402d84830a66 0x640f382a8818f) (w 0x114063823b011e 0xf4042808d09ca 0x66444805b015e 0x642728853019d))))) (q (q (q (q (w 0x66040808d015e 0x16c00c8aad0109 0x11401a87688033 0x16c040803d010a) (w 0x2ab4095408d8032 0x3fc01e8085008a 0x6402d887b0102 0x40c38140af811a)) (q (w 0x12c022887b1dc2 0x16c55680190102 0x2bc0f58087011a 0x53c0cc868e818f) (w 0x1b946b285eb0b52 0x205c550881d06d6 0x21a42078d9b0546 0xe7c43f851f10d6))) (q (q (w 0x380c8b88e670e06 0x11443d80ff063e 0x2ab400c80810096 0x7ac043808d00b6) (w 0x3e0a043c0c7015e 0x11400c808700e6 0x12e02d80af0096 0x11458982ad1d11)) (q (w 0xf404287b900b2 0x182c43d808101fe 0x644f185b313ca 0xda4022405980b6) (w 0x20407f803d010a 0x16602d808f00b2 0x162039c5e703e9 0xa5425f40598b66)))) (q (q (q (w 0xd443580c50fda 0x1fcc2ab87051862 0x3fc022831f0ed2 0x16c00c887b0102) (w 0x89411d804b03aa 0x87200cc03d00b2 0x1b7c0bc404b834a 0x12da02cc853010a)) (q (w 0x33476582270356 0xb0401d8a0719d2 0x16442984c11436 0x1b7c01e80450032) (w 0x8ea01dc4e9010a 0x186c12e85570d62 0xb0437985b91276 0x1b6c2ec80cf0dbe))) (q (q (w 0xf4022831d09d2 0x640b1808505de 0x16e4257888480b3 0x640b180590182) (w 0x1764067803d008a 0x130401d84e90db6 0x216201dc4e9049e 0xc742c9811d027e)) (q (w 0x640b182ef008a 0x29a439589c1007a 0x16604280350076 0x4fc0ea80f51ce5) (w 0x16401b89bd0476 0x3a2c01289bf0176 0x13dc39589c102a2 0xb0407f893914d2))))))))) (q (q (q (q (q (q (q (q (w 0xf402289b90556 0x224c00c81630dbe 0xec042803512a6 0x10248cb80f08033) (w 0x254c36f8019079e 0x427401d8085006a 0x21401a803b12a6 0x16046768af08033)) (q (w 0x17ac39885e8806b 0xee0658aba806f 0x26c201ec0050475 0x155441540458d56) (w 0x180402485fe80b3 0x82c02e817c8093 0x16e0fc820f03f2 0x644fd85f913dd))) (q (q (w 0x16c0a98e3280bb 0x16e00283311bea 0xcc415c82431c65 0x20602d800500fe) (w 0xb9c05681550029 0xb412181df05be 0x16c03d80810542 0x398a002c331000a)) (q (w 0xfc2e1402d88f2 0x16e00c9068807f 0x32403a842b0325 0x1e743d9850680eb) (w 0x23a423c809f18fe 0x224c6fc88968103 0x642eb40858046 0x23600c85dc810f)))) (q (q (q (w 0x2512047c01913cd 0x644bb40ad8032 0x2ee00c89c2815f 0x26ca060c01913a1) (w 0x644fd40c58032 0x33e00c89f4818f 0x27ba078c0191319 0x6445340f58032)) (q (w 0x40e00c895e81ff 0x3eba083c0190e59 0x6443a41198032 0x4ae00c8f62823b) (w 0x317a096c0190931 0x6441341378032 0x54600c85ee827f 0x18f20a9c0190799))) (q (q (w 0x6400641558032 0x58e00c820c801b 0x31920bbc0191009 0x641f941798032) (w 0x5fe00c82b082fb 0x8ea00cc0191901 0x146411d41818a3a 0x68e28a823a8327)) (q (w 0x1f7a0d2cb2101fd 0x3b9c06041a98cde 0x6b603085128357 0x1a6a010c0210d1d) (w 0x1b2c35241d38046 0x76e0ed83da83ab 0x3fa05ec01f0179 0x11cc04e4085810a))))) (q (q (q (q (w 0x77e7f6839a813b 0x14a0f2c6451441 0x120c11d404d809a 0x79e244823a80a7) (w 0x8ea0f4c48f0475 0x100c11d41eb87f6 0x82e200823a83f3 0x8ea106c5330475)) (q (w 0x14dc11d420f8a6a 0x86e29c823a842b 0x8ea10ec53d0475 0x4d411d413b8276) (w 0x88e29f823a826b 0x8ea112c53b0475 0x145c11d413d827a 0x8ee28d823a8457))) (q (q (w 0x52121c4fd0925 0x13f4009401589fa 0x1261ab80488027 0x11a2122c06107a9) (w 0x13c026424f88e6 0x38c41248c48809b 0x1a5c20b869c809f 0x105443e85628493)) (q (w 0x1b444238a8d0872 0x165c0ee88c884fb 0xa8615f805a852b 0xa8e368852316b1) (w 0x48e29184730245 0x1552153c8e5015d 0x1ef43e085c903a2 0x15941e141d18732)))) (q (q (q (w 0x35ec10f82848553 0x3f469c84471d5e 0x18040a08f451766 0x3c1430485930cee) (w 0x1c8c7da4141854e 0x2a9c7da421f8282 0x4460a0821f0222 0x33a0a0cbdb1381)) (q (w 0x44210fc0f50c16 0x1a0468342ad9e12 0x44608882ad066e 0x40a156cd6901f9) (w 0x3cc19d42b1856e 0x234c55742b39c62 0x12c04542b78606 0x3c5c02542b980f6))) (q (q (w 0xa943ee404b85ca 0x1ce11b8072854b 0x159211bc1e90345 0x7c425d87090ab6) (w 0xb3409481250bc2 0x3bfc10f41f1859e 0x7c215ec1d902a2 0x1a8a0f8c7a510d6)) (q (w 0x16442f285e30cae 0xb1e239858f0f36 0xb82166c2151c4d 0x5405342cf8276) (w 0xb5e2a38150814f 0x86e107821b00c5 0xb6626783610705 0xc7413382c703e1)))))) (q (q (q (q (q (w 0x1bdc1d980af05d2 0x18541cd88ed1dfe 0x2439482150c26 0x3d407f860902a2) (w 0xb5c05d851f057a 0xaf6171866683e3 0x2e02163c14d0cb1 0x15d20f8c60903e2)) (q (w 0x7c40a842d7898e 0x204419b871082a3 0x4f411541f18e46 0xb8e26d80c485bb) (w 0xab2173c3371e11 0x342410a42ada166 0x85411b430d8a3e 0x494152849a846f))) (q (q (w 0x17043ec42a58a4a 0xcee1ca85ba8657 0x68a0a8c151043d 0x86c0f4821f8416) (w 0xd6610585fe8687 0x115c3288bf90e69 0x394071817c86bf 0xb601680c081c7)) (q (w 0x16ac2c382170041 0x7ac03143618b46 0x19e41ac43698bfe 0x194c39f43598b26) (w 0xa626f80288707 0xe4e0fc85990bfd 0x4d41c988cf0279 0xee629187a8873f)))) (q (q (q (w 0x93a1e6c1eb0c09 0xefa127c5231092 0x31405d800d15da 0x5ba1e7c15101ea) (w 0x1934540416f82e6 0x28946c043d58b02 0x12d465681a287af 0x40a10ec053043a)) (q (w 0x3341edc0ad0582 0xc0c868421d843a 0x1e7c18b831d0766 0x2b210ec39b043a) (w 0x10cc6ed82c101e6 0x30424086cd0206 0x3be210ec2a1043a 0x1c53383f7085a))) (q (q (w 0x281c0668ce9044e 0x87408182c1015a 0x1c53382b4843b 0x33467484ef044e) (w 0x40c16080ad140e 0x381c14e421d843a 0xf6c5038ce9044e 0x876150821d01ae)) (q (w 0x8740038ce92051 0xb146f08942800f 0xa1437681b102ce 0x1c02f821d19d2) (w 0x24fa02fceff0a8e 0x40a410e41679472 0x77c74c8806856b 0x234390887b0b4e))))) (q (q (q (q (w 0xdfc5fd83170756 0xa641b58421085a 0x86414184b700a6 0x18d426c81b11c0e) (w 0xad450380cd09d6 0x151c77f805f0606 0x1c030821d0542 0x17e1bf870c800f)) (q (w 0x17a0efc31d0f3d 0x17544f5405f819a 0x1ec60c808a8433 0x5600b8cb1002a) (w 0x22fc81e8d61133d 0x265a00bc5570016 0x5c4e689cf1bd2 0x1ee1d78808802f))) (q (q (w 0x4a10ec6c70a11 0x22e0fe84310116 0x141423f847d0bb5 0x6f43c287bb06e6) (w 0x273a0fec5a50b46 0x2522141c9f90016 0x267a15ac93b0016 0x5221b9c9f9063a)) (q (w 0x1cc52e40d981b2 0x60e197818280e7 0x1c08c800711c9 0xdfe1e384c8800f) (w 0xe7e1cf813b0cd1 0xf1e2cc83f90bfd 0x132c1d78f7501d9 0x91c2b340ed8992)))) (q (q (q (w 0xebe6648a5e848f 0xc621eec1292021 0x7a416e431984d2 0xf9e70485a487bf) (w 0x1bec3048847158e 0x2e1a1f9c6d10606 0x32c21f9c3f30b06 0xa52068ce8f01a2)) (q (w 0x2e436681e9011a 0x1bec068828687eb 0x2a2068ca490606 0xa1c36680150486) (w 0xfcc06880b907ea 0xc0c00386fb1492 0x27046b089b8802b 0x2c414340a9937e))) (q (q (w 0x4ac6ac80a9061a 0x2a2400a851f042a 0x1b444238845151a 0x1a2a00ac303000e) (w 0x15840a687e5105e 0x4ac4078ac70d82 0x1e41af8471198a 0x33c05d800d1976)) (q (w 0x3141cd81790182 0x1ca054c15101ea 0x32d43228deb02e6 0x2d4c4df40739746) (w 0x6d47b28073135e 0x19d2068c5a50376 0x342c0228b7504fe 0x211c40e8ac701a2))))))) (q (q (q (q (q (q (w 0x2114544884d1662 0xaec2de40d18da2 0x2a43688847158e 0x16945ba8044829b) (w 0x5443d810b1c12 0x2b1c522814d0606 0x2a43688847109a 0x18240524015800e)) (q (w 0x27b486f89b1059a 0x27b2022c0071382 0x270402284730d0a 0x160c06840a5800e) (w 0x2944ba89c113da 0x27e44e0804508e6 0x18ea022c2c9000e 0x79c16681a3084a))) (q (q (w 0x2961818015042a 0x1c054c2c312a5 0x42e62482b681a3 0x3443ac82c312a1) (w 0x15340454045808a 0x318a045c6fb14a2 0x34bc0a6c6090362 0x19d428f80b11c4e)) (q (w 0x2b1c052847317ae 0x26fc4d786d1108e 0x1146c98007008a 0x2a240c38db4808b) (w 0x201c40d8a5d03da 0x1c05d81551142 0x33c1cd807902a2 0x68a052c04501ea)))) (q (q (q (w 0x1ca0c3c21503ce 0x206c544834704d2 0x2284563882f100e 0x294057818708e6) (w 0x20bc00d860f07ca 0x22844038ac71036 0x54164815502f2 0x2ec06780f502a2)) (q (w 0x1141cd8079000e 0x4ac8338658802b 0x228c06780171f26 0xba414540179382) (w 0x3e6c5e082d118de 0x1acc115816502da 0x12e43f4821503ce 0xa0483384ba8037))) (q (q (w 0x196c00b801b08e6 0x2dfc3f486150bc2 0x1e8c54481b11eca 0x211c4228f6f158e) (w 0x1b4458d83750b06 0x26c44cf89c106e6 0x1b7c06789f91146 0x408a00dc015000e)) (q (w 0x2b1c48c86451976 0x4244228a89108e 0x1163688847158e 0x55418e8ee31141) (w 0x5441cd83b30176 0x54003801b008a 0x6e1f28186802b 0x17b2022c2150df5))))) (q (q (q (q (w 0x2d4c66f86c51936 0x15941e1879518c6 0x419c591806d0b6e 0x2ae455f8471159a) (w 0x20f407a40a586ea 0x198200ac0150213 0x297c11b405980b2 0xf7c09a88348257)) (q (w 0x7ac0fc8ef500c6 0x18cc095c2150256 0x6ee3178368836b 0x19d211bc5ed16a5) (w 0x31f418182870162 0x6d2140c2af03b2 0x26a44d6800b0b26 0x2a2432586410502))) (q (q (w 0x25fa140c6d1108a 0x221c05242d1855e 0xb44157898312fa 0x2a2442387a3158e) (w 0x177c14086d1108a 0x2c1ce40a5800e 0x16142f680b50a62 0x36445a98cf9181a)) (q (w 0xf141e0869308b2 0xb1400e895106ea 0x1fc43a687bf0586 0x192c36f83830ad2) (w 0x2a3456386530ca2 0x2a2442687c9108e 0x19aa00ec6d1108a 0x28e40f4808d03ba)))) (q (q (q (w 0xbe456689cb0503 0x2114544864b003a 0x1c05480a50da2 0x1a7a00ec0150d5e) (w 0x3152052c0410ce6 0xf0c05242d188e6 0x19cc1b0834a861b 0x2b1c3a483c30316)) (q (w 0x211c4289067003e 0x1b441ba83710cea 0xaec359895108e6 0x159425c82c3058a) (w 0x194c32885530efa 0x221411681d8803f 0xbe40c381eb042a 0x59a0c5c8451512))) (q (q (w 0x79c0c58a85058a 0x2114544801f05f2 0x2a400e864b0da2 0x763578015000e) (w 0x64c0f585f11ed5 0x19ec33c80fd0276 0x7e10a8593036a 0x2b420b3c2650d39)) (q (w 0x1ce4564401d803a 0x26044de8593036a 0x8da0c5c9b9132a 0x19d4833847b0786) (w 0xd34285422d86ea 0x28bc170811b0266 0x19d211bc5df0c5e 0x17fc1f2850b01f2)))))) (q (q (q (q (q (w 0x11cc4708371046e 0x406c8c60846f 0x8dc4d480d985a2 0x6d618b85df036a) (w 0x2d4c23890670785 0x2ba44e589ad06ea 0x8b211bc57f0b26 0x265c44589931f1e)) (q (w 0x1f3c0c58237036a 0x1bfc1c185650ee6 0xc5c320864b0ca2 0x211c3da8a8d158e) (w 0x62e36888451602 0x30546c1801f1379 0x1c4d389b92046 0x8b61e1868a836b))) (q (q (w 0x8de6de90670aca 0x159433983c30d2d 0xb4438090670ab6 0x4ac132c47314ee) (w 0x22dc07e434d86ea 0xdd4238823686c3 0x158c1ea89ca846f 0x1c0400f8ae9046e)) (q (w 0x2914544837504ca 0x2b1c546884d1662 0xada1b4c845108e 0x38941cec30321d2) (w 0xda44d48d83042a 0xda64228a89000e 0x265c44582371325 0x2a240c581b506d2)))) (q (q (q (w 0x21145468b31148a 0x1c3688847109a 0xc8418e8323062e 0x230c366418b863e) (w 0x26544de88e10b26 0x142c62b8b52836b 0x19d483380f90786 0x11cc53b82d1046f)) (q (w 0x177c1ba8f0b0256 0xc8c2b2831d062e 0x2b1c3e787730642 0x1b4442387b5151a) (w 0xda451c89ac86d3 0x6d437f88e11186 0x190432586510706 0xc5c191831d0316))) (q (q (w 0x1c00a86af003a 0xf060f38a3886d3 0xf042398371046d 0xdd44238ac70f6a) (w 0x222c4c9899b0da2 0x1dcc3e781b506d2 0x194437f83830aca 0x177c00386410c96)) (q (w 0xc8418e8323062e 0x54357801d0316 0x8de33c82ac836b 0x3c2c528839d07d9) (w 0x16042fa42ad800e 0x7c3808ee10ac6 0xc8c4bf837504ca 0xda625c831f0642))))) (q (q (q (q (w 0x2cc44238a8d0699 0x1b444228a89109a 0x158c380434d9e16 0xdc61ba83d504ca) (w 0x8ac0f5813500c5 0xf1652881e7030e 0xd3411b837121c1 0x2cc44238a8d0972)) (q (w 0x2114544884d148a 0x1c528839d0da2 0x29441ce8e251e16 0x291454483691e16) (w 0x21344228a8d1662 0xab400386d1108e 0xc5c19183210316 0x9941e0899a855b))) (q (q (w 0x2cc45228a8906e2 0x211c4268845151a 0x26544c986d106ea 0x62c25c81b5055a) (w 0xc8c3578015000e 0x7600e8321063a 0x15643b586b920e5 0x1a8441282cb01b6)) (q (w 0xc0c143418b8cc6 0x356414f80b1215e 0x1c3688847151a 0x9961818314836b) (w 0x350c7a742ada15e 0xc3c1ab83891186 0x27ac10c85810c12 0x2b1c7d581b5055a)))) (q (q (q (w 0x1f243208d59108e 0x1c4e386d1109a 0x11cc16642ad936e 0xb2e15d906712f6) (w 0x2dc3278cc716e9 0x3eac132897b0d72 0xb44239867520ce 0x2a3456388af003e)) (q (w 0x1c4e386d1108e 0x2f4697897a816f 0x65c2fb86750162 0xe3416584bb0362) (w 0x182430f861d16ea 0x8642c08adb16e6 0x213452288af13d6 0x2f64fc89b70da2))) (q (q (w 0x35644db80b70369 0x5415680bd000e 0x746ac89c713f2 0x1bbc14340b7800e) (w 0x91412182090c02 0xaec4bd8eab1472 0xa04168818b045e 0x190422282af1322)) (q (w 0x1f2456388af0bbe 0x16b44228b01109a 0x2c483389d50b26 0x211c5468d59053e) (w 0x2f5c28f89f90da2 0x2f64db89c70b62 0x1704327838b0f2d 0x3acc270809507ca)))))))) (q (q (q (q (q (q (w 0x182430f83c303aa 0x318c12c8020812b 0x90c04a82c30d2e 0x22bc4bd8a39048a) (w 0x164c4268b31158e 0xa7c058906713aa 0x2a341688bd70a3e 0x26942d882f3108e)) (q (w 0xaec4e386d1108a 0x2f415789910502 0x1c6ac89f9136e 0x252438985c6812b) (w 0x774718808d12c6 0x164c4db8a391186 0x5404a82af1322 0x3564368884d0f92))) (q (q (w 0x25600e80b7000e 0x110a05ec5810665 0x62e10a818703d6 0x11cc83382bd0785) (w 0xe344bd818b032f 0x2114457830f0576 0x2f44ea86090b02 0x2b1c42687c9148a)) (q (w 0x3df20dac6d1108e 0xe340cb86090316 0x2f44ea81b515b6 0x2544f582190b02) (w 0x2b1c42288af002a 0x213452287c9108e 0x271c4fc89b70da2 0x2dc4d280071ab2)))) (q (q (q (w 0x534145401d803a 0x127c28f80b10df6 0x21ac40b87e1174e 0x11c4181801f0016) (w 0x2de2dd86b8812b 0xa4c24f82d108f6 0xe2c40b87e10fda 0x155c03b886b013a)) (q (w 0x254057801f0016 0x7a204ac47101fe 0x2341508a3900ce 0x90c42a4067802a) (w 0x1f8424f80b11472 0x2ec238800b10d6 0xa4c05b414d8182 0xb4404b814d015e))) (q (q (w 0xe2c40b87e1093e 0x155c03b886b054a 0xecc033800b03be 0xe6c07f8015012a) (w 0x3042388155019e 0x1c00e80bb018a 0x2e9c163849e80cf 0x204c30f861d151a)) (q (w 0x192c1288c151cda 0x3fc36f8067011e 0x11c40aa80cf0736 0x7405d80c50182) (w 0x2342e14067800e 0x17cc10280fd075a 0xb8416f81310266 0x164c3178a2f1752))))) (q (q (q (q (w 0x1f8416886b880ef 0x256435809d102e 0x19042ff808d007d 0x159403b80951b06) (w 0x164c00f85571812 0x375c537409588e2 0x2b1c54687b7012f 0x192c2c08c151026)) (q (w 0xe740578095011e 0xc841d98f0b14a2 0x19c18b8323063a 0x3fc00a80c108e2) (w 0x554067839b018a 0x19e00e80070176 0x4fc33c83b1028d 0x3541e38406812b))) (q (q (w 0xb8419f8ef5060e 0x8dc1ab80491186 0x164c003809500ee 0x77471883da80ef) (w 0x541508a391186 0x394a04ec067003a 0x2de325860915f2 0xe1c2cc80ab0165)) (q (w 0x29442b581ff05ca 0x2dc1668e270116 0x3f72055c30306ba 0x11cc3cd817f1c62) (w 0x18240d881c90316 0x2f347298a6f16e6 0x2ac381886b102e 0x2ec0aa80c5002a)))) (q (q (q (w 0xe6c3258067000e 0x2740478581019e 0x93482a40ab803a 0x4ec07e813d05be) (w 0x87c0fc830503fe 0x79c0c383c50456 0x9ec25040b3842a 0x2dcc135827f0372)) (q (w 0x2f343cd8b3114de 0x21ac43688170fc2 0x160432584730e06 0xecc05b80b281ab) (w 0x79c115811b18a2 0x2ac05780d5042a 0x5404e808f0c96 0x33c1cd80c501fe))) (q (q (w 0x7400380bb02aa 0x9ac0be409d80ce 0x202c1c8838d04d2 0x25a055c5810ede) (w 0x2b6c4098ac7151a 0x1604134826b072e 0x156c29282a8812f 0x11cc04b8a792126)) (q (w 0x23c32580ab0c96 0xf141ce80af00ee 0xc841d98f0b14a2 0xc5c0968323063a) (w 0x540aa8067013a 0x33c1cd80c501fe 0x56003801d0176 0x3c472d86d5165d)))))) (q (q (q (q (w 0x7ac75982ab0326 0x114221830b0612 0xbd41c3401d842a 0xc32022c3031c4e) (w 0x32d441e40678faa 0x1abc36888451512 0xc0c70b830321a6 0x25e5c6810280ef)) (q (w 0xe6c06790d301ea 0x360a03bc30300ee 0xa1204ec9cf159e 0xaec63740ab8606) (w 0x36040cd80728167 0x1a5c12c8d931bc2 0x211440e8b311512 0x11c43688847109a))) (q (q (w 0x3bac86f80b307da 0x7940814073a15e 0x3d41cd80cf0167 0x2cfa05bc2c900e6) (w 0x1c05b81510576 0x3c044e740b780ee 0x160c70a80ce81ab 0x2852055c0ab13da)) (q (w 0xb3404581319186 0xd8c2ce41338606 0x22c46186cd0992 0x182416681330117) (w 0x5405b84db0156 0x4c0e140ab8606 0x8a415c8d8b030e 0x4cc58883030096)))) (q (q (w 0x280a025c303050a 0x207c40b8a6d0362 0x42c0f68ee1038e 0xc0c00383171b6a) (w 0x21ac40b83e68267 0x4ce1818133196a 0xd3c02087bf0fb1 0x1a5456e854906ee)) (w 0x2b1c5988a450b46 0x278c3688847109a 0xeec0038133137e 0x99c87b0972))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,465523227511552005697920345700783280603160),(2,140203437547703),(3,2072789),(4,140204713058487),(5,1720444882751512638),(6,116561655300165),(7,1643068319514160961698552676130850),(8,109411845445267746617696335),(9,734173611150237787),(10,139654957236424),(11,4259769042875852958265014163250872237725089836),(12,1053968765165699183),(13,139102650056779),(14,42041622597266068543780514231361421353),(15,1139539913844678746),(16,22971509232241996432949276),(18,1638537),(19,7707630123939681408462028804554756),(20,968389382431424665),(21,1787965339641208836),(22,529876120173710735150827659314),(23,1148544913002537143),(24,72846340961487381234901150),(25,38388006967741344731799556),(26,4612194981815633010738),(27,60149798141751235799932432834730622980),(28,140754468823221),(29,139100368904345),(30,2089050),(31,71939646596776410226450632),(32,1513254010252525640),(33,1245321),(34,76776124661008969470795957),(35,14943574136288721600516),(36,8781713157805590405275),(37,5152358509531585983655672249016501),(38,111234309995293603218694183),(39,118209782341785),(41,14295916634),(42,1842014031989407748),(43,15906611389),(44,33854018603831621241389086),(45,1491064),(46,9298212921440498843690),(47,8117526771866264838297),(49,13691617436),(50,17114734779),(51,7870486084240794602875788242157572),(52,1531292598487629901),(53,948299853193820267744699162628),(54,222656339492894),(55,1657386792527724585),(56,1040456322788065461),(57,5152326321276437878995992984780858),(58,7969952816527339593890),(59,9372085532107277295797),(60,1080992561953177711),(61,1040450275608535235),(64,103366773562278190124818451),(65,127008023158985),(66,117661972004869),(67,16108036326),(68,563012081935884361),(69,42208120900179232026935248013607002203),(70,16108036296),(71,15436021862),(72,131405465510039),(73,208915598581789),(74,71032915266500453622800504),(75,572023130957897790),(78,72543444955364978817089627),(81,127242468005662085500534803),(82,61151302975540049868497496819049398276),(83,5977456734395329323099),(84,14228070484),(85,76776124679022815607169136),(86,10201530392),(87,12080578612),(89,6641399889666396479546),(91,9372085532107277516987),(92,127008828203161),(93,14228062292),(94,886472674627851054566368518217),(95,10182836931263069331474),(96,14362280022),(97,873797844385079445),(98,13422755912),(99,16912449656),(100,14295916706),(103,16107110512),(104,16979533908),(105,596759038729742039199466143952),(106,1080992567791558742),(108,1166158401069655843644033354923002931170460797575506397768867029303326),(109,1540281106178498585),(113,297131906443057227474093228055),(115,1085494518219350199),(116,873787398823288983),(117,623994324130717185556929380549),(118,1040450275608510617),(120,12214796342),(122,15704457322),(124,1270046982769172501),(125,309508586679007398065590206468),(126,13825851550),(127,983045),(129,983080),(130,8456454184),(131,141304291885296),(132,1917034),(133,76472491145444577565401269),(134,1044962120432115823),(135,87971199107220),(136,1148544910854299700),(140,1474680),(142,1144052859925217400),(144,589434359556551355856637548077211856322564),(145,1032513932521261816586825326677),(149,9335124487213514326106),(150,139650191523903),(151,12765570287955625025562),(152,127008023060642),(153,2821362810129227920395606288331408294575718508),(154,102814874558554),(155,15533122346360974778418),(156,1657439569421631529),(157,102815008776282),(158,873801142919979098),(159,927846539149631608),(160,1080992567657341012),(162,567659611650740237131398539411679724404740),(164,31608786783903552322944493797692688067226759446546),(165,15385147557460670873604),(168,15704457325),(169,72544035616010893576929432),(170,109959216537669),(172,12148023453),(174,1153040265822584984),(175,9298230999066229366940),(176,3615985226845662887958),(177,13208949749344904347686),(179,61146779990761728292828561327259877380),(181,1148531166959419555),(183,1540278906819960863),(186,129660762420795607546544150),(187,9372080998813184933980),(188,15704457315),(190,36270652577777240387076114),(191,102266796179507),(192,115462278168666),(193,6899906530270782898326),(195,139102650974298),(198,6752323569931961704584),(202,9372081028507381710934),(206,1342104577746755623),(208,1153060607593382069),(209,120960373571674),(210,14227791877),(211,11602063189906718934246233570169546430020889837572),(212,1085494518957596873),(213,1753174),(214,842272647731691668),(215,4612194979067458134084),(221,76473339799274549836742746),(222,10773132750418941878306),(224,990910679170490528),(226,140203236450487),(229,1612349146650714147),(230,69825900961833),(231,126452293746778),(232,487303126865525480055846476614610593136644),(233,3136257265096450080786),(234,8707921664714904912044),(235,10846928735012546469922),(236,1491124),(237,1044949476249747652),(240,100067236438181),(241,1022658461473636684649176801284),(243,14430134362),(244,14161297498),(245,129206375243866),(247,562164749229097570219575013296928326828036),(248,17114734775),(251,4686035994709265653819),(252,129206240960602),(253,140204712616119),(254,266422432616859264511210011520750966763362306937339908),(256,9408767322481753350302),(257,563003835665784909),(261,129206509461594),(262,14832803930),(263,14832738394),(266,16980353114),(269,14832468058),(270,12765561280205473341466),(271,1058466872805679194),(273,121510330343514),(274,121510330736730),(277,120960373178458),(278,528179384845401674364427561663048859222020),(281,1085496718383702214),(282,1531273906924200013),(284,69293758047160790948467845551450456068),(285,990907380299677786),(287,63478344428853673645614443581560569860),(288,140203907670217),(289,963886882651136091),(291,4649007395823642066974),(292,1657386792661917744),(293,1040444776372428953),(295,76169705896360454983950356),(297,14021128846213328314451),(298,4685981960857706684457),(302,4686036004055584063548),(303,4036588706510639401915147547395314026906009604),(304,107603031922717144818294820),(305,5152313940969350606445128260706462),(310,14499703851815465615364),(315,163425616602537183590800834564),(317,33618507345082014392128646118652497595288913068036),(318,36573511307567041064845342),(321,115461787800168096466690110),(330,127558852468899),(336,182),(337,563016481123295317),(339,1474612),(344,983093),(345,1040449723704975513),(346,115461787683040419885072408),(347,9335007368884191142040),(351,1491065),(358,1139540460647653466),(359,855787295844065370),(361,208922913775675),(363,8117535782364524372128),(364,69521204589670952259354774),(365,8117540287063193460898),(366,8117513255019129094234),(369,119311441002568),(371,140204712771767),(373,7018530795329408935213364194852890),(376,1720444883556851791),(377,227054654545955),(380,210015244476447),(392,14228742341),(396,1787965339506991108),(397,544997684567212080),(402,1319590976985120772),(403,1148536115969843353),(404,1540340482491244631),(405,1517749360589422596),(411,140201558532279),(412,1783477685348655150),(413,117571836378654073933676548),(414,139651869827254),(417,1058459723429593178),(418,38387379751426189114761278),(419,486442641329258546),(424,8707921675710759395486),(426,128451984265228652957433923),(427,1071986469458370723),(428,1062978720179544154),(431,4685981960859585994825),(432,8670897558983346995354),(435,860257355937046615),(441,1144046259230605375),(444,1657386792527945775),(446,1035946124077449369),(447,66498890040633829231206560),(448,112163609419970),(449,1765480880501809182),(450,118211393167510),(455,12618144951404268740681),(457,1071986469458436186),(460,12027664488512367419458),(461,17046683768),(462,76473229051248417795694773),(463,8892393622245230207066),(464,572019282264277054),(469,140204713017525),(471,71939757200665364160536739),(473,12483231802),(474,1071985917353828522),(475,4746608772218712112815189873090613),(476,4612172461069321281586),(479,1603340848153141321),(480,129208120172634),(481,1747458785141817348),(484,138552223965370),(486,8707921672961913077850),(487,8634031099576289296471),(488,14463967798671845343323),(491,76773652545041582827331666),(492,264946674236686412472698241028),(493,1245304),(494,1414180314733256735),(496,8560262141533687955592),(502,116560313131092),(507,990909029164458132),(510,1711436585461522509),(524,195719647174733),(526,1085496718316462281),(531,572004986935042073),(539,8818602140153620652183),(543,1486240109874995269),(545,1139540462862434485),(548,38388006967739695195922436),(557,1076469725167837367),(570,127008023060630),(571,7708226811039650114531746854019076),(579,1148536116775182519),(582,118211795583124),(584,131407411994782),(587,1860056470931546191),(594,1035946124077473945),(596,1080990362929963048),(605,1747438439814627332),(614,1769956437951479812),(618,118211795869897),(624,1783467236833591300),(636,1823999633479925764),(637,1805985234970443780),(663,28110846098317549125206020),(676,13578415989046484197455),(682,224855362748446),(690,213860246470686),(692,217708537167902),(709,1612349146651091011),(728,117661972283475),(731,215509513912350),(733,1751936541212688388),(735,544997684701651024),(736,1787965338231652356),(740,1769950939722170372),(746,66527702081604),(749,1823994135250616324),(765,1067474619869798548),(775,1657386792662163501),(779,14315236411082597957636),(780,208922913775708),(785,255041944849009797557095907332),(790,562164749229097570219685738814962668101636),(791,139104127639708),(793,9335124487216131694765),(795,1751970081485447198),(796,8781708649255744790698),(811,225328059175747842285173432324),(819,1022656044101626310457158811652),(824,132507192058014),(830,140203773485214),(835,60153611234756722313895573175625154594),(836,23576857594774246886965252),(851,63478344428853673424253514696039317508),(855,16107118704),(864,3984938119419493163028),(865,23576488659887275137712132),(868,918837140468916378),(878,1486237360290619461),(884,37783101322573158881386537),(885,4685981960860928368719),(886,1139539913106489500),(890,1062978718233084067),(912,8560329698827304501431),(921,23576045938032805247467550),(931,129208120172757),(932,3547457),(944,119988027662287466500734994),(945,9372081028507381694548),(952,210015244501039),(953,3219739),(955,13208440770560141221967),(957,129207784612002),(960,3219749),(961,3252517),(968,3219755),(971,126034132625999394608021571),(972,199567937781810),(973,231453774987314),(975,572007186294095894),(976,3383611),(977,3416379),(982,9372081028507381448758),(983,3383643),(986,3416411),(987,229254751731762),(996,3481929),(999,3219787),(1008,3449173),(1012,210015244632123),(1014,3449175),(1021,8855473099851636269140),(1035,3449189),(1038,3416427),(1040,3481963),(1049,4612194985665668808784),(1050,1058449279075770522),(1054,15704465514),(1056,1071985919098699949),(1066,12148031636),(1080,9445872508402115453085),(1084,14094393462680986837086),(1085,15705358435),(1090,1491096),(1104,195720318378052),(1114,13135225823437870047300),(1115,1058448729051619482),(1119,210015244501051),(1121,14430134434),(1125,8892402629447102578844),(1131,581896806049302865661597753496),(1136,1071985916682657955),(1138,1474681),(1146,14094852773211485650975),(1148,32644613074284487991795737),(1152,465523227511552004791115300514372415275012),(1174,113262516822174),(1203,1148557008905388090),(1280,14094393464880010092584),(1283,117110136406169),(1284,1720444882751512635),(1285,68726389317673),(1286,3984960641266122113097),(1289,117661971931176),(1290,127008023134409),(1294,16913350765),(1299,1053944575775555645),(1308,15772475602),(1309,3481957),(1314,3481959),(1320,16980353196),(1321,563009331613106212),(1324,12147007509),(1326,1630365194897940522),(1327,1071985917487964323),(1328,1342104578082299938),(1334,195720318345252),(1338,563016479982395465),(1339,186923084324869),(1340,4685981958111276711986),(1342,108211478892380371997573199),(1346,118211594346649),(1348,3383679),(1350,3416405),(1352,3984978655114875707442),(1356,14430150806),(1360,3416445),(1362,1040449725517029526),(1364,208915598639163),(1366,15704498285),(1369,1085498367583903945),(1370,1860056470931521615),(1374,140204713009335),(1375,210015244656687),(1379,3416421),(1380,1540300897656692758),(1382,210015244443679),(1383,3137657),(1385,38387564232380473401860137),(1387,1612358493171146790),(1390,1612358493171146822),(1393,13134590733973237112873),(1396,23892639749),(1400,208915598811195),(1401,13208364209366475923529),(1408,3383639),(1411,210015244501047),(1415,186931338715141),(1418,544986138151632964),(1421,69827109306430),(1427,1071983718196240547),(1430,1153035867306328217),(1432,3481969),(1435,9298154426878924521628),(1441,68727597793372),(1444,563012082405703748),(1446,208915598762076),(1459,1657386792662171689),(1462,1540340479806816278),(1463,195720653922372),(1469,563012083210747952),(1471,195720251088973),(1476,4686036006805235810352),(1478,572019282264178729),(1482,486442641329111076),(1484,66527702040612),(1486,1531271707766530077),(1491,1531274456680013892),(1494,1720444883825385566),(1497,140203505017022),(1503,227055728476210),(1507,4686036004055584309303),(1510,3449191),(1516,572015983461122086),(1528,7969952806079697199240),(1533,8707921672961711882405),(1550,132507057873052),(1561,1724932538856071221),(1562,1148549310846885972),(1570,1657386792661942313),(1572,118210252169369),(1577,572019282264227881),(1585,1603340846676647972),(1589,8781708649256550088871),(1593,572013783364026447),(1594,1540292101295194191),(1601,196271215050812),(1604,208915598368813),(1605,1603350193733214249),(1610,12765570287405265166362),(1615,1540282755446382662),(1620,990910129817329860),(1621,1531274456948449348),(1622,13624737989),(1626,1720444884228071486),(1628,120960709206164),(1629,1603343596932210761),(1647,1342130966160039973),(1648,209464213651524),(1652,117110606307481),(1653,1153061703145193624),(1654,209463542431794),(1656,1720444882751512631),(1659,1657386792662163497),(1660,13135613063733839470612),(1665,68727597793340),(1666,208915598770235),(1667,17114833134),(1669,66527030820914),(1671,68727597662268),(1681,8707921675162345595042),(1689,11584825526704914251795),(1705,1720444883556819023),(1707,1711436583984922653),(1708,1144030867007455301),(1709,12617982821817884336153),(1714,25502392365),(1716,118210252169375),(1720,1720444884026581023),(1722,1148547113099509926),(1728,66527634800690),(1729,1720444884026613847),(1736,23891640325),(1737,128654941036650),(1742,3137883),(1744,140203504681135),(1747,112162871140533),(1753,1630365194897940554),(1754,1139515171880214698),(1756,1711436585126027341),(1767,1711436585126027349),(1769,195721459228708),(1776,66528037658660),(1781,1657386792527847503),(1782,210015244574767),(1785,15385080012813586153514),(1789,12618144960200965808201),(1792,130304745840813),(1793,572017632728244265),(1795,11544092837),(1808,103912238424172),(1811,1139540462862295221),(1812,1400997),(1813,4612194975768654815305),(1816,118209782268057),(1817,140200283398310),(1824,972895731106373791),(1827,8855509136350269907053),(1841,4612172461069388365874),(1843,4686036005156035461182),(1849,572025878461775931),(1850,572025879401316411),(1853,4686036005155968368732),(1856,1896066026765459524),(1858,572025879535648827),(1870,1153061706769293465),(1874,88521290481813),(1884,14832804012),(1890,9335124487216131555484),(1893,1135028614817333413),(1894,9298154425777734983833),(1907,14362288214),(1909,117659824758870),(1919,16980517045),(1921,8855473100951147896918),(1922,140203236188335),(1924,17114833086),(1925,1139539911093215405),(1929,8781708641010212880551),(1933,12765709898993914953754),(1943,4612194985665668538409),(1954,140203705950367),(1960,1612347497383321641),(1978,15503868067),(1993,1080981572541087827),(2001,139651869827258),(2009,17046683769),(2010,138554573144173),(2019,1711499815500619836),(2023,13135225826743652696132),(2027,16107602032),(2028,918837140468826260),(2039,572015983460925502),(2045,12544200348022960726045),(2048,873798943896707223),(2050,7748506314299954946196),(2065,14094267337698205089876),(2068,1245305),(2072,1080992568865448047),(2087,8670938104025115451543),(2099,544982289659494429),(2104,229260322119787),(2112,1144046255204180077),(2115,13577366650333441122352),(2116,990909030104211609),(2129,15436513382),(2135,17047126142),(2138,8117526774615043907737),(2141,15436030054),(2149,14021056788617881100317),(2154,1058458075168858268),(2158,1067456477927514210),(2159,131953475919984),(2164,9335110968168362188953),(2168,17114734827),(2181,1711499812279394396),(2182,1080966173539901532),(2183,972882533544042632),(2185,104465886863513),(2197,1080995317913796767),(2198,14094370921041806483550),(2206,563012082740985903),(2208,14228570196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2476098 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c18b810b0259 0x183c3c8819c828f 0x2cc43de81630bd6 0x21b41cc8bcd103a) (w 0x3fbc1a2886b10d2 0x23c3758147196a 0xb241dd813301ea 0x40c443d80ab0972)) (q (w 0x2ae00a80b70096 0x2ac304808b0599 0x2dc26d83030096 0x2cc07a404b802a) (w 0x12c1648fd711ca 0x12c03b90ae8097 0xdbc32d86c28097 0x2a242d187e900ef))) (q (q (w 0x157c1398275158e 0x342c42388450ac2 0x22e2c186d11636 0x284c43f8953063a) (w 0x20f4161894f12aa 0x5a055c04b000e 0x9d454487e900ee 0x21142b0855f04e6)) (q (w 0x11c43688b1b1a16 0x27b42c1899f1146 0x27b41b986150c26 0x1c0a0804b0dbe) (w 0x20f200bc0ab01aa 0x5e05580170c16 0x33c1d9831d012d 0x5e025801701ea)))) (q (q (q (w 0xc6c03782590379 0x104323801080ef 0x199c3bf87d500ee 0x2cc47e78b7f06de) (w 0x21141398ac7103a 0x37846c08847109a 0x269430585830da2 0x27cc4e389f90b62)) (q (w 0x9e400b839b115e 0x12c00a83bb000e 0xc74238808a8023 0x1cc4b5896d1106) (w 0x364c86f860b0576 0x1fa42388c32802f 0x5e406080af0766 0x5e00b80bb00f2))) (q (q (w 0xe6c4f985b107ad 0x12c0038011002e 0x5e1618a008023 0x183c21a8199001d) (w 0x5a007ca5d0d2a 0x3ecc36888451512 0x2dfc00785a4802f 0x21b440b881d1662)) (q (w 0xe845c6886b10d2 0x2852007c31d0fd2 0x9e4007407383ce 0x33c07a81510776) (w 0xecc0bc80790176 0x5402580170736 0xedc00d400f800e 0x3c057831d0742))))) (q (q (q (q (w 0x33c03c81790766 0x4400b80f50736 0xa0a007c0070096 0x16b400f80590642) (w 0x2040a440118bbe 0x147c2ab8283046a 0x273c1648e27059a 0x16042db87cf21ba)) (q (w 0x2b3400889e50cbe 0x1ed454683030bbe 0x2c0463a8a89108e 0x464e786d1108a) (w 0x5e16686310255 0x3e4c4e08011001d 0x4d41724011800e 0xb3400b86ed0be6))) (q (q (w 0x27400bc303042a 0x4686f800f0022 0x32c15a8317056d 0x2b3c18182c5050e) (w 0x272a00dc0070c5e 0x29442c98f0b06ce 0x5c00d8e27008a 0x6e008864b001e)) (q (w 0x362025c00707d9 0xc7c54687b51602 0x2c2ab8847108a 0x3bac040c2f90da2) (w 0x7c17c83830f9e 0x192c16485df0776 0x192c85186530ca2 0x12c36888451512)))) (q (q (q (w 0x4400780150036 0x3c2c528839c8037 0x2b3c025c703062e 0x22e00d800f000e) (w 0x25c204bc19f03ad 0x1edc04b831915ae 0xdbc34a8c450b3e 0x8b402890670082)) (q (w 0x15942b4878d0faa 0x1c0c55f831f00da 0x35c42388a8d092e 0x6946c1801f1512) (w 0x2a2400a83bb000e 0x21145988a451dd6 0x3c3688847109a 0x22c068801b0022))) (q (q (w 0xc5c1ce81188023 0x128200dc0070016 0xddc2908c9501f2 0xe0c2b2877300ce) (w 0x2b2033c6530ca2 0x50c0338d5b21d2 0xb241dd83030dda 0x1c05d847101fe)) (q (w 0x21ac3f687e10aae 0x21b459888690f6a 0x164c3198a510036 0x33c325808f003e) (w 0x3c00880c10c82 0x6e0088119002a 0x1143048b670205 0xbaa00fc0cf0b26)))))) (q (q (q (q (q (w 0x188c2db80a10f9e 0x9dc04f8ac8808b 0x162c53c819f0522 0x2cc400f808f15ae) (w 0x21ac43687ed179a 0x9e400b804b0aae 0x33c07f82c9001e 0x4405d80c108e2)) (q (w 0xfc200bc01b000e 0x9240b3401b8822 0x4400b8118803f 0x168c2c380768023) (w 0x6ec0308442802f 0x5c2d5404b8c5e 0xf0c052837704fa 0x239200bc5650faa))) (q (q (w 0x400b81430096 0x2cc458082c5055e 0x211c4268845158e 0x19041dd80d10da2) (w 0x8540d285930b5a 0xe0c3c086530ca2 0x1c00a800f0d5e 0x202000c2bb159a)) (q (w 0x265432883830f9e 0x2c45f877106e6 0xeec00380010aae 0x16b400785df002a) (w 0x447738acf159a 0x1e5c00d85d48003 0x9d431185c906de 0x16042db87b70f9e)))) (q (q (q (w 0x267c4f282f30cbe 0x192c85d401788e2 0x21e42ab855f002e 0x21140d285df159a) (w 0x1c3fd86d1108e 0x3c0c36888451512 0x6008800f0002 0x14402083490d39)) (q (w 0x21345468b31045a 0x159436887d5108e 0x267c445855f0642 0x1fa456687010e06) (w 0x6ac56783bb2046 0x4400a8001000e 0x5e16080ac8003 0xd9412180c30511))) (q (q (w 0x3b142ff801d1c52 0xb04056803b0c5e 0xac40578a390206 0x1904325808f0b26) (w 0x33c008800f000e 0x2fec142401b8002 0x30c0ea83650612 0x28e400e824310aa)) (q (w 0xcaa00ec1030b26 0x1ddc3db804104ea 0x23c2c0858b0396 0x9240568609003a) (w 0x96c1608b670d3a 0x2f3459881190206 0x1fa4435886910da 0x3041d984710036))))) (q (q (q (q (w 0x407f80cf0176 0x541dd80070022 0x3ecc1cd4001801e 0x2c9c09840018002) (w 0xc440a940118752 0x11841d280f308a6 0xcbc19680fd070a 0xf84346401b8216)) (q (w 0x38c419680870086 0x7626d810b0036 0x46008843708e9 0x61c26581f9209d) (w 0x49410e403b83ce 0x74412b8353003e 0x7e13a82730e66 0x12e2ad843d0a09))) (q (q (w 0x7c2ae8129025d 0x9ec026801f8096 0x14656e8ad704ea 0x116c26782970039) (w 0x4426d810b0036 0x2cc45748050803b 0x205c5e6879b0f6a 0x1fa4435886910da)) (q (w 0xeec325801d129e 0x444ac85810972 0xec7d9895308e6 0xb0c15782a111ca) (w 0x426d800f000e 0x235a00ec6af002a 0x116c1c284c901e6 0xc0c085801b027e)))) (q (q (q (w 0x7a00dc01109b6 0x21a43da881704f6 0x2b5c56e886d1662 0x192c3f4886b179a) (w 0x38c400b827508e6 0x2cc456b81c9009a 0x21b440b8bcd0f36 0x11cc1d987e910d6)) (q (w 0xac4057803b0036 0x44047864b0b02 0x33c05d82a1051e 0x136c00e80ff0736) (w 0x1c00780010972 0x8aa000c0150776 0x160c4df400f8276 0x477f88e4802b))) (q (q (w 0x11cc2928ffa8037 0x149419c812e803b 0xdbc0e985c10cae 0x477f8118803f) (w 0x7bc40340018036 0x28342d182750a4a 0x11cc2c48a9106ea 0xcd400980a68037)) (q (w 0x8842fd8db505ca 0xf418186f914a2 0x16ea009c3ab0e3a 0x1dfc17685651a66) (w 0x7cc0de80210cae 0xde420983eb07d2 0x36cc2f58b670c1e 0x1e8c40e8b3116de))))))) (q (q (q (q (q (q (w 0x1b44423884d158e 0x270461a8de10b7e 0x190401e8893137e 0x127452c8b988077) (w 0x27b42c181450a4a 0xf45468a7708e6 0x9d41b78324809b 0x37846c08b6f037a)) (q (w 0x9e45b3825912b6 0x1a5c01e8a7708e6 0x2a3459882f3009a 0x211c4268845158e) (w 0xf401d84730da2 0xcda01dc64104f2 0x1366838f090d02 0x4c4b3803b1a0d))) (q (q (w 0x3bfc38e800710e2 0x4e00083ab0c12 0x15cc2bc84f519d5 0x1c7401c80128077) (w 0x1c7401c40138002 0x684232803a8073 0x6c062871d10e2 0xecc01e8d070c82)) (q (w 0xeac304808f03f6 0x3fc05d803901ea 0x13477f8013000e 0x3802009c0010542) (w 0xeac0098a5100ae 0x6e47280138002 0xda01cc01303b1 0x207c3ee83dd003a)))) (q (q (q (w 0x3fc09b8bbf0f4a 0x57200ec26708e6 0x2b422588f905c6 0x4c1538e9d05ce) (w 0x1c05d84730e3a 0x24683912b007a 0x455e8151009a 0x54407a8179003a)) (q (w 0x341c55e83b30c82 0x6c05d803903f6 0x4c153803d000e 0x1e642f540018002) (w 0x260a58846800f 0x1b42009c8e50231 0x30741cf40098012 0x214004401b826a))) (q (q (w 0x14ac101401d8a46 0x31c64185a8806f 0x8f402c40398002 0x2c6c188f5071e) (w 0xee5808a8908f2 0x169420c82170a5d 0x173c069404d829e 0x146332859308d6)) (q (w 0x2a2401d86371b05 0x15c0b7800a80af 0x15e5808a8908f2 0x2ad447a877100b1) (w 0x2a2423c85571b06 0xd641a840619602 0x1b9410b85a480cf 0x82c0c040778c4e))))) (q (q (q (q (w 0x22e313826c8103 0x2f64434819d1be5 0x44b04097975a 0x27e0008312813b) (w 0x41a052c001018d 0x459b40a78002 0x2be00083c88157 0x472059c0011f69)) (q (w 0x476640b78002 0x3460008762818f 0x652069c0010f59 0x40bb40d58002) (w 0x3ae00080ea81b3 0x287207cc0011d95 0x40af41078002 0x176000805c8217))) (q (q (w 0x1412000c001049d 0x87c1b0411982da 0x444a08ec00f0036 0x36e425d4125865e) (w 0x3bc0c141298c2e 0x4ae45b80fd031e 0x1f472080f705b1 0x4c61978d6880fb)) (q (w 0x3f2099c2f71aad 0x2a12007c00f043e 0x1164419413b83ce 0x36c05641418c42) (w 0x7a400740db8182 0x51613c80128287 0xb6a0a3c20b08a5 0x224a0a4c01309ce)))) (q (q (q (w 0xe14496414d961e 0x26541df899282a7 0x4c838899c82bb 0x228c00489c082bf) (w 0x32e4752837e82c7 0x2a6424080f71952 0xd6c1c040f789ce 0x33a484484b7015e)) (q (w 0x59e00984eb019a 0x271c4ca8a091371 0x17c031416d8a46 0x401202fc0131d72) (w 0x38c40ee892d0186 0x26e20b7c0131892 0xee4d389c70076 0x5de4c98a751329))) (q (q (w 0x3dd4269807b00e9 0x22d203ac0130902 0xbbc0ae407b9ab2 0x2b1c55086e5144e) (w 0x14c51c415d955a 0x68c0ab88ca8307 0x155c4dc41578302 0x27200ecb1b003a)) (q (w 0x2b3411c409d8586 0xf2c05582d68303 0x133c06580af00fa 0xd040bd910f0996) (w 0x3cc26f8289050a 0x4c252804f1892 0x6442358574809f 0x89c07c806302ce)))))) (q (q (q (q (q (w 0x33a450384eb015e 0x432c045407d8026 0x253c4a985b71a0a 0x354c1618acd1bda) (w 0x21145448aa1151a 0x42ec0d286d1108e 0x13c773807d013a 0x2ae15f90291f66)) (q (w 0xec02b8c890251 0x4cc0a589b9134e 0x21145468aa1029a 0x1a440bb86d1108e) (w 0x5ba01dc0ab0b5a 0x77446180f3154a 0x15e6248e311f46 0x399a057c0ab2052))) (q (q (w 0x170c1198641020e 0x15d4061851f0746 0x63c07783170226 0x6a401882950496) (w 0x2e42e7846b09ea 0x3c4c0ab40cb8026 0x4ce7d1820b0532 0x30740ee83930185)) (q (w 0x3bc0c6829d021e 0x4cc1258263031e 0x1b44423815d0cca 0x3ecc06580250076) (w 0x1f404e80b90202 0x4c05580af2052 0x30c07481128077 0xec15f40ab8026)))) (q (q (q (w 0x19e410588408077 0x32e51c815e815f 0x2fc425b83d30af9 0x33401d80a709de) (w 0x89c04f815b01f2 0x4c8148ce9140e 0x281c67480f902ce 0x12a2074c0132052)) (q (w 0x2c9a0abc09d0586 0x3e8c04880d716da 0x7a40ee8299053a 0x8fc065409188de) (w 0x442c0b688f50122 0x2ad45508a891602 0x6942388847108a 0x27415f8ee70da2))) (q (q (w 0x55c07480a90d5e 0x55c159803b1f66 0xafc7d990290076 0x8c004403b8026) (w 0x38846744023962a 0xec8788107013a 0xa8c01e40918026 0xec8788107013a)) (q (w 0x59a048c0910152 0x5ac0ac84eb0382 0x6fc70380f9013e 0x3345038ce910aa) (w 0x27e00982bf0076 0x27c05485232219 0xec01e809d0122 0x20407e403ba052))))) (q (q (q (q (w 0xec00d82e1065e 0x369c31583cc8123 0x27e10388350b36 0x27a065caad1a05) (w 0x1b2204fc0130036 0x7a411d800f03d6 0x364400a804c801f 0x8e2398022802b)) (q (w 0x1364578009138d 0x3f640df813d0359 0x88c112837b00c6 0x14c27790b50966) (w 0xc2031c013019a 0x35e2e780b9024a 0x2154174809f0195 0x4c066803b19d2))) (q (q (w 0x27c0f4811c8197 0x35e06b801281d3 0x3e00d809f001d 0x14630480511559) (w 0x1dc85d81811dcd 0x2ab443d8d03029e 0x2a8401d851f01d2 0x2114544884d148a)) (q (w 0x1b444238ac715d2 0x22dc0f4809080ef 0x1864174801b013e 0xec03b80919a1e) (w 0x1de36888471542 0x3d4436e81b30d0d 0x2ab44f988b51732 0x291440e803b0592)))) (q (q (q (w 0x2b1c6458581109a 0x20207cc6d1108e 0x6c04f812b03d2 0x29f43e9879501f2) (w 0x1604645805509f2 0x27544f5809300d2 0x1dc4b189c70b62 0x2a845228b0115d2)) (q (w 0x21344228ac7151a 0x4ec06b86d1108e 0x4a031c03b00c6 0x18c15f400f801e) (w 0x89c180805e80c7 0x17e0098a0719d2 0x54a034c5230151 0x38c462480f30262))) (q (q (w 0x2914544823880ef 0x211417d832305fa 0x744de8847109a 0x21400486d11a1e) (w 0x1dc026810100d2 0x40401d80d700be 0xea004c2bf00c6 0x1b444238aa10122)) (q (w 0x125c47a86a6803b 0x2c467c89a9135e 0x9840d88217051a 0xba45808a8904a6) (w 0x2ab437280150026 0xec00e851f01d2 0x5344228aa1158e 0x563688847151a)))))))) (q (q (q (q (q (q (q (w 0x1ec24d851f01d1 0x546ac89c70b62 0x1b444238ac7151a 0x2401d813b0196) (w 0x1bd45568a52802b 0x12dc1b58cad085a 0x89c1748da71d72 0x33a442a81b11c52)) (q (w 0xec06684eb140e 0x136034801d8026 0x40402680230151 0x260048015003a) (w 0x4c10680532111 0x27400482be802b 0x24032803a8013 0x8e17f80128013))) (q (q (w 0x6f2026c145017d 0xa140094063828a 0x1ee066801280d3 0x4a040c1450ec1) (w 0x422400940859b4e 0x27e06380128123 0x4a010c1450041 0x1c400940bf831a)) (q (w 0x30e061801280e3 0x4a063ca070025 0x51413b40cb99d2 0x3a60a28110819b) (w 0x7f2009c0b90025 0x152423b40b9828a 0x182403380b281f3 0x41e01180ca80cf)))) (q (q (q (w 0x44601d807b091a 0x4ec01e82af01a5 0x137c0f380ed0012 0x344723800081a7) (w 0x1b2c1d88451089a 0x45454280b1099e 0x4c40128331125a 0x1dc7188c4901e6)) (q (w 0x44426f80090076 0x186c0b1400181a6 0x44406980090202 0x2d0c29191408163) (w 0x2c400080d30222 0x240ab90808003 0xec02f801c8163 0x348c2cc9000803b))) (q (q (w 0xa6c889867d06ae 0x2c415f8e330662 0x1824004803b0166 0x291454481808163) (w 0x213442282fb05fa 0x273c3688d03108e 0x244fc88a313ca 0x3ea059c0b10002)) (q (w 0x125c069c8f5157e 0x21145808a8908e2 0x2c46818a8d173a 0x1b444238aa107fa) (w 0x2415180d081db 0x2f407c40fb8162 0x2cc07681cf020a 0x2a8459887c9148a))))) (q (q (q (q (w 0x1b44423884d158e 0xf406a80d1034a 0x7405880010012 0x2c400e80fa8163) (w 0x444c33e87168163 0xafc059c0050662 0x34a058c03b0162 0x2c0424b8b9d07fa)) (q (w 0x21145468aa11512 0x1b442388d03108e 0x2435740bd834a 0x34e00a80a881a3) (w 0x5405e80010355 0x19c7d980d301a2 0x2c4092803d0012 0x342000c2bf0076))) (q (q (w 0xa8c05440098c36 0x274000801d0012 0x8c0ff82e48003 0x600090288013) (w 0x6c00780090435 0x1dec1d78b268013 0xb72007c7470b26 0x14c3668f750b2a)) (q (w 0x7636e85e88037 0x1b3403882250109 0x4d486a401b8036 0xee04282e105be) (w 0x3fa033c0010149 0x6473d40718002 0x4033839b01ea 0x54400c8e84813b)))) (q (q (q (w 0x29600080670736 0x327c13a82730675 0x14b43f681370976 0x39cc43586270c4a) (w 0x16041cd88bf1cea 0x403880c1011e 0x157c2db40a980ce 0x133405480b18ac2)) (q (w 0x3040e68a0b0a5a 0x23c2c0839b006e 0x2a6000806700e2 0x5f41f8836f06a9) (w 0xbcc3e982750c46 0x217c42b8555026e 0x2aa432e856110ba 0x177c05480d91ce6))) (q (q (w 0xdc0e683b3014a 0x11c404785810736 0x19c03880010182 0x30403e80bb03ee) (w 0xecc1cd82a1009e 0x13e00080670206 0x2960338ce11a09 0x4081804f002d)) (q (w 0x42c7f780f4809f 0x116c03481910712 0x9408b84cf062e 0x3cc624837d094a) (w 0x426f808f00ee 0x4027839b0542 0x1ed402585ae80ef 0x19744358869179a)))))) (q (q (q (q (q (w 0x1dc1ed404b85e2 0x541ed40778002 0x10fc01c40158002 0x2a2410885e9175a) (w 0x217c42b805d1042 0x3d42c08d6505f6 0xe6033800102a2 0x1c4295852d0999)) (q (w 0x745d3405d80ce 0x217442f87e11042 0x1f3c01c805d0c32 0x31cc0a880f50b02) (w 0x403380bb08e2 0x1e540588096803b 0x1c4296805d09f2 0x742db403980ce))) (q (q (w 0xe404e85610abe 0x40c50581cd006e 0x2407a81510032 0x16041cd80150176) (w 0x30402782c9011e 0x56000806700ee 0x22c00ec4270b6d 0x19c03880ad0182)) (q (w 0x11e400e40398002 0x7600080ad0182 0x44b40a48dfb0189 0x217442b87ed1512) (w 0x17600080c10aae 0x14a429384cd0039 0xe200ec06700e2 0x7437186e705fa)))) (q (q (q (w 0x30423c865d0cbe 0x4033805d1aca 0x81c02f83b48073 0x1ec04884b70192) (w 0x41c75c405d89d6 0x3674005405d80ba 0xb7c08d83170a0e 0x3ae401181ff05ca)) (q (w 0x190402e80390a3e 0x3041cd855708f2 0x6240ba40238002 0x49c0708323015a) (w 0x314066804500be 0x72c2c585af0eee 0x2f343cd87b515e6 0x380c435886910de))) (q (q (w 0x40c0e680231b06 0x11e416485810bbe 0x4060839b0aae 0x1e5404b402380e2) (w 0x21a45508d65008e 0x3d40a88019175a 0xb2404785810046 0xe6c00a8557009e)) (q (w 0x19c03880770182 0xc04040198002 0x4bc28280a107de 0x217442b81370f5e) (w 0xf442b480270f9e 0x23c5838acd0016 0x148c060855708f2 0xe03380710002))))) (q (q (q (q (w 0x5a41f783950989 0x22c02a85b70fa6 0x373c049812f0a0a 0x21a43f68aa10f6a) (w 0xdc025800310d6 0x177c0818a0b039a 0x6405d8523013a 0x30400a84790aae)) (q (w 0x160402782c900ee 0x19c038839b011e 0x7c402d40038002 0x294a001c0010006) (w 0x3c25b815106d6 0x2140d886710a8a 0x32c063812505d2 0x13ac03d800300be))) (q (q (w 0x1f4150800100ce 0x6a007c00107b6 0x4ec150401580a6 0x3a141d1810c8033) (w 0xc41d9818f0156 0x13d400980d7052a 0x403380030b9e 0x5fc67682d28037)) (q (w 0xa82011c1790766 0xe6c00180510036 0x6e0338001007a 0x30740ee83930185) (w 0x63c05f810f053a 0x94125826301de 0xf433280090266 0x13ea004c0030026)))) (q (q (q (w 0x13442f876d1aca 0x1b042968a3b0136 0xf3c1df8347006e 0x2407a815102f2) (w 0x31400684710202 0x30400780bb0036 0x403380710032 0x2600083db0542)) (q (w 0x3045d380610fb9 0x660068caa8027 0x4624809500ad 0x9600080168037) (w 0x34012801b0025 0x3a41cd810300a2 0x16b434881510c22 0x2ec00485230006))) (q (q (w 0x4e0338001001e 0xe6a012c0e70005 0x11ac12081db0652 0x1f843f68ba706d6) (w 0x2ec29186e310ba 0x30400185cf001e 0x2401280670002 0x3a0442e40258026)) (q (w 0x3405d85230dc6 0x3c0048013004a 0x21a2009c0670002 0x19c05d8b070246) (w 0xa444240258002 0x12446182e1067a 0xecc174822f06ae 0x1c0c55486e700b2))))))) (q (q (q (q (q (q (w 0x1f743f08a8910ba 0x342ad855d1956 0x164c332841d004a 0x1a4430481510c22) (w 0x2ec00485230b5a 0x4b41cd80f1001e 0x19c00080030026 0x2acc3f08018804b)) (q (w 0x1b8c733885d0c82 0x242918003004a 0x4b41cd800f0176 0xe03380010026) (w 0x1e7c43480dd0295 0x4b400180c119e2 0x2400780bb0736 0x19c038801301e2))) (q (q (w 0x19401140038002 0x11cc009800321e2 0x400780bb0012 0x4067400380ce) (w 0x368407a40098006 0x147c37480fd0c86 0x3dc1d98e41066e 0x23c243848109aa)) (q (w 0x2dc26d83270c36 0x19c00480010206 0x4e41f1400f8006 0x2d2442f836b1662) (w 0x3c05d85230dc6 0x186c19384db0086 0x2dc01e808f0b02 0x19c0048103010e)))) (q (q (q (w 0x2ea007c0030002 0x6c420980c7003e 0x1ebc5368c8b00de 0x9d413988171662) (w 0x217442f8857227a 0x2bc417780a5006a 0x160430d80b30766 0x30423c8103011e)) (q (w 0x405b803d001e 0xc033800900e2 0x3e0008103002e 0x2405d800d035d) (w 0x59a009c00100ce 0x40c00b80b3013e 0x160401e800f0026 0xc000808f016e))) (q (q (w 0x46478d400f8542 0x66033852308e6 0x19a011c5ad001d 0xd0a012c0090c36) (w 0x9e0078593015e 0x302014c183001d 0xb0400580ad0036 0x2bc442b8a890542)) (q (w 0xe6c0818029063a 0x24000800f0766 0x614596400b80ce 0x1bc1a580ad08aa) (w 0x218c59887490582 0x2bc4177825b10be 0x186c08180a7063a 0x403383b30736))))) (q (q (q (q (w 0x30200dc0030012 0xf0400740298892 0xbbc0d38e748063 0xd7c12a852b0a5a) (w 0x40c01880c11c56 0x341d9839b0c36 0x2c05d801b018a 0x24000806700e2)) (q (w 0x337c37f82d48063 0x2d425d87950282 0x1594036817d0132 0x15745718c630942) (w 0x205c3f087a10ab6 0x16142c3803304aa 0x4c42e88570d8a 0xc423985231b9e))) (q (q (w 0x2ec00d80c5001a 0x40c2ef83b30016 0x19c004839b0c36 0x50a005c00100e2) (w 0x164c31c88e1040a 0x36007803b041e 0x12445bd82e9059d 0x40c12d800d0c82)) (q (w 0x4007800900ce 0x19e42308146801b 0x4007813f074e 0x6e005800d0542) (w 0x155c035912d0ef5 0x164c24a87470182 0xeec005839b0206 0x19c000800f0036)))) (q (q (q (w 0xe6a018c0710012 0xc405d801b0052 0x4004807100ce 0x6c00882a08037) (w 0x297c0134011801e 0x6e00786790416 0x3400d813f0541 0x28e2005c0010016)) (q (w 0x2ea006c00f0e42 0x314006801b8112 0xc0058011011a 0x3600480670002) (w 0x3ac00e807b07ed 0x1904329851f05f6 0x4b45698bc704ba 0x1d1c060855706be))) (q (q (w 0xe6c30d81030b26 0x3c40058011018a 0x240338003001a 0x2c00d800f0002) (w 0x19c0048011018a 0x30c089400b8002 0x35d45938185052e 0xe9c22983ff0696)) (q (w 0x3c145d980fd062e 0x3d14081825b09ea 0x24000800f0cee 0xaac22a80f1002e) (w 0x218c598874900de 0x40c57882ef10be 0x241d9800b0c36 0x31aa006c0670002)))))) (q (q (q (q (q (w 0xaac07881c5007e 0x164c006808d0b8a 0x3c00586770206 0x2a006c0030002) (w 0xa82008c00f1766 0x2c008800d0662 0x3a12006c1090017 0x2c1d9839b00f2)) (q (w 0x9403380030002 0x314c03981548023 0x2400680010736 0x5405d8103001e) (w 0x5e00780010022 0xbec17e855f0d11 0x2dec5c4832102e6 0x40c12d8b8d006e))) (q (q (w 0x5405d80170182 0x5e4008839b00f2 0x34004806700e2 0x2c00780010006) (w 0x20741ec8db28023 0xc8419182fb05fa 0x33dc5c68b7b105e 0xe6c03c810304b6)) (q (w 0x19c038800d0012 0x4400580010006 0x4200ac6fd0023 0x20c0074017807a) (w 0x172c0f080688037 0x594100807f074e 0x52409485970aca 0x14a417482fb000a)))) (q (q (q (w 0x2d347e383b30a3e 0x1924323864115e2 0x5c0068011001e 0x4005807100ce) (w 0xf6a00ec0090006 0x205c6e981b1018e 0x34033801d10ba 0x6dc081401d8002)) (q (w 0xa603a800e804f 0x22841b6802b02c1 0x5c06080c502f2 0x4012800d00e2) (w 0xe2c01540318016 0x201c5808bbf098a 0x15942ac80e50062 0x1425d84e101e2))) (q (q (w 0xecc294852705f6 0x5e45788b4d1f8e 0x11e406286490c8e 0x1c400e80290182) (w 0x2c0088001002e 0x24006800300ce 0x31c06d817c8007 0x192432383b304ea)) (q (w 0x240068001002e 0x38c19c84be8063 0xc400280f10056 0x22840d8819b06da) (w 0x205c3f6879b1ba6 0x30423c800310ba 0x5e400e80c50052 0x400b86490c8e))))) (q (q (q (q (w 0x34005801100e2 0xe0048067004a 0x4007802f02fd 0x1bc081401d8022) (w 0x3c40f187d90082 0x11cc323801d000a 0x31442f8b3110ae 0xee45a48b7f1976)) (q (w 0x217440b8dd302f2 0xc05d85230c32 0x4400080250012 0x19c006800b00e2) (w 0x9c00f401d802e 0x40cd83b304ea 0x6200fc071002e 0x38c2b483391202))) (q (q (w 0x1407881e304e2 0x66c00e80c1003e 0x11cc32486470772 0x32ec42b87af0fda) (w 0x217440b8dd316fe 0x148c5a4836f0c32 0x8c00180bb02f2 0x44000801700e2)) (q (w 0x2401280670016 0x5fc0904003801a 0x91c3eb8171005e 0x18b46f581f30082) (w 0x11cc1dd84b90766 0x20cc209886310ae 0x8c40bc8b4906de 0x421c109882114ba)))) (q (q (q (w 0x374c001885f1662 0x148c30c885d102e 0x1c4000801b0176 0x3400a8011001e) (w 0x19c00b8009004a 0x2d405140158016 0x13e42ed80df023e 0x1e543c9802b00da)) (q (w 0xb2400281f501e2 0x84c00a819907d2 0x421c52e8db30462 0x205c59888211ba6) (w 0x217442f841306de 0x148c30c88331692 0x5e400d80bb08e6 0x403880170006))) (q (q (w 0x24006800b0022 0x4a00ac02500ce 0x3c0bc801500ea 0x3e00080170016) (w 0xc1d98f2f0205 0x9400480670002 0xbec12f88a08027 0x20bc5bd8817103a)) (q (w 0xc5b3825b1062 0x3c4138826f0592 0x1c42938529000a 0x19c0128009001a) (w 0x440058001002e 0x5600080130206 0x2e403187830671 0x374c67b860f06f2))))))))) (q (q (q (q (w 0x215c40b8b310f5e 0x5430c885d10be 0x304001817904de 0x1407884950776) (w 0x9400b800f0026 0x19c006800900e2 0x6600880010016 0x6e0cc8cf70041)) (q (w 0x84441885290a4e 0x1c3cd8e63172a 0x11e400181790032 0x34004800f0182) (w 0x4012801700ce 0x78c3c940198016 0xb240028a6101e2 0x421c52e81990026))) (q (q (w 0x205c59888211ba6 0x2d2442e885f10ae 0x6405d85230c32 0x30423c800302f2) (w 0x440008071001e 0x19c00680090016 0x20c400d4019802e 0x1c3cd8b950422)) (q (w 0x5e42948527002a 0x3c06084790006 0x19c012800d0012 0x1e0058001002e) (w 0x12f401583790671 0xef41b687ed1662 0x2d24016885d10be 0x3c400386191066)))) (q (q (w 0x640628013000a 0xc00780c108f2 0x94004801702f2 0x40338071001a) (w 0x110016 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h58 h59 h61 h64 h84 h89 h111 h112 h114 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476098 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1041,Z1892,(R Z2748 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3906 u84 84),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1294 u58 58),(R u121 Z2093 121),Z2849⟩,⟨⟨Z527,Z3986,Z527,Z527⟩,Z1513,Z2280,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4066,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1742 u114 114),(R u57 (R u50 Z2490 50) 57),Z3489⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3806,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1093 70),(R u70 Z1938 70),Z2767⟩,⟨⟨(R u1 Z385 1),Z3930,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1374 u89 89) u123 123),(R Z2142 u58 58),Z2886⟩,⟨⟨Z586,Z4008,Z586,Z586⟩,(R u32 Z1543 32),Z2334,(R u112 Z3296 112)⟩,⟨⟨(R u1 Z809 1),Z4087,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1774,(R u50 Z2551 50),Z3589⟩⟩,⟨⟨⟨Z162,Z3841,Z162,Z162⟩,(R u71 Z1144 71),(R u7 Z1974 7),Z2806⟩,⟨⟨Z443,Z3947,Z443,Z443⟩,(R u32 (R u28 Z1392 28) 32),(R (R Z2194 u44 44) u59 59),Z2911⟩,⟨⟨(R Z628 u69 69),Z4027,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1584 u96 96),Z2363,Z3331⟩,⟨⟨(R Z892 u84 84),Z4119,(R Z892 u84 84),(R Z892 u84 84)⟩,(R (R Z1823 u44 44) u52 52),Z2639,Z3651⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3878,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1214 u84 84) u96 96),(R u112 Z2042 112),Z2829⟩,⟨⟨Z487,Z3970,Z487,Z487⟩,(R (R Z1477 u89 89) u125 125),Z2257,Z3178⟩,⟨⟨(R u70 Z677 70),(R Z4046 u84 84),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u65 Z1681 65),Z2401,Z3386⟩,⟨⟨(R Z945 u84 84),Z4139,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1850,Z2704,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1051 u69 69),Z1905,Z2753⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3910,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R u121 Z2102 121),Z2855⟩,⟨⟨Z558,Z3992,Z558,Z558⟩,Z1525,(R Z2301 u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u32 Z745 32),Z4072,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1746,(R u57 Z2499 57),Z3500⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3824,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1102 70),(R u70 Z1947 70),Z2781⟩,⟨⟨(R u65 Z403 65),Z3934,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u28 Z1379 28),Z2156,Z2891⟩,⟨⟨Z596,Z4012,Z596,Z596⟩,Z1550,Z2339,(R u112 Z3304 112)⟩,⟨⟨(R u65 Z830 65),Z4103,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1780,(R (R u50 Z2566 50) u58 58),Z3596⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3860,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1153 71),(R u71 Z1988 71),Z2810⟩,⟨⟨Z457,Z3951,Z457,Z457⟩,Z1428,(R (R Z2217 u111 111) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z642 6),Z4031,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 (R u28 Z1592 28) 32),(R u112 Z2368 112),Z3339⟩,⟨⟨Z898,Z4123,Z898,Z898⟩,Z1828,(R Z2645 u123 123),Z3656⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3882,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1225 57),(R u112 Z2051 112),Z2835⟩,⟨⟨Z501,Z3974,Z501,Z501⟩,Z1481,(R u112 Z2261 112),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4051,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1687,(R u112 Z2472 112),Z3410⟩,⟨⟨Z952,Z4156,Z952,Z952⟩,Z1866,(R Z2721 u61 61),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1063 6),(R u6 Z1915 6),(R u50 Z2758 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3916,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u28 Z1324 28),(R u121 Z2109 121),Z2859⟩,⟨⟨Z575,Z3996,Z575,Z575⟩,(R Z1530 u96 96),Z2311,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨(R u112 Z778 112),Z4076,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1752,(R u57 Z2506 57),Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1113 7),Z1952,Z2788⟩,⟨⟨Z421,Z3938,Z421,Z421⟩,(R u28 Z1383 28),(R Z2166 u122 122),Z2902⟩,⟨⟨Z609,Z4016,Z609,Z609⟩,Z1573,(R Z2353 u48 48),Z3318⟩,⟨⟨Z845,Z4109,Z845,Z845⟩,Z1789,(R (R Z2616 u52 52) u59 59),Z3623⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3864,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1163,(R u71 Z2003 71),Z2814⟩,⟨⟨Z469,Z3957,Z469,Z469⟩,(R Z1452 u61 61),(R (R Z2222 u111 111) u123 123),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z661 70),(R Z4036 u84 84),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u1 Z1647 1),Z2374,Z3373⟩,⟨⟨Z911,Z4129,Z911,Z911⟩,Z1837,Z2681,Z3665⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3886,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1232 57),(R u57 Z2067 57),Z2839⟩,⟨⟨Z507,Z3978,Z507,Z507⟩,Z1487,Z2265,Z3200⟩,⟨⟨(R u7 Z704 7),Z4057,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1704,(R u112 Z2479 112),Z3441⟩,⟨⟨Z1019,Z4160,Z1019,Z1019⟩,(R Z1876 u5 5),Z2729,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3791,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1077 6),(R u6 Z1923 6),Z2762⟩,⟨⟨(R u1 Z373 1),Z3920,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2124,(R Z2882 u52 52)⟩,⟨⟨(R Z579 u92 92),Z4004,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u32 Z1535 32),(R (R Z2326 u111 111) u125 125),Z3291⟩,⟨⟨(R u1 Z798 1),Z4081,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1768,(R u121 Z2531 121),Z3555⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1127 7),(R u7 Z1967 7),(R Z2801 u114 114)⟩,⟨⟨Z434,Z3943,Z434,Z434⟩,(R u32 (R u28 Z1387 28) 32),Z2170,Z2907⟩,⟨⟨Z619,Z4021,Z619,Z619⟩,Z1579,(R u112 Z2359 112),Z3323⟩,⟨⟨(R u50 Z860 50),Z4113,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1797,Z2624,Z3633⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3874,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u32 Z1178 32),Z2023,Z2820⟩,⟨⟨Z478,Z3961,Z478,Z478⟩,Z1457,Z2253,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u70 Z670 70),(R Z4042 u84 84),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u65 Z1673 65),Z2395,Z3380⟩,⟨⟨Z935,Z4135,Z935,Z935⟩,Z1842,(R (R Z2696 u84 84) u114 114),Z3691⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3901,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1269,(R u57 Z2076 57),Z2844⟩,⟨⟨Z521,(R Z3982 u84 84),Z521,Z521⟩,(R u32 Z1494 32),Z2269,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4061,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1715,(R u112 (R Z2485 u111 111) 112),Z3469⟩,⟨⟨Z1032,Z4164,Z1032,Z1032⟩,Z1884,Z2739,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1043,Z1895,(R Z2750 u125 125)⟩,⟨⟨Z315,Z3907,Z315,Z315⟩,Z1312,(R u121 Z2096 121),Z2850⟩,⟨⟨Z529,Z3987,Z529,Z529⟩,Z1514,Z2294,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z735 u111 111),Z4067,(R Z735 u111 111),(R Z735 u111 111)⟩,(R Z1743 u114 114),(R u57 (R u50 Z2493 50) 57),Z3491⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3818,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1097 70),(R u70 Z1940 70),Z2768⟩,⟨⟨Z391,Z3931,Z391,Z391⟩,(R u32 (R u28 Z1376 28) 32),(R (R Z2143 u44 44) u58 58),Z2887⟩,⟨⟨Z587,Z4009,Z587,Z587⟩,(R u32 Z1544 32),Z2335,(R u112 Z3298 112)⟩,⟨⟨(R u65 Z821 65),Z4088,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1775,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3591⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3854,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u71 Z1148 71),(R u7 Z1976 7),Z2807⟩,⟨⟨Z450,Z3948,Z450,Z450⟩,(R u32 (R u28 Z1393 28) 32),(R (R Z2195 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨Z633,Z4028,Z633,Z633⟩,(R Z1585 u96 96),Z2365,Z3333⟩,⟨⟨(R (R Z894 u84 84) u114 114),Z4120,(R (R Z894 u84 84) u114 114),(R (R Z894 u84 84) u114 114)⟩,(R (R Z1824 u44 44) u52 52),(R Z2641 u123 123),Z3652⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3879,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1215 u84 84) u96 96),(R u112 Z2045 112),Z2832⟩,⟨⟨Z490,Z3971,Z490,Z490⟩,(R Z1478 u125 125),Z2258,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z679 70),(R Z4047 u84 84),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u65 Z1682 65),(R Z2404 u48 48),Z3388⟩,⟨⟨(R Z947 u84 84),Z4153,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1851,Z2706,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1053 u69 69),(R u6 Z1909 6),(R u50 Z2754 50)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3911,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1320 u89 89) u122 122),(R u121 Z2104 121),Z2856⟩,⟨⟨Z564,Z3993,Z564,Z564⟩,Z1526,(R Z2302 u61 61),Z3246⟩,⟨⟨(R Z761 u48 48),Z4073,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1748,(R u57 Z2502 57),Z3501⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3825,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1103 70),(R u70 Z1949 70),Z2782⟩,⟨⟨(R u65 Z405 65),Z3935,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 (R u28 Z1380 28) 32),Z2161,Z2892⟩,⟨⟨Z599,Z4013,Z599,Z599⟩,Z1553,Z2346,(R u112 Z3307 112)⟩,⟨⟨(R u65 Z834 65),Z4104,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1783,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3613⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3861,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1155 71),(R u71 Z1994 71),Z2811⟩,⟨⟨Z459,Z3952,Z459,Z459⟩,Z1440,(R (R Z2219 u111 111) u123 123),(R u121 Z2942 121)⟩,⟨⟨(R u6 Z650 6),(R Z4032 u84 84),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u32 Z1611 32) u64 64),(R u112 Z2369 112),Z3341⟩,⟨⟨Z902,Z4126,Z902,Z902⟩,Z1832,(R Z2646 u123 123),Z3658⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3883,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1226 57),(R u112 Z2054 112),Z2836⟩,⟨⟨Z503,Z3975,Z503,Z503⟩,(R u32 Z1482 32),(R u112 Z2262 112),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 Z700 7),Z4052,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1693,(R u112 Z2473 112),Z3413⟩,⟨⟨Z954,Z4157,Z954,Z954⟩,Z1869,(R Z2722 u61 61),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1069 6),(R u6 Z1918 6),(R u50 Z2759 50)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3917,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1333,Z2112,Z2862⟩,⟨⟨(R Z576 u92 92),Z3997,(R Z576 u92 92),(R Z576 u92 92)⟩,(R Z1531 u96 96),Z2320,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R Z786 u96 96),Z4078,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1754,(R u121 Z2525 121),Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1118 7),Z1958,Z2793⟩,⟨⟨Z425,Z3940,Z425,Z425⟩,(R u28 Z1384 28),(R Z2167 u122 122),Z2903⟩,⟨⟨Z612,Z4017,Z612,Z612⟩,Z1575,(R u112 Z2356 112),Z3319⟩,⟨⟨(R u50 Z849 50),Z4110,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1794,(R (R Z2618 u52 52) u59 59),Z3625⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3866,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u32 Z1168 32),(R Z2005 u111 111),Z2815⟩,⟨⟨Z472,Z3958,Z472,Z472⟩,(R Z1453 u61 61),(R u112 Z2250 112),Z3095⟩,⟨⟨(R u70 Z664 70),(R Z4037 u84 84),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u1 Z1653 1),Z2380,Z3375⟩,⟨⟨Z913,Z4130,Z913,Z913⟩,Z1838,Z2690,Z3670⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3896,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1234 57),(R u57 Z2070 57),Z2840⟩,⟨⟨Z510,Z3979,Z510,Z510⟩,Z1488,(R u112 Z2266 112),Z3204⟩,⟨⟨(R u7 Z706 7),Z4058,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u50 Z1705 50),(R u112 (R Z2482 u111 111) 112),Z3443⟩,⟨⟨Z1022,Z4161,Z1022,Z1022⟩,Z1880,Z2730,Z3733⟩⟩⟩,⟨⟨⟨⟨Z35,Z3801,Z35,Z35⟩,(R u70 Z1086 70),(R u6 Z1924 6),(R u50 Z2764 50)⟩,⟨⟨(R u1 Z376 1),Z3927,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R Z2138 u44 44) u58 58),(R Z2883 u64 64)⟩,⟨⟨Z580,Z4005,Z580,Z580⟩,(R u32 Z1537 32),(R Z2327 u125 125),Z3292⟩,⟨⟨(R u1 Z800 1),Z4084,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1769,(R u121 Z2532 121),Z3557⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1129 7),(R u7 Z1968 7),(R Z2802 u114 114)⟩,⟨⟨Z437,Z3944,Z437,Z437⟩,(R u32 (R u28 Z1388 28) 32),Z2181,Z2908⟩,⟨⟨Z622,Z4022,Z622,Z622⟩,(R Z1581 u96 96),Z2360,Z3325⟩,⟨⟨(R u50 Z863 50),Z4114,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1799,Z2626,Z3639⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3875,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1181 32),(R Z2033 u48 48),Z2821⟩,⟨⟨Z481,Z3967,Z481,Z481⟩,Z1462,(R u112 Z2254 112),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),(R Z4043 u84 84),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u65 Z1675 65),Z2396,Z3382⟩,⟨⟨Z937,Z4136,Z937,Z937⟩,Z1846,(R (R Z2697 u84 84) u114 114),Z3696⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3902,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u28 Z1271 28),(R u57 Z2080 57),Z2845⟩,⟨⟨Z522,Z3983,Z522,Z522⟩,(R u32 Z1496 32),Z2273,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4062,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1721,(R u112 (R Z2486 u111 111) 112),Z3470⟩,⟨⟨Z1034,Z4165,Z1034,Z1034⟩,Z1886,Z2742,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1045,(R Z1900 u69 69),(R Z2751 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3908,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u121 Z2098 121),Z2853⟩,⟨⟨Z554,Z3988,Z554,Z554⟩,Z1516,(R Z2297 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z739,Z4068,Z739,Z739⟩,(R Z1744 u114 114),(R u57 (R u50 Z2496 50) 57),Z3495⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3820,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1099 70),(R u70 Z1941 70),(R u50 Z2770 50)⟩,⟨⟨(R u65 Z396 65),Z3932,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u28 Z1377 28),Z2150,Z2888⟩,⟨⟨Z590,Z4010,Z590,Z590⟩,Z1547,Z2336,Z3301⟩,⟨⟨(R u65 Z824 65),Z4089,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1777,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3593⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3858,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u71 Z1150 71),(R u7 Z1977 7),Z2808⟩,⟨⟨Z451,Z3949,Z451,Z451⟩,(R u32 (R u28 Z1394 28) 32),(R Z2196 u59 59),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z635 6),Z4029,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 (R u28 Z1588 28) 32),(R u112 Z2366 112),Z3335⟩,⟨⟨(R (R Z895 u84 84) u114 114),Z4121,(R (R Z895 u84 84) u114 114),(R (R Z895 u84 84) u114 114)⟩,(R (R Z1825 u44 44) u52 52),(R Z2642 u123 123),Z3653⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3880,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1220 57),(R u112 Z2048 112),Z2833⟩,⟨⟨Z493,Z3972,Z493,Z493⟩,(R (R Z1479 u89 89) u125 125),Z2259,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z686,Z4048,Z686,Z686⟩,(R u65 Z1684 65),(R Z2406 u48 48),Z3390⟩,⟨⟨(R Z948 u84 84),Z4154,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1852,Z2707,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R u6 Z1912 6),Z2755⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3912,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1321 u92 92) u122 122),(R u121 Z2106 121),Z2857⟩,⟨⟨Z566,Z3994,Z566,Z566⟩,(R Z1528 u96 96),Z2307,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z766,Z4074,Z766,Z766⟩,Z1749,(R u57 Z2503 57),Z3505⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,Z1105,(R u70 Z1950 70),Z2783⟩,⟨⟨(R u65 Z412 65),Z3936,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u32 (R u28 Z1381 28) 32),(R Z2164 u122 122),Z2896⟩,⟨⟨(R Z601 u5 5),Z4014,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1571,Z2348,(R Z3312 u96 96)⟩,⟨⟨(R u65 Z837 65),Z4107,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1784,Z2594,Z3619⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3862,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1156 71),(R u71 Z1997 71),Z2812⟩,⟨⟨Z463,Z3955,Z463,Z463⟩,(R Z1450 u61 61),(R Z2220 u123 123),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z651 6),(R Z4033 u84 84),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1640,(R u112 Z2371 112),Z3353⟩,⟨⟨Z905,Z4127,Z905,Z905⟩,Z1833,Z2678,Z3661⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3884,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1229 57),Z2060,Z2837⟩,⟨⟨Z504,Z3976,Z504,Z504⟩,(R u32 Z1484 32),Z2263,Z3198⟩,⟨⟨(R u7 Z701 7),Z4053,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u50 Z1696 50),(R u112 Z2474 112),Z3417⟩,⟨⟨Z1004,Z4158,Z1004,Z1004⟩,(R Z1874 u5 5),(R Z2725 u61 61),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1071 6),(R u6 Z1920 6),(R u50 Z2760 50)⟩,⟨⟨Z368,Z3918,Z368,Z368⟩,Z1336,Z2117,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z577 u92 92),Z3998,(R Z577 u92 92),(R Z577 u92 92)⟩,(R Z1533 u96 96),(R (R Z2323 u111 111) u125 125),(R (R Z3262 u111 111) u123 123)⟩,⟨⟨Z792,Z4079,Z792,Z792⟩,Z1760,(R u121 Z2528 121),Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1122 7),(R u7 Z1962 7),Z2794⟩,⟨⟨Z428,Z3941,Z428,Z428⟩,(R u28 Z1385 28),(R Z2168 u122 122),Z2904⟩,⟨⟨Z616,Z4018,Z616,Z616⟩,Z1576,(R u112 Z2357 112),Z3320⟩,⟨⟨(R u50 Z854 50),Z4111,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1795,(R (R Z2619 u52 52) u59 59),Z3627⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3868,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1170,Z2011,Z2817⟩,⟨⟨Z473,Z3959,Z473,Z473⟩,(R Z1454 u61 61),Z2251,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z667 70),(R Z4038 u84 84),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1661,Z2393,Z3376⟩,⟨⟨Z916,Z4131,Z916,Z916⟩,Z1839,(R Z2694 u114 114),Z3689⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3897,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1235 57),(R u57 Z2072 57),Z2841⟩,⟨⟨Z516,Z3980,Z516,Z516⟩,Z1490,(R u112 Z2267 112),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z709,Z4059,Z709,Z709⟩,(R u50 Z1707 50),(R u112 (R Z2483 u111 111) 112),Z3446⟩,⟨⟨(R Z1025 u5 5),Z4162,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1881,Z2736,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3803,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1089 70),(R u6 Z1925 6),(R u50 Z2765 50)⟩,⟨⟨(R u1 Z379 1),Z3928,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R Z2140 u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z583,Z4006,Z583,Z583⟩,(R u32 Z1538 32),(R (R Z2328 u111 111) u125 125),(R u112 Z3293 112)⟩,⟨⟨(R u1 Z804 1),Z4085,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1772,(R Z2537 u114 114),Z3559⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3839,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1130 7),(R u7 Z1971 7),(R Z2804 u114 114)⟩,⟨⟨Z440,(R Z3945 u84 84),Z440,Z440⟩,(R u28 Z1389 28),(R (R Z2191 u44 44) u59 59),Z2909⟩,⟨⟨Z625,Z4023,Z625,Z625⟩,(R Z1582 u96 96),Z2361,Z3327⟩,⟨⟨Z866,Z4117,Z866,Z866⟩,Z1800,Z2627,Z3644⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3876,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1193,(R Z2035 u48 48),Z2823⟩,⟨⟨Z484,Z3968,Z484,Z484⟩,Z1468,(R u112 Z2255 112),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R u70 Z674 70),(R Z4044 u84 84),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u65 Z1676 65),Z2398,Z3384⟩,⟨⟨Z939,Z4137,Z939,Z939⟩,Z1847,(R (R Z2699 u84 84) u114 114),Z3707⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3904,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1275,(R u57 Z2081 57),Z2846⟩,⟨⟨Z524,Z3984,Z524,Z524⟩,(R u32 Z1497 32),Z2276,Z3211⟩,⟨⟨(R u71 Z723 71),Z4063,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1724,(R u112 Z2487 112),Z3472⟩,⟨⟨Z1035,Z4166,Z1035,Z1035⟩,Z1889,Z2745,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1048,(R Z1901 u69 69),(R Z2752 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3909,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R u121 Z2100 121),Z2854⟩,⟨⟨Z555,Z3991,Z555,Z555⟩,Z1517,(R Z2299 u61 61),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u32 Z742 32),Z4071,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1745 u114 114),(R u57 (R u50 Z2497 50) 57),Z3496⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3823,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1100 70),(R u70 Z1944 70),(R u50 Z2771 50)⟩,⟨⟨(R u65 Z399 65),Z3933,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u28 Z1378 28),Z2152,Z2890⟩,⟨⟨Z593,Z4011,Z593,Z593⟩,Z1549,Z2337,(R u112 Z3302 112)⟩,⟨⟨(R u65 Z828 65),Z4102,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1778,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3595⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3859,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1152 71),(R u7 Z1978 7),Z2809⟩,⟨⟨Z454,Z3950,Z454,Z454⟩,(R u28 Z1395 28),Z2198,(R u57 Z2928 57)⟩,⟨⟨(R u6 Z638 6),Z4030,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1589 32),(R u112 Z2367 112),Z3337⟩,⟨⟨(R (R Z897 u84 84) u114 114),Z4122,(R (R Z897 u84 84) u114 114),(R (R Z897 u84 84) u114 114)⟩,Z1826,(R Z2644 u123 123),Z3654⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3881,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1223 57),Z2049,Z2834⟩,⟨⟨Z495,Z3973,Z495,Z495⟩,(R (R Z1480 u89 89) u125 125),(R u112 Z2260 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z688 7),Z4049,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u65 Z1685 65),(R Z2407 u48 48),Z3405⟩,⟨⟨(R Z949 u84 84),Z4155,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1860,Z2712,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1060 6),(R u6 Z1914 6),Z2757⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3915,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1322,(R u121 Z2107 121),Z2858⟩,⟨⟨(R Z574 u92 92),Z3995,(R Z574 u92 92),(R Z574 u92 92)⟩,(R Z1529 u96 96),Z2309,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u112 Z772 112),Z4075,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1751,(R u57 Z2505 57),Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1110,(R u70 Z1951 70),Z2787⟩,⟨⟨(R Z417 u89 89),Z3937,(R Z417 u89 89),(R Z417 u89 89)⟩,(R u32 (R u28 Z1382 28) 32),Z2165,Z2897⟩,⟨⟨(R Z602 u5 5),(R Z4015 u84 84),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1572,(R Z2351 u48 48),Z3317⟩,⟨⟨(R Z840 u89 89),Z4108,(R Z840 u89 89),(R Z840 u89 89)⟩,Z1786,(R (R Z2615 u52 52) u59 59),Z3620⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3863,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1158,(R u71 Z2000 71),Z2813⟩,⟨⟨Z466,Z3956,Z466,Z466⟩,(R Z1451 u61 61),(R (R Z2221 u111 111) u123 123),Z3052⟩,⟨⟨(R u6 Z653 6),(R Z4034 u84 84),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u1 Z1644 1),Z2372,Z3372⟩,⟨⟨Z907,Z4128,Z907,Z907⟩,Z1835,Z2679,Z3663⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3885,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1231 57),Z2064,Z2838⟩,⟨⟨Z506,Z3977,Z506,Z506⟩,(R u32 Z1485 32),Z2264,Z3199⟩,⟨⟨(R u7 Z703 7),Z4054,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u50 Z1701 50),(R u112 Z2477 112),Z3427⟩,⟨⟨Z1013,Z4159,Z1013,Z1013⟩,(R Z1875 u5 5),(R Z2726 u61 61),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1074 6),(R u6 Z1921 6),Z2761⟩,⟨⟨(R u1 Z370 1),Z3919,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1365,Z2122,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z578 u92 92),Z4003,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1534,(R (R Z2325 u111 111) u125 125),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4080,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1763,(R u121 Z2529 121),Z3553⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1124 7),(R u7 Z1965 7),(R Z2800 u114 114)⟩,⟨⟨Z431,Z3942,Z431,Z431⟩,(R u32 (R u28 Z1386 28) 32),(R Z2169 u122 122),Z2906⟩,⟨⟨Z618,Z4020,Z618,Z618⟩,Z1578,(R u112 Z2358 112),Z3321⟩,⟨⟨(R u50 Z858 50),Z4112,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1796,Z2623,Z3629⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3873,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1172 32),Z2017,Z2819⟩,⟨⟨Z474,Z3960,Z474,Z474⟩,Z1456,Z2252,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u70 Z668 70),(R Z4039 u84 84),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u65 Z1670 65),Z2394,Z3378⟩,⟨⟨Z919,Z4134,Z919,Z919⟩,Z1841,(R (R Z2695 u84 84) u114 114),Z3690⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3900,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1237,(R u57 Z2074 57),Z2843⟩,⟨⟨Z519,(R Z3981 u84 84),Z519,Z519⟩,Z1491,(R u112 Z2268 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4060,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u50 Z1710 50),(R u112 (R Z2484 u111 111) 112),Z3465⟩,⟨⟨(R Z1027 u5 5),Z4163,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1883,Z2738,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3805,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1091 70),(R u70 Z1935 70),(R u50 Z2766 50)⟩,⟨⟨(R u1 Z382 1),Z3929,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1373 u92 92) u123 123),(R (R Z2141 u44 44) u58 58),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z584,Z4007,Z584,Z584⟩,(R u32 Z1541 32),Z2329,Z3295⟩,⟨⟨(R u1 Z806 1),Z4086,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1773,(R u50 Z2547 50),Z3566⟩⟩,⟨⟨⟨Z161,Z3840,Z161,Z161⟩,(R u71 Z1142 71),(R u7 Z1973 7),(R Z2805 u114 114)⟩,⟨⟨Z442,(R Z3946 u84 84),Z442,Z442⟩,(R u28 Z1390 28),(R (R Z2193 u44 44) u59 59),Z2910⟩,⟨⟨(R Z627 u69 69),Z4026,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1583 u96 96),Z2362,Z3328⟩,⟨⟨Z876,Z4118,Z876,Z876⟩,(R (R Z1820 u44 44) u52 52),Z2630,Z3645⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3877,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1210 u84 84) u96 96),(R u112 Z2039 112),Z2824⟩,⟨⟨Z486,Z3969,Z486,Z486⟩,(R (R Z1476 u89 89) u125 125),(R u112 Z2256 112),Z3158⟩,⟨⟨(R u70 Z676 70),(R Z4045 u84 84),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u65 Z1679 65),Z2399,Z3385⟩,⟨⟨Z942,Z4138,Z942,Z942⟩,Z1848,Z2700,Z3708⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3905 u84 84),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1277,(R u57 Z2083 57),Z2847⟩,⟨⟨Z526,Z3985,Z526,Z526⟩,Z1512,Z2278,Z3231⟩,⟨⟨(R u71 Z726 71),Z4065,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1730,Z2488,Z3488⟩,⟨⟨Z1039,Z4167,Z1039,Z1039⟩,Z1890,(R Z2747 u125 125),Z3754⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
