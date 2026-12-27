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
private def s2476097 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 14630469639) (lf 548883) (lf 548883)) (lf 15906349229) (lf 1728595) (lf 1657386792661942320)) (node (node (lf 270353) (lf 14630469672) (lf 270353) (lf 270353)) (lf 991287) (lf 1794139) (lf 3293443)) (node (node (lf 972865490711134344) (lf 126458467762266) (lf 972865490711134344) (lf 972865490711134344)) (lf 140200551866527) (lf 876643) (lf 3195211)) (node (lf 6644129827) (lf 128106595147973) (lf 68726792478797) (lf 3416479))) (node (node (node (lf 565253) (lf 327697) (lf 565253) (lf 565253)) (lf 16040452263) (lf 14698569923) (lf 1851602)) (node (node (lf 14161191059) (lf 136351522422836) (lf 14161191059) (lf 14161191059)) (lf 11584834534455803985946) (lf 68725718605853) (lf 3211535)) (node (node (lf 120409073868947) (lf 138554572243056) (lf 120409073868947) (lf 120409073868947)) (lf 15235326147) (lf 195720318304324) (lf 3359067)) (node (lf 94569074278532) (lf 120410282221763) (lf 1135039063399416012) (lf 1187973))) (node (node (node (lf 900799099506311300) (lf 15435874321) (lf 900799099506311300) (lf 900799099506311300)) (lf 3691405347) (lf 990910679573217476) (lf 140754468831420)) (node (node (lf 99516339658901) (lf 117660227125306) (lf 99516339658901) (lf 99516339658901)) (lf 68723570860077) (lf 14832803997) (lf 3309861)) (node (lf 12684861589) (lf 117111747289283) (lf 136905372803303) (lf 3506535)) (node (lf 1035927981061849222) (lf 13758980293) (lf 61030076833839) (lf 14630821978))) (node (node (node (lf 385041) (lf 109961363914776) (lf 385041) (lf 385041)) (lf 1499191) (lf 119311441764505) (lf 141304359002353)) (node (node (lf 87421443301523) (lf 139651399532616) (lf 87421443301523) (lf 87421443301523)) (lf 1135011022027194524) (lf 17114554575) (lf 3522875)) (node (lf 1302679) (lf 127007083520195) (lf 131407546245291) (lf 3391859)) (node (lf 129205167022243) (lf 13893198023) (lf 131407411994831) (lf 10200743943)))) (node (node (node (node (lf 1335429) (lf 15704342535) (lf 1335429) (lf 1335429)) (lf 3154468903) (lf 5704933395) (lf 141303419314353)) (node (node (lf 1319057) (lf 16643981352) (lf 1319057) (lf 1319057)) (lf 434217) (lf 12765561280206010400794) (lf 3449251)) (node (node (lf 50029859676187) (lf 138553095848026) (lf 50029859676187) (lf 50029859676187)) (lf 1144019321196298398) (lf 6913024067) (lf 3244369)) (node (lf 11476983971) (lf 128106595131529) (lf 7584194605) (lf 3539325))) (node (node (node (lf 1613957) (lf 12214255633) (lf 1613957) (lf 1613957)) (lf 7583703087) (lf 51132995625029) (lf 140754200363224)) (node (node (lf 945840594210685075) (lf 109963377180726) (lf 945840594210685075) (lf 945840594210685075)) (lf 103916399583387) (lf 12839492372788972978204) (lf 3326223)) (node (node (lf 2214830107) (lf 139654889193596) (lf 2214830107) (lf 2214830107)) (lf 14161633475) (lf 195720318058532) (lf 3342685)) (node (lf 56627600613411) (lf 981897982156300482) (lf 1135039063399170220) (lf 12080021509))) (node (node (node (lf 368645) (lf 16107044881) (lf 368645) (lf 368645)) (lf 92484965266054652776169490) (lf 990910679573102740) (lf 2089087)) (node (node (lf 6641530511650192507012) (lf 131953878499386) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8389107741) (lf 139103053717661) (lf 3195179)) (node (lf 2214846491) (lf 954875284410613892) (lf 136355549880550) (lf 3457387)) (node (lf 58827831877675) (lf 15906513101) (lf 69826438291503) (lf 15704563818))) (node (node (node (lf 1302673) (lf 126454038577176) (lf 1302673) (lf 1302673)) (lf 105015642742935) (lf 136903762043081) (lf 17249067249)) (node (node (lf 118209782145171) (lf 128657088397396) (lf 118209782145171) (lf 118209782145171)) (lf 8523341883) (lf 1144034166482518174) (lf 3391811)) (node (lf 10625473221738958618640) (lf 127008023044291) (lf 1071986469458690250) (lf 3252619)) (node (lf 3020251173) (lf 16040714439) (lf 140203773452495) (lf 12080021511)))) (node (node (node (node (lf 1597575) (lf 16643981319) (lf 1597575) (lf 1597575)) (lf 11879702699) (lf 6107586579) (lf 9445818464107209818288)) (node (node (lf 1543675923) (lf 102266661453876) (lf 1543675923) (lf 1543675923)) (lf 8120606761) (lf 14698569883) (lf 3383707)) (node (node (lf 50031738740763) (lf 136354877866086) (lf 50031738740763) (lf 50031738740763)) (lf 1441185969645944864) (lf 15772475619) (lf 3424597)) (node (lf 1351717) (lf 8560262142083443753096) (lf 8389500973) (lf 3441023))) (node (node (node (lf 319495) (lf 13422362641) (lf 319495) (lf 319495)) (lf 132503030849709) (lf 1531270608053633044) (lf 2072701)) (node (node (lf 46731190542357) (lf 126456051843126) (lf 46731190542357) (lf 46731190542357)) (lf 855787295844155546) (lf 14832853149) (lf 3162395)) (node (lf 6241361941) (lf 4899512387) (lf 1612345298024710182) (lf 3391845)) (node (lf 56628003266595) (lf 5167996997) (lf 62129856929871) (lf 12482723845))) (node (node (node (lf 1286289) (lf 16912449553) (lf 1286289) (lf 1286289)) (lf 29140480991253) (lf 1540278906820018198) (lf 210015244632126)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 139100906021037) (lf 1794207) (lf 3162419)) (node (lf 10551816850933027127318) (lf 56629748359235) (lf 1925227) (lf 3309935)) (node (lf 10994736874783114616866) (lf 8707854109071898132676) (lf 140203907735787) (lf 16644087928))) (node (node (node (lf 1433735) (lf 138548666662936) (lf 1433735) (lf 1433735)) (lf 104465886920854) (lf 14564368537) (lf 17249018097)) (node (node (lf 7896026205551489900678) (lf 139652204838996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 69823216705591) (lf 1777873) (lf 3211591)) (node (lf 725166411895472272) (lf 8486466157489772093574) (lf 1071985919098699946) (lf 3449251)) (node (lf 4094009381) (lf 62127843418185) (lf 8855513644349823500462) (lf 12482723847)))) (node (node (node (node (lf 873787397950718084) (lf 17046683655) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745452199) (lf 14295916691) (lf 811059)) (node (node (lf 3422740499) (lf 119858847760436) (lf 3422740499) (lf 3422740499)) (lf 8120508441) (lf 51133398294605) (lf 3260685)) (node (node (lf 102814874558611) (lf 136355146301546) (lf 102814874558611) (lf 102814874558611)) (lf 97322144410151951708749891) (lf 15772442787) (lf 3408215)) (node (lf 3557138469) (lf 58829979607107) (lf 139104127639757) (lf 1105925))) (node (node (node (lf 1368199) (lf 14362001425) (lf 1368199) (lf 1368199)) (lf 3959857203) (lf 117112149942421) (lf 1711436585126035516)) (node (node (lf 99516071190675) (lf 138550679928886) (lf 99516071190675) (lf 99516071190675)) (lf 4094124085) (lf 139103053766861) (lf 3178785)) (node (lf 12684861595) (lf 5704884293) (lf 1071984270166999206) (lf 3359079)) (node (lf 127005875298467) (lf 7315529805) (lf 62129856897071) (lf 14227767301))) (node (node (node (lf 1679517) (lf 10200875032) (lf 1679517) (lf 1679517)) (lf 12617949332) (lf 14430036119) (lf 17249067199)) (node (node (lf 47830836371475) (lf 128656283091016) (lf 47830836371475) (lf 47830836371475)) (lf 851282596235411612) (lf 2089167) (lf 3359035)) (node (lf 10671579287) (lf 56630687883331) (lf 13355938164705535475786) (lf 3441009)) (node (lf 129205167038635) (lf 5302214727) (lf 132507192058063) (lf 17046741118))) (node (node (node (lf 1695919) (lf 12482723880) (lf 1695919) (lf 1695919)) (lf 3691421721) (lf 16711885001) (lf 3195139)) (node (node (lf 84122774184073) (lf 131955757547606) (lf 84122774184073) (lf 84122774184073)) (lf 105015911309487) (lf 17248788641) (lf 3424585)) (node (lf 3422855203) (lf 1477224663142154308) (lf 62129722712109) (lf 3187075)) (node (lf 12684992683) (lf 14027432137) (lf 62129856946257) (lf 14227767303))))) (node (node (node (node (node (lf 548899) (lf 14630838362) (lf 548899) (lf 548899)) (lf 8707709976289488486564) (lf 5839167571) (lf 1657386792527724592)) (node (node (lf 401425) (lf 15435874344) (lf 401425) (lf 401425)) (lf 3691323417) (lf 50033349713947) (lf 3326211)) (node (node (lf 972865490711117960) (lf 128657491050586) (lf 972865490711117960) (lf 972865490711117960)) (lf 140200551833775) (lf 811075) (lf 3342667)) (node (lf 11208532131) (lf 128107132035269) (lf 68726792478765) (lf 3441021))) (node (node (node (lf 1122437) (lf 1187880) (lf 1122437) (lf 1122437)) (lf 16040583343) (lf 14698569875) (lf 2039929)) (node (node (lf 10403111059) (lf 138550545711156) (lf 10403111059) (lf 10403111059)) (lf 11584834533905444192282) (lf 68725718556749) (lf 3244303)) (node (node (lf 837756402579759250) (lf 139654083887216) (lf 837756402579759250) (lf 837756402579759250)) (lf 13624729795) (lf 195720318304292) (lf 3391835)) (node (lf 98967120789636) (lf 129207314784459) (lf 1135039063399415980) (lf 10201636888))) (node (node (node (lf 237585) (lf 15436226662) (lf 237585) (lf 237585)) (lf 3691405331) (lf 990910679573217428) (lf 140754468700348)) (node (node (lf 117108525703317) (lf 119859250413626) (lf 117108525703317) (lf 117108525703317)) (lf 68723570860061) (lf 16980353229) (lf 3326245)) (node (lf 14832345237) (lf 117111747322053) (lf 132506789404873) (lf 3359083)) (node (lf 26940786663461) (lf 14832738507) (lf 69826438324303) (lf 15435874309))) (node (node (node (lf 647185) (lf 116558433779736) (lf 647185) (lf 647185)) (lf 3691405351) (lf 14564384969) (lf 17249067261)) (node (node (lf 100615582834835) (lf 117661971955796) (lf 100615582834835) (lf 100615582834835)) (lf 1564735) (lf 17114554527) (lf 3350935)) (node (lf 1564831) (lf 127007486189767) (lf 130307900137643) (lf 3424627)) (node (lf 837765199746654370) (lf 1695947) (lf 131407411994799) (lf 10201653272)))) (node (node (node (node (lf 1597573) (lf 15704580202) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 6107619411) (lf 9445818464107210014928)) (node (node (lf 1450129) (lf 16912449576) (lf 1450129) (lf 1450129)) (lf 434201) (lf 1558295504352788506) (lf 3482023)) (node (node (lf 50029725442067) (lf 139652607492186) (lf 50029725442067) (lf 50029725442067)) (lf 1144019321196232862) (lf 6913024035) (lf 3342673)) (node (lf 15235080355) (lf 8560262142083443769540) (lf 68727060930637) (lf 3359103))) (node (node (node (lf 1105927) (lf 12215001142) (lf 1105927) (lf 1105927)) (lf 62125695672361) (lf 51132995624981) (lf 17181909224)) (node (node (lf 1220629) (lf 116560447045686) (lf 1220629) (lf 1220629)) (lf 105015911211163) (lf 14832853205) (lf 3195157)) (node (lf 1946378261) (lf 8338874188302428700867) (lf 1892455) (lf 3318163)) (node (lf 30239724216359) (lf 1053955576194228418) (lf 1957999) (lf 12080685108))) (node (node (node (lf 368669) (lf 16107315312) (lf 368669) (lf 368669)) (lf 1482805) (lf 1761367) (lf 25636626542)) (node (node (lf 7822122132367603810436) (lf 136351925076026) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916399665325) (lf 1794263) (lf 3244331)) (node (lf 2080595991) (lf 954875284611965060) (lf 131957033582792) (lf 3162479)) (node (lf 58827831894059) (lf 14832738501) (lf 110620845065368920025317422) (lf 16107044869))) (node (node (node (lf 1433745) (lf 128653061865496) (lf 1433745) (lf 1433745)) (lf 12752183462) (lf 136903762043033) (lf 141304224751857)) (node (node (lf 118209782210711) (lf 131955623329876) (lf 118209782210711) (lf 118209782210711)) (lf 8523341879) (lf 1810649) (lf 3424579)) (node (lf 88521357631641) (lf 127008023109831) (lf 1071986469458690218) (lf 3375481)) (node (lf 7315234859) (lf 1958095) (lf 140203773452463) (lf 12080701492)))) (node (node (node (node (lf 1335443) (lf 16644104312) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 14430150867) (lf 9445818464106941382832)) (node (node (lf 1812111379) (lf 109963242962996) (lf 1812111379) (lf 1812111379)) (lf 335897) (lf 14698504347) (lf 3178765)) (node (node (lf 50031738707987) (lf 138553901154406) (lf 50031738707987) (lf 50031738707987)) (lf 1597507) (lf 15504007363) (lf 3473749)) (node (lf 2751766563) (lf 1663051) (lf 139104396091627) (lf 3473791))) (node (node (node (lf 581639) (lf 13422960712) (lf 581639) (lf 581639)) (lf 97318457409680) (lf 12544200348022960848916) (lf 208915598770268)) (node (node (lf 46732801155093) (lf 128655075131446) (lf 46732801155093) (lf 46732801155093)) (lf 103366643761306) (lf 121510733455565) (lf 3195163)) (node (lf 6241624093) (lf 5704818755) (lf 128108608643271) (lf 3424613)) (node (lf 88858040197222780681601030) (lf 6241755211) (lf 62129856929839) (lf 12483338298))) (node (node (node (lf 1417361) (lf 16912621692) (lf 1417361) (lf 1417361)) (lf 11363464594523139899412) (lf 188022327394326) (lf 210015244632126)) (node (node (lf 47830433718291) (lf 117661166649416) (lf 47830433718291) (lf 47830433718291)) (lf 139100906021021) (lf 1761487) (lf 3227955)) (node (lf 10805829783) (lf 47834058006599) (lf 61030211084331) (lf 3342703)) (node (lf 129204361732267) (lf 5436465227) (lf 132507192090831) (lf 16912449541))) (node (node (node (lf 1695879) (lf 139648178307096) (lf 1695879) (lf 1695879)) (lf 104465886920854) (lf 136903762026697) (lf 1157564759124410608)) (node (node (lf 7896026205551422750854) (lf 119861129461846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 69823216705583) (lf 2105561) (lf 3342663)) (node (lf 1335331) (lf 8486466157489704943750) (lf 1941613) (lf 3473785)) (node (lf 7315365933) (lf 12396576851988690042896) (lf 9372026984762365821102) (lf 12483354682)))) (node (node (node (node (lf 1089541) (lf 17046757502) (lf 1089541) (lf 1089541)) (lf 12819226795) (lf 14698602707) (lf 679987)) (node (node (lf 3422773267) (lf 126455917625396) (lf 3422773267) (lf 3422773267)) (lf 1531963) (lf 68725718605909) (lf 3293453)) (node (node (lf 120409073885339) (lf 138554169589866) (lf 120409073885339) (lf 120409073885339)) (lf 13356277955) (lf 1053968771877191842) (lf 3424599)) (node (lf 88253503491431971867082756) (lf 12175256455500821782594) (lf 139104127639725) (lf 1089543))) (node (node (node (lf 1630343) (lf 14362484822) (lf 1630343) (lf 1630343)) (lf 3557187619) (lf 121510599237781) (lf 141304224653501)) (node (node (lf 117108257235091) (lf 139650191573046) (lf 117108257235091) (lf 117108257235091)) (lf 4094124061) (lf 139103053766813) (lf 3277089)) (node (lf 14832345243) (lf 97926090784102505085681668) (lf 1044962122311188646) (lf 3408231)) (node (lf 127005875364007) (lf 6241755205) (lf 69826572574799) (lf 14228168788))) (node (node (node (lf 1679533) (lf 98966247473176) (lf 1679533) (lf 1679533)) (lf 12148048020) (lf 972895731106496662) (lf 17114718399)) (node (node (lf 47832446984211) (lf 131954818023496) (lf 47832446984211) (lf 47832446984211)) (lf 1135011022429913260) (lf 2089119) (lf 3391803)) (node (lf 12819095707) (lf 56630687948871) (lf 13355938164705535475754) (lf 3457393)) (node (lf 102816082649251) (lf 7449731147) (lf 132507192058031) (lf 1187847))) (node (node (node (lf 927837191354318982) (lf 13422362664) (lf 927837191354318982) (lf 927837191354318982)) (lf 8120623157) (lf 14564270233) (lf 3219847)) (node (node (lf 720660063086346376) (lf 136353804124246) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015911309471) (lf 1153042465383121056) (lf 3457353)) (node (lf 2886000675) (lf 1477220814650114056) (lf 8389501035) (lf 3219847)) (node (lf 15906218155) (lf 16174948557) (lf 1657386792662171728) (lf 14228185172))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874311) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 6107603027) (lf 141303419347177)) (node (node (lf 663569) (lf 15704342568) (lf 663569) (lf 663569)) (lf 8120623145) (lf 1558296054712647754) (lf 3350935)) (node (node (lf 1269787) (lf 131956025983066) (lf 1269787) (lf 1269787)) (lf 140200551833759) (lf 811043) (lf 3178833)) (node (lf 11476967587) (lf 114912455598217) (lf 8389533805) (lf 3473789))) (node (node (node (lf 1220741) (lf 12080021521) (lf 1220741) (lf 1220741)) (lf 8781505959783715651750) (lf 8043744303020015894674) (lf 3080313)) (node (node (lf 14161207443) (lf 139650057355316) (lf 14161207443) (lf 14161207443)) (lf 105016045559979) (lf 68725718556701) (lf 3260687)) (node (node (lf 981871590655615122) (lf 138555109113976) (lf 981871590655615122) (lf 981871590655615122)) (lf 14161600707) (lf 195719646969892) (lf 3490139)) (node (lf 98967590576260) (lf 129207314800843) (lf 1080994218401956012) (lf 327685))) (node (node (node (lf 368657) (lf 15704342545) (lf 368657) (lf 368657)) (lf 3959840803) (lf 972894631594852500) (lf 1153060608667254972)) (node (node (lf 117110136316053) (lf 126456320278586) (lf 117110136316053) (lf 117110136316053)) (lf 8389107765) (lf 16980353181) (lf 3227943)) (node (lf 14832607389) (lf 918844288368394372) (lf 136904835915977) (lf 3391851)) (node (lf 22542605918217) (lf 15906480331) (lf 69826438324271) (lf 15436128358))) (node (node (node (lf 647199) (lf 117657945423896) (lf 647199) (lf 647199)) (lf 34638307680279) (lf 16711885015) (lf 141304358969585)) (node (node (lf 100615985504407) (lf 119860995244116) (lf 100615985504407) (lf 100615985504407)) (lf 4228341815) (lf 17114521807) (lf 3522881)) (node (lf 2214846493) (lf 127008023060679) (lf 131407411962027) (lf 3473779)) (node (lf 1053937981860438178) (lf 16040714443) (lf 140203773485263) (lf 327687)))) (node (node (node (node (lf 1204359) (lf 16107044871) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 5839151123) (lf 9445818464107210014896)) (node (node (lf 1712273) (lf 17046683688) (lf 1712273) (lf 1712273)) (lf 991285) (lf 14832853195) (lf 3514795)) (node (node (lf 50031738724379) (lf 128658296356966) (lf 50031738724379) (lf 50031738724379)) (lf 1144019320927797406) (lf 7181459523) (lf 3375445)) (node (lf 15235113123) (lf 7969930299079227113608) (lf 68727060930605) (lf 3383707))) (node (node (node (lf 73735) (lf 12482723857) (lf 73735) (lf 73735)) (lf 7583703085) (lf 1531274456545771588) (lf 17181909208)) (node (node (lf 46730922074131) (lf 117659958689846) (lf 46730922074131) (lf 46730922074131)) (lf 104466222637226) (lf 14832853197) (lf 3277077)) (node (lf 6241361947) (lf 1613893) (lf 1612349146651181126) (lf 3514795)) (node (lf 56628003282983) (lf 1053962173398221003) (lf 62129856929895) (lf 12214255621))) (node (node (node (lf 630829) (lf 16643981329) (lf 630829) (lf 630829)) (lf 3557187621) (lf 188022327492678) (lf 210015244632126)) (node (node (lf 7822230220957683957892) (lf 138550948364346) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916399665309) (lf 1794255) (lf 3309867)) (node (lf 4228112411) (lf 1630279) (lf 136355080093896) (lf 3211631)) (node (lf 58827831861283) (lf 15906480325) (lf 110621361574202983892762670) (lf 16107217008))) (node (node (node (lf 1695889) (lf 131951596797976) (lf 1695889) (lf 1695889)) (lf 12752183446) (lf 14564368585) (lf 17249050873)) (node (node (lf 6715326495144419672198) (lf 136353669906516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8523341871) (lf 1810641) (lf 3490115)) (node (lf 10805829785) (lf 7896134315035445444742) (lf 1071986469458493610) (lf 3408249)) (node (lf 3288703013) (lf 1712209) (lf 9372026984762366017742) (lf 12214255623)))) (node (node (node (node (lf 1597587) (lf 16912449543) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 14698586323) (lf 9445818463007429755056)) (node (node (lf 3422724115) (lf 116560312827956) (lf 3422724115) (lf 3422724115)) (lf 991273) (lf 990912328639266970) (lf 3195149)) (node (node (lf 10404224882845128286226) (lf 139653412798566) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 5033730115) (lf 15504007331) (lf 3490133)) (node (lf 3020234789) (lf 58829979623499) (lf 132507057873101) (lf 3506559))) (node (node (node (lf 1122439) (lf 14227767313) (lf 1122439) (lf 1122439)) (lf 131953275011216) (lf 1531274456545656852) (lf 208915598770236)) (node (node (lf 46732801187861) (lf 131953610063926) (lf 46732801187861) (lf 46732801187861)) (lf 104466155389082) (lf 139103053766869) (lf 3277083)) (node (lf 10805813403) (lf 46734412161093) (lf 128108608643239) (lf 3457381)) (node (lf 100617059360931) (lf 5436448837) (lf 69826572574823) (lf 13422362629))) (node (node (node (lf 1679505) (lf 17046683665) (lf 1679505) (lf 1679505)) (lf 103915996881045) (lf 1540278906820018198) (lf 210015244632126)) (node (node (lf 47830836387863) (lf 119860189937736) (lf 47830836387863) (lf 47830836387863)) (lf 139100905971885) (lf 2089175) (lf 3277107)) (node (lf 12819112095) (lf 56630151028807) (lf 59930565173323) (lf 3375473)) (node (lf 102815948431523) (lf 5436465223) (lf 132507192090799) (lf 16912523388))) (node (node (node (lf 1433759) (lf 12080021544) (lf 1433759) (lf 1433759)) (lf 450613) (lf 119311307448473) (lf 3162371)) (node (node (lf 1253401) (lf 126458199326806) (lf 1253401) (lf 1253401)) (lf 69823216672815) (lf 2105505) (lf 3375433)) (node (lf 2617548835) (lf 1646665) (lf 7584194667) (lf 3506553)) (node (lf 11879686315) (lf 12396716465226540220432) (lf 9372026984762097385646) (lf 13422362631)))) (node (node (node (node (lf 172037) (lf 10200743953) (lf 172037) (lf 172037)) (lf 16040452267) (lf 14430134467) (lf 203416228479026)) (node (node (lf 10134659219) (lf 128654940913716) (lf 10134659219) (lf 10134659219)) (lf 11584834534455804051498) (lf 51133398294557) (lf 3326221)) (node (node (lf 102815008776339) (lf 139653681234026) (lf 102815008776339) (lf 102815008776339)) (lf 13624713411) (lf 7315677253) (lf 3473751)) (node (lf 99517413499043) (lf 12175328513094859710530) (lf 139104396091597) (lf 1187845))) (node (node (node (lf 40134926082057) (lf 14630469649) (lf 40134926082057) (lf 40134926082057)) (lf 3557187603) (lf 119311307415701) (lf 141304224522429)) (node (node (lf 117108525670547) (lf 109963645616186) (lf 117108525670547) (lf 117108525670547)) (lf 8389107771) (lf 14832804045) (lf 3178789)) (node (lf 10805813397) (lf 112713432342723) (lf 1071984270166769830) (lf 3424615)) (node (lf 819750800901554310) (lf 7315497029) (lf 69826572574767) (lf 14362001413))) (node (node (node (lf 918828892453732484) (lf 100065759117336) (lf 918828892453732484) (lf 918828892453732484)) (lf 103366241058964) (lf 14564384981) (lf 140754603065534)) (node (node (lf 47832447049751) (lf 136352864600136) (lf 47832447049751) (lf 47832447049751)) (lf 1135011022429913244) (lf 14698602703) (lf 3440955)) (node (lf 1302683) (lf 98530627489893313900199942) (lf 13355929156955920744490) (lf 3482023)) (node (lf 129204361715875) (lf 7449731143) (lf 140203907735727) (lf 1105937))) (node (node (node (lf 1187857) (lf 14227767336) (lf 1187857) (lf 1187857)) (lf 450601) (lf 16711884953) (lf 3227907)) (node (node (lf 972865490711134356) (lf 138552827412566) (lf 972865490711134356) (lf 972865490711134356)) (lf 140200551866551) (lf 1859683) (lf 3490121)) (node (lf 3422871587) (lf 1477224663142154248) (lf 7315742797) (lf 3375485)) (node (lf 12684992677) (lf 16174948553) (lf 1657386792662171696) (lf 14362001415))))) (node (node (node (node (node (lf 1204357) (lf 15436144742) (lf 1204357) (lf 1204357)) (lf 3288719403) (lf 5704933443) (lf 132507057856721)) (node (node (lf 1187977) (lf 16107044904) (lf 1187977) (lf 1187977)) (lf 8120623129) (lf 1558296054712647706) (lf 3416479)) (node (node (lf 32437673631771) (lf 136354072559706) (lf 32437673631771) (lf 32437673631771)) (lf 1144019321196298414) (lf 7181492323) (lf 3211601)) (node (lf 15235063971) (lf 128107668906181) (lf 7584194637) (lf 3506557))) (node (node (node (lf 1351813) (lf 12080783412) (lf 1351813) (lf 1351813)) (lf 62125695688745) (lf 1744981) (lf 141303956185305)) (node (node (lf 14161240211) (lf 102266795671606) (lf 14161240211) (lf 14161240211)) (lf 105016045559963) (lf 12839352759550854397980) (lf 3293455)) (node (node (lf 1286173) (lf 139654620758136) (lf 1286173) (lf 1286173)) (lf 15235342531) (lf 1603340847549022244) (lf 3277149)) (node (lf 1368103) (lf 129207314768067) (lf 1135037413930401964) (lf 1089576))) (node (node (node (lf 630801) (lf 15704662122) (lf 630801) (lf 630801)) (lf 3959840787) (lf 990909030104334484) (lf 139104060407996)) (node (node (lf 117110136348821) (lf 128655343566906) (lf 117110136348821) (lf 117110136348821)) (lf 8389107757) (lf 139103053717709) (lf 3162411)) (node (lf 1302559) (lf 954873085387358340) (lf 136905372803273) (lf 3441003)) (node (lf 1400875) (lf 14027432133) (lf 69826438291535) (lf 15704342533))) (node (node (node (lf 9961593105864873607174) (lf 119856968712216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 30239992635415) (lf 14564384921) (lf 17249067257)) (node (node (lf 118209782161559) (lf 126458065109076) (lf 118209782161559) (lf 118209782161559)) (lf 4228341791) (lf 17114521759) (lf 3547567)) (node (lf 2214846489) (lf 127007486173379) (lf 129207851638955) (lf 3506547)) (node (lf 3288703019) (lf 1695943) (lf 140203773485231) (lf 1105960)))) (node (node (node (node (lf 1335431) (lf 16107233392) (lf 1335431) (lf 1335431)) (lf 91277957943850287122169894) (lf 6107586627) (lf 8892402629997261095088)) (node (node (lf 1204243) (lf 100067638165556) (lf 1204243) (lf 1204243)) (lf 3557105689) (lf 14832853147) (lf 3547567)) (node (node (lf 50029859659795) (lf 131956831289446) (lf 50029859659795) (lf 50029859659795)) (lf 516157) (lf 7181459491) (lf 3391829)) (node (lf 1017906985415508131) (lf 8560226109437932765320) (lf 8389501005) (lf 3408255))) (node (node (node (lf 188423) (lf 12483436602) (lf 188423) (lf 188423)) (lf 7583703081) (lf 1531274456545771540) (lf 16712007896)) (node (node (lf 46732801122323) (lf 119858981978166) (lf 46732801122323) (lf 46732801122323)) (lf 104466222637210) (lf 16980353243) (lf 3277079)) (node (lf 4093878293) (lf 46734143692867) (lf 1612349146651181094) (lf 3375461)) (node (lf 56628540153895) (lf 1679437) (lf 69826572574827) (lf 12214902838))) (node (node (node (lf 9887797121271134814212) (lf 16644186232) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 33538661834773) (lf 188022327492630) (lf 25636626494)) (node (node (lf 7822230220957885309060) (lf 139650460008506) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 139100906021045) (lf 2089179) (lf 3522863)) (node (lf 4228112407) (lf 47833655337027) (lf 136355549880520) (lf 3285391)) (node (lf 10994520702001000833058) (lf 15906611405) (lf 132507192090855) (lf 16643981317))) (node (node (node (lf 1302663) (lf 136349643374616) (lf 1302663) (lf 1302663)) (lf 12282282134) (lf 16711885013) (lf 17249050865)) (node (node (lf 7895918115861830975622) (lf 138552693194836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8523341855) (lf 2105565) (lf 3293509)) (node (lf 10805813401) (lf 8486430125394151096454) (lf 1062978719843958954) (lf 3424633)) (node (lf 4094042157) (lf 62127843434569) (lf 9372026984762366017710) (lf 12214919222)))) (node (node (node (node (lf 1597603) (lf 16912539772) (lf 1597603) (lf 1597603)) (lf 16040468655) (lf 14295916739) (lf 811091)) (node (node (lf 1812127763) (lf 117659824472116) (lf 1812127763) (lf 1812127763)) (lf 991257) (lf 1810525) (lf 3244301)) (node (node (lf 102815008792731) (lf 131957099724906) (lf 102815008792731) (lf 102815008792731)) (lf 5033746499) (lf 15772442819) (lf 3359063)) (node (lf 3557105701) (lf 58829979639883) (lf 132507057873069) (lf 3539327))) (node (node (node (lf 1237127) (lf 14228267092) (lf 1237127) (lf 1237127)) (lf 3691421747) (lf 121510330785941) (lf 208915598639164)) (node (node (lf 83417800140907063963435012) (lf 136351656640566) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1548349) (lf 121510733455517) (lf 3490079)) (node (lf 10537361557) (lf 5704851525) (lf 1071984270166999238) (lf 3506533)) (node (lf 127005338427555) (lf 6241787981) (lf 62129856897103) (lf 13422862408))) (node (node (node (lf 1417373) (lf 17046839422) (lf 1417373) (lf 1417373)) (lf 12617949348) (lf 14430134423) (lf 17249067247)) (node (node (lf 47832447000599) (lf 126457259802696) (lf 47832447000599) (lf 47832447000599)) (lf 139100905971869) (lf 1761439) (lf 3424565)) (node (lf 1319071) (lf 56630687899719) (lf 59930565173291) (lf 3408241)) (node (lf 129204227498147) (lf 7449747535) (lf 140203907735783) (lf 17046683653))) (node (node (node (lf 1695903) (lf 12214255656) (lf 1695903) (lf 1695903)) (lf 3691421737) (lf 136903762026649) (lf 3187075)) (node (node (lf 88520954929301) (lf 128657222615126) (lf 88520954929301) (lf 88520954929301)) (lf 69823216672799) (lf 17248788697) (lf 3408201)) (node (lf 2885984291) (lf 44535120453701) (lf 68727060930667) (lf 3539321)) (node (lf 11611234469) (lf 14027448521) (lf 1974385) (lf 13422878792)))) (node (node (node (node (lf 303109) (lf 10201735192) (lf 303109) (lf 303109)) (lf 12819226791) (lf 14430134419) (lf 1859795)) (node (node (lf 10403094675) (lf 131953475846196) (lf 10403094675) (lf 10403094675)) (lf 11584834534455804051482) (lf 68725718605901) (lf 3162383)) (node (node (lf 120409073901723) (lf 136355548954736) (lf 120409073901723) (lf 120409073901723)) (lf 14161584323) (lf 6644342821) (lf 3490135)) (node (lf 810742502000967812) (lf 12175328519692063703115) (lf 139104396091565) (lf 1089553))) (node (node (node (lf 684626317392527492) (lf 14630920282) (lf 684626317392527492) (lf 684626317392527492)) (lf 3959873587) (lf 121510330671253) (lf 140754468831452)) (node (node (lf 117110136283283) (lf 116560715481146) (lf 117110136283283) (lf 117110136283283)) (lf 68723570860085) (lf 16980353237) (lf 3227941)) (node (lf 12684894365) (lf 117111478853827) (lf 1071983720075411622) (lf 3457383)) (node (lf 1035923583015338118) (lf 7315628109) (lf 69826438324327) (lf 14362386518))) (node (node (node (lf 253969) (lf 102264782405656) (lf 253969) (lf 253969)) (lf 103366241058964) (lf 136903762043093) (lf 141304359002361)) (node (node (lf 84022336846697872777953286) (lf 138551887888456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1135011022429847708) (lf 17114554583) (lf 3506491)) (node (lf 12819095703) (lf 98531217785703672605851654) (lf 131407546245347) (lf 3359091)) (node (lf 129205167055019) (lf 1712335) (lf 140203773485287) (lf 1187975))) (node (node (node (lf 139273) (lf 14362001448) (lf 139273) (lf 139273)) (lf 450585) (lf 136903761928345) (lf 3260675)) (node (node (lf 972861642219094152) (lf 139652339056726) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200551866543) (lf 843875) (lf 3162443)) (node (lf 3422904355) (lf 1477224663142137864) (lf 7315742765) (lf 3391869)) (node (lf 15906218149) (lf 8855378520966094717072) (lf 13577312605488510795824) (lf 14362402902))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ae140828d111d 0xa5443b492d84ae 0x24c6062825a925f 0x116a499c0c50889) (w 0xc742b4493581ce 0x1a243c149378642 0x19a49dc6331273 0x1dec350493d8d42)) (q (w 0x24fe00280670cf2 0x16144a0c2c50c69 0x2516178864c9287 0x16662cd859900b9) (w 0x251e348876b0c49 0x1438287790ce9 0x19d43bc86929293 0x124a5c005009e))) (q (q (w 0x16b429746758cea 0x13c33d8694929b 0x172350c6a10d2b 0x15ac2b88201078a) (w 0x25461698598929f 0x1c324a9c4b900b9 0x144431049558d22 0x25564aa871692af)) (q (w 0x1cd24acc44f085e 0x2576290895b8d16 0x10ba4afc163055d 0x1d7439f49618156) (w 0x1cc43c0876c92c7 0x259e1e2863e92cb 0x1d0a4b4c22300f5 0x15ec2ac47438f1a)))) (q (q (q (w 0x15d42ad496b8a02 0x7842b8496d8a02 0x25a61f4896892df 0x12103c207039d) (w 0x19ee33d86790a06 0x18724b3c3c312cd 0x11f43164971880a 0x148a4bac66712e7)) (q (w 0xcdc292497789fe 0x25ee3c6873892f3 0x25f62a086710c51 0x10c24bfc5d70c25) (w 0xd6c2264981880a 0x1e424c2c40b1307 0x262638d89878ee2 0x1b6237ec68d0df9))) (q (q (w 0x1da436246d98d22 0x262e27f85248d8b 0x26363b787710eb1 0x1e2a4c7c97b0ed5) (w 0x1e0438749918f1a 0x1cd43ae87129327 0x18b24cbc431132b 0x1a3438a49998cda)) (q (w 0x266e232862e8e2b 0x2606010801d1301 0x1dfa4cec45f0c59 0x175c32e499f8f02) (w 0x268e15e86369343 0x8400e84030861 0x1a443aa85fc934b 0xb3c15749a78f16))))) (q (q (q (q (w 0x26ae3c5864e9353 0x192a4d6c5bb0c95 0x25da4d7c44d07ba 0x1dec35949b18b0a) (w 0x1ac63bc86b08d67 0x18a24d9c6890edd 0x261c32649b58a8e 0x26e62cf805c936f)) (q (w 0x18b24ddc7810e61 0x87c03d49bd88ca 0x27064a3878a937f 0x14ba4e1c2fd055d) (w 0x14c24e2c4ff0b6a 0x13fc29649c789fe 0x1c424e5c5b51393 0x16744dc49cd9272))) (q (q (w 0x8400f898a9373 0x273e4cb89789317 0x1e2c348872f0a49 0x274e4c8872e93a3) (w 0xad24eac5c70c95 0x161431949d78242 0x276e4c587c293b3 0x1aa24eec9d30c95)) (q (w 0x18d2342c0670d0a 0x277e15e86a98b0a 0x141c4f0c3570a59 0x1934345879293c7) (w 0x15044ed49e58e6a 0x27a64bd872e93cf 0x1c5a4f5c47d0c5d 0x255422649ed8f1a)))) (q (q (q (w 0x1c6e3b8871a93df 0x193a4f8c9890899 0x26443be49f385d6 0x1ef24fbc63313eb) (w 0x1cd429249f9934a 0x27824fdc7130d16 0xbac32649fd8b6a 0x28064c9876c93ff)) (q (w 0x1bea501c1b904dd 0x270432746fb8eba 0x1a1c3b68624940b 0x10c4504c70f140f) (w 0x1ee450489a49417 0x185410b860a934b 0x28364b286249413 0x14da507c61712f1))) (q (q (w 0x12ec4a94a1186c6 0x2342d3861492a7 0xd22509c05300aa 0x6dc29c4a158796) (w 0x13244dc4a178bb6 0xb6a50cc6430c82 0xd2216dc2dd00ae 0x1bfa16ec31d0782)) (q (w 0xba432846ff8ef2 0xe641ca894a8ca3 0x121c242810d0226 0x1d4250dc1c9039a) (w 0x19c2e586a70e56 0x14844ca842c8d4f 0x281c3bf4751866e 0x1cca50fc633143b)))))) (q (q (q (q (q (w 0x288e2908a219276 0xb1431b4a25866e 0x28a630a884a944f 0x1132515c57b0c65) (w 0x19dc33a4a2d86ae 0x19de4cb85208ceb 0x208a517c3370a41 0x2cc2174a318532)) (q (w 0x24ec3b74a338806 0x1a4e349804e8edf 0x234045866112fd 0x6442b9897692ff) (w 0x28de140882a946b 0x20ea4a3c9470e71 0x11bc41b4a398806 0x183a51ec3371477))) (q (q (w 0x14c2eb897f0b4e 0x175e046808b00aa 0x19a4bfc34d08a1 0x1dec33c46a18d42) (w 0x28fe2ba85208cf3 0xcdc41b4a418a02 0x290e234845f1066 0x18fa522c63f10a5)) (q (w 0x8fc30e4a478cbe 0x292e335863e9493 0x1f405680b11295 0x20ca03ec7db0f3a) (w 0x1f6e51e879d88f2 0x28a251ec57b0c69 0x23404585730aea 0x2936055825a9453)))) (q (q (q (w 0x96a527c4030862 0x214c4258a4b0876 0x14842b9857b0aea 0x18aa528c8470a02) (w 0x294441b4a538cd6 0x101c03e4a51949e 0x292c24b8435085a 0x15f42ba88531096)) (q (w 0x20dc29085730af6 0x20ec235845f103e 0x211c28087db14a2 0x654398870f0322) (w 0x208c0cb88270326 0x1014265883e80fb 0x118c41983370862 0x15f419c85208e63))) (q (q (w 0x293439847db8a02 0x65c4138191106e 0x20ec411870f08ba 0x2946337863e8e63) (w 0x207a52ac495107d 0x20cc23d8a578532 0x64441b8a4f066e 0x208c0cb88270e1e)) (q (w 0x1cc603e884f0e62 0x209c0c8893114ad 0x1f44278823032e 0xd3c1bd407d8e62) (w 0x16fc29747318662 0x1f6503807c949f 0x17f249cc9390e65 0x24e451e4a078386))))) (q (q (q (q (w 0x2966232883a94af 0x208c23e8293103d 0x1f603e884f14b7 0x100c19b89970a4d) (w 0x11e42378833106e 0x1a24399852294bb 0x15ec51e878314bf 0x1f4423850110a6)) (q (w 0x298e2df852c94c3 0x1cbc2914a6586ae 0x29a63c5869114cf 0x2972347c68f0dc9) (w 0x2ac03e88470a02 0x29ae28d86208dcb 0x32c00980150142 0x185452585410876))) (q (q (w 0x15cc2ba884b0cd6 0x1443d08a610dca 0x3d4423808d0116 0x1504535443b856e) (w 0x212c33586150dcb 0x15cc2bd857510a6 0x292e423808d0116 0x10d4202849714a9)) (q (w 0x1cd434587130862 0x27c1d58a4b0a4e 0x32c00980150142 0x20ec22f8a43106e) (w 0x15402887a10876 0x1f4423850100da 0x265a21ac0f50156 0x213a21dca2f066e)))) (q (q (q (w 0x184221ac435052e 0x190442949978cde 0x10d42b988470af6 0x15d4429884b0cde) (w 0x148a21ac8470af6 0x297441d4a4b8a02 0x12bc3214a5588ca 0x29860dc853a94bb)) (q (w 0x210a536c1b90a7d 0x148a532c54114ca 0x211c2808a6f941a 0x16ac4f0884294e3) (w 0x22c50986110a82 0x169c4238501011a 0x2952509c05500a6 0x2956423850100fa))) (q (q (w 0x213a539c403085d 0x1f421a8a7114aa 0x28344bc44358156 0x100c19b89ce94ab) (w 0x119c23d883b1066 0x11c441b80ab0a02 0x211c03e8435103e 0x28a43358852886b)) (q (w 0x1c5c2264a298af6 0x12d44294a7186ae 0x148c196857b088e 0x1a4437a872f06f6) (w 0xf41ab852d0e72 0x15042d588231086 0x23404586150c22 0xc843104a758a02))))))) (q (q (q (q (q (q (w 0x12d4223834514ef 0x1e843328a750b4e 0x1f4423805500a6 0x11dc40f8833086a) (w 0x29e62d7864a94eb 0x10b253dc1870c41 0x20dc19b8a7d8806 0x125c23c846f1066)) (q (w 0x15402985a50c7e 0x1cd434587130c4e 0x20dc53a883e94ff 0x29c420084030816) (w 0x151c2a088331086 0x29c6397869114fe 0x151c41989791475 0x29c429185751096))) (q (q (w 0x29c603e88470a02 0x284e2a38a131065 0x29d624d84cf107d 0x20dc2018337085a) (w 0x1cd4345871308de 0x29c4429857b0a46 0x1e74423850100fa 0x284c53c884a94e3)) (q (w 0x1cbc34887390f16 0x1404429857b0a46 0x215c423862700fa 0x125c31f4a1394e2) (w 0x1c4c532842d0b4a 0x1cd4348868b0e72 0x100c19b89790e5e 0x11e42378833106e)))) (q (q (q (w 0x211c280805500a6 0x29c442b862700fa 0x9b4415468b9426 0xb8c13280d10e6b) (w 0x184c2d58655089e 0x996046808b0ce2 0x34406b82e30e69 0x212c2d7844f0caa)) (q (w 0x1d7c3c5861d04ca 0x25e439786910e2e 0x207c41988370806 0x215c23e847908de) (w 0x1a2c03e88470a02 0x1c5e19b842c84cb 0x208c39ac22f0bf9 0x15d4514884a9427))) (q (q (w 0xd2418f8a769453 0xd5c4198473071e 0x210c2d5852d069a 0x1e8433285d70c26) (w 0x234045808700aa 0x1cbc348873904ca 0x1f43458a290a46 0x113a345c8470a02)) (q (w 0x29c0924a2981ae 0x1dcc4ad8a2e94cb 0x2562538c5010aea 0x34441d80ab0806) (w 0x1f7c08180ee92b3 0x29fe044808700d2 0x29fc0718a31103d 0x28c408180f09463))))) (q (q (q (q (w 0x22404380690fbe 0x28c6316884e81e3 0x113a078c95901e2 0x3c2346c68d0e3e) (w 0x3c641b849709de 0x18da4acc9ef14e5 0x13bc31649ef856e 0xa5c080881e9503)) (q (w 0x213c541c089010e 0x3c627580f11502 0x1e841b98349071d 0x21c03687df00aa) (w 0x25542164373811a 0x100c1ab8337089a 0x1c643c0876092ab 0x4c00a851a950b))) (q (q (w 0x1a443af861c950f 0x2a2615c829e8ebf 0x207c545c0e70201 0x2a360448087052e) (w 0x2a3e348878b13e5 0x28de2758a8d146d 0x14442b440f181e2 0x2a461468826951b)) (q (w 0x2a4e3ca87150859 0x1e4454ac7710e79 0x13bc0788a30952f 0x6bc29740f189d6) (w 0x2a66234862e9463 0x1c5a54dc5730a41 0x192a387c6870e1e 0x1a2639e86890f22)))) (q (q (q (w 0x26aa54ec9c10c95 0x18b2348c69105c6 0x159415a49ab88d6 0x2a7e0cb89768acb) (w 0x25ba550ca870c41 0x141c296496f8a32 0x21c5454aa38b5a 0x117c5404a8b8112)) (q (w 0x28dc4274a8181e2 0x27d43254a379502 0x2a964fa86369503 0x15a2553c0c50205) (w 0x1e343aa4aa98bea 0x17ec3c5c78b1557 0x1a1c3bf8632955b 0x2abe23786288d0f))) (q (q (w 0x207c07180c514fd 0xa0414b8a831056 0x2a4451b80f109d6 0x29fe068844e946f) (w 0x3c4541c46f0c59 0x2a9a078ca37109e 0x28de044808708ee 0x1482078c4ef01e1)) (q (w 0x15d42914a918b0a 0x1d7439f852c9563 0x2ace226871d0e7f 0x1a8c0334ab586ae) (w 0x1894387876c8d47 0x4c00b84248e1f 0x2ade4f8864a884b 0x2722525c5751495)))))) (q (q (q (q (q (w 0x28042164ab986ae 0x1d743ad4a018c4a 0x192c4c387628eb7 0x261e27f85b50c3a) (w 0x193255dc9630e39 0xcdc1bc4abd85c6 0x2b062d5856a957f 0x2b0e27f8585145d)) (q (w 0x16bc4218511108d 0x159c15a4ac58b6a 0x1be63b886f8958f 0x192a39fc73f0f25) (w 0x2b2638f872d0f2a 0x1d5a399c7710e65 0x1c42343c5fb0d0e 0x24ee19b842d1276))) (q (q (w 0x1c42565c6710c25 0x161449d47118ee2 0x2b3627f8a909277 0x10b2567c22f0c05) (w 0x1d3c35749fb93f6 0x37e03380df0d4a 0x111a357c7790e95 0x11323a5c0250052)) (q (w 0x26e2568c61d150a 0x1482569c0250282 0xeaa56ac52d13d2 0x25743b24ad7863a) (w 0x1a7e3bc869e92bb 0x29265248a851451 0x2432542c1390929 0x25c256cc4ff0a02)))) (q (q (q (w 0x110a4aec33712ba 0x229a4b8c41308be 0x26d256dc239046e 0x101438b4add88d2) (w 0x177417f865c95bf 0x26fe01c89be95c3 0x1d423b0c7610c39 0xaf4463475189fe)) (q (w 0x95c0a080ca95c7 0x58c1854ae584b6 0x16402d82d895cf 0x130c262805c95d3) (w 0x1324263805c95d7 0xacc17d8a6495db 0x1cf2532c621055a 0x1454530473d936e))) (q (q (w 0xbde17b864e936f 0xc1e1848075060d 0xc2602c80570b49 0x2a82530c1b904e5) (w 0x16c2d14aef814e 0x4e44a745a18b42 0x1d5a2d1c2b5055a 0x2bc62fe8635133e)) (q (w 0x2392579c4ff0a5d 0x2aac39c4af58816 0x2aae2c28af08e73 0x23a257bc41b0c41) (w 0x7841564af98aee 0x2bf62df864a95f7 0x18d257fc1f70559 0x2c0615b87810efe))))) (q (q (q (q (w 0xab2581c9f50c69 0x77c1564b058312 0x1bbe39586ee960f 0x184a33cc6790009) (w 0x18d2584c60d0792 0x1dfc3544b0b8aee 0x102c22646a98f02 0x13c395869a8eff)) (q (w 0x2c360fd81e48d37 0xab234fc69f00cd 0x165c02e4b0f83b2 0x1e043a24b118b2a) (w 0x1b5e3b886d68e8b 0x15a23a4c75d0e91 0x1d761d285110bc2 0x14fa589c78b0c99))) (q (q (w 0x16c1704b1586d6 0xb7601482dc962f 0x67a56bc3c115ad 0x9c0d1419f804e) (w 0x68601381a08347 0xd121a5c0290695 0xa41a443458052 0x6fe01c81be8693)) (q (w 0x6920e0c0390381 0x9406741a5804e 0x3ce01b80f2819f 0x3ba0dec0390379) (w 0xdc07640ef806e 0x25a601d896881db 0xfa0f3c1e7040d 0x2240b8403f806a)))) (q (q (q (w 0x81e045823482e3 0x332119c08b0465 0x9406540cd804a 0x32601280c88197) (w 0x10211ac08d07fd 0xa41a34035806a 0xd1e01d836e8083 0xdb21b7c03b06e1)) (q (w 0xa450a436d8076 0xdc62358a8a8053 0xfd205bc01d016d 0x2141f943f5810a) (w 0xcee010833a87e7 0xd721afc03306bd 0xc40d9435d8066 0x66e00f819a8367))) (q (q (w 0x285a0b4c08102d1 0x16b44f143ff8a2a 0x285e27f8ad4942b 0x12545c50112b9) (w 0x19fc002467d8cfa 0x1a0634080048cff 0x13a002c6830009 0x1a5c02746838d32)) (q (w 0x13e34e804e8d2f 0x542033c6a500cd 0x1b3c10741518d6e 0x1a663698248841f) (w 0x92234ec6d10491 0x1bb418c42498daa 0x1ade37583188d4b 0x187218cc6e90631)))))))) (q (q (q (q (q (q (q (w 0x1d8c30e46cf8eca 0x18763b3861c8da3 0x1c92369c72d0e3d 0x1cb40a846d58e5a) (w 0x1a9639686a482a3 0x83a370c6e70dc1 0x1e34390420f8dce 0x1b6e3c086da8dcf)) (q (w 0xc62374c7810e45 0x1e043b043198f02 0x1ade3b886b68dd7 0x1b1a368c7710da1) (w 0x1de434e46c78ef2 0x1aae3bd86aa8d3b 0x1c02364c77b0d91 0x1da435f46ed8ef6))) (q (q (w 0x19f63b4867c8d7f 0x19fa34cc7690d31 0x1d3c341467f8e9e 0x19e3a780668d07) (w 0x1b0a340c72b0d01 0x1b8c00246c38dc6 0x13e371804e800b 0x6201bc0370031)) (q (w 0x1e6400c407380e6 0xae01580188dc7 0x6201cc0390031 0x1bc00c403b8076) (w 0x1c6038801880df 0x62380c7dd0031 0x200c00c471f8fbe 0x1c8e3f980188e43)))) (q (q (q (w 0x62392c7e70031 0x1f8c00c472b900e 0x1d3e3f580188e5b 0x623b0c7f70031) (w 0x206c00c47639016 0x1d9e40980188ecb 0x623b4c8170031 0x1fec00c47718fde)) (q (w 0x1dee3ff80188ef3 0x1ea00cc80f0031 0x3c03d400d801a 0x46008807a801f) (w 0xd201fc023007d 0x6c37140238046 0xae3cd802a8037 0x1c7a01ac79f0e01))) (q (q (w 0x1f04390407b8f42 0x1c063d987228dc7 0x1caa38fc7a70e49 0x1e8c39647218f8a) (w 0x1c963d5874e8e47 0x1d8a395c7b70ec1 0x1f643b2472d8f92 0x1d863e887668e9f)) (q (w 0x1dc23b1c7d50ed1 0x1eec3bc47658f5e 0x1da63df877a8ecf 0x25da00cc7cd0031) (w 0x7dc0cf4771832a 0x15a40fd8570833f 0x1dee1d3832a8ef3 0x11cc3c0c5450c5d))))) (q (q (q (q (w 0x9640fe81a08f1b 0x1e6e05f879984b6 0x16a20cfc185033d 0x14fa3cfc5690ef2) (w 0x48a3d0c03b0072 0x4c3cd47a380b2 0xc741a0879e8f37 0x1e7e074826c8683)) (q (w 0x623d3c4190c41 0x21723d5c5170a32 0x21623d7c29304fa 0x1ebc3d9c87704fe) (w 0x8e04380228f5f 0x1ede310818704ad 0x3ba3ddc5130a6d 0x145c31047bf82c2))) (q (q (w 0x18823e2c4170f83 0x9412d47c98a32 0xbc43274025804e 0x16142bd8916804f) (w 0x1f4628085208f9b 0x27cc45347d58e5a 0x2b642bd85208fb3 0x1f7e3e8891c8fbb)) (q (w 0x24723f1c15d0245 0x193a3efc7df0af6 0x1f663ec87e785d2 0x116a3f5c507149d) (w 0x14da3f7c03b006e 0x1de40f147f38a86 0x1de603c83e30ae2 0x1fde0f08b110ad5)))) (q (q (q (w 0x63a3fdc1b70a7d 0x22ca3ffc21d0442 0xa1442c48038af6 0xa6442e4807850e) (w 0x168a403c80710ee 0x74c2b6480b83c2 0xa541468874901f 0x205e205844e9027)) (q (w 0x10b240dc6b31279 0x143794a4f8672 0x1601983d906be 0x9c56ac6eb0f1d) (w 0x206e40d81149633 0x1b9c3a18a1b0ab5 0x2c6e11c86ea9437 0x140447385df11d1))) (q (q (w 0x3c3714b1d89fe 0x1b8e41f8011001a 0x18a241fc47f0c59 0xb9445d4b1f8a8a) (w 0x44e089894a85cb 0x2b52590c4770c59 0x15043154b23847e 0xfa61f4836c964b)) (q (w 0x1faa37fc6ff0d25 0x39c1364b27835e 0x210440286a09653 0x101c20486749657) (w 0x1b863708796965b 0xe723cbc499149d 0xc745424b2f8a06 0x11cc1e6834500ba)))))) (q (q (q (q (q (w 0x12d43a58443088e 0x1f8a542c201082a 0x1744b38495013e 0x10543a58a850282) (w 0x12d4321863f0402 0x2a161f18ad68e97 0xdfa598c5990c81 0x3401c4b33807a)) (q (w 0x100c3684b358022 0x2ce6201844e966f 0x75e28c81d70ad5 0x1436203850d0da1) (w 0x14a259dc50111ed 0x283c2164b3d866e 0x140448c4a0f866e 0x2d0619b8430967f))) (q (q (w 0x23fa533c75f14cd 0x6240f14b438806 0x19ee282867a968b 0x227a5a3c33706f5) (w 0x226a5a4c89d0b5e 0x1a825a5c89f0b6a 0x27c44ea4b4d8672 0x2d461ee844c969f)) (q (w 0x113a5a9c9630d9d 0x7425aac40d012e 0x16fc4884b578aae 0x244206844e96b3) (w 0x2d6e49c8634881b 0x1c7a5aec00f0ec1 0x1a0c3934b5f801e 0x3c39244a7894e)))) (q (q (q (w 0x1c9e413800d0022 0x2d8616085910c69 0xa725b1c5910ee1 0x2d96160863503d6) (w 0x2d9e09b809f0191 0x14fa5b4c1b504d5 0x19c35d4b6b8376 0x2db60ae84948d77)) (q (w 0x122a5b7c03d06f5 0x18825b8c4870766 0xe041a24b738846 0x1f8c24a4b758636) (w 0x2de623f878096ef 0x2ce25bdc4030899 0x16342fe4b7d81a2 0x1cfc4ea422b8456))) (q (q (w 0x1e3a39fc5c706aa 0xf0424a46a98d52 0x1aa6354864e96ff 0x6045ab4b81857e) (w 0x1aee35d81688303 0x2d5e20a84b50885 0x10b25c1c4ff1229 0xf041a24b85880a)) (q (w 0x14ba5c4c31d170f 0x25da0d4c50b0352 0x281e4e28585140e 0x2e2e160858d0c69) (w 0x2e361f9804f0e15 0x19325c7c5070dd5 0xbc2284b918b5e 0x104c2214b938066))))) (q (q (q (q (w 0x23407884fa972b 0xcdc5204b978112 0xbcc2de864c9733 0x214041860085e7) (w 0x2e763ad85fa9737 0x29e25cfc95b0d9d 0x2e8e5208ba193a6 0x2e9626b84d31669)) (q (w 0x2e9e14488131111 0xdb2525c1971495 0x2d025d4c32307c2 0x1ccc5254bab8166) (w 0x12ac2214bad8f22 0x12f45ba4baf882a 0x2d1a5bac971088a 0x80416c4b47807a))) (q (q (w 0x2ece201887c9763 0xf1c31483830469 0x12fc22484fb07be 0xa2c42c42358cda) (w 0xa24445899908fa 0x12125d3cba707bf 0x129a5dac77d0dce 0x16144434bb7825a)) (q (w 0x16ec1a98ab69773 0x1e0c3888b40956f 0x221c1748b809777 0x121a5c0cba70512) (w 0x4401b4ba7880a 0x141c4a64bbd801e 0x144c28a872c929b 0x1b044a0819a977f)))) (q (q (q (w 0x5d41dd81330d36 0x18cc31a8b9b03e2 0x14844c589c5140e 0x2a544cf875b12ee) (w 0x1e443c787930e66 0x192c2da84ff0b0a 0x8ec368498b8b6a 0x2e7c2904a078a0a)) (q (w 0xcee1d8833a973f 0x3ba5e0c2fd0559 0x9bc135809d05f6 0x4fc0a082349787) (w 0x13ec0ab8170846b 0x8d402e83c902af 0x12fc31f86430402 0x19443c58734846b))) (q (q (w 0xb1c1db8b8c978b 0x2e3631a86330592 0x122c08a809708a9 0x1d643ab871b0dd2) (w 0x1a4c39a840b0d62 0xf4c1ea83d7094e 0x18cc5c683b700ca 0x18d416382c9057a)) (q (w 0x26ec3ab40658b0a 0x1484358c735076f 0x180a5e3c5010b5e 0x1e4c4cf875b00ca) (w 0x1962c2822f0f1e 0xabc159821b1619 0x8240bd81ce9793 0xabc0fc82b482f7))))))) (q (q (q (q (q (q (w 0x2f2e0cb888c8413 0x1e0c5e6c7330a41 0x2f461fe84fa979f 0xb4416983cd00b9) (w 0x1d2c25a86430c7e 0xb5416b805c97a7 0xd641ad893e97ab 0x114455d853097af)) (q (w 0x16402b85a697b3 0x2f6e06282588b4f 0x12525cac45d1729 0x1d7c3be4bdd87c6) (w 0xce4199894a97bf 0x2f8e2a2836c97c3 0x19725f2c5390a7e 0x185c2184be78bbe))) (q (q (w 0x140c282867497d3 0x1bac28e842c97d7 0x2fb64cf86331326 0x18d25f7c1df0ad5) (w 0xaf431a4bf1943a 0x4cc0978a7297e7 0x2fd6202842e94e7 0x18da5fbc75f0ed5)) (q (w 0xc541cd4a1d943a 0x2fe625186328737 0x2fee1ab84ff15a1 0x18ca5fec415088d) (w 0x170c34f4bff8776 0x54e0a980f28b87 0xad21a9c3530899 0xc32600c1df05fe)))) (q (q (q (w 0x8642b54c038446 0x301e0ef82b4980b 0x3026202849b085d 0x972605c49b0c6d) (w 0x2fa45174c0d859e 0xcbc4a54be9866e 0xdec1ea83f4981f 0x1024375437f86fe)) (q (w 0xb9c14f4c118486 0xb145784c13848e 0x2c0439d4c15845e 0x2c0627e852f055a) (w 0x15a260bc21f037d 0x100c2284c1987d6 0x39c233845a9837 0x307e336863e983b))) (q (q (w 0x15a2610c6710c55 0x1c7a611c3a50ba6 0x2c01287250512 0x1a82003c009000e) (w 0x199c316400985de 0x1a72012c46f0017 0x10ac3af809502f2 0x30962df864c8d3b)) (q (w 0x30160df82211809 0x18da613c98b0031 0xd5c5a34c298942 0x30ae06a8b38968f) (w 0x3ba616c4790c51 0xb1c31a4c2f82b2 0x198432e4c318b22 0x14442f18bee9867))))) (q (q (q (q (w 0x3ae075826c97df 0x30b258fc479163d 0x64c4a54c2d8a8e 0x1a923b8c9770ee2) (w 0x1a964c18359073e 0x194a61ac6630c7d 0x177c29f4c3785de 0x4ec09245df8a22)) (q (w 0x30ee2888af69873 0x48a61ec1f703c5 0xf041d44c3f8272 0x2fde5fb86249883) (w 0x2e743b94c438a02 0x31161e68344973b 0xac24a3c9471429 0x254209dc1450276))) (q (q (w 0x1c2cc42b1800e 0x253e003894e8b33 0x254a02ec00700b9 0x1c4dc4951800e) (w 0x26e60038a1892a7 0x2c4250cc00715c9 0x1c2d14ae5800e 0x2bae0038aea8b47)) (q (w 0x1e82576c00715d9 0x1c01d47a1800e 0x1fbe00387ee8077 0x1ca01cc0070071) (w 0x1c01b4073800e 0x1be003806e806f 0x202a038c00700e1 0x1c3fb480b800e)))) (q (q (q (w 0x2c460038b348fef 0x2cc211ac0070469 0x1c5de4b31800e 0x2e960038ba4966b) (w 0x2f4a5dec00717a9 0x8b43504007800e 0x96c0508a1897a7 0x3260a080c897ab)) (q (w 0x9ac137815f01dd 0x29605287be988f 0x4925eec41517b9 0x19f2624c0bf018e) (w 0x14a2608cc110482 0x1d92625c021003e 0x20ac007800d0022 0x166416b8642989b))) (q (q (w 0x18fc1698952989f 0x4b440d4c518c86 0x4b62458485029a 0x2bac4a982d10c81) (w 0x1baa40dcc51098a 0x19f433d8115048a 0x19c351893d0d6a 0x534049812b041a)) (q (w 0x12145d3864f07b6 0x51402e40678dd2 0x10843b246b5879e 0x117c2204c518846) (w 0x1b543ca4c538826 0x162c161869298ab 0x1d4a62bc6330c6e 0x80402e4c598d0a)))))) (q (q (q (q (q (w 0xb2c166805c98b7 0x316a62fc25718bb 0x316e12d82570282 0x32a630c1e10add) (w 0x305c1364c63802a 0x24dc5c34c6584de 0x319e2ba8558970f 0x229a634c2cf0559)) (q (w 0x19bc2a44c6b857a 0x31be14a882298db 0x3ca638c0c50885 0x31ce0818101013a) (w 0x9b2124c67f0491 0x6ac107467f81a2 0x6ae17a85bd044e 0x83e2058ad50c9d))) (q (q (w 0x3112113c4d51075 0x26ec38c42f58642 0xcdc226852115ab 0x20dc419840306ae) (w 0x31d62378479044e 0x31de4ad87851281 0x125263cc3210689 0x19b44294c7b8242)) (q (w 0x192a63ecb970b0a 0x272c4214c7f958a 0xe441c68533069a 0xd221c8c08d010e) (w 0x1e4c63f4c818642 0x215a1c8c39112c6 0x32045cb83910cce 0x215a1c8c055084e)))) (q (q (q (w 0x19b433388531316 0x199c63f88569907 0xcdc290872f1322 0x31f41c8883309fa) (w 0x19c44254391972e 0x2e5a1c8cb970722 0x1d6c5094c7d8ce2 0x15d453c8c7f8f26)) (q (w 0x321663e884b0b5a 0x1f744dd87571425 0x321442b865f10a6 0x2e5c42385750b5a) (w 0xe4441b8441065a 0x212c421861f01e2 0x1e144a14a1398fa 0xa2c393494392b6))) (q (q (w 0x1ec05d80bf103e 0x1a40368a130a32 0x1104190844300d6 0x187c0788391106e) (w 0x110419083450f1a 0x187c02a8391106e 0x11cc067439181e2 0x28e42184a1388fe)) (q (w 0x20dc067833708d6 0x92c50988330156 0x1c541c8846f00a2 0x31e422340cf8e6e) (w 0x2962509c61f08e6 0x1c5405984310806 0x284c41b83370e6e 0x1540788391019e))))) (q (q (q (q (w 0x33c23e881e819f 0x33e1c8879d0722 0x2a7c2b985851489 0x11cc1b986271046) (w 0x1e76421839101e2 0x210c2b98a9f1045 0x3c4641863e9427 0x214c5618a3a9473)) (q (w 0x1e744198a131472 0x210c06783910a2e 0x211c03e8ab08f3b 0x14940cb882280fb) (w 0x1f4288879d1486 0x33e1c884fd019e 0xe423ceca4710a5 0x28f43ce4a1388ca))) (q (q (w 0x99403e895b0f0a 0x169421a8259056e 0x14c02a8511108e 0x17dc1c880f109fa) (w 0x284c41d80cf104e 0x14c641884280a7 0x2b1463f865080fb 0xb3c417863f0ae6)) (q (w 0x209c078807d0c86 0x31d442b479d819e 0x1f431f85730f3a 0x210c1c880f109fa) (w 0x11e41c8407d80a6 0xdcc193838e8f3b 0x126c26786e286e7 0x1ac034806d144a)))) (q (q (q (w 0x215c3ce883309fa 0x214c2c288431316 0x1ea029c05300fa 0x10d405f85190a2e) (w 0x31e40298837088e 0x15406788270f3a 0x14e1c880f10c3e 0x15042eb826514b1)) (q (w 0x14c42583910a22 0x2340458aca80fb 0x157c3388614819f 0x284c41d868b019e) (w 0x212c1c8808d0116 0x100c55a40cf80a6 0x16ac232883b04cb 0xe4403e884309fa))) (q (q (w 0x20ec5a3881e886b 0x1cdc37e846508fa 0x10d430885730a42 0x210c27e808d0116) (w 0xe44313833700fa 0x14c42580cf1046 0x11a42a383728117 0x20dc640808b1066)) (q (w 0xe44046808700aa 0x11bc03e80531096 0x126c31940538722 0x1f62c28a2280ab) (w 0x14c045cc6f109d 0x236279861080a7 0x148a067c49f0c65 0x48415943738af6))))))))) (q (q (q (q (q (q (q (q (w 0x10d6279863e8723 0x14922afc59314a1 0x305a2ebc62512ca 0x1856137826d0316) (w 0x2862193c327068d 0x29ba1a3c25b013a 0x3c431f46278aea 0x1a2e149882281e3)) (q (w 0x296c5cb479d903e 0x210e059843a904f 0x34407d80ab17d1 0x26ec4c989ed1672) (w 0x224043876d0ed6 0x20cc41b86250ae6 0x119c23d84711076 0x209c4278297103e))) (q (q (w 0x22a078cb9701e2 0x1882078c0f10cda 0x16bc3284467882a 0xbb42e4864c904f) (w 0x27b44c889ae908f 0x26be06a844e9097 0x1882509c2890e4d 0x62415a4a238842)) (q (w 0xbf41364a25861a 0x3c453a88529473 0x20cc201870e9477 0x2e5c23e884f08f6) (w 0x89e51d82270f3a 0x18cc1c985730ad1 0x100c5004833890a 0x89c333808a9477)))) (q (q (q (w 0x290e1148bd2844f 0xadc4178105055d 0x126c60589a3174e 0xdc4265830d0dc6) (w 0x214c035806900da 0x3c63ce822701e2 0x2240438a7f0201 0x27406646e38806)) (q (w 0x21c02881030202 0x267c07840518112 0x1b8c41d40f18dd2 0x1e443c7871b01e2) (w 0x11f411388570c9e 0x62403d40f18f3a 0x18842488421056a 0x20bc1b8826b09d2))) (q (q (w 0xb8c17582e91056 0x14408180b901e2 0x21c034806d08fa 0x1e7421380530112) (w 0x146045822710ae 0x14e25183350859 0x1ee16484a50c6d 0x21e327814f089d)) (q (w 0x208a044c40b1459 0x207c51b87270512 0x1b4637884f0d16 0x14441b806b00d2) (w 0x1a62c9863e80a3 0x16bc035cb130e69 0x6bc39e852e80db 0x1a4a045c2eb09fe))))) (q (q (q (q (w 0x60c0d040f18b12 0x89e0c88256829f 0x28f42918371856e 0x63a345c57b0a02) (w 0xbbc32746e3834a 0x13fc4dd85208f3b 0x644537481f8eda 0x2bca411c5010aea)) (q (w 0x82e2e4864d0416 0x1c62313c5010c4d 0x31642e6482b8dd6 0x14140ba8522905f) (w 0x4c0c18a18906f 0x213e15b8bf09077 0x97a429c1e10ad5 0x11d422148578156))) (q (q (w 0x29161678646946f 0x24ea523c1850341 0x10943104a598806 0xd1c0098c6494b7) (w 0x39c1374a759432 0x2b1617e826a9563 0x9aa565c99314f9 0x3c5884abd957a)) (q (w 0x26fe02889be9623 0x34008800f0f41 0x28c6174b1380a2 0x28465088b12968f) (w 0x3c00680110e41 0x14445df4b9780a2 0x2f4e0c28c3c977f 0x6025a2c2191689)))) (q (q (q (w 0xc5419d418183d6 0xcee28c8c6083d7 0x298a3fdc5150ff5 0xfac3bc4a638a0e) (w 0x1618b80048ef3 0x2caa617c50118cd 0xc841a04b2b8f86 0x2e061258b808683)) (q (w 0x30425ebc03317ad 0x1e42f74c118c32 0x15443ee45ed8bda 0x1f762ba8bc68bdf) (w 0x2c425e3c2891105 0x30f61108b1180a2 0x1f3262cc15f12d1 0x1d8a630c5730ad2))) (q (q (w 0x1440078011001a 0xc0c2f3865c98cf 0x31d60a082e098df 0xab2551cb531545) (w 0x13fc2904b5383b6 0x1440068b3498fb 0x320e051812298ff 0x21da642c5851191)) (q (w 0x229a643c2750512 0x18ca644c87904ee 0x8fc4474c8b97be 0x100c3a84c8d9122) (w 0x32461ab8a16991f 0x1f9c4484c93866e 0x8341ed86a6992b 0x1b9c327864b090a)))))) (q (q (q (q (q (w 0x16fc04543db9322 0x325e4fa87e68d4f 0x5fc0e84c9997e6 0x326e5408a2a82ff) (w 0x2fca5c2c7111709 0x1df264ec65113ea 0x7d41194a8f951e 0x8ce4c5889e83eb)) (q (w 0x17f2547ca8f0c65 0x3840374c9f8eb6 0x1e0c3888a7c81c3 0x328e4c8864e9943) (w 0xaca652c5bf1139 0xaf44484ca78236 0x320e0ac8c829953 0x114a655c01501dd))) (q (q (w 0xd5c50a84539576 0x144627863e9577 0x146410d81e2995b 0x1c02657c5690ada) (w 0x144007800d0022 0x15a410e81e28e03 0x12cc24a4cb18ade 0x194c54b8af29967)) (q (w 0x9bc04e87988ca7 0x130402e4cb58026 0x3b2260c051097a 0x316429c40ed813a) (w 0x3166028826f0a76 0x2d7e028801116bd 0x32de02885990ad5 0x32e628985150e3d)))) (q (q (q (w 0x80465dc1ff04bd 0x5160a282de997b 0x14462e4cbf83fa 0x2b763388adc98bb) (w 0x111a660c2eb1245 0x330e30f83cd079e 0x331632e8c3d04e5 0x2d76028801116b9)) (q (w 0x1445de8cbb0c81 0xdce2808372998f 0x172664c13f17b5 0x332e02884b70966) (w 0x44007803b0a79 0x33360288b11001a 0x30e2667c64f1251 0x30e615982ad02b6))) (q (q (w 0x1662158c0510561 0x1444a7459980a2 0x176028805c929f 0xfa4b4c05112d1) (w 0x1444a8403f80a2 0x254e028895292a3 0x2b4a4dcc0511371 0x1445724ad380a2)) (q (w 0x168e02885a295cb 0x2bb2575c05115d5 0x1440084aed80a2 0x36028800c8023) (w 0x202a007c051001d 0x1443fb480b80a2 0x1d2e028874a8fef 0x2cc211ac0510469))))) (q (q (q (q (w 0x14459a4b3180a2 0x2e960288ba4966b 0x1a5dec0511779 0x14440d400780a2) (w 0x313e0288c4e9037 0x316a62fc05118bd 0x14435a4c5b80a2 0x2ee05d8a3680a3)) (q (w 0x15bc10e85d316bd 0x146438f46b58ad2 0x3235ac6b50a2e 0x24aa51bc5d30baa) (w 0x16bc4f24cd184b6 0x33560ea82ac99a7 0x104c66bc29510fd 0x336e146889699b3))) (q (q (w 0x112240dc66f1035 0xe543504cdd865a 0xb4c168805c99bf 0x338e2f5865c99c3) (w 0x3a672c4bf1869 0xfa429d41dd83ba 0x16745de43e98a72 0x1faa2cec6430c7e)) (q (w 0x2c3a344c5bf0d12 0x11fc2a54b0f85a2 0x1c82673c62b0c5a 0x80a674c4210846) (w 0x962304c6090c0a 0x17142e14ceb8182 0x17162018ad08b87 0x6ec568c30304d5)))) (q (q (q (w 0x11c4260844299db 0x14e40dd8a1099df 0x33c602b81a09423 0xe72679ca190196) (w 0x15dc64f43138626 0x340078768993f 0x4fc0b84cf58022 0x33e61178af099ef)) (q (w 0x31fa35fc6bf0d2d 0x3a67dc5e30bc2 0x33f61f581630446 0x33fe2ba86b10a45) (w 0x340600680110e9d 0x340e0b183eb0446 0x340a682c2150c21 0xda401d4d0399fa))) (q (q (w 0x30ce2ee8c329a0f 0x342652585750d61 0x44a685c5771829 0x11846384113821a) (w 0x91c3af446199b2 0x10b420288f299b3 0x2b5c24a4d0d94fa 0x1902687c41517ba)) (q (w 0x2a8a2cfc2d50b3e 0x3c6804aa38a0e 0x6b42e0852e9a03 0x244c24d89008b83) (w 0x15d42808b9e9a23 0x57c0ac82b49a27 0x329e62e8ca69a2b 0x345e2b5859515ca))))))) (q (q (q (q (q (q (w 0xfc409981ef094d 0x17f42fd86350c66 0x9ec1378c4c83df 0x23e452088f69a33) (w 0x23a45d188ea9a37 0x14042eb4d1d91e2 0x193c4e985209a3f 0x348e28a86209a43)) (q (w 0x245a692c7dd1219 0x349e491890f0d12 0x223445282771175 0x22e413b88a29a53) (w 0x2d6448c4d2b9116 0x18944b287de96b3 0x17ba4b2c9271252 0x24444928c2513a6))) (q (q (w 0x65c4424d2d9232 0x2b6429285ef113a 0x193a698c7331a5f 0x22fa698cd310f22) (w 0x23e2699c8c10806 0x224a69ac8eb0806 0x226c44b889d142a 0x34e6520891a9a6f)) (q (w 0x248269dc7cd0a41 0x110a69ccd3b1a72 0x4dc0914d3b870e 0x34fe4c588c89a7b) (w 0x350603b80790615 0x3c4df821b031d 0x5c0204d4382c6 0x223414a89269a8b)))) (q (q (q (w 0x1cbc4c8864f1a8f 0x249a6a4cad90a4a 0x2b642eb8d2d9a5a 0x18fa6a5c19105c6) (w 0x2aaa636cd4b18da 0x248c11785ad057a 0x24a448a88cf123a 0x27443274d4b911a)) (q (w 0x19b456c82e31a96 0x1fec63685470c5a 0x3c1118569099e 0xb740b18d430322) (w 0x35141c08387065a 0xa2445049d1899a 0x88c10d856a98db 0xb7402c8b769a87))) (q (q (w 0x4c4e8861f0692 0xa5444649d1802e 0x1cbc4bd894c96ef 0x248c45d87df035e) (w 0x22344948915123a 0x220c692890e9a8b 0x247468f89269a4b 0x22243ee89189a9b)) (q (w 0x1e444d98625123e 0x63c0c88d4d0c9e 0x76c2a185450a2a 0x1254153892c9a9b) (w 0x35240c8818f0c3e 0x24b6171833b1a5a 0x1252696c2811175 0x352630f8647054e))))) (q (q (q (q (w 0x201c45b827f10dd 0x132c07980ff1a9f 0x4c4968a45019a 0xbe417f81db137e) (w 0x2482066c163001e 0x3ce3e6891b0aea 0x193c3c887331a71 0x1b8a496cad91a8a)) (q (w 0x151c4968a451a92 0xbfc17c8d4d019a 0x58c00789bf03b6 0x16c19d83870712) (w 0xd2416e804100b2 0x133400b82e3065a 0xc0400740cd93a2 0x76c0c746e385fe))) (q (q (w 0xd124e8c21f125b 0x48c69e80591a76 0x105400b80131a1e 0x350a69cc075019a) (w 0x34e669c8d3b8a32 0x3a55dc0d71575 0x34e626681631a72 0x246432789d306e5)) (q (w 0xa0445c4d45924e 0x34ac6988d289a93 0x248c4a187de9a63 0x250e3e68d21114a) (w 0xcb469187b71a61 0x191c20a82f905c6 0x3c17f8d0f054e 0x34e426680cd02c6)))) (q (q (q (w 0x13340b1800f1a76 0xe0418d8040819b 0x16402d82de8f6f 0xe0c1e3834a9a63) (w 0xd2c00a87a29a73 0x1f7c4944d3b8082 0x35464c5891e9a9b 0x18d26a9c93917e5)) (q (w 0x28fc4904d558f9a 0x108c0384d579236 0x34f40814d598842 0x9bc6adc0a301de) (w 0x196418384cb09ea 0x87c1118d390c22 0x34ec1c48387042a 0x1e145f94d5d80ea))) (q (q (w 0x320c04f80fe9abf 0x13ec09a81710246 0xe241c38d390ce6 0x4d616e84951a76) (w 0x96407780f71ab5 0x250c15b826f196a 0x1ccc4cf8d571aaa 0x132c32787910f1e)) (q (w 0x4d42a28ad91a96 0x87c171832d060e 0x1d469d8389070e 0xb746ac8495099e) (w 0x5c604f8d3c826b 0x356424a8d5d0269 0x18fa09ac2dd019a 0x290449149438cb2)))))) (q (q (q (q (q (w 0x1e645744d3d923a 0x1edc29f8c810c8e 0x249c5068d3c9ab7 0x246451f891e9abb) (w 0x1e4439989b30c4a 0x2b6451fcd5d0c9e 0xb8c19689971ab6 0x85410f82231a72)) (q (w 0x125409a894302e2 0x1d416e80cd1ab2 0x2bbc61f86469287 0x1d469d89430a8a) (w 0x3346ac8495026a 0x1e8c1a4413585ba 0x1ca3d1c011001a 0xc2a4a1c4210846))) (q (q (w 0x4d44cbc163099e 0x34e613a88b6826b 0x12540908a7700e1 0x4d416e80cd1ab2) (w 0x356e0d7894c9a77 0x151400c8b5f172e 0x1dcc3128b5d0a8e 0x1f54397895b12f6)) (q (w 0x319c020872d0af6 0x13846268011001a 0x25ee0b1832d05fa 0x35865ae829516bd) (w 0x9ba6b1c4cd001a 0x626b2c0370072 0x346b3c72d1746 0x58c6b14d698022)))) (q (q (q (w 0x29de2108a769ac7 0x34ec6b185470082 0x1d8c613874e9ad7 0x146c310842319d2) (w 0x358c53b80410a8a 0x4d40668d6b12f6 0x35a46ae41359a76 0x18fc32c8163099a)) (q (w 0x34ec066832d1ad6 0x4d431f866d026a 0x246c2df8912826b 0xc6e18d836c8a37) (w 0x2324bdc1711a1d 0x5c45d7408d89e2 0x8540468ce99a1e 0x58c267830b0446))) (q (q (w 0x25ec2214d3b826a 0xc6e1c0831a92f7 0x5c45d783870a9d 0x11bc4bd4d639a1e) (w 0x58c20a8d3b1ac6 0x15ec690497b826a 0x3486633872d0a02 0x1fba652cca51135)) (q (w 0x44690445f88be 0xbe417e84cd1a02 0x119a3f7c2e3065a 0x133c18680710642) (w 0xa9c32381630fde 0x25ec0668d0f0242 0x8e45444135826a 0x2304514885e8fdf))))) (q (q (q (q (w 0x2aec475497b9a66 0x22ac46888e710c6 0x248a544c8e911c6 0x298a55dc91d0aee) (w 0x30941ab8d21952e 0x358e1a3826e9a77 0x100c28385ad1565 0x248c47f891506ae)) (q (w 0x225a6b4c91d11c2 0x1726b5c8c11702 0x2fc05e82db0406 0x35be14488a29adb) (w 0x16d44644d719116 0x2d244524d73918a 0x35d663688889693 0x222a6bbc5f31625))) (q (q (w 0x246c45c8913164e 0x24544a388fe9af3 0x251e48e88e11246 0xf8c63dc42318f5) (w 0x28143a74d7b801a 0x2a5c6124d7d8ec2 0x88c4078cae9aff 0x187c02d8cb0901f)) (q (w 0x1e8c00884950692 0x16c65747a385ba 0x1e8c3bc83eb1902 0x1de616e8163101e) (w 0x196431f81a31ad9 0x196605f82150436 0x1e8e04e821f04dd 0x249c4928d511221)))) (q (q (q (w 0x110c3d183069903 0xe1c2218659082a 0x24dc5c383a300e2 0x1de420a8223101e) (w 0x2d72183c0cd026a 0xc1c4cb4659940a 0x1de60068d7c860f 0x1e8e111893700e1)) (q (w 0x15b430f82ab0929 0x15142fa49378ad2 0x1040398d7d0a8e 0x24dc32d83eb0022) (w 0xb740b18c7b0f46 0xc1c09a80cd05c6 0x201c69c88a0932f 0x32be13a889e970f))) (q (q (w 0x18d42c28d39916a 0x34a4327878f133e 0xb445c385471a56 0x317422180bd00ba) (w 0xacc1c380bb056e 0x24dc09083a31712 0xbfc10d82f90f46 0x4d406682e30446)) (q (w 0x2ee4cb8415060e 0x2a544f0845f19e9 0x14445cb86550f22 0x15bc395877909fa) (w 0xfac68182ab0022 0x2e2449b84950b56 0x58c6bd841505c6 0x1d3c039865888bf)))))))) (q (q (q (q (q (q (q (w 0x644c58b968cb3 0x1d8c32c85470a8a 0x117c19f80730e9e 0x35ec09a80cd05c6) (w 0x265c0b183070176 0x2dfc02e40bb899e 0x191c16882d3054e 0xc1c4cb84150176)) (q (w 0x33662e825c8177 0x26ec4cf86331aad 0x23f451d8924826b 0x29f447d430791de) (w 0x1c543b9862511da 0x247a22fc73712b6 0x17ba3bcc92500fa 0x1e8e2bd8d5f12b6))) (q (q (w 0x1f4209ac0f30269 0x88c6824937941a 0x244c50a8920932f 0x2dfe48d88df11fa) (w 0x239a5c3cd37113d 0x340e47488f1184a 0x22fc4788b811129 0x23bc20188fc9a0b)) (q (w 0x357e258805c9aa3 0x31fa6b5cd6b11fd 0xe942fa4d6d82be 0x2ea6c0c56b0ade) (w 0x2ee05d84ab0052 0x2a464918a911251 0x1de2593c9e9164d 0x2ea3bcc9190a02)))) (q (q (q (w 0x290448f40bb94ee 0x117c68d8a3b1232 0x23ac52088e89a37 0x80a22fc45f1a36) (w 0xd12101c21b042a 0x12ac1a44d1b8a8e 0x16fc48b4d838796 0x16bc4864d85921e)) (q (w 0x2b8a6c2cd850b6a 0x347a6c3c6371456 0x35244924d1f832e 0x362600681229a93) (w 0x231a6c5c4b50051 0xba44664d8d85d2 0x22cc40187d09b1f 0x22e42df89449007))) (q (q (w 0x251646689131236 0x249c45d828710e5 0x353449c8a2a850f 0x3fa6a6c91d1252) (w 0x54e081879b02a6 0x200c2f782851109 0x2cd45888272850b 0x6ec1394b35801a)) (q (w 0x153424a8c831b12 0x36262668ad709a2 0x24aa6c8cd2d124d 0x1f42495c80718e2) (w 0x22dc2bd802713a6 0x274e4658919124a 0x274c4958471100d 0x10402c8d891b22))))) (q (q (q (q (w 0x360c05d832d068a 0x97c409492b899e 0x5c400981a11a62 0x125402d80590fc6) (w 0x13442668ad70692 0x360c2688ce91b06 0x17bc2df89dc99d3 0x33a448c89251222)) (q (w 0xa124eec32d1a8e 0x1f646a487910e66 0x2c9c2f742859b22 0x222449288b71222) (w 0x36441428b279232 0xe1c2a189dc850b 0x9ca495c4cf1256 0x15344eec6210a6a))) (q (q (w 0x1f8c3cd8ae899d3 0x10424a80590c8e 0x24ac6c58b89068a 0x36260ae81709a93) (w 0x2a825abcd0f16ae 0x125402c87e30a86 0xe1c5ab834905ba 0x24ae4958d8b1a92)) (q (w 0x9ac01b81b518fd 0x13442668d4984da 0x1042a18a51050a 0x24ac20a84230052) (w 0xa1605d832d099e 0x3522495cadb1919 0x1641a48443017a 0x1c7c148876095b7)))) (q (q (q (w 0x30c3d74c8d8e4a 0x30e02c83490886 0x2d7c5ae82910e4d 0x2d141394d93801a) (w 0x1f8c6418a370ada 0x16402d849502ba 0x2a325a2c34905ba 0x2a365c4854d0b9e)) (q (w 0xda6cacd890929 0x116c31080e90a32 0x1c7c14a87609b2f 0x31c05f805d03ae) (w 0x78c05e807083af 0x74c6c94d9980ba 0x15ac0eb81dd1b32 0x175451b8d6083a7))) (q (q (w 0x55c07b826c9b33 0x68c02e860909f6 0xb6c28c856715b6 0xe0c6cc81d703a6) (w 0x110c6ca83a50686 0x2a341c380bb168a 0x2a5c32840f7850a 0x3de26880f68347)) (q (w 0x365464180ff0f5d 0xd2416e8059092a 0x17411882248707 0x159c0618d930382) (w 0xe940eb81d30a32 0xe0c1a184431b2a 0x3dc1c483870176 0x30e1428a8d0a86)))))) (q (q (q (q (q (w 0x175451b85d31ac1 0x360c26882850186 0x14640ee856a8187 0x174c26881dc81ef) (w 0x16c2b4856f1962 0x187c20a834905ba 0x229a061c2850186 0x362c2af41c185d6)) (q (w 0x274a061c2850186 0x27740d0896519a2 0x36543f18c830026 0xb7402c805b092a) (w 0x152419680290692 0x343c6c4844283a7 0xe1c26781d31b06 0x74e06180bb0a9e))) (q (q (w 0x274a0ebc98b1169 0x1e4413589b30c4a 0x6dc6ae85ab0c96 0x13346bb8d590ff6) (w 0x187c2a484cf09a2 0xcb40e984150f6e 0x32c20e9c0c30176 0x16c2b78b6d03ba)) (q (w 0x1d74014834905ba 0x86458942858a22 0x138c32b85df0ad6 0xe0e288875d17ce) (w 0x622efc0750be9 0x319c5cb800f159a 0x3402304ca0d001a 0x319c5cb800f184e)))) (q (q (q (w 0x25965c18a908fc7 0x22c23f1c00d0fc5 0x14fa013c8c5004e 0x14442f1856b0432) (w 0xbc44ee87649367 0x3c3808d010cb2 0x2ec4d9800d18fe 0x133c26584cd0636)) (q (w 0x8742b7465983a6 0x19642a449d38ad2 0x77232cc4d10186 0x32c42688a0d87d6) (w 0xb7402d85690ade 0x196430f84150692 0x2e8c45a41d383a6 0x1e6416c46599166))) (q (q (w 0x16c09180130c8e 0x2d5a091c34900b2 0x2e8c4644a37886a 0x28fc32c82f1118e) (w 0x28dc09142f19aba 0x133456b84951b2a 0xda091c1d31b16 0x25ec4534659813a)) (q (w 0x30c142854892f7 0x26cc6c942858246 0x2ef426684cb0636 0x13cc5d78d950746) (w 0xa1432381230c7e 0x30c2a481d31b16 0x1fec3d0412389a2 0x8fc37542859626))))) (q (q (q (q (w 0x28de11f88b69367 0x30f41358c731a9d 0x106c211861f050a 0x2b646a482f0947f) (w 0x133c27a84cd147e 0x1edc06180bb065a 0x1041c483870c7e 0x48c20a8d8b0846)) (q (w 0x283465840c383a6 0x187c06185690ade 0x10541a4805b05ba 0x4c450040c38246) (w 0x1afc0cd41239416 0x30e26880c283a7 0xbc6444827d116d 0x9ca27ac7ff1ab1))) (q (q (w 0x28b445846bf836a 0x103405b4a0d9152 0x2c4435f8038947f 0x28a44344a9184e6) (w 0x1f9c6804acd91ea 0xe9460c4adb8e02 0x8ae11586a09627 0x2fca5a1cb4311e1)) (q (w 0x2d1646789291576 0x233a5abc2e91189 0x28c01b42e585ca 0x23245c0889e9707) (w 0x30662118a9097cf 0x2d5a613c5770bf9 0x31ce3278d8d0b7e 0x22f2668c47118e1)))) (q (q (q (w 0x2a5c4a24d4f85d2 0xb1444849459af2 0x325c4d14d5d857a 0x325e1178aaa9347) (w 0x358643e82891129 0x96c31081870f31 0x220c144889a9b13 0x322664488909b1b)) (q (w 0x364e446827d1175 0x2aa64e98b131551 0x2e0443a827d111d 0x231c2da8d0a9b33) (w 0x231446788c91122 0x1dc0b84d0b90f2 0x10546ca8d0f15ae 0x364c6cc8d0a82e3))) (q (q (w 0x342e6b488f095af 0x8fc2658b43173d 0x248c45d84ff0b0a 0x35a64678929122a) (w 0x17b426682250fc5 0x6140c1856f09a2 0x34c410382570342 0x61616e834900b6)) (q (w 0x61412b81870341 0x16c26780bb1a62 0x1042a285470692 0x108c6a441858186) (w 0x5846418495099a 0x2b5c4a24c8384da 0x1f624a2cc831a96 0x35ac20186d10f22))))))) (q (q (q (q (q (q (w 0x2aa468284cb09fa 0x320c4a2892b1ad2 0xa426780bb065a 0x151c1a4805905ba) (w 0x61406180410a8a 0x1f2403887e2830b 0x133c0b884d1099a 0x2ebc05f84151b06)) (q (w 0x5c6061818508de 0x2234495c2891149 0x2da432c8c64928b 0x2aa46cc8c889553) (w 0x2ec26884cd0fc6 0x25140c2846f175e 0x5c626780c302e2 0x151c554cb891b29))) (q (q (w 0x2ebc6c1841502e2 0x5c6061818508de 0x2aa256bc1bb04d5 0x11bc5d781710a8a) (w 0x30c0c284151b06 0x22e42da808a82e3 0x61648989211116 0x1c4039806f0fc5)) (q (w 0x5c46c58c1e9907 0x274c2fa40c38186 0x138c00741718ad2 0xa1427a8d769913) (w 0x24b6496800e9a0b 0x247455d85ad19f1 0x24a448a8923111a 0x35a66ac81e49a97)))) (q (q (q (w 0x32260ed84e11911 0x1c0c34e86a51821 0x13c34986eb13da 0x1dac3ba81950d2e) (w 0x175c2528a0b0eda 0x13fc51d86250806 0x6c01a87630ed2 0x1d843b387210056)) (q (w 0x12042a8833b0d6a 0xbac45b469d8536 0x23a435388aa8d4b 0x22b23bac8e710fa) (w 0x23d443f88f70d4e 0x304610586a08d4f 0x2114486859105ee 0x17bc29088031726))) (q (q (w 0x27b44258d79003e 0x48c4dd89631322 0x1db43b9876b0bae 0x2c9c3ba86a70c4a) (w 0x175e353840315b2 0x2464401c2951109 0x35242eb8774964f 0x133c34e8d47099a)) (q (w 0xcb426584d10a92 0x2ec16e8c7b0496 0xd241d780c3148a 0x1cc03786088baf) (w 0x1842304c76100e2 0x3c49687ff0426 0x1ffe52b85ee8d3b 0x212c0d582f70455))))) (q (q (q (q (w 0x1ddc3b2875b1322 0x352409187730ed6 0x100c2d581c70c4a 0x6c01a80190ec6) (w 0x1d843b3871f0056 0x33d43a785690ade 0xe0c288833b17de 0x31ec522832d0eba)) (q (w 0x150c1a483af0f6e 0xb7426884cb0082 0x18820d5c0c30176 0x3c0ed82b50922) (w 0x13346b3822b8a2a 0x133c2a1832d1a8e 0xb7463d84d10356 0x1042eb80c30176))) (q (q (w 0x1cec4cf8d548357 0x69c0da852f030a 0x81c6c28d25044a 0x76c15682b71a96) (w 0x2b642f684cd0fc6 0x133c2688c830676 0x151c2a28c7b148a 0xd24020805b0356)) (q (w 0x30c05d82dd065a 0x1334279869c8357 0xa601481aa840f 0x1d8439182990e3d) (w 0x17415681d50357 0x31c638834318ba 0x153420a8443017e 0x133c5d18286844b)))) (q (q (q (w 0x1cb401b801913ba 0x17415681d903aa 0x31c4196834318ba 0x105422180bf018e) (w 0x30c014854f044a 0x133411542878176 0x150c5c48b6d0356 0x30c05d8225050e)) (q (w 0x105422180bf18e2 0xe1c2a641ab8052 0xbac6a242258356 0x6444038925116e) (w 0x1e642678515040e 0x133c2a78a8d1b22 0x11743df8ce9044a 0x31ec52280bb19a2))) (q (q (w 0xd141e38b8916da 0x6ac1c380c3087a 0x320a0d5c029082a 0x151c62e805d19aa) (w 0x19c42a542078686 0x81c1a283c702ae 0x105466880c3148a 0x2fc06380bb099e)) (q (w 0xa40d5846f175e 0x643ee874e840f 0x1884691871f177e 0x133c05f82070a82) (w 0x6ac196846f175e 0x35520d5c029082a 0x2bfc06642078f0a 0x10fc665822598ba)))))) (q (q (q (q (q (w 0x2ec01481ab0796 0x78415a40298186 0x8ae1628b0a8357 0xaba143c7450ab5) (w 0x124415a42998922 0xbac45842f79912 0xebe66088b4870f 0xf1e49085af1251)) (q (w 0x1c4039806f1aed 0x10fe2668d04887b 0x1c7c39685ab1a11 0xbdc39287a10032) (w 0x187c06180bb0706 0x1042a187b70846 0x10fa17bc4150052 0x10fe26884230c3e))) (q (q (w 0xe4135827b18a1 0x10fc19d87610e4a 0x2ec2a181a505ee 0x10421180c30052) (w 0xd2402d87b705ba 0xa6217bc549082a 0x16c014805905c2 0x2ec06184150692)) (q (w 0x1c7c68f872c8533 0xbda21fc7610e4a 0xbde06182991036 0xa62279c5450081) (w 0x346214cc2f7183e 0x1c9401c803700e2 0x2e8c3a742f78ec2 0x3a2ebc0190e5a)))) (q (q (q (w 0x133428a892d036e 0x2db40d284cf0bae 0xd2416e805b18f6 0xa640618029065a) (w 0xbde27082f685bb 0x145400785eb0509 0x137c270831b05ee 0xc6e19685d685ef)) (q (w 0xd261f383eb0a7d 0x175e53c85af134d 0x48417b8d230635 0xa416e8d0f023e) (w 0x10fa16ec2990186 0x2e2463d8d23065a 0x30c01482dd0a86 0x9d462642dd8532))) (q (q (w 0x137c1b642f78e4e 0x1d7405d83830702 0x144414c86208637 0x47c15a42dd85ba) (w 0x9ec13887648703 0x22ca138c0370072 0x9c4392427b85d6 0x2a14138cc7b0ec2)) (q (w 0xe0e06180290176 0x10fe48c87ff1249 0x3a2f6cd850c95 0x1a7615681db099a) (w 0x10fa391c2dd0a91 0x10fe19682b71026 0x67c0c684cd1259 0x2ec21f82ad160a))))) (q (q (q (q (w 0x2a145b682dd0706 0x67e01480c30532 0xe0e48e87ff1251 0x10fe44185bf1109) (w 0x1c8c061881b033d 0x4846008d7a833f 0xaa42b744e389c6 0xa443924723892a)) (q (w 0x31ec5b686b50ec2 0x1ad624982ae8523 0x30c01480bb0522 0x2ec57d819f0532) (w 0x35ea148c19f0186 0xad40ef8c8d09a2 0x2b1a3aec7230926 0x1d7413887658926))) (q (q (w 0xcec24981aa84e3 0xa6401482708927 0x2ec061819f0926 0x1ad406142918522) (w 0x1914304475d8176 0x31ec0b885690cae 0x124c1968b130eba 0xa4405d80c3033e)) (q (w 0x31ec304417185ba 0xcb40b887650c8e 0x2ec061819f0926 0x124c13882dd0522) (w 0xa6406180290176 0x9cc17b4171833e 0xe414c8b6d0176 0xa40398071006e)))) (q (q (q (w 0x30c2a38b8918f6 0x30c57d819f82e2 0x255c64142718176 0x2bec14c86b518f6) (w 0x133c13880bb0186 0x1d9431042718c8e 0xa4605d80c30532 0x31ec39185111905)) (q (w 0x30c24982990522 0x2d6c29042918176 0x643b184ff0b0a 0xa4418d84e30e42) (w 0x67c13882b7065a 0x307c05d80c30926 0x634310419f82e2 0x7ba0c6c6e5055a))) (q (q (w 0x1cac21387850eae 0x1514279895b1376 0x16bc2bb8c830faa 0xd43b180190e9e) (w 0xcb4240872d0036 0x1a740f7ca8518f6 0x6365428b6d031a 0x15ec1ab85ab142d)) (q (w 0x199439587210cba 0x1f52138c5470a82 0x9c400c857718ee 0x1cb439287630ed2) (w 0xa445a9800e8523 0x2db40c684e109be 0x191c1968a8518f6 0xa6406180290176)))))))))) (q (q (q (q (q (w 0x7ba0c6c19f02e2 0x24e43ea41ef8dca 0x9c400c8d550aee 0x1d8c0f784df0ed2) (w 0x2a1463d832d0e5a 0x46c58b8d1a83df 0x5c40c68a85092a 0x67c06180290532)) (q (w 0x22cc13c886a84e3 0x267c6aa8d568523 0x192c3c8878f0e66 0x9c456c83831b0a) (w 0xadc0f78d23065a 0x5c40c6819f0176 0x2b82138c0c30532 0x2f3c6aa42dd8cca))) (q (q (w 0xadc196826b1a56 0x62c16e8ad901e6 0x9c4270800f0c42 0xa405d81ef1a46) (w 0x2a145b682b702e2 0x30c0c68299033e 0x30e2ba85d68053 0xa60b88c1f0051)) (q (w 0x2db458989d30021 0x27cc45941718842 0xa653b8028831b 0x28b20cfc281125d) (w 0x29e41d741ef8806 0x192a138c64f031a 0x2d0c516429998e6 0xa6447088ff122a)))) (q (q (q (w 0x63214cc99113da 0x34ea0c6c64b0b7e 0x237c48988fd1b1e 0x262c1d742f79236) (w 0x22d413c886c8637 0x133426880108707 0x137e1f585f28927 0xa2270cad91799)) (q (w 0x274c24944e39b06 0x138c1908029091a 0x1826255802889e7 0x822322c93906e5) (w 0x12c402e848f0176 0x361a05dc0290796 0x3534325878f133e 0x2ec26784cb060e))) (q (q (w 0xcb411886110b56 0x124c30484f3092e 0x17427684ef09c6 0x2ee01483cb0962) (w 0x28ec47b8ba311f1 0x2ec68e87791a9a 0x125c19684cf0996 0x12bc30484f30052)) (q (w 0x12ac1a540bb8052 0x2ec01483cb0a8e 0x17b409a878e8463 0x274c2a28d4d15b2) (w 0x12ac19084930696 0xf2c24b832d1b06 0x8c405d8029091a 0xa62678029095e))))) (q (q (w 0x2ee4f1835708a5 0x21f44748d091129 0x8c62a3834a826b 0x2462183c2e905c9) (w 0x1102229c91114c6 0x12b46af448d8956 0x13b66a18b0689c7 0x1932279c00d16b9)) (q (w 0x58c279460993ee 0xbe400746579a86 0xd5c47e469d85f6 0x1a9449346b591be) (w 0x1b966c2864c8d4b 0x192c1d785b5070d 0x7238c9e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,30830375736082308503060484),(3,9445872513348911407301),(4,21103076649220552562976365720838914052),(5,17114800344),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,106663500726277),(17,1638537),(18,17114800341),(19,14094348402495188885606),(20,129758010237125),(21,106663500726279),(26,106663500726289),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,1245321),(32,116561655931074),(39,15089778950057228369924),(40,130306960498860),(41,12544348966810664149065),(42,1711436585126027349),(46,13691617436),(50,7768472397363775633364575540346884),(51,38094646038151463955188838737791891236388465590276),(52,1153060609002922204),(53,4685981961960506769449),(54,4685981960860928032809),(55,106663500832914),(56,106664373272722),(57,113812473921682),(61,208915598581789),(62,563012082405703748),(67,14094852773211485650975),(68,1540287703517159497),(69,572017632728244265),(70,1085498367919464624),(82,117661905387671),(91,10182836931263069331474),(93,4058765638006917898262),(97,69826572542000),(100,851279295821291666),(101,954848893111279762),(102,918837140468826260),(103,1711436585126027341),(111,1582161660512826952449269436645382),(112,873787398823288983),(117,118210252169375),(118,819742003801809045),(119,963857191877664914),(120,117269973957713831009583108),(121,138554573144173),(123,8781713157804248031390),(137,15121510078609214046209153087049875460),(145,544982289659494429),(150,470965917450381615364382445435432260993030),(154,8634031088580703404116),(157,995399983804268701),(162,1135028614817333420),(167,11544092837),(168,15827585656013958889494),(169,534854782361766391465790046344),(171,9445723876418527658136),(180,1297054836638056472),(184,71335294344912241560207555),(189,1342104577746755623),(191,10994736877532027912235),(192,1342132618984276011),(194,9298240003516234981500),(198,1720503712730832999),(205,10773132750418941878306),(207,1491065),(208,11544076450),(209,197370860912699),(210,12081004709),(212,1612349146650714147),(213,1058450378587398298),(217,10846928735012546469922),(222,100067236438178),(223,126455515504802),(224,837769594772381754),(233,1541591888941272553707278082113540),(235,8855256880340144021558),(238,1058459173606678686),(243,1342104578082299938),(245,1459212463790161989),(247,1540287703248707657),(250,11879694507),(257,8707723493685574607012),(259,1909658199104921660),(260,104466155413658),(261,1720571878760570927),(263,4685914397519326462002),(274,7527127368819182772372),(275,12617949221),(277,1711436585461702709),(280,9187564044324886380741),(281,8855247873140889280564),(282,77380587629365827322159256),(292,1338782651207984607975840436764676),(306,4058747620859629445193),(312,14094456518576549838975),(317,1053942376886517823),(322,589329282504779927391449628818),(323,15385080012813586153514),(328,1053942378564239413),(332,1022615247873381808091608711354),(344,1139541013624758459),(365,138551150198964),(366,1148554810351902895),(370,1144016572148334655),(376,16644489336),(377,1720444884227678255),(378,130307363242181),(379,623992510446745268546176016508),(387,1144016572147818555),(388,131957302050973),(393,12175729348854992699467),(396,126034132625999394608021571),(397,76775644802409292737863743),(403,1035952722691031239),(413,1062978718233223331),(416,76171182144862936817508547),(418,112163609419970),(419,954862637811957911),(420,127008761307302),(421,116561924391109),(425,1540278906820091977),(430,12027664488512367419458),(431,12027736546106405347394),(438,963883583378350274),(439,1035945575865450695),(440,12147204133),(441,195721459228708),(447,101561870416186148748034056),(448,986392784549527711),(449,1080963976328511541),(451,1035927978377003071),(456,986391685037899923),(461,12175256455500821782597),(471,1144046258962169919),(475,3023205),(483,9372081028500267327595),(493,562167573919715776909295798469988387520518),(495,16711122997),(500,70126220951341722899071142),(505,1513254010252525640),(506,1513271052884099148),(511,1085495069048692899),(518,188022326992915),(530,981902380739748003),(538,139104060408025),(541,3984938119419493163028),(542,628946084140266739667064602770),(543,1053968765165625384),(553,108208011494538636239503430),(559,74962256307222364193259588),(560,66498853138122536416911446),(563,15168397525),(582,986407079945846980),(585,14698438830),(595,230284051237417362433687814148),(608,14832804012),(623,1144046262788374702),(624,1896144101419352132),(625,14832853164),(630,8707921672960772366511),(633,1117005968963780728),(634,8818561601159636050084),(646,1896074272699867186),(653,9298212981914779746415),(687,139104396075228),(690,8818602137952919707802),(716,139104127639708),(718,1153060609002799285),(719,1153060609002479789),(720,138554573168874),(721,8781708649255744790698),(723,138554371817629),(736,13208350698567593484329),(737,117572721930475793989894150),(738,441400597942943794),(747,572019282331656240),(751,9372026984762097385631),(758,1720507014756221055),(759,1603407919570575428),(772,4686036005156035461182),(778,126459072405654),(782,235302065684530),(787,66528037658660),(802,209465354575908),(808,210015244632123),(809,572017632728301606),(811,74962108737779970812141688),(812,106663500767381),(826,14351864145614343290884),(827,3984938119419493122068),(828,14499438098204019703812),(829,1769969080590188548),(830,14647012050793696116740),(831,12752183319),(832,14942159955973048942596),(833,14794631044877875544068),(834,15089787958356128956422),(835,4612194985665668808784),(836,69826169856038),(837,1711563583618261099),(838,235851083300886),(839,3547457),(840,27717525631),(841,14315015698961427202052),(842,14499483139698522718212),(843,14610163604140780027908),(844,119988027662287466500734994),(845,14942204997467551956996),(846,927846539149631651),(847,14351918195407746891782),(848,1582216129875072045039775274549252),(849,14610172612439680614406),(850,1144050657008746559),(851,8634112172070324396118),(852,572025879736598588),(853,3219733),(855,3187055),(856,1607847196761096233),(857,3219739),(858,9298122893429356421191),(859,127243058445614023782727747),(861,193132549993065123368197554182),(863,855784546259722390),(865,3350821),(866,3252519),(867,3186987),(868,3219755),(871,233103042428978),(872,231453774987314),(873,3514711),(874,3514715),(875,3449141),(876,3383611),(877,3416379),(880,3137851),(881,1148531167496462499),(882,14094393464882962882622),(883,3383643),(884,3416411),(885,229254751731762),(886,3219787),(887,3318085),(892,3449161),(893,3481929),(894,3514697),(895,12212086874558538317828),(896,927843789497942074),(903,544986138151632969),(904,3449173),(906,3514709),(907,1531274456545771593),(909,3449175),(911,106663500726312),(912,1035934577795940454),(913,14094456518576281403519),(915,927840490963058740),(917,900826588974825544),(918,1053948976305422442),(920,1477228511432826888),(921,3449189),(922,1657386792662171689),(924,3023207),(926,197370860912702),(927,572013784102199369),(929,3383659),(930,3416427),(932,3481963),(933,9445872513348911407290),(935,1144020968852832382),(936,3984960641266122113097),(941,3481969),(943,227055728476210),(944,1116999371088609400),(945,1135013769598091388),(946,8670992152169050259643),(947,954869784503271508),(948,963876983758012502),(951,207266331328604),(952,484580037162635844347011856612615077806084),(954,8634112170970812768340),(957,71032730817084561135534275),(959,188022595969094),(960,136904701575369),(965,3137905),(966,136904701550793),(971,1531273906789957709),(972,12148031636),(973,14295670931),(974,25636626463),(975,118210252169363),(976,8781690634857503539346),(977,1035896640953155643),(979,15168348307),(981,1080993118420090992),(983,1491096),(985,12215058472),(989,1071984270166769859),(991,117657945956498),(992,15772303555),(994,15772328131),(996,15772303523),(998,131957099831405),(1000,195720318378052),(1004,210019204644991),(1005,195720251088973),(1006,572019282264227881),(1007,13135225823437870047300),(1009,628949711139081997844359790750),(1011,25636626491),(1013,1612358492768493606),(1015,1414164371814653978),(1017,8892402627248079315142),(1019,72846562340430663319314588),(1021,1071983718196175011),(1023,1035896640953155644),(1025,15704465514),(1029,8781708649255744790691),(1031,8707921659766834151599),(1033,1474681),(1035,188022595969046),(1037,16980517051),(1039,207265190436932),(1041,90717830389867),(1043,1720444884228071483),(1045,188572821504050),(1047,2555858464789129534723152861593606),(1049,7708172375834577498917506504155218),(1051,195720317820963),(1053,954862638013374616),(1055,140754200109209),(1057,32644613074284487991795737),(1059,210015244574767),(1061,1860056470931521615),(1063,103912238424172),(1065,8781713157805590405283),(1067,103366241058837),(1173,139650057355305),(1174,68311909709049317496742046),(1176,117110136406169),(1177,7969952822025031950489),(1178,7969961829224420925593),(1179,66527702114372),(1180,3121509),(1181,4612194975768520573001),(1182,14462598659850004201478),(1183,1582191371073917402547305542893572),(1184,208915598770229),(1185,120410684907682),(1186,17047126142),(1187,628946084140262229470769823865),(1188,12433402761948549922820),(1189,1541626551262151142884897198227460),(1190,1612350796187099174),(1191,8781708649255677542556),(1192,139103053766828),(1193,139104396091548),(1194,463921344993206345),(1195,15772475602),(1196,3394592769464886411284),(1197,3481957),(1198,3984938122718229372978),(1199,103366643671194),(1200,1531305793096949842),(1201,3481959),(1202,107603770026730503929839684),(1203,140754468577483),(1204,131404995747998),(1205,1630371791967707210),(1206,1630365194897940522),(1207,1071985917487964323),(1208,1121517267924459668),(1209,17181909145),(1210,17114800281),(1211,195720318345252),(1212,1603335349118509092),(1213,103371053738379729924456506),(1214,136905372786904),(1215,1540340479806816278),(1216,186923084324869),(1217,1540287703248683087),(1218,1540287703517159503),(1219,572019281995907122),(1220,3137879),(1221,69827377897575),(1222,3088753),(1223,3088743),(1224,3383679),(1225,3416405),(1226,2924885),(1227,9445818463005819003055),(1228,16980582616),(1229,16712007895),(1230,140754200223957),(1231,3416445),(1232,1153061708514517182),(1233,69827377725499),(1234,116556353429509),(1236,1139515171880214682),(1237,140754200223897),(1238,210015244656719),(1239,1540278906819698713),(1240,1603350194404778020),(1241,1878054926186668087),(1242,1153058409979510985),(1243,1044962120432017571),(1244,1153060609002741948),(1245,3416421),(1246,17181909207),(1247,113262516822174),(1248,3137657),(1249,1148521271623344282),(1250,1612358493171146790),(1251,196819494158374),(1252,196819964190790),(1253,1612358493171146822),(1254,3121493),(1255,29621818896386251586568212),(1256,8338788611661627687075),(1257,1062978719843958959),(1258,210015244574799),(1259,986392784549527699),(1260,208915598811228),(1261,23892639749),(1263,208915598811195),(1264,13208364209366475923529),(1266,196271349284926),(1267,1603418372716699653),(1268,2941285),(1269,16712007833),(1270,3383639),(1271,208919893876828),(1272,210562315862086),(1273,25636626487),(1274,3137917),(1276,186931338715141),(1277,3615976216347537866788),(1278,108203546837467422681391177),(1279,210015244632119),(1280,544986138151632964),(1281,127005875265686),(1282,8523817022),(1283,231452701007907),(1284,9445818463007429755055),(1285,544982289659494420),(1286,103371643980144687702491190),(1287,13135613054937746448420),(1288,71939646596776409353871518),(1289,927840490963058729),(1290,13208377722364716834889),(1292,954862637811957906),(1293,4605253625684767295239061072528333671166427140),(1294,68727597662268),(1295,68727597793372),(1296,196271215050844),(1297,15168397507),(1298,628930063954438724548272832666),(1299,208915598639157),(1300,1540278906819895321),(1301,208915598762076),(1302,1540287703248683081),(1303,1603340847549161545),(1304,13208364209366475661353),(1305,12544200349122673680409),(1306,195728975896679),(1307,1116992771199557683),(1308,140200283398294),(1309,544986138285875268),(1310,208915598762044),(1311,103373340571621238872670229),(1312,195720653922372),(1313,2292105426830165765949484571869188),(1314,1139540462862295221),(1315,11544125605),(1316,3615953696698589962265),(1317,1603343596931948585),(1318,12148047893),(1319,1531274456545771597),(1320,139104396083420),(1321,139104932995304),(1322,544989436686442532),(1324,4612194975768654815305),(1325,1017933376916193443),(1326,140754468692156),(1327,231454446207012),(1328,1040435979809480854),(1329,1612358492768493638),(1330,68312352435422232300568732),(1331,486442641329111076),(1332,210563725279268),(1333,1053968770736341154),(1334,8781690634857772146851),(1335,66527702040612),(1336,1697919189106991177),(1337,1531271707766530077),(1338,8486457137644858278040),(1340,210015244656747),(1341,14094213283),(1342,1531274456680013892),(1343,188026622500946),(1344,25569517678),(1345,17181909205),(1347,128658297348243),(1348,4868357730335917248893802712858708),(1349,3984978655114875707442),(1351,572025879401300023),(1352,62266837902638546922160274),(1353,1724929240522702916),(1354,3449191),(1355,3137895),(1356,136904768676041),(1357,195728975347780),(1358,8523817070),(1359,1603340847884443689),(1360,128658297208979),(1361,4169446102448839639090),(1362,210564866080828),(1363,7969952806079697199240),(1364,66499000698574775524999317),(1365,563012083210747952),(1366,1724940787072729168),(1367,140754200363221),(1368,118209782268057),(1369,4058747620859629420614),(1370,4058747620859629420617),(1371,4685981949314378358857),(1372,1612349146651091017),(1373,9372026982006338330733),(1374,1720475674110582894),(1375,1477227412391010374),(1376,1062978719843696751),(1377,13134644792563941941321),(1378,140200283398310),(1380,23019380846),(1381,1878051627987542084),(1382,103371644043178590817894455),(1383,1657386792527724585),(1384,140200014897318),(1385,1139543212782231701),(1386,2924887),(1387,127006345191599),(1388,15705358435),(1389,14094456499881630875806),(1390,136905372655817),(1391,1531274456948449353),(1392,1153061708514156719),(1393,1053944575775555645),(1394,132507057873052),(1395,139650796044462),(1396,112712626946228),(1397,16980353196),(1398,139103053717676),(1399,128658296758419),(1400,4612194985665668546608),(1401,196819964190758),(1402,981901272838471763),(1403,15168397527),(1404,8634031058344133632084),(1405,1058450378654703779),(1406,210015244607591),(1408,4604577453767412153719896683634726),(1409,210564866211900),(1410,855787295844130979),(1412,9445818464106941358256),(1414,1067481766225600674),(1415,1139539911093215405),(1416,113261375971486),(1418,8781690634858913194150),(1419,1135019818724262044),(1420,4685914392569645031474),(1421,1878054926186668085),(1422,1148549310846885972),(1423,140754200355017),(1424,140754200207513),(1425,1724932538856071223),(1426,140754200436967),(1427,16644915306),(1428,118210252169369),(1429,569483248557709473859642834972),(1430,14351949740946371952644),(1431,12175328524639866028107),(1432,1153060608599883932),(1433,12101424440460393652249),(1434,927845989125308574),(1435,1896069325031907378),(1436,188022327517206),(1437,128657222557782),(1438,1603340846676647972),(1439,136355146301539),(1440,1531270608053674004),(1441,1144031967324389459),(1442,114857324944418279247003774),(1443,117658147291287),(1444,9372026982009962094644),(1445,8855473082259450224692),(1446,14124629654013445671652665942165471236),(1447,4685936913318104653894),(1448,1540292101295194191),(1450,188022327042067),(1451,1035930177400258623),(1452,9150639029325103300719),(1453,196271215050812),(1455,927837191354335272),(1456,208915598368813),(1457,1603350193733214249),(1458,114859537981652103437107245),(1459,98966449619093),(1460,104465886994595),(1461,8781690634857772146863),(1463,12101392913613734617113),(1464,1558295504352813082),(1465,15168397459),(1466,616564567463073759923684302996),(1467,17046683769),(1468,136904701452441),(1469,188022327517254),(1470,188026622500949),(1471,886441239310459122617369034876),(1472,131949918642229),(1473,106663500800151),(1474,1896066026765459524),(1475,886437612311621326649788104756),(1476,13624737989),(1477,1711436585461309485),(1478,940872212773613520461909590020),(1479,1878059875398467634),(1480,1720444884228071486),(1482,120960709206164),(1483,1035941175671111782),(1484,1603343596932210761),(1485,202317723713553),(1486,1697919189308506192),(1487,486442641329258546),(1488,196271349309547),(1489,69826572542020),(1490,118209178296482),(1491,1558296054712672282),(1492,117661368910023),(1493,12544168821175697711129),(1494,1724940786870951977),(1495,120411020501140),(1496,1067457028019355804),(1497,116554071695400),(1498,1715922041670615114),(1499,230284051237417362433620705284),(1500,131949784834088),(1501,1715918192775864340),(1502,139101912670389),(1503,127008827916394),(1504,1148521271623344298),(1505,7896048737294461632661),(1506,4685981961960506744873),(1507,15435874357),(1508,8744810636617775857818),(1509,139646432878629),(1511,209464213651524),(1512,9445818454210262933664),(1513,102266259726501),(1514,954879131627323544),(1515,2089303612203088261587729672962052),(1516,31133455808773400576704534),(1517,117110606307481),(1518,990912328840634522),(1519,209463542431794),(1520,1724175665335251888982071854546948),(1521,75264229494198190269325506),(1522,616566079173800140566827647142),(1523,1080966177230938224),(1524,13135613063733839470612),(1525,1751954682080706564),(1526,15385147558010427162674),(1527,1062978720179380399),(1528,68727597793340),(1529,208915598770235),(1530,1531274456948449300),(1531,66527030820914),(1532,1711436585125978189),(1533,463918595878494258),(1534,990912328840544404),(1535,1711436585125912645),(1537,1144045709810909342),(1538,8707921675162345595042),(1539,1058450378587496602),(1540,1531292598890307604),(1541,1711436583985127484),(1542,1139513522209980564),(1543,115708633899865784369771796588578694283268),(1544,4259929638372363518329334689455885696635027460),(1545,11584825526704914251795),(1546,4612194985665668489257),(1547,126456656355490),(1548,542281515644913593256714158230),(1549,1540278907021344790),(1550,968389381894627481),(1551,139104932954332),(1552,16712081640),(1553,8892393622247847977167),(1554,1720444883825385534),(1555,13577366650333441122352),(1556,1711436583984922653),(1557,1540278907021025305),(1558,140754200436937),(1559,1630365194897940554),(1560,25502392365),(1561,1148557009375183023),(1562,140204713017564),(1563,210015244632095),(1564,8154442768665032343698),(1565,129208120205527),(1566,131405465313438),(1567,851282594758877330),(1568,981897982089142466),(1569,66527634800690),(1570,130305551278274),(1571,963870936712544402),(1572,8043739782374401204373),(1573,23891640325),(1574,927841590474686518),(1575,9445872506752915439797),(1577,1121517267924459716),(1578,3137883),(1579,7870515798429806254981881165643780),(1580,8560329705972787765414),(1581,130305819582628),(1582,112162871140533),(1583,112162736873636),(1584,8855509136350269907053),(1585,954870333856481429),(1586,126456119443606),(1587,1135020367473262716),(1588,1139515171880214698),(1589,837769594638147638),(1590,136351522422825),(1591,1153061708111470767),(1592,8117540287063797440665),(1594,1135011022027194517),(1595,196271215050805),(1596,124808261599429),(1597,990912328102273171),(1598,195720318345284),(1599,113261375897751),(1600,9372081032906099441784),(1601,76776087785532469634416786),(1602,1080966173539803194),(1603,1490997),(1605,4612172461069388365874),(1607,3984960641266256355401),(1608,4058770141606545268804),(1609,4058770141606545367113),(1610,1720477324317548596),(1611,563012083210747945),(1612,69827377856571),(1613,572025879535640668),(1614,572025879535648827),(1615,15680295474736330006576),(1616,1715922041402204228),(1617,27717001278),(1618,8634112153374935605300),(1619,8080592741425252483229),(1620,837768495126519860),(1621,963877533245440151),(1622,1153060608600146101),(1623,131953475846199),(1624,71335294344902343740719266),(1625,8080633286467893411994),(1626,100617462005907),(1627,9335124487216131555484),(1628,127008827916328),(1629,1067456477927940244),(1630,130304276013204),(1631,1135028614817333413),(1633,1067477920552427668),(1634,77380661222659848177696918),(1635,9445872488607349317780),(1636,959366237238042777),(1637,121510733455532),(1638,8781695141206715383966),(1639,1720514712544706622),(1640,990909030104211609),(1641,1607854893543809086),(1643,14362288214),(1644,1860040527677186067),(1645,117659824758870),(1646,990910679572709445),(1647,145655974592827369775372087065332959723524),(1648,139101912670395),(1649,1153061707843092655),(1650,140204713017557),(1651,1153058409912516761),(1653,103366241001625),(1654,140203236188335),(1655,959382180894810260),(1656,11074289821),(1657,7822234727856047562898),(1658,963883581633183830),(1659,103914654646424),(1660,4612194985665668546601),(1661,1076489519061254295),(1662,16040583331),(1663,4169459615447818510372),(1664,1144027566728003710),(1665,115461787773155301506318398),(1667,1040449724778561682),(1668,508967238213476393),(1669,628946084140262229471575736446),(1670,12544767872495180750916),(1671,8634067138824910708890),(1672,9298194960917522522197),(1673,508965587268436018),(1674,102815747006615),(1675,596759038692808011505621967018),(1680,1724948483452756038),(1681,15503868067),(1683,9372026982013317546022),(1684,139650192015486),(1685,138550680387708),(1686,139650191573113),(1687,13135135749249923260484),(1688,138552223965370),(1689,963886880972759098),(1690,1080981572541087827),(1691,886435798775245886824387584052),(1692,131953610621040),(1693,4685954936513042653246),(1694,13135225826743652696132),(1695,8855274894738653503546),(1696,139651869827258),(1697,1062978719843868847),(1699,17047683198),(1700,7600932361161931997330),(1701,76776087785534671073296444),(1702,9372081025201866506308),(1703,900822188578897983),(1704,1135024768069632083),(1705,196271215050811),(1706,1711499815500619836),(1708,120410684645538),(1709,13208377722364716572713),(1710,102266662002749),(1712,14228553812),(1713,7822243745501602414744),(1714,106664910143634),(1716,8634062630824485150882),(1718,113262516879511),(1719,138550545711145),(1720,16912908412),(1721,8855473085557985108026),(1722,16644472952),(1726,9372062988815540830270),(1727,1616862092395864126),(1728,5152326321881675633144492010619050),(1730,1080992568865448047),(1732,14094344340),(1734,15436513382),(1735,1135009369202589759),(1737,17047142526),(1738,8117553796212875280533),(1739,71032361864188688435003575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476097,get4 s2476097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc0f082e31af9 0x31ec24a84210566 0xfd22b1c2b30ac6 0xfd61bd837d076a) (w 0x1c9615f82390539 0x2b023aec1891809 0x1e4414e864d038e 0x1c2c1fa41c78dba)) (q (w 0x6d46c043f58d0a 0x24ca0dacc050eba 0x1424296475d882a 0x1dde07180368a13) (w 0x33e23bcc4750eb9 0x128c34947b7857a 0x1d243c947d5894a 0x24be32888be900f))) (q (q (w 0x24ce46285bf118d 0x269e14a829710b1 0x19441178c9f0f25 0x278e0cb837293bb) (w 0x27de4dd899f0d15 0x4cc1ec86ff0735 0x28f44b583bb03e2 0x1ccc64d83730bde)) (q (w 0x1e3c3a2899f0f22 0x16fc54e45ef8c96 0x12bc337859c8dff 0x285e14a888292d7) (w 0x163c29046ff8dfe 0x29cc31b4a578672 0x1ec0044a77894a 0x291e0fb8a468013)))) (q (q (q (w 0x2a366348a8584ae 0x2a6c0144ac185c6 0x11b42464a9b865a 0x1bfc593448d882a) (w 0x157e257855e8dff 0x2b1e01980310a61 0x26ec2c78bff18f9 0x12b41e84aff933e)) (q (w 0x2c1e2ca83a307a3 0x1482585c1d900b9 0x17245794b13877e 0x145c3bd41ad835a) (w 0x16540148b068ef7 0x267c57f8008964f 0xab408d8b0a96a7 0x193a585cc5d055e))) (q (q (w 0x2644618820b16a6 0x100c425899f12c6 0x21fc3b687730ed6 0x1f943d284cb0c4a) (w 0xa54445887d1042 0x2d4e5de86468417 0x2d7a5aec3d50a59 0x157c1054b5f801a)) (q (w 0x1532105ca170dfe 0x157e1058029091a 0x11b427d813d175d 0x18143038ae51996) (w 0x1bfc105855f0b2e 0x24e4618413d8a9a 0xe443b0420b96c6 0x195c0ef85190a2e))))) (q (q (q (q (w 0x2c2c26884cd09e6 0x157e1fe8b2718ba 0x13ce17d82f909e5 0x19f419983590d6d) (w 0x100c3758247048a 0x171c296460589fe 0x23ec302839f07b2 0x13c34b87030996)) (q (w 0x1e443c784a5152a 0x32643f389a30b1e 0x1204105855f1196 0x222442688110f9e) (w 0x23b42a8892509fe 0x157e09e89110a9a 0x18162e3835b0a59 0xa42a6848d0abd))) (q (q (w 0x261768008891b 0x202a2a6c13d1ae9 0x12342a6455f8a32 0x192c54b8452891b) (w 0x16fc42687cf0bde 0x1234229c9111232 0x123609e8481124a 0x2224144896b1141)) (q (w 0x123609e848d0a9b 0x138c6368c5d0ac5 0x2b942ca88890236 0x114c09e848d0b2e) (w 0x114e09e89250902 0x249424685731931 0x114e09e84531196 0x4f6229813d0a99)))) (q (q (q (w 0x2c1a229cbbd0c85 0xa3444a448d87f6 0x158e653805c8a9b 0x3da32bc3a30675) (w 0x64442b40f78baa 0x308c07b800e8d6f 0xa3444e40f78a32 0x1654014848c8dff)) (q (w 0x1d861288430891b 0xf761ee83d7157d 0xdf2405c4150881 0x21403f883906ae) (w 0x192c2f78d2080ff 0x1ed441888d90b7e 0x17be00980ca86fb 0x2ff242bc4031155))) (q (q (w 0x254c56981391a1e 0x12d44dc80690c7e 0x254e3868a329273 0xaba4b5c2390ebd) (w 0xa5c43949b98436 0x2c1e2ca865695a7 0x2c2e5968cd90ce9 0x32f40144b278d26)) (q (w 0x2e4e23a8c7096db 0x23f209ec13d1a8d 0x23ba5e6c8f91316 0x29ba5ffc8eb1316) (w 0x4f42a44c01844e 0x308e146889e827b 0x12a602787290951 0x3143bc8b6d1995)))))) (q (q (q (q (q (w 0x332a394c4151726 0x3042cc4779997a 0x30025b6c64704b2 0x8e40e34c018ae6) (w 0x191a0e3c2e90572 0xe8c6704c518b32 0x12e4670864098db 0x12ec15886428973)) (q (w 0x36545fe44bb8b32 0xb3c5de83cd078a 0x12d420a86430c7e 0x248c411825697fb) (w 0x10843bd4823923a 0x145c1d381708ef7 0x31ce181865c82e3 0x34cc51645dd8bba))) (q (q (w 0x322646288c1117a 0x18ca09ec4cf0279 0x26cc45a4c8d990a 0xaf464249b39a6a) (w 0x267c64fc6330c6e 0x57c0804ca78eda 0x7e416f415582aa 0x39413641f9929e)) (q (w 0x189259acb35197b 0x1d42f84ca7994e 0x13fc44d4cc180ee 0xeee1dd8b129997) (w 0x2c4e47a85ad11f1 0x335645a827d110d 0x3366464873510f1 0x33a611485b91555)))) (q (q (q (w 0x2a8a59bcb3711f5 0xd5c5514cf98472 0x4c609884a89547 0x12a6455827d10f9) (w 0x341643c827d114d 0x343e445827d1171 0x346647485bf11e1 0x346e46c85bf11c1)) (q (w 0x1f7a652cca51149 0x1e4c3268d03066e 0x278439d89631376 0x4c42184d0395b2) (w 0x347619b8d2e8263 0x347e442827d1165 0x23c468c857b1939 0x348647788bf11d2))) (q (q (w 0x4c64c9813114f9 0x9aa3d1c3370f45 0x1fac61281a705c6 0x30964fb873b0f1e) (w 0x188463285170cb1 0x21fa692c7c91b12 0x60c01c4bb39766 0x273a6a2cc471a5f)) (q (w 0x96412b80ab0322 0x1cbc4bc49cf866e 0x10846a28a749a8f 0x18b4692847d0846) (w 0x19c44b987ae9a8b 0x21fc13e88ac9aaf 0x359e13e88789abf 0x21fe43f8289112d))))) (q (q (q (q (w 0x35ae43d82891125 0x35de43c82891121 0x54e062847702a5 0x22d2526c1911499) (w 0x354c5614d7984fa 0x35ee11f88a89aa7 0x9ac0af8d430615 0x248a0dac1b504de)) (q (w 0x25241f94d7d9932 0x295c1238acf0666 0x1ccc368875b12ca 0x2fcc2db87830f0a) (w 0x1f5c40c88f10f6e 0x15cc6be898b111a 0x10846418173036a 0x349430f84010846))) (q (q (w 0x34fc467417389fe 0x25263db887c836b 0x259639a87391461 0x262c4788d5311c1) (w 0x11e43164d538b0a 0x16242c381309afb 0xcdc55c8c910e76 0xcdc47041318806)) (q (w 0x19643cc4d8191e2 0x361e0688c649b07 0x1054255846f0881 0x16846c8c0291b17) (w 0x36142d6891c9b33 0x177e03b85de9b37 0x367649085b51251 0x248446f88fd0262)))) (q (q (q (w 0x236a098c7d310a2 0x367e47c88eb191e 0x1484475833711b5 0x368e144889e9b43) (w 0x2be44a44da5910e 0x226c60a88829293 0x167c4a8859c95f3 0x13fc59149518cd6)) (q (w 0x2ecc43b85b50ca2 0xedc4bb4bb3911a 0x369e48e85750e6a 0x30a036c57500d9) (w 0x15d439a40c3845e 0x36ae3368d7c9b53 0x31926d6c1ff04ad 0x1cd443a4daf81d2))) (q (q (w 0x367e6cf890e9b63 0x36ce30d896104b1 0x32a6dac46b0c5d 0x28626dbc09f026e) (w 0x108c2108c471a5e 0x2c6e58d878e9433 0x34be2018c478fce 0xa7a6dcc3370ffd)) (q (w 0x22d25dbcb65176e 0x18ba6ddc86d04fe 0x2ffc4784dbd88f2 0x36740d189ca9b7f) (w 0x15ba0d1c9291242 0x16924e9c9d317a6 0x9fc45d4bd3878a 0x9fc4554dc190e6))))))) (q (q (q (q (q (q (w 0x2b344584dc390c6 0x37164d9878e959b 0xba432886e10fdd 0x16e40d8852e8dc3) (w 0x14610080508363 0x29218ec31d1881 0xec41cd40a588ae 0x115e30f84f48737)) (q (w 0xc1a27ac4b51015 0x14643fb43078536 0x1fde20a8cb28a5f 0x29b2230c44b08c1) (w 0x14ac6cd480b8a2a 0x170628385c094db 0x89260cc4211831 0x142c0d8422580b6))) (q (q (w 0x310602d8cc68363 0x2d3a3f1c0110fc5 0x11bc11a4b4f86b6 0x9c63248270846b) (w 0x1dc25c6c0851719 0x7403347719896 0x167c575859c80cf 0x17dc536459d8cde)) (q (w 0x29b60098dae8b3f 0x8d250cc41b1431 0x16bc4ee42358cda 0x315e5c58c5693bb) (w 0x25da033c40500cd 0x10ba659c5890332 0xb9c3f74cc7816a 0x1b3e3a486ce8fdf)))) (q (q (q (w 0xa2c6cdc28910b1 0x23f469789289b5f 0x37262d688e89b8f 0x21723b3c00f0ecd) (w 0x3c3954dcb8516 0x1d9a6e6c00d0022 0x30fa3b3c00d0022 0x2eda577c49515de)) (q (w 0xefc3c7899f0db6 0x268c1748c990fce 0x1ee447888ef0572 0x23821dfc239106a) (w 0xff45044bb78fce 0x248a504c6710a8e 0x28246238c3f8b0a 0x2fcc56d8573176e))) (q (q (w 0x1b4c3be878f03de 0x371c30e875f0dd6 0x21ca56dc4030472 0x5dc33e4bb78516) (w 0x2d9414e82530d2e 0x1b6c20484070856 0x1e3c36b86d1133e 0x128c25287e70f22)) (q (w 0x23f44d182e90572 0x20e447f87bd0ffa 0x8e424083bf15b6 0x94e26784cd09a2) (w 0x2f4215cc28910f9 0x25cc6d7440788f2 0x26d2129c2530cda 0x10ae23c84098ce2))))) (q (q (q (q (w 0xc6236bc8cd1a7e 0x1c0c33c839f065e 0x2bf41778685127a 0x264c3c880530c9e) (w 0x1c6438d823b047a 0xd5c0f785c5169e 0x1fc446686d7117a 0xcbe102882d0f62)) (q (w 0x32cc3028c371699 0x1ccc54a89910a42 0x16d42fd87590eaa 0x101c27d88c907da) (w 0x20b43d887f108f2 0xe7e2b9866d119e 0x22fc2c989331925 0x27f446443ed8ae6))) (q (q (w 0x7bc38e896307da 0x49c09f839f117a 0x18fc321820105b2 0x120419784af0cda) (w 0x81446788bf0496 0x94c4608d330e02 0x94e26784cd09a2 0x23d44628d2f1229)) (q (w 0x94e267825311ce 0x602197c98903dd 0x2d94392869b0d9a 0x12943c7899f0db6) (w 0x268c64c864f0946 0x2454489820516ae 0x13fc3e18841172e 0x13342688481077e)))) (q (q (q (w 0x2b620c0c619099e 0x2e0448a439f80d2 0x12bc336839f09fe 0x23120c0c4cf0302) (w 0x606129818109fe 0x267c37589ef1b65 0x1c8a129c7191326 0x1e621cfc9231b8a)) (q (w 0x2c8c01343bf8156 0x1f02013c8c51162 0x9b45b48d831ab2 0x164e11f8b1887db) (w 0x1e44449871b03dd 0x15cc44f8c951412 0x2d2a2e2cc991316 0x1a64528ca500d2))) (q (q (w 0x101c36bcdb1113d 0x324c3c988930eb6 0x17409f80690caa 0x29742b98ae90402) (w 0x228c257866d0c7e 0x1334393889b0b8a 0x2294174889509a2 0x12a2034c897099e)) (q (w 0x34845ff86711a8a 0x21f2203c4cf11e2 0x23ac2b985b5178a 0x2544257866d0c7e) (w 0x101e26788f1080e 0x7bc2b98a091151 0x313445c871b1932 0x100c32785930f22)))))) (q (q (q (q (q (w 0x24722e2c3071b26 0x1c9649488e10f46 0xbdc14c8d4706f9 0x351453a81910e4a) (w 0x171431589730a8e 0x133426884810ce2 0x18d214cc407099e 0xaf42c2823f17be)) (q (w 0x22e217bc9291176 0xe7c17b85931316 0xdd40b98d4a85ef 0x24a449182bd1aa6) (w 0x2df41374173899e 0xaf46aa83ed043e 0x267c3c8871b0fc6 0xfca1bec7e70f1e))) (q (q (w 0x8bc39a86010b0e 0xd6433c888b0e0e 0x24846ce81a306b6 0x9141be87d3102a) (w 0x1b443ad81ef048e 0x1f9c3c887930e36 0x134414c82f702e6 0x101c20184cf099a)) (q (w 0x35146af417389fe 0x2f342bd867111ee 0x5cc47f88fd1932 0x36ac6854173899e) (w 0x26cc5e28bb28347 0xa6618386550f1e 0x13444b98a1915dd 0x190c5de8967195a)))) (q (q (q (w 0xa6417bc66d095e 0x15cc56c81a31b0a 0x12bc336863f195a 0x1a4267817312a2) (w 0x23c5f5802682e7 0x3dc0b880711a8a 0x1a4c487890d0ce2 0x15cc2c2857b0b22)) (q (w 0x326424b84a3094a 0x21043e188051346 0x100c26884cd172e 0x239c267891511ea) (w 0x22c456c8592804f 0x12bc33682f7195a 0x245420180271226 0x133c0b988e711ea))) (q (q (w 0x24327402780d2 0x267c3c88c3100d3 0x1c6438d84a30e7e 0x10ac45e81ef12aa) (w 0x23043f888cd036a 0x13fc467882d0f62 0x259443c40f7918a 0x232445385730b6a)) (q (w 0x12bc33682f70c7e 0x231427f80f712a2 0x224426788cf117e 0x75c45c4027804e) (w 0x23441758d0281ef 0x238c47388ab1a32 0x68e23f840882e7 0x157a0ebc5171445))))) (q (q (q (q (w 0x192c17182998b56 0x12e431f42f78c9e 0xdf611485fc86b7 0x2a7a1cfca8716e5) (w 0x46c15a43ed8d62 0x12e61ac8508880f 0x1cd2284c20903c9 0x2aec2cf8d5b0e72)) (q (w 0x248c48e88bb111a 0xe8c62e45939252 0x1ac60c289288b8b 0x345a392cdbf11cd) (w 0x256239cc5d503be 0x2c1c62e47a38806 0x174c007811f0566 0x14640f087391a2e))) (q (q (w 0x23a4036887c8f83 0x164e2c989149267 0x1e3a4a8c2430cf9 0x13fc4e7495993ee) (w 0x26d64df826e9367 0xb821adc4bb06b5 0x2a9439142e18402 0xbe417d87e28977)) (q (w 0x1b9457e827a93df 0x21da4fec6e5070e 0x223c45988b51a12 0x9d413e88749413) (w 0x243404588849447 0x243c6d4888294bb 0x36145118a089577 0x298e6bf8a629413)))) (q (q (q (w 0x369c452819114e9 0x223448e859f1a12 0x23aa56dc9151246 0x2aec4864135826a) (w 0x298e1758a6295d3 0x228c4908d091115 0x26fc1364aef9236 0xe1c3274b0784de)) (q (w 0x1faa0c6c18d1633 0x237c48d897913d2 0x21ec04588a88fd7 0x15b24f4c8d71a36) (w 0x26e415945c58b8a 0x39c4da8b289373 0x202442286a0936b 0x34644734b238f8e))) (q (q (w 0x16402b85a8969b 0x229411988a296af 0x2a1c67942339136 0x244a543c7990c42) (w 0x3dc45841318262 0x36144ff40f79176 0x6ac01b8a9093ff 0xdc34e8d64806f)) (q (w 0x298e1ab8a62806f 0x1c843b48d3b0e9d 0x2e1a390c72d0e56 0x152c4f5472b9282) (w 0xc6e18d83868e5b 0x237c48d8a631171 0x1da647e89131252 0x298e434898b10d9)))))))) (q (q (q (q (q (q (q (w 0x22b2548cbcd11e9 0x124401b485790ae 0x13343108b7303ae 0x1a74390403789a2) (w 0x108c0528c1905c6 0x267c39547218842 0x17b43c8878f152a 0x24340f788d88e57)) (q (w 0x19b41ad4b6591d2 0x146463d8c8296fb 0x2df44f780370eca 0x9b201bc4cd03ae) (w 0x13343908495054e 0xf1463d87bf09a2 0x190c31f897319c2 0x2d92390c0370cda))) (q (q (w 0x1ccc38d899f0d16 0x1cae39587910f1e 0x3cc54881310bda 0xdc68587210e4a) (w 0x2b5456140378902 0x2d0c4708923145a 0x298a390c91511fe 0x1e4438d8a290e5a)) (q (w 0x2a4420180f70e46 0x120439281310e42 0x2182391c03716fa 0xe0c5cc88a904f2) (w 0x1ccc54a8b870522 0x1e444fe42919512 0x190c16789730522 0x1c8c68580370cda)))) (q (q (q (w 0x2a4439589fc8523 0x342c14880f30ed2 0x82201bc0370e46 0xadc4dc429193de) (w 0x4c439082910976 0x12bc27187e30e4a 0x120401b8497091e 0x2d9201bc4d1099a)) (q (w 0x15dc2eb41318e36 0x9e0c080268523 0x29460c4037806e 0x313413e8b5e814b) (w 0x184c27886288303 0x123e5098b5e8707 0x23bc4898c9311bd 0x1e4403445d791fa))) (q (q (w 0x128c38c871b133e 0x13fc4aa81ef0e7e 0x82c00d802b006a 0x37343b38b971a02) (w 0x319c5af800f19ea 0x13342688493001a 0xae33889728037 0x1eba01ac57b04f5)) (q (w 0x61c543406988fa 0x351450c8a750c42 0x7fc62f418792e6 0xdc40d801a83df) (w 0x9ee08d82e08037 0x124e2af877b00e1 0x1c40d285191259 0x1d403c877b0b2e))))) (q (q (q (q (w 0x1c8e643888e8e43 0x1c8a395c7331a39 0x2d1c15a47679446 0x1dee4b982730ed3) (w 0xab2203c40715c9 0x84420385a705c2 0x124a108c6130c16 0x123411882b50242)) (q (w 0x9ec308423183be 0x86410982ad056a 0x29455087bf04e6 0x1e440d867112e6) (w 0x1cac3c840a580ea 0x34a44f48173031a 0x84411880a51a56 0xdbc01b881b0ce2))) (q (q (w 0x18b2052c01b00f2 0x13c401b82118ce2 0x2c0c32740a5814a 0xe0e338838284f7) (w 0xd2e246834b0e41 0xd2c4f48d1d02e5 0x15cc31a82b70722 0xd2e694807906de)) (q (w 0x267c1a5808d0c59 0x193c3c8878f0e66 0x86c6958d290706 0xb8c17c8215043e) (w 0xdc40d8671014a 0xd4649408d8036 0x1e4432686a7070e 0x34a44f481730e56)))) (q (q (q (w 0x88c110877b1a56 0x2342d585d5043a 0x6c01b881b0ce2 0x23654282ac806b) (w 0x24a446f851b04c9 0x29647e88ef1226 0x6343ff81310f21 0x27a40b983370d4e)) (q (w 0x23846dc891c8263 0x296052813111e2 0xadc610823115b2 0x4c603c836f011a) (w 0x2c2430681ef0ac5 0x31741c880708463 0x1ce43e0848d0a2e 0x24a428d85d68697))) (q (q (w 0x13843c8818c86df 0x364c4f48173066e 0xd2c4cb857306de 0x4c410d82150462) (w 0x6c01a8671030e 0x1faa0c6c0371036 0x24a445c888b035e 0x6be56c88ef1226)) (q (w 0x25e41b7cca30e5d 0x364c56c89e902e6 0x158c1018191035e 0x6341fd860718ba) (w 0x85410d82310696 0x6c40d813105c6 0xdc3388035030e 0xab415b80a48263)))))) (q (q (q (q (q (w 0x175410e822315b2 0x6c01a81870262 0x6e01b881b0ce2 0xd626684d1091d) (w 0x76c1548d690929 0x6e00d8026806f 0xde27183ab006d 0x9ac26884cd1621)) (q (w 0x4c626687e2814b 0x2bbc5808af9121d 0x3cc6a58d8502e7 0xab40eb8621056e) (w 0x8640718c831ab2 0x9ac1368b69034e 0x55a0c3c9730cda 0x190c1698ce107f2))) (q (q (w 0x63623c866d095e 0x75c15a81211a91 0x6be03a807903be 0x18840d3821902e5) (w 0x1d403c8c1904e6 0x3ba0b9c1af01e6 0x2b6c6c28173073e 0x1d40c3818d035e)) (q (w 0x34a2052c01b014a 0x294336835b1412 0x9ec162889a82e7 0xc6c69c85851316) (w 0x2940b98d290d62 0x228c1f6888a814b 0x1b5a0b9c9131242 0x267c3ad8635058a)))) (q (q (q (w 0x61e326878f0f26 0x5ce0798d8502e6 0xbec4b9866d0261 0x4c2101c0a505f2) (w 0xbec17c8203031a 0x32ba098c0a50036 0x9d45a5418d8b0a 0x34a4171818d030e)) (q (w 0x4c45be80f71a56 0x27446ac4187814a 0xf140d284950c3e 0xd41688ce1054e) (w 0x19b425786430c7e 0xd40b98d28806b 0x2941718131030e 0x29618d827a806b))) (q (q (w 0x4c66a184d10619 0xcf41d085a107a1 0x13343f18d49035e 0xfe40a7834701c6) (w 0x9b40468c5d0596 0x5ce00d8dab04d6 0x2484445806d1235 0x27dc3ab41879252)) (q (w 0x27ba0d2c735031b 0x36ac2688173099a 0x356a0b9c0350036 0x22e448d89ff152e) (w 0x244c49489211116 0x195c0b88c82835f 0x1d3a101c3a318f6 0x25942d5855f03ae))))) (q (q (q (q (w 0x2454491888d09fe 0x31ec1018573014a 0x12b435880f70746 0x26444ff8592814b) (w 0x1ac40528d550efa 0xadc1678c5d01ee 0x2960b98035011a 0x300c10d85c51371)) (q (w 0x48426684d10fc6 0x4c428c85171906 0x320c28b85708263 0x300c186896f0436) (w 0x12b41d184d118f6 0x80c0f785a88407 0x190a098cb7d0262 0x7be33684af059e))) (q (q (w 0x80e4c5808b110d 0x1e4c52e875b1576 0x164c07b8d850dca 0xb8c09881ef035e) (w 0x102401a8173014a 0x132c013801b08f2 0x9e63f8b068037 0x14da00dc4cf0035)) (q (w 0x14da01ac3e507c2 0x9aa052c53b187a 0x6241c041318372 0x33320b9c53f050a) (w 0x14e40db81890702 0x6de2d788e8835f 0x23620f7cbb71149 0xec29d4215967a)))) (q (q (q (w 0x201c32640398072 0x15d4280803b8ab2 0x88c2f942318b5e 0x26fc4b485388553) (w 0x754159431b814a 0xf941f0880a867b 0xd6e02c8b168697 0x2321c0c2891119)) (q (w 0x8bc3938aab056e 0x1c7c6ac8585182a 0x236210842300de 0x161404682e300d5) (w 0x1d8c3a7871f0b56 0x61a046c7a10032 0x16bc46c439185d6 0x2e64449439f91b6))) (q (q (w 0xe8644f8895113a 0xe4649483911171 0x15aa10ac3730429 0x30821d5c1d90b2e) (w 0x1cd444643d18a82 0x6dc47543e19246 0x21b41478886836f 0x12440dc8a2487db)) (q (w 0x188403c80771286 0x18a21a4c01b0692 0x14e21fdc4eb09de 0x2382203c219043a) (w 0x23c4491891d1732 0x1ccc4c882710813 0x14e2138c7830efa 0xad2109c2170426))))))) (q (q (q (q (q (q (w 0x9c431a42178a12 0x23400d42718722 0x188421184210692 0x15141b687fa811b) (w 0x76c15a831b0446 0x17cc5f2448d801e 0x58c15a81ab0312 0x1244046848d00ea)) (q (w 0x6c31084210836 0x2df421e408d8692 0x2345b986210842 0x2f8c0b9408d8036) (w 0x58c0d585f3035e 0x2bdc248848d00ea 0x2dcc04680171a46 0x14da046c01b0692))) (q (q (w 0xe0a0b9c3e707d6 0x5cc00885db0426 0x101c4eb40118a82 0xc6c0088039001a) (w 0x234268854102e6 0x134400740118036 0x15040b9801107fe 0x192a008c01b011a)) (q (w 0x1d410b4039954a 0x8744eb8070811b 0x8644eb417389be 0x5cc666853d00e2) (w 0x26fc154853c82e7 0x13346de836d02e6 0x144428a85130996 0x1d3a0b9c01b0022)))) (q (q (q (w 0x2efc65c80190186 0x31ea061c5150a26 0x12bc67081af92ce 0x3cc13842138cda) (w 0x4428882b70426 0x48400689b90036 0x5cc2a280110186 0xda138c4cd0036)) (q (w 0xbe41ad89d70412 0x4840068cb50426 0x30c090800d1372 0x144428984cd04e2) (w 0x6c00881730a6a 0x341e8801a801b 0x47c0b1808c801b 0x4428a8511001a))) (q (q (w 0xedc5cc400d8036 0xde267800c8023 0x15c2046c2ff19c5 0x33cc3cc40c38bc6) (w 0x84e1b680a482e7 0x190c00380c9088d 0x32620a84b517fa 0xa2003c00709e9)) (q (w 0xbd42b8427185ea 0xaa65c4856d1712 0x11dc3ae80290c5d 0x105463880c50ef2) (w 0x144c310402988ee 0xb2c0fb82b285eb 0x15ec49241f7819a 0x2e74312431b9232))))) (q (q (q (q (w 0xc245d843498aea 0x226c15f89128707 0x76c37182ac876f 0x207c312400f801e) (w 0xfe01f838e83b7 0xe3e5a98bbd1975 0x244a1dbc3b71189 0x14465d43e79392)) (q (w 0x10f65dc888a87ff 0x239a246c3030d7d 0x238c47588d1142a 0xc861908040891f) (w 0xe0e32183830c7d 0x22aa248c02f01bd 0x2e6445e44938502 0x138619b88dc89bf))) (q (q (w 0x3032271c3371415 0x295450581910156 0x13c646d8501066e 0x1ff227ac1cf0ab9) (w 0x1426019802f1836 0x146e11685790bf9 0x315a29cc5150f31 0xdb229ecb8b0faa)) (q (w 0x252447743238646 0x15e653886248ac7 0x221a2c9cb8d159d 0x162c5fc4597852a) (w 0x217c13c88908b17 0x52409486ba84f3 0x96c0a081f88253 0x158c475414984ae)))) (q (q (q (w 0x21ec3998b9883f3 0x2fcc3db8783110a 0x169e27088ec8ac7 0xfcc0cd86c30e15) (w 0x175e1e985588b8b 0x2ef22f9c5af185d 0x190431f84c38986 0x101448546078cda)) (q (w 0x11dc66481028c17 0x4bc4a540c7818e 0xf2427d460d812a 0x2a4447f46118c7e) (w 0x101420188f28c27 0x18944c789c68c53 0x23c45a184308caf 0x37c000835e8d63))) (q (q (w 0x1bcc2018b39089a 0x293421840018d0a 0xd7e53f826c81bf 0x18f45de83430891) (w 0x1df235dcbdb018a 0xb4457546918d22 0x19b435fc6410c7e 0x7b40e181d28d87)) (q (w 0x70e4bb85fd106e 0x7b61a88355127d 0xd56321859b15d5 0x3c22cdc66d12e5) (w 0x125c62940f18b0e 0x82463a82ae8daf 0x5ac06080fa8dc7 0x18a457a416b81ca)))))) (q (q (q (q (q (w 0x1c7e17588ae8dcb 0x3532390c3371a19 0xcdc46f47278936 0x24242bd89028e57) (w 0xb9418381c08e73 0x1b9431488e28383 0xab40ad8c0285cb 0x31ac45c43078566)) (q (w 0x2d0c26782e48c53 0x1e6404e81728dcb 0x1d3e20b8620813b 0x9b43aec1830139) (w 0x1de656587188ec7 0x1f623bdc0371215 0x2eba3d0c77d1322 0x2545f647c188de))) (q (q (w 0x93c5f586ea8fab 0x1a0c35687d5016e 0x7cc09783bd0d26 0x10146058633085a) (w 0x192a097c99f1326 0x292033c33300ce 0x25c2052c45902c2 0x76465b41618796)) (q (w 0x12fc22141f380ae 0x9e0138180849f 0x205a0c0c671155d 0xac41aa43bd9592) (w 0x113418b839c86ab 0x1afa096c40b025a 0x130c320435586aa 0xfd235fc663186a)))) (q (q (q (w 0x160431947d5807a 0x15d446c47d98946 0x218413f88a88fd7 0x1ffe5cc88b28ff7) (w 0xc961f483250a75 0x4944dc830d055d 0x50e0a18258900f 0xf3c61c81fb00ba)) (q (w 0x207e16786410c86 0x1745e4809f1881 0xf3c00981431662 0x50e16786410c86) (w 0x133c41bc4b50019 0xb3c3218143103e 0xcdc43041438cda 0x24b603c830c903f))) (q (q (w 0x22024a1cdc911d5 0x131459849498512 0xc14013494b8c86 0x259e26c802692cb) (w 0x25a6325820d0c9d 0x193a4b8c6e70ef9 0x262440b498f93e2 0x101464549978c9e)) (q (w 0x314238824e93a3 0x6f60c181bc849f 0x275e460823f1159 0x9a3f9c3630fe5) (w 0x242a2edc5db0bb2 0x11f44be49e98936 0x27c6319892893df 0x1bc0398071004d))))) (q (q (q (q (w 0x1c6205898e80df 0x1692039c5af123d 0x108403745a59b5a 0x178c013498f8846) (w 0x16bc43549fd8bc2 0x29422d4a0990e6 0x296289836909a6 0x303a505c1e10565)) (q (w 0x10b402980b1015a 0x9aa509c4051812 0x319403a815f037e 0x1544e68c089433) (w 0x1e640ce82de939b 0x6fa511c25b04b2 0x1bc28b85a30432 0x16ac135826d01c6))) (q (q (w 0x193c32582f705c6 0x1ba512c6710bda 0x139c01340bd817a 0xc0417f80269453) (w 0x29c6184864094c7 0xc3253fc5b50c95 0x2a1615982ad02b6 0x236c46f898b11ad)) (q (w 0x2a865268432950f 0x130e65684c31295 0x9360be824d03a5 0x70e65985890385) (w 0x70c5f0824d0a49 0x5f427f8499093a 0x11dc06280fe849b 0x2abe17c8c06954b)))) (q (q (q (w 0x107e20f841d00dd 0x27c09b84dd0249 0xab4159815b004e 0x137612b8259148e) (w 0x27c09b84cb100d 0xab417c82ff00ea 0xea2403c9b903be 0xf162b58571078a)) (q (w 0x2aee30f841d0836 0x962403c80704b1 0x201c26e4ac39b6e 0x201e2f08b1489bb) (w 0x187c2b583e50add 0x174c0b180269593 0x1dc4964acb8baa 0x23e406b8996925b))) (q (q (w 0x2b3a45ac86d116a 0x17dc1f0888d07ae 0x16dc5ae85fa87af 0x2b6e5da863295ab) (w 0x174e2e985d5004d 0xfa600b851507d1 0x9a2eac6d50dbd 0xca465844db89b6)) (q (w 0x177426d46df802e 0x199c4de4af589b2 0x136e26c84da95f3 0x23c42da859d11d5) (w 0x252c02886069603 0xb5c5384b03995a 0x2c262d5894e94e3 0xa8e15185d50911))))))))) (q (q (q (q (q (q (q (q (w 0x236c46c8d4f1721 0x21e441388848bab 0x207c4314827910e 0x1bac0be8530903f) (w 0x262c441450b8a16 0x2c462bd88848a63 0x33fa52fca5f0eb1 0x362c0064b158a02)) (q (w 0x64c0e74b178c92 0x24f43648b15032a 0x1d144b68c2f072e 0x20942ba87350eae) (w 0x1b417682ef0fd2 0xcb43ee4b159a12 0x224458a8899162e 0x2c5614a8d091142))) (q (q (w 0x2292305c60b11e1 0x22fa58bc8cf0472 0x2d0e46288bd0ea2 0x229a5a3c1630cb9) (w 0x30cc26d427984f2 0x2a6054806e9697 0x21d25aec2e91185 0x25925afc8790472)) (q (w 0x177626c8b4b0bba 0x22cc442828310d5 0x101444a4b4b8a02 0xa0c4574b659132) (w 0x223e6e5888e96e7 0x216a3d9c2830f65 0x1ece44787b304ea 0x150433589390035)))) (q (q (q (w 0x19ac4b9488f94a6 0x252444c49398f66 0x23fc205890a9293 0x11bc335862c96fb) (w 0x218c2028866970f 0x2204202887c9717 0x240420288e6971b 0x2e2c1478b8c972f)) (q (w 0x2e1c33582e51356 0x29ec0b94b8b911e 0x2e2c5b28a7514da 0xb94200866b1356) (w 0x294c2a0888f170e 0x5cc5c384a882e7 0x29ee13e88ae94db 0x2e340b98a6d080a))) (q (q (w 0x2d7a0b9c88f170e 0x271c1bd8979038a 0xd5c19b84ff17f6 0x258c37d87191376) (w 0x21fc6c68a2d0e3a 0x206c529854102e6 0xa24149885a838b 0x21fe33581c51356)) (q (w 0x1c343af881b16bd 0x21d442c80b30862 0x26ac19b84ff10fe 0x21fe0b9866b038a) (w 0x223e441828f10d1 0x294c2a0887f1136 0x167433581c51356 0x21fe2ce8d6a838b))))) (q (q (q (q (w 0x7165298547038a 0x21fe529854710fd 0x216249cc59d1271 0xa2444c4a6d9756) (w 0x2bd45808ab496bf 0x239c27f8d6111c6 0x294c2a0866b170e 0x21fc49c81c502e6)) (q (w 0x716149885e82e7 0x5ce33589bd02e5 0xc8c0614235846a 0x19ae288821b16d6) (w 0x9a43fc39719bd 0x222a2f2c5e50bce 0x21d249cc8a3051e 0x216a529c28b0526))) (q (q (w 0x21d255aca531b36 0x2c0644f8ca9192e 0x2d9644e806d113d 0x121a49cc93910e1) (w 0x24b455d497192e2 0xb4c05181249577 0x331410e8bc1056a 0x19741f58cc10be2)) (q (w 0x6bc06440a385fa 0x1c321847719c2 0x3262678837006e 0x19b43a541af8cda) (w 0x95416c41af835e 0x84a0a0c14103fa 0x18ec58f84d1099a 0x145457b8017183e)))) (q (q (q (w 0x29a2109c1af0036 0x16ac0c886551696 0xa140e08dc108ae 0x13441b68b07004e) (w 0x15143038573099a 0x2bdc3df80170426 0x133c0068d230a2a 0x32c12c81af0036)) (q (w 0x108417a40cb835e 0x6bc00d80cb00de 0x1641848b528197 0x32e0b980cb0427) (w 0xa16289851500dd 0x34065866d0705 0x32e0b981af099e 0x8045e98d951b11))) (q (q (w 0xe0c211863f0c86 0x6bc26780cb001a 0x1b443d40cb82e6 0x32e33680ca835f) (w 0x22ec11f8d811a25 0x247449188cf0dca 0x12bc2cd80ca8403 0x24a43228a3c8197)) (q (w 0x2d6c29442d9923a 0xdb6237862e85eb 0x2982210c5451531 0x26d2211cd0708b2) (w 0x11ac49a836b02c6 0x115c3cf842288af 0x107a211c46b126a 0x108e07384231406)))))) (q (q (q (q (q (w 0x2a9a22bc8871af2 0x11ac22ccc7109f2 0x8dc0cb8a6688d7 0x17c61448886846f) (w 0x205a16bc2d704b1 0x5bc511464581a2 0x2ac4828103001a 0xcdc53e84310936)) (q (w 0x115c47c88eb1a6a 0x19b449088db12ea 0x2de423e802312e6 0xbd2081c5f1113e) (w 0x16ac1968b8918c2 0x6441de8449056e 0x96c06884f917b6 0x2a945538905050a))) (q (q (w 0x40c01480c50f36 0x11f433689210046 0x23e42f8889f16f2 0x25cc4ba892308ae) (w 0x241432280fe8207 0x2de401480c50046 0x1c344f6845711f2 0x5be23e8da50206)) (q (w 0x23243e68511038d 0x15cc6058905001a 0x248c44f8941058a 0x71e475878312ea) (w 0x1c344c887e71191 0x193c17783da850b 0x34482868b0936 0x23ac69a81c7050a)))) (q (q (q (w 0x2034336892102de 0x248c22b852b1092 0x1c344c8897312ea 0x1c443c1871312b6) (w 0x1324598400d8206 0x2bb431f41038c86 0x40e08182d10562 0x15ac2fa869d16d1)) (q (w 0x1bc31081e11592 0x38c632416f8f56 0x19b441f40e38026 0xe2406341c79242) (w 0x23ac0628a230892 0x18bc4d184970936 0x11fc4648b81113e 0x6a142c1c70c62))) (q (q (w 0xa1448282d18e52 0x227c23f800d0c5e 0x248a142c8c91702 0x1a72142c28512ea) (w 0x39c5948c6509a6 0x31400d8a5a88af 0x31940c1818b04b6 0x28d40c7418b84de)) (q (w 0x245c3d581e102de 0x1e443c7873313ee 0x2bca0b7c017121e 0x5bc0d382690532) (w 0x245c3c88a95121e 0x1f8a0b7c78f13ee 0x4941c68aaf07ee 0x6406080f9063e))))) (q (q (q (q (w 0xd34692816f0f32 0x1c6c4fb8455122e 0x248c51287910f1e 0x39406880e312ea) (w 0x2414205862d0316 0x23e423f862f05a2 0x71c318828508ae 0x33544438da3001a)) (q (w 0xd0462285688033 0x11dc31740e39712 0x64006872c81f3 0x104c23589aa8033) (w 0x1720a9c02302a6 0xcbc327416f818e 0x18cc21485208317 0x2dc41ce418f8c2e))) (q (q (w 0x100c42541c78916 0xa1645a890484d3 0x21ca14ccd1111cd 0xa1449142d18526) (w 0x1e9c3e2806e850b 0x19742f384da865f 0xbfc4b3438d8cce 0xc144b342ff8602)) (q (w 0x35c430430598de 0x2b34506844f145a 0x2ac06880fe81af 0xfde00c886c81ff) (w 0x10a632587e71ae5 0x101424c83351401 0x220424d887c866b 0x22fc4a181f888af)))) (q (q (q (w 0x4c07741f991ce 0x4e009812481df 0x1ba00ac0150249 0x27c037408f811e) (w 0x49620c806e813f 0x1ba050c0a100dd 0x48403740a7814e 0x2e605c806e8243)) (q (w 0x1ba074c0e900dd 0x464037411d823a 0x1be05f806e8233 0x29205fc4170249) (w 0x7430640a5883a 0x106627f8ad4824b 0x28a06bc44b01ad 0x192425d40a3899e))) (q (q (w 0x13602681c2883b 0x6e40e1c0bf0c41 0x197c32e446b8a6a 0x10bc31c88ee88ff) (w 0xc9a25dc70d0efa 0x145432c44c98a66 0x5cc46445338a26 0x179e14588908a6b)) (q (w 0x17c63318c6f09b5 0x4be4c9812f1811 0x18362de82ed0c99 0x1916306879d0d41) (w 0x1932345caff1821 0x1f6434980090b86 0x139c38046a180f6 0x65459e44e789ca))))))) (q (q (q (q (q (q (w 0x292c43c47018b12 0x2304519871312b6 0x1ca64b98af910be 0x125c25f8891117e) (w 0x198c463863f0c0e 0x231a396c1731192 0x5cc46486630e52 0x1ca625f88bf092e)) (q (w 0x22423a5c71514f9 0xf3c02887290b4a 0x23122d2c72d02e6 0x324c26d865b19c6) (w 0x11e423288bd1182 0xf2411a8157117e 0xe0c3218bbd12ea 0x16ac39683090b4a))) (q (q (w 0x232446385750cc6 0x26ec26f415782e6 0x184445f871908f2 0x25d467b823512f6) (w 0x231c1c18643177a 0x198c5a381731192 0x11fc26d830309aa 0x1d2c39b430982ae)) (q (w 0x22f426f83370707 0x25d4369897a8793 0x21e42d68a310e82 0x22fc1e48b1f118a) (w 0x229c1848497097e 0x136c26a83031182 0x231c280815708fe 0x55e0b988c90cc6)))) (q (q (q (w 0x21e40ab82951195 0x16d429a88cc82af 0x13fc4aa82650936 0xe4c40784e68613) (w 0x174432e84851912 0x1c3446389ed0dce 0x1d4421685730af6 0x22f419b8405118a)) (q (w 0x5cc466849b0cca 0x137e00d88c3117e 0x1014642849b1685 0x181c13c44e7917e) (w 0x15cc2ba88c70be2 0x9e645f84050ea2 0x18fc0ab8c4f0bcd 0x25d442f8279092e))) (q (q (w 0x232427388cd0cbe 0x230c46288bd09be 0x11e400542798036 0x36ac466427984f2) (w 0x137e23c8211036a 0x8440da89991199 0x22f418488c108ca 0x231446188bf09be)) (q (w 0x9e600d8279119e 0x9e4184c59b0469 0x84446281b5119a 0xfd20dac27908de) (w 0x1c64228898501aa 0x3561ab840b0dee 0x9613c80250369 0x71206ac5c101a9))))) (q (q (q (q (w 0x19120dac87912e6 0x9e63c287931862 0x1e7406c868d0f29 0x1a4c2de893d17d6) (w 0x1c042908cd90d2a 0x2adc13c895b0eb6 0x233c25284a3190a 0x6d43368667119a)) (q (w 0x1ec441687f1066e 0x34cc01283d11192 0x22f443c88c1084e 0x9e64c78956836b) (w 0x32b446787dd118d 0xf44464866d15f2 0x230a1fac02510f2 0xfd4466849b0996))) (q (q (w 0x6d445e8497066e 0x15146de41b59aee 0x6d601281b507eb 0x255a26fc7c900dd) (w 0x1f7446384e78826 0x232424b8c53065a 0x199c467887912fa 0x22fc237862d004a)) (q (w 0x144c3a74535836a 0x16960da88bf004a 0xd146988bdb0389 0x19b4317854510f2) (w 0x22fc2378d770c5a 0x16962d28025036a 0x9bc2f3c15f01dd 0x11ae235860784d6)))) (q (q (q (w 0x110422480bf018a 0x35dc31785350b4a 0x6d445f846f1a0a 0x2fa0dac025092e) (w 0x18bc629844108d6 0x18f40ce814488d7 0x2fc21b825904b6 0x1884289806e828b)) (q (w 0x51422284379a46 0x11ae012862d08d6 0x11aa29ac1b90c0d 0x514222446b88de) (w 0x11dc59080c50892 0x19b4698414588d6 0x8c0fe80c700ba 0x1e34590893117b6))) (q (q (w 0x14d40b0834488d7 0x7f43c681a1002e 0x11ac0a2825b04b2 0x10e421b4161804a) (w 0x516012814502c2 0x2de40a941618f5e 0x940a281610873 0x11bc4be41459aee)) (q (w 0x16961e8802482c3 0x2334308c66d0985 0x10b43888783191a 0x185c2d281b51aee) (w 0x22f419b8501118e 0x941fa8145117e 0x19b449d88cc8c7b 0x34cc2d288c9036a)))))) (q (q (q (q (q (w 0x19160a288bf117a 0x14443108bd51aed 0xf244fd88c70322 0x943228973066e) (w 0x18f42d288c9036a 0x22fc45e88c11a66 0x108c0e24145828a 0x359c453814510f2)) (q (w 0x9601283f5004a 0x28120a2c2c51815 0x11c422441b585c6 0xf2662c826a838b) (w 0xd12182c3050cb9 0x66429443cb8796 0x240a0ccc69301e2 0x522d2c8e900aa))) (q (q (w 0x4a31ecb8302b2 0x21aa0acc63d02b2 0xa4c438463d8af6 0xa4c31e46459116) (w 0x3ca31ec6451622 0x19c4590465b8056 0xa5432d831a8d1b 0xc6a32dcb110c7a)) (q (w 0x196c44582950056 0x4ba31ec63d01e6 0x1014387412f8936 0x5b4080465b8936) (w 0x18f2080c0e508fa 0x135c01346f78c62 0x136a396c4d30e53 0x28a23a5c66915c2)))) (q (q (q (w 0x102c4d744e589ca 0x1e6e3388a828f1b 0x1b5a06ac73b01a9 0x267c2908633065a) (w 0xf406a46d79376 0x1cd43c5864a81ab 0x9c68a8a608f17 0xcec0f0834b0d3a)) (q (w 0x14443108bef017e 0x5a4025817e8677 0x1ae4364829f0542 0x24f4529812913ba) (w 0x1e742dd83110d3e 0x357458082e9045e 0x264436c868f05e6 0x20943f4877d0f12))) (q (q (w 0x945f38b8110ea 0x946b8858517e6 0x1422a416997ce 0x199c04684da800b) (w 0x15dc24d8750811b 0x133c47986490dca 0xe3447b846f11c6 0x5fe232847911a6)) (q (w 0x9ac39789d70ebd 0x50c23f82211732 0x23d4283817f11fa 0x11e446986490dca) (w 0x119447b846f11c6 0x286c397417f871a 0x15dc24d8b3b1732 0x17ac012847f11fa))))) (q (q (q (q (w 0x1924372817f011a 0x234c3fe87bd1072 0x238c26788f308f2 0xe3423288f708de) (w 0x126c37b875082ff 0xf4447e88f50697 0x1b940bf88f902e6 0x23cc23c88d30c92)) (q (w 0x119423788e3099e 0x338c26d417f871a 0x210a364c6670d73 0x5fc31f88970ae6) (w 0x5cc58984db09d6 0x1924372866711fa 0x11bc471847911a6 0x23d4283847d10ca))) (q (q (w 0xe3423288f70d92 0xb7616e84da82ff 0x1b2447a834b02fd 0x133c46988f311c6) (w 0x119423786e508f2 0x1c820bfc38d0c92 0x22ac24d80d51326 0x217441487ed115e)) (q (w 0x3560b988b91152 0xd2e30e86d301ad 0x1b9426780d5047e 0x141c29580250c92) (w 0xd2e295834a81ab 0xd2c012823f10ed 0x141c32486e501aa 0x29d43b1826a81ab)))) (q (q (q (w 0x254a390c8750697 0x216422b872112d6 0x133c0b9888b10fa 0x1924232846f0dca) (w 0x1c86012817f08fa 0x25ac49c872f13c5 0x323a3b1c5070496 0x224c3cfc6f70936)) (q (w 0xd2c49c8899112a 0x192437284cf0ec6 0x3543908173004a 0x11bc23e8479071a) (w 0x14ac0bf850708ca 0x1c8633389a081ab 0x244c56c86f712b9 0x240423c88d702e6))) (q (q (w 0x1d8e23788e7099e 0x1bdc19b8ca10c71 0x1c841c687628f4f 0x8fc1a588b08ec7) (w 0x354447889b0ec6 0x1c84012847d08de 0x23643cf88e881ab 0x35448d890d1206)) (q (w 0x11bc26781730e42 0x3560bf838d08f2 0x284c16085830c71 0x264c4cf8b8f048a) (w 0x16ac132434b8936 0x126c6cf426588fe 0x141c132892101e6 0x245c0bf84650a56)))))))) (q (q (q (q (q (q (q (w 0x241423788eb071a 0x99623c88db099e 0x15ec68689950fa1 0x1ae44874721866e) (w 0x35633380d504ca 0x22c2132cad91491 0x136c110826504d6 0x11f4489886908fe)) (q (w 0x1924232846f0dca 0x1b24012817f071a 0x2a2464987fa84cb 0x88431f857304d6) (w 0x11fc2d584db09d6 0x11bc23c847d0cce 0x3542fb838d08ca 0x8860bf82650d92))) (q (q (w 0x8fc228867f1171 0x1d045c783570da6 0x2dfc48d88df0e76 0x11e436482650442) (w 0x1924232846f0dca 0x17dc012817f071a 0x302c481422181aa 0x1c744cf8963129a)) (q (w 0xadc22781f90e32 0x2864655865904b2 0x69c06883470306 0x11f4267826b04da) (w 0x1924232846f0dca 0x18c406a85f7071a 0x7e60bf852b0442 0x284c160858d0c71)))) (q (q (q (w 0x21ac24d83570a16 0x1f1c48188d911d2 0x267c4c98809108a 0x99638e89630e32) (w 0x99450a8d7b171d 0x35c38c871d12c6 0x11f4267852b03f2 0x119423786e508f2)) (q (w 0x940bf838d0c92 0x21ea06bc22101aa 0x33b426d41f98506 0x21840fc88a904cb) (w 0x35c23c847d11ae 0x9b43ae834681af 0x126c39041f984d6 0x126c11f88ae8583))) (q (q (w 0x140419b8721173e 0x9426785771b86 0x1b940fc822101aa 0x11bc23e864908ca) (w 0x9fc459423f81ae 0x11f40fc838d047e 0xb0443141f988de 0x35c0fc886b10ce)) (q (w 0x1194110838d099e 0x240a06bc46f08fa 0x1cea0fcc9011546 0x33e444a423f8696) (w 0x8e40fc42c191d2 0xb020fcc89911aa 0xb060fc83570f3e 0x126c059875f0975))))) (q (q (q (q (w 0x234443085070aee 0x8e415f82c111b2 0x224a15fc1f90c62 0x209444a885b047e) (w 0x1fa444e8d370f52 0x1e9a0fcc1f9057e 0x235c4738299076e 0x18c406b86c903f2)) (q (w 0x133c01280d50442 0x11bc372847908fa 0x5fc1c6864908ca 0x29e0538a6a81ab) (w 0xab409c80150026 0x330426d821d056a 0x354046865d05ba 0x23633384cf071a))) (q (q (w 0x148206ac48f11d1 0xd5c55c83790bf2 0xc0c26d40d7866e 0x2846788c6282ff) (w 0x7e6310879917aa 0x23210ec56311b5 0x2e005806902fe 0x13645a38c73004d)) (q (w 0x23617f865c80d3 0x1d9a0bfc2231ad9 0x8864cd854b0846 0x9f4445843d1931) (w 0x1864094829e847f 0x1b6434785210622 0x1e242dd85bd0e66 0xcdc55587830efa)))) (q (q (q (w 0x22ac11789df0b0a 0x18a441487ed1172 0x3d411f88a910ee 0x70433680250032) (w 0x1194316800b0846 0x152c00584231b26 0x126c03e41299b6a 0x24546c0890b09fe)) (q (w 0x152c6da41c19252 0x78455d855e847f 0xa662888621083e 0x16ac14c827d1109) (w 0x2c17586091722 0xa7e319877d1322 0x1ffc39a85ab0531 0x1d6c14f88a910ee))) (q (q (w 0x18cc3c187850e66 0x1aa14fc5850016 0x1b448182990b56 0xa7c22b849b0e3e) (w 0x12a42c2800b006e 0x8fc21181290032 0x178c2f0872880d7 0x108c0058299053f)) (q (w 0x3604393890a8533 0xa641c8806b11e2 0x4a401b823f0846 0x1194316866d0016) (w 0x104c2778c7080d7 0x1194110862d00d6 0x134c264862080d7 0x1b5c3c741298826)))))) (q (q (q (q (q (w 0x18ba11fc9ff0443 0x14fa094c4650252 0x6ec56b853302fe 0x2e54076862f0a96) (w 0x134c26b84ef004e 0x104c035812908b6 0x3b6232862d08ca 0x4a6209846516e9)) (q (w 0x183a14cc49b1275 0xda0fac40703ea 0x2a5c4e242bf88ce 0x47c4af42c194fe) (w 0x12541f1802685bb 0x96216ec2dd1372 0x1f4217fc0ab056e 0x19b41aa4347866e))) (q (q (w 0x9c0b187648697 0x484557849517ba 0xde620a86210f92 0xde21c6cd9d1225) (w 0x133c6c941d783ae 0x96c05f843686f3 0x6445a489310a6a 0x1ccc076852313c6)) (q (w 0x28ac6a687831b02 0x22342a289290aee 0x248c2cf89150a02 0xa4c4464391923a) (w 0x14d41df43b790e6 0x1e1401b8b44877f 0x2e6424d895b1216 0x247449180ed11e2)))) (q (q (q (w 0x81a203c8e11252 0x2e644e7895b056e 0x238449188f10dca 0xb62103c91d0a02) (w 0x2f6c49882b70322 0xedc1c08b49040e 0x15144948391080e 0x81e491859f122a)) (q (w 0x36142d6800b1229 0x2c48e42d98a8a 0xb662a28d8505b2 0x15146c2800b1245) (w 0x167c48a42d985b2 0x1dfc07688f68723 0x236419b837711d2 0xe740858488880f))) (q (q (w 0x1a1449e87030cf6 0x1f1c404879d1646 0x42e2818617108a 0x42c250879d1645) (w 0x101c2908529032a 0x26443738acf07e2 0x1df4399871b0eb6 0x247446c87830f0a)) (q (w 0x2822085c9170016 0xadc5ed83f18526 0x227408586350b4a 0x247414485bb0b7a) (w 0x245c48d88851206 0x364a085c00b01e6 0xb6408585af040e 0xa4c443410b8016))))) (q (q (q (q (w 0x42e085840787ee 0x9221ec2371149 0x24746c880371932 0x133c07985a11236) (w 0x2d8409244518216 0x1e1402987310c6a 0x256c12287150dfa 0x19dc3e88b9f0e6e)) (q (w 0x14040db8d35066e 0x112c2d78849101a 0xf1c07985a11b22 0x221c01e810b099e) (w 0x16bc1fb82d911b6 0x364401b405388a2 0x42c2d080531192 0x23e2029c4510b5e))) (q (q (w 0x11442d780530996 0x81c1bc40538216 0x14e08584cf00a6 0x8dc5a481530469) (w 0x223406580ed16fa 0xe4428085750a8a 0x14c45d891d1246 0x8040a1843c8217)) (q (w 0x247428089230aea 0x496065860b1176 0x42c092806b05a1 0xe442a2888d00a6) (w 0x11941df410b9246 0x36040f7862d0cee 0x166c18488f10c16 0x15d4280810b0cda)))) (q (q (q (w 0x248c48e83910a8a 0x42e00580530196 0x2212029c59b00a5 0x37c29241258526) (w 0x101a06fc9bb1326 0x21aa085c10b0b5e 0x14c0858125824a 0x3a6074845a80a7)) (q (w 0x42e33680530c55 0xdb20f7c34d0efd 0x26244d7420180a6 0x19241f842078f3a) (w 0x8de23e85af110a 0x8de11b80530c5d 0xe7c3cc80ab0875 0x14c31781b708f2))) (q (q (w 0x18c407989170a02 0x361429a82011a6a 0x18bc23282370032 0x94c40b41b780a6) (w 0x646dd42018936 0x6de11b81b704a7 0x19240db828b1691 0x18aa0dbc23707ee)) (q (w 0x42c49042d98cda 0x1112085c237036e 0x1bc29c42378796 0x22ea1bcc5150a26) (w 0xde40e143918506 0x1de45bd439f8a6a 0x133c0658928877f 0x14c16c8928878f))))))) (q (q (q (q (q (w 0x1dea16cc10b0016 0xeda1e5cb450936 0x2c085805313d6 0x109c1e589f080a7) (w 0x247449185770c62 0xe6424e8b268797 0x10b40e481cd0766 0x1d0c38a896d185e)) (q (w 0x2e6419b872f0e6e 0x140442a87d71032 0x23821f8c143004a 0x251448e83f11b56) (w 0x242c30580531246 0x109c1e583c71252 0xf1c54188f0878f 0x8ac45243c78cda))) (q (q (w 0xf1c494891d1246 0x14c0c683e08457 0x248c48e85750456 0x248a0c6c3c71252) (w 0x22342ba822b8e6a 0x1d6c48e892300a6 0x9a0c6c18d0f0a 0xbe401343c79372)) (q (w 0x6a1e5c2ad05f6 0xd6c1e54007800e 0x15bc1f283a887c3 0x2c2455543f18ad6) (w 0x282a1fbc2b7059a 0x10f619781e1129e 0x10f4228c15b0025 0xa8222bc32f0abe)))) (q (q (q (w 0x1a540e882e7020e 0x1c1438386c70d3e 0x180c0c983b507e6 0x1b644d88b630a42) (w 0x1df42db87330eb6 0x1edc67487830f0a 0x13fc01282bd17e6 0x2aba083c22f0b0a)) (q (w 0x2e40df801b002a 0x22ec135855f018a 0x9f4171825b10e6 0x59416483110526) (w 0x1a7c34a8147024e 0xed41f987050e0e 0x180c1eb85ab0b72 0x1e243ad868f0456))) (q (q (w 0x21543eb88190f0a 0x24a42c2818d122a 0x5964468923045e 0x59431a82b704ad) (w 0x26c45b185210322 0x1544083858509fe 0xdd44948923031a 0x20643eb8855111a)) (q (w 0x19c43368381114a 0x41e1fa89151afa 0x1e143ab83d70b25 0x1f5c083895b1376) (w 0x24a42c2888d06ea 0x35f433889230cda 0x15bc3a78c44820f 0x16ac64889150a22))))) (q (q (w 0x2e2419688e10552 0x41c0c680ed11fe 0x78405f895682cb 0x1bc4a241d1831a) (w 0x245464885ab0682 0x130405f844303a2 0x23fc0b281d903c2 0x1614318846f01da)) (w 0x17dc0c6810711c2 0x165865a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3813566278611518952213380177005567523044851718),(2,56826565841011078619315151099922628612),(3,9445872513349649653976),(4,517250301749771223843806740208948506312708),(5,2089209),(6,1121528264113987696),(7,9408767322481753350302),(8,1661890392088027209),(9,981874339568910491),(10,981891931754954907),(12,136905305038960),(13,136904634491092),(17,1638537),(18,16711630906),(19,13825851550),(20,1121516718034165913),(21,16712081561),(26,1044962122311262411),(27,136903896236219),(28,572025879535517756),(29,38387453542908282603651134),(31,8560226109437932765336),(32,116561655931074),(38,61151708623732728287013357033615392772),(39,15089778950057228369924),(40,15906611389),(41,136905305702511),(42,1711436585126027349),(46,13691617436),(50,7768472397363775633364575540346884),(51,69293757475221913443240882480525475846),(52,140754603065527),(53,1121528263040630937),(54,572019282264178729),(55,959373385405841557),(56,572007186294161470),(57,9150665994297548857451),(61,208915598581789),(62,563012082405703748),(63,1477298332434505745),(67,14094852773211485650975),(68,1540287703517159497),(69,572017632728244265),(70,140754603065531),(71,13020446739),(78,954862637677740183),(79,106663500800149),(80,116011497177237),(81,633902378470248627224138178743),(82,1044962121640239299),(83,1053968769662337179),(84,7748506298356499398804),(91,10182836931263069331474),(92,873797844385079445),(93,4058765638006917898262),(94,959373384130732181),(95,14295916706),(97,8671010170415783207082),(99,9187437914944326279304),(100,1153060609539662011),(101,139104932937947),(102,918837140468826260),(103,1711436585126027341),(106,886437612311621326650593574996),(107,7261984150551355839013738349502537),(111,15385399762888094793796),(112,873787398823288983),(113,623994324130717185556929380549),(116,65289927305006456960901282),(117,118210252169375),(118,1121528263040737480),(119,963859941059395735),(120,14315182367881767813124),(121,138554573144173),(123,9372081028507381448758),(124,136904768659609),(127,972861641278545941),(128,1121496923200757896),(129,1153060608600088763),(131,139654688481406),(133,1121528264315101295),(137,15121510078609214046209153087049875460),(140,873801142919995547),(142,873801142920011931),(144,986394983572717723),(145,544982289659494429),(146,15704719466),(148,9187528005632329834644),(150,258939181333709314418356290341110059118840541519937542),(151,1032479775053560347006257381380),(152,127006345191587),(154,8855491114253702512724),(157,995399983804268701),(158,136355080093915),(160,103916332425365),(161,139104932552885),(162,1711436583985127477),(164,76171108344370893482795172),(167,11544092837),(168,15827585656013958889494),(169,9187437925391364694169),(170,972882533544042632),(171,1148557008905388090),(172,119857237680279),(176,136905372786901),(178,628948803448444477654535479409),(180,9298280541410708324479),(181,6752323569931961704584),(183,75263491502819907724320904),(184,1062978719441445059),(185,16980582641),(189,1342104577746755623),(191,131405465510039),(192,136905372795093),(194,9298240003516234981500),(195,9372081028507649409086),(197,4685936913318305931326),(198,1144051210657808510),(199,14021128846213328314451),(204,7870456373679777930733653311225860),(205,10773132750418941878306),(207,1491065),(208,11544076450),(209,136905372541081),(210,54708505532547635824386089),(212,1612349146650714147),(213,1058450378587398298),(214,1612358492499599401),(215,7379269648766084907070),(216,1612350795918204963),(217,10846928735012546469922),(218,12818833529),(219,9187559541269309923439),(222,100067236438181),(223,126455515504802),(224,5152356030628602482471546517332053),(225,15168348322),(226,990909029164458132),(227,856754247476720973414834651162),(233,1541591888941272553707278082113540),(235,8670960626972329730231),(237,66527702081604),(238,1058459173606678686),(243,1342104578082299938),(245,1459212463790161989),(246,17115291237433247915540746219387142148),(247,188029843759191),(249,9335124487216131694765),(250,596759038729728527850492526763),(251,7527113854721228750996),(252,1017930076166307992),(256,448172076769142330522816102422),(257,8855009181260120383543),(259,572004986935042073),(260,104466155413658),(261,68726389317673),(263,4685914397519326462002),(264,16712081624),(265,9335133493865227919517),(266,107603031922717144818294820),(267,8633932013241286017178),(270,4868357721265689621921217565491259),(272,115763834675040477097328738),(274,855786745685713044),(275,12617949221),(280,572019282264277054),(281,9372081028507381432372),(282,139104932765848),(283,66801121486530287203008660),(287,338961119039781621745892066631557757812791),(292,1338782651207984607975840436764676),(294,2256099837304109972687403982880778324382570707791456026628),(295,1139527817807437977),(297,136905305276528),(306,17114652855),(308,1860056470931546191),(312,1049463522445557957),(316,129208120205474),(317,572025879401054268),(322,628946083549894343922618859582),(323,15385080012813586153514),(328,572025879736967216),(332,4612194975218764759113),(335,131407411994839),(337,1866207013408813317691601699815450),(340,1071985917353828522),(344,1139541013624758459),(348,14227767349),(351,136904366055611),(352,69826572509222),(360,139648178307113),(363,139100368904340),(364,1121528264315076719),(365,138551150198964),(366,8117553796211935764634),(368,1135037410910306460),(370,119861130461267),(376,16644489336),(377,1720444884227678255),(378,563009331613106212),(379,1720504262822486143),(383,12147204117),(386,1153061708313223351),(387,9372022453122037629098),(388,16980582613),(393,12175729348854992699467),(396,126034132625999394608021571),(397,1135043461243666541),(398,119860593516741),(400,124808798470341),(401,963883583579685063),(402,70126220951341723637317798),(403,1035952722691031239),(407,129207784612002),(410,544985588395778121),(413,8707921675711229157559),(414,846779545894019226),(418,112163609419970),(419,1603340848153141321),(420,544997684701651024),(421,139104932946107),(425,1540278906820091977),(426,140754468823227),(429,138552223965364),(430,12027664488512367419458),(431,1540335538446983250),(438,16712007893),(439,23958904894),(440,12147204133),(441,195721459228708),(444,127008828465333),(446,1657386792662171695),(447,101561870416186148748034056),(448,17046683701),(449,1607835650345312324),(451,1035927978377003071),(454,9372081028507380973679),(455,9335043405377388781716),(456,1144014369366286361),(461,1486237360290619461),(463,8523359649484340895896),(464,107603253436816251594113076),(469,8892402629447102455981),(471,1144046258962169919),(475,17046896766),(477,195719647174733),(478,572017631923200022),(479,414379000178720836),(482,71939757254718455763452074),(483,927844889881985178),(484,1044962122311065766),(485,927844889882189994),(488,16712081639),(493,562167573919715776909295798469988387520518),(494,1477241706377764937),(495,16711122997),(496,76169927617620746572300458),(499,13209003790334295916614),(500,8560329699376321839267),(502,131951596798005),(504,71335294344911141041881258),(505,1513254010252525640),(506,16711999689),(507,4766925862884544415831653765488688),(509,16712007901),(511,1067474619869798548),(515,16712073328),(516,107603769972684008659157118),(518,188022326992915),(524,13578415989046484197455),(526,72544035498876616435269692),(527,14430134434),(528,136904701567177),(529,1121523315238166681),(530,981902380739748003),(532,1720507014487425151),(533,16712081609),(538,139104060408025),(539,1040448626005287061),(540,9187518997331482943641),(541,3984938119419493163028),(542,71939757254715705709002906),(543,1053968765165625384),(552,981889733067243675),(553,1153060607593382069),(555,71939757254718456233156764),(556,77681453863061948499959944),(559,74962256307222364193259588),(560,8117535783462223683705),(565,9187518997331751379097),(582,1148518522038804630),(584,193134968324319696343904960528),(585,116560447348820),(595,230284051237417362433687814148),(596,14228570196),(604,1612349146651091011),(608,14832804012),(609,140754468823221),(621,2089134),(622,1058464122550050997),(623,8670929096825860694165),(624,1117002666804420677),(625,544982289659535380),(626,17114521774),(627,129208120172757),(630,8707921672960772366511),(632,42041703640235380555970091312843759698),(633,9150512907099087233144),(634,60153611234756722313895573175625154594),(644,188030850342919),(646,1896074272699867186),(653,1657386792662163501),(663,8892402629444485013660),(664,1035897741673111592),(666,1040449173949014168),(668,127008828203156),(670,960756323050513455011801989124),(678,116560313131092),(687,1071985916682657955),(689,579416389288733685777194197051),(690,8818602137952919707802),(700,544997684500144201),(709,1711436585461522509),(713,7708226811039650114531746854019076),(715,16107118704),(716,139104127639708),(717,16980582553),(718,16980517045),(720,138554573168874),(721,8781708649255744790698),(723,1117009269243183173),(736,1612347497383321641),(737,117572721930475793989894150),(738,1643068319514160961698552676130850),(745,132507192090782),(746,115461271264304743219978312),(747,109411845445267746617696335),(749,132507192058014),(750,1153061709319905463),(751,1144046262788341919),(754,140203773485214),(755,963875334557728919),(758,1720507014756221055),(759,954852741670437013),(760,140204713009335),(761,1630372891680661578),(770,13208440770560141221967),(771,963870936712634520),(772,4686036005156035461182),(773,1144034166347645011),(774,210015244656687),(776,139104932946101),(777,9372081028507381710934),(778,126459072405654),(782,235302065684530),(787,66528037658660),(798,16913350765),(802,16912679036),(808,210015244632123),(809,572017632728301606),(811,66527366266918),(813,563016479982395465),(821,4827795387310923906688518142222511),(826,14351864145614343290884),(828,14499438098204019703812),(829,1769969080590188548),(830,14647012050793696116740),(831,12752183319),(832,14942159955973048942596),(833,14794631044877875544068),(834,15089787958356128956422),(835,4612194985665668808784),(836,69826169856038),(837,38094646352575030115476774174121510233378448785412),(838,136905372639385),(839,3547457),(840,25570041983),(841,14315015698961427202052),(842,14499483139698522718212),(843,14610163604140780027908),(844,119988027662287466500734994),(845,14942204997467551956996),(846,927846539149631651),(847,14351918195407746891782),(848,4259959583221098845728643419258503898102546436),(849,14610172612439680614406),(850,1144050657008746559),(851,8634112172070324396118),(852,572025879736598588),(853,3219733),(855,3187055),(856,102768066577119801248350228),(857,3219739),(858,9298122893429356421191),(859,103366240018453),(860,140754603008190),(861,77682818935635852498739353),(863,140204713017525),(865,139104932954299),(866,3252519),(871,199567937781810),(872,231453774987314),(873,3514711),(874,3514715),(877,3416379),(879,71335294344907292147138732),(880,572017629775437850),(881,9298014799895232462997),(882,117661972283475),(883,3383643),(884,3416411),(885,229254751731762),(886,3219787),(887,3318085),(891,15704498285),(892,3449161),(893,3481929),(895,128654941036650),(896,13134590733973237112873),(903,544986138151632969),(904,3449173),(906,3514709),(907,1531274456545771593),(909,3449175),(913,12215287862),(914,9372081028507381694548),(917,1135017065582338117),(918,1761454),(921,3449189),(922,1657386792662171689),(924,1135035763588440154),(926,197370860912702),(927,572013784102199369),(929,3383659),(930,3416427),(932,3481963),(933,17114734779),(936,3984960641266122113097),(941,3481969),(943,227055728476210),(944,102761830983068566870712357),(947,1491124),(948,7896062250292635435159),(951,207266331328604),(952,59152836567704570843141095777907113990),(954,8634112170970812768340),(955,873798943896707223),(960,136904701575369),(965,572019282465882153),(966,1540281106178498585),(971,1531273906789957709),(972,12148031636),(973,16712081621),(974,25636626463),(976,209469448831103),(977,414379000178720788),(983,1491096),(985,12215287960),(987,4612194985665668538409),(989,1071984270166769859),(992,136903896244372),(994,15772328131),(996,15772303523),(1000,195720318378052),(1002,446469076174420962374633225212215601266694),(1005,195720251088973),(1006,572019282264227881),(1007,13135225823437870047300),(1011,25636626491),(1013,1053952271551668296),(1015,1414162722144378906),(1017,8892402627248079364297),(1019,986405430141468826),(1023,107603031841645752912257078),(1025,15704465514),(1027,8671010170416655884454),(1029,1071983718196240547),(1033,1474681),(1035,188022595969046),(1037,16980517051),(1039,954873082366435352),(1041,76775645036630012224061561),(1043,14094393464880010092584),(1045,188572821504050),(1047,2555858464789129534723152861593606),(1049,7708172375834577498917506504155218),(1053,954862638013374616),(1057,32644613074284487991795737),(1059,210015244574767),(1061,1860056470931521615),(1063,103912238424172),(1065,8781713157805590405283),(1067,963886880704323638),(1087,17780270328602092265278209970992627716),(1173,139650057355305),(1174,139651869827254),(1175,14094267337698205089876),(1176,117110136406169),(1177,8634031059443645055038),(1179,66527702114372),(1181,4612194975768520573001),(1182,14462598659850004201478),(1183,1582191371073917402547305542893572),(1184,208915598770229),(1186,17047126142),(1187,628946084140262229470769823865),(1188,14631207002),(1189,140754468823228),(1191,8781708649255677542556),(1192,119988322814695694584037380),(1194,463921344993206345),(1195,15772475602),(1196,210568624447595),(1197,3481957),(1200,1531305793096949842),(1201,3481959),(1202,1148531167496429742),(1204,25636626479),(1206,1630365194897940522),(1207,1071985917487964323),(1208,1715922041670615066),(1209,17181909145),(1211,195720318345252),(1212,1603335349118509092),(1215,1540340479806816278),(1216,186923084324869),(1217,1540287703248683087),(1219,572019281995907122),(1221,69827377897575),(1222,3088753),(1223,14698569890),(1224,3383679),(1225,3416405),(1227,572007186294095894),(1230,140754200223957),(1231,3416445),(1233,69827377725499),(1234,116556353429509),(1235,1245305),(1236,1139515171880214682),(1237,140754200223897),(1238,210015244656719),(1241,6936790979877899223113),(1242,968387181864534169),(1243,1044962120432017571),(1244,103366643802266),(1245,3416421),(1246,17181909207),(1247,113262516822174),(1248,3137657),(1249,1148521271623344282),(1250,1612358493171146790),(1251,196819494158374),(1252,196819964190790),(1253,1612358493171146822),(1254,563009333156814868),(1255,6936790977129120153673),(1256,37782916801080430097506354),(1257,8707921672961711882405),(1258,210015244574799),(1260,208915598811228),(1261,23892639749),(1263,208915598811195),(1264,13208364209366475923529),(1265,1603350194001715241),(1266,196271349284926),(1267,1603418372716699653),(1268,9371927843440840908885),(1269,16712007833),(1270,3383639),(1271,136905372786841),(1273,25636626487),(1274,3137917),(1275,229260322119787),(1276,186931338715141),(1277,3615976216347537866788),(1278,131407411994782),(1279,14094393464882962882615),(1280,544986138151632964),(1282,8523817022),(1283,231452701007907),(1285,1058449279075770522),(1287,13135613054937746448420),(1288,71939646596776409353871518),(1291,15436030054),(1294,68727597662268),(1295,68727597793372),(1296,196271215050844),(1299,208915598639157),(1301,208915598762076),(1303,1603340847549161545),(1304,13208364209366475661353),(1307,1116992771199557683),(1308,140200283398294),(1309,544986138285875268),(1311,103373340571621238872670229),(1312,195720653922372),(1313,2292105426830165765949484571869188),(1314,1139540462862295221),(1315,1400997),(1318,12147007509),(1319,1531274456545771597),(1320,139104396083420),(1322,544989436686442532),(1323,1603350193397997645),(1324,4612194975768654815305),(1326,8634112124236736577591),(1327,202867143884836),(1329,140201558532283),(1330,68312352435422232300568732),(1331,486442641329111076),(1334,102764302860292940756328488),(1335,66527702040612),(1336,9445872508402115453085),(1337,1531271707766530077),(1338,8486457137644858278040),(1339,14021056788617881100317),(1340,210015244656747),(1341,119858981978153),(1342,1531274456680013892),(1344,25569517678),(1346,9371792768990950310058),(1347,9298240003517442941000),(1349,3984978655114875707442),(1350,1139515171947372725),(1351,572025879401300023),(1352,9298240003518382465110),(1353,1724929240522702916),(1354,3449191),(1357,1603409575146987618),(1358,8523817070),(1359,1603340847884443689),(1360,102765372802976063173460005),(1362,9187437914944057819272),(1363,7969952806079697199240),(1364,66499000698574775524999317),(1365,563012083210747952),(1366,1724940787072729168),(1367,1058448729051619482),(1368,118209782268057),(1369,4058747620859629420614),(1370,1474712),(1371,4685981949314378358857),(1372,1612349146651091017),(1374,1720475674110582894),(1375,1477227412391010374),(1376,1139514072368586815),(1377,954866487243530392),(1378,140200283398310),(1379,196819494387719),(1380,1062978718837366954),(1381,132507192090815),(1383,1657386792527724585),(1384,140200014897318),(1385,139648178307193),(1387,127006345191599),(1388,15705358435),(1389,4612172457770786373706),(1390,136905372655817),(1391,1531274456948449353),(1392,1153061708514156719),(1393,1053944575775555645),(1394,132507057873052),(1395,139650796044462),(1396,13577884630819095298150),(1397,16980353196),(1398,139103053717676),(1399,9298240005715123994734),(1400,4612194985665668546608),(1401,196819964190758),(1402,140754603090103),(1405,1058450378654703779),(1406,210015244607591),(1409,1153060609539793077),(1410,855787295844130979),(1411,113261979877526),(1412,8670987632074533601391),(1413,8377598313280522735265044985069572),(1414,1067481766225600674),(1415,1139539911093215405),(1418,54406347864620273301405737),(1419,1144016572014116915),(1420,1720501513707577446),(1421,1724932538856071221),(1422,1148549310846885972),(1424,140754200207513),(1425,579387977797812130688010534940),(1426,140754200436967),(1428,118210252169369),(1429,569483248557709473859642834972),(1430,14351949740946371952644),(1431,12175328524639866028107),(1433,12101424440460393652249),(1434,927845989125308569),(1435,127248593063336578107744306),(1436,188022327517206),(1438,1603340846676647972),(1439,136355146301539),(1440,1531270608053674004),(1446,9371999958215322099796),(1447,572013783364026447),(1448,1540292101295194191),(1449,1139540462862434485),(1450,188022327042067),(1451,138554573168797),(1452,9150639029325103300719),(1454,981886981871714367),(1455,119858847760425),(1456,208915598368813),(1457,1603350193733214249),(1458,72544183063822002628755497),(1459,98966449619093),(1461,8781690634857772146863),(1462,9335110968168362188953),(1463,12101392913613734617113),(1464,1558295504352813082),(1465,981884780365029401),(1467,17046683769),(1468,136904701452441),(1469,188022327517254),(1472,131949918642229),(1473,106663500800151),(1474,1896066026765459524),(1476,13624737989),(1480,1720444884228071486),(1481,8117526774615043907737),(1482,120960709206164),(1483,1035947775290556499),(1484,1603343596932210761),(1485,202317723713553),(1487,486442641329258546),(1488,196271349309547),(1489,69826572542020),(1490,118209178296482),(1491,1558296054712672282),(1492,117661368910023),(1494,1724940786870951977),(1501,1715918192775864340),(1502,139101912670389),(1505,7896048737294461632661),(1507,15435874357),(1508,8744810636617775857818),(1509,139646432878629),(1511,209464213651524),(1514,954879131627323544),(1515,2089303612203088261587729672962052),(1516,31133455808773400576704534),(1517,117110606307481),(1519,209463542431794),(1520,1724175665335251888982071854546948),(1524,13135613063733839470612),(1525,1751954682080706564),(1527,1062978720179380399),(1528,68727597793340),(1529,208915598770235),(1530,1531274456948449300),(1531,66527030820914),(1536,1067456477927514210),(1537,1144045709810909342),(1538,8707921675162345595042),(1540,1531292598890307604),(1541,1711436583985127484),(1542,1139513522209980564),(1545,11584825526704914251795),(1547,126456656355490),(1550,968389381894627481),(1552,16712081640),(1553,131953475919984),(1554,6752323552337627799655),(1555,13577366650333441122352),(1556,1711436583984922653),(1557,1540278907021025305),(1558,140754200436937),(1559,1630365194897940554),(1560,25502392365),(1565,129208120205527),(1566,131405465313438),(1567,1144046255204180077),(1569,66527634800690),(1570,130305551278274),(1572,8043739782374401204373),(1573,23891640325),(1576,1139539913106489500),(1577,1121517267924459716),(1578,3137883),(1581,130305819582628),(1582,112162871140533),(1586,126456119443606),(1588,1139515171880214698),(1590,9335110967619613073595),(1595,196271215050805),(1596,124808261599429),(1598,195720318345284),(1600,9372081032906099441784),(1603,1490997),(1605,4612172461069388365874),(1611,563012083210747945),(1612,69827377856571),(1613,572025879535640668),(1614,572025879535648827),(1615,1711499812279394396),(1619,1080966173539901532),(1622,1153060608600146101),(1624,71335294344902343740719266),(1627,9335124487216131555484),(1630,104465886863513),(1631,1135028614817333413),(1633,1067477920552427668),(1635,12544200348022960726045),(1637,126455917600820),(1639,1720514712544706622),(1640,990909030104211609),(1641,1607854893543809086),(1642,16107618416),(1643,14362288214),(1645,117659824758870),(1646,990910679572709445),(1650,140204713017557),(1651,1153058409912516761),(1653,103366241001625),(1655,959382180894810260),(1661,1076489519061254295),(1662,16040583331),(1670,12544767872495180750916),(1671,16912924796),(1672,9298194960917522522197),(1679,15704965226),(1681,15503868067),(1682,1058472370363621557),(1683,9372026982013317546022),(1685,138550680387708),(1686,139650191573113),(1688,138552223965370),(1689,963886880972759098),(1690,1080981572541087827),(1694,13135225826743652696132),(1696,139651869827258),(1704,1135024768069632083),(1706,1711499815500619836),(1707,16712081590),(1711,14362787926),(1712,14228553812),(1713,7822243745501602414744),(1719,138550545711145),(1720,16912908412),(1722,16644472952),(1728,1144030867007455301),(1731,126456119443479),(1733,136903896244420),(1734,15436513382),(1735,1135009369202589759),(1739,71032361864188688435003575),(1740,76171514195262914430722261),(1744,107603253337730456816025698),(1745,131953475846185),(1748,1657386792662163497),(1749,16980582601),(1750,130304745840813),(1752,13577614348312946507828),(1755,116558635663509),(1761,116560447602772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476097 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc84020831f0c41 0x242a020c10702ca 0x23c401b860b0532 0x3b62fb88e101da) (w 0x2aac15b83cb060d 0x223419781e1045e 0x5962d585f7031a 0x23c401b89e914b1)) (q (w 0x3b447f816503a3 0x23840c685110bc2 0x7020b2c1070bee 0x17d20e0c8f1006e) (w 0x5962fb816507d6 0x17dc2a5836d0381 0xfc20e0c631020e 0x16402b81e10b52))) (q (q (w 0x362c22b832f0f8a 0x592115c18d0c62 0x23fc0e8822b0bc6 0x1040e0851101da) (w 0x41c2fb88e1031a 0x152c23582d08083 0x22341c088a50c5e 0x11bc02081070bee)) (q (w 0x41c03583b681db 0x6440a441658bee 0x1edc45282f50b56 0x36040128381057a) (w 0x242c00d818d0a22 0x23c447f8a590936 0x161402080ed02ca 0x18c408388e1111a)))) (q (q (q (w 0x14d40fc40418bee 0x19b4581892a81db 0x63444680411252 0x2b241f040418bee) (w 0x1f1405f81e107e2 0x16ac3dd41498c42 0x1041e8892282cb 0x64427f89fa831b)) (q (w 0xa2c4528a751b02 0x6c1c8890b0936 0x1b94439818d122a 0x41c446846508fa) (w 0x10449181731252 0x248c338862d11e2 0x104491879b0082 0x302c17f8c088083))) (q (q (w 0x6360fa856a820f 0xa120e0c98f0c41 0x27d402a41d1875e 0x10cc049867a83eb) (w 0xccc1ce41f980fa 0x24f437681f90762 0x193c4b485bb029a 0x26443c187110c96)) (q (w 0x121c2c286330efa 0x2b6c3be86e7029b 0x1614688863283f3 0x288452b422b9316) (w 0xbb439e42858b1e 0x2f0a0d6c1ad0b92 0x96426e8af3034e 0x3dc15b8917152a))))) (q (q (q (q (w 0x22c01c8c9b0f22 0x243c44380190c96 0x248402089a3004a 0x8042128d868073) (w 0x6430981d11a4a 0x101448784ff1242 0x746392801b120a 0x3494523861f129d)) (q (w 0xadc166841d14ea 0x16ac08581d109ba 0x126c4d180250072 0x6c00c89051242) (w 0x8aa01cc7250082 0x2104402858503f2 0x2e5c68889010f86 0x1c942d7838d0b6a))) (q (q (w 0x12740848ba68217 0x1c14383869f0d2a 0x161c2c483d507e6 0x8bc39a81ad0c02) (w 0x222c484891307ce 0x8ac3e9881510a2 0x2a544cf86e90eb6 0x192c3c8878f0f26)) (q (w 0x6c39280390216 0xe61fa83750082 0xb72084c7a1193d 0x263c090849518da) (w 0x74656b8b348217 0x30bc2ae85b3039d 0x1a5c366867d062a 0x1d7a0e7c5010d36)))) (q (q (q (w 0x80628281f9848a 0x8ae312898d0c05 0x2ca2150cbef004d 0x2152168cab1182e) (w 0xf8c2b642e79316 0x20443e7893e85ff 0x3f423d8022860f 0xdc431a40fb81f6)) (q (w 0xc56397877d0a46 0x18cc164858f0d35 0x127c34d43218c6e 0x252a190c3210942) (w 0x291c53243418cda 0x20b412b8ceb057e 0x9f45f9881d1052 0x18d415b85110526))) (q (q (w 0xdc6144882486db 0x180c3ab899f06da 0x2142a088490b0a 0xa54426436d8106) (w 0xdb6428836d0703 0x19b430889731569 0xdb61b68295109a 0xa4c317847d1039)) (q (w 0xdb61c0836d071b 0x212402980110c01 0x3141e88831106a 0x2c8c041808516f2) (w 0x11c030804300be 0xa54426804500c6 0xa4c40e401186da 0x461b8825b0022)))))) (q (q (q (q (q (w 0x14c2ba8a5f0bfd 0x2141c685411092 0x140400881910106 0x10c02f836d1646) (w 0x114031804700c2 0xcfc22040118702 0x1e410c83ca810b 0x95c1358183037e)) (q (w 0xb440c18ab086db 0xbf442a818b1072 0xaf412b882d06da 0x4459582b7061e) (w 0x1140318043008e 0xa4c40e805f00c2 0x1fa168c27d1052 0x1a3c18882e31652))) (q (q (w 0x302c3c187890df2 0x20d400d883d05a2 0x20a40d188310d1a 0x2094149827d103a) (w 0x2cac04180810512 0x18c02180470022 0x1fe02f8061008a 0x44595800b05cd)) (q (w 0x1140318043008e 0x1fc424805f00c2 0x69c55e882880ff 0x2a5427f89c51462) (w 0x2e6c3aa89910eb2 0x21440b988490b6a 0x11c0088b2b00fe 0x18402280630086)))) (q (q (q (w 0xe04005885500be 0x187c19240119042 0x1162518a4e8087 0x11e4828173120d) (w 0x1d403b83cb1509 0xc2c111866a80bf 0x27463240619a82 0x1de120895080c7)) (q (w 0xbc01984ff17b1 0x200403fc40b0062 0x14ac311813d0103 0x4f614487e48107) (w 0x362a0d1c44b0a11 0x1fe403f88011536 0x1d044dd86d30346 0x204427f89c70e76))) (q (q (w 0x1fe01880330106 0x6a041c98b1029 0x19b400341818302 0x2034041801b08de) (w 0x206403f852b0302 0xcc32b4007899e 0x1c018c8110062 0x19b440a40078102)) (q (w 0x2064338880d1316 0x29d203fc0310016 0x1f82040c9ab133a 0x1ff401889ab0506) (w 0x1fd2041c07f000e 0x11a40c887f912f2 0x1fb43168081133a 0x1ff429587e50106))))) (q (q (q (q (w 0x1cec4dd807f000e 0x4f401887e9158e 0xa4c3f0400789fe 0x1f94317854500d6) (w 0x1c402867108ca 0xa4c3f240319356 0xc601887e100ff 0xdec37a89ed0345)) (q (w 0x1fe40168033066e 0x2032016c0310ffa 0xb4003880502c2 0x56467d843c8067) (w 0x31c552846b01ca 0x14443f4802902a6 0xcc2fb85a10512 0x1c40280230fca))) (q (q (w 0xb2040c375005a 0xcec02940838612 0x54c400846b077a 0x20414487e90052) (w 0xdd401887fd005e 0x1c40287e50bee 0xcc03f87e1005a 0xb600588190106)) (q (w 0x201401683f50fe9 0xa544084007800e 0x176c5084007800e 0x1e00387e4805b) (w 0x26443738a790299 0x161456d86330efa 0x44003849b080a 0x241424d88ea805f)))) (q (q (q (w 0x15c41f183c48063 0x1fe51b88ca8067 0x9bc13589730bcd 0x20e2608b948103) (w 0xfa09ec5d10609 0x1c124403f88f6 0x6061f584e8829b 0x164436a87870011)) (q (w 0xa141ce8adb090a 0x1c27f849b06b2 0x19c38c41a38022 0x68c3d18b7b077e) (w 0x25a43ce86850e06 0x2d3c24d864f15fa 0x221a033c011000e 0x1a4a0d1c8831316))) (q (q (w 0x4434a42238022 0xa0e00886968493 0x1a6a027c011009d 0x4434142d18022) (w 0x1c008868485cf 0x44003869e860b 0x1c00886a28617 0x1c008893c861f)) (q (w 0xc9600386748623 0x19e21b6c0070cf9 0x1c3404371800e 0xe0600884a686f7) (w 0x2cb21c6c0070cf5 0x440324391800e 0xebe0088bd680cb 0xec600880070ee1))))))) (q (q (q (q (q (q (w 0xede003801107b5 0xef600380110b85 0x44a1dfc00717d5 0x22089c0070022) (w 0x2c2a004c0070022 0x4452143d5800e 0x4424843d7800e 0xf86008853c87b7)) (q (w 0x1f520e9c01103a5 0x2f821f3c0070022 0x21f5c0070022 0x4b2000c0070022) (w 0x20ba096c011000e 0x7b21f8c011000e 0x3c20f6c0070022 0x4412640f18022))) (q (q (w 0x44026424d800e 0x1c00886a0809b 0x44003868a87eb 0x44003887e883b) (w 0x666008819888af 0x4be0038011025d 0x73e0088007039d 0xc82183c011060d)) (q (w 0x1c03b40118022 0x22640448892800f 0xc941114077912e 0x225c20588988643) (w 0xb7620a82dc88cf 0x11a62c185810445 0x18ca039c0731231 0x31744dc447f8dee)))) (q (q (q (w 0x1ce0298072891f 0x1122248c5190add 0xd345b744a788ea 0xc0e18189648977) (w 0x104c021c1b90085 0x1bc22144c9817e 0x5cc35d8ce689b3 0xe240b744eb88e6)) (q (w 0x70a0b7c0f90686 0x1da4136438983c2 0x72c0e4845689df 0xc3c36281b28397) (w 0xd7e38d835e8367 0x240a22bc2c90491 0x14c58a450380da 0x14162fb88811206))) (q (q (w 0x22ba284c5bb0621 0x22042df8c250116 0x50c1a585048a17 0xa6c0208623008e) (w 0x220463b89e2808f 0x11c39c89031212 0x241402981a48a0b 0x2204285890107a2)) (q (w 0x11c39c89090082 0x69628288991206 0x4dc00980150171 0x291c159805f1b6e) (w 0x18d209bc25904ae 0x161446a82e51776 0x19c4482803900d6 0x1416472890912e6))))) (q (q (q (q (w 0x18842888a7516e5 0x954282886717aa 0xadc02388810156 0x241212ac1a5026e) (w 0x16ac3168671192e 0x784212894f08ca 0x9543cc85190f92 0x220409b82b7059a)) (q (w 0x9560d280471212 0xadc1668b0915e1 0xacc02f8c488a17 0x14441c4850b04b2) (w 0x16144c5822f1202 0x11bc3168671120a 0x2424020888104aa 0x11e4a481a5008e))) (q (q (w 0xf443cd897314e9 0x31428241a58ce2 0x96c055829310ce 0x14c3db42559102) (w 0x24142d485850ada 0x202294c9091102 0x14a4338862d08ca 0x5c13783a902fe)) (q (w 0x5040fe8799029e 0xb6c6988255148e 0x11c6a082b7004a 0x166c14988668283) (w 0x7f40a745299102 0xb6c0a0825504d6 0x29ec15b80470a52 0xa4c44041419102)))) (q (q (q (w 0x2d741a0850284ab 0x11c02088810072 0x141216dc5f70282 0x242415e82f50d6e) (w 0x95443389730cda 0x252416d88d5066e 0x504023802511ca 0x2524235890085b7)) (q (w 0x240c1a089091316 0x1044408b5d00da 0x219a023c141008e 0x240a023c04704aa) (w 0x16142ba89090682 0x11c16d42558282 0xb944d9404784aa 0x504213862d08ca))) (q (q (w 0x2404338842b11aa 0x506023890507a2 0x24140a0879b11c9 0x11e4408b5f008e) (w 0x264c4b041418016 0xb6e30f844284ab 0x12d4628811b05b9 0x2afc2fc8a2e85bb)) (q (w 0x2bc05a83208683 0x140e19286bc816b 0x2bba282c13902b1 0xbf42af452980a6) (w 0x6fe0c181be8a67 0x222a29ec3a90ad9 0x22e421c88a304ee 0x54c2a3818484ef)))))) (q (q (q (q (q (w 0x3e400589291a56 0x784532418584ee 0x2d5c17081c3057e 0x5a4294833b0a22) (w 0x61a13bc00b1252 0xb8c34e8c451592 0x13e420b82b50892 0x11643cc8a4702b2)) (q (w 0x24c455280c7154e 0x9dc014846b018a 0x2c2a285410046 0x61459080f908ee) (w 0x5bc2608448818f 0x1e4438d84550d6a 0x344171840b199e 0x2ac4137826b11fa))) (q (q (w 0x11c3cc819d0306 0x11dc01480c51262 0x31c489800b030a 0x13c38540299ae2) (w 0xa432240c787e6 0x9ac0aa80608053 0x61c28881c10372 0xf4401b847d1b1e)) (q (w 0x8c68780290036 0x246a0aac00b1252 0x1c4c4ad8b9904f2 0x14d43cc80ab0862) (w 0x1cac46f8d5102aa 0x343c1e8892111de 0x246a0aac0290036 0x222c0aa8c3b0fba)))) (q (q (q (w 0x23bc395800b1252 0xa400d83d11242 0x10c20aac88b1ade 0x27b438a881701fe) (w 0x3fe202872f0e6e 0xf6a015c02b0c89 0x25a440b8487012e 0x26444f686e70f3a)) (q (w 0x25e2028a7d0e1a 0x5be3ce89690621 0x37c218840d077d 0x1e443c787110e36) (w 0x1274124822302de 0x3fc38080970932 0x11f403588fd156e 0x222c011802b1242))) (q (q (w 0x101432280f51ae2 0x343c1308155008e 0x24a43e988df0e56 0x25e005802911de) (w 0x1274217812b090d 0x1e3c37487910e22 0xce424c8a7c81ff 0x25c01c8d7082ab)) (q (w 0xa601580290016 0x15445b282e91629 0x36ac014402b8b5e 0xe540e48320812f) (w 0x15642ad82450732 0x22120c2c7430ebe 0x61e14788430a02 0x21b40e4cba10fa1))))) (q (q (q (q (w 0x5cc19b818710d6 0x1b0c2b9834b0082 0x19b40648047080a 0x326014859b0016) (w 0x236c46c8b1510f5 0x4d20c3c17300a6 0xd2c02983090286 0xac43a413582e6)) (q (w 0x4d4064889f113a 0x25c0208173030e 0xa41a581430536 0x29b443d402b8016) (w 0x120c2f988e88193 0x1e3c3688745080a 0x8e432886e10f22 0xcdc28080de826b))) (q (q (w 0x10417486550f1e 0x11c202891700a6 0xc2447581730196 0x5cc44f88db1606) (w 0x9404b80290cda 0x11e1ef800b0056 0x9fc4358b9910c5 0x1e443998dc30ffe)) (q (w 0x14c020859b0c96 0x2c3368b0302e6 0x1e640558b4081bf 0x5cc2cd854b0a6a) (w 0x19b4315862d08ca 0x194402041438e22 0x1e440a18932830f 0x14c02082e9030e)))) (q (q (q (w 0x1194172800b02e6 0x19b458180cb0c5a 0x166c55a802501be 0x9417481ae81bf) (w 0x2c0c00588d90082 0x8d406f88930cda 0x166c01583df008e 0xa62015c029012e)) (q (w 0x2a0423f4047880a 0x4ac08a409780a6 0x2cc43040938126 0x2b8427240b39126) (w 0x1b9c5d340df8cca 0x78422882b2822b 0x74219412b95f6 0x2b7401c41438042))) (q (q (w 0x50c01741878016 0x10144ec87830e22 0xdc0a080190936 0x2c02084270856) (w 0xabc5ab82e08287 0x14441c981050ad2 0x121424382e30b56 0x1b9c327864b012e)) (q (w 0x18c44ec877d1322 0xdc0a0849b080a 0x6be0058041084e 0x10ac01c81431569) (w 0x50e0058631084e 0x50c0128b810081 0x1e0411941438016 0x2c23c80390286)))))))) (q (q (q (q (q (q (q (w 0xe62158631084e 0x5a20a1cb250035 0x104318854b035e 0x19c400c89eb0016) (w 0xfb20d7c03912e6 0x24ec44f42359276 0x6bc11a849b080a 0x8d60a0849b080a)) (q (w 0x236c05985851399 0xe40d78141046a 0x1bdc0db85628167 0x2cc01b8168846b) (w 0x2c02084270c62 0x19c421381428167 0x115c38341438166 0x302c1dc859106fe))) (q (q (w 0x1bec3c18b3300aa 0xf421687130e22 0x224c42d8875066e 0x17dc0d780390f52) (w 0x50424d84050166 0x5140a0403d8286 0x5160cb8a0e8167 0x3240a2828b10c1)) (q (w 0x2cc3c187330e22 0x126c20281af0072 0xf601e81430282 0x2c443d83b111ad) (w 0xccc19c8337015a 0x1ccc388842d103e 0x109c02a89cd0f06 0xfaa059c49b080a)))) (q (q (q (w 0x2c436888a90482 0x147419b8591015a 0x279c217842d103e 0xe421387330e22) (w 0x2b60a0849b080a 0x1ed446b806711a5 0x13fc58c4067880a 0xadc2028067139e)) (q (w 0x2b43c187911816 0x6c0a089730082 0xf4401c8671084e 0x504059800b007a) (w 0x25cc21383d10036 0x272033c0390ce2 0x30840338b0701de 0xf43388973084e))) (q (q (w 0x19c44de807500f2 0x9bc040809c80cf 0x11946ab81a5037e 0x25cc1e884270422) (w 0x19e033803d0ce2 0x187c22d84d3064d 0x264c4cf81068103 0x19c129409d807a)) (q (w 0x2c60db8c9c815b 0x267c60582b7026d 0xbac45440b3884e 0x2cc3c7864f14b2) (w 0x19c01c80410212 0x50424d803d0016 0x161464c40b39abe 0x3be01280410193))))) (q (q (q (q (w 0x2cc213800b006e 0x4c40e040ad815a 0x2c402040b380c2 0x3b2058c0670016) (w 0x8c00580b30202 0x4060fa864e8167 0xf401280b30161 0xe4213801b015a)) (q (w 0x16140808141006e 0x4060058041084e 0xdc01280b30469 0x2c02084270036) (w 0x2b4033803d0072 0x205c04e8718820f 0x2740838140813b 0x404171826d01a2))) (q (q (w 0x1bdc058409d815a 0x6c01b80250166 0x2b401e8039084e 0x25542a883b6815b) (w 0xc4686870d012e 0x81c19b80ad0282 0x27400c886d11b6 0x109c00580410806)) (q (w 0x2cf2018c0670072 0x1e0c39987111542 0x50417280550936 0x234c0838585066e) (w 0xe4213803111f2 0x1372018c067007a 0x302c23f8c9f056e 0x126c01e80670062)))) (q (q (q (w 0x18c438b8a86812f 0x2b624d8ade813b 0x2b4430829310f5 0x2b63c187110072) (w 0x19c018806b012e 0x132c0a040978072 0x192a018c031012e 0x161446d83371526)) (q (w 0x109c1728a8100aa 0x1c4404e40978936 0xadc4e7409d8f06 0x2a1c01884fd1816) (w 0x10403380390c62 0x50401e84050016 0x101404e84270036 0x109c00d81410936))) (q (q (w 0x2c02080670072 0x1bdc0568054813b 0x2b6018809d0a22 0x872058c78317e5) (w 0x2c43998521066e 0x19c0db86f709fa 0x94288800b0082 0x2b40a08427006e)) (q (w 0x27601c8031013a 0x2c02080970281 0x27401c806700d6 0x144c05c8538812f) (w 0x25c00d80ad8a2a 0xf404e8031084e 0x2c0208067036e 0x6c288854a8037)))))) (q (q (q (q (q (w 0xc404e847d0c5e 0xc8a00dc03900ce 0x6c15c4031806a 0x2a7c57e8884806b) (w 0x1df44c887830e66 0x2c02086f71282 0x75c5544039978e 0x12ac6c587c1082a)) (q (w 0x2e5409483fa807b 0x26d46cb8aaf16ce 0x321c26b87c5004e 0x11bc125841309a6) (w 0x2c0208b81004a 0x125c4b88a2680cf 0x27c0a082db0816 0x82204bc1050242))) (q (q (w 0x125c2608a270d22 0x7642b982fe813b 0x17413d80270302 0x1b8c1a182e305f6) (w 0x110c22081d7017a 0x18c404b8aaf013a 0x104162846f0496 0x18843e487c50016)) (q (w 0x18c404b8a908163 0xb8c03840978082 0x110c1ab81410dc6 0x2c404e8a87007a) (w 0x92c3e48621012e 0x18c40338a9108de 0x1045c080250f8a 0xf601a80390016)))) (q (q (q (w 0x7845ab82e114c9 0x187c20a80bf0292 0xd41258631007a 0x2c0208b81004a) (w 0x11bc1088c870072 0x24da01acbc7006a 0xd40154039866e 0x29420f80e8807b)) (q (w 0x19e1b28543136e 0x25e18582c70445 0x2232033c46300cd 0x20ca04ec881099e) (w 0xaa052c99f0dd2 0x2ce45580b18036 0x2c07b40e981f2 0x10e40a9854709d6))) (q (q (w 0x2ce39180e90166 0x12d416e863b02e1 0x2ce05987ae81d3 0x3de37582470309) (w 0x40c25a80e90215 0x3e605f84d881d3 0x110c1a180bd00b9 0x30f205ec0bf0882)) (q (w 0x15bc2b585df07ca 0x245426789008203 0x147c003875e820f 0x19842ee41098666) (w 0x28c2f584da8217 0x23633185f1011a 0x1072051c5050559 0xa54440412993aa))))) (q (q (q (q (w 0xbcc18583e08263 0x5164058ba48287 0xad20a4c58f0491 0x5a61e581538a0a) (w 0x3e20b8c6f717e5 0x2f20c0c0bf010a 0x2baa042c0bf010a 0x201c1e540bd83b2)) (q (w 0x255c20f81b903c2 0x4c448341a58a22 0x4e400941318282 0x50657d81ab02ba) (w 0x33ac4e1815904d9 0x1464429415d85fa 0x9bc41d8c648357 0x6de2d9837c835f))) (q (q (w 0x15ac54283e50795 0x249a0dfc4ed0ade 0x9446541c18082 0x5be4ea816e83eb) (w 0x1f22104c6310055 0x34405d421d884a 0xf440d788e7169a 0x25cc61688d111d2)) (q (w 0xa4c43140bb8ce2 0x25cc1478862835f 0xa400d887d0ce2 0x2eb453c42358412) (w 0x23a443e823511d6 0x82401480410036 0x94e1178290846b 0x8d444a80bb11d6)))) (q (q (q (w 0x238c02088e910fa 0x2ee10480290036 0x6be00d806b035d 0x8440d784210e49) (w 0x6c43e80bb08ca 0x2ee00582090052 0x225401e84231569 0x2f5452383f6835f)) (q (w 0x8bc4ab8511034a 0x61c03588eb10fa 0x84400d80bb035e 0x1c94104802908ca) (w 0xa400d84650422 0x1c92035c00b0412 0x22520c3c0290036 0x6842ca828918b6))) (q (q (w 0x61c2e983ab0ad2 0x1ddc28b86210652 0x6c43e8c6501ca 0xdc05d806b043a) (w 0x61e00582090052 0x1e0a0d0c01b1ac1 0x142c31a82a506be 0x68409b8585056e)) (q (w 0x14444f788eb045e 0x238c172887d030e 0xdc05d806b0036 0x4de00582090052) (w 0x144401480ed0341 0x4dc10480bb00d6 0x61e01a802881db 0x2ec035821d00c5))))))) (q (q (q (q (q (q (w 0x18e0768137006e 0x3b403181871129 0x18e10480290036 0x9ac583821902d1) (w 0x135c269802705f2 0x1d6c4a08db080d7 0x192c3c78793133e 0x2fc170812a8177)) (q (w 0x1cc19d895716ae 0x18c403186230176 0x130466e40ed8bee 0xadc165819105ea) (w 0xe7c5ed8931018a 0x1614031846f01da 0xdd403282f681db 0x18bc692854b017e))) (q (q (w 0x1f0c3c5823300e6 0x3b447a8531007a 0x11bc31884270c46 0x262c2fb806b00c6) (w 0xc52076c5850082 0x2c2412b412b9322 0x60c171865316ae 0x181c27781a70202)) (q (w 0x349430f80bf0712 0x17b2080c04100c6 0x243c080891712b2 0x104031879b0032) (w 0x406035863101da 0x1c7410386fb07cd 0x216c03b83570e7e 0x10ac0d689731126)))) (q (q (q (w 0x119c44b8ccb0ce2 0x404119889b10ea 0x1ac0768041007a 0xe7c6d1403d8c62) (w 0xf40b0800d110e 0x36031806b01da 0x1e4c160875b15d1 0x10416c85ed1a4e)) (q (w 0xaa01ec02902e6 0x54c582400d801a 0x2c006406b8312 0x362c138862e801b) (w 0x3420a862108de 0x151c6cc407780c6 0x18c03b84730c5e 0x75a03bc00d0196))) (q (q (w 0x18c00680770956 0xd41088232801b 0x1884288806388de 0x1f240748029099e) (w 0xe8c3fb4077882a 0x1dc10d82b318ba 0x3426784d1061a 0xf0c1e0844680ef)) (q (w 0x32e2b382b318ba 0x3172074c5e51805 0x3b6159856d1986 0x3a407682a504b1) (w 0x137c054815f0196 0x1f1400687c90c42 0xb3467e843c8153 0x2a430f80bf1416))))) (q (q (q (q (w 0x18e03180288153 0x2fc31085110152 0x3b632f81028197 0x32e184800b0195) (w 0x24b41e28acb16ad 0x146400b800d0016 0x2a4170807703c2 0x1de0658a0b0562)) (q (w 0x32c03b8cfd0355 0x34074803280ef 0x10543e2851902b6 0xce03b82ab0f92) (w 0xea418e83c3088d 0x7fc12e80628153 0x2a42b68cc300ba 0x70c28882a714c6))) (q (q (w 0x27c08c815b01d2 0x1f1401980bf0242 0x2a600680770556 0x32e22384730551) (w 0x2c496410185b6 0x14f2054c00d0152 0x3b42cc84c7125a 0x46407481010152)) (q (w 0x2fc090809f0386 0xaac0ad87c50066 0x18a019c00d00ee 0x8942888b0f0016) (w 0x2fc310803300ba 0x110a03bc0330abe 0xcc2af80bf0196 0x2a409d80768153)))) (q (q (q (w 0xf0c2b640778066 0x1de0548077079e 0x1dc3e2809f0569 0xb6a03bc0330abe) (w 0x1f14054c09f08de 0x1304019855f0386 0x113a065c07703b2 0x1302074c40b1056)) (q (w 0xd6a076c07703b2 0x11040428c790612 0xabc076846f01f2 0x2fc3e281c30196) (w 0xcc2af807703b2 0xcc2b2862080ef 0x2a4310408580ee 0x2a63e480850f8a))) (q (q (w 0xc24260822500c5 0x47428885e50152 0x2143e28621013e 0x18e03b80330f92) (w 0x18c05f84150281 0x9f405940338066 0xcc43e8063801a 0x21f2019c02b0036)) (q (w 0x15dc3c9875b0e6a 0x23a402988eb0c9a 0x3405982eb0066 0xac005804107a2) (w 0x10e43d740778162 0x62042c077001a 0x58402080530176 0x214005802b00ee)))))) (q (q (q (q (q (w 0x3404287b30066 0x6437b802a8033 0x6c3ba40198066 0x34005802b0082) (w 0x8fa03bc0190066 0x2c01580410dee 0xcc56c800d0166 0x1932042c0770032)) (q (w 0x10456c83870442 0x1bdc00c800d01be 0x5cc01480770066 0x5dc0e940a9810a) (w 0x30c42ad85270266 0x267c3a2832d0c6a 0xecc62982750e66 0x1e9424b87910f1e))) (q (q (w 0x2974304864d0076 0x2b6405982eb0116 0x6400680df0082 0xa403b80330dee) (w 0xa6054808502e6 0x640148063087d 0xcc04280df0082 0x27fc09582328053)) (q (w 0xac18480350082 0x2b6400680b30016 0x24343cd890f0aea 0x10201ac0330032) (w 0x2cc005802b0406 0xcc0298035001a 0x99c22740358f36 0x6c3c8803d0e36)))) (q (q (q (w 0x1dd4353864f041e 0x34059804105d6 0xb94019801915b2 0xd401b81310052) (w 0xba4354400d8016 0xac15e800b0082 0x844203800d004a 0x34077401988de)) (q (w 0x25cc33888eb0016 0x218c015801b0032 0xac00d887d0526 0x2f7c4ef400b8032) (w 0x72c2ac400d89fe 0x30416b40198ab6 0x9626781308037 0x1d4a014c7eb11b5))) (q (q (w 0x15c0ac402b860a 0x85c051821703ca 0xcc0358ac48067 0xce26782fd1472) (w 0xbf40b482191589 0xd601984cf00f2 0xad405381390029 0x123410c81bb055a)) (q (w 0xcc03a803504e6 0x4f2019c2fd099e 0xbc40cf80358cd2 0x14da01ac00b006a) (w 0x2c17840318062 0x1bc11b80f8806f 0x1b54243403b817e 0x102c04c8b550c3a))))) (q (q (q (q (w 0x28ec3de403d902e 0x1522020c0210f72 0x2c2a740538016 0x18e005891080af) (w 0x2282035c00b10dd 0x2c476406f8016 0x21600588fa80ef 0x2492051c00b11b9)) (q (w 0x2c48f40a78016 0x2c600588b68153 0x1f3a059c00b1231 0x2c44440bb8016) (w 0x37e00586728197 0x3202076c00b1ae9 0x2c22f40ef8016 0x40600586a481f3))) (q (q (w 0x13ca081c00b166d 0x2c18d411d8016 0x4de00584e08257 0x2cfa09dc00b0b4d) (w 0x2c183413d8016 0x1fe005807e8283 0x2ea005c00b16b1 0x198c0344153934a)) (q (w 0x30e28880c280d3 0x1fca0acc511100d 0x1d2c046415b8bb2 0x57e66b8084811b) (w 0x74a0b0c05b03ed 0x841f5401f803e 0x5ce30f86de82d3 0x2d201fc03f0715)))) (q (q (q (w 0x133c0ae401d803a 0x10602080ba816b 0x70207fc40501fd 0x16bc58a415d928e) (w 0x126024804c830f 0x4c2026c4150261 0x263c09841898836 0x6be1d181308343)) (q (w 0x4c20ddc3a70261 0x12ac09841c3874a 0x74e25681308397 0x4c20ebc4af0261) (w 0x132c09841e58962 0x7fe266813083ef 0x4c2101c4d10261 0x47c0984209896a))) (q (q (w 0x46e08d8130823f 0x4c2107c4b70261 0x48409842118966 0x4c624a81308243) (w 0x109210bc4810759 0x120400a42198902 0x4e2408012802b 0xe3a10dc48109d1)) (q (w 0x12c024421d80b6 0x2ac410f8b288093 0x17f41dc86008097 0x14540dc83c8843f) (w 0x8960cf80368443 0x8ce312849b0edd 0x29624d84050149 0x8d63b680f70ed5))))))))) (q (q (q (q (q (q (q (q (w 0xc1211bc81300dd 0x1bc437983710362 0x198c35c41b186ba 0x2cc2ba80a8847f) (w 0x9c614480ca84cf 0x9ce594804b15cd 0x9d61678ac31351 0x195208ac1150e19)) (q (w 0x99a13bc29d0aa6 0x9e63b3812b0b3a 0x9de36e879104ed 0x155c2aa81130545) (w 0x101428686d10a1e 0xa260eb8a4484ff 0x27a145c11f055d 0x12fc095409f802a))) (q (q (w 0x74c0f2805c851f 0xda420f832a83a7 0x9da0f2c0170a26 0xadc174823904fe) (w 0x167432081f500de 0x15f42bf81c11036 0x4ac085866f03ae 0x9e405980bb0ae6)) (q (w 0x42e1478077092e 0x29420fcc1f907a9 0x42e09585730216 0x75a095c66915e9) (w 0x10b213bc49717ea 0x45624e810d022a 0xc9213cc36d0e11 0x42c133427f86b2)))) (q (q (q (w 0x70e0e185688217 0xfbc2dd8aad1359 0x37406d814084cf 0x9c0ee80c281b7) (w 0x15a40d7805c8187 0x14442f081c283bb 0xa3e2de85088387 0x6ee0dd85170ad1)) (q (w 0x46c0dd852f0241 0xa6624d89d08523 0xd1a14ec1af0add 0x28c03b813b0706) (w 0x310a151c10b0166 0xf3421a42a5962e 0x9642218447177a 0x32a104c04d0412))) (q (q (w 0x314153c06b0526 0xb3c54642098412 0x265c17182e903ea 0x1aa104c1c10412) (w 0xde430a829301ce 0x21420986210196 0x3392073c2250412 0x2ef457681c5079a)) (q (w 0x24c40628bdb03fa 0x39c065829300d6 0x7f40a7826e81cf 0x344153893117b6) (w 0x269a073c22501ce 0x8260738bbd17b6 0x49414b862710d9 0x2f6c12b8c510322))))) (q (q (q (q (w 0x12fc104805901ce 0x269c07340598b3a 0x14941b7815c824b 0x1afc02b84c915b2) (w 0xf341a189d305c6 0x1124135832d0782 0x11840c8814f05b6 0x24c40628471049e)) (q (w 0x167402c82cf024a 0x16c0738225097e 0xd0c25340598412 0x39e174899680b7) (w 0x245202dc0c500b5 0x2c3402f412583b6 0x5c5e4801500ea 0x7941f18216802f))) (q (q (w 0x76e30d848882bb 0x75419e805f0025 0x1044207837a80bf 0x1b0437781eb090a) (w 0x75629185210336 0x21ca0f2c64f1245 0xba446441eb8c9e 0x34c09642099246)) (q (w 0x3b402c881281a7 0x47c2e9405980b2 0x2ea44b7411f8522 0x93e08887ee842f) (w 0x1db44dd82270a45 0x189416786470ae6 0xa442808d1e8523 0x17bc6db8bc88523)))) (q (q (q (w 0x68402b82208557 0x96215ac0ad0c42 0x84c16786470556 0x5c10c80a08557) (w 0x2b415a82590c42 0x191c10982910556 0x23aa00bc2cf00b2 0x962050c8e914f2)) (q (w 0x360405082770156 0x264400b849701f2 0x18943b6876b1326 0x2e8a00bc2cf00b2) (w 0x2cc0e080a90276 0x236451788e88143 0x138a07ccda114f2 0x2fdc0148a5504a2))) (q (q (w 0x26443b689bb01f2 0xe8207cc6250ed6 0x18943b689bb051a 0x295401442138142) (w 0x2b6406a82270a46 0x258c10982cf002e 0x18943b687731376 0xe200bc0590142)) (q (w 0x308c46d82890ae6 0xa602c88eb122e 0xa420284f1122d 0x3e201cc05911d6) (w 0x227c47589170a02 0x23ac01484050072 0x5a014c0591246 0xa5443e401783ee)))))) (q (q (q (q (q (w 0x9d2050c0590073 0xa5443d40d59652 0xa601480a10af2 0x191c57584c500bd) (w 0x15cc0c88b3c80bf 0x2ac5228c0d01f3 0x101438784e3092e 0x18943b689bb002e)) (q (w 0x16401488e911b2 0x72200bc0290dfe 0x2a4059810b026e 0x5c0e0805900ee) (w 0x248c1048a04802f 0x24ba014c0170152 0x26ec2ea85af1732 0x10243b589910eda))) (q (q (w 0x726312876d1376 0x4dc1748cd30fa1 0x42c0e081f500ee 0x5c02c80290392) (w 0xa60eb8646802f 0x5c0e4c8030165 0xae01585ca802f 0x9c0ef82f90b45)) (q (w 0x772104c20303fe 0xe3451741dd8b32 0x15c0dc83e88427 0x180a113c9570342) (w 0x1e5a13bc3f307ae 0x3c413b4291880a 0x31e063860084ef 0x1444104867f102d)))) (q (q (q (w 0x238c45f88ab11ce 0x103407882128557 0x84e19b84e30246 0x22b445487ad10ae) (w 0x464189848a856b 0x166415882af020a 0x24c27142b98aa2 0xae42b483930916)) (q (w 0xae6202855f066a 0xa4400080d31671 0x82415c88d301a7 0x3c2104c2e30aa2) (w 0xcdc51784030246 0x14444ed88f511ae 0x34cc10942b989fa 0x82446087b1117a))) (q (q (w 0x1bb415582b50572 0x16ec147830b0d66 0x26ec17185ab0b6a 0x27b43b686e91326) (w 0x9a104c6250ed6 0x84e2f185e10406 0x9d2155caaf004d 0x192a15ac2cf16da)) (q (w 0x18943b589910412 0xbb417482ef00b2 0x107c310420985d6 0x22fc473855f0a22) (w 0x122c5978a2e8573 0x138c091809301e2 0x10144c08291057f 0xba42a8833703ee))))) (q (q (q (q (w 0x1acc17682ef0616 0x1ba44c989bb0dda 0x235a160c6250eda 0x157c20f82c112ae) (w 0x16d42dd828f0572 0xbbc17482090b56 0x5c2cb8a0505c6 0x6244ab42c180b2)) (q (w 0x101419a82be8313 0x1db44dd86e90312 0x22f44628625066e 0x1bb415c82c10f62) (w 0x16ec147830b0d66 0x154402c85ab0b6a 0xbb417482ef05c6 0x5c2cb8a050412))) (q (q (w 0x66451f4189953a 0x1d34357878d0d56 0x962104c5cd07e2 0x1ac40558945059e) (w 0x18943b689931b02 0xb3c0d242b980b2 0x2b4a15fc945034b 0x6ac1a6841f183a)) (q (w 0x49427f85730682 0x34b415c82bf122a 0x16ac6c0876d1376 0x23c431287730df6) (w 0xa2215fc8e100b2 0xa3409188a5080a 0xefc5e58a548583 0x6944528199015e)))) (q (q (q (w 0x101427181231a5a 0x26ec3eb81f70522 0x23c4312876d1326 0x303445240af80b2) (w 0xe4427180ab003a 0xb04111819102ea 0x16242c38a5506a2 0x13fc4e48af30ae6)) (q (w 0x258c3eb8915024a 0x248c47086250ee6 0x238405782b8803b 0xafc00e80591b02) (w 0x36044788923002e 0x96200ec0590312 0x8640f1856b0c76 0x22946568957043a))) (q (q (w 0xa441048205051a 0xf7414088bb044e 0x26ec3eb85510b56 0x1dac4f687730df6) (w 0x48c47f85110a56 0x264c6c086b10156 0x125c49186250eda 0x238447886e50e1e)) (q (w 0xefc1a78318815f 0xa0c047839306da 0x162407881731962 0x8b400f408f8ae6) (w 0x23c14a85fd167a 0x22944ab821d0432 0x1dcc3ad89bb0fae 0x2ac09188ff0a22))))))) (q (q (q (q (q (q (w 0xa4438784970d62 0x1b94100876d1326 0x23c4312876b119e 0xa0445d8227051a) (w 0x360449188e1015e 0x12ec29d408f80b2 0x2ac402b888d10e6 0x23844ab841f0372)) (q (w 0x23c14088bb0a22 0x18943b986fb002e 0x62400e80591b02 0x2be27f80d6811f) (w 0x101409181f901e1 0xd0406bc35103ee 0x23fc27f876b0fae 0x1dcc37d8963015e))) (q (q (w 0x3c6312876d1376 0x23fc07880d71391 0x245409284ff015e 0x26ec3b587d7011e) (w 0x1dcc4b186fb0eda 0x23c449188e10c4a 0x7446780591b02 0x46c1e3401d8312)) (q (w 0x75c628820303fe 0x3e412e408f859e 0x10c424b80ab0c8e 0x1e44399871114fa) (w 0x35e20182cf0c9e 0x9c169811b1371 0x80c0ff81f303ba 0x662078c5110426)))) (q (q (q (w 0xa4420680f9864a 0x1c4438d8a070862 0x1e4407f834f0e66 0x1bc078864f00e2) (w 0x35e20180bb01ae 0x8944ab80430341 0x1e62021c01700ae 0x10c405589570432)) (q (w 0x100c32787910e22 0x3e2091c08500ee 0x244091806f140e 0x1ccc38884310522) (w 0x1c43c88115069e 0x7d4021864f01ce 0x70405d801701ae 0x21420181370152))) (q (q (w 0x16400e80770146 0x10c0c580628087 0x1dc05180850382 0x14da021c059003a) (w 0x77c013836700ae 0xab408b81190ac2 0x16641588afb055e 0xa440cc40718a22)) (q (w 0x1e4407f87330e22 0x15a402b80308123 0x1c4048864b0b56 0x14440788ab70616) (w 0x1d844bc40318806 0x26ec4c986eb0123 0x16d427f8ab90e76 0xad4037803100c6))))) (q (q (q (q (w 0xbb40fa8b0f15d6 0x10c17182ef05d2 0x2ec00b80850806 0x4dc05481c10146) (w 0xc600e805900ee 0x17841b5814502b1 0x1cb2021c2f9023a 0x1c6021807117de)) (q (w 0x107c0dc8ab1054d 0x7400b822512ae 0x279463e40d78062 0x202073c5b50ae6) (w 0xacc0df85171706 0x17c57584f703b2 0xd540738289148a 0x2ac46b1405f859e))) (q (q (w 0x7dc20286d100fe 0x25e45798191034e 0x19343c88733152a 0x4dc051801700be) (w 0x16d4018805900ee 0x18c27f80a90382 0x10ca02fc01d01ae 0x8f41288197049a)) (q (w 0x1b443ad897915e6 0x1e4c3998711152a 0x16d4202864d0f22 0x17c03781f709fe) (w 0x28c05d80d700c6 0x1dc09b80a90382 0x17e018801d00b2 0x1cec4dd89930121)))) (q (q (q (w 0x8ec11e81ed1392 0x16d4202898709fe 0xad4037807100c6 0x7d45878aeb03ee) (w 0x40417782e905da 0x4dc018805f05c6 0x70405180bb002e 0x16400e80770152)) (q (w 0x32c410180c2802f 0xa45a982d5035e 0x6fa00ec1d70386 0xa61678a45017a) (w 0x200a018c70504ed 0x18943b589911722 0x208c1678ac10b2e 0x1b4065405f859e))) (q (q (w 0x2a456080b300e3 0x17e167805f0382 0x1dac4c88a790dfd 0x2064a28c230c4a) (w 0x70405481870195 0x17c14d80810166 0x21e41748a0480bf 0x1c2048c05f052a)) (q (w 0x2cc05481f505d2 0x66a038c05f0122 0x2461158acf045a 0x2441f985b10bad) (w 0xccc1ea86bd0e0a 0x1d143ad8d3d0fb6 0x1dcc3b582451376 0x18943138c430eda)))))) (q (q (q (q (q (w 0x1b9446785750a02 0x1f5c48e88f11246 0x16412580710382 0x1c602f801706ea) (w 0x7d432884031635 0x1cc09e808500de 0xa92040c08100ee 0x2040e0891d0dca)) (q (w 0x1c602f805900e2 0x1712040c295104d 0x17ec28d83d302ee 0x264404040bd92da) (w 0x2065bb86250ed6 0x1d6c3ed80bd0a45 0x1e3c3c987330e8a 0x1944118806d0f22))) (q (q (w 0x42c1ba824b05d2 0x1cc03b80a90166 0x2040e081f5027a 0x1b602c801700be) (w 0x1b4037813503ed 0x2a4039813d03ea 0x17c03880810382 0xbb40f2405f80b2)) (q (w 0x1b62a8852b0056 0x7940aa803d0259 0xa6c5228289092e 0xc443768c0111f2) (w 0x1b448785c909fe 0x264c16785510f3a 0x2d444c8876d0dd2 0x23e4312876b13da)))) (q (q (q (w 0x9e0ff8026807b 0x34d4475803d00bd 0xf66118a9d00b2 0x3040f582e304e9) (w 0x2704167829704b2 0x2c3a036c0590b32 0x1b45228aeb036a 0x1642a6406d80be)) (q (w 0x1ba44f680d280e3 0x1db43b582eb1326 0x336c3ce86250c9e 0x3c43ce828f0dda) (w 0x16d414d855106ea 0x16d46c685bd0b76 0x1c4312876b1322 0xf402f801700da))) (q (q (w 0x2c3c57582b4807b 0x2a72036c64d05c6 0xad4076403d807a 0x1c602c864f05c6) (w 0x12645b880930865 0xc2c35980310672 0xc62de85bb051e 0xc46158b6d00d5)) (q (w 0xdd41678c51024e 0x1dc20180bb0536 0x1e4438d871100b2 0x1e4c3ad878f0dd2) (w 0x14440f98aeb00e2 0x2a42da806301e2 0x17c01e80850b56 0xc601e80ed002e))))) (q (q (q (q (w 0xa42b987350195 0x71a014c0a90a22 0xebc188809b0dda 0x53404c881680e3) (w 0x12e44c3817d04c6 0x1d6c0148063138a 0x1e443c9871b152a 0x17c125808f00da)) (q (w 0x100c05480bb0536 0x16401e8077010a 0x87c06340298062 0xf401480ec8063) (w 0xa5c14080008053 0x284312876b13da 0x16f42dd852b06ea 0x27043ce80170b2e))) (q (q (w 0x2644214400199ae 0xa400086250ed6 0xa4c0354001953a 0x86405c825a807b) (w 0x15a400e8a470652 0x1ac00d8599196e 0x1bc4ab80cb0526 0x16d4031851104e2)) (q (w 0xa402f80590b56 0x95a00dc0010152 0x5cc19482d513a6 0x7410c87990172) (w 0x9e200ec51112ae 0x181437583f3048e 0x18c27f84b90352 0x87c0358573003a)))) (q (q (q (w 0x8bc14987350c02 0x2a543ad80ed0196 0x19443c8878f0f26 0x2140fa84030036) (w 0x405d80a900ee 0x5c1ba80590052 0x2ddc0e0400180be 0x2dac39640018002)) (q (w 0xbe4396401b86ca 0x144400d401d81aa 0x4340ed401b853e 0x6c411483170062) (w 0xa612382450366 0x2e9a018c3d90909 0xa601880290222 0x2714123824d0092))) (q (q (w 0x1ba43ad89db1396 0x1e4c3998a950da2 0x21e432887910f1e 0x112c1ba85b5003a) (w 0x101400d888309fe 0x204c0fb8b7710fa 0x16414a8281044a 0x165c00b800100be)) (q (w 0x1ccc126802880db 0x1e4c3ad878f0dd2 0x1e4454a89c51396 0x91c20285b50ca2) (w 0x69c0248ab1007a 0x2a54368875b138a 0x19443c887930e66 0x7dc00e840503ea)))))))) (q (q (q (q (q (q (w 0x16d427f827100de 0x894130801b00c6 0x2ec0e080a900ee 0x17c000844b00da) (w 0x600b837500b2 0x204a00bc50111d1 0x331a00dc0010b3a 0x2e9a00ec405093a)) (q (w 0xccc0b48113093a 0x42ce80ec8053 0x61439740018036 0x1d442908247093a) (w 0x10142838a8b066e 0x12602c84928037 0xacc1808013013d 0x2bac0fd83ff18d2))) (q (q (w 0x198c01282cf0c86 0xfcc04840138d7e 0x189c0fc86bd0e0a 0x290419982010a02) (w 0x16c44dd875b1732 0x8d43b687730ed6 0xa0428087ad0c4a 0x127424c8cd51a3e)) (q (w 0x55c35f85730496 0x16743318a710026 0x40128049080a 0x1db412a825a80bf) (w 0x347c31386250322 0x10142ce805f19aa 0x12600080250092 0xaec1858c130649)))) (q (q (q (w 0x66c00f81130d7a 0xed41cc8397039a 0x156c39a851b036e 0x1d143ad8a41185e) (w 0x1db43b989bb0db6 0x2c7431383490c4a 0x943dc88e911d6 0x2934537405f8b56)) (q (w 0x140407b849d085e 0x264c4c08405122e 0xccc281406d804a 0x310c520819b048e) (w 0x1cd411688850c4e 0x944c084050496 0x1d6c100806d0bfa 0x1dcc3b589bb1326))) (q (q (w 0x17c20286250eda 0x17e2d5824b004a 0x1a411f85e90605 0x12402f806880db) (w 0x164538801302ae 0x1afc2b9859d0cc6 0x433184c30002 0x12633184c28027)) (q (w 0xfe401f834d1565 0x2142028453079a 0x28c029813d0cc6 0x9403485ab0036) (w 0x15cc031808d03ea 0x1dc02480b30d7e 0x167400980590176 0x4e000822500da))))) (q (q (q (q (w 0x4c57580511b59 0x2009c0010d7e 0x4e009801b89aa 0x4c3b340499026) (w 0x93c00e801880a3 0x1d7c36e87470e1a 0x8e420280bb0206 0x42c059813d0036)) (q (w 0x1a42f881f50b56 0x12403b8051011a 0x4c11b802500b2 0x1b3c2ad40018002) (w 0x6620984368027 0x3b200dc12f0ed9 0x6c312401d9026 0x46c572811e8037))) (q (q (w 0x14625182848093 0x21c1a9820d0055 0x2644205864f0c96 0x7c41c0405393da) (w 0x16609985230776 0x14441fe85430319 0xef4325405f8b9e 0x102c043899100a6)) (q (w 0xaa034c9ed1322 0x192c425808712d2 0xae4f689910816 0x148a036c1c30541) (w 0x1be2c8863503e2 0xa1a039c5910291 0x2bf4344878f02f6 0x236000888a8103)))) (q (q (q (w 0x29a047c00105bd 0x406f40918002 0x2660008d308127 0x3ba04fc00101e5) (w 0x439240a18002 0x2f60008612814f 0x32fa060c00101c5 0x431e40c38002)) (q (w 0x1240ff82aa8003 0xbec65e40c78406 0x11a4067822281a7 0x35617d80ea819f) (w 0x9a06bc2c31851 0x1e3403540278406 0x92c00e40df810a 0x74236818081c7))) (q (q (w 0x3ae4fc87b881cf 0x22f2076c4d3137d 0x231a077c8bf068e 0x23aa078c01d13ee) (w 0xd12079c7cb0036 0x33442248099063e 0x7423880c517b6 0x23c43f388be8133)) (q (w 0x16c02e40f78936 0x86a02dc01d0982 0x238a03ac07900ea 0x14e46888f100a6) (w 0x3e645e865b117d 0x110401d84bd02b9 0x742098d2308ba 0x3fe6c087de8077)))))) (q (q (q (q (w 0x18d457182bd01dd 0x3be37b89bb133e 0x4a2046c2950119 0x12c396410d8f3a) (w 0x9ac03a8ae68097 0x7f40c18cef009a 0x3145ed89310f32 0x29dc0394075803a)) (q (w 0x21e443e831117e6 0x275414a879d108e 0x1dac4c8899f1326 0x285c0a986250eda) (w 0x12c66b8075011a 0x4460cf89a716ee 0x14c0348b61019d 0x35c09788e311a2))) (q (q (w 0x1dac4c9899f01d6 0x17dc07c86250eda 0x269a029c1110a56 0x58c0e8406984e6) (w 0x2b42a1815b005a 0x6ec05c40d7803a 0x9bc07d8ae50372 0x1840b680e502d6)) (q (w 0x3bc2e781ff03a2 0x8c02986250eda 0x23407a8b7701ae 0x44403489a700ea) (w 0x38407e4053803a 0x67a034c01d0172 0x255c078405380a6 0x11241c284fa81af)))) (q (q (w 0x14c0498475154e 0x23c09f80c3018a 0x269c5ed893103fa 0x2f6c0618099003a) (w 0x23e00e89a71262 0x24e04682950345 0x5fc068897f1015 0x6e4135826f1a82)) (w 0x4cc4010342 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917037),(2,56826565841011078619315151099922628612),(3,1787965339641208836),(4,7707630123939681408462028804554756),(5,1053968765165699183),(6,4612194981815633010738),(7,9408767322481753350302),(8,14943574136288721600516),(9,33249445018061265269309482),(10,878288799226093659),(11,128657088340052),(12,1040449725718241429),(13,4612231004015783247876),(14,180),(15,22971509232241996432949276),(17,1638537),(18,2089050),(19,1425498),(20,57490956727444322620101977985633107972),(21,124826276852666623742140503),(22,72846340961487381234901150),(23,4686036006804161994756),(24,12765561280206010441799),(25,140203437547703),(26,17114734827),(27,1491064),(28,14228070484),(29,70730683811608891829551195),(30,10201530409),(31,1044949476249747652),(32,117661972004869),(33,71032915266500453622800504),(34,1531292598487629901),(35,563012081935884361),(36,1085496715363180634),(37,14429905049),(38,14295916634),(39,1842014031989407748),(40,68726054101069),(41,139654151487609),(42,1711436585126027349),(43,16108036296),(44,881445952584301073411971981316),(45,959377233092509849),(46,13691617436),(47,1085497268340842697),(48,5152313940969350606445128260706462),(49,15436021862),(50,948299853193820267744699162628),(51,1085494518219350199),(52,7969867227241416745113),(53,10201530392),(54,8707921675709484089434),(55,1711563579859943469),(56,258917621653403685960356393175728426092663372568051716),(57,1769983380348436484),(58,9371909876875181613209),(59,14228062292),(61,208915598581789),(62,563012082405703748),(63,102266796179507),(64,6044472531907621290990120382971948),(65,118211795583124),(66,14362280022),(67,14094852773211485650975),(68,1540287703517159497),(69,572017632728244265),(70,1015929),(71,139652272439417),(72,1015928),(73,131956831412345),(75,309508586679007398065590206468),(76,846827762184091760825645875287),(78,8456454184),(79,16108044397),(80,139654084739192),(81,13422755912),(82,126039298403474342845046869),(83,1144046262184214612),(84,16107110512),(86,127008828203161),(87,886472674627851054566368518217),(88,12214796342),(89,15704457322),(90,9408686257138436579481),(91,10182836931263069331474),(92,873797844385079445),(93,983045),(94,1144046262184230998),(95,14295916706),(96,72544330885527007770771653),(99,1085496715363410010),(100,69827377897531),(101,983080),(102,918837140468826260),(103,960756323050486436711566114820),(105,102816619421849),(106,118210050842783),(107,15385625004448892821562),(109,297131906443057227474093228055),(111,12618536800308528111647),(113,53),(115,120960574890146),(116,441402797100253206),(117,186931339755525),(118,118210319147166),(121,72543371159381484723986456),(123,115461787674051914609959003),(125,87971199107220),(127,107603769945650315461116029),(128,139650191523903),(129,15533122346360974778418),(131,126452293746778),(132,1022658461473636684649176801284),(133,15704457325),(134,8458710699116307488826641302650884),(144,873801142919979098),(148,69293758047160790948467845551450456068),(149,17114734775),(152,990907380299677786),(157,116561655300165),(158,15704457315),(160,36270652577777240387076114),(161,63478344428853673645614443581560569860),(166,163425616602537183590800834564),(167,11544092837),(168,15827585656013958889494),(169,14227791877),(175,1753174),(176,842272647731691668),(178,1044962120432115823),(181,6752323569931961704584),(183,215529915670631),(184,208922913775675),(199,14021128846213328314451),(207,1491065),(208,14161297498),(212,1612349146650714147),(213,1071986469458370723),(214,69825900961833),(215,129206375243866),(218,12818833529),(221,1071986469458436186),(222,100067236438181),(224,17046683768),(226,990909029164458132),(228,1917034),(229,14832803930),(231,4036588706510639401915147547395314026906009604),(232,1040444776372428953),(233,14832468058),(234,32522269606550203146836268656021762879275502157828),(243,1342104578082299938),(247,188029843759191),(250,12483231802),(251,1761370),(255,1695834),(259,572004986935042073),(261,68726389317673),(263,121510330343514),(264,121510330736730),(266,107603031922717144818294820),(267,71939757200665364160536739),(272,127558852468899),(273,1747438439814627332),(274,182),(281,563016481123295317),(292,1769956437951479812),(297,572025879736967209),(306,17114652855),(307,572019282331426889),(308,1860056470931546191),(313,1144032515335839897),(317,572025879401054268),(319,117571836378654073933676548),(321,1783467236833591300),(325,855787295844065370),(332,4612172461069321281586),(334,8707921672961913077850),(337,8634031099576289296471),(339,1245304),(340,1071985917353828522),(360,1823999633479925764),(371,1805985234970443780),(378,563009331613106212),(379,1720504262822486143),(389,213860246470686),(391,217708537167902),(392,215509513912350),(407,129207784612002),(419,1603340848153141321),(441,195721459228708),(461,1486237360290619461),(506,63478344428853673424253514696039317508),(524,13578415989046484197455),(541,3984938119419493163028),(575,208922913775708),(583,918837140468916378),(584,1062978718233084067),(596,14228570196),(604,1612349146651091011),(608,14832804012),(612,8560329698827304501431),(621,2089134),(627,129208120172757),(634,60153611234756722313895573175625154594),(653,1657386792662163501),(665,9408911463508352622755),(709,1711436585461522509),(713,7708226811039650114531746854019076),(715,16107118704),(721,8781708649255744790698),(736,1612347497383321641),(749,132507192058014),(754,140203773485214),(770,13208440770560141221967),(774,210015244656687),(835,4612194985665668808784),(844,119988027662287466500734994),(872,231453774987314),(882,117661972283475),(883,3383643),(884,3416411),(886,3219787),(891,15704498285),(893,3481929),(904,3449173),(909,3449175),(921,3449189),(922,1657386792662171689),(930,3416427),(932,3481963),(933,17114734779),(941,3481969),(943,227055728476210),(955,873798943896707223),(965,572019282465882153),(972,12148031636),(974,25636626463),(987,4612194985665668538409),(1000,195720318378052),(1005,195720251088973),(1007,13135225823437870047300),(1011,25636626491),(1029,1071983718196240547),(1061,1860056470931521615),(1063,103912238424172),(1176,117110136406169),(1195,15772475602),(1197,3481957),(1201,3481959),(1206,1630365194897940522),(1211,195720318345252),(1217,1540287703248683087),(1224,3383679),(1225,3416405),(1231,3416445),(1233,69827377725499),(1235,1245305),(1245,3416421),(1258,210015244574799),(1261,23892639749),(1263,208915598811195),(1264,13208364209366475923529),(1270,3383639),(1273,25636626487),(1278,131407411994782),(1280,544986138151632964),(1282,8523817022),(1285,1058449279075770522),(1291,15436030054),(1294,68727597662268),(1295,68727597793372),(1301,208915598762076),(1315,1400997),(1331,486442641329111076),(1335,66527702040612),(1337,1531271707766530077),(1342,1531274456680013892),(1351,572025879401300023),(1354,3449191),(1365,563012083210747952),(1367,1058448729051619482),(1368,118209782268057),(1378,140200283398310),(1383,1657386792527724585),(1384,140200014897318),(1388,15705358435),(1394,132507057873052),(1406,210015244607591),(1428,118210252169369),(1457,1603350193733214249),(1467,17046683769),(1469,188022327517254),(1474,1896066026765459524),(1476,13624737989),(1481,8117526774615043907737),(1482,120960709206164),(1484,1603343596932210761),(1487,486442641329258546),(1491,1558296054712672282),(1511,209464213651524),(1517,117110606307481),(1519,209463542431794),(1524,13135613063733839470612),(1528,68727597793340),(1529,208915598770235),(1538,8707921675162345595042),(1555,13577366650333441122352),(1560,25502392365),(1567,1144046255204180077),(1573,23891640325),(1578,3137883),(1582,112162871140533),(1596,124808261599429),(1605,4612172461069388365874),(1612,69827377856571),(1613,572025879535640668),(1614,572025879535648827),(1615,1711499812279394396),(1619,1080966173539901532),(1630,104465886863513),(1640,990909030104211609),(1643,14362288214),(1706,1711499815500619836),(1748,1657386792662163497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476097 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x21c04c814301ad 0x26444f68c9f01ee 0x1db43b5884b133e 0x335c31281530806) (w 0xe42cb808d033e 0x14c5bb8093011e 0x14e0cf89a704e6 0x8650080210035)) (q (w 0x4046884f17b5 0x23e00e8053006a 0x404682330049 0x23c01c8053006a) (w 0x53c56884da8003 0x3144988799033a 0x23e00e819f00a6 0x23c01c849b194d))) (q (q (w 0x14c012808d0002 0x6d41574001934e 0xa72029c0010092 0x282c28c8c5d0b2a) (w 0x1bdc5f8408f83c2 0x74024808e8133 0x9c0d7848e811f 0x162061c1a10262)) (q (w 0x8200bcc4b002e 0x6c4784021880a 0x4840b040598fae 0xcfc02e80cd033a) (w 0x2e4c222820f0422 0x74062804d08ea 0x2b4069802c80bb 0x23c04c40cd8a86)))) (q (q (q (w 0x45ed8799056e 0x7204cc01d018a 0x23c06140cd819a 0x17c37b408f8092) (w 0x43450b405f8ae6 0x2b645f8813300de 0x267c00080c70dee 0x1dac4c8877312c6)) (q (w 0x18943b689bb13b6 0x11fc15b805280df 0x267c0378053943a 0x13d2037c6250eda) (w 0x29bc2e0839b0326 0xa6c37b891d0fbe 0x1dcc4b187450002 0x1db44dd8b6309fe))) (q (q (w 0x1c0c36680c70c4a 0x2d8c02782d11306 0x23fc48a807b008a 0x1bc44688f10dca) (w 0x264c4cf89ed13b6 0x18943b6876b1376 0x402e81f7019a 0x176047801c808b)) (q (w 0x16a022c045033d 0x24c45ed81fd059a 0x126c01c405b803a 0x2ca406a80ec80df) (w 0x2644094408f9562 0xb1c17782c912c6 0x239c3b687730ed6 0x6c3128a1d140a))))) (q (q (q (q (w 0x16407a806f0082 0x4066805b011e 0x6e0cf804501ea 0x18943b6899f00a5) (w 0x9a404383f48083 0x2ac5f488d311b2 0x8540c881f104be 0xadc4f68991031e)) (q (w 0x1bdc31a8017003a 0x26ec0008041018e 0x264c075876b133e 0x3fa00bc6250eda) (w 0x1db44dd8017018e 0x40fb80990c4a 0x1bdc17a40178036 0xcb45c483cd0922))) (q (q (w 0xadc62e84c10892 0x1e640c88a4703fa 0x314238893117b6 0x1bc020c01d0002) (w 0x1140108038808b 0x6c00b804101ea 0x72c0268cd0802f 0x5c0cf401b803a)) (q (w 0x1d2c0004017811a 0xb2c00e4017802e 0x11607180b68043 0x72026c2570039) (w 0x38c34c4053818a 0x1be62e801c80b3 0x7a047ccd10039 0x5ac00e401f81c6)))) (q (q (q (w 0x2ae05c801c8133 0x7205bc9310039 0x38c0a640b997b6 0x2d605a801c8187) (w 0x752056c0ad0039 0x6400e40c581c6 0x7620c85928033 0x1b62b9806d013d)) (q (w 0x20c063c0210171 0x3ca041c00100a6 0x7dc00b80f50b0a 0x126c25440d18106) (w 0x12c0fb8083143e 0x24c61f408381a2 0x16c0204093802e 0x145c3bb40418002))) (q (q (w 0x32f42f281ab180a 0x67c56282fd04da 0x5c000809f0126 0x264408640938ae6) (w 0x1dac16382c912c6 0x18945f8876d0ee6 0x5c49187cb121e 0x183404b409f8126)) (q (w 0x100c1348087810e 0x29cc3b589ed1322 0x162c0498bf11326 0x25e312876d133e) (w 0x24c00b8233014d 0x274057801c81a3 0x258c04f8097020e 0x26ec4cf875b0df6)))))) (q (q (q (q (q (w 0x54c312876d0ee6 0x5c01280bd014e 0x7602080930106 0x24e00e804101a1) (w 0x2abc05a81390029 0x179429984db0eee 0xcc17e826d197a 0x74049819f002b)) (q (w 0x162c043401d8002 0x26444f6826914e6 0x1db43b58993133e 0x54c312840317e2) (w 0x24e00b8596810f 0x57a04bc01b0071 0x24c00d80870106 0x5c0368b77012e))) (q (q (w 0x400e80d3004a 0x16140494001833e 0x5c1198038802f 0x604680010082) (w 0x5e01081d90565 0x74a000c001134d 0x5e024805d002e 0x144419782171015)) (q (w 0x645ca401d89ce 0xe600080908033 0x326a020c0010175 0xe40e080b30016) (w 0x91413f40498002 0x40c1118b7b048e 0x16442c784a50e36 0x1f9c64c89a30f22)))) (q (q (q (w 0x21403184ff0382 0x7d401c80010082 0x12c03a80770002 0x2fca02ec001044a) (w 0xf2036c039179e 0x17600080cb00ba 0x14b2025c04b0449 0x1e3c54a86e90062)) (q (w 0xc64ea85c70f22 0x12e000804b054d 0x6e000801b054d 0xb44040c6cd0101) (w 0x12401c8041094a 0x2c065820b00a2 0x1dc00b80b30216 0x18c27f81c10036))) (q (q (w 0x401c805d0536 0x20e10383108037 0x104035808500e6 0x20a043c0010072) (w 0x403580850816 0x39c04480a28107 0x1df438d899105ee 0x22600080850f06)) (q (w 0x128424f82490105 0x21a041c0390082 0x20c31986370592 0x21420585c70b92) (w 0x401c80891862 0x78402d82a8810f 0x14c0478449017e 0x31c260408988e2))))) (q (q (q (q (w 0x315432740898112 0xab408282e3090e 0x130401081d90566 0x16ac0448087092e) (w 0x404281c10816 0x1ac0b381508043 0x16c08780d905de 0x181405180c300e2)) (q (w 0x27840d484b90a5a 0x1e5454a86d10dd2 0x192c04587910f1e 0x154406581ad0042) (w 0x704205829b09fe 0x860208001010a 0x267c61880110101 0x42c0058afd0f1e))) (q (q (w 0x18c27f80210166 0x70400d805d0536 0x401c80410096 0xe7400180588017) (w 0x1b9c5d384850136 0x1bb43c1877d0206 0x193c0b7830f0012 0x102c03189f30f3a)) (q (w 0x104000849b010a 0xd6422a40038072 0xc44381814b073a 0x2e9c2428073009e) (w 0x267c374805500f6 0xc3c8878f0e36 0x82c0d680510062 0x126c02485510196)))) (q (q (q (w 0x6c205800b00ee 0x17414d804b010a 0x1040e0806309fe 0xda001c0010072) (w 0xe00080030256 0x26112827300e9 0x1124085832d05e9 0x6442ed84bd003a)) (q (w 0x2dc06982b700de 0x14c001805b0172 0x894000803908e2 0x4ac11240098012) (w 0x2600082a70012 0x6431084bd18f1 0x592005c4130076 0x5b40348c9d06c2))) (q (q (w 0x334110802d03ea 0xc2a1847b015a 0x5c2008c0010072 0x4f40fa807f17be) (w 0x17c00882248033 0x401281c10006 0x6ec05540118072 0x3ec1378ae50372)) (q (w 0x184072816d0132 0x5c0ff802303a2 0x5e00180250b9e 0x1e143568c3105cd) (w 0x12944ad8095008a 0xd1c5cf80510876 0x2cc085813d0546 0x4ec20180f5002e))))))) (q (q (q (q (q (q (w 0x2403b80110146 0xe402081f7010a 0x415382250002 0x29f4015870c8023) (w 0x10c1394017810a 0xf200dc0011652 0x6c00b401d8002 0x32c02f813b003a)) (q (w 0x42c2bd82650382 0x126c001852b0bee 0x400480770022 0x19c00140178072) (w 0xff40f7803e8037 0x1c4438d8a7d065a 0x1dc24d86330f06 0x21400185430012))) (q (q (w 0x4400d80390002 0x2e143c1401b802e 0x4ec03b849b0c66 0x2400880170036) (w 0x1e3a00bc0390002 0xe403b89f3014a 0x42c28885cf0002 0x70405880090022)) (q (w 0x2a3c0008003002e 0x2403b80110936 0x400b81c10162 0x1d2c00c40038072) (w 0x101400b8003006a 0x400480770022 0x405440038072 0x135405040098006)))) (q (q (q (w 0x1da008c0030002 0x6441da80b70052 0x1b9c4bb8b63159e 0x91c12287330eb6) (w 0x343c187850efa 0x540fa89df00da 0x32c03184ff0b0a 0x9400880850816)) (q (w 0x2402080010142 0x32c01e80030072 0x1212006c2250002 0x4601c849b080a) (w 0xe200ac52b0019 0x70200bc0090b0a 0x2400081f50192 0x77c01340198072))) (q (q (w 0x6e00685110b46 0x27f455582b70515 0x32c117801b0b56 0x400680090072) (w 0x89417c80268037 0xcba00dc0190036 0x139c042806505ee 0x7040658511084e)) (q (w 0x400683750032 0x6602080090072 0x1dc00d802f0381 0x2402080390032) (w 0x13244ab40198002 0x11c03b401d801a 0x15c051801d0043 0x4001801b0032))))) (q (q (q (q (w 0x71200ec0090072 0xb1c060808300a6 0x9ec2d585bd092e 0x99c080878b151e) (w 0x1614065851109ce 0x6c00c80a30382 0xe4001801d0162 0x8400680010012)) (q (w 0x2400c80a30036 0x3200cc0010072 0x32c13e80b104ca 0x72400cc0010032) (w 0x70412980ca8037 0x400d80090072 0x132010c025003b 0x1e41b1853f037a))) (q (q (w 0x14541858147001e 0xb1c01980e7019e 0x7d424b84a1056e 0x16ac4ef8a2b1aaa) (w 0x7400685b30b62 0x10401c80210036 0x2400180010032 0x64405b82a6801f)) (q (w 0x3c3c1873306e6 0x3e000801b0072 0x32011c1950195 0x2e00c80210016) (w 0x1f44198800701d1 0x8404280a3027a 0x400b801b0082 0xd3c003400d8032)))) (q (q (q (w 0x1cbc4f6875f08aa 0x2c418580dd001a 0xb1c01982230506 0x35540fa84a1093e) (w 0x16c409e89df1456 0x21420580a30b66 0x84020800f0016 0xe400c801d0002)) (q (w 0xe004801b0006 0x91c05b80df0281 0x842d985b103ea 0x1e004801b0002) (w 0xcc05880db089d 0x6440bc8331000e 0x1c6c36883730fa2 0x102c00187830e66))) (q (q (w 0x3c051800b010a 0x842d985b1027a 0x6c00c801d0002 0xe0048039002e) (w 0x7d412380230051 0x104010800102f2 0x36c0028010800f 0x1c01980b10486)) (q (w 0xa640bc804b010a 0x1c6c20285b30b62 0x1f6c5cc877d0dce 0x11fc3c1873306e6) (w 0x4f424d807d0666 0x10400a800300ee 0x6400e80010042 0x6c00480170072)))))) (q (q (q (q (w 0x7d43db80ca8007 0x2401c80010006 0x73c3e84005802e 0x2aac3998745058e) (w 0x1cd411787590eae 0x90c120829b0006 0x127c25080330162 0x5c004801b0082)) (q (w 0x6400080210072 0x400280cb003a 0x36a428d80c4800f 0x1df4399875b0dce) (w 0x1c23f87830f0a 0xdd4001813d0482 0x1401980b1084e 0x2402080170042))) (q (q (w 0x400c80390036 0x36a400f400b803a 0x128424f800d82ee 0x322c53381e90eb2) (w 0x4f400580130da2 0x12c042840b0006 0x8401c801b0012 0x2e00c8001002e)) (q (w 0x79c05881090d95 0x5dc002829b0066 0x1d241b98c2712da 0x1e143be87330eb6) (w 0x126c23f807d0f06 0xc09e800b00ee 0x10402580850816 0x2400c801d0002)))) (q (q (w 0x1601080390036 0x299c0f487590019 0x127c00380130da2 0x102c001813d0942) (w 0x6c004804b010a 0x40108039002e 0x1c6c22640078032 0x1a1c03e878306ee)) (q (w 0x14051800708fe 0xc02580850816 0x5c0048021027a 0xc80010072) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476097 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3961,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1103 70),Z2064,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4039 u84 84),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 (R u28 Z1382 28) 32),Z2276,Z3325⟩,⟨⟨(R Z578 u92 92),Z4134,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1576,(R u57 (R u50 Z2493 50) 57),Z3663⟩,⟨(R u1 Z811 1),Z1828,Z2761,Z3875⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3981 u84 84),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1155 71),(R u121 Z2107 121),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z403 65),Z4060,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1452 u61 61),Z2339,Z3384⟩,⟨⟨Z625,Z4163,Z625,Z625⟩,(R u65 Z1676 65),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3733⟩,⟨(R (R Z894 u84 84) u114 114),Z1883,(R Z2800 u114 114),Z3902⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4003,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u57 Z1231 57),(R Z2164 u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z459,Z4080,Z459,Z459⟩,Z1490,(R u112 Z2368 112),Z3495⟩,⟨(R u70 Z676 70),Z1724,Z2678,Z3791⟩,⟨(R Z948 u84 84),(R u70 Z1938 70),Z2819,Z3922⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4020,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1322,Z2253,Z3292⟩,⟨⟨Z501,Z4112,Z501,Z501⟩,(R Z1533 u96 96),(R u111 Z2422 111),Z3596⟩,⟨(R u111 (R u71 Z730 71) 111),Z1775,Z2730,Z3835⟩,⟨Z1048,(R u71 Z1997 71),Z2844,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3969,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1122 7),(R u57 Z2074 57),Z2903⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4045 u84 84),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 (R u28 Z1386 28) 32),(R Z2301 u61 61),Z3333⟩,⟨⟨Z584,Z4138,Z584,Z584⟩,(R Z1583 u96 96),(R u57 Z2502 57),Z3691⟩,⟨(R u65 Z830 65),Z1841,(R u50 Z2766 50),Z3879⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3985,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u32 Z1172 32),Z2122,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z417 u89 89),Z4065,(R Z417 u89 89),(R Z417 u89 89)⟩,Z1462,(R Z2353 u48 48),Z3390⟩,⟨⟨(R u6 Z635 6),Z4167,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u65 Z1684 65),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3749⟩,⟨Z902,(R Z1900 u69 69),(R Z2805 u114 114),Z3907⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4007,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1237,(R Z2169 u122 122),Z3211⟩,⟨⟨Z468,Z4086,Z468,Z468⟩,(R u32 Z1497 32),Z2374,Z3519⟩,⟨(R u7 Z688 7),(R Z1744 u114 114),(R (R Z2695 u84 84) u114 114),Z3806⟩,⟨Z1013,(R u70 Z1947 70),Z2824,Z3930⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4026,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1365,Z2257,(R u112 Z3298 112)⟩,⟨⟨Z516,Z4118,Z516,Z516⟩,(R u32 Z1538 32),(R u111 Z2434 111),Z3623⟩,⟨(R Z761 u48 48),Z1786,(R Z2747 u125 125),Z3854⟩,⟨(R u6 Z1063 6),(R u71 Z2003 71),Z2849,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3973,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1139 71),(R u57 Z2083 57),Z2909⟩,⟨⟨(R u1 Z370 1),Z4049,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u28 Z1390 28),(R u111 Z2315 111),Z3341⟩,⟨⟨Z596,Z4155,Z596,Z596⟩,(R (R u32 Z1611 32) u64 64),(R u121 Z2525 121),Z3710⟩,⟨Z845,Z1851,(R u50 Z2771 50),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3991,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1193,(R (R Z2141 u44 44) u58 58),Z3158⟩,⟨⟨Z434,Z4071,Z434,Z434⟩,(R Z1478 u125 125),(R u112 Z2359 112),Z3441⟩,⟨(R u6 Z651 6),(R u50 Z1696 50),(R (R Z2618 u52 52) u59 59),Z3776⟩,⟨Z911,(R u6 Z1912 6),Z2809,Z3911⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4011,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1277,(R (R Z2194 u44 44) u59 59),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z474,Z4102,Z474,Z474⟩,Z1516,(R u112 (R u111 Z2412 111) 112),Z3553⟩,⟨(R Z709 u47 47),Z1749,Z2700,Z3824⟩,⟨(R Z1027 u5 5),Z1952,Z2834,Z3934⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4030,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1373 u92 92) u123 123),(R u112 Z2262 112),(R u112 Z3307 112)⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,Z1547,(R u112 (R u111 Z2466 111) 112),Z3644⟩,⟨(R Z786 u96 96),Z1797,(R Z2752 u125 125),Z3861⟩,⟨(R u6 Z1074 6),Z2023,Z2855,Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3977,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1148 71),(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z382 1),Z4054,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u28 Z1395 28),Z2334,Z3376⟩,⟨⟨Z612,Z4159,Z612,Z612⟩,Z1661,(R u121 Z2532 121),Z3718⟩,⟨(R u50 Z863 50),Z1869,Z2787,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3995,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1223 57),Z2152,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z450,Z4075,Z450,Z450⟩,(R u32 Z1482 32),Z2363,Z3469⟩,⟨(R u70 Z667 70),(R u50 Z1710 50),(R Z2642 u123 123),Z3784⟩,⟨Z939,(R u6 Z1921 6),Z2813,Z3917⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4015 u84 84),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R u111 Z2214 111),(R u111 Z3247 111)⟩,⟨⟨Z487,Z4108,Z487,Z487⟩,(R Z1528 u96 96),(R u112 (R u111 Z2416 111) 112),Z3589⟩,⟨(R u71 Z723 71),Z1760,(R Z2721 u61 61),Z3828⟩,⟨Z1039,(R u7 Z1971 7),Z2838,Z3938⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4034 u84 84),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u28 Z1378 28),(R u112 Z2266 112),Z3319⟩,⟨⟨Z555,Z4128,Z555,Z555⟩,Z1571,(R u112 Z2477 112),Z3654⟩,⟨(R u1 Z800 1),(R (R Z1820 u44 44) u52 52),Z2757,Z3866⟩,⟨(R u70 Z1091 70),(R u112 Z2048 112),Z2862,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3962,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1105,(R u57 Z2067 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4042 u84 84),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u28 Z1383 28),Z2294,Z3327⟩,⟨⟨(R Z579 u92 92),Z4135,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1578,(R u57 (R u50 Z2496 50) 57),Z3670⟩,⟨(R u65 Z821 65),Z1837,Z2762,Z3876⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3982 u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1156 71),(R u121 Z2109 121),Z3052⟩,⟨⟨(R u65 Z405 65),Z4061,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1454 u61 61),Z2346,Z3385⟩,⟨⟨(R Z627 u69 69),Z4164,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u65 Z1679 65),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3735⟩,⟨(R (R Z895 u84 84) u114 114),Z1886,(R Z2801 u114 114),Z3904⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4004,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1232 57),(R Z2166 u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z460,Z4081,Z460,Z460⟩,Z1491,(R u112 Z2369 112),Z3496⟩,⟨(R u70 Z677 70),Z1730,Z2679,Z3801⟩,⟨Z952,(R u70 Z1940 70),Z2820,Z3927⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4021,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u28 Z1324 28),(R u112 Z2254 112),(R u112 Z3293 112)⟩,⟨⟨Z503,Z4113,Z503,Z503⟩,Z1534,(R u111 Z2424 111),Z3613⟩,⟨(R u111 (R u71 Z732 71) 111),Z1778,Z2736,Z3837⟩,⟨(R Z1051 u69 69),(R u111 (R u71 Z1999 71) 111),Z2845,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3970,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1127 7),(R u57 Z2076 57),Z2906⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4046 u84 84),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 (R u28 Z1387 28) 32),(R (R Z2302 u47 47) u61 61),Z3335⟩,⟨⟨Z587,Z4139,Z587,Z587⟩,(R Z1584 u96 96),(R u57 Z2503 57),Z3696⟩,⟨(R u65 Z834 65),Z1846,Z2767,Z3880⟩⟩,⟨⟨⟨Z88,Z3986,Z88,Z88⟩,Z1176,Z2124,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z421,Z4066,Z421,Z421⟩,Z1468,(R u112 Z2356 112),Z3413⟩,⟨(R u6 Z638 6),Z1687,Z2594,Z3756⟩,⟨Z903,(R Z1901 u69 69),Z2806,Z3908⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4008,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1269,Z2170,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨Z469,Z4087,Z469,Z469⟩,Z1512,(R u112 (R u111 Z2409 111) 112),Z3521⟩,⟨(R u7 Z697 7),(R Z1745 u114 114),(R (R Z2696 u84 84) u114 114),Z3818⟩,⟨Z1019,(R u70 Z1949 70),Z2829,Z3931⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4027,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2259,Z3301⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,(R u32 Z1541 32),(R u112 (R u111 Z2462 111) 112),Z3625⟩,⟨Z766,Z1789,(R Z2748 u125 125),Z3858⟩,⟨(R u6 Z1067 6),(R u111 (R u71 Z2004 71) 111),Z2850,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1142 71),(R u121 Z2093 121),Z2910⟩,⟨⟨(R u1 Z373 1),Z4051,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 (R u28 Z1392 28) 32),(R u111 Z2317 111),Z3372⟩,⟨⟨Z599,Z4156,Z599,Z599⟩,Z1640,(R u121 Z2528 121),Z3712⟩,⟨(R u50 Z849 50),Z1852,Z2781,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3992,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1210 u84 84) u96 96),(R Z2142 u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z437,Z4072,Z437,Z437⟩,(R (R Z1479 u89 89) u125 125),Z2360,Z3443⟩,⟨(R u6 Z653 6),(R u50 Z1701 50),Z2623,Z3778⟩,⟨Z919,(R u6 Z1914 6),Z2810,Z3912⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4012,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1294 u58 58),(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z478,Z4103,Z478,Z478⟩,Z1517,(R u112 (R u111 Z2413 111) 112),Z3557⟩,⟨(R u71 Z717 71),Z1751,Z2704,Z3825⟩,⟨Z1034,(R u7 Z1962 7),Z2835,Z3935⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4031,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1374 u89 89) u123 123),Z2263,(R Z3312 u96 96)⟩,⟨⟨Z526,Z4123,Z526,Z526⟩,Z1549,(R u112 (R u111 Z2467 111) 112),Z3651⟩,⟨Z792,Z1798,Z2753,Z3862⟩,⟨(R u6 Z1077 6),(R Z2033 u48 48),Z2856,Z3952⟩⟩⟩,⟨⟨⟨⟨Z35,Z3978,Z35,Z35⟩,(R u71 Z1150 71),(R u121 Z2102 121),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z385 1),Z4057,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1428,Z2335,Z3378⟩,⟨⟨Z616,Z4160,Z616,Z616⟩,(R u65 Z1670 65),(R Z2537 u114 114),Z3719⟩,⟨Z866,(R Z1874 u5 5),Z2788,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3996,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1225 57),Z2156,Z3199⟩,⟨⟨Z451,Z4076,Z451,Z451⟩,(R u32 Z1484 32),Z2365,Z3472⟩,⟨(R u70 Z668 70),Z1715,(R Z2644 u123 123),Z3786⟩,⟨Z942,(R u6 Z1923 6),Z2814,Z3918⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4016,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R Z2220 u123 123),(R u111 Z3257 111)⟩,⟨⟨Z490,Z4109,Z490,Z490⟩,(R Z1529 u96 96),(R u112 (R u111 Z2418 111) 112),Z3591⟩,⟨(R u71 Z726 71),Z1763,(R Z2722 u61 61),Z3829⟩,⟨Z1041,(R u7 Z1974 7),Z2839,Z3940⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4036 u84 84),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u28 Z1379 28),(R u112 Z2267 112),Z3320⟩,⟨⟨(R Z574 u92 92),Z4129,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1572,(R u112 Z2487 112),Z3656⟩,⟨(R u1 Z804 1),(R (R Z1823 u44 44) u52 52),(R u50 Z2758 50),Z3868⟩,⟨(R u70 Z1093 70),(R u112 Z2051 112),(R (R Z2880 u52 52) u64 64),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3967,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1110,(R u57 Z2070 57),Z2896⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4043 u84 84),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u28 Z1384 28),(R (R Z2297 u47 47) u61 61),Z3328⟩,⟨⟨Z580,Z4136,Z580,Z580⟩,Z1579,(R u57 (R u50 Z2497 50) 57),Z3689⟩,⟨(R u65 Z824 65),Z1838,(R u50 Z2764 50),Z3877⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3983,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1158,Z2112,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z409 65),Z4062,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1456,Z2348,Z3386⟩,⟨⟨(R Z628 u69 69),Z4165,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u65 Z1681 65),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3739⟩,⟨(R (R Z897 u84 84) u114 114),Z1892,(R Z2802 u114 114),(R Z3905 u84 84)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4005,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1234 57),(R Z2167 u122 122),(R Z3208 u125 125)⟩,⟨⟨Z463,Z4084,Z463,Z463⟩,(R u32 Z1494 32),(R u112 Z2371 112),Z3501⟩,⟨(R u70 Z679 70),(R Z1742 u114 114),Z2681,Z3803⟩,⟨Z954,(R u70 Z1941 70),Z2821,Z3928⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4022,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1334,(R u112 Z2255 112),Z3295⟩,⟨⟨Z506,Z4114,Z506,Z506⟩,(R u32 Z1535 32),(R u111 Z2425 111),Z3619⟩,⟨(R u32 Z742 32),Z1780,Z2739,Z3839⟩,⟨(R Z1053 u69 69),(R u71 Z2000 71),Z2846,(R Z3945 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3971,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1130 7),(R u57 Z2080 57),Z2907⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4047 u84 84),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 (R u28 Z1388 28) 32),(R u111 Z2304 111),Z3337⟩,⟨⟨Z590,Z4153,Z590,Z590⟩,(R Z1585 u96 96),(R u57 Z2505 57),Z3707⟩,⟨(R u65 Z837 65),Z1847,Z2768,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3987,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u32 Z1178 32),(R (R Z2138 u44 44) u58 58),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z425,Z4067,Z425,Z425⟩,(R (R Z1476 u89 89) u125 125),(R u112 Z2357 112),Z3417⟩,⟨(R u6 Z642 6),Z1693,(R (R Z2615 u52 52) u59 59),Z3763⟩,⟨Z905,(R Z1902 u69 69),Z2807,Z3909⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4009,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u28 Z1271 28),(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z472,Z4088,Z472,Z472⟩,Z1513,(R u112 (R u111 Z2410 111) 112),Z3524⟩,⟨(R u7 Z700 7),Z1746,(R (R Z2697 u84 84) u114 114),Z3820⟩,⟨Z1022,(R u70 Z1950 70),Z2832,Z3932⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4028,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R u112 Z2260 112),(R u112 Z3302 112)⟩,⟨⟨Z521,Z4120,Z521,Z521⟩,(R u32 Z1543 32),(R u112 (R u111 Z2463 111) 112),Z3629⟩,⟨(R u112 Z772 112),Z1794,(R Z2750 u125 125),Z3859⟩,⟨(R u6 Z1069 6),Z2011,Z2853,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3975,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1144 71),(R u121 Z2096 121),Z2911⟩,⟨⟨(R u1 Z376 1),Z4052,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 (R u28 Z1393 28) 32),(R Z2327 u125 125),Z3373⟩,⟨⟨(R Z601 u5 5),Z4157,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u1 Z1647 1),(R u121 Z2529 121),Z3713⟩,⟨(R u50 Z858 50),Z1860,Z2782,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3993,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1215 u84 84) u96 96),(R (R Z2143 u44 44) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z440,Z4073,Z440,Z440⟩,(R (R Z1480 u89 89) u125 125),Z2361,Z3446⟩,⟨(R u70 Z661 70),Z1704,Z2624,Z3780⟩,⟨Z935,(R u6 Z1918 6),Z2811,Z3915⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4013,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1312,(R (R Z2196 u47 47) u59 59),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨Z481,Z4104,Z481,Z481⟩,Z1525,(R u112 (R u111 Z2414 111) 112),Z3559⟩,⟨(R u71 Z720 71),Z1752,Z2706,Z3826⟩,⟨Z1035,(R u7 Z1965 7),Z2836,Z3936⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4032 u84 84),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 (R u28 Z1376 28) 32),Z2264,Z3317⟩,⟨⟨Z527,Z4126,Z527,Z527⟩,Z1552,(R u112 (R u111 Z2471 111) 112),Z3652⟩,⟨(R u1 Z795 1),Z1799,(R u50 Z2754 50),Z3863⟩,⟨(R u70 Z1086 70),(R Z2035 u48 48),Z2857,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3979,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1152 71),(R u121 Z2104 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z396 65),Z4058,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1450 u61 61),Z2336,Z3380⟩,⟨⟨Z618,Z4161,Z618,Z618⟩,(R u65 Z1673 65),(R u50 Z2547 50),Z3721⟩,⟨Z876,(R Z1875 u5 5),Z2793,Z3900⟩⟩,⟨⟨⟨Z161,Z3997,Z161,Z161⟩,(R u57 Z1226 57),Z2158,Z3200⟩,⟨⟨Z454,Z4078,Z454,Z454⟩,(R u32 Z1485 32),(R u112 Z2366 112),Z3488⟩,⟨(R u70 Z670 70),Z1720,(R Z2645 u123 123),Z3787⟩,⟨(R Z945 u84 84),(R u6 Z1924 6),Z2815,Z3919⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4017,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1320 u89 89) u122 122),(R u112 Z2250 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z493,Z4110,Z493,Z493⟩,(R Z1530 u96 96),(R u111 Z2419 111),Z3593⟩,⟨(R u111 (R u71 Z727 71) 111),Z1768,(R Z2725 u61 61),Z3830⟩,⟨Z1043,(R u7 Z1977 7),Z2841,Z3941⟩⟩,⟨⟨⟨Z315,(R Z4037 u84 84),Z315,Z315⟩,(R u32 (R u28 Z1380 28) 32),(R u112 Z2268 112),Z3321⟩,⟨⟨(R Z576 u92 92),Z4130,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1573,Z2488,Z3658⟩,⟨(R u1 Z806 1),(R (R Z1824 u44 44) u52 52),(R u50 Z2759 50),Z3873⟩,⟨(R u70 Z1100 70),(R u112 Z2054 112),(R (R Z2881 u52 52) u64 64),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3968,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1113 7),(R u57 Z2072 57),Z2897⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4044 u84 84),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u28 Z1385 28),(R (R Z2299 u47 47) u61 61),Z3331⟩,⟨⟨Z583,Z4137,Z583,Z583⟩,(R Z1582 u96 96),(R u57 Z2499 57),Z3690⟩,⟨(R u65 Z828 65),Z1839,(R u50 Z2765 50),Z3878⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3984,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1170,Z2117,Z3095⟩,⟨⟨(R u65 Z412 65),Z4063,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1457,(R Z2351 u48 48),Z3388⟩,⟨⟨Z633,Z4166,Z633,Z633⟩,(R u65 Z1682 65),(R (R u50 Z2566 50) u58 58),Z3746⟩,⟨Z898,Z1895,(R Z2804 u114 114),(R Z3906 u84 84)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4006,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1235 57),(R Z2168 u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z466,Z4085,Z466,Z466⟩,(R u32 Z1496 32),Z2372,Z3517⟩,⟨Z686,(R Z1743 u114 114),Z2690,Z3805⟩,⟨Z1004,(R u70 Z1944 70),Z2823,Z3929⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4023,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1336,(R u112 Z2256 112),(R u112 Z3296 112)⟩,⟨⟨Z510,Z4117,Z510,Z510⟩,(R u32 Z1537 32),(R u111 Z2427 111),Z3620⟩,⟨(R u32 Z745 32),Z1784,Z2745,Z3840⟩,⟨(R u6 Z1060 6),(R u111 (R u71 Z2002 71) 111),Z2847,(R Z3946 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3972,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1132,(R u57 Z2081 57),Z2908⟩,⟨⟨Z368,Z4048,Z368,Z368⟩,(R u28 Z1389 28),(R u111 Z2306 111),Z3339⟩,⟨⟨Z593,Z4154,Z593,Z593⟩,(R u32 (R u28 Z1588 28) 32),(R u57 Z2506 57),Z3708⟩,⟨(R Z840 u89 89),Z1848,(R u50 Z2770 50),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3988,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u32 Z1181 32),(R (R Z2140 u44 44) u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z431,Z4068,Z431,Z431⟩,(R (R Z1477 u89 89) u125 125),(R u112 Z2358 112),Z3427⟩,⟨(R u6 Z650 6),Z1695,(R (R Z2616 u52 52) u59 59),Z3775⟩,⟨Z907,Z1905,Z2808,Z3910⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4010,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1275,(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨Z473,Z4089,Z473,Z473⟩,Z1514,(R u112 (R u111 Z2411 111) 112),Z3543⟩,⟨(R u7 Z703 7),Z1748,(R (R Z2699 u84 84) u114 114),Z3823⟩,⟨(R Z1025 u5 5),(R u70 Z1951 70),Z2833,Z3933⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4029,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R u112 Z2261 112),(R u112 Z3304 112)⟩,⟨⟨Z522,Z4121,Z522,Z522⟩,(R u32 Z1544 32),(R u112 (R u111 Z2464 111) 112),Z3639⟩,⟨(R u112 Z778 112),Z1795,(R Z2751 u125 125),Z3860⟩,⟨(R u6 Z1071 6),Z2017,Z2854,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3976,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1146 71),(R u121 Z2098 121),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z379 1),Z4053,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 (R u28 Z1394 28) 32),Z2329,Z3375⟩,⟨⟨Z609,Z4158,Z609,Z609⟩,(R u1 Z1653 1),(R u121 Z2531 121),Z3716⟩,⟨(R u50 Z860 50),Z1866,Z2783,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3994,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1220 57),Z2150,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z442,Z4074,Z442,Z442⟩,Z1481,Z2362,Z3465⟩,⟨(R u70 Z664 70),(R u50 Z1707 50),(R Z2641 u123 123),Z3782⟩,⟨Z937,(R u6 Z1920 6),Z2812,Z3916⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4014,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u111 Z2209 111),(R u111 Z3245 111)⟩,⟨⟨Z484,Z4107,Z484,Z484⟩,Z1526,(R u112 (R u111 Z2415 111) 112),Z3566⟩,⟨(R u111 (R u71 Z721 71) 111),Z1754,Z2707,Z3827⟩,⟨Z1037,(R u7 Z1968 7),Z2837,Z3937⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4033 u84 84),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u28 Z1377 28),Z2265,Z3318⟩,⟨⟨Z554,Z4127,Z554,Z554⟩,Z1553,(R u112 Z2473 112),Z3653⟩,⟨(R u1 Z798 1),Z1800,Z2755,Z3864⟩,⟨(R u70 Z1089 70),(R u112 Z2042 112),Z2859,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3980,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1153 71),(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z399 65),Z4059,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1451 u61 61),Z2337,Z3382⟩,⟨⟨Z622,Z4162,Z622,Z622⟩,(R u65 Z1675 65),(R u50 Z2551 50),Z3722⟩,⟨(R Z892 u84 84),(R Z1876 u5 5),Z2794,Z3901⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3998,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u57 Z1229 57),Z2161,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z457,Z4079,Z457,Z457⟩,Z1488,(R u112 Z2367 112),Z3491⟩,⟨(R u70 Z673 70),Z1721,(R Z2646 u123 123),Z3789⟩,⟨(R Z947 u84 84),(R u6 Z1925 6),Z2817,Z3920⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4018,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1321 u92 92) u122 122),Z2252,Z3291⟩,⟨⟨Z495,Z4111,Z495,Z495⟩,(R Z1531 u96 96),(R u111 Z2420 111),Z3595⟩,⟨(R u71 Z729 71),Z1769,Z2727,Z3833⟩,⟨Z1045,(R u111 (R u71 Z1993 71) 111),Z2843,Z3942⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4038 u84 84),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 (R u28 Z1381 28) 32),Z2269,Z3323⟩,⟨⟨(R Z577 u92 92),Z4131,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1575,(R u57 (R u50 Z2490 50) 57),Z3661⟩,⟨(R u1 Z809 1),(R (R Z1825 u44 44) u52 52),(R u50 Z2760 50),Z3874⟩,⟨(R u70 Z1102 70),Z2060,(R Z2882 u52 52),Z3960⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
