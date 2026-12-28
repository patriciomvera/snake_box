import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2440986 : Store4 := (node (node (node (node (node (lf 286739) (lf 14027432139) (lf 140203706269886) (lf 286739)) (node (lf 4093911069) (lf 122610379350219) (lf 3408193) (lf 4093911069)) (node (lf 7181017131) (lf 132506789404841) (lf 3424633) (lf 7181017131)) (node (lf 991289) (lf 140203773485287) (lf 138552827412566) (lf 991289))) (node (node (lf 13825851550) (lf 13893198023) (lf 3350935) (lf 13825851550)) (node (lf 10805829783) (lf 6376087639) (lf 3359063) (lf 10805829783)) (node (lf 7315365933) (lf 1071986469458493610) (lf 3408255) (lf 7315365933)) (node (lf 499757) (lf 141303419363565) (lf 138554572243056) (lf 499757))) (node (node (lf 1677910035) (lf 1744981) (lf 3326223) (lf 1677910035)) (node (lf 10805805208) (lf 140202699579551) (lf 3375461) (lf 10805805208)) (node (lf 12819243183) (lf 132507057873069) (lf 1376296) (lf 12819243183)) (node (lf 175925618933792) (lf 25233924152) (lf 175925618933792) (lf 175925618933792))) (node (node (lf 7969714099905612644488) (lf 1540282755446259734) (lf 3309867) (lf 7969714099905612644488)) (node (lf 127005338443943) (lf 195720318304292) (lf 3309935) (lf 127005338443943)) (node (lf 132503030849705) (lf 62129856897071) (lf 2031736) (lf 132503030849705)) (node (lf 15503843527) (lf 140754468831452) (lf 15503843527) (lf 15503843527)))) (node (node (node (lf 1376393) (lf 14832771277) (lf 141304224751857) (lf 1376393)) (node (lf 12684861595) (lf 122060489179290) (lf 3547567) (lf 12684861595)) (node (lf 129204361732267) (lf 131957033582760) (lf 3539321) (lf 129204361732267)) (node (lf 8120639529) (lf 140203773485231) (lf 138553095848026) (lf 8120639529))) (node (node (lf 5570224147) (lf 16040845519) (lf 3514795) (lf 5570224147)) (node (lf 14966579355) (lf 6376054863) (lf 3490135) (lf 14966579355)) (node (lf 12684992683) (lf 7584194667) (lf 3539327) (lf 12684992683)) (node (lf 8389107741) (lf 9445818464107210014928) (lf 139654889193596) (lf 8389107741))) (node (node (lf 5838659603) (lf 121510599237829) (lf 3227927) (lf 5838659603)) (node (lf 6644129827) (lf 1144036915530023070) (lf 3359079) (lf 6644129827)) (node (lf 16040452267) (lf 139104396091565) (lf 126455112319016) (lf 16040452267)) (node (lf 1663175) (lf 136904835801273) (lf 1663175) (lf 1663175))) (node (node (lf 7969822190145161560200) (lf 118761685827734) (lf 3359031) (lf 7969822190145161560200)) (node (lf 92919941079177) (lf 1892455) (lf 3441009) (lf 92919941079177)) (node (lf 131953275027624) (lf 69826438324271) (lf 119860995244116) (lf 131953275027624)) (node (lf 58829979623499) (lf 2089087) (lf 58829979623499) (lf 58829979623499)))) (node (node (node (lf 1679517) (lf 15906611405) (lf 141304157634800) (lf 1679517)) (node (lf 14832345237) (lf 139103053766861) (lf 3227975) (lf 14832345237)) (node (lf 1417261) (lf 61030076801099) (lf 3391869) (lf 1417261)) (node (lf 16711622809) (lf 9372026984762365821102) (lf 136354877866086) (lf 16711622809))) (node (node (lf 46731190509587) (lf 1513271052884099148) (lf 3195149) (lf 46731190509587)) (node (lf 8191210140627843104918) (lf 8523603999) (lf 3490139) (lf 8191210140627843104918)) (node (lf 15906218149) (lf 7315742765) (lf 117657945423896) (lf 15906218149)) (node (lf 16980091037) (lf 9445818463007429755056) (lf 16980091037) (lf 16980091037))) (node (node (lf 10604445847) (lf 120960776315028) (lf 3244315) (lf 10604445847)) (node (lf 1315075283132653602) (lf 23622975520) (lf 3359083) (lf 1315075283132653602)) (node (lf 8781505959783715651750) (lf 1135039063399170220) (lf 138549740404776) (lf 8781505959783715651750)) (node (lf 178126521466949) (lf 136904768684216) (lf 178126521466949) (lf 178126521466949))) (node (node (lf 6107160603) (lf 136903762043033) (lf 3506487) (lf 6107160603)) (node (lf 6789194545579406164104) (lf 131407277777095) (lf 3391859) (lf 6789194545579406164104)) (node (lf 1351829) (lf 110621361574202983892762670) (lf 136353669906516) (lf 1351829)) (node (lf 129207314784459) (lf 210015244632158) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 148439304618014) (lf 5302214727) (lf 3219847) (lf 148439304618014)) (node (lf 2214846491) (lf 995415378645057692) (lf 3375445) (lf 2214846491)) (node (lf 7315234859) (lf 13355938164705535279146) (lf 3506557) (lf 7315234859)) (node (lf 21072674842) (lf 1657386792662171728) (lf 136355146301546) (lf 21072674842))) (node (node (lf 14295441557) (lf 5704933395) (lf 3162383) (lf 14295441557)) (node (lf 270365) (lf 122610245099679) (lf 3440993) (lf 270365)) (node (lf 3288719403) (lf 8389501005) (lf 131951596797976) (lf 3288719403)) (node (lf 139650795946142) (lf 25233924152) (lf 139650795946142) (lf 139650795946142))) (node (node (lf 10330428900450345598996) (lf 52232641470487) (lf 3309863) (lf 10330428900450345598996)) (node (lf 6912548903) (lf 7181492323) (lf 3178861) (lf 6912548903)) (node (lf 7583703081) (lf 62129856929871) (lf 1785946) (lf 7583703081)) (node (lf 56630687948871) (lf 25502392380) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 14631010459) (lf 136354006204568) (lf 3440955) (lf 14631010459)) (node (lf 8560118009301034123400) (lf 127558852591782) (lf 3539315) (lf 8560118009301034123400)) (node (lf 20804059158) (lf 132507192058063) (lf 126458199326806) (lf 20804059158)) (node (lf 1053962173398221003) (lf 140203773386943) (lf 1053962173398221003) (lf 1053962173398221003))))) (node (node (node (node (lf 17314365458) (lf 14832738507) (lf 141304359002361) (lf 17314365458)) (node (lf 4093878293) (lf 122060556427466) (lf 3440961) (lf 4093878293)) (node (lf 7181033515) (lf 136904835915945) (lf 3449251) (lf 7181033515)) (node (lf 3825541145) (lf 131407411994831) (lf 139652339056726) (lf 3825541145))) (node (node (lf 1543675923) (lf 14966972619) (lf 3416479) (lf 1543675923)) (node (lf 14966595743) (lf 6376087631) (lf 3408215) (lf 14966595743)) (node (lf 90673421238059478307651620) (lf 129758144315562) (lf 3441023) (lf 90673421238059478307651620)) (node (lf 499741) (lf 141303419363561) (lf 139654083887216) (lf 499741))) (node (node (lf 2080579607) (lf 186922681647172) (lf 3522835) (lf 2080579607)) (node (lf 2617548835) (lf 1144036915530088654) (lf 3391845) (lf 2617548835)) (node (lf 16040468655) (lf 139104127639757) (lf 116559507521576) (lf 16040468655)) (node (lf 1441184869865881632) (lf 141303956185305) (lf 1441184869865881632) (lf 1441184869865881632))) (node (node (lf 7969822190145161576596) (lf 122610110881991) (lf 3457325) (lf 7969822190145161576596)) (node (lf 11678318759) (lf 195719646969892) (lf 3342703) (lf 11678318759)) (node (lf 132503030833321) (lf 69826438324327) (lf 2064508) (lf 132503030833321)) (node (lf 15503909063) (lf 140754468831420) (lf 15503909063) (lf 15503909063)))) (node (node (node (lf 630813) (lf 15906513101) (lf 141304291885304) (lf 630813)) (node (lf 14832345243) (lf 121510733455565) (lf 3178821) (lf 14832345243)) (node (lf 11678351531) (lf 136355080093864) (lf 3187075) (lf 11678351531)) (node (lf 8120639513) (lf 140203773452495) (lf 139652607492186) (lf 8120639513))) (node (node (lf 5570256915) (lf 5436465229) (lf 3547567) (lf 5570256915)) (node (lf 12819095703) (lf 8523604055) (lf 3539287) (lf 12819095703)) (node (lf 15906218155) (lf 68727060930667) (lf 92369177608216) (lf 15906218155)) (node (lf 8389107757) (lf 9445818464107210014896) (lf 8389107757) (lf 8389107757))) (node (node (lf 5838725143) (lf 121510599237781) (lf 3375385) (lf 5838725143)) (node (lf 1351717) (lf 1144036915261587614) (lf 3408231) (lf 1351717)) (node (lf 12819226791) (lf 1135039063399416012) (lf 128654135607336) (lf 12819226791)) (node (lf 13557612740) (lf 140754200363224) (lf 13557612740) (lf 13557612740))) (node (node (lf 1269787) (lf 122060220711062) (lf 3408183) (lf 1269787)) (node (lf 128104447402149) (lf 1612349146651181126) (lf 3457393) (lf 128104447402149)) (node (lf 1548473) (lf 69826438291503) (lf 126458065109076) (lf 1548473)) (node (lf 58829979639883) (lf 210015244632158) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 1679533) (lf 1695823) (lf 3162371) (lf 1679533)) (node (lf 14832607389) (lf 139103053766813) (lf 3244363) (lf 14832607389)) (node (lf 3288703019) (lf 61030076801067) (lf 3416479) (lf 3288703019)) (node (lf 136901614182553) (lf 9372026984762097385646) (lf 138553901154406) (lf 136901614182553))) (node (node (lf 1243008891927830546) (lf 14027440332) (lf 3244301) (lf 1243008891927830546)) (node (lf 1318945) (lf 69825364451415) (lf 3318163) (lf 1318945)) (node (lf 15906349229) (lf 8389533805) (lf 119856968712216) (lf 15906349229)) (node (lf 12819218590) (lf 811091) (lf 12819218590) (lf 12819218590))) (node (node (lf 14362542231) (lf 118761551593620) (lf 3277083) (lf 14362542231)) (node (lf 11611218085) (lf 843875) (lf 3391851) (lf 11611218085)) (node (lf 7583703087) (lf 1957999) (lf 139649252048936) (lf 7583703087)) (node (lf 14295867589) (lf 2072701) (lf 14295867589) (lf 14295867589))) (node (node (lf 6107127827) (lf 136903762026649) (lf 3522871) (lf 6107127827)) (node (lf 8560118009301034123428) (lf 128108608413863) (lf 3424627) (lf 8560118009301034123428)) (node (lf 103366442385556) (lf 132507192090855) (lf 138552693194836) (lf 103366442385556)) (node (lf 14698537163) (lf 141304358887647) (lf 14698537163) (lf 14698537163)))) (node (node (node (lf 1433759) (lf 7449731143) (lf 3227907) (lf 1433759)) (node (lf 2080595991) (lf 1135028616763637916) (lf 3391829) (lf 2080595991)) (node (lf 3288703013) (lf 131407546245323) (lf 3539325) (lf 3288703013)) (node (lf 172627352436762) (lf 1657386792662171696) (lf 138554169589866) (lf 172627352436762))) (node (node (lf 14295474325) (lf 6107619411) (lf 3211535) (lf 14295474325)) (node (lf 270361) (lf 140202699612367) (lf 3490145) (lf 270361)) (node (lf 7449468967) (lf 110016824881924623630434348) (lf 136349643374616) (lf 7449468967)) (node (lf 4094107681) (lf 25233924152) (lf 4094107681) (lf 4094107681))) (node (node (lf 10330428900450345598984) (lf 47834326425623) (lf 3195179) (lf 10330428900450345598984)) (node (lf 6912532515) (lf 7315677253) (lf 3342701) (lf 6912532515)) (node (lf 11216124826914795126824) (lf 62129856929839) (lf 1884262) (lf 11216124826914795126824)) (node (lf 179226167328839) (lf 208915598770236) (lf 179226167328839) (lf 179226167328839))) (node (node (lf 14631026843) (lf 1794139) (lf 3522875) (lf 14631026843)) (node (lf 8560118009301034107016) (lf 1071984270166769830) (lf 3252619) (lf 8560118009301034107016)) (node (lf 1515577) (lf 132507192058031) (lf 128657222615126) (lf 1515577)) (node (lf 5167996997) (lf 140754603065566) (lf 5167996997) (lf 5167996997))))) (node (node (node (node (lf 1122313) (lf 15906480331) (lf 141304359002353) (lf 1122313)) (node (lf 10805813403) (lf 122060556427418) (lf 3473729) (lf 10805813403)) (node (lf 7181000739) (lf 136905372803241) (lf 3473785) (lf 7181000739)) (node (lf 8120639529) (lf 131407411994799) (lf 126458467762266) (lf 8120639529))) (node (node (lf 1812111379) (lf 16040714443) (lf 3449251) (lf 1812111379)) (node (lf 10671579287) (lf 8523604059) (lf 3424599) (lf 10671579287)) (node (lf 11879686315) (lf 130857655943338) (lf 3473791) (lf 11879686315)) (node (lf 1024061) (lf 141303419347177) (lf 138555109113976) (lf 1024061))) (node (node (lf 47830836387863) (lf 186922681647124) (lf 3178773) (lf 47830836387863)) (node (lf 2885984291) (lf 1004422578034032798) (lf 3424613) (lf 2885984291)) (node (lf 11745452199) (lf 139104127639725) (lf 117659019165736) (lf 11745452199)) (node (lf 1630405) (lf 141303956185273) (lf 1630405) (lf 1630405))) (node (node (lf 7969822186296669536392) (lf 122060287959238) (lf 3178801) (lf 7969822186296669536392)) (node (lf 15436464295) (lf 1603340847549022244) (lf 3375473) (lf 15436464295)) (node (lf 97318457409704) (lf 61030076833871) (lf 2080894) (lf 97318457409704)) (node (lf 126458200178887) (lf 140754468700348) (lf 126458200178887) (lf 126458200178887)))) (node (node (node (lf 147339658756124) (lf 14832738501) (lf 141304291885296) (lf 147339658756124)) (node (lf 14832378013) (lf 139103053766869) (lf 3342661) (lf 14832378013)) (node (lf 15704883371) (lf 136355549880488) (lf 3219847) (lf 15704883371)) (node (lf 12416524441) (lf 140203773452463) (lf 128658296356966) (lf 12416524441))) (node (node (lf 10109185061857406386195) (lf 7583965263) (lf 3383707) (lf 10109185061857406386195)) (node (lf 14966579351) (lf 6376054815) (lf 3359067) (lf 14966579351)) (node (lf 11879686309) (lf 8389501035) (lf 1245208) (lf 11879686309)) (node (lf 8389107741) (lf 9445818464107209818288) (lf 8389107741) (lf 8389107741))) (node (node (lf 10256777031044749778962) (lf 121510330671253) (lf 3490073) (lf 10256777031044749778962)) (node (lf 2751766563) (lf 23623090256) (lf 3424615) (lf 2751766563)) (node (lf 16040452263) (lf 1135039063399415980) (lf 131952670539816) (lf 16040452263)) (node (lf 1613893) (lf 140754200363192) (lf 1613893) (lf 1613893))) (node (node (lf 1946378259) (lf 136903762043093) (lf 3424567) (lf 1946378259)) (node (lf 128105521160359) (lf 1612349146651181094) (lf 3482023) (lf 128105521160359)) (node (lf 1515669) (lf 110621361578709332567638062) (lf 128657088397396) (lf 1515669)) (node (lf 1486237360290627659) (lf 25636626542) (lf 1486237360290627659) (lf 1486237360290627659)))) (node (node (node (lf 13691617436) (lf 5436465227) (lf 3187075) (lf 13691617436)) (node (lf 8117414157133615939732) (lf 139103053717709) (lf 3178833) (lf 8117414157133615939732)) (node (lf 3020251173) (lf 13355938164705535475786) (lf 3441021) (lf 3020251173)) (node (lf 172627352436762) (lf 1974385) (lf 139653412798566) (lf 172627352436762))) (node (node (lf 10537345173) (lf 5839167571) (lf 3293453) (lf 10537345173)) (node (lf 270367) (lf 122610245099727) (lf 3375457) (lf 270367)) (node (lf 8707709976289488486564) (lf 7584194637) (lf 126454038577176) (lf 8707709976289488486564)) (node (lf 17047216302) (lf 24831082578) (lf 17047216302) (lf 17047216302))) (node (node (lf 14362591383) (lf 120960574849172) (lf 3178789) (lf 14362591383)) (node (lf 11544101029) (lf 876643) (lf 3441003) (lf 11544101029)) (node (lf 3288703017) (lf 62129856929895) (lf 1736788) (lf 3288703017)) (node (lf 14228750533) (lf 25502392428) (lf 14228750533) (lf 14228750533))) (node (node (lf 10404368998033204142098) (lf 119311374647448) (lf 3359035) (lf 10404368998033204142098)) (node (lf 8560081976655523119240) (lf 130857454854342) (lf 3473779) (lf 8560081976655523119240)) (node (lf 20804206630) (lf 140203907735787) (lf 139652204838996) (lf 20804206630)) (node (lf 129207314800843) (lf 141304358887615) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 1695903) (lf 7449862223) (lf 3293443) (lf 1695903)) (node (lf 6375596055) (lf 1135028616360984732) (lf 3424597) (lf 6375596055)) (node (lf 7315267629) (lf 130857723322570) (lf 3359103) (lf 7315267629)) (node (lf 21072527386) (lf 1657386792527724592) (lf 139653681234026) (lf 21072527386))) (node (node (lf 116558702772373) (lf 5839151123) (lf 3244303) (lf 116558702772373)) (node (lf 10805821596) (lf 140202699612319) (lf 3514795) (lf 10805821596)) (node (lf 11879702699) (lf 139104396091627) (lf 138548666662936) (lf 11879702699)) (node (lf 175925887434800) (lf 25233924152) (lf 175925887434800) (lf 175925887434800))) (node (node (lf 119307817394325) (lf 1540282755446358086) (lf 3244331) (lf 119307817394325)) (node (lf 6912598055) (lf 6644342821) (lf 3244399) (lf 6912598055)) (node (lf 97318524526761) (lf 69826572574823) (lf 1917034) (lf 97318524526761)) (node (lf 179227241070663) (lf 141304224653533) (lf 179227241070663) (lf 179227241070663))) (node (node (lf 4093878299) (lf 1558297154224275530) (lf 3350935) (lf 4093878299)) (node (lf 1400875) (lf 130857387475110) (lf 3375481) (lf 1400875)) (node (lf 466985) (lf 140203907735759) (lf 131955757547606) (lf 466985)) (node (lf 5436448837) (lf 140754603065534) (lf 5436448837) (lf 5436448837))))) (node (node (node (node (lf 1245321) (lf 14027432133) (lf 141304358969585) (lf 1245321)) (node (lf 10537361557) (lf 120960977551514) (lf 3522881) (lf 10537361557)) (node (lf 10994736874783114616866) (lf 136355549880550) (lf 3506553) (lf 10994736874783114616866)) (node (lf 3825541145) (lf 140203773485263) (lf 136354072559706) (lf 3825541145))) (node (node (lf 1812127763) (lf 16040714439) (lf 3482023) (lf 1812127763)) (node (lf 12819095707) (lf 6376087583) (lf 3473751) (lf 12819095707)) (node (lf 11611234469) (lf 1941613) (lf 3506559) (lf 11611234469)) (node (lf 8389107757) (lf 132507057856721) (lf 139654620758136) (lf 8389107757))) (node (node (lf 5838675991) (lf 186922681532436) (lf 3195157) (lf 5838675991)) (node (lf 2886000675) (lf 1144036915530088606) (lf 3457381) (lf 2886000675)) (node (lf 12819226795) (lf 139104396091597) (lf 119858042454056) (lf 12819226795)) (node (lf 1663173) (lf 141303956054201) (lf 1663173) (lf 1663173))) (node (node (lf 7969822190145161576584) (lf 122060287959190) (lf 3244337) (lf 7969822190145161576584)) (node (lf 1384489) (lf 195720318058532) (lf 3408241) (lf 1384489)) (node (lf 131953275027628) (lf 69826438324303) (lf 117661971955796) (lf 131953275027628)) (node (lf 1663051) (lf 139104060407996) (lf 1663051) (lf 1663051)))) (node (node (node (lf 1417373) (lf 15906480325) (lf 141304291852528) (lf 1417373)) (node (lf 12684861589) (lf 121510733455517) (lf 3162439) (lf 12684861589)) (node (lf 15704899755) (lf 1925227) (lf 3375485) (lf 15704899755)) (node (lf 16711622825) (lf 8855513644349823500462) (lf 131956831289446) (lf 16711622825))) (node (node (lf 1220629) (lf 7583965261) (lf 3178765) (lf 1220629)) (node (lf 14966841503) (lf 8523604047) (lf 3391835) (lf 14966841503)) (node (lf 15906250925) (lf 7315742797) (lf 116558433779736) (lf 15906250925)) (node (lf 16980091053) (lf 9445818464106941382832) (lf 16980091053) (lf 16980091053))) (node (node (lf 118208171548823) (lf 120960776315076) (lf 3195163) (lf 118208171548823)) (node (lf 3020234789) (lf 23623090208) (lf 3457383) (lf 3020234789)) (node (lf 16040583343) (lf 1080994218401956012) (lf 136350717116456) (lf 16040583343)) (node (lf 5704884293) (lf 140754200232120) (lf 5704884293) (lf 5704884293))) (node (node (lf 6107144219) (lf 119311441764505) (lf 3473719) (lf 6107144219)) (node (lf 128104447385737) (lf 1612345298024710182) (lf 3359091) (lf 128104447385737)) (node (lf 1548437) (lf 110621361578709332299202606) (lf 131955623329876) (lf 1548437)) (node (lf 14698520779) (lf 25636626526) (lf 14698520779) (lf 14698520779)))) (node (node (node (lf 647215) (lf 5436465223) (lf 3195139) (lf 647215)) (node (lf 1302559) (lf 139103053717661) (lf 3342673) (lf 1302559)) (node (lf 4094009387) (lf 13355938164705535475754) (lf 3473789) (lf 4094009387)) (node (lf 21072674858) (lf 62129856946225) (lf 131957099724906) (lf 21072674858))) (node (node (lf 117108525703317) (lf 6107603027) (lf 3326221) (lf 117108525703317)) (node (lf 2214830105) (lf 140202699612375) (lf 3408225) (lf 2214830105)) (node (lf 1433647) (lf 7584194605) (lf 128653061865496) (lf 1433647)) (node (lf 17047216286) (lf 3080313) (lf 17047216286) (lf 17047216286))) (node (node (lf 1253401) (lf 1761367) (lf 3309861) (lf 1253401)) (node (lf 1368103) (lf 811043) (lf 3457387) (lf 1368103)) (node (lf 7583703085) (lf 69826572574827) (lf 1753174) (lf 7583703085)) (node (lf 1630279) (lf 208915598770236) (lf 1630279) (lf 1630279))) (node (node (lf 10604478619) (lf 136354006220952) (lf 3391803) (lf 10604478619)) (node (lf 8560118005452542083208) (lf 130857454854310) (lf 3506547) (lf 8560118005452542083208)) (node (lf 20804206614) (lf 140203907735783) (lf 119861129461846) (lf 20804206614)) (node (lf 15772377291) (lf 141304358756543) (lf 15772377291) (lf 15772377291)))) (node (node (node (lf 1695919) (lf 14966989007) (lf 3326211) (lf 1695919)) (node (lf 10805829787) (lf 1826911) (lf 3490133) (lf 10805829787)) (node (lf 4094009381) (lf 130857723322538) (lf 3383707) (lf 4094009381)) (node (lf 1548349) (lf 132507192107241) (lf 136355548954736) (lf 1548349))) (node (node (lf 1237015) (lf 6107586579) (lf 3293455) (lf 1237015)) (node (lf 10805821592) (lf 140202699579599) (lf 3539297) (lf 10805821592)) (node (lf 11879702695) (lf 132507057873101) (lf 139648178307096) (lf 11879702695)) (node (lf 175925887434784) (lf 25233924152) (lf 175925887434784) (lf 175925887434784))) (node (node (lf 6789122479188201341064) (lf 1540282755446358038) (lf 3260715) (lf 6789122479188201341064)) (node (lf 10847144907794660253730) (lf 195720318304324) (lf 3285391) (lf 10847144907794660253730)) (node (lf 132503030849709) (lf 62129856897103) (lf 1966192) (lf 132503030849709)) (node (lf 14430101703) (lf 141304224522429) (lf 14430101703) (lf 14430101703))) (node (node (lf 2214830101) (lf 1558297154224275482) (lf 3375425) (lf 2214830101)) (node (lf 3154485291) (lf 136905372803303) (lf 3408249) (lf 3154485291)) (node (lf 466969) (lf 140203907735727) (lf 136353804124246) (lf 466969)) (node (lf 7315529805) (lf 140754602934462) (lf 7315529805) (lf 7315529805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94a1dfc181077d 0x71c18e45ab8072 0x13bc28f84fc8b5b 0x14522d7c3b50772) (w 0x16ce1ea85b1884a 0x10ea2dac43b0031 0xc00c84170a1a 0x16e606d80dd0b6f)) (q (w 0xa0a2ddc1f30395 0x522dec1f50576 0xeda1a1c3450686 0x11a22dfc42d09fa) (w 0x5d427e85c18a3e 0x142c21745c3877a 0x1716001800d0826 0xa2e3c1f70645))) (q (q (w 0xd5417645c98826 0x3420c84308b97 0x5221dc43b0863 0x10b424c45cd8522) (w 0x3640ba45cf8942 0x174e02381768ba3 0x133a213c427098d 0x175623784c789da)) (q (w 0x16e22ebc17505da 0x13fa2ecc04b0092 0xfea2edc4c30a26 0x177e1be85dd880a) (w 0xfea2f0c20507c1 0x53c01045e3880e 0x134628f84d08bcb 0x179e16a832d0629)))) (q (q (q (w 0xc5a2f4c3730649 0x822f5c2d50652 0x17922f6c38d044e 0x9b413345ef844e) (w 0x106420b80028be3 0x106610185e0882f 0xb822f0c2370769 0x83400a45f385a6)) (q (w 0x17de28f84c88beb 0x114e22984df08bd 0x148a22fc4fb0921 0x137e25284918a06) (w 0x76412e821d05d5 0x17ee27e83c08bf3 0x9aa23ac42d08e9 0x140c27445fd856e))) (q (q (w 0x17dc27e45ff8a02 0x147c28e460185d6 0xf42302c4fd0c07 0x144c24d4607831e) (w 0x10a6214849e8937 0x8224fc6050775 0x182e160860986fe 0x99a306c2b904d5)) (q (w 0xa941f7460f853e 0x184e21184ca8c23 0xf4230ac26d079d 0x14441ec461784da) (w 0x144c28846198846 0xff230ec4ff0c37 0x6941ec461f86ee 0x181630283ee8c43))))) (q (q (q (q (w 0x143422746238776 0xfbc10e83ec889f 0x189e21285008c4b 0x18a6234851f08fd) (w 0x1132315c49107d9 0xd2400a444d897a 0x130e28984c28c5b 0xf2a24fc49f07d5)) (q (w 0x109425c462f85fe 0x18c60a58020884b 0x182e1fe860b07fd 0x1472319c6030969) (w 0x18d61f685bf8b7e 0xafc31bc38b07f5 0x18ee15583ee8c73 0x18f6169835d05d9))) (q (q (w 0xbaa31fc2d305dd 0x18b2320c35d05a6 0x180c260462d868e 0x10b4264863e8c87) (w 0xccc1ea44c98bf6 0x6421084408bf7 0x6bc1a380148843 0x147c25044418362)) (q (w 0x173e2e7825c8c7f 0x972252c5030949 0xdd42f1464589be 0x192613883d08c8f) (w 0xf32325c6030a1d 0x6441e7464d8322 0x194624d84fe8c9f 0xbf2329c1d705f9)))) (q (q (q (w 0x13fc1db465581ae 0x176c1db46578846 0x173614985cc8cb3 0xbd417c837b01c5) (w 0xdcc2cc465b83c6 0x197616982d50b22 0xf941f182970c59 0x19860f485c48cbf)) (q (w 0x9fc13e806f00e6 0x1442331c101020a 0x19961ea86578cae 0x199e16f85b30989) (w 0x19a628384290489 0x1444335c32d07a9 0x10542e4466d8846 0x16ce2d985008b93))) (q (q (w 0x162217c42f0019 0x1154068466f8176 0xc209841508ab 0x105605a81c08827) (w 0x46e08f811b0379 0x2e408fc43b0031 0xb5419482de8877 0x5d4315846c8ce3)) (q (w 0x19d620483e08ce7 0x112a33bc32d07ad 0xf32225c4690a3e 0xb7a234c2ff0812) (w 0x19e616a832f039e 0x131233dc36305d9 0x19de33b85b18b62 0x19f61ab82ab07d5)))))) (q (q (q (q (q (w 0x121a33fc36305d5 0x10141f0442b8856 0x1a0e05d81be8d03 0xfc2342c40507c5) (w 0x8d42d743f18c66 0x1a1e32c82e08b5f 0xf32344c2350489 0xd4c1fd468b831e)) (q (w 0x1a3e1ab83ea8d1b 0xe6a348c2350485 0x11c12f469382b2 0x1a5e0c880688d2b) (w 0xb3a34cc0bb059d 0x97c250842d096a 0x1a22250c0470176 0x109428045cf8b9e))) (q (q (w 0x62c05d83bb059e 0x128c28984f08317 0x10b427783b4884b 0xb4c06d82ec89df) (w 0x10b428e83ee8a03 0xef633483bc8d37 0x148c334c5030999 0x11b6281846c8d3b)) (q (w 0x184c278469f8a46 0x181630283b68c27 0x193a350c32705bd 0xb6417546a384e2) (w 0x14442fd46a586aa 0x192c1f546a78846 0x10b428785fa8d53 0x147c272442d8a3a)))) (q (q (q (w 0xccc2d9451d8a3a 0x108c28883d48b67 0xf6e30e83da8847 0x12ea288c32b07a9) (w 0x18cc16744bb897a 0x13b426782ea8c3b 0xeda253c25d094e 0x16cc1db44cf8c02)) (q (w 0x10f621e80188b67 0x18060bb85d902e9 0x18ce1db86510485 0xfba275c4ed09d5) (w 0xb3a328c6410d3a 0x121e2438489097e 0xed41f5849109e5 0x121627584848923))) (q (q (w 0x1aae202837707f5 0x9aa356c38107f5 0x11ca357c1e300a2 0x140c26244738912) (w 0x1276281849c898b 0xfea358c1590739 0x17540ba46b38806 0x1a0422083e48d6b)) (q (w 0x1ae6047862c8d6f 0x1a5221cc50b0871 0xa1a212c3b5084a 0xb542c646bb8112) (w 0x8241f046bd85a6 0x8ca1d3c3a70466 0xd1e1d583af068e 0xbea2efc2bf0bbd))))) (q (q (q (q (w 0xb0413186bf8c62 0x1aac31782ff07fa 0x1b062ef840706ee 0x2ac14481c904d5) (w 0x1b1601086c3814e 0xadc1ff83fb06fe 0xbaa363c5df080e 0x156c35ac0d90d6a)) (q (w 0x5ec0c786bd0a82 0xe7e1a9839f079a 0x178235ac17d0d69 0x151c2a182eb0c26) (w 0xc1435e855b0d6a 0xe7c342816b079a 0x1b1c360826b03ae 0xd4c05585f10c8e))) (q (q (w 0x8420382c107f6 0xc14345439f8bbe 0x175e16c85d68c27 0x15522f0c5e10ab1) (w 0x1adc31680930cbe 0x11ac28984f10bc2 0xcf435e86c702ea 0x177c1a383a7075a)) (q (w 0xe7c0a0837f080e 0xe9e0be80d90d82 0x1502278c4f10769 0xc14360855b074e) (w 0xe7c1bf8141068e 0x101c30585df080e 0x5f40ba43478bbe 0x82e1058232873f)))) (q (q (q (w 0x521d3c4070795 0x13322efc297052a 0x6c0da44cd8c56 0x106400a41b5836e) (w 0xa1414181330112 0x178614683e5036f 0x182e008800f069d 0xd32247c50b091d)) (q (w 0x139a1a5c34b0026 0xe6c1eb834d8c36 0x18ae16982ec8a17 0x1002342c23b0ad1) (w 0xcac2b646b5856e 0x1b1e1c084008d83 0x128a364c0d701e5 0x12cc21a46cb8c36))) (q (q (w 0x4ec0ba4435801a 0x1b3e14f83fe8d9b 0x5221cc4390031 0x134a19fc33f0682) (w 0xf6c1dd44d38a26 0x135e27684d687b7 0x1b460fa83830639 0x59a28ec51d07d9)) (q (w 0x106c00146d3824a 0x107620e80028837 0x32001c41f0005 0x10dc006441f8866) (w 0x6621f8018801b 0x48a016c4430059 0x13d41da412388c6 0x10de27983b48867))))))) (q (q (q (q (q (q (w 0xed221fc4f70769 0x13b409143b589f2 0x110e25e84a88247 0x11ea231c4bd0961) (w 0x1224016447b8912 0x122628f84ac805b 0x12ba23bc51308ed 0x144c27844a98a26)) (q (w 0x10de2818436895b 0x116a223c50d088d 0x13ec224445b8a1a 0x106e27d841a8893) (w 0x6220ec4b30839 0x11f400140198966 0x3623e800c8007 0x17ca09ec13d0da5))) (q (q (w 0x18a40de447d819e 0x12be0be80d902ea 0x4ae18e812b0649 0x6f2258c1f70395) (w 0x4ac00a44b382fa 0xd4225ec281051e 0x1da276c31d0256 0x74c27644f18022)) (q (w 0xa2c25e44f3838e 0x94c048824e897b 0x5f40bf852a89eb 0x35606a817289ef) (w 0xc7227cc0ad00a9 0xb0a27dc3a3074a 0xb2a161c2c7003a 0xbc413442c78036)))) (q (q (q (w 0xb2400d80ad0726 0x165a164c2c30452 0xb7a281c333065a 0xcb416f450d85aa) (w 0x167228fc6bd0a27 0x2a403b46d38a1a 0x1b5e1aa83148dab 0x1b4e369832d0b39)) (q (w 0x42a33dc2d90cf5 0x88c36cc3250256 0x8b408f46db803e 0xb0401046dd845e) (w 0x71413446df857e 0xc82371c2530dc3 0x111c01946e58212 0xb4c25646e78b6a))) (q (q (w 0x73c12146e989fe 0x1bb625685208dd7 0x112421e46ef87de 0x48e19881228893) (w 0x12242688663062d 0x15ac1c0856c8cc7 0x12ba378c2d305aa 0x1cc2e244af82b2)) (q (w 0x55408081228de7 0xf32091c0cf0342 0xd8c24846f585fe 0x11b40ba449185b2) (w 0x19ee06c867a8def 0x136a37cc26d0795 0x188a26dc33b001a 0x8fc20d46238312))))) (q (q (q (q (w 0xa7c01f85f08df7 0x1bfe11c85c88dfb 0x1aea380c37305e9 0x9541078015038e) (w 0xa1a35dc133051a 0x5420c87038daa 0x4cc2f086bb011e 0x106614683e507c2)) (q (w 0xf822f0c34307c5 0xe620dbc3e5036e 0xb3a35dc335045e 0x11c29547058172) (w 0x1c2611a825e8e0f 0x41a385c2d50af5 0x132229c07508a6 0x1360bb86cd0892))) (q (q (w 0x10e421781cf048d 0x112611a8582848f 0xfbc307c03f0c1d 0x1c36235852102ee) (w 0x1c22387c239082d 0xb5c20b47118556 0x10bc01884168e27 0x1c3c1de8243039e)) (q (w 0x972387c4390b6a 0x131c21947158436 0xc4e18981068e2f 0x1c6611e802704bd) (w 0x1c6e13682730a61 0x1c76011823d04bd 0x1d238fc4bb059d 0x1a0a04dc09b004e)))) (q (q (q (w 0x8041194721834a 0x1c8e30d86208403 0x6622e1c0d90b85 0x4640cb47258136) (w 0xc7a08cc1a707ae 0x79c18e41a781fa 0x1ca605482868e4f 0x9fa329c0d70ca5)) (q (w 0x1ca4141472b80de 0x1cb616984368e53 0x972397c4890969 0x2ec0e04731846a) (w 0xcd41ce4733830e 0xe762da86dd0862 0x1c820d4c1a907b1 0xbfc1e84187830e))) (q (q (w 0xbac1d9825c8e6b 0x125e00684968e6f 0xe6239cc35707d9 0x109c219473b89d6) (w 0x1cfe321868e8e7b 0xd742c647418ce2 0x150a347c3eb0d1e 0x54c0de4743846a)) (q (w 0x10a6214843e8e8b 0x9f223dc47b0a35 0x41a3a3c50f0912 0x9fa08ac0c5022a) (w 0xdcc17b4749846e 0x172e16c85ca8e97 0x10023a6c0a500a1 0x9923a7c2bf0716)))))) (q (q (q (q (q (w 0x115c068475184da 0x10b41f640d1886a 0x1cf416f442d86ba 0x7ee0fd81d088af) (w 0x17fe1cc85ff0771 0x11aa39ec1a5095d 0x6c42fa4753895a 0x17d61f183e1035e)) (q (w 0x1d560d781b10029 0x2f23abc1d90b6d 0x13e402f80a38146 0x1d6e1c186d88eb3) (w 0x143a3aec0b3059d 0x73c2e2475f89de 0x146425d86988ec3 0x1d961c083fc8ec7))) (q (q (w 0x1a403280a10179 0x12ce0ac84b28ecf 0x17223b4c193079d 0x13c05e476b85ae) (w 0x115205ec06900ca 0xb6c12144558dfe 0x9523b6c49b095a 0x1b341f6476f851a)) (q (w 0x1dce0d283d68ee3 0x1b360a986cd0735 0x1a223bac0b5059d 0x1fc34440838106) (w 0x1a42041c083037e 0x2040de477783fa 0x13bc27e40818382 0x1dee32b83d88ef3)))) (q (q (q (w 0xfba3bec04302ed 0x10e204ec177013a 0x38c17e436786ce 0x1e0618183d08eff) (w 0x10423c1c0a100a9 0x1864240478586ea 0x1e1e204862e8c33 0x12023c4c2390959)) (q (w 0xe8c1ff478b8c36 0xaec20043a38802 0x8a418e478d870e 0x97a3c8c2830f1f) (w 0xffa3c9c23b0542 0xacc1f74795880a 0x1e660a986dc8f2f 0xfb23cdc2b304bd))) (q (q (w 0x8ec3cd479d86c6 0x8ec150825c8f37 0x1e8620283fc8f3f 0x171202cc04700b1) (w 0x33e06780cd819a 0x3362f9847d0199 0xbf223ec2ab0599 0x49c08545c58702)) (q (w 0x1e960d785de8f47 0xfaa3d3c08900ed 0x1cec28247a98566 0x1eae0ab811e8e77) (w 0x14d23d6c5d10af1 0x5d40bb80d9008e 0x8bc23e47af8f5a 0xee42ed8670845f))))) (q (q (q (q (w 0x1ece07082f68f63 0x6c41f247b58602 0x24c00a47b78686 0x9b412747b98422) (w 0x17dc31f87368f77 0x1ef618186068e6f 0xc52210c42109c5 0xe412844e38652)) (q (w 0x1f060c783088f7f 0x199a3e1c0bb0c39 0x125c11847c58666 0x1f1e01c8276892f) (w 0xb8a3e4c32d05c1 0x6f23e5c3b70bb6 0xc9c1cb83e7033e 0x1f360178688872f))) (q (q (w 0x1a1a08ec11d0379 0x7dc14147cf8652 0x1f4e0d581bc8fa3 0x1c523eac36b07d9) (w 0x54c3d54715843a 0x1f5e19e83e08f57 0x14761ab851d0d25 0xb4c06c84cd05d9)) (q (w 0xcde19b842e899b 0xb7a0ffc1ff05a1 0x1f6627f82d30986 0x128a3e7c2d50f9d) (w 0x10841b847db895a 0xb5c06182e086e3 0x10863c584b28187 0x12ca3c5c1a50ee6)))) (q (q (q (w 0x2d421d47dd834a 0x1f7e0a2810a8877 0x19fa3dac37b0f69 0x8a436d467f85b2) (w 0x138e16a84e28db7 0x174a28fc30f0a3d 0x53401045d382fe 0x1f8e0a080f88fc3)) (q (w 0x1f96193831d0a05 0xfea3f3c14f071d 0x1a923f4c2bf070e 0x83414e47178e2e) (w 0x71c14482830116 0x1fb616982de8fd7 0x1da3f7c17f0e41 0x1fc614482830116))) (q (q (w 0x144a3afc75f07a9 0xd8c266451385aa 0x1fce32583ee899b 0x1aa433547f58ee6) (w 0xdf61be83fa8d53 0xeda3fbc72309fd 0x29c14246e98dd2 0x29403b47f9815e)) (q (w 0x1ff61c684008ff7 0x105c018806d0059 0xc0c17b402d8862 0x105e3db83e080db) (w 0xa4c3dbc7550bc1 0x60430047ff8522 0xc740a4810a8c03 0xd841ce410b8646)))))))) (q (q (q (q (q (q (q (w 0x131c17782ed0436 0x5d40d0846f09d6 0xb4c20a81bd0102 0x38a177c15901b2) (w 0xd8617c82f5029a 0xa0c1cec08b0ff5 0x11be11282890bfa 0x125a400c343063d)) (q (w 0x5ca24bc2cd0e0a 0x5da401c1330262 0xee2402c6a50baa 0x201e0c087f78fee) (w 0xaec404c2bd0041 0x1f2616a87c89017 0x203601c808d04a1 0x52407c26f04a5))) (q (q (w 0xc82145c28f0516 0x8e42dc4811867a 0x205623b81989027 0x47a08ec1210239) (w 0xe341fe411f83d2 0xf9422083e08243 0x1cce0ac8732902f 0x1e961f187a507c1)) (q (w 0xd9a40cc65f0882 0x1b7c135436786d2 0x207600480669037 0x3e407b812d02cd) (w 0x59e048803c825b 0x18660d286190e41 0x42a285c1590a15 0xe0c010481f83ee)))) (q (q (q (w 0x78c17e4383870a 0x208e22f841e9043 0x77e01081df1035 0x6623d0c37f0f41) (w 0x101440c447b88f6 0x209e0a580e2904b 0x203a379c06f0de5 0x34c0b9480f8072)) (q (w 0x8342ef87551053 0x9bc407803904a2 0x20b613787be9057 0xf8a417c1c7050d) (w 0x1c5a418c1af0692 0xb5422b471785b2 0x29402a48338652 0x16a43a0859a80ab))) (q (q (w 0x190c16f47418b42 0x20de155857e906b 0x20e62d182ab0af9 0x160241dc2ab0af1) (w 0x1a3a41ec5a90556 0x140c2af8565106a 0x15d2347c5630d7a 0x1b4a319c5a70c66)) (q (w 0x169c2d483b70bb6 0x1e74321851e8bb7 0x190e2cc85910b4a 0x20d62b782350af9) (w 0xb7a41fc6710b35 0x20fc2d048418a06 0x1da41fc4c31082 0x190c2d34087810e))))) (q (q (q (q (w 0x53c0a3831e8c87 0x20e41ae883a9083 0x172a421c3ef07da 0x1b4c06c84c10bee) (w 0x16a42ca859d0b46 0x1a7433d45f78aa6 0x166c19485a08da7 0x10341e748458a06)) (q (w 0x13c627881d4908f 0x13fa424c50307ad 0x1dca41fc3b7107e 0x13c4143484b8a2e) (w 0x21363d383e689e3 0xedc2cc866b0b49 0x148c29086270c36 0x172a427c5db07de))) (q (q (w 0xc0c3bf485181b2 0x21560e3828290a7 0x199a103c2070465 0x8ce2b185030d7a) (w 0x5041d681c505fa 0x18c41038021039a 0x215415d83f907ee 0x140e0da882f014e)) (q (w 0x140c1f387a7105d 0x73442745038ff2 0x7c0d94667853e 0x1eb63d6854490af) (w 0x9ac13282710e99 0x164c33d855090b3 0x1a743ce467b8b36 0x21760a7831c90b7)))) (q (q (q (w 0x217e281814f0b59 0x1fe442f85bd0041 0x217c3fc81b90a06 0x140e11480208373) (w 0xa2404580a700ed 0x15c4348857e8b7b 0x8340ea4691876e 0x167a42fc1b90ff3)) (q (w 0x147a3e2c5a50f8a 0x1694196884b084e 0x20fc3e248618b32 0x6e40e385bc907f) (w 0x219617e86bc90c7 0x219e0a083ad107d 0x8232cc6590a19 0xfe41fb80af10ce))) (q (q (w 0xbf43e048678576 0x841e78141075a 0x18c4103886510ce 0xfdc1fc82bb038a) (w 0x9240e68863015e 0x6d40dc885f051a 0x217428185ac87ef 0xfdc43180af0502)) (q (w 0x1dc14441b98372 0x53e0a783fa87ef 0x140e2b982350b01 0x170a2dec1f70b79) (w 0xf40b94185830a 0x1f0615b82648b87 0xe6c2d0866b0b2d 0x109c261851709ce)))))) (q (q (q (q (q (w 0xb543e2485d85be 0xd8c2cb47c58b32 0xd5c2c6485f8b1e 0x166a42fc85f06ba) (w 0x192431c5930f3a 0x190a032c0690f06 0x2a404346438c0a 0x1e0e31d857a8153)) (q (w 0x219614180a9050d 0x20bc12882bd010d 0x2a4128486790aa 0xbf2054c855105e) (w 0x82434c38d01c2 0xfcc2e2831f028a 0x1b1c3688765057a 0xe24084831e8da3))) (q (q (w 0x1b961c486e490d7 0x21b618e81490645 0x7c4437c75507cd 0x15ec34a853690e3) (w 0x1e3e0fa878e90e7 0x15d20fac1f50f21 0x20dc2d344498892 0x18ce22486328f23)) (q (w 0x169e2d388070b51 0x166c2a581870a6d 0x19ec34e8862830f 0x1a7606c839e8cf7) (w 0x192e310864b07d9 0x16042a882ab0c45 0x1fcc31046238b52 0xa1c39480768fe7)))) (q (q (q (w 0xaf415d860890c7 0x12bc2a5460987fa 0x71c432458d8b1a 0x10ac28f818690eb) (w 0x19ec2918529098a 0xfbc1b1883a830f 0x61e0c383ed0f06 0xe4a163c01f058d)) (q (w 0x15b233dc31d10da 0x21de2b58543099a 0x15e42a284cd0af5 0x147e33b851e899b) (w 0xfaa33bc5990b4a 0x147c2d4487990be 0x21b4010451f8b3a 0xeb20fac72903ea))) (q (q (w 0xbf210fc21f0452 0x87a43dc3ad027e 0x143210fc02102ca 0x1cfe2cc859f0e7e) (w 0x1cfa43ec8690619 0x1cfe2cc859f0652 0x5260a2814905f9 0x147e2d481a50a3d)) (q (w 0x190e14f81cd0c86 0x7c1bd820710f5 0x190c180840b043e 0xa1c36a800f038a) (w 0x81e0e3872903ea 0x21142d386650e7d 0x73414f821f8e82 0x81e0e381f5040e))))) (q (q (q (q (w 0x9dc02f817b02e9 0xedc27e85c10152 0x109c286440b8012 0x16942cc832d1096) (w 0xbf406b80550816 0x5ca02ac1cd0616 0x544075c0eb01da 0xdfc0ea805502c2)) (q (w 0x1e9c43281c50372 0x3c08680850022 0xadc0fa82870daa 0xaec0e387290042) (w 0x4841834055840e 0xaec01080550822 0x71c0dc8729040e 0xa1c394884c80ab))) (q (q (w 0x1560e38055010b 0x130c30185130f05 0xedc31184ff09fa 0x20dc19687f481db) (w 0x3b607685a50b32 0xa0a086c2d50b35 0x1c0a02ac1c700aa 0x81e0ea81618022)) (q (w 0x18240c3c1870a3d 0x2a4139826d0786 0x7d417f8305039a 0x81c0dc81c700aa) (w 0x81e02a8675038e 0x131442286bd05bd 0x17dc0e688790a46 0x102e0e281cd10a6)))) (q (q (q (w 0x3c06a83030465 0x2a436a87a70792 0x734143872910ca 0x144e11483908153) (w 0x82054c1c70151 0x1a3a15ac2b50572 0x734289840b0606 0x6c278440b853e)) (q (w 0x7d402a840b0152 0x8ca054c207038e 0x75443383c30242 0x20bc36a8011039a) (w 0x13c634985508817 0xaec15e840b0041 0x7d402a81b90152 0x1efa02ac207038e))) (q (q (w 0x214c18440a984e6 0x21402a828283eb 0x127c2b04055838e 0x49c0b985a702f6) (w 0x934145828d0252 0x16b41a985c7053e 0x21b43c78021057a 0x1a42042c0550502)) (q (w 0xfac291849d0c4e 0x21415e829f0c66 0x21b41a982b50042 0xa040e685ad0f1e) (w 0x21a4405408580aa 0xc1c186829f043e 0x18840c5853c840f 0xad61db84ff0c36))))))) (q (q (q (q (q (q (w 0x34c0b9818d10c2 0x16c43e443eb8616 0x32c2d285990c42 0x5140308135056a) (w 0xfac18082fd0012 0x1bdc28a43eb82be 0x19dc310830109ee 0x18c06b82b50b4a)) (q (w 0x67c094816b02a2 0x57c05184f907d6 0x734333880b06fe 0x9240e2829f0372) (w 0xa34145824d051e 0x213a031c08500aa 0xa7c0e680630f82 0xa341248085038a))) (q (q (w 0x734146820700aa 0x75404281c500aa 0x156a031c055041a 0x11b4042c5410d3a) (w 0xfb40afc52302a3 0x16b41a9856502d7 0x81e031830505fe 0x28c030c061030d)) (q (w 0xbfc0e6820709f2 0xa3c12483050012 0x8340ea828d049a 0x18220c3c05500c6) (w 0x28c34b4207880e 0x61c15c86e300a2 0x924147824d040e 0x6e418281d50012)))) (q (q (q (w 0x28e0318055041a 0x61e2b287f30ac5 0xa340ea4207853e 0x1541068207056b) (w 0x8437282328573 0xaf415d8281039a 0x28c15c80550516 0x102e1ea856287d7)) (q (w 0x1f72213c4270a2e 0x146c2a585970856 0x158c21386210a1a 0xfac18186d1108a) (w 0x6e403180a3039a 0x8340ea82b9038a 0x100c2fa40a380aa 0x18e03182b90146))) (q (q (w 0x167442885d50d39 0x152051c5950aa6 0x4a419142b98ff2 0x158c403856087d7) (w 0x127e02a828d084f 0x66a27cc3750b59 0x6941ec850f08ea 0x66c0b585a88337)) (q (w 0x16b42e3835301fa 0x1ac02a8305051a 0x127c0e380630512 0x1dc04f80608a3f) (w 0x734144851f0ff6 0xa34126828f0492 0x1d441828009038e 0x127c0318055038a))))) (q (q (q (q (w 0x7433d823280c3 0x7340e3828900ee 0x154030828d051e 0x49c0b9406180c6) (w 0x6c1c785c70252 0x71c1448077003a 0xffc1d18401078a 0x934145849f00c2)) (q (w 0x18c02a81b9051e 0x49e06c854280c3 0x166a030c0610571 0x87c41c88330b66) (w 0x4a641f83b30f8a 0x176c094830101d9 0x1fec03b860d039a 0x7140e382890116))) (q (q (w 0x189c1db85608117 0xd4c2d383ed0a46 0x18c02a808b0b5a 0xa343fc408b80c2) (w 0x1042045c0550116 0x18c04583ff0746 0x15410682b50372 0x3b616a885c8117)) (q (w 0xbfc181839103e9 0x61c0cd883c8253 0xa3409485c701fa 0x7403581c50ea2) (w 0x18c14480770036 0x8340ea828f038e 0x4a6030808b00aa 0x32c09a819f0331)))) (q (q (q (w 0x143c262847505ce 0x32e42286210a2a 0x15442d0815901d9 0x5a442280cb0b36) (w 0x1b1c200810f06a6 0x1ac03b801b0252 0xbfc0dc81cd0512 0xa2c1478303038e)) (q (w 0x22c03181d5051a 0x15602a820d00c2 0x18e12787c704a9 0xdf203bc28b04a9) (w 0xec03b408b8576 0x3b60d2850a8197 0x1c3a087c4d70a49 0xce416f41298562))) (q (q (w 0x1a840304169839e 0x5543e94061839a 0x13fc30d81a882ab 0xb440fe87ec830f) (w 0x13fc26180bb03fe 0x2020cdc5070976 0x10e4218846502b6 0x2061f6836b0b6a)) (q (w 0x40cd8033048d 0x126c04081290016 0x10ac27e860309fe 0xabc2da84470a12) (w 0xd8c354400b8562 0x4a640385628103 0xedc27f861b0815 0x206040855c8337)))))) (q (q (q (q (q (w 0x39c1ca81810015 0x17341f6836b0222 0xa0a005c4fd0c06 0x155400581a990e2) (w 0x156c1db829f067a 0x2c14681a88017 0x155a005c29f067a 0x2c18541a98556)) (q (w 0x2ec019400b884e 0x2c2b041b983fe 0x7d6438831c8017 0x2e2b0800b0c09) (w 0xedc27e86030f39 0x15842ad800b0aba 0x22441782548017 0x197c1f0862d0d72))) (q (q (w 0x2c2b241ff851a 0xf941d283e68017 0xeb41008320843f 0x8ce401828a8403) (w 0xc1a147c7ff082d 0x34c2e1400b8016 0xc8c1128392856b 0xd1409e815d1002)) (q (w 0x5761698686827b 0x95215cc14501c9 0x18842b142e790ca 0xc8631085808617) (w 0x32a191c2b707f5 0x21c12a40cb801e 0x2c202812886d7 0xe8e15b86c28727)))) (q (q (q (w 0x87a1d6c8310b99 0x4a41d686810882 0x158a005c00b0726 0x13fc30d855d0cd6) (w 0x2154031421f876e 0x2e00585608727 0x1dcc0cb8327034d 0x69e0d2861b08ee)) (q (w 0x1f5a1d6c37f07f9 0x102e0a388110502 0x21a1b5c36b0509 0x21e1428255014e) (w 0x13ba220c12702e9 0x20d42564447846a 0x127e0ec85d888cb 0x1b5a005c00b060d))) (q (q (w 0x89c237450b85b2 0x7400d838e88df 0x89c11281ca8a3f 0x152e0d2858c844f) (w 0x6fc09c809908a5 0x7cc1fb4099837a 0x7442b4139803a 0xfde30583e683e7)) (q (w 0x114e2bc83550af9 0x1dca2c6c57d09c6 0x139223dc1a508f6 0xe7414444d189a2) (w 0x11bc3f3439d8506 0x16d22d3c3fb07fe 0x76406e85d9005a 0x73c17582ed0a02))))) (q (q (q (q (w 0x10cc1da8457098e 0x1882016c2d3046a 0x5462b181510a2a 0x16a60058457860a) (w 0xd8e2ae83630ac9 0x9942d8c1c90739 0x2060d480808b87 0x16c62f885b10ea1)) (q (w 0x15122e1c5c304cd 0x6a43f945d58e86 0x64413980648bb7 0x18a434e40658072) (w 0x17de41d87f28beb 0xc22304c42d0abd 0xccc3af46238b52 0x18ce11a855f0c4f))) (q (q (w 0x16a416985570aaa 0x3b42a146438ac6 0x157c216856481db 0x1fa42f2442d8b52) (w 0xffc2d383fb0746 0x2c2d485c30786 0x158c321842d0747 0x153436983ec885b)) (q (w 0xd542ce45a78b2e 0x7cc3f345e590be 0x197e1ff83fb0c87 0x32c258813903c9) (w 0x19d600585b10ccf 0x74c1a8824d1005 0x9360e380550506 0x2c0c785a90cea)))) (q (q (q (w 0x158c04085648ceb 0x188c21686750b62 0xe8c33340818016 0xac06284128747) (w 0x17cc0d2847b032e 0x145428784c508ea 0xae35e83d50ebe 0x158a062c17f1009)) (q (w 0x39c14581110056 0x63c12683a3108a 0x10b431180810016 0xf0c1ff402b8b52) (w 0x934015824f010e 0x16a4311818f0102 0xd42015c42d0016 0x72442c40818422))) (q (q (w 0x2052126c2850506 0x1b04076435180d6 0xae015855a81db 0x102441885cd102d) (w 0x10b6194851c8747 0x2c01583a30611 0x169e42f85a68a3b 0x157a01ec03d1005)) (q (w 0x16a6005802b0746 0x173413887550569 0x9342e182910526 0xad6005818f0056) (w 0x6a42ab849f0e11 0x19a42aa82eb05da 0xb4c1f68523094a 0x127e2b282ed86ba))))))))) (q (q (q (q (q (q (q (q (w 0x16a428e82b50ab6 0x10a62148242856b 0x17343aa813107c5 0xa3c32f451d8522) (w 0xad420183a30b53 0x93a15ac02b0016 0xa341e1825110ea 0x2c01582b50832)) (q (w 0xae15587f28017 0xad62c985f70b29 0x158a015c02b0acd 0x186429a45f78bb6) (w 0xa22333c5930c47 0x664035836303ee 0x1884325850f08ea 0xd8e2b28563034a))) (q (q (w 0x9c4333817f0a69 0x5ec0c886668ceb 0xf42333c67507a2 0xad233ac2710326) (w 0xd8e1b1800b0cce 0x110207fc0ff0879 0x143c23687ad088e 0x156c35e86210a2a)) (q (w 0x111e3a9869c8883 0x5ec323818f0881 0xdfc00586c5079a 0x101c1ff808b0bc6) (w 0x1fba1b1c56306c6 0x14b2220c51b0856 0x188428d842b0fde 0xb4c31985568ccf)))) (q (q (q (w 0x199c13885550ab6 0xd8e00583d106c6 0x158c1b181910ccd 0x17d62fa873286c7) (w 0x1c84314c6290ba5 0x5fc2b3852f0c67 0x7cc20046778a5e 0x8f611e85c88cf7)) (q (w 0x16a4340c3a306c5 0x163a2d4c3630806 0x5aa2d3c5a30b4e 0x1a2c2d380a310be) (w 0x5ae34085a90016 0xca401682ad0849 0x167422485a30bca 0x160c2ba85950a7e))) (q (q (w 0xb635e85cd0222 0x14e441c87c307d9 0xaac3e1867c884b 0x17962b3852f0ada) (w 0x14d433ec5d90c55 0x11f4167822d0176 0x19a425282ab0e22 0xfb429384bb0a46)) (q (w 0x37410c85b688fb 0x36c0bb80430082 0x18ac32084e302fe 0x11f42bc857b0a62) (w 0x1484236866909a6 0x10942f283ed0a46 0x16e2016c02d10be 0xb3c0ba877d055e))))) (q (q (q (q (w 0x14e405d817f0f12 0x148435e858f0ade 0x149c25d852308da 0x3da021c85f07da) (w 0xf1c003808501a6 0x190406b81d704ca 0x19a423684258c7a 0x10c2ad83ed0a46)) (q (w 0x2c016856510be 0xd8c2e686810b52 0x20e4248402d82d6 0x127c2c788350b2e) (w 0x8d421b40438aca 0x1554021857902d7 0x217c35e83ed0a46 0xb40c886490aca))) (q (q (w 0xb634085a90016 0x174a23ec205069d 0x160c29f84490ea6 0xf9c23e82828923) (w 0x11f63408363005a 0x16e62b385d30a5d 0x5ac298817f0d05 0x10ac23e819f0b72)) (q (w 0xfb4291852908da 0x16a435e849110be 0x63c364447d8d02 0x5ac2bc84cd0c7a) (w 0x11941f685230cd2 0x21bc2dc8131025e 0x148c290801308da 0x124442f83ed08fa)))) (q (q (q (w 0x1af401686810016 0xb412683630b52 0x14e441c8694805b 0x16520b5c8350afa) (w 0x148223ec5a3093e 0x16a4021449188ca 0x1af425640438d02 0xfb411a8521099b)) (q (w 0x217c021856b0af2 0x10e2d4868108fa 0x10c23ec1910c91 0x1592016c00b005a) (w 0xbb42af40438b52 0xbb62ad86810086 0x10922d4c6810abd 0x148c334846d0016))) (q (q (w 0x9c42ad835d07da 0x17342d480430b86 0xb4176828f049a 0xab43ba402d86c6) (w 0x93609987b88087 0x1f42127c28d049d 0x72419242ad8b7a 0x18c417e8021028e)) (q (w 0x1d9431c83fb0582 0x63441542ed8702 0x10961f4884286c7 0x10ca177c17d05dd) (w 0x1fcc2c145a989ae 0x16f61aa856c8b07 0xeb22f2c4af0a81 0x82c1d543ad880e)))))) (q (q (q (q (q (w 0xfbc2b2420b875e 0xeae11a84ad0a42 0x7b21d7c40b0f41 0x5420f6c4e30cf2) (w 0x102e1d184070c26 0xa7c2b183ab0b05 0xeae016840b0746 0x1512205c7630c41)) (q (w 0x143c18545838e7a 0x18ae2ab823509de 0x1c242e5c5d90b95 0x12b40ec84a30996) (w 0x8d42af855d0e2e 0x18ac2018557051e 0x17661d5802d053e 0x127c2d1849107dd))) (q (q (w 0x15541d585d9053e 0x1af21d5c55b005a 0xeaa248c403051e 0x85c24b449f85a6) (w 0xb340be81550eee 0x12ec215854904ba 0x146c309849d094a 0x188420385150a32)) (q (w 0xe541d18593056a 0x15e42b5802d053e 0x8b405d86e682ab 0x10c16682cf0046) (w 0x12ec34487090e0a 0x145428c849d094a 0x4dc24885930c42 0xa7c15d82bd0042)))) (q (q (q (w 0x11440d08724842f 0xb5c3b5841b085e 0x8bc38282b58092 0x129423b84bb0e22) (w 0xfbc29185210a4e 0x5542c782170b2a 0xecc24f856b0af2 0xb414f827b0756)) (q (w 0x20c42e686b682ab 0x5542b04217880a 0x17341ee86e48757 0x112c02c44918502) (w 0x16605d817f0ba6 0x3ec07b813f01c9 0x2de05b82ce81ef 0x4fe1cd84850385))) (q (q (w 0x156a0a9c1530381 0x70e2b185650c12 0x150a225c2350b9d 0x15bc2ba856d085a) (w 0x125e27885a0890b 0x3e224fc4070c25 0x72414140f98286 0x1d3414444f184ca)) (q (w 0x176642d867e8b9f 0x1502304c2eb0ab5 0x184258462b8d26 0x1314169865103ae) (w 0x156c2af83ef0a46 0x115425640618aca 0xca42f585f30202 0x14842ae85eb89a6))))) (q (q (q (q (w 0x19a428086bd098a 0x157c42f88790a46 0x1842b2855b0aaa 0xa7c0aa81930c92) (w 0xfba030c02d01ce 0x159429680bb0c3a 0x186030802d053e 0x11f231cc17f0a5d)) (q (w 0x18f603081550612 0xb414f815f07dd 0x17d429f464180c2 0x19042ca85a30aa6) (w 0x173a030c0610c7a 0x173e13282670392 0xec41d4814302c9 0xe8c103802c82cb))) (q (q (w 0x18842c9406180c2 0xea634f83ee840f 0x55403082b70059 0x18616c8316805b) (w 0x556112822105e9 0x88617c87e105e9 0xbe417a814d0721 0x7860f085ba829b)) (q (w 0xfb21d8c14b05f9 0xbda087c315021e 0x16ee11086310bde 0x43e16a8357021d) (w 0x1572276c1f709d9 0x7521abc55f06ae 0x20d412e41d5841e 0xe14192420f8afa)))) (q (q (q (w 0x7560ea80548bdf 0x5560aa81c90441 0x1521c2c3850f65 0xaec31b45f58696) (w 0x56405d813e8c7b 0x179429a8549027f 0x69427b854b0656 0x1da320c5630abe)) (q (w 0x3c402a80d302e2 0x1c1a5818f0d16 0x106432080778832 0x6c1a987e10286) (w 0x1926139864e8287 0x13dc31941438286 0x152c1aa84530a6a 0x158c03b86410abe))) (q (q (w 0x18c432481410832 0x6c0a183fd0646 0x50e0ff845680ef 0x82a191c1ff02a1) (w 0xdfc1d681410286 0x127c191407780ee 0xe3c40483fa8287 0x197a03bc0770286)) (q (w 0x1de03b82bb0116 0xc92045c2730ed1 0x51c2588143838e 0xab415e83f90366) (w 0x7960f981e500ee 0xaf4191c3890041 0xfe61ff83fd0f1a 0xfe222bc2b70b61))))))) (q (q (q (q (q (q (w 0x1de22b807703ca 0x79629e80590b01 0x1f721fcc4410ee5 0x14d42a485790c52) (w 0x115e31487ee8883 0x17922a5c5390afa 0x11062a58441034a 0x152a1fcc3f90a59)) (q (w 0x11c21fcc3f90666 0x160405d85d30e3e 0x101c20183f90a7a 0xfe603b82b7053e) (w 0x6442d5805507a1 0xe40c8823304e6 0xfe4119c2730f7e 0x6cc31887e287f3))) (q (q (w 0x39409645ab83e6 0x63c2d585e58036 0x1f8407c45ab8016 0x8943f840f98042) (w 0x1794200800b01f2 0x3e62d5800b031e 0x101c00383f90882 0x3e42a8444180ee)) (q (w 0x120c02d82ef000a 0x11c238846d089a 0x160405d817f0ba6 0x11042c985a10a7a) (w 0xfe403b84070806 0x1611983f90b62 0x1b202dc3770bc5 0xf341f9802101c2)))) (q (q (q (w 0x152c2d0406d8606 0x2d405c86dc80ef 0x146425d82cf059a 0x44403b85630c42) (w 0x55405ac2870516 0xbf40e480b481c3 0x3841e181210296 0x2d6002838d026e)) (q (w 0x202c05a84030831 0xaf414f80cb0daa 0x1f742a040b58466 0x32e310851b0856) (w 0x2d412780770ac6 0x8cc15d82bd00da 0x101c37a406d800a 0xfec1e185ba816b))) (q (q (w 0x386010838d0ffa 0x38407cc38b0cf5 0xd4c31540e1800a 0x13ac07182f70243) (w 0x1dc42286210a2e 0x14f431487328517 0xa2c177c5810aa2 0x179c2ae428b80ee)) (q (w 0xe2e310851709ae 0x166c34984d109c5 0xa240f3838b0aa2 0xffc1fd80a706a6) (w 0x211403b828b0786 0x38400d8233051a 0x38600280b500da 0xa2e27184d71095))))) (q (q (q (q (w 0xa2c2bd80590a6d 0xd4c422807703ca 0x79c1ff84010806 0x9541418087005e) (w 0x2d4036823301c2 0x7241d84059800a 0x21e3f8838d0ffa 0x72442940e18042)) (q (w 0x6c20080a70512 0x3e407081210517 0x188428b84eb000a 0x211403b802f03ca) (w 0x1641e8824f04a6 0x1405a806d0466 0x1b60e482f480b3 0x38620080a70512))) (q (q (w 0x100c090c6670ac5 0x8cc02c8303079a 0x100c2fa4059800a 0x8820f2c3cf07a2) (w 0x10642fa43b18786 0x7141d883cd07f3 0x92439482830576 0x1405a81c703ca)) (q (w 0xaf42dd405980b2 0x79631e83fb07fa 0x9cc1e384190241 0x5b402c412180b2) (w 0x792090c12104a6 0x79620382ff06ee 0xd821d8c3c507f1 0x141d881c5031e)))) (q (q (q (w 0x140f2812100b2 0x9540fb886480b3 0x1640028381097a 0x79615686c68243) (w 0x840e281490285 0x79415d82bd0242 0x16600280590702 0x16415b81e30ea1)) (q (w 0x7840104005800a 0x724432876e80b3 0x1443e8121838a 0x1540e482e68293) (w 0x14186834b10d2 0x1cec1db40558292 0x15401041498652 0x158202ac2bb057a))) (q (q (w 0xa340cdc8450336 0x156002805505cf 0xff4432876f0821 0x16ec0aa81c50bda) (w 0x1415e82bb0442 0x12cc2a0405580aa 0xec61c687b28697 0x15600282e700a9)) (q (w 0x109a0ffc40503fd 0x1541fcc1ff000a 0xbd40e2806280ab 0x1402a83928883) (w 0x1684271859a80ab 0x11c40d2884888e3 0x152238c61b09a6 0x1dfa02ac00505ce)))))) (q (q (q (q (q (w 0x134605382890392 0x1402a81ff084d 0x66e002819a80ab 0x109e1ff83770821) (w 0x13b2271c87d0441 0x138c09081f702c2 0xe0425e880b000a 0x48615d82bd00aa)) (q (w 0x17bc27d81470ec9 0x484220816183ee 0xe04002880b097a 0x15602a81e500aa) (w 0xdac05281e30c19 0xadc1418285038e 0xa340cd40a580aa 0x18c441040a5814a))) (q (q (w 0xadc07c41218d6a 0x15405283770242 0x38418084d08243 0xddc35a81210036) (w 0x29602a82b7014a 0x29402a82b703c9 0x1415b806280ab 0x1e9c1fb86d4814b)) (q (w 0x48435e883e8243 0x1405281cd105e 0x1417382bd00aa 0x66e4038592814b) (w 0x87a173c66d0ab9 0x142b080a503fe 0x7fe3ec83b6814b 0xdae00280a50725)))) (q (q (q (w 0x13c4135826f0e99 0xa0c0e4828506d6 0x2402f40a5814a 0xdae335855c84df) (w 0x201c052828d0ac5 0x2940028560814b 0x3d606980f4814b 0x130c3f683270639)) (q (w 0x71c2ad83b709fe 0x2941f98063039a 0xa3400282b700aa 0xa1c0e3876e80ab) (w 0xf941a18089011e 0x294146805507c2 0x15600285610252 0x157a044c28d0fa1))) (q (q (w 0x2242b1408f8b66 0xfe404780a500aa 0xb32002c0050ac2 0x724144405583fa) (w 0x5d406180028113 0xc62001c1810092 0x77408283590432 0x134c12f8261047a)) (q (w 0x123c27e863f09fe 0x744245848d0006 0xba4194867100aa 0x13f42e084ff0986) (w 0x159c1db85070976 0x23e002829f056e 0x18fc39881d709c5 0xaf415d83b709fa))))) (q (q (q (q (w 0x1152052c08f053e 0x5d408d80cf0186 0x130c0c08789095a 0x1c2c19487cf0cf2) (w 0x13f42e084ff0986 0x1c141db85090856 0x141c25d808f014a 0x23e15b829f076e)) (q (w 0x75c0c0865502e9 0x23c2b7857d0e62 0x18fc2e0838d053e 0x1415b83b709fa) (w 0x157a047c5610aba 0x8d438485f90b96 0x1af42ad855d0aaa 0x13f431f8505098e))) (q (q (w 0x1414f808f076e 0x76c0ab8822814b 0x1aec194822d0736 0x114c38286a50292) (w 0x2942bc857b0afa 0x141c27584c70976 0x23c14f83b70a0a 0x117c0ee408f856e)) (q (w 0x97c0258731087a 0x8d41db84fd0c7e 0x23e0478560814b 0x1552067c3030761) (w 0x1b743584157800a 0x5640be84150e0a 0x10ac25c84e90246 0xed421b84330a82)))) (q (q (q (w 0x48e19482d5046a 0x12940ba86530e61 0x48c2ab41db88da 0x55c14f8137019e) (w 0x23c002802d056e 0x16ba047c55f0aba 0x1cc419040cf85aa 0x13fc27e861b0c7e)) (q (w 0x7f633b85728247 0x15840478217043d 0x8f632b8320843f 0x101c17f81410415) (w 0xdfc10f802d075a 0x23e15d8005011e 0xc02a848d03a1 0x170427f84c305be))) (q (q (w 0xecc13085070976 0xe27e863f04ba 0xa7c001832703e9 0x82e00282b70ace) (w 0x23c3b284910712 0x9860c08174843f 0x82a18cc5c501ae 0x87c0a388010526)) (q (w 0x13f42e0831903ae 0x82e0478389076e 0x51410fc1f70649 0xa7c39881d70b8a) (w 0x23c27e863f0712 0xc6415b85568633 0x153a105c3b70416 0x171443480d7073e)))))))) (q (q (q (q (q (q (q (w 0x17042bf825d03ae 0x82c2b043198c7e 0x186c3b985728417 0xf5a1acc4ff0246) (w 0x8d412e81a50d96 0xedc2bf85710b4a 0x171419381d706b2 0x10443b2814b1082)) (q (w 0x1415b829f0416 0x10141d7420b811e 0x21ac40f43598712 0x6940c483db064e) (w 0x1ed400285730a86 0x584380418986b2 0x48e09183b682c3 0xd6415b829f0312))) (q (q (w 0x586047816103ae 0x8d431083190a1d 0x5842bf85710b4a 0x23c14f820b06b2) (w 0x18020b0c005056e 0x12c3ab873706be 0x5d40bb80db0092 0x6041e084fd0b82)) (q (w 0x46c02a80d08313 0xe5a02ac5f30fda 0xb4c17580550922 0x5d438280db051e) (w 0x1cc42bc81810d3a 0x131c27f84c3041e 0x142421585c10a0a 0x13f431f85070976)))) (q (q (q (w 0xadc04783ab076e 0x17fa105c005053e 0xc9c052822d0436 0x604147849103ea) (w 0x29614f8389026e 0xc9c16f81cd0961 0xa3c24881f505a6 0x13fc2618389014a)) (q (w 0xadc04783ab076e 0x152052c1d7000a 0xa3c24881f5064e 0x60434e817501b6) (w 0xe2405285790e0a 0x10ac2e084ff0986 0x13f428384bb0a12 0xadc04783ab076e))) (q (q (w 0x180202ac005053e 0x15f42c780a583b2 0xedc27e85c100aa 0x82c00282b70756) (w 0x23c1ac816102ae 0x31c38c809880ab 0x4640cb819902ea 0x11dc2e0863f0856)) (q (w 0x13fc27e85090c36 0x6940c083bf030e 0x180204cc5670ae6 0x31e1db84fd0b82) (w 0x66c091811983b2 0x9ec1878099047a 0x23c0b083ab00aa 0x156002829f056e))))) (q (q (q (q (w 0x2661c48147043d 0x1202091c3030709 0x6941c484b3034e 0x48c2a184030ae6) (w 0x2643b283ad0ade 0x1402a802d011e 0x8840ea84b0826f 0x1401682bd0576)) (q (w 0x61e1e1881c82c3 0xfc05982f70322 0x5d40bb81c101ae 0x1cc425584730856) (w 0x564177816103ae 0x16842c0855102fa 0xeb41c482b7053e 0x48c04c87650806))) (q (q (w 0x23c02a8005005a 0x10ac1a54159826e 0xb409186210a36 0x14520b0c1a5000a) (w 0x1534310817d03b6 0xb4091838902c2 0x2641d68137000a 0x56414f808f00aa)) (q (w 0x5860d28420826f 0x4dc190857d0a8a 0x100c1d682b702b2 0xb409180990eca) (w 0x1560478055000a 0x202a047c181019d 0x7243f8405580aa 0x10c2067c2fd0133)))) (q (q (q (w 0x6840de41378342 0x6520acc7ab0862 0x44e0d081bd0226 0x1ff40a5801b019d) (w 0x1772067c38d00aa 0x154200414b86fe 0xedc26684fe832b 0x29412e41a7846a)) (q (w 0xedc27e863f0b82 0x33c0ab83ab046a 0x1802052c00504ae 0x13f42e080a50552) (w 0x33c1d5855b076e 0x21a052c00504ae 0x8540f640cf8036 0x15f4229858d0292))) (q (q (w 0x14043c4841b0926 0x130c16c845304f6 0x141426384ff09a6 0x15ec0028567076e) (w 0x29402a80cf0af2 0xfc04c85fc819f 0xedc27e85c102ee 0x33c02a801b0302)) (q (w 0x29605285568133 0xe2405282ad0d69 0x4a402a814b0132 0x21c01640998ac2) (w 0x15400d80050132 0x26605d852c810f 0xca40a487990735 0x96412d8002814b)))))) (q (q (q (q (q (w 0x13f427785c102ee 0x6041dc82d50652 0x16d2001c5670ada 0x294218835b0e2a) (w 0x13ac24d82350106 0x19e427e863f0a0a 0x1f3c08d84ff0986 0x155c1dd85090856)) (q (w 0x15407c8021012e 0xc2ae8181010e 0xaa43984003800a 0xe00185608107) (w 0x15f42cf808f0b2d 0x1aac00280030ade 0x1ddc3d5400380aa 0x622047c39b0732))) (q (q (w 0x15ac06380170552 0x13fc11a84cc802f 0x5e0d38016812f 0x130c26385010bd5) (w 0xb640c284ff0a0a 0x159c2298579076e 0xe540018005002e 0x15b404b83ba802f)) (q (w 0x3740ba4097800a 0x20e0ec8082814b 0x5c2bd8181012d 0x85c2c740178006) (w 0x13fc10b8464812f 0x60416c80050776 0x25e00b8003012e 0x5c04b82170b2d)))) (q (q (q (w 0x4a400180050756 0x5e21384008007 0x82001c0030ac1 0x20c0634097810e) (w 0x20e1db84fd0c7e 0x65402a82ad0005 0x1bc408c82ea818f 0x131c1c083530ad6)) (q (w 0x33e00283b70a0a 0xe0406780830ab5 0x20e2ab8003018e 0x31e200878507fd) (w 0x1404181e50755 0x5da001c00300aa 0x6041df84fd0b82 0x840f1860d007e))) (q (q (w 0x1ad402a8795071e 0x17f2041c0870006 0x2ae05580a70112 0x5a067c5110ac5) (w 0x21c01080ab0106 0x133a00bc0550006 0xd4c0eb819b0d7a 0x2ac04186b5002e)) (q (w 0x15400180870042 0x9940278278802f 0x8400280170c1a 0x5e0018055010e) (w 0x3ca041c05503ca 0x1e8c0928085031a 0x17341ee80e50b8e 0x2c2e187d104f2))))) (q (q (q (q (w 0x13f42e083ff010e 0xedc002800300aa 0x5a005c083002e 0x2e02a800b055a) (w 0x5c00582ad018d 0x7cc35a400b80aa 0x154001800b08de 0x18dc04b40038ac2)) (q (w 0xc01680550806 0x8d42ab400b800a 0xb542d48314802f 0x20e2aa80170aba) (w 0x79c0d783e3064e 0xd4c0db82890b9a 0x1401686b30702 0x100c1ff800b014e))) (q (q (w 0x2c05580550006 0xc02a840307fe 0x1543f580588017 0xc01680870016) (w 0xa2c0704059800a 0x154043c005005a 0x125a04bc00300b2 0x211423884e70716)) (q (w 0x31c0f381ca818f 0x101c016830305e2 0x1fac04b83530006 0x31e002800b00aa) (w 0x386422847b0ac5 0x35c058803f02f1 0x7bc14e82f9011a 0xa140f3847108d6)))) (q (q (q (w 0x38403580890512 0x1640168055018e 0x2c04b835307ea 0x2360028003080e) (w 0x1a2a04bc0ed0ae5 0xd4c04140c78606 0xb41fd8377108a 0x29c005828903ce)) (q (w 0x16402a808d07fe 0x5e2041c0050006 0x11c417c846b01ae 0x9940f3803f0786) (w 0x1ac04482890bfa 0xd4c05583ff01c2 0x20c04383770016 0xc016805500b2))) (q (q (w 0x1e2c2a1400b800a 0x2a02cc5730ade 0xc02a802d03ca 0x4140cb4003800a) (w 0x2e0bf853a800b 0x2c202ac0970add 0x162a035c3f307ea 0x20340344083846e)) (q (w 0x1a601d819104e6 0x21e11b82350aed 0xb2a044c2110531 0xf32046c2c50006) (w 0x9343d240978606 0x2ae19a8336814f 0x38618284090df1 0x3b605681c50ea1))))))) (q (q (q (q (q (q (w 0x63c1e740f980a2 0x9b4370411984da 0x167207cc0f90253 0x3162d18595018a) (w 0xfbc29186690c11 0xbac15285848293 0x5241f685230cd2 0x14da062c0c510be)) (q (w 0x31429f85350bb2 0x3c40eb813d0d7a 0x6c05680e50ea2 0x100c070803f00a2) (w 0x34c003824f09ea 0xc0c1368119078a 0x31607c87bb0bbe 0x1af42b2885f0291))) (q (q (w 0xb240eb81c9063a 0x3142f88269053e 0x3e43dd824f07ba 0x46420180e104da) (w 0x142062c3630606 0x3861348265015a 0x11b41f786fd02ed 0x3c623f86030906)) (q (w 0x31613680c50c0d 0x1a1208cc3050c0d 0xd4c1f6413d810e 0x148c0ba80d705f6) (w 0x5261da843708e6 0x21e09e80870acd 0x1cc209ec4490006 0x52e155863b09be)))) (q (q (q (w 0x5220abc1fd0aca 0x148c252887305aa 0x1c042b282ab0c76 0x14c20a4c15703ae) (w 0x5ec0a485810c32 0xbfc13a87870e6a 0x188408686ee8293 0x186c12e81d70e02)) (q (w 0x18ec2918521094a 0x11a42b285570556 0x43617f81490322 0xabc158846d0099) (w 0x192c3f9817d0a2a 0x4f411a82390642 0x140c09e802b0a06 0x4f60c186188057))) (q (q (w 0x21c1d185030056 0xbfc32d810d0baa 0xa9430e86108057 0x52605d810d8aca) (w 0x60e29681578ab2 0x148c23685d30a59 0x26416741858c76 0x65639185208313)) (q (w 0x2d40cdc7f30ac9 0x15920d3c4690ac6 0x6a42b241b7854a 0x2d605a81a70353) (w 0xbfc05a847d0ccd 0x4de0d18136816b 0x2d623480b50ac5 0x1c84298871b0e19))))) (q (q (q (q (w 0x186c301842b0c76 0x5ec310850f0a36 0x63c1f4802b0322 0x3c14d41a7816a) (w 0x2d40c8852c837b 0x69c2b241db8816 0x69e0ed829f00b6 0x203c3df820d0535)) (q (w 0x76e13980690466 0x520f2c3090df1 0x24c10681c707d6 0xd9418a41ed849a) (w 0xe405e41f583d6 0x1a6136819100d2 0x2f635181490a59 0x2d20a4c119108d))) (q (q (w 0x148c30840b5831e 0x82e15084a083fb 0x1572106c34307cd 0x6bc1f1420f8652) (w 0x155c250852c8423 0x28e05185a2842b 0x7cc1fe822907fd 0x87e2de856e842f)) (q (w 0xc92110c4890a1d 0x19143cb423d8fbe 0x137c3cd424d8566 0xde401042598f2e) (w 0xc6c17a425b86f6 0x93611d824c850b 0xa2e01081550eb5 0x532133c27904cd)))) (q (q (q (w 0xa12113c2f5044e 0x8f42e242798392 0x28404a423d8702 0xa163a383d48143) (w 0xa662ca869d0aa5 0xf4108429d87de 0xdc04982508423 0x24e3a98174806f)) (q (w 0xe7a154c3030ce9 0x232093c543024e 0xffc1fe851f0452 0x11b40fe42298806) (w 0xab62e8854683fb 0x2261f2808907c5 0xace2af87390ab9 0x4c104861302c9))) (q (q (w 0xf841f187550812 0x9bc13a41658812 0x148c239829c8413 0x9be35e8437076a) (w 0x9bc15282ad0b09 0x1af41da84730532 0x20e041857484df 0x21dc11b81570a65)) (q (w 0x55e015826f0106 0x19340ab834704e9 0x177c2e6833d0c26 0xf340bd81650692) (w 0xff20abc4090796 0xdfc2f14165815e 0xfea137c021011a 0x205a14cc3fd015e)))))) (q (q (q (q (q (w 0x15620abc40902ae 0x102440c429d8476 0x156411b8554855b 0x161411b856a856f) (w 0xaf615285688577 0x15a404181fd024d 0xaec0438347060a 0x55c17f83a3055a)) (q (w 0x8dc1d185588107 0xb4c22340838106 0xbfc18285410ab6 0x232041c08302ae) (w 0x1d9435680af042e 0x47e0f5811e824f 0xc8a0abc1e306c1 0xafc1be41eb870e))) (q (q (w 0x25e0c9809683fb 0x1dbc11381c910c9 0x48414142278006 0x20bc04181c70e52) (w 0x5bc3b74121851a 0x43c2ae416f8242 0xc11380a30b4e 0x4bc07d832703ce)) (q (w 0x8141a78131078e 0x5bc1f3876f10ca 0x1c20c83c3051a 0x20c090824f04e6) (w 0xe4400d81548147 0x78c17a40fb844a 0x3ee07d806c821f 0x4cc1f283c50079)))) (q (q (q (w 0x81407d834f0c16 0x20c051802d0006 0xf40f7886e807b 0x182c437403d90c6) (w 0x46041803d0022 0x15942ae842d0a81 0x48639c8782807b 0x20e441a82d50ddd)) (q (w 0x1bb4090412f8b2e 0x4862ae812f05aa 0x20c05180030aca 0x4bc00b8554825f) (w 0xf42af40178146 0x5c041802d0552 0x4600180a30022 0xe74144809f0411))) (q (q (w 0xc1e180fb0fe2 0x64404180a3005a 0x243b382710eb2 0xa4c28e80d302e2) (w 0x5e00885cd0322 0x75c04fc44b0aad 0xbc071855505fa 0x3ee1638513053e)) (q (w 0xbd40eb809f0aa9 0xb1c28980fb0606 0x27e0178083053e 0x75c2aa814b0aad) (w 0x4e4181814d0aca 0x64400b8173013e 0xc1498083005a 0x28c00885cd035e))))) (q (q (q (q (w 0x155c11a8120802f 0x27e2b284850006 0x20c0518003002e 0x99414081ca802f) (w 0x1fe400b827103c6 0x5e00880a3005a 0xb3c01e80bb0a71 0x15941f785270976)) (q (w 0x5c0418003053e 0x28c0ab802c807b 0x27e001809e81f7 0x3ee051808301f6) (w 0x173c1e483c30421 0x20c07d809f007a 0x442e680170526 0x59c0b9403d8146))) (q (q (w 0x6bc01e80d3031e 0x28c00885cd002e 0xc0c206868a8023 0x1e0201ec0b5002f) (w 0xf204fc2730326 0x52201ec0110006 0x440e140a384da 0x46201ec03d0006)) (q (w 0x8fc39540fb84da 0x10e42e4800d054e 0xf2a006c48b091a 0x6c406a41198806) (w 0xf9414b85e081ab 0x4be13983d08243 0x24032c06900c9 0x4c624781dc80d3)))) (q (w 0x14ba099c12b0479 0x15e209cc5730c32 0x14e20a5c5810b06 0x14b20aac5a10c32) (w 0x59e12f8047808e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2089179),(2,172630506700835),(5,136349643374649),(6,856752735765985582821241356322),(8,139104932937947),(11,9372081033455855263913),(12,222656339492894),(21,9372067518258322505896),(22,136904634491092),(27,972894630185246873),(30,1121528264315855017),(33,23623032863),(35,10201260055),(38,767556375221621368634371932178),(42,76171182126835890903695444),(44,9298239993619690651732),(45,1148554810352263390),(48,13355938164705535516714),(49,1117013668229980356),(50,136903493099656),(52,136903493222553),(53,77682892826165798889537686),(54,130857454854347),(59,1135039061855240304),(64,1135039063399309484),(65,16980582641),(66,20805632168),(67,119861130461267),(68,9445872496306011209884),(69,1153058408100077721),(70,122609909481630),(71,61151384105179070044943191091162890268),(73,53881573146662),(75,1153058409308037273),(76,1245217),(77,1270064574820999191),(78,1720545490481119263),(79,1121523315103834265),(80,66497856770734982150938772),(81,76776087826056621218791593),(82,170431214977071),(83,1153060607660564669),(84,136903963353241),(85,213312839983132),(90,136905372786857),(91,193520354959385),(94,1153061159295443035),(97,195720317820963),(98,1139547609352544425),(99,140754200354985),(101,11275313265),(102,107598382906334463624708114),(103,208924121636971),(104,2804103279580172009500),(106,9334881258197744853140),(112,118761685827736),(117,1049442078613102740),(118,9187446939738451468439),(120,11843931209840542605368),(122,8560081978854747717768),(123,8560325179281939660936),(124,1121514519011041432),(125,1121528812796551337),(127,1783468336412450846),(133,129758144315564),(134,17046396960),(135,130857454854359),(137,1441324507842584602),(138,1342130966160039973),(140,1148557009912398040),(141,175925618909221),(142,175929175769133),(143,32342123319908009335046172),(144,1153060608600088764),(145,1121525515335098537),(147,1153061708111864022),(148,1121514519011041430),(149,130857655943341),(150,72544109294885952004866184),(151,1121523864859771033),(152,213861857345607),(153,9408911463511305568454),(155,26374406205),(156,1135023664531144760),(158,8388943897),(159,34156213174231239150084121),(161,130857655902378),(164,9372081033454244266153),(165,9298194958722928615510),(166,76775645036654204835971270),(167,1153061707239121071),(168,16913318056),(169,1441214006924009504),(170,1135039057694163000),(171,127558852731048),(172,973117589113193549619181895708),(174,66527702081572),(175,25704579240),(176,209465354625065),(178,1153061708313125023),(179,1540314641753366610),(180,1603350193397997645),(181,103372529604021811431014512),(193,17047437464),(194,10201587799),(195,636376444421967965014077939862),(196,23623565406),(197,8120942617),(202,3137661),(205,17046675550),(211,136905372786813),(212,17047404639),(218,2080959),(219,17046429787),(220,106395655219750747506909202),(222,1135028616763637933),(234,128107803214021),(237,9298280527668624695432),(239,1148536114157699222),(240,127008291545284),(242,77380440014875343374164136),(245,140203773485214),(246,129207448936637),(249,1695935),(250,109411771653785653128945743),(253,178126521458757),(254,1153061708514386127),(255,66527702081604),(256,633898146676459639960375787690),(259,208924122595430),(260,537330662403452663921068130452),(261,50033618206745),(262,1139539913106489500),(263,15704399981),(266,117657945489490),(267,17181958351),(271,8855491114249071943764),(272,3121499),(276,631425893781194106770076385470),(279,1585336895406792781),(281,136903896244377),(291,841824919265624663074185379860),(294,69825095983174),(300,69825095983126),(301,132507192058014),(304,20804739110),(307,9150584977888942162070),(311,9408961006404600709278),(316,1067482319874220235),(322,4612172458870298001482),(325,1058473471284461726),(327,140754468823259),(332,140754603065503),(334,14630445139),(340,1121523315238051993),(345,210022828949631),(346,94904329700446785025310743),(347,14631469139),(348,15436439719),(350,981901275522916436),(353,139652943790294),(371,27986313341),(374,1153061708111864023),(389,3113212),(393,90069069184355891866329122),(415,132507057873052),(422,3121521),(424,27985666108),(427,131957099847791),(432,127558852591784),(435,1751970081485447198),(437,25503285373),(440,38085258972482823352860702),(449,131407411994782),(467,1148554810352271576),(468,20871897182),(478,544982289659396116),(479,3080313),(504,194072326029406),(521,198180376320163858),(523,140754468823260),(525,26642497554),(526,27179368466),(527,217708402933788),(529,27985420396),(530,1720507014487654527),(532,53881774686276),(533,3547457),(535,213310356422684),(538,222656205258780),(539,28253634642),(540,213860246470686),(541,351322555464122401),(543,28723396690),(545,3514711),(550,3514649),(551,3219739),(554,3136320315491635994658),(555,8389320729),(557,3219755),(561,3514715),(566,3449143),(569,3547447),(570,3383611),(571,3416379),(574,136904768675993),(579,21542715424),(580,3383643),(589,3416405),(590,3449173),(591,140204444623017),(594,3449175),(595,33249260510085932840009798),(596,3416411),(598,27985199186),(599,62129319673897),(600,129207314727108),(601,175929444237353),(605,3514721),(609,3416421),(610,3449189),(611,3481959),(612,544992184458739750),(617,3416427),(619,3481963),(621,37480832969676653955743772),(629,3481969),(631,27716763730),(633,9298240007917838966981),(634,118761551593629),(635,11275534393),(636,1148550411970240709),(637,1157557611157856458),(640,196819964190755),(645,13355951675504417628234),(646,195720318378052),(726,130857723322565),(730,215509513912350),(731,351306061984284690),(732,1396233546457350228),(735,3137657),(736,3383607),(738,1148547113099509926),(740,26105626642),(742,139103053766828),(744,170431214977065),(745,20804460569),(747,495454789795512358),(749,14362337405),(751,139103053717676),(753,1148554810352320734),(756,1085496718316355754),(760,1121518367436087446),(761,195720318345252),(763,16913186943),(765,25502392433),(769,3383679),(770,8523817054),(773,131957302050973),(775,118761684983831),(776,25636626523),(778,1153058408234655928),(779,1121523864994226360),(780,8389066777),(781,3416445),(783,1153061708514517182),(784,3113085),(785,1035911485568368696),(786,25636626511),(787,68727060840530),(789,1657417029433278572),(790,139104396091548),(791,1153058409979633880),(794,8523817070),(796,116558433779769),(797,25636626519),(799,3383639),(801,1080995317913796799),(803,1148554810352296158),(807,140754200232089),(812,66527702114372),(814,1117025214779031651),(816,32342123319906909152313362),(817,1022571721894742168332751560786),(818,8389599340),(823,1261038683667218452),(825,69826370797606),(826,1121523864993865881),(827,963886878691401812),(828,195720251088973),(830,13208364209365737652247),(835,66527702040612),(836,186922815889428),(838,140754602934383),(841,1657386792662171689),(844,23623090201),(845,27717001310),(846,20804591657),(849,140754200223897),(851,27985420401),(854,1153061708111864030),(855,1040453574142967960),(857,1148557009912447198),(861,202317723713613),(862,15705358435),(863,71939646596765414036332702),(867,1148547113099706558),(870,13578199816264370028591),(871,140754602672223),(876,130857655943342),(877,15772410063),(879,140202699579566),(884,8121016402),(885,186922681647181),(887,69825565802578),(889,409869350485639195),(892,1153058409375523029),(893,218259165700130),(895,213860716535842),(896,1085496718383702214),(898,23623090205),(899,756688306120753175),(900,1540282755446382614),(901,128657222557782),(902,1873616206671372344),(905,26374594578),(910,1540282755445858323),(913,3416189),(915,130857723322443),(916,120960977551519),(917,1558297154224275485),(918,28253675602),(919,2892123),(920,1540282755446382662),(921,175929444081689),(930,1441214007192518703),(932,1558297154224300058),(933,1085496718383702182),(934,10403119255),(935,1148544913002586302),(936,1121518367436087494),(938,16980213949),(942,23623639134),(943,68726725296210),(944,3136257265096450080786),(949,26106159122),(950,229255489953874),(952,1720545490481119279),(953,25502392428),(954,23623090207),(956,25300844626),(957,8389599292),(965,68727060922409),(968,1144050659156230239),(969,188022595969046),(975,188022595969094),(978,140754468831445),(980,1720444884026613847),(981,4169315483214023999516),(982,11438017271273236381752),(983,11438017271272162394153),(984,544997684500004920),(987,1153060608600015004),(989,1121517267924459716),(990,136904701575337),(997,66527030706212),(998,186926976655445),(1002,210015244574767),(1005,23019143250),(1007,11544125607),(1010,1080994766009639021),(1011,8855513644349823500479),(1012,1153061708111732943),(1014,195720318345284),(1015,21475860505),(1017,8523849822),(1018,69827377856606),(1019,8389599288),(1024,1139541563380416668),(1027,1024121),(1031,118211795779737),(1033,3800412130787461488670),(1037,1148536115768443030),(1040,130857387614374),(1042,140204713058517),(1043,12819169447),(1044,846777896626626708),(1046,120960709206169),(1058,138554573144173),(1078,129758144315567),(1079,139104060408012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2440986,get4 s2440986 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2440986 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x82a0b7c0bb0a79 0xa842c041938476 0x87c02a41c38b12 0xe0418e40558ad6) (w 0xae05a802a83bb 0x4ca0f7c2d903e9 0x20c11441338702 0x82e20183fc83eb)) (q (w 0x37a056c0ad0705 0x8cc01640df88b2 0x48405384168423 0x49e1768126814f) (w 0x1afa10fc32d0ab9 0x56c0e0422584b6 0xa14188875e82b7 0x36404941c18476))) (q (q (w 0x8a61698092844f 0x8ae151822b0599 0x7dc0f181d50395 0xd542ae423d82ae) (w 0x158a127c55f0ab6 0xc0c2a088450f16 0x85a12dc55f049e 0xa64359808d0806)) (q (w 0xd4c2b282818806 0x121c399428984b6 0x1504351852d0176 0x100c18182890abe) (w 0xd4c2b286b3053e 0x96e1ab824f04b6 0x43a144c3570ac9 0x93c12d82ad86a6)))) (q (q (q (w 0xcac15081c0849f 0xa24001855d0ab2 0xa2414085630abe 0x93c2ab8353049e) (w 0x14e42e9857c8383 0x9440f68252849f 0x96e16b84ee83db 0xa0a140c2a70ee9)) (q (w 0xb32144c729011a 0xa2a116c22d0546 0x5a151c1f70e52 0xce421a40178056) (w 0xa9e1ec83d5035a 0xbf413280ad04d1 0x72436c40ad83c6 0x128a132c38105ea))) (q (q (w 0x99212ec25d0d4e 0x155a132c3030246 0x1f404d425d84ba 0xc4a03ec197033a) (w 0x12b40cc819d022e 0x64014802708c2 0x1dc404e821d009a 0x11dc1f683ef02ee)) (q (w 0x43c07580e28033 0xb4c2c7402785fa 0x6142ab40298106 0xa840018586813b) (w 0x1612075c57f0f22 0xffa08bc5350326 0x53e0468021029e 0x6f20c6c18d1051))))) (q (q (q (q (w 0xf7c0c641938026 0xa620dec0390bbe 0x100c041814f0fce 0x198c272414f83ea) (w 0xd741058564843b 0x20c2af420b86a6 0x3b6076812884d3 0x4a629684570aad)) (q (w 0x47e0818101023d 0x2da037c06f00e2 0x232038c72b0e5e 0xa6a00fc01f0036) (w 0x2de13687bb09ea 0x1eea15dc0f90f75 0x182c04442bf89e6 0x340fd408987c6))) (q (q (w 0x361aa850b0d76 0x15640fdc2a10aad 0x15620d4c1a90006 0xa842b282c58006) (w 0x107406f42c78556 0xb2600f840081bf 0x17c204fc09f00d1 0xe1c36f8021009e)) (q (w 0x80c040831d10da 0xc05b87bb0026 0x13cc07681ea8027 0x13cc05b40138026) (w 0x2de101831c809f 0xc9c00182bf009e 0x64c085404f908a 0x3b43a887bb0392)))) (q (q (q (w 0xe1c1c480210dbe 0xc1938845009e 0x13e203861e8043 0x7f416082630449) (w 0xddc317804f0bc6 0x38a076c40705fe 0x2742b241fd828a 0x1042db409d8806)) (q (w 0x36c0bb8281045a 0x24c23584b701ba 0x5fc11b82d3095a 0x31c201810c8083) (w 0x158c05d80410ab6 0x158a020c17f0c32 0x1040bf861904d2 0x159415287f28083))) (q (q (w 0x2ee30885648127 0x1c340be80170a81 0x155c3f7852d04e2 0x10ac016856507a6) (w 0x188428d861b0c76 0x9040ca80930ab2 0x9401940178aca 0x91413f86990e0a)) (q (w 0x146424e84890976 0x9611b85150a1e 0x232019c21f0c55 0x23605781f30d46) (w 0x145c27586ad0065 0x16c2af868d0c42 0x16e00b8097011a 0x7041b5834d0065)))))) (q (q (q (q (q (w 0x18aa046c3030067 0xc0c06540938666 0x5c02d84070abe 0xfd441382f68197) (w 0x376065801700b6 0x6a417a81d704b9 0x8dc06580dd0cea 0x157c1fa80030ab2)) (q (w 0x16e00b805b080e 0x1112019c3950065 0xa1401282190262 0x8dc10f836b04ba) (w 0xcc33a81a905d2 0x9600b80030ab2 0xbdc08782c901c5 0x16c01282650702))) (q (q (w 0x1f943c54025802e 0x122413e81e70a82 0x1b1c310829f0a1e 0x94181808d0702) (w 0x5c0018559046e 0x157a012c39500b6 0x16c00b8025009e 0x157c275862a804b)) (q (w 0x70410f836b0a2e 0xdc404c81528067 0x10ac049822d0502 0x146428d84eb0976) (w 0xc3c27b86210a2e 0xc2ac83e90abe 0x5c01280ed05d2 0xce00b80ed0066)))) (q (q (q (w 0xc2ac80410a59 0xce00b8033004a 0xc2ac82370429 0x9401981a9002e) (w 0xce11b8626804b 0x8a2027c6190a55 0x13c311823701b2 0xc2ac86a309ee)) (q (w 0x5c24f8407004a 0x236012855a80b7 0xff405786db04dd 0x5c203864706ea) (w 0x1cac066409380b6 0x15040b486890e3a 0x130424c844308c6 0x8dc2ab84ef087e))) (q (q (w 0x23404986bd043e 0x5c24f80030ab2 0x16e02d80250352 0x101c10b816504dd) (w 0x156c1698032811b 0x9400b80030ab2 0x5c02d855e802f 0x47408d815c802f)) (q (w 0x360f7800c804b 0x1ec2019c0c302e9 0x4026405b839a 0x4d2000c6250032) (w 0xdbc18a401982c6 0x107c115832f03d2 0x12ec27f84d309ba 0x1552026c2d50a0e))))) (q (q (q (q (w 0x2be2b18093802e 0x30e11d87db04bd 0x94412981d30535 0x9b407c82528197) (w 0x108c25b8188819b 0x3b608b857881bb 0x3e634e82e708d5 0x39c041840303c9)) (q (w 0x7d40f9814e821b 0x3e607c8563021a 0x50c10084f5067d 0x9b436f81470282) (w 0xdd404687e907fa 0x332046c647080e 0x185c009810d82da 0x9b404683090232))) (q (q (w 0x67c2018120822f 0x45c2be84af0296 0x3e607380f9011a 0xc140bd8069009d) (w 0x101c1d385630c2a 0x66208cc26d0106 0x11d4285806100de 0x1dcc28b850f09ae)) (q (w 0x3142b1832b034a 0x7042a0855d0abe 0xc2ac85570232 0x314009406181f2) (w 0xa6c101810a8027 0x64c06680810122 0x45c06280130576 0x155c009c003011a)))) (q (q (q (w 0x20c185406180c2 0x1594136870d0c36 0x1bc03484f680df 0x5dc38387ac80d3) (w 0x184034406f8f5e 0x4f429a406984ae 0x240ed80690a92 0x5c2aa80830ac6)) (q (w 0x28a034c0830ac6 0x69c2b14081818a 0x2b2048c083011b 0x13dc0bb40a384da) (w 0x15643c984ab08e6 0x100c0678076815b 0x7042ae87a90aca 0x148c05680c7016a))) (q (q (w 0x1e4c25184a50c36 0x27c023855904ae 0x158c163819a808f 0x18840b0804e815b) (w 0x2b413284f7009f 0x27c12b856300ee 0x2740534077808e 0x27c12b8077013b)) (q (w 0x612023c091008e 0x11c0018565013e 0x1c1415a86ee808f 0x16e411a8709045e) (w 0xc2b2827b058e 0x12942368257008e 0x12ec29084770a46 0x12940b540778a4e))))))) (q (q (q (q (q (q (w 0x95c1f780770a46 0xc0158565058e 0x4ac2e64077808e 0x12c40f082f10512) (w 0x24600881f703aa 0xd840eb87310aa9 0x15543e6818c815b 0x48c15185cd07be)) (q (w 0xa3c12b8091015a 0x127402380770022 0x15941f78523094a 0x158a03bc2c70006) (w 0x148430d80770bf6 0x157c2b282c707de 0xae02380030056 0xd841e1875d00cd))) (q (q (w 0x2c2033c1910012 0x17601a805d00f2 0x3a403c81b102e5 0xa2c02e805f0162) (w 0x1ef4181812305f2 0x61a02ec19100ce 0xb0c02e405f8606 0x2cc12681d7036a)) (q (w 0xfbc29384bb059e 0x95c12c803f058e 0xac2ac84030aca 0x106c07f86f280bb) (w 0x8bc0cc81970192 0x1740a682130376 0x17c17c80d702ea 0x11dc25d82cf0166)))) (q (q (q (w 0xfc024804b08da 0x148c290852703ae 0xfbc377824d04b2 0x156416384030aca) (w 0x157c0c8802b010e 0x12602382570106 0xfc24e87cd0411 0xfbc12c85550a46)) (q (w 0x156416381270aca 0x11c12b81910056 0x12e024864f012e 0x150434982d50439) (w 0xb1c0e0820f0aba 0x1564059804b00bb 0x157c023802b010e 0x95c02480970106))) (q (q (w 0x17409385648097 0xb3c25a86030c22 0x21c2ac82c70096 0x11c041855f0056) (w 0xae12b8049012e 0x14b4024c7330a81 0x1ef40c484bf0856 0x11c01582c704ea)) (q (w 0x2bc041855f04ae 0x5c09c402b808e 0x13c0aa40478ac6 0x12e046856309ee) (w 0x18e430c404f88fa 0x13c0c786170a5e 0x13e2b1801708fa 0x12e02783030095))))) (q (q (q (q (w 0x1942af833300b1 0x2342b180170096 0x155c02783030012 0xac2ab404b8056) (w 0xc5c08f83148057 0x27c0868614809f 0x83c31540598056 0x17434d84e480bb)) (q (w 0x442ac805d854a 0x100c2b2802b018a 0x55a02cc04b00b2 0x16405180e105e6) (w 0x12c062826d013e 0xbb405e40598056 0x17e015823d0ab2 0x159415283f10311))) (q (q (w 0x156402f80678806 0xac0258059047a 0x9ac14f818880ef 0x11b425d8179007e) (w 0x35c0f185230a4e 0x48c2b2812d07da 0x1dc0c7830304ca 0xac0258083000e)) (q (w 0x156403380c680ef 0x19e02580770022 0x1564201805d0ac9 0x83c09f405d8022) (w 0x13dc0cf852d0a82 0x44033805d0112 0x164025808300ee 0x1cc3b580aa80bb)))) (q (q (q (w 0x8dc3a486ef0e56 0x8f42ac8555054a 0x12a4275862b041e 0x15941f685210a4a) (w 0x17435182a90806 0x166015804b00b2 0x157a008c23d0021 0x166025808300b2)) (q (w 0x17613681e301c1 0x17418180110305 0x12c0158059055a 0x70402e805f0806) (w 0x16415683030106 0x2082008c04b0056 0xd406a405d83fa 0x64402e8801001e))) (q (q (w 0x70415683030022 0x20c015805906a6 0x1a4184400f8096 0xae007847d0023) (w 0x1594041815f0849 0x15942fb800f0056 0x9cc2aa402b8056 0x6442b18149002e)) (q (w 0x22c0de80a8806b 0x166169855a8097 0x12c02c82b70ddd 0x8442ac82a5006a) (w 0xae2b2800f0056 0x1a3414c801f0365 0x1a8c2af83530416 0x7e01584030106)))))) (q (q (q (q (q (w 0x12b4265867d0185 0xb4c00f84a703b2 0x3c2ac855b0aae 0x100c3518003010e) (w 0x1a8c0d4802b015e 0x7e01580af0806 0x2407781ed02e5 0x19409782730072)) (q (w 0x7aa00fc191003e 0x4c094402b80d6 0x4e2b1801f001e 0x6a401ac3a900dd) (w 0x3c0bd818f00d2 0x13dc01a40598aca 0x176c2b240358aca 0x1a202ec5630026))) (q (q (w 0x103402c805d0102 0x4e00f800f0026 0x185437c818f0021 0x4602e8013001e) (w 0x4e008801f0139 0xc24066816d0c2d 0x440418013018a 0xd2008c01f001e)) (q (w 0x5c33b40138352 0x1660168182806b 0x158c02380170c71 0x1760088554808f) (w 0x12401482270a99 0x1042ad872d0906 0x17402382370106 0x4401685590a5a)))) (q (q (q (w 0x14b40bf800f003e 0x175c2ae4011803e 0x20c0e0854101b2 0x4400784f70ab6) (w 0x18412b8128803f 0x5c00880550ac6 0x156c00f8563001e 0x3c2ad4029801e)) (q (w 0xa400780128083 0x3643f7852a808f 0x18540bd867301e2 0x15942068041008e) (w 0x3c0e080550052 0x7c2b180170022 0xa403480128053 0x1c8c2514013801e))) (q (q (w 0x6a4030829d02ce 0x1a40098003006a 0x3c00f85630052 0x1a4009800301da) (w 0x13a009c00f0052 0x30c21b804509aa 0x14b42ae80710476 0x7e35e82c70476)) (q (w 0x9d43d283270aae 0x15640c78403079e 0x127c0e0800f0006 0x372014c0110026) (w 0xa42b181a9108a 0xa60098011093e 0x157c2ab820f003d 0x4c0e0803d0ab2))))) (q (q (q (q (w 0x1fd200fc011001e 0x7c0418563043e 0x4401485650352 0x5c15e87f2803f) (w 0x3ec2b18565005a 0x4c0078083093e 0x20402c4029803e 0x1a6433184b4806b)) (q (w 0x10611b852d0aba 0x104022c20f0abd 0xf42aa85590d7a 0xa40e08013001e) (w 0x190c36740418022 0x5c2b184030d66 0xa7c0c7801f006a 0x44014800f0082))) (q (q (w 0x1fb200bc5550026 0x40c2ad855f001a 0x157418b8101020a 0x131427584d70912) (w 0x1dcc28a85170a1e 0x90406285630042 0xf42ac8035002e 0x7c01481c10d7a)) (q (w 0x440078013031e 0x5cc01b80ca801b 0x8cc00480ef0096 0x19409782730072) (w 0x1bba004c00d0322 0x1af42ac8565036e 0x2401682b70022 0x1c140474013801e)))) (q (q (q (w 0x12d427284990086 0x155c10982c70cc6 0x4c20186a3029e 0x15542ae82b7041e) (w 0x156405786bd0382 0x157c004800f005a 0x24a006c011001a 0x3404185630012)) (q (w 0x8ec075827c8013 0x2400185590afe 0x240c0800a801b 0x3e37485928017) (w 0xf8c20b80b70ea9 0x4619e840506ea 0x12b42e8823f0825 0x169430c853a8027))) (q (q (w 0x4c0ae40178012 0x5d401282d301b6 0x170421583d50b26 0x13fc27e85090c36) (w 0x15640058017077e 0x44193800b8006 0x15cc11b800e802f 0x7fc0e6880e803f)) (q (w 0x15643328593003e 0x3f40a1401f8006 0x8dc0cb8571101e 0xb4c287847509de) (w 0x16942c883d5034a 0xc2ac8017003e 0x24193801106ea 0xb4c11d875e802f)))))))) (q (q (q (q (q (q (q (w 0x242d285910afe 0x160411d800e803f 0xc9c00b801f0cca 0x3e00185590022) (w 0x9e43a587df0bd1 0xd040078127074a 0x7740e485c4801f 0x8843104017801e)) (q (w 0x3600485a5001a 0x724380830101c5 0xdd418f8017028a 0x9f200bc00f03ba) (w 0xedc11d84ff0952 0x862c081c3003f 0xa6008801702a1 0x203a016c0090ac1))) (q (q (w 0xb201ac00f09f2 0x4740ad4037900e 0x119c01a800b02de 0x36c11b86fb0ae6) (w 0x6040ba84ad014a 0x10ac27e85c101ce 0x186c10382d30a12 0xc2ac83b709fe)) (q (w 0x5c014802d072a 0xdb2005c0370022 0x36c28084c90436 0x131c25680a50df6) (w 0xee427e85c10a0a 0xc740f3800c8053 0x107c0c08028801b 0xf54153833909c2)))) (q (q (q (w 0x13fc0d681ab0c36 0xc3c16983b70ef6 0xa6001855907d2 0xa42bc82a1003d) (w 0x156401080030ab2 0xc740f3800d0006 0x3c0088375072a 0xc32001c0170016)) (q (w 0x24183400b8012 0x3e0048590801b 0x9da008c0090ae1 0x242cc40178012) (w 0x86004840e803f 0x1972014c0090a9d 0x2403140358012 0xf60048266806f))) (q (q (w 0x1562004c00901d5 0x60400f40418506 0x10e0f88558803f 0x1562023c1f70ab1) (w 0xa342ac40498522 0x13e14985588097 0x7e202ac2870ab1 0x9ec03d405984f6)) (q (w 0x17e13d807880bb 0xa60c0817d0051 0x5d406d811b0025 0xb8c19a81d08027) (w 0x172424580130be6 0x1704261817501b6 0x8dc284842b09fa 0xee427f84ad047e))))) (q (q (q (q (w 0x18e0f181ca80c3 0x102032c0430081 0xd4402a4041853e 0x19e023831c80ab) (w 0xb7a034c16d01ed 0xf0427f84c3008a 0x60400440458d7a 0x1ae0d7818c8013)) (q (w 0x82037c1810059 0x942038c03b0c5a 0x2840284077802e 0xe0403640798e9a) (w 0x1c412a406d83ba 0x1ee0ff859480e3 0x180c1f786110081 0x1ec020c3bb09fa))) (q (q (w 0xe840e681c7021e 0x841938071074a 0xb403783e507ce 0x13f430180ba80f7) (w 0x71c02040818776 0x1ec016806f006e 0x19640e680708083 0xf9c19380410b3a)) (q (w 0xaca020c02d07ca 0x1572038c4fd0c06 0x13fc261807b8a1a 0x73401b40838782) (w 0xb403783270106 0x7cc3a7408387ce 0xb14031820500b2 0x1c0b88068810f)))) (q (q (q (w 0x954043800d010a 0x20b41e084fd0b82 0x1a40e6807a80d3 0x20c1e084ff0986) (w 0xc9c412802d00de 0x29a020c04107ce 0x1041f3833d0042 0x2fc02e809480d3)) (q (w 0x71403c881b0036 0x83401d807704aa 0x71c099403b858a 0x1fb42ad405d838a) (w 0x13fc26181cd00ba 0xb403780690782 0xdc02083e7064e 0x104034803b105a))) (q (q (w 0xdc040804a806f 0x1aba01dc06f005a 0x18c02c801d0446 0x1060378080803b) (w 0x12ec02581fb0311 0x1bc01b83c10a0e 0x183c3374059805a 0x141c226852d0316)) (q (w 0xbc12580590782 0xbe016806f006e 0x93c129805b0ab9 0xf0427e85c1002e) (w 0x78c12480e080b3 0x7614a804b003a 0x1af42ad80610abd 0xb40378059003a)))))) (q (q (q (q (q (w 0xdc01d88250096 0x1e7c2ab401d805e 0x18fc042836103ae 0x1bc1e084fd0b82) (w 0x1ac005804b005a 0x209400e80390bbe 0x11202cc0370076 0x16440781cd02ae)) (q (w 0x7401c806b0016 0xb4037803b104a 0x16b200ec0370bbe 0x5c02982530056) (w 0x20040848026802f 0x2002013c38103c6 0x1440f581df0212 0xac01f8176808b))) (q (q (w 0x13f42e08125063e 0xac07a80848057 0x34022801b01ca 0x12c02f8017004e) (w 0x742ef8345014e 0x170414b80c1000e 0xec41283c109fa 0xbc0378037005a)) (q (w 0x17040368084800f 0x1ac00583c109fa 0xec41280070072 0xdc2ef801d068a) (w 0x182003c02d00de 0x2640df400b85a6 0x67c1e085090856 0x36003806f005a)))) (q (q (q (w 0x3401c81d304a9 0x1e0038755052a 0x1baa006c43b05a1 0x1fc1de4017846e) (w 0x5c09b8159037e 0x142421584ff0936 0xe6a00dc2370772 0xeda00ec7ab0156)) (q (w 0x9e016856500e2 0x1eda015c0070aa9 0xbe20b804f0092 0x9c01085650c22) (w 0x192010c02d0b7e 0x46c17040278092 0x8c400640378662 0x10ac24a8679006e))) (q (q (w 0x141c28484c30976 0xda41ca83bb09fe 0x241588367055e 0xaac2b380210c6a) (w 0xaac2bd870b000e 0xfc02b803c8013 0x180c2e081770002 0x6041dc84ff09fa)) (q (w 0xac4155829f000e 0x159430286350012 0xdcc0334001805a 0x260108001067a) (w 0xfb419e835300cd 0x13f430180210002 0x73c19d400d876e 0x115426c815d0f96))))) (q (q (q (q (w 0x57201cc2d30dfe 0x6fa01dc0d109b6 0xea01ec0b90346 0x36c01e80390dd6) (w 0x165401281750d3a 0x126c2e0842b0012 0xefc27f84fd0a12 0xf4c00685750302)) (q (w 0xc3c0108395000e 0x204c0ba400d8002 0x91a012c46d086e 0x130c24d82e50372) (w 0x5d40ce846b022a 0x10a411c881300ea 0x113c22d842f039e 0xb4c21c85b5088a))) (q (q (w 0x12e4291803d0faa 0x44401284790906 0x9c437804f002a 0xc3c14f82af0562) (w 0xb4c0038011067a 0x840008009001e 0x41a012c00d0aca 0x117403e809b0226)) (q (w 0x1c1406d841b08a2 0x10ac0ba8177014a 0x8e423684770976 0x148c29085270a52) (w 0xc3c01283ef0dde 0x3c16980070022 0x342b280010012 0x11c27d80f2801b)))) (q (q (q (w 0x58c06980190572 0x1d54437804f002a 0x9a007c02f067a 0x1542904015853e) (w 0xf9c0cf801507de 0xa400780490086 0xcf4004800d02f6 0x262b280210002)) (q (w 0x12a401a872704f9 0x184411b86ef0a42 0x1042b28011054a 0x84000833d000e) (w 0x1cc06f40018012 0x263a284b30332 0xefc11b82d50ef1 0x3e2b78597001b))) (q (q (w 0x1db4008c6cd0b69 0x3400f82810036 0x13fc0158237045a 0x13f42e0850509d6) (w 0x3c1db85070976 0x360038001058a 0x1bec18a813b0099 0x1a1c01986610026)) (q (w 0x170426984c3006e 0x8fc284842b09fa 0xeec27f82d5095a 0x1437d400f8302) (w 0xcbc1f1841f033e 0x12b401b800f064e 0x17042158261007a 0x13f428484c308ee))))))) (q (q (q (w 0xfa40c083bb09fe 0xb1416a8405072a 0x16006855d0002 0x3617087130021) (w 0x75c3cf81e30acd 0x15ac13080d70b8a 0x13f400585c10c7e 0xb142b783b70302)) (q (w 0x8dc256400b8006 0xdc4018801c801f 0xb74366800d0872 0x157c116800f05b6) (w 0xc18783e905d2 0x91412180170986 0xb1414082370936 0x163a006c1810002))) (q (q (w 0x6843b040118dd2 0xf412d80090046 0x170411b826102ee 0xb4c00740098302) (w 0x11dc00680110012 0x13f42e0850509d6 0x12ec12285090856 0x13fc24d82430a0e)) (q (w 0xb1411b8003076e 0x14003800b0002 0x1fdc2b1802d0002 0x2d0302) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  intro h32 h36 h44 h46 h48 h50 h52 h58 h59 h61 h64 h89 h90 h100 h105 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have u27 := (R (R (R Z4065 u36 36) u91 91) u100 100)
  have u29 := (R (R (R Z4078 u36 36) u93 93) u100 100)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u31 := (R u32 (R u29 (R u27 Z1535 27) 29) 32)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2440986 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u70 Z1935 70),(R (R Z3263 u123 123) u125 125),(R u1 Z15 1)⟩,⟨(R u6 Z647 6),Z2304,Z3615,(R u6 Z647 6)⟩,⟨(R u29 Z1013 29),Z2680,Z3860,(R u29 Z1013 29)⟩,⟨(R u32 (R u27 Z1382 27) 32),Z2843,Z4130,(R u32 (R u27 Z1382 27) 32)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1997 71),Z3328,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z717 71),(R u48 Z2383 48),Z3716,(R u71 Z717 71)⟩,⟨(R u6 Z1077 6),(R Z2750 u125 125),Z3882,(R u6 Z1077 6)⟩,⟨(R u32 (R u29 Z1483 29) 32),Z2887,Z4163,(R u32 (R u29 Z1483 29) 32)⟩⟩,⟨⟨(R u27 Z477 27),Z2117,Z3390,(R u27 Z477 27)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z2427,Z3775,(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨(R u71 Z1144 71),Z2783,(R (R Z4036 u36 36) u100 100),(R u71 Z1144 71)⟩,⟨(R (R u32 (R Z1612 u31 31) 32) u64 64),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R u32 (R Z1612 u31 31) 32) u64 64),(R (R u32 (R Z1612 u31 31) 32) u64 64)⟩⟩,⟨⟨Z575,(R (R Z2195 u44 44) u59 59),Z3524,Z575⟩,⟨Z931,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3824,Z931⟩,⟨Z1196,Z2813,(R (R Z4110 u36 36) u100 100),Z1196⟩,⟨(R u97 Z1784 97),(R (R Z3205 u122 122) u125 125),(R u97 Z1784 97),(R u97 Z1784 97)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u70 Z1946 70),Z3301,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u70 Z667 70),(R (R Z2328 u105 105) u125 125),Z3620,(R u70 Z667 70)⟩,⟨Z1034,(R (R Z2696 u100 100) u114 114),Z3864,Z1034⟩,⟨(R u32 Z1393 32),Z2847,Z4138,(R u32 Z1393 32)⟩⟩,⟨⟨(R u1 Z383 1),(R u71 Z2004 71),Z3337,(R u1 Z383 1)⟩,⟨(R u71 Z727 71),(R u48 Z2387 48),Z3722,(R u71 Z727 71)⟩,⟨(R u70 Z1091 70),(R u50 Z2754 50),Z3886,(R u70 Z1091 70)⟩,⟨(R u29 Z1491 29),Z2906,Z4167,(R u29 Z1491 29)⟩⟩,⟨⟨(R u27 Z490 27),Z2154,Z3425,(R u27 Z490 27)⟩,⟨(R u1 Z811 1),(R Z2432 u112 112),Z3784,(R u1 Z811 1)⟩,⟨(R u71 Z1152 71),Z2794,Z4042,(R u71 Z1152 71)⟩,⟨(R u97 (R u65 Z1679 65) 97),Z3098,(R u97 (R u65 Z1679 65) 97),(R u97 (R u65 Z1679 65) 97)⟩⟩,⟨⟨Z579,(R (R Z2220 u105 105) u123 123),Z3572,Z579⟩,⟨Z980,Z2594,Z3828,Z980⟩,⟨(R (R Z1214 u72 72) u96 96),Z2821,Z4114,(R (R Z1214 u72 72) u96 96)⟩,⟨Z1860,Z3211,Z1860,Z1860⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u70 Z1951 70),(R (R Z3316 u96 96) u112 112),(R u70 Z278 70)⟩,⟨(R u70 Z677 70),Z2363,Z3645,(R u70 Z677 70)⟩,⟨Z1057,Z2712,Z3874,Z1057⟩,⟨(R u90 Z1417 90),Z2856,Z4155,(R u90 Z1417 90)⟩⟩,⟨⟨Z428,(R (R Z2034 u8 8) u36 36),Z3373,Z428⟩,⟨Z735,(R u48 Z2392 48),Z3739,Z735⟩,⟨(R u70 Z1102 70),(R u50 Z2760 50),Z4022,(R u70 Z1102 70)⟩,⟨(R u90 Z1526 90),Z2911,(R u90 Z1526 90),(R u90 Z1526 90)⟩⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),(R (R Z2166 u105 105) u122 122),Z3445,(R (R (R Z521 u67 67) u73 73) u91 91)⟩,⟨(R (R Z866 u2 2) u26 26),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3801,(R (R Z866 u2 2) u26 26)⟩,⟨Z1158,(R Z2805 u114 114),Z4046,Z1158⟩,⟨(R (R (R Z1715 u2 2) u33 33) u36 36),(R (R Z3102 u122 122) u123 123),(R (R (R Z1715 u2 2) u33 33) u36 36),(R (R (R Z1715 u2 2) u33 33) u36 36)⟩⟩,⟨⟨(R u29 Z596 29),Z2259,Z3578,(R u29 Z596 29)⟩,⟨Z998,Z2626,Z3835,Z998⟩,⟨(R u90 (R u89 Z1303 89) 90),Z2832,Z4120,(R u90 (R u89 Z1303 89) 90)⟩,⟨Z1886,(R (R (R Z3235 u31 31) u61 61) u64 64),Z1886,Z1886⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u7 Z1971 7),Z3320,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z688 7),(R Z2377 u112 112),Z3707,(R u7 Z688 7)⟩,⟨(R u6 Z1067 6),(R Z2724 u61 61),Z3878,(R u6 Z1067 6)⟩,⟨(R (R (R u29 (R Z1451 u25 25) 29) u31 31) u61 61),(R (R Z2880 u52 52) u64 64),Z4159,(R (R (R u29 (R Z1451 u25 25) 29) u31 31) u61 61)⟩⟩,⟨⟨(R u90 Z463 90),(R u57 Z2074 57),Z3382,(R u90 Z463 90)⟩,⟨(R u48 (R u32 Z755 32) 48),Z2421,Z3760,(R u48 (R u32 Z755 32) 48)⟩,⟨(R u7 Z1113 7),(R u50 Z2770 50),Z4028,(R u7 Z1113 7)⟩,⟨(R (R Z1584 u93 93) u96 96),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R Z1584 u93 93) u96 96),(R (R Z1584 u93 93) u96 96)⟩⟩,⟨⟨(R Z550 u44 44),Z2183,Z3505,(R Z550 u44 44)⟩,⟨(R u27 Z907 27),(R u57 Z2499 57),Z3810,(R u27 Z907 27)⟩,⟨(R u32 Z1181 32),Z2809,(R (R Z4104 u36 36) u100 100),(R u32 Z1181 32)⟩,⟨Z1763,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z1763,Z1763⟩⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u93 93),(R (R Z2275 u100 100) u112 112),Z3593,(R (R (R Z631 u69 69) u73 73) u93 93)⟩,⟨Z1002,(R (R Z2644 u113 113) u123 123),Z3841,Z1002⟩,⟨(R (R (R u27 (R Z1348 u25 25) 27) u31 31) u59 59),Z2838,Z4126,(R (R (R u27 (R Z1348 u25 25) 27) u31 31) u59 59)⟩,⟨(R Z1902 u69 69),Z3257,(R Z1902 u69 69),(R Z1902 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R u70 Z1940 70),Z3291,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,⟨(R u6 Z650 6),(R (R Z2323 u105 105) u125 125),Z3616,(R u6 Z650 6)⟩,⟨(R u29 Z1019 29),Z2682,Z3861,(R u29 Z1019 29)⟩,⟨(R u27 Z1383 27),Z2844,Z4131,(R u27 Z1383 27)⟩⟩,⟨⟨(R u1 Z370 1),(R u71 Z1999 71),Z3331,(R u1 Z370 1)⟩,⟨(R u71 Z721 71),(R u48 Z2384 48),Z3718,(R u71 Z721 71)⟩,⟨Z1079,(R (R Z2751 u113 113) u125 125),Z3883,Z1079⟩,⟨(R u32 (R u29 Z1484 29) 32),Z2890,Z4164,(R u32 (R u29 Z1484 29) 32)⟩⟩,⟨⟨(R u27 Z480 27),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3410,(R u27 Z480 27)⟩,⟨(R u1 Z795 1),(R Z2429 u112 112),Z3776,(R u1 Z795 1)⟩,⟨(R u71 Z1146 71),Z2787,Z4037,(R u71 Z1146 71)⟩,⟨(R (R u32 Z1613 32) u64 64),Z3095,(R (R u32 Z1613 32) u64 64),(R (R u32 Z1613 32) u64 64)⟩⟩,⟨⟨Z576,Z2201,Z3531,Z576⟩,⟨(R (R (R Z945 u67 67) u81 81) u91 91),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3825,(R (R (R Z945 u67 67) u81 81) u91 91)⟩,⟨Z1202,Z2817,(R (R Z4111 u36 36) u100 100),Z1202⟩,⟨(R u97 Z1786 97),(R (R Z3206 u122 122) u125 125),(R u97 Z1786 97),(R u97 Z1786 97)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u70 Z1947 70),(R (R Z3313 u96 96) u112 112),(R u6 Z262 6)⟩,⟨(R u70 Z668 70),Z2360,Z3632,(R u70 Z668 70)⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),(R (R Z2697 u100 100) u114 114),Z3866,(R (R (R Z1051 u69 69) u81 81) u93 93)⟩,⟨(R u32 Z1394 32),Z2849,Z4139,(R u32 Z1394 32)⟩⟩,⟨⟨(R u1 Z386 1),(R u48 Z2013 48),Z3339,(R u1 Z386 1)⟩,⟨(R u71 Z729 71),(R u48 Z2388 48),Z3724,(R u71 Z729 71)⟩,⟨(R u70 Z1093 70),Z2755,Z4015,(R u70 Z1093 70)⟩,⟨(R u32 Z1496 32),Z2907,(R u32 Z1496 32),(R u32 Z1496 32)⟩⟩,⟨⟨(R u27 Z493 27),Z2156,Z3432,(R u27 Z493 27)⟩,⟨Z845,(R Z2433 u112 112),Z3786,Z845⟩,⟨(R u71 Z1153 71),(R Z2800 u114 114),Z4043,(R u71 Z1153 71)⟩,⟨(R (R (R u97 Z1687 97) u105 105) u113 113),(R (R Z3099 u122 122) u123 123),(R (R (R u97 Z1687 97) u105 105) u113 113),(R (R (R u97 Z1687 97) u105 105) u113 113)⟩⟩,⟨⟨Z580,(R (R Z2222 u105 105) u123 123),Z3574,Z580⟩,⟨Z981,(R (R Z2615 u52 52) u59 59),Z3829,Z981⟩,⟨(R u90 (R u89 Z1296 89) 90),Z2824,Z4117,(R u90 (R u89 Z1296 89) 90)⟩,⟨Z1866,(R (R (R Z3232 u59 59) u61 61) u64 64),Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1958,Z3317,(R u70 Z279 70)⟩,⟨(R u70 Z679 70),Z2365,Z3665,(R u70 Z679 70)⟩,⟨(R u6 Z1060 6),Z2713,Z3875,(R u6 Z1060 6)⟩,⟨Z1421,Z2857,Z4156,Z1421⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R (R (R Z2059 u72 72) u100 100) u112 112),Z3375,(R (R Z442 u2 2) u26 26)⟩,⟨Z739,Z2394,Z3756,Z739⟩,⟨(R u70 Z1103 70),(R u50 Z2764 50),Z4023,(R u70 Z1103 70)⟩,⟨(R (R (R Z1581 u91 91) u93 93) u96 96),(R u57 Z2926 57),(R (R (R Z1581 u91 91) u93 93) u96 96),(R (R (R Z1581 u91 91) u93 93) u96 96)⟩⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),(R (R Z2167 u105 105) u122 122),Z3446,(R (R (R Z524 u67 67) u73 73) u91 91)⟩,⟨(R u90 Z882 90),(R u57 (R u50 Z2490 50) 57),Z3803,(R u90 Z882 90)⟩,⟨(R u32 Z1172 32),Z2806,Z4047,(R u32 Z1172 32)⟩,⟨(R u97 Z1724 97),Z3158,(R u97 Z1724 97),(R u97 Z1724 97)⟩⟩,⟨⟨(R u29 Z599 29),Z2265,Z3579,(R u29 Z599 29)⟩,⟨Z999,Z2630,Z3837,Z999⟩,⟨(R (R u90 Z1321 90) u122 122),Z2833,Z4121,(R (R u90 Z1321 90) u122 122)⟩,⟨(R u97 Z1889 97),Z3245,(R u97 Z1889 97),(R u97 Z1889 97)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u7 Z1977 7),Z3321,(R u71 Z311 71)⟩,⟨(R u7 Z697 7),(R Z2379 u112 112),Z3708,(R u7 Z697 7)⟩,⟨(R u6 Z1069 6),Z2729,Z3879,(R u6 Z1069 6)⟩,⟨(R (R u29 (R Z1453 u25 25) 29) u61 61),(R (R Z2881 u52 52) u64 64),Z4160,(R (R u29 (R Z1453 u25 25) 29) u61 61)⟩⟩,⟨⟨(R u90 Z466 90),(R u57 Z2076 57),Z3384,(R u90 Z466 90)⟩,⟨(R u48 (R u32 Z758 32) 48),Z2422,Z3762,(R u48 (R u32 Z758 32) 48)⟩,⟨(R u7 Z1129 7),Z2777,Z4029,(R u7 Z1129 7)⟩,⟨(R u32 Z1599 32),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u32 Z1599 32),(R u32 Z1599 32)⟩⟩,⟨⟨(R Z552 u44 44),Z2185,Z3519,(R Z552 u44 44)⟩,⟨(R u27 Z913 27),(R u50 Z2547 50),Z3817,(R u27 Z913 27)⟩,⟨(R Z1186 u8 8),Z2810,(R (R Z4107 u36 36) u100 100),(R Z1186 u8 8)⟩,⟨(R (R (R Z1768 u3 3) u33 33) u36 36),(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z1768 u3 3) u33 33) u36 36),(R (R (R Z1768 u3 3) u33 33) u36 36)⟩⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u93 93),Z2276,Z3596,(R (R (R Z632 u69 69) u73 73) u93 93)⟩,⟨Z1003,(R Z2645 u123 123),Z3854,Z1003⟩,⟨Z1375,Z2839,Z4127,Z1375⟩,⟨(R u6 Z1912 6),(R (R Z3258 u123 123) u125 125),(R u6 Z1912 6),(R u6 Z1912 6)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u70 Z1941 70),Z3292,Z141⟩,⟨(R u70 Z661 70),(R (R Z2325 u105 105) u125 125),Z3617,(R u70 Z661 70)⟩,⟨(R u29 Z1022 29),Z2691,Z3862,(R u29 Z1022 29)⟩,⟨(R u27 Z1384 27),Z2845,Z4134,(R u27 Z1384 27)⟩⟩,⟨⟨(R u1 Z373 1),(R u71 Z2000 71),Z3333,(R u1 Z373 1)⟩,⟨(R u71 Z723 71),(R u48 Z2385 48),Z3719,(R u71 Z723 71)⟩,⟨(R u70 Z1086 70),(R (R Z2752 u113 113) u125 125),Z3884,(R u70 Z1086 70)⟩,⟨(R u32 (R u29 Z1485 29) 32),Z2896,Z4165,(R u32 (R u29 Z1485 29) 32)⟩⟩,⟨⟨Z481,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3412,Z481⟩,⟨(R u1 Z798 1),(R Z2430 u112 112),Z3778,(R u1 Z798 1)⟩,⟨(R u71 Z1148 71),Z2788,Z4038,(R u71 Z1148 71)⟩,⟨(R u97 (R u65 Z1670 65) 97),Z3096,(R u97 (R u65 Z1670 65) 97),(R u97 (R u65 Z1670 65) 97)⟩⟩,⟨⟨Z577,(R (R Z2217 u105 105) u123 123),Z3545,Z577⟩,⟨(R (R (R Z950 u67 67) u81 81) u91 91),(R (R u50 Z2566 50) u58 58),Z3826,(R (R (R Z950 u67 67) u81 81) u91 91)⟩,⟨(R (R Z1210 u72 72) u96 96),Z2818,(R (R Z4112 u36 36) u100 100),(R (R Z1210 u72 72) u96 96)⟩,⟨(R (R Z1797 u67 67) u100 100),(R (R Z3207 u122 122) u125 125),(R (R Z1797 u67 67) u100 100),(R (R Z1797 u67 67) u100 100)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u70 Z1949 70),(R (R Z3314 u96 96) u112 112),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z674 70),Z2361,Z3641,(R u70 Z674 70)⟩,⟨(R (R (R Z1055 u69 69) u81 81) u93 93),(R (R Z2699 u100 100) u114 114),Z3868,(R (R (R Z1055 u69 69) u81 81) u93 93)⟩,⟨(R u90 Z1415 90),Z2850,Z4153,(R u90 Z1415 90)⟩⟩,⟨⟨(R Z391 u25 25),(R u48 Z2019 48),Z3341,(R Z391 u25 25)⟩,⟨(R u71 Z730 71),(R u48 Z2389 48),Z3733,(R u71 Z730 71)⟩,⟨(R u70 Z1095 70),(R u50 Z2758 50),(R (R Z4020 u36 36) u100 100),(R u70 Z1095 70)⟩,⟨(R u32 Z1497 32),Z2909,(R u32 Z1497 32),(R u32 Z1497 32)⟩⟩,⟨⟨(R Z496 u3 3),Z2161,Z3437,(R Z496 u3 3)⟩,⟨(R u50 Z849 50),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3787,(R u50 Z849 50)⟩,⟨(R u71 Z1155 71),(R Z2801 u114 114),Z4044,(R u71 Z1155 71)⟩,⟨Z1693,(R (R Z3100 u122 122) u123 123),Z1693,Z1693⟩⟩,⟨⟨(R u29 Z586 29),Z2252,Z3575,(R u29 Z586 29)⟩,⟨Z986,(R (R Z2616 u52 52) u59 59),Z3830,Z986⟩,⟨(R u90 (R u89 Z1298 89) 90),Z2830,Z4118,(R u90 (R u89 Z1298 89) 90)⟩,⟨(R (R Z1874 u5 5) u33 33),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64),(R (R Z1874 u5 5) u33 33),(R (R Z1874 u5 5) u33 33)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u7 Z1962 7),Z3318,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z682,Z2372,Z3689,Z682⟩,⟨(R u6 Z1063 6),(R Z2721 u61 61),Z3876,(R u6 Z1063 6)⟩,⟨(R (R u29 (R Z1449 u25 25) 29) u31 31),Z2859,Z4157,(R (R u29 (R Z1449 u25 25) 29) u31 31)⟩⟩,⟨⟨(R u90 Z459 90),(R u57 Z2067 57),Z3378,(R u90 Z459 90)⟩,⟨(R u48 (R u32 Z749 32) 48),Z2419,Z3758,(R u48 (R u32 Z749 32) 48)⟩,⟨Z1105,(R u50 Z2765 50),Z4026,Z1105⟩,⟨(R (R (R Z1582 u91 91) u93 93) u96 96),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),(R (R (R Z1582 u91 91) u93 93) u96 96),(R (R (R Z1582 u91 91) u93 93) u96 96)⟩⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),(R (R Z2168 u105 105) u122 122),Z3488,(R (R (R Z526 u67 67) u73 73) u91 91)⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),(R u57 (R u50 Z2493 50) 57),Z3805,(R (R (R Z894 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1174 32),Z2807,(R (R Z4102 u36 36) u100 100),(R u32 Z1174 32)⟩,⟨(R (R (R Z1745 u66 66) u100 100) u114 114),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R (R (R Z1745 u66 66) u100 100) u114 114),(R (R (R Z1745 u66 66) u100 100) u114 114)⟩⟩,⟨⟨(R Z602 u5 5),(R (R Z2271 u100 100) u112 112),Z3589,(R Z602 u5 5)⟩,⟨Z1000,(R (R Z2641 u113 113) u123 123),Z3839,Z1000⟩,⟨(R (R (R u27 (R Z1344 u25 25) 27) u31 31) u59 59),Z2834,Z4122,(R (R (R u27 (R Z1344 u25 25) 27) u31 31) u59 59)⟩,⟨Z1892,Z3246,Z1892,Z1892⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u7 Z1978 7),Z3325,(R u71 Z312 71)⟩,⟨(R u7 Z704 7),(R Z2381 u112 112),Z3710,(R u7 Z704 7)⟩,⟨(R u6 Z1073 6),(R (R Z2747 u113 113) u125 125),Z3880,(R u6 Z1073 6)⟩,⟨(R (R (R u29 (R Z1454 u25 25) 29) u31 31) u61 61),(R (R Z2885 u52 52) u64 64),Z4161,(R (R (R u29 (R Z1454 u25 25) 29) u31 31) u61 61)⟩⟩,⟨⟨(R (R Z469 u66 66) u73 73),(R u57 Z2080 57),Z3385,(R (R Z469 u66 66) u73 73)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z2424,Z3763,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R u71 Z1139 71),Z2781,Z4030,(R u71 Z1139 71)⟩,⟨(R (R u32 (R Z1609 u31 31) 32) u64 64),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R u32 (R Z1609 u31 31) 32) u64 64),(R (R u32 (R Z1609 u31 31) 32) u64 64)⟩⟩,⟨⟨Z566,(R (R Z2191 u44 44) u59 59),Z3521,Z566⟩,⟨(R u27 Z916 27),(R u50 Z2551 50),Z3821,(R u27 Z916 27)⟩,⟨Z1190,Z2811,(R (R Z4108 u36 36) u100 100),Z1190⟩,⟨(R (R (R Z1769 u3 3) u33 33) u36 36),Z3198,(R (R (R Z1769 u3 3) u33 33) u36 36),(R (R (R Z1769 u3 3) u33 33) u36 36)⟩⟩,⟨⟨(R u6 Z641 6),(R (R Z2297 u46 46) u61 61),Z3613,(R u6 Z641 6)⟩,⟨Z1004,(R (R Z2646 u113 113) u123 123),Z3858,Z1004⟩,⟨(R u32 (R u27 Z1380 27) 32),Z2840,Z4128,(R u32 (R u27 Z1380 27) 32)⟩,⟨(R u6 Z1918 6),(R (R Z3259 u123 123) u125 125),(R u6 Z1918 6),(R u6 Z1918 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u70 Z1944 70),Z3295,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u70 Z664 70),(R (R Z2327 u105 105) u125 125),Z3619,(R u70 Z664 70)⟩,⟨(R Z1027 u5 5),(R (R Z2694 u100 100) u114 114),Z3863,(R Z1027 u5 5)⟩,⟨(R u32 Z1392 32),Z2846,Z4137,(R u32 Z1392 32)⟩⟩,⟨⟨(R u1 Z379 1),(R u71 Z2003 71),Z3335,(R u1 Z379 1)⟩,⟨(R u71 Z726 71),(R u48 Z2386 48),Z3721,(R u71 Z726 71)⟩,⟨(R u70 Z1089 70),Z2753,Z3885,(R u70 Z1089 70)⟩,⟨(R u29 Z1490 29),Z2897,Z4166,(R u29 Z1490 29)⟩⟩,⟨⟨(R u27 Z484 27),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3413,(R u27 Z484 27)⟩,⟨(R u1 Z804 1),(R Z2431 u112 112),Z3780,(R u1 Z804 1)⟩,⟨(R u71 Z1150 71),Z2793,Z4039,(R u71 Z1150 71)⟩,⟨(R u97 (R u65 Z1673 65) 97),Z3097,(R u97 (R u65 Z1673 65) 97),(R u97 (R u65 Z1673 65) 97)⟩⟩,⟨⟨Z578,(R (R Z2219 u105 105) u123 123),Z3547,Z578⟩,⟨Z951,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3827,Z951⟩,⟨(R (R Z1213 u72 72) u96 96),Z2820,Z4113,(R (R Z1213 u72 72) u96 96)⟩,⟨Z1852,(R (R Z3209 u122 122) u125 125),Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u70 Z1950 70),(R (R Z3315 u96 96) u112 112),(R u70 Z277 70)⟩,⟨(R u70 Z676 70),Z2362,Z3642,(R u70 Z676 70)⟩,⟨(R (R (R Z1056 u69 69) u81 81) u93 93),Z2700,Z3873,(R (R (R Z1056 u69 69) u81 81) u93 93)⟩,⟨(R u90 Z1416 90),Z2855,Z4154,(R u90 Z1416 90)⟩⟩,⟨⟨Z421,(R u48 Z2025 48),Z3372,Z421⟩,⟨(R u71 Z732 71),(R u48 Z2390 48),Z3735,(R u71 Z732 71)⟩,⟨(R u70 Z1099 70),(R u50 Z2759 50),Z4021,(R u70 Z1099 70)⟩,⟨(R u90 Z1525 90),Z2910,(R u90 Z1525 90),(R u90 Z1525 90)⟩⟩,⟨⟨Z507,(R (R Z2164 u105 105) u122 122),Z3443,Z507⟩,⟨(R u50 Z858 50),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3789,(R u50 Z858 50)⟩,⟨(R u71 Z1156 71),(R Z2802 u114 114),Z4045,(R u71 Z1156 71)⟩,⟨(R u50 Z1710 50),(R (R Z3101 u122 122) u123 123),(R u50 Z1710 50),(R u50 Z1710 50)⟩⟩,⟨⟨(R u29 Z590 29),Z2253,Z3577,(R u29 Z590 29)⟩,⟨Z993,(R (R Z2618 u52 52) u59 59),Z3833,Z993⟩,⟨(R u90 (R u89 Z1301 89) 90),Z2831,Z4119,(R u90 (R u89 Z1301 89) 90)⟩,⟨(R u97 Z1883 97),(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64),(R u97 Z1883 97),(R u97 Z1883 97)⟩⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u7 Z1965 7),Z3319,(R u7 Z297 7)⟩,⟨Z686,Z2374,Z3696,Z686⟩,⟨(R u6 Z1065 6),(R Z2722 u61 61),Z3877,(R u6 Z1065 6)⟩,⟨(R (R (R u29 (R Z1450 u25 25) 29) u31 31) u61 61),Z2863,Z4158,(R (R (R u29 (R Z1450 u25 25) 29) u31 31) u61 61)⟩⟩,⟨⟨Z460,(R u57 Z2070 57),Z3380,Z460⟩,⟨(R u48 Z752 48),Z2420,Z3759,(R u48 Z752 48)⟩,⟨Z1110,(R u50 Z2766 50),Z4027,Z1110⟩,⟨(R (R (R Z1583 u91 91) u93 93) u96 96),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R Z1583 u91 91) u93 93) u96 96),(R (R (R Z1583 u91 91) u93 93) u96 96)⟩⟩,⟨⟨Z527,Z2170,Z3495,Z527⟩,⟨Z898,(R u57 (R u50 Z2497 50) 57),Z3806,Z898⟩,⟨(R u32 Z1178 32),Z2808,(R (R Z4103 u36 36) u100 100),(R u32 Z1178 32)⟩,⟨Z1746,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1746,Z1746⟩⟩,⟨⟨(R (R (R Z627 u69 69) u73 73) u93 93),(R (R Z2274 u100 100) u112 112),Z3591,(R (R (R Z627 u69 69) u73 73) u93 93)⟩,⟨Z1001,(R (R Z2642 u113 113) u123 123),Z3840,Z1001⟩,⟨(R (R (R u27 (R Z1345 u25 25) 27) u31 31) u59 59),Z2837,Z4123,(R (R (R u27 (R Z1345 u25 25) 27) u31 31) u59 59)⟩,⟨(R u97 Z1895 97),Z3247,(R u97 Z1895 97),(R u97 Z1895 97)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u71 Z1993 71),Z3327,(R u71 Z313 71)⟩,⟨(R u71 Z714 71),Z2382,Z3713,(R u71 Z714 71)⟩,⟨(R u6 Z1074 6),(R (R Z2748 u113 113) u125 125),Z3881,(R u6 Z1074 6)⟩,⟨Z1481,Z2886,Z4162,Z1481⟩⟩,⟨⟨Z474,(R u57 Z2083 57),Z3388,Z474⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z2425,Z3764,(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨(R u71 Z1142 71),Z2782,Z4031,(R u71 Z1142 71)⟩,⟨(R (R u32 (R Z1610 u31 31) 32) u64 64),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R (R u32 (R Z1610 u31 31) 32) u64 64),(R (R u32 (R Z1610 u31 31) 32) u64 64)⟩⟩,⟨⟨Z574,(R (R Z2193 u44 44) u59 59),Z3522,Z574⟩,⟨(R Z921 u3 3),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3823,(R Z921 u3 3)⟩,⟨Z1193,Z2812,(R (R Z4109 u36 36) u100 100),Z1193⟩,⟨(R u97 Z1783 97),Z3200,(R u97 Z1783 97),(R u97 Z1783 97)⟩⟩,⟨⟨(R u6 Z644 6),(R (R Z2299 u46 46) u61 61),Z3614,(R u6 Z644 6)⟩,⟨(R u29 Z1006 29),Z2678,Z3859,(R u29 Z1006 29)⟩,⟨(R u32 (R u27 Z1381 27) 32),Z2841,Z4129,(R u32 (R u27 Z1381 27) 32)⟩,⟨(R u6 Z1921 6),(R (R Z3260 u123 123) u125 125),(R u6 Z1921 6),(R u6 Z1921 6)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
