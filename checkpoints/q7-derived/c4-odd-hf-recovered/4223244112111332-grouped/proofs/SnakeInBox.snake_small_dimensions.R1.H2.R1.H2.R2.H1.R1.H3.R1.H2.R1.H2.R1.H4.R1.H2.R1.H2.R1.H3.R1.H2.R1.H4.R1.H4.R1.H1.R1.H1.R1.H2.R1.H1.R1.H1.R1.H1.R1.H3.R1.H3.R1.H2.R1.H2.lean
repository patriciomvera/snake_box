import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2284685 : Store4 := (node (node (node (node (node (lf 548883) (lf 0x5e82e815809c) (lf 61030076833871) (lf 548883)) (node (lf 32437539397651) (lf 0x73032018e0c2) (lf 3293453) (lf 32437539397651)) (node (lf 56628540203047) (lf 14966972615) (lf 0x7f03c00fc070) (lf 56628540203047)) (node (lf 4228243495) (lf 6308986960) (lf 4228243495) (lf 4228243495))) (node (node (lf 1433759) (lf 17114325167) (lf 0x7783ac1ce0cf) (lf 1433759)) (node (lf 4093878293) (lf 0x1d00d80648318188088) (lf 3309873) (lf 4093878293)) (node (lf 0x380148098048008) (lf 745555) (lf 0x380148098048008) (lf 0x380148098048008)) (node (lf 11879702697) (lf 60480052543526) (lf 11879702697) (lf 11879702697))) (node (node (lf 1946329107) (lf 17248493745) (lf 0x2000f107703b01d00b0) (lf 1946329107)) (node (lf 6375858207) (lf 5167996997) (lf 3318163) (lf 6375858207)) (node (lf 0x7582bc15a0ab) (lf 0x5e02e016c0a404a) (lf 0x7582bc15a0ab) (lf 0x7582bc15a0ab)) (node (lf 0x3e01c00dc064026) (lf 0x6e03601ac0c404a) (lf 0x3e01c00dc064026) (lf 0x3e01c00dc064026))) (node (node (lf 0x5b827c12e093) (lf 13490495683) (lf 0x10007f83b81bc0be) (lf 0x5b827c12e093)) (node (lf 11476983971) (lf 5436465227) (lf 0x7502d80d4036) (lf 11476983971)) (node (lf 4094009381) (lf 1826911) (lf 4094009381) (lf 4094009381)) (node (lf 0x5c82d8150098) (lf 0x7883b41d60cd) (lf 0x5c82d8150098) (lf 0x5c82d8150098)))) (node (node (node (lf 1597603) (lf 69823216705583) (lf 69826438291503) (lf 1597603)) (node (lf 0x5d8274136093) (lf 0x74832418e0c5) (lf 3244303) (lf 0x5d8274136093)) (node (lf 0x5b82bc1520a7) (lf 1712209) (lf 0x5b82bc1520a7) (lf 0x5b82bc1520a7)) (node (lf 16040468655) (lf 876643) (lf 16040468655) (lf 16040468655))) (node (node (lf 1204243) (lf 0x7f82fc1760b7) (lf 0x7f83bc1ce0cf) (lf 1204243)) (node (lf 10537361557) (lf 0x29405a0270130096042) (lf 3350935) (lf 10537361557)) (node (lf 0x7482a414e089) (lf 1777861) (lf 0x7482a414e089) (lf 0x7482a414e089)) (node (lf 16174686381) (lf 0x74039c18c0a6) (lf 16174686381) (lf 16174686381))) (node (node (lf 10537312403) (lf 0x10005f02f01600a0) (lf 811091) (lf 10537312403)) (node (lf 10671579287) (lf 7315497029) (lf 3252619) (lf 10671579287)) (node (lf 0x5d82bc1560a3) (lf 0x6e836c19609b) (lf 0x5d82bc1560a3) (lf 0x5d82bc1560a3)) (node (lf 0x5f02e016e096) (lf 0x7703b01d60ca) (lf 0x5f02e016e096) (lf 0x5f02e016e096))) (node (node (lf 1253401) (lf 1630279) (lf 17249059056) (lf 1253401)) (node (lf 3020234789) (lf 6375989323) (lf 0x7502e80d403a) (lf 3020234789)) (node (lf 12684992683) (lf 778271) (lf 12684992683) (lf 12684992683)) (node (lf 0x5f82ec15609b) (lf 0x7683a81980ac) (lf 0x5f82ec15609b) (lf 0x5f82ec15609b)))) (node (node (node (lf 11275534473) (lf 0x27c03f01d00d805c01e) (lf 0x7883bc1d60cf) (lf 11275534473)) (node (lf 0x6d827c136093) (lf 0x68832418e089) (lf 3162391) (lf 0x6d827c136093)) (node (lf 0x7382bc14e0a3) (lf 7583965257) (lf 0x7382bc14e0a3) (lf 0x7382bc14e0a3)) (node (lf 12819226791) (lf 7315677221) (lf 12819226791) (lf 12819226791))) (node (node (lf 5570224147) (lf 0x7f82fc16e09f) (lf 1974385) (lf 5570224147)) (node (lf 14832607389) (lf 0x7583341960c3) (lf 3162439) (lf 14832607389)) (node (lf 0x1d00b805802a414c0a4) (lf 0x6e0360188094) (lf 0x1d00b805802a414c0a4) (lf 0x1d00b805802a414c0a4)) (node (lf 417827) (lf 0x7883a41ce0a9) (lf 417827) (lf 417827))) (node (node (lf 2080579607) (lf 5570601027) (lf 8523726942) (lf 2080579607)) (node (lf 14966579351) (lf 14832738507) (lf 1245208) (lf 14966579351)) (node (lf 0xba05702b01560a2) (lf 0x6e036c19409a) (lf 0xba05702b01560a2) (lf 0xba05702b01560a2)) (node (lf 1515577) (lf 0x7703ac1940aa) (lf 1515577) (lf 1515577))) (node (node (lf 0x38010006402c014) (lf 6912794691) (lf 3219847) (lf 0x38010006402c014)) (node (lf 95119098552483) (lf 7449862223) (lf 1638472) (lf 95119098552483)) (node (lf 12684992677) (lf 8523604059) (lf 12684992677) (lf 12684992677)) (node (lf 0x5e02ec15409a) (lf 69826572574827) (lf 0x5e02ec15409a) (lf 0x5e02ec15409a)))) (node (node (node (lf 1679517) (lf 17114325179) (lf 0x7883bc1ce0af) (lf 1679517)) (node (lf 0xda04f0270136092) (lf 0x74832418a089) (lf 3211553) (lf 0xda04f0270136092)) (node (lf 0xe605702a014e0a2) (lf 0x6883381980c8) (lf 0xe605702a014e0a2) (lf 0xe605702a014e0a2)) (node (lf 62125695688745) (lf 7248314404) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 10403111059) (lf 17248542897) (lf 62129655382064) (lf 10403111059)) (node (lf 4228128799) (lf 0x75836c19e0cb) (lf 3244363) (lf 4228128799)) (node (lf 0x1d00b805802a4148088) (lf 6308806678) (lf 0x1d00b805802a4148088) (lf 0x1d00b805802a4148088)) (node (lf 32989107339284) (lf 0x7803a41cc0a8) (lf 32989107339284) (lf 32989107339284))) (node (node (lf 3691241495) (lf 13624729795) (lf 0x7f83bc1be0bf) (lf 3691241495)) (node (lf 10805813401) (lf 14832738501) (lf 0x7802a00e0028) (lf 10805813401)) (node (lf 1417261) (lf 6241869853) (lf 1417261) (lf 1417261)) (node (lf 12416639145) (lf 7315742765) (lf 12416639145) (lf 12416639145))) (node (node (lf 0x1b00b804c8258128088) (lf 0x73832418e0c3) (lf 3178765) (lf 0x1b00b804c8258128088)) (node (lf 1368103) (lf 16040730831) (lf 0x7803a80e006a) (lf 1368103)) (node (lf 1433647) (lf 0x7f837c1b60cf) (lf 1433647) (lf 1433647)) (node (lf 4094124061) (lf 62129856897071) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 0x810108044012) (lf 1564735) (lf 69826438324303) (lf 0x810108044012)) (node (lf 0x23403a00f0070036012) (lf 0x73033818e0c2) (lf 3326221) (lf 0x23403a00f0070036012)) (node (lf 96218610196643) (lf 16040714439) (lf 2080894) (lf 96218610196643)) (node (lf 7449468967) (lf 6308986912) (lf 7449468967) (lf 7449468967))) (node (node (lf 1695903) (lf 17114325151) (lf 0x7783ac1ce0af) (lf 1695903)) (node (lf 6241361941) (lf 0x1d00d8068032418c088) (lf 3277117) (lf 6241361941)) (node (lf 0x5c82a414e0a5) (lf 680003) (lf 0x5c82a414e0a5) (lf 0x5c82a414e0a5)) (node (lf 0x7882c415e0a9) (lf 56631426072614) (lf 0x7882c415e0a9) (lf 0x7882c415e0a9))) (node (node (lf 1946361877) (lf 0xbe05e02e01600a0) (lf 0x1e20ee07603a01a00b0) (lf 1946361877)) (node (lf 10805829787) (lf 5436448837) (lf 3342701) (lf 10805829787)) (node (lf 0x5d82b41560a3) (lf 0x5e02d814809401a) (lf 0x5d82b41560a3) (lf 0x5d82b41560a3)) (node (lf 0x3e01c00dc064016) (lf 0x6e03601ac0c402a) (lf 0x3e01c00dc064016) (lf 0x3e01c00dc064016))) (node (node (lf 86871620378770) (lf 13758931139) (lf 0x10007f83b81bc0be) (lf 86871620378770)) (node (lf 93469629776035) (lf 5436465223) (lf 0x7802d80e0036) (lf 93469629776035)) (node (lf 7315365933) (lf 778331) (lf 7315365933) (lf 7315365933)) (node (lf 0x3e01e00ec06401a) (lf 0x7883b41d60ad) (lf 0x3e01e00ec06401a) (lf 0x3e01e00ec06401a)))) (node (node (node (lf 13020446866) (lf 69823216705567) (lf 0x5b80e006f035019809c02e) (lf 13020446866)) (node (lf 0x6d8274136093) (lf 0x64831c18a089) (lf 3260687) (lf 0x6d8274136093)) (node (lf 0x7382bc1520a7) (lf 7583965263) (lf 0x7382bc1520a7) (lf 0x7382bc1520a7)) (node (lf 11745452199) (lf 811075) (lf 11745452199) (lf 11745452199))) (node (node (lf 1543675923) (lf 0x7f82fc1760af) (lf 0x7f83bc1ce0af) (lf 1543675923)) (node (lf 12684861595) (lf 0x6d833c19a0cb) (lf 3178821) (lf 12684861595)) (node (lf 0x7482a414a089) (lf 1777813) (lf 0x7482a414a089) (lf 0x7482a414a089)) (node (lf 16174686377) (lf 0xee074039c18c0a6) (lf 16174686377) (lf 16174686377))) (node (node (lf 10537345173) (lf 0x10005f02e01600a0) (lf 811059) (lf 10537345173)) (node (lf 12819095707) (lf 7315628109) (lf 3187075) (lf 12819095707)) (node (lf 0x7582bc1560a3) (lf 0x6f836c19609b) (lf 0x7582bc1560a3) (lf 0x7582bc1560a3)) (node (lf 0x5c02dc14c096) (lf 0x7703b01d60aa) (lf 0x5c02dc14c096) (lf 0x5c02dc14c096))) (node (node (lf 18143619768341) (lf 4899528771) (lf 3162371) (lf 18143619768341)) (node (lf 3020234789) (lf 7449731147) (lf 0x7802e80e003a) (lf 3020234789)) (node (lf 15906218155) (lf 8523604047) (lf 15906218155) (lf 15906218155)) (node (lf 0x5f02f01760aa) (lf 0x7803b41980ac) (lf 0x5f02f01760aa) (lf 0x5f02f01760aa)))) (node (node (node (lf 630829) (lf 12819325111) (lf 0x7883bc1d60af) (lf 630829)) (node (lf 0x6d82ec13e09b) (lf 0x7483641920c7) (lf 3227927) (lf 0x6d82ec13e09b)) (node (lf 0x7382dc14e0a3) (lf 0x68833c19a0c9) (lf 0x7382dc14e0a3) (lf 0x7382dc14e0a3)) (node (lf 16040452263) (lf 7248560196) (lf 16040452263) (lf 16040452263))) (node (node (lf 0xa403200d0058028013) (lf 0x1fc0bf05d02d815c09e) (lf 62129789829200) (lf 0xa403200d0058028013)) (node (lf 0x1b80bc0500274134094) (lf 0x75836c19a0cb) (lf 3227975) (lf 0x1b80bc0500274134094)) (node (lf 0x1d00b00548298148088) (lf 5570617367) (lf 0x1d00b00548298148088) (lf 0x1d00b00548298148088)) (node (lf 417811) (lf 0x74839c1920a9) (lf 417811) (lf 417811))) (node (node (lf 3691192343) (lf 5033746499) (lf 8523726910) (lf 3691192343)) (node (lf 14966841503) (lf 15906480331) (lf 0x5b02a006c028) (lf 14966841503)) (node (lf 0xea05702b01560a2) (lf 0x6f036c19409a) (lf 0xea05702b01560a2) (lf 0xea05702b01560a2)) (node (lf 466999) (lf 1941613) (lf 466999) (lf 466999))) (node (node (lf 0x5c826412e095) (lf 6912860231) (lf 3227907) (lf 0x5c826412e095)) (node (lf 11275640994) (lf 14027448523) (lf 1785946) (lf 11275640994)) (node (lf 15906218149) (lf 69825364451407) (lf 15906218149) (lf 15906218149)) (node (lf 0x5f02ec15409a) (lf 62129856929839) (lf 0x5f02ec15409a) (lf 0x5f02ec15409a)))) (node (node (node (lf 1679533) (lf 12819292335) (lf 0x7f83c41de0cf) (lf 1679533)) (node (lf 6241361947) (lf 0x1d00d8068032418c0c4) (lf 3277089) (lf 6241361947)) (node (lf 0xe605b02b814e0a2) (lf 0x78034419c0cc) (lf 0xe605b02b814e0a2) (lf 0xe605b02b814e0a2)) (node (lf 0x13001880b8058028) (lf 1892455) (lf 0x13001880b8058028) (lf 0x13001880b8058028))) (node (node (lf 84672462880915) (lf 17248542881) (lf 0x8083c41de0e9) (lf 84672462880915)) (node (lf 6375612447) (lf 0x75836c1960c3) (lf 3178845) (lf 6375612447)) (node (lf 1400875) (lf 14564270233) (lf 1400875) (lf 1400875)) (node (lf 30789681315860) (lf 0x7483981900a8) (lf 30789681315860) (lf 30789681315860))) (node (node (lf 0x22c03600f006002e012) (lf 0x6503181880c3) (lf 0x8003fc1dc0de) (lf 0x22c03600f006002e012)) (node (lf 88521290514584) (lf 15906611405) (lf 1376296) (lf 88521290514584)) (node (lf 3288703013) (lf 0x15c02e816809801c) (lf 3288703013) (lf 3288703013)) (node (lf 12416639129) (lf 7584194637) (lf 12416639129) (lf 12416639129))) (node (node (lf 0x1b00b8050026412c088) (lf 0x73833c1920c7) (lf 3195149) (lf 0x1b00b8050026412c088)) (node (lf 56628003282983) (lf 13893198023) (lf 1917034) (lf 56628003282983)) (node (lf 3288719399) (lf 0x7f837c1b609f) (lf 3288719399) (lf 3288719399)) (node (lf 0x13c01e80e805801c) (lf 69826572574799) (lf 0x13c01e80e805801c) (lf 0x13c01e80e805801c))))) (node (node (node (node (lf 1335443) (lf 34638576148511) (lf 69826438324271) (lf 1335443)) (node (lf 0x5d827c13a09b) (lf 1646665) (lf 3162383) (lf 0x5d827c13a09b)) (node (lf 0x5b82a414e0a3) (lf 16040845519) (lf 0x5b82a414e0a3) (lf 0x5b82a414e0a3)) (node (lf 7449600047) (lf 6308888608) (lf 7449600047) (lf 7449600047))) (node (node (lf 1695919) (lf 0x5f82ec16e0af) (lf 0x7f83bc1d60cf) (lf 1695919)) (node (lf 6241624093) (lf 0x1d00d80680324188088) (lf 3309885) (lf 6241624093)) (node (lf 0x7482a414e0a5) (lf 679955) (lf 0x7482a414e0a5) (lf 0x7482a414e0a5)) (node (lf 16174686383) (lf 0x7703a01ce0c6) (lf 16174686383) (lf 16174686383))) (node (node (lf 86321931657363) (lf 0x10005f02f01700b0) (lf 0x2000f107703b01a00b0) (lf 86321931657363)) (node (lf 12819112095) (lf 6241787981) (lf 3285391) (lf 12819112095)) (node (lf 0x7582b41560a3) (lf 0x6f83741b60cb) (lf 0x7582b41560a3) (lf 0x7582b41560a3)) (node (lf 0x3801b80c804c016) (lf 0x7783b41d60cb) (lf 0x3801b80c804c016) (lf 0x3801b80c804c016))) (node (node (lf 0x5b0278130097) (lf 13758963909) (lf 0x7f83b81bc0be) (lf 0x5b0278130097)) (node (lf 1351717) (lf 6376005711) (lf 1490998) (lf 1351717)) (node (lf 11879686315) (lf 8523604059) (lf 11879686315) (lf 11879686315)) (node (lf 0x5f82f417609b) (lf 0x7803b41d40cc) (lf 0x5f82f417609b) (lf 0x5f82f417609b)))) (node (node (node (lf 40134926082057) (lf 69823216672815) (lf 0x7883bc1d60e7) (lf 40134926082057)) (node (lf 0x6d82ec13a09b) (lf 0x6c83441920c7) (lf 3293455) (lf 0x6d82ec13a09b)) (node (lf 0x7382dc1520a7) (lf 5436448841) (lf 0x7382dc1520a7) (lf 0x7382dc1520a7)) (node (lf 12819226795) (lf 811043) (lf 12819226795) (lf 12819226795))) (node (node (lf 5570207763) (lf 0x7f82fc17609f) (lf 0x1e00ef075039819c0ae) (lf 5570207763)) (node (lf 14832345243) (lf 0x75833c19a0cb) (lf 3227973) (lf 14832345243)) (node (lf 0x7482e41620a9) (lf 1810629) (lf 0x7482e41620a9) (lf 0x7482e41620a9)) (node (lf 450611) (lf 0x77039c18c0a6) (lf 450611) (lf 450611))) (node (node (lf 85772108734610) (lf 4765294659) (lf 679987) (lf 85772108734610)) (node (lf 14966579355) (lf 14027432139) (lf 3219847) (lf 14966579355)) (node (lf 0x7582ec15e0ab) (lf 0x6f03701b60ca) (lf 0x7582ec15e0ab) (lf 0x7582ec15e0ab)) (node (lf 0xbe05c02dc14c096) (lf 0xee07603ac1940aa) (lf 0xbe05c02dc14c096) (lf 0xbe05c02dc14c096))) (node (node (lf 18143619768329) (lf 5302198343) (lf 3187075) (lf 18143619768329)) (node (lf 335909) (lf 6375989319) (lf 1523770) (lf 335909)) (node (lf 11879686309) (lf 8523603999) (lf 11879686309) (lf 11879686309)) (node (lf 0x5f02f017609a) (lf 1957999) (lf 0x5f02f017609a) (lf 0x5f02f017609a)))) (node (node (node (lf 0x86013005801c) (lf 12819325103) (lf 0x7f83c41de0e7) (lf 0x86013005801c)) (node (lf 0x6d82ec136093) (lf 0x7483441920c5) (lf 3195163) (lf 0x6d82ec136093)) (node (lf 0x7382dc15e0a7) (lf 0x78834419e0c9) (lf 0x7382dc15e0a7) (lf 0x7382dc15e0a7)) (node (lf 16040583343) (lf 7248560164) (lf 16040583343) (lf 16040583343))) (node (node (lf 10134659219) (lf 17248542909) (lf 62129789829168) (lf 10134659219)) (node (lf 1302559) (lf 0x6d833c1960c3) (lf 3162443) (lf 1302559)) (node (lf 0x1d00b80548298148088) (lf 6308905030) (lf 0x1d00b80548298148088) (lf 0x1d00b80548298148088)) (node (lf 3959873587) (lf 0x7883a41920a9) (lf 3959873587) (lf 3959873587))) (node (node (lf 2080563219) (lf 13356277955) (lf 8523595838) (lf 2080563219)) (node (lf 0x1200108078038018) (lf 14027432133) (lf 0x5d02a0074028) (lf 0x1200108078038018)) (node (lf 0xea05d02b01560a2) (lf 1810525) (lf 0xea05d02b01560a2) (lf 0xea05d02b01560a2)) (node (lf 466985) (lf 7584194667) (lf 466985) (lf 466985))) (node (node (lf 0x1700a004c8258128088) (lf 0x28c066027012008e042) (lf 3326211) (lf 0x1700a004c8258128088)) (node (lf 11544076450) (lf 14027448519) (lf 0x7503980d4066) (lf 11544076450)) (node (lf 15906349229) (lf 8523604047) (lf 15906349229) (lf 15906349229)) (node (lf 1548349) (lf 69826572574823) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13691617436) (lf 12819292319) (lf 0x7f83c41de0af) (lf 13691617436)) (node (lf 2214830101) (lf 0x1b00d00648318188088) (lf 3178801) (lf 2214830101)) (node (lf 1384489) (lf 0x78034419c0c8) (lf 1384489) (lf 1384489)) (node (lf 0x13003800c4058028) (lf 61029808365639) (lf 0x13003800c4058028) (lf 0x13003800c4058028))) (node (node (lf 1220629) (lf 17248526521) (lf 0x8083c41d20d1) (lf 1220629)) (node (lf 4228112411) (lf 0xea06703301960c2) (lf 3277149) (lf 4228112411)) (node (lf 58827831861283) (lf 14564262040) (lf 58827831861283) (lf 58827831861283)) (node (lf 32989107224596) (lf 0x7803a41900a8) (lf 32989107224596) (lf 32989107224596))) (node (node (lf 0x5b826412e093) (lf 1613893) (lf 0x8003fc1dc0be) (lf 0x5b826412e093)) (node (lf 11208532131) (lf 0x1d80dc06803341940c4) (lf 0x5d02d8074036) (lf 11208532131)) (node (lf 4094042157) (lf 14832853197) (lf 4094042157) (lf 4094042157)) (node (lf 0x5c82dc152099) (lf 7584194605) (lf 0x5c82dc152099) (lf 0x5c82dc152099))) (node (node (lf 0x1b00b80500264128088) (lf 0x73833c18e0c3) (lf 3244301) (lf 0x1b00b80500264128088)) (node (lf 56628540153895) (lf 14966972619) (lf 0x7f03a80fc06a) (lf 56628540153895)) (node (lf 4228259887) (lf 0x6f836819c09e) (lf 4228259887) (lf 4228259887)) (node (lf 12685107373) (lf 69826572574767) (lf 12685107373) (lf 12685107373))))) (node (node (node (node (lf 1597587) (lf 69823216705591) (lf 69826438291535) (lf 1597587)) (node (lf 0x6d827c13a09b) (lf 43985364631560) (lf 3211535) (lf 0x6d827c13a09b)) (node (lf 0x7382a414e0a3) (lf 0x1dc0de068033c1940c6) (lf 0x7382a414e0a3) (lf 0x7382a414e0a3)) (node (lf 11879702699) (lf 843875) (lf 11879702699) (lf 11879702699))) (node (node (lf 13825851550) (lf 0x5f82ec16e09f) (lf 0x7f83bc1d60af) (lf 13825851550)) (node (lf 10805813403) (lf 1663051) (lf 3277119) (lf 10805813403)) (node (lf 0x7482e41520a7) (lf 1810649) (lf 0x7482e41520a7) (lf 0x7482e41520a7)) (node (lf 11879686313) (lf 0x7703a01ce0a6) (lf 11879686313) (lf 11879686313))) (node (node (lf 10268876947) (lf 0x10005f02f01700a0) (lf 0x2000f107703a01a00b0) (lf 10268876947)) (node (lf 14966595743) (lf 6241755205) (lf 3309935) (lf 14966595743)) (node (lf 0x7582ec15a0ab) (lf 0x6f83741b609b) (lf 0x7582ec15a0ab) (lf 0x7582ec15a0ab)) (node (lf 0x5f02e016e0a6) (lf 0x7783ac1960ab) (lf 0x5f02e016e0a6) (lf 0x5f02e016e0a6))) (node (node (lf 0x5b027812e092) (lf 0x66032018a0c2) (lf 17249067249) (lf 0x5b027812e092)) (node (lf 303139) (lf 7449747535) (lf 0x7302e80cc03a) (lf 303139)) (node (lf 11611234469) (lf 1040479) (lf 11611234469) (lf 11611234469)) (node (lf 0x5e82ec15609b) (lf 0x7803b41d40ac) (lf 0x5e82ec15609b) (lf 0x5e82ec15609b)))) (node (node (node (lf 0x6482a4132089) (lf 69823216672799) (lf 0x7f83c41de0eb) (lf 0x6482a4132089)) (node (lf 0x5d827c136093) (lf 0x7483441920c7) (lf 3326223) (lf 0x5d827c136093)) (node (lf 0x5b82bc14e0a3) (lf 7583965261) (lf 0x5b82bc14e0a3) (lf 0x5b82bc14e0a3)) (node (lf 16040452267) (lf 7181492323) (lf 16040452267) (lf 16040452267))) (node (node (lf 1812127763) (lf 0x7f82fc16e0af) (lf 0x1fc0f0077839819c0ae) (lf 1812127763)) (node (lf 12684894365) (lf 0x6d83341960c3) (lf 3342661) (lf 12684894365)) (node (lf 0x1700b00548298148088) (lf 1613973) (lf 0x1700b00548298148088) (lf 0x1700b00548298148088)) (node (lf 483379) (lf 0x7883a41ce0c9) (lf 483379) (lf 483379))) (node (node (lf 1237015) (lf 5033730115) (lf 6577340466) (lf 1237015)) (node (lf 12819095703) (lf 13758980293) (lf 0x5b026006c018) (lf 12819095703)) (node (lf 0x7582ec1560a3) (lf 0x6f03701b609a) (lf 0x7582ec1560a3) (lf 0x7582ec1560a3)) (node (lf 0x5f02dc14c096) (lf 0x7603ac1940aa) (lf 0x5f02dc14c096) (lf 0x5f02dc14c096))) (node (node (lf 18143619751945) (lf 6912811079) (lf 3195139) (lf 18143619751945)) (node (lf 368677) (lf 7449731143) (lf 0x7503200d4048) (lf 368677)) (node (lf 15906250925) (lf 6376087631) (lf 15906250925) (lf 15906250925)) (node (lf 0xbe05e02ec15409a) (lf 62129856929895) (lf 0xbe05e02ec15409a) (lf 0xbe05e02ec15409a)))) (node (node (node (lf 1417373) (lf 12819325087) (lf 0x7883bc1ce0cf) (lf 1417373)) (node (lf 0xba04f0270136092) (lf 0x7483641920c5) (lf 3178785) (lf 0xba04f0270136092)) (node (lf 0xb605702a014e0a2) (lf 0x78834419a0c9) (lf 0xb605702a014e0a2) (lf 0xb605702a014e0a2)) (node (lf 0x1dc0be05802bc1540a6) (lf 6577225764) (lf 0x1dc0be05802bc1540a6) (lf 0x1dc0be05802bc1540a6))) (node (node (lf 10403094675) (lf 17248542905) (lf 62129789599792) (lf 10403094675)) (node (lf 2214846487) (lf 0x75833c1960c3) (lf 3195211) (lf 2214846487)) (node (lf 0x1d00b805802a414c088) (lf 6308904982) (lf 0x1d00b805802a414c088) (lf 0x1d00b805802a414c088)) (node (lf 32989107339300) (lf 0x7803a41cc0c8) (lf 32989107339300) (lf 32989107339300))) (node (node (lf 3691175955) (lf 13624713411) (lf 0x8083fc1de0df) (lf 3691175955)) (node (lf 10805829785) (lf 15906513101) (lf 0x7502a00d4028) (lf 10805829785)) (node (lf 0xea05d02b81560a2) (lf 6241869901) (lf 0xea05d02b81560a2) (lf 0xea05d02b81560a2)) (node (lf 466969) (lf 7315742797) (lf 466969) (lf 466969))) (node (node (lf 0x1b00b8050026412c094) (lf 0x67832418e0c3) (lf 3350935) (lf 0x1b00b8050026412c094)) (node (lf 11544101029) (lf 14966989007) (lf 1884262) (lf 11544101029)) (node (lf 0x1d80bc05802b41540a4) (lf 8523603999) (lf 0x1d80bc05802b41540a4) (lf 0x1d80bc05802b41540a4)) (node (lf 4094124077) (lf 62129856897103) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 0x87013805c01e) (lf 17114325175) (lf 0x7f83bc1d60e7) (lf 0x87013805c01e)) (node (lf 6241394717) (lf 0x1d00d00648318188088) (lf 3211569) (lf 6241394717)) (node (lf 0x3801800a404c024) (lf 0x7803441980c8) (lf 0x3801800a404c024) (lf 0x3801800a404c024)) (node (lf 97318524526761) (lf 60480052543558) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 1677893651) (lf 17248526497) (lf 0x8083c41d20b1) (lf 1677893651)) (node (lf 4228112407) (lf 1679437) (lf 3342685) (lf 4228112407)) (node (lf 0x5d82bc15a0ab) (lf 1794139) (lf 0x5d82bc15a0ab) (lf 0x5d82bc15a0ab)) (node (lf 1499191) (lf 61030211084363) (lf 1499191) (lf 1499191))) (node (node (lf 0x5b827c132097) (lf 0x144026012008a042) (lf 0x8003fc1bc0be) (lf 0x5b827c132097)) (node (lf 11476967587) (lf 1695823) (lf 0x7302d80cc036) (lf 11476967587)) (node (lf 7315267629) (lf 14832853149) (lf 7315267629) (lf 7315267629)) (node (lf 12416524441) (lf 0x2d807003681a809802c) (lf 12416524441) (lf 12416524441))) (node (node (lf 1269787) (lf 0x67032018e0c2) (lf 3260685) (lf 1269787)) (node (lf 56628540137507) (lf 16040714443) (lf 1966192) (lf 56628540137507)) (node (lf 4228243499) (lf 0x7f037c19c09e) (lf 4228243499) (lf 4228243499)) (node (lf 12685107357) (lf 69826438324327) (lf 12685107357) (lf 12685107357))))))
set_option maxRecDepth 65536 in
private def p2284685 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea282c1dd00f5 0x121c00f4507807a 0x11bc26684868a13 0x404285c003003e) (w 0xad412d40ff81fe 0xd3213bc2770a1b 0x144615c850f86f2 0x11e2289c26f073d)) (q (w 0xc00a846b0996 0x11ae23580028a2b 0x54238c47108f5 0x72243c48708f7) (w 0xf2c1e8817505a6 0x146604a834e8a2f 0x16602c805701fd 0x9a169c2d306a1))) (q (q (w 0x10341e8451b832a 0xe241ea83c28a3b 0x10ac18180268a3f 0x146e181851a8a43) (w 0x12d625a84cb0955 0xcd2291c3870729 0xdbe190836f04e6 0x12ce24484c90965)) (q (w 0xe5a292c449072d 0xd9422a4527870e 0x14ae20a845c8a53 0x14b619a82ef08a1) (w 0x1252297c36708a9 0xb9c2284495899a 0x14c60c8802685cf 0xe9a299c42908b5)))) (q (q (q (w 0x84c0e44535821a 0x14e61c383a28a6f 0x114229dc387073d 0x2540f9453d880e) (w 0x150618883848a7f 0x11de00f8477091d 0x144a173c2e505cd 0x1314253448f871e)) (q (w 0x84600f82110916 0xeb2253c2070a5d 0x6241d3454384d2 0xe920c4c10b026e) (w 0x87c22f427b84f6 0x88420e84628a8b 0x151e0ec81c688c7 0x131a2a4c111074d))) (q (q (w 0x7c205848d0982 0x11ae236846a8817 0xe92236c4790029 0x87c22e44798766) (w 0x152e02181b8898f 0x10ca2a6c1ad0385 0x121c00f454f8622 0x11be266846e890f)) (q (w 0xe242a8c3d50725 0x15561ff839e8aa7 0xeb22abc3890729 0x80c22a41138226) (w 0x156e1f884508ab3 0x110a2aec3ed073d 0x3b40dd455f87da 0x158e134829c8ac3))))) (q (q (q (q (w 0xe822b2c3110701 0x12cc00f456781fa 0x15a61e983928967 0x11722b5c0ed0a45) (w 0x9a42ae456d87da 0xfbc1c7839e8abb 0x15c61fa84508adf 0x11422b9c04f0671)) (q (w 0x126c06a457587fe 0x15de00f848b098a 0x702244c489003d 0x155a0e1c1c300b2) (w 0x9bc29d457987aa 0x15f620f845a8af7 0x10542bfc46708b5 0x160e10c84648b03))) (q (q (w 0x12122c2c2570579 0xe2427a44858996 0x6b426e44f5870e 0x88422e44dd835e) (w 0x11722c4c41d0b0f 0x163620e858b8456 0x7222c7c2d70631 0x71a10ec21d00be)) (q (w 0xcd22c8c23d046a 0xddc22a42e385c6 0xce2107c20f0b27 0x9bc19c459580a6) (w 0x166608681c68b2f 0xe541cc838b04bd 0x12c626584b08b37 0x66c00f84850939)))) (q (q (q (w 0xf9400d83e6893b 0x7ac055851687cb 0xe1c1d043e783e6 0x30c05380da8a2f) (w 0x167e0a781ea8b3b 0x11922d0c36508a1 0x3840f545a3883e 0x169e00780748b4b)) (q (w 0x12b206fc0df01e9 0x11c424f44ad8992 0xa238c19b002a 0x1304240446f88de) (w 0x28c0dc4481802a 0x6140c181c0893f 0x706242801e8307 0x56e0ae815b036d))) (q (q (w 0xf8e1f083e30039 0xc1a242c00f00f9 0x10841e443078572 0xb3c2c244218572) (w 0x37e0b380de8b0b 0x872231c46708c5 0xfbc247421d83b6 0x11ce23980028b53)) (q (w 0x52001c4750005 0x11f400a447588fe 0x56241801488fb 0x7a23fc48b003d) (w 0x132c248401f891a 0x122e26684b68907 0x11ca246c4c90925 0x131423a44738992)))))) (q (q (q (q (q (w 0x11fe262847e88eb 0xa00fc4c1003d 0x12a400a40038952 0x3ae0758522802b) (w 0x12461e4816b07a1 0xd161a2835f003a 0x124e1e4849107d5 0xef2199c3330389)) (q (w 0x12a61d383ad0526 0x12de12b82630925 0x18a1a2c35d0689 0x841bf44c181a2) (w 0x1152262c305085e 0xe241c944c9840e 0x133606680968997 0xc722d5c3010505))) (q (q (w 0x344032431d85ee 0xc0417e825a8b5b 0xf4424881508b5f 0xf222d8c02505fa) (w 0xf8c1e545b387c6 0x4441d645b5829e 0x63c0c980e28b6f 0x36e06380da8b73)) (q (w 0x16ee187830b090d 0xa8a1f3c14f07cd 0x134a2dec2f70602 0xcda269c1d503a6) (w 0x125428445bf8642 0x170624b80d4892b 0x12e22e1c387089d 0x11d424d44b988e6)))) (q (q (q (w 0xf64075449b81aa 0x20e24a808281d7 0x9d21ecc1af089d 0x82422882ef0966) (w 0x17161c4844e892b 0x121e1058209090d 0x13ba0ccc199086d 0x12aa277c4f90622)) (q (w 0x3a40db45c78962 0xc341c040e983ee 0x5426141f786ae 0xb2423d430d87be) (w 0x15ac29e83970a12 0x3a229ec0ed070e 0x15ae0ea80e9835e 0xd6a2e4c2fd0b09))) (q (q (w 0xe141628015097e 0x3b41cc40158706 0xf6c1878432858b 0x172e0a283ca897f) (w 0x5422e6c2e70701 0xbbc19a45cf81c2 0x17361b585cc8ba3 0xe12296c3750a59)) (q (w 0x126428482e701aa 0xc9401783368933 0x1264074847a805f 0x3a61b382090416) (w 0xae016802b066d 0xce419a803100b5 0x1702018c2ef005b 0x17341c181c1013a))))) (q (q (q (q (w 0xb9c177828680b7 0x82c1048508813b 0x6661fe819885cf 0x11ee0d781f90a95) (w 0xb1224cc1f9093d 0x6bc24c449f858e 0x126402d81b88933 0x82410581af03f2)) (q (w 0x274243405b88aa 0xe2c1ce8494813b 0x6bc190844f066a 0xe7622a820b08a2) (w 0x15da243c1150759 0x3a41ab83830b9a 0x1154104820b00b6 0x3341a840e983aa))) (q (q (w 0xce407c8542892b 0x13dc037806b0242 0x6bc076853d0376 0xfb422a82090416) (w 0x15ac19f801508a2 0x1ae26d81d508f6 0x115400681f70139 0x1ac279839d08a2)) (q (w 0x7541b3856b08f6 0xc40e0400d89b6 0x5406a84970906 0x1144264856b00b6) (w 0x75422a82090416 0xd9c26d800d01d2 0x159404f8384801b 0x12541a640158622)))) (q (q (q (w 0x95414482668063 0x1ae266835080b7 0x140a037c3230669 0x9ac037409d801a) (w 0x95c167826681ab 0x486224833481d3 0x9ae1378209873e 0x114a19cc3f108a5)) (q (w 0x3b42bc439d87fa 0xdce1b9845088f7 0x120e1c681b1089d 0xd4c05882d10039) (w 0xb0412f4495869e 0x126611481ea892f 0x14f61ca844b036d 0x150e0f6816903e5))) (q (q (w 0x142a2a5c2550505 0xfa22e0c27104e6 0xd421f4c019002e 0x107c22e45d385fa) (w 0xe2c1c6846a8bab 0x175e0768394871b 0x14aa2abc0ed0aad 0x5341e545d9843e)) (q (w 0x8340c184528bb7 0x42410d81cc841b 0x17760d081968437 0x177e1fd836b08a1) (w 0xd32105c20b0b25 0x93c154459386f6 0x7ec23a84a28553 0x128e20181c088eb))))))) (q (q (q (q (q (q (w 0xcd228fc3f10a3d 0x7ca136c37504da 0xf2a1bac14d0456 0x119c26345e18316) (w 0x176623385d8898f 0x117a2f1c22908c9 0x115221dc4650876 0xf222f2c0b90176)) (q (w 0xcda2f3c34d060a 0x11722f4c32106c6 0xdc419b45eb8452 0x17be1ff84528bdb) (w 0x11a22f6c3210bd9 0x91e1238243087e 0x10fe08c81930bc1 0xcd2257c4af04bd))) (q (q (w 0x9bc2f0c32106c6 0x17ce06480628be3 0x7322edc4230bb5 0x6c40dd41cd83b2) (w 0x2ec03845f581ce 0xe02028c051066e 0x107c1d6407186ce 0x74c0d681b68177)) (q (w 0x17e605580968bef 0x1ba295c4670a55 0x174c1a7406f849a 0x161e21585868ba7) (w 0x20a2fdc10b074d 0xd0c1a080bd0136 0xb6c058801c8107 0x2c60be839c8137)))) (q (q (q (w 0x114419a82ef04e9 0x53c1e740bd86ce 0xbbe226833282fb 0xa92199c3d50781) (w 0x15821cec2a30a96 0xd4033456183aa 0xd4203ec07d00f6 0x119c22245fd812a)) (q (w 0x73c09381c88bff 0x180e15d834c8c03 0xb9617282f10865 0x1662178c2f10ba1) (w 0x2fc19b459983b2 0x10da2e8c455066f 0x37407a460587fa 0x11b2303c139026e))) (q (q (w 0xe1c1c9460987ba 0x182e07283948727 0x102422981810a2d 0x114e10f85468303) (w 0x712306c3d50865 0x1172029c053035a 0x103c233860f8432 0x184e08281c68c23)) (q (w 0x47a30ac14f0795 0x18120aec16102ba 0xe42f946058162 0x9ee13d80268be7) (w 0xbd615082f50549 0x125a2e7c18b0b9d 0x76410d4497849e 0x15561c785548437))))) (q (q (q (q (w 0xcca2d8c3050b61 0x47404e43338712 0x186608e800c8c2f 0x4e20c9c193004d) (w 0x33c28d461b801e 0x187e11180268c3b 0xc6a310c109038d 0xb72166c2f3059a)) (q (w 0x25a145c28b0522 0x2b404b42918072 0x1352179c353069a 0xb4415e44d581da) (w 0x188e08880e285a3 0xd040c282eb0815 0x1552175c45508a2 0x177407b462584de))) (q (q (w 0x4ec0bb462781ba 0x18ae20d845a8c53 0x7c209ec13d0971 0x32414844b9811a) (w 0x18b621584648523 0xade00482b702a5 0x1192317c35d06a1 0x18c611581eb031e)) (q (w 0x72c1d4861d074d 0x11740c981ce8c3b 0xd7c1ae801c8c67 0x148c0b181b68c6b) (w 0xb2423e463781de 0x6dc0dd83970142 0x18e6046801c88fb 0x18ee0f581ed028e)))) (q (q (q (w 0x10462088413004d 0x72209c14303d5 0x9a31ec1ff03fa 0xfec1b9414b8296) (w 0x18fe24885ce86e7 0xd3404682b30039 0x88c22e4641869e 0x76e0ed85368c87)) (q (w 0x1662202c4050945 0x4340ec83b10c3a 0x191610981ec8947 0x1172323c0e708d5) (w 0x16141a8464988ce 0xec409b464b8ba6 0x6c100464d8356 0xe4033464f8032))) (q (q (w 0x154c27d40678192 0xe241cb465189fe 0x13fc2bc84fa8ca7 0x9740be86508cab) (w 0x195e0d3817682fb 0x136627c855709b1 0x196627d847b09b5 0x19761d9865b89fe)) (q (w 0x19741dc80f10cad 0x99c046801d0572 0x7940be80090556 0x13ea0bec5d303d2) (w 0x13da2a8c4ff0aa2 0x140a2d4c4fb0b52 0x16a427f465786ce 0x3941cb45a989e2)))))) (q (q (q (q (q (w 0x13d41cb465f81c6 0x9740d4817701ca 0xae413383af003a 0x7a4004834d0556) (w 0x5f42e981e5011a 0x140c1b0855882fb 0x140a0bec17d0432 0xe3c1d041e588aa)) (q (w 0x116c23386508ab3 0xde4288834d05fe 0x25c2e9466184ba 0x2400282670032) (w 0x13b2331c02302fa 0x2a404b4665813a 0x199e00684ec8153 0x76424280630395))) (q (q (w 0x142818667020a 0x174c04b80a9014e 0x8c0128233000a 0x5f43308663052e) (w 0x6540c683ca82fb 0x8ce10a80268397 0xa5e27d83d509fd 0x9a1eac36103c9)) (q (w 0x198611585d3845a 0x197a331c14901c5 0x99c14485b709ea 0x97432580970032) (w 0x6540108009000a 0x6460e5818d0322 0x34e06980cb069d 0x5f40698191004d)))) (q (q (q (w 0x5f406982328323 0xdc054417d8322 0x13f42a98500806f 0x64627a85508153) (w 0x8d40bb80f30766 0x7422d84670472 0x99c00581570116 0xb3c17f8257004a)) (q (w 0x5f412e834d0b0a 0xb5418c40f38c96 0x8840134233852a 0x32c07983790633) (w 0xffc27b40f38c96 0xe403143ff89f6 0x13f612a827e80c7 0x14bc28145018512))) (q (q (w 0x2a079c0f30406 0x8641ea465f84ae 0x192c04a865f069a 0x3ce0be820301e6) (w 0xf5601382fd0bf9 0x197e28c865f0699 0x2a0e5c1cb01e5 0xae4013466784c2)) (q (w 0x16c40134669869a 0x5f407980d30cd2 0x146400545b18396 0x3cc0be86030cd7) (w 0x7a41e7466d8b62 0x5f433380e906a2 0x19b40e583d501e6 0x25a079c0d30b62))))) (q (q (q (q (w 0x3ca0bec0ad0196 0x109418340f3865a 0xed413341cb86f2 0x136c076865283d3) (w 0x10740d185fe860f 0xb642878593004e 0x3a413383bb05aa 0x9a295c0f30a56)) (q (w 0x11122c9c37906f6 0x164c20e85b1834a 0xa5407984670876 0xb641a6452b8a56) (w 0x9a16cc0e904ce 0xed433245ff8122 0x1392329c52b05b2 0x1142103c4ed040e))) (q (q (w 0x140c33283b107fe 0x14ae329852b06c2 0x792329c115039d 0x33401b41e5840e) (w 0x19b62e5800a8ccf 0x14ac20780f30c91 0xd3433383508c93 0x244336801c8ccf)) (q (w 0x52c1e5466d810e 0x135429384e68cdf 0x7a41d784d5813a 0xf240f4c2b301d2) (w 0x1044324852b04ba 0x7a401846718a56 0x1924295825d0ce2 0xbfc2c241e9865a)))) (q (q (q (w 0x1926232834d0a57 0x7a4338c25d0ca1 0x10ac08583ac8ce7 0x73c0ee80628ceb) (w 0x9c031c109038e 0x3cc2d186648cef 0x19e633981e90772 0x2ec1e5818b004d)) (q (w 0x10842ea837b08ae 0xa2407986790cca 0x19cc0f483bd0772 0x108c06680268bab) (w 0x99c16c83c90c5e 0x108e1d9842101d2 0x38c07c851709ed 0x2c33dc0f10cf3))) (q (q (w 0x9c0438091003a 0x11941f68427078e 0x994079834d069e 0xedc14482950396) (w 0x19cc2ea842303d2 0x109c0a083ca878f 0xf1e19683c68cfb 0x19b6010842f0cd9)) (q (w 0x13b427284a70a05 0xae433680f30cee 0xf1c196834d069e 0x175421183b704ca) (w 0x2a1e3c1e90ce6 0x77c2d6466d8cde 0x61c01d812f0a8e 0x2c07a834b0b9e)))))))) (q (q (q (q (q (q (q (w 0x109c33783c90796 0xcbc013867d06f6 0xa6407981cb06f6 0x108c1db82950512) (w 0xf1c0f486730baa 0xa662288502825f 0x137a242c0d90909 0x13aa26fc4e70992)) (q (w 0x137c1fa84e30992 0xf2214cc2990a06 0x4bc262837f0572 0x19cc2ea8423078e) (w 0x73c14c44c583d2 0xd842e583cb0b9e 0x840a883ca8533 0x5a40b2824882a3))) (q (q (w 0xa640a884690796 0x8406880c7085e 0xf1c09784c50046 0x7a407985d50846) (w 0x75c267412f8ce6 0x63c1e7415183a6 0xd400541658792 0x9c2db800a82d3)) (q (w 0x9240ef859c83d3 0x115c1244299848a 0x108e043801c878f 0xd3c1a883790b09) (w 0x115e0a580e2885f 0x922262c2b90bcd 0x2a096c247025a 0x3427440398072)))) (q (q (q (w 0x3600684ea848f 0x1ce0e38073039d 0x1772124c663004d 0x189427844cf8206) (w 0x137e28184f709f6 0x104a271c14f03e5 0x155c27d441383fa 0x3b426d44e789b6)) (q (w 0x496092819689d3 0x9261248111004d 0x13ae18083050759 0x135c27080ed0bed) (w 0x44c2d281f5060e 0x105c180825d09d6 0x99c00d80f70492 0xec42fe80f30016))) (q (q (w 0xebc16c80e90062 0xea07bc12f0ce2 0x2541ea80d1065e 0x4bc2ed866b0016) (w 0x17f4005411381ee 0x9c04981f284cf 0x10842ed8113029e 0x3de09780f301ee)) (q (w 0xd341a782cf0c71 0x197c2e482668227 0x3cc3244301825e 0x107423385b087ab) (w 0xa541ea85930843 0xa5633880f70776 0x52408181a3032d 0x3a42878027083a))))) (q (q (q (q (w 0x24c3388295076a 0xc0409780f3085e 0x3cc20981128347 0x72089c12f0602) (w 0x2340fe829584ca 0xa521eac5c906a2 0xeec1ea81eb0286 0x23407b830101e6)) (q (w 0x4bc08985c906a2 0xa561da84de8227 0x19c407b81a30226 0x3cc0fe81ea81ef) (w 0x3dc0978641028e 0xd440f383ce8227 0x99c1a581ec8347 0x167c089812f01e6))) (q (q (w 0x99e07b812f01e6 0x7cc0a381ff0039 0x68c16781a30696 0x3cc09780f70226) (w 0x59401340f784ce 0x1112089c031098a 0xeea097c2f7060a 0x4940bb41a384c2)) (q (w 0xa540d14125827e 0x97418384fa8347 0x95c08981a30762 0x11a414c41a381ee) (w 0x9841de80f3034e 0x18f40468263003a 0x95c1a881a304c6 0x8cc21041a381ee)))) (q (q (q (w 0x68c0188379004e 0xef20ffc0f704ae 0x9841db82638cea 0x68c1bc802703fe) (w 0x3dc12b803104aa 0x90c09381968347 0x156c12341278342 0x794281400d801a)) (q (w 0xeec0d5824303b2 0x7941d8866483cb 0xebc1da84d483cb 0x17e412e836103ca) (w 0x1c26680a70062 0x3dc0d1825706a2 0x11a409641e581e6 0x4b400680a8825b))) (q (q (w 0x29c2fc836104ba 0x3cc0f28007099a 0xd440d181130062 0x9a006c0f704ae) (w 0x3dc12b80310842 0x2a600683790466 0x4b609381a1078d 0x17e409682610779)) (q (w 0x133400b8155014e 0x9c004800706a2 0x2a412b803106f2 0x95c0798113001a) (w 0x13ea006c1a301ee 0x341a640318712 0x1aa006c0f704ae 0xb1426b406b8032)))))) (q (q (q (q (q (w 0x150c31a40a98996 0x7ba07bc34701e7 0x4b609f81138c7a 0xd4a006c32d0019) (w 0x2a0d1c0270126 0x12540f641e584ee 0x3cc28c41ef8a86 0x15bc27f40f3812a)) (q (w 0xde431541ff89f6 0x91e12d800a8467 0x7aa12ac635069d 0x19120fec1fd02d6) (w 0x66c21b42578c7a 0x9de02e800a84cf 0xa5627c84ef0865 0xbb406086170421))) (q (q (w 0x3ec07e85550bde 0x136c1ff84510a2e 0xaa207dc4f709f6 0x15a400640fd85d2) (w 0xd7416e42cf84ba 0xf84159831704ca 0xbde31e863a85db 0x1154101866505da)) (q (w 0x3ee1dd80fb06ce 0xe7a176c6350c81 0x1242180c40704e6 0x15742d943058576) (w 0x144a18bc2bb04b6 0xed427843af87da 0x10f414c43c781f6 0x18bc16e83cd03ce)))) (q (q (q (w 0x6ac17b83e10566 0x2341af83508533 0xa6217bc2bb062e 0x2c04a85430c6a) (w 0x11541f6820307ce 0xe1c16782f708a2 0xa6632b80fb09ee 0x14e402780f90399)) (q (w 0x80c103826f0b2e 0x195c07d84f708aa 0x113a14cc299078e 0xa6426f42f7864a) (w 0x7aa07dc0fb076a 0x6340f6413f827e 0xc5e25c808d0533 0x153207dc0fb0a05))) (q (q (w 0x195c2b843c783a6 0x3ec1e6c4ff09ee 0x16ec250826681f7 0x12441764267803e) (w 0x3ee07d850285db 0xf3e15582af0505 0x10d21eac059078d 0x5ee1fc851702f6)) (q (w 0xfe6111837b08c1 0xfe4119831908b9 0x8ce07d840f08ce 0xc6611583e70015) (w 0x9a1ffc1df0495 0x163401342318462 0x108611984fa8827 0x1184272820307a9))))) (q (q (q (q (w 0x86c27243d58a8a 0x165c013804f00b2 0xc8c1ea836106f2 0x10041d1844f07f2) (w 0x123c13781af07da 0x13d427b84ed09e2 0x3ec23383b50842 0x15b4247421b8466)) (q (w 0x86c10c84f709e2 0x108407d8467076a 0xfe623385888437 0x113c256832304bd) (w 0x175c0d7847d07ae 0x136c18384e903aa 0x13dc27684db01d6 0xeec142842109ea))) (q (q (w 0x159a075c2330436 0x151423084e507da 0xde41bd8412860f 0x13d427b84db060e) (w 0x86410d84670466 0x10ea075c0fb01d6 0xae4176421b8432 0x9c155801c8467)) (q (w 0x3cc00542ab8116 0x10941e442ed845a 0xd32183c2b901f6 0xae4183849305b6) (w 0xc1e07580fb084a 0xfbc07286290785 0x18d427f84fb0af2 0x13921ddc29707ca)))) (q (q (q (w 0x113c0a882510386 0x19c26e86510b4e 0x80c1dd834f006e 0x87c11b823b09ee) (w 0x13d416f8239046a 0x81407f41c38046 0x13ec272855903c6 0x113c12884f709da)) (q (w 0xa74095817703ea 0xa4193815709ba 0x15440d38601000a 0x18d403f8291012e) (w 0xbfc1a6835306be 0x11941f682f90606 0xedc1dc80fb0386 0x13d416f80250046))) (q (q (w 0x3ac18383e5001a 0x70e007856280ff 0x187a0f1c49d0871 0xc1e23282918442) (w 0xc9404080410065 0x40402c80ff04ce 0x9c41398517036a 0x1392019c387073e)) (q (w 0x3e405a80330a8e 0xfb42138517004e 0x47431a8159060e 0xa4427b84ed09fe) (w 0x13940ac80328083 0x2d40438547003a 0x109c28b802701f2 0xd34159846507da))))))) (q (q (q (q (q (q (w 0x13b41488041069e 0x47407d84ff09ee 0x10603f80eb0772 0x119203fc0cb08c9) (w 0x12d415440818446 0x10cc25f82e1092e 0xa1419f85510782 0xfbc27d84ff052e)) (q (w 0xedc27f84f709f6 0x106075804109ea 0x2d606280cf00f5 0x316020845b01f5) (w 0x12fc154824f0279 0xa42a883c10786 0xd4c1a680ad012e 0x109417f829709f6))) (q (q (w 0x13fc19f802305be 0x8c2067c3ed09da 0xe4a09ec45f032a 0x7041ee84ab04be) (w 0x8141e340338066 0x9c402c81010066 0x12fc28b839f04e6 0x139427b8387050a)) (q (w 0x3141f680cf027a 0xee408e83b701f6 0x13b407584ff0082 0x1192019c4f7070e) (w 0xae42484041843e 0x8c010842c80b3 0xad404b8352818b 0xaf2067c023000e)))) (q (q (q (w 0xb6c1f540fb85fe 0x13fc1fa8502827b 0x22e045803a832b 0x186a102c3670ae9) (w 0x5d404d423183be 0x93e01282b68137 0xc6207ec2c101f9 0x840314267884e)) (q (w 0x3d406f862680c7 0xf74077852281bf 0xa4616b831a84e7 0xaa6223858f0881) (w 0xf9a15ac0110739 0x1154228820307da 0x99c15d83d0856f 0x68a133c427029a))) (q (q (w 0xdec17682d78576 0xb8604984e30042 0x99e133809506e9 0xe5a170c22d05c1) (w 0x150c0a942ed849a 0xfac09e82d2860f 0xb4e1708026827b 0x894310431984ce)) (q (w 0xd4c168834e867f 0xa8416a831a85a3 0xa640f842a18546 0xa8e08481368533) (w 0xb56010802305ad 0x24c07984e30015 0x4fc00e42d585aa 0xcb417d829a827f))))) (q (q (q (q (w 0xe9216bc34f06a6 0xe921bac2ff05f6 0x14320c9c3a90326 0x24c0f743a984fa) (w 0x14c428d83a683df 0xaec24943b78326 0x63c1d343bb8016 0xc1c0f943c78316)) (q (w 0xd2c1578112860f 0x10a413e83a48227 0xf76115862c84fb 0x9c13f842b0b6d) (w 0x2b406743e78012 0x64a067c353069a 0x64a1fac37504b2 0xde4299440184fe))) (q (q (w 0x108603785148827 0x67e0a0819f032d 0x10be1bc84250465 0x194a150c54b0541) (w 0x162c0134435845e 0x68e13e81a2886f 0x9f61bc837b0801 0x7aa200c21901ed)) (q (w 0xfd41e382dd0c7a 0xdec1f2827d0b26 0x9f62008219063a 0x9f420a8467086d) (w 0x9a13ec37906f6 0x160c21483dd03de 0x9a13ec21904fa 0x13f40c943f58126)))) (q (q (q (w 0x100613e837906f6 0xf7416c80e90345 0x4b20d1c27d0802 0x4b631a835d068e) (w 0x18f40d081250039 0xd4404683e505ba 0x10ac18e867504b2 0x8ac09681a3077a)) (q (w 0x49413f83ac824b 0xef41bc842b0216 0xdec1bc80270346 0x140433a8592824b) (w 0xde40d183bd024a 0x9c11681ee824b 0x4b609283dd0752 0x160c21483f505a1))) (q (q (w 0x49609283dd025a 0x68c09283e50019 0x9c233858c824b 0x4b61bd8379024a) (w 0x9a07bc22b01ed 0x4b410d41ef8752 0x168a092c1a3024a 0x99c2c982330ba6)) (q (w 0x49a092c125083e 0x5c05381550442 0x1c1a880970bf2 0xef433a827f04b2) (w 0x10ac1bc837b07ce 0xde41bd8027024a 0x13fc2b284f0814f 0xd840538355024f)))))) (q (q (q (q (q (w 0x4b632c84d8814f 0x14841d3810b0cb5 0xdec1bc81930b26 0x119c2c340a7814e) (w 0x25a053c0a702ab 0x68e006864b07d2 0xde41bd80a7004d 0x86e110862c814f)) (q (w 0x117c119c0cb004d 0xe241e0427d8826 0xb4614b8295852a 0xbec03a81290759) (w 0xdc1988027067a 0x88c11b823b00ce 0xb441f684650082 0xef4092821b04fa))) (q (q (w 0xd3407482a7069e 0xccc27d4067814e 0x39432a407589fe 0x140ab817701d3) (w 0xf9431a815785e6 0xc441f981e2846f 0x13fc27884fb06d2 0x8dc1538297052a)) (q (w 0x8d411c802705be 0x47422d84650446 0x49c31a8159077a 0x19c10d812506aa) (w 0x153c2784067814e 0x19c1f6812789fe 0x19e0538581052e 0x5661a780cb076d)))) (q (q (q (w 0x69c121812302ed 0xd341ba81588247 0xfb420a82d082b3 0xd34153815908ca) (w 0x55a0acc067014e 0x8e4013837507ca 0x116c10d8223046a 0x49422d846708ca)) (q (w 0x56431a8067014e 0x105414b812680cf 0x64a033c06707da 0x1ac1dd40a784c6) (w 0x29c13f80070576 0x107c1a28593024a 0xde41bd83e700ce 0x8ca035c59302aa))) (q (q (w 0x168c288834f0436 0x16410d861e814f 0x49620f85a30c6a 0x19c03580a7814e) (w 0x1ae2eb84da80cf 0x7aa093c0670b51 0x55601381490cc2 0x2540f6834b048d)) (q (w 0xdec0aa822b0532 0x694154415786f2 0x566013841d08ce 0x19c075837b06f2) (w 0xfb41684193824e 0x118c1a682a708ca 0x13c20d2c1930442 0x119c22f41a78af6))))) (q (q (q (q (w 0x116c20d802683c7 0x64c1a781e30196 0x69609381a508ce 0x64c2d4821903c5) (w 0xf541d1423380ce 0xaa422782df0646 0x13ec137838f075e 0x137423384f709e2)) (q (w 0x49c23381a90a8a 0x19c0c980330c6a 0x157a093c1a50466 0x31403f41938612) (w 0x9c11181e280ff 0x69603384f6818b 0x15da0d4c267004d 0xa1c1c280b700da))) (q (q (w 0x165c00a831107ee 0x13c427f826b04de 0x9c0bc81a506c2 0x562036c37b06f2) (w 0xdec1bc806d01d6 0x884232406d80ce 0x1b409380eb884e 0xb54217802682b3)) (q (w 0x56403681270432 0xa0418f81ca82f3 0x144415c80cf06ba 0x19e036812700ce) (w 0x1b40ac8081004d 0x692033c17900ce 0x19e03383ed034e 0x1b4033840f0afd)))) (q (q (q (w 0x5540054067824e 0xecc098406d8bfa 0x96c0c581128103 0x33e1308279075a) (w 0xf40dc844b00d5 0x62c14b84a90662 0x8f42c8808109a6 0xa640c5818703ea)) (q (w 0x92400580950a7e 0xf600d826501be 0xf415e863d00d9 0xde4033845d019e) (w 0x1f201ec22b06f6 0x1aa036c23d047e 0x7ac0c581870266 0x1b627a829700da))) (q (q (w 0x134036857303b5 0xa3c145828d0662 0x99416e801904d2 0x79c267806a80db) (w 0x1b412d81570016 0xdec1b0834b012a 0xf427a829707ca 0x37c033826508ba)) (q (w 0xcc2036c22b0036 0x139203ec0470676 0x141c0a881b9035a 0x2c03e81c700ca) (w 0x7d411e81490316 0xabc1e7815703e6 0x19c132806d06a2 0x8ac22e803d06f6))))))))) (q (q (q (q (q (q (q (q (w 0x19618b813e807b 0xf6115803d0c7a 0x13fc27b83ef0c19 0xde401e802680db) (w 0x4414f403d86f6 0x191c32a40818772 0x94412f84ab019f 0xbdc06fc651089e)) (q (w 0x49e26e82850227 0xa6c14e800f0771 0x49a099c5ab0263 0x4862db82690242) (w 0xafc157800b0266 0x49e166833b06c2 0x96414e800f0259 0xcec14b8127057a))) (q (q (w 0x96414d4127859a 0x424087800b0772 0x49c1178073022a 0xcec1988667059a) (w 0x1ce01e837900ce 0x2c09084f50225 0xafc2668351055e 0x13741b082850032)) (q (w 0x44e13c825a821f 0x444090c293074d 0x44c088c00b03d2 0x4b2093c6670662) (w 0x49c15e82590cea 0xa5c1bd837900ce 0xc9418780de827f 0x113c27d84ff00da)))) (q (q (q (w 0x43c09f806d89ea 0xf4033828509ba 0x42427a806a821f 0x43c11781cf0ca6) (w 0x1ce14b80730982 0x68c00585490321 0x19c039825d04c2 0xe02039c03d06f6)) (q (w 0x37c087c2c70586 0x137401880df8ca2 0xe9c1498330827f 0x194c08a848702d2) (w 0x526142813f045e 0xd420abc3d909d9 0x114c2f98081059a 0x55a0acc067039e))) (q (q (w 0x52427a80df089a 0xf41b08067050a 0x1cc0148007000a 0x2a614b80a881bf) (w 0x2a409f822f00c5 0xa406f825d0c96 0xd84033828500e6 0xecc2fd403d807a)) (q (w 0x1ce12c85aa80c7 0xdec1bc803d004d 0x13b40d7806c807b 0x1b403184e680db) (w 0x19c07b8297050a 0xdec1bc8027007a 0x2c30585b8807b 0x13dc1cf826904b6))))) (q (q (q (q (w 0x10ac27a829707da 0x63c22c81f30696 0x19c142806d007a 0x552031c03d0856) (w 0x994005806d0c7a 0xde4142806304c2 0xf4215806706f6 0x18c29f806c80c7)) (q (w 0x10ac0338459050a 0xde4013803d031e 0xf74013403d86f6 0x2c07485b880c7) (w 0x10b4318863d055e 0x24c2c182ff00c6 0xf41a6834f0a32 0x13dc0e181fe8153))) (q (q (w 0xc6c27a829700d6 0x2a41ae833b004a 0xbe409840df80ce 0xfc02840e98606) (w 0x12ac06781c1064a 0xc3c0ff824d04be 0x10cc2a981010616 0x13941f781510a2e)) (q (w 0x13ec27f84d109ee 0x24c2a1403f852e 0x10a40314051845a 0x3a406f842c80c7) (w 0x160c31a805100c6 0xf40548327065a 0x18c142803f00ce 0x2a42c1863500a2)))) (q (q (q (w 0x792067c067007a 0x19424c842d0286 0x33c11480f30c7a 0xcb42c1805100c6) (w 0x19c054863506ba 0xabc0054051807a 0x74043802680c7 0x1d2031c1e500c6)) (q (w 0x25c065846507da 0xd341a782a70032 0x4b2032c051007a 0x19415e83750766) (w 0xa5c1a680630012 0x19c01e834f0436 0x18c04882aa80c7 0xf41a7821b069a))) (q (q (w 0xd34153807480c7 0xd3c065846507da 0xecc08b4065807a 0xdd40028041075a) (w 0x9c04b80fb05f6 0x6c00b806503de 0xd34028821b00c6 0x6e033803d069e)) (q (w 0x1d41f68041007d 0x1fc01b83310676 0xa9c02882850036 0x19c01e834f069a) (w 0x13ec01883c28037 0x3c408380e30276 0x2c23283ed0cb6 0xf414b863502fa)))))) (q (q (q (q (q (w 0x6c1a4811300a2 0x197413d403780ce 0xdc04880270852 0xde033803d0436) (w 0x2c13c865d0535 0xdc1a982cd00ce 0xfe00d8327007a 0x10615e865d05ad)) (q (w 0x19c1ae803f0012 0xf401b8353059a 0x102004c01b064e 0xb341938009000e) (w 0xf4033803706a6 0x1b2004c01b06ba 0x240288067050a 0xf9400683a48013))) (q (q (w 0x242c282fb0a56 0x9740c8803d069a 0x26004832d0012 0x6e1bd83790352) (w 0x52c33781730c45 0xaec159800b003a 0x1f419881270096 0xaec08940378676)) (q (w 0xf1c1d984a8807b 0x199c1e883310316 0x121c08a8120807f 0xcac088803b0b5a) (w 0x5c09e866e8083 0x782026c04d0016 0x88412181970216 0x5040ba816f086a)))) (q (q (q (w 0xd406d801d0cfa 0x104198804d0092 0xdc01f834b0566 0xf400d837b06f2) (w 0x19c004841f0b26 0xaec1668132806b 0xde19d83310cce 0x12400e8221033d)) (q (w 0x4ac09484570016 0x1cc14e829b0102 0x199c15d82b3059a 0xdc1bd83790656) (w 0x109c033801b006a 0x40c22b403d8012 0xacc005801d01e2 0xfe26683510576))) (q (q (w 0x124c1f582bb0cd9 0xa7a00cc019002e 0xee400882cd00e6 0x64266803f06a2) (w 0x17d40fc84208033 0x6ec0b084ed0726 0x39c210403f8372 0x13fc13983930a46)) (q (w 0x13dc268803f0086 0x61c12181d109ba 0x8041e982bf031a 0x12440b2849307a2) (w 0xd842d6803b0696 0x36c0148009084e 0xfe08484528053 0xa62d6808b0051))))) (q (q (q (q (w 0x2040ac8291087d 0x16ac014822f007e 0xf400c8005000e 0xdc1bd8379084e) (w 0x19c004801b006a 0x661bd8379004e 0x242c984270689 0xa0c14d40198032)) (q (w 0xc6405380330037 0x2430185110676 0xa6033834d059a 0x3c40a283ed0cf1) (w 0x21c065801d08ca 0xa0c040800b004e 0xacc3018511014e 0x24075834d059a))) (q (q (w 0x19c00c834f0052 0xa404886688053 0x641a7800901d6 0xd607580088053) (w 0x2401bc42f05a5 0x10629d84f6807b 0x10e01182b905e5 0x134427281d700a5)) (q (w 0xc141f680408093 0xa6c13486350506 0xcc03380430636 0x4941ae8035007a) (w 0xa419380090032 0x119402c861e807b 0xc6c00d40418012 0xdc0198041084a)))) (q (q (q (w 0xd4193803d000e 0x4941ae863500ce 0x6600480190052 0x164c00582890a91) (w 0xdec1bc841f03d2 0xf4c1c984f68037 0x9c0a584270796 0x6c1bd83790016)) (q (w 0x6412e806704c2 0x16c0f4401b8012 0x107c28880d3076e 0x98400481250b46) (w 0x952014c06704ca 0x10bc02140358846 0x39429384f6806f 0x1dc11e824102ee))) (q (q (w 0xf433d8010807b 0x117c1f683c50542 0x324019814508ca 0x2c01a80d30186) (w 0xd341a7802705c2 0xcb4194832f01d6 0x2400d8029006e 0x64132826104ba)) (q (w 0x13a41cb401180ce 0xedc02d83ac8037 0xf1c1e540298a62 0x714272400d801a) (w 0x42c08a84d309ba 0x5bc0b5819701f2 0x36014800d07d6 0xb3c00d800f0739))))))) (q (q (q (q (q (q (w 0x16b412e84f7070e 0x6e19482650636 0x17401f83b90569 0xec027800d0036) (w 0xca419784930696 0xc6c0138267084e 0x994004837906f6 0x3600880670032)) (q (w 0x3ac28885ff069d 0x24008800d065a 0x361fc80098032 0x461bd8379004e) (w 0x31200cc57f0011 0x3400c80090836 0x2bc10040098022 0x914125863d02ea))) (q (q (w 0x8c406e811a801b 0x660da85c28023 0x117a00dc0d707fd 0x3e41d540298452) (w 0xd61f883328067 0xdfa01bc1a10545 0x4da01dc37d0012 0x460ef800f0022)) (q (w 0x1934118810701e9 0xf600781ab03be 0x5c4091833b0169 0x35c01e817302ce) (w 0x6ac3268231004e 0xf600781df0312 0x182201fc0d10075 0x84c0e7404187b6)))) (q (q (q (w 0x2840b184748087 0x1152026c1bb036e 0x1472028c451030a 0x184417e84eb0c7e) (w 0x14e20b84670afa 0x16620c8417004d 0x7c202dc217004d 0x2b400e405d829e)) (q (w 0x14da031c1ed03fa 0x26c031406583b2 0x184005406385b6 0xce134803280c3) (w 0x19e2128427004d 0x1412036c3210b89 0x1404c4073801e 0x1e0038098800b))) (q (q (w 0x2a03ac0950015 0x1140054047808e 0x1de047800a808b 0xf22005c0890015) (w 0xc4427f407d883e 0xdb42f2838280ff 0x87c0ec82448103 0x16640ec861c810f)) (q (w 0x3240034089821a 0x32400240078072 0x10543074007800e 0xddc2e8403988ce) (w 0x16602c84428117 0x165a023c04700f1 0x13ea03cc455017e 0x14d2047c4ff0a3e))))) (q (q (q (q (w 0x89401340918766 0x97a04ac1eb044e 0x66a04bc2750b8e 0x2c00e40998162) (w 0x214158801c8017 0x2160a7814700ee 0x1560e0805508d5 0xea04dc48b0a11)) (q (w 0x1422053c0250042 0x31c03d40a987f6 0xfe2de803f0076 0x1ee13283130549) (w 0x2b609a816d026d 0x2b40828277008d 0x1ec00e82f504c2 0x1ca00ec00f03ba))) (q (q (w 0xdc013404780be 0x7600781dd003a 0x121201bc48d0911 0xc257405f83be) (w 0x112c0d881b3072e 0x12e025805e8007 0x43c12f80550955 0x6a02ac39302f6)) (q (w 0x2ac003401b8446 0xae015838c80bf 0x842039c07703d9 0x10ca03bc0810b9a) (w 0x1ee17882e505c6 0x7aa014c4670051 0x35c023408180be 0x7619d804b003a)))) (q (q (q (w 0x2a023c21500b5 0x21401382ad049e 0x832005c14d028e 0x17c0f9404b835a) (w 0x1202fc09500b7 0xac25d40058156 0x3bc1ad81bb072a 0x80c2cc40138026)) (q (w 0x2160d984728057 0x16e070805b0b49 0xcd204ac00909e5 0x2c1e440ab8cae) (w 0x140f9400b8796 0x5c003400583d6 0x13da003c30702a6 0x20200bc4f50742))) (q (q (w 0x17a003c307000e 0x242f58633031e 0x8601080250452 0x17c0c780a70bc5) (w 0x7aa02fc0250452 0x73c010818b047a 0x462010c2290392 0x8411481cf00ca)) (q (w 0x178c1f680168043 0x3840f98005019a 0x73c07c80090042 0x43432d40058452) (w 0x17640028229039e 0xd842df4005800a 0x13c014800909e6 0x17c0024017800a)))))) (q (q (q (q (q (w 0x151c03540218012 0x84003805b0062 0x8a40048017052e 0x190c01d4005800a) (w 0x119c207858100a6 0x13dc00c84e4800f 0xc84003840f098e 0x1844276800909e6)) (q (w 0x101c2048036800f 0x261378209005a 0x22200bc4670a89 0xecc01e40198766) (w 0xa612680968043 0x13ca016c1d30095 0xaec27940378566 0x12e15c84f2807b))) (q (q (w 0x13ca029c09309e5 0xd7c279405b811a 0x1d603a84f280bf 0x13ca040c34f09e5) (w 0x1854005408986a2 0x23604c819c8017 0x73202bc05708dd 0x1d40404093821a)) (q (w 0x139400284ec8103 0x2660ea84da812f 0x22c05e82f10965 0x29e19085a100a2) (w 0x9418a80590021 0x222008c3b50356 0x1740598045007a 0x5cc09c402580b6)))) (q (q (q (w 0x11600783b50c0e 0x16622881930701 0x4601080230021 0x2a2010c1d309c9) (w 0x18f4039402387fa 0xf401b8047004e 0x176c30a83c90096 0x12e01e83c8808f)) (q (w 0x16c02585b500e9 0x17613081128097 0xcda039c08b0421 0xdc04440758182) (w 0x12c0298410806f 0x412980828097 0xf601e805c8003 0x166a029c1b10109))) (q (q (w 0x17607682c5021e 0x11c2015c02b08a9 0x153c21c818302b6 0x1142042c311035a) (w 0x12a044c36b0806 0x1e2025c05b07c6 0x77c022405b86ee 0x103402340458356)) (q (w 0x64022801080f3 0x8400c80988023 0x9b40c2840a8033 0xc8429485a10116) (w 0x28c05281bc808b 0x2241df80828147 0x184021408386ca 0xab415880f9004e))))) (q (q (q (q (w 0x57c1e48257023e 0xc3430a800b0bb6 0x1441f6808309f6 0x1684294844d0366) (w 0x274276804d06ca 0x136c1e982cb0146 0xdc41a0400b89d2 0x14a402880768087)) (q (w 0x6fc005809d06ca 0xb2c29282ea8017 0x1341b283d70592 0x13940d6820f013a) (w 0x2e005839b09d2 0x1204252861903f5 0x9a42f040618142 0x57407c840d075a))) (q (q (w 0x10a041c4db09fe 0x182021c2c70582 0x14f402184db0106 0x112422580310ac2) (w 0x136c274806b0732 0x112005c5030016 0x4053404380da 0x1784021852d0003)) (q (w 0x132429483650642 0xb40d6839b06ca 0x13fc00584a309ca 0xc026400b8a06) (w 0x13ec1cb83d700de 0x13b41e980470062 0x12ac25880bc8087 0x1ac02e84490716)))) (q (q (q (w 0x13a426d839b0086 0x1ca021c45107da 0x100c026844d035a 0xf4c02384fb07ae) (w 0x102a022c3ed09da 0x11241c4808b0a5a 0x14422a804500d6 0xe6c274865708a2)) (q (w 0x11b2026c09d0016 0xb2c2028385013e 0x16407784fb0612 0xf4c02280790886) (w 0x11441f6852f09da 0x1240198594808b 0x142a019c4e509a2 0x113c04480e7064a))) (q (q (w 0x12601884fb072a 0x18f402f80d90049 0x12403c83e107c6 0xcc00884f101aa) (w 0xb422883ed008a 0x195c26484ed041e 0x13940d681ab0762 0x2c02684ff0946)) (q (w 0x15c108400b8a06 0x1d402885ed0046 0xdc42d085290906 0x461b880d50642) (w 0xd9419080010bc1 0xe6c14280018a52 0x8c00884f08047 0x129c0004011813a)))))))) (q (q (q (q (q (w 0xe6c142809109ca 0xac04284e48003 0xd5c2f281c10082 0x13c42b2854106b2) (w 0xff4008811d0002 0x16841b9836507da 0x30404d40018016 0xce40bf82e901fa)) (q (w 0x194404780350ab6 0x10a008c43109f6 0x4142809d06ce 0x10424f835a8047) (w 0x179423f81c1097a 0xd9c00a80710a82 0x13c403f81990bbe 0x421884db0046))) (q (q (w 0xfc04040238016 0x3c0ef82b700c6 0xcc10380470676 0x114410183ed0122) (w 0xecc01e86570a5e 0x10e4009808c801f 0x1224250804100a6 0x3542f2801f0382)) (q (w 0x54038854100a2 0x13c403f85df06ce 0x44011811d001e 0x140c000800b0862) (w 0x2e01c84ec8003 0x2c04a832107b1 0x6b404b400b89fe 0x2a007c44f07b2)))) (q (q (q (w 0x427f80070062 0x3e190800e8017 0x11aa008c0950062 0xbc020838d05da) (w 0x120c1a0834306b2 0x4e19083630bc2 0x2541e9807d054e 0x136c23d84fb09d2)) (q (w 0xe9414283bc803f 0x1ec08782690052 0x10c41cd83630bc2 0x7c03582c50892) (w 0x136c23d84fb083e 0x7e0058001012a 0x2ec0d6810d09c9 0x17841c88269089e))) (q (q (w 0xa9c04a80130642 0x212009c3d300fa 0x13c427281f7002a 0x9a405d8479021a) (w 0x47404a83630bc2 0x7c0088013083e 0xf7a000c00b0002 0x122426180530c6e)) (q (w 0x22c2e0400b88ee 0x120c0d985030156 0x2a008c387089e 0x39c29183970592) (w 0xc0410582e708de 0x95a005c181070e 0x6fc03b8355006e 0x3fc17785388027))))) (q (q (q (q (w 0x12c00984e5041e 0xc8c192800b09da 0x14bc27d80110642 0xe1c1808431040a) (w 0x427b85030302 0x65432b84508017 0x427b800b0a06 0x1c1c3800e8017)) (q (w 0x13a2007c00b012a 0x13b4272800300ca 0x1540d781ad07b6 0x13c138844f0906) (w 0x17c4190836f06c6 0x2c04a85e90bc2 0x13dc00784ff070e 0x12dc2d740038002))) (q (q (w 0x3e2b584da8017 0x22008c3b50039 0x195c27b84f100b6 0x2628181d7037e) (w 0x84004801109a1 0x26001809903ae 0x5c00d812f0075 0x3426881ab08ce)) (q (w 0x2640d580870c9e 0x1c00281d103ae 0xc010821f08ce 0x128c04c40078012) (w 0x1e00380030042 0x2600383cd0a05 0x13b40d783210b85 0x2c232400d89ee)))) (q (q (q (w 0x87413b8067004e 0x34002833f03b6 0x2404a821f0c26 0xa002c1df000e) (w 0xa002c0050042 0xa002c0050132 0x1600284d103ae 0xa004c0210001)) (q (w 0x15da001c0050032 0x5429785410172 0x140c2ef86050cae 0xc278807f00d2) (w 0x3a005c00709fe 0x126c0ed84ed0126 0x7dc00a804f016e 0x87c1b185e90a82))) (w 0xc278800b012a 0x1400384ff00d2 0x13440eb80008007 0x1400480050006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2284685 : (runProg 5 (evenMask 217) (s2284685,get4 s2284685 0) p2284685).2 = 0 := by rfl
set_option maxRecDepth 65536 in
private def yy_s2438425 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15435874309) (lf 286725) (lf 286725)) (lf 0x5b82bc1520a7) (lf 13356277955) (lf 0x7c83a41920a9)) (node (node (lf 647215) (lf 16644186232) (lf 647215) (lf 647215)) (lf 11611234469) (lf 0x7583341960c3) (lf 0x7883bc1d60cf)) (node (node (lf 0xb604c025c124086) (lf 0x7f03200fc048) (lf 0xb604c025c124086) (lf 0xb604c025c124086)) (lf 12148056213) (lf 0xf00688338198090) (lf 69826371108926)) (node (lf 6375612447) (lf 4094124061) (lf 6510338079) (lf 3178801))) (node (node (node (lf 1089541) (lf 11275395112) (lf 1089541) (lf 1089541)) (lf 0x380148098048008) (lf 1630279) (lf 0x7783ac1960ab)) (node (node (lf 663569) (lf 0x5b02a006c028) (lf 663569) (lf 663569)) (lf 4228243495) (lf 7315628109) (lf 0x1e00ef075039819c0ae)) (node (node (lf 88520954912905) (lf 16107044960) (lf 88520954912905) (lf 88520954912905)) (lf 0x5f02dc14c096) (lf 6376022039) (lf 3187075)) (node (lf 14966841503) (lf 69823216705583) (lf 0x7f037c19c09e) (lf 3227973))) (node (node (node (lf 1368199) (lf 15436144742) (lf 1368199) (lf 1368199)) (lf 0x1d00b00548298148088) (lf 1646665) (lf 7584194637)) (node (node (lf 10403094675) (lf 12080382004) (lf 10403094675) (lf 10403094675)) (lf 62125695672361) (lf 5302214727) (lf 0x2000f107703b01d00d0)) (node (lf 0x6d8274136093) (lf 0x5c82dc16a099) (lf 51133398278171) (lf 3326221)) (node (lf 11476983971) (lf 0x5f82ec16e09f) (lf 7181459523) (lf 3285391))) (node (node (node (lf 0x21804c0160070020004) (lf 12483436602) (lf 0x21804c0160070020004) (lf 0x21804c0160070020004)) (lf 0x7582ec1560a3) (lf 0x7483641920c5) (lf 62129856897103)) (node (node (lf 0x1a80b404e0254124084) (lf 0x6402e809003a) (lf 0x1a80b404e0254124084) (lf 0x1a80b404e0254124084)) (lf 3959857203) (lf 0x1dc0de068033c1940c6) (lf 17249018073)) (node (lf 6241361941) (lf 0x3e01e00ec06402a) (lf 53332555817037) (lf 3277083)) (node (lf 0xb405602a014a084) (lf 17248526513) (lf 0x77839c18e0a7) (lf 11274616837)))) (node (node (node (node (lf 548899) (lf 16107044869) (lf 548899) (lf 548899)) (lf 0x7382bc14e0a3) (lf 1613893) (lf 0xf807483981900a8)) (node (node (lf 1695889) (lf 98966247473176) (lf 1695889) (lf 1695889)) (lf 12685025453) (lf 0x75836c19e0cb) (lf 0x7883bc1ce0af)) (node (node (lf 0xc805c02a009) (lf 15705210986) (lf 0xc805c02a009) (lf 0xc805c02a009)) (lf 34638307680279) (lf 680003) (lf 0x8003fc1dc0de)) (node (lf 4228112407) (lf 12685107381) (lf 8523604059) (lf 3178809))) (node (node (node (lf 565253) (lf 12214919222) (lf 565253) (lf 565253)) (lf 0x5c82a414e0a5) (lf 6912811079) (lf 0x7603ac1940aa)) (node (node (lf 1712273) (lf 0x6d02a00b4028) (lf 1712273) (lf 1712273)) (lf 11879702695) (lf 15906480331) (lf 62129856946225)) (node (node (lf 0x1b00b8050026412c094) (lf 0x7803980e0066) (lf 0x1b00b8050026412c094) (lf 0x1b00b8050026412c094)) (lf 66524279136309) (lf 6308904982) (lf 3260675)) (node (lf 0x24002100f0070030010) (lf 0x27c03f01d00d805c01e) (lf 53332622934096) (lf 3342663))) (node (node (node (lf 0x420050018008002400c004) (lf 16107233392) (lf 0x420050018008002400c004) (lf 0x420050018008002400c004)) (lf 1400875) (lf 43985364631620) (lf 0x7883b41d60cd)) (node (node (lf 29138736029715) (lf 0x7c02d00f0034) (lf 29138736029715) (lf 29138736029715)) (lf 97318524526761) (lf 7449731143) (lf 0x2000f107703a01a00b0)) (node (lf 0x6d82ec13e09b) (lf 0x5c82dc152099) (lf 0x5c02d814809401a) (lf 3260687)) (node (lf 2751766563) (lf 0x7f82fc16e0af) (lf 7248560164) (lf 3187075))) (node (node (node (lf 1286277) (lf 1736849) (lf 1286277) (lf 1286277)) (lf 0xea05d02b01560a2) (lf 0x1d00d00648318188088) (lf 69826438324327)) (node (node (lf 30238650343447) (lf 0x7302e80cc03a) (lf 30238650343447) (lf 30238650343447)) (lf 3691405347) (lf 53331750395977) (lf 7315628093)) (node (lf 12684861595) (lf 0x5f82f417609b) (lf 6510321741) (lf 3277089)) (node (lf 30239724216359) (lf 0xbe05e02e01600a0) (lf 0x74039c18c0a6) (lf 12214255621)))) (node (node (node (node (lf 1597573) (lf 17046683653) (lf 1597573) (lf 1597573)) (lf 0x1cc0ae054029c144086) (lf 0x66832418a0c3) (lf 61030211084331)) (node (node (lf 1433759) (lf 0x6d02600b4018) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 1679437) (lf 0x7783ac1ce0cf)) (node (node (lf 0x38010006402c014) (lf 14630518874) (lf 0x38010006402c014) (lf 0x38010006402c014)) (lf 0x3801b80c804c016) (lf 14832836821) (lf 0x10007f83b81bc0be)) (node (lf 10805829783) (lf 0x5e82ec16a09d) (lf 8523604047) (lf 3277117))) (node (node (node (lf 1613957) (lf 13422878792) (lf 1613957) (lf 1613957)) (lf 0x7482e41520a7) (lf 0x67832418e0c3) (lf 7584194667)) (node (node (lf 5570207763) (lf 0x7802a00e0028) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 14832738501) (lf 62129789599792)) (node (node (lf 1269787) (lf 0x7c03a80f006a) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 0x7c8364192099) (lf 3178761)) (node (lf 0xa104f0270130090) (lf 12819325087) (lf 53332488618016) (lf 3178833))) (node (node (node (lf 0x150098048022410c084) (lf 17046757502) (lf 0x150098048022410c084) (lf 0x150098048022410c084)) (lf 0x5d82bc15a0ab) (lf 0x6c832418e0c5) (lf 0x7683a81980ac)) (node (node (lf 99516071190675) (lf 14228570166) (lf 99516071190675) (lf 99516071190675)) (lf 0x7882c415e0a9) (lf 14966989007) (lf 679987)) (node (lf 0xda05d027813809b) (lf 0x5c82d4152099) (lf 0x6e836c19609b) (lf 3195157)) (node (lf 3557138469) (lf 17248542909) (lf 1892455) (lf 1089543))) (node (node (node (lf 1679517) (lf 1187936) (lf 1679517) (lf 1679517)) (lf 7315234859) (lf 1663051) (lf 69826438324271)) (node (node (lf 3691175955) (lf 0x7f02e80fc03a) (lf 3691175955) (lf 3691175955)) (lf 33538930286629) (lf 0x5400c00510270130090010) (lf 7248511036)) (node (lf 14832378013) (lf 0x5f02f017609a) (lf 0x6e836c1aa09d) (lf 3162407)) (node (lf 56628540137507) (lf 0x10005f02e01600a0) (lf 0x7883a41ce0c9) (lf 13422362629)))) (node (node (node (node (lf 1335443) (lf 1105937) (lf 1335443) (lf 1335443)) (lf 26940786663433) (lf 0xcc0640314184084) (lf 0x6e03601ac09402a)) (node (node (lf 1187857) (lf 0x7802600e0018) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 6241787981) (lf 0x7f83bc1ce0cf)) (node (node (lf 88520954929301) (lf 0x7c03680f005a) (lf 88520954929301) (lf 88520954929301)) (lf 0x5f02e016e0a6) (lf 0x6e835418a095) (lf 17249067249)) (node (lf 12819095707) (lf 1564735) (lf 0x7f037c1b40ce) (lf 3309887))) (node (node (node (lf 319495) (lf 14630838362) (lf 319495) (lf 319495)) (lf 0x7482c4152089) (lf 0xce064031c184086) (lf 7315742765)) (node (node (lf 3422773267) (lf 0x5d02d0074034) (lf 3422773267) (lf 3422773267)) (lf 16040583343) (lf 1695823) (lf 0x7883b41d20b1)) (node (node (lf 0x23405a00f0070036012) (lf 0x7f03e00fc078) (lf 0x23405a00f0070036012) (lf 0x23405a00f0070036012)) (lf 0x27003901b00d0050018) (lf 0x7c0364190098) (lf 3195149)) (node (lf 2886000675) (lf 17114325175) (lf 811043) (lf 3277149))) (node (node (node (lf 237573) (lf 12080021521) (lf 237573) (lf 237573)) (lf 0x7582ec15a0ab) (lf 0x7483441920c7) (lf 69826572574827)) (node (node (lf 0x6a8274132095) (lf 0x7502d80d4036) (lf 0x6a8274132095) (lf 0x6a8274132095)) (lf 16174686381) (lf 16040714443) (lf 1745077)) (node (lf 2214830101) (lf 0x1f00b905b02d0150098) (lf 0xde06e036c19409a) (lf 3227927)) (node (lf 99517413531813) (lf 17248542897) (lf 56631426072614) (lf 1089553))) (node (node (node (lf 253959) (lf 15704662122) (lf 253959) (lf 253959)) (lf 4094009381) (lf 0x6783341960c3) (lf 0x5b80fc07003781a809c02e)) (node (node (lf 0x5b826412e093) (lf 0x7303200cc048) (lf 0x5b826412e093) (lf 0x5b826412e093)) (lf 0x3801a80c8048014) (lf 0x78834419e0cd) (lf 69826438225983)) (node (lf 0x1b80bc0500274134094) (lf 1548349) (lf 69825498701915) (lf 3162411)) (node (lf 0x4980cc036017009c044006) (lf 5570601027) (lf 0x74839c1920a9) (lf 14630469637))))) (node (node (node (node (node (lf 155655) (lf 15436128358) (lf 155655) (lf 155655)) (lf 0x7382bc1520a7) (lf 13624713411) (lf 0xf807803a41cc0c8)) (node (node (lf 0x21c04e0170078020006) (lf 17046683665) (lf 0x21c04e0170078020006) (lf 0x21c04e0170078020006)) (lf 12684992683) (lf 0x75836c19a0cb) (lf 0x7883bc1d60af)) (node (node (lf 0xb604f026012e086) (lf 14631469146) (lf 0xb604f026012e086) (lf 0xb604f026012e086)) (lf 0xbc05c02d4148094) (lf 0xf00688338190090) (lf 0x8083fc1de0df)) (node (lf 2080595991) (lf 4094074925) (lf 69825498701903) (lf 3211569))) (node (node (node (lf 73733) (lf 12080021511) (lf 73733) (lf 73733)) (lf 0x3801800a404c008) (lf 4899528771) (lf 0x7703b01d60ca)) (node (node (lf 1187977) (lf 0x5d02a0074028) (lf 1187977) (lf 1187977)) (lf 7449468967) (lf 14027432139) (lf 0x1fc0f007783a819c0ae)) (node (node (lf 0x6c8284132095) (lf 16643981408) (lf 0x6c8284132095) (lf 0x6c8284132095)) (lf 1515577) (lf 5570617367) (lf 3195139)) (node (lf 0x1bc0be050027c134096) (lf 69823216705567) (lf 53332690051153) (lf 3342661))) (node (node (node (lf 1630343) (lf 15704342535) (lf 1630343) (lf 1630343)) (lf 0x1d00b80548298148088) (lf 40136939708425) (lf 7584194605)) (node (node (lf 10403111059) (lf 0x7302d00cc034) (lf 10403111059) (lf 10403111059)) (lf 0x26003101700b0050010) (lf 6375989323) (lf 0x2000f107703b01d00b0)) (node (lf 0x6d82ec13a09b) (lf 12416639145) (lf 0x5e02e016c0a404a) (lf 3162383)) (node (lf 93469629776035) (lf 0x7f82fc1760b7) (lf 7315677253) (lf 3309935))) (node (node (node (lf 1286289) (lf 13422362641) (lf 1286289) (lf 1286289)) (lf 0xba05702b01560a2) (lf 0x74832418a089) (lf 62129856897071)) (node (node (lf 1237015) (lf 14228602938) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 1712209) (lf 16712016057)) (node (lf 6241624093) (lf 0x3e01e00ec06401a) (lf 6510321755) (lf 3178785)) (node (lf 1368103) (lf 17248526497) (lf 0x7703a01ce0c6) (lf 11275378728)))) (node (node (node (node (lf 0x204042011004800c004) (lf 16107217008) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 0x7382dc14e0a3) (lf 4899512387) (lf 0xf807803a41900a8)) (node (node (lf 1302663) (lf 0x5b026006c018) (lf 1302663) (lf 1302663)) (lf 15906250925) (lf 0x75836c1960c3) (lf 0x7f83c41de0cf)) (node (node (lf 31337759301653) (lf 16107864176) (lf 31337759301653) (lf 31337759301653)) (lf 34638307581975) (lf 679955) (lf 0x8003fc1dc0be)) (node (lf 6375596055) (lf 12685107373) (lf 6376087583) (lf 3211577))) (node (node (node (lf 1122437) (lf 12482723847) (lf 1122437) (lf 1122437)) (lf 92919941079177) (lf 6912794691) (lf 0x7703ac1940aa)) (node (node (lf 1204243) (lf 11275075624) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 14027432133) (lf 62129856716849)) (node (node (lf 0x1b00b804c8258128088) (lf 0x7c03980f0066) (lf 0x1b00b804c8258128088) (lf 0x1b00b804c8258128088)) (lf 31339772715033) (lf 5503500310) (lf 3293443)) (node (lf 0x2400600108078038010) (lf 0x27c07e01f80e805c01e) (lf 53332622934048) (lf 3162443))) (node (node (node (lf 0x420090018008002400c004) (lf 16643981319) (lf 0x420090018008002400c004) (lf 0x420090018008002400c004)) (lf 0x25403a01700b0056022) (lf 40136872591368) (lf 0x7883b41d60ad)) (node (node (lf 29139004497941) (lf 0x7f02d00fc034) (lf 29139004497941) (lf 29139004497941)) (lf 11879702701) (lf 7449862223) (lf 0x2000f107603a01a00b0)) (node (lf 0x6d82ec136093) (lf 12416622761) (lf 0x5e02d814809401a) (lf 3293455)) (node (lf 3557072931) (lf 0x7f82fc16e09f) (lf 6577225764) (lf 3219847))) (node (node (node (lf 1417349) (lf 14630469649) (lf 1417349) (lf 1417349)) (lf 0xea05d02b81560a2) (lf 0x1d00d80648318188088) (lf 61030076833871)) (node (node (lf 2080579607) (lf 0x7502e80d403a) (lf 2080579607) (lf 2080579607)) (lf 3959840787) (lf 62127843418185) (lf 884828)) (node (lf 14832345243) (lf 0x5e82ec15609b) (lf 6510321693) (lf 3293473)) (node (lf 56628003282983) (lf 0x10005f02f01700b0) (lf 0xee074039c18c0a6) (lf 12214902838)))) (node (node (node (node (lf 1204359) (lf 17046741118) (lf 1204359) (lf 1204359)) (lf 0x1cc0b6057029c144086) (lf 0x6a832418a0c3) (lf 59930565173323)) (node (node (lf 1695903) (lf 10201333784) (lf 1695903) (lf 1695903)) (lf 0x1d80bc05802b41540a4) (lf 5167996997) (lf 0x7783ac1ce0af)) (node (node (lf 0x3800c8058028008) (lf 0x7303680cc05a) (lf 0x3800c8058028008) (lf 0x3800c8058028008)) (lf 0x3e01c00dc04c016) (lf 14564368581) (lf 0x7f83b81bc0be)) (node (lf 12819112095) (lf 12685058221) (lf 8523603999) (lf 3162431))) (node (node (node (lf 1105927) (lf 1736711) (lf 1105927) (lf 1105927)) (lf 0x7482a414e089) (lf 0x73832418e0c3) (lf 893035)) (node (node (lf 1812127763) (lf 0x7c02a00f0028) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 15906480325) (lf 62129655382064)) (node (node (lf 50031738724379) (lf 0x7f03a80fc06a) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119913) (lf 0x7c03641a80c8) (lf 3211529)) (node (lf 1335331) (lf 17114325179) (lf 843875) (lf 3211601))) (node (node (node (lf 0x190098048022410c084) (lf 10201735192) (lf 0x190098048022410c084) (lf 0x190098048022410c084)) (lf 0x7582bc15a0ab) (lf 0x74832418e0c5) (lf 0x7803b41980ac)) (node (node (lf 0x6a826412a093) (lf 0x6d02d80b4036) (lf 0x6a826412a093) (lf 0x6a826412a093)) (lf 16174686383) (lf 16040730831) (lf 6577340466)) (node (lf 1286173) (lf 12416524441) (lf 0x6f836c19609b) (lf 3227925)) (node (lf 0x49006802c0140094044004) (lf 12819308721) (lf 61029808136231) (lf 1106053))) (node (node (node (lf 1679533) (lf 15435874321) (lf 1679533) (lf 1679533)) (lf 3288703013) (lf 58829979623499) (lf 69826438291535)) (node (node (lf 3691241495) (lf 14228717640) (lf 3691241495) (lf 3691241495)) (lf 33538661720085) (lf 0x5400e00510270130090010) (lf 7248511036)) (node (lf 12684861589) (lf 0xbe05e02ec15409a) (lf 0x6e835019809c) (lf 3211559)) (node (lf 56628540203047) (lf 0x10005e02e01600a0) (lf 0x7883a41ce0a9) (lf 13422862408)))) (node (node (node (node (lf 1597587) (lf 1187975) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 0xd40640314184084) (lf 0x6c035818809402a)) (node (node (lf 139273) (lf 0x7c02600f0018) (lf 139273) (lf 139273)) (lf 7449485359) (lf 7315529805) (lf 0x7f83bc1ce0af)) (node (node (lf 0x5c826412e095) (lf 0x7f03680fc05a) (lf 0x5c826412e095) (lf 0x5c826412e095)) (lf 0x5f02e016e096) (lf 14295802005) (lf 17249018097)) (node (lf 14966579355) (lf 34638576148527) (lf 0x6f836819c09e) (lf 3350935))) (node (node (node (lf 581639) (lf 786439) (lf 581639) (lf 581639)) (lf 0x7482e4152089) (lf 0xe6064031c184086) (lf 925805)) (node (node (lf 5570256915) (lf 0x6402d0090034) (lf 5570256915) (lf 5570256915)) (lf 0x1dc0be05802bc1540a6) (lf 5436465227) (lf 0x8083c41da0b1)) (node (lf 0x5d827c13a09b) (lf 0x27007801c80d8050018) (lf 1794139) (lf 3244301)) (node (lf 0xc40320150098048023) (lf 17114325167) (lf 7181492323) (lf 3318163))) (node (node (node (lf 368669) (lf 12080783412) (lf 368669) (lf 368669)) (lf 0x5d82bc1560a3) (lf 0x68832418e089) (lf 62129856929871)) (node (node (lf 0x6a82d4132095) (lf 0x7802d80e0036) (lf 0x6a82d4132095) (lf 0x6a82d4132095)) (lf 16174686377) (lf 14966972615) (lf 16644735156)) (node (lf 4093911069) (lf 1531963) (lf 0x6e036c19409a) (lf 3277079)) (node (lf 0xac0540294144084) (lf 17248542881) (lf 60480052314150) (lf 1187973))) (node (node (node (lf 647175) (lf 16107044881) (lf 647175) (lf 647175)) (lf 7315234853) (lf 0x6d833c19a0cb) (lf 0x5b80fc06f035019809c02e)) (node (node (lf 0x5b827c132097) (lf 0x7503200d4048) (lf 0x5b827c132097) (lf 0x5b827c132097)) (lf 0x3c01a80c8048014) (lf 0x78834419e0c9) (lf 8523726942)) (node (lf 1302559) (lf 33539064504349) (lf 53332690034719) (lf 3195179)) (node (lf 96218610196643) (lf 5033746499) (lf 0x7c83c41d20c9) (lf 14630821978))))) (node (node (node (node (node (lf 286727) (lf 15704342533) (lf 286727) (lf 286727)) (lf 0x7382dc1520a7) (lf 13624729795) (lf 0xf807803a41cc0a8)) (node (node (lf 1302673) (lf 17046839422) (lf 1302673) (lf 1302673)) (lf 15906218155) (lf 0x6d833c1960c3) (lf 0x7f83c41de0e7)) (node (node (lf 0xb604f025c124086) (lf 1736800) (lf 0xb604f025c124086) (lf 0xb604f025c124086)) (lf 1499191) (lf 0xf00688330190090) (lf 0x8083fc1de0bf)) (node (lf 4228112411) (lf 4094074909) (lf 69825498701855) (lf 3309873))) (node (node (node (lf 172037) (lf 12080701492) (lf 172037) (lf 172037)) (lf 0x3801800a4048008) (lf 5302198343) (lf 0x7703b01d60aa)) (node (node (lf 1319057) (lf 0x6402a0090028) (lf 1319057) (lf 1319057)) (lf 7449600047) (lf 13758980293) (lf 0x1fc0f0077839819c0ae)) (node (node (lf 0x1700a004c8258128088) (lf 17046683744) (lf 0x1700a004c8258128088) (lf 0x1700a004c8258128088)) (lf 31339772813353) (lf 6375923735) (lf 3219847)) (node (lf 1318945) (lf 69823216672815) (lf 53332689952801) (lf 3162439))) (node (node (node (lf 1122313) (lf 15704580202) (lf 1122313) (lf 1122313)) (lf 0x1d00b805802a414c088) (lf 44535120453641) (lf 893005)) (node (node (lf 84672462880915) (lf 0x7502d00d4034) (lf 84672462880915) (lf 84672462880915)) (lf 0x26007001880b8058010) (lf 7449731147) (lf 0x1e20ee07603a01a00b0)) (node (lf 0x5d827c136093) (lf 12416639129) (lf 0x5e02e016c0a401a) (lf 3211535)) (node (lf 1351717) (lf 0x7f82fc1760af) (lf 7315677221) (lf 3342703))) (node (node (node (lf 1417361) (lf 13422960712) (lf 1417361) (lf 1417361)) (lf 0xea05702b01560a2) (lf 0x1d00d8068032418c0c4) (lf 69826572574799)) (node (node (lf 30238247673875) (lf 0x6d02e80b403a) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 53331750412361) (lf 0x8083e41d20b9)) (node (lf 10805813403) (lf 0x3c01d80c805401a) (lf 6241869901) (lf 3211553)) (node (lf 30239321546787) (lf 17248493745) (lf 0x7703a01ce0a6) (lf 12080021509)))) (node (node (node (node (lf 1204357) (lf 16643981317) (lf 1204357) (lf 1204357)) (lf 0x7382dc15e0a7) (lf 5167980613) (lf 1925227)) (node (node (lf 1433735) (lf 0x5d0260074018) (lf 1433735) (lf 1433735)) (lf 12684992677) (lf 0xda06703301960c2) (lf 0x7f83c41de0af)) (node (node (lf 18143619768329) (lf 16644735096) (lf 18143619768329) (lf 18143619768329)) (lf 0x3e01c00dc064026) (lf 6107586627) (lf 0x8003fc1bc0be)) (node (lf 6375858207) (lf 12685107357) (lf 69825364451407) (lf 3309881))) (node (node (node (lf 1220741) (lf 12483354682) (lf 1220741) (lf 1220741)) (lf 0x7482a414e0a5) (lf 6912860231) (lf 1941613)) (node (node (lf 1543675923) (lf 0x7302a00cc028) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 14832771277) (lf 62129789829200)) (node (node (lf 0x1b00b8050026412c088) (lf 0x7f03980fc066) (lf 0x1b00b8050026412c088) (lf 0x1b00b8050026412c088)) (lf 66524279136297) (lf 6308806678) (lf 3326211)) (node (lf 10805829785) (lf 12819325111) (lf 0x6102f01700a0020) (lf 3195211))) (node (node (node (lf 0x420090028008002400c004) (lf 16644104312) (lf 0x420090028008002400c004) (lf 0x420090028008002400c004)) (lf 0x25406a01700b0056022) (lf 43985364631560) (lf 0x7803b41d40cc)) (node (node (lf 0x22801c00c0054024004) (lf 0x5d02d8074036) (lf 0x22801c00c0054024004) (lf 0x22801c00c0054024004)) (lf 0x7882c415e0ad) (lf 14027448523) (lf 811091)) (node (lf 0xba04f0270136092) (lf 12416622745) (lf 0x6f83741b60cb) (lf 3326223)) (node (lf 3020234789) (lf 0x1fc0bf05d02d815c09e) (lf 59380205125668) (lf 57349))) (node (node (node (lf 1679493) (lf 14630920282) (lf 1679493) (lf 1679493)) (lf 1417261) (lf 0x1d00d8068032418c088) (lf 61030076833839)) (node (node (lf 3691192343) (lf 0x7802e80e003a) (lf 3691192343) (lf 3691192343)) (lf 1482805) (lf 62128917192781) (lf 884796)) (node (lf 10805813397) (lf 0x5f82ec15609b) (lf 0x2b806002e816809801c) (lf 3195173)) (node (lf 56628540153895) (lf 0x10005f02f01700a0) (lf 0x77039c18c0a6) (lf 12482723845)))) (node (node (node (node (lf 1335431) (lf 139271) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 0x6a833418a0c3) (lf 0x6e03601ac0c404a)) (node (node (lf 1695919) (lf 0x7302600cc018) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 6241755211) (lf 0x7f83bc1d60cf)) (node (node (lf 0x38010006402c008) (lf 0x7503680d405a) (lf 0x38010006402c008) (lf 0x38010006402c008)) (lf 0x3e01b80c804c016) (lf 14564368533) (lf 0x8083fc1f20f1)) (node (lf 14966595743) (lf 12685058205) (lf 0x7f837c1b60cf) (lf 3211583))) (node (node (node (lf 73735) (lf 1736839) (lf 73735) (lf 73735)) (lf 0x7482a414a089) (lf 0x73833c1920c7) (lf 7315742765)) (node (node (lf 3422740499) (lf 0x7f02a00fc028) (lf 3422740499) (lf 3422740499)) (lf 12819226791) (lf 15906611405) (lf 0x8083c41de0e9)) (node (node (lf 50031738740763) (lf 0x7c03c00f0070) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119897) (lf 0x6c8350190098) (lf 3227913)) (node (lf 2617548835) (lf 12819292335) (lf 876643) (lf 3342673))) (node (node (node (lf 0x1900a8048022410c084) (lf 11274616849) (lf 0x1900a8048022410c084) (lf 0x1900a8048022410c084)) (lf 0x5d82b41560a3) (lf 0x64831c18a089) (lf 1957999)) (node (node (lf 0x6a827412a093) (lf 12214599734) (lf 0x6a827412a093) (lf 0x6a827412a093)) (lf 11879686313) (lf 13893198023) (lf 2040021)) (node (lf 4093878299) (lf 16711622825) (lf 0x6f03701b60ca) (lf 3277077)) (node (lf 95119098552483) (lf 17248542905) (lf 60480052543558) (lf 139269))) (node (node (node (lf 0xcc0560270120084) (lf 15436226662) (lf 0xcc0560270120084) (lf 0xcc0560270120084)) (lf 4094042157) (lf 0x29405a0270130096042) (lf 69826438291503)) (node (node (lf 0x45806c01e00c005c024006) (lf 0x6d03200b4048) (lf 0x45806c01e00c005c024006) (lf 0x45806c01e00c005c024006)) (lf 0x3c01c00d4064024) (lf 0x5400e00600288138098010) (lf 7248511036)) (node (lf 14832345237) (lf 0x5e02ec15409a) (lf 1826911) (lf 3227943)) (node (lf 0x49806c02e014009c044006) (lf 4765294659) (lf 0x7c83a41ce0c9) (lf 1736709)))) (node (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (lf 0x700300148098048008) (lf 0xd40660314184084) (lf 0x7783b41d60cb)) (node (node (lf 270353) (lf 0x7f02600fc018) (lf 270353) (lf 270353)) (lf 4228243499) (lf 6241755205) (lf 0x1fc0f007783a81cc0ce)) (node (node (lf 0x6c826412e095) (lf 15435874400) (lf 0x6c826412e095) (lf 0x6c826412e095)) (lf 0x5c02dc14c096) (lf 0xdc06c0354188094) (lf 0x8083f81f00f0)) (node (lf 12819095703) (lf 34638576148511) (lf 0x7f037c1b409e) (lf 3178821))) (node (node (node (lf 1122439) (lf 1106016) (lf 1122439) (lf 1122439)) (lf 0x1700b00548298148088) (lf 0xe6067032018e086) (lf 7584194637)) (node (node (lf 0xa403200d0058028013) (lf 14228553780) (lf 0xa403200d0058028013) (lf 0xa403200d0058028013)) (lf 1450033) (lf 6376005711) (lf 0x8083c41d20d1)) (node (lf 0x6d827c13a09b) (lf 12416639157) (lf 52233044189267) (lf 3260685)) (node (lf 11208532131) (lf 17114325151) (lf 6913024067) (lf 3162479))) (node (node (node (lf 630813) (lf 12215001142) (lf 630813) (lf 630813)) (lf 0x7582bc1560a3) (lf 0x7483641920c7) (lf 62129856929839)) (node (node (lf 0x16809c04c0254124084) (lf 0x7c02d80f0036) (lf 0x16809c04c0254124084) (lf 0x16809c04c0254124084)) (lf 0x1e00b105702b0150090) (lf 16040714439) (lf 2039929)) (node (lf 6241394717) (lf 34638710399019) (lf 0x6f036c19409a) (lf 3162395)) (node (lf 0xb40540294144084) (lf 17248526521) (lf 0x7783a41ce0a7) (lf 10200743941))) (node (node (node (lf 385055) (lf 16107315312) (lf 385055) (lf 385055)) (lf 7315365933) (lf 0x75833c19a0cb) (lf 0x7883bc1d60e7)) (node (node (lf 0x5b827c12e093) (lf 0x7803200e0048) (lf 0x5b827c12e093) (lf 0x5b827c12e093)) (lf 0x3c01c00d4048014) (lf 0x78834419a0c9) (lf 8523726910)) (node (lf 2214846487) (lf 4094124085) (lf 6510338127) (lf 3244331)) (node (lf 0x5b82a414e0a3) (lf 6644359235) (lf 0x7c83c41d20a9) (lf 786437))))) (node (node (node (node (node (lf 286739) (lf 15704563818) (lf 286739) (lf 286739)) (lf 0x5b82bc14e0a3) (lf 0x6503181880c3) (lf 0xf007483981900a8)) (node (node (lf 1433745) (lf 92369177608216) (lf 1433745) (lf 1433745)) (lf 11879686309) (lf 0x75833c1960c3) (lf 0x7883bc1ce0cf)) (node (node (lf 1253401) (lf 15436775526) (lf 1253401) (lf 1253401)) (lf 34638441930775) (lf 745555) (lf 0x7f83bc1be0bf)) (node (lf 6375596059) (lf 0x27803d01d00d005801c) (lf 6376087631) (lf 3326257))) (node (node (node (lf 303109) (lf 12214255623) (lf 303109) (lf 303109)) (lf 97318121824421) (lf 56630151028807) (lf 0xee07603ac1940aa)) (node (node (lf 1450129) (lf 14228455464) (lf 1450129) (lf 1450129)) (lf 11879702699) (lf 14832738507) (lf 1974385)) (node (node (lf 0x1b00a004c8258128088) (lf 0x7503980d4066) (lf 0x1b00a004c8258128088) (lf 0x1b00a004c8258128088)) (lf 31339772813337) (lf 6308905030) (lf 3227907)) (node (lf 53328528793625) (lf 69823216672799) (lf 53332555735073) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 16107044871) (lf 40134926082057) (lf 40134926082057)) (lf 0x1d00b805802a4148088) (lf 44535120437257) (lf 892973)) (node (node (lf 1220629) (lf 0x7802d00e0034) (lf 1220629) (lf 1220629)) (lf 0x26007001880b0050010) (lf 6375989319) (lf 0x2000f107703b01a00b0)) (node (lf 0x6d827c136093) (lf 16711622839) (lf 0x5e02e016c09401a) (lf 3244303)) (node (lf 29139809902627) (lf 0x7f82fc17609f) (lf 7248560196) (lf 3252619))) (node (node (node (lf 1679505) (lf 1736721) (lf 1679505) (lf 1679505)) (lf 0xea05d02b81580ab) (lf 0x1b00d00648318188088) (lf 69826572574767)) (node (node (lf 1677910035) (lf 12483035194) (lf 1677910035) (lf 1677910035)) (lf 3959873587) (lf 62128917192783) (lf 0x10007c83a01b00b8)) (node (lf 10537361557) (lf 0x3e01d80c805401a) (lf 6241869853) (lf 3244321)) (node (lf 56627600613411) (lf 17248428193) (lf 0xee074039c18c0a6) (lf 12080685108)))) (node (node (node (node (lf 1335429) (lf 16644087928) (lf 1335429) (lf 1335429)) (lf 0x16c0ae054029c144086) (lf 0x28804c0240114084004) (lf 61030211084363)) (node (node (lf 1695879) (lf 14228324376) (lf 1695879) (lf 1695879)) (lf 15906218149) (lf 0xea06703301960c2) (lf 0x7f83bc1d60e7)) (node (node (lf 18143619751945) (lf 17047388286) (lf 18143619751945) (lf 18143619751945)) (lf 0x3e01c00dc064016) (lf 6107586579) (lf 0x10007f83b81bc0be)) (node (lf 10805829787) (lf 0x5e82ec16a0ad) (lf 69825364451359) (lf 3195197))) (node (node (node (lf 1351813) (lf 13422362631) (lf 1351813) (lf 1351813)) (lf 0x7482c41520a7) (lf 0x5180cc04e024011c084006) (lf 7584194667)) (node (node (lf 1812111379) (lf 0x7502a00d4028) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 15906513101) (lf 62129789829168)) (node (node (lf 0x1b00b80500264128088) (lf 0x7803a80e006a) (lf 0x1b00b80500264128088) (lf 0x1b00b80500264128088)) (lf 66524279136281) (lf 0x6c8354192099) (lf 3350935)) (node (lf 10805813401) (lf 12819325103) (lf 53332622835744) (lf 3342667))) (node (node (node (lf 0x6482a4132089) (lf 17046683655) (lf 0x6482a4132089) (lf 0x6482a4132089)) (lf 0x25406a01d00b805802b) (lf 43985364615176) (lf 0x7803b41d40ac)) (node (node (lf 86321931657363) (lf 0x6402d8090036) (lf 86321931657363) (lf 86321931657363)) (lf 11879702697) (lf 14027448519) (lf 811059)) (node (lf 0xda04f0270136092) (lf 16711622837) (lf 0x6f83741b609b) (lf 3178773)) (node (lf 3557105701) (lf 12819341489) (lf 7248314404) (lf 1105925))) (node (node (node (lf 1417373) (lf 786449) (lf 1417373) (lf 1417373)) (lf 3020251173) (lf 0x1d00d80680324188088) (lf 69826438324303)) (node (node (lf 30238650327059) (lf 0x7c02e80f003a) (lf 30238650327059) (lf 30238650327059)) (lf 33538661834789) (lf 62128917192777) (lf 753724)) (node (lf 12684894365) (lf 0x5f02f01760aa) (lf 0x6e836c1aa0cd) (lf 3227941)) (node (lf 56628003266595) (lf 0x10005f02f01600a0) (lf 0x7c83c41d20e7) (lf 12483338298)))) (node (node (node (node (lf 1597575) (lf 1187847) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 0x6a83341920c5) (lf 0x6e03601ac0c402a)) (node (node (lf 0xce0570278120086) (lf 0x7502600d4018) (lf 0xce0570278120086) (lf 0xce0570278120086)) (lf 3288719399) (lf 5436448837) (lf 0x7f83bc1d60af)) (node (node (lf 0x380100064028008) (lf 0x7803680e005a) (lf 0x380100064028008) (lf 0x380100064028008)) (lf 0x5f82dc14e097) (lf 14832804037) (lf 17249067257)) (node (lf 10671579287) (lf 0xbd05d02d015809c) (lf 0x7f837c1b609f) (lf 3277119))) (node (node (node (lf 188423) (lf 14630469639) (lf 188423) (lf 188423)) (lf 0x7482e41620a9) (lf 0x73833c18e0c3) (lf 7315742797)) (node (node (lf 5570224147) (lf 0x5b02d006c034) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 0x1d80dc06803341940c4) (lf 0x8083c41da0e9)) (node (node (lf 0x23403a00f0070036012) (lf 0x7f03c00fc070) (lf 0x23403a00f0070036012) (lf 0x23403a00f0070036012)) (lf 66524279021593) (lf 0x7c03641a8098) (lf 3178765)) (node (lf 2885984291) (lf 12819292319) (lf 811075) (lf 3195229))) (node (node (node (lf 237585) (lf 11275477032) (lf 237585) (lf 237585)) (lf 0x7582b41560a3) (lf 0x6c83441920c7) (lf 62129856929895)) (node (node (lf 99516339658901) (lf 0x7302d80cc036) (lf 99516339658901) (lf 99516339658901)) (lf 0x7882c415a0a9) (lf 14966972619) (lf 2039989)) (node (lf 6241361947) (lf 16711622809) (lf 0x6f03701b609a) (lf 3211543)) (node (lf 99517145063587) (lf 12819243169) (lf 60480052543526) (lf 1187845))) (node (node (node (lf 647185) (lf 15704342545) (lf 647185) (lf 647185)) (lf 7315267629) (lf 0x29406a0270130096042) (lf 0x5b80e006f035019809c02e)) (node (node (lf 87421443301523) (lf 13422559304) (lf 87421443301523) (lf 87421443301523)) (lf 0x3c01c00d4064014) (lf 0x68833c19a0c9) (lf 2089087)) (node (lf 14832607389) (lf 0x5f02ec15409a) (lf 6510338139) (lf 3309863)) (node (lf 0x4980cc02e014009c044006) (lf 5033730115) (lf 0x7c83a41ce0a9) (lf 1736837)))) (node (node (node (node (lf 0xc2051024810c084) (lf 11274616839) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 0x3801800a404c024) (lf 0xd4066032018a084) (lf 0x7683ac1960ab)) (node (node (lf 401425) (lf 98967321215016) (lf 401425) (lf 401425)) (lf 7449468971) (lf 7315497029) (lf 0x1fc0f007783a81cc0ae)) (node (node (lf 0x6c8284132097) (lf 15704342624) (lf 0x6c8284132097) (lf 0x6c8284132097)) (lf 0xbe05c02dc14c096) (lf 6376022087) (lf 3162371)) (node (lf 14966579351) (lf 69823216705591) (lf 0xfe06f836819c09e) (lf 3195205))) (node (node (node (lf 1237127) (lf 15435874311) (lf 1237127) (lf 1237127)) (lf 0x1d00b805802a414c0a4) (lf 0xe6067031c184086) (lf 7584194605)) (node (node (lf 10134659219) (lf 0x6d02d00b4034) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 7449747535) (lf 0x8083c41d20b1)) (node (lf 0x5d8274136093) (lf 0x5c82dc16a0a9) (lf 51133398278219) (lf 3293453)) (node (lf 11476967587) (lf 0x5f82ec16e0af) (lf 6913024035) (lf 3211631))) (node (node (node (lf 630829) (lf 12482723857) (lf 630829) (lf 630829)) (lf 0x7582ec15e0ab) (lf 0x7483441920c5) (lf 69826572574823)) (node (node (lf 0x1a809c04c0254124084) (lf 0x7f02d80fc036) (lf 0x1a809c04c0254124084) (lf 0x1a809c04c0254124084)) (lf 3691421747) (lf 16040845519) (lf 17249018089)) (node (lf 4093878293) (lf 33539064487963) (lf 1810525) (lf 3195163)) (node (lf 0xb40560294144084) (lf 12685025441) (lf 0x74839c18e0a7) (lf 10201636888))) (node (node (node (lf 647199) (lf 16643981329) (lf 647199) (lf 647199)) (lf 11879686315) (lf 0x6d83341960c3) (lf 0x7f83c41de0eb)) (node (node (lf 0x9e04c025c124086) (lf 0x7c03200f0048) (lf 0x9e04c025c124086) (lf 0x9e04c025c124086)) (lf 0x5e82d414a095) (lf 0xd10670330190090) (lf 8523595838)) (node (lf 4228128799) (lf 4094124077) (lf 8523620447) (lf 3309867)) (node (lf 0x7382a414e0a3) (lf 5570650179) (lf 0x7883a41920a9) (lf 1089632))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ee0a6800d00e9 0x188a49ec3490259 0x1d14041493f8806 0x1d124a1c7251283) (w 0x2c04187230f96 0x251e0f881f3128b 0x10c44a4c485080d 0x25361cf86fc9297)) (q (w 0x15524a7c38906e1 0x254e24489518b2a 0x17524aac72f0f69 0x1f2439b49578852) (w 0x256600580610e3e 0x2a4adc48b0c51 0x195c2eb495d8e3e 0x2586392873892bf))) (q (q (w 0x25963a2896380c2 0x259e34b8695012d 0x18ac14884a900e9 0x165404b49698c4a) (w 0x7b4186496b8b2e 0x25be076830e92db 0xdc24b8c1cf1155 0x25ac38949738762)) (q (w 0x25de0a5855692eb 0x25e607980f1128d 0x156a4bdc409080d 0x94404b497d8952) (w 0x52423f848500ea 0x11ec04b497f8286 0x7c12a825b00ea 0x50c0a5814912fe)))) (q (q (q (w 0x260638a870892ff 0x18524c1c2b9012d 0x18aa4c2c5b50c66 0x18bc30b49878cfa) (w 0x98431549898b6a 0x1a6c26e80969317 0x260e26e8982931b 0x263e3d587c90f39)) (q (w 0x1c9439185b70015 0x190432180608e4b 0x264e2d985c89323 0x2656170837d05e9) (w 0x141c2c3842d0a4d 0x2666214844a932f 0x10b429384cb0ba9 0x9c01282f89337))) (q (q (w 0xc824cfc2e1133b 0x1a142f549a18772 0x1f1c3ba49a38be2 0x269e2d985ca934b) (w 0x17524d4c029004e 0x158c3774427884e 0x17fc31d88089357 0x26be19f831c935b)) (q (w 0x15724d8c6750105 0xb6c1f949b38916 0x1bf426589b0936b 0x26c63ea87cd0dfe) (w 0x26de01380230441 0xcf418d49b98fc2 0x26f62bc86fe9377 0x1c2a4dfc3b3129d))))) (q (q (q (q (w 0x1b543fa49c18d0a 0x271611087e09387 0x20024dcc33f1371 0x8743f049c7840a) (w 0x272633286fa843b 0x272e29384c90df5 0x273637d82a50751 0x264a4e7c57f0dfd)) (q (w 0x270c40649d18c76 0x1d7e3e5875e93a7 0x275637f84cb0df9 0x1bea3aec7c90eb9) (w 0x160c2d789d7897e 0x276e15a809693b3 0x1c224eec22f07d5 0x273c40849df8d32))) (q (q (w 0x278e1e1837093c3 0xc6a4f2c2050bc9 0x197c2eb49e7875a 0x16cc2ec49e98b66) (w 0x27b62d985d493d7 0xee44dd49ef8cbe 0x27ce4d4880093e3 0xdda4fac6730df5)) (q (w 0x15d42d749f78296 0x27ee277844e93f3 0x1baa4fec2df05f1 0x13bc2d749ff8c76) (w 0x280e1be83629403 0x2044502c399139d 0x1cbc3a64a078772 0xb6c1f4472f8106)))) (q (q (q (w 0x8c4fd4a098696 0xd2c4da49fb8052 0xc6c0f189b8936b 0x26c64d883990642) (w 0x27ca4dcc4bd13ad 0x944fe49d7840a 0x78c4db4a0b804e 0xeb41a183210fc2)) (q (w 0x26de4cf87ed13ce 0x255a506c63b0dd9 0x81410e4a0f8b76 0x26c404188010536) (w 0x6ac3b187210e86 0x1bf44e781e30b22 0xcf41cc831d0dfe 0x9c01187cd1376))) (q (q (w 0x1f9202cc0590faa 0x8c08b8059136e 0x1f2c3c74059804a 0xd0c0f189c4843b) (w 0x9c011831b0642 0x38c02c88110772 0x16607687e901d6 0x1e3e3a487c10f2d)) (q (w 0x26ba3e6c0830752 0xcd43f087e513ae 0x3b43f48059066e 0x16607189c3101a) (w 0x1f5609580db0fe9 0x1fd24c0c67f1301 0x8c4cc49b18db2 0x18cc40249998052)))))) (q (q (q (q (q (w 0x270e1cf89ce936f 0x17b24e2c4210bd9 0x17cc36249d783c6 0xd244fe87e89423) (w 0x1641a287dc9427 0x26c43f28a0b0fd2 0x267c4f387ec942b 0x285e50587e901c6)) (q (w 0x26c650a89b10fca 0x1f8419986d90fc9 0x4b41ed831a942b 0x1643ee80e3009e) (w 0x1f9419487e90646 0x28664d889d30db2 0x200450dc2050639 0x1fa450c87f11332))) (q (q (w 0x38c36c87e50652 0x28664e989b10646 0x27ec404871913c1 0x286429787f10ffa) (w 0x26c418380590fba 0x26bc4cc89c693c3 0x1fc407189e10fd2 0x1643ee8a190a5e)) (q (w 0x814503831e935f 0xca44cc87e91002 0x1ff43f889af0fca 0x1f740718a190a5e) (w 0x26c419189d300b2 0x1fd44d889d3142a 0x271e0fe831c935f 0xd4402780e30fa9)))) (q (q (q (w 0x173a3eac0590fba 0x14bc3fa49e18c5a 0x1643ee87d5142b 0x941918a128fab) (w 0xca45054a13804e 0x16450987dc9417 0x91415685e49427 0x10d404b8a198406)) (q (w 0x7a50ec7d70f9e 0x28744f949c7938e 0x13c071812d035a 0x1f9450980590fba) (w 0x844e34a1d8faa 0x287423549c78f9e 0xca43f489c70826 0x4ac06989d3142e))) (q (q (w 0x284c02c87dd009e 0x1f5607187d50fca 0x1fd43ea85f913e5 0x1f5602c87dd142a) (w 0xb6c2f989e10d95 0x138c3fe89fb1012 0x8c4cc8801089e 0x1fc44d78029004e)) (q (w 0x195437d47d58faa 0x271e2f885e4935f 0x1ff24f0c4350bc5 0xcb43f489bb140e) (w 0x1f844d883330fca 0x1f5607189d30faa 0x1b224d8c3b90e19 0x1c424fdc68b09f6))))) (q (q (q (q (w 0x1b22388c3bb0d1a 0x1072503c4d9099a 0xd0c18c4a138962 0x285e10485e4942b) (w 0x8141224a1d8d12 0x129420e4a1f8686 0x1f243d54a218806 0x1d2c3dd87c29447)) (q (w 0x1baa512c0830cee 0xee41f84a278c62 0x18cc3754a2990ba 0x28b621485269457) (w 0x1ce24aec72112b9 0x81442e49439286 0xecc1f74a2f848a 0x19bc2c280829463))) (q (q (w 0x221437e86ff0ce2 0x205c04c83990766 0x11d41fb85c69467 0x92430d8617098a) (w 0x1d0c3d58a3306de 0x18443087370e42 0x15ac1bc838306fa 0x1bac37685630ad2)) (q (w 0x1b6442d85b50c66 0x1f5c04c887110d2 0xd4c42b472190f2 0x28ce39b80608f57) (w 0x78c51ac4290bb1 0x1c2a51cc23d146f 0x32c17b4a3b8772 0x2941948a28947b)))) (q (q (q (w 0x13bc3564a29814e 0x29060768310947f 0x14aa521c0ed0a55 0xde41f44a458842) (w 0x25964b28082948f 0x171a391c7cb0e45 0x1bb2524c5b50c5e 0x7b42ec4a4b8c66)) (q (w 0x293e284895c949b 0xfca528c40d0b8d 0x19a42eb4a53867a 0x28c102823c94ab) (w 0x13bc3594a57814e 0x296e173830e94b3 0x196452ec57f0df5 0x298633485d494bf))) (q (q (w 0x1722531c48f0ab9 0x82c2f44a658b6a 0x29a610585ec94cf 0x28c191832f145d) (w 0x288c39b4a2f814e 0x1c22535c06108ea 0xe6437f4a6d8caa 0x29c632c86fa94df)) (q (w 0x1b12539c6550ba9 0x3b42944a758caa 0x29e60e782f894ef 0x214a53dc3790ddd) (w 0x7c42eb4a7d825a 0x5642d54a7f8b66 0x2a0627785a882b3 0x171a541c1ed0bad))))))) (q (q (q (q (q (q (w 0x17bc3644a858c5a 0x2a260e78992950f 0x2182545c6550e15 0x197c37d4a8d875a) (w 0x2a461be86ee951f 0x2932549c63b10f9 0x27fc43e4a958b66 0x22404285a0952f)) (q (w 0x2a6e53d83ee9533 0x2a7605380a50772 0x2a7e43c867f0d8d 0x2a6e05380a51535) (w 0x18b4379c37d0de5 0x1c1c1d986c710c2 0x2a4053885b1536 0xecc52d88609537))) (q (q (w 0x1bbc1bc83ef0732 0xc8c1a6885301da 0x1bc252dc0a7014a 0x1c1c1bc86c70c5a) (w 0x2a6c52d83f107e6 0x29c0528a9d10ba 0x18b437546f18152 0x2a642af86f094b7)) (q (w 0xfa2378ca990e32 0x1bc454b4a9994f6 0xd1c1f846f18abe 0x1c5c05380a50772) (w 0x2a7636a88689537 0x14b2550c50714ed 0x73c42b4aa381c6 0x2a9e31d85c6954b)))) (q (q (q (w 0x2192554c0e3061d 0x52c5314aab88ce 0x28bc42b4aad8036 0x19a437d4a2f866e) (w 0x1f043b481a8955f 0x20a558c0830e92 0x18bc5324ab38e8e 0x2ade3478720956b)) (q (w 0x112255cc42913d9 0x1bf255dc42909de 0x19f443c4abd8caa 0x29c31686330d8a) (w 0x104c21f4abf8152 0x206c044846d08de 0xbe2560c0a90146 0x30c1b84aa5954a))) (q (q (w 0x2b161a983e89587 0xfba563c68f0e11 0x18ec3564ac98732 0x2b3638c87089597) (w 0x2aa2567c15b0b55 0x1c5c3864aa98732 0x2b4e2d98aa695a3 0x28c21084291555)) (q (w 0x78c2ec4aab8152 0x2b5e1e1832095ab 0x1d6a56cc2e105e9 0x20c07a87490f82) (w 0x1ef63e487bc8eb7 0xa9403086770e6e 0x18ec31986451372 0x29744e7815b04fa))))) (q (q (q (q (w 0x1bbc37585a90b56 0x2643eb855f0afe 0x2afe2f88abe95b7 0x2b3256dcadb10e1) (w 0x22143788add8d0a 0x1c4a56dc87515b6 0x2b6c54b4adf8766 0x100c2474a978abe)) (q (w 0x2b863e4874295b7 0x2b8e2d985b5124d 0x2332572c84d012d 0x1c2a573c2e105be) (w 0x2bae3468ae98776 0x1a34576c3c50e15 0x276e02089da95df 0x19fc3468721012d))) (q (q (w 0x2bce25784fe95e3 0x2bd61db80fb0635 0x10e426784dd0d89 0xe9c2c986fe95ef) (w 0x15ac56786ee95f3 0x2bee076852c959f 0x20c4ec84c90352 0x1bfc37d82a5074e)) (q (w 0x1da439b87c90e86 0x14b257ec73d0f82 0x82c1904aff8852 0xb9c1cf83629603) (w 0x2c1610283189607 0x273c32f8399120e 0x242c482890f14ba 0x103a583c71b0e2e)))) (q (q (q (w 0x2c262e485cf0b6e 0x193a585c7c90f49 0x2422326c64d00e6 0x175c31685bb0c4a) (w 0x2b84398464f8d5a 0xc340c480490106 0x1b34367852b1486 0x198421485d9089a)) (q (w 0x219c3fa88330c9e 0xabc15b829503c6 0x193e4538203120e 0xca445e838907d1) (w 0x5a44b44b0d8646 0xdc24b4c37706de 0x1d400f838d027e 0x175a587c47d090e))) (q (q (w 0x2c4e0f18b118b66 0xc6410289070632 0x19243114b158686 0x96404b8b0f00ea) (w 0xfa41b7819702ca 0x77a587c389129e 0x13c123896904b2 0x8040fe82db161e)) (q (w 0x17fc1a189e70632 0x18b427e86c4962f 0xe341c586ed00ea 0x21a43fb83e906f2) (w 0x114271846c9633 0x2c640d281150b5e 0xcd42bf852d0842 0x2c5c44789050a6e)))))) (q (q (q (q (q (w 0x22f436e80e30bfe 0x19a448482db161e 0x814483865f1216 0x8040fe8b150caa) (w 0x20d41a189e70632 0x14aa587c7f710d2 0x10a42ec8b158d9a 0x279c0718b0f11e6)) (q (w 0xc64102890703c6 0x141c4814b0f8686 0x15d42ca8529162f 0x175c2dd89089637) (w 0x2c6c389865512ce 0x259e41a8869012e 0x1bb458dc63b1215 0x1c341bc8719163b))) (q (q (w 0x259c0cb819f13c6 0x8040f189e701c6 0xd0c18c8205120e 0x25a587cb0f121e) (w 0x1c2c38684df033e 0x2c8632a8b10963f 0x2c1a58fc717163d 0x18ec3574b078686)) (q (w 0xaf416d890b0cbe 0x8144838b0707e2 0xc641008b1f121e 0x2c3c4868869106a) (w 0x644591c34313ce 0x2832592c34313ce 0xde43764b2786f2 0x2c7c4f4890e9653)))) (q (q (q (w 0x243443488350402 0x78c1028907161e 0x2c7e1a189e70632 0xfac08f816f0361) (w 0x242c2fe82db0dce 0x21a45838b23163e 0xd0c4f38b0f121a 0x138c2334b07964a)) (q (w 0x171c3568409161f 0x2c5658a85d4963f 0x2c8e0c781650361 0xaf4592c1e30479) (w 0x172435785d7038a 0x71411f4b2b8b66 0x2cb61bc83e105ea 0xfa2597c0c106e1))) (q (q (w 0xdba598c3711646 0x1e3c1d54b3384c2 0x1984331878f8106 0x2cde0f18310966b) (w 0x259c06182af06ed 0x78c389819f020a 0x20d4595823d0caa 0x16cc2e481c501c6)) (q (w 0x4045948ac292cf 0x20d431d8967009e 0x17e44838b0712cf 0x241259cc5ff1216) (w 0x2cf632f8b3b94ba 0x17fc48585f9120e 0x2cfc59c890e967f 0x2cac32a87129673))))) (q (q (q (q (w 0x2b0c082863b033e 0xdc259fcb07106a 0x2cfc4874b41832e 0x2ce41f08239167a) (w 0x17e42ff89071216 0x1c644b3890a8473 0x1a3c3894967960e 0x14a448485751673)) (q (w 0x22f259fc6cd0b6a 0x30c188894f05be 0x13c4478101065e 0x71411f824703c6) (w 0x259c4838b3f0b92 0x1c64486890b0c76 0x2c1c46888350e2e 0x4124b3c23901c6))) (q (q (w 0x2c640c883e31586 0xc4258ccb3b0caa 0xa041b74b3f8652 0x1b5c0de81df051a) (w 0x2d0e0278247048a 0x6445a2cb2907d1 0x242c31d8b430206 0x2c1c41a87f70e36)) (q (w 0x2d26353871c968f 0x8e45a48b191215 0x2d1c4878835160e 0x41211cc23912ce) (w 0x20d45838ac31682 0xdba11cc23907c2 0x158c481896b055e 0x195438985750b56)))) (q (q (q (w 0x20d4434823d1656 0x259e31d8993038a 0x223c076832f0229 0x241258cc045009e) (w 0x259e1f481a512ce 0x259c595cb3d121d 0x241c1f481a51632 0x24342ff890b0bf2)) (q (w 0x2c9c58388d10c02 0x2cc25a0c5ff1216 0x2d0443487f71686 0x1a3c4ba89029663) (w 0x16d437589090ac6 0x18ec48385c90406 0x1c64485890512ce 0x178a4b3c83510d2))) (q (q (w 0x10d453889090d22 0x6b448280970afe 0x10ba4bac83510d2 0x1f242c883f50f4a) (w 0x1cc42e585290a56 0xc4402686cf0da2 0x223c076832f022a 0x27a4483820312ea)) (q (w 0x85443387f51066 0x1e960f181a50882 0x15a43a6895509e5 0xa942d785ab0106) (w 0x15fc4ec8af9139e 0x243c3d2890514ba 0x91c12281c512ce 0x694598890d1632)))))))) (q (q (q (q (q (q (q (w 0x1104433883307d2 0x1d365a08b0711a2 0x223a3d2c71b1639 0x91c188804f01da) (w 0xbd459681c503c6 0xb7c3d2890d161a 0xde41c483e3117a 0x2c1c4688b410e9a)) (q (w 0x1e962f589068e9b 0xb7c12381c505e9 0x259e2b186ea92ab 0x1c4c4b58b2d9206) (w 0x21a431d86af0caa 0x24145958b31906a 0xb3c15e85f9120e 0x2d063a682db1216))) (q (q (w 0x2d1e02785310259 0xb7c5a4c3270621 0x3b40f186d7117a 0x297432a85e49697) (w 0x241c5a3888f1696 0x1c5c4878905167a 0x2d1e16d890b07ce 0x14b432a84210bc5)) (q (w 0x2d2e482857f1676 0x1c72597cb2f003d 0xb3c15e89051662 0x2d045a382db1216) (w 0x2c1c46882390e9a 0x197c5a589068473 0xdba3a6c90f1676 0x6342964b318382)))) (q (q (q (w 0x1aca5a0cb350ba6 0x13c0924b47897e 0x2d360df81de9697 0x2d3e29684210bcd) (w 0x2d46060816701c1 0x2d3e32a86f9169d 0x175a5a1c6011685 0xc342d980f3166a)) (q (w 0x241c485831113d2 0x8f42fc85ff03c6 0xca417a81c5048e 0x22f416f8b43121a) (w 0x1fdc1f583790712 0x23441ad88671066 0x2cd60278239160e 0x2d0e30085310dcd))) (q (q (w 0x10ac28389790a51 0x175c2ea890309ce 0x19542ba896b0d62 0x20cc434870b0e1a) (w 0x2cac41a88670fea 0x2422595c9050b66 0x195434786af0c5e 0xe2436d4b538e16)) (q (w 0x2d4c487897507da 0x2d0c59589070bf2 0xaf416d82cf1216 0x8e458388d1166a) (w 0x2554022811492eb 0x6941bc80ed0c02 0xe2445e832707e2 0x2c1c468888f07d6))))) (q (q (q (q (w 0x2c640e28b24808b 0x11448682f50622 0x69445e82df064e 0xfac1f883790712) (w 0x25d444780ed0472 0x2342022cb0711a2 0x1d324aacb071656 0x255448385f916a6)) (q (w 0xaf416d82cf1216 0x25d444780ed008a 0x11611c8b0711a2 0x7da11cc7cb0f3d) (w 0x1d1c17487c70eea 0x1be40418313061e 0x108458f47478b26 0x2d0429b8b150c76))) (q (q (w 0x16cc43388330dee 0x1bec28f86d28e9b 0x1d3448789ef0cbe 0x16cc0768311061e) (w 0x17fc11d89071216 0xd4c447835b0bf2 0x23441a588bd05be 0x1141918355160e)) (q (w 0xa6414b830c8477 0x1f2c3c182c30e9b 0x1e823bac0610e72 0x103c39d879f8f8e) (w 0x15a41fc87a180c2 0x171c1c2838312ab 0x1b344bac6ed0dd6 0x24142ba863b14ee)))) (q (q (q (w 0x1fd438c87131216 0x174c3d24b1990ce 0x243c37c852d0842 0x78c07686551632) (w 0x1844b087828f4b 0xe0c58cc2c312c3 0x1ab437684ed070a 0x242c482863b0d5e)) (q (w 0x2c7e43387f50e32 0x1e9458f8b3b121d 0x3b4188830f0542 0x223c22082150476) (w 0xd2c45e82df06a6 0x1141918b0711a2 0x454398804c8477 0x251c38f817f0f92))) (q (q (w 0x241c53f842d0016 0x141c481896b0d36 0x29dc29685090a16 0x21a4385870d0aea) (w 0x20d443387f51066 0x1c8c005471f81da 0xc4438f830e8e47 0x1c7e16f8a8b01da)) (q (w 0x18b42d989750da5 0xb6c2ff86c3120a 0x219c3fa865f1216 0x2d3a3d2c6550882) (w 0x1e963d289070bf2 0x44c08a80cb0355 0x1f243b48731009a 0x20c3a487430f82)))))) (q (q (q (q (q (w 0x1bea4bac57f0b22 0xe941d389750f4a 0x78c41987f510ce 0x243c076830f0622) (w 0x85422083230e3e 0x2c1c46882df0476 0xd4c447834b117a 0x15a43754045808a)) (q (w 0xfc415e86ae8477 0x1e9615e86b28e3f 0x188c0d6862d07d2 0x25d621b8405012e) (w 0x4a458fc1a50b5d 0x7c5978ac30dc2 0x20d443487f712ea 0x15fc38d890b09de))) (q (q (w 0x1b8638b890f120a 0x25d638d8b271215 0x2c9e16f80ed1691 0x2c9c44789750dc1) (w 0x80c0ff86d7117a 0x17dc2f185e503c6 0x197c32c89071212 0x2c1c46883550caa)) (q (w 0x114479871b1216 0x241452e8717121e 0x1c2a370c717121e 0x25d621485b314e6) (w 0x10a44ba89ef121d 0x17dc2fe89071216 0x27be370804511e6 0x1a6c04b81950e3d)))) (q (q (q (w 0x20d44ba863b120e 0x1c3426f865510d2 0x6541f8471f8e16 0x242c16d8af114e7) (w 0x1c2c38684df0e3e 0xd5402288f3106a 0x1e941f5471f8dc2 0x23cc48284ef1652)) (q (w 0xd54370863b008a 0x1b0c25786c88f4b 0x2bc432a8b3a95e3 0xe341c5807505b6) (w 0x1e9448582db07d6 0x1b844f7871f121e 0x1b8643487f706aa 0x1bb238fc5631205))) (q (q (w 0x97c48487a58c62 0x2c341bc864f0576 0x240c4b582cf07d2 0x2a042d78563034a) (w 0x20d443487130aea 0x11447984ef042a 0x2c1c46886e1121a 0x149c2be89788c9f)) (q (w 0x175458a86cd0b7a 0x1a3c48384290bb6 0x195435686311212 0x13bc43387f51066) (w 0x11447989050c9e 0x171a327cb0711a2 0x14b429484430d9a 0x3b419781150e8e))))) (q (q (q (q (w 0x1b84327871c8e8f 0x1eec39f464f8d4e 0x25fc4b4473f80c2 0x157c48185550aae) (w 0x16bc2d885750af2 0x25ae41a88690fee 0xbda4bfc57f0b5d 0x10943c749ef82c2)) (q (w 0x2c362d7852d034e 0x2c342c0857d0f1d 0xc3c18882a10f1f 0x20cc48284ef01da) (w 0xb7c191835b10ce 0x2c1c468834b117a 0x23cc3278353111e 0xe944b24b0d808a))) (q (q (w 0x32c1c282f69657 0x14b44e28906965f 0x2cec2bf86550cbe 0x1d1a4e2c0ed120a) (w 0x1f043b4863b0356 0x197c33280830e92 0xe9410a88671066 0x250c4c841ab874e)) (q (w 0xc440f189c48e8f 0x22f416f8b0d01da 0xc8c1a9834b111e 0x193e58388d10c9e) (w 0xe9c4e2c5850dfd 0xa94151830c961b 0xe0c2b48060966b 0x2cee37686eb070a)))) (q (q (q (w 0x15ac5a0c3850ddd 0x191432380609687 0x1f2c39c8b3b1693 0x20cc4ec80830e8a) (w 0x2cd458688670fea 0x2d4e5a182df0652 0x1ba4030827b05e9 0x16d433b4b558ad2)) (q (w 0x9e43e189930b92 0x1bb43a580610f76 0x16bc5a4808309d2 0xe2450481a513b2) (w 0x2bf452e8b0d0fea 0x219c419857f159e 0x23cc48289cf074a 0x243c58388d1008a))) (q (q (w 0x2d5e327890b0e32 0x2cec0d28b551531 0x22f416f832916a6 0x15fc5678afd16ae) (w 0x219c3fa883314ba 0x241438c890f05b6 0x1b84486864f1216 0x179254ccb0711a2)) (q (w 0x11342f9810d166e 0x20c33984c9120e 0x19545a98b350b4e 0x1bac16f8b0d1066) (w 0x2cec39b87c90e86 0x20a2d3c7f510ce 0x1bf437d83a50b06 0x1cdc3e487430b4e))))))) (q (q (q (q (q (q (w 0x219c3fa88331676 0x1ce45a445a7961a 0x1cde04187450f96 0x2d0c43387f51066) (w 0xbda3a1c2df166a 0x16a422686e9021e 0x1d0c2c184bf0992 0x1d0e16f8b0d16a6)) (q (w 0x1bec1d285830e6d 0x1fd441987430dfa 0x169c5a18b0d10ce 0xd2c44788bd0b4f) (w 0x241454c832306a6 0x193c4858719121e 0x1b84486804511e6 0x27e2327cb0711a2))) (q (q (w 0x19541f8870f034a 0x13bc52c86ad057a 0x1d0e59483ea8e6f 0x193c39b890b05b6) (w 0x18ec39bc04511e6 0x15d427185ae93f3 0x241a54cc70f0d8e 0x19fc3428909141e)) (q (w 0xfc40d28a990caa 0x18b44fc890b05b6 0x193c02288f30e6e 0x2cbc4c84737920a) (w 0xb0c3c187cb0e72 0x1ab435882770e9a 0x223c43387f509de 0x1114296499185be)))) (q (q (q (w 0x69438681150aea 0x10a458a49f987de 0x71412085f3120e 0x1e3c4fc837905ea) (w 0xc3c18882a103c6 0x264448582db01da 0xd6c10a88671066 0x20d443487f700a6)) (q (w 0xc8c32782df1516 0xd2c45e8b0711a2 0x243c39b8353111e 0x1c3239bc04511e6) (w 0x1cdc482478f8aea 0x1d423e86228e6f 0x63c0b28909012e 0x253c32a86590c5a))) (q (q (w 0xb3c16a86b10d66 0xe241f583ed057a 0x193c41a88690fee 0x6944b549f98e6e) (w 0x2d0c3a3496b87e2 0xaf43598747961a 0x199432c890912d6 0x1fd441986550cce)) (q (w 0x22f439b864f10ce 0x11447984ef13f2 0x1d1a4b5cb0711a2 0xfc40d285af0b06) (w 0x1ab435882bd0e9a 0x22f416f832912d6 0x1fd441984ef13f2 0x23cc39b864f10ce))))) (q (q (q (q (w 0x2344370890d008a 0x2b84041496b960e 0x1bf44ec8b2a93f3 0x124413d8b0d1686) (w 0xca45a982f50dda 0x69445e807505be 0xde41c4838d0716 0x242c16d83eb07e2)) (q (w 0x20cc43487f712d6 0x2c1c46888670fea 0x1b8448687370c9e 0x25ae0b086ee8c9f) (w 0x2cea327c64f1209 0x199c3a38b0d1286 0x6ac18747478cca 0x20cc597874701da))) (q (q (w 0xb7c19188670fea 0xd2c45e8b0711a2 0x23cc3278353111e 0x1cdc370890d008a) (w 0x1d1e12c836e8357 0x8540d589911209 0x22f458388d10646 0x23cc32783530696)) (q (w 0x192c03a41ab808a 0x169c48549438c92 0x23441918737120a 0x223c1a588bd160e) (w 0x114479864f06a6 0x1160d586e1121a 0x1820d5c19b06e1 0x1ce459d86390c6e)))) (q (q (q (w 0x19bc04187450f96 0x5941f645a79686 0x1b862c489028c9f 0x25ba39bc04f025d) (w 0x12242704739864e 0xe644e789048e8b 0x11602283b3121e 0x264624486910c45)) (q (w 0x2a2e36184d30d95 0x2a6626f84d10d91 0x1552570c5890dfd 0x13c0964afd8912) (w 0x28860188a20960f 0x2d4256dc4a515b5 0x2945914b2b805a 0x77601781dc9647))) (q (q (w 0x77a0edc02f03b5 0xc420f41df805e 0x10660188418883f 0x84220ec0310839) (w 0x10410942118082 0x78601781e08427 0x83a082c03f0209 0xfc080420f8082)) (q (w 0x40e01f81028203 0x260a07fc03f01fd 0x2940d849838086 0x14e01e80528363) (w 0xb72028c03d00a1 0xb407042dd814e 0x37e01680de81c3 0x140206ec02d01b9)))))) (q (q (q (q (q (w 0x2a427f45018152 0x1416054850489ff 0x106a02ac03d00a9 0x10c21e441b8062) (w 0x10ee021843a887b 0x10fa21cc0430871 0x2a4281443f8086 0x284e0188a128a07)) (q (w 0x2d32579c0a915e5 0x8c0264b2f8502 0x13ce05084f2809b 0x12227ac0a109e9) (w 0x8c02540498046 0x13c605084f08097 0x10ba207c029081d 0xe40fc442f8076))) (q (q (w 0x7d601c81f483f3 0x3d20fbc03903ed 0x9c0e940f5806e 0xb0e04f82c283a7) (w 0x6a2066c0250199 0x27c16341a9813a 0xb1604f82c4858f 0x28a24c6c0431319)) (q (w 0x1c643884a298646 0x2cee1a28af48e23 0x2bda5a4c657141d 0xe44a34af78086) (w 0x25e601b8978928f 0x2a393c7270015 0x1cac00547298e52 0x2e396800a8e57)))) (q (q (q (w 0x182396c73d00c1 0x1d04030473b8e76 0x1cf63a4808280c3 0x1dc2041c74b0105) (w 0x1f243bc47418f92 0x1d2e3e487928e93 0x1db23a8c7cb0ea1 0x1f2c3bd476d8f96)) (q (w 0x1de63e587ac8ee3 0x1cd23bdc7cb0f6d 0x1f1c3a947358f8e 0x1d663e387588ea7) (w 0x1c9a3b7c7c70edd 0x1f0439447278f8e 0x1cb63e0872c8e53 0x1daa39ec7c10e79))) (q (q (w 0x1eec395476b8f76 0x20e3dd80828e57 0x2a3c3c79b0f0d 0x1e6c030400b8f36) (w 0xfe01f801e80c3 0x7a047c08f003d 0xcc00f47938f9e 0xf601e801e8067)) (q (w 0x7a020c041003d 0x22c00f40438086 0x236046801e8117 0x7a3cdc819003d) (w 0x20e400f47ad9036 0x1eee416801e8f6f 0x7a3e0c821003d 0x207400f47c79082))))) (q (q (q (q (w 0x1f2e412801e8f93 0x7a3e7c831003d 0x214400f4819908a 0x2076426801e9037) (w 0x7a410c83d003d 0x20d400f48259052 0x7e424801e9053 0x25a009c013012d)) (q (w 0x5c04b4015802a 0x25e3e98096802f 0x122026c0350099 0xd40254049806a) (w 0x12e04d804c806b 0xd2024c09b0091 0xac02940358136 0x1460158050809b))) (q (q (w 0x2cba029c02b00a9 0x843c94055805e 0xce3e880328f27 0x1e6a01ec02b0079) (w 0x1f6c3d6479b8fb2 0x25e3ed80968f5b 0x1eea3dbc7fb0f6d 0x1f8c3e047bb8fde)) (q (w 0x1f1e40187c68f83 0x1f2a3e4c7df0f91 0x1fcc3e747cb8fce 0x1f4e40388188f9f) (w 0x20723fdc8131035 0x1ffc4104819901e 0x20763f588249037 0x7a410c7f71051)))) (q (q (q (w 0x7344c9401f9016 0x188c142862a904b 0x20b624584069053 0x15342b8882900e9) (w 0x20d60e789949063 0x20e631188290ca5 0x176441ec5230621 0x1042f648418da6)) (q (w 0x1c40a648458086 0x17b422e860a9093 0x105441c484d8bca 0x158c40d48518806) (w 0x9fc3124b2f8f6e 0x2d4616e828b169b 0x1bc6378856f1061 0x20c644880ed11a5))) (q (q (w 0x14a5a9c835116d 0x67c07f40538146 0x1ad435b862296ab 0x23c04585a096af) (w 0x1674049859896b3 0x1a9404885a08b33 0xe7c37f459d89be 0x18ec319892e96b7)) (q (w 0x2d7e2da85c696bb 0x18cc2e34b618fa6 0x24ca5b2cae316c7 0x66c0a64b6796be) (w 0x2dae32b861496d3 0x2d6c46d8a7111b1 0x2dbe319893296db 0x16ec52a4b6796ce))))))))) (q (q (q (q (q (q (q (q (w 0x2dc626d843e94ab 0x40a281c4d10a05 0x135c2034103833e 0x17c42f14b7389b6) (w 0x18ac414826296eb 0x188a5bbc09509ae 0x250c3124b799286 0x8242f64b7b84c2)) (q (w 0xacc15b81c296fb 0x2e060ca81b096ff 0x2e0e19b80470449 0x221a5c2c63311b1) (w 0x222a5c3c32f065a 0x2e1e5c388a1066e 0x2e2627684e712c9 0x11b25c5c26112d1))) (q (q (w 0x24625c6c4d109b6 0xc325c7c9230ac6 0x15dc48d4b9185ce 0x16244884b93924a) (w 0x22825c9cb930afe 0x22da5cac89f0652 0x2e565ca832d0666 0x240a5cbc5070a51)) (q (w 0x22fa5ccc9050aee 0x16cc3694b9b8aee 0x2e7e2d98906973b 0x1ea6217800b0f51) (w 0x6a45d0c72d0ed1 0x2e9617086d29747 0x1eda5d3c6ff121d 0x21b400b8013002a)))) (q (q (q (w 0x28404e85ae90db 0x2eae059854a9753 0xb125d6c7530e75 0x1ca43aa496192c2) (w 0x16d43694729819a 0xe8c1d08964975f 0x2ece2dd86d29763 0x23ea5dac39f061d)) (q (w 0x29525dbc92f09de 0x6d40fc4bb983da 0xfba5ddc2250446 0x13a42d44bbd834a) (w 0x25122b0c56109d3 0x16c25dfc1eb03ce 0x14343694bc18352 0x2f1616c86c69787))) (q (q (w 0x2f1e439883f12c9 0x258a5e4c3a30dfd 0x2f2e2e58941093e 0x17225e6c50f0e4d) (w 0x19f42f14bcf8d9a 0x2f4e26b8ada97a3 0x2b625eac1cf0b9d 0x19d45e54bd7839e)) (q (w 0x2f2e0e785b31512 0x2f6631e84ed0d59 0x2f6e00b80130081 0x2e225eec2570c49) (w 0xafe35786ad057e 0x25925efc9b90b51 0xa8c10f429f853e 0x16d44984be18536))))) (q (q (q (q (w 0x26c04f822497c7 0x2f9e0e0826297cb 0x2502392c5b90e49 0x19644634be98ef2) (w 0x197c4614beb918a 0x160c5ef4bed918e 0x2fbe322895897bf 0x1b9a4e5c5911395)) (q (w 0xccc5eb4bf18bf6 0x2fce3238a3297af 0x2fd60c6817f0b55 0x2fde4dc81a90b5d) (w 0x2fdc4a04bf98b06 0x191c4b14bf78eca 0x142c059852897f7 0x2c4056852897fb))) (q (q (w 0x300636a883297ff 0x9401180590225 0x15a45d185ae80b3 0x160c5ef89b90227) (w 0x1bb42b48bfa9807 0xdf45678bf71522 0x20345fdc3a10746 0x20362bf887f1096)) (q (w 0x6a4602c4e50b5d 0x2032603c7651282 0x302641a83330662 0x2fde323896317ed) (w 0x219c3fa8c0117f5 0x300c4a04bfb8afe 0xcc45fd4c0192c6 0x2fee60486d5106a)))) (q (q (q (w 0x2b642b4827b1801 0xdf45488b430dda 0x300e40f87e110aa 0x4e41b281cb0499) (w 0x1bec3b087490b4e 0x3242bf872d1466 0x2b6417b856904f6 0x300c5488b430dda)) (q (w 0xe841d182e106fa 0x300e40f87e110aa 0x14b429380b701e9 0x1f8442a8bf681eb) (w 0x15a45a1857f103e 0xe8c1be8a910dda 0x300c19a8bf78742 0x15a42744c098a76))) (q (q (w 0x302436a88b289d3 0x3325fdcbfb114e 0x282c3f44bad975a 0x302e00a88189813) (w 0xd8437e827b053d 0x1f0214fc2e115b2 0x2fec4e74c0d802a 0x15b439687b897f7)) (q (w 0xccc36a8922981f 0x2fec4558905106a 0x6240bf811497f7 0x1394212844c9823) (w 0x305636a890e9827 0x22d260bc6d51271 0x4e260ccbfb106a 0x305a059c1830166)))))) (q (q (q (q (q (w 0x22d44878c190666 0x2054005418397f6 0x2e23b87af00c2 0x240c40ac5631521) (w 0x305e36a890497f7 0x306645986d5114d 0x22ac60dc8151151 0x307e0c18835183b)) (q (w 0xccc0c18b8f1521 0x60c5fd86d5183e 0x2fee60b8922971f 0x307460f8333171e) (w 0x126c5e041838306 0x2f7c4fc8c010ec6 0x5c00a87ca971f 0x13fa5e0c85b0026))) (q (q (w 0x191c3764c1d8946 0x258c610c37f183f 0x1f941d08c239282 0x2592612c8591046) (w 0x16a45ef837f0936 0xe841d186ef0dd6 0x3540bc4c278dfe 0x250c245813d0116)) (q (w 0x2c041318625130e 0xb645e0852d01c6 0x216c3f383ef05a6 0x67c58082629853) (w 0x5a42ab85a10122 0x18b43128283072e 0x231c61483790dda 0x19940d288c3118a)))) (q (q (q (w 0x27644fa84c90cde 0x1bfc1cc88c10972 0x308c46586fb0caa 0xe84613855f0ad2) (w 0x1bfc56788b70746 0x1f94460857f16b6 0x232c45e88591046 0x2ed2611c18306b6)) (q (w 0x191c4124bb585ce 0x26e4264844c904b 0x6a424d8ba09853 0x2502615c5ab0b52) (w 0x22f2616c3a30742 0x9c41b04c2f8daa 0x309a138c37f0dda 0x208c3f286ef0702))) (q (q (w 0x22fc2bc856310b2 0x60c4658c231182 0xb841bd8a3c8307 0x28f606682f886f7) (w 0x2f2a611c1ed1721 0x372618c5830b0a 0xc62619c1670182 0x8342f64c35840e)) (q (w 0x30a60238c28986f 0x30e62d784990b55 0x25ba61dc19b0ab5 0x5742d74c3d873e) (w 0x2e8261fc4ef1502 0x16a40be81a909da 0x15a414f44ed8b56 0x2d0c1be8a910dda))))) (q (q (q (q (w 0x300c37f89d50b0a 0x207c3f088550a76 0x1bfa14fc8351836 0xccc2bf833517ee) (w 0x2f5c455429f853e 0x22ca14fc37d053e 0x203437f481f906a 0x207c19889230afe)) (q (w 0x155214fc29f1166 0x114c20c480d9876 0x1b5414f481f8802 0x2fde5b4855a9743) (w 0x1b4a601c1a712c9 0x15a45f94c1b8a0e 0xdf45488b430dda 0x2ea455885ae97e7))) (q (q (w 0x31061be8a0c9877 0x149a5c4c0a11711 0xdf458e4c438a12 0xa7c0c18ba10e36) (w 0x2c762d9892c853f 0x310a394cbff0e51 0x1cd439d4ba18846 0x311e2148448988b)) (q (w 0x24e25ebc37d17ad 0x22d45eb8c49982a 0x7345844c4b853e 0x1062626c23912c6) (w 0x31462018c4f894a 0x16fe2df81e70bad 0x78c296810d0445 0x19544ec84c90bca)))) (q (q (q (w 0x19dc31c86ec98a7 0x1cbc5d887c506fe 0x258262ac3a10746 0x14b4086822104e6) (w 0x132462985e503c6 0x230c2f88c5513b2 0x15a432a83a10d4e 0x21644118acf184e)) (q (w 0x30845d849618fca 0x309c2b489610ce6 0x216441187e5159e 0x83459d8bda92c3) (w 0x1f9c25c85e50416 0x314e2f8865510b6 0xb1402d805f18a9 0x1e044d280351776))) (q (q (w 0x314c4fc8ab30e62 0x216441187e51186 0x22dc1d083a30d4e 0x16e44488bb073e) (w 0xb122e9c5d301e9 0x174c111822104e6 0x1cc43c08759006a 0x16c33989f91566)) (q (w 0x216441188c112c2 0xe7c1d083a30d4e 0x3084600405b9176 0x2b3c61385690447) (w 0x1f94460805b066e 0xe8c46488591046 0x16e44f86fb0742 0x1bec1d18c291849))))))) (q (q (q (q (q (q (w 0x13a41118acf09d2 0x230444f805b159e 0xe8c42c88230fca 0x1bfc460857f0742) (w 0x23040c1871d0afe 0x1bb202dcc4b1196 0x88e1bf81838c86 0x174e56784e91465)) (q (w 0x25866258c2f00b5 0x300a612c79f0e75 0x2a0427485af0ad6 0xe043774c0389de) (w 0x19043754c2f8ad6 0x88c6178a330ad2 0x3156366852698a7 0x31662148c578baa))) (q (q (w 0x316e210860b0bc5 0xb1262ec0610f69 0x317e1128221052e 0x2f92630c6590df9) (w 0x199c37e4be5839e 0x1ac2632c3a118c7 0x249a04fc0a1013e 0x319e37d8a710cbe)) (q (w 0x2424634c1cf1569 0x101426a843898d7 0x31be39286d298db 0x31c62b285671761) (w 0x1bf21fec3fd12b9 0x242a308c3610c22 0x18ec4584c738daa 0x6dc137824c98eb)))) (q (q (q (w 0x31de2c686fa84df 0x28404d844f10c5 0x31e633e85e4889f 0x31ee00a8017007d) (w 0xbda4afc5bb12bd 0x14aa63ec0c905ca 0xc4263fc5090846 0x2502640c30f0542)) (q (w 0x27a2641c4c7031a 0x258c6414c858542 0x125c2bf84f09907 0x27e43d885c7098e) (w 0x16cc31d809f0d5a 0xec37e8c85031a 0x197c37d84c70852 0x320e01d8c82990b))) (q (q (w 0x16cc32f8c850ba9 0x16e417186d2990b 0x307e1c18c1e990f 0x21c400a80131035) (w 0x322e249840e9913 0x1eca646c6cf05e9 0xdda626c4f1189a 0x2bea647c3710506)) (q (w 0x100421f4c918afa 0x32560a1855a9927 0x325e215842d1289 0x3266038806f0ca1) (w 0xb8c1fa84c70f51 0x1b4c295852905ca 0x326e0e88a648f53 0xac0d680fb0249))))) (q (q (q (q (w 0x135c2ad4c9d805a 0x328631d801e993f 0x10e2568c3b315a1 0x1a3c3854ca38bea) (w 0x7c64287c6994b 0x16dc2dc895c994f 0x1a3434580969953 0x32b616d82469957)) (q (w 0x32b2657c1cf0b91 0x2992656c02b005e 0xee44e04a65839e 0x32ce12f86249963) (w 0x1bf265ac489012d 0x250465bc3a5166a 0xdca65dc9631973 0xed418f4cbd8c3e))) (q (q (w 0xdf43764cbf8402 0x330e34d80969983 0x80c662c2cf0575 0x19942c186fa998f) (w 0x332e2bf85aa9993 0xb724e2c3a31389 0x141c3db4ccd855a 0x157c2aa8b2e999f)) (q (w 0x3346008800f001a 0xe241b74cd393fe 0x136426f8cd299ab 0x3c006868b003e) (w 0xfba66bc0970022 0xd4c03481b11652 0xbc54187e3047a 0x3c00687c70056)))) (q (q (q (w 0x195466987030022 0x44006800f003e 0x1f1c2dd801f0c5e 0x123c403800d001e) (w 0x4434b806d012a 0xeec34d82ad056e 0x334e3f58cd70d1a 0xd2c18183e10479)) (q (w 0xf86016802b005e 0x307c357874d1711 0xca44ff86ad0ad6 0x2a0c3f183e10f96) (w 0x1c5c3ff88190c76 0x440078021001a 0xf8636886cd0fa2 0x3c0068597199d))) (q (q (w 0x84c1f04ccf8022 0x334437543e18f8e 0x1a3c403848f0c62 0x7c1f0801100da) (w 0x3c006870d0e32 0xef404880930022 0x1954669817b199e 0x10a43f943e18fd6)) (q (w 0x334636a87f6999f 0xeaa66bc57514ed 0x1cf44fc879718a6 0x7c53b857d0757) (w 0x335c38687190ffe 0x840768c81061e 0x5ec37b87d90fa2 0x206419482df077a)))))) (q (q (q (q (q (w 0x44007800d19a2 0x32041d5830e8e7b 0xeae3ec87d10042 0x5243e088350fdd) (w 0x38c09281a306a6 0x15dc2be87b70756 0xac008800f001a 0xca416f817b005a)) (q (w 0x71c1fe43ab835a 0xdf456c86d318a6 0x71e3ec87d10042 0x5243db8b2f0a89) (w 0x4c43e081c70f76 0x3c409281a306a6 0xeac294852701c6 0x1c6438187ff003e))) (q (q (w 0xac008800f001a 0xb7c1de86f7005a 0x30aa0e3c1ad0652 0x2b3c37786eb04fa) (w 0x1ffc3ec8021165e 0x165c0068011001e 0x1f7c0e3870d0aea 0x20641de817b0e7a)) (q (w 0x44007800d19a2 0xeae3108376838f 0x1c321fec5970aa9 0xf840e3473d8b2e) (w 0x15720e3c7eb19a6 0xe1a1d5c1490756 0x1fda1f0c72d0f22 0x71c3cbc7e70db2)))) (q (q (q (w 0x157c2ab8b2e838f 0x1c6449d801f13fe 0x1c4c38483b3077a 0x1f6c035806900da) (w 0x1f6e007800d0022 0x1f6a49dc0f30a51 0x29ec1b847db838e 0x2cbe59789fe9857)) (q (w 0x334e006800f0022 0x3436c8c410f95 0x1fbc3fb8011001e 0x33661fb847499af) (w 0x186c4c48cdb898a 0x288c4038b610b6a 0xdbc519824904be 0x15a42b583790706))) (q (q (w 0x1f2c31d89ff0dda 0x8400688210db2 0x335c3ec8011001e 0x14ec2cb8595012e) (w 0x1c643ff801f19a6 0x443ed81c70e16 0x292a669c00d001e 0x1b643e58cd786fa)) (q (w 0x1fdc008800f001a 0x3c5bb88070fde 0xecc1dd83bd012e 0x71e0e387db19a6) (w 0x204c1cf89cf0ffd 0x1f6e3f581c70fde 0x2f7c1c186451975 0x1bbc3758b43161a))))) (q (q (q (q (w 0xb7c3ec87d10042 0x204c3f587ff0652 0x29043e44cbb838e 0x32b4120835303c6) (w 0x3401782db0bfe 0xb7c0158011001e 0x78c5a74cd38652 0x1bec37f8b4f8622)) (q (w 0x200c2bf80ed0bf2 0x14742978c850f92 0x3c00687ff1042 0xb7c018802d0022) (w 0x334c00f855f0652 0x334e008800f001a 0x337620684990891 0x337e1d380e9061d))) (q (q (w 0x2f20c1c3830305 0x16dc4ae80e50192 0x1f4401086d3190e 0x41c29c40e585be) (w 0x157c018802d0a3a 0x3c00680111042 0x30041d289ce99c3 0x15ac60f8b0d19c2)) (q (w 0x32ec66987ff0ad2 0x204c3ec87d10042 0x32ee3f586dd038e 0x2b46408c010ffd) (w 0x16e42db849d12ba 0x843748caf17aa 0xbe460f87d90fa2 0x73c16f82f5070a)))) (q (q (q (w 0x32045c74cd38652 0x1f443ff80cd015a 0x191439d875305f2 0xbd41c287d90dd6) (w 0xca460f802105be 0x33860578136971f 0x2e3e0e78cd3171d 0x2f54669c49d0dd5)) (q (w 0x62c37f4ce38c8a 0xb12672c3a7061e 0xfe42078b830e9a 0x1b3465785cb0c76) (w 0x2e3c064813701ca 0x1e0c3ae879f19ca 0x338c4b18a330e76 0x307c17c82f5070a))) (q (q (w 0xb7c1ad87d90042 0x152a072c1cf0652 0x13542f64b8f898a 0x33a633789f899cf) (w 0x3465d80e50f81 0x71c4098011001e 0x17b2072c7db0fd6 0x83c2f241c7841e)) (q (w 0x1fae32c89888fb7 0x2fc2072c0e50f2d 0x1b544104bf18e36 0x44072880f1977) (w 0x29da072c00f001a 0xb428e4ceb8aee 0x16dc3934ced8062 0x1644212852699df)))))))) (q (q (q (q (q (q (q (w 0x97c1e2837699e3 0x33d6157862499e7 0x122661c6991985 0x17cc2f24cf7988a) (w 0x33ee10185ea99f3 0x33f62d884bd09e5 0xc8251dc7191475 0xadc1084cff83c6)) (q (w 0x340e15a82109a03 0x1c4a658c7191961 0x1ad43864d058786 0x60437f4d078e26) (w 0x1654389418182fe 0x137c3114d098d2a 0x204a686c5551a17 0x3941cc83b9139e))) (q (q (w 0x122434086229a1f 0xfc46558ccc9a23 0x1ac373811f0e16 0x32741dc831b0e2e) (w 0x330c6804cab81ca 0x343c3ff4cc3801e 0x1e3e1dc878e9a03 0x180c2148ad50485)) (q (w 0xac017852f0fe6 0x204a56ac5b30ba2 0x16ac2ba857f1362 0x4bc67681a50abe) (w 0x1ffc072802d0056 0x1b643e583350fbe 0x208436a88190646 0x343e0068011001e)))) (q (q (q (w 0x2b543f982db1471 0xbc2d98d0f0a5e 0x1f7c19987e30056 0xc8c36c87cb066a) (w 0x3441086d51032 0x2c1251cc011001e 0xccc3f180e51a02 0x1b5440c86d90f96)) (q (w 0x44007800d1042 0x2b540974d0f8646 0xb401582db07ce 0x16c458787ce95ab) (w 0x33b40d2855f0852 0x1ffc018802d025e 0x8f40f185d90842 0xcd43ef8a3915aa))) (q (q (w 0x1f8c2d9802b005e 0xc8c36c87cb0666 0x1b5440c8d0f0f8e 0x44007800d1042) (w 0x2c3c2978cce961f 0x2b5411e81e30bb2 0x343c3e385b31472 0xccc3f1802b005e)) (q (w 0x1b643e583350fbe 0x208436a88190646 0x28e6008800f001a 0x2b5628385770a51) (w 0x1c2a587c645181d 0x2d543864ccf8786 0x344e39880489a1f 0x98a68ac5890a51))))) (q (q (q (q (w 0x133438986270786 0x1ac007809509a2 0x47c1f44d1781ca 0x32410687df05ba) (w 0x279c4ae8ced0632 0x1eec519855f075a 0x841be8c1f13fe 0x3943ec87d100d6)) (q (w 0x4436c87cb003e 0x57c1bc800f001a 0x1b3c2dc82f505f2 0x1724205840d1006) (w 0x73c10a85cf1326 0x28e441086d90f96 0x33b6008800f001a 0x8417282e312b9))) (q (q (w 0x16dc2e54d198fa2 0x18ec6764d1b8816 0x44007800d003e 0x138c15e86c499db) (w 0x10840f18449043e 0x1f4c33e8bd10bca 0x269c31685b51006 0x3c0068bd50b96)) (q (w 0x14aa68ec1cf0022 0x28cc210895d015a 0x200c3e9815f17a2 0x16cc2da82f505f2) (w 0x3436686cf0b72 0x1f44008800f0042 0xaf457b4d1f8fb2 0x2f442f281e3043e)))) (q (q (q (w 0x1fba57bc0110cfa 0x3941d683b900b6 0x110c110405b8dba 0x16c18c81e313d6) (w 0x8540728af70f8e 0x34008800f0fe6 0x110e33486fc80b7 0x18b402d8633100d)) (q (w 0x347a02dc1cf05da 0x103402d85c9183e 0x28e40e78d1b1a3a 0x16e3cb87f319da) (w 0x78c3e3842913d5 0x16c3f18243040a 0x44007800d005e 0x16e3f980e50056))) (q (q (w 0x16e02d8cd1101d 0xc6418e83b701fd 0x3302403c0e5001a 0x307c1be86ef161e) (w 0xdec4098ae1139e 0xc6c3f783990772 0x3943ec802113ce 0x3436c87cb1472)) (q (w 0x3452407c011001e 0x8bc3f14af78a0e 0x1fbc1cb883507d2 0x1f2c51c806b00d2) (w 0x3c00680110db2 0x1c642ee860280d3 0x30aa117c70d0e26 0x1edc3f1c5570abe)))))) (q (q (q (q (q (w 0x1a4117881315ee 0x2d5418b81970322 0x201c40780e301fe 0x334402d80e50f92) (w 0x1a6008800f001a 0x25743aa81cb1479 0x13a439686d10a16 0x15fc5a185290ba6)) (q (w 0x1f440108c1f0ffe 0x31fc0838a390fb2 0x3941dc822e8323 0x25c1068802845f) (w 0x3942ba859515fe 0x2b543db87f3045e 0x64440983b90632 0x1b643e5805b0fe6))) (q (q (w 0x44007800d19a2 0x1a43ff80e5193a 0x38c680831a80b7 0x1c7202dc0e500b6) (w 0x1a61f683e90d7e 0x155a0c8c2b719e9 0x16c3fb422f829a 0x7c4f487c680b7)) (q (w 0x90c656820503c6 0x44007800d005e 0x1e5a3f7c0e50056 0x1bf23cbca39106a) (w 0x1e14162829b0532 0x307c5a1821f0e7e 0x1f6401081cf19c6 0xbc1c483028fe7)))) (q (q (q (w 0x1fcc3ff47f7805a 0xc640f187f70f96 0x343cb87bb075a 0x28e40728011001e) (w 0x64410847978d4e 0x343cb87c08323 0x103a3cbc011001e 0x1842db87f38f46)) (q (w 0x307c6718caf17aa 0xde40b183030f96 0x8401789ff0dda 0x16c22087d9005a) (w 0x1f043cb801f0c76 0xb6008800f001a 0x329a017cc85003d 0xb43f785ff0bf2))) (q (q (w 0x16c008800f001a 0x119c2978b54805b 0x1c4c0cf80971a2e 0x195c32988210fa6) (w 0x3c036800d0d4e 0x1ac018802b0022 0x1e5e32a80e50402 0x175a3f7c5ff1959)) (q (w 0xc6c4f584210f2e 0x7c2d9831903c6 0x2c143e3805b0fde 0x39401688130772) (w 0x1e5e008800d001e 0xc6c0068cab1a1d 0x1fbe38b80e50772 0x1fde10882b70e15))))) (q (q (q (q (w 0xc6438b87ef0bea 0x1fbe00780e50772 0x181410682dd0e85 0xc6403586a70c76) (w 0x1fda035c0e50772 0xc64035880b0be2 0x3c02d87970fde 0x39401688130772)) (q (w 0x165456a87b680d7 0x1c4c3a1c19f012e 0x18143ff820d0bba 0x38c18c806b0e32) (w 0x16c3cb87ef0636 0xee4008800f001a 0x1ae072802d1026 0x44007800d0e85))) (q (q (w 0x1404234474381c6 0x1c4c2f086990fdf 0xac036820d0e86 0x1d0e3ff80e50062) (w 0x27ac04a84210fdd 0x1c643a187c70422 0x44007806d001a 0x3941dc80310056)) (q (w 0x67c661402b83c6 0x1ac015870b0e1a 0xee418d83190f2e 0x39402d802d1026) (w 0xb62c889f48057 0xbf2018c6f712c1 0x2f2c02dc3850196 0x1f643e881cf0042)))) (q (q (q (w 0x1bf40f587cc80d7 0xc460f806b0bae 0x39418287d90fa2 0x342d987cb0f82) (w 0x164c035c011001e 0xd0c1a287c90b22 0xac072833d1472 0x1b6008800f001a)) (q (w 0x10ac20780cb1849 0x60457f852d0222 0x840358c1f01d6 0x1b44d3849f0fb2) (w 0x16cc51c8caf005a 0x1f241a187c1039e 0x39419e87cb068a 0x44007800d0056))) (q (q (w 0xc8414a821080d7 0x14a429380e3192e 0x1f643e8800f0042 0x1ffa036c5d101ca) (w 0x3ac03641118aee 0x1b4c17281110a52 0xee42d98507190e 0x1c64405406d81ca)) (q (w 0x175c10f870b0d52 0x3fc19081e31986 0x3c00687c10b66 0x44607283b90022) (w 0x165c38687191941 0x44007800d0222 0x1eda088c0e50772 0x1ac409811100da))))))) (q (q (q (q (q (w 0x32bc0e783450f92 0x1f2c51c83430f82 0xac07285b3067a 0x1ae008800f001a) (w 0x1b638c867f0e15 0x1bba088c58f0dfd 0x15dc29346a98ace 0x1e5e21487438a0e)) (q (w 0x1edc21a8149012d 0xfdc3e7854916ea 0x4c412f8d191a36 0xdc41b78a330cfa) (w 0x18cc1c2880b0fa6 0x127c1d686e90c76 0xb842e485cb0f76 0x1f6401086cf0da2))) (q (q (w 0x1f040e7806b1006 0x3401580e50686 0x25e1bc8011001e 0x15243db81491969) (w 0x4c412f862308e2 0x1f4c1b8836f0cfa 0x1ba431d86331016 0x20d43dd83790c5a)) (q (w 0x1fbe0068011001e 0x16e42db8ce312b1 0x1eec1d687ef0b92 0x1f643e88021106a) (w 0x1f040e7806b1006 0x3401580e50686 0x1fbe51c8011001e 0x88414b863b0589)))) (q (q (q (w 0x1e7c20780471706 0x1fde4b1873b0f06 0x17242e5849f07f2 0x32c06487ef0d9a) (w 0x1f64010809705f2 0x20641a187c1039e 0x3401580e5068e 0x25e51c8011001e)) (q (w 0x78c3d481090441 0x202c33e85f10bca 0x1f3c525863b0fa6 0x127c5198d191a36) (w 0x1b3c36885c90b96 0x25c17e82f50196 0x841a187c1039e 0xac51c87d90fa2))) (q (q (w 0x3c072806b1006 0x3fa006c00d0022 0x307c006400f832e 0x3419e87e6801b) (w 0x32ca006c0e50056 0xd143ef40118d26 0x36072802b001a 0xee4010c343063d)) (q (w 0x72c17182f88057 0x207456b87ba80d7 0x10401f82df05c2 0xeb45824097801a) (w 0x7244ac40e58686 0x2f842eb4109839a 0x131c29447a983d6 0x19f42f347d18a56))))) (q (q (q (q (w 0xd9c0dc81f68bcf 0x197c42287c68fb3 0x1a3c2f647df8caa 0xca416f82f48fcf) (w 0x1ffe0b881b08fdf 0x1f7a401c5890df5 0x5a40a647df801a 0x202e252848c900f)) (q (w 0x2552407c4b30831 0x204e36986eb1686 0x25560bb816b06e5 0x1d24acc7191381) (w 0x344a14075801a 0x25a600689689287 0x10a422c00d1089 0x340204043801a))) (q (q (w 0x23e006808e8083 0x22a01fc00d007d 0x34378408b801a 0x28e60068b788de3) (w 0x23251ec00d16b1 0x345c5408d801a 0x2d660068b7a961f 0x31ea5bcc00d17b5)) (q (w 0xfd4621400d801a 0x2e2e32b88c496f7 0x5400b80130f91 0x327c2ab47c990a6) (w 0xc3432a89d697b7 0x32324ebc39f129a 0x82c0214c2b8b8a 0x310e2f285e30866)))) (w 0x31ee01480270b9d 0x5400980171039 0xc9d90ba 0x0))))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(5,0xd404e026012c08402c0110070024004),(6,0x19c0ae04f025c124090),(7,85222352937106),(8,0xec075839c1760af),(9,0xce0570278126090),(10,0xce057028c13c090),(11,0xce06182b813c090),(15,0xf00610288124070),(16,0xbe05b82a414c096),(21,0xff05b82a414c096),(22,8523669583),(23,0x1e00c205102480fe067),(24,98967321829435),(25,0x610288124007),(26,0x840120030009),(30,0x610288124089),(31,0x61028812e092),(32,0x61029c144092),(33,0x638308144092),(34,14228611241),(36,0x8400a0030009),(37,0x840120050009),(38,0x640260120089),(40,92369178460297),(41,13423149193),(42,12080996517),(44,3758301189),(45,0x3801a809003a019),(48,0x33204c0160070020004),(52,0x3f81f00e905f02f01700a0),(53,30789882634260),(54,0x7f83c41d60be),(58,0x6602b0138090),(65,0x32a04e0170078020006),(69,0x61028813e092),(70,0x6102bc144092),(71,0x678308144092),(75,0x1fe0c2051024806a033),(79,7584202769),(89,0x11a02d0070036017),(102,0x11400e006002a012),(110,0xb404e026012a092),(111,0xd404e026012a092),(112,0xd405a027012a092),(114,0x7382ec16e0a9),(122,0x22c05e02300d803c018),(127,86871620378770),(128,0x5b026012e092),(129,0x6f82d8130097),(130,0x5b027812e092),(132,0x4c02100a404a01c009004000c004),(136,69825095778335),(137,0xc205e02e814005801e00e0060020004),(172,0x6102f017003a015),(192,8523096095),(193,7583735853),(200,0x1d80eb07302a014e0a2),(212,0x1200108078038018),(213,0xdf05f02f017609f),(216,88521290514584),(227,0x3b81ce0c605b02b81500a2),(233,0x24803401600a004a022),(237,94569275629730),(238,98967322140834),(239,98967590576290),(240,98967590600869),(250,0x24c03601700a004e022),(251,0x24c06601700a004e022),(252,0x24c06601b00b804e022),(263,0xb605702a014e0a2),(264,0xe605702a014e0a2),(265,0xe605b02b814e0a2),(270,3219773),(273,7583785005),(279,0x3781b80db05d0278138092),(284,3219781),(285,7248552013),(311,0x12a03500b8056025),(312,34088820293677),(335,0x1fc0b405401fc076035),(351,0x1c40dc06c03080b005201e00e004000c004),(353,0x13001880b8058028),(354,0x13003800c405c02c),(355,0x13003800c4058028),(366,0xf005882b81580a8),(445,0x3b01c00d403a019),(469,0x3bc1d60de06d82f817609f),(496,0x2600f40740340160070020004),(510,0xff06e036c19409f),(519,0x144026012008a042),(524,0x66032018a0c2),(525,0x6a032018a0c2),(526,0x6a033018a0c2),(527,0x6a03301900c5),(531,0x6e033818809e049),(535,0x28c066027012008e042),(540,0x67032018e0c2),(541,0x73032018e0c2),(542,0x7303381900c7),(543,0x73033818e0c2),(545,69826169856062),(551,13422329873),(628,53332622811209),(630,0xe206102f017005801c00c005c020004),(632,0x2a00600288138098048),(633,0x2a00700288138098048),(634,0x2a0070030014409c04c),(639,0x6883381980c8),(640,0x78034419c0cc),(641,0x78037c1a20c8),(642,0x7803441980c8),(688,0x6102f016c09a049),(716,17047478490),(718,0xfe07803bc1cc0df),(723,0xfe06f035818406a02e00f004000c004),(735,60480052076579),(745,0x6100c205e02480b0020004),(755,0x1e20eb074039c18c0a6),(776,0x1fc0da06b01f00f0076032),(806,16108069098),(807,0x2000be05e02e013a09b),(852,6107398173),(880,0x6d03500fe05f),(888,0x1dc0eb06f83741b60d5),(889,59379802398773),(904,0x7f83c41bc0af),(911,0x6d03500c205d),(912,1917073),(913,0x312042011004800c004),(914,0x189031804800c004),(915,0x31a042011004800c004),(916,0x2f010804401c00c005400c004),(917,0x32a042011004800c004),(918,0x32204c0160070020004),(919,0x33204e0170078020006),(922,3252489),(923,0x3601920b80548280132094),(924,0x3e01b80d4064019),(925,0x31804c0160070020004),(926,0x10007f836c17c09f),(927,0x32a04c0160070020004),(928,3186983),(929,6510305350),(930,0x3b81d60de06d834019e0c6),(931,0xeb05f02f01760ad),(932,3186987),(933,3187007),(934,0x3801b80c806202f),(936,3219733),(937,3252501),(940,3252503),(941,0x4e01b00b803c01800b8048020006),(942,3186971),(943,3219739),(949,3318049),(950,3219749),(951,3252517),(952,3219755),(954,0x9803801b80c806202c0140070020004),(956,3219787),(957,3219805),(963,3350833),(967,0x8003fc16e05f),(969,0x610288124005),(971,56631359135817),(973,0x610288124011),(975,3252549),(976,0x26012008a0420160070020004),(978,7584178236),(980,0xce06201c00bc052024),(981,0x5c8264122028),(982,0x610288124091),(987,0xda061028812405a),(989,0xc205d028812403a),(990,3187055),(992,0xc20540288124028),(995,0xe60610288124066),(996,0xce0570278130018),(997,0xc205a0288124034),(998,0x2700fc0740360170078020006),(999,0xc80610288124048),(1000,5503574038),(1001,0xea061028812406a),(1002,188421),(1004,0x12603300f807603201700a004e01a),(1005,0x3b81d00e705b02b81500a2),(1007,0x1840a204901fc0e206f),(1009,0xde06d82f817609a),(1011,0xff075839c18c0a6),(1013,69826572541994),(1015,0x7901e00dc06a024),(1017,0x198026012008a042),(1019,0x79036813008a04201c00b005202400e0064020004),(1021,0xfe061028812407e),(1023,0x6e828413c098),(1025,8523726939),(1027,0xbd05d0278136092),(1029,0xda067032c18a0c2),(1030,0x6e036c19409f),(1031,0x76832018a0c2),(1033,0xd8062030812008a03501900b0020004),(1034,53332421337141),(1036,0xf80610288124078),(1037,0x610288124060),(1038,0xc205b0288124036),(1039,0x74833018e0c5),(1040,0x6a0308144092),(1042,6912581673),(1044,0x7703ac1940ad),(1046,0xeb06d83181880c3),(1048,0xda05b02600b4017),(1050,32439351549993),(1052,0xf007703ac1980ca),(1054,0xa604701c00dc064026),(1056,0xce06201c00dc064026),(1058,0xee0738308144092),(1060,0xcd05d0278136092),(1062,0x3e01e00ee07383641500a6),(1064,0x1e00ee075835418a0c3),(1078,0xda06702b813c05a),(1181,51682549882911),(1182,0x36016e0a9050026412c088),(1183,0xee07603ac18a0c3),(1184,0x31004e0170078020006),(1185,0xf107683ac138090),(1186,0x4e02100b804401e009004000c004),(1187,0x67027010806e02700f0048020004),(1188,0xdb06783181880c3),(1189,0xdb06783241880c3),(1190,69826370822199),(1191,0x5f02ec16a09a),(1192,0xff06e036c19e0ca),(1193,0xff07583701b60cf),(1194,0xdd05f02ec15409d),(1195,60480052543561),(1196,0x7f83c41ce0be),(1197,0xec075836c1860aa),(1198,0x30a042011004800c004),(1199,62129588461606),(1200,0x7f02d015003b),(1201,0x31204c0160070020004),(1202,0x4e02600b805801e00e004000c004),(1203,7248552027),(1204,0x1dc0eb05f02ec154090),(1205,4026769429),(1206,0xce03e01c00dc064029),(1207,0x3e01c00dc064019),(1208,92365419618341),(1209,0x5e02ec13e09a),(1210,0x10007f82f80ce049),(1211,0xde06e036c176093),(1212,0x338138084037013805c020004),(1213,0x650318186045),(1214,0xed06e036c19a09a),(1215,69825498578976),(1216,0xff07c83c41d60de),(1217,0xef06382fc13c090),(1218,7382851658),(1219,0xf1075839c1940aa),(1220,62129789820970),(1221,0xee07583281760a3),(1222,0x1fe0ef073831c13c090),(1223,2711877),(1224,0xec075839c1b60cf),(1225,7248601124),(1226,32439351549988),(1227,6912958543),(1228,6912811013),(1229,56631426170959),(1230,30789882757125),(1231,32439351549957),(1232,0x7f82dc14c096),(1233,0x1fe0f1073832418c0a6),(1234,3252519),(1235,6912770084),(1236,843781),(1237,6510305340),(1238,0xe906482a40da005),(1239,16040058974),(1240,0x8003fc1bc0b7),(1241,0xeb06f036c18609a),(1242,0x2000f105e02d41520a0),(1243,15704367109),(1244,8523489359),(1245,0x5f02dc16a096),(1246,69825498669118),(1247,0x7f82ec16a09a),(1248,0x10007f83c41ce0be),(1249,69825498406967),(1250,69825498406943),(1251,0xf1077039c1920a6),(1252,69826572435535),(1253,8523497551),(1254,0x4f80fe05e01f80e806c01e),(1255,8523620414),(1256,7584145444),(1257,983045),(1258,8523472958),(1259,0x39c18c07f01d80e006e032),(1260,69825498570784),(1261,0xce05f829c13c090),(1262,0x4001d20be05e02e01520a7),(1263,0x10007f839c1bc0cf),(1264,0xee074039c19e0c9),(1265,0xff05e02ec16e09a),(1266,0xee074039c16e0a9),(1267,0x5d82e016e096),(1268,69826572509222),(1269,6912786470),(1270,7382818886),(1271,0xba03c01c00d406401d),(1272,0x7f82dc16a096),(1273,1884165),(1274,69825901346895),(1275,0xdb05f02ec154093),(1276,0x30a04e0170078020006),(1277,0x4001fe0f1074033c1920b0),(1278,0x3801b80d4048014),(1279,925788),(1280,0x710308178092020),(1281,0x3e01d80d406401a),(1282,12818833505),(1283,0x2000f1074033c1960b0),(1284,0x1e20be05e02d41520a0),(1285,66524144902149),(1286,925756),(1287,60480321019977),(1288,0x3c41dc0ec07383401600a9),(1289,0x6e835018a0c2),(1290,0x5f02dc1520a6),(1291,0xee074039c15e0a3),(1292,0x1d00e705c02bc152088),(1293,0xe705c02dc152096),(1294,0xf1074039c15e0a3),(1295,0x1d00e705b82c0152088),(1296,14228742341),(1297,3187019),(1298,0x7003781a80cc04e0170078020006),(1299,7584178268),(1300,0x2000ff04881e4072035),(1301,876636),(1302,56631157735497),(1303,0x1d00e704881e4072019),(1304,0x2000ff05e02ec1600a0),(1305,0x30804c0160070020004),(1306,56631426097190),(1307,91816133935177),(1308,0x1e20ee0758328138090),(1309,0x7f83c41dc0b7),(1310,0xfe06f8308144092),(1311,0x7103701b00c2049),(1312,0x3801b80c804c019),(1313,45084674809881),(1314,13355335702),(1315,0xbe05c02c014003d),(1316,7584178244),(1317,876604),(1318,0x67031011806e029),(1319,0x30a053011004800c004),(1320,59380205199433),(1321,0x2000bc05b82d41600a0),(1322,69826169856038),(1323,0x1ce0b805b82a4148091),(1324,0x710360184092030),(1325,1941596),(1326,8523726945),(1327,69826572542049),(1328,0x7f035819c0c4046),(1329,0x3a81bc0db067033018409a),(1330,59380808982569),(1331,0xe8073831816e0a3),(1332,0xee073831816e0a3),(1333,0x5a02701300960420160070020004),(1334,0x8003fc1bc06f),(1335,12818833502),(1336,69826572542046),(1337,0x2000df05f02e016009f),(1338,0x1e20ec074034016006f),(1339,51682549882905),(1340,0x3801a80c8052014),(1341,1548380),(1342,0x3601700a004b0244110018),(1343,60480052191267),(1344,0x7103081780b8049),(1345,0x6e033818806e029),(1346,15905603652),(1347,0x4001f20f1077039c1a00b0),(1348,59380540547113),(1349,0x2000f107603a019e0b0),(1350,0x5f82dc12203a),(1351,69826572509278),(1352,6174498869),(1353,16107315309),(1354,56629546901545),(1355,14832246886),(1356,0x2000f1074037c19e0b0),(1357,0x7f83e416e091),(1358,2039953),(1359,0x8003fc1e20ec06802c012206a),(1360,51683153862681),(1361,10134208582),(1362,0x15009101c00d4064014),(1363,7584104516),(1364,0xbf04b80e006e032),(1365,0xd806202440ce047),(1366,0x3a81bc0db0670330176093),(1367,69826169856094),(1368,0x2700b804201e00e0060020006),(1369,0x31804e0170078020006),(1370,7584178212),(1371,0x7f83bc1ce091),(1372,7382818889),(1373,0x710338184092044),(1374,16040058942),(1375,0xf1073832412206d),(1376,0x1d00e606c0354192091),(1377,0xbe05e02ec12e093),(1378,0x17c0bc05802a4140099),(1379,0x10007f83ac1ce0de),(1380,0x10005e02c014003f),(1381,7584202832),(1382,0x7f83c41dc0de),(1383,6510329885),(1384,0x7f83e41bc0bb),(1385,7584145476),(1386,6510305302),(1387,0xff05d82dc14c096),(1388,0x3c01d80e006a024),(1389,0x7503381960c5),(1390,0x7f83c41ce0de),(1391,0x7f83b81bc0bb),(1392,8523571262),(1393,15705358435),(1394,0x1f00ce0570278120078),(1395,0x5d02d806a033),(1396,0x8003fc1dc0af),(1397,0x8003fc1e20af),(1398,0x10007f83b81760af),(1399,0x10007f83c41760af),(1400,0x2000f107703a019a0b0),(1401,0x76834419c0c8),(1402,0x5c02dc13e099),(1403,8523571222),(1404,8523276319),(1405,51681744576537),(1406,0xeb06f03701b60cf),(1407,56631157661718),(1408,0xe705f02dc146096),(1409,0x7f01e00ec06e01a),(1410,0xe705f02e016e0a9),(1411,0x3601920b80548280132096),(1412,0x28806c0260120048004),(1413,3187015),(1414,69825498374175),(1415,0x1dc0eb05f02ec146090),(1416,7382818854),(1417,11208081511),(1418,60480052314134),(1419,14631469139),(1420,0x2600c405c02c0140070020004),(1421,16107864173),(1422,0x7f03980fc063),(1423,88517196365904),(1424,16039862310),(1425,10805797016),(1426,0x1700b00548290110027),(1427,30240126844953),(1428,1548396),(1429,0x6a02d0136095),(1430,0x6d03500d8061),(1431,0xda0610288124071),(1432,0xbe05e02ec14e0a3),(1433,0xeb05f02f01760a3),(1434,0x6f01c00dc06402f),(1435,0xa701c00dc064016),(1436,0xff075839c1bc0be),(1437,12282224793),(1438,0x6a01fc0e2067),(1439,0xf203701a80c804c016),(1440,6174449693),(1441,6509994013),(1442,0xbe05c02c014006c),(1443,0x7103781b009e030),(1444,62129588461641),(1445,0x3241700a9050026412c094),(1446,0xee07603ac1620ad),(1447,0xe807381fc0de03f01c00dc064016),(1448,0x1e00ee07582c415c0a8),(1449,0x16c0b401d80e006c029),(1450,0x6f826012e092),(1451,0x10107883ac1d20ca),(1452,0x3c41dc0eb05d828c138090),(1453,69825297080375),(1454,16108044397),(1455,7248633924),(1456,0x1d40c205102480d8044),(1457,7181451332),(1458,0x7503980d6044),(1459,0x7f03a80fc044),(1460,0xdf05d0270136092),(1461,0xe206c035819c0c404a),(1462,0x1e00ea05b01fc0bc03b),(1463,0x7f03a80fc06d),(1464,0x73037c18e0c2),(1465,0x6f833c1880c3),(1466,0xf1077039c1920c6),(1467,0x1dc0eb06f833c1740a2),(1468,0x19c0ae053828813c090),(1469,6308798531),(1470,0xee073831815e0a3),(1471,0x7782bc1480a3),(1472,0x6f8284138098),(1473,0xf204901800a4048019),(1474,0x7502d80da036),(1475,0xb605402600f2039),(1476,0x71030814405c02c00f007000c004),(1477,0x1d40b403881bc0ce034),(1478,0x1d00df06c033c192088),(1479,0xde05e02d814809e01a),(1480,0x3e01d80e006e026),(1481,17047437407),(1482,0xb605a02a00f2039),(1483,6308978710),(1484,14631469151),(1485,0xda05a01840be034),(1486,6912884786),(1487,15436775523),(1488,6308831299),(1489,0x2600b004201e00e0060020004),(1490,53881573171253),(1491,0x7f03500bc03e),(1492,6510329873),(1493,0xbc05b029012802e013),(1494,0x2600b003801800a8048020004),(1495,7181320242),(1496,0xfe04e02600fc07602c00e004000c004),(1497,58830784970802),(1498,0x7f01d80e006e016),(1499,0x1e00ea06401a80c2051),(1500,0x7f035819c06e029),(1501,0x93019807003601800b8052008),(1502,0x10005f02f0160021),(1503,0xce04e02100a404e01e009004000c004),(1504,0xce05a02b813c034),(1505,53882177216562),(1506,0x2000f107703b01a00ad),(1507,0xe6033013809802e0160078038004),(1508,69825297080351),(1509,0x3f81bc0ce04e01a80b005201e00e004000c004),(1510,0x6340b6053021008800c004),(1511,7248437284),(1512,0xf107583a01ce0c6),(1513,0x75037c1960c5),(1514,59378191736873),(1515,66524413337641),(1516,62129789739085),(1517,0x6e036c19e09a),(1518,0xee07603ac15a0a3),(1519,69825498677327),(1520,0x6f01c00bc052024),(1521,0x7c03a80f0063),(1522,30789882683409),(1523,0xba05702b01560a7),(1524,0x29604e0170078020006),(1525,0x1e00ea05a01fc0de034),(1526,0x1e00e605a01fc0de034),(1527,0x6d02100b004401c009004000c004),(1528,0xf907883601920b8),(1529,0x30806101d80d4020004),(1530,53332488478751),(1531,0x37c1b80db06502e8138092),(1532,0x4800fe0610278078038018),(1533,983136),(1534,6308454419),(1535,6308405267),(1536,0x1fc0c204c01700b003c01c00c004000c004),(1537,0x1c40c205e027012405c02c00c804000c004),(1538,0x6102f013c092020),(1539,0x31006102f012405c01e00e0060020006),(1540,0x5b01e406a005),(1541,0x7c03381840ae04f0248120078),(1542,0x67030815c0a804f0248120028),(1543,0x3001740b404c0160070020004),(1544,0x3f01c007c032008),(1545,53331616145416),(1546,17047691390),(1547,2039904),(1548,11275272232),(1549,6577414194),(1550,0x6883381960c8),(1551,434221),(1552,483373),(1553,0xce03e01d80e006e029),(1554,0x28a04c0160070020004),(1555,0x7f03081780b803b00e004000c004),(1556,0xfe06f0278124052019),(1557,0x6d03180f0070035),(1558,0x6200fe04e01f80ec020006),(1559,6510043165),(1560,0x3f81bc0ce06102f80d405802900e004000c004),(1561,98966449619093),(1562,0xbe05c02dc15e0a3),(1563,0xee073831816e0af),(1564,53332622811168),(1565,0x6102f014009c02e00f0070030006),(1566,0xfe03b01c00dc064019),(1567,0x71030817809201d),(1568,7583785013),(1569,0x1dc0e8073832416e092),(1570,0x21204c0160070020004),(1571,56630218137668),(1572,17046683768),(1573,0xfe05a02a0076035),(1574,0xd806002881380980480148070020004),(1575,0x65832018a0c2),(1576,13624737989),(1577,0x30807103080ec020004),(1578,6644547654),(1579,60480052510790),(1580,60480052510793),(1581,0x3e01e00ee0738320150047),(1582,0x2a204c0160070020004),(1583,0x4c00e003801600a4048008),(1584,69826572542014),(1585,69826572173359),(1586,69826572148783),(1587,0xea07301fc0e205e),(1588,62129588052009),(1589,0xea06a01c406a029),(1590,13624737991),(1591,0x312052019004800c004),(1592,0xfe05d02d813807e03b016004000c004),(1593,16712073328),(1594,0x7802a00da028),(1595,69826371084367),(1596,0xf107583a01ce0a6),(1597,884741),(1598,0x3c01c00d4032013),(1599,4899495958),(1600,0x3801b80c805e016),(1601,0x5f026011c07e02e0160070020004),(1602,8523751527),(1603,5503361059),(1604,0xce06102b813c060),(1605,0x144025812008a042),(1606,0x6301e00e006a024),(1607,0x5f02ec15a09a),(1608,0x61027811806e019),(1609,0x73033818e0c5),(1610,0xdc06d832817609d),(1611,0x6702380b804401e009004000c004),(1612,15906717853),(1613,59380808982573),(1614,0xce05b02b813c036),(1616,0xf0061028812406d),(1617,0x1f20e9073833818e0c2),(1618,0x10007f83ac1ce0be),(1620,0x185031804800c004),(1623,59380205002793),(1624,0x7f83c41ce0b7),(1625,0xee07603ac1760af),(1627,0x7f01c00dc06402f),(1628,0x18803f81380700370190078020006),(1629,0x7c8308144092),(1630,0x3b41d60cb05f02f017609a),(1631,0xb805b82bc152096),(1632,7248240693),(1634,0x1dc0be05782a81520a6),(1635,0x1dc0e705f02bc1540a9),(1636,69826572460111),(1637,69825498677280),(1638,0xf007782c41580a8),(1639,0x10007f83b81760b7),(1641,7248388165),(1642,0x5f02ec16a0aa),(1643,7181131829),(1644,0x29405a0270130096045),(1645,0x29406f02d0130096045),(1646,51132458672198),(1647,0xfe03801b80c803e019),(1648,0x23403a00f0070036015),(1649,5167816745),(1650,0x7f01c00dc06401f),(1651,0xee073833c1960a6),(1652,0xc281fc0de06b0170078020006),(1653,0x6102d814806e019),(1655,0x31a063011004800c004),(1656,69824491937865),(1657,0xff07582ec15e09a),(1659,0x2600b005001c00c0040012004),(1660,0xf1077039c1520a6),(1661,0x1dc0e8073831815e0a9),(1662,0xa801c00c205f02e0130090020),(1663,0x5f02dc12c027),(1665,0xe605f82a014e0a2),(1666,0xff07703781760b7),(1667,0xff07883a41bc0be),(1668,0xff075836c19e0be),(1669,0xec075837c19e0ca),(1670,0x1d80eb06e036c19e0ca),(1672,0xf107603ac1b60cf),(1673,0xc200a0030009),(1677,4899495972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2438425,get4 yy_s2438425 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2438425 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3264fc69b15d1 0x10cc2f44ca7877a 0x13940ad89649957 0x139627485a90b56) (w 0xe0c1d4874b1465 0x19145284cad86fa 0x32d610185e494a3 0x14345e64cc38be6)) (q (w 0x33462e286d2979b 0x1bbc32083811465 0xa646314ced8dd6 0x33d639787c498c7) (w 0x34061c7839100e9 0x37a687c2610c51 0x340c18d40df8036 0x24fc6274d03863a))) (q (q (w 0x20f6368883c989f 0x1b0a68ac62f0c29 0x89c1f44d1785b6 0xdc40e0816503b6) (w 0xcf4181831906de 0x253a68cc06f075a 0x34661d68d1902ce 0x21944f485ff10f9)) (q (w 0x11ba68ec9eb0852 0xbe268fc46d1926 0x216a690c5cb0d9e 0x2fd44b24d238db2) (w 0x273c32386450cea 0x2b3c3758a5d005a 0x15fc40b80990fae 0x2d5c2ff8c4e9a4b)))) (q (q (q (w 0x1b1c362887910ae 0x18cc0e7865510fa 0x172c52e8c850c5a 0x1b642048bc10b8e) (w 0x21c04280890a3a 0x313e2d980a9014e 0x2bfc693c4f30b5d 0x25040c481811a53)) (q (w 0x19d403089630f6a 0x2b3c322802d139e 0x172c13d8a5d190a 0x205c04c87d70b8e) (w 0x155c4364d2b8b66 0x149c36c85071866 0x313c69584091556 0x22443885a110d2))) (q (q (w 0x41c37b8087010a 0x25e41a2885c9867 0x315c0718673025a 0x2dec555852d0bb2) (w 0x28c04c87d70812 0x6245594aab814a 0x19cc4e78727189f 0x315c28585090546)) (q (w 0x1f5c293852d0bb2 0x2c92695c8170132 0x17fc43e89e906a6 0x34ac21488651582) (w 0x28c0e581cf10ae 0x21c42d985d1014e 0x2aac2e58d23038a 0x30cc42988690b66))))) (q (q (q (q (w 0x21c24f4c8710afe 0x27a64f4855f1a4a 0xc8c0968a2f10a5 0x91419988569557) (w 0x36c3d6820b1782 0x4b409780bf020a 0x2241918a2f10a6 0x2940518087010a)) (q (w 0x15fc4384a2f814e 0xbe40e787aa9583 0x31c06d8bc10f57 0x2140448127025a) (w 0x2c9605280a3010e 0x1c8c43e86651281 0x172c31681c90d8a 0xc8410288570b8e))) (q (q (w 0x2c944298afb10ba 0x19541cc82a50312 0x142407186fb0dfe 0x14b436686d10a16) (w 0x102420e8a2f0a4e 0x11b423784210802 0x28c04c87d700ce 0x21d440b80a9014e)) (q (w 0x2a9a517c9e91582 0x199c33289410e4a 0x1bec40b80990fae 0x2c962f8887d0812) (w 0x30ce2ef8a6f0641 0x21746198b2508cd 0x28c07680eb01ce 0x38c43a8ac10152)))) (q (q (q (w 0x34960e78d20964b 0xd042338bc10812 0x21c04280891866 0x4b42fc88570152) (w 0x28c0528127018e 0x36c6928bc09867 0x21c042808910d2 0x1ac3914d25818e)) (q (w 0x199406d89411782 0x2dec37d88690cce 0x217407980f11a4a 0x214c09380c71866) (w 0x2143eb8089164a 0x2940518099010e 0x17e442b8ac1102e 0x38c43a85f110fa))) (q (q (w 0xc8c19b8a7c964b 0x29405180e3164a 0x21d451785f910ae 0x7243914a7d93d2) (w 0x10bc20487a70b96 0x142c284866508ce 0x14a437d84210d9a 0x215c43e8a7d0a5a)) (q (w 0x2b0451785f90be2 0x2a405187d70882 0x28be4f48875102e 0x172c53ec1cf1a45) (w 0xccc53c4b258812 0x1b640638bc114f3 0x2140448b250a3a 0x2c964f48a97010e)))))) (q (q (q (q (q (w 0x78c1028b3f10b9 0x22436c85ed1782 0x2c9442b8087010a 0x108436686d110d2) (w 0x1bec32a852d0a52 0x2c964f488751582 0x4bc09680bf0209 0x2940518aaa967f)) (q (w 0x2f043d5812c9557 0x147436c80c701ba 0x149c00d84010da2 0x19542f184210872) (w 0x2a5c56088690df6 0x21c04280630112 0x38c55580a50146 0x28bc4f48875164a))) (q (q (w 0x1bfc1cc89ba8f57 0xe6407189ba9557 0x30ce5608b250dfe 0x1f5c078830918dd) (w 0xb9417c4c6f902e 0x1c9c19981cf015a 0x2f041028c8710ae 0x31bc42e8c330bda)) (q (w 0x250455984210846 0x1f5c0448cf10a4e 0x205c04c8087010a 0x1bec15286550312) (w 0x28bc4328b250dfe 0x2b64f488751582 0x102403580c70a39 0x72c07a85cb066a)))) (q (q (q (w 0x250455987230eb2 0x108e40b80990fae 0x147442b80c714f1 0x112443e84090be6) (w 0x2f0421184bf0cca 0x214044885d1866 0x1bec1528189010e 0x28bc43288690dfe)) (q (w 0x21d43d58a971582 0x142c36886cd13d2 0x2c9405685230a12 0x31c5528bc08847) (w 0x4b4093834d06a6 0x108c18380ed10a6 0x2b0437f80ad0da2 0x28c04380850112))) (q (q (w 0x2b659280e3014a 0x49e1d286670e01 0x2172211cb31041d 0x1c0616f82e1151a) (w 0x1c8e1f883b3072d 0x1eae05380a51461 0x29c3168633153d 0x52c2ad49e98152)) (q (w 0x2a363d984f2945f 0x1b1a54fcc5d09e5 0x2b44404aa58e32 0xb8c12781ba815b) (w 0x1cec51987270e92 0x2b0640b80990fae 0xbf61c2896b05f9 0x205c56081e70e4d))))) (q (q (q (q (w 0x25ae3eb80990e76 0x1baa560c5650dd5 0x18cc2e44b258c8a 0x317638c89e89867) (w 0x8f2637c14b06e9 0x69c2d54d258696 0x3a40d381149a57 0x178c118860a9a5b)) (q (w 0x122c2aa4d2f8bda 0x12f426586ac9a63 0x34ce1a18b04897b 0x34d607585930a51) (w 0x34de33383a50df9 0x2a1a69cc1c106ed 0x2a1e05480a70d0a 0x1bac238862d0c45))) (q (q (w 0x6242944d3b8a86 0x53269fc6ff1a7b 0x15944b14d418032 0x16245164d438ace) (w 0x36c42d4d458a0e 0x98a6a3c0c705ee 0x21c03287ad0296 0x64130814c9a93)) (q (w 0x352604280631a92 0x91c12281bd03bd 0x91c0de82449a97 0x76a6a6c0a70146) (w 0x158c5154d4f837a 0x354e0f081c29aa3 0x160c6024d558416 0x128424d85b0980b)))) (q (q (q (w 0x1ce616f87389aaf 0x171a6acc2751805 0x2a740564d5b8b66 0x35760e285c8815b) (w 0x301a6afc6d910d1 0x79418683a5074e 0x3343a7875112ba 0x1fbc17c815f17fe)) (q (w 0x215c42e81cf05be 0x2643eb8353068a 0x2146af8bc1102e 0x2e840838089010e) (w 0x2a74440852f10ca 0x1d4643880ad0afe 0x31c1f48aa90249 0x28c3f782f906f2))) (q (q (w 0x2aa616f80a7014a 0xfa409283791a8d 0xc34188839901c6 0x73c42b823d03c6) (w 0x28c16f8aa9038a 0x2a7444080a7014a 0x21c0428d5f1782 0x3472554c7510112)) (q (w 0x91c11e887503c6 0x301e05380a314ae 0xbe40d9815f0e51 0x1f5c0e281df05ea) (w 0x2145e0881700ca 0x291a394c089010e 0x73c43082f5075a 0x1ca460388571896))))))) (q (q (q (q (q (q (w 0x2f0437b80a7014a 0x22404380851abe 0x313a394c8710afe 0x272c2948727054a) (w 0xb9417189cf0df6 0x205c04c87d70da2 0x2172523c8710afe 0x41c3a88aa90e52)) (q (w 0x14bc4328ba1148e 0x357c5e080ad0afe 0x21c40448087010a 0x1f5c60f85d28e53) (w 0x357c5e088710132 0x25740448087010a 0x21945d088170fae 0x21c4056857f0a5e))) (q (q (w 0x21d40718a1a8ea3 0x2ffc5fe8a2d017a 0x28dc43a40bd8a16 0x16e40ef8a57047a) (w 0x215c05e87510366 0xc8c194833310ba 0x15fc5d08a470e52 0x194056852f10ca)) (q (w 0x220443880a70146 0x2146af8bc1153a 0x2b64348089010e 0x2941a183ad07d1) (w 0x34dc4a040bd814e 0xfbc42e870119be 0x15a41bc8963017a 0x18ec4ff871d0dda)))) (q (q (q (w 0x29404c87d70d4e 0x2d0c37b8817014e 0x2f044388335183e 0x22404380851abe) (w 0x32e2380ca9d1102 0x2174394c2df19be 0xde42b480bd12c6 0x2643eb86ed0dd6)) (q (w 0x21c45a18335102e 0x205c04c87288ea3 0xa845884729866a 0x7d251bc6750dfa) (w 0x11142e585d90396 0x1bfc2798c11088e 0x25040d385850b5e 0xde443a8c2b146e))) (q (q (w 0xd0c1d680bd160a 0x1ed43bb872910ba 0x1914030873f12c6 0x2643eb87010ea2) (w 0x307c5a18215102e 0x21c40568853066a 0x21c0428d5f1782 0x2f654e88810112)) (q (w 0x1cfc3cc8afb0751 0x2f7c37d85690992 0x1fc040858313aa 0x21845a18c1f017a) (w 0x214c43880990fae 0x2146af8bc1015a 0x21f2040c089010e 0x21743328a1f0be6))))) (q (q (q (q (w 0x27d45ad86fb10ea 0x21c405380a30b06 0x31940648944817b 0x21f417c8d1b0366) (w 0x17cc0e281df10ca 0xd0c50f8a570bf2 0x28c04c80650fae 0x214c19a8817014e)) (q (w 0x357c5e082e1015a 0x27140448087010a 0x2a744408081017a 0x2cc3ec470190e2) (w 0x2504559875f134a 0xc3c5c88579166a 0x21741cf8b5b129a 0x205c04c88750e02))) (q (q (w 0xdec4e282e1042a 0x2146af8bc1066a 0x2b44298089010e 0x2a744408081017a) (w 0x28dc4fc437b90e2 0x271405e837b17e6 0x205c04c87d70102 0x2146af8bc110e2)) (q (w 0x25aa040c089010e 0x9f406580c90c66 0x1b441fc82f505f2 0x16cc3d486f71896) (w 0x127c0568853066a 0x73c54e8881134e 0x2f0404088571512 0x22404380851abe)))) (q (q (q (w 0x69c2c285ae817b 0x17543398bcb09e6 0x25743da83f51a36 0x1b4c519806105ca) (w 0x2d0c60f8c85190e 0x21c440b80990fae 0x127c2d980ad10a6 0x215c54481cf134e)) (q (w 0x2146af8bc10102 0x2f605e8089010e 0xbe436980c919dd 0x1cec64381cf102e) (w 0x2d0c040885719c6 0x2b44298335183e 0x2146af8bc110e2 0x2a744408089010e))) (q (q (w 0x21921bdc7d70132 0x18ec68d887d157e 0x1b3c1728caf0e4e 0x338c643873b06f6) (w 0x2643eb8b43183e 0x215c0e78871102e 0x2146af8bc10102 0x2f443a8089010e)) (q (w 0xfe406587f6817b 0xbd417c827d093e 0x1b343688caf0b96 0x20442b81cf017a) (w 0x1f5c0568853066a 0x2f0454e88810132 0x22404380851abe 0x2b634289c68103)))))) (q (q (q (q (q (w 0x17b42ba842115f5 0xe64390868f0e26 0x78c0408885061e 0x216c36b8880817b) (w 0x17b2065c327065e 0x1b44522837b956e 0x221406581e3017a 0x189205ec0ed0102)) (q (w 0x123c329868f1a92 0x15d443685570aaa 0x1084219852d15aa 0x214032808900ce) (w 0x2044428871010e 0x221224fc5d1152e 0x26821bdc08106f6 0x2b41bd849f01c6))) (q (q (w 0x2c12056c081110a 0xc8c19b88570772 0x127e1dc8a1486f7 0x215c0f18081110a) (w 0x21456180fe8e03 0x20444283b90642 0x270454985c88e43 0x1c841bc83dd191a)) (q (w 0xdec083883510c2 0xc6419e8bc1039e 0x78c04088850772 0x1c040448087010a) (w 0xdec54d888086f7 0x1ab21bdc081110a 0x33d433d47018c5e 0x4342d784bd0e43)))) (q (q (q (w 0x21c440b809901d2 0x205c04c87208e53 0x16e40da85c88e43 0x1d462028438836b) (w 0x1e0416147d98c46 0xdec05e885c8f03 0xdee38a8a86817b 0x11c4348a7d0441)) (q (w 0x1b242f98857066e 0x1a1405e80a9014e 0x204442837b1102 0x88604088850e32) (w 0x28ac139856b1631 0x21c404c87d7156a 0xdec3ec887886f7 0x11342248047081a))) (q (q (w 0x195414d85e30842 0x110404486ad0d66 0x19c329887109de 0x88443e863b00ca) (w 0xc4416f8d228fb3 0x21c427785d10e52 0x1c82394c0cb0c1a 0x21c422684c91a5a)) (q (w 0x1c8439488688e43 0x2f42e880810196 0x21f431d887109de 0x34ca390c60d0442) (w 0xa6c39047298772 0x1ca442e86ad0d66 0x21c42778081110a 0x1f64305887d0c76))))) (q (q (q (q (w 0x1c8636e84410442 0x103432e837b0d65 0x21c42778a490d5a 0x182c10a887d0c76) (w 0x1b7422082210fb2 0x216a1bdc72110f2 0x77a32ec8350dae 0xd546a682470dae)) (q (w 0x29c05180650bee 0xecc32e88608e43 0x221454d885d0196 0x220439088570102) (w 0x31a45e0465d86f6 0x32941f88879069e 0x29404380850112 0x2044428717014e))) (q (q (w 0x21f432e872110ae 0x8861bd88810442 0x15dc28385630a85 0x101c245847110da) (w 0x21404484130866 0x278a1bdc871010e 0x70410786ed06f2 0x12343128d4917ce)) (q (w 0x21f441c86530c76 0x178c5ba85ed0bf2 0x21c032808900ce 0xdec04088850d1e) (w 0x15d455180c480cf 0x20d443089770296 0x2a5c1028c4310ae 0xc4232ec5e50ba2)))) (q (q (q (w 0x1ca6076872185be 0x1974430859b1a09 0x11bc42b8515106a 0x217405685df040a) (w 0x28c03384210e52 0x88443280bd0152 0xcd404088850d1e 0x21c04286d91782)) (q (w 0x19e36a88810112 0x307c2dc85b717dd 0x73c17e85cb0b9e 0x8143d688570156) (w 0x2643eb80ad0416 0xcd41108865102e 0x28c394885c8147 0xcd41bd80670812))) (q (q (w 0x21404486d91782 0x88443280bd010e 0x348a033c6d51102 0x2f442e80cb0e52) (w 0x1a142f886c48147 0x31a42e4887d0c5a 0x20444280a9014e 0x1b645e081cf0b6a)) (q (w 0x28c056820510ae 0x214044806710f2 0x21a41108865010e 0x1e8c3c382c280cf) (w 0x1e0c33182c28147 0x13bc52c89630d5a 0x16cc04c87d714a2 0x1762054c63b10e2)))))))) (q (q (q (q (q (q (q (w 0x4541fa80e903ea 0x19844fc81a7081e 0x16cc2e388170cc6 0x28cc3a089d10396) (w 0x1ccc02580610f46 0x1f5c04c8c1f12c6 0x2a2443883351686 0x2b631d806710ea)) (q (w 0x2b42ea83f5081d 0x2643eb80610f46 0x307c2d9863b0b8e 0x21c403388751686) (w 0x21841bc87aa8133 0x26424e89fe815b 0x307c2d985c70152 0x21d45a1863b1512))) (q (q (w 0x21c0428bc100ce 0x1b6444088710112 0x1eaa033c8690daa 0x1bb443083790e32) (w 0xecc38540999982 0x2f633f87190153 0x2f0462e809910f9 0x21c04280890db2)) (q (w 0x19c43e8081110a 0x10b4648406790d2 0x2a22065c9f90133 0x27a443e40e98c76) (w 0x45604088850c76 0xd4429780db0e6d 0xd460fe83188443 0x221441a80ad0dd9)))) (q (q (q (w 0xfca056c1150102 0x29403280630e46 0x2b442b4063814e 0x19c429806306a6) (w 0x21c0428bc11452 0x18e04088850112 0xd34032cb2907e5 0x29c052811500c6)) (q (w 0x18e440806710a6 0x21f2056c2610c49 0x18c04088850e32 0x18ec6608860822b) (w 0x2146af8bc1022a 0x2d121bdc089010e 0x29c052837b0766 0x45431d8081110a))) (q (q (w 0x31c28e8868814b 0x2f5417c884d0812 0x21d454b88790d1e 0x32bc54484230b6a) (w 0x73c41a82df10c2 0xd141ee885710ba 0x29419183d506a6 0x1a9c31d8d5f1782)) (q (w 0x21c0428089022a 0x19c4298081110a 0x6fc0ed406380c6 0x18e54e806280cf) (w 0xbda040c58313e9 0x6c0a6408586fa 0x2261e18318810f 0x15e4052c5630b51))))) (q (q (q (q (w 0x4561cf8b90814f 0x276a0dfc01516f1 0x54422437b80c6 0x19760318013002e) (w 0x1972007c0c3001d 0x5c3e3472393c2 0x1ca603180150026 0x1d0623584cf08dd)) (q (w 0x322a3c3c2af17cd 0xd0c65f43f787ee 0x1eb63448cc28f57 0x2dda3ebc5bb14c1) (w 0x16d468a47d989be 0x205e4008bc68fef 0x2efa429c09d1561 0x1bdc14f48578072))) (q (q (w 0x216e01d8c96853f 0x32b2084c0270211 0x2ea4276485d870a 0x21860508c4c89db) (w 0x1a7634e80950d3d 0x1a7e031816700e9 0x2d92432c6351935 0xbb414f48698c1a)) (q (w 0xc610a8030853f 0x6fa438c2e713ad 0x21d615b81bf80c6 0x91a43cc04f0489) (w 0x6744c1487d809e 0x18b43118b5c9103 0x11b4255841c910b 0x25ae21f894588d6)))) (q (q (q (w 0x2ba24d0c2b90d41 0x67c43a49c78d2e 0x18c12f896893af 0x2786100831893b7) (w 0x15540b584b10ae5 0x14024f4ca210aba 0x15ca514c4cd0946 0x15540b58a45895a)) (q (w 0xdba523ca290aba 0x116c25b4a5784b6 0x1c7c482445588aa 0x231c5c588c28e3f) (w 0x18c009800c94c3 0x2a1e061814c94fb 0x231a544c63b11d9 0x1bc2b94a938c76))) (q (q (w 0x15540b5814c952f 0x2d4c4504a9b8aba 0x2aa60e788a2953b 0x22da558c4a7091d) (w 0x2f0255bc8b905ce 0x10e255fc68b077a 0x16d45b14ac38916 0x1b5436b88bc968b)) (q (w 0x2d8e10481c296a7 0x150c15284c51449 0x2f025b2c6ff0df6 0x10a43eb4b778776) (w 0x28cc3a4824a96f3 0x6f466281e09717 0x2f1e2aa88be977f 0x90a5e5c4711309)))))) (q (q (q (q (q (w 0x2e409b4be783fe 0x2fbe1008a148173 0x2fce0cf81a10635 0x22e2603cc85118d) (w 0xd1c5f94c2b92c2 0x13362668c1c97e7 0x2dda60ec19d0189 0x1a2c3844b77877a)) (q (w 0x158c4a988be9887 0x61c6704c4b8abe 0x2afa626c5490a86 0x2f1a55fcacd0572) (w 0x289c30a853f0abe 0x230c2dd86311766 0x1a6426c82e7118a 0xecc5e088b90d2a))) (q (q (w 0x231c32a82b9077a 0x1034224453f957e 0x1cd402444eb89d6 0x27e4226873b03d2) (w 0x25bc07984ef09d6 0x17b421084351176 0x208c5c8830f03c6 0xb9c25c88590fca)) (q (w 0x13ac67b844c978f 0x492275c8590fca 0xc5459f80e30a2a 0x17b40f182330db6) (w 0x13bc2754c4f8bc6 0x313c21084351176 0x2e54196832f1112 0x30bc1738223178e)))) (q (q (q (w 0x23045e088b918a6 0xecc1dd83d507b6 0xe6442c87e5077a 0x2d4c4648abf118e) (w 0x13ae45b853f0e12 0x33644628a610fed 0x15a42b18c4b0b8e 0x230c4ff85b30c76)) (q (w 0x231c6298a230972 0x23045e087e510b2 0x13ac55f83bd0776 0x7b40f881d289d7) (w 0x13ac1d988b88a7f 0x2e7446144eb8772 0x141c1d988b905ce 0x13ac5bb8595117e))) (q (q (w 0x2f1e1dc88b6957f 0xecc3c34abf957e 0x18ac4148abf0bda 0x2ddc26b84db0e0e) (w 0xb9c5d74abf89d6 0x22fc28383b31172 0x23142758b770b2a 0x22da55fcbc7157e)) (q (w 0x17fc43c4b77865e 0x2f1e33488c490f3 0x312e55f8a051195 0x2302627c14306e9) (w 0x163c2b64c4b9896 0x258c3dc89410b0a 0x29440b182790e5a 0x18cc51586710b92))))) (q (q (q (q (w 0x2a1a3dcc5b51496 0x1a6c3894a87832e 0x74243826498bb 0x1354202848c9917) (w 0x326e1588262992f 0x32b6031867f1471 0x5400980170f75 0xacc1314cb980c6)) (q (w 0x156a65fc6290c46 0x1cc0ef4cc38ade 0x16cc0e785ca99c3 0x6ae0d081aa99df) (w 0xf141b782b30e25 0x17a444085e499eb 0x3032440c063063a 0x3402606c063002e))) (q (q (w 0x7b448e4cf780c6 0x21d41904d0191aa 0x165c5724d158e16 0x302a572c0630b2a) (w 0x77a605c063002e 0x16d46194d1d851a 0x15c42b780749867 0x10c2f54d2380c6)) (q (w 0x6fc0098017002a 0x10d42f54d2d80c6 0x35262f886871a8f 0x7444c9827d05e9) (w 0x9640a180749a9b 0x357e031836f06e2 0x1d26b0c27d07c1 0x18c4c1407580c6)))) (q (q (q (w 0x136031804c9307 0x2632028c06300a1 0x18c4a1498d80c6 0x25a603189689287) (w 0x4a00bc063002d 0x18c00a401380c6 0x28e60318a38802b 0x2d62587c063161d)) (q (w 0x18c0064b5980c6 0x1a043418012801b 0x358e12a836e80c7 0x289637e89d51449) (w 0x35961c6838b00e9 0x526b3c69b0e15 0x350c676425d84ba 0x27542c789f91282))) (q (q (w 0x350e63282230dfe 0x88c63889f919d9 0x199463b4c718746 0x31946a18c7118ef) (w 0x33b6414878698e3 0x15540a1848300e9 0xe4c03a4d438aae 0x1a2c53e4d69872a)) (q (w 0x1c2a6b5caef0e16 0xd144f34d6d877a 0x33a63388ce89adf 0x10e26b8c1db0605) (w 0x8343914d73899e 0xcfc4f04d758bca 0x35e634a87129aef 0x11e427084ab080d))))))) (q (q (q (q (q (q (w 0x35ee345887488f3 0x32fa19fc33f1609 0x1c643874d7d8916 0x1dbc39d4d7f8d0a) (w 0x1a4c3488a7c9b03 0xed453e831c9b07 0x36161db837b067a 0x137c0d082b90029)) (q (w 0x4c00b87fa9b0f 0x17cc4408d329b13 0xdc26c5c2050686 0xd0c50d4d8d875a) (w 0x364643a85e89b1f 0x351a67cc68519f1 0xb3c11e4d478d32 0x36561be87a49b27))) (q (q (w 0x9926cbc75d026d 0x66c1bb81ab0506 0x2d0c0c182be9b33 0x367638c870a9b37) (w 0xc0a6cfca2108d1 0x75c5f34da183b2 0x11a4251840697cf 0x1a0c53e4da38822)) (q (w 0x2b6c2ad4da58d02 0xd140d84da797b6 0x9126d4c3eb07de 0x17226d5c2db0be6) (w 0x546c44dad8c76 0x7ac33685d69b13 0xe6c1ce89409b5f 0x1c403983969b63)))) (q (q (q (w 0x65c06181049b67 0x6740cb83769b6b 0x250c67b8c4e9b6f 0x28e26dcc6250c92) (w 0x303a6ddc0750906 0xb7c4b644998932 0x2424524890a92db 0x173a6dfcd0f1b7b)) (q (w 0x28846df4dc196ba 0x1bfc5b34dc38812 0x371e2ba83991b8b 0xecc2048d0f0aaa) (w 0x372e16a82929b93 0x24bc4588a65118d 0x15fc4b885ce9b9b 0x37145ae8c4b16ce))) (q (q (w 0x15fc49149718732 0x17e436c89709b9f 0x18140ea8dca92e3 0x1d4244840912e2) (w 0x7423d84190286 0x2f6c1b683691b92 0x13824b8c3b31b86 0x2e9a34ecd0f0d3a)) (q (w 0x17d434e85750732 0x288420d84ab08a6 0x25c41d9801d083a 0x24a421488fc8d3b) (w 0x24dc2bf8920974f 0x37262bf891c9b87 0x2e9c3eb4dcb990a 0x374649b8929125e))))) (q (q (q (q (w 0x319e6e88c6716cd 0x1a764b886d50d39 0x22d45b78caf1195 0x70c0e285ca92e3) (w 0x71457185ca9ba7 0x1d420482d90526 0x375e3198cae9bab 0x122420c85f11ba9)) (q (w 0xdb400e855508f6 0x1a745ed83690286 0x10241d98dc686d3 0xda61b484d71a1e) (w 0x21a446281cf115d 0x16542ac469d8b96 0x1c40a6855a9bab 0x288400c801d083a))) (q (q (w 0x22aa6ecc3690126 0x16ec4834d019a02 0x2d2445d4ddb9212 0x10626eec8c3118a) (w 0x18cc5ea4ddf803a 0x33045ea88a29bc3 0x378e2f885f916ba 0x171a501c2e11405)) (q (w 0x2b8c38c8de596ba 0x1b6427587091bc6 0x155423d84d91bbe 0xda4204859512a6) (w 0x28d448044eb9bb2 0x5345ed4a35925a 0x7400c841900e2 0x5326efc09306d2)))) (q (q (q (w 0x3214476416782ce 0x25846f1c8f111d2 0x35562fc8d549bcf 0xa7c4518dd711d5) (w 0x1cdc07f831c9bd3 0x2d9c6f481fd0686 0x312c6aa8ae30032 0x1bc0b282670db2)) (q (w 0x645ed814d02ce 0x99e0498095079a 0x12243118d870aa9 0x13ac6ef846104ce) (w 0x99e20483691bb2 0xda60d081990ab1 0x118615c82b10c49 0x1bf46e1865f1b91))) (q (q (w 0xebc00a44eb8dfe 0x361e2ba8dc49aab 0x37661e283c70029 0x374a6efc25b0385) (w 0x10642298b7d15c6 0x10246d3814d00e2 0xae4048801d0032 0x374e23082b1056a)) (q (w 0x37ae0d081990aad 0x99c6f58dd30029 0x99c6f58d549ba7 0x12ac36342679ba6) (w 0x117c255841e9ba7 0x37be64289349bdb 0x59a6f8cb5d0dd9 0x71411e40c18182)))))) (q (q (q (q (q (w 0x37ce04a85a082cf 0x15541dd8df58122 0x292449b4df79442 0x25844714df99266) (w 0x4c424841c9bf7 0x4c4104849802e 0x37546ffc0171bfb 0x375651089511092)) (q (w 0x3754700cd870aa9 0x28841b483990812 0x2126424855a9bab 0x380e4758a4911d9) (w 0x37dc6ea4e0592c2 0x257a6eac3af04ce 0x18cc5b04df783da 0x5c703c0130fa6))) (q (q (w 0xda420489511c13 0x10247004e0b9442 0x37547058a210732 0xfc6814dd584ce) (w 0x340e2ad814b0dc6 0x3712700c013003d 0x38362ba8e0b8812 0xa4a0e3c5f7038d)) (q (w 0x7146e04e0f83ba 0x1c641ec83d10526 0x9ac0a080750e12 0x13642018095011e) (w 0x10242aa8adb094a 0x13fa6e0cda704ce 0x3822708c45f0956 0x6646e085950776)))) (q (q (q (w 0x370613384091b4e 0x22e4532c63314c9 0x38264b088eb1146 0x10e2709c0c301fd) (w 0x385e2298e158802 0x38662f88c510aa9 0x15546f485ff18a1 0x386457186d91896)) (q (w 0x10246c3840916ce 0x37a66e08dd50732 0x232a70cc6d91c11 0x230a70dc8df0652) (w 0x36544644bc7978e 0x38764778931126a 0x17e470fc6d912c1 0x1024701855518a2))) (q (q (w 0x380c2758b669c07 0x22e2701c3990812 0x388e4b08e219552 0x380c2ba83991c15) (w 0x37066ea8dc11bd2 0x375656d8403011d 0x37542aa83b31c19 0xe646e08da70296)) (q (w 0x267c3f64dc184ce 0x23ac31888ec933f 0x16602c87dc9bd3 0x247c46a8df71155) (w 0x232a6fbc921123a 0xc44594beb97d6 0x1972701c8ef1272 0x1e944854e0b8d46))))) (q (q (q (q (w 0x135c5174e259212 0x37542aa4e278026 0x1bfc3fd4dd592ee 0x38ae15c86229c53) (w 0x1552424ca211091 0xda471588490fb2 0x37bc4954e2d9442 0x11846e04def9272)) (q (w 0x38c65e280749c5f 0x38ce2ab813106c5 0x1c1c312824906c1 0x312c04b837d1c66) (w 0x32e400b80130db2 0x38b46f5839912a6 0x38ce71782671b82 0x156c0a6806f197d))) (q (q (w 0x104c51e4e3598a2 0x38b46f58e331c6a 0xa7a51ec2671b82 0x29f46c4831d0686) (w 0x1554244837b1972 0x1f640094e37879a 0x1b646258e37147a 0x37047168deb1c66)) (q (w 0x4a51ece2f04ce 0x24fc0464afd95fa 0x17d43524e2d8572 0x15d47144e338bf6) (w 0x1c1c26f80171c53 0x28bc2aa8e2d0c46 0x99c1cc8a2106d2 0x28f21b4ca3d1b82)))) (q (q (q (w 0xe6455e4e2d8766 0x96471686250ff6 0x99c69889771a86 0x18a255eca3d1b82) (w 0x38de628855b06da 0xe6471b84131c51 0x38bc7138dc104ce 0xda46f58a3d157a)) (q (w 0x6640a642679c5a 0xeec00b436982d6 0xda42ae81a10b2a 0x2b8c2e34a3d8036) (w 0xda42ae4abd96ba 0xda65108a130036 0x102451e8d8704ce 0x99c5098a210732))) (q (q (w 0x361e5ae86ea947b 0x370600b80151c0d 0x28f2703c0950799 0xda251ec2670a2e) (w 0x5a1b4c2670a2e 0x145c509801d0fb2 0xda42a68e2b0342 0x5a1b4ca3d04ce)) (q (w 0x377446347d989be 0x3776076888c947b 0x2312703c0931c0d 0x38a654888c7144e) (w 0x37a67148de90dd5 0x1a92715c96111e1 0x38b62a6862309be 0x1d12717ca1304cd))))))))) (q (q (q (q (q (q (q (q (w 0x38ba3a2c5950d2a 0x247a717c2670a2e 0x17fc20c4e378afe 0x2a9e55389369c73) (w 0x5c2ca868b09c1 0x5a71dc3c5078e 0x371c230893f0d02 0x37b471d84090342)) (q (w 0xda471784030802 0x145c1334dc793d2 0x165400b4dc79b8e 0x10246de4ded878a) (w 0x15740d087d89c77 0x18a4230893f06da 0x371c6c347d98806 0x38bc3ec82670abe))) (q (q (w 0x145c20e426786d2 0x19a449743698962 0x196449347d99252 0x2a923ecc7d90cbe) (w 0x534009868d05a2 0x12c4661895107fa 0x106c30480710956 0x99c4ac8c510832)) (q (w 0x2a96009814c92b3 0x371e2ca85971b81 0x1a34717c2d30d8d 0x102438c8d071b8e) (w 0x25664ac845f04ce 0x314420c84b10aa9 0x38fe0a380129c7b 0x390646c8b8516bd)))) (q (q (q (w 0x2592721cb4511d5 0x27541c08b35006e 0x25345da8ce504e2 0x3916173839f1606) (w 0x38f42ff8e1913d1 0xe7c7214e4792b2 0x2b3c5d84e419c82 0x23ac493891f005a)) (q (w 0x9c13d88691086 0x113c37f85cb0b8e 0x390437f4e4395c6 0x17cc7214e4996ce) (w 0x106c5b384911c32 0x392e2ba84090832 0xc7c704c33d1c11 0x642d080950422))) (q (q (w 0x1c45b48a870336 0x284c20e8a210ab6 0x15d47244e4d9c32 0x17c42ff8e4d0812) (w 0x391c4ac82671c96 0x340df832092b3 0x834190400d8026 0x39067208dc49c8f)) (q (w 0x302725c83d0bb1 0x81c53e4e4d8336 0x393e18d8319007e 0x22a55bcae7156d) (w 0x99c6ce4ae797ba 0x341a6cec9590cfe 0x19f43114e5184ce 0x156a729cc510c12))))) (q (q (q (q (w 0x23272ac5551c9a 0x395e03a826301aa 0x4f40a38ae700e9 0x396612b862895cf) (w 0xd9272dc25d0c49 0x269c4744e5d86fa 0x17c472fc9611c42 0x28846288e390db2)) (q (w 0x10243118e398906 0x2582730cd9d12b2 0x212471a86d90bfe 0x18c34080151972) (w 0x36744ac8e610d06 0x212471c880c9093 0xda46ce89590812 0x256626c8ada9093))) (q (q (w 0x15526ceccc11181 0x37c271ac71312b2 0x39861498e3986f2 0x2340ee814100ea) (w 0x17b45be82af0552 0x369c71a8dc70d36 0x102471d86d9082e 0x1b642048e049cc7)) (q (w 0x18141338e631c76 0x3816424860b08a6 0x398e34d82030bd9 0xc6419083491c25) (w 0x398c55e4e138402 0x38d42ca8dc71c2e 0x2312732c3690812 0x2af2733c8eb1982)))) (q (q (q (w 0x102471e8e698bf2 0x17b469789dc9cd7 0x36cc2d084db09be 0x66c38e84190c06) (w 0x38ec36c8da71cd2 0x10247328e6b06d2 0x36709800c93bb 0x99c1b489dd1c09)) (q (w 0x97465f49dd9092 0x28840398629101a 0x34be4c88a13083a 0x25847108a890b9d) (w 0x102436c8b391c0b 0x21243028d2f04ce 0xabc32e4e6593ba 0x165c38187e70c4a))) (q (q (w 0x3812734c991194a 0x10247328e690db2 0x18142298d2f04ce 0x38164ee88490c16) (w 0x2a92732ce691671 0x330c03886930336 0x314420c8e3d0c46 0x34be2fc89911a5e)) (q (w 0x7a734c63b1251 0x2f0400a8cb91882 0x31044614e6b95fa 0x2c44736c8e91252) (w 0x39c60e181e31cdf 0x1d40458e7383aa 0x1884735813d028e 0x1b6438986550d2e)))))) (q (q (q (q (q (w 0x105c13385550aae 0x114c22f874513d2 0x381469788490c06 0x16cc7344e7593ba) (w 0x1892734c5cb0b9e 0x39e634b8e7784a6 0x39ee4768a91118d 0x39d64f485171ce9)) (q (w 0xfba73ec0910d49 0x39ac0468e5b055a 0x4f40b4814102ca 0x10ac58a42ad8e3a) (w 0x26940fa81f70616 0x9343bf877d0e56 0x26b41b283630372 0x39bc37680391512))) (q (q (w 0x1894149865506f2 0xa5416482530156 0x34735814d156e 0x4c430182150c1a) (w 0x1a94573400d84da 0x714734430b8122 0x21244ee8409001a 0xd4c095400d84ce)) (q (w 0x26b60ea81c28efb 0xc2c156800d00e9 0x1b642aa85570912 0x27a420b8e7506d2) (w 0x3814697860304ce 0x7a006c84913ba 0xab6394801515a6 0xab2185ce5b0119)))) (q (q (q (w 0x7ec0e14ad38026 0x188c34b8aa49cd3 0x107451080710ab6 0x28541a981029cd7) (w 0x1e1c15380c5047a 0x189404681df0aa6 0x165c34b8e5b0c46 0x146c36c8ad31cf2)) (q (w 0x1d142cb83691cd6 0x114c23182670812 0x3814697860308be 0xda6006884913ba) (w 0x118e1298e690119 0x1ca400a802f1b11 0x2a9e58e8aa6805f 0x2a9a017c013005d))) (q (q (w 0x6bc39b4b1d8df6 0x23a45ad88d69cd3 0x236c5ad88ec9cd7 0x2c745538e6b0cbe) (w 0x16842448622963b 0x34bc00683690b3a 0x167642489dd1c0a 0x18943c383211639)) (q (w 0x2c762ba840917ba 0x39be04882630c49 0x1894141827f07dd 0x1a9458e8e6f0e3a) (w 0x24c048819f032a 0x34bc00683690b3a 0x277442482671c0a 0xca419a888a801b))))) (q (q (q (q (w 0x167615785ec86d3 0x1a9631182b30c51 0xfa3ecc7d90df5 0x2df44224849817e) (w 0x36040e949dd8cba 0xfbc1a98b22963b 0x2ea44374d2f87d6 0x50404682629b03)) (q (w 0x311c46b426380de 0x1c0c1f74c47919e 0x193e0b4864e8e07 0x233c46a84ef188d) (w 0x26764ce87e4988f 0x1d2702c67f0e1d 0x39be00981411cf2 0x1d2728c5971ca1))) (q (q (w 0xa741264e75827a 0x1ab273fc36506c6 0x4e213bc6b104ee 0x165456d4e81830a) (w 0x239a741c5570ab6 0x12246854e858afe 0xfc02080209a17 0x3a2612e81c29d0f)) (q (w 0x3432165c2cb0525 0x8dc1f74d0d8912 0x29c4476423780d2 0x373e6e789389d17) (w 0x2312746c0c3007d 0x231a747c8eb053e 0x23aa748c8ed053e 0x241a5b6cb6d1d16)))) (q (q (q (w 0x3a2e37d89090cd2 0x46e18c811b0641 0x239a749c8570bb1 0x25847488e8f14be) (w 0x3ec53e4e959c56 0x3a665fa84e49d2f 0xfac1f783570361 0x1c2c6d98597199a)) (q (w 0x180438b86d70e1a 0x106c03880730bf6 0x1b54133800d083a 0x1b5420d41b1801a) (w 0x30274ec5f51d37 0x39546d38adb0126 0x379c36b800c9d3f 0x106c2fd86010bea))) (q (q (w 0xc620d8c1b1001a 0x22c0174de7841a 0x319a750c08d011e 0x319e5b38dd11b96) (w 0x3600686d50361 0x520d8c67f1b75 0x28dc4b24dcb9bbe 0x23c0458ad29ba3)) (q (w 0x7ec6624ddf811a 0x377c6878abc998b 0x345108a2f0812 0x5412d8cd49d47) (w 0x3a8c41089511ca2 0x99c0068a21145e 0x541038dca9ca3 0x3a962ba8e8a9d47))))))) (q (q (q (q (q (q (w 0x20846878b670aaa 0x28847288409145e 0x36fc4104e51801a 0x28bc2048e510be2) (w 0x284c20d800d1442 0x9841bb4a138db2 0x39461c58d629b7f 0x22c7054ea780ea)) (q (w 0x2f52754c08d011e 0x1f2c00f87c10c76 0x7c52487d29d57 0x8b611682ba9d5b) (w 0x1f2c3e08de10fa5 0x16545bf86a09bc3 0x52757c70d0e16 0x3ab26e5cdcb0412))) (q (q (w 0x105c7534ead8812 0x3ac66d381430c16 0x3ace26d84df0bd9 0x96c75ace3906dd) (w 0x38f40ff8eb3002a 0x52c7568eb10bf2 0x99c71d8da70292 0x10246f04eb1801a)) (q (w 0x23640e787ee9bc3 0x3ade49888c5115e 0x29a459883791496 0x372c34384db1d66) (w 0x378420c807303c2 0x284c2f98a2f04ce 0x17c471e8c51101a 0x10e220cc00d1d62)))) (q (q (q (w 0x26441338e6508a6 0x39964bb8eaa9bc3 0x7c3fd87df0df5 0x67c28d80c49d57) (w 0x52c5178e271442 0x102473285751d56 0x378400680111426 0x26bc3fd4e658832)) (q (w 0x28bc31185751d57 0x39942fc8c511c7a 0x378620c8de1001a 0x394e2f885f31ca5) (w 0x54732c14906ed 0x447298de104c2 0x3413384191322 0xca418f881c8833))) (q (q (w 0x378601f80410646 0x155c252814300e9 0x3a2c4874e538aaa 0x28bc7564eb18aea) (w 0x10246e34ead97a6 0x37545e98a2f011a 0x2abc3fd4eb9801a 0x28bc3e387d31d72)) (q (w 0x346ea857517a6 0x10246f24eb98832 0x3af620c8ae31d77 0x38ba71ac2671c69) (w 0x371c75fc68d0e32 0x182422f8e350812 0xaea71acebd0832 0x1a3412d81fb05a2))))) (q (q (q (q (w 0x17fc6288951002a 0x3a0c0a48ebd1c6a 0x254675c800d04ce 0x3ae41338e511ca5) (w 0x105c7524e35801a 0x25c40a1838b00ea 0x39465e9855b15c6 0x95403a84171d15)) (q (w 0x18244b88e5106de 0x106475c8ae304ce 0x2f4c2ad81430aea 0x2544509800d1c6a) (w 0x3a9643489329ca3 0x28b42e980b712b9 0x23ec48f8aff1742 0x191c4218927100a))) (q (q (w 0x3b06376844f0c66 0x210c47d8e99123d 0xa9432386e9004e 0x1bec2e385cb10d2) (w 0x3b0474ccae3089e 0x39442ff8b671b8a 0x254475c81b30812 0x38d42ba8ebd0832)) (q (w 0x37161c5836e92a3 0x346a1825904ce 0x33cc7134e3592a2 0x312728c5970296) (w 0xdac3144eb9833e 0x3aac3114ebd8ab6 0x2a3c3fd4eab945e 0x389a761c7c7003e)))) (q (q (q (w 0x1d40b98ec31d72 0x15d41bb825904be 0x5ce75e85531b7e 0x3aac75cc55306e1) (w 0x34133806d0aea 0x99c5998e3512a2 0x1d2036c951001a 0x154c1bb8259071a)) (q (w 0xe3675e84a51d7a 0x3aae68785531b7d 0x344a8838d1c69 0x38d2036c06d04ce) (w 0xe36133800d1d72 0x10241c68a2f1bbd 0x344a88e351d56 0xe3620c806d04ce))) (q (q (w 0x3aac0b98e511bbd 0xe342048ebd094a 0x341338e3500da 0x1f2a036c9510832) (w 0x1f1c2048a1319de 0x28bc2fe87c10bde 0x1b400685fb18a2 0x5ce133800d1666)) (q (w 0x3ae45178e9d1d41 0x99c0068b3300da 0x394465d417382e6 0x34599806d02e6) (w 0x1d1c6a1417384ce 0x5ce006826702e6 0x1b41c6c6d51441 0x5ce0b9800d1d7a)))))) (q (q (q (q (q (w 0x1f046818bb91039 0x28bc3e987fb0f8e 0x3a6a20cc5ef0bfa 0x180434e49518bf6) (w 0x137c2f68c6715c6 0xdbc12d801509b6 0x10244a88ead1662 0x27b2677cbd3101a)) (q (w 0x1f1a681c4290caa 0x17bc38a87cf12ea 0x295c00a49758bf6 0x203467785951976) (w 0x394a65dcbd3145e 0x99c65d8dd51ac6 0x5cc036800d1426 0x2f4c20c8eac9977))) (q (q (w 0x10644ba8df08833 0x1b220ccbd3145e 0x1f64752495192a2 0x15d4204895112eb) (w 0x254603681731d3a 0x782677c71515dd 0x1b54146841b0c02 0x33bc74e86df1d5e)) (q (w 0x10644a88595002a 0xde40368a1304ce 0x32ec0b98bd3101a 0xe342aa4173801a) (w 0x5a036c06d02e6 0x5ce4068d0d0d4a 0x9441598dd300e9 0x10666b28292871b)))) (q (q (q (w 0x106e26884df0d8d 0x106c20a82d700e9 0x26bc36349519d62 0x5c70882d1135f) (w 0x10243048b6712a2 0x20340b981430aea 0x284e03684030ab6 0xa4a5e9c4df1789)) (q (w 0x2f4c00b8251059a 0x1d46b2801d03ba 0x284c22f84110bfe 0x100c2ad880d0286) (w 0x12ac4d7445f80da 0xe341b78cf71d4a 0x18244a8801705a2 0x25462ba82670812))) (q (q (w 0x94413f841b002d 0x104403a8cf706de 0x50c133845f12a2 0x100c2ad880d02e6) (w 0x9fc1b7445f80da 0x26be00b841b12a3 0x26bc166838d0525 0x284e1078eb2859b)) (q (w 0x1d45e9c4150db5 0x740ee82cd1977 0x106c1448cba859b 0x99c6b282cc8513) (w 0x20342ad81430be6 0x32ee22f806d0806 0x1a2465d84ab1c5d 0x99c1668289002e))))) (q (q (q (q (w 0x100c2ad880d0286 0xa2622f85f300da 0xb3600e89af04c9 0xdbc16682a70719) (w 0x203413382890712 0x100c0b9855b0286 0x104c745428980da 0x15d43048971059b)) (q (w 0x72c5e3438d95c6 0x3a6476086fb0b96 0x15d42048b671c1a 0x8b4149445f95c6) (w 0x17fc22f422d84a2 0x1b6420f438d871a 0xb362ba82cd08bf 0x26be4798b79120d))) (q (q (w 0x104420a80450c11 0x10241c68b67059a 0x19dc3de85d2859b 0x201447d891f071b) (w 0x113c37d82a5168a 0x5c25c8e0d16ce 0x1d4136829304a2 0x740ee85750812)) (q (w 0x113e2e886a717a6 0x117c039859d04c9 0x74133844f06de 0x1afc35a81430802) (w 0xb3616685f30be2 0xb341c48bd31ac9 0x5cc406855b0512 0xb2a144c06d0806)))) (q (q (q (w 0x1c7469742cb84a2 0x104c305826705aa 0x35940a1841500ea 0xa242048dbd082a) (w 0x1b420181730ab6 0xb367088ebe8513 0x20342ca8415802e 0x113e03684030512)) (q (w 0x180c22fce630c15 0x5c2278e3b0826 0x203420082890b2a 0xa26036840302e6) (w 0x113e45e81cf114d 0xb3c1f482310575 0x3a445388e8e8b3b 0xfa41a18e488d7f))) (q (q (w 0x39025a2c60905b6 0x2d142f98b671c12 0xcf47244b4580d2 0x2d142f885ff1cbe) (w 0x201c204857500d2 0x6c5b48165101a 0xa2420181730ab6 0x8da034c26700da)) (q (w 0xcf41814b458e3a 0x76c6fc86bf16da 0x15d400e8409168a 0x2da40b2806f100e) (w 0x203413380690036 0x156c14481731caa 0x5a034c06d0806 0x1b4201880d1d7e)))))))) (q (q (q (q (q (q (q (w 0x1afe03485951c22 0x2d164688a41111d 0x1c0e2ce82cf0e05 0x38ec5b6c4130c15) (w 0x9a40b288070e06 0x6c2ad8b6900de 0x20342ca8017003a 0x5cc03486bf0806)) (q (w 0xa24036840304ce 0x1bbc25086ec80d3 0x15d47068e431d32 0x2342144c40916ce) (w 0x18cc47546bf865a 0x100c03485548e07 0x26bc484406980da 0x16546778016935f))) (q (q (w 0x2f1e36a806896f3 0x20345bc89af121d 0x1b42018173178e 0x26be03485ef0bf6) (w 0x107c5bcc07117ed 0x1a44d785fb0daa 0x26be036801b0806 0xb2e6b282cb00e9)) (q (w 0x2f4e1b782a707d5 0x2fde5af8bd5115d 0x2fde5fb8b5f1189 0xd3e1c4834f17a5) (w 0x7420481c712e9 0x99475a44018802 0x8442fa841f00e6 0x7420083470632)))) (q (q (q (w 0x18042fb8c668803 0x102400b84df0802 0x99c5e38df30aea 0x20344d7817300d2) (w 0xb2a200c06d0806 0x740ee86070822 0xd3c6b386d5008a 0x10042ca8717002e)) (q (w 0x20344d7806904ce 0x1b4201855b0286 0xd3e36b8e948597 0xd3c2fb87d9121d) (w 0x5cc03485750daa 0xb2c4d7806d0806 0x181e36a841e8803 0x25d67418b6900e2))) (q (q (w 0x1c5c1f78ccd0e15 0x5944ba8bc78c02 0x165c5b4880700de 0x99c16584011d06) (w 0x100c0b980690036 0x100c2aa89af00da 0x323c691406980da 0x12c420e806d8a9e)) (q (w 0x360348267001a 0x6541338b5707dd 0x256c691827f0506 0x15343528d0b002e) (w 0xfba165c00d00d2 0xa0c13f82cb0e3a 0x6544ad82671a46 0x1a9468580170b2e))))) (q (q (q (q (w 0xa0e00680690a9a 0x15d4165c6fb121d 0x195400b82830b2e 0x153449f8d0b0d4a) (w 0x1a2141c00d00d2 0x371a200c26700da 0xdca166c595059a 0x25d6128893f9aca)) (q (w 0x104c14485f31c31 0x10040068409059a 0x1a42af8d870506 0x17c474542898506) (w 0x1052166c90f083e 0x15d416685950b2e 0x12c41448283001a 0x289c484400d80d2))) (q (q (w 0xa0c71d42cd9216 0x181a006c289001a 0x1a400684b10bf6 0xfbc37283e88507) (w 0xfbe36a800c8513 0x38b41328955069d 0x7430085f500de 0xfbc20e841f0ae6)) (q (w 0x1a425882671bea 0x107a1a7c283001a 0x1bc0b88177178e 0x1a425883ef0ae6) (w 0xd3c133800d0506 0x99e16c8418801b 0x7c141ca270fa5 0x1a628b8068869f)))) (q (q (q (w 0xfbe45381ed11a1 0x100648284ef11e5 0x27a220ac57f1209 0x1572006c069001a) (w 0xa4a034c0170292 0xcb44b644199ad2 0x20743e388190f82 0x272c40b45fb8f96)) (q (w 0x1b962bf881a8c0f 0x5a4aac073152d 0x1a0c659496d890a 0x2a5e0098c0a935f) (w 0x15ca4a5c94b011d 0x15746918177094e 0x52c4bb8c8f06e2 0x2f4e2388554978f))) (q (q (w 0x15540a1847f00e9 0x16546214c0b8aae 0x1a3416982ba9887 0x32ce203808c98cf) (w 0xfca65dcd230aad 0xa141b74ccd8e3a 0x35946c64d0b8716 0x228c19688cc9a1b)) (q (w 0x113424b84f49ac7 0xcdc444444b8896 0xb841b044f58666 0x1ed42254dd386fa) (w 0x11c44e444b8e5e 0x22f419488d09bab 0x22ec19488ce9bbf 0x37d62de85d49be7)))))) (q (q (q (q (q (w 0xfa704c0d70605 0x38245c34e0d81f2 0x18544624b878646 0x247c5db86ac9c13) (w 0x361418d4bb7925e 0x28f66608a3c9c23 0x28ac2af8bcb0aa9 0x22b46eb88c29797)) (q (w 0x18403b8cd89baf 0xfdc3ce87a31446 0x261424e827902c6 0x30cc4d48a2b1496) (w 0x110429d86690d3a 0x375e5718dd715c6 0x1fca693c7b51a4d 0x247c5a1806116f6))) (q (q (w 0x191c322869d1c6e 0x201446288af195e 0x18242208dd710ee 0xbac42d4dd795c6) (w 0x386619e831885d7 0x19a455785751795 0x12740b18c829c5b 0x1f5c51b844304f2)) (q (w 0x30cc4348a2b1496 0x38be2618cd89907 0x38bc4c2859319d1 0x58c0308a330f5e) (w 0x28ac5258279093a 0x20fc4398c3310d2 0xe1a717c53b1002 0x1bec37f866f1762)))) (q (q (q (w 0x58c3c8c72d0f22 0x28ac52581cd093a 0x21cc1768c3310d2 0x22b47178801107e) (w 0x19a716cdd71c5a 0x2a140064e2f8502 0x6042d74a858812 0x258c3da894109e6)) (q (w 0x15a45924e3580c2 0x38b436c8908964b 0x120c25b4dd79bae 0x21641998be49c5b) (w 0xec01c85d897cb 0x19146698d5a9c6f 0x38ee25085c699a7 0x7ae0f586751621))) (q (q (w 0x16c2720c15b0b61 0xa8410f4e4389e6 0xa665f086fd0532 0x357a150c57f1155) (w 0x250c7184be199ee 0x16bc3d884f29c63 0x39466178bb09c93 0x20940f589f51c69)) (q (w 0x1fd44828cd3159e 0x182422086a71066 0x229c20a8d81082a 0x120c27e84b69ca7) (w 0x3a0e2a883749cbf 0x241a745c0131819 0x3a0c3134e539ca6 0x1b92741cd2304b2))))) (q (q (q (q (w 0x34c44bb8d4317ba 0x1b962ba8cf71d06 0x383a67bcd651d05 0x350c16c825917ba) (w 0x35942ba86e519ee 0x1bf41cc8d5e8dcb 0x1b966b286e50caa 0x239c4128b431861)) (q (w 0x1b644b08be51172 0x16cc71b89a90dfa 0x147c17586d29863 0x63404187990752) (w 0x15fc43742eb898e 0x16fc2ea8a8305d6 0x7ac3728c310df2 0x375c72989a91c6e))) (q (q (w 0x388a150c2a10b66 0x348c6a189930db2 0x15d4150862d0c96 0x12da150cdd71ca6) (w 0x120c27e84170ade 0xa846e442eb8c92 0x18246eb8e5305d6 0x9641bc836e8543)) (q (w 0x131e2af8d230dde 0x38d22dfcb4312c9 0x209466989f5159e 0x30c66b28d5e8dcb) (w 0xbac6184cf791ce 0x38dc4d486e49c1f 0xe6467b81eb0b66 0xbac2208be50dfe)))) (q (q (q (w 0xa8436c89610d4e 0x7ae3048dd71ca6 0x1b9637f83991c1d 0x7ac36c89611146) (w 0x18246eb8e530542 0x258437288e883d7 0x375c72981eb0db2 0x350a0f5c2a10c12)) (q (w 0x7ac48642a19a46 0x33de5bd840e97cb 0x375e339842d0ba9 0x1b92707c6d917c9) (w 0x18240f58be51b9e 0x1b960f58e0f1c06 0x373c4958aaf1261 0xa4a0f5c1eb0dca))) (q (q (w 0xb5c12c86e583b2 0x26bc00a438f871e 0x383e02281ea97cb 0x1572711c1d504cd) (w 0x26bc0344e538286 0x4a4d7c48b1a22 0x374260ecbc7183a 0x16146698e839686)) (q (w 0xcc3c9879b0b06 0x31ba3e5c81b0f96 0x9b44d787cb0716 0x15d4150838f04b2) (w 0xa8412c80731c46 0x7543e3438f8aea 0x1bbc1bc826718de 0x12245f2426780e6))))))) (q (q (w 0x155c2aa87c70292 0xe3c133855f12ee 0x7ac70782a104b2 0x343a133c575135e) (w 0x157c6a1438f8906 0x99c325862d0dd6 0x10469242678aea 0x344455247cb807a)) (w 0xbe5828e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(5,0xd404e026012c08402c0110070024004),(6,0x7603a41b60c5),(7,10403119255),(8,0xec075839c1760af),(9,0x6702b813c093),(10,0x6702b814609e),(11,0x67030c15c09e),(15,0xf00610288124070),(16,0xbe05b82a414c096),(21,0xff05b82a414c096),(22,8523669583),(23,0x3f81e00e6067030815c09e),(24,98964569808937),(25,0x610288124007),(26,0x840120030009),(30,0x610288124089),(31,0x61028812e092),(32,0x61029c144092),(33,0x638308144092),(34,14228611241),(36,0x8400a0030009),(37,0x840120050009),(38,13423018121),(40,11275534473),(41,13423149193),(42,12080996517),(44,10201006085),(45,0x3801a809003a019),(48,0x33204c0160070020004),(49,0xf107783ac13c093),(50,0x10005c02c014006c),(51,94569476980901),(52,0x3781b60ce065030c1760ae),(53,30789882634260),(54,0x1be0dd06d835417c0bb),(58,13691617436),(64,69825901371471),(65,0x32a04e0170078020006),(66,0x3b01c00d4064014),(67,0xc305d027813809b),(68,0xff05d82e016e0a6),(69,0x61028813e092),(70,0x6102bc144092),(71,0x678308144092),(75,0x1fe0c2051024806a033),(76,0x67030813c06e019),(79,7584202769),(81,0x14501880b8058028),(82,53332622925904),(83,69825498669136),(84,0x8003fc1dc0bb),(86,0xee07603ac1760a3),(89,0x11a02d0070036017),(92,0x23403a019807803801b),(94,0x7f83c41d60bb),(96,0x5d0278136095),(101,0x185033818406e02e00f0064020006),(102,0x11400e006002a012),(110,0xb404e026012a092),(111,0xd40618270130095),(112,0xd405a027012a092),(114,0x7382ec16e0a9),(116,62129319616553),(122,0x22c05e02300d803c018),(127,86871620378770),(128,0x5b026012e092),(129,0x6f82d8130097),(130,0x5b027812e092),(132,0x26010805202500e0048020006),(136,69825095778335),(137,0xc205e02e814005801e00e0060020004),(138,0x7f01d80e006e026),(141,0xbe05b8298132095),(147,0x7f038817806e02f),(172,0x6102f017003a015),(179,0x1700b00548298110025),(185,0x1d80eb06e036c1940c3),(192,8523096095),(193,7583735853),(200,0x1d80eb07302a014e0a2),(212,0x1200108078038018),(213,0x6f82f017609f),(216,0x1fe0f1075836c15809c),(218,7248076835),(223,0x6702b814e09e),(227,0x7c83b81d20e706302d815c0a2),(233,0x24803401600a004a022),(237,94569275629730),(238,98967322140834),(239,98967590576290),(240,98967590600869),(245,0x7f03e01e20e9073036c15007f),(250,0x24c03601700a004e022),(251,0x24c06601700a004e022),(252,0x24c06601b00b804e022),(263,0xb605702a014e0a2),(264,0xe605702a014e0a2),(265,0xe605b02b814e0a2),(270,3219773),(272,0x1aa0c905a82a4140099),(273,7583785005),(278,0x1dc0ec07482f81780bb05802bc15a0a9),(279,0x3781b80db05d0278138092),(283,0x8003f81f00e905f02f01520a0),(284,3219781),(285,7248552013),(302,0xeb06702ac14609e),(305,0x36c1840ba055828813a09b),(307,0x1fc0f807883ac1d20e606d82ec0fe05f),(311,0x12a03500b8056025),(312,34088820293677),(315,62129789599789),(321,0x1d40c205102480e205c),(324,0x1f20e905f02f01600a0),(332,0x7f01c00bc052024),(335,92367500042293),(336,0x1d60de06d83541760ac),(342,0x78039819c0c20570278124044),(351,0x1c40dc06c03080b005201e00e004000c004),(353,0x13001880b8058028),(354,0x13003800c405c02c),(355,0x13003800c4058028),(357,0x7f03500dc05e),(358,0x7803a81a805c),(366,0xf005882b81580a8),(373,0x1e20eb06d835419a0c9),(382,30789882642461),(389,0x7703b01d60ce06102bc13c092),(415,0xe705f02dc16a0a9),(423,0x1e00ea061028812405c),(424,0xbe05c02dc1520a3),(436,0xb604c01e4072035),(445,0x6702fc14e09e),(454,0x3801bc0d4066030817809c04901700b0020004),(455,0x1d80eb06d83341760a3),(469,0x3bc1d60de06d82f817609f),(496,0x2600f40740340160070020004),(503,0xd405b02a00ce027),(507,0xa2012c090045),(510,0xff06e036c19409f),(512,0x6a03200e2051),(519,0x144026012008a042),(522,14228119647),(524,0x3b01980b505802b41540a4),(525,0x2000f1076037c19e0b0),(526,0x6a033018a0c2),(527,0x6a03301900c5),(529,0x2f81780bb05b02b81500a7),(531,0x6e033818809e049),(535,0x28c066027012008e042),(540,0x67032018e0c2),(541,0x73032018e0c2),(542,0x7303381900c7),(543,0x73033818e0c2),(545,69826169856062),(549,0xe0060027012408c02e00f0040010006),(551,0x6a02d0150025),(554,0x3b01b80cd065032418e089),(559,0x7f83e01e00e9073832018c0af),(560,0x7603ac17e0af),(561,0x3ac1840af05682a4148092),(572,0x1dc0de067833418c0c3),(588,0x3001740b40510160070020004),(591,0x7f82dc1520a6),(606,62129655504975),(611,0x1d60dd06d835417c0bb),(614,14027415752),(626,0x1840bc05c02480f405c02c00f004000c004),(628,53332622811209),(629,0xfe07803980fe03e),(630,0x7103081780b802c00e006002e004),(632,0x2a00600288138098048),(633,0x2a00700288138098048),(634,0xb404c01e4072029),(639,0x6883381980c8),(640,0x78034419c0cc),(641,0x78037c1a20c8),(642,0x7803441980c8),(671,0x4900ce03701a00b004e025),(688,0x6102f016c09a049),(716,17047478490),(718,0x7703a417c0bc05782a81520a0),(723,0xfe06f035818406a02e00f004000c004),(735,0xc204e02600d405c02c00f004000c004),(745,0x6100c205e02480b0020004),(755,0x1e20eb074039c18c0a6),(765,0xf8073030816c0b4054028812403e),(771,0xe603f81980a404c01700b003c01c),(776,0x1fc0da06b01f00f0076032),(806,16108069098),(807,0x10005f02e013a09b),(814,0xee073833815c09e),(846,0x1d40e605a02a00c4044),(847,0x6602b0136095),(850,0x7603ac1940af),(852,6107398173),(863,0xd405b01e4072029),(880,0x6d03500fe05f),(882,0x3b01780b505802b41540a9),(888,0x1dc0eb06f83741b60d5),(889,59379802398773),(896,62129789821008),(897,0x7502e80da03a),(904,0x7f83c41bc0af),(911,14631469149),(912,0x3801b80d404c016),(913,0x1dc0e8073832415c09e),(914,0x189031804800c004),(915,0x31a042011004800c004),(916,0xe606702b813c066),(917,0x32a042011004800c004),(918,0x32204c0160070020004),(919,0x33204e0170078020006),(922,3252489),(923,0x3601920b80548280132094),(924,34088551882777),(925,0x31804c0160070020004),(926,0x10007f836c17c09f),(927,0x32a04c0160070020004),(928,0x1d00d80678324188088),(929,6510305350),(930,0x1fe0eb06d834019e0c6),(931,0xeb05f02f01760ad),(932,3186987),(933,3187007),(934,0x3801b80c806202f),(936,0x67032c1900c7),(937,3252501),(940,3252503),(941,0x4e01b00b803c01800b8048020006),(942,3186971),(943,3219739),(949,3318049),(950,3219749),(951,3252517),(952,3219755),(954,0x9803801b80c806202c0140070020004),(956,3219787),(957,3219805),(958,0x1b00a904c8258128088),(960,0x18401880b8058028),(963,0x5d02b01560a7),(967,0x8003fc16e05f),(968,0x1fc0d605e02600f406802c00e004000c004),(969,0x610288124005),(971,56631359135817),(973,0x610288124011),(975,3252549),(976,0x26012008a0420160070020004),(978,7584178236),(980,0xce06201c00bc052024),(981,0x5b82bc152096),(982,0x78839c15e0a9),(987,0xda061028812405a),(988,0x7f03781ac0be04e024804000c004),(989,0xc205d028812403a),(990,3187055),(992,0xc20540288124028),(995,0xe60610288124066),(996,0xce0570278130018),(997,0x30816a0b00548290144092),(998,0x2700fc0740360170078020006),(999,0xc80610288124048),(1000,5503574038),(1001,0xea061028812406a),(1002,188421),(1003,69826169856070),(1004,0xf007503980fe05e),(1005,0x3b81d00e705b02b81500a2),(1007,0x1840a204901fc0e206f),(1009,0xde06d82f817609a),(1011,0xff075839c18c0a6),(1013,69826572541994),(1015,0x7901e00dc06a024),(1017,0x198026012008a042),(1019,62129789821002),(1021,0xfe061028812407e),(1023,0x6e828413c098),(1025,8523726939),(1027,0xbd05d0278136092),(1029,0xda067032c18a0c2),(1030,0x6e036c19409f),(1031,0x76832018a0c2),(1033,0xd8062030812008a03501900b0020004),(1034,53332421337141),(1035,0x73019809c04c01700b003c01c),(1036,0xf80610288124078),(1037,0x610288124060),(1038,0xc205b0288124036),(1039,0x74833018e0c5),(1040,0x6a0308144092),(1042,6912581673),(1044,0x7703ac1940ad),(1046,0xeb06d83181880c3),(1048,0xda05b02600b4017),(1050,32439351549993),(1052,0xf007703ac1980ca),(1054,0x5302380e006e026),(1056,0xce06201c00dc064026),(1058,0xee0738308144092),(1060,0x61028812e095),(1062,0x3e01e00ee07383641500a6),(1064,0x1e00ee075835418a0c3),(1065,0x13805c02100f0070030006),(1067,0x67027010805202700f0048020004),(1069,0x33811c05c02200f0048020004),(1070,0x4c01f80f406c0350170078020004),(1072,0x6c030014409c04c02400a4038004),(1074,7181082669),(1076,15435915332),(1078,0xda06702b813c05a),(1080,0x1ce0c603f80ec070037),(1082,0x77833814e09e),(1084,0x3c41920b805802a414c099),(1086,0x3a01920b805802a4148099),(1088,0x1d00e705f82e016e0a6),(1090,0x7803b819406d),(1181,51682549882911),(1182,0x36016e0a9050026412c088),(1183,0xcc05f02ec15409a),(1184,0x31004e0170078020006),(1185,0x7883b41d609c),(1186,0x3a01b00d40648318184088),(1187,0x67027010806e02700f0048020004),(1188,0xdb06783181880c3),(1189,0x1b60cf0648310144092),(1190,69826370822199),(1191,0x5f02ec16a09a),(1192,0xbe05e02ec1620ad),(1193,0xff07583701b60cf),(1194,14832795821),(1195,60480052543561),(1196,0x7783a81960c5),(1197,0xec075836c1860aa),(1198,0x30a042011004800c004),(1199,62129588461606),(1200,0x7f02d015003b),(1201,0x31204c0160070020004),(1202,0x4e02600b805801e00e004000c004),(1203,7248552027),(1204,0xee07582f81760aa),(1205,0x7403981b00d40670324184088),(1206,0xdb065830c15c09e),(1207,0x3e01c00dc064019),(1208,0x1fc0ea05a02a00fc062),(1209,0x5e02ec13e09a),(1210,0x1980be05d82bc15a09a),(1211,0xde06e036c176093),(1212,0x338138084037013805c020004),(1213,0x650318186045),(1214,0xed06e036c19a09a),(1215,69825498578976),(1216,0xff07c83c41d60de),(1217,0x77831c17e09e),(1218,7382851658),(1219,0xf1075839c1940aa),(1220,62129789820970),(1221,0xee07583281760a3),(1222,0xff077839c18e09e),(1223,2711877),(1224,0xec075839c1b60cf),(1225,7248601124),(1226,32439351549988),(1227,6912958543),(1228,6912811013),(1229,56631426170959),(1230,98959805005829),(1231,0x5d00e006a005),(1232,0x1e00ef075039819c0bf),(1233,0x1fe0f1073832418c0a6),(1234,3252519),(1235,6912770084),(1236,843781),(1237,6510305340),(1238,0xad05502a414c0a3),(1239,0x3c41d80eb06f036c1860bb),(1240,0x8003fc1bc0b7),(1241,0xeb06f036c18609a),(1242,0x2000f105e02d41520a0),(1243,15704367109),(1244,8523489359),(1245,0x5f02dc16a096),(1246,69825498669118),(1247,0x7f82ec16a09a),(1248,0x10007f83c41ce0be),(1249,69825498406967),(1250,69825498406943),(1251,0x8003fc1d60af),(1252,69826572435535),(1253,8523497551),(1254,0x4f80fe05e01f80e806c01e),(1255,8523620414),(1256,7584145444),(1257,983045),(1258,8523472958),(1259,0xef06f833814e097),(1260,69825498570784),(1261,0xee07582f81760af),(1262,0x3b81ce0ce063030813c092),(1263,0x10007f839c1bc0cf),(1264,0xbe05c02dc15e0a9),(1265,0xff05e02ec16e09a),(1266,0xee074039c16e0a9),(1267,0x5d82e016e096),(1268,0x6f036c1a80c5),(1269,6912786470),(1270,7382818886),(1271,0xba03c01c00d406401d),(1272,0x7f82dc16a096),(1273,1884165),(1274,69825901346895),(1275,0xdb05f02ec154093),(1276,0x30a04e0170078020006),(1277,0x4001fe0f1074033c1920b0),(1278,0x3801b80d4048014),(1279,925788),(1280,0x710308178092020),(1281,34088820318234),(1282,12818833505),(1283,0x2000f1074033c1960b0),(1284,0x1e20be05e02d41520a0),(1285,66524144902149),(1286,925756),(1287,60480321019977),(1288,0x3c41dc0ec07383401600a9),(1289,0x39c1be0cf05b02b81500a2),(1290,0x5f02dc1520a6),(1291,0xee074039c15e0a3),(1292,0x1d00e705c02bc152088),(1293,0xe705c02dc152096),(1294,0xf1074039c15e0a3),(1295,0x1d00e705b82c0152088),(1296,14228742341),(1297,3187019),(1298,0x7f03801a80cc03e0170078020006),(1299,7584178268),(1300,16107839691),(1301,876636),(1302,56631157735497),(1303,0xdc06d8328176093),(1304,0x2000ff05e02ec1600a0),(1305,0x30804c0160070020004),(1306,0x1fc0e606401f80c4026),(1307,8523669551),(1308,0xf107703ac19409c),(1309,0x7f83c41dc0b7),(1310,0x3c01d40e606402d00d803b),(1311,0x7103701b00c2049),(1312,0x3801b80c804c019),(1313,45084674809881),(1314,0x6e83501a209c),(1315,0xf006f036c1a80d1),(1316,7584178244),(1317,876604),(1318,0x67031011806e029),(1319,0x30a053011004800c004),(1320,6577299529),(1321,0x2000bc05b82d41600a0),(1322,69826169856038),(1323,0xbe05e02ec15e0a3),(1324,0x710360184092030),(1325,1941596),(1326,8523726945),(1327,69826572542049),(1328,0x1e00ea07302d00de034),(1329,0x3a81bc0db067033018409a),(1330,7181082665),(1331,0xe8073831816e0a3),(1332,0xee073831816e0a3),(1333,0x5a02701300960420160070020004),(1334,0x8003fc1bc06f),(1335,12818833502),(1336,69826572542046),(1337,0x2000df05f02e016009f),(1338,0x1e20ec074034016006f),(1339,51682549882905),(1340,0x7901a80c8052014),(1341,1548380),(1342,0x6702b813c097),(1343,60480052191267),(1344,0x7103081780b8049),(1345,0x6e033818806e029),(1346,0x74836c18a062),(1347,0x5d0270136097),(1348,0x7802e80da03a),(1349,0x2000f107603a019e0b0),(1350,0x3100700288138098048),(1351,69826572509278),(1352,6174498869),(1353,0x7802d00da034),(1354,56629546901545),(1355,0xf806702b813c078),(1356,0x2000f1074037c19e0b0),(1357,0x1bc0db06502e813c092),(1358,0x16c0b405400ec070036),(1359,0x7002881380980480160070020004),(1360,51683153862681),(1361,10134208582),(1362,0x19c0ba057027813809b),(1363,0xfe07803980fc044),(1364,0xba05400e806a025),(1365,0xb705a82580fe05e),(1366,0x3a81bc0db0670330176093),(1367,69826169856094),(1368,0xea06e83381960c2),(1369,0x31804e0170078020006),(1370,7584178212),(1371,0x5d02d8168033),(1372,7382818889),(1373,0x710338184092044),(1374,0x7803a81cc044),(1375,0x7f82fc168034),(1376,7248502861),(1377,0x1d60db067032c1900c7),(1378,0x17c0bc05802a4140099),(1379,0x10007f83ac1ce0de),(1380,0x10005e02c014003f),(1381,7584202832),(1382,0x7f83c41dc0de),(1383,6510329885),(1384,0x7f83e41bc0bb),(1385,0x3c01cc0ce06102b813c044),(1386,6510305302),(1387,0xff05d82dc14c096),(1388,0x3c01d80e006a024),(1389,0x7503381960c5),(1390,0x7f83c41ce0de),(1391,0x7f83b81bc0bb),(1392,8523571262),(1393,15705358435),(1394,0x1fe0f806f836c15c078),(1395,0x7703b01d60db066030813e09b),(1396,0x8003fc1dc0af),(1397,0x8003fc1e20af),(1398,0x10007f83b81760af),(1399,0x10007f83c41760af),(1400,0x2000f107703a019a0b0),(1401,0x76834419c0c8),(1402,0x5c02dc13e099),(1403,8523571222),(1404,8523276319),(1405,51681744576537),(1406,0x3ac1bc0dc06d82b813c093),(1407,56631157661718),(1408,0xe705f02dc146096),(1409,0x7f01e00ec06e01a),(1410,0xe705f02e016e0a9),(1411,0x3601920b80548280132096),(1412,0x28806c0260120048004),(1413,3187015),(1414,69825498374175),(1415,0xee07582f81760a3),(1416,7382818854),(1417,11208081511),(1418,60480052314134),(1419,14631469139),(1420,0x2600c405c02c0140070020004),(1421,16107864173),(1422,0x4c01a00b00500250110070020004),(1423,88517196365904),(1424,16039862310),(1425,10805797016),(1426,794701),(1427,30240126844953),(1428,1548396),(1429,0x6a02d0136095),(1430,0x6d03500d8061),(1431,0xda0610288124071),(1432,0xbe05e02ec14e0a3),(1433,0xeb05f02f01760a3),(1434,0x6f01c00dc06402f),(1435,0xa701c00dc064016),(1436,0xff075839c1bc0be),(1437,12282224793),(1438,0x6a01fc0e2067),(1439,0x3601700b60500278132088),(1440,6174449693),(1441,6509994013),(1442,0x1a80b604c00e0064026),(1443,0x7103781b009e030),(1444,62129588461641),(1445,0x3241700a9050026412c094),(1446,0xee07603ac1620ad),(1447,0xe807381fc0de03f01c00dc064016),(1448,0x1e00ee07582c415c0a8),(1449,2039860),(1450,0x6f826012e092),(1451,0x10107883ac1d20ca),(1452,0x1e20ee07582ec14609c),(1453,69825297080375),(1454,16108044397),(1455,7248633924),(1456,0x1d40c205102480d8044),(1457,0xe705782a81480a3),(1458,0x1fc0e006a03301780b805b0290078020006),(1459,0x7f03a80fc044),(1460,0xdf05d0270136092),(1461,0xe206c035819c0c404a),(1462,0x3e01e00e906a83141860a8),(1463,0x7f03a80fc06d),(1464,0x73037c18e0c2),(1465,0x6f833c1880c3),(1466,0xf1077039c1920c6),(1467,0x16c0b403c80e4068019),(1468,0x37c1b80db0668328174092),(1469,6308798531),(1470,0xee073831815e0a3),(1471,0x7782bc1480a3),(1472,0x6f8284138098),(1473,0xf204901800a4048019),(1474,0x7502d80da036),(1475,0x5e02d816a0a805202740f2039),(1476,0x71030814405c02c00f007000c004),(1477,0x4c01d00b805802b0110070020004),(1478,0x1d00df06c033c192088),(1479,0xde05e02d814809e01a),(1480,0x3e01d80e006e026),(1481,17047437407),(1482,0xb605a02a00f2039),(1483,6308978710),(1484,14631469151),(1485,0xda05a01840be034),(1486,6912884786),(1487,15436775523),(1488,6308831299),(1489,0x2600b004201e00e0060020004),(1490,53881573171253),(1491,0xf007303200e0047),(1492,6510329873),(1493,0xbc05b029012802e013),(1494,0x2600b003801800a8048020004),(1495,7181320242),(1496,0xfe04e02600fc07602c00e004000c004),(1497,58830784970802),(1498,0x7f01d80e006e016),(1499,0x1e00ea06401b80d806a),(1500,0x7f035819c06e029),(1501,0x93019807003601800b8052008),(1502,0x10005f02f0160021),(1503,0x7702f81680af05602a814a0a3),(1504,0xce05a02b813c034),(1505,53882177216562),(1506,0x2000f107703b01a00ad),(1507,0xde06d82f8176093),(1508,69825297080351),(1509,0x6f036c0dc06b),(1510,0x31a05b029808800c004),(1511,7248437284),(1512,0xf107583a01ce0c6),(1513,0x6f03701b604b),(1514,59378191736873),(1515,66524413337641),(1516,62129789739085),(1517,0x6e036c19e09a),(1518,0xee07603ac15a0a3),(1519,69825498677327),(1520,0x1d60db06602f81760b5),(1521,0x7c03a80f0063),(1522,0xf107603ac1b60ba0570270136093),(1523,0x3a01ce0b805a82a4146088),(1524,0x29604e0170078020006),(1525,0x1fc0f007502d00de034),(1526,0x1e00e605a01fc0de034),(1527,0x5f02dc15e0a9),(1528,0xf907883601920b8),(1529,0x7c837c16e09f),(1530,53332488478751),(1531,0xea05a02a00d8044),(1532,0x4800fe0610278078038018),(1533,983136),(1534,6308454419),(1535,6308405267),(1536,0x1fc0c204c01700b003c01c00c004000c004),(1537,0x1c40c205e027012405c02c00c804000c004),(1538,0x7f030813c092020),(1539,0xf005a01fc0ce034),(1540,0x5b01e406a005),(1541,0x1bc0dc06d830c1760ac),(1542,0x19c0ae0540278124028),(1543,0x3001740b404c0160070020004),(1544,0x3f01c007c032008),(1545,53331616145416),(1546,17047691390),(1547,2039904),(1548,11275272232),(1549,6577414194),(1550,0x6f036c19c0bb0570268128093),(1551,434221),(1552,483373),(1553,0xce03e01d80e006e029),(1554,0x28a04c0160070020004),(1555,0x7f03081780b803b00e004000c004),(1556,0xfe06f0278124052019),(1557,0xfe05d02d0150034),(1558,0x6200fe04e01f80ec020006),(1559,6510043165),(1560,0xeb06d833017c0bb),(1561,876580),(1562,0xbe05c02dc15e0a3),(1563,0xee073831816e0af),(1564,53332622811168),(1565,0x6102f014009c02e00f0070030006),(1566,0xfe03b01c00dc064019),(1567,0x71030817809201d),(1568,7583785013),(1569,0x10007f83c41b60cf),(1570,0x21204c0160070020004),(1571,0x1cc0c805b01c4088036),(1572,17046683768),(1573,12819267636),(1574,0x8d01700b605202500e8038015),(1575,0xdb05e02ec15409d),(1576,13624737989),(1577,0x30807103080ec020004),(1578,6644547654),(1579,60480052510790),(1580,60480052510793),(1581,0x3e01e00ee0738320150047),(1582,0xff073837817c0af),(1583,0x4c00e003801600a4048008),(1584,69826572542014),(1585,69826572066863),(1586,69826572148783),(1587,0x1fe0f105f02bc1540a6),(1588,62129588052009),(1589,0xea06a01c406a029),(1590,13624737991),(1592,0x1fc0e205b01d804000c004),(1593,16712073328),(1594,0x7802a00da028),(1595,69826572410959),(1596,0xf107583a01ce0a6),(1597,884741),(1598,0x3c01c00d4032013),(1599,4899495958),(1600,0x3801b80c805e016),(1601,0x3980fe06b033817c020004),(1602,8523751527),(1603,5503361059),(1604,0xce06102b813c060),(1605,0x19e0cb06182b81580ab),(1606,0x6301e00e006a024),(1607,0x5f02ec15a09a),(1608,0x61027811806e019),(1609,0x73033818e0c5),(1610,0xdc06d832817609d),(1611,0x6d03301960c7),(1612,15906717853),(1613,0xbf05d02b01560a2),(1614,0xce05b02b813c036),(1615,0x8003fc1ce0af),(1616,0xf0061028812406d),(1617,0x1f20e9073833818e0c2),(1618,0x10007f83ac1ce0be),(1619,0x8003fc1bc09f),(1620,0x185031804800c004),(1621,0xe807383241860a6),(1622,0xff07883ac19409c),(1623,59380205002793),(1624,0x7f83c41ce0b7),(1625,0x1940c606202bc144092),(1626,0xee074039c15e0a9),(1627,0x7f01c00dc06402f),(1628,0xce05d02b813c03a),(1629,0xde06d835415809a),(1630,0x3b41d60cb05f02f017609a),(1631,0x1d80eb06502e81580a2),(1632,7248240693),(1633,0xdb06a833419409a),(1634,0x1dc0be05782a81520a3),(1635,0x1dc0e705f02bc1540a9),(1636,69826572460111),(1637,69825498677280),(1638,0x3f81f00f005e02e01600a0),(1639,0x10007f83b81760b7),(1640,59928887050277),(1641,843853),(1642,0x5f02ec16a0aa),(1643,7181131829),(1644,0x29405a0270130096045),(1645,0x29406f02d0130096045),(1646,51132458672198),(1647,0xfe03801b80c803e019),(1648,0x6682d014a0a2),(1649,5167816745),(1650,0x7f01c00dc06401f),(1651,0xee073833c1960a6),(1652,0x6140fe06f0358078020006),(1653,0x6102d814806e019),(1654,0x1dc0eb06502e81560a7),(1655,0xff07c83c41760af),(1656,69824491937865),(1657,0xff07582ec15e09a),(1658,0xff06f02f01760af),(1659,0x14402f0130090045),(1660,0xff078839c1520a6),(1661,0x1dc0e8073831815e0a9),(1662,0xa801c00c205f02e0130090020),(1663,0x5f02dc12c027),(1664,0xe605b02a00c0027),(1665,16039862345),(1666,0xff07703781760b7),(1667,0xff07883a41bc0be),(1668,0xff075836c19e0be),(1669,0x7682f81760ad),(1670,0x6602ec16e09a),(1672,0xf107603ac1b60cf),(1673,0xc200a0030009),(1674,0x4001fe0ce05f02dc13c096),(1675,0x2000f107703b01d00a9),(1676,0xbc05d82dc16a09d),(1677,4899495972),(1678,0x5e82d014a0a2),(1679,0x3a01cc0d80680338192088),(1680,0x4401c00d4048014),(1681,0x6e836c1aa0ac),(1683,0xcc01c00c205e0270130090020),(1684,0x150038019c0c205e0270130040016),(1685,0x6102f017003e019),(1686,0x1dc0e8073833815c09e),(1687,0x2000be05e02c015209b),(1688,0xeb06f03701b60c3),(1689,0x7382f816e0a9),(1690,69824491544601),(1691,69826572116015),(1692,0xbe05d829c14609a),(1693,0x1dc0eb02f01700b6052),(1694,51682549948447),(1695,69825297268767),(1696,0xba051827813809b),(1697,0x1d60de06e036c1760ac),(1698,69825901322313),(1699,0x1fe0e8073833c1920a6),(1700,0xf1073833c1920a6),(1701,0x3a01700b405802b0152088),(1702,0x6701c00d406402d),(1703,94569275646117),(1704,7181443163),(1705,0x1680ac05502a014c0a3),(1706,0xce05f82ec14609e),(1707,59929893904416),(1708,0x3881840bc04e02480f406202e00c804000c004),(1709,7248601156),(1710,11073847394),(1711,0x1d60db06602f81780bb),(1712,0x36813007a03a01a0070020004),(1713,0x1740b605401e4074039),(1714,13691756731),(1715,0x10007f839c17c0af),(1716,13691756725),(1717,0x4001fe0f105f02ec13c097),(1718,0x8003fc1dc09f),(1719,0x5d82dc132096),(1720,0x2f01700b505602a0144094),(1721,0x68832018e0c2),(1722,0x1dc0e8073832416e09e),(1723,0xbe05b82d415e0a9),(1724,0xff075837819e0be),(1725,0xff07883bc14e09e),(1726,0x3b01d60db06182e81580a2),(1727,0xff078839c1bc0be),(1728,770065),(1729,0xef075839c13c097),(1730,0x6702fc16e0b5),(1731,16108044380),(1732,0xfe06702b813c07e),(1733,0x78839c16e0a9),(1734,0x5e02ec16e09a),(1735,0x7382dc152096),(1736,0x1de0e8073833818c09e),(1737,0x1700af0548298148088),(1738,62129588101173),(1739,0x30a03a00f0070036012),(1740,0x3a81be0be05d82b814409f),(1741,0xe206e036018406a02900f004000c004),(1742,98963295043643),(1743,0x3a01a80d0065832418c088),(1744,0x1780b805a82b4152094),(1745,0x1d00cd0648318186088),(1746,0xf107783ac13c097),(1747,0xea06e036c18a09a),(1748,0x40017c0bc05b82c013c09c),(1749,0x1e20e705c02a414c088),(1750,7584104484),(1751,0x6b033818805e029),(1752,0x62009c03f01d80dc020006),(1753,0x6682f41740b4),(1754,12215083159),(1755,0x5d82a813e097),(1756,0x3c41dc0eb06d82ec16a0aa),(1757,0x1e20ee075836c15809c),(1758,0x7803a81a8044),(1759,0xeb05f02ec14609a),(1760,0xea06702b813c044),(1761,0x7f03c00e005f),(1762,0x5f02ec15a0aa),(1763,0x1fe0ea06f836c15c044),(1764,0x7301fc0cc05f),(1765,0x1ce0ce05d829014609e),(1766,0x1e00ea05a02a00e006c),(1767,0x7f03e00f005f),(1768,0xfe067027013005801e00e004000c004),(1769,34088820318250),(1770,0x1fc09803f0124052009),(1771,69825901379663),(1772,0xff06702fc1760a3),(1773,0x7503981a8063),(1774,0xba04c00e806e017),(1775,0xd405b02d00f2039),(1776,0x30817c0a204901e4072035),(1777,0xfe078039817403a),(1778,0x7803a80c4044),(1779,0xe705f02e016e0af),(1780,0xf007502e816805c),(1781,0x6e036c17e09f),(1782,0x3fc1be0db06182fc17609e),(1783,0xfe07c03c01cc078),(1784,16108044348),(1785,0x1900b605a01e4090039),(1786,60480052314179),(1787,0x1e00ea07302d8150060),(1788,0xfe07803a80fc044),(1789,0xfe06a02e81680a8),(1790,0x1a80ce06102b814409e),(1791,0xd406702b814409e),(1792,0x3c019c0c2057028813c070),(1793,0x1fc0f805d02d0150078),(1794,0x2000ff07883ac1bc0be),(1795,0xfe06782fc1740b6),(1796,0x3a816806e0360188094034),(1797,0x3f81e00ea073833815c09e),(1798,0xc205b8288132097),(1799,0xfe07c03c41d20e606d835017607f),(1800,0xce05c02dc16a096),(1801,0x17c0b705782a413c09b),(1802,0x67032018e0c5),(1803,0x74833818e0c5),(1804,0x5f02dc16a0a6),(1805,0x1fc0b605a01f80f2039),(1806,0x1f00f007502e8168078),(1807,0x7f035415003b),(1808,0xba05a02a0074025),(1810,0x7803a81a803c),(1811,0x37c1b80db05d82b813c093),(1812,0xf007502d00b803b),(1813,0xfe05d02d015007e),(1814,0x3b01d60dc06d834019a0c4),(1815,11476992165),(1816,0x4001e20ee075834019809c),(1817,0x3f81f20ef07483381920ae),(1818,0x7f03801840bc04e026012005c02c00e004000c004),(1819,6913015815),(1820,16108044477),(1821,53882311516228),(1822,0xde06d832018a0c2),(1823,0xdb06702b8136093),(1824,0x6102e014007a01d),(1825,0xa801c00c205c0270130090020),(1826,0x3f813007603801b8068020004),(1827,0xe705f02dc15e096),(1828,0xc201c00c205e0270130090020),(1829,0xce06202980e006e026),(1830,0x6f82e8136095),(1831,0x3381840be05c02dc13c092),(1832,0xfe061027013007e03b016004000c004),(1833,0xde06d832817609d),(1834,0xdc06d8328174095),(1835,0x6a83301840ba05602ac144095),(1836,0xec075832815a0a3),(1837,0x1dc0ec075833814609e),(1838,0x3b01a80c805401a),(1839,0x7883b01d60dc06d83341920c4),(1840,0x3c01d80ea05802b41540a4),(1841,0xff073831815e0a9),(1842,0xdb05f02ec15409f),(1843,0xea05d02d00d806a),(1844,0x3601920b80548274132094),(1845,0x1cc0ba05b01fc0cc05e),(1846,0xf007302e8168066),(1847,0xff07603ac1b60ce0660278136093),(1848,0x7803981740b4055029014606e),(1849,0xf007302e81680ad05502a414606e),(1850,0xdb06602b013e09b),(1851,0xee07603ac15e0ad),(1852,0xff07603ac15e0ad),(1853,0xf005d02d00e005c),(1854,0x1fc0f0077839819c09f),(1855,0x9501a807803b01900b004401a),(1856,0x23405a01f8070036012),(1857,0x1fc0ce061027013006a02c00f004000c004),(1858,0x5d01fc0be03a),(1859,0x1840be05b82a4144092),(1860,0x1d60ce053029014609e),(1861,0xce05702a013c028),(1862,0x610288136097),(1864,0x1e00ba05a02a00fe070),(1865,0xce062027011808402900f0048020004),(1867,0xce05b82b8132097),(1871,0x1d40dc06d8314174095),(1872,0x1fc0f00730308144092),(1873,0x19c0bb05b829014609e),(1875,0xcc05f02ec14609c),(1876,0x3f81e00ea0738308144092),(1881,0x73837c19e0a6),(1883,0x3e01d40b605a02a00d403c),(1885,0x7803a818a062),(1887,0xff07883b01a00af)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2438425 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4a637c48b1051 0x8ba687c1d504ae 0xe4c6874d258116 0x94c20c43939042) (w 0xe4c2ab814715fa 0x7ac16b807303b2 0x26b21c9c9551a62 0x238c4a688d103fa)) (q (w 0x106612b8bdd0caa 0x377c4688cd31c89 0x238c48388670fea 0x2a1c0a38afd0f56) (w 0x106469285570262 0x2554698806f0726 0xe4e133857503d6 0x20ac42f8e8311d1))) (q (q (w 0x2a4446044199172 0x1fb420c4d0f91ce 0x1f944118dd08833 0x2a441c088c310b2) (w 0x343c2c185850832 0x1b6437786eb0c8a 0x99c1c9826d0abe 0xfc411881c28727)) (q (w 0x63c0ea82570d6a 0x5346928ae70332 0x34c416b806f00e6 0x39dc57e41c38aae) (w 0x155c0e1814700c6 0x15d413381eb0726 0xe4e3418e5a8463 0x5235ac01d1af9)))) (q (q (q (w 0x28ca1c9cd110726 0x19544ab4859983e 0x1f3c13185b30c4a 0x4f40a083930f8e) (w 0x32ec2aa848300ea 0x1054131c6b51a46 0x99c2ba81eb0bfe 0x219c6e842318462)) (q (w 0x16142b489071066 0x1bac1bf89050b06 0x54c63d88e30dda 0x15a460f841882a7) (w 0x239c45c85830b0a 0x33046258236882b 0x59436c86eb082a 0x7ac0a98cbb02d2))) (q (q (w 0x1adc31682670aea 0x54e11889430c96 0x320a118c08f091d 0x241c48488670fea) (w 0x1ff44378c82846f 0x8da133c91d123e 0x16142df423782a6 0x23e2133c2670b06)) (q (w 0x19bc439883f0f72 0x18cc5e58c7b0cd2 0x307c13344158aea 0x334c51b86d9118a) (w 0x21dc4218805124e 0x23aa133c5ff082a 0x7aa20ac8c506fa 0x373c11b815304ce))))) (q (q (q (q (w 0x8de6108e5082a7 0x1bfc6c0890511c6 0x27d466989a91c6e 0x241c70781530b66) (w 0xbec0e58e7e84cf 0x2ec43b8816102ae 0x2a4461086ff185a 0x16fe170837d19a6)) (q (w 0x38d23dcc3ad1861 0x27d4641c6fb0cea 0x1fc443188f7105e 0x23dc6698c1f1686) (w 0x54c35386d91176 0x7ac2ff88f904ce 0x314464a89428fe3 0x10a457d482f801a))) (q (q (w 0x26c214844c992b 0x1af4697409b8142 0x330c25b862706d6 0xb6c61886490906) (w 0x19541cc84c7105e 0x7ac2ff86fb0dfe 0x2302263c26702a6 0x10622dfc8e70b7e)) (q (w 0x22e460f8aff0312 0x1bfc66985bf046e 0x27d42d98e371352 0x14b220ccd810db2) (w 0x132460989d9021a 0x308427488171802 0x23a448e89c5185e 0x360420c883f1002)))) (q (q (q (w 0x54c37d86ff054a 0x131c3f882670c1a 0x172413c86ec84cf 0x2abc47d44198c8e) (w 0xe6401088d8898f 0x1bfc5d0897903c6 0x26a404d87d713d6 0x27d42148aff01c6)) (q (w 0x142c3694021898e 0x28cc0e582ef12ba 0x292c5d081630f22 0x172452884191456) (w 0x200447c89270c66 0x2b8c0108873107e 0x7ac2ff815304ce 0x28404e85b08043))) (q (q (w 0x7ae2bf88f682a7 0xdba133c0171911 0xac41b844c784a2 0x1af662781430b7f) (w 0xe4a3c8cb6f0dd5 0xdd40cc81431286 0x34c43fd82611666 0x39643fd47f192ee)) (q (w 0x243a2a8c5510296 0x15441ba482f8042 0x20fe36c882e8aa3 0x192c12c89af0aa1) (w 0x243c69187910716 0xe3a2a8c0210abe 0x34c46b287fb0c92 0x2e2a3c8c9770fe2)))))) (q (q (q (q (q (w 0x2f2c5a1861b0cda 0x2d9c20685c90396 0x16cc4088883124a 0x24cc4328b6f06b6) (w 0x17fc2aa84711202 0x232c2a8879112e2 0x8449685b3107e 0x154470f88f08aa3)) (q (w 0x39da336c021105e 0x12240a38d8900c6 0x98c0e185550aae 0x2a443168b6f0abe) (w 0x17fc41f88cb1982 0x1544478882f0cda 0xbf43d040638042 0x191432385cb16f6))) (q (q (w 0x232c0e78333195e 0x2044441882f0db2 0x15d449685b31272 0x110401088b500c6) (w 0x1b6448741c38c12 0xd0c1d6831e84c7 0x174c4ae81f111be 0x142c0f180e3183e)) (q (w 0x28d45168aff1742 0x204444186d91196 0x24944878575109e 0xc7e49685b31202) (w 0x2c473f8e811ba5 0x265417b81cb04de 0x39722a8c2e106fa 0x142c059895d0372)))) (q (q (q (w 0x1d7451a8aff1742 0xb8460f86d30ba6 0x23c456786d91196 0x2404492890f063e) (w 0x220c29d81c30bfe 0x24b42d9884f1022 0x8603185750042 0x364a031cb3d1215)) (q (w 0x321449041c383f6 0x10646eb8c82863f 0x370c2d98cd3159e 0x202442389291242) (w 0x1b6448345d390f6 0x180c22085d3190a 0x1424217466d8042 0x2c2c0c485290a5a))) (q (q (w 0x199c2b48a33102e 0x33243758b43183e 0x230c6e486fb0dfe 0x18ec4398801123a) (w 0x11042e9866d190a 0x303a2e9c0210c06 0x1bac13c8163093a 0xbbc409466d8dda)) (q (w 0x20a415047918dda 0x27440e887908fe3 0x20444418441154e 0x180c13188cb0c76) (w 0x24dc49685b3124a 0x119a010c5d30042 0x11fc21f45d38a02 0x2f4c3fb47fb88f6))))) (q (q (q (q (w 0x20be0a5808e902f 0x20fe45c83351119 0x198c58882970d5d 0x25c62418cac852f) (w 0x26561e38dd91bfd 0xecc387854f129d 0x326c1de8392935f 0x1894311854d0e1e)) (q (w 0x19fc4aa8719135e 0x165c2ab454d8042 0x122c3e58be50026 0xb5c68886231cf2) (w 0x1f2e33f8bdd03b2 0x35b438583bb1bf9 0x2f7441689af8e32 0x38c403a84fb08b2))) (q (q (w 0x397c01087190cfe 0x28d6006854d0c12 0x19fc38c8c43135d 0x28d405e806f0d6a) (w 0x165c38749af8042 0x1f2c0d84a35877a 0x254c27f41b1817a 0xb6c36381b100e2)) (q (w 0x28d41c989af0bfe 0x8433f854d0e32 0x15361d98be08363 0x32e43948c231939) (w 0xe641dd8013181a 0x28ec3858c43170e 0x319a3e5c395146a 0x18ac24480150776)))) (q (q (q (w 0x1f2c6a781db00ce 0x19e2a6867f146a 0xc0c0eb8c431bfd 0x26d41f5816d0776) (w 0x28d41ca80670696 0x1ae44a1864b0c92 0x8433f81b10d6e 0x4c2fd40678db2)) (q (w 0x153605e80208363 0xe641dd80170361 0x2f1427d8a3b0e16 0x19fc38c8a350726) (w 0xe641dd81b08d73 0x1ad451d8c430e16 0x1c6451a83930d72 0x84304854d0cfe))) (q (q (w 0x122c0b941b180ce 0xe4e33f870882e7 0x13fa2a6c07112e1 0x1b1c2a683930b2a) (w 0x6c42ff871905b6 0x30320d8c0210cfe 0x4c65c8bc117ae 0xf14587808c8727)) (q (w 0x32e46608bc08a9b 0x1ae61a983f08d6b 0x1ad2363c70b0041 0x18b4384859515d2) (w 0x1adc05e8021146a 0x8433f80670362 0x2a9400b8a6280cf 0x5c55c87ce8363))))))) (q (q (q (q (q (q (w 0x1a3439480150026 0x14fc2ec46b78caa 0x219c39d84290ede 0xa40b18279120e) (w 0x292c61988d114a2 0x14fe51588f310d2 0x186a3b7c9470bb1 0x924511861719b6)) (q (w 0x58c13c836f1466 0x30cc014849d06f2 0x28ac4348a4b0c66 0x21cc04d88628f97) (w 0x1fc19a80f48137 0x15d433c855103e2 0x1efc3b0877f12ba 0x142428587090eae))) (q (q (w 0x258c396873f1466 0x14ec1708c1f0da6 0xa8c32a84290dee 0x210c43b88eb1686) (w 0x1b6446280a9100a 0x2ae452885d90caa 0x1a9c2ff88fb0852 0x19c571891f124e)) (q (w 0x17522a8c0210e32 0xfe41fa899b0cf2 0x1843df87a3081e 0xbf43d4864512c6) (w 0x1a7419981cf195e 0x20944028877118a 0x110436c8927115e 0x1a9c37b85510c12)))) (q (q (q (w 0xbf6033802115c6 0x1b1a2a8ca6d1795 0x165c35a86b70776 0xbf431985510b2a) (w 0x1a7601087190bfe 0x1b6434e83b30f95 0x2b8c29d85ff0136 0x1a7617e802100ce)) (q (w 0x84363c71915d5 0x1ad636c86b48eaf 0x15442ca85970eae 0x8438c82fd0c66) (w 0x2f2c32a870e8aa3 0x1e6c0e783e08f53 0x389c00b8015181a 0x1ea42ca85970eae))) (q (q (w 0x157c24e816304f2 0x21a45158a4b18f6 0xd6c38c86331866 0x2a0a3abc0210766) (w 0x1d5c17e47a98caa 0x2bfa17ec5510d3a 0x142c4bc89470b02 0x154617386d30a12)) (q (w 0xcb40f682e71081 0x14fc1dc83ea8d3b 0x1c642ff82db0696 0x23443c78b7a8a7f) (w 0x229c220869d081e 0x1843d1853f0c12 0xdf44838867117a 0x12741bc82790702))))) (q (q (q (q (w 0x28ac5258c7b11c6 0x1c643198c3310d2 0x840338ae31212 0x54410453f85fa) (w 0x1d5e00980170c13 0x341c2ba8d810f95 0x19c571853b1212 0x8429f83b305fa)) (q (w 0xbf61d98d0680cf 0x1c2a29fcc43152d 0x341c572878f8d1a 0x20964a18d108f7f) (w 0x21062858581128d 0x19c1de83bb0a7d 0x1c643df80210e32 0x1fc2033c0670042))) (q (q (w 0xdf465c453f8912 0xfbc5a247bf9782 0x129c2ae47f1920e 0x4c23d807490c7) (w 0x59455248698282 0x2f1c0454873831e 0x27fc73d4971878e 0x8434a8622935f)) (q (w 0x12d42aa4a638912 0x1224531883914db 0x298e03380210d2a 0x2a0e5ae855f0dd5) (w 0xe0c42f881311cd 0x204e01486ed1982 0x1b6455f8ab71bca 0x230a553cb5d0882)))) (q (q (q (w 0x2a9a55fccc10db2 0x1552553cae30772 0x1c4c574c4d91506 0x298c3018021154e) (w 0x195c5e54aa780ce 0x298c484890b120e 0x36b2531caa700ce 0xf400f85b302ce)) (q (w 0x4c39481bf002a 0xef41ec83d5002e 0x2a2437541678776 0x7c31d86b4954f) (w 0x1ad600b8013002a 0x63c1f4834b135d 0x2bae37783790aba 0x1b640e289d11cf5))) (q (q (w 0xb5457586210526 0x157c37783791a46 0x1a5c35a855f14b6 0x2c4c4d64aeb8e26) (w 0x120c310808b00ea 0x155c1fe8147027a 0x1a5c35a8aeb1a62 0xfa21fec7130caa)) (q (w 0x18ec55f462185aa 0xff449489ad91d2 0x19c3028a6302ce 0x59c38943fd8042) (w 0x298c0b3c6050042 0xef43894abf80ce 0x37944098e0895d7 0x11c436c8a15156e)))))) (q (q (q (q (q (w 0x1a8415b8a830aaa 0x181455f86551342 0x2b8c53186030882 0xff603383fd16ba) (w 0x3282301c27907c1 0x1baa409c013002a 0x28562af89a19636 0x2e22304c0130c11)) (q (w 0xa5c356866d02c6 0x274471b86ed1ab6 0x27c2d989a90c76 0x238c4d0890b0446) (w 0x2854698860902f6 0x1a5c32a853b120e 0x298c1fe8021157e 0x205c484460980ce))) (q (q (w 0x2d74375855f1216 0x298c0b386550cdb 0x59e033860907fa 0x64e0c9819d0259) (w 0x1ad21fec69515d1 0x1c2415c83fd077a 0x8403381670e1a 0x18261de875687fb)) (q (w 0xff433686b58d2a 0x1c3438486550572 0x59e0b380670042 0x1c4a15cc2b90c11) (w 0x122441443fd8772 0x205e2dd8b6a8cdb 0x26a672d8e6f0119 0x23b44708b4911d5)))) (q (q (q (w 0x127471d4a1591d2 0x1826304870c94c7 0x6c242814d0ab9 0x2ad44764abf8126) (w 0x2c2e26c848e95d3 0x1822589c3251191 0x1c54384868d1886 0x18260b386d502ce)) (q (w 0x29744848669121d 0x182459ec905121e 0x1b540b34609920e 0x393a304c60916d7) (w 0x1b5c0b34b879b0a 0x26042fe88e312c2 0x102304c1670c12 0x1b543044981837a))) (q (q (w 0x1b5c4b0460982ce 0x182630480629717 0x1c3438483bb0d69 0x18240b3890f0e2e) (w 0x19545e589088d6b 0x243c35a87170e12 0x243a304c1670c12 0x54700406380c6)) (q (w 0x10c04785d28d6b 0x2f1625a86528ba7 0x39f25e9ca031179 0xad41094bdd8126) (w 0x2f96748893697c3 0x1822606c3251069 0x2dac48381670daa 0x18261cc873882cf))))) (q (q (q (q (w 0x1b2a595cb2b0249 0x5c41f94b6b895a 0x12d45b5417182ee 0x5dc0b8857282ef) (w 0x5de1aa8dfa82e3 0x5c416d8b8b11c5 0x1c6c36b816702ee 0x1b2c30e86c882e3)) (q (w 0xb6c241848909fe 0xfc259ecdfb167a 0x243c6fd82db140a 0x155459e85311646) (w 0x1b9c0b886d70aae 0x241448381670e36 0x241c03186d702ee 0x247418f892482e3))) (q (q (w 0x1c4253822e82ef 0x4c00b8a9b1616 0x157426c82b8845f 0xe643848a030262) (w 0x5c438b8b530e1a 0x504062417191c6 0xae64e188d08283 0x293a18fc90f120a)) (q (w 0x2a2c27f4a4f8a16 0x2bc73f4a8b8d96 0x2cf62bf8aae9647 0x7be33181ef0bad) (w 0x257243ec35310f9 0x258c519894103de 0x100e201880a83df 0x322a249c49319b1)))) (q (q (q (w 0x6846f6480b812a 0x2e2e1708e5c96d7 0x2122a6c6970a99 0x16ec6d7408585c2) (w 0x146628c8e9e9847 0xc2409c0171025 0x2446cc403185da 0xbe00b802e989f)) (q (w 0x2e1a633c0911c25 0x16444e44b87867a 0x272602a8bbe8b23 0x2c222e9c03d0ba5) (w 0x14bc3be4b0998f6 0x2efe0a58c1c8efb 0xafa60ec01715a5 0x31ec430409f813e))) (q (q (w 0x13965d484e4857f 0x3462430cba9184d 0x68462743918722 0x27264e481de984f) (w 0x1df2275c6f709d5 0x19c42d3477d809e 0x19c601387908b4f 0x14020b8c1711219)) (q (w 0x543e744af895e 0x1e3a3c8c013002e 0x165c3ab83bb0e2a 0x2fcc2d0478f8b2a) (w 0x258416d85fd1532 0xbb43c7871b063e 0xd5c2988bf0863f 0xc7e18f88e28f1f)))))))) (q (q (q (q (q (q (q (w 0x1a5c4848d951215 0x238c3ab83bb0e16 0x165c2ca831f0e2e 0x2fc418f806297e3) (w 0x1b0a0b8c90702e2 0x32e218fc6c915e6 0x29ca579c8eb138e 0xb6c54c85a10342)) (q (w 0x347a1aac71b06aa 0x5c44864a7380a2 0xaa4109417196a6 0x243254cc2470486) (w 0x394c412417182e2 0x195458748258912 0x2fc637f86fb0732 0x313e1e2869713b5))) (q (q (w 0x1ca2641c9551789 0x103a627c927189e 0x255c2ea8bd90856 0xf144ca4c898b66) (w 0x1534245862a932b 0x1a22a6c69704be 0x165c4b88c8b8916 0x5246df89718122)) (q (w 0x15340a58cf29937 0x32861e38c9a8a9b 0x310c4ca873d0ead 0x1c8238accef0e2a) (w 0x10ac6fa473d81e2 0x310e6478264932b 0x6fc53e8ad71939 0x194c5e2897c95af)))) (q (q (q (w 0x18e031890692fb 0x153400a8dd91935 0x32b61e183509937 0x242448783ef14a9) (w 0x242c07488a69987 0x5c44838045117a 0xeaa66cc6d70dba 0x6446d285fd06aa)) (q (w 0x1cc324838f1b76 0xc6418d8c3100e2 0x1b740b883ad068e 0x23cc2148a4c871f) (w 0x1fc21d5c8d10b66 0xc9416f83ab0f1e 0x11445e88a711a2 0x33641c786dd02e2))) (q (q (w 0x2954487438f920e 0xd1c18c81e31212 0xe3c36e8171075a 0xeac0228cc28757) (w 0x241c1c786dd02e2 0x336436e81710e2a 0x12cc20f41718dae 0xeae148897c871f)) (q (w 0x27822fec28d03c1 0x2ac42ab4715877e 0x12ac280478f8aba 0x24223f8c46d08d6) (w 0x293637689e18c66 0xdd252ac6331189 0x80412245bf8b7e 0x24fa168c2d11563))))) (q (q (q (q (w 0x22c0348265094e 0x330e04980910292 0x2014421887712c9 0x1c4037865292cb) (w 0x230c60388ca99b3 0x2440498c8a99b7 0x2f1c6df808a9917 0x2262645cc8b0292)) (q (w 0xfaa677c895190a 0x302c0464cf396a2 0x341e4bb825b04a2 0x77a263c4c700e9) (w 0xa9c1b74d0f851e 0x179426e85e89a23 0x136426a85e29a33 0x17a443a85e29a4b))) (q (q (w 0x27740e08e649a5f 0x39946964d4f8bda 0x35f62f282090382 0x10e44ee86930ead) (w 0x36466c889dc9b0b 0x36426c9c0171b09 0x4400b80150086 0x23a6c8cbc71916)) (q (w 0x25dc3488d31161e 0x24c4b685549b2b 0x320c4c84d99812a 0x17a47198d849b4b) (w 0x1040218845011a 0x34c46a1838b1666 0x155c0a4897702e2 0x341c6e28c0a9a87)))) (q (q (q (w 0x1cc02281e09817 0x3aa424786d71b96 0x5246a18e0b1816 0x25dc0b885550aae) (w 0x359421185ec83c3 0x11ec26a8a690bee 0x302e04a84d91a4a 0x24144858a5f1211)) (q (w 0x36be1bc8a4c9a87 0x36647548c0b0aa9 0x5c44bb81e11b2a 0x442fa8d9283c3) (w 0x2f1c6458c831b22 0x2422605c1e102e2 0x302c0f0855f1456 0x252621b89489817))) (q (q (w 0x27a60b88ea913d2 0xfaa6c9cdaf1661 0x1ffc1ab8d958dbe 0x17dc16e8daf0512) (w 0x36944f48d931a32 0x25546058093012a 0x7860b88bc703c2 0x250c42281431365)) (q (w 0xa265e38d910cfa 0x52469784050085 0x17a21abc5550aae 0xc7a3ffc0410086) (w 0x5c21982d30d12 0xd5c4aa8cc31a5e 0x5c42f782890ffe 0x1f8a144c71b178e)))))) (q (q (q (q (q (w 0x287400a83578292 0xa260b885ef0512 0x1c6c6b28a6d0d81 0x10dc267808f1662) (w 0x1a1c68c8d250bc6 0x2f1c0b885ef0512 0x260c2f241e183c2 0x3612144cd2f06f6)) (q (w 0x11840ba8bbf0116 0x129c2458c830ae6 0x17d40f0855d0aae 0x320c4ad417582e2) (w 0x52c1b68d851a62 0x17d40f081750292 0xebc1448e0b02e2 0x5d60f081710762))) (q (q (w 0x7840ba83b11aa9 0x11864318aac82eb 0x26442448c830aa9 0x10dc20347e382e2) (w 0x15740a589e88fff 0x71a431c1750fc6 0x218c26c8d2509aa 0x2540f08171075a)) (q (w 0x135453441c782ea 0xdb46a9486389b2 0x1b5c2aa855d12aa 0x2556348898a86db) (w 0x34942aa855f0599 0x177427042cd82e2 0x5c42fb836d0bbe 0x16d432c861486db)))) (q (q (q (w 0xdb4238890b1212 0x1f8c5ae82cd121e 0x7840e38175148e 0x71e244895482eb) (w 0x5c42f783b10511 0x20ba166c17503c2 0x34942f1855d086e 0x5d42f782cd0d0e)) (q (w 0x2cac29a436d82e2 0xf4c1e786e706ea 0x1b5c38d86c907ae 0x7046b98053020a) (w 0x1c8c2f181ff0416 0xb3404986871a32 0xdb400c801d143a 0x5c40ba85ef03c2))) (q (q (w 0x52c230897682eb 0x2114245883883c3 0xec43518d4e859b 0xdb600e80190122) (w 0x22721e7c1cf1149 0xf4e46588df0e72 0x118615782b30bc9 0x16fa270cc4306ed)) (q (w 0x97c31585530756 0x178a1d5c0110d26 0x168429ac4db09be 0x177e0b881750bbb) (w 0x1b9e2a9847f127d 0x2d4c4858c6b114d 0x177e0b885df0bee 0xeb41a3836b1b29))))) (q (q (q (q (w 0x83c3158b5112fa 0x135c26f89910cda 0x1d5c1d585f71d66 0x5d42ef85dd0756) (w 0x71c00a45f782e2 0x5d40b883ab0bee 0x5d461381c78bbe 0xdb46518d7c8757)) (q (w 0x24404986a3003a 0x71c0d081710756 0x1954165436d82ea 0x120c4be86230597) (w 0xdb42ba8c31191e 0x5d40e381a10292 0x71c2f785dc838f 0x13821b6c17102ea))) (q (q (w 0xb2c6be43ab8122 0x17bc29a85750756 0xdb40ba81490342 0x1f6a165c171038e) (w 0x2fcc165867d1b7e 0xd540d081490122 0xdb40b881c70bde 0x8342f5417582ea)) (q (w 0x1a6421b85e2838f 0xd561e28c5c8597 0x546ec869b1af9 0x10e434d8b7c86db) (w 0x1d5a2eec01d002a 0xecc5688d670b2a 0x177e0ba81710e2e 0x5d42ef859715a1)))) (q (q (q (w 0x15540b58abe82eb 0x101469745df8aba 0x10e469745f79a4a 0x1ce63498cb48d47) (w 0x1f6e38b8597194d 0x2b2a3f1c59513bd 0xb2415d482f89de 0x72c52742c984a6)) (q (w 0x25560498970914b 0x256e00980170079 0x25c62ca86950a7d 0x25564aa854d1782) (w 0x260e2ca8597002d 0x391a4c8cc930fe1 0x111c20749b38792 0x2bb469649e9892e))) (q (q (w 0x1a61658068943b 0x1a8e2ca85970d45 0x1b2523ca9d1199 0x35941b7406d8766) (w 0x260c2fb8461096e 0x140c2cb864d0d46 0x24c2036c06d0766 0x1c6450e45f78c66)) (q (w 0x16542cb806d0d0a 0xdb400b834e80db 0x29a60d68ac4943b 0xd542af83571439) (w 0x1b456f869903c2 0x28fc00f4a1d8766 0xdb43c88267002e 0xd5450e85570292))))))) (q (q (q (q (q (q (w 0x1a640f0865516ba 0x1b456e806d15be 0x165c70a8d2e80db 0x1a21b6c06d0b2a) (w 0xdb41aa8e3d18a2 0x153c4ba406980da 0x1d2036cd230ade 0x12dc6b282cf045a)) (q (w 0x10142ad81430c9a 0x182c34d85031cc6 0x1b541e2806d00d2 0x1b421c85ec80db) (w 0x182c2ca869b0406 0x1dd2036c0690daa 0x30fc04b832903a2 0x1b645e08a630d66))) (q (q (w 0x2ad454085b50c5e 0x1f4c3cd879309de 0x4c1338791003e 0x1b4572898315ae) (w 0x165c2ca85dd0aea 0x1a436a860b042a 0x203c731898280db 0x182c0368e17001a)) (q (w 0x1b62ca80690daa 0x252400b83c706ad 0x1f4a116c06d06aa 0x1a642ee8357930a) (w 0x11c40a48adf0caa 0x1b42aa855712ee 0x5242ee834e86db 0x2b7c34c81e10f1e)))) (q (q (q (w 0x1b4116836d0abe 0x211432a898480db 0x1a6467341e18fa6 0x11c40f085dd03fe) (w 0x193400641e192da 0x2bba036c06900da 0x1b4342865d0e32 0x5a116c5970b2a)) (q (w 0x8b417e434f9292 0x1972034c06900da 0x1972036c5950b2e 0x1b429f8b39078e) (w 0x1a6034868f0a9a 0x59413483bb0b39 0x156c0a6880700de 0x398c21c84050036))) (q (q (w 0x16542cb85dd0c16 0x59603486d50d36 0x13bc03686550e01 0x1e44009801f0fa6) (w 0x17740b2898304ce 0x59654185950b2e 0x2ba2116cd9d11cd 0xbf666088eb1552)) (q (w 0x13bc55a821b0899 0x22ec462889f14b2 0x37345ae822d05fa 0x1b642f2820316ba) (w 0x34bc4c18421131a 0x165c2ca80690d46 0x3034464416582ca 0x86e45988ef11ba))))) (q (q (q (q (w 0x5941b6c719193d 0x369c64c814c8a7f 0x1b641c9454f801a 0x1a436a853f15ca) (w 0x5942f985950b2e 0xe4c1b68d2c8727 0x5942cb85950d0a 0xe4e1dd8c5c82cb)) (q (w 0x1c340cc801303c1 0x18520f0c60b0fc6 0x14fe5ae8bb70b6a 0x135409282330bd9) (w 0x30428e865d0a72 0xef41ea83db1b6a 0x14fc32a871307fa 0x182c034839303c2))) (q (q (w 0x314423885570daa 0x2b7454181650aaa 0x66414441e182ca 0x8a414945398aae) (w 0x14e2114c2d507d2 0x14fa29cc5551a4a 0x14e438986550d0a 0x7840b2855508e2)) (q (w 0x1c6436c8de883c3 0x157c0b280690e12 0x1a146c3416583c2 0x5960f0855f02ca) (w 0xb320f0c45f1a5d 0x10e400d848b16f2 0x1b403486d503c2 0x17740b2868f0de2)))) (q (q (q (w 0x1b41b685950b2e 0x1972034c1650d1e 0x254c2ab83930332 0x19720f0cb390d1e) (w 0x19b41c982cd877a 0x117e3478b391a46 0x59403481e183c2 0x5960a3878e80d3)) (q (w 0x11fc29ccd6506e1 0x295a2cec4070aa6 0x52c25b808d1aca 0x2ca42df45dd8aa6) (w 0x10f42ce85dd0d47 0x2d7403485030b2a 0x195c62b459d8c9a 0x5421487d3003e))) (q (q (w 0x260c39480130f22 0x165c2ca85750b3a 0x1a45718ebb00d2 0x1f4c5a4801e8b3b) (w 0x376439480130f22 0x165c2ca8b6b078a 0x167654180690b3a 0x1b645ae8a3d1429)) (q (w 0x1f1a2cec59d00d2 0x1f4c00f87cf1692 0x96c6ec836e8bbb 0xa3c362425b802a) (w 0x9923bac2d7048e 0xdc41b785531966 0x96c1e285bf0296 0x31622dfc5950b2e)))))) (q (q (q (q (q (w 0x1c2c39487910caa 0x1a438c83b315de 0x16742cb85950aea 0x1c64169831e8f8f) (w 0x28ec64e47cf8d1a 0x176432a866b0aa2 0x1e4c3cd85bb18ae 0x32e413384290fa6)) (q (w 0x1ca40098791002a 0x16542ba87cf1306 0x1b5403387c70b2e 0x14fa2a8c59d00d2) (w 0x155423887130caa 0x16762a883bb0e22 0x177400a847b1d4d 0x25dc0a1814912da))) (q (q (w 0x3304530447b8766 0x1b6450a8b5d0a7e 0x155c2ce847b08e2 0x11ee03485510aaa) (w 0xecc387868b0d6d 0x15442ab81490e32 0x1c3229fc06908f6 0x1a2c11745dd8e32)) (q (w 0x155c2ee81990e12 0x167429f87190aa2 0xecc2ee447b88f6 0x154423d8a830a7f) (w 0x157c7148a148b3b 0x1ade23d80690b3a 0x1c6416c8a5b1515 0x15bc691855f0d6e)))) (q (q (q (w 0x1674034855102ce 0x138c53a447b88f6 0xb5c0ec82468aa3 0x11ee36c847a85af) (w 0x17722cec1f1149d 0x236a117c22f077a 0x12fc3b745dd988e 0x315c05b80f30d9a)) (q (w 0x2bfc5d08a2d0892 0xd0418d46b78852 0x1ca42a689ac8683 0x165c2ca847b1252) (w 0x30fc61d476f80d2 0x3cc62b86610cc6 0x10a457f80ed09de 0x5456b8033003e))) (q (q (w 0x260c13380130f22 0x165c2ca85750a9a 0x60c0be81ee8cc7 0x1984366850b0b5e) (w 0x2e8461f81ef89de 0x10a457f8c57145a 0x20ac47688b909d2 0x2c62330c8e70fda)) (q (w 0x13bc52c844d0432 0x13a461788c706fe 0x8661168cc10dda 0x18944d48e570189) (w 0x396c716808d1cf2 0x1b342ec82190c5a 0x10a457f8a2d01c6 0x1a5c28185971332))))) (q (q (q (q (w 0x198c04d82950cc2 0x10f441685750ede 0x86623d80690b2a 0x1b342ee8cff0bb1) (w 0x2bfc51686b701c6 0x102404d89990852 0x8642af89ae8137 0x198c03483bb0136)) (q (w 0x26e2ba876f08f6 0x238210cce8106c9 0x10f647e88bb1882 0x11ec3b786630136) (w 0x2e840f78c588137 0xcc00f8aff145a 0x13a4617879b0f26 0x4c3c880151782))) (q (q (w 0x26c4c182671972 0x16542ba847b0cc6 0x26e36c876f0b2e 0xb6c2148a951d15) (w 0xc7c64e87910e52 0x19c38c8a3b0f9e 0x165c2ca809b0cfe 0x26e23d86d500d2)) (q (w 0x7be34b83bb0e25 0x314a226c09b08f6 0x25e458a450393f2 0x315c2be89950bb6) (w 0x1e6c3c986550852 0x5c56b879115be 0x2ccc4b8872904ce 0xecc1c58c8b178e)))) (q (q (q (w 0x26c23d80690542 0x204c66045db889a 0x10ec28287448bbb 0x254c24485df0ade) (w 0x10ee04d847b00d2 0x141665c85dd1781 0x10ec04d844d15d6 0x20bc494443b8bb6)) (q (w 0x10ec32a88f9123a 0x340c21e406980d2 0x1a62ed843b00d2 0x3b41978c810195) (w 0x1a636c80688197 0x26c034867f1599 0x250c573406988f6 0x15542ab8483027a))) (q (q (w 0x96c046409b9a62 0xabc373443b945e 0x104c21985ed080e 0x2340a586a2887b) (w 0x2d7403989c91b96 0x123c6b2843a889b 0x1654034843d089a 0x2cfa21dc3c50b2e)) (q (w 0x2e8a226c3dd07c6 0x5743ea817d0306 0x16bc2d48a610a5a 0x9046e68df70d5a) (w 0x11341b782af054e 0x11366c0810716ba 0x3742268aa31add 0x116422a84570a3a))))))))) (q (q (q (q (q (q (q (q (w 0x138c24880710842 0x3ada226c417096e 0x3a8c6628dcd0f4a 0x16fc046837906d6) (w 0x154c0a5844d080e 0x19342cb85950aea 0x1c2c36a843b16ba 0x1cc4e48069082e)) (q (w 0x14bc28e444d878a 0x38e42df445581a6 0x105c226855b0ff6 0x10ee21d806900e6) (w 0x10ec6b286bd098d 0x19c221dc6d9078a 0x1a42208bc110ca 0x260c3e985b50f36))) (q (q (w 0x165c2ca80150026 0x18bc55a8b610db2 0x4c00a801f0fa6 0x165421d898304ce) (w 0x144234443b8b2e 0xe0c45c444d8c0a 0x8b42b5873b06fe 0x103c3cf8de91be2)) (q (w 0xa436983f91b02 0x11041fccb5d1bca 0x13c3024459956e 0x11ee5b8846508ce) (w 0x2df42108c5508b1 0x11fc046847b08b3 0x28a429785750922 0xaa41578e60896f)))) (q (q (q (w 0x13c0ee86050bda 0x74202846508ce 0x193425b848f00ea 0x11920eeca290a5e) (w 0x81c0208605080a 0xf2408d820d0402 0x395406c8a2903ba 0x1a436a852f0a3a)) (q (w 0xfe20eec43b0b2a 0x11fc046845915c6 0x1c42488b690ab6 0x81e55b85750882) (w 0x1792154c433080d 0x2774104845988ba 0x14741548209811a 0x290445b44b79caa))) (q (q (w 0x2e5455b82fd1112 0x17b473184c783c6 0x12dc24784050b7f 0x2d742cb859500d2) (w 0x8b42b483f88bb7 0x81c2ed8ae31bd2 0x15d40348441156e 0x81e0ee843b16ba)) (q (w 0x39b417e895f1189 0x391c0f182011b9a 0x2d5410383c90642 0x7765ae843b03ba) (w 0x153c0468a171579 0x1a40ee84090826 0x37a20eec43b0b2e 0x81e6f283f9093a))))) (q (q (q (q (w 0x1b3429384210b7d 0xfe655b8b5d040e 0x17942a7c45d0a39 0x391c1068c371092) (w 0x16fe22083f90792 0x3c2268a290ab5 0x1a436a8321093e 0x175c17e8a608bb7)) (q (w 0x39b42ed81e30402 0x2dc41038ab70792 0x110422a85bf15c6 0x2d7421d857500d2) (w 0xbf60ee801b0032 0x81a2dfcb5d17ed 0x81e55b83f915c6 0x1df410383c918cd))) (q (q (w 0x14646d380c30b7e 0x11040ee82fd0812 0x77621d857500d2 0x16a2103c5f91969) (w 0x2dc217ec49d092e 0x1b640ee43f9880a 0x16d44528ba483bb 0x16fe36c8bc08a33)) (q (w 0xbf4207879d0a32 0x16d455a85c716f6 0x1f4c3c980330c5e 0x4c00a8cb9003e) (w 0x10ec0ee898304ce 0x16542ba80690882 0x313a0eeca830b2e 0x35745bf443b8f96)))) (q (q (q (w 0x17542108407011a 0x15d429d8d810876 0x2d742cb85950caa 0xddc2a9869b15c6) (w 0x10ee0ee82b30e0e 0x14665ae86151ccd 0x288c28c84c10925 0x17541fa840f0f3a)) (q (w 0x361c6f2849d1cda 0x14ec21d84c195c6 0x1a6c03486550882 0x359412d443b83ba) (w 0x104c20b808d0982 0x1654220853b0876 0x1a6c03486550b2e 0x27dc260443b83ba))) (q (q (w 0x1954220853b0876 0xacc34d80690e0e 0x124a21dc6d903ba 0x371c27383f7131e) (w 0x7c3e98701130a 0x260c1338013002a 0x14ec0ee86550876 0x165c2ca80690882)) (q (w 0x96c2fe8dca83bb 0x186a103c819040e 0x27dc517824908e2 0x10f4103425b8b6a) (w 0xf142cb859500d2 0x1f2a103c6d515ca 0xf142da887f0a76 0x96c10386d515ca)))))) (q (q (q (q (q (w 0x24d43178ae5078a 0x1a6c3e542078daa 0x21fc29d83c5040e 0x77449885b515ca) (w 0x1b540ee8e1d0daa 0x81c2af8a2a840f 0x1b6436a81dd1262 0x81e318881683bb)) (q (w 0xd5400b801506ad 0x2ca467a425b8caa 0x2d7426c825b0d42 0x25dc238814915be) (w 0x2a0c0ee85550aae 0xd5e00b85d284b7 0x1c423f808b0299 0x8c409e8016878b))) (q (q (w 0x8c64a583c500ea 0x10521e2c353160d 0x1c4c32a8df1130a 0x11c4038814d0332) (w 0x96c0ee85550aae 0x14bc2fc84c687ef 0x13544318d250bda 0x1a7c2478b0b0a3a)) (q (w 0x96c118801d07ee 0x155c1c98b5d0aaa 0x21a2118c06903ba 0xe4c2aa8231028e) (w 0x1052118c1dd0aae 0x1c4c32a8df11796 0x7742ab825b0332 0x17b42fc820e87ef)))) (q (q (q (w 0x1354692801907fa 0xd3c552814d1616 0x8c4039806f07ee 0x155c2aa825b0726) (w 0x23b20a6c06903ba 0x2d7466088eb040e 0x2b8c28c8a611cda 0x1554238825b029a)) (q (w 0x96c36a8e1d03ba 0x342f1414d9506 0x2b6c26a89590c9a 0x2af40ee8555029a) (w 0x53428b814d0812 0x307c338414d8db2 0x204c60e85b313a2 0x153439480690882))) (q (q (w 0x1b644aa41dd829a 0x7760a68c9b03ba 0x10c00f879b0fce 0x260c0df801304ce) (w 0x16540a6854d1936 0xa3c5b142078b2e 0x211403a825d1cb6 0x12dc06c848b0906)) (q (w 0x8c629784550a3a 0x213212dc48b0551 0x147415784610bf2 0x11621fbce550c56) (w 0x3140818c37041a 0x396a104c5150412 0x374422806f12fa 0xaec101835881bb))))) (q (q (q (q (w 0xa2c4d983bb07d2 0x1d473c82530522 0x37406a80bf1702 0x154c24182090a3a) (w 0x165436a823107ee 0x1b412d82070b2e 0x1b64034814d0d1e 0xda45bb8888817f)) (q (w 0x230c66088e881bb 0x122c514847a8413 0x8c6297851d1caa 0x35403a83bb0591) (w 0x8d41198e89011a 0xfe42338465089a 0x395424584831452 0x8c42cb85950a2a))) (q (q (w 0x1b540348207017e 0x3a2206ac14d0d2e 0x23403a81d503f6 0x2da42ad848b0906) (w 0x194c245830a83f7 0x8ce038806f1072 0x14451483f908d1 0x2da40fd855b0c0a)) (q (w 0xe7406542358466 0x22e445b8c5312de 0x231c41188c11112 0x19c46ad40cb956e) (w 0x23b42d98c1f13a2 0x3604065822d1982 0x32e55b8209133a 0x32c4648cc111dd)))) (q (q (q (w 0xac415383e90646 0x1a9431583970c5a 0x40c06285531052 0x1b542ba80690882) (w 0x32e5c0814d0d2e 0x32a104c201093d 0x642065c1030282 0x82422685db095e)) (q (w 0x6c5b880cb0792 0x1a5c06a82350032 0x2fc11885970b2a 0x1b54034814d040e) (w 0x81c2cb85950a0a 0x165428240bf8db2 0x1a5c37840cb8b2e 0x2fc103814d0196))) (q (q (w 0x10fc23240bf8db2 0x326c0f0816701ab 0x254c29784550ba6 0x28a40a684831a62) (w 0x7720a0c0690aaa 0x99c347801f0f36 0x254c0a48adf1936 0x155c0a681ef1a62)) (q (w 0x195473841dd817e 0x1d438981d504ae 0xf400a813d0332 0x59c21f8469089a) (w 0x34c44a981dd03c2 0x7bc2aa8a290906 0x155c0a086d5029a 0x2bf20a0c069017e))))))) (q (q (q (q (q (q (w 0x5340f78141028e 0x50636c80bf0aae 0xd5a0a3c1ef0299 0x1a44b88c9b1942) (w 0x27b473641d5829a 0x24c2448a9a83bb 0x25c4650801283c3 0x31bc32a81dc840f)) (q (w 0x11942108d23087e 0x59c03481e10a02 0x117c2b7814703aa 0x504288814d017e) (w 0x19b41de801283ab 0x3520eec14d0e26 0x59c0ee86950a02 0x14440ea801b040e))) (q (q (w 0x15bc6918069028e 0x53405f814108be 0x114c50b40bf8db2 0x1a3c4ee806d108a) (w 0x2b4a036c5970b2a 0x3562cb85950a9a 0x1df20a0cd5b1cd9 0x194c147846314fa)) (q (w 0x105c209800d0c0a 0x18943168140828f 0xf400a825d0d2e 0x165c2ca81471322) (w 0x1b406a851b0a26 0x2fc20480690826 0x26420a0c6d5029a 0x8cc0fd860500a2)))) (q (q (q (w 0x3540a080cb0d2e 0x165c03685170a26 0x10240a686d50b2a 0x1b603480bf0826) (w 0x37ac144881f13b9 0x117c59c868f12a6 0x1a420b8413029a 0x35673a8cba8197)) (q (w 0x39b20a0c97103c1 0xf9414981c5134e 0x1420a3c12907ba 0x18744c881471ce6) (w 0x95c389870d0caa 0x37ac0c7819702ce 0xab4650808b01aa 0x146c0f785550aae))) (q (q (w 0x32c0a085170a26 0x104c204814d00da 0x1b603480bf082e 0x172c63a81cf1525) (w 0x207c2f640cb9ab6 0x189206ac37b0512 0x291a0a0c00d08c2 0x86c5ca8ab70622)) (q (w 0xaec0f18203041a 0x504329828b050a 0x13c68f40d581aa 0x39b42d98a850196) (w 0x105c28081030812 0x181453940cb8a26 0x35406580f90412 0x20e42a980c501c6))))) (q (q (q (q (w 0x153434b85130a36 0x16542cb85010026 0x2fc20b814d0daa 0x155a065c06d00d2) (w 0x145c0f789531c7e 0x2fc0a6806d0196 0x13c168406d8db2 0x1b1c03640bf8692)) (q (w 0x1c6416d8a308197 0xde43df85af034a 0x17fc23484e30dda 0x16d43198caf0f82) (w 0x544ad80431782 0x260c13380150fa6 0x15d403680690196 0x370206ac5970b2a))) (q (q (w 0x165406a84090196 0x4a06ac6d90b2e 0x16542cb80d50d8e 0x17c403340d580da) (w 0x1b406a87108207 0x35429f806c8283 0x5360b281b0828f 0x8ba0b2cacd00d9)) (q (w 0x51c0b2806d0d16 0x271a06ac0d50282 0x1c2a0a0c06d0e32 0x11ac29787c90c12) (w 0x51e00a895b00d2 0x18b40e78d171d15 0x10242d98d5b0b96 0x34b43948719028e)))) (q (q (q (w 0x327436a80690206 0x19fc2df806d1476 0x1b0a0a3c06d0282 0x2dc40a3416585b2) (w 0x165c0a089831a5a 0x40c06a867f0b2a 0x50636a806900da 0x32e468b862d1981)) (q (w 0x1c3c1cc83b30bf6 0x34c45e087191476 0x1a40818d2d15fa 0x1b433f809b002a) (w 0x254c36a80cb0282 0x59204dc6d901aa 0x15c469189430e32 0x1a436a81030136))) (q (q (w 0x1a603680d50cfe 0x247c4608c691155 0x26e2fc8cfa80db 0x15a455a8c690c05) (w 0x229c5678a270f4a 0x2414484890b008a 0xdb42ba87f510ce 0x223a065c35b00d2)) (q (w 0x6941f48c03069a 0xde445e82bd0cb6 0x330452c86ad0b5e 0x23cc20082230f4a) (w 0x241441988670fea 0x33dc52440d58c62 0x289c2b4873b0f3e 0x1fd42ba8acf0446)))))) (q (q (q (q (q (w 0x354220806910ce 0x2414484890b11c6 0xdb41dd82950aea 0x28a065c0cb00d2) (w 0x257c6448273042e 0x18bc55a8a490d5e 0x242448589070cae 0x32c14a8069120a)) (q (w 0x16bc1bc8bbc8147 0x40e48280d58dda 0x35a4148816f072d 0x5061f583f11aca) (w 0x1b2431684e30205 0x1c6416980670d86 0xeec2ba80a30d1a 0x327a051c0cb00d2))) (q (q (w 0x1a405181710e2e 0x13b45c481128147 0x32e2968afb01e6 0x38c45e80d10189) (w 0x2d141888cc113ba 0xcb4316848b0aa6 0xabc45386250c56 0x10843f38e6303c6)) (q (w 0x15d446882e70196 0x1a5c14a85970b2a 0x238c41988670fea 0x26ca081c0690a9a) (w 0x30dc210852d01c6 0x238c56782230206 0x15342ba89051216 0x28c1b680690d2e)))) (q (q (q (w 0xc52081c069121a 0x3cc1ce85290b3a 0x314c065842d13f2 0x32e1738acf0446) (w 0x1b2431684e301a9 0x1c6416980670d86 0x24141dd86970aea 0x19e03480a30206)) (q (w 0x17643d581e7114d 0x14b43668a4f01c6 0x35641987f50a4e 0x2cc0c489f117a5) (w 0x310447140f381c6 0x44e034890b0a9a 0x35dc45381c91b59 0x1b345278113117a))) (q (q (w 0x10b44fc80f30a52 0x2b3c629875d01aa 0x19c48580cb11a2 0x20cc482890711c6) (w 0x15d429d87f510ce 0x1a408183bb052a 0x2b0a033c0a30a9a 0xa243f3862b0bea)) (q (w 0x165c2ca82b50562 0x35603481710d2e 0x3292079c0370eb5 0x1a40b880d50e2e) (w 0x1d5a033c0a300ce 0x5414140a380d2 0x19c3ab40d58026 0x19e03485950b2e))))) (q (q (q (q (w 0x74a081ca291b3d 0x19c1c941138eda 0x9d425d8a6a828f 0x1ab44ca85690ad6) (w 0x289c71288170d5e 0x1fd448586310cae 0x596484890710ce 0x5920b7c5811275)) (q (w 0x2414033853b03de 0x19c3888069028e 0x257407887d0828f 0x3ec1a041b193f2) (w 0x5960b2890483a7 0x7560a483c706e1 0x18c43ab817b1b35 0x229c48586550d32))) (q (q (w 0xecc0228d7f0e26 0x238c41988670fea 0x242c31888bd1982 0x7543ab41dd95ba) (w 0x1a456f83890d32 0x2f2a0eac067028e 0x1d5c1de87130caa 0x1a44848067028e)) (q (w 0xc0c060855683c3 0x27fc6d6855f038a 0x1c4c1ea83d10b6a 0x78404986990fc6) (w 0x24140a381dd03aa 0x24240338add1216 0x3c464041d580d2 0x1cec51987270362)))) (q (q (q (w 0x35600b80d483bb 0x78646d8329118d 0x229c38c87a90e1d 0x376c468804502ca) (w 0x19c0ea83b3120e 0x21ca0f3c53b00d2 0x15542ab89b5140e 0xb6c2af8379117a)) (q (w 0x229c37586ed1982 0x51c03386330d3a 0x234403488e30e32 0x1a448489071bb6) (w 0x84a0b3c06702ce 0x5920f7c87d037a 0x79c034853b02ce 0x1c640b2416783aa))) (q (q (w 0x14ec0ea81671362 0x1a4486806900ce 0x51c68480a282cf 0xecc03381671916) (w 0x1a3c1e5865c8147 0x70410741d59672 0x2ce434782cc83cf 0x7ee0b3814700ce)) (q (w 0x17540d484bf0b5d 0x216c2be8c910ec6 0x7cc0f88947149e 0x242a103c50b0a12) (w 0x28d41cd87190196 0x148c28f8655062a 0x30bc10385d90bae 0xb9c0bd85b30da6)))))))) (q (q (q (q (q (q (w 0x238c4688757120e 0x1fd44338833120a 0x3812065c14700d2 0x28c06542078e32) (w 0x27c58e40cb83f6 0x18ec4e881b51982 0x5ec5888bd90446 0x238c3ab890b185e)) (q (w 0x1fd44338833120a 0x81c3898655120e 0x19c06581d50772 0x28c0b38069028e) (w 0xe6c0788314813f 0x293c0d8895d03e6 0x28e1738a7f132a 0x242c4ff855f12a5))) (q (q (w 0x1a54384871900d2 0x27e0b3809f00ce 0x19b45ab87870bc9 0x33e2065c489130e) (w 0x277c3ab416783fe 0x1a40b8814700ce 0x1f6c04f8717013e 0x6b435c4067813e)) (q (w 0x4c00a87d280d3 0xf0c386409f802e 0x6c609c8e7e828f 0x1b0a0eac0170d69) (w 0x243a0fdc64b169a 0x5f4187420780ce 0x78c2f5420d82fe 0x86e32c87f6842f)))) (q (q (q (w 0x303a117c50719d5 0xe14369873b179a 0x28ac5258a6305de 0x30cc0e588650b6a) (w 0xb9406482f88463 0x6b45a54233866a 0x6741e6423581ee 0x96e00d810484a7)) (q (w 0x1b2c6de425d887e 0x102451084b3197e 0x75c0fe82428507 0xa2601f8285820a) (w 0xb6c145c6d900c5 0x254048825c8523 0x10c4144425d8426 0x2cec07c820114fa))) (q (q (w 0x91443e81bd04ba 0xa461a9804f0522 0xa4e6b48da100e9 0x11b423581af0956) (w 0xab61a9804f0e6e 0xb3c122837b07d1 0x84a158c0950122 0xac412283e9062e)) (q (w 0x91415b8212856b 0x12cc03182db0d8a 0x13f414881d708d2 0x13c07c80630bfe) (w 0x11a215dc52f06a6 0x13c2ff84fd0522 0xaec01f841100c6 0xad46b481d70a5e))))) (q (q (q (q (w 0x17fc43c887d037a 0x47c1a9804f05b6 0x1bba148c52f00c6 0x19c29782bb8e3e) (w 0x26d2164c3790522 0x1c7c4d042cd8e32 0xb3418ac0670617 0xa44297811f0592)) (q (w 0x3dc655808a8523 0x1c8a164cd4714fa 0xfcc1f48705077a 0x47c15882c9044e) (w 0x17e41a9804f17ce 0x2b5449042c98522 0x19c15d42cd922e 0xb2629782c906f2))) (q (q (w 0xb2418183790575 0x14bc08e835300ce 0xde42ad82ba8593 0x1a1c66643179442) (w 0x29f468c85e3044e 0x30c18b83030562 0x1144258803f046a 0x47c29785310822)) (q (w 0x17e41a9804f17ce 0x30e08e82910592 0xc5e21a84f708d1 0x10cc113c2270bd1) (w 0x3dc0ce808b07d2 0x47c18182b114fa 0x17e41a9804f17ce 0x368a1a0c11d0522)))) (q (q (q (w 0xd5e07b808b0866 0x17e402780c3062d 0x13ec38e40c38522 0x6c20e83f308d2) (w 0x29f421a8a1f020a 0xd666b485f91432 0x35a41ac82270605 0x14c453e84350186)) (q (w 0xb2408e811f0a5e 0xd4c14885f91432 0xd5c6b440c3809e 0x2f9c06180930682) (w 0xd4c02782910bf2 0x35a431080748187 0x35c236846b0956 0x6b404587370866))) (q (q (w 0x2f9c06180f7033a 0x3de2fc8353009e 0x34426989e50209 0x29f421a82ad08da) (w 0x13c2fc8a1901ee 0xad207bc0c306a6 0x10446b4807505aa 0xb3c558411d9092)) (q (w 0x10c453e8105023f 0xa14424811d08d6 0x13c06880d70232 0x41607b80c306a6) (w 0x9140eb820104b9 0xd4c02782cf10fa 0x46606182ad01ee 0xf5c20b870f00c5)))))) (q (q (q (w 0x91403a82db07ce 0x3e454c821303b2 0x133c144846f0032 0x29f45c6843109ba) (w 0x1cdc15681af0232 0x30c1a9804f020a 0xc0454c410581ee 0x3dc07d804f0233)) (q (w 0xd4c08281ad0e6e 0x744b5411d8186 0x24c0d68221023a 0x3dc061804f020a) (w 0x248438f89fe8187 0x41456a8902820b 0x8060338020823b 0x8042ff80e30239))) (w 0x1b6407b80c30c02 0xd4c06b8e688187 0x166c03385a081ef 0x110c4310427)))))
set_option maxRecDepth 65536 in
private def yy_delta2 : List (Nat × Nat) := [(5,0xd404e026012c08402c0110070024004),(6,0x7603a41b60c5),(7,10403119255),(8,0xec075839c1760af),(9,0x6702b813c093),(10,0x6702b814609e),(11,0x67030c15c09e),(15,0xf00610288124070),(16,0xfe07c03a41cc0db),(21,0xff05b82a414c096),(22,8523669583),(23,0x1fc0f0073033815c09e),(24,69822948220969),(25,0x610288124007),(26,0x840120030009),(30,0x610288124089),(31,0x61028812e092),(32,0x61029c144092),(33,0x638308144092),(34,14228611241),(36,0x8400a0030009),(37,0x840120050009),(38,13423018121),(40,11275534473),(41,13423149193),(42,12080996517),(44,10201006085),(45,0x3801a809003a019),(48,0x33204c0160070020004),(49,0x7f03c01cc0d4),(50,0x10005c02c014006c),(51,2089179),(52,0x2000be05802a413e099),(53,30789882634260),(54,0xea05a02a00e2060),(58,13691617436),(64,69825901371471),(65,0x32a04e0170078020006),(66,32439351549972),(67,0xc305d027813809b),(68,0xff05d82e016e0a6),(69,0x61028813e092),(70,0x6102bc144092),(71,0x678308144092),(75,0x1fe0c2051024806a033),(76,0x67030813c06e019),(77,0x1dc0e7064831815e0a9),(79,0xea06702b813c06a),(81,0x185037019c07603700f004000c004),(82,53332622925904),(83,69825498669136),(84,0x8003fc1dc0bb),(86,0xee07603ac1760a3),(89,0x11a02d0070036017),(92,0x23403a019807803801b),(94,0x7f83c41d60bb),(95,0x3c41d00c905b82bc152099),(96,0x5d0278136095),(97,0xc905a82a4132097),(101,0x8083c41dc0eb073836c19e0ba),(102,0x11400e006002a012),(106,0x1d40ce05702780e205c),(110,0xb605a02600f2039),(111,0xd40618270130095),(112,0xd405a027012a092),(114,0x7382ec16e0a9),(116,62129319616553),(121,0x2700d805c01e00c005c024010),(122,0x22c05e02300d803c018),(123,0x1b00c905a82a413a099),(127,86871620378770),(128,0x5b026012e092),(129,0x3c01d00d4065832418c088),(130,0x7803681a8060),(132,0x26010805202500e0048020006),(136,69825095778335),(137,0x31203401600a004a022),(138,0x7f01d80e006e026),(140,0xe807302e016c0b5054828812a088),(141,0xbe05b8298132095),(142,0x7803681a8016),(143,0x1d00b805b82bc152088),(147,0x7f038817806e02f),(160,0x2000ed06602f81700b0),(163,0x10007f83781760b7),(166,0x1d40de06d83381980c205d02b8138093),(169,6510313489),(172,0x6102f017003a015),(178,0xf007503981a805a),(179,0xff078839c1520a3),(183,53331817324575),(184,0x7c83981b60d4),(185,0xec07583701b60c3),(186,0x7c836c1a80bb),(187,0x7f03c01cc060),(192,8523096095),(193,7583735853),(200,0x1d80eb07302a014e0a2),(201,0x1b00bf05c027c132088),(212,0x1200108078038018),(213,0x6f82f017609f),(216,0x9504680d405a01e00ec06402c0110078038012),(218,7248076835),(223,0x6702b814e09e),(225,0x1700af0548290146088),(227,0x1dc0e8073831816e0af),(233,0xbe05b82d413e099),(234,0xf006702b813c070),(237,94569275629730),(238,0x52026010807003701900b004401e00e004000c004),(239,98967590576290),(240,0x1e00b605a01e40e0039),(243,0xb605702ac1500a7),(245,0x6401fc0be048),(247,0xe8073032416c0b005702a414e099),(250,0x24c03601700a004e022),(251,0x24c06601700a004e022),(252,0x24c06601b00b804e022),(253,0x2000f107703ac1d00ad),(256,0x7c03a41cc0db),(259,14698578046),(260,0x7f82dc15e0a9),(262,0x3801b80c804201f),(263,0xb605702a014e0a2),(264,0xe605702a014e0a2),(265,14966964382),(267,0xee074039c18c027),(268,0x11a02d00fc07803b01900a8038012),(269,69826572542026),(270,3219773),(272,0xdf064831c18609e),(273,7583785005),(276,0x7602f81780ad05502a414e0a0),(278,0x5d02d00d8060),(279,53332421304345),(280,0xd606001a804000c004),(281,0x7901a8090032013),(282,0x3241700a904f8264128093),(283,0x7f030813809803f01d804000c004),(284,3219781),(285,7248552013),(297,0x1fc0bf05d02d815c097),(301,0x6182d813c097),(305,17047134334),(307,0x6702b813c060),(311,0x12a03500b8056025),(312,34088820293677),(315,62129789599789),(321,0x2000e806a034019a0c505d02c01580a2),(325,0x7f03c01cc0b5),(329,0x1980b805a82a4138094),(331,62129655570479),(332,0x7f01c00bc052024),(335,92367500042293),(336,0x1d60de06d83541760ac),(340,0xe706503241880c3),(344,0x3a01780b805782a4140088),(348,0xd405b01fc0c203b),(349,14631469116),(351,0x3601800a204e026012005201c),(353,0x13001880b8058028),(354,0x13003800c405c02c),(355,0x13003800c4058028),(357,0xff074039c19e0c3),(358,0x7803680e0016),(360,0x3c41d00b805b82bc152088),(363,0x3c41d00b805a82b4152088),(366,0xf005882b81580a8),(373,0x1e20eb06d835419a0c9),(382,53332622811205),(389,16107913428),(394,17114726612),(395,0x3a01ce0cf0668324188088),(399,0x4001e20ee07403381900b0),(415,0xe705f02dc16a0a9),(423,0x1ce0db062030c15c09e),(424,0xbe05c02dc1520a3),(426,0xff07383781760af),(438,0x7f83c41ce0af),(454,0x3801bc0d4066030817809c04901700b0020004),(455,0x7683501900c5),(456,0x5d82dc16a09d),(469,0x1d40be05d828813e09a),(482,0x1b00c90548280132096),(487,0xc8054012006a025),(489,0x1fc0b605a02600fc03e),(496,0x2600f40740340160070020004),(503,0xd405b02a00ce027),(510,0x7f83b81bc0b7),(513,0x6d03381960c5),(519,0x144026012008a042),(524,802861),(525,0x2000f1076037c19e0b0),(527,0x6a03301900c5),(529,0x2f81780bb05b02b81500a7),(531,0x6e033818809e049),(535,0x28c066027012008e042),(540,0x67032018e0c2),(545,69826169856062),(549,0xe0060027012408c02e00f0040010006),(551,0x6a02d0150025),(572,0x1dc0de067833418c0c3),(588,0x3001740b40510160070020004),(591,0x7f82dc1520a6),(606,62129655504975),(614,14027415752),(624,0x1d40be05d82b814409a),(626,0xc205e02e012407a02e016007800c004),(628,53332622811209),(629,0x7803980fe03e),(630,0x7103081780b802c00e006002e004),(632,0x2a00600288138098048),(633,0x2a00700288138098048),(634,0xb404c01e4072029),(639,0x6883381980c8),(641,0x71030813807602e00f004000c004),(666,0x74039c1be0cf),(668,0x6602f817609a),(679,0x3a41b80d5064831c188094),(680,0x1e20ec07402c00de051),(688,0x6102f016c09a049),(712,8523751503),(716,17047478490),(723,0x7f03781ac0c203500f004000c004),(735,0xd506702b813c034),(755,0x1e20eb074039c18c0a6),(763,0x7c03a80f006d),(771,0xe603f81980a404c01700b003c01c),(776,0x1fc0da06b01f00f0076032),(806,16108069098),(807,0x10005f02e013a09b),(814,0xee073833815c09e),(824,0x6c031018409004501a80b004a010),(852,6107398173),(863,0xd405b01e4072029),(880,0x6d03500fe05f),(882,0x3b01780b505802b41540a9),(889,59379802398773),(897,0x7502e80da03a),(906,0xbb05c02dc15e0a9),(911,14631469149),(912,0x3801b80d404c016),(913,0x1dc0e8073832415c09e),(914,0x189031804800c004),(915,0x31a042011004800c004),(916,0xe606702b813c066),(917,0x32a042011004800c004),(918,0x32204c0160070020004),(919,0x33204e0170078020006),(922,3252489),(924,0xeb074039c15e0a9),(925,0x31804c0160070020004),(926,0x3801b80d404c013),(927,0x32a04c0160070020004),(928,0x1d00d80678324188088),(929,6510305350),(931,0xeb05f02f01760ad),(932,3186987),(933,3187007),(934,0x3801b80c806202f),(936,0x67032c1900c7),(937,3252501),(939,0x6a033815c09e),(940,3252503),(941,0x4e01b00b803c01800b8048020006),(942,3186971),(943,3219739),(949,3318049),(952,3219755),(954,0x7883b81d00d005c02b4152088),(956,3219787),(957,3219805),(958,0x1aa0c9054826412c094),(960,0x18401880b8058028),(963,0x5d02b01560a7),(967,0x1d40de06d833818409a),(968,0xce06402b813c048),(969,0x610288124005),(971,56631359135817),(973,0x610288124011),(975,3252549),(976,0x26012008a0420160070020004),(981,0x5b82bc152096),(982,0x78839c15e0a9),(987,0xda061028812405a),(988,0xeb06d83301760b7),(989,0xc205d028812403a),(990,3187055),(996,0xce0570278130018),(997,0x39817c0bb03581880b4010),(998,0x2700fc0740360170078020006),(1003,69826169856070),(1004,0xf007503980fe05e),(1007,0x1840a204901fc0e206f),(1011,0xff075839c18c0a6),(1013,69826572541994),(1015,0x7901e00dc06a024),(1016,0x3c01d00d8067032418c088),(1017,0x198026012008a042),(1023,0xe706783281880c3),(1025,8523726939),(1029,0xcf065830c1580ab),(1030,0x6e036c19409f),(1034,53332421337141),(1037,0x610288124060),(1038,0xc205b0288124036),(1040,0x6a0308144092),(1042,0x1e20eb06f036c19e0bb),(1046,0xeb06d83181880c3),(1048,0xda05b02600b4017),(1050,32439351549993),(1052,0xf007703ac1980ca),(1054,0x5302380e006e026),(1055,0x1740b404c01e4074039),(1056,0xce06102f814c09c04201b809c020004),(1060,0x61028812e095),(1064,0x1e00ee075835418a0c3),(1065,0x13805c02100f0070030006),(1067,0x67027010805202700f0048020004),(1068,0x30804c01a8070020004),(1069,0x33811c05c02200f0048020004),(1070,0x4c01f80f406c0350170078020004),(1072,0x3f81840bc05c01d807000c004),(1073,0xe7067832c16e0a3),(1074,7181082669),(1078,0xda06702b813c05a),(1080,0x1ce0c603f80ec070037),(1082,0x77833814e09e),(1084,0x3c41920b805802a414c099),(1086,0x1d00c905802a4148099),(1088,0x1d00e705f82e016e0a6),(1090,0x7803b819406d),(1182,0x36016e0a9050026412c088),(1183,0xcc05f02ec15409a),(1184,0x31004e0170078020006),(1185,0x7883b41d609c),(1186,0x3a01b00d40648318184088),(1187,0x67027010806e02700f0048020004),(1188,0xe706d833c1880c3),(1190,69826370822199),(1191,0x5f02ec16a09a),(1192,0xbe05e02ec1620ad),(1195,60480052543561),(1198,0x30a042011004800c004),(1200,0x7f02d015003b),(1201,0x31204c0160070020004),(1202,0x7501a809c04c01700b003c01c),(1203,7248552027),(1204,0xee07582f81760aa),(1207,0x3e01c00dc064019),(1209,0x5e02ec13e09a),(1211,0xde06e036c176093),(1212,0x338138084037013805c020004),(1213,0x650318186045),(1215,69825498578976),(1216,0x61029c14a092),(1218,7382851658),(1219,0xf1075839c1940aa),(1220,62129789820970),(1221,0xee07583281760a3),(1225,7248601124),(1226,7382818883),(1227,6912958543),(1229,56631426170959),(1231,0x5d00e006a005),(1232,16107864156),(1233,0x1fe0f1073832418c0a6),(1234,3252519),(1235,6912770084),(1237,6510305340),(1240,0x8003fc1bc0b7),(1243,15704367109),(1244,8523489359),(1245,0x5f02dc16a096),(1246,69825498669118),(1247,0x7f82ec16a09a),(1248,0x10007f83c41ce0be),(1249,69825498406967),(1250,69825498406943),(1253,8523497551),(1254,0x4f80fe05e01f80e806c01e),(1255,8523620414),(1256,7584145444),(1257,983045),(1258,8523472958),(1259,0xef06f833814e097),(1260,69825498570784),(1261,0xee07582f81760af),(1264,15705210989),(1265,0xff05e02ec16e09a),(1267,0x5d82e016e096),(1268,0x1440288114084009),(1269,6912786470),(1271,0xba03c01c00d406401d),(1272,0x7f82dc16a096),(1273,1884165),(1274,69825901346895),(1276,0x30a04e0170078020006),(1277,0x4001fe0f1074033c1920b0),(1278,0x3801b80d4048014),(1279,925788),(1280,0x710308178092020),(1281,34088820318234),(1282,12818833505),(1283,0x2000f1074033c1960b0),(1284,0x1e20be05e02d41520a0),(1285,66524144902149),(1286,925756),(1287,60480321019977),(1288,0x3c41dc0ec07383401600a9),(1289,0x39c1be0cf05b02b81500a2),(1292,0x1d00e705c02bc152088),(1293,0xe705c02dc152096),(1297,3187019),(1298,0x7f03801a80cc03e0170078020006),(1300,16107839691),(1301,876636),(1302,56631157735497),(1305,0x30804c0160070020004),(1307,8523669551),(1308,0xf107703ac19409c),(1309,0x7f83c41dc0b7),(1311,0x7103701b00c2049),(1313,45084674809881),(1314,0x6e83501a209c),(1317,876604),(1318,15705210940),(1319,0x185029808800c004),(1320,6577299529),(1321,0x2000bc05b82d41600a0),(1322,0x7502d00da034),(1324,0x710360184092030),(1326,8523726945),(1327,69826572542049),(1329,6577430605),(1330,7181082665),(1331,0xe8073831816e0a3),(1332,0x17c0bc05802a413e099),(1334,0xed06f036c19a0ca),(1335,12818833502),(1336,69826572542046),(1339,51682549882905),(1340,0x7901a80c8052014),(1341,1548380),(1342,0x6702b813c097),(1344,0x7103081780b8049),(1347,0x5d0270136097),(1348,0x7802e80da03a),(1350,0x3100700288138098048),(1351,69826572509278),(1352,6174498869),(1355,0xf806702b813c078),(1359,0x7002881380980480160070020004),(1360,51683153862681),(1363,0x7802e80b803a),(1365,0xb705a82580fe05e),(1367,69826169856094),(1369,0x31804e0170078020006),(1370,7584178212),(1371,0x5d02d8168033),(1372,7382818889),(1373,0x710338184092044),(1376,7248502861),(1379,0x10007f83ac1ce0de),(1380,0x10005e02c014003f),(1381,7584202832),(1383,6510329885),(1386,6510305302),(1388,0x3c01d80e006a024),(1390,0x7f83c41ce0de),(1392,8523571262),(1393,15705358435),(1400,0x2000f107703a019a0b0),(1401,0x4001fe0ce05d02780d403a),(1402,0x5c02dc13e099),(1403,8523571222),(1404,8523276319),(1405,51681744576537),(1407,56631157661718),(1408,0xe705f02dc146096),(1409,0x7f01e00ec06e01a),(1410,0xe705f02e016e0a9),(1412,0x1440360130090024),(1414,69825498374175),(1415,0xee07582f81760a3),(1417,0x1f00b403c00e406e029),(1419,14631469139),(1420,0x2600c405c02c0140070020004),(1421,16107864173),(1423,88517196365904),(1424,16039862310),(1425,0x12a03500f0076032016008802a013),(1426,794701),(1427,30240126844953),(1428,1548396),(1430,0x6d03500d8061),(1431,0xda0610288124071),(1432,0xbe05e02ec14e0a3),(1433,0xeb05f02f01760a3),(1434,0x6f01c00dc06402f),(1435,0xa701c00dc064016),(1436,0xff075839c1bc0be),(1437,12282224793),(1438,69826169856097),(1439,0x3601700b60500278132088),(1440,6174449693),(1441,6509994013),(1443,0x7103781b009e030),(1444,62129588461641),(1445,0x3241700a9050026412c094),(1447,0xe807381fc0de03f01c00dc064016),(1448,0x1e00ee07582c415c0a8),(1449,2039860),(1451,0x10107883ac1d20ca),(1452,0x1e20ee07582ec14609c),(1453,69825297080375),(1454,16108044397),(1455,7248633924),(1458,0x1fc0e006a03301780b805b0290078020006),(1459,0x7f03a80fc044),(1462,0x3e01e00e906a83141860a8),(1463,0x7f03a80fc06d),(1465,0x6f833c1880c3),(1466,0xf1077039c1920c6),(1469,6308798531),(1472,0x6f8284138098),(1473,0xf204901800a4048019),(1474,0x7502d80da036),(1475,0x19c0c205b82d413c092),(1476,0x71030814405c02c00f007000c004),(1477,32439150133274),(1478,0x1d00df06c033c192088),(1479,0xde05e02d814809e01a),(1480,0x3e01d80e006e026),(1481,17047437407),(1482,0xb605a02a00f2039),(1483,6308978710),(1484,14631469151),(1485,0xda05a01840be034),(1486,6912884786),(1487,15436775523),(1488,6308831299),(1489,0x2600b004201e00e0060020004),(1491,0xf007303200e0047),(1492,6510329873),(1493,0xbc05b029012802e013),(1494,0x2600b003801800a8048020004),(1495,7181320242),(1496,0xfe04e02600fc07602c00e004000c004),(1497,58830784970802),(1498,0x7f01d80e006e016),(1500,0x7f035819c06e029),(1501,0x93019807003601800b8052008),(1504,0xce05a02b813c034),(1505,53882177216562),(1506,0x7803b41ba0ac),(1508,69825297080351),(1510,0x31a05b029808800c004),(1511,7248437284),(1512,0xf107583a01ce0c6),(1514,59378191736873),(1515,66524413337641),(1516,62129789739085),(1517,0x6e036c19e09a),(1518,0xfe07803bc1cc09f),(1519,69825498677327),(1520,0xe605f82d814e0a2),(1521,0x7c03a80f0063),(1522,0x1fc0f005d02d0150070),(1523,0x3a01ce0b805a82a4146088),(1524,0x29604e0170078020006),(1525,0x1fc0f007502d00de034),(1526,0x1e00e605a01fc0de034),(1527,0x5f02dc15e0a9),(1528,0xeb05d828c0fe05e),(1530,53332488478751),(1531,0xea05a02a00d8044),(1532,0x4800fe0610278078038018),(1533,983136),(1534,6308454419),(1535,6308405267),(1536,0x1fc0c204c01700b003c01c00c004000c004),(1538,0x7f030813c092020),(1539,0xf005a01fc0ce034),(1540,0x5b01e406a005),(1543,0x3001740b404c0160070020004),(1544,0x3f01c007c032008),(1545,53331616145416),(1546,17047691390),(1547,2039904),(1548,11275272232),(1549,6577414194),(1551,434221),(1552,483373),(1553,58830784684073),(1554,0x28a04c0160070020004),(1555,0xea06f82ec14409f),(1556,0xfe06f0278124052019),(1557,0xfe05d02d0150034),(1558,0x6200fe04e01f80ec020006),(1559,6510043165),(1560,0xeb06d833017c0bb),(1561,876580),(1562,0xbe05c02dc15e0a3),(1564,53332622811168),(1566,0xfe03b01c00dc064019),(1567,0x71030817809201d),(1568,7583785013),(1570,0x21204c0160070020004),(1572,17046683768),(1573,12819267636),(1574,0x8d01700b605202500e8038015),(1577,0x30807103080ec020004),(1579,60480052510790),(1581,0x3e01e00ee0738320150047),(1583,0x4c00e003801600a4048008),(1584,69826572542014),(1585,69826572066863),(1586,69826572148783),(1588,62129588052009),(1590,13624737991),(1592,0x1fc0e205b01d804000c004),(1593,16712073328),(1595,69826572410959),(1596,0xf107583a01ce0a6),(1597,884741),(1598,0x3c01c00d4032013),(1599,4899495958),(1601,0x7803b41ba0d4),(1602,8523751527),(1603,5503361059),(1606,0x6301e00e006a024),(1610,0x6702f012406e019),(1611,0x6d03301960c7),(1612,15906717853),(1614,0xce05b02b813c036),(1618,0x10007f83ac1ce0be),(1620,0x185031804800c004),(1622,0x1fe0bb05c02dc1520a3),(1623,59380205002793),(1624,0x7f83c41ce0b7),(1627,0x7f01c00dc06402f),(1630,0x3b41d60cb05f02f017609a),(1631,0x1d80eb06502e81580a2),(1632,7248240693),(1635,0x1dc0e705f02bc1540a9),(1636,69826572460111),(1637,69825498677280),(1639,0x10007f83b81760b7),(1640,59928887050277),(1641,843853),(1642,0x5f02ec16a0aa),(1643,7181131829),(1644,16108069021),(1645,0xfe0780398168034),(1646,51132458672198),(1647,0xfe03801b80c803e019),(1648,0x6682d014a0a2),(1649,5167816745),(1650,0x7f01c00dc06401f),(1652,0x6140fe06f0358078020006),(1654,0x1dc0eb06502e81560a7),(1655,0xf007302600fe018),(1656,69824491937865),(1657,0x10007803b81d60be05e02e015c0a8),(1659,0x14402f0130090045),(1662,0xa801c00c205f02e0130090020),(1664,0xe605b02a00c0027),(1666,0xff07703781760b7),(1667,0x1bc0dc06d82ec15e0ab),(1669,0x7682f81760ad),(1670,0x6602ec16e09a),(1671,0x7682d014a0a2),(1672,0xbe05e02ec1620af),(1673,0xc200a0030009),(1674,0x4001fe0ce05f02dc13c096),(1675,0x2000f107703b01d00a9),(1677,4899495972),(1678,0x5e82d014a0a2),(1679,0x3a01cc0d80680338192088),(1680,0x4401c00d4048014),(1681,0x6e836c1aa0ac),(1682,0x74039c19e0cb),(1683,0xcc01c00c205e0270130090020),(1684,0x150038019c0c205e0270130040016),(1685,0x6102f017003e019),(1686,0x1dc0e8073833815c09e),(1688,0xeb06f03701b60c3),(1689,0x7382f816e0a9),(1690,69824491544601),(1691,69826572116015),(1692,0xbe05d829c14609a),(1693,0x1dc0eb02f01700b6052),(1694,51682549948447),(1695,69825297268767),(1696,0xba051827813809b),(1697,0x7803a81a807f),(1698,69825901322313),(1700,0xf1073833c1920a6),(1701,0x3a01700b405802b0152088),(1702,0x6701c00d406402d),(1704,7181443163),(1707,59929893904416),(1708,0x3881840bc04e02480f406202e00c804000c004),(1709,7248601156),(1711,0x1d60db06602f81780bb),(1712,0x36813007a03a01a0070020004),(1713,0x1740b605401e4074039),(1714,13691756731),(1716,13691756725),(1717,0x4001fe0f105f02ec13c097),(1718,0x8003fc1dc09f),(1719,0x5d82dc132096),(1720,0x2f01700b505602a0144094),(1721,0x68832018e0c2),(1722,0x1dc0e8073832416e09e),(1724,0xff075837819e0be),(1725,0xff07883bc14e09e),(1727,0xff078839c1bc0be),(1728,770065),(1729,0xef075839c13c097),(1732,0xfe06702b813c07e),(1733,0x78839c16e0a9),(1734,0x5e02ec16e09a),(1735,0x7382dc152096),(1739,0x30a03a00f0070036012),(1740,0xde06e036c19e0c3),(1748,0x40017c0bc05b82c013c09c),(1749,0x1e20e705c02a414c088),(1750,7584104484),(1751,15705211069),(1752,0x62009c03f01d80dc020006),(1753,0x6682f41740b4),(1754,12215083159),(1755,0x5d82a813e097),(1756,0x3c41dc0eb06d82ec16a0aa),(1759,0xeb05f02ec14609a),(1761,0x7f03c00e005f),(1764,0x7301fc0cc05f),(1766,0x1e00ea05a02a00e006c),(1767,0x7f03e00f005f),(1768,0xfe067027013005801e00e004000c004),(1769,34088820318250),(1770,0x1fc09803f0124052009),(1771,69825901379663),(1772,0xff06702fc1760a3),(1774,0xba04c00e806e017),(1775,0xd405b02d00f2039),(1776,0x30817c0a204901e4072035),(1777,0xfe078039817403a),(1779,0xe705f02e016e0af),(1783,0xfe07c03c01cc078),(1784,16108044348),(1785,0x1900b605a01e4090039),(1788,0xfe07803a80fc044),(1793,0x1fc0f805d02d0150078),(1795,0xfe06782fc1740b6),(1798,0xc205b8288132097),(1800,0xce05c02dc16a096),(1803,0x74833818e0c5),(1804,0x5f02dc16a0a6),(1805,0x1fc0b605a01f80f2039),(1808,0xba05a02a0074025),(1813,0xfe05d02d015007e),(1815,11476992165),(1819,6913015815),(1824,0x6102e014007a01d),(1825,0xa801c00c205c0270130090020),(1828,0xc201c00c205e0270130090020),(1829,0xce06202980e006e026),(1830,0x6f82e8136095),(1844,0x3601920b80548274132094),(1845,0x1cc0ba05b01fc0cc05e),(1855,0x9501a807803b01900b004401a),(1858,0x5d01fc0be03a),(1859,0x1840be05b82a4144092),(1861,0xce05702a013c028),(1862,0x610288136097),(1864,0x1e00ba05a02a00fe070),(1865,0xce062027011808402900f0048020004),(1867,0xce05b82b8132097),(1872,0x1fc0f00730308144092),(1881,0x73837c19e0a6),(1883,0x3e01d40b605a02a00d403c),(1887,0xff07883b01a00af)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready2 : fits4 (runProg 6 (evenMask 217) (yy_bank1,get4 yy_bank1 0) yy_prog2).1 yy_delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank2 : Store4 := carry4 6 yy_s2438425 yy_delta2
set_option maxRecDepth 65536 in
private def yy_prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70e0eb81c30029 0x30c1e281ad0425 0x97638f85aa844f 0x17e43008201020a) (w 0x15d41138b8d0bfe 0x13c1a9812b01b6 0x89e06183c5034a 0x97448185250e85)) (q (w 0x17fc08ec11d020a 0x6f4218804084bb 0x13ec122887d08da 0xa161a9804f05b6) (w 0x34406d825d023a 0x69402783530256 0x21f2144c0c3078a 0x1d4148c1d905aa))) (q (q (w 0x17e421a846d09ee 0x18a156c0f7009e 0x19c0b88201050a 0x4ac06880db0512) (w 0xab402783530186 0x15545228d1e850b 0x462144c1710402 0x10c21980170f56)) (q (w 0x34414281ad0386 0xf1402783530256 0x1014144825d0186 0x36c07b80430866) (w 0x6b414281c3034a 0x4ac0688227078a 0x466061804f06a6 0x1fc425582d700e9)))) (q (q (q (w 0x974113cd1f08d6 0x286400b89448513 0xd4c09580db0bf2 0x30c1e281ad009e) (w 0x89a156c119050a 0xab414481710402 0x36c0d282850232 0x13c09580f7078a)) (q (w 0x10207bc0c306a6 0x13f443c84690822 0x1061a9804f05b6 0x10442aa84ad08d1) (w 0x80402081031d42 0x14bc298804f00ce 0x17fc02041198426 0x48c1498119023a))) (q (q (w 0xd4c0e180f70a5e 0x10403a4119809e 0x1061a9804f05ae 0x70c07b852f023a) (w 0x14bc12e804f06a6 0xbfc43e422781ee 0xd4c09282cf0562 0xbc12ec0c3009e)) (q (w 0x89c03382010082 0x70c07b85310232 0x189a017c04f06a6 0x40c29d816514da) (w 0x12cc2344119823a 0xabc08c84fd0d8a 0x4c109824510ea 0x17fc100811c8233))))) (q (q (q (q (w 0xa4c167811902cb 0x13c01780d10026 0x3dc297853106a6 0x13c0f78244805f) (w 0x19c031411986a6 0x70e16d811d823a 0x46417f83b714d1 0x14c40b281c310fa)) (q (w 0x49404880f70a5e 0x30c0278353035a 0x35c0d78b4a83df 0xa0a100c0c306a6) (w 0x26ec6b781bd07b6 0x91408c887d08d2 0x5940e1807309ee 0xd4c02782931696))) (q (q (w 0x3dc29785310186 0x8040f7802f012a 0x10438e8a52844f 0x21f40de89f105fe) (w 0x5940e182450232 0x14c40618353009e 0x7bc01780950a5e 0x89c09180d10402)) (q (w 0x27ac483402f81ee 0xb6c43c81e30247 0xd4c0178421023a 0x21e2017c0f70a5e) (w 0x48c0f1806305b6 0x46208ec52f06a6 0x1d0c481412384ba 0x5962ff8105820a)))) (q (q (q (w 0x59409182db0209 0x30c08e806713e2 0xbc0d280f70a5e 0xb6c2ff8122820b) (w 0x30c03389f10616 0xbc0d280f70a5e 0x21f400e8980823b 0xb6c2ff88790082)) (q (w 0x474031820106a6 0x3dc29781050842 0xbc0d2812501a2 0xbe061804f06a6) (w 0xa42082cb2f003d 0xaa208ec02f0bf2 0xbc2fc852f0206 0x3622091c0f7009e))) (q (q (w 0x19c32a816594ba 0x206c04581051a5a 0x286418b8123020b 0xd4c02785f917ce) (w 0x80408e8075005e 0x104404781048247 0x10cc08241c38bf2 0x28640e183170246)) (q (w 0xd4c02785f917ce 0x80408e8075005e 0x15540228150820b 0x10d40818535018a) (w 0x12c406180f70a5e 0x34411a8013062e 0x17e41a98a19020a 0x47403a804f005e)))))) (q (q (q (q (q (w 0x12cc36240c58402 0x3de27e83170d0e 0x34402084331301 0x3dc0df81ad024a) (w 0x31416d8dab10fa 0x28645f3811d00ea 0x30c100802f0bf2 0x77a017c353009e)) (q (w 0xd4c6d5887d03fe 0x106027802f05b6 0x534061cb930dfd 0x6841cc8bd1121e) (w 0x115c3ba40c58036 0x49407080c50bc2 0x6741d883bd0a5e 0xa0414682290326))) (q (q (w 0x3384020806f051e 0x21f40ff81bf035a 0x286401782db1b56 0x84a020c04f06a6) (w 0x2c9c44640c5833e 0x2452070c8cd1172 0x135c06240f78c66 0x41632f8ab88207)) (q (w 0x15dc46f806711a5 0x19c441411d8afe 0x19fc51d412390d6 0x234c48b8915029b) (w 0x13446cc415180ce 0x70e36a87568327 0xc820efc79704cd 0x17cc2f341ef875a)))) (q (q (q (w 0x19c0ef886c8403 0x4c3be882083bf 0x89e53e8017002a 0x19c436822f04cd) (w 0x89c3c84229993a 0x2c84387422783be 0xf5c1f3842b12f2 0x8f43a18ad5132e)) (q (w 0x31c17c81c50426 0x2f0404b8329044e 0x8a43e4802f06a6 0x4c3cd803d0f26) (w 0x70c54b8017002a 0x3274033886d04ce 0x1e4453e81bf0056 0x14bc410422783be))) (q (q (w 0x5c00a8013078a 0x8bc3e4422994fa 0x19c43682670452 0x29f40df802b193a) (w 0xae11381df0f22 0x1c642f98685063d 0x3520efc2db1346 0x1f9c0ef801f0ac6)) (q (w 0x4c021802b0e52 0x21b41338015002e 0x16aa00fc1bf00ce 0x2d0c015cbdf10a6) (w 0x339411785790ac6 0xa947438c9d05be 0x15e44de86fb0732 0x5c00a80130066))))) (q (q (q (q (w 0x356133801f1b12 0x96441082130541 0x5c00980d50f6e 0x77e1b78bc1002a) (w 0x99416a82810479 0xf40df836f03be 0xd4c00b80150026 0x270c3dd41df8f92)) (q (w 0x4c7438c9d03be 0x36241338017002a 0x7c6c48a05003e 0x281474341df84ce) (w 0x362400b80150026 0x492113c267003e 0x714063823d07be 0xd4c1bc82f505ee))) (q (q (w 0x29f40df87c903be 0x4c00a8017007a 0x2f041138c9d05be 0x5c00987de824b) (w 0x77e00f8d89002a 0xbd41c18cd31465 0x9045a189f9038a 0x80439480210ce6)) (q (w 0x6fc0ef81d505b6 0x1e6c01e87930066 0x3543db8cdf0086 0x2cd400b8013002a) (w 0x36241138c9d05be 0x35613381c3003e 0x1ca40ea85f30bd5 0x35404f86690cb2)))) (q (q (q (w 0x4c02181bf0caa 0x7c6c48015002e 0x99c00f816481ab 0x7e5e0812501aa) (w 0x7c19482271039 0x5c00a80131782 0x1d5a00fc1c3152e 0x208200fc01f0db2)) (q (w 0x1b4c04b8bc10db2 0x5c00a80130b66 0x25e033886d0a0e 0x3624557851f0fad) (w 0x62442b40d5812e 0x4962148aff0bb2 0x11ac20481c9134d 0x258201ec043007a))) (q (q (w 0x392c40e83a91376 0xf429787c9066e 0x2acc42b87990e4e 0x19d40198a7d0106) (w 0x4943c883990df6 0xb428585090dfe 0x1e6c00f8e8b0d9a 0x8454b8d890f26)) (q (w 0x25c0e185070f6e 0x5c00a80130ba2 0x1eec3dc881c8043 0x99c01089c5161a) (w 0x754092879105d6 0x1e6c3c98a8f0dfe 0xb406a809f0d9a 0x142c6c4801f1d16))))))) (q (q (q (q (q (q (w 0x5c28387b70a12 0x8604b8013002a 0x842c9851f1d25 0x1e4c016850b0a12) (w 0x5c00a80130f36 0x7c74580971b12 0xc43dd40218d9a 0x6fc5c38bc103de)) (q (w 0x3a2c04b8d8914fa 0x4c00a881d003e 0x845ce401f802e 0x8416f85be8043) (w 0x7b408a401f803e 0x7c4104021865a 0x7e00b80150026 0x195400f865d0e51))) (q (q (w 0xb452e8266805b 0xc631b86ea805b 0x21b404f8d5104cd 0x7c39487e700ce) (w 0x5400b80130086 0x4e0df802d1b12 0x1bfa00ac63b12cd 0x209a00bc6fb054a)) (q (w 0xb601b80390e42 0x2eb2019c6130a85 0x1c03582f502be 0x9fc16e40398396) (w 0x14d42f9820e807b 0x2dd2021c0951d66 0x33b44c3406b886a 0x2b1c05e84d71d66)))) (q (q (q (w 0x4a04bc6870e32 0x31e204fc6890d0e 0x156a06ac2050be6 0x128c3114125827a) (w 0x4f633e86490d8a 0x36ac120834b00a9 0x133c27f862508b6 0x17cc362813d0402)) (q (w 0xc420afc2db0cfa 0xcbc076852b0da2 0x13fc0b2c041113a 0x78c2f18421099e) (w 0x19f449c86c502be 0xb6c09e80d511be 0x1ac0b2415f8be6 0x78c06a88df1272))) (q (q (w 0x19f42f1842118f2 0x348c48741658be6 0x4c21c8405024a 0x49649289671236) (w 0x49402188250195 0x7fc0b289671236 0x19f43d68c790bc6 0x18b42f9892501aa)) (q (w 0x10e0af864b1286 0x156a065c1e30401 0x259c48d86eb0abe 0xdcc1cc83d2824b) (w 0x187c26680411b72 0x246c0a18125140e 0x18b449280d512ce 0x1b243248d651286))))) (q (q (q (q (w 0x10c2f9867d05b6 0x98c465404382be 0x18b402188f11982 0x234009404382be) (w 0x8fa045c08b011e 0x245a046c5f305b6 0x24d2047c915156a 0xcbc46f41258cb2)) (q (w 0x2bdc48c415f913a 0xec400941659272 0x1a443498012837f 0x72614781da8387) (w 0x7a0eaca130025 0x2f0a00fc3bd0776 0x2d6c47341db8b7a 0xe8437e41df91aa))) (q (q (w 0x9841ba41ef8cea 0x89e07c831a8403 0x8a669889770115 0x279a11ac5850a05) (w 0x12a4246423d8686 0x18a211fc6250c56 0x7da12ec62509b2 0x4a131c5b30b72)) (q (w 0x246a133c6810d06 0x4a13fc92512ce 0x84a140c4db033e 0x19c465428389be) (w 0xd8a142cb9b0afe 0xa7c45141338266 0xa261dc83ad116a 0xfa44a88d1105b9)))) (q (q (q (w 0x2a440d283791146 0xa242b185ab0dde 0x22ac4548577113e 0x229c5b68534851b) (w 0x25244ff855f1b32 0x4c07c820b1bc2 0x379c59d8d6f0632 0x22c436e8a8f115a)) (q (w 0xa244b088a30afe 0x221c1468067116a 0xc8c5ca889f066a 0x5cc6f040f99156) (w 0x28ac45741739666 0x228c1d6855f1862 0xa265ca806712c2 0xa26144856f114d))) (q (q (w 0x189c146c633115d 0x20342d084df06d6 0x18b403385550ab6 0xa44241828c8523) (w 0x228c1bc8d650dda 0xa46144806712c2 0x379c18c820b04c9 0x22bc2da87cb053f)) (q (w 0xeb442a8d0b1286 0x22d455788ac855b 0x64c36242b180ce 0x27c6f0834f001a) (w 0xa7c16c82550026 0x5cc45782b11bce 0xdbc0a18149055a 0x3e414482911b1a)))))) (q (q (q (q (q (w 0xeb4191857f0a76 0x2e5444f89611146 0x89c4558067116a 0x19c4b088a3075a) (w 0xcd44438b950646 0x38c56a400d913e 0x221c00688a91ade 0x22ac5ca889f066a)) (q (w 0x228c40a88aa81f3 0x227c00688a901f2 0x3e638b80a8801b 0x234a01fc0fd007d) (w 0x2bd400940fd8a0e 0x1a5434b801282e7 0x47608e88d48327 0xfa2113c09f0bd5))) (q (q (w 0xecc1f64255872a 0x16d416f86d28513 0x1f403f86768523 0xab60338916853f) (w 0x5c4bc81890eb5 0x142c4fa85d909d6 0x28b45d0852d0d9a 0x245c03389371b86)) (q (w 0x211c40482b18f2e 0x2e9c494810710f6 0xdfc5d142b591fa 0x1bbc0b785610b56) (w 0x158c2bb8507159e 0x27e43b38bf88593 0xb3e066874f0ea6 0x2ffc167816102b1)))) (q (q (q (w 0x58c2d54159802e 0x281469942cf82b6 0x279c5558e9085bb 0x14b432a8c5a85d7) (w 0x31cc17580e30df6 0xc6a175c57f068a 0x19c1dc82cd01c6 0x236c1a282eb126e)) (q (w 0x24a45d382b0859b 0x21ec4238809059a 0x2eba158c8fd020e 0xab46e142cd8a0e) (w 0x1a4439142ad8aee 0x38c1e242eb8026 0xbae39c82ea85ef 0x21645f808511c9))) (q (q (w 0x246c489810511e9 0x13c49e4105922e 0x9561a5825485ff 0x53a07fc01901fd) (w 0x6c08040198032 0x6e00d814e8203 0x22a055c0ab0115 0x344045414b8296)) (q (w 0x34e069808a81a3 0x22a067c0cf0115 0x4fc0454145828a 0x4fe34786228117) (w 0x30f20a7c1450755 0x1614695430185ce 0x25042bf80168617 0x5444788bdf0616))))) (q (q (q (q (w 0x1fb45a189631056 0x18ec42f8c1f0c8a 0x1b6445c86eb1456 0x217218bc8e711c6) (w 0x26f42bc830b002e 0xc2c0a688f08617 0x2a2432286ef062e 0x217c51586eb11d6)) (q (w 0x22e447388cd0fda 0xc620a6c8e30db2 0xd141dc8a3b1af6 0xc2e4ff88ed1676) (w 0xc5e2c281810b55 0x2d0c60f8a371802 0x6040d4431f99a6 0x258c3b28ccb0683))) (q (q (w 0x1bbc1c1838519c6 0xc7c4748d8b1146 0xc2c47889ff11da 0x217c415814d111a) (w 0x22e447388cd0fda 0x93a0a6c8e30db2 0x293c0e581bb1866 0x307c29486cd0da2)) (q (w 0x6240f18749002e 0x28cc1cc8c010632 0xd1460f86ff002e 0x22e43f6885f1056) (w 0x15fc2b585690db2 0x239403388f1111a 0x239c471814d0ac6 0x1e541d4430b919a)))) (q (q (q (w 0x72c4d3842e863f 0x1424527844513d2 0x304469a85af0a5a 0xc7c03f81a701d6) (w 0x1e7c2bf89cf002e 0x258c519873b0f4e 0x23c41858335183e 0x15a42b588e500ce)) (q (w 0x1b6445c814d0ac6 0x1fb442f882b11c6 0x54476414d91ce 0xc2e36a88e2834f) (w 0x5360a6831f91de 0xfaa1a7ccd31ba1 0x27e21abc3b90686 0x2c221acc4cb0536))) (q (q (w 0x27e43ce8a3304f2 0x2b3c37685691992 0x217c4158a8913fe 0x214a1b4c6a70fda) (w 0x33245008a591ab2 0xda45448acf0dda 0x1a9c3f6885f1056 0x3fa093c8f1024e)) (q (w 0xd0c44040ff833a 0x30921b4c2051a66 0x2a9c3768b0902c6 0xdce3f6885f1512) (w 0xdb43428d6d0e45 0x54472436d8e32 0xdb447688e700ce 0x15fc57c812686db)))))))) (q (q (q (q (q (q (q (w 0xbe2093c8f111ce 0x3840ac80411c42 0x1ac19481e3164e 0x195445c8ab70bca) (w 0x20ac4718a5d0db2 0x2be42bf830510be 0xdb4478812711da 0x534473830b11de)) (q (w 0x3884671837281c3 0x49e45c8c1f1146 0x22e40acc6d911c5 0x3904377436d983e) (w 0x13cc1b689630ad6 0x2044a0872f0f6a 0x32146698a37161a 0x5343f6885f1056))) (q (q (w 0x56455b436d91ce 0x239428385b30da6 0xc141b688f100ce 0x23a40acc441029a) (w 0xbbc37640e181c2 0xdb62d986d313a2 0x17c447186d9024d 0x3840ac88e90bf2)) (q (w 0x158c47340e18882 0x5662648afa824f 0x30041b9c5830df6 0x307c5a18a3313f2) (w 0x53416f832919ca 0x1b6445c806711e2 0x217c3f6830b11de 0xca416f8cb71056)))) (q (q (q (w 0x23c44738569029a 0x22e409388e500ce 0xc2c47788e30db2 0x10842e18448824f) (w 0x78c05885ed0da6 0x2e0c17c821f019a 0x38447088a31c42 0x28ac4758aa70cfa)) (q (w 0x18ec162873b0ea6 0x27e44dc873f0f0a 0xe14519882b196e 0x49c37586450dde) (w 0x339442f8c1f0fda 0x1b6445c82df0652 0xdd618588ef11c6 0x17cc16d84cd0d89))) (q (q (w 0x31e40fd878686f7 0xdec1ba814c83f7 0x18b4475867d0c46 0x3843758a2b154e) (w 0x25c5794375824e 0x1a145158d6d11d6 0x23c44ff88ed0e32 0x7a093c12706ea)) (q (w 0x1c2c384862309ae 0x27e200fc7190cfe 0xdd651b8ce50102 0x23ac476862d003d) (w 0x23946a8801512ce 0x28cc1ba88f100ce 0xb7c5288d4d1686 0x20ac473814d0652))))) (q (q (q (q (w 0x1b6445c87ed10be 0xc2c47780e111c2 0x238c09388e90b66 0x3863398426803f) (w 0x49e19482df19c9 0x6a0a6c8810631 0x621bace8d032e 0x253c1bac375032e)) (q (w 0xe4419e83ad13ce 0x1c6434280a88727 0x17c427d86c08153 0x1b042688adc872b) (w 0x225a1cbc7190d0a 0xedc009439b8c66 0x18cc47d439d876a 0x17dc36a89e08743))) (q (q (w 0xa3452a83330757 0xf1e36c89e0878b 0x164c69f43c5878a 0x21dc1a789268793) (w 0x247a1e8c6330c8e 0xf562bf83d38c66 0xf5e319864712c9 0x18cc32388050719)) (q (w 0x1a9c1eb818915fe 0x1bec00b86ff16ba 0x1da40868340871b 0x14b4323872d1826) (w 0x19bc4ec8425100a 0x360437d856b071a 0xe32086c3d50942 0x2b3c274810d17be)))) (q (q (q (w 0x4361ea83d31b02 0xf5a1c6c2db0d89 0x2f7c2748bf5159e 0xf541e986ff002e) (w 0xf7e04f86c487b7 0x1b0a0ebc1d70119 0xf9604f801305a6 0x249a1f3c3bd1afd)) (q (w 0x6041eb43f18c66 0x15e456780170b56 0x1b121f9c3d30ac6 0xaac168809b08b6) (w 0x286c0ce8013013e 0x8146a485f1160a 0x26e3168b5d0686 0xe5427d83d90d89))) (q (q (w 0x2dbc1ea86fa833b 0x178c155c6550d0a 0xe565ae82d18be2 0x35fc5b783d50a59) (w 0xe740718b5d018a 0xe561ca84350842 0x42403087f30b95 0x1b3428486470c8a)) (q (w 0x149c6c08037016e 0x2dbc1ea8acf0a5a 0x1d0c02c80f700ce 0x26c1e2828d07a6) (w 0xc6a084c4210742 0x4241a28395073a 0x1e3c07b41098742 0xf2c0cc8b6f15c2)))))) (q (q (q (q (q (w 0xe5418d83990342 0xf040a74395867a 0x53e5ae85f114ce 0xa34319883511d5) (w 0x29540a7809b078a 0x71c009409b872a 0x17c4084809b013e 0xb4204dcb5d0742)) (q (w 0xe8404d8b5d0866 0x1ae343806a8137 0x26e5ae83a10136 0xf5a084c2ab16b9) (w 0x28ec5ae414f802e 0x73c14c41098212 0x4240868b6e838f 0x4341d0409b8136))) (q (q (w 0x2892084cb5d0be2 0x2941e9410d9086 0x3afc07b857509c6 0x2d7431680671afe) (w 0x4260848b6e814b 0x18cc08640a5814a 0x1a9c2c283d700ae 0x275437f864516ba)) (q (w 0xe04308810c8557 0xb9c67283d700ae 0xeec5b789d50e06 0xa540528399075e) (w 0x2e142e886450d4e 0x2d742f983c50136 0x15141ff800a814b 0x6e4077818b0a8e)))) (q (q (q (w 0x2e4418786e90702 0x1fc173836306ce 0xf3403380f7026a 0xe645c2864502f6) (w 0x2e32388050e06 0x12e44b283810265 0x19c1de80f70026 0x3be32383990c8a)) (q (w 0x7a40778a2516dd 0x210c43b800b1722 0x1a9c38182e70c66 0x29404d8b850ba2) (w 0x2d742f9828d078a 0xf1c52a400b8732 0x4ce65b82df01df 0x4d604d8af91709))) (q (q (w 0x1a9c43b81330219 0x4d404d8b850ba2 0x2c0548b6f0732 0x18cc5ae85f3078a) (w 0x1914586814e8017 0x2a844db82c8821b 0x2dbc05487030267 0x26c5c28acf021a)) (q (w 0x3dc2b181530972 0xf4c5ae85f10742 0x15e46bf8b6e826b 0x2d741e981350aea) (w 0xf4a09ac0f70016 0x15d46bf8b6f0af2 0x2e07b800b16ba 0x183c23b884317d1))))) (q (q (q (q (w 0x151c2a283ff098a 0x15c2b386ef02aa 0x1ba45e68b6480af 0x295475b82df0072) (w 0x191c39d89e10db2 0x1ec614866f100a 0x1bec02b83d700ee 0x174432286a7002e)) (q (w 0xe8436e809b170a 0x17cc14683c50be2 0x4c0bd80f716ba 0x15e00580a5026a) (w 0x1c0c1e98ba90265 0x2c02b8b6f0152 0xe8404d8b8501ee 0x253a005cb5d0be2))) (q (q (w 0x19c08440578292 0x12b403a400b8016 0xb4c1288d070d8a 0x43203bc0130426) (w 0xf541e983db0ad6 0xe34211407b96de 0x1ec1d08d4909f6 0x50c03b80950972)) (q (w 0x2e141c4894f06de 0x2d74005809f0136 0x300203bc0670c5a 0xf5c2648afb0c8e) (w 0x2b3c00b802d1752 0xf5452e8a0b15f2 0xca45b783d30c8a 0x1dc016ca55170a)))) (q (q (q (w 0xe8203bc0670136 0x4c25c807b033a 0x26c5c28077075e 0x18b45ae800b013e) (w 0x270c5c2407780ce 0xaaa03dcb6f07a6 0xe7c1e985d1196e 0x26c5c2870305ce)) (q (w 0x1dc03d8702814b 0xf9203bc09b00ce 0x29a03dc719072e 0x3dc16986c509c6) (w 0xf4c03d8b6f00ee 0x2d7404f862d0016 0x4c25c83f2814f 0x3dc03d8b6f014e))) (q (q (w 0x19145ae862d00ee 0x2f7c08640778016 0x1ee2bc8563159e 0x2032053c09b170a) (w 0x10426684ff095a 0xcbc16d839b0d8a 0x2e145ae862d078a 0x1dc049800b0136)) (q (w 0xec402b802c8213 0x1dc04d8109014a 0xb605380f70dee 0x15d42b184e30b51) (w 0x1c641f380f70d82 0x18b40168b6f00ce 0xf4c03b800b16ba 0xf5c5a18a548017))))))) (q (q (q (q (q (q (w 0x160c1cc83a500ae 0x253437d86fd0e06 0x5ec322807b01ee 0x195403b809b170a) (w 0x2d74005868516de 0xfc4005c3ab07a6 0x15e2b38b40805b 0x2d4519835f1b2d)) (q (w 0x54c369854502fa 0x141c29482cf0b56 0x191403bc6ef04fa 0x158c0058ae3136e) (w 0x1ee1e9806701ee 0x1de2bb856300ed 0x191404dc06701ee 0xf4c0058ae3136e))) (q (q (w 0x2b3c54f85ae814b 0x15ac3d88e42814f 0x29c2c2834f13f2 0x1bba053ca370102) (w 0x6041a7856b02b6 0x18cc3238877014e 0x26dc3228b5d0d4e 0x2dbc01680810882)) (q (w 0x2b8c71b83d3014a 0x4aa052c02d0016 0x62457f40a781a6 0x2941d080b58dfe) (w 0x38dc4db83d1005a 0x2b3c5b7800b15c6 0x2dbc070802d07a6 0x2941d0800b15c6)))) (q (q (q (w 0xe8203dc07b005a 0x2b8c01680a512ae 0x2d0c07740a58016 0x2dbc51b858507ae) (w 0x132c01683d30c8a 0xf4c04d807b014a 0x2c57189b70c8a 0x176415185d4805b)) (q (w 0x162c075852880f7 0xeb418c409b8a0e 0x34e58685a6814b 0xde41be836f0615) (w 0x3340038b2281c3 0x9cc14d8b1881d7 0x2d7a077c6ad0d66 0x2b8449b4109805a))) (q (q (w 0x814699849f0732 0x23f42838a2d1252 0x4ce1588920821b 0x4ca086c305021a) (w 0xb7415a4133860a 0x19c49b81331242 0x81a086c10d122e 0x24dc318827f0daa)) (q (w 0x196463941339266 0x53e36a8902826b 0x54e6398c17002a 0x24220bec0ed15ed) (w 0x19c09981350daa 0x1b54468413382a6 0xb043218a58826b 0x244109835482a7))))) (q (q (q (q (w 0x28fc492418b812a 0xb7c59b419d926e 0xf041df80128373 0x3a5c18d420786de) (w 0x17e449642519bce 0x30cc2da867084e7 0x18ec44189331bf2 0xe0c3d0427f926e)) (q (w 0x1bb42db856b0ad2 0xa362e485cf0dd6 0x39446f816f03b9 0x1bb4496856905e2) (w 0x1b3c2d985b713fe 0x220c408884f0d9a 0x74431d8cc111e2 0x168c67b42958396))) (q (q (w 0x15a439d80ef0f3e 0x2274139887c8547 0x2e2408b82d5052e 0x15d42c085a50542) (w 0x1e7c025840f16f6 0x213c39d80ef0e6a 0x85422088831022 0xa6c3c04117838a)) (q (w 0xbf4359858106b2 0xbc408b849717b2 0x171c15186f505e6 0x259c48d884f052a) (w 0x74410a8cc111e2 0x220c31d8441051a 0x15ac37a41179022 0x45c13f4273870a)))) (q (q (q (w 0xa340e781d1116a 0x9cc22088831022 0x249449b863b1196 0x6a450041178db2) (w 0x19ec119807f097a 0x1ef46548769039e 0x15a4519872d1632 0x16cc2da89ff0306)) (q (w 0x1fe31d8a590536 0x36b46578a5101dd 0x1b64465827300fe 0x45c48084ef033a) (w 0x24944418811109e 0x243c49b863b1272 0x45e0a4897280ff 0x67646f832d1169))) (q (q (w 0x25fa13fc067106d 0x48c437809d0142 0xdf4377886f0ac6 0x28638f8a90813b) (w 0x1c6c2f781fb0c49 0x3104526890b0cfa 0xdf41ad8cc10c5a 0x28636a80a102e2)) (q (w 0x84c12484d70c4d 0x1c2c1cc81a11ba6 0x26ac48b41718e12 0xdf4660863b1242) (w 0x19fc316817083f7 0x19c0fd8cc1005a 0x5c603381fb0e32 0x15045e681b71715)))))) (q (q (q (q (q (w 0x9be1378dd283f7 0x330417081fb19a1 0x3aa0fdc37d0dde 0x1cb439f87550efe) (w 0xb460f860d01d7 0x1bbc19a84a102c2 0x28404e89351982 0xbec0128ad91882)) (q (w 0x3aa146c2e106fa 0x9404e82e1183e 0x1bbc0b08cc10942 0x18341be82fb06fa) (w 0x3ae1708cc1005a 0x3244258ca910b1 0x27436980eb066a 0x12840128ad90142))) (q (q (w 0xbec37781611982 0x1cb2064c2e106fa 0x128404e8755183e 0x3ae1be86ef1982) (w 0x5ec2ab8bdb0425 0x4c42a081391232 0xa5639687610abe 0x592150c081181d)) (q (w 0xd8c5d882a10a76 0x307c06a892b052a 0x212c49c88dd1166 0xcd4193810b0662) (w 0x32405880eb019a 0x5c4050809d005a 0x1284146802515b2 0xbec37781611982)))) (q (q (q (w 0x4a050c2e106fa 0x7ec39d40b1807e 0x1284013809d0ace 0x330413d837d0dde) (w 0x142439540c98142 0x39fc369877f0a16 0x9ec0138a4b0b8a 0x26ac52581b0819b)) (q (w 0xc03c80051076 0x1f40c2826e8007 0x292c73f80bb0272 0x1dfc396876105c2) (w 0x128404e80270e7e 0x330413d837d0dde 0xe8c09c40058142 0x1c0db836106ca))) (q (q (w 0x1b4c00180c9000a 0x1cfc3b0877f0b8a 0x9c04e82e10e5a 0x1bbc25080a104f6) (w 0x332001ccc106fa 0x55c5c581b71076 0x330437780030ad6 0xe050837d05c2)) (q (w 0x280c0db85410009 0xdf437780a11ba6 0xc617892480f3 0x6dc10c407d82e2) (w 0x1b4c03c8005000e 0x128439685c50ec2 0x26ac66086ef04f6 0x2741be82e1124a))))) (q (q (q (q (w 0x5c400180a1004e 0x264420400380fa 0x1c845218c7f192a 0x1621480ed064e) (w 0xb0a003ccfd0b55 0x360c18e407998c6 0x78c63c407d8bda 0x27601686ea8133)) (q (w 0x2ea42bb857f0245 0x22c03a40a190de 0xb6c1a988788117 0x8c622804a8177) (w 0x120403a40238142 0x98412c81450276 0x32614288c08097 0x2b542bf827f109d))) (q (q (w 0xde01b803b0a5a 0x2cec01dc09f1ae9 0xde01b883a819b 0x229a075c02d12cd) (w 0x1b6435f86d9005e 0x48e36c88d08217 0xd841b381550165 0x5c567802a8167)) (q (w 0xe9c482802b806e 0x41c5c9871f0dfe 0x4e609186d9121e 0x241457c857f0055) (w 0x20b20b0c55f02ab 0x8a40a582210822 0x45c5f88d5f06e2 0x270c37f88e30732)))) (q (q (q (w 0x45e0b089050afe 0xd8c2ba81310ab1 0x238c173839f16b6 0xe2424181550abe) (w 0x45e08b83791ad2 0x15fc4e783090a51 0x3922098c9050da2 0x15a43378ce910a6)) (q (w 0x297c2bf8a5d0ad6 0x2be40988cb7120a 0x243c08b81551212 0x48c08581070882) (w 0x1b6405080370272 0x4c61c48288822f 0x14a43fa84ed1209 0x1c7c58b82230702))) (q (q (w 0x2e6209ccb990576 0xa9c01e415580ce 0x5862d58904807b 0xdbc01e83e9034a) (w 0x55447183890766 0x19c38f890b0272 0x640688d708273 0xfac0d682d90036)) (q (w 0x26fc1d981310c9e 0x1c64033834d0712 0x1c3c2ba81608263 0x6b416980130d16) (w 0x1c7c1f683eb034a 0x19c15d83790e32 0x7a40f988ac82ab 0x214c5cc85aa82c3))))))))) (q (q (q (q (q (q (q (q (w 0x56c0034165806e 0x27e43d8816500ba 0x3524680816f02c2 0x2c5c2208b9103c6) (w 0xdc05084b90d4e 0xeec1de801311c6 0x4c415d81550732 0xd34083871f0272)) (q (w 0x45c36c8067005e 0xbaa003c10b0246 0x135c11f402f8bf2 0x39ac496405d8c56) (w 0xc7407f83188217 0x2e00586ea81ff 0x25e208bc0a1128d 0xdc2d341238142))) (q (q (w 0x28442b41398142 0x5860508a3282ab 0x1cea0b2c0a112c5 0x28403041b18142) (w 0x6de050873e80c3 0x20a0f4c0a10e59 0x1cba041c0370142 0x27e20f9c0370142)) (q (w 0x2aca0fdc0a1006e 0x250210cc0370142 0x2572110c0370142 0xdc3934229806e) (w 0x9ee01b886084df 0x214a13fc0371711 0x2846004289806e 0x284607428d806e)))) (q (q (q (w 0x28401b8bb0852b 0xdc0508c2c8543 0xa9e01b87248547 0x314a155c0a110b5) (w 0xdc27242b18142 0xaee050885c856b 0x2d92164c0371799 0x3582167c0370142)) (q (w 0xdc63842d18142 0x28467442d38142 0xdc65442d5806e 0x28401b8db085b3) (w 0x28401b8a2485bb 0x28401b844a85c3 0xbce050867085d7 0x8da17dc0a107c1))) (q (q (w 0x2c6211bc0a1006e 0xdc52743098142 0x3ce05080f2861f 0x77601b80a103b9) (w 0x28e01b80a10145 0x8c605080370461 0x8d601b80a10469 0xd3a01cc0a10071)) (q (w 0x1f3218ec0a1006e 0x34a1a7c0370142 0x3ba01bc0370142 0x28424c40d38142) (w 0xd660508ba281df 0xc4a002c0a10009 0x582050c0ed0656 0x2c4c46e431383f6))))) (q (q (q (q (w 0x2462195cb951166 0x248c6e7857700ce 0x18e431b816086c3 0x496092893086c7) (w 0x24c4462832911b1 0xd9e0b1829486cb 0x18aa092c1330249 0x288c0b041338d22)) (q (w 0x15d42ac8b9286fb 0x8644d281f4871b 0x254048821283eb 0xe5e3a68308872b) (w 0x8821cdc30f02c1 0x15ac18943a18cca 0xb7c19282f48627 0x74c46943b1839e))) (q (q (w 0x84c0ca812c83a7 0x11ba0cacb8d018a 0x9121ddc41709ee 0x29a121c243050e) (w 0x104c12181fd1c1a 0xd241dd80750e82 0x3ec17f40a7809e 0x29c08f801281f7)) (q (w 0x4b208fc04f0692 0x11b2096c18f032e 0x8620c7c43509f6 0xd4c73442438eb2) (w 0x6241a740d981b2 0x23dc55c891c848b 0x1a61de8068850f 0x27217fc63b1241)))) (q (q (q (w 0x5a41ba43498abe 0xab615689208777 0x8421dec7710441 0xabc0f343bf837a) (w 0x30fc14485ae83cf 0xf1620785ca8783 0xb621e3c0170441 0x5141b843cb97fe)) (q (w 0xf4e1c082a087a3 0x2944f384df13ad 0x3e438b8347028e 0x614262834e81f3) (w 0xd1e00b85430a8a 0x2042a28185069d 0xf562bc86ff002e 0xd1e37f83470df5))) (q (q (w 0xc21ebcd250ea1 0x1aec1f640318ad2 0x2fc00943d987d2 0x20c3c240a7814e) (w 0x309c69c83208107 0xf6e3668d3a817f 0x1bbc13d849b05a1 0x9ee56785a90dd6)) (q (w 0x16cc4f5807b03e9 0x259c019807683eb 0x158c2a184730ac6 0x234c08e80fd0fd2) (w 0xce46c88d500ce 0xd3a07ec3170055 0x1b121f0c31717be 0x19fc68243e58cfa)))))) (q (q (q (q (q (w 0xfd429385751726 0x234c0b082290b96 0xb8c48a84a1122e 0x1bb46d686d105be) (w 0x323417a8a4b0dde 0x2fa1f3cc1f0ff2 0x1a2c14180c50336 0x1c640a340bf8786)) (q (w 0xfc61dd836e87db 0x32bc1848a5105e5 0xfcc52c82f287e7 0xe0c1c287f9052e) (w 0x16cc2e485b31222 0x1b645968910852f 0xc3214bc297117e 0x22420dac1b505d2))) (q (q (w 0xc47241d383a6 0xfce17886ec85d3 0x2dcc6bc43f58b92 0x279c59d80131c1a) (w 0x102448a8209195a 0x1a9c55d8b49020a 0x4161d688f50ba2 0x1c644f38b3b1ad5)) (q (w 0x5c1224209875a 0x2e4c4e7808115fe 0x41448b82091236 0x23d4469800311ca) (w 0x39417441059222 0x41646981051226 0x29a07dc1ad01f5 0x47a053c52f0bfe)))) (q (q (q (w 0x47e29780d901f6 0x36b40e8c1d105e5 0x244c2d9863b1ab6 0x29c48b811f0bf2) (w 0x110429780d901f6 0x244446988bf020a 0xcd445488911206 0x246445f83330652)) (q (w 0xc72053c323029e 0xb0a07dc5b31bae 0x18ec5658a590536 0x12440db878509de) (w 0x240c36c80a6820b 0x82636c8902814f 0x91613c8a630529 0x20c214ac64502c9))) (q (q (w 0xebc0df429b81b6 0x130c1be8474837f 0x185c30c85c1092a 0x202c0458d0c86fb) (w 0x49c00988d308fa 0x9640a7891902f6 0x202c04543f784be 0x964025801308fa)) (q (w 0xa741be404b84be 0x2abc0c6834e8117 0x16ec6eb8bb90886 0xb7c65b43f99846) (w 0x10461a282508803 0x81c1ddc3bb06ed 0x17643358122840f 0x10a42dd8ba1141e))))) (q (q (q (q (w 0x7ec68982ea8247 0x36dc6c144158852 0x2ce46348914882f 0x245c10288a90786) (w 0x22fa20ecd050d0a 0x13840cb841d1376 0x4c1e18b390416 0x107668283550d32)) (q (w 0xc840cb83dd13c5 0x1a64009841d0112 0xd541e181471a0a 0x5c410488be832f) (w 0x65e0cb88e506ab 0x239405489ff122d 0xb646d6441d86aa 0x307c0e781610466))) (q (q (w 0x53c48c87f90847 0x22fc1e18d331152 0x239405489170412 0x10742b4856b06aa) (w 0x2db420344259222 0x135c1058e0d0596 0x35bc20880890502 0x1c7c2128891068a)) (q (w 0xf0c69980a9083a 0x65c1ca835511ca 0x42448a4089829e 0x15a427780d28213) (w 0x27fc2e488f50ad6 0x59c2f289170bf2 0x16d465788a903fe 0x1fe4587891501ee)))) (q (q (q (w 0xfec29340d39222 0x584511847507fe 0x9942b4861b04da 0x2b3c1b78a2b0492) (w 0x1fe407b86ed06f2 0x59e48a85b51222 0x65e34783b3161d 0x21406d896f1121)) (q (w 0x239417380c7014e 0xe6404488d3032e 0x22fc14d852c810b 0x10e42fc88a914f2) (w 0x3acc2f685e50842 0x2ce42ba805d0382 0x65c47282e7010a 0x74044868f11a6))) (q (q (w 0x216063814f1232 0x160c65b823505c1 0x24443fc8b5b0b0a 0x31e173839f014e) (w 0x36e001833d117d 0x23945878261082d 0x2c04105831901b6 0x1904321831281b7)) (q (w 0x245c37686ef074a 0x19f41bc85830dfa 0x2ccc5f88b0d0caa 0x1fe406388e5161e) (w 0x234c48885d10c1a 0x30a063c91b01b6 0x30e48d80c70732 0x262c0f184d50fcd))))))) (q (q (q (q (q (q (w 0x5c4472830d1bb2 0x1b6445f80a705be 0xe6404488d30d1e 0x2142a740c78186) (w 0x100c25381c10bca 0x135464b823f0872 0x36e061868f003a 0x11740428bc50a39)) (q (w 0x10e470b813f16ae 0x1f9c2f28eb301b6 0x329402e81c104ae 0x30c34780c71672) (w 0x1b6445f401d803a 0x2c3c472800300bb 0x30e33f8598810b 0x31e26f8bdd0b3d))) (q (q (w 0x28c29480e703a5 0x22fc4ca830f0452 0x24443fc80030562 0x245c063819302f6) (w 0x244c0d988e50186 0x21432a8575003a 0x28e0b48018810b 0x2145998dbf0336)) (q (w 0x204610831c810b 0x31e61789c50187 0x239418e858517e1 0x1fe460f80031686) (w 0x246c02e89110102 0x1bb206dc01d1226 0x39e31d8d5b052e 0x36c389867f122e)))) (q (q (q (w 0xecc00e8913010a 0x5c402e401d81b6 0x7606d801d11ca 0x77202ec2a50115) (w 0x1bac376856b04f2 0x183405f408582de 0x234c0a88a3b028e 0x2452045c9170e32)) (q (w 0xb7c48b8bb3017a 0x82445f80e70116 0x39c05e8916817f 0x30cc0e88d5a81b7) (w 0x3de48a891101ee 0x245407b812315fd 0x82445f87f901b6 0x2fc36680e70116))) (q (q (w 0x148408b872081b7 0x142c284857d0b02 0x1fe404580bf01b6 0x29c10488bf1222) (w 0x624694408b81ce 0x16140c087b30dfe 0x2c9460f831d02ca 0x22c48d8b430102)) (q (w 0x22fc48887f901ce 0x82445f82e90412 0x51412f886c8117 0x2fe599837106de) (w 0x36e13f83590b5d 0x2452073c3991a65 0x34c532820f0fce 0xecc0448209117e))))) (q (q (q (q (w 0x22604589131152 0xbc41c810511e9 0x18ec10a827302ce 0x245c0698089183e) (w 0xc47280a90766 0x84c25c84db09ae 0x1fe42cc83950506 0x244c10488bf1222)) (q (w 0x1662044c5750116 0xde40d540d38dee 0x2a448b863b0dda 0x22c48980d31236) (w 0x22fc00188e50112 0x4e437d40898412 0x246c66483c681a7 0xecc59c40f79222))) (q (q (w 0x5942b485a8820b 0x2d0c3fc80f704fe 0x82445f81831222 0xd207bc91b002e) (w 0x1cd44d28bbb0846 0x3940d886ab1152 0x234c61c85af1402 0x5c07b8b0d0302)) (q (w 0xc47287f90df6 0x60c4888b431236 0x2464053808b1226 0x2e4c10488bf029e) (w 0x45e592891081ef 0x12c6c6840111a5 0x18940b282610442 0x18b413e83790c46)))) (q (q (q (w 0xc5c37586ef17be 0x24445a1891b0ff2 0x41407b89170cfa 0x22fc053800311ca) (w 0x22c48980890412 0x2e4c00b4123822e 0x2394082891b028b 0x22c48980890006)) (q (w 0x1c820a3c209117e 0x73c0e580e303ee 0x21b40d283e70346 0x276463e83990752) (w 0x88414682e10972 0x5944d28799028e 0x18343fc81b1036e 0x1ba448881171686))) (q (q (w 0x18941fb804b0022 0x188c091871f003a 0x3dc48b867d0c5a 0xc47281051236) (w 0x29c04589130112 0x22fc60f8209117e 0x6e42f6414f8412 0x6940d1840501c6)) (q (w 0x27641cc886d017e 0x32dc11082e10972 0xfdc6c688d305be 0x4431186250096) (w 0x3dc48b867d0c1a 0xde4091871f003a 0x53c376838302ca 0x23940828b431236)))))) (q (q (q (q (q (w 0x22410488bf0006 0x2444053808b1226 0xdba00ec7f9022e 0xde430682e10732) (w 0x3dc48d814f0dda 0x22fc00188e5020a 0x22c48980890412 0x1bea091c01d0c3e)) (q (w 0x48a0a8c585053e 0x6dc3e18151028a 0x2d0c0a786ed0706 0x246c07b81170ff2) (w 0x22fc00188e5020a 0x244c044860d0412 0x68a091c9110116 0x4c0d2813b0202))) (q (q (w 0x41c1cc8305017e 0xb8415d84b913b2 0x97c0a38221051a 0x250c0a88123130e) (w 0x6dc0b287c3003a 0x53c37683790706 0x2d0c07b8917022e 0x1fe430681051236)) (q (w 0x22400188e51222 0x82445f808b1226 0x34c2c18220803b 0x39453288a8817f) (w 0x2fc58680d391a6 0x21940b2800311ca 0x2d0c3fc89150062 0x244c10488bf003a)))) (q (q (q (w 0x34a05fc9110116 0xc47280bf0802 0x22fc053808b1226 0x29e00e89150412) (w 0x23c08485b505e5 0x19543188183147e 0x2b741d98713122e 0x7448a80a71236)) (q (w 0x244c044800311ca 0x244410488bf0116 0x226172826e803b 0x8ea045c2fd081d) (w 0x594546408f9aae 0xd6c38f8346814f 0x1b8458b801d060a 0x1b540ba80f9182a))) (q (q (w 0x34e5f887d8817f 0x3de0e083bb1661 0xe641d98ae11829 0x3e636a8175003a) (w 0x19f4080cb1b12cd 0x1b8c2f78cf28213 0x97c0f385e50dbe 0xbd41bc80f901c2)) (q (w 0x1144538325089e 0x42436b88bd05be 0x5d400e8905120e 0x38605f81350daa) (w 0x8a40dd8017049d 0x2c9428781610e92 0xe141c181db0da6 0x2f460a86e10762))))) (q (q (q (q (w 0x113c16f80e91216 0xfbc36b85b3117a 0x241402288a701c2 0x2fc09a835b0fea) (w 0x1b540ba801d0c1a 0x242414888bc81c3 0x4d40ba8b1701c2 0x2fe36a86d7017e)) (q (w 0x2972070c3bd0495 0x19c00e4037806e 0x3e62c1823481d3 0x2fc185800316a5) (w 0x4260f987c4817f 0x45e312804b0c45 0x28e1b780a306ed 0x1384132806f06e9))) (q (q (w 0x175c075891c80df 0x1bc1f840eb95c6 0xacc103406f89c2 0xf0c0338ccf1a2a) (w 0x3412048c091012a 0xf0c10382b3072a 0xf741b74123812a 0xc6c1908091055e)) (q (w 0x8f410840918786 0x24604883c30642 0x66c682865501d5 0x2440e083770146) (w 0xc840f18067003a 0x259c03640918786 0x741c98dcd00db 0xc841028b5d00ce)))) (q (q (q (w 0x24465880910786 0x742ba8b968123 0x24407183ed00ce 0x19c09180908147) (w 0x3ae033839281c7 0x19c00e849f00d9 0x28c5ae849f1b9a 0x244071806f01ee)) (q (w 0x1b607580670786 0x84a037c07b0cf1 0x19fc56e80971ada 0xd7c369407b8e32) (w 0x742a283db1356 0x19c00e856300ce 0x19c00e85770cfe 0x246033801d0a0e))) (q (q (w 0xb7c4d5864505a1 0x16cc3698967159e 0x233447485070aee 0x19c00e80910fda) (w 0x24603d867f1476 0x239c2d982e71835 0x1ec048891d11aa 0x19fc033801d1476)) (q (w 0xf5c2f14067817a 0x10ac03789948123 0x25e03b896680df 0x2e2051c5631181) (w 0x2e62a18549030e 0x13612083530099 0x24aa05ec0bf0c15 0x2fc44d40e3817e)))))))) (q (q (q (q (q (q (w 0x3de05f88c881d7 0x23fa091c0bf1219 0x2fc36d4135817e 0x51605f871c8277) (w 0x23720a3c0bf1269 0x2fc498414f817e 0x5a605f853682cf 0x380a0b7c0bf0a65)) (q (w 0x2fc6f74171817e 0x10e05f804282eb 0x1fa0c3c0bf17c5 0x2fc1b0407f817e) (w 0x66e05f832a832f 0x90a05fc0bf06c9 0x315c07a86730cea 0x157400e40f58852))) (q (q (w 0x6ce2ac801c8347 0xa320dcc5550039 0x15a40c180170302 0x6ee5408a010ad6) (w 0x3122006c00d1831 0x358c18f41c19c36 0x74e6ef812283a3 0xc7a0edcdf30269)) (q (w 0x19c02141f3907e 0x81e60489d28087 0xa4a025c2610095 0xcf470842098696) (w 0x8d638c89b08423 0x63a11dc5f906d1 0x14bc06c418f8be2 0x8f61ce841081b3)))) (q (q (q (w 0x10211fc3b517dd 0xd140b940418bf2 0x3362f880cc82e7 0x8da120c37f07a5) (w 0xca42004237964a 0x600080388487 0x7201cc4830039 0x122400e424b8916)) (q (w 0x5260a4801c849f 0x720a1c1430039 0x15bc00e42578ae2 0x996242801c84c3) (w 0x720a5c14b0039 0x156c00e426f8aae 0x6e29d801a803b 0x45a00cc53b0031))) (q (q (w 0x1b4405c4117815a 0x617180008173 0x53203cc079058d 0xc0f9414d8416) (w 0x5407441f385da 0x27213ec8c104e7 0x9f446380670146 0x40c4f8427d81d2)) (q (w 0x18b4347813f07fa 0x1c645ae410384fa 0x27045ae427f8206 0x40e081827f0772) (w 0x6c213fcad51125 0x393400e42918592 0xe746d442938372 0xa6e19880ea852f))))) (q (q (q (q (w 0x1bf214fc14906e1 0x6406842af85aa 0x11c40dc40198036 0xac62bc827a8037) (w 0x3352070c29d01c1 0x13404642498492 0xc9c075404d85b6 0xa761d281fa81d7)) (q (w 0x32159c1bf06e1 0x72163c2ed0666 0xbc46b42cb8286 0x158c4ff81e0805f) (w 0xba60a788d501d2 0x21d40de8d0f1a2d 0x1c6403489fb048e 0xba416d85ff0176))) (q (q (w 0x3740cd804f0646 0xf7c08c42e9829e 0x17fc16d809509f6 0xdbc00188cc85e7) (w 0x1dd427d804117c2 0xb6c2ff8247037a 0x10217ec0bb009e 0xb6c15b81190d0e)) (q (w 0xbf208cc0bb0bfe 0x22dc6a58d1d00aa 0x13c16d8247037a 0x46419185ff0176) (w 0x2ee0cd814f01ba 0x1fc208cc11d0df5 0x74c2978b3f0126 0x17e405d804f0646)))) (q (q (q (w 0x6f60a780dd0336 0x2344296852f05ed 0x66c08e81bd0842 0x4620dec14f01ba) (w 0x7040de88d70cbe 0x53c05d81e105d2 0x2fc547802e8233 0xba40e0819b14be)) (q (w 0x6b405d81e111aa 0x53c06e811d0232 0x2ee50681e0805f 0x5241b582670c4d) (w 0x18b46b28039003a 0x1bb4466855f0ac6 0x292c05f80030dde 0x2ec46a8379116e))) (q (q (w 0xfa205dc379029e 0x66c16d88d5140a 0x235a08cc3230176 0x18b418e82671422) (w 0x307c3758b43013a 0x16ac2d8858509c6 0x4640d281ad180a 0x235445b87e90abe)) (q (w 0x76c06e819b05b6 0x235a0dec14f005e 0x16140dc831d06f6 0x235a15bc7e90aea) (w 0x1b140c485f315fe 0x1bfc00b84e30752 0x5843a582b70b5e 0x5943b28341180a)))))) (q (q (q (q (w 0x2d0c59287e9183e 0x22dc0de8003066a 0x76c0cd82db11aa 0xea20dec14f005e) (w 0x2fc5c2818d00ba 0x195413386fd0df6 0x2d0c0b0874b0006 0x2c943f488b7183e)) (q (w 0x30ca02ec8d50ac6 0x250c37680bf05e2 0x6f60de88b70c5a 0xade2bc856301f9) (w 0x6f4133805d0139 0x235415b81ad035e 0x53c45b833501ba 0x335c466405d8232))) (q (q (w 0x1c6405f83eb0766 0xb6c02e88df00ce 0x2ec45b819b0646 0x78400a88d480bb) (w 0x466074814f00ba 0x318c0dec08300f1 0x160c37c86b104ee 0x199c06d42778b0a)) (q (w 0x1acc358863f0c7a 0x5740bf83e9057a 0x9dc5408a01034a 0x47437f415d89de) (w 0x57213bc1190382 0xc8c46a82770732 0xcd43f4819b042a 0x2ec01781db116e)))) (q (q (w 0x1740f081190382 0x93c311402f829e 0x1acc15e806480bb 0x1bb2032c4ef028a) (w 0x15ac2b4830904ea 0x28fc359866713fe 0x44c2e740bb89de 0x294420687830b72)) (w 0x44e13a830900f2 0x5e4067824b0039 0x67c1430402 0x0))))))
set_option maxRecDepth 65536 in
private def yy_delta3 : List (Nat × Nat) := [(0,0x9803801a80b0046018),(1,483381),(2,0x19c0c204901b80d4032004),(3,0xc905b02d4132079),(5,15705366620),(6,98967321255976),(7,10403119255),(8,0xec075839c1760af),(9,13825851550),(10,7584096347),(11,8523595823),(12,0x2d413c09c04d826412a05b),(13,0x6f03700b404b),(14,0x6e032813405a),(15,1523770),(16,0xfe07903380ec06e029),(17,0x9804801600a0038009),(21,0xfe06102f017003c018),(22,1917037),(23,0x5b02d0072036),(24,7181443149),(25,0x7f83a816c036),(26,0x840120030009),(27,0xfe06b03080dc06a004),(28,0x75833419605a),(29,0x1e20e8073832416e09e),(30,0x7802c41560a8),(31,0xc205b828813e097),(32,0x1e20e70670324152099),(33,0xf1075839c15207e),(34,14228611241),(36,0x8400a0030009),(37,0xeb06582ec15609b),(38,0x3c41d00e706402a414c0a4),(40,11275534473),(41,13423149193),(42,12080996517),(43,6107340829),(44,10201006085),(45,0x3801a809003a019),(46,0xee07603ac19e05a),(48,0x19902600b0038004),(49,0x7f03c01cc0d4),(50,0x7f03c01700a003881b00c2049),(51,17114734827),(52,0x2000ff05802a413e099),(53,0x78839c19e0c9),(54,0x7f83a81760b7),(55,0xb701f80e006a033818809c043),(58,13691617436),(59,0xda062030816c098004),(60,0x13003f80c4058028),(61,0x7f83c41d60e7),(62,0x3ac1ce0c605c02dc14c09e),(63,17047617662),(64,69825901371471),(65,0x98813805c01e),(66,0x1b00c205202601080700370190094044004),(67,0xc305d027813809b),(68,0x31a04201a80cc044004),(69,0x28806102f012008a042),(70,0x1e20e705c02a414c0a4),(71,6510190624),(72,0xee074039c1960c8),(75,0x62030816c098004),(76,0xf107583a01ce027),(77,6107160601),(78,1917020),(79,0x7883bc1ce09e),(80,0x3e01b80a404c019),(81,98962288369716),(82,0x5d82e016e0a6),(83,0x38014409c04c02400b0038004),(84,0x7f83c41ce0bb),(85,13020446739),(86,0xee07603ac1760a3),(88,0x19c0c205b82b8144097),(89,0x4680b403e01d80c8054017),(90,0x7f033817809201f),(92,0x4680b805b02500e806601c),(93,0x1fc0e206c0308124050004),(94,0x7803a41900a8),(95,0xea05b02d00d4039),(96,0x5d0278136095),(97,0x1fc0ce06101d8078038004),(98,14966964375),(99,0x7f0338184076004),(100,12080373812),(101,0x1e20eb0738318152027),(102,0xf1073832416e099),(103,0x7583701780bb050027413205a),(104,0xc205a8288132095),(105,0x1e00e605d828c0fe05e),(106,0xf1075839c16e0a9),(108,0xd506482a413a099),(109,0xe206102f013005c02c00f0070030004),(110,0xb605a02600f2039),(111,0xd40618270130095),(112,0x13807e03a01600ac04401e),(113,15436021862),(114,0x7382ec16e0a9),(115,0x7382dc15203f),(116,2089050),(117,0x9803c00e406e035),(119,0x1800ba05a02880b0038004),(121,0x13806c02e00f006002e012),(122,0x1fc0ce05e02480d803c018),(123,12080578612),(124,0x1fc0e206102f80ec05c004),(125,0xfe0670160078038004),(126,0x7f03081780b8018),(127,0xb805b8298146098),(128,0x7803500c205b),(129,0xff07382dc0da034),(130,0xff075839c1bc0bb),(132,0xb7813805c01e),(133,0x1fc0e605d02d80cc05e),(134,0x1e00c805b82640e005e),(136,69825095778335),(137,0xfe06c02480f406803101700a0038004),(138,0x7f01d80e006e026),(139,0xee07603ac17609b),(141,0xbe05b8298132095),(142,12214591542),(143,0x1d00d506482dc152099),(145,1736824),(146,0xf007501fc0f006f),(147,0x7f03c80dc06a01f),(150,0x1b00b804f826c132088),(152,0x1fe0f105d82d4150099),(153,0xeb073833c1940aa),(154,13422755912),(156,0x1fc0de06b03080d403c004),(157,1736884),(158,0x1e20eb074039c19a0b0),(159,0xff07603ac1ce0ca),(160,0x2000ed06602f81700b0),(161,0x5d827413605a),(162,17249059056),(163,16107110512),(164,0x5d827c13605a),(165,0xc205d828813605a),(166,0xe807382e016e0a3),(167,12214796342),(168,0x5b80fe07003501980c201f),(169,0x71030812405a029),(170,0x3381380840290138078024004),(172,0x6f02f013c06e019),(175,0x1fc0b604c01f80f2039),(176,0x18402600b0038004),(178,0x18902600b0038004),(179,15704457322),(180,14564360344),(183,14564360392),(184,0xfe05d02d0150078),(185,0x6702dc15c099),(186,0x7f03c01cc078),(187,0x7f03c01cc060),(190,69825095720985),(192,8523096095),(193,7583735853),(195,15704457315),(197,0x7f839c1760af),(199,0x1e20e706c033c192088),(200,0x1d80eb07302a014e0a2),(201,0x7f83bc1d609e),(202,0x3a01be0d806482e0132088),(203,983135),(205,0x5b02d0150039),(206,0x1fc0b605401f80f2039),(209,0x6f032813405a),(211,0xf005d01840b603a),(212,0x1200108078038018),(213,0x6f82f017609f),(216,0x18c02600b0038004),(217,0xde06e032813405a),(218,0x6c01f00e006e023),(219,0x19502600b0038004),(220,0x6f037019405a),(221,0x3f81c40c205e02480d4030004),(222,0x1fc09c03101700b005001e),(223,13825990843),(224,0xfe05b02d00fc039),(225,0x7783ac1ce09e),(227,0x7f01c00d405e029),(228,0x7682a014a0a2),(232,0xba05b02a0074039),(233,0x6a02d8168039),(234,0x39c1be0b605702a014409e),(235,0x3c41ce0b805a82a414c0a3),(237,0xc805b02d0090039),(238,0x14809804201c00dc06402c0110078038004),(239,0xba05b01fc0c005e),(240,0x1e00b605a01e40e0039),(243,0x5b02ac1500a7),(244,0x19102600b0038004),(245,0x6401fc0be048),(247,69825901060143),(249,0x5d0260072035),(250,0x19c09c04601b00a004401e),(251,0x24c06601700a004e022),(252,0x24c06601b00b804e022),(253,0xc2813805c01e),(259,12214247429),(260,0xcc05a82a4138094),(262,0x3801b80c804201f),(263,0xb605702a014e0a2),(264,0x6702dc16a096),(265,14966964382),(267,0xee074039c18c027),(268,0xc6013805c01e),(269,69826572542026),(270,3219773),(272,0xc4013805c01e),(273,7583785005),(275,0x1e20e8073831814c09e),(276,0x1850210088024004),(278,0x5d02d00d8060),(279,53332421304345),(280,58830314971140),(281,0x7901a8090032013),(282,0x7f83c41bc0b7),(283,0xfe06102700fc076004),(284,3219781),(285,0x73832416e0a9),(286,0x73833816e099),(287,12282355881),(288,0x1fc09c04c01f80f4076004),(289,0x7f03c80dc06a02f),(290,0x3101800ba05a01e8094038004),(292,0x5f02ec16a02b),(293,0x75832c18605a),(295,0x75833c19605a),(296,0x1ce0ce05f02e016e099),(297,0x1fc0bf05d02d815c097),(298,0x17c0b505802a414009d),(299,0x6e835413a05a),(301,0x6182d813c097),(302,0x7603ac19e0aa),(304,0x6e835419a05a),(305,0x12603180b8050027),(306,0x67832c18605a),(307,0x7883bc1d609e),(311,0x6f037013405a),(312,34088820293677),(313,17113686113),(317,0xfe06102f0170068004),(318,17114234932),(319,83568990814230),(320,0x6f831c15c097),(321,16040845470),(322,98962556837940),(323,0x7303200dc060),(324,0x9c02e0108078038018),(325,0x7f03c01cc0b5),(326,0x7f030813005c02c00f0070030004),(328,0x16c0a604c0160088038004),(329,0xdc06502e812a05a),(330,0x18903680b0038004),(331,0x40019c0bc05b82c013c09c),(332,0x7f01c00bc052024),(333,0x9803c00e406a029),(334,0x30a07f02700fc06e01e),(335,0xbe05e02ec13e05a),(336,0x3f813809803f01d80b0038004),(337,0x18803f813807e03b),(339,0xc4818c024004),(340,0xe706503241880c3),(341,0x19c08e02e0110078024004),(342,16107044959),(343,0x18503f81ac07c01e),(344,0xfe06102e016c068004),(345,0x6702f017609a),(346,0x6102f017009203d01700b003c004),(347,69825498669080),(348,0xd405b01fc0c203b),(349,0x2600fc07a03601a80b803c004),(351,0x3601800a204e026012005201c),(353,0x13001880b8058028),(354,0x13003800c405c02c),(355,92367097372725),(356,0x18d02d814c044004),(357,0xdc06502ec13a05a),(358,7181393970),(359,0x7f03801a80cc05e02e016c0a401e),(360,0x1b409803d01d00d0038004),(361,0x7f038816c076004),(362,0x18503f81bc0d601e),(363,0x3c41d00b805a82b4152088),(364,0xc2818c024004),(366,0x18802700fc076037),(368,0x1fc0e006a03300f805c01e),(373,0x38018009c04902300b803c008),(377,0x7883b019e0c905b02a413c099),(381,0x13007a03a01a00b0038004),(383,16107020384),(384,0x7f01d80e006e019),(388,0x13006202e01600a0038004),(391,0xc2814c044004),(393,0x30817409c04c01700b003c004),(394,17114726612),(398,0x1fc0ce04e0160078038004),(399,12483231802),(415,0xe705f02dc16a0a9),(420,1917149),(423,0x9c03f01d00d805c01e),(424,0xbe05c02dc1520a3),(427,0x2000ff05e02dc1600a9),(428,0x13005802100f0070030004),(433,0x18403681ac038004),(435,0x1800ba05a02600f4058004),(436,0x74039c16e0a9),(438,0x71036019c0a4035),(441,0x7f030813c06e019),(445,0x3c41dc0ec073832c1900a9),(446,0xdc06c035817c0ba05a01600a8038004),(454,0xfe06e032813405f),(455,0x7683501900c5),(456,0x5d82dc16a09d),(458,1826991),(459,0x4c01c00dc06403101600a0038004),(461,0xa604c0160088038004),(462,13825990839),(464,0x31007f03881bc05c01e),(469,15704457325),(479,0xe605702a014e0a5),(480,0x7103081780a004e02480b803c018),(482,0x2880620260120084024),(484,8523497503),(485,0x185031817802a004),(487,0xc8054012006a025),(488,0x1840be05e02ec14409f),(490,0x3f819c0c205c02d8148074036),(492,0x1e20ed05f02f01700a0),(496,0x1fc0c205c01f80e806c02e),(498,0x3c41d80eb074039c1a00b0),(505,59377453539365),(506,59380205035573),(508,0x7f035819c074029),(519,0x144026012008a042),(522,0x70033818009c04901700a003c018),(524,802861),(525,0x2000f1076037c19e0b0),(527,0x6a03301900c5),(529,0x3c81c40980350148070032004),(572,0x1dc0de067833418c0c3),(629,0x7803980fe03e),(630,0x7103081780b802c00e006002e004),(632,0x2a00600288138098048),(634,0xb404c01e4072029),(639,0x6883381980c8),(668,0x6602f817609a),(680,0x1e20ec07402c00de051),(712,8523751503),(771,0xe603f81980a404c01700b003c01c),(806,16108069098),(852,6107398173),(882,0x3b01780b505802b41540a9),(889,59379802398773),(906,0xbb05c02dc15e0a9),(912,0x3801b80d404c016),(924,0xeb074039c15e0a9),(926,0x3801b80d404c013),(931,0xeb05f02f01760ad),(942,3186971),(943,3219739),(949,3318049),(952,3219755),(956,3219787),(957,3219805),(971,56631359135817),(975,3252549),(990,3187055),(1004,0xf007503980fe05e),(1013,69826572541994),(1015,0x7901e00dc06a024),(1023,0xe706783281880c3),(1025,8523726939),(1054,0x5302380e006e026),(1060,0x61028812e095),(1064,0x1e00ee075835418a0c3),(1073,0xe7067832c16e0a3),(1074,7181082669),(1080,0x1ce0c603f80ec070037),(1090,0x7803b819406d),(1183,0xcc05f02ec15409a),(1185,0x7883b41d609c),(1190,69826370822199),(1191,0x5f02ec16a09a),(1200,0x7f02d015003b),(1203,7248552027),(1204,0xee07582f81760aa),(1207,0x3e01c00dc064019),(1213,0x650318186045),(1218,7382851658),(1220,62129789820970),(1225,7248601124),(1229,56631426170959),(1231,0x5d00e006a005),(1232,16107864156),(1234,3252519),(1244,8523489359),(1245,0x5f02dc16a096),(1246,69825498669118),(1247,0x7f82ec16a09a),(1249,69825498406967),(1250,69825498406943),(1253,8523497551),(1254,0x4f80fe05e01f80e806c01e),(1255,8523620414),(1256,7584145444),(1257,983045),(1258,8523472958),(1260,69825498570784),(1261,0xee07582f81760af),(1265,0xff05e02ec16e09a),(1267,0x5d82e016e096),(1269,6912786470),(1271,0xba03c01c00d406401d),(1273,1884165),(1278,0x3801b80d4048014),(1279,925788),(1280,0x710308178092020),(1284,0x1e20be05e02d41520a0),(1292,0x1d00e705c02bc152088),(1297,3187019),(1300,16107839691),(1301,876636),(1307,8523669551),(1308,0xf107703ac19409c),(1311,0x7103701b00c2049),(1317,876604),(1318,15705210940),(1320,6577299529),(1326,8523726945),(1327,69826572542049),(1329,6577430605),(1330,7181082665),(1332,0x17c0bc05802a413e099),(1335,12818833502),(1336,69826572542046),(1339,51682549882905),(1340,0x7901a80c8052014),(1341,1548380),(1344,0x7103081780b8049),(1347,0x5d0270136097),(1360,51683153862681),(1371,0x5d02d8168033),(1376,7248502861),(1380,0x10005e02c014003f),(1381,7584202832),(1383,6510329885),(1392,8523571262),(1393,15705358435),(1400,0x2000f107703a019a0b0),(1404,8523276319),(1405,51681744576537),(1407,56631157661718),(1409,0x7f01e00ec06e01a),(1412,0x1440360130090024),(1414,69825498374175),(1415,0xee07582f81760a3),(1423,88517196365904),(1426,794701),(1428,1548396),(1433,0xeb05f02f01760a3),(1434,0x6f01c00dc06402f),(1437,12282224793),(1438,69826169856097),(1441,6509994013),(1443,0x7103781b009e030),(1447,0xe807381fc0de03f01c00dc064016),(1448,0x1e00ee07582c415c0a8),(1452,0x1e20ee07582ec14609c),(1453,69825297080375),(1459,0x7f03a80fc044),(1463,0x7f03a80fc06d),(1465,0x6f833c1880c3),(1469,6308798531),(1472,0x6f8284138098),(1473,0xf204901800a4048019),(1479,0xde05e02d814809e01a),(1487,15436775523),(1488,6308831299),(1493,0xbc05b029012802e013),(1495,7181320242),(1498,0x7f01d80e006e016),(1508,69825297080351),(1511,7248437284),(1512,0xf107583a01ce0c6),(1514,59378191736873),(1515,66524413337641),(1519,69825498677327),(1522,0x1fc0f005d02d0150070),(1525,0x1fc0f007502d00de034),(1526,0x1e00e605a01fc0de034),(1528,0xeb05d828c0fe05e),(1531,0xea05a02a00d8044),(1533,983136),(1534,6308454419),(1539,0xf005a01fc0ce034),(1544,0x3f01c007c032008),(1548,11275272232),(1549,6577414194),(1551,434221),(1552,483373),(1557,0xfe05d02d0150034),(1559,6510043165),(1561,876580),(1562,0xbe05c02dc15e0a3),(1572,17046683768),(1573,12819267636),(1574,0x8d01700b605202500e8038015),(1583,0x4c00e003801600a4048008),(1584,69826572542014),(1586,69826572148783),(1590,13624737991),(1595,69826572410959),(1597,884741),(1601,0x7803b41ba0d4),(1602,8523751527),(1603,5503361059),(1612,15906717853),(1623,59380205002793),(1624,0x7f83c41ce0b7),(1627,0x7f01c00dc06402f),(1630,0x3b41d60cb05f02f017609a),(1631,0x1d80eb06502e81580a2),(1635,0x1dc0e705f02bc1540a9),(1636,69826572460111),(1641,843853),(1642,0x5f02ec16a0aa),(1644,16108069021),(1645,0xfe0780398168034),(1646,51132458672198),(1649,5167816745),(1650,0x7f01c00dc06401f),(1655,0xf007302600fe018),(1656,69824491937865),(1670,0x6602ec16e09a),(1677,4899495972),(1680,0x4401c00d4048014),(1683,0xcc01c00c205e0270130090020),(1689,0x7382f816e0a9),(1691,69826572116015),(1694,51682549948447),(1696,0xba051827813809b),(1697,0x7803a81a807f),(1698,69825901322313),(1701,0x3a01700b405802b0152088),(1714,13691756731),(1716,13691756725),(1719,0x5d82dc132096),(1720,0x2f01700b505602a0144094),(1721,0x68832018e0c2),(1733,0x78839c16e0a9),(1734,0x5e02ec16e09a),(1735,0x7382dc152096),(1751,15705211069),(1753,0x6682f41740b4),(1754,12215083159),(1764,0x7301fc0cc05f),(1770,0x1fc09803f0124052009),(1771,69825901379663),(1774,0xba04c00e806e017),(1777,0xfe078039817403a),(1779,0xe705f02e016e0af),(1784,16108044348),(1795,0xfe06782fc1740b6),(1798,0xc205b8288132097),(1804,0x5f02dc16a0a6),(1808,0xba05a02a0074025),(1813,0xfe05d02d015007e),(1815,11476992165),(1858,0x5d01fc0be03a)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready3 : fits4 (runProg 6 (evenMask 217) (yy_bank2,get4 yy_bank2 0) yy_prog3).1 yy_delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank3 : Store4 := carry4 6 yy_s2438425 yy_delta3
set_option maxRecDepth 65536 in
private def yy_prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a43768279179d 0xc1c1d283a701b6 0x27fc37f856b0ad2 0x232c3f288c10192) (w 0xbc19481e104fa 0x2c2206dc1070c5a 0x2d0c03082f10f46 0x18b460f86ed164a)) (q (w 0x2fec22080f713a6 0x540a3411981b6 0x5e65fd80e902bb 0x18b4074896717f5) (w 0x199c161420181b6 0x5841c286ec84ef 0x103460f81fb13a6 0x18b42e781350c5a))) (q (q (w 0x34dc1f981470b22 0x4640a3862d15f2 0x8040e0802f01ee 0x3ac07b40db81b6) (w 0x91a06ec02f01ba 0x13c2ff8d4b051e 0x4663168b2881d7 0x65c08c8a6f07b1)) (q (w 0x37406d83230382 0x250c01b80be8233 0x2fec4e98119035e 0x37406d802f01ee) (w 0x259c07440378382 0x18b45fd80370233 0xe941d3828c806f 0x6bc62583d88403)))) (q (q (q (w 0x9e44e182fa848f 0x91c4a180bf1866 0x1bb4592856b06f2 0x1f94191862d0dd6) (w 0x9f446580dd01b6 0x230401b802f0652 0xde01780370652 0x36e37d85510b51)) (q (w 0x15ac1d286470519 0x1bbc37e8b0d0942 0x1f9406e81070dda 0xca413e88cb1182) (w 0x63c0204247805e 0x32457c83c0851f 0xaf608388c109de 0x199c33285f903b6))) (q (q (w 0x232c06e81e117da 0xbc194819b04fa 0x15ac18e42c3848e 0x1bb43778b0d0c8e) (w 0x17cc46186731182 0x66c13e88cb0586 0x91c01783290fca 0x1d4252846e8587)) (q (w 0x189431182591452 0xa3c12cc65517d6 0x36429789c31172 0x9f446588c1009e) (w 0x292c31180be851f 0xb0c147865506f6 0x37401b81d3048e 0x2fe01783290336))))) (q (q (q (q (w 0x78433386650579 0x37414781db017e 0xca413e88cb006e 0x91c0e9819b005e) (w 0x191c18940bf8586 0x334c37686ef161a 0x2fc46186750ce6 0x9f446582471182)) (q (w 0x2fe01783290fca 0x41c37480c90055 0x9e414642479182 0x91c37589930ad6) (w 0x41c6698a37161a 0x2fc06e88c10fca 0xbc194827d1196 0x91e01783291186))) (q (q (w 0xca413e89c31195 0xbc19488c1005e 0x10404982f2851f 0x14bc12c86fa8083) (w 0x232c14281d301b2 0x13c14788b904fa 0x10401783290bf2 0x66c06e8037048e)) (q (w 0x24e01783291182 0x312a02ec69100b9 0xfa206cc02f0652 0x1b1427180d9163e) (w 0xde401b83230d0e 0xca406488c1017e 0x91c2f982db005e 0x15404640d98336)))) (q (q (q (w 0x27c0098203198e 0xb6c06c81bf14d2 0xde40cd80dd0646 0xa3c45c8247017e) (w 0xa2202ac02f0652 0x15ac1d283a70b22 0x2365408a010dfe 0x2304064805503c2)) (q (w 0x9f4465809303b6 0x374083802f0652 0x41c2bf808c80ab 0x1bea046c147026a) (w 0x24e69b8b0d0742 0xf4205fc6670741 0xe40df80131aca 0x2b4311824f0496))) (q (q (w 0x2345fd40d98022 0x70402a802f01ba 0x6fa046c05502f2 0xa7c0094135849e) (w 0x3640088691037e 0x9bc0968012837f 0x1bac2af856300ba 0x18ec2fc8a19032a)) (q (w 0x2fec0e9852f02ea 0x23402780370646 0x51c37b80dd0336 0x29745fd403780aa) (w 0x15401b804f824a 0xdc0bc8c48806f 0x19d437e403780aa 0x92c311408d874a)))))) (q (q (q (q (q (w 0x19c0c38c1a824b 0x158c586802a825b 0x4b40e0858917f6 0x3dc16f80dd020e) (w 0xae01b802f00aa 0x273a01bc37b0c45 0x2c945678c1f0402 0x274c06e8107005e)) (q (w 0x65c5fd81c101ee 0xae01580e900aa 0x50c0928b590295 0x1561c481be805f) (w 0x6e206ec7ff0295 0x104c1544125849e 0x5e610580fe825b 0x3fa0c3c18d1a79))) (q (q (w 0x31413740ff83fa 0x65601c801c831b 0x2232099c8630265 0xb9c166419b845e) (w 0x6fe46f88f11266 0xbe017814904cd 0x4b20e0c039003a 0x72c2e5412d890e)) (q (w 0x226171808883a7 0x19da0edc2a70da5 0x32dc17041098212 0x7f610387e483c3) (w 0x940138d210fc9 0x7342e440258052 0x16aa013c5b50c6a 0x6e2014c57b041a)))) (q (q (q (w 0x2d6c438857518da 0x3c429081da839b 0x2d6c4a68bb5017e 0x15d400d40f199ca) (w 0x49200dca710436 0x8fc03e839d0502 0xd0c1028d8f1a66 0x76e27a800c80fb)) (q (w 0x2d3a102c2a70b8d 0x4a103cb5b1bba 0x836092826f0292 0x224a10dc24b0345) (w 0xd3a123c8d51542 0x8bc490409b8136 0x9ba117c8db1132 0x9244c442598abe))) (q (q (w 0x92663086590732 0x3182022c6d90089 0x39c37f426f86ba 0x97409981c88503) (w 0xe7412841339c5e 0x47a099c13304a3 0xab4086425d8bf2 0x6bc06b812e821b)) (q (w 0x19bc37d412f869a 0x299449942858b06 0x71c450428f916a 0x250c01741c78486) (w 0x16a14fc143005f 0x7d407981cf0666 0xb94155831d0a56 0x1b4c64383c905be))))) (q (q (q (q (w 0x16e51b8dd7183e 0x1e8c114840f03a5 0x1bba079c06102c2 0x3ca0e9c38513de) (w 0x2d2079c5090a16 0xcd402440b58b26 0xbac0aa81d30e62 0x1b4405a831d03f6)) (q (w 0x16c284850b13d6 0x28dc6eb8c1f0852 0xb6c1a980ea8093 0x55633e80d881d7) (w 0x1020faca4b112d 0xb1a020c23b01d6 0x152a075c02b0476 0x29e423b80af0b1e))) (q (q (w 0x2fc4dc8aca8553 0x339469b82ab8442 0xa9408442bd85be 0x2b8440183c919e2) (w 0x9142e442c38a0e 0x29ec6c6424582c6 0x19f406c81170146 0x2312166c62d005a)) (q (w 0xdc40138143005e 0x259c2b5837905f6 0xeb416686eb0dda 0x25844608c2b164a) (w 0x362c46387e5113e 0xb54401402f918e 0x111c15f42cd8586 0xb042e786b3044a)))) (q (q (q (w 0x542b282fb04f2 0x1bb40b18c7705a6 0x372112c9ff0c76 0x364599804b0966) (w 0x23140e18075052e 0x5240a1803d04da 0x36341b782fb0036 0x23046158569075a)) (q (w 0x157c353814512c2 0x18ec376816306f2 0xbc44f822513fe 0x22e200dc7e51196) (w 0x3763f282d301ca 0x1acc11d81131175 0x58c31d87e501de 0x22e4632837f042a))) (q (q (w 0x8dc37f411381ca 0x319408980f91992 0x1bb43f280e51172 0x27fc00d80dd0c76) (w 0x2b3a00dc8cb005e 0x258446082d10af2 0x1f9432280a30dde 0x28c375402f9196)) (q (w 0x782017c02f01bb 0x2adc07cc39f19ca 0x18cc33e80d91172 0x22dc2e8862d005a) (w 0x32f41654113918e 0xe6406c89430286 0xa6446282e10cfa 0x2c3417d8279004e))))))) (q (q (q (q (q (q (w 0x258446088b90ad2 0x1bb42af837902c6 0x1f942e881130dd6 0x227c00d88b71196) (w 0x2ed2013c02f118e 0x9341c3839f0166 0x8743bd856d00be 0x3394155875f0ee2)) (q (w 0x91436785b50b72 0x2c22017c1630c76 0xbec3cf827902a6 0x332458689610432) (w 0x89469b802f0ad2 0x1bb40b187e51196 0x9c4ff889f0c76 0xb42013c01b116e))) (q (q (w 0x1bbc5ad85ad02b6 0x138c46080a30af2 0x18b4016864507ca 0x6c45b88cb0fca) (w 0x17e01382db0be6 0x45465b81b503ed 0xbec3b982e7073e 0x17c06e40a382ca)) (q (w 0x187c49f405f918e 0xb840a182cb0732 0x4f465b80d900ea 0x22e446286cf0cfa) (w 0x9e46108c330b92 0x15a458680a304da 0x1bb42af81631182 0x1f942e881130dd6)))) (q (q (q (w 0x85416d88c7116e 0x232c02f88c70be6 0x2eaa02fc0270036 0x98c18683110df2) (w 0x1de415389a508ee 0x16dc67282ab0432 0x172435786cd0d9e 0x18ec13c82751866)) (q (w 0x28c4ff85651a6e 0x1bb40b18c770aca 0x2c22059c9ff0c76 0x28c15582790472) (w 0xbc05d8569161a 0x18ec37681631a6e 0x85402f80b313fe 0x232c00d88b7004e))) (q (q (w 0xf8200dc5d10fca 0xf12013c9bd002e 0x2400085b91706 0xa64162821f03f2) (w 0x5444e64009839e 0x244558579137a 0x1e143cc87c30f3e 0xc0db81b10eee)) (q (w 0x15c31986470c8a 0xc1400d85d1004a 0xb242c682ce805f 0x49c0f286e90442) (w 0x73c004821f0fde 0x1e7c3bb81650c66 0x6dc3c282c50362 0x17e32380570c8a))))) (q (q (q (q (w 0x884455856317bd 0x59402f88a1024e 0x191c3228057038e 0x6c2e8802f004a) (w 0x16345c786fa805f 0x49c4fe8221015e 0x2414c86cd05b2 0x5840b281cf195e)) (q (w 0x1e7c0db87850eee 0x31ec2b28c1f0362 0x158c45586eb0ace 0x6c01785d10dd6) (w 0xb243748c4c805f 0x2240008a7905ea 0x2f5c0e78d1b008e 0x15c0f487610362))) (q (q (w 0x1da02fcce3183e 0xd4119892505b2 0x5840e78c5f00be 0x59439981b70f0a) (w 0x338c60f881100ae 0x19f4316862308e2 0x22d45328933126e 0x17e4b38924806b)) (q (w 0xbe00d802f006a 0x141c166818715c1 0xf2400b8108806b 0x141c2c488031396) (w 0x158c31680da80ef 0x8c403b40a392ce 0x200c57086f90146 0xb6c2f985d1004a)))) (q (q (q (w 0x49c5ef82208147 0x2c9446d801702ca 0x248407285630af2 0xbc051880911da) (w 0x6c60f80570006 0x10c016805e8147 0xbe01780a3126e 0xa344ec810f13f9)) (q (w 0x317c0a886770012 0x1ddc3c287c30f3e 0x297400b81b70362 0x3a14451899f159e) (w 0x19f406c88e71c42 0x18b401686330c8a 0x22a004cc1f0ba2 0x6c42bf879f16f6))) (q (q (w 0x17e0b1849d06ce 0xf240ee82a50575 0x16dc59289cf14ba 0x72c17788ab0d9a) (w 0x17c2e78bd50b8e 0x1bb43758163183e 0xc3c369405f804a 0xf2415d408b85de)) (q (w 0xa940e5830f010a 0xbe2042ca5d139e 0x22404285c90796 0x5840d8857f1742) (w 0x1bac0b18c1f06ce 0x338c45540858dda 0x11c14640a3964a 0x940518084808f)))))) (q (q (q (q (q (w 0xbc00d800900be 0xf3c584400992c2 0x18b40238b08815f 0x160c37d865501b2) (w 0x1e7c0a88c5f03f6 0x6dc0d887bd0f0a 0x2d0c14c892f02c2 0x73c5328c1f0146)) (q (w 0x20245f288b11242 0xbc00d85d10012 0x18b40aa802c8013 0xd3c39e8204808f) (w 0xf244e582e10442 0x72c07040b398f6 0x26142e6861b0cde 0x6bc06740d98b6a))) (q (q (w 0x19244a18d6504ae 0x10410340cf82aa 0x233427f8a5d139e 0xf944738e85156e) (w 0xb4023813d00ba 0x362c16d85f30c5a 0xc4404c891e81b7 0x224c4b780ed01b2)) (q (w 0x235416f85f30082 0x32c05940999b16 0x337448f86cd0842 0x26447b8231048a) (w 0x90c0938495093a 0x7f42e888d506ce 0x1bb43758c1f1b16 0xaea04cc00301b6)))) (q (q (q (w 0x222c37f80171822 0xdcc0fd40b3823a 0x32e5868243051a 0x110402080230166) (w 0x362c0fe8161042a 0xc06d86ed070a 0x32c04288ce8047 0x26459281610046)) (q (w 0x307c06d86ed070a 0x8e6c581fd0006 0x2be4100815903f5 0x5c0b080e511b6) (w 0x307c59288ed0dfe 0xab452e8003159e 0x6c01189211012 0x2c22004c009005e))) (q (q (w 0x338c0d8879f008e 0x38ac0e78c1f1686 0x24dc017801b116a 0x8e00489251022) (w 0x1b4c515856901e5 0x16d416f8383070a 0xb449988df0dda 0x110401180431b16)) (q (w 0x249440889370036 0x33c6ea40238012 0x338c0db878518be 0x24dc45a828f039e) (w 0x1c82020cc1f1022 0x13411481e3016e 0x1b4c0b081c50396 0xc4619840b05be))))) (q (q (q (q (w 0x24cc5b388df0b6a 0x1042f980431b16 0xc60f8b4311e2 0x204449280231202) (w 0x4ec0178009126e 0x73c13b40098036 0x13c45848acb0d66 0x6c43c287b30f3e)) (q (w 0x31ec2b281b702ca 0x15c63b863b13fe 0xaa40fd40238306 0x346c36686cf05b2) (w 0x31ec0e78caf0532 0x1904560402f9446 0x8e00a80228063 0x8c40b0802f1155))) (q (q (w 0x18ec63d80150046 0x31dc01880570306 0x39415e88d48047 0x1ff40c1822d02ca) (w 0x27fc01885630ace 0x2400d80230c76 0xbe220805e8047 0x108c05f85850375)) (q (w 0xbc05780bb147e 0xe140d881650f3e 0x28c63d86ed06ce 0x60c011863b13fe) (w 0x6f2017c01b0012 0x1acc2c883c90cce 0x91407786cd1596 0xc3c29440418c76)))) (q (q (q (w 0x168c05f86ff0312 0x2c2435986af0396 0x5843c2879f00f2 0x2c940db81b102ca) (w 0x60c10a84410082 0x10631d86ed070a 0x199403c81270105 0x2b2c35988d50cce)) (q (w 0x85411680ef01ca 0x24a02fc1830c76 0x1e446786b30b46 0x594470878501ca) (w 0x17c59280bb036e 0x60c37683850082 0x18ec4ff800318f6 0x24011802f042a))) (q (q (w 0x2d1c33d401b8036 0x6dc3e18b350612 0x8c1cb86ae8047 0x1a9c03f402385be) (w 0x8b2004c0090036 0x19c01689670152 0x2ff409b401b81d2 0x7542a3817b005f)) (q (w 0x41423889e30aea 0x4fc00880ad022e 0x18b4347875d06f2 0x259c49781610dde) (w 0x24845328ce30ac6 0x9400d88b111da 0x3a40018c1f00ae 0xba008c00904fa)))))))) (q (q (q (q (q (q (q (w 0x236c2a380b90052 0x394238875d0aea 0x191409f8161020a 0x158c4b3809d0c5a) (w 0x6c01288ed1242 0x3a40018c1f00ae 0x46008800904fa 0x179411e818b041d)) (q (w 0x2ac5b980bd1126 0xb6420484410466 0x73c6578bd51612 0x8c46a401b9156) (w 0x2ccc00d821501ca 0x247c08283b30d1e 0x5841bc879f045a 0x15c37682310362))) (q (q (w 0x18ec0188183002a 0x174400886a7004a 0x2413e80e90dee 0x4604d8ae08013) (w 0x16cc02480f300b5 0xc7415081108037 0x30842d98dd719a6 0x334c60f801a8047)) (q (w 0x1b4402d401b990a 0x6e2d9801b03a6 0x72c0b1829106cd 0xdb44e886ed14c6) (w 0x16cc60f863b13fe 0x157c0ca8d0c804b 0x181a014c30507c2 0x1ba415a402f8792)))) (q (q (q (w 0x3cc0428c3302a2 0x1b340db87c3002e 0xc3c0e582f50a0e 0x2b3c60f8b2502c2) (w 0x307c00b802f0da2 0x24746e48acf164a 0x2435388c31002 0x349a020c009125a)) (q (w 0x1260308181016a 0x10640648acf01f6 0x16cc6eb8cd31182 0x17e2ba81a280af) (w 0x27cc35380571195 0x29a03cc0410012 0x20e35385af15fe 0x70204cc56307a9))) (q (q (w 0x151a04dc2610c92 0x28e286856308ee 0x60437f81890105 0x6c5a180fb0b0a) (w 0x244f98cd31bae 0x22200dc5b30832 0x1be369899b00de 0x4686800511bd)) (q (w 0x3cc187829f0136 0x1a9c306806f0a0e 0x1f0c0b081b10b66 0x72c0454001836e) (w 0x45b785c90dda 0x23c45a18b2502c2 0x1e4001801b124a 0x1042d989f30832))))) (q (q (q (q (w 0x3ca000c0090276 0x2d0c07d805b016a 0x27cc0bb8cd3183e 0x466d807f0b66) (w 0x1b3407940058012 0x372400b8085005e 0x307c5a1863b002a 0x27cc0028929164a)) (q (w 0x403f817719b6 0x8c448f40018012 0x244f9802d12ce 0x4074827d00ce) (w 0x16cc5928096800b 0x94490401581d2 0x27cc000827d002a 0x272002c009000a))) (q (q (w 0x158c4ff892900ce 0x40748005123a 0xa7c68640018012 0xa7c29c40058136) (w 0x4d400e40158136 0xa5200dc29f002a 0xc18f40258c8e 0x28c1ea402f81ee)) (q (w 0x1ebc1108b0d030a 0x191c2b18061004a 0x5c2bc86ff0c8a 0xa72012c5790102) (w 0x4e437d86fd0b06 0x9400a4041961a 0xeb400ac63306b6 0x2be40fd40259686)))) (q (q (q (w 0x940a7808d0102 0xeac4e98b4302c2 0x6a012c6450c8e 0x6e37589670abe) (w 0x6c02dcb3d02cd 0x3dc071802f004a 0x25846c5814e804b 0x150a030cc4916b6)) (q (w 0x158c283862308e2 0x18b41d580470cfa 0x362c5328c1880df 0x2d0c0b08041029e) (w 0x6c0b3886513a6 0x2c9407b813b00de 0x4ec0128061063e 0x6e0cb8c4917f6))) (q (q (w 0x21445b940258002 0x834030c0130083 0x36340bd89db0296 0x53c1cc834f0caa) (w 0x5c37d859117e2 0x5941ad80930dfe 0x307c4e98b251686 0x1bac2af86ed06f2)) (q (w 0x1be0a3863b12ce 0x97c0e180610371 0xdbc0a4804b0296 0x12e1d68d8d1666) (w 0x65c624806f17f5 0x18452f816680c3 0x4ec0128147005e 0x46248bfb01ee)))))) (q (q (q (q (q (w 0x1bfc073814e804b 0x2d0c0b2402f96b6 0x462030cc1f164a 0x2fec01280670756) (w 0x9cc012406f8002 0x4037814717f6 0x1be1d6836e804b 0x9e2bc8563004d)) (q (w 0xa7c0d1824f0565 0xd8c560816080f3 0x229c1fc89088107 0x30bc4e280fa810b) (w 0x22e1c086a88113 0x3d2046c5ff023d 0x24e74288e1016a 0x140138d4511ed))) (q (q (w 0x1204dc3050126 0x26c47488f90586 0x26e30686a70006 0x26c0168ae307e9) (w 0x145b7409b866a 0xc3cb83f511e2 0x24b449289010b66 0x54016409b8136)) (q (w 0xfd41cc81f3159e 0x1f742bf85b30dfe 0x234449889d112a 0xcd4015813b0136) (w 0x15a00ac025058e 0x5446588c30fca 0x141c04c40158d4e 0x1e2a002c305000a)))) (q (q (q (w 0x1402d405780c2 0xac09d8003063e 0x2fec07b802501c6 0x84a002c0151892) (w 0x1c6411a80690836 0x36cc0a081f505b6 0xb1c16d835706f2 0x1b413e8323066a)) (q (w 0xac1dc871900ce 0x1bca00ac005004a 0x16e1d5831f0ac6 0x9f4074801517f6) (w 0xac002806700da 0x25ec5fb4005804a 0xadc0678265008e 0x82c70684370276))) (q (q (w 0x232c11e80a51ade 0x76c19189611172 0xb1c460800d066e 0x94002802b1b16) (w 0xac6c582c704fa 0x6c002c005004a 0x19c036805a801b 0x3dc5fd800d01d2)) (q (w 0x16012802b000a 0x3627a829b01ed 0x101c0dc84db0425 0x5240a5824b10a2) (w 0x3f432a80290abe 0x29743ec80d3002e 0x9c6f184eb0afe 0x41c09d81770006))))) (q (q (q (q (w 0x56002807f060a 0x5400dcc071185 0x239a00ac00500fe 0x140018027834e) (w 0x1c4c020813a808f 0x2cec70681930026 0x11c03687151ade 0x3a413e83b906a2)) (q (w 0x561a98005002a 0x5600a802b0001 0x1fc00082c70035 0x200dc015000a) (w 0x5400d827d058e 0x419a8cee802b 0x336c002807f002a 0x13b413f401b800a))) (q (q (w 0x15dc56789670c86 0x226444987dd0ac6 0x540028001066a 0x5600d827d01d2) (w 0x238200dc5931791 0x432020ce850376 0x1fb40204047800a 0x3ac03f80470006)) (q (w 0xb1c0728335000a 0x10600a80010056 0x7cc020800311cd 0xac00a82c701ca) (w 0xdac02540038002 0x258461589690052 0x19545f583990476 0x297437f80170abe)))) (q (q (q (w 0x5415b827b117a 0x4015800500fe 0xc06488c10fca 0x190c0324017820e) (w 0x15ac0d2817f06b2 0x2a0450086ff0ad2 0x1fc08380171176 0x23043f280010646)) (q (w 0xc0648005118e 0x76c1408014802f 0xac00180c9002e 0xe002807f0002) (w 0xb1a004c02b0011 0x9f41dc80011a66 0x5400480150006 0xe4b389048003))) (q (q (w 0x5d2004c3a30221 0x1d1a00ac0050002 0x140ae40178716 0x45fd801501d2) (w 0x82c0968e0c802b 0x2944f3823d02ce 0x97460c817114ca 0xac00a832301ee)) (q (w 0xa6000813b004a 0x274c10a80570675 0x10dc7064041860a 0xeb44f3823d161e) (w 0x10405e81710bc6 0xa40278a5d0caa 0x2fec19180f7020e 0x14012802b002a))))))) (q (q (q (q (q (q (w 0xc7a014c0011892 0x3460c80e5005e 0x5462481970052 0x9cc00080250056) (w 0x45fd8005028e 0x2492002c2ed0003 0x1b64000400d8046 0x8e2b182b0802b)) (q (w 0x2352012c1571605 0x308404488ab0042 0x2b3c024834e8043 0x1fb44738e85139e) (w 0x334c20c8a371bae 0x23a447886a70b66 0x492014c3051bc6 0xe641ce86ff0aea))) (q (q (w 0x106404489048057 0x27cc01480150b66 0xbe00a890e8053 0x5448340298052) (w 0x372408540298052 0x1bbc01288d08083 0x238c00d831d0702 0x16cc4f984191bae)) (q (w 0x5448380150052 0x14011401b805e 0x9620c82fa8047 0xc0744029800a) (w 0x6c0338047805a 0x66c4734049802a 0x404074404b919a 0xc17f80490036)))) (q (q (q (w 0x12400d80e9002a 0xc08082fe8037 0x108410b883c8093 0x1bec53b8afb0caa) (w 0x23c44468e85119a 0x224c4e1888a809f 0xfc1084057913a 0x2f44035803b0866)) (q (w 0x42f8833d029a 0x844007818c8077 0xc1b48051031e 0x17c404e802d0abe) (w 0x401d80cd02d2 0x243c18088d08077 0x1c027805180ae 0x6c2f880150076))) (q (q (w 0x6c658804f8002 0x91c29e8bae80af 0x1bac02582e7123e 0x1c074803312ce) (w 0x13c033802d00ae 0xb744b740338002 0xb4c471404b8b0e 0x174027c90b121e)) (q (w 0x15e00d80330fea 0xcc00a8d4300fd 0x243c169890a80b7 0x15c02d40618fea) (w 0x1c1a68251002a 0x86a02bc0010036 0x82c009803f033e 0x84470c8de7001e))))) (q (q (q (q (w 0x419e805d073a 0xfc019804e807f 0x6c02b801500b2 0x14602888e280b7) (w 0x16e02b801500b6 0x8c47382d31241 0x9bc3f5406580fe 0x37c4471890b1212)) (q (w 0x31841ae837c80d3 0x58c484865914e2 0x7c485890f06fe 0x164016809d1be2) (w 0xcc02d801500ae 0x15c00a8059009e 0x93c149404f8066 0xcf409982510606))) (q (q (w 0x93c10840578002 0xc0c06f82931092 0xde402b81790392 0x8ec375855f0dda) (w 0x6c00a862d067a 0x4019804f19b2 0x16c003805080b7 0xcc3268001002a)) (q (w 0x31ec0324051809e 0xcc02780510c5a 0x40c00a8002809f 0x12a028c00501d2) (w 0x91c449816505ce 0x1bac4b3856711aa 0x16411180310c76 0x1c0748027045e)))) (q (q (q (w 0x6c019804f00a2 0xb400140278002 0xfc02e82508063 0x3e2019c001067a) (w 0x19f401b403f85ce 0x23440e688e2806f 0x1bac2af80270036 0x35402180370c5a)) (q (w 0x10e013801b002a 0xcc63681e70bd9 0x10c33e86230c4a 0xf62025c0270036) (w 0x5e46b8802b02da 0x243c375812f0abe 0x14c074833d02de 0x35a432589430c5a))) (q (q (w 0x238a027c0010c92 0x6c2e888d1007e 0x12c027890f0d4e 0x9c00d80150086) (w 0x236a021c0e90c1a 0xb9c078403f807e 0x238c487803f11a2 0xcc00a87f5007f)) (q (w 0x10c306801b0ba2 0xedc03e404b81d2 0x1b6401f8001067e 0x31ec306801b0ba2) (w 0x12c31686eb0abe 0x14600080e90086 0xc0c149861d0121 0x419e814d0392)))))) (q (q (q (q (q (w 0x14405e8015007e 0x1bb437583790abe 0x1744025862d18f6 0x10c013860d0036) (w 0xb0c487403f81d2 0x1dc487404391e6 0xfc30685d1002a 0x12e00d807b0d4e)) (q (w 0x12c01f80150091 0x12631d8c7a807f 0xa2025c06111c5 0x58c47585b514c6) (w 0xb463d809d0dda 0x58412082ae80a3 0x9145318285138a 0x31ec48789090b6a))) (q (q (w 0xb4376837f0702 0xfc028801b0016 0xb340b04059802a 0x1642b2800911e6) (w 0x1bb41c0837f121e 0x17440058c7b00a2 0xfc01680270036 0x243a004c0150d4e)) (q (w 0x2401f801500d2 0x3a401f80308013 0xaba004c0150012 0x27143fa81610542) (w 0x243c484856906fe 0xb4617809d0dda 0x36006891c8017 0x6e45583371125)))) (q (q (q (w 0x68c0dc816b1471 0x22543ee80c2804f 0x30a018c9c5185e 0xc419788d70fd2) (w 0x224a01fcc2f138a 0x57c01f88d5065e 0x22ac19688d4807f 0x23c610816480a3)) (q (w 0x238c4e28c2f0352 0x1e343b589f3002a 0x2408383390f16 0x1660028215060a) (w 0xac00e800f1375 0x17c13d405b8002 0x142af857302d6 0x16e3fa805b00bb))) (q (q (w 0x17e0058081120d 0x8fc07f80b10421 0x3fc65f40618002 0x92c127806080cb) (w 0xe4032405b80b6 0x17c02d80730c92 0xc8c02c801511c6 0x241202cc02f0012)) (q (w 0xefa02cc059002a 0x6e41818e19072a 0x35a402e82930056 0x30d4706405b8002) (w 0x41ce81730422 0x16e02d824b049e 0x192459d82670c45 0x238c02f805b0072))))) (q (q (q (q (w 0x544f980090646 0xe600a890500b2 0xc419b80c71159 0xe400d801511c6) (w 0xbc02c800913e6 0x239c045800c8063 0x126c2d98096801b 0x259c01185a9125a)) (q (w 0x27cc00685770ac6 0x8c19b87e0801b 0x340184039856e 0x1bfc1838afe801b) (w 0x24742809311c2 0xb9c1cf82708063 0x1e240478339051a 0x7bc4e281fb0512))) (q (q (w 0x1c4f98031185e 0x1040408009020e 0x2332018c001000a 0x2401f888d065e) (w 0x2be42658414807f 0x77c47b8287146e 0x41c018891d11aa 0xe6a018c001000e)) (q (w 0x1b4c20c8a5103e2 0x30bc17385b30bb2 0x23c449288df0852 0xc448089f3125a) (w 0x1a9c10a803f000e 0x82018c001001a 0x67402081d113e6 0x3600680310012)))) (q (q (q (w 0x86468832f111d 0x124400f82411499 0x101c1c7841f0066 0x7e21b84b904ca) (w 0x3832011c0231209 0x38644dd820b003e 0x2419182510732 0x15cc1c6401f8002)) (q (w 0x30421b826508f2 0xc6000857501a2 0x383454382650345 0x2cec12880310256) (w 0xc60008575025e 0x35041c680270691 0x1a1c59d803110c6 0x14c0b7812f04a2))) (q (q (w 0x42ba8d8b019a 0x1fd4011801f0dfe 0x340048323019a 0x31412c401f802a) (w 0x26ec25c8bdf001e 0x3e00083990546 0x2754005804f0065 0x2c946108165001e)) (q (w 0x238c01c87f5185e 0x2400f801b0076 0xbc00a800d1b16 0xd461080828017) (w 0x1fd404588f30086 0x342e886a711c6 0x6e19b88a6801f 0x7e00081ff03ad))))))))) (q (q (q (q (q (q (w 0x9e34384f90d89 0x54004800b0041 0xbe000800b000e 0x954094873904a5) (w 0xdc4a180d7035e 0xc600082db0be6 0x28240d786e500e9 0x13fc04a8e0704d6)) (q (w 0x46b482db0d8a 0x6cc57081be806b 0x2441cc81a10332 0x48410183d9079a) (w 0x15cc0ec82d7009a 0xd464c86510412 0xc400f85f31ad2 0x24191801502de))) (q (q (w 0x4006800b005e 0x21c1c686fe806b 0x331c11383991ae6 0x4e2f980130406) (w 0xe01680030525 0x31401bc00f0365 0x6b400181291b6a 0x1cc13480710026)) (q (w 0x2c00a816f0062 0xdec0048323003e 0x1b142568027005e 0xd416d800d0be6) (w 0xc0c11585e48027 0x9e094812b07c6 0x3c00e40398002 0x7c06880391b6a)))) (q (q (q (w 0x12a416d85f315e2 0x5bc4878013096a 0x5400483230016 0x401a800d005e) (w 0x96c0018026801f 0xb6c2f98af1001e 0x243c00984b50952 0xc8c005816f0062)) (q (w 0x3401780150012 0xda007c001006a 0xc0948db5033e 0x12a425a800f035a) (w 0xc448780350026 0x24191800b02de 0xe006802f002a 0x1bf41cc8daf14d1))) (q (q (w 0x243c0018655013e 0xc8c00a816f0062 0x3401782db0012 0x5401040038016) (w 0x240058003001b 0x14415c819c8007 0x240e88015001f 0xa2c001c0030016)) (q (w 0x157c015400b8002 0x1b6463089ff1212 0xe6437f82ad15c2 0x2c001807f067e) (w 0x1c006400b8002 0x36000800b0012 0x7ac31d80bb1209 0x23443fa8b5b055a))))) (q (q (q (q (w 0x54001807f11c6 0x2e10a800b001a 0x320c376837900ad 0x93c0198691110a) (w 0x94403f804b00d2 0x2c007832300c6 0x2400a800311c6 0x3600d888e8007)) (q (w 0x2c00a80090006 0xc03380470007 0xc540014009802a 0x1e2001c009002a) (w 0x243c1cc86ff0aea 0xc1c4829f129e 0x11400140098002 0x58c012400b8002))) (q (q (w 0x27457186ed14c6 0x27cc001835b005a 0x64408d400f800a 0x5c59989431ae2) (w 0xeb41c880cd001e 0x2c1a68389000e 0xbea007c0010006 0x24242da841914a2)) (q (w 0x293463d88f302c6 0x4e002802d013a 0x243fa8023121d 0xc1ad80130013) (w 0x2c09886d9001e 0x1ba007c0010006 0xe241d683eb007a 0x1bb2009c001069a)))) (q (q (q (w 0x18ec592856b05f6 0x24144d0890b02a6 0xd6c3fa88a711e6 0x4c00380050006) (w 0x2c00186d9028a 0x2022003c001001e 0x6b400c40138092 0xf418183e901ae)) (q (w 0x26fc1d98cd51c5e 0x41a6838901d2 0xc007800b000e 0x31ec5318024800f) (w 0x1bac0b1800306b6 0x3e48480050b6a 0x200bc3890001 0x33540004019929e))) (q (q (w 0x7602a80008037 0x892000c2490001 0x6a002c8a7000a 0x28200dc3af04be) (w 0x22d4496889d03da 0x15d41cc86ff11a2 0x5c03c8d8d0032 0xa7c00380150016)) (q (w 0x5f400840198006 0x2e7c4838dd7146e 0xc1ad888f121e 0x4600a8019000e) (w 0x46008801500c5 0xd6c4878085120d 0x2c00880150006 0xc1ad80288023)))))) (q (q (q (w 0x2b8c033802d0dda 0x3a437585670aca 0x44033802d13e6 0x4400a83148033) (w 0x5400440118032 0xb400786ec8013 0x2b22004c0150012 0xa0c5c086ff16a2)) (q (w 0x83466c85750356 0xc003801b003a 0x1bac2af890f028a 0x2400b801d0c5a) (w 0xc0058011002a 0x243c002890a801f 0x54009800f001a 0x160058009000e))) (q (w 0x243c48480011215 0xc00280150012 0x4405480028003 0xc5400040038002) (w 0x48a000c003002a 0x1002a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready4 : (runProg 6 (evenMask 217) (yy_bank3,get4 yy_bank3 0) yy_prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h42 h43 h44 h50 h52 h58 h59 h61 h64 h96 h107 h112 h114 h122 h123 h125 h126 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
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
    have u190 := (R Z3876 u210 210)
    have u145 := (R Z3477 u205 205)
    have good : Claims4 f yy_s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3927,(R u1 Z6 1),(R u1 Z6 1)⟩,Z929,(R u65 Z1670 65),Z2693⟩,⟨⟨(R u7 Z297 7),Z4010,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1089 70),Z1884,Z2835⟩,⟨⟨(R Z524 u107 107),Z4112,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u122 Z1315 122),(R Z2061 u112 112),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z695 7),(R u62 Z1491 62),(R u43 Z2389 43),Z3545⟩⟩,⟨⟨⟨Z35,Z3946,Z35,Z35⟩,(R (R Z975 u52 52) u148 148),Z1746,Z2742⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4033,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1127 7),(R u6 Z1925 6),Z2855⟩,⟨⟨Z564,(R Z4143 u112 112),Z564,Z564⟩,(R (R Z1374 u89 89) u123 123),(R u43 Z2183 43),Z3318⟩,⟨(R u71 Z732 71),Z1549,(R (R Z2433 u107 107) u112 112),Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3968,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1000,Z1799,(R u62 Z2767 62)⟩,⟨⟨(R u65 Z399 65),(R Z4055 u112 112),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1176,(R u7 Z1971 7),Z2906⟩,⟨Z613,Z1404,Z2283,Z3380⟩,⟨(R u65 Z830 65),Z1572,(R u57 Z2505 57),Z3823⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3988,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1048,Z1839,Z2812⟩,⟨⟨Z472,Z4078,Z472,Z472⟩,(R u57 Z1223 57),Z2005,(R u122 Z3090 122)⟩,⟨(R u6 Z651 6),(R (R Z1450 u61 61) u157 157),Z2331,Z3446⟩,⟨(R Z897 u114 114),(R u96 Z1628 96),Z2639,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3931,(R u1 Z17 1),(R u1 Z17 1)⟩,Z937,Z1693,(R Z2697 u114 114)⟩,⟨⟨(R u71 Z303 71),Z4016,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1097 70),Z1892,Z2839⟩,⟨⟨Z529,(R Z4118 u42 42),Z529,Z529⟩,Z1334,(R u57 (R u43 Z2078 43) 57),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z703 7),(R u96 Z1508 96),(R u43 Z2394 43),Z3581⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3950,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z979,(R u43 Z1754 43),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4039,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1142 71),(R u70 Z1941 70),Z2863⟩,⟨⟨Z576,Z4154,Z576,Z576⟩,Z1379,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3323⟩,⟨(R Z760 u32 32),(R Z1555 u32 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨Z162,Z3972,Z162,Z162⟩,Z1004,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2782⟩,⟨⟨Z424,Z4060,Z424,Z424⟩,Z1190,(R u7 Z1977 7),Z2910⟩,⟨Z622,Z1409,(R (R Z2301 u61 61) u173 173),Z3386⟩,⟨(R u50 Z849 50),Z1578,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3994 u42 42),(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1055 u69 69),Z1848,Z2817⟩,⟨⟨Z480,Z4084,Z480,Z480⟩,(R u57 Z1231 57),Z2022,(R u62 Z3178 62)⟩,⟨(R u70 Z667 70),Z1457,(R u62 Z2343 62),Z3472⟩,⟨Z903,(R u96 Z1634 96),(R (R Z2644 u113 113) u123 123),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3937,(R u65 Z23 65),(R u65 Z23 65)⟩,Z947,Z1720,Z2704⟩,⟨⟨(R u71 Z311 71),Z4023,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),Z1905,Z2844⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z4132 u112 112),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1346 u59 59) u155 155),(R u122 Z2155 122),(R Z3262 u123 123)⟩,⟨(R u71 Z717 71),Z1513,(R u43 Z2399 43),Z3602⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3956,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z986,Z1773,(R u62 Z2755 62)⟩,⟨⟨(R u1 Z377 1),Z4044,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1150 71),(R u70 Z1949 70),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z580,Z4159,Z580,Z580⟩,Z1389,Z2269,Z3351⟩,⟨(R Z787 u112 112),(R u96 Z1563 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3689⟩⟩,⟨⟨⟨Z188,Z3978,Z188,Z188⟩,Z1032,Z1827,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z450,(R Z4066 u42 42),Z450,Z450⟩,Z1196,(R u71 Z1993 71),(R u57 Z2928 57)⟩,⟨(R Z630 u69 69),Z1415,Z2311,Z3413⟩,⟨(R u50 Z863 50),(R u96 Z1617 96),Z2594,Z3897⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4000 u112 112),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1067 6),Z1852,Z2821⟩,⟨⟨(R u43 Z490 43),Z4089,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1280,Z2033,(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190)⟩,⟨(R u70 Z674 70),(R (R Z1477 u89 89) u125 125),Z2362,Z3498⟩,⟨Z913,(R u96 Z1638 96),Z2679,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,Z957,(R Z1742 u114 114),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z315,Z4028,Z315,Z315⟩,(R u7 Z1118 7),(R u6 Z1920 6),Z2849⟩,⟨⟨Z554,Z4137,Z554,Z554⟩,(R (R Z1370 u89 89) u123 123),Z2161,(R u96 Z3299 96)⟩,⟨(R u71 Z726 71),Z1534,(R (R Z2429 u107 107) u112 112),Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3962,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z996,(R Z1794 u107 107),(R u62 Z2762 62)⟩,⟨⟨(R u1 Z385 1),Z4049,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1156 71),Z1958,Z2898⟩,⟨⟨(R Z602 u5 5),Z4166,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1396 u32 32),(R (R Z2274 u107 107) u112 112),Z3373⟩,⟨(R u1 Z804 1),(R u96 Z1567 96),(R u57 (R u50 Z2497 50) 57),Z3746⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3983,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1039,Z1831,Z2808⟩,⟨⟨Z460,Z4072,Z460,Z460⟩,(R u96 Z1204 96),(R u71 Z2000 71),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u6 Z644 6),Z1425,(R Z2326 u125 125),Z3425⟩,⟨Z882,(R u96 Z1622 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3901⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4006,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u6 Z1074 6),Z1879,Z2830⟩,⟨⟨Z503,Z4107,Z503,Z503⟩,(R (R Z1293 u58 58) u154 154),Z2040,Z3231⟩,⟨Z682,Z1481,Z2385,Z3517⟩,⟨Z924,(R u1 Z1649 1),Z2683,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3928,(R u1 Z9 1),(R u1 Z9 1)⟩,Z931,(R u65 Z1673 65),(R Z2694 u114 114)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z4013,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1091 70),Z1886,Z2836⟩,⟨⟨(R Z525 u107 107),(R Z4114 u42 42),(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1316 u89 89),(R Z2062 u112 112),Z3245⟩,⟨(R u7 Z697 7),(R u62 Z1499 62),Z2390,Z3546⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3947,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z976 u52 52) u148 148),(R u43 Z1748 43),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4034,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1129 7),(R u70 Z1935 70),Z2856⟩,⟨⟨Z566,(R Z4144 u112 112),Z566,Z566⟩,Z1375,(R u43 Z2185 43),Z3319⟩,⟨Z735,Z1550,Z2437,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3969,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1001,Z1803,(R u62 Z2768 62)⟩,⟨⟨(R u65 Z405 65),Z4057,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1184 u32 32),(R u7 Z1973 7),Z2907⟩,⟨Z616,(R u96 Z1406 96),(R (R Z2297 u61 61) u173 173),Z3382⟩,⟨(R (R Z840 u89 89) u113 113),Z1573,(R u50 Z2547 50),Z3824⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3991,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1051 u69 69),Z1841,Z2813⟩,⟨⟨Z474,(R Z4079 u42 42),Z474,Z474⟩,(R u57 Z1225 57),Z2011,(R u122 Z3093 122)⟩,⟨(R u6 Z653 6),(R (R Z1451 u61 61) u157 157),(R u62 Z2332 62),Z3469⟩,⟨Z898,(R u96 Z1629 96),(R (R Z2641 u113 113) u123 123),Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3932,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z939,(R u50 Z1696 50),(R Z2699 u114 114)⟩,⟨⟨(R u71 Z308 71),Z4017,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1099 70),Z1895,Z2840⟩,⟨⟨Z530,(R Z4119 u42 42),Z530,Z530⟩,Z1339,(R u57 (R u43 Z2080 43) 57),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z704 7),(R u96 Z1509 96),(R u43 Z2395 43),Z3582⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3951,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z980,(R u43 Z1760 43),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z368,(R Z4040 u112 112),Z368,Z368⟩,(R u71 Z1144 71),(R u70 Z1944 70),Z2869⟩,⟨⟨Z577,Z4155,Z577,Z577⟩,Z1383,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3325⟩,⟨(R Z763 u32 32),(R Z1558 u32 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨Z163,Z3973,Z163,Z163⟩,(R Z1025 u5 5),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2783⟩,⟨⟨Z433,Z4062,Z433,Z433⟩,(R u96 Z1191 96),(R u7 Z1978 7),Z2911⟩,⟨Z625,(R u96 Z1412 96),(R (R Z2302 u61 61) u173 173),Z3388⟩,⟨(R u50 Z854 50),Z1579,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3997,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1056 u69 69),Z1849,Z2818⟩,⟨⟨(R u43 Z481 43),Z4085,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1235 57),Z2023,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u70 Z668 70),Z1462,(R u62 Z2345 62),Z3473⟩,⟨Z905,(R u96 Z1635 96),(R Z2645 u123 123),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3938,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,Z1721,Z2706⟩,⟨⟨(R u71 Z312 71),(R Z4024 u112 112),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,(R u6 Z1912 6),Z2845⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4134,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1347 u59 59) u155 155),(R u122 Z2157 122),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z720 71),(R u96 Z1518 96),(R u43 Z2401 43),Z3606⟩⟩,⟨⟨⟨Z88,(R Z3957 u42 42),Z88,Z88⟩,Z987,Z1775,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨(R u1 Z379 1),Z4045,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),(R u70 Z1950 70),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z590,Z4161,Z590,Z590⟩,Z1390,(R (R Z2270 u107 107) u112 112),Z3352⟩,⟨Z792,(R u96 Z1564 96),(R u57 (R u50 Z2490 50) 57),Z3690⟩⟩,⟨⟨⟨Z189,Z3980,Z189,Z189⟩,Z1034,Z1828,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z451,Z4068,Z451,Z451⟩,(R u96 Z1198 96),(R u71 Z1994 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z633,(R u96 Z1418 96),Z2317,Z3415⟩,⟨Z866,(R u96 Z1618 96),Z2613,Z3898⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4003,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1069 6),Z1860,Z2823⟩,⟨⟨(R u43 Z493 43),(R Z4102 u42 42),(R u43 Z493 43),(R u43 Z493 43)⟩,Z1286,Z2034,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨(R u70 Z676 70),(R Z1478 u125 125),(R (R Z2381 u112 112) u126 126),Z3500⟩,⟨Z916,(R u96 Z1639 96),Z2680,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,Z963,(R Z1743 u114 114),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4029,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1120 7),(R u6 Z1921 6),Z2850⟩,⟨⟨Z556,Z4139,Z556,Z556⟩,(R (R Z1371 u89 89) u123 123),(R u122 Z2163 122),(R u96 Z3308 96)⟩,⟨(R u71 Z727 71),Z1545,(R (R Z2430 u107 107) u112 112),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3963 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z997,(R Z1796 u107 107),(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R u1 Z386 1),Z4051,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1158,(R u7 Z1962 7),Z2900⟩,⟨Z609,(R Z1400 u32 32),Z2276,Z3375⟩,⟨(R Z814 u145 145),(R u96 Z1569 96),(R u57 Z2499 57),Z3756⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3984,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1041,Z1832,Z2809⟩,⟨⟨Z463,Z4073,Z463,Z463⟩,(R u96 Z1207 96),(R u71 Z2002 71),(R (R u122 (R Z2998 u114 114) 122) u126 126)⟩,⟨(R u6 Z647 6),Z1428,(R (R Z2327 u105 105) u125 125),Z3427⟩,⟨(R Z894 u114 114),(R u96 Z1623 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3902⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4007,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u6 Z1076 6),Z1880,Z2832⟩,⟨⟨Z506,Z4108,Z506,Z506⟩,(R (R Z1294 u58 58) u154 154),Z2043,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z686,Z1487,Z2386,Z3519⟩,⟨Z925,(R u1 Z1653 1),Z2690,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3929,(R u1 Z10 1),(R u1 Z10 1)⟩,Z933,(R u65 Z1679 65),(R Z2695 u114 114)⟩,⟨⟨(R u71 Z301 71),Z4014,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1093 70),Z1889,Z2837⟩,⟨⟨(R Z526 u107 107),(R (R Z4115 u42 42) u112 112),(R Z526 u107 107),(R Z526 u107 107)⟩,Z1322,(R Z2063 u112 112),Z3246⟩,⟨(R u7 Z700 7),(R u62 Z1500 62),Z2392,Z3550⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3948,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z977 u52 52) u148 148),(R u43 Z1751 43),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4036,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1130 7),(R u70 Z1938 70),Z2857⟩,⟨⟨Z574,(R Z4146 u112 112),Z574,Z574⟩,Z1377,(R u43 Z2188 43),Z3320⟩,⟨Z739,Z1552,Z2444,Z3642⟩⟩,⟨⟨⟨Z141,Z3970,Z141,Z141⟩,Z1002,Z1806,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4058,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1187 u32 32),(R u7 Z1974 7),Z2908⟩,⟨Z618,(R u96 Z1407 96),(R (R Z2299 u61 61) u173 173),Z3384⟩,⟨Z845,Z1575,(R u50 Z2548 50),Z3825⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3992,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1053 u69 69),Z1846,Z2814⟩,⟨⟨Z477,Z4081,Z477,Z477⟩,(R u57 Z1226 57),Z2016,Z3096⟩,⟨(R u70 Z661 70),(R (R Z1453 u61 61) u157 157),(R u62 Z2337 62),Z3470⟩,⟨Z900,(R u96 Z1631 96),(R (R Z2642 u113 113) u123 123),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3933,(R u65 Z21 65),(R u65 Z21 65)⟩,Z942,(R u50 Z1705 50),Z2700⟩,⟨⟨(R u71 Z309 71),Z4018,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1100 70),(R Z1900 u69 69),Z2841⟩,⟨⟨Z532,(R Z4120 u42 42),Z532,Z532⟩,(R (R Z1344 u59 59) u155 155),(R u57 Z2081 57),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z706 7),(R u96 Z1510 96),Z2396,Z3586⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3952,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z981,(R u43 Z1763 43),Z2753⟩,⟨⟨(R u1 Z370 1),Z4042,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1146 71),(R u70 Z1946 70),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z578,Z4157,Z578,Z578⟩,Z1384,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3327⟩,⟨(R u96 Z771 96),(R u96 Z1561 96),(R (R Z2459 u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨Z164,Z3974,Z164,Z164⟩,(R Z1027 u5 5),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R Z443 u42 42),Z4063,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1193,(R u71 Z1988 71),(R u57 Z2926 57)⟩,⟨(R Z627 u69 69),(R u96 Z1413 96),Z2304,Z3390⟩,⟨(R u50 Z858 50),Z1586,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3895⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3998,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1057,Z1850,Z2819⟩,⟨⟨(R u43 Z484 43),Z4086,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1269,Z2025,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u70 Z670 70),Z1468,(R Z2351 u42 42),Z3489⟩,⟨Z907,(R u96 Z1636 96),(R (R Z2646 u113 113) u123 123),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3939,(R u65 Z26 65),(R u65 Z26 65)⟩,Z951,Z1724,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z313 71),Z4026,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,(R u6 Z1914 6),Z2846⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4135,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1348 u59 59) u155 155),(R u122 Z2159 122),Z3295⟩,⟨(R u71 Z721 71),(R u96 Z1519 96),Z2422,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3958 u42 42),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z993,Z1778,(R u50 Z2760 50)⟩,⟨⟨(R u1 Z382 1),Z4047,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1153 71),(R u70 Z1951 70),Z2890⟩,⟨⟨Z596,Z4162,Z596,Z596⟩,Z1391,(R (R Z2271 u107 107) u112 112),Z3353⟩,⟨(R u1 Z795 1),(R u96 Z1565 96),(R u57 (R u50 Z2493 50) 57),Z3696⟩⟩,⟨⟨⟨Z190,Z3981,Z190,Z190⟩,Z1035,Z1829,Z2806⟩,⟨⟨Z454,(R Z4069 u112 112),Z454,Z454⟩,(R u96 Z1200 96),(R u71 Z1997 71),(R u122 (R u121 Z2975 121) 122)⟩,⟨(R u6 Z641 6),(R u96 Z1419 96),(R (R Z2323 u105 105) u125 125),Z3417⟩,⟨Z872,(R u96 Z1620 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3899⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4004,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1071 6),(R Z1874 u5 5),Z2824⟩,⟨⟨Z495,Z4104,Z495,Z495⟩,(R (R Z1291 u58 58) u154 154),Z2035,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u70 Z677 70),(R (R Z1479 u89 89) u125 125),Z2382,Z3501⟩,⟨Z919,(R u1 Z1644 1),Z2681,(R Z3917 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3944,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z972 u148 148),(R Z1744 u114 114),Z2729⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4031,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1124 7),(R u6 Z1923 6),Z2853⟩,⟨⟨Z557,(R Z4141 u112 112),Z557,Z557⟩,(R (R Z1372 u89 89) u123 123),(R Z2165 u105 105),(R (R Z3311 u112 112) u126 126)⟩,⟨(R u71 Z729 71),Z1546,(R (R Z2431 u107 107) u112 112),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3964 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z998,(R Z1797 u107 107),(R u50 Z2765 50)⟩,⟨⟨(R Z391 u137 137),(R Z4052 u42 42),(R Z391 u137 137),(R Z391 u137 137)⟩,Z1163,(R u7 Z1967 7),Z2902⟩,⟨Z610,(R u96 Z1402 96),Z2277,Z3376⟩,⟨(R u65 Z821 65),(R u96 Z1570 96),(R u57 Z2502 57),Z3818⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3986,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1043,Z1833,Z2810⟩,⟨⟨Z468,Z4074,Z468,Z468⟩,Z1212,(R u71 Z2003 71),Z3052⟩,⟨(R u6 Z648 6),Z1430,(R (R Z2328 u105 105) u125 125),Z3441⟩,⟨(R Z895 u114 114),(R u96 Z1626 96),Z2627,Z3903⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4008,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1077 6),Z1881,Z2833⟩,⟨⟨Z512,Z4109,Z512,Z512⟩,(R (R Z1295 u58 58) u154 154),Z2049,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z691 7),(R u62 Z1488 62),(R u43 Z2387 43),Z3521⟩,⟨Z926,(R u1 Z1656 1),Z2691,(R Z3923 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3930,(R u1 Z15 1),(R u1 Z15 1)⟩,Z935,(R (R Z1687 u105 105) u113 113),(R Z2696 u114 114)⟩,⟨⟨(R u71 Z302 71),Z4015,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1095 70),Z1890,Z2838⟩,⟨⟨Z527,(R Z4117 u42 42),Z527,Z527⟩,Z1328,(R u57 (R u43 Z2076 43) 57),Z3257⟩,⟨(R u7 Z701 7),(R Z1502 u32 32),(R u43 Z2393 43),Z3551⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3949,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z978,Z1752,(R Z2750 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4037 u42 42),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1139 71),(R u70 Z1940 70),Z2859⟩,⟨⟨Z575,Z4153,Z575,Z575⟩,Z1378,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3321⟩,⟨Z746,Z1553,Z2450,Z3644⟩⟩,⟨⟨⟨Z161,Z3971,Z161,Z161⟩,Z1003,Z1812,(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨Z421,Z4059,Z421,Z421⟩,(R Z1189 u32 32),(R u7 Z1976 7),Z2909⟩,⟨Z619,(R u96 Z1408 96),(R (R Z2300 u61 61) u173 173),Z3385⟩,⟨Z847,Z1576,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3993 u42 42),(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1054 u69 69),Z1847,Z2815⟩,⟨⟨(R u43 Z478 43),(R Z4082 u112 112),(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 Z1229 57),Z2019,(R Z3103 u123 123)⟩,⟨(R u70 Z664 70),(R (R Z1454 u61 61) u157 157),(R u62 Z2339 62),Z3471⟩,⟨Z902,(R u96 Z1633 96),(R Z2643 u113 113),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3934,(R u65 Z22 65),(R u65 Z22 65)⟩,Z945,(R Z1715 u42 42),Z2703⟩,⟨⟨(R u71 Z310 71),(R Z4021 u42 42),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1102 70),(R Z1901 u69 69),Z2843⟩,⟨⟨Z538,(R Z4122 u42 42),Z538,Z538⟩,(R (R Z1345 u59 59) u155 155),(R u57 Z2083 57),(R Z3261 u125 125)⟩,⟨(R u71 Z714 71),Z1512,Z2398,Z3599⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3955,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z984,Z1769,(R u50 Z2754 50)⟩,⟨⟨(R u1 Z373 1),Z4043,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1148 71),(R u70 Z1947 70),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z579,Z4158,Z579,Z579⟩,Z1385,Z2264,Z3328⟩,⟨(R u96 Z777 96),(R u96 Z1562 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩⟩,⟨⟨⟨Z187,Z3977,Z187,Z187⟩,(R Z1028 u5 5),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z448,Z4065,Z448,Z448⟩,(R u96 Z1194 96),(R u71 Z1991 71),(R u57 Z2927 57)⟩,⟨(R Z628 u69 69),(R u96 Z1414 96),Z2306,Z3412⟩,⟨(R u50 Z860 50),(R u96 Z1615 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3999 u112 112),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1063 6),Z1851,Z2820⟩,⟨⟨Z486,Z4087,Z486,Z486⟩,Z1274,Z2028,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u70 Z673 70),(R (R Z1476 u89 89) u125 125),Z2360,Z3491⟩,⟨Z911,(R u96 Z1637 96),Z2678,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3940,(R u65 Z27 65),(R u65 Z27 65)⟩,Z952,Z1730,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4027,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),(R u6 Z1918 6),Z2847⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4136,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1365,(R u122 Z2160 122),(R u96 Z3297 96)⟩,⟨(R u71 Z723 71),(R Z1532 u126 126),Z2424,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3961,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z995,Z1784,(R u62 Z2761 62)⟩,⟨⟨(R u1 Z383 1),Z4048,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1155 71),Z1952,Z2896⟩,⟨⟨(R Z601 u5 5),Z4164,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1395,(R (R Z2272 u107 107) u112 112),Z3372⟩,⟨(R u1 Z798 1),(R u96 Z1566 96),(R u57 (R u50 Z2496 50) 57),Z3743⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3982,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1037,Z1830,Z2807⟩,⟨⟨Z459,Z4071,Z459,Z459⟩,Z1202,(R u71 Z1999 71),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u6 Z642 6),(R u96 Z1420 96),(R (R Z2325 u105 105) u125 125),Z3424⟩,⟨Z873,(R u96 Z1621 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3900⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4005,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1073 6),(R Z1875 u5 5),Z2829⟩,⟨⟨Z501,(R Z4105 u112 112),Z501,Z501⟩,(R (R Z1292 u58 58) u154 154),Z2038,Z3211⟩,⟨(R u70 Z679 70),(R (R Z1480 u89 89) u125 125),(R u43 Z2383 43),Z3505⟩,⟨Z921,(R u1 Z1647 1),Z2682,(R Z3918 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3945,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z973 u52 52) u148 148),(R Z1745 u114 114),Z2736⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4032,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1126 7),(R u6 Z1924 6),Z2854⟩,⟨⟨Z560,(R Z4142 u112 112),Z560,Z560⟩,(R Z1373 u123 123),(R u43 Z2181 43),Z3317⟩,⟨(R u71 Z730 71),Z1547,(R Z2432 u112 112),Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3967,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z999,(R Z1798 u107 107),(R u50 Z2766 50)⟩,⟨⟨(R u65 Z396 65),Z4054,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1170,(R u7 Z1968 7),Z2903⟩,⟨Z612,Z1403,Z2281,Z3378⟩,⟨(R u65 Z824 65),Z1571,(R u57 Z2503 57),Z3820⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3987,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1045,Z1837,Z2811⟩,⟨⟨Z469,Z4076,Z469,Z469⟩,(R u57 Z1220 57),(R u71 Z2004 71),(R u122 Z3089 122)⟩,⟨(R u6 Z650 6),Z1434,Z2329,Z3443⟩,⟨(R Z896 u114 114),(R u96 Z1627 96),Z2630,Z3904⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4009,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1086 70),Z1883,Z2834⟩,⟨⟨(R Z522 u107 107),Z4110,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1312,(R Z2059 u112 112),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z694 7),(R u62 Z1490 62),(R u43 Z2388 43),Z3524⟩,⟨Z928,(R u1 Z1658 1),Z2692,(R Z3924 u112 112)⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    have checked2 : Good4 f yy_bank2 := spliceBase (depth:=6) (n:=217) (p:=yy_prog2) (a:=yy_delta2) baseGood checked1 yy_ready2
    have checked3 : Good4 f yy_bank3 := spliceBase (depth:=6) (n:=217) (p:=yy_prog3) (a:=yy_delta3) baseGood checked2 yy_ready3
    exact refute (finish_target 6 217 checked3 yy_prog4 yy_ready4)
  · have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
    have u2 := (R (R Z3935 u62 62) u126 126)
    have u66 := (R (R Z3936 u62 62) u126 126)
    have u3 := (R (R Z3975 u62 62) u126 126)
    have u67 := (R (R Z3976 u62 62) u126 126)
    have u8 := (R (R Z4011 u62 62) u126 126)
    have u72 := (R (R Z4012 u62 62) u126 126)
    have u106 := (R (R (R Z4121 u42 42) u62 62) u126 126)
    have u48 := (R (R (R Z4145 u62 62) u112 112) u126 126)
    have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
    have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
    have u26 := (R (R (R Z4061 u62 62) u90 90) u126 126)
    have u60 := (R (R (R Z4165 u62 62) u124 124) u126 126)
    have good : Claims4 f s2284685 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1532 u90 90) u126 126),Z2818,(R u1 Z16 1)⟩,⟨Z586,(R (R Z1796 u67 67) u107 107),Z3378,Z586⟩,⟨Z916,(R u71 Z2002 71),Z4164,Z916⟩,⟨(R u7 Z1127 7),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),(R u7 Z1127 7),(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1569 96),Z2844,(R u71 Z311 71)⟩,⟨(R u6 Z650 6),Z1849,Z3550,(R u6 Z650 6)⟩,⟨(R (R Z975 u52 52) u148 148),(R u57 (R u43 Z2076 43) 57),(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,⟨(R u96 Z1194 96),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u96 Z1194 96),(R u96 Z1194 96)⟩⟩,⟨⟨(R u26 Z427 26),(R u96 Z1631 96),Z2907,(R u26 Z427 26)⟩,⟨(R u7 Z706 7),(R u6 Z1912 6),Z3756,(R u7 Z706 7)⟩,⟨Z1034,(R (R Z2297 u61 61) u173 173),Z1034,Z1034⟩,⟨(R (R Z1344 u59 59) u155 155),(R (R Z2721 u61 61) u181 181),(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩⟩,⟨⟨Z512,(R u106 Z1721 106),(R Z3261 u125 125),Z512⟩,⟨(R u65 Z830 65),(R u7 Z1962 7),Z4072,(R u65 Z830 65)⟩,⟨(R u6 Z1074 6),Z2382,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨(R (R Z1425 u90 90) u124 124),Z2782,(R (R Z1425 u90 90) u124 124),(R (R Z1425 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1549,Z2824,(R u65 Z33 65)⟩,⟨Z612,Z1828,Z3385,Z612⟩,⟨Z929,Z2011,Z929,Z929⟩,⟨(R u71 Z1146 71),(R u57 (R u50 Z2493 50) 57),(R u71 Z1146 71),(R u71 Z1146 71)⟩⟩,⟨⟨Z368,Z1573,Z2849,Z368⟩,⟨(R u70 Z664 70),(R Z1874 u5 5),Z3613,(R u70 Z664 70)⟩,⟨Z987,(R u122 (R u106 Z2157 106) 122),Z987,Z987⟩,⟨(R u96 Z1204 96),(R (R Z2644 u113 113) u123 123),(R u96 Z1204 96),(R u96 Z1204 96)⟩⟩,⟨⟨(R u106 Z454 106),(R u96 Z1637 96),(R u57 Z2926 57),(R u106 Z454 106)⟩,⟨(R u71 Z723 71),(R u6 Z1924 6),Z3854,(R u71 Z723 71)⟩,⟨Z1041,Z2311,Z1041,Z1041⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z2747 u113 113) u125 125),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z527,Z1746,(R (R (R Z3311 u112 112) u124 124) u126 126),Z527⟩,⟨(R u26 Z856 26),(R u7 Z1973 7),Z4085,(R u26 Z856 26)⟩,⟨(R u70 Z1091 70),(R u48 (R u43 Z2389 43) 48),(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1468,(R (R Z2804 u114 114) u126 126),Z1468,Z1468⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1555 u32 32),Z2835,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z619,Z1832,Z3422,Z619⟩,⟨Z937,(R u48 Z2028 48),Z937,Z937⟩,⟨(R u71 Z1153 71),(R u50 Z2548 50),(R u71 Z1153 71),(R u71 Z1153 71)⟩⟩,⟨⟨(R u1 Z383 1),Z1579,Z2859,(R u1 Z383 1)⟩,⟨(R u70 Z679 70),Z1884,Z3642,(R u70 Z679 70)⟩,⟨Z999,(R u106 (R Z2165 u105 105) 106),Z999,Z999⟩,⟨(R u57 (R u26 Z1225 26) 57),Z2680,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩⟩,⟨⟨(R u43 Z481 43),(R u1 Z1649 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u43 Z481 43)⟩,⟨(R u71 Z730 71),(R u70 Z1940 70),(R (R Z4030 u62 62) u126 126),(R u71 Z730 71)⟩,⟨(R Z1051 u69 69),(R (R Z2327 u105 105) u125 125),(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1375,(R (R Z2752 u113 113) u125 125),Z1375,Z1375⟩⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R u43 Z1760 43),Z3320,(R (R Z550 u44 44) u140 140)⟩,⟨Z872,(R u7 Z1978 7),(R (R Z4111 u62 62) u126 126),Z872⟩,⟨(R u70 Z1100 70),(R u43 Z2394 43),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R (R Z1479 u89 89) u125 125),Z2808,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z1564 96),Z2839,(R u70 Z278 70)⟩,⟨(R Z628 u69 69),Z1841,Z3470,(R Z628 u69 69)⟩,⟨(R Z947 u67 67),(R (R Z2059 u72 72) u112 112),(R Z947 u67 67),(R Z947 u67 67)⟩,⟨Z1170,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z1170,Z1170⟩⟩,⟨⟨(R u65 Z405 65),(R u96 Z1622 96),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z405 65)⟩,⟨(R u7 Z694 7),Z1892,Z3665,(R u7 Z694 7)⟩,⟨Z1003,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z1003,Z1003⟩,⟨(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R Z2695 u114 114) u124 124),(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R (R u26 Z1292 26) u58 58) u154 154)⟩⟩,⟨⟨(R u43 Z493 43),(R u65 Z1679 65),Z3257,(R u43 Z493 43)⟩,⟨(R u96 Z777 96),(R u70 Z1949 70),Z4044,(R u96 Z777 96)⟩,⟨Z1057,(R u48 Z2333 48),Z1057,Z1057⟩,⟨(R u96 Z1406 96),(R u50 Z2760 50),(R u96 Z1406 96),(R u96 Z1406 96)⟩⟩,⟨⟨Z577,Z1775,Z3372,Z577⟩,⟨Z898,(R u71 Z1994 71),Z4158,Z898⟩,⟨Z1110,Z2422,Z1110,Z1110⟩,⟨(R u26 Z1487 26),Z2813,(R u26 Z1487 26),(R u26 Z1487 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1534,Z2820,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z601 u5 5),(R (R Z1798 u67 67) u107 107),Z3380,(R Z601 u5 5)⟩,⟨Z925,(R u71 Z2003 71),(R (R Z4167 u62 62) u126 126),Z925⟩,⟨(R u7 Z1129 7),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),(R u7 Z1129 7),(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 Z312 71),(R u96 Z1570 96),Z2845,(R u71 Z312 71)⟩,⟨(R u6 Z651 6),Z1850,Z3602,(R u6 Z651 6)⟩,⟨Z979,(R u57 (R u43 Z2078 43) 57),Z979,Z979⟩,⟨Z1196,(R (R (R Z2618 u52 52) u59 59) u179 179),Z1196,Z1196⟩⟩,⟨⟨(R u26 Z433 26),(R u96 Z1634 96),Z2908,(R u26 Z433 26)⟩,⟨(R u71 Z714 71),(R u6 Z1918 6),Z3817,(R u71 Z714 71)⟩,⟨Z1035,(R (R Z2302 u61 61) u173 173),Z1035,Z1035⟩,⟨(R (R Z1345 u59 59) u155 155),(R (R Z2722 u61 61) u181 181),(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u106 Z1724 106),(R Z3262 u123 123),(R (R Z522 u67 67) u107 107)⟩,⟨(R (R Z840 u89 89) u113 113),(R u7 Z1965 7),Z4073,(R (R Z840 u89 89) u113 113)⟩,⟨(R u6 Z1077 6),(R u48 (R u43 Z2383 43) 48),(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨(R (R Z1451 u61 61) u157 157),Z2783,(R (R Z1451 u61 61) u157 157),(R (R Z1451 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1550,Z2829,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z613,Z1829,Z3386,Z613⟩,⟨Z931,(R u48 Z2019 48),Z931,Z931⟩,⟨(R u71 Z1148 71),(R u57 (R u50 Z2496 50) 57),(R u71 Z1148 71),(R u71 Z1148 71)⟩⟩,⟨⟨(R u1 Z370 1),Z1575,Z2850,(R u1 Z370 1)⟩,⟨(R u70 Z667 70),Z1880,Z3632,(R u70 Z667 70)⟩,⟨Z993,(R u122 (R u106 Z2159 106) 122),Z993,Z993⟩,⟨(R u96 Z1207 96),(R Z2645 u123 123),(R u96 Z1207 96),(R u96 Z1207 96)⟩⟩,⟨⟨(R u106 Z460 106),(R u96 Z1638 96),(R u57 Z2927 57),(R u106 Z460 106)⟩,⟨(R u71 Z726 71),(R u6 Z1925 6),Z3866,(R u71 Z726 71)⟩,⟨Z1043,Z2317,Z1043,Z1043⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R Z2748 u113 113) u125 125),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z528,(R u43 Z1748 43),Z3317,Z528⟩,⟨(R u50 Z858 50),(R u7 Z1974 7),Z4086,(R u50 Z858 50)⟩,⟨(R u70 Z1093 70),(R u48 Z2390 48),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R (R Z1476 u89 89) u125 125),(R (R Z2805 u114 114) u126 126),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u96 Z1561 96),Z2836,(R u6 Z263 6)⟩,⟨Z622,Z1833,Z3425,Z622⟩,⟨Z939,Z2038,Z939,Z939⟩,⟨(R u71 Z1155 71),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R u71 Z1155 71),(R u71 Z1155 71)⟩⟩,⟨⟨(R Z391 u137 137),Z1586,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z391 u137 137)⟩,⟨Z682,Z1886,Z3645,Z682⟩,⟨Z1000,(R u43 Z2185 43),Z1000,Z1000⟩,⟨(R u57 (R u26 Z1226 26) 57),Z2683,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩⟩,⟨⟨(R u43 Z484 43),(R u1 Z1653 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u43 Z484 43)⟩,⟨(R u71 Z732 71),(R u70 Z1941 70),Z4033,(R u71 Z732 71)⟩,⟨(R Z1053 u69 69),(R (R Z2328 u105 105) u125 125),(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u60 (R u26 Z1379 26) 60),Z2753,(R u60 (R u26 Z1379 26) 60),(R u60 (R u26 Z1379 26) 60)⟩⟩,⟨⟨Z556,(R u43 Z1763 43),Z3321,Z556⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u71 Z1988 71),(R (R Z4138 u62 62) u126 126),(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R u70 Z1102 70),Z2396,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2810,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u96 Z1565 96),Z2840,(R u70 Z279 70)⟩,⟨(R u6 Z642 6),Z1846,Z3472,(R u6 Z642 6)⟩,⟨(R Z950 u67 67),(R (R Z2061 u72 72) u112 112),(R Z950 u67 67),(R Z950 u67 67)⟩,⟨(R (R Z1184 u8 8) u32 32),Z2594,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u96 Z1623 96),Z2890,(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z695 7),Z1895,Z3742,(R u7 Z695 7)⟩,⟨Z1004,(R u106 Z2264 106),Z1004,Z1004⟩,⟨(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R Z2697 u114 114) u124 124),(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R (R u26 Z1293 26) u58 58) u154 154)⟩⟩,⟨⟨(R Z495 u3 3),(R (R Z1687 u105 105) u113 113),(R (R Z3258 u123 123) u125 125),(R Z495 u3 3)⟩,⟨(R (R Z787 u72 72) u112 112),(R u70 Z1951 70),(R (R Z4046 u62 62) u126 126),(R (R Z787 u72 72) u112 112)⟩,⟨(R u6 Z1069 6),(R (R Z2354 u42 42) u62 62),(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R u96 Z1407 96),(R u50 Z2765 50),(R u96 Z1407 96),(R u96 Z1407 96)⟩⟩,⟨⟨Z578,Z1778,Z3373,Z578⟩,⟨Z905,(R u71 Z1997 71),(R (R Z4160 u62 62) u126 126),Z905⟩,⟨(R u7 Z1116 7),Z2424,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨(R (R Z1505 u32 32) u62 62),Z2814,(R (R Z1505 u32 32) u62 62),(R (R Z1505 u32 32) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1546,Z2821,(R u65 Z31 65)⟩,⟨Z609,Z1799,Z3382,Z609⟩,⟨Z926,(R u71 Z2004 71),Z926,Z926⟩,⟨(R u7 Z1130 7),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),(R u7 Z1130 7),(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 Z313 71),Z1571,Z2846,(R u71 Z313 71)⟩,⟨(R u6 Z653 6),Z1851,Z3603,(R u6 Z653 6)⟩,⟨Z981,(R u57 (R u43 Z2080 43) 57),Z981,Z981⟩,⟨(R u96 Z1198 96),(R (R Z2641 u113 113) u123 123),(R u96 Z1198 96),(R u96 Z1198 96)⟩⟩,⟨⟨Z448,(R u96 Z1635 96),Z2909,Z448⟩,⟨(R u71 Z720 71),(R u6 Z1920 6),Z3823,(R u71 Z720 71)⟩,⟨Z1037,Z2304,Z1037,Z1037⟩,⟨(R (R Z1346 u59 59) u155 155),Z2729,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R u106 Z1730 106),(R (R Z3263 u123 123) u125 125),(R (R Z525 u67 67) u107 107)⟩,⟨Z845,(R u7 Z1967 7),(R (R Z4075 u62 62) u126 126),Z845⟩,⟨(R u70 Z1086 70),(R u48 Z2385 48),(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1457,(R (R Z2800 u114 114) u126 126),Z1457,Z1457⟩⟩⟩,⟨⟨⟨Z161,Z1552,Z2833,Z161⟩,⟨Z616,Z1830,Z3388,Z616⟩,⟨Z933,(R u48 Z2022 48),Z933,Z933⟩,⟨(R u71 Z1150 71),(R u57 (R u50 Z2497 50) 57),(R u71 Z1150 71),(R u71 Z1150 71)⟩⟩,⟨⟨(R u1 Z377 1),Z1576,Z2855,(R u1 Z377 1)⟩,⟨(R u70 Z668 70),Z1881,Z3635,(R u70 Z668 70)⟩,⟨Z995,(R u122 (R u106 Z2160 106) 122),Z995,Z995⟩,⟨(R u57 (R u26 Z1220 26) 57),(R (R Z2646 u113 113) u123 123),(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R u1 Z1644 1),(R u57 Z2928 57),(R (R Z468 u66 66) u90 90)⟩,⟨(R u71 Z727 71),(R u70 Z1935 70),Z3868,(R u71 Z727 71)⟩,⟨Z1045,(R (R Z2323 u105 105) u125 125),Z1045,Z1045⟩,⟨(R Z1373 u123 123),(R Z2750 u125 125),(R Z1373 u123 123),(R Z1373 u123 123)⟩⟩,⟨⟨Z532,(R u43 Z1751 43),Z3318,Z532⟩,⟨(R u50 (R u26 Z860 26) 50),(R u7 Z1976 7),(R (R Z4088 u62 62) u126 126),(R u50 (R u26 Z860 26) 50)⟩,⟨(R u70 Z1095 70),(R u48 Z2392 48),(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨(R (R Z1477 u89 89) u125 125),Z2806,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u96 Z1562 96),Z2837,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z625,Z1837,Z3443,Z625⟩,⟨Z942,Z2043,Z942,Z942⟩,⟨(R u71 Z1156 71),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R u71 Z1156 71),(R u71 Z1156 71)⟩⟩,⟨⟨(R u65 Z396 65),(R u96 Z1617 96),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z396 65)⟩,⟨Z686,Z1889,Z3661,Z686⟩,⟨Z1001,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z1001,Z1001⟩,⟨(R u57 Z1229 57),Z2692,(R u57 Z1229 57),(R u57 Z1229 57)⟩⟩,⟨⟨(R u43 Z487 43),(R u65 Z1670 65),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u43 Z487 43)⟩,⟨(R (R Z760 u8 8) u32 32),(R u70 Z1944 70),Z4034,(R (R Z760 u8 8) u32 32)⟩,⟨(R Z1055 u69 69),Z2329,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨(R u60 (R u26 Z1390 26) 60),(R u50 Z2754 50),(R u60 (R u26 Z1390 26) 60),(R u60 (R u26 Z1390 26) 60)⟩⟩,⟨⟨Z574,(R Z1769 u3 3),Z3327,Z574⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u71 Z1991 71),Z4153,(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u70 Z1103 70),(R u43 Z2399 43),(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1481,Z2811,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u96 Z1566 96),Z2841,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z644 6),Z1847,Z3545,(R u6 Z644 6)⟩,⟨Z951,(R (R Z2062 u72 72) u112 112),Z951,Z951⟩,⟨(R (R Z1189 u8 8) u32 32),Z2606,(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩⟩,⟨⟨Z421,(R u96 Z1626 96),Z2902,Z421⟩,⟨(R u7 Z700 7),(R Z1901 u69 69),Z3746,(R u7 Z700 7)⟩,⟨Z1022,(R (R (R Z2274 u107 107) u112 112) u124 124),Z1022,Z1022⟩,⟨(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R Z2699 u114 114) u124 124),(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R (R u26 Z1295 26) u58 58) u154 154)⟩⟩,⟨⟨Z503,Z1693,(R (R Z3259 u123 123) u125 125),Z503⟩,⟨(R u65 Z821 65),Z1952,Z4063,(R u65 Z821 65)⟩,⟨(R u6 Z1071 6),(R u106 Z2360 106),(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1409,(R u50 Z2766 50),Z1409,Z1409⟩⟩,⟨⟨Z579,Z1784,Z3375,Z579⟩,⟨Z907,(R u71 Z1999 71),Z4161,Z907⟩,⟨(R u7 Z1118 7),(R (R Z2430 u107 107) u112 112),(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨(R u96 Z1509 96),Z2815,(R u96 Z1509 96),(R u96 Z1509 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1547,Z2823,(R u65 Z32 65)⟩,⟨Z610,(R (R (R Z1824 u44 44) u52 52) u164 164),Z3384,Z610⟩,⟨Z928,Z2005,Z928,Z928⟩,⟨(R u71 Z1139 71),(R u57 (R u50 Z2490 50) 57),(R u71 Z1139 71),(R u71 Z1139 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1572,Z2847,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z661 70),Z1852,Z3610,(R u70 Z661 70)⟩,⟨Z986,(R u122 (R u106 Z2155 106) 122),Z986,Z986⟩,⟨(R u96 Z1200 96),(R (R Z2642 u113 113) u123 123),(R u96 Z1200 96),(R u96 Z1200 96)⟩⟩,⟨⟨(R u106 Z451 106),(R u96 Z1636 96),Z2910,(R u106 Z451 106)⟩,⟨(R u71 Z721 71),(R u6 Z1923 6),Z3824,(R u71 Z721 71)⟩,⟨Z1039,Z2306,Z1039,Z1039⟩,⟨(R (R Z1370 u89 89) u123 123),Z2742,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R (R Z1742 u66 66) u114 114),(R u96 Z3299 96),(R (R Z526 u67 67) u107 107)⟩,⟨(R u50 (R u26 Z854 26) 50),(R u7 Z1968 7),Z4084,(R u50 (R u26 Z854 26) 50)⟩,⟨(R u70 Z1089 70),(R u48 (R u43 Z2388 43) 48),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1462,(R (R Z2801 u114 114) u126 126),Z1462,Z1462⟩⟩⟩,⟨⟨⟨Z187,Z1553,Z2834,Z187⟩,⟨Z618,Z1831,Z3390,Z618⟩,⟨Z935,(R u48 Z2025 48),Z935,Z935⟩,⟨(R u71 Z1152 71),(R u57 Z2499 57),(R u71 Z1152 71),(R u71 Z1152 71)⟩⟩,⟨⟨(R u1 Z379 1),Z1578,Z2857,(R u1 Z379 1)⟩,⟨(R u70 Z673 70),Z1883,Z3641,(R u70 Z673 70)⟩,⟨Z998,(R u122 (R u106 Z2163 106) 122),Z998,Z998⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2679,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩⟩,⟨⟨Z474,(R u1 Z1647 1),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z474⟩,⟨(R u71 Z729 71),(R u70 Z1938 70),Z4017,(R u71 Z729 71)⟩,⟨Z1048,(R (R Z2325 u105 105) u125 125),Z1048,Z1048⟩,⟨(R (R Z1374 u89 89) u123 123),(R (R Z2751 u113 113) u125 125),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z538,(R u43 Z1754 43),Z3319,Z538⟩,⟨(R u50 (R u26 Z863 26) 50),(R u7 Z1977 7),Z4108,(R u50 (R u26 Z863 26) 50)⟩,⟨(R u70 Z1099 70),(R u43 Z2393 43),(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R Z1478 u125 125),Z2807,(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z1563 96),Z2838,(R u70 Z277 70)⟩,⟨(R Z627 u69 69),Z1839,Z3469,(R Z627 u69 69)⟩,⟨(R Z945 u67 67),Z2049,(R Z945 u67 67),(R Z945 u67 67)⟩,⟨Z1158,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z1158,Z1158⟩⟩,⟨⟨(R u65 Z399 65),(R u96 Z1620 96),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z399 65)⟩,⟨(R u7 Z691 7),Z1890,Z3663,(R u7 Z691 7)⟩,⟨Z1002,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z1002,Z1002⟩,⟨(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R Z2694 u114 114) u124 124),(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R (R u26 Z1291 26) u58 58) u154 154)⟩⟩,⟨⟨(R u43 Z490 43),(R u65 Z1673 65),Z3245,(R u43 Z490 43)⟩,⟨(R u96 Z771 96),(R u70 Z1947 70),Z4043,(R u96 Z771 96)⟩,⟨(R Z1056 u69 69),(R u48 Z2331 48),(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨(R u60 (R u26 Z1391 26) 60),(R u50 Z2759 50),(R u60 (R u26 Z1391 26) 60),(R u60 (R u26 Z1391 26) 60)⟩⟩,⟨⟨Z576,Z1773,Z3328,Z576⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u71 Z1993 71),(R (R Z4156 u62 62) u126 126),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨Z1105,(R u43 Z2401 43),Z1105,Z1105⟩,⟨(R u26 Z1486 26),Z2812,(R u26 Z1486 26),(R u26 Z1486 26)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u96 Z1567 96),Z2843,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z648 6),Z1848,Z3546,(R u6 Z648 6)⟩,⟨(R (R Z973 u52 52) u148 148),(R (R Z2063 u72 72) u112 112),(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,⟨Z1190,(R (R (R Z2615 u52 52) u59 59) u179 179),Z1190,Z1190⟩⟩,⟨⟨(R u26 Z424 26),(R u96 Z1629 96),Z2903,(R u26 Z424 26)⟩,⟨(R u7 Z703 7),Z1905,Z3749,(R u7 Z703 7)⟩,⟨Z1032,Z2276,Z1032,Z1032⟩,⟨Z1322,Z2703,Z1322,Z1322⟩⟩,⟨⟨Z506,(R (R Z1715 u2 2) u42 42),(R (R Z3260 u123 123) u125 125),Z506⟩,⟨(R u65 Z824 65),Z1958,Z4071,(R u65 Z824 65)⟩,⟨(R u6 Z1073 6),(R u106 Z2362 106),(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨(R u96 Z1418 96),(R Z2777 u62 62),(R u96 Z1418 96),(R u96 Z1418 96)⟩⟩,⟨⟨Z580,(R (R Z1794 u67 67) u107 107),Z3376,Z580⟩,⟨Z913,(R u71 Z2000 71),(R (R Z4163 u62 62) u126 126),Z913⟩,⟨(R u7 Z1124 7),(R (R Z2433 u107 107) u112 112),(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨(R u96 Z1510 96),Z2817,(R u96 Z1510 96),(R u96 Z1510 96)⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p2284685 ok2284685)
