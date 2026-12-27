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
private def s2438413 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12214255633) (lf 286725) (lf 286725)) (lf 102816082649251) (lf 129206509478091) (lf 1657386792662171696)) (node (node (lf 1543675923) (lf 16913170556) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 1080978823360086160) (lf 3293443)) (node (lf 120407194820755) (lf 1548349) (lf 140202699612319) (lf 3178809)) (node (lf 3020234789) (lf 1153024871049330848) (lf 130857655943338) (lf 3457393))) (node (node (node (lf 172037) (lf 11275075624) (lf 172037) (lf 172037)) (lf 7315234853) (lf 7315628109) (lf 679987)) (node (node (lf 86321931657363) (lf 16644882534) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 188022797156374) (lf 3211535)) (node (lf 10537361557) (lf 12685058221) (lf 6913024067) (lf 3375433)) (node (lf 56628540203047) (lf 11953832472922519257092) (lf 132507057873069) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 14228570166) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 7449747535) (lf 208915598770236)) (node (lf 84022336846697872777953286) (lf 31339772813337) (lf 122060556427466) (lf 3178785)) (node (lf 4228112407) (lf 12819325087) (lf 130857454854342) (lf 3391835)) (node (lf 8486322024707295297670) (lf 98531217785703672605851654) (lf 69826572574767) (lf 1736709))) (node (node (node (lf 9961593105864873607174) (lf 139650460008506) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 8781650092566125297862) (lf 1153061708313116862)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 139103053766861) (lf 3178801)) (node (lf 10805829785) (lf 17248542909) (lf 1117024664621465768) (lf 3506533)) (node (lf 8560118009301034123428) (lf 128107132035269) (lf 140203907735727) (lf 13422878792)))) (node (node (node (node (lf 9518817198302440767492) (lf 14630469649) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 837765199746654370) (lf 120410416439491) (lf 141303419363561)) (node (node (lf 5570224147) (lf 128657491050586) (lf 5570224147) (lf 5570224147)) (lf 33538930286643) (lf 679955) (lf 3449251)) (node (lf 981871590655615122) (lf 68723570860061) (lf 53332690051105) (lf 3440955)) (node (lf 99517145063587) (lf 5570601027) (lf 8389501035) (lf 3424627))) (node (node (node (lf 1220741) (lf 16644374568) (lf 1220741) (lf 1220741)) (lf 15906218155) (lf 15906480331) (lf 2039989)) (node (node (lf 99516339658901) (lf 16644915306) (lf 99516339658901) (lf 99516339658901)) (lf 11437260579666835947558) (lf 119311240331416) (lf 3178773)) (node (lf 14832378013) (lf 1564735) (lf 195719646969892) (lf 3162443)) (node (lf 96218610196643) (lf 117111747322053) (lf 139104396091565) (lf 3408255))) (node (node (node (lf 6198790635083801870468) (lf 131953610063926) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468967) (lf 7449731143) (lf 2089087)) (node (lf 711652314142883974) (lf 136901614297269) (lf 122060489179290) (lf 3424547)) (node (lf 10805829783) (lf 17114325175) (lf 130857387475110) (lf 3277149)) (node (lf 10920724719606218145828) (lf 127007486173379) (lf 69826438324271) (lf 15704342533))) (node (node (node (lf 1433759) (lf 126457259802696) (lf 1433759) (lf 1433759)) (lf 97318524526761) (lf 62128917192783) (lf 141304358969585)) (node (lf 7969822190145161560200) (lf 34638576050203) (lf 6510338139) (lf 3375413)) (node (lf 2617548835) (lf 17248542897) (lf 1925227) (lf 3424615)) (node (lf 1400875) (lf 7969930299079227113608) (lf 140203773485263) (lf 786439)))) (node (node (node (node (lf 1204359) (lf 2031761) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 981897982156300482) (lf 9445818464107210014928)) (node (node (lf 10403094675) (lf 15435874400) (lf 10403094675) (lf 10403094675)) (lf 33538930286629) (lf 14564368581) (lf 3178761)) (node (lf 6241361947) (lf 12685107381) (lf 12986944728738600452128) (lf 3350935)) (node (lf 810742502000967812) (lf 13356277955) (lf 8389533805) (lf 3449251))) (node (node (node (lf 188423) (lf 119858847760436) (lf 188423) (lf 188423)) (lf 12684992677) (lf 14832738501) (lf 138555109834932)) (node (node (lf 7822230220957683957892) (lf 138554572243056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015642742935) (lf 12765570287955625001034) (lf 3162391)) (node (lf 1302559) (lf 69823216705583) (lf 1612349146651181126) (lf 3342667)) (node (lf 127005338443943) (lf 954875284611965060) (lf 1957999) (lf 3539327))) (node (node (node (lf 9887797121271134814212) (lf 109963645616186) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 14966989007) (lf 210015244501054)) (node (lf 1253401) (lf 101717107875993) (lf 68725718605901) (lf 3375401)) (node (lf 12819095707) (lf 105015911309471) (lf 136904835915977) (lf 3440993)) (node (lf 128104447402149) (lf 1646665) (lf 132507192090855) (lf 2031749))) (node (node (node (lf 270353) (lf 138551887888456) (lf 270353) (lf 270353)) (lf 132503030849705) (lf 62128917192777) (lf 17249050865)) (node (lf 10404224882845128286226) (lf 105016045559963) (lf 8523620447) (lf 3506485)) (node (lf 11208532131) (lf 17248526513) (lf 13355938164705535475754) (lf 3441003)) (node (lf 10994520702001000833058) (lf 8560262142083443753096) (lf 9372026984762366017742) (lf 15704580202)))) (node (node (node (node (lf 1597587) (lf 138548666662936) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 5436448837) (lf 9445818464106941382832)) (node (node (lf 29138736029715) (lf 16912449632) (lf 29138736029715) (lf 29138736029715)) (lf 11363464594523139899412) (lf 990910679573102740) (lf 3260685)) (node (lf 4093878293) (lf 103916399665325) (lf 876643) (lf 3227973)) (node (lf 56628003282983) (lf 1613893) (lf 8389501005) (lf 3391869))) (node (node (node (lf 1237127) (lf 131953475846196) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 1695823) (lf 141303956185273)) (node (node (lf 30238650343447) (lf 139654889193596) (lf 30238650343447) (lf 30238650343447)) (lf 855785096552431766) (lf 122610379350219) (lf 3424537)) (node (lf 6375612447) (lf 11732412989545260630046) (lf 13208364209366475784230) (lf 3408215)) (node (lf 127005875364007) (lf 56630151028807) (lf 69826572574823) (lf 12080685108))) (node (node (node (lf 918828892453732484) (lf 128655343566906) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 16040714443) (lf 140203773386943)) (node (lf 88520954929301) (lf 101716973658265) (lf 12839366271999406604316) (lf 3162411)) (node (lf 14966841503) (lf 140200551833775) (lf 136905372803241) (lf 3375461)) (node (lf 128104984289445) (lf 128106595147973) (lf 140203907735783) (lf 11275395112))) (node (node (node (lf 1319057) (lf 15436775526) (lf 1319057) (lf 1319057)) (lf 16174686381) (lf 132505178595529) (lf 3187075)) (node (lf 102814874558611) (lf 104466222637210) (lf 8523604059) (lf 3424567)) (node (lf 1351717) (lf 1153025970829459632) (lf 130857723322570) (lf 3309935)) (node (lf 129204361732267) (lf 58829979607107) (lf 9372026984762097385646) (lf 16912449543))))) (node (node (node (node (node (lf 155655) (lf 12215001142) (lf 155655) (lf 155655)) (lf 129204361715875) (lf 120410282221763) (lf 13577312605488510795824)) (node (node (lf 1812111379) (lf 17047388286) (lf 1812111379) (lf 1812111379)) (lf 3557187619) (lf 1080978823225868432) (lf 3318163)) (node (lf 120409073901723) (lf 33539064504365) (lf 122610177917086) (lf 3211577)) (node (lf 3557105701) (lf 1597507) (lf 1941613) (lf 3482023))) (node (node (node (lf 303109) (lf 126455112319016) (lf 303109) (lf 303109)) (lf 11879686315) (lf 14027432139) (lf 203416228479026)) (node (node (lf 99516071190675) (lf 138553901154406) (lf 99516071190675) (lf 99516071190675)) (lf 34638441930775) (lf 1540282755110715414) (lf 3244303)) (node (lf 12684861595) (lf 12685058205) (lf 7315677221) (lf 3408201)) (node (lf 88858040197222780681601030) (lf 112713432342723) (lf 139104127639757) (lf 3539325))) (node (node (node (lf 79790579942186610048679940) (lf 119858981978166) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3154468903) (lf 5302214727) (lf 208915598639164)) (node (lf 87421443301523) (lf 31339638497305) (lf 122060556427418) (lf 3211553)) (node (lf 6375596055) (lf 17114325179) (lf 130857454854310) (lf 3440987)) (node (lf 1384489) (lf 113812943986883) (lf 69826438324327) (lf 1736837))) (node (node (node (lf 1302663) (lf 14228717640) (lf 1302663) (lf 1302663)) (lf 11215841098488869093392) (lf 1712209) (lf 140203706269886)) (node (lf 7969822190145161576596) (lf 9150418326558640242840) (lf 139103053766813) (lf 3211569)) (node (lf 10805813401) (lf 12819308721) (lf 1080992019110232232) (lf 3539301)) (node (lf 8560118005452542083208) (lf 128107668906181) (lf 140203773485287) (lf 1736711)))) (node (node (node (node (lf 1204357) (lf 15435874321) (lf 1204357) (lf 1204357)) (lf 1053937981860438178) (lf 129206509461699) (lf 141303419347177)) (node (node (lf 3422773267) (lf 131956025983066) (lf 3422773267) (lf 3422773267)) (lf 31339638579237) (lf 6107586627) (lf 3482023)) (node (lf 1286173) (lf 68723570810925) (lf 53332555735073) (lf 3522875)) (node (lf 99517413531813) (lf 6644342851) (lf 7315742765) (lf 3473779))) (node (node (node (lf 1351813) (lf 138549740404776) (lf 1351813) (lf 1351813)) (lf 11879686309) (lf 14027432133) (lf 2072789)) (node (node (lf 117108525703317) (lf 138554169589866) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579666835947542) (lf 136354006106264) (lf 3195157)) (node (lf 14832345237) (lf 34638576148527) (lf 1603340847549022244) (lf 3195211)) (node (lf 100616656707747) (lf 918844288368394372) (lf 1135039063399416012) (lf 3441023))) (node (node (node (lf 7379454313395251101828) (lf 16644489270) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449600047) (lf 7449862223) (lf 69826438225983)) (node (lf 819738705199775878) (lf 12416639145) (lf 1810525) (lf 3162407)) (node (lf 12819112095) (lf 17114325167) (lf 136905372803303) (lf 3318163)) (node (lf 10920724715757726105608) (lf 927851487757353094) (lf 69826438291535) (lf 15704563818))) (node (node (node (lf 1695903) (lf 128656283091016) (lf 1695903) (lf 1695903)) (lf 11879702701) (lf 53331750395977) (lf 17249067257)) (node (lf 1269787) (lf 11584834534455804051498) (lf 69825498701915) (lf 3391797)) (node (lf 2885984291) (lf 17248542881) (lf 61030211084331) (lf 3457383)) (node (lf 58827026554915) (lf 8560226109437932765320) (lf 140203773485231) (lf 15435874311)))) (node (node (node (node (lf 1335431) (lf 16912449553) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 1053955576194228418) (lf 9445818464107210014896)) (node (node (lf 10403111059) (lf 15704342624) (lf 10403111059) (lf 10403111059)) (lf 11363464596172608782372) (lf 14564368533) (lf 3178765)) (node (lf 2214830101) (lf 12685107373) (lf 1585320401457250336) (lf 3547567)) (node (lf 810742502202318980) (lf 13624713411) (lf 7584194637) (lf 3187075))) (node (node (node (lf 319495) (lf 12080382004) (lf 319495) (lf 319495)) (lf 15906218149) (lf 15906480325) (lf 17249018089)) (node (node (lf 7822230220957885309060) (lf 139654083887216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 104465954168998) (lf 12765570287955625000986) (lf 3211543)) (node (lf 2214846491) (lf 69823216705567) (lf 1612349146651181094) (lf 3178833)) (node (lf 127005875314855) (lf 1630279) (lf 62129856929895) (lf 1105925))) (node (node (node (lf 1417373) (lf 14228602938) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 16040730831) (lf 1720444884026638398)) (node (lf 31337759301653) (lf 136901614297257) (lf 68725718605853) (lf 3408169)) (node (lf 14966579355) (lf 140200551866551) (lf 136904835915945) (lf 3473761)) (node (lf 128104984289447) (lf 44535120453701) (lf 140203907735787) (lf 16912523388))) (node (node (node (lf 401425) (lf 139651399532616) (lf 401425) (lf 401425)) (lf 16174686383) (lf 101553310987325458780586000) (lf 17249018097)) (node (lf 10404368998033204142098) (lf 103916399583387) (lf 6510338079) (lf 3522869)) (node (lf 11476967587) (lf 17248526497) (lf 13355929156955920744490) (lf 3457387)) (node (lf 10994736874783114616866) (lf 1663051) (lf 9372026984762366017710) (lf 16107233392)))) (node (node (node (node (lf 1597603) (lf 139648178307096) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 6241787981) (lf 9445818463007429755056)) (node (node (lf 29139004465171) (lf 17046683744) (lf 29139004465171) (lf 29139004465171)) (lf 12685090997) (lf 6376022087) (lf 3293453)) (node (lf 6241361941) (lf 103916399665309) (lf 811075) (lf 3293509)) (node (lf 56628540153895) (lf 4899512387) (lf 8389500973) (lf 3416479))) (node (node (node (lf 1368199) (lf 16644472884) (lf 1368199) (lf 1368199)) (lf 3288719403) (lf 5436465227) (lf 1153058409375531192)) (node (lf 3691192343) (lf 104465886920854) (lf 122610379350171) (lf 3490073)) (node (lf 2080595991) (lf 11732696719070832476190) (lf 131407277777063) (lf 3424599)) (node (lf 6715398561535624495238) (lf 6912811079) (lf 62129856897103) (lf 12214902838))) (node (node (node (lf 253959) (lf 131953878499386) (lf 253959) (lf 253959)) (lf 16040452263) (lf 14966972615) (lf 140754603065566)) (node (lf 119307817394327) (lf 12416524441) (lf 121510733455565) (lf 3195179)) (node (lf 1318945) (lf 140200551833759) (lf 132506789159081) (lf 3391845)) (node (lf 128105521160357) (lf 119311039013063) (lf 132507192058063) (lf 12080701492))) (node (node (node (lf 1450129) (lf 15705210986) (lf 1450129) (lf 1450129)) (lf 16174686377) (lf 132505178579145) (lf 3195139)) (node (lf 120407060603027) (lf 855787295844155546) (lf 8523604047) (lf 3473719)) (node (lf 29139809902627) (lf 1153025970829459616) (lf 130857723322538) (lf 3375473)) (node (lf 102815948431523) (lf 12175256455500821782594) (lf 1974385) (lf 16912539772))))) (node (node (node (node (node (lf 286727) (lf 1736721) (lf 286727) (lf 286727)) (lf 129205167055019) (lf 129206375243971) (lf 1657386792661942320)) (node (node (lf 5570207763) (lf 14630518874) (lf 5570207763) (lf 5570207763)) (lf 3959873587) (lf 745555) (lf 3326211)) (node (lf 120409073868947) (lf 68723570860085) (lf 139652943691934) (lf 3359035)) (node (lf 3557138469) (lf 4765294659) (lf 7584194667) (lf 3359091))) (node (node (node (lf 565253) (lf 128654135607336) (lf 565253) (lf 565253)) (lf 11611234469) (lf 13758980293) (lf 2072825)) (node (node (lf 117108257235091) (lf 139653412798566) (lf 117108257235091) (lf 117108257235091)) (lf 31339772698647) (lf 119311307448473) (lf 3260687)) (node (lf 14832345243) (lf 16980091037) (lf 195720318304324) (lf 3424585)) (node (lf 88859811084653856798556166) (lf 117111478853827) (lf 139104127639725) (lf 3359103))) (node (node (node (lf 79791760605864921497911300) (lf 12214599734) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243499) (lf 7449731147) (lf 1711436585126035516)) (node (lf 100615582834835) (lf 1405154423445192728) (lf 999920078253801626) (lf 3277089)) (node (lf 6375858207) (lf 12819292335) (lf 127558852591782) (lf 3490139)) (node (lf 26940786663461) (lf 127007083520195) (lf 61030076833871) (lf 15435874309))) (node (node (node (lf 1433735) (lf 119860189937736) (lf 1433735) (lf 1433735)) (lf 11216124826914795126800) (lf 53331750412361) (lf 141304359002353)) (node (lf 7969822186296669536392) (lf 1531963) (lf 1135028616360984732) (lf 3244337)) (node (lf 725166411895472272) (lf 17248542905) (lf 1117020816129196200) (lf 3359079)) (node (lf 8560118009301034123400) (lf 128106595131529) (lf 131407411994831) (lf 1736839)))) (node (node (node (node (lf 1335429) (lf 15704342545) (lf 1335429) (lf 1335429)) (lf 1053944579064430763) (lf 129207314800843) (lf 141303419347121)) (node (node (lf 5570256915) (lf 16644784218) (lf 5570256915) (lf 5570256915)) (lf 33538661834789) (lf 6107586579) (lf 3547567)) (node (lf 2214830107) (lf 68723570810909) (lf 1585320401457348688) (lf 3178813)) (node (lf 774711505958748292) (lf 5570617411) (lf 68726792478797) (lf 3506547))) (node (node (node (lf 1613957) (lf 139649252048936) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 14832771277) (lf 2072757)) (node (node (lf 117110136316053) (lf 139653681234026) (lf 117110136316053) (lf 117110136316053)) (lf 11437233557518980268054) (lf 1794139) (lf 3227925)) (node (lf 14832607389) (lf 34638576148511) (lf 195720318058532) (lf 3244363)) (node (lf 127004935774371) (lf 954873085387358340) (lf 1135039063399415980) (lf 3473791))) (node (node (node (lf 368669) (lf 138550679928886) (lf 368669) (lf 368669)) (lf 11879702699) (lf 14027448523) (lf 210015244632158)) (node (lf 819742003801809030) (lf 12416639129) (lf 68725987057755) (lf 3211559)) (node (lf 14966595743) (lf 17114325151) (lf 132506789404873) (lf 3375457)) (node (lf 97318121824421) (lf 1035937878814244998) (lf 69826438291503) (lf 16107217008))) (node (node (node (lf 1695919) (lf 131954818023496) (lf 1695919) (lf 1695919)) (lf 132503030849709) (lf 62127843418185) (lf 17249067249)) (node (lf 50029859676187) (lf 11584834534455804051482) (lf 53332690034719) (lf 3424565)) (node (lf 2886000675) (lf 12685090977) (lf 59930565173323) (lf 3359083)) (node (lf 58827831894059) (lf 8560262138234951729288) (lf 140203773452495) (lf 15436144742)))) (node (node (node (node (lf 1597575) (lf 14228324376) (lf 1597575) (lf 1597575)) (lf 3288703019) (lf 1679437) (lf 8892402629997261095088)) (node (node (lf 84672462880915) (lf 16107044960) (lf 84672462880915) (lf 84672462880915)) (lf 11363464596172608782356) (lf 14832804037) (lf 3195149)) (node (lf 4093911069) (lf 12685107357) (lf 1585320401323032608) (lf 3178821)) (node (lf 1368103) (lf 13624729795) (lf 68727060930637) (lf 3219847))) (node (node (node (lf 581639) (lf 126455917625396) (lf 581639) (lf 581639)) (lf 15906349229) (lf 15906611405) (lf 17249018073)) (node (node (lf 1237015) (lf 16913465468) (lf 1237015) (lf 1237015)) (lf 104465954168982) (lf 12765570287955624935450) (lf 3227927)) (node (lf 2214846487) (lf 69823216672815) (lf 1612345298024710182) (lf 3211601)) (node (lf 127005338427555) (lf 4899528771) (lf 69826572574827) (lf 1089553))) (node (node (node (lf 1679517) (lf 12483035194) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 13893198023) (lf 141304358887647)) (node (lf 18143619768329) (lf 12416622761) (lf 68725987057741) (lf 3457321)) (node (lf 12819095703) (lf 140200551866543) (lf 128108608430249) (lf 3490145)) (node (lf 128105521160359) (lf 12101424440460528091144) (lf 132507192090831) (lf 17046741118))) (node (node (node (lf 663569) (lf 14631469146) (lf 663569) (lf 663569)) (lf 11879686313) (lf 101553901283135817486237712) (lf 1157564759124410608)) (node (lf 102815008792731) (lf 105015911211163) (lf 69825498701903) (lf 3359031)) (node (lf 11476983971) (lf 17248428193) (lf 131407546245323) (lf 3211631)) (node (lf 10994736881380318609451) (lf 58829979623499) (lf 8855513644349823500462) (lf 2031623)))) (node (node (node (node (lf 873787397950718084) (lf 102265856147496) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 6241755205) (lf 811091)) (node (node (lf 29139004497941) (lf 128658296356966) (lf 29139004497941) (lf 29139004497941)) (lf 12148056213) (lf 188022797254726) (lf 3326221)) (node (lf 6241624093) (lf 139100906021037) (lf 811043) (lf 3342661)) (node (lf 30239724199971) (lf 5167947843) (lf 139104396091627) (lf 3441021))) (node (node (node (lf 1630343) (lf 138550545711156) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 5436465223) (lf 2072701)) (node (lf 3691175955) (lf 1515577) (lf 121510733373595) (lf 3162395)) (node (lf 4228112411) (lf 12819325111) (lf 128108608413863) (lf 3490135)) (node (lf 8486285992611741450374) (lf 6912794691) (lf 62129856897071) (lf 12483338298))) (node (node (node (lf 385055) (lf 16644522042) (lf 385055) (lf 385055)) (lf 16040583343) (lf 16040714439) (lf 140754603065534)) (node (lf 119307817394313) (lf 16711622825) (lf 139103053766869) (lf 3309867)) (node (lf 53328528793625) (lf 9371806279240076607646) (lf 136904835670185) (lf 3424613)) (node (lf 128104447385737) (lf 128107668906183) (lf 132507192058031) (lf 12214919222))) (node (node (node (lf 1712273) (lf 16107864176) (lf 1712273) (lf 1712273)) (lf 8855234388183685070992) (lf 941365585509941392) (lf 3219847)) (node (lf 120409073885339) (lf 103366643761306) (lf 8523603999) (lf 3506487)) (node (lf 3557072931) (lf 1153025970829394080) (lf 1071986469458493610) (lf 3408241)) (node (lf 129204227498147) (lf 12175328513094859710530) (lf 62129856946257) (lf 17046757502))))) (node (node (node (node (node (lf 286739) (lf 1736849) (lf 286739) (lf 286739)) (lf 129205167022243) (lf 129207314784459) (lf 1657386792527724592)) (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 680003) (lf 3416479)) (node (lf 837756402579759250) (lf 68723570860077) (lf 53332690051153) (lf 3391803)) (node (lf 95119098552483) (lf 5033730115) (lf 68727060930667) (lf 3391859))) (node (node (node (lf 1122437) (lf 131952670539816) (lf 1122437) (lf 1122437)) (lf 12684992683) (lf 14832738507) (lf 2040021)) (node (node (lf 117108525670547) (lf 131957099724906) (lf 117108525670547) (lf 117108525670547)) (lf 34638307680295) (lf 136903761928345) (lf 3293455)) (node (lf 12684894365) (lf 9298010295745849426076) (lf 195720318304292) (lf 3457353)) (node (lf 88859811120685952352403462) (lf 117111747289283) (lf 139104396091597) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 128655075131446) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 6375989319) (lf 1153060608667254972)) (node (lf 100615985504407) (lf 12416639157) (lf 120960977551514) (lf 3391779)) (node (lf 10805829787) (lf 12819292319) (lf 1071984270166769830) (lf 3178845)) (node (lf 89462576903014139050622984) (lf 127007486189767) (lf 69826438324303) (lf 15436128358))) (node (node (node (lf 1695879) (lf 13422559304) (lf 1695879) (lf 1695879)) (lf 11216124826914660876304) (lf 62127843434569) (lf 17249067261)) (node (lf 7969822190145161576584) (lf 34638710399019) (lf 1826911) (lf 3309873)) (node (lf 1335331) (lf 12819243169) (lf 1117024664621220008) (lf 3408231)) (node (lf 8560118009301034107016) (lf 8560262142083443769540) (lf 131407411994799) (lf 14630469639)))) (node (node (node (node (lf 1597573) (lf 2031633) (lf 1597573) (lf 1597573)) (lf 1053944578930204834) (lf 129207314768067) (lf 141303419314353)) (node (node (lf 10134659219) (lf 139652607492186) (lf 10134659219) (lf 10134659219)) (lf 33538661834773) (lf 14832836821) (lf 3383707)) (node (lf 1946378261) (lf 11658900734477227884572) (lf 1585320401457348640) (lf 3277119)) (node (lf 810740302977712260) (lf 6644359235) (lf 68726792478765) (lf 3252619))) (node (node (node (lf 73735) (lf 14228553780) (lf 73735) (lf 73735)) (lf 15906250925) (lf 15906513101) (lf 1745077)) (node (node (lf 6641530511650192507012) (lf 16644964464) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437260579116744491030) (lf 51133398278171) (lf 3277077)) (node (lf 8117414157133615939732) (lf 69823216705591) (lf 1892455) (lf 3293515)) (node (lf 100617059377319) (lf 954875284410613892) (lf 1135039063399170220) (lf 3506559))) (node (node (node (lf 630813) (lf 139650191573046) (lf 630813) (lf 630813)) (lf 11879702695) (lf 14027448519) (lf 210015244632126)) (node (lf 819742003734659206) (lf 16711622839) (lf 53332555816989) (lf 3227943)) (node (lf 10671579287) (lf 105015911309487) (lf 132506789404841) (lf 3408225)) (node (lf 101716168335525) (lf 1035941177349128326) (lf 110620845065368920025317422) (lf 2031621))) (node (node (node (lf 927837191354318982) (lf 16644636744) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702697) (lf 62128917192781) (lf 17249050873)) (node (lf 50031738724379) (lf 11584825526706189451290) (lf 6510338127) (lf 3473717)) (node (lf 87650737709102135901454371) (lf 17248526521) (lf 13355938164705535475786) (lf 3391851)) (node (lf 58827831861283) (lf 8560262142083443769480) (lf 140203773452463) (lf 15704342535)))) (node (node (node (node (lf 1335443) (lf 16644243480) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 5167996997) (lf 9445818464107209818288)) (node (node (lf 1220629) (lf 2031712) (lf 1220629) (lf 1220629)) (lf 11363446580124630417428) (lf 14295802005) (lf 3244301)) (node (lf 6241394717) (lf 16980091067) (lf 843875) (lf 3195205)) (node (lf 30239724216359) (lf 111063963566275) (lf 68727060930605) (lf 3375485))) (node (node (node (lf 1122439) (lf 128654940913716) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 8707854109071898132676) (lf 16712016057)) (node (node (lf 1677910035) (lf 17047683198) (lf 1677910035) (lf 1677910035)) (lf 101167352037526) (lf 12765561280206010400794) (lf 3375385)) (node (lf 4228128799) (lf 69823216672799) (lf 1612349146650951718) (lf 3359063)) (node (lf 127005875298467) (lf 5302198343) (lf 62129856929839) (lf 11275378728))) (node (node (node (lf 1679533) (lf 126456320278586) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 14966972619) (lf 141304358756543)) (node (lf 10330428900450345598984) (lf 16711622837) (lf 68725987057693) (lf 3522857)) (node (lf 14966579351) (lf 140200551866527) (lf 136905372803273) (lf 3514795)) (node (lf 128104447402121) (lf 1477224663142154248) (lf 132507192090799) (lf 1105937))) (node (node (node (lf 1187977) (lf 1736800) (lf 1187977) (lf 1187977)) (lf 132503030833321) (lf 114912858317001) (lf 3162371)) (node (lf 120407194837147) (lf 104466222637226) (lf 69825498701855) (lf 3408183)) (node (lf 93469629776035) (lf 855787295642878112) (lf 131407411765419) (lf 3285391)) (node (lf 102816082665643) (lf 58829979639883) (lf 9372026984762365821102) (lf 2031751)))) (node (node (node (node (lf 1089541) (lf 14228455464) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 7315497029) (lf 811059)) (node (node (lf 10182728842672787832836) (lf 131956831289446) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 846777897163456660) (lf 188022797254678) (lf 3162383)) (node (lf 10805813403) (lf 139100906021021) (lf 7181492323) (lf 3227975)) (node (lf 56628540137507) (lf 5167980613) (lf 132507057873101) (lf 3473789))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 6376005711) (lf 208915598770268)) (node (lf 3691241495) (lf 31339772813353) (lf 122610245001371) (lf 3277083)) (node (lf 6375596059) (lf 12819325103) (lf 131407143297191) (lf 3359067)) (node (lf 8486322024707362447494) (lf 6912860231) (lf 69826572574799) (lf 13422862408))) (node (node (node (lf 647199) (lf 138550948364346) (lf 647199) (lf 647199)) (lf 8781505959783715651750) (lf 16040845519) (lf 140754602934462)) (node (lf 6789122479188201341064) (lf 16711622809) (lf 121510733455517) (lf 3326251)) (node (lf 10625473221738958618640) (lf 12819341489) (lf 1117024664621465800) (lf 3457381)) (node (lf 6789194545579406164104) (lf 119310502125705) (lf 140203907735759) (lf 12483354682))) (node (node (node (lf 1204243) (lf 2031828) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 1080978823360118928) (lf 3227907)) (node (lf 102815008776339) (lf 104466155389082) (lf 140202699612367) (lf 3522871)) (node (lf 29140078370853) (lf 1153025970560958624) (lf 129758144315562) (lf 3441009)) (node (lf 129205167038635) (lf 120410416455883) (lf 1657386792662171728) (lf 12080021521))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e245dc2d101cd 0x1a243ce48bd8726 0x182460c63f117f 0x231633e88c38d42) (w 0x18433d87950d41 0x67c0d088c78012 0x232e20483969193 0xbe2466c32f0c9d)) (q (w 0x13fc26048cf8622 0x162469c40d11a3 0x14c22d1c5a50b46 0x1e9c37a45a58eca) (w 0x235e207857e91ab 0x14ca33bc6770011 0x19f434a48d98b66 0x1a8446ec05111b7))) (q (q (w 0x8d4214805891bf 0x162470c57b0b02 0x1a3c2d248e389c2 0x140427f806e8b4b) (w 0x239e22f84c091cb 0x2082474c0bb0555 0x1a2c3af48eb8306 0x23b608284c28ebf)) (q (w 0x2322477c7830ed5 0x131a478c0bf017a 0x16cc44848f38852 0x23de0ca817691eb) (w 0x1ba47cc6690cb5 0x23f622c88fb84ba 0x1e5c3b6c7a70ed9 0x14642c4856e91ff)))) (q (q (q (w 0x240e2e885809203 0x15c2482c5db00dd 0x1602483c5190b0a 0x11740374909840e) (w 0x117447d490b8bde 0x1ca43c9871491f7 0x8ee11d81f0921b 0x19f433d851b0011)) (q (w 0x16542cb80508cfb 0x244628b8526921f 0xa4a489c7a70ec9 0x151248ac281060a) (w 0x1e3c38f49178766 0x24663c887aa8e3f 0x1d6c294491b8e76 0x8c0108296923b))) (q (q (w 0x1c163478704923f 0x1e3c367492185d6 0x248e28b85288d9f 0x1e92492c4cd0c85) (w 0x1d7c37749278f4e 0x2476343891c9253 0x1322379c68d0de5 0x2354374492b881e)) (q (w 0x1a3c36881ca925b 0x1e6c3cc41cb8dea 0x24be2ec865c8da3 0x1b52498c6270f81) (w 0x1dec300468b8d16 0xdfa36ac7a50d1e 0x16fc326493384f6 0x24de2c88910926b))))) (q (q (q (q (w 0x1af2498c9310f9d 0x246432746bd8f26 0x24ee3ab86ba9273 0x1d6a2d4c5a900b1) (w 0x1e6c375475b8f36 0xc3e386830e8dd7 0x1ba386c4410c99 0x74c1bc493d84b2)) (q (w 0x25062f6865a927f 0x150a4a1c4f10ca1 0xcf415a49458366 0x145c2dc8532928f) (w 0x252e28b85349293 0x16e44a6c5170a61 0x254645f86ec929f 0x248a2d3c5a70b51))) (q (q (w 0x14a22d4c0250046 0x254e3d2868f0eb2 0x1d624aac9510c85 0x25663288957924e) (w 0x1b5a4adc5cb0c99 0x41417f468d8d1a 0x121427484b28daf 0x257e18282ec92bb)) (q (w 0x1c324b0c3291285 0x1644320470d887e 0x25961dd853092c7 0x1ddc38749678a3e) (w 0x18419c870f8d4a 0x25a648987588673 0x1cea4b5c7a70e6d 0x246c24e496d8f22)))) (q (q (q (w 0x23e62e988f892df 0x250a4b8c9270f2d 0x1e0c3934973865e 0x79412885428e4f) (w 0x16c432649758362 0x24162ee890492ef 0x197a4bcc3c70a81 0x113430c497b8692)) (q (w 0x138c471497d88b2 0x25fe21883ae91c7 0x150a4c0c2cb0565 0x26162ee8983836a) (w 0x146445085d11151 0x10941d749878a2e 0x1e4c39449898726 0x1a9c3a587788e53))) (q (q (w 0x1d723bcc0610b9e 0x18fa460c5251182 0xeec24e498b8b12 0x19de33c8676931b) (w 0x204233cc8c50d29 0x142408c8070c4e 0x15542a046938d26 0x263e1a4865c918b)) (q (w 0x11c42ff85a50ef5 0x1c6c1d045a58776 0x2ec15646838d06 0x237e46f80608e37) (w 0x149233dc7950cf5 0x264e28c89918b0a 0x24e615489390df1 0x14d24cac5890c81)))))) (q (q (q (q (q (w 0x121c33b49978336 0x266e1cf85249333 0x181a4cec5c30a65 0x11c42ff499f88e2) (w 0x22fe45f875c9343 0x71430049a38c8a 0x269e278864c934b 0x22fc4ca49a98b6a)) (q (w 0x1a243ae85269357 0x170c29849ad8f3a 0x26c63ac8526935f 0x13224d9c7a50d1e) (w 0x146429349b58826 0x26e60db8548936f 0x19324ddc6710c2d 0x16c429849bd8b6a))) (q (q (w 0x11c4274850c937f 0x270e05d849e9383 0x1cdc347874d0a1d 0x27160c189228e6f) (w 0x271e39c879b0f0d 0x1e1634787850c45 0x1d5c37e49c984fe 0x1e443b449cb8e7a)) (q (w 0x1be24e7c7ab139b 0x274e3d589d18f22 0x14ca4eac4710a19 0x160c29249d78336) (w 0x276e3d5864c93b3 0x1932344c7690d12 0x60c48849dd8b72 0x26fe1d989be93bf)))) (q (q (q (w 0x19324f0c6d10e9d 0x279631f89e392e2 0x1dea4f3c9710c85 0x17fc3d289e98f4e) (w 0x27ae48987968f4b 0x1a1e34387990c7d 0x1d9434787970c7d 0x27b64b5874c8d1f)) (q (w 0xa4a4f7c3050c85 0x23fc2b8495592aa 0x27ce2c3863e93e3 0xaaa3aac7570ea9) (w 0xcbc142865113a6 0x1ddc362815e93eb 0x14c24fbc0610d4a 0x1823b5c7830ed6))) (q (q (w 0x23c415446a38d46 0x16144db48f18556 0x25361dd894c93f3 0x1e024fdc9ed0939) (w 0x1e944de49fd8f06 0x6b42a149ff8b6a 0x193448c87889403 0x199c32d49198c46)) (q (w 0x281604982f89407 0x196a503c2db06ed 0x199c32f4a098bc6 0x28362c885fe9417) (w 0xaaa507c66d0cb5 0x4542874a1193a2 0x28563c887249427 0x253a50bc3d70f3a))))) (q (q (q (q (w 0x197a347c5910d1e 0x1dac3d64a198cd6 0x1ae63c886b88ed7 0x1cf43ab87af0c99) (w 0x286e3c8875c8e7b 0x1df24d6c9ad0c7d 0xaea343c5ff0d0e 0xa041494a1d86a6)) (q (w 0x28862ec8a0e943f 0x1272511c3430cc5 0x14924e3c623138e 0x104a4b4c53112d2) (w 0x24a41494a258726 0x28a63c9869e944f 0x28ae28b85191139 0x277a516c7f700dd))) (q (q (w 0x1972513c183144e 0x28c62f08a2f8696 0x1784519c3550cb9 0x24f601d893c946b) (w 0x188a51bc3d30a19 0x204403747878f0e 0x10bc23e4a398bc2 0x16cc2c385fe9477)) (q (w 0x10f424e4a3d88e2 0x2332277c4ef0a26 0x13f43284a3f8f4a 0x284c3214a41866e) (w 0x284e3ce875109ae 0xbb2521c1b70575 0xaca522c285065e 0xca443c8a478366)))) (q (q (q (w 0x220c4d389430b72 0x19cc335887d10ee 0x14b428d83a09493 0x15c2d64a4b8a4e) (w 0x28a434845ab8b56 0x48c47045ad80c2 0x1df2470c2ff05ee 0x1804526c6410da2)) (q (w 0x294628b8532949f 0x21f2529c48510e9 0x295e3208a558b22 0x197c22f815700dd) (w 0x1d9252cc66b0cba 0x296e2ff89e993d2 0x1da424f861d0a65 0x16e427887910e76))) (q (q (w 0x292443e88770f56 0x293a524c2cb0ce6 0xc5c2dc88810b22 0x98413d830110fa) (w 0x2d4524837f06f6 0x220c0d98879032a 0x1f9415981af14b2 0xb2c4a3887f100e)) (q (w 0xb2c4a3814914bb 0xc5c4b1888094bf 0xacc0e983790602 0xc0432041d38596) (w 0x2204049859105f2 0x18ec06d86250192 0x1d9c3cd879903a6 0x220c5248a5f1292))))))) (q (q (q (q (q (q (w 0x201c3f281af14b2 0x6540d9887910fe 0xb2c4a380b50566 0x49c0b241d394ba) (w 0x9ec31d837901b6 0x29740e9887d0ab2 0x21e40ca80b51492 0x6bc52c88830366)) (q (w 0x21fc40387e50566 0x36e52f82cb128e 0x74e0a3811f02c9 0x17fc20c83850741) (w 0x1da43c08525129e 0x1eb43c887830eba 0x29262dc85170f56 0x1904130830106f1))) (q (q (w 0x29662dc85910c02 0xdda52ec09105f1 0xbda52fc2f903a6 0x170c3264a61840e) (w 0x184387833a94c7 0xab219dc5bb0b7a 0x16c42a0470f832a 0x299e2ae887e94cb)) (q (w 0x2202534c5b10cc5 0x53c17c4a6b8b22 0x29be2f1866294db 0x1b940d0821f04c5) (w 0x24444a486410c02 0x1da43cc87810f1e 0x1e6c3c187190eba 0x1ea43d68a490f22)))) (q (q (q (w 0x21dc2c889a70f56 0x20143e0866f1102 0x89417b4a498b72 0x18a40b881910462) (w 0x29c602381e703ca 0x1e440ca86f90559 0x19040c8879d03c2 0xc04189827f0582)) (q (w 0x5244678377105e 0x32c06680170126 0x22042c88a71102a 0x1f0c339866f10fa) (w 0x2d406d88410fca 0x1e6c3cc86408197 0x299c065887e8293 0x281453680ce8197))) (q (q (w 0x32c1b887e501b6 0x29b64b886408197 0x201c3e18a7114bd 0x78252fc87f14ce) (w 0xa4c1568179032a 0x1e743c886ed0df2 0x164405d82c10c82 0x19cc538887d102a)) (q (w 0x36c420827f0f86 0xc5c417888110fe 0x299c52f83010622 0x1142e085ac94bf) (w 0x35c4d38a4108d2 0x1d3435b87b10a26 0x1bd437f87a70e26 0xab2022c0bb09e2))))) (q (q (q (q (w 0x5e40ca8293125a 0x16b613f81e703ca 0x39a35bc4cd0c7d 0x181a37ac047094e) (w 0x1e643c0863f0a16 0x1bec022879b0f06 0x9fc16082ad0dee 0x1f8c0ca8629105e)) (q (w 0x9840e188050f82 0x11605d827b10fa 0x150a285c6d5134d 0x2054022850b0b62) (w 0x29242c888790dea 0x19bc441888110ee 0x9841e881c30cd6 0x1b5613d887d06ea))) (q (q (w 0x21fa37fca5d0039 0x36c4208a670daa 0xbda065ca5f0196 0x5cc0c846d582ea) (w 0x24409080b082e7 0x2926253863a925b 0x161443d4a5d8aba 0x32c52e887e94bf)) (q (w 0x78437e870e94e3 0xbfc35d81730eae 0x16b401f81d301ae 0x2ec40387c30aba) (w 0xdfc0ad83130602 0xc4441782c104fe 0x36c420881506f2 0x16b653880cb10fe)))) (q (q (q (w 0x16c42dc854310f1 0x21f413080450a16 0x1cec24f404584f6 0x21d43bf84850f22) (w 0x16c427388e50c02 0x114441865d0cbe 0x189444088770b22 0xf443f288070aba)) (q (w 0x36c42080bb0196 0x9ec43e826f04c2 0x29c440a85ad10fe 0x32e3ca8716808b) (w 0x142e11f823d0551 0x1a5c2d6c78f0e31 0x13541c480510742 0x14446d86e28d77))) (q (q (w 0x13344f946fd84c6 0x106434186e68e1f 0x1a0e30085ff04c6 0x1a0a33dc67b0011) (w 0xb7443f4385870a 0x17fa022c0450d07 0xc045274717949a 0x1c661bf837b04c2)) (q (w 0x10c3c8872507ad 0x1e4c30386910efe 0x1841bb869f04c2 0x15e409881610b06) (w 0xecc1e4839500de 0x27ec289404381a2 0x38c43a815b090a 0xbe450281050c6a)))))) (q (q (q (q (q (w 0x1f0c021801d0dfe 0x20143e087e3100e 0x19cc43e84710fca 0x19ac441887709e2) (w 0xfc50b40438766 0x6442c881e70c82 0x1f0c180831306e2 0x11c4337888105ba)) (q (w 0x38e43b867310fa 0xb0415689cb0941 0x10a348c27f0176 0x20bc348881501c6) (w 0x6540d881ad0c52 0x154c2a085430766 0x16fc2da887910f6 0x70c2d885c10b72))) (q (q (w 0x21f406d884105ba 0x13c402288630ce6 0x10e335888310ee 0x1eb43c187811419) (w 0x21dc2388043134e 0x19bc441887d1102 0x114431866b0ce6 0x17fc23888768087)) (q (w 0x14c43b287a70ef6 0x22042c8865d0b62 0x36e1dd85170c4a 0x1e9c3cc877b14b1) (w 0x253c3b387650f36 0x21f41dd80db1106 0x218c2a9855910f2 0x10c3128881008a)))) (q (q (q (w 0x53438c40e385ba 0x164443c85ef00de 0x189444087e501b6 0x197c22f85b1100e) (w 0x5341bf40db8cba 0x21f413d8a390d23 0x197432f845f01b6 0xb7402288630fca)) (q (w 0x1e0c3a940db8086 0x181c289869f8f02 0xde41bd826102b6 0xfc13081e68dff) (w 0x1c943c083d7133e 0x1e743cf87910f06 0x13c437f83010c82 0x7fc0c8887708e2))) (q (q (w 0x150c47083b3035a 0x16d443c887b0a82 0x11443185b10b72 0x22042c880db1106) (w 0x18a43e188070c4a 0x1bfe07182dd0086 0x1c6623887a5134d 0x218c2c886ff10ee)) (q (w 0x220406d8883008a 0x10bc30c46ff8c4a 0x269c43b47258c26 0x12a23b2c7250b62) (w 0x175c2ea806f02c2 0x1e6c3cc899510f6 0x201c31d87650f52 0x9ec39282dd0fca))))) (q (q (q (q (w 0xc0418a831300b2 0x21f413d837906fe 0x38c06d88830dfe 0xb7402186251102) (w 0x10e02288070f86 0x1902022c4cd10e9 0x121424e40db8b0e 0x1443a5869a81c7)) (q (w 0x1bfe27885128d37 0xa52392c591133d 0x243a3b2c09d061a 0x13dc32848db8cf2) (w 0xaa2487c33711cb 0x1424e5c24b0492 0x18fc186830b09aa 0xc3432149fb8c82))) (q (q (w 0x10c43f4a0589ae 0x283623185128087 0x236e4878a0511b5 0x27ea50bca2900c1) (w 0x170446d890f0cf2 0x7fc17b46798b7e 0x167c2d0805891b7 0x28e60a982f89453)) (q (w 0x27ec2c7858d00a1 0x18435087950d2a 0xdea2c6ca050b8e 0x1e6c3b74695823e) (w 0x1dbe27c88748d43 0xfea376c7910dd9 0x65448b49fb8e52 0x1be439d82ad0942)))) (q (q (q (w 0x2ec16087ab0f22 0x129c40a84f1134e 0x11c07446f984fe 0x1dce3c18772922f) (w 0x190410f84710709 0x253c0d085ff0a4a 0x252428b85911222 0xb0447443858b72)) (q (w 0x1e643c0838491d3 0x1e6c3c1875d0ed2 0x1eac3d487ad0f22 0x220443b85b90c9e) (w 0x1f04339866f10fa 0x220c19481c3100a 0x10c19e88410686 0x1034230438590f2))) (q (q (w 0x29663d58942949b 0x239a1c2c38510fd 0x133443a854111fa 0x1e6c3cc863f0996) (w 0x201c1e389430f52 0x239e2a983290fca 0x10d424284c510e9 0xbd40ff85af093a)) (q (w 0x116c2c0857909e2 0x299443d83b308aa 0x23f643e85b10b6a 0x23f647e87a50c9d) (w 0x11c452c87910e76 0xca42c888e710c6 0x201c19f834100de 0x22041c285530fca)))))))) (q (q (q (q (q (q (q (w 0x220c339887d0cde 0xe1643b80430686 0x1be61e38a650df1 0x1e743d586790c9d) (w 0x10342f285788cf3 0xe161c2887e91cf 0x17fa52cc62514d5 0x1e04292894f07a6)) (q (w 0x1e443c1875d0ed2 0xca432787ab0f5a 0x10c1a188830b72 0x28423aeca590a2e) (w 0x21dc13f86790582 0x18943148881105e 0x218c52e88150176 0x1f043f182dd0eba))) (q (q (w 0xd0c4418329100a 0xe14021833d1082 0x1d7643c887d10fe 0x24240c881c103c1) (w 0x170c309887b0b42 0x220c19e87c30b62 0x1bc4be88790686 0x201c021833f0682)) (q (w 0x186a3b4c27b0fca 0x18623c0c61308a6 0x13043c1c45f08a2 0x18fc26584cd10ea) (w 0x1e6c3cc87810b06 0x18a43b4864f0f52 0x1bc194855912fa 0x1f94403833f0682)))) (q (q (q (w 0x220c3ae827b070a 0xe023aec0430686 0x1d7443f476982c6 0x1e66312887e8ebb) (w 0x1a0c3ae894f9102 0x11c447e475d90ee 0x1be43c888630e76 0x20143e087e30cf2)) (q (w 0x21dc440887d0652 0x18a431d882f14b2 0xd0403785530c4a 0x220c3f28807067e) (w 0x10c19e88410686 0x21fc43e875d070a 0x1be627c86508cf3 0x150233cc6830cf1))) (q (q (w 0x24142a78619089e 0xe143ae867904f6 0x201c19f834100de 0x1302021c0430fca) (w 0x11c0734385881a 0x1a0e01689888cf3 0x24b239dc4251449 0x1e40e9475d8052)) (q (w 0x63e015818e83a7 0x6420c6c02b0319 0xb41d841918056 0xeae01683aa8763) (w 0x6f21d7c02d075d 0xec0e041bd8076 0x64e01581928383 0x33a059c0290165))))) (q (q (q (q (w 0xec0dd40cf8072 0x6fe01d81be8377 0x322066c0390199 0xf447d40c98072) (w 0x1e603c8164900f 0x1220b2c2150475 0x1ec13e4049806e 0x2c601480b080f7)) (q (w 0x11fa014c029015d 0x1f423e40af80fa 0x8ee03e8482842b 0xeb2025c0370095) (w 0xf41e6427d805a 0xf2e01e83ca875b 0x12021e6c03d079d 0xb44bf43cf80fa))) (q (q (w 0x1f603e8a3a805b 0x11d20b9c22502e5 0x1d4239447580ea 0xe8601283a088e7) (w 0x69a1e0c0350781 0xcc0d141a78066 0x69601981a48347 0x98a060c0310181)) (q (w 0x8404f426380e6 0x57e038815e813f 0x992133c07304cd 0xf4485426580e6) (w 0x11fe17086f488fb 0x259a240c2e114b9 0xcc46444838b66 0x1bd628b89688067)))) (q (q (q (w 0xcea464c5911359 0x19fc004433b8b72 0x1a0634080088cff 0x142004c6850011) (w 0x1a5c02846858d32 0x14634e80508d2f 0x18234cc6a500c1 0x1b240b740618d4e)) (q (w 0x5be363816e8d3b 0x188a352c78b0c45 0x1e3431146a78f12 0x1b1e3ab87448c47) (w 0x1cfa364c7130e15 0x1e6c383470b8f4e 0x1c4e3cd87408e0f 0x1e1a0b7c79b02dd))) (q (q (w 0x1e4434e473f8f36 0x1a9e3c886a68d3b 0x1b2a358c7930d61 0x1e4c36c46cb8f26) (w 0x1aae3ca86aa8db3 0x1caa36dc7950db5 0x1e3c356472b8f2a 0x1ad63c786b48d5b)) (q (w 0x1a1233fc78f0cfd 0x1ddc34c46858eee 0x1cbe3a5872e8d33 0x182340c74b0d01) (w 0x1c4436f40618e96 0x2638880088dbf 0x72028c71100a1 0x19c00e40398072)))))) (q (q (q (q (q (w 0x1c463d9801c80cf 0x7201bc0370039 0xf400e403b8076 0x18e031801c807b) (w 0x72032c0650039 0x1f7c00e47418fae 0x1d2e3ec801c8e8b 0x723abc7ed0039)) (q (w 0x1f8400e47778fb6 0x1e263f8801c8f0f 0x723c5c7fd0039 0x1fec00e478d8fee) (w 0x1e463ee801c8f1f 0x723c9c7e50039 0x44037401d8fe6 0x4e009806e8023))) (q (q (w 0x12200ac01500dd 0x9c0254049804e 0xae01581728097 0xda00fc01f0e21) (w 0x1ed43a04027804e 0x1be3de8744806f 0x1d5a0b9c7b70e95 0x1ee43bb47118f8e)) (q (w 0x1d163df87868e83 0x1e2a3a5c7cb0f11 0x1f443c647578faa 0x1e1e3e9878e8eef) (w 0x1e4a3c4c7bb0f21 0x1f3400e478b8f86 0x144434f8606803b 0x6060c089108d3f)))) (q (q (q (w 0x1e362bc82290b01 0x1623c7c135142d 0x1e4625c84df0f1a 0x16ba3c9c1831229) (w 0x15223cac5790f1a 0x41a3cdc03d0076 0x254432047a780aa 0xc142c887930f67)) (q (w 0x15241ee85668f6b 0xe9c3ca47b78a86 0x88c2bd47b98726 0x1ef603d822f0f77) (w 0x1e4640884db0f21 0x224a025c0770095 0x182c2bc407791ea 0x18c28247bf8c12))) (q (q (w 0x1a428247c380ce 0x19423e3c45f0bf2 0x162445347cb865e 0x146429247cd8b22) (w 0x14923eac74b0fa7 0x1f6651587d78b12 0x41a3edc7d31159 0x16cc2b747dd82a6)) (q (w 0x21244de88468fbf 0x162445647e18f96 0x133444447db8fb6 0x147c4ce47e59126) (w 0x1fc622d83cc8fdb 0x3321e7c451079d 0x115c1cb40cd82ae 0x1e3410447f388b6))))) (q (q (q (q (w 0x1fde03684570b02 0x15ea3fdca290af1 0x15223fec2071452 0x96c0bb4847836a) (w 0x53403c48f584ae 0x226c266888e91f7 0x11bc23488de91fb 0x242e10388e0920b)) (q (w 0x24b6228845b07dd 0x259e44b84cd1119 0x25a644d84e9111d 0x25a427884f91109) (w 0x25a6242849e910b 0x21d24bfc6c102bd 0x20c24c4c87709d2 0x19fc396483189d2))) (q (q (w 0x267628b88788e5b 0x26b60af86850d89 0x284603a80710a25 0x237a512c6ad0d2d) (w 0x22d251dc3330662 0x253c3138a598c56 0x147c2e18918929f 0x297639486929233)) (q (w 0x2996181817f0525 0x1cfa235c46b0a19 0x9e430b4a6b8916 0x11c42da85fe94e3) (w 0x161423889fe94e7 0x230c20f88dc93ff 0x123433f4a758a52 0x29961408a6494ef)))) (q (q (q (w 0x15023d8c6c90f61 0x1ec41764a798ba2 0x115c39d47b19286 0x29f6313888094f7) (w 0x60c2964a7f8c4a 0x2a0e0af85109503 0x145c4ef85cd14e9 0x11bc2ff4a758306)) (q (w 0x18ac43f4a858b26 0xa5408782ec950f 0x54008803a9513 0x2a3654388b49517) (w 0x143a547c1fd0af5 0x144a548ca11135a 0x1c342864a9387a6 0x2a5e1c5873e952b))) (q (q (w 0x92612082490391 0x22a20d3c1a70391 0x16d44544a998a32 0x26c63c289b09537) (w 0x277254ec1750411 0x16d444949dd89e2 0x147433e4a9f912a 0x2a86224849c8cfb)) (q (w 0x57a54ac4f51529 0x8b436083270216 0x11041bd837f142e 0x143c326850d02b6) (w 0x2a8e37687928883 0x2a9e4f78aa58f3a 0x1ba2554c5570c75 0x248653282191242))))))) (q (q (q (q (q (q (w 0x144a555caa30f55 0x13d4556c70d02be 0x1afc35e86990d82 0x230a360c7ab0ea2) (w 0x1eac3a886c3155a 0x2abe2cd88dc955b 0x1a1404186bf01e5 0x2ac61408a65052a)) (q (w 0x9940038183034d 0x1afc4ad85bf01e6 0x1a1436686e31186 0x21c24f41a791ba) (w 0x25ac0798ab38912 0x299410c86e905de 0xa043608aad11ba 0x13c438483310666))) (q (q (w 0x7cc2c6864c8d83 0xbbc46186dd09ea 0x2ac40bd88dd0d36 0xa041828a1f14ca) (w 0x135450283310666 0x2ad63d5870913de 0x86417780eb0985 0x139c27a88c311ba)) (q (w 0xcc41998281060a 0x7a40d382ee956f 0xccc25682810af6 0x1c242c18331065e) (w 0x166c3d5864d0b62 0x2adc326858d1152 0x132c50283310666 0xc1432089ef09aa)))) (q (q (q (w 0x1bbc34587ab0e12 0x24c43fa84ad156a 0x214040849e834f 0x69a55bc09f156b) (w 0x69e552880f1546 0x1b640f9856b134d 0x2ac40bd869305de 0xa0448f8a1f14ca)) (q (w 0x1eac38483310666 0x13541828641140a 0x1b022b5c79d13de 0x2aba360c4ad0f82) (w 0x13541828641140a 0x189c3604a6593de 0x13541828641140a 0x1f8a360c79d13de))) (q (q (w 0x1b063608ab98c4e 0x18ec21183db0429 0x152c2a086110af2 0x256c2df887910fa) (w 0x230a55dc5b10872 0x2996198833314ca 0x210443d82cf1575 0x19fc0b682ee9577)) (q (w 0x35424380f3038e 0x60c250849d016e 0x1a5c35e86e704ca 0x166c14086930d36) (w 0x144c1988333060a 0x299438684490b7e 0x27bc26a8a05095a 0x19344b583050c82))))) (q (q (q (q (w 0x128205bc93109e2 0xc401780d70a12 0x24ec36080b7006a 0x1ba4378868b12d6) (w 0x1eac4f7856b0dde 0x12b438487510f3a 0x13544d68512805f 0xc627a8a950e1a)) (q (w 0x2012017caa3005d 0xbe0d3802f0c4e 0x27bc32084d5155d 0xc143ce8a13155a) (w 0x1fd43e783310666 0x128205bc4f1101e 0x1abc224809f0102 0xa6446e86851186))) (q (q (w 0xccc14081830b36 0x203c3fa87cf0662 0x2dc4b686ed09e2 0x19044f784d5140a) (w 0x12242774081860a 0x230c357815f013e 0xa6446e86850d86 0x1fd43e781830b36)) (q (w 0x144a0e3c2c3101e 0x230c0af850988ca 0x5fc14c456b8d86 0x1aac46e8ab70d17) (w 0x1294437856b0d83 0x249c040864c8ad7 0x190426a81c70e9a 0xa0418289ef140a)))) (q (q (q (w 0x1bb427883310666 0x20616180b712da 0x14ac05a861d093d 0x25c24c8399056a) (w 0x21fc15e81830532 0x135426b81c70ad6 0x249c3aa84410996 0x25b404087970f42)) (q (w 0x18f405b8a1b0dda 0xccc1948281060a 0x1fd43e782bd0662 0xb0c40b84f1101e) (w 0xbc43f832f1096 0x228204bc94f05ca 0x60c14c41c78b86 0x19342c68aba8ad7))) (q (q (w 0x1282374c8050f82 0x13bc21e84890182 0x1ba43d787550a26 0x2ab4461815f12da) (w 0x166c46e86b30d86 0x281432084d50b06 0xcc4199830513de 0xcbc40287c11572)) (q (w 0xc4461415f89e2 0x1124250403191ba 0x1aa43588a170182 0x5fc14c8ab5013e) (w 0x110426a84d70062 0x25b449387550c9a 0x1e743cb87a10dda 0xc1431e82e502be)))))) (q (q (q (q (q (w 0xcc419983290502 0x20143e0832f1572 0x22fc320415f89e2 0xb0c15e815e82ff) (w 0x253c04b8627005e 0x127404480c0805f 0x25b422480898942 0x25e3598aad1186)) (q (w 0x20a2060c4d508d5 0xbc0afc81f0c4e 0x11ae512809e805f 0x1d92277c2811241) (w 0x250a358ca0512a2 0x1c1454446b39556 0x28143ce87970dda 0x127c1c6867e8d87))) (q (q (w 0xa6409d817b0942 0x1abc559809f01e6 0x1a4c34286970d7a 0x190417684d50b36) (w 0x1b4438389ef140a 0x1eac3d486ed12da 0x1acc16184f11286 0xc143e088050fc6)) (q (w 0x11d21c6c4ad0502 0x161c28980d70082 0x4ec099809f03e6 0x1ab436e805d00be) (w 0x1b0a02fcab10e6a 0x17a06bc281060a 0x284446e86970d36 0xbb4175817b0106)))) (q (q (q (w 0x1d5448f8a1f052a 0x1ebc35c86ed0e0e 0x13c432887ab0f52 0x27bc32084d509de) (w 0x2a9406b8281060a 0x4c3bb405f895a 0xa64041809e81af 0x203c34b86ad0306)) (q (w 0x86431381338f9e 0x27bc502864109aa 0xbac3688281060a 0x1ea4376870705da) (w 0xb0c27886510f56 0xa04182838d00be 0xe36009817280bf 0x253c017805f02bd))) (q (q (w 0x13643428748805f 0x21dc313889680bf 0x2ac2017c02f09df 0xedc1ea46b9827a) (w 0x189c44143d588ca 0x220c31388b68d7b 0x3ca017c02f0d87 0x2a9a043c13b010e)) (q (w 0x1bbe43a86e9899a 0x1bc64f789710ca1 0x2232384c4cd09d6 0x44c4bf46e98dd2) (w 0x284454a850f142e 0x1bbc31386e88e93 0x21da374c02f129e 0x1ba427746ef8c4e))))) (q (q (q (q (w 0x1d96313881e8dd3 0x1102374c6e902bd 0x1f9e3f38809110a 0x13ac40287e30881) (w 0x1e8449387550fce 0x18f402289ef0f2e 0xcc4199832905ca 0x249c3aa84408fcf)) (q (w 0x203c4f787970f42 0xb9431e89670fea 0x13c419883330652 0xaf4161894f005e) (w 0x253c3f386270dd2 0x1ba416182bd005e 0x114378444189de 0x1c244468627110a))) (q (q (w 0xbc4a7844109de 0x852017c6c302be 0x166c32044418846 0x20ea378c3070dd3) (w 0x166c0c04709805e 0x20bc31387088303 0xcc4461402f805e 0x189c41747098666)) (q (w 0x190410c82ea8fcf 0x189c41d4219860e 0x6e42a44809905e 0x24864828a82923f) (w 0x12ca49dc153098d 0x45c28940ef81de 0x3ba08bc47113aa 0x69c35940ef899e)))) (q (q (q (w 0x69c4b38aa6834f 0x1b020d3c8971052 0x2dc04b86ed12da 0x1fd43e783050502) (w 0xcc4199864d101e 0x135c26a84f10ca2 0x69c15f82c3112e 0x15aa04bca8d1052)) (q (w 0xccc3fa82810e92 0x1bb43aa86510662 0x25c4f7879d0f42 0x225c16184f1060a) (w 0x25e4148a8d034e 0x1ea43688081112d 0x2a3441481a7012e 0x86409982ec8103))) (q (q (w 0x27bc50284d50102 0x1ea437686d10e0e 0xc1414080970f56 0x2a340d388970586) (w 0x24ec26040819052 0xe441ec83aa812f 0x4ce3138080816f 0x69e14083030d15)) (q (w 0xf0210cc7dd098d 0x19bc4404303871e 0xe3e040802f0266 0x258a044c3b30111) (w 0x5ec0f943c1860a 0x43414c817b85de 0x44e02682810226 0x1432267c0751209))))))))) (q (q (q (q (q (q (q (q (w 0xa622b5c9ef13c2 0x1272337c0210046 0x1dac4ad468b890e 0x5ea1dcc5cb0772) (w 0x1bb438389150d72 0x1b7432687ab0f52 0x165c51d869b0b7e 0x20143f1887d0b0e)) (q (w 0x190426a84cd0f82 0x1ac4198830513de 0xb0c55282810586 0x1ac61828a5682f7) (w 0x135451d85bf10f9 0x60c52546b389ae 0x13c08985110bfa 0x32c362892113aa))) (q (q (w 0x16fc38486990db6 0xcc4199887d137a 0x1acc32682810cde 0x1bb433787051436) (w 0x193414083050f3a 0x1d544028797124e 0x2ada027c6b10f42 0x21f42df87090d56)) (q (w 0x1bb4027804d034e 0x249c326879d12da 0x1f8c35888050f2e 0x254414a404f82f6) (w 0x19cc278804e8227 0x1ea43688a56809f 0x19cc27883050ca2 0x2040178133009e)))) (q (q (q (w 0x4cc40f402f871e 0x4cc43b402f805e 0xed4345402f805e 0x11bc20f85fe809f) (w 0x4ce01786c28103 0x5ee1c984250755 0x18fa0d3c1331075 0x2694488438f93c2)) (q (w 0x19021dac9490b22 0xc1e183841f8b2e 0x1d4450980c10d25 0x4cc3f381a68b2f) (w 0x135c18486428267 0x13542ca863e834f 0xc1e18381a70d26 0x17f6298861d0939))) (q (q (w 0x16d4327466f8776 0x22635a80888d17 0xcc434cc5c10c9d 0x1d403986048663) (w 0x18163af86a480eb 0x264c355c9571379 0x26f42dc889c8d63 0x60c4fc46b38c9a)) (q (w 0x1e8a35cc87b0d6b 0x1c2c25846c18d92 0x189c43e46c58f2e 0x5ac10b81f28d93) (w 0x1d262e88542842f 0x1dae00980150071 0x230a3d1c51f11b1 0x18023f3c447028a))))) (q (q (q (q (w 0x91c11f894913d2 0x1f9a46cc5b90b22 0x47437e47e791ba 0x180410f841d047a) (w 0xed431f864100ea 0x244429285a91292 0x286c4e686d113fa 0x16443d587a90f5a)) (q (w 0x11ca1dac5b90a2e 0x2416223841909e2 0x18fc20d850708e5 0x2414292875f0f3e) (w 0x1d42ff8a170e66 0x23640a285170b22 0x111c1dd80350c9e 0x106e2dc83b50c9a))) (q (q (w 0xaca239c0350fcd 0x20043ff82c98592 0x1a9c40782a7051a 0x47410f84730936) (w 0x18fc3208195083a 0x244429285a91292 0x1df450d89cd0da2 0x145c2c8841b0efe)) (q (w 0x193c46c83290c9a 0x285a153c5b9076a 0x1a4c38685070fd2 0x1d42ff811d043e) (w 0x1b443bf89110c82 0x2734012841d0eb6 0x14c437a868f0ece 0x19340a288d9054e)))) (q (q (q (w 0x145c2dc83b50c9e 0xc2c37440758b22 0x4b42138058854f 0x14921dac4c30992) (w 0x105c1d0441b8c0a 0x149c30f829288e7 0x1df224dca1b0dda 0x5b40f845078eb6)) (q (w 0x50419d41f18486 0x235429982ad0552 0x277c0cd87591226 0xbfa121c27f0a2e) (w 0x14ca19dc2f9044e 0x2ec40d45a98ece 0x1e7450d85248c0b 0x1ba61c883cc8d1f))) (q (q (w 0x231a386c0fd098d 0x26da399c3bd077e 0x115c263477f830a 0x1ffe3c287968fcf) (w 0x28621c7c38f13a9 0x15441e548018686 0x23662f1865c9037 0xa52482c79d0c81)) (q (w 0x147433b42958f66 0x8142bd47b38a36 0x2456137825e9223 0xccc47249218362) (w 0x24ee273866291cb 0xbda4a4c25100f5 0xbfa4a8c343062e 0x140426049638aee)))))) (q (q (q (q (q (w 0x2696280865e92ff 0x258e08189630991 0xfea4dbc0bf093d 0x286622289f9870e) (w 0x2e619b80b90555 0x18fa20fc30b083d 0x28962cc8a81083a 0xcdc15581430ca1)) (q (w 0xaae22a85488287 0x150a532c1bb0a91 0x19cc5544a838376 0x16a60cd85a89513) (w 0x1f44546c6270f15 0x2e006800b001e 0xbf2006c4e91385 0xd5417f400f8416))) (q (q (w 0x94c2bd47d1840a 0x2a9622385309547 0x6f24c7c66d131d 0xd4c3314aa784b2) (w 0x198c304865e9553 0x4dc09c86509557 0x17a427f86628273 0x2abe22f8578955b)) (q (w 0x189c3bb4ab18982 0xd4c32e4ab38f16 0x2aee27c849e956f 0x2aea55ec5c30c9d) (w 0x183c33a4abb890a 0x2a8a55fc37b06ee 0x41c2614aa384b6 0x2a8e55181bc9583)))) (q (q (q (w 0x1272561c0750039 0x12761dd848509d2 0x1972562c14f0191 0x179c4884ac78cca) (w 0x2b2616582b89223 0x2b2e0be8283052d 0xa043c48a1d00dd 0x2c01d803904fe)) (q (w 0xb2c19e8a46943b 0x6641248532959b 0x14ce278850c8493 0x1e2567c5e30a91) (w 0x48c0834ad18252 0x2b5625280e095a7 0x1aea56bc4330755 0x1b4439f863f140a))) (q (q (w 0x90e15f82428d77 0x2b66096812505f5 0x168a497c66d125d 0x2c02c45a38016) (w 0x238e00588e280b3 0x28a22d3c00b0b4d 0x2c4704a298016 0x1e6e005879a91c3)) (q (w 0xea01ec00b0079 0x2c033403b8016 0xe6005803880cf 0x1e42031c00b00c5) (w 0x2c3fd47918016 0x1f0e00587c28ff7 0x242a032c00b00c9 0x2c3fe490b8016))))) (q (q (q (q (w 0x2a2e0058a8a8ffb 0xed23b5c00b0ed5 0x16cc41b400b8016 0x1f9e3f384c2876b) (w 0x2b6e01280230a59 0x4c00880150f11 0x17bc51748039006 0x197a56fc66715bb)) (q (w 0x45446f4ae1869a 0x304286850f08ca 0x11962cc899a822b 0x153c46fc1b10a85) (w 0x29de2458a7695c7 0x17f2572c5230e7d 0x1a622fec91312d6 0xc6c02c423f847e))) (q (q (w 0x81c2bf43198632 0xadc55382b48d33 0x2b9e2c2856e954f 0xdda574c27b0c25) (w 0x5d408f818d039a 0xa7c15982f705f2 0x636029833d058e 0xcf40c68121119d)) (q (w 0x14a430f8296831b 0x39c04780ce839b 0x249c49a4aeb81d2 0xcd42e0865295db) (w 0x2bbe36a81ba8ca7 0x131a578c75b0e71 0x13c43444af3820a 0x2bde4e6853095eb)))) (q (q (q (w 0x11d257cc5911181 0x19b430b44758e6a 0x2bee2cc863e8e6b 0xbf257ec5890a4d) (w 0x75415a4aff820a 0x7542b34b018576 0x1302581c5490a82 0x112c2ff4b05881e)) (q (w 0x112c550443f887e 0x291e1658a468897 0x2a862e083350c9d 0x79c0f281710321) (w 0x2c260c98176960f 0x13d42844b0b836e 0x23a613f88e88a13 0x29420e5c1cb0559))) (q (q (w 0x2c362e6864f048e 0x149a587c3491301 0x98a588c51d02d2 0x2c4e0d286cb0dc2) (w 0xfc258ac349148d 0xd0c32e4b178aba 0x174c58dc66d1633 0x24ee49d850e963b)) (q (w 0x245a121c5910485 0xb6616c84a5015a 0x287a58fc2070af5 0xafc0c18a811252) (w 0x2c8e18286409643 0xa52592c4f512b5 0x246c4a14295860a 0xd4c1594b278942))))))) (q (q (q (q (q (q (w 0x13ac266850c9653 0x2a2e0098a8a9657 0x228249ec8111279 0x1e6a596c8290366) (w 0x204400880150026 0x2b160498ac4965f 0x1c424bcc979165d 0x20440098011002a)) (q (w 0xfb422783f09663 0x2a761298a9c9667 0x2b8a239c38708e5 0x147c4d74ae38bba) (w 0x1fde22f87f6935f 0x27da573c51915cd 0x1924017407180e2 0xd601a8732805f))) (q (q (w 0x17c62f8806d0be5 0x1f622c5c58b0efd 0xa1c01745f38ad2 0x1cce4088a8a805f) (w 0x11c0f2477f84b6 0x27de02381e68fb3 0xeba545c155100d 0xf341f683ef0856)) (q (w 0x540088786966b 0x28ba59bc8110026 0x55c3bf4a2f8bd6 0x204410288e09673) (w 0x49421884e49677 0x2cf634184c90982 0x108e2268423015d 0x1304092842d09c9)))) (q (q (q (w 0xbda59fc4230992 0x11443b4b418402 0x20e41da8834808b 0x20d628b8524876b) (w 0x1dae40880110ed5 0x13925a1c093020d 0x4940834b4580a6 0x18fa5a3c4c90982)) (q (w 0x109c20947ff8ffe 0x1f5e28c87d69693 0x2d2e3138629105d 0x1de25a6c1b502ed) (w 0x1934258824b088a 0x1de6493870b0ca2 0xeec5a7c5c30de9 0x150422d893c96a3))) (q (q (w 0x24025a9c1590a86 0x278c4c54b5587e6 0x2d660d681e296af 0xad2078c08b01e1) (w 0xb3c5adc15702b2 0x2d7e061806296bb 0x11025b0c7a91199 0x55404a4441889a)) (q (w 0x2d8e2ef865a889b 0x1f62396c1ef0e59 0x53c5a147d98ab6 0x2d962f786629687) (w 0x2d9e00d840b0415 0x104622a83950821 0x277647787ad13b9 0x4c008801500dd))))) (q (q (q (q (w 0x95c104406f9022 0x131a5b4c57f0af2 0x273c5284b6b89b6 0x2dbe02b819096db) (w 0x2dc600c8017075e 0x87408c8a17061d 0xa4c14b84490282 0xaa415682490392)) (q (w 0x1a343798a510a6a 0x1d643b1891311aa 0x66c28b81830a52 0x56451c4249857e) (w 0xbdc12b8662861f 0x4945a1444986aa 0x151454585428a6b 0xe32346c811056e))) (q (q (w 0xc621c6c811002a 0x1dfc15d43199022 0x14045164a398cba 0x35a516c81109fe) (w 0x64206bc811002a 0x146457e4a8b8462 0x137c26d805895fb 0xf42a34b739022)) (q (w 0x1ccc00880150026 0x3f402c45479022 0x204417b82f903fe 0x168e40885a296eb) (w 0x201a02cc81100b1 0x204402448079022 0x11f6408847c8093 0x169a471c81111c5)))) (q (q (q (w 0x204451445a79022 0x238640888e09453 0x4200ac8110029 0x204400940119022) (w 0x1fee40887fa8027 0x1ff2485c8111215 0x204400547fd9022 0x17542eb80108017)) (q (w 0x2dde0fd82f69023 0x14644ca858913e1 0xc7c18e805896f3 0xc541898058863f) (w 0x2df62f7865c96f7 0x4a5bfc34b0025 0x1a243f642038406 0x24a43c946898b86))) (q (q (w 0x2a72494c6b50f27 0x101c02c4b818f1a 0x2e0e26184c101fa 0xc86191832100b1) (w 0xf2a191c34d0cb9 0x1b4435b4b85889e 0x56412e8012970f 0x543ab4b8988be)) (q (w 0x1a345234b8b8022 0x6cc165854f0d1b 0x2e3e19e82f8971b 0x15e25c8c77f0a89) (w 0xc1406d4b93881e 0x2b1e2f08ac6972b 0xc1459186c105d9 0xc3c113820a972f)))))) (q (q (q (q (q (w 0x6ea5ccc15305fe 0x62c14f4b9b84b2 0x2d660c48b58973b 0x2e7e2ea85d70ed5) (w 0x2e863f3873b098d 0x2e8e13d854f03c9 0xc9a5c5c0131715 0x106a5d2c05500ae)) (q (w 0x33a5d3c5850a32 0x1fea5d4c14f0126 0x15e25d5c059080e 0x87402f4bad886a) (w 0x190431f846d023a 0x205a5d7c6010bfe 0x1bdc4258bb191d2 0x21ec358887c9767))) (q (q (w 0x1ac44554bb59106 0x2ed25dbc8b11172 0x2eee2608bb989ce 0x1f342964bbd8d32) (w 0xd0c3418bbc977f 0x1a2c45b4bbd8732 0x1a2e3ac89271152 0x2efa5e0c5b50e31)) (q (w 0x5e445a88af0d16 0x157c2b381ad02ee 0x2f164ab85249787 0x229c28c8bc78ca2) (w 0x2a6c3004bc99166 0x1f6c32887ad13fa 0x2a6e11b82610d16 0x2a6c0bc868b0a59)))) (q (q (q (w 0x1f3427383291537 0xca427387cd1792 0x2f0c1d48059176e 0xe6434c84c109ce) (w 0x3f417a83430652 0x2ef43f382f10c56 0x2f2613a82369787 0x1f6c27888eb0a59)) (q (w 0x22bc194868b1012 0x22bc1948a9b0f9a 0x13c444b468b8f9a 0x18bc34588b491d7) (w 0x61c5e4468b8aaa 0x18ac1cc868b0ac2 0xeac07e8059081a 0xbc45e1801b07fe))) (q (q (w 0xd0c5de87e705ea 0x1a642f884608d17 0x2a6e35988828be3 0x220a0dfc33d037d) (w 0x1f341948bbd978e 0x26a25e1ca2b09ce 0x22642c2852512ae 0x2f1e45888b91156)) (q (w 0x17c45158bc30c4a 0x10ac34c83d90aa2 0xe641d7868304fa 0x17c634583430036) (w 0x2f0e44f83bb10d9 0x226445189dd0905 0x22525e4c8b91156 0x22425e5c8b309e2))))) (q (q (q (q (w 0x2f3603a889189e2 0x226645c84f11131 0x213441e827f0491 0x1fe440988a31056) (w 0x229c5e18b4e8493 0x1fe63e688b3113e 0x22943ed85071479 0x141e44d8873115a)) (q (w 0x1fe42838bc50d65 0x22c2359ca2b0f9a 0x1acc409c8711792 0x21c60cd86889057) (w 0x17c634586270be1 0x1a2e50d85f31151 0x22dc45a86510f56 0x6fc0bb81930c5a))) (q (q (w 0x130417a84e709fe 0x1a640368329098e 0x9f402b854d0ab6 0x6c1cc83af0d06) (w 0x155c13e41bf8be2 0x6fe2f8801b037e 0x24760bc891d1765 0x17ca0e3c1c71151)) (q (w 0x228445a8abd12ae 0xe645a7c8b71152 0xeac2a6862b0652 0x6c26083ff081a) (w 0x17c62f881bf0686 0x2f0e1b283630c2d 0x1f5e45487d71169 0x286c31583990d32)))) (q (q (q (w 0x139c19486510f56 0x17c422b8343116e 0x2bc425045f1837e 0x22e445283bb0fb6) (w 0x60c4124af190e6 0x2f1629485f3106e 0x18144274bc99456 0x286c5e4460595e2)) (q (w 0x2bc43d5865095e3 0x189c2f846058c0a 0x1a0c26341bf837e 0x2bc627f84c48be3) (w 0xebc02a8107098d 0x1ac34180170036 0x1f345de4bc9837e 0x27a451e4bbd978e))) (q (q (w 0x6c1d549e98906 0x16241828b20979f 0x216c45888271092 0x2a0440e4827914e) (w 0x22aa40ec7cd1646 0x209c40e88499326 0x2b545d9875b0da2 0x15342aa89b9019e)) (q (w 0xa044af481d802e 0x264e3e68524904f 0x21264c988491161 0xd9448b8bb30eb6) (w 0x28ac33683490ac2 0x189c404865b103a 0x2f3c1f183e50c5e 0x41c090811f0c56)))))))) (q (q (q (q (q (q (q (w 0x1f9c1ff845508b2 0xe6427f88d30982 0x6fc03580170652 0x41c3f3481d9792) (w 0x6c00b83ab00aa 0x217a4c9c06b037e 0x4840834ad58266 0x215c03a885a8243)) (q (w 0x2b5442bc13310c2 0x2d3c2aa8b0a95ab 0x18ac106862f0c4e 0xca43f3810700a6) (w 0x1ac036835d002e 0x15e45c484c0841b 0x20744c9820d081a 0x6fe1cc81bf1792))) (q (q (w 0x8361ad83590025 0x20760ac81510989 0x264e3ac89271535 0x14124a9c9530ca1) (w 0x5c08384c516fe 0xebc341881d00aa 0x15ea54dc1bf0036 0x2242585c25d04aa)) (q (w 0x19443278bcb0b72 0x2dfe099885c9123 0x66c3ac89130f45 0x22b4459884f0fb6) (w 0x20b641688b9114a 0x40c5c4c33f0025 0xbc42634bc9898a 0x22ac2c288b085e3)))) (q (q (q (w 0x286c4244bcf8f9a 0x20b432888498f56 0x2f4e2738bd19456 0x1a0c5e481591711) (w 0x4a54dca9b037e 0x5da5e4c35506ae 0x24740bb4bd58402 0x18bc31388091456)) (q (w 0xf941ec80e1108e 0x15406783ab07c6 0x2e840838121023e 0x6c00b83290732) (w 0x96412e80691536 0x2c2c0df820d04aa 0x1540838ba0841b 0x1a400d80170756))) (q (q (w 0x24741ec8846923b 0x254c45b491d84ba 0xca41cc84e71456 0x1cec5a3891d041a) (w 0x5dc0bc8017037e 0x189c034825904aa 0x130a106cb0b1536 0x4a12cc15902a2)) (q (w 0x8360df8259041a 0x8340df82591711 0xf641c8827c837f 0x24762158616841b) (w 0x254e1f0842b0761 0x9f41d880190f4d 0x2f5e03a88ae9537 0x22c23e6c7cd0c81))))) (q (q (q (q (w 0x2ef25ecc8ab1322 0x2440904bbd9456 0x48603685048123 0x15745e84bdb80d2) (w 0xd2c5ed4bd18aa2 0x22ba5eec6830982 0x1eac50d88a91322 0x28ac4c8c8b70ca2)) (q (w 0x22ac28c8bc697bf 0x2f8e099885297c3 0x5400887a7075d 0x54008878a8f4f) (w 0x23443d38af117cb 0x18a442b4af18d06 0x155c2a8855d17c2 0x2bc42f88a9b10fe))) (q (q (w 0x2bc6341881d0732 0x23445f3c7a7098d 0x191a5f4c683103a 0x26ee33889bb06be) (w 0x187c42c8ba710b5 0xca44c881330c3a 0x187c2aa8bde8c3f 0x26ec31686250652)) (q (w 0x1e9c26084e708be 0x2bc45f485f11536 0x254c0df839917ba 0xcfc2f8c683103a) (w 0x2cc40cd87a28c3f 0x15442ae801d071a 0x1d6448980d70aae 0x9f43a585890faa)))) (q (q (q (w 0x200c00a8011166e 0x20741cc835311a2 0x1a0c260438d8d06 0x92406f86048f47) (w 0x18a45e18ba90eba 0x18cc30b8367067a 0x131c260845f09ce 0x152c13e804b002a)) (q (w 0xca41cc85570ab2 0xb94341881d12a6 0x17c430f887f071a 0xe45534249837e) (w 0x181626381050c6e 0x139c1cc8bd104f9 0x200e2a98a648f4f 0x1e9c00a845f177a))) (q (q (w 0x9243d184e7067a 0xca41cc838d10fe 0x1a0c40e820d037e 0x191a106c61f0be2) (w 0x834338824985e2 0xe645da85f10d06 0x1304124865709ce 0x8362f88683041a)) (q (w 0x1d6c5158bbf17b1 0x5e40c78bb30aaa 0xdac1b0823701d2 0x19b41a4836906ca) (w 0x18bc31388090cb6 0xf8c1f280fb00b2 0x1b41d580670422 0x1cec21284590726)))))) (q (q (q (q (q (w 0x6fc19483990982 0x8345d081510122 0xf84215821481d3 0x202450e895e8423) (w 0x14943ac87050c5e 0x2cdc3a585890a32 0xd2c00a801100de 0x3ac0a880e909fe)) (q (w 0x6fc19483991742 0xe441e540e9841a 0x1302178c3d90493 0x2d3c2a6836182f6) (w 0xd821b4c3290732 0x1f5a1b4c3690aae 0x22dc32887ab1436 0xf8e273854b071b))) (q (q (w 0xda41f18627169d 0x3a410683290732 0xf8e3178b7e86d3 0x22842f8c58916a1) (w 0x187e45488b510de 0x22d44578b951075 0x1ac232bc85d1152 0x216442a885b09e2)) (q (w 0x155431781328f47 0x22dc3d184c102f6 0x15441b047a78732 0x212444843618f4e) (w 0xd843138a2b116e 0xe321b0c3290732 0x139c19483990c4e 0x141c459436186c2)))) (q (q (q (w 0xda41b045079172 0x834315820d01d2 0x1cec1c9806681d3 0x139c1cc838c86c3) (w 0x18cc538882a86d3 0xe941d380591006 0x1f0c22f845b08a2 0xda427383990a0a)) (q (w 0x130419f833d0686 0x41407e862b06c2 0x83412c80e91742 0xbb2074c1bf0652) (w 0x83642e883b0502 0x20ec1408587172d 0xda642e88a9115e 0x2e5a1c6c5f7165d))) (q (q (w 0x36c43e47a78502 0x115c57947d790f6 0xd84260482b8022 0x9742bc436191da) (w 0x22463418be69093 0x212444887f70981 0x2282489c683103a 0x254e45b88b517ae)) (q (w 0x35a4afcb0b01d1 0x96446980110c4e 0x257c0df80e91226 0x41c0298b689323) (w 0x1f0a4ddc17b098e 0x9644c889bb074a 0x1f0e0df80e91226 0x2e2c15b82cb005d))))) (q (q (q (q (w 0x103449e806f0ed6 0x4215bc35d0982 0x202415b87c30fee 0x244c12c89910c5e) (w 0xade4af81bf01d2 0x1921aec3850021 0x17e21c2c25d117a 0x1ddc3e1c5570aa2)) (q (w 0x117c00a827d00ce 0x13041c285790cb2 0x6fc341881d15e6 0xada1c2c2b701d2) (w 0x1f0c06b46598686 0x19642bd806500ce 0x2e0c26081ff02f6 0x3a40df8b0511da))) (q (q (w 0x15fa40ec259056e 0x244e0bd84c705ea 0x2cc24c8c06701ad 0x155c2a8801d00ea) (w 0x19c3ab87871322 0x3a40df8913074a 0xadc40e895f1056 0x18ac32c838504b2)) (q (w 0x54408340e9870a 0xd2c00a41bf824a 0x6fc264815909fe 0x28ac46042b78032) (w 0x6fc2644385979e 0x6fe341802d0032 0x155c2a8838517c1 0x132c1cc82b710fe)))) (q (q (q (w 0x10c41d8802d0d06 0x22ba15bc79901d2 0xada1c2c8b515f2 0x6fa15bc0e9092a) (w 0x520dfc0e9092a 0x1254016801b0fee 0x6fc25c884902b2 0x520dfc2b701d2)) (q (w 0x2af443c42b788be 0x218232cc87b1106 0x27bc41d47998266 0x117c2fc47f790ba) (w 0x3a22fcc4b90af2 0x17a4526481d805a 0x23a440c484989fe 0x207240cc83d109a))) (q (q (w 0xeaa40ec0e9092a 0x7fc2bf483d8ab6 0x21fc24a80e890c3 0x22a428c83849183) (w 0x13240ac82b6870b 0x15fc58588bd05ea 0xd3c00742b78726 0x22f62ab83aa801f)) (q (w 0x244e2188495075d 0x4b4264800f17a5 0xca4471805901fa 0x14c31284e4801f) (w 0x15742a88343001e 0x10c41cc83b10aae 0xe4c00d88c101d2 0x12540df881d056e))))))) (q (q (q (q (q (q (w 0x170c453400f81d2 0x16d444e40e9913e 0x1cd2074c0e90b72 0x41c00885e104e2) (w 0x10c45b588d112fe 0x9f42b280550856 0x3c497817b0756 0xade0088106837f)) (q (w 0x178439ac2730c2d 0x3c3368aab145a 0x2d3a0dfc1bf07c2 0x207642e884b065e) (w 0x5ec1d584310981 0x23060808010913f 0x227c2ad83e31679 0xcbc426492f837e))) (q (q (w 0x207445b484d90be 0xf8c2a7861e903b 0x217e1cc827d116e 0x6f415c82c716fd) (w 0x54c00b850500da 0x131c02a87dd1686 0xf8c01683af0d06 0xae41cc881c8573)) (q (w 0x3c42f854d0ab6 0xaea15cc92f037e 0x255c3e9485f8372 0x22d442585890f96) (w 0x242497c85d1152 0x2a1c15c495782a6 0x257e19788408573 0x18a4bfc4f10d11)))) (q (q (q (w 0x255c2634991951e 0x264402c49578982 0x15ea4c8c0f70202 0xc141774a1d8406) (w 0x1a0c41e83e2949b 0xae42bc883d880e 0x156c0994a65837e 0x1bc44889bb0c5e)) (q (w 0x175c40885d50026 0x1be0df82b914ca 0xae4037883d012d 0x1e8a037c913037e) (w 0x1cea0dfc8b70266 0xae633184c108b2 0x20a44258b211075 0x16411b830110ba))) (q (q (w 0x6e4032818f01f6 0x15244238253049e 0xae45e78a2d0bde 0x21fc31783a91742) (w 0x1a0c5dd40fb8732 0xe640df47a38732 0x3c07d87a30c5e 0x1bc2b383d90ac2)) (q (w 0x17bc0d8854881f7 0x195c345879c837f 0xbc40df868b916a 0xae431784ff145a) (w 0x1e8e489839910fe 0x1554341862f0d15 0x244c1cc889f0982 0x20f61cc8bb49023))))) (q (q (q (q (w 0x117c2a48b03127d 0x157c5d2850508b6 0x22460a986750756 0x1a2a49fc8bf1645) (w 0x18bc5d088910aaa 0x20442738913107a 0x244c07d83990f46 0x2da207dc06f001e)) (q (w 0x15c2bf80970406 0x239c01683af0d06 0x18bc5378b7e805b 0x1bc2b0802d001e) (w 0x94c597468b81f6 0x140432a8acf0af6 0x1a2c1f188e711b2 0x15841ec802d001e))) (q (q (w 0x1a2e07d806f0ace 0x1542f38153056d 0xeac44f857916d6 0x1554473802d02f6) (w 0x54e1ae80d6805b 0x29442c881490ecd 0x65445a88a1115e 0x61c11b81770602)) (q (w 0x40402c806304ea 0x17ac2bb815301ee 0x130426186630b62 0x212459e83a9001e) (w 0x1bc2af83d907c2 0x52607d868b005a 0x15ea2bbc10100c5 0x5223d1c5eb03f2)))) (q (q (q (w 0x3920a4cb3d092a 0x5244a9481185b6 0x1bc07d868b005a 0x20f650e80648293) (w 0xada448c1a902ed 0x15426385790bd6 0x3324ddc3af0d06 0x2540ef898105b6)) (q (w 0x64425f8a9d049a 0x28742bc857b00ca 0x28b43d185010bd6 0x244c4dd84970c5e) (w 0xf9400788490a02 0xb42af83e107b2 0x52403780fb0d16 0x7e444880648293))) (q (q (w 0x4c5618b8a83bf 0xf960088b371662 0x254a448c163122d 0x1bc345802d0292) (w 0x94c2a4402d81f6 0x15e412b857e80df 0xb6543802c81f7 0x1e6a0a4c08f0071)) (q (w 0x212a345cb2f108e 0xb6c0e94913850a 0x20ba4ddc37906fa 0xdf2532c853060a) (w 0x48c34a4a8f8caa 0xbb412281f28d2b 0x4f407941f385de 0x131c27f873a848b)))))) (q (q (q (q (q (w 0x1034557473b8986 0x2a9e10181769537 0x2ac2135c26b046d 0x26f442d4aaf881a) (w 0x23ae47588b6937b 0x20da049c0930071 0x20e2558c859005e 0x2162017c85b005e)) (q (w 0x1daa3f0c7e1137a 0x23ec4bd4839818e 0xdf416f807890b3 0x2e94280894906f2) (w 0x19ac314865f0cba 0x15402b85570aba 0x3c01683af04fa 0xb203cc02d0c4e))) (q (q (w 0x189c13e485b8c4a 0x1e255ec551137b 0x18a4016407990b6 0x155c2ae855115aa) (w 0x1e603c802d04fa 0x1f4a42dc1b90565 0x18c1f24ac39436 0x1aca1f2c06500ce)) (q (w 0x141c40987f9179a 0xb431380788a0f 0x2eaa016c02d0c4a 0x2f5400940798ba6) (w 0x204e0d489148d67 0x21fa48ac9ab0be5 0xbfa4d5c62f0c52 0xc4c5bb4ad5840e)))) (q (q (q (w 0x15c2581c05915e3 0x18c1c64b218d42 0x97a598c06500ce 0x23d42fa41d183a2) (w 0x2cde32f865d09fe 0x27c62c389f101b5 0x743a586b10ead 0x1acc0da80128d63)) (q (w 0x4c2f7868a8d67 0xae427f82f10eee 0xd8427386b09687 0xea458146b18732) (w 0x2c0e5d080fd0ace 0x15224f1c9e30f99 0x278a5a7c45b08be 0xbdc12f83010b62))) (q (q (w 0x4c359820103b2 0x18ac45b8bb7169e 0x155444f84e7035a 0x4145a186b11606) (w 0xe6443f8ba10206 0x72a0ecc02d001e 0x60c15f80410176 0x20a4437881704fe)) (q (w 0x382020c84b1076 0x33c02080e506da 0x65436a8491092e 0x2bcc0258b4f1372) (w 0x176c22d817b012e 0xeac02b81930d66 0x9f4579800f0eee 0x5ec04b89ab0a9e))))) (q (q (q (q (w 0xb40ec854d113e 0x38647687768083 0x1a0c0ab84970129 0x1ddc0828af31056) (w 0x104016891101c2 0x72e579877681c3 0x4c0ecc10305fd 0x239c48880e1040e)) (q (w 0x106016800f0082 0x130c21280fd00b1 0x29ec0e540e18982 0x22d21b6c02d06c2) (w 0xe641d5c8a9122a 0x4c10082f70602 0x1cec08182b909fe 0x13fc009820112a2))) (q (q (w 0xdb4020800f0572 0xae6016873b0206 0x1ac62f0866d0e69 0x19324a8caf101c1) (w 0x249c3ed89e381d2 0x1f6e3ce87971436 0x2bc602c83a910fd 0xc04581c2f703f6)) (q (w 0xe645db87db0f9a 0x18ac5da47db89ce 0x29ec26380fd0fb6 0x3c1cc895109ce) (w 0x157c15c802d06da 0x3c4a847db8082 0x2bc24a8c02d06da 0x29ec26380fd0626)))) (q (q (w 0xdb400785651606 0x29ec26380fd0082 0x22e21b6c02d12a2 0x22da4a8c8ad122a) (w 0xdb42ad861f8c3e 0x1f6c02082b90732 0xae633886468083 0x10401687db062e)) (w 0x83 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,999919526484476058),(6,12618009845614470684697),(7,1062977619862528191),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,106663500726277),(19,106663500726409),(20,810733705035423890),(21,12080996517),(22,8707912661913830965434),(23,8855274923878597517424),(24,285878490688016073626736040033316445072090396727754756),(25,2089281327771555914135819929124868),(26,255037108223340089959562477572),(27,106663500726289),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,614089594743031565641498271938),(33,14228611241),(34,119860995530845),(36,11275534473),(37,13423149193),(39,188022797180995),(40,15089778950057228369924),(44,13691617436),(47,237712598388855283939478208516),(48,14942214005766452543494),(49,106663500832914),(50,106664373272722),(51,113812473921682),(55,1071983718196175019),(56,23575750731575332442406918),(58,69827377897575),(59,1053968764226101344),(60,9408924974309382127772),(61,1080961229026328744),(62,130306155331784),(64,13577312605487772573765),(67,1270064574820999191),(68,119998506065966369440251928),(72,102265185853589),(73,106663500800151),(75,120960977551519),(79,1243008891927830546),(87,131955422773452),(88,954862087519248530),(89,954862087519273109),(91,128106796474565),(92,93696436745360302324047897),(96,12987070831177568460873),(100,86871620378770),(101,3219781),(102,122607761555607),(103,100066162565266),(107,1117005968963780754),(109,1711436585461702716),(112,8191345281054807646380),(113,188022797328454),(116,1080992568865448047),(119,104575662488404121520398365),(120,10404224894390134603803),(125,129758144315567),(137,14056689230934203318292),(138,32154429949899951024864450106951626647544935792644),(139,12987016787982039982109),(144,139652943437982),(153,139650057699387),(156,210015244001311),(161,115463853326510728799469599),(164,106663500767381),(169,614089292068796256869391122590),(175,1376296),(178,1342104578082299938),(183,126034132481866612198375459),(185,873790697559441448),(189,13624737989),(191,196271215050812),(192,1603350193733214249),(198,846779546565255325),(199,98967322140834),(200,98967590576290),(201,98967590600869),(209,10846928735012546469922),(210,10847144907794660253730),(211,1711436584387567645),(221,819750800968704162),(222,1035923583082487970),(223,1148544911861473449),(224,1035927981531652258),(227,1117021365884412015),(229,74961518369898823123689634),(230,107605761446326966176481300),(232,589329885639389040764133908645),(233,10805797016),(236,986392784549527711),(239,71031550027285117208395922),(248,1342104577746755623),(249,6369414459848786694579663816376346),(257,1058459173606678686),(262,94909827262577441050689562),(264,128107132076229),(266,114912791199944),(267,1342130966160039973),(268,67405731997307390244651154),(285,131955422757064),(287,1720444884227596335),(289,2535581006037317224051904484605958),(290,10404369016175146000402),(292,113263121064133),(300,120960977461407),(305,1369121227842879528),(306,1369155862660497452),(307,1369155862660481064),(309,8707709975739732672676),(318,116561655931074),(330,37782916625420250870333460),(339,208915598319661),(341,1071983718800384166),(347,7600896323567142273179),(348,1139543212715376828),(356,1121500773102297254),(364,7859218298442515480729),(376,128106930692293),(385,12027736557651680100423),(387,960756323050513461608871755780),(391,122608164495519),(396,112162871140533),(399,139101912670395),(400,13691756725),(401,140754603065503),(408,1720444884227678255),(412,193137688850243785514731831302),(413,104466155413658),(430,71032583247640517277892755),(432,70730351792736861527957666),(436,614090803668639489091644669978),(450,9298276037814301458500),(454,76775645036653653402173598),(455,37783101313559912447180873),(464,1459208065542299714),(469,9298276034515497943100),(470,126457260597442),(471,116561924366530),(472,116561924391109),(474,8855491124149307170868),(476,4685936919366223913033),(480,1711436585461309493),(485,113263121064130),(486,126457663250626),(487,131956362322120),(490,12101501004952929599496),(497,1144050659089662120),(498,76776087785532469634416786),(520,119860459299015),(525,486442641329258546),(527,1711436585461260333),(529,16107839691),(543,1657386792527847503),(544,14027415752),(548,1148539963388158127),(549,188023938105423),(550,860274950338150547),(562,1603350193397932105),(565,188180185188519328770460614660),(569,178125917454405),(570,14462751801482010001480),(574,1148549312122773662),(575,9187383865151929393302),(576,1153058407294771353),(577,1612350796187099209),(589,15532644931812305838116),(590,1540287703919845449),(615,2292152470062705267505270049783812),(631,96),(643,76776087785534671073902660),(644,12987079838375816536096),(645,11437233557518980358191),(665,1585336894333091920),(666,121508518387863),(675,8781695141206715383966),(693,37782510954696409239478325),(699,986394981894971547),(709,195720250826797),(710,4237314471934653280185028529401894961879760900),(715,8519572712786697987837128723267588),(721,139104127639708),(722,34156213174254881469112393),(723,139104396091548),(724,15348186521916783648809),(725,138554573168874),(726,3252549),(760,4686036003506432319556),(761,1603407919570575428),(764,5152326321881675633142842877763758),(766,1860047126156525638),(770,338959955884130913937631179519365517476002),(783,76776087821563468092866628),(785,235302065684530),(809,14093884491595489140783),(811,114857251139427585899315380),(812,14094456515277746765886),(823,13209409048328652177481),(827,14351864145614343290884),(828,65289410679062857581273238),(829,14499438098204019703812),(830,1769969080590188548),(831,14647012050793696116740),(832,14942159955973048942596),(833,14228742341),(834,14794631044877875544068),(835,4612194985665668808784),(836,572015983461122086),(837,71939609590682877617750162),(838,8560329682882506596518),(839,209464213651524),(840,9445737372922148159647),(841,14315015698961427202052),(842,1153025970560802971),(843,14610163604140780027908),(844,1062978718233223331),(845,14942204997467551956996),(846,127243058301481241373081635),(847,279807093454717276362448961568),(848,3416427),(849,14610172612439680614406),(850,233103042428978),(851,231453774987314),(853,1607854893543809118),(854,3252501),(856,1148550411970019503),(857,8523323606392395554974),(858,1603343596931948585),(859,1711436585126076507),(860,13135135739349821726761),(861,4649875533023661253661581927060078501000511492),(862,17047691390),(864,3121467),(865,2080894),(866,14056842373115293614154),(867,3514715),(868,16712073328),(869,3186983),(871,3252519),(872,3416445),(874,855787295844130979),(875,986392784549527699),(876,3186987),(877,3219755),(879,3350827),(884,126457663250629),(885,3416373),(886,3449141),(887,2039904),(888,208915598368813),(889,3547445),(890,495455339551440964),(892,210015244476478),(894,188181697009966716149051817988),(895,1585336894332993568),(898,3383611),(899,3416379),(900,118479416146543790858043398),(901,3383643),(902,990912328102273181),(903,14020088508102268952667),(904,1035934577795940454),(905,3416411),(907,4612194985665668710460),(908,4685981961960507056201),(909,11437233557518980268057),(911,3252551),(914,13577366650332568428592),(915,3481929),(916,3187019),(917,3219787),(918,819548647207832387062027304964),(919,3318091),(921,113261375971486),(922,9445818464107209818287),(923,1544788004811014176),(925,9408893440865653530778),(926,188574767890526),(927,229254751731762),(928,873797294629208116),(930,900826588974825544),(932,1085496718383702182),(933,1053948976305422442),(938,3514721),(939,1144020968852832382),(941,3416421),(942,116560313409685),(943,3481957),(946,16711483432),(948,9445579743636118282393),(949,113261375897751),(950,3383659),(951,119860995547231),(953,3481963),(955,136352462291090),(956,4605276765550311644441555680910001317462802438),(959,131405465313438),(960,9445818463007429746864),(961,9445818460807802511536),(962,227055728476210),(963,1135013769598091388),(964,873798394140835894),(965,116561252991122),(966,130857655943341),(967,117570913856781912274763782),(968,8781708647608557986005),(969,13171538251021392715817),(970,9298240007917838893258),(972,1144016572014461054),(973,1071983717927633042),(977,1148547663123570861),(978,1724940787072729168),(979,4612172441275964235802),(984,38386973720370942155571226),(985,1751954682080706564),(986,4612194957624632320041),(987,74962256325246108887744678),(988,76171182144862936817508547),(989,1071986469458288813),(990,8855509141296394911912),(991,1157557611157856458),(993,76775977100566077822804142),(995,1144046262788341983),(997,1720444882952609847),(998,1711499815500619836),(1000,1148547110146531482),(1001,195720318378052),(1002,107603031895715890569510980),(1003,14020606488586916700220),(1004,72845197051658138817970329),(1006,1004404981955256466),(1007,109411956125732189210689610),(1008,115461271264297046370148446),(1010,1053962167961600093),(1011,120960977592474),(1014,1612358492768493606),(1016,126458804101314),(1017,122609439637699),(1019,14020642490993509113948),(1020,628946084140262221769155149892),(1021,1085498367852232860),(1022,8892402629444485013660),(1023,4612172461069388365874),(1024,140204444467387),(1025,616566079247609626062098907298),(1027,131404995747998),(1028,1474612),(1032,7969754632302258978952),(1033,8781505959233624285347),(1036,93701048998901009083236414),(1037,9187528014427953094850),(1038,628949711434247930615824826436),(1043,11585118262331840045082),(1045,67405731997299143102152851),(1046,5152356033651507408373378666446916),(1048,981883681323606068),(1050,195720318345284),(1052,927842140230459543),(1054,589330793994095836804391616658),(1059,1071983718196175011),(1060,9408897943914786971846),(1062,9297996782744386895935),(1067,76775645018614514136187005),(1068,9445881484260389650584),(1069,1040435979876753583),(1071,1040435979809579158),(1072,1062978718233223341),(1080,4685954936513512267817),(1090,17047437407),(1096,65289410679062857379946644),(1100,139654889177183),(1103,999919527222878402),(1117,65288746528717261354745992),(1118,9187564044324349452482),(1119,3121509),(1120,986401579770011795),(1121,14462598659850004201478),(1122,1071983718397690025),(1123,1582191371073917402547305542893572),(1124,563012082405703716),(1125,986402131136774339),(1126,1720444884026351671),(1127,104466155479194),(1128,1148538865957069002),(1129,1148547112361484495),(1130,3383607),(1131,1062978719374139562),(1132,1153061708111863998),(1133,1058450378654703789),(1134,14499483139698522718212),(1135,1071984270166581417),(1136,1071985916682657962),(1137,139103053766828),(1138,1720444883153936415),(1139,1062978720179642575),(1140,1396149973036736537),(1141,17047683167),(1142,999920078253678739),(1143,3481959),(1144,421967250374600801396880600083942023938052),(1145,1067474072664383642),(1146,131403384914083),(1147,93469495549991),(1148,1148554810352296158),(1149,122606352302232),(1150,1144034160576274525),(1151,3121515),(1152,1630371791967707210),(1153,1085496718316355754),(1154,230905831325756),(1155,1630365194897940522),(1156,1071985917487964323),(1157,1071985916682657955),(1158,2711877),(1159,1720444883153903647),(1160,1062978720179380399),(1161,136351656140851),(1162,1035896640953155644),(1163,65289410679062857581273236),(1164,4685954936513512489010),(1165,3137879),(1166,77380144857966262630260912),(1167,1071983718196240559),(1168,8781690615065019236521),(1169,195719982514212),(1170,1711436584387829820),(1171,3383679),(1172,37783101309035419548426281),(1173,1058467972921188506),(1174,8560293671679284551816),(1175,623996741834561761648833183812),(1176,5),(1177,9445818437715440771232),(1178,1720444884227965007),(1179,1603350194404778020),(1180,38387453335714659312222246),(1181,106394881037526130674597920),(1182,113262516822174),(1183,1607853793696243765),(1184,1153061707843354831),(1185,210015244525630),(1186,1071984270166646953),(1187,102816686727318),(1188,1080995314088116392),(1189,196819494158374),(1190,196819964190793),(1191,124),(1192,76776087758510867306020924),(1193,1144052860462170342),(1194,37782326334113491792052260),(1195,990912328102264981),(1196,196271349153854),(1197,1720444883556876367),(1198,1558298803558899738),(1199,954863185084014651),(1200,210019539738721),(1201,72241988691608263229661343),(1202,1612349146651181129),(1203,136354072600669),(1204,188022797328406),(1205,3383639),(1206,3449175),(1207,210562785624134),(1208,3137917),(1209,1720444883153936439),(1210,8560329682881969725576),(1211,210022760964190),(1212,8781695141206379839646),(1213,140754602934455),(1214,9445818460806728736944),(1215,572015983461146662),(1216,104465886945446),(1217,1071984270166581411),(1218,1085495069048692899),(1219,136355617038435),(1220,14631469151),(1221,208915598762076),(1222,1540287703718445129),(1223,140203907727543),(1224,589330793994154389098380648603),(1225,107906001400563869164642398),(1226,208915598762044),(1227,13208332681418425950249),(1228,14351940706808008589316),(1229,1603340847549096009),(1230,15436775523),(1231,13577312604388260913200),(1232,13577312605488510935113),(1233,1607853793696514108),(1234,1153061707037786271),(1235,210015244632161),(1236,1720444884228071521),(1237,181),(1238,188180185373013794954013704196),(1239,1612358492768493638),(1240,486442641329111076),(1241,210563725279268),(1242,70730351788226115544826010),(1243,1540282755110592543),(1244,1071983718196240547),(1245,9445588753034396377243),(1246,136902621044930),(1247,1612420071593664610),(1248,12987016787981905911881),(1249,1540282755110592537),(1250,1603338096756564009),(1251,441404446032314418),(1252,1860040527677153333),(1253,11437481256048577101871),(1254,3449191),(1255,3137895),(1256,3449143),(1257,3137847),(1258,12987016787982040137801),(1259,13208364209366475661353),(1260,195728975347780),(1261,230905965559902),(1262,1616862092798517345),(1263,1603340847884443689),(1264,3121505),(1265,14094393464882962882654),(1266,4686036005156035477596),(1267,210564866080828),(1268,4612194984016065863753),(1269,3121511),(1270,2892119),(1271,1711436584052023349),(1272,37783101322572609528234026),(1273,1711436585461702748),(1274,4685896365526550503446),(1275,70125113957525223174865049),(1276,12175256455500821782597),(1277,14351972256198548873282),(1278,3481969),(1279,4685981960310501392457),(1280,1071984270166532259),(1281,140204713033950),(1282,1711436584387518493),(1283,7010609521507941220505),(1284,1153061708111864030),(1285,140204712902846),(1286,1585381974309847072),(1287,140203907727582),(1288,193520556818449),(1289,1891580569482674205),(1290,3449161),(1291,14351918195407746891782),(1292,12175351037690066329669),(1293,3449189),(1294,8781713157804248031390),(1295,11363464597822077575204),(1296,140203907670238),(1297,140203706269883),(1298,14021128846211247677481),(1299,32644797429120939409686569),(1300,132507057873052),(1301,15705358435),(1302,1148554259388391598),(1303,140754603040943),(1304,140754603090095),(1305,1153061708312830127),(1306,1153061708514156719),(1307,106389051217826614434390085),(1308,77380661222659848177696918),(1309,21103076649220553042591711637287256068),(1310,111225787599529900138831945),(1311,38387564232380472663433271),(1312,210015244181535),(1313,1040435979809480854),(1314,11585127268431583174682),(1315,127006345191593),(1316,9445854489603344892057),(1317,107606351922292306368299012),(1318,94905288791508336031121434),(1319,4612194985665668546608),(1320,196819964190758),(1321,14631469139),(1322,131955623436397),(1323,1711499814024224828),(1324,16644743292),(1325,1616854396015837264),(1326,12212086874558538317828),(1327,128657088454765),(1328,1058450378654703779),(1329,1720444883825385566),(1330,954865387664547901),(1331,128107333361833),(1332,140202632265839),(1333,1878054926790713394),(1334,210564866211900),(1335,1148547113099706558),(1336,9445818464107209818285),(1337,111225861386506745001287753),(1338,32519827679035182930103067644340899849279394332676),(1339,14647124667723489001476),(1340,1085496718383702214),(1341,128657827389637),(1342,16913473660),(1343,2039932),(1344,1603340845535633449),(1345,71939646596752218285998242),(1346,1657386792662081613),(1347,2072824),(1348,1121528812863561912),(1349,103915929772194),(1350,136902218104978),(1351,77077839548507026179358880),(1352,58487999441028388103404535769773309956),(1353,106389051217816168939692064),(1354,14094897809208430526543),(1355,1878046129221296178),(1356,16644915299),(1357,1062978719642771663),(1358,102266125508775),(1359,1080992561953103968),(1360,1720444884227645487),(1361,8707921675158453280930),(1362,13208364209366475989071),(1363,8670897547437199876254),(1364,1148548761762881719),(1365,1148550411768807614),(1366,1148547112294277310),(1367,1062978719441445071),(1368,8633913994994082898026),(1369,13020446866),(1370,188022796754963),(1371,1153061708312830135),(1372,2039815),(1373,188025011920918),(1374,1121524415823651010),(1375,628949711434243405026099134624),(1376,67103500542394934978904210),(1377,231454446280772),(1378,10403119255),(1379,1148557009375183023),(1380,855784545857093782),(1381,1387139475112747028),(1382,127006143865001),(1383,1148547113099509926),(1384,121506840690840),(1385,851282594758877330),(1386,1058450378587398298),(1387,130305551278274),(1388,995399983804268701),(1389,23891640325),(1390,140754603008175),(1391,140204712976559),(1392,140754602934431),(1393,132506654728361),(1394,1878060973500547109),(1395,1630365194897940554),(1396,9445818464107210014889),(1397,65288783480752204265234568),(1398,1860056472676450383),(1399,57430913249739798144680103),(1401,990912328102273171),(1402,197370860912737),(1403,1896075923175522374),(1404,563012082405703748),(1405,208915598639181),(1406,195721459228708),(1407,986391685037899923),(1408,1049443179064270998),(1410,1058467972988494019),(1411,70124486750212318741995656),(1412,6641602579141110317219),(1413,129758144225455),(1414,1720571878760570927),(1415,140200014848166),(1416,195720317820963),(1417,30829416388282042290593826),(1418,140203236188329),(1419,75263602201309745218134152),(1420,140754603065531),(1421,140203907727547),(1422,140203907702971),(1423,1071986469458370723),(1424,15385080012813586153514),(1425,1711436585125765173),(1426,1720444883556900943),(1427,4685909895567825682454),(1428,1148520721666203814),(1429,12987079853770187432016),(1430,1116993324109840424),(1431,1071983718733037726),(1432,76775645036653652596768914),(1433,8560262141533687939208),(1434,574473699432992604957456220296),(1435,5192928280499046461523265005584547),(1436,1076482920313839767),(1437,1071985916682657967),(1438,1135029166586626245),(1439,9298239999120672194769),(1440,855787295844196515),(1442,1135028616360984749),(1443,8191340768108593004690),(1444,1053963822665654466),(1445,2039860),(1446,1040427732599865507),(1447,127008559980710),(1449,1071984270166974655),(1450,1630414673927848043),(1451,4686036005155968368732),(1452,70126220762172394527023240),(1453,122607896027295),(1454,136904164434079),(1455,873787398823288983),(1456,1873567271356948535),(1457,1153061708514443471),(1458,1148544913472209071),(1459,7637866384454172639403),(1462,210563859537958),(1463,112712022794402),(1464,954871434978828435),(1465,121510733455532),(1466,8670956115124821655739),(1467,855787295844180131),(1468,563010433741979690),(1469,13691756731),(1470,1153061707843092655),(1471,1144050657277673640),(1472,8781708636061336690855),(1473,8670969634721742938284),(1474,114912388505794),(1475,1878069771338784859),(1476,927846539149467806),(1477,1144027566728003710),(1478,132506654793897),(1479,103366643867802),(1480,8818588629354134683806),(1481,1071986469458632899),(1484,70730388551099426396192927),(1485,860287595661549730),(1486,6936804533563641110676),(1487,1085498917607686295),(1488,1053963273782206618),(1489,8892371076208338976904),(1490,1135019818724311220),(1492,12215083159),(1493,8892402629446632571036),(1494,1071985918763180234),(1495,517290344743213578749265245873864907554820),(1496,11438098301974554796085),(1498,9372026982012109439044),(1500,9372026982012848603204),(1502,5152356033651507408389866374332478),(1504,4685981960860928319561),(1506,881484038617951225741583335492),(1507,76776087785534663959527492),(1508,1148531167496462499),(1509,139654083772511),(1511,138554573144173),(1516,107603696185707707914534980),(1517,17047478447),(1520,9372081028507649409092),(1521,1144030866068373672),(1522,954876382378475678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438413,get4 s2438413 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438413 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c1b6c31305ed 0x1040168b8303fe 0x4143e8882a8fb7 0xbcc2bf4af18a02) (w 0x12fc17c457f898e 0xb400781cb1607 0x25dc5c541cb8fb6 0x72a03cc0791756)) (q (w 0x104016800f14c2 0x7fc18a80588397 0x10942bf84bf05fe 0xb402087db0afe) (w 0x1e2020c1cb001e 0x25c45e805700aa 0x19c032889f09ce 0x60c4918759124e))) (q (q (w 0x1c441cc89ab0e82 0x2bcc2ac81730a96 0x104016855702f6 0x1e6007802d14c2) (w 0x2c0c5798abd07c9 0x3c0168a610082 0x2bc4546407980f2 0xb4530804100f2)) (q (w 0x236c5c14079801e 0xb4007862500f2 0x189c34140798082 0xb42bf80410397) (w 0x21c43c4407980f2 0x1d5c38881730c0a 0x152c2ac8af30e96 0x10962ab89bc82e7)))) (q (q (q (w 0x1e7c3be8a73175d 0x15443af875b0e8a 0x16d42c383e50faa 0xdc3c3801d0eae) (w 0xe64256874b003e 0x2f1200fca7b15e6 0xea45e3887d1326 0x15242838a2b0aba)) (q (w 0x164009845b08be 0x1b5417b81fb0402 0x139c1cc8425003e 0x29ec26380fd012e) (w 0xeec2d886f4806f 0x1d14388865d0b12 0x7ee2ab854b0cd2 0x13fc5468b410025))) (q (q (w 0x29ec5798097006e 0xd845bb80e0806f 0x26ac0078625006e 0xde03c8041005a) (w 0x29ec2738173003d 0x161c45f87d4803f 0x7c0fd801d0f9a 0x2bcc1cc874b0f0e)) (q (w 0x1094020401d94f6 0x1b443e68bd8803f 0x19343d587a91436 0x386515895101d2) (w 0x2af42738399003e 0x10401b80790602 0x5ce3348a34803f 0x8c413e855d0325))))) (q (q (q (q (w 0x2af43198b370c4e 0x7c27f801302e6 0x1044d5800f003a 0x1e453d80970602) (w 0x259200ec02d006e 0x224c45380e913ba 0x7e44e88ad10d6 0x7602086250039)) (q (w 0x10400e81cb0981 0x2abc07d8014803b 0x76c1bc4037812e 0x95c48e80588083) (w 0x117c30b407983ee 0x10411b41cb88a2 0x9dc0e5801503ee 0x1641d3887e8083))) (q (q (w 0x159407e800f0082 0xe9c13b80588083 0xeaa0edc87f0396 0xe6402081fb8602) (w 0xe4c2638097006e 0x117c5384041803a 0x7dc136823684fb 0x6c0c7827d002a)) (q (w 0xe8c2ad805916f6 0x25c07e804107c2 0x10600e8393098e 0x9c403c81fb05ed) (w 0xe642b281db002a 0x72c00a41db801e 0xc6417b81f70446 0x1040ed83a300b2)))) (q (q (q (w 0x25c01b80fd001e 0x10600e8393098e 0x540e5822305ed 0x9b403c823683b7) (w 0xe9c31841fb83b6 0x7ec138c05904db 0x9c20fdc01b031e 0x7ea116c1cb045a)) (q (w 0x3f42a7800f16f6 0x741c98097098e 0x10ac39a42718082 0x8b400a85dd04e2) (w 0x25c07e800f03f6 0x153c00e8393098e 0x76c10540418082 0x93403c41db8036))) (q (q (w 0x10418882f703b6 0x131c07e8097001e 0x10600e8393006e 0x21fa03cc1831051) (w 0x187a0edc565074a 0x74411b41fb8732 0x156c0fd41d183ee 0x18bc1d841db83b6)) (q (w 0x218c2f88878845b 0x3044fd42719102 0x1db43aa85970ae6 0x2a043ac87611436) (w 0x20a444b85890a32 0x20ec45a88a910de 0x5421c87cf101e 0x84c11b81e903ee)))))) (q (q (q (q (q (w 0xe0c1cc84ad00b2 0x9b400d818f09ce 0x15c037820a84fb 0x3c13e82f7045a) (w 0x182407e83910036 0x76c2a7854d0c1e 0xc441368b7a80df 0x25c263804100de)) (q (w 0x10600e8393006e 0x26ea037c1f704d5 0x1f4a0edc2750cea 0x8b645488af0d56) (w 0xe942b3800f03b5 0x2dec07e83a700b2 0x1041cc8bb9074e 0x741c98037098e))) (q (q (w 0x76e10886b08083 0x10404b84ff002a 0x159a135c01d0726 0xe942af826d837e) (w 0x13fc00a826b10fe 0xe4c04b83910082 0xc5c15c8041803a 0x1614116426b8082)) (q (w 0x2ed2116c8a9115e 0xdc273839904d6 0x741c980410c56 0x20bc0c1881e84d7) (w 0x191c32a81d084fb 0xe8c02c831d04d2 0x2b7c563855f0ac2 0x3c13584ff002a)))) (q (q (q (w 0x131c07e8041012e 0x97a020c01d0726 0x756137837703aa 0xddc165892f116d) (w 0x20ea135c56504f6 0x162416387d30f26 0x22d44548829125e 0x9ac2a788b710ba)) (q (w 0x2072135cabf057a 0x15342ad8b7f058e 0xe642738abf04d6 0x1f7408f809715a6) (w 0xe4c01b84c70032 0x9ae007801d0082 0xe64116c22d116d 0xe4c01b826b09ce))) (q (q (w 0x1ac400a426b803a 0x84400e8393012e 0x2052108c26b09fe 0x2a3a15cc8410e36) (w 0x159a18bc1d504de 0x2b4c18b887f074a 0x1f74029820f023e 0x5400d8019098e)) (q (w 0x8441c9809709fe 0xe4c007803704d6 0x8b2108c041003a 0x199c1cc867109ce) (w 0x25c01b8ad30c8e 0x640208211098e 0xe4c260801d0726 0x9c443d4041803a))))) (q (q (q (q (w 0x13fc0b980148423 0x9c6313804084d7 0x9ac1cc82111105 0xe4c01b8271012e) (w 0x1042a58557003a 0x862108c0410c4a 0x189c1d8821980aa 0xe4c02082110aae)) (q (w 0x162108c01d0032 0x1bc02c426b83ee 0x9341bc406f96f6 0x2a04412431785ee) (w 0x1f4c41b43198fa6 0xc5a18cca1b0632 0x149216bc31105ae 0x1eac50d8bcf1456))) (q (q (w 0x200c416839913c6 0xc761c8801b0732 0xc043e683190f39 0xec402b820b05ee) (w 0x6f45e78be10aa2 0xc7416782b30c52 0x141a18cc01b0732 0x117c18c855d0aa6)) (q (w 0x4842738399002a 0xdc020800f04e2 0x741c980970422 0x158c1d1806e8243) (w 0x189c021801b031e 0x19ac00a82d716fa 0x104007812109fe 0x131c07e80970422)))) (q (q (q (w 0x17da037c01d0726 0x2f0442a412188be 0x4cc558802f10a2 0xbe3148bcf0f32) (w 0x15440de82c910ad 0x2f8400d831d005e 0x1a84483402f8732 0x7c5de87a905ce)) (q (w 0x278c3fc80e110a6 0x154c4418a2b01d2 0x189c5f0802f0aba 0x2f6c27383990242) (w 0xe4c01b8041001e 0x7e0378211003a 0x154070c6270761 0x1972090c73b0fba))) (q (q (w 0x1574335837d1292 0x14c08f8121031f 0x1cec28087dd15a6 0x64007806f003e) (w 0x741c980370082 0x10431284c10422 0x2dca00ec01d0726 0xebc00fc4bb0676)) (q (w 0x74007802d0862 0x3c3df837c805b 0x2dcc1118227029a 0x3ec54d801511ae) (w 0x106016801d0972 0x88c020867506f9 0x3c5b984dd044e 0x54280814d11ae))))))) (q (q (q (q (q (q (w 0x7425c80fb1536 0x72020c87f005a 0x28b2037c00f003e 0xbea090c4ff03b6) (w 0x8460fb81db96f6 0x139c11681bf1459 0xf8a113c55f0ace 0x4841d281fb0a9e)) (q (w 0x7426e806f005a 0xe641d282270082 0x21fc020802d0722 0x10c42ab80e0805b) (w 0xdda020c01d005a 0xb2037c37d0c72 0x2b6401740e18c4e 0x14c3e385f90416))) (q (q (w 0x139400d855d0aa2 0x2f6c07083af0762 0x742738431001e 0xb43128041005a) (w 0x4b40c783b0805f 0x38427280530252 0xb4020801d0862 0xb4312802f001e)) (q (w 0x7624a801c801f 0xb640f819b1081 0xbe43b847110c5 0x2cf2020c4f110ed) (w 0x20ea007c01d001e 0x3864508829138a 0x3c312801d10fd 0x76561879c801f)))) (q (q (q (w 0x48600a81030991 0x63e45089af1151 0x520fdc0571689 0x102403342278812) (w 0x285c3708264845b 0x9c6185864284cb 0xbe206bc01101ad 0x1392005c33b0016)) (q (w 0x13245b9812d084e 0x414476833b05f2 0x132c1f984c08593 0x3f4201805885af) (w 0x2d8a173c4c30982 0x8b4468431989fe 0xc7641588ec845b 0xbaa1b0cb7b171d))) (q (q (w 0x14c21c8c3050502 0x31401c43938a42 0xeae3b987ac874f 0x262c2658b550981) (w 0x2bf21d7c6a10da2 0x9f457e43b18306 0xf8e2e58a7487c3 0x4742218a5d13f1)) (q (w 0x2654480841d043e 0x286c5ab8afd0be6 0x1ea435086d10f56 0x276400743e58c9a) (w 0x135457d44258732 0x6642e68a508863 0x110e0d38a3a8333 0x10da21ec43d0a61))))) (q (q (q (q (w 0x101c23d83a909b6 0x2dec5ba44518b3e 0x194419484510973 0x157e5b98b828a0f) (w 0x15fe19f834101ad 0x165e2e583bf0a61 0x14422f8c62f10fd 0x2e4c3bb45f98272)) (q (w 0xcf442546059216 0xe24353827f16ea 0x2894028871d0742 0x1b440708181140a) (w 0x141c3d587a91436 0x1f3c1e88b7b112e 0x22d44508517101e 0x20ec43f88eb08a2))) (q (q (w 0x2dfc2b285f11052 0x273c0c740e18be2 0x203c3e783e50c9a 0x63e45088a90b86) (w 0x12b445a80e111d6 0x4dc28840e1950e 0xb24226801087cb 0x11462038698889b)) (q (w 0x8da283c40f0f19 0x20ca288c18703fa 0x1fea2b2c85513de 0x18262078397137e) (w 0x1dda307c2a70d25 0x185e0ff8aff0a22 0x187e2c588bf054d 0x7ca221c6f10885)))) (q (q (q (w 0x137c263463982fa 0x1826207860901fa 0x252c05a81951591 0x103c5b9870c8c8f) (w 0x18143bb85a11452 0x101c25c46059216 0x41419d8b7315e6 0x19442d883290c0a)) (q (w 0x181643f88eb0c9a 0x168413b83010c2d 0x185e2658b730c86 0x1ddc18e8bdb11d9) (w 0x19fc50b81670262 0x281415386970d26 0x13c41d85cd0912 0x185c317866f131a))) (q (q (w 0x1b4421284650c12 0x1ea450d896d139a 0x1f3c43f86050f56 0x145c1dc880f0fea) (w 0x21bc47588b51142 0xc7644b80e10ab6 0x1d6c36884650885 0x1d9c32384a0884b)) (q (w 0xca4212884b0e72 0x1fd43e786510f96 0xeec28b83b9101e 0x230c09d88268c0b) (w 0x18bc2e688dd1076 0x19bc25086f1034e 0x1b44383842508ca 0x1ea450d896d139a)))))) (q (q (q (q (q (w 0x21741dd86050f56 0x145c1dc8897063a 0x203c450886f116a 0x156c43f87cf0fea) (w 0x22d2070c8eb01c2 0x12b447580e1031e 0xa043c240e1950e 0x63e12a82f88277)) (q (w 0x131c22b857f05f1 0x38445b425581fa 0xc76042809e81c3 0x15fe43e80751101) (w 0x1b44320828d0d75 0x157e3c6855e8c0b 0xfa2070c0e112a5 0x27343f64609815e))) (q (q (w 0x191e08280668c2f 0x195612981750381 0x1b9a070ca8701c1 0x1802333c9f90e5e) (w 0x27f42de8a51047a 0x2f245f2466f91de 0x1404330468386ae 0x14342b24699869a)) (q (w 0xde20780368acb 0x1ac61aa890b00c9 0x26d235dc2db06fd 0x15ca378c2b7002a) (w 0x7a439485711432 0x47410f82f70d26 0x2bf4012841d0602 0x262c2f989950b12)))) (q (q (q (w 0x87e3368a30804b 0x4400a80130f15 0x1c361a18aaa8be7 0x1972388c31901ad) (w 0x2aac516871b8bc2 0xd341a587108e5f 0x1cbc070866d0e23 0x157a397c0e10cda)) (q (w 0x2bdc3ce455f881a 0x1b4435080248e6b 0xb415c40258eb6 0x47c15b42b990f2) (w 0xb2403142b7828e 0x10d4260473b86ae 0x1d1613a83768e83 0x2eb23a5c1510cc5))) (q (q (w 0x5540734757880e 0xd342f9414b8296 0x1e523c4c5e90f0f 0x9743c3478b881a) (w 0x1e4e1a4866284bb 0x1f7a3ccc40d0f19 0x1a42fa47bf8a3e 0x11642fa47c780d6)) (q (w 0x1e1e3c3865e8beb 0x6420481070991 0x23c4420440980d6 0x1f5643c87e3100a) (w 0x10ec0f6866704c5 0x199e22c841283db 0x1f6e1a5834d01ad 0x1d5e33187570f16))))) (q (q (q (q (w 0x130c0a8834b01ad 0x384331875711a6 0x1d5e0708a030e5e 0x1efc483821b03d9) (w 0x1e7c50d8773126e 0xe144f984190f3a 0x161430085ff116a 0x7b645788a90b66)) (q (w 0x2441a6814706ed 0x5e416a8301053e 0x1e7c49b865701b6 0x24043b887731436) (w 0x132c26184c107e6 0x1df4300826103da 0x21740e184ad075e 0x22bc45485850b66))) (q (q (w 0x280c45080db916a 0x1cbc2b080e10eae 0x14c4244803483db 0x1f3c3ff80358cde) (w 0x1e7c4508517101e 0x164431f879d139a 0x24dc098828102fa 0x18fc450879d1436)) (q (w 0xa7e39788af0b22 0x132c14f85f11075 0x17a42f580d70b62 0x22d442e81ed01c2) (w 0x273401a86a6853f 0xc04320879d0f3e 0x212c13a82850a22 0x1ddc580805902ce)))) (q (q (q (w 0x3dc0a784070aea 0x2c1426184c10202 0x1f3c45a8591053e 0x158442e88af101e) (w 0x16c445085170e5e 0x17ac06b834d0262 0x282c07081ed0bd2 0x17a42f580d7069a)) (q (w 0x36a01ac1ed01c2 0x3842b08035150e 0x132201ac8a10e5e 0x20ea06dc4c10a6a) (w 0x1f1c34c41ed857e 0x178418c8786853f 0xd416ac6690cb6 0x220a1c2c0350c4e))) (q (q (w 0x1962288c87b0b86 0x28ac4b288ef0f5a 0x17c64af88528a6b 0xee43d484250a69) (w 0x220c28884f1134e 0x1f0440287e310c6 0x1096515887710a6 0x220401a83850aae)) (q (w 0xebc3b3438590f2 0x189c01a451192ca 0xd21c2c3850a6b 0x156442981330c52) (w 0x189c01a838511f2 0x18a40994385806a 0xe161c2857e8cb3 0x1e2234cc66b12f5)))))))) (q (q (q (q (q (q (q (w 0x19ac32f865b0696 0x1d5e1c280351106 0x207c42083af0b51 0x1a6432d85b110f6) (w 0x220c3ab8a2b0cd6 0x218a2d4c035070a 0x196c2d8887b0a22 0x220c3ab8a2b0cd6)) (q (w 0xd42d4855d070a 0x15fc44143859102 0x16a64f488768a23 0x1a6607485b31159) (w 0x182601e80670c11 0x1ed23abc4350b5d 0x189c1c24787857e 0x189429a8879006a))) (q (q (w 0x1d7406f4035806a 0x14d6216861a870b 0x4a609681290701 0x1392096c4350a69) (w 0x2f8a094c12d0252 0x1964429412d85ba 0xd4096812904f6 0x186221ac6730c52)) (q (w 0x103410a861b0aea 0x2f8c212827b080e 0xca43d844259102 0x220c5f1827b06fe) (w 0x22044298281060a 0x3ac21284a703a6 0x18a45a584c30982 0xd4339863b086a)))) (q (q (q (w 0x18a4096887710f2 0x2cfc1f8412d8a22 0x4b443c4425967a 0x1542138ac0825b) (w 0x4400a8b470cce 0xb5616a812c886b 0x3ac264845904b9 0xca432d8705104e)) (q (w 0x9763358b4b0cbe 0xc1412e879714ad 0x214c0968b4b05aa 0x21f43da881e825b) (w 0x4b4440425d905e 0x252c5208032825b 0x1eac24384890b2e 0x1bec4e8873f11de))) (q (q (w 0x23a2019c5170dee 0x17c440a897313a6 0x220c43b882f1082 0x14d6244899885ab) (w 0x85630d87810429 0x7ca096c6250259 0x13c453140838106 0x17c616d89f68b2f)) (q (w 0x2d9a32cc41713f1 0xa04526466780da 0x1a6629786988ebb 0xa52358c5eb0d61) (w 0x1a45cc42958502 0xc5e19f83168f13 0x2bb2039c07304c9 0x9c304426589f6))))) (q (q (q (q (w 0x1e2e56d8a4a8c13 0x11323d8c4a51021 0xc5412a444d820a 0xc563e087d484ab) (w 0x63208aca110229 0x17ec34c418d8636 0x1a660ac87888637 0x16323c4c0470f61)) (q (w 0x8c302458d8b92 0x18160b0837e8b93 0x271a096c12d10fd 0x14923d8c487077a) (w 0x2ba3dac71508e6 0x16cc43d442f885e 0x55c0a6847e8f8f 0x11c2ae892d0a0a))) (q (q (w 0x19a438d447f894e 0x13fc28085f30696 0x1e0c5ae85048fab 0xb54099827b0ab2) (w 0xb5614387d50ce6 0x1e0c28281590c09 0x1f54099827b0ab2 0x2a22302c2df0ce6)) (q (w 0xb523eac2df094e 0xb5642982870c0a 0x1dcc29a87b50f7d 0x1e743cf8a1b0d4e) (w 0x161c2d487d703de 0x21f4440830513e2 0x21ec14087e30f82 0x19742d885eb0c4a)))) (q (q (q (w 0x19ac42985f30696 0x16a628084ff05aa 0xb5444186250afd 0x4b643c812d0b52) (w 0x1f630c807d0c25 0x1e0c28281590d21 0xb5633982dd04f6 0x4b643f899d0259)) (q (w 0x2d2a2bfc9e113a9 0x93c0e0412d825a 0x197a2d4c1e703c6 0x1c6a302c66d0e22) (w 0x181418c8a2d0fb6 0x4b443f46058cda 0xca42d8890a825b 0x1d5a348c6510c9a))) (q (q (w 0xd54341471183f6 0x1d5c17a857c8d07 0x17a446884c903f6 0x1c6e27f8aad081a) (w 0x814358840f0b01 0x103c09046b18bd6 0x1a4280873b0f07 0x1f4239dc10315aa)) (q (w 0x1cea358c6b1020a 0x296c24147b586ae 0x17ca241c5b308e2 0xc64341c683134a) (w 0x14c20b9c1730cd2 0xe4a18cc3bd0716 0xcec105438b877a 0xbee25e82fa8727)))))) (q (q (q (q (q (w 0xef62d7875711e5 0x1cea25ec51110f1 0x144635880131792 0x12f2334c2cf1651) (w 0x1ac4341473b8c4a 0x189439d866b0e36 0xb44bf4683825a 0x210238dc87b1106)) (q (w 0x21f4440881f0486 0x20143f18043105e 0x19a431282e510f2 0xa7c32e84ff0efe) (w 0x1cec33583430cbe 0xa7e314812d0d06 0x2e7c2ac82d512c5 0x167c2288bab1546))) (q (q (w 0xad425c805500ae 0x4b419e82cf0566 0x6041f189a688a3 0xcdc3ad87ad1426) (w 0xc543b388ef139a 0xeec1dc8033132e 0x20143e088630f62 0x13c415f85170fc6)) (q (w 0xce420827f10ee 0x6044eb890f07c5 0x1d6c47787ab1426 0xae437b86fb13a2) (w 0x13c413f80330faa 0x220c4208517057e 0x21dc4178881103e 0x1f0440287e30086)))) (q (q (q (w 0xa7c2288625025a 0x25fc441403390f2 0xacc0ca887710f6 0xcc096833d059e) (w 0x10c38d88768303 0x21e4019812d0302 0x18a414f812d02e6 0x44e08986428067)) (q (w 0xef2096c2fb10c1 0x8c40c94173846a 0x13245a484c28303 0xfb421580ae853f) (w 0x162443d42b987de 0xbf218ac64105f7 0x25c418a418f831e 0x11460d781e487c7))) (q (q (w 0x484105842703b5 0x1ac034810300c6 0xf8e1f1864c8ab3 0x19a6034806b0f05) (w 0x40c1648ad500c5 0x1ef41bc46698cd2 0x7dc17380648d07 0x6420fbc8ed0402)) (q (w 0x29b432846fb8466 0x1cee28f85708e37 0x1e0e2a1845d0a89 0x1f4622c84550a81) (w 0x1dfe2a2877f0a81 0x138c2d181ff0259 0x4b6270831f11c6 0x1524345817503b1))))) (q (q (q (q (w 0x5d40ec854689c3 0x226a0ecc543036a 0x16d443d44e3953e 0x1a2c2f385f28fab) (w 0x2e4434547d78796 0x1f8e00a87d68fbf 0x54009803d0fbd 0x1f7e16486691222)) (q (w 0x1794582890b00cd 0x89c26047f991da 0x1c42113c06d00d6 0x1f5a096c8e7025a) (w 0x1e6c03285450f86 0xc4c530803b007a 0x23b40198b051706 0xb9a189c4c30206))) (q (q (w 0x64a0fbc1f706da 0x1acc02b82e78086 0x7dc59884130c52 0x130c0818313071a) (w 0x7de47680330982 0x154c5bd8aef0a91 0x1f441ff84551372 0x21ea189c06d08b2)) (q (w 0x249c43b887d1352 0x220418083150f2e 0x2cc418984c086db 0x23b40fb87f9044e) (w 0x15443f141f78066 0x19a438887df1222 0x7dc01986250592 0x6c413781e0844f)))) (q (q (q (w 0x286c0c883e105ba 0x21ec440898b0f3a 0x21f401785328627 0x18fc3d0875510ee) (w 0xc4c2a888831102 0x2cc42ac80150c52 0x7dc0fd8bcf0996 0x89c01986250592)) (q (w 0xbdc18882e68627 0x7642fb88f504ae 0xb9e019862503f6 0x138417b82570bed) (w 0x154444183cb06da 0x89c189801b05ce 0x7dc01986250592 0xb9e1e488ca844f))) (q (q (w 0xc460198b31167a 0x1b54189c36d1105 0x18cc1bc43e18c4a 0x1bc56882df07ff) (w 0x1e0c2a9807b0626 0x1b4096831107c2 0x7dc0fd822700d6 0x1be01986250592)) (q (w 0x28a43cd80fd1255 0x4b616487df0ba2 0x40c3bf83950079 0x15120fbc4c10986) (w 0x1f201dc03b007a 0x541e282730bba 0x7dc0fd85590efe 0xcc2a5812d0076))))))) (q (q (q (q (q (q (w 0xee33986250592 0x4c005c1030015 0xcc2a5803b130a 0x2dec3a086108077) (w 0x113c03386d50ce6 0x1e0c3e885410792 0xcc2a5803b0bb6 0xee03786250592)) (q (w 0xf62b783ab0c9d 0x1dfc49e88070a85 0x113403187d680cf 0x1c442728b0b0256) (w 0x13242618427081e 0xcc2a886250076 0x2c1438888d680df 0x40c08282f50fae))) (q (q (w 0x1544312803b00de 0xcfc033838d0066 0x1be01d80330682 0xec03783411711) (w 0x103438884c080df 0xc42095c03311ce 0x189409584c9020a 0x1154401412d80de)) (q (w 0xcf409684590fa2 0x1bc036803b0066 0x7ec17a8b08825b 0x7de31484c10992) (w 0x138a0fdc5e51211 0x249c327865109e2 0x220c440863f0f2e 0x1f4426084cb179e)))) (q (q (q (w 0x14ec23042278066 0xcc2a981f70a7a 0x14642da803c83ef 0x7dc1f9887d10f6) (w 0x4ac5e782271106 0x4b40378329167e 0x7ea037c03b0c4a 0xd04033412b881a)) (q (w 0x1bc01d80330a96 0x13241e48646825b 0x4b42ed87d10a82 0x7de019806f0a96) (w 0x18ec17e83850951 0x18641b3836306be 0x12c06786290ce6 0x6b40db8175170a))) (q (q (w 0x176c3c189790a82 0x6c4c2812d00d6 0x152c01d81f7002e 0x1e5201dc03300de) (w 0xc5a025c79b081e 0x1382037c1930462 0x5c03483410bee 0x1f5443e412d8036)) (q (w 0x94c12b85428327 0x944127854283ef 0x89e1c982fe83f7 0x160425f8173031d) (w 0x5ce48885e7040a 0x63e22d845f0a81 0xcc01d824f8a0a 0x12fc20181da84a3))))) (q (q (q (q (w 0xb26173850483b7 0xdb45a78b8f0375 0x414441850517b6 0x154c01d82c91662) (w 0xcc12885ab001e 0xe3403786b28593 0x21f435c881e80df 0xdb4577832912b2)) (q (w 0x1b45a781b71106 0x18cc5a5863700de 0xec27386290592 0x189401982510aa6) (w 0xb3c17983fe80df 0x16043de83bd067a 0x117c47387990376 0x5cc2a98b4f08ae))) (q (q (w 0x11c434342518c4a 0x5cc12885f28593 0xec0378625049e 0x4ac00942518066) (w 0xec019817304a2 0x1a64037c06f0c4a 0x206c0ec412b8076 0x1ac2fb801b025a)) (q (w 0x564019812b00d2 0x1932095c03b00de 0x16c4440888313ce 0xef404b85790996) (w 0x12e419d8301080e 0x4ac31284e7061e 0xec03781590206 0x1bc2a5824e80df)))) (q (q (q (w 0x89a04bc0330076 0xf8c440412b80d2 0xc3c2d883011106 0x1894273812b03b2) (w 0x40c0ac854b031e 0xcc03780970076 0x174456a8a828257 0x40c0348b5d0256)) (q (w 0x1bc2a582d502b2 0xee01d80970066 0x1be2f683c90a81 0x211a04bc35516c9) (w 0x6c00983cb0bde 0x2df427f85f28257 0xcc33583431002 0x1404400412d8076))) (q (q (w 0x1022096c03b025a 0x49626484c1024a 0x5ce3e883950efd 0x7660d982d30d19) (w 0x237a127c3cb0efd 0x1f4426442518bce 0x1404570418f831e 0x13fc4a042d38cd6)) (q (w 0x7e4134825e85cf 0xbce0be853484d3 0x157a17ac5b30e2d 0x24da187c4ff0bd2) (w 0x1df451e43119436 0x140400a4313875e 0x1ba415c431789fe 0xcee1ac885e8573)))))) (q (q (q (q (q (w 0x4821afca330a8d 0x1404127406f80de 0xd0c00f412189fe 0x10dc5bd82f6803f) (w 0x48418b817303ee 0xd0c1e785010b56 0x22d2127c62b003e 0xd7a1b1c8a90b12)) (q (w 0x140412785d90cda 0xb2445a424f89fe 0x2f3c4378897115e 0xd7e0b08a068593) (w 0x17b404b800b01ad 0xd0c12786271446 0x93e08180d68017 0x13fc28082490efd))) (q (q (w 0x5ec03742498016 0x2c1248097113e 0x136c25d82108017 0x74402c406f96e6) (w 0x16ac21b8b7b04de 0xe5426380fd15be 0x159c2f783cf037e 0x189c1aa806f0016)) (q (w 0x1bc1e5854880df 0x159c27f85ef0362 0x189c516800b0c4e 0x2b5c0df831680df) (w 0x159c03782f1001e 0x1be27f800b0c4e 0x40c51185ed01ad 0x189c03780970986)))) (q (q (q (w 0x8462d882c883a3 0x74426584dd1446 0x35a037c62700de 0x17b415541d1845a) (w 0x7460e8812b035a 0x1764597866d1469 0x1c3428084ff00de 0x2cba005c00b00de)) (q (w 0x2cba037c4ff0a02 0x1bc2af8a6f06ae 0x2e00585e30d62 0x752116c3691169) (w 0x14c08f820f0696 0x64263810715a6 0x159c0df83cb072a 0x17bc27f85010256))) (q (q (w 0x28b20dfc00b0c4e 0x22d20dfc1bf0c4e 0x21bc44b88af071e 0x132c26e81d5979e) (w 0x189c27381bf041f 0x2174494883a837f 0xaf445488b51052 0x6c408f88af06ee)) (q (w 0x150c315810715a6 0x11f40fd84c70c5e 0x19c00c831702e6 0x13fc00581210efe) (w 0x41e0df86270a02 0x217442587871075 0x41a08fc8b51052 0x41e31384e7041e))))) (q (q (q (q (w 0x41c090c66d15b9 0x2d92083c627145a 0x440e841738696 0x159c173865f02a2) (w 0x11c41828716837f 0x22bc45a885d1076 0x7465e7886f112e 0x115406f81d70a91)) (q (w 0x24424c8b2f0956 0xd341b2836b1752 0x7442d886630f26 0x18bc0b9862b037e) (w 0x130c31385670016 0x24608384c102f6 0x1b844fe8263133d 0x16dc31f8a170f3e))) (q (q (w 0x22bc45a82c909e6 0x203c43788a9112e 0xd3437884390fea 0x137c2b381c30cc6) (w 0x2f3c26d8b730426 0x5cc00584cb03aa 0x189c083809109ba 0x24426584dd0422)) (q (w 0x2460838a210c4e 0x6fe261815100cd 0x9d41bb81cf046d 0x13043e881be839f) (w 0x16c42ec81d0837f 0x18bc31581bf0cc6 0x189c04881070016 0x3ac317822c837f)))) (q (q (q (w 0x232445a41d18992 0x1f440e841d5915e 0x189c0b9834d0a8e 0x196c33686630652) (w 0x137404881070016 0x189c1644091837e 0x132c04885b10bb2 0x1dfa048c1bf09ba)) (q (w 0x864025410784da 0xf2c3158019081e 0x1bc0058627020e 0x4ac04885e30f22) (w 0x1bc09084ff0a02 0x2cba005c0910bc6 0x234c261817302a2 0x2cba025ca6f0bc6))) (q (q (w 0x2dcc3cc8173069a 0x12c083c5e314de 0x2e048800b0097 0xbe2048c101053d) (w 0x120c450412196f6 0x21bc4548897115e 0x189c005862b179e 0x8045e482f68257)) (q (w 0x8cc30a41bf8026 0x1f20e8c27703ce 0x7ee2f0866d04e6 0x2c313872f01ae) (w 0x4ae095850109fe 0xd0c107c66d0cbd 0x22bc2d983128423 0x228431588b50c0a))))))))) (q (q (q (q (q (q (q (q (w 0x189c43788a9112e 0x17d2095c12b0016 0xd3410742198892 0x354038420f886a) (w 0xbba06ac513026a 0x14843d84135848a 0x12842dd80d4846f 0x1e844b685fd0eaa)) (q (w 0xf5c1e0879d0f2e 0x11c42b584d70776 0x16ec3c7851281ab 0x17f43a983070942) (w 0x1c8439386d112d6 0x18bc41d42458e46 0x1f3c273824501aa 0x18ac45a880f0fea))) (q (q (w 0x1ac442e83bb0472 0x2c450812b145a 0x189c437889708e2 0x22bc39781fa81ab) (w 0x2c3138a2d01aa 0xd2c33140d589fe 0x8ec42441fb8bd6 0x103409284db075a)) (q (w 0x354095800b11a6 0x3dc5148990824b 0x2c1426084c3080e 0x18ac3da80d68473) (w 0x4ac31386b1061e 0x4ac0fd80d68477 0x8ec092862701aa 0x3543a584c2824b)))) (q (q (q (w 0x16942c88a58848b 0x22bc44b82450b62 0x228428b812510de 0xbba122c00b0c4e) (w 0xa1410b8309021a 0x212c36d88dd0a2a 0x1c143aa87931186 0x1e842d885bb0b7a)) (q (w 0x18fc343839f0f2e 0x22d42c88af903aa 0x132c5b984dd0426 0x4ac2b48517048a) (w 0x203c3fa87cf01aa 0x2c450823b10ba 0x21bc457889708e2 0x181409281310c4e))) (q (q (w 0x94c0ed400b8c4e 0xe941e28549072e 0x294252849881ab 0x158402483ea821b) (w 0xfa40238560824b 0xe5a095c7f107ce 0xf742a141d5878a 0x19434581b503b7)) (q (w 0x255c24c81d5036b 0x49421184c68477 0x189c15d8b0f158a 0x155446f42458016) (w 0x107420c850c8493 0x9ce1ca87f084db 0x9de28c82f30275 0xa16239890d0cb1))))) (q (q (q (q (w 0x9240df81810d65 0x1e7c4ca42ab8eee 0xbe42b983010ee6 0x2bcc08281e907e6) (w 0xaaa164c5190dae 0x140427f800b01aa 0x3563138a2d06aa 0xe5c12f840304d5)) (q (w 0x18040ca83b304c2 0x1d9c3be8a510a62 0x203c2568255004a 0x22842d985850a32) (w 0x60447b8a5084ab 0x8040df88130ece 0x12b412a8777004a 0x1464407850109fe))) (q (q (w 0x161451683550592 0x35431388a10b66 0x28b41aa88b50592 0x35631388af0b0a) (w 0xe840f886df0e39 0x2944542891516f2 0x1d9c3be83010716 0x228430f802505ee)) (q (w 0x3542d885ef04ae 0xb941aa862b116a 0x203c00583d1095a 0x22bc28c8897145a) (w 0x96313883b1152 0x189c51682490015 0xe8413b871481ab 0x149c2d980810632)))) (q (q (q (w 0x1fd43e788a1122a 0xc1445785850a32 0x2042f780d48103 0x27344fe86b51052) (w 0x1e743cf87971436 0x217431588b50cae 0x28b400583d1004a 0x20ec45488af112e)) (q (w 0x17bc12440258c4e 0x20a400f885d0102 0x286c4e689fd0d6a 0x262c3ce879f0f2e) (w 0x9426584dd116a 0x22bc516800b07a2 0x189c41d88a9112e 0x22d43598914803f))) (q (q (w 0x6fc180831f0462 0x2bcc07e877700b2 0x2482012c50109fe 0x1ad43ae882903d2) (w 0x1e5c1948a1b0e0a 0x22d432b822d0f3a 0x22bc51685ef0c56 0x9442e80eb1076)) (q (w 0xe941d48a7b1742 0x22a400f83990016 0x1cb41fd40818c4e 0x1df43df873b150a) (w 0x122424383bf0eda 0x16cc37a87590eb6 0x20445085250836 0x2e84012885d0502)))))) (q (q (q (q (q (w 0x225c3fa87cf095a 0x22a445785850a32 0xe941cc86271076 0x7c53d800b0752) (w 0x137457c88b4804b 0x7c1cc80250996 0x189c45488af0a32 0x23fc3e6401f8c5e)) (q (w 0x23fc48040258ade 0x132426583f313e6 0x17b406b81030986 0x22bc04b8a230b62) (w 0x2402040c627116a 0x2be43cf8773050a 0x288a04bc51913e6 0xfcc01283010432))) (q (q (w 0x11a404b84cb0982 0x16cc1d7877d0bfe 0x18ac45a80811142 0x22bc44b85190b0a) (w 0xf4431384ad1152 0x1822040c01f0016 0xb6c33c4015802a 0xca4534802481ab)) (q (w 0x21741b48519060a 0x2f3c454883b116a 0x130c1f980eb0c56 0x20400f86270982) (w 0x11541ca829e804b 0x98c23486028303 0x19fc2d886e50d46 0xcac19681ef0cc6)))) (q (q (q (w 0x1f3c1b4875d0652 0x22bc454880f0fea 0x2ec20dfc85d1076 0xf9c2b984a505d2) (w 0x13240c083f30846 0x122424381bf01d6 0x2dcc109884b0276 0x217445a8897179e)) (q (w 0x1dcc4fe89d10a32 0x15543cb87050f3e 0x1e7450d86b51052 0x9426e80810cae) (w 0x7c41d88a9115e 0x2b2209dc6270016 0x35c1f9835b01b6 0x2cb42d885ed0ade))) (q (q (w 0x14bc0b9813b0f26 0x1dcc28c8bcf003e 0x286c35a88290f3e 0x137404086570f3a) (w 0x20ec45488af004a 0x10ec04b401f8c4e 0x22842d987bf05ea 0xc143cf8773003e)) (q (w 0x20ec45a885d0cae 0x13745e788a9115e 0x189c25680250996 0x7e040800b07a2) (w 0x1614315868f0cad 0xe6445488af0a32 0x18bc0408627003e 0x963588a2c803f))))) (q (q (q (q (w 0x2d32040c01f0c4e 0x1641018a1d0466 0x2ac20784070f36 0x129408684990476) (w 0x4ee20781d4812f 0x94c0fb85550f6d 0x5ce4ab85810932 0x33448f81b903b5)) (q (w 0x60624981b5012a 0x1e6c02983bd1439 0x6c417140298052 0xcec1a5837704be) (w 0x1e8c0fc8235045e 0x29c04788fb00b2 0x101c0c084990052 0x189c04b8173097e))) (q (q (w 0x204315850109fe 0x7c2f1806f0276 0x4aa014c62f0016 0x12644ab840f0846) (w 0xd2c134408f894a 0x2a9c03280a700b2 0xf9c09281dd03ae 0x101c211827307d2)) (q (w 0x13fc2498957081e 0x204014808f0a02 0x7c2f586270016 0x61c0d48aa6812f) (w 0x103c203806500b2 0x20f2032c7dd098e 0x14c3ca85af081e 0x9cc1f540a780aa)))) (q (q (q (w 0x131c2b080490846 0x4ae05387dd00ca 0x22d459186c10eb9 0x160c0f4883b10ba) (w 0x3ac25f80fb0b02 0x17ac31380cd012a 0x6bc58740fb803e 0x9142178aa28277)) (q (w 0x3ec1ac813b024a 0x4ac00b80190fe2 0x140427f85eb012e 0x204014808f0c56) (w 0x28b4313800b003e 0x1e42014c62f0c4e 0xa400f8a2d0bd6 0xf341f340298c4e))) (q (q (w 0x144402580350103 0x234c252810d0c12 0x108c00f8407160a 0x23e005862b0982) (w 0x7c0fd88d3049d 0x25e01484c30c4e 0x164452889eb1645 0x20ec42e88b51142)) (q (w 0x16c40bb8195115e 0x164331818703fa 0x9c00980f702a2 0xd41e683eb024a) (w 0x2c1446980970096 0x18ac2608423080e 0x23c313801f03f6 0x12e00580290986))))))) (q (q (q (q (q (q (w 0x7ec025810106b9 0x18bc01484c3003e 0x23e0fd801e8097 0xc3c28887b50029) (w 0x22ba00ac01f0016 0x10345a34097823e 0x145c39a40f780d6 0x3ee45a88a10fee)) (q (w 0x40618787b50021 0xf3428385b101f5 0xecc3138b730996 0x2c07b80af07ce) (w 0x13740478015006a 0x7c014810709b6 0x4200ac04b091e 0x7c3318799069a))) (q (q (w 0x17a4057808081f7 0x64080803501f6 0x2c047848f002a 0x41c26e84db16e6) (w 0x18bc00f80290096 0x1e6c1ec8982802b 0x13fc2f1868b00de 0x24fc41a40298a02)) (q (w 0x20ec42e88b51142 0x77c3b58788806b 0x3c2b085af0466 0xd2025c3a9074a) (w 0x80c2f5857b0b06 0x12c15c80270026 0x125c248850109fe 0xe94014862b004a)))) (q (q (q (w 0x7c00a83990016 0x12415c40278c4e 0x17ac05380650ac2 0x12440128027145a) (w 0x1404014862b092a 0xe9400f862709fe 0x1a2a012c00b002a 0x234c12c8067016e)) (q (w 0x7c0838a6f0bc6 0x9e00583a9074a 0x22bc45a85910069 0xd618780f68053) (w 0xa2009c0130eed 0x18ac0fd80130f6a 0x189c0128027006a 0x541d28399003e))) (q (q (w 0x2dc2a440138016 0x15ea012c93d00ce 0x25a007c00f03ee 0x8a412f81b10372) (w 0x9400785af045e 0x18ac1cc8028801f 0x1ac42f5862b001e 0x189c27f85010022)) (q (w 0x2c00a83a9003e 0x2304261400f8026 0x3c24a81fb11a6 0x18bc00a801f0026) (w 0x28b4008c21f001f 0x153439740138c4e 0x4c108800e802b 0x9604886f0803f))))) (q (q (q (q (w 0x83a013ca0f001d 0x7c013800f0bbe 0x184a00fc0130022 0x8e40a9402784f2) (w 0x44009800f0ba6 0x4600f88d30c4e 0x2dcc514866d004d 0x189c00a801109be)) (q (w 0x3c00f85d30016 0x3e017887c8017 0xc8411a8127064d 0x461bc837f16f6) (w 0x2b72009c00b10fd 0x2c00980330cd6 0x7e2a98250802b 0x13fc28080150be5))) (q (q (w 0x13cc4db40278016 0x17c40b881c08053 0xd60ba81ba805f 0x5401389410be5) (w 0x19ac009800b0066 0x2e00982d30026 0x1aea009c25d10a5 0xd4c32f401582c2)) (q (w 0x12607981f2804f 0x12e2d087bb0c25 0x2b9a032c00b1105 0xa5441d40678b6a) (w 0x1214006406f90ba 0x8f410d8b12801b 0x27b424f408182d2 0xf3400c80ce811f)))) (q (q (q (w 0x6240d581e28123 0xe601c8097819e 0x70403680690121 0xc845ce80588123) (w 0xfbc1f681630856 0x29e16d8047122e 0x9bc0f2893d06ed 0x702057c06d00d2)) (q (w 0x2bc0f283770562 0x1294253887e816f 0xc843a2805881ef 0x2a41f783ed0856) (w 0x5840318917078a 0x2d6407b80c302aa 0x18e2aa82db008e 0x28c2298945019d))) (q (q (w 0x1dac1e380a707de 0x11c2aa897500c6 0x2da031c0f705b6 0xe8c190805904ea) (w 0x9bc22840b78292 0xf0c3b580cf0187 0x25c0a480b707da 0x11c05180a901b2)) (q (w 0x25e03180f705b6 0x7940c481af0121 0xb6c023826f0be2 0x24607b80a700c6) (w 0xd9c1d486610979 0x79402c827b06ea 0x18b42d481c10316 0xe41f88017018a)))))) (q (q (q (q (q (w 0x24b41e1845d089e 0x29c0b180910ed6 0xb6c0238097122e 0x16a201cc06301ee) (w 0x18c0638047053a 0xb6c01c8161122e 0x6c59a409181ee 0x1ac0b082d90122)) (q (w 0x18c07b80470072 0xe600580e08037 0x6e3178a670035 0x18e281800b0a09) (w 0x21fa048c0451101 0x11c16d80e5015a 0x3dc1438b4b0036 0x11c01781e48037))) (q (q (w 0x6b40c8402f85b6 0x9ec16d8ba30be2 0x159204bc0470036 0x1b443aa8881008a) (w 0x221432887a90f5e 0x118c53c8883004a 0x640ac832907d6 0x14fc1ed81d0804b)) (q (w 0x37c0588b71004a 0xd041a68671094a 0x73c1c0814b02aa 0x14c11982250462) (w 0x1ccc0b08b6f012e 0x9ec5d185f1035a 0x11c16d89750036 0x960ab80628037)))) (q (q (q (w 0x126a04bc55303b1 0x1ada051c1830b22 0x294a053c4cd0afe 0x22e2054c8830016) (w 0x126c48240ad91fa 0x2de57a89648163 0x13a4427800b1085 0x17142b740c589e2)) (q (w 0x189c2f940cf87ee 0x37e313803281b3 0x38655d84f90e79 0x3ee54a80710a1d) (w 0x14da06bc0d901ad 0x4064ad85cb088e 0x2c5a083c5910d6d 0x1214259410d808e))) (q (q (w 0x4963e3887c823f 0x1942095c2db1265 0x160209dc64d0496 0x4642354149953a) (w 0x5f40038acb0526 0x13e44b786f88233 0x1be448d8aba8297 0x1ee111807a82a7)) (q (w 0x115c5a78b811205 0x176c3368a09163a 0x17742ed80d682ab 0x6cc2a7874882d3) (w 0x5ce2ba854082e3 0x22ba0a5c4850295 0x38444641778b6a 0xd0406b4181916e))))) (q (q (q (q (w 0x17942f380d6830f 0x62e0218a9c8313 0x5ca0c8c00f0a19 0x2b3a0b9c4290822) (w 0x35a0a4c5e30292 0x29aa0d7c34d0696 0x81c17e41b18a42 0x6ee27589e4836b)) (q (w 0x251a0c8c19110ed 0xe7446e41bf8596 0x10f42ff41cf8cf6 0x1b1431f41d18b76) (w 0x17542eb80d683af 0x76e4f089c083b3 0x223c05681dd8d6e 0x18a056c8b91136))) (q (q (w 0x56403141df88be 0x13c4005883e83df 0x77c32e41f99062 0x7ee3358b1883bf) (w 0x35a04ac0951565 0x28fa0fec5e90bd6 0x220c00788410326 0x64e52f885310fa)) (q (w 0x1ea436887cd1101 0x299444180410fc2 0x18a401d8881012e 0x806312800b0066) (w 0x25f41bf815101ad 0x4a426184c103a6 0x19cc13d8ae305aa 0x1894005820105ba)))) (q (q (q (w 0x4aa100c0330aa6 0x25f415b80d702a2 0xb5426084c315c6 0xec339827b0252) (w 0xcc2a982e10016 0x25c0c9887c8253 0x4a4019800b0076 0x109201dc6250402)) (q (w 0xec02384a708fe 0x804312800b0252 0x211201dc0330aa6 0x5fc29640c5818a) (w 0x5fe313803a8253 0x123407741938ac6 0x19dc028816509da 0x1c5438e86d9142e))) (q (q (w 0x9fc0c189b081df 0x664080807282cb 0x1d9c3d481c90286 0x1ce0cd86d30dee) (w 0x222a080c4cd0375 0x1e340a441438016 0x13a40a18bca8293 0x35c2f289788287)) (q (w 0x66e42688188333 0x3620ddc2510331 0x196c32f85e9069a 0x22ea06cc66b145e) (w 0x5c06441c9808e 0x5e00b81088193 0x2aca00cc0190211 0x414559407f80fe)))))))) (q (q (q (q (q (q (w 0x2960528ab2820b 0x2aca050c0a11565 0x3e455940ff81fe 0x4262f1857881f3) (w 0xe2067c51f019d 0x178c0a441938326 0x8062788b268293 0x8320e8c51703a1)) (q (w 0x73a0a2c13f028a 0x19f4293852502fa 0x80e3138852839f 0xb2c1bc420d90ba) (w 0x90450b420f8692 0x11c44d08607087e 0x8664938a408423 0x133427487370939))) (q (q (w 0x88e27d8934843f 0x19420f7c45703dd 0x110430a41418282 0x2a72112c54f04f6) (w 0x14a2025c7490096 0x172c552422982fa 0x53c00c422d92b6 0x53c00b40198126)) (q (w 0x251c46780178032 0x660c682c7067a 0x24e1a2834701ad 0xbea0c6ca7d06c5) (w 0x634117c3630c4e 0x8c60b48614831b 0xec11ac1330405 0x8e60058629025a)))) (q (q (q (w 0x8ba052c0a501c9 0x1ea42cb40e58c7a 0x8ee19e82b2845f 0x1e743d5890f0b19) (w 0x91615f8b4a847b 0xc0418282f70405 0x92e26682708493 0x20e04f80070105)) (q (w 0x45c37084f30421 0x86c12086fd04c6 0x27f43aa85ff0c0e 0x846238879f0f42) (w 0x181c10d82410df9 0x24341fe42418bfe 0x2b43138064849f 0x154443988b90b0e))) (q (q (w 0x22b4459831b114a 0x22c42d988aa80cb 0x18a41da40ad9146 0x41c3ce8a1b0762) (w 0x208c005888700ee 0x3a42ae85b3114a 0x20da128c551015a 0x1e7450d89df0c52)) (q (w 0x20940058889020e 0x1dc2a8889d0aba 0x2b40748251115a 0x3a63648bcf0aa2) (w 0x94643485b310d5 0x2be4464839f0421 0x1dc2668211820e 0x1f1440587eb110e))))) (q (q (q (q (w 0x84212aca2b04a2 0x203444480770fca 0x9542d987ef0f92 0x28ac2b181930386) (w 0x1b2412880ad179e 0x16d4364407781d2 0x47e385811e815b 0x41a0c9c62710e9)) (q (w 0x1bbc0c984cd03b6 0x1ad45a541db8d92 0x219c083879d1436 0x3a40ed886d10ca) (w 0x29f403b85530eca 0x1f940ee889280ef 0x22ac453886b1112 0x1de5e780e900ee))) (q (q (w 0x2b6056862710f5 0x189403b800b00ca 0x1de313884080cb 0x3a6313812510f1) (w 0x49632e8b530cb5 0x189c44181db8cd6 0x2b42d8806501d2 0xd441a780d680cb)) (q (w 0xc443ce40ad85ee 0x41c43a40e9820e 0x1ea436888771102 0x216c41c82b483bb) (w 0xe62a780388423 0x2ba2128c389152d 0x1b441e042558a9e 0x2014313880e84b3)))) (q (q (q (w 0x18f404889ee84bb 0x12c2bd425f8da2 0x21f42e886730a96 0x2c8c2c183c1062a) (w 0xcc368830505ca 0xb044fa404b84be 0x12e313804a84bf 0x18c0f484570af9)) (q (w 0x197419481590722 0x249444542698cb6 0xc145918591112a 0x1c1c134426b8da2) (w 0x2c8c07285d30b06 0x19b4005826b0da2 0x1d72134c00b04d6 0x9ae2578a7702d6))) (q (q (w 0x9be3fa87cf118d 0x2b92138c2170721 0x2c8c383828104d6 0x9ae36883050c86) (w 0x1a6c35786dd0105 0x12c45740838d0a 0xa9c041427384b2 0x8412e87070502)) (q (w 0x190c08d8b230842 0xc1414c86d1060a 0x2c8c07285690dd6 0x183a041c2810da2) (w 0x20c04c87f50f66 0x84025825d0e7e 0x190c08d8b230842 0xa0418282990da2)))))) (q (q (q (q (q (w 0xa9c34240838dd6 0x2c8c210825d0d5e 0x9de36883050c86 0x4c426187e700c5) (w 0x3ac25780f3111a 0x9e634286bf0996 0xefc3d589cd0a71 0x172c30e805f164a)) (q (w 0xa142568180850b 0x7cc51d816d0b96 0x1b7413c82ed0eba 0xa9c0b8869b1142) (w 0x1fd445b884b1052 0x27c16080d30586 0x15a4041808504ee 0x12c12e870701ca))) (q (q (w 0x9cc0108a1f04d2 0x190c08d8b230842 0xa0418282990da2 0x9ac34b40218dd6) (w 0xe403c408389a6 0x8c12e80828073 0x88418286430842 0x1e601086d11646)) (q (w 0x3cc043814504bd 0xa1c1728a45011a 0x1a1435f804b0e0e 0x190c210822104ba) (w 0x8c3688b23060a 0x1fc13c40838042 0x5f44ca803703e6 0xb2c0f081ab06c6)))) (q (q (q (w 0x9ec39f80831096 0x1b740c188290a46 0x12b401c8a050d36 0xa0440b8967112e) (w 0x8c0bc825d0e0e 0x132c01082210b06 0x2c8c18286430842 0x22bc368804b0c7a)) (q (w 0x1a0201bc2590096 0x1cfc36e8489090e 0x1b444ca852303e6 0xe611080230e0e) (w 0x1fa449289950091 0xe001805b000a 0x3cc02e813d04e1 0xa044ca81f3011a))) (q (q (w 0x1b7434286bf0e0e 0x108412e80230d36 0x2c8c11083050c86 0x3ca002c0210da2) (w 0x5ac17582ef0666 0xc03c8005000e 0x1afc36e85230e7e 0x1c1c14086850d36)) (q (w 0x84110802304ba 0x2c8c18286430842 0x1fa401c40038da2 0x135c088875d02d6) (w 0xa0459186430006 0x8438386d1060a 0x5ac25780048007 0x843838391104e))))) (w 0xe636883050c86 0xc36881a71135 0x4984d2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1878070871990951989),(2,1032479775016657870903520280604),(4,15089733908562725355524),(5,2089179),(6,1540284404982013977),(7,131955624050769),(8,77380550681814691420242096),(9,72543371434133501344981048),(10,9445588746436856766617),(11,119857237680279),(12,119859318284469),(13,72846340961476386118508697),(14,209464213725252),(15,1121525515335098537),(16,1878069768050090020),(18,14966964375),(19,1153061707239088311),(20,1540284404378034207),(21,12080996517),(22,954863187835805735),(23,574473698879455158262861996185),(24,285878490688016073626736040033316445072090396727754756),(25,136904634491092),(26,819750801170038951),(27,15385269174444503818293),(28,126035128754676376743092252),(29,1121524964774281385),(30,38387453542908282603651134),(32,14228119647),(33,14228611241),(34,119860995530845),(36,1878069768050090013),(37,1878137942200246325),(39,188022797180995),(40,15089778950057228369924),(44,13691617436),(47,237712598388855283939478208516),(48,14942214005766452543494),(49,14966964382),(50,136905305702511),(51,1630372891680661578),(55,74960263815619088436625428),(56,23575750731575332442406918),(57,566250962322759596926608412179355490615302),(58,69827377897575),(59,16711598134),(61,1080961229026320552),(62,77380144857964063674138800),(64,459394102711345189),(68,119998506065966369440251928),(71,194070111207446),(72,138553096568925),(73,13825990839),(74,873787398487720084),(75,136904701305001),(80,873787398689071253),(81,127244054709397895025958953),(82,534854479429344209761427701896),(83,37783101313559912447172681),(84,14228111443),(86,927844889882189994),(87,70124634342178756970676360),(88,4612172440176251281444),(89,954862087519273109),(91,4685968447312663158857),(92,93696436745360302324047897),(96,12987070831177568460873),(97,8560118013149727498376),(98,12214591542),(100,89620802109591),(101,3219781),(102,122607761555607),(103,13355929156956256428111),(106,7969898756287098986646),(107,13825851550),(108,140204444573918),(109,999919527357005975),(111,16711991515),(112,69826371084310),(113,188022797328454),(114,15704498285),(116,4612194981816639905828),(119,2121217031292210508619400947748094243642788652831612125188),(120,10404224894390134603803),(123,14564270233),(124,873801142919995547),(125,520009945263114716914978844316451081486342),(127,873801142920011931),(128,4686036005156035502171),(130,986394983572717723),(131,1711436585461620827),(132,1148547663124029642),(134,75263602201309745218134169),(137,37782326334113491792052244),(138,3925101312243646365339898694696243487249055748),(139,12987016787982039982109),(140,51176819439514443145693861434781466628),(143,1860038329325281306),(144,112162938249370),(146,1153061708313198823),(148,563009331613106212),(149,9445818437714434064537),(150,136903896236219),(153,139650057699387),(154,52177918696914427649436388845980712978),(156,210015244001311),(157,210015244501039),(160,1720444882952380439),(161,131948912320607),(164,9408897950511454011578),(165,69825095843902),(169,69825095778326),(170,1148550411903099087),(175,1376296),(178,3984938117768413618217),(180,132507192058014),(183,126034132481866612198375459),(185,8744815164409612288203),(187,1117024657506951275),(189,13624737989),(191,136904902926505),(195,113262516986030),(196,131407411994782),(197,954857690479534247),(198,16913350765),(199,1044962121841500314),(200,12987588808363748343900),(201,16711893082),(204,8671014676764122529950),(205,767598993546580041593846227068),(209,10846928735012546469922),(210,10847144907794660253730),(215,17114448063),(216,1878057675569782834),(218,1058449279075770522),(221,8671014676764122488990),(222,1035923583082487970),(223,102816619503766),(224,1035927981531652258),(227,1117021365884412015),(228,65289410674559257953902742),(229,9445818463006825767088),(230,107605761446326966176481300),(231,65305546098163960627262069445190795268),(232,13578415989046484197455),(233,10805797016),(234,1040442578087477443),(235,37782916783066031587999818),(236,132507192090782),(237,1148554810150944999),(238,1725017210379468913),(239,1153061707306221726),(246,1116991667460038697),(247,14966939839),(248,1342104577746755623),(251,127558852403371),(252,98962556837940),(253,140204444598459),(254,140203773485214),(256,572010483688128534),(257,16711630906),(262,1523770),(263,9445881487010645278889),(264,8523323608043005337753),(266,77380144848956864285180080),(267,1342130966160039973),(268,227057674412063),(271,4612149942521428516896),(273,210015244656719),(274,72846562344937012799799465),(275,8633932013241286017178),(276,1603335347977494563),(278,14094924830806597451855),(279,1873567271155982433),(280,72846488539946319787458718),(282,1144051207033487528),(283,56631157612594),(284,136904902926548),(285,102816686727334),(286,571695480457185759645476436605634275753988),(287,1720444884227596335),(288,61146779985810572598452726305787084804),(289,2535581006037317224051904484605958),(290,136893023313961),(292,9187334326103434567733),(293,14020088499305101828141),(295,11990861072357764194370),(296,229252805451826),(298,9445818464107210006697),(302,17),(305,1369121227842879528),(306,227057674887247),(307,1369155862660481064),(308,1878141240735129653),(310,1585320401457225797),(311,614041835974208503625103327248),(318,116560313516069),(339,208915598319661),(363,122060488286283),(385,12027736557651680100423),(398,1243039128766054421),(401,140754603065503),(408,1720444884227678255),(412,193137688850243785514731831302),(431,7010609521507941212313),(432,112162736890010),(433,138555110015085),(464,1459208065542299714),(467,873798943896707223),(472,1603350194001715241),(476,4685936919366223913033),(485,113263121064130),(490,12101501004952929599496),(498,106389051217826614904086559),(520,119860459299015),(527,1711436585461260333),(536,208915598680141),(545,517250301749800934404749589343792422502404),(549,188023938105423),(562,1603350193397932105),(569,178125917454405),(570,14462751801482010001480),(575,9372067508360704237721),(576,1153058407294771353),(589,15532644931812305838116),(590,1540287703919845449),(606,1144052859925217492),(615,2292152470062705267505270049783812),(631,96),(644,12987079838375816536096),(645,11437233557518980358191),(666,1751945887061426180),(699,986394981894971547),(709,195720250826797),(710,517250301749835605491336490396707723460612),(715,1720444883825385569),(721,139104127639708),(723,139104396091548),(725,138554573168874),(726,3252549),(740,567611759402302399128611075080575586181136),(764,945892580172066512959607275551),(779,1896085269292834854),(783,68726657818669),(785,235302065684530),(796,52178243255081260602010120081843200026),(809,14093884491595489140783),(810,126456052408487),(819,932356736383549611),(823,1914091971288031279),(827,14351864145614343290884),(829,14499438098204019703812),(830,1769969080590188548),(831,14647012050793696116740),(833,5192891141693441703634822935986344),(834,14794631044877875544068),(835,4612194985665668808784),(836,572015983461122086),(840,14094370921041806483550),(841,14315015698961427202052),(842,1153025970560802971),(843,14610163604140780027908),(845,14942204997467551956996),(846,127243058301481241373081635),(847,279807093454717276362448961568),(848,3416427),(849,14610172612439680614406),(850,233103042428978),(851,231453774987314),(853,1607854893543809118),(854,3252501),(858,1603343596931948585),(859,1711436585126076507),(862,17047691390),(865,2080894),(867,3514715),(868,16712073328),(869,3186983),(871,3252519),(872,3416445),(874,855787295844130979),(876,3186987),(885,3416373),(886,3449141),(889,3547445),(892,210015244476478),(893,130304208838818),(895,1585336894332993568),(898,3383611),(899,3416379),(900,118479416146543790858043398),(901,3383643),(903,14020088508102268952667),(905,3416411),(908,4685981961960507056201),(909,4686036004055584063548),(911,3252551),(914,13577366650332568428592),(916,3187019),(917,3219787),(925,13355938164705535516714),(927,229254751731762),(938,3514721),(939,1135039063399309484),(941,3416421),(942,11585118260682169860122),(943,3481957),(948,9445579743636118282393),(950,3383659),(951,119860995547231),(953,3481963),(956,4605276765550311644441555680910001317462802438),(960,9445818463007429746864),(962,227055728476210),(965,13135541006139197554724),(966,130857655943341),(970,9298240007917838893258),(978,1724940787072729168),(979,4612172441275964235802),(985,1751954682080706564),(988,76171182144862936817508547),(991,13355951675504417628234),(997,1720444882952609847),(1001,195720318378052),(1004,72845197051658138817970329),(1005,140204377227455),(1014,1612358492768493606),(1017,122609439637699),(1022,8892402629444485013660),(1023,4612172461069388365874),(1028,1474612),(1050,195720318345284),(1068,9445881484260389650584),(1090,17047437407),(1096,65289410679062857379946644),(1100,139654889177183),(1119,3121509),(1121,14462598659850004201478),(1122,1071983718397690025),(1126,1720444884026351671),(1130,3383607),(1132,1153061708111863998),(1134,14499483139698522718212),(1136,1071985916682657962),(1138,1720444883153936415),(1141,17047683167),(1152,1630371791967707210),(1157,1071985916682657955),(1159,1720444883153903647),(1160,1062978720179380399),(1161,136351656140851),(1162,1035896640953155644),(1164,4685954936513512489010),(1169,195719982514212),(1170,1711436584387829820),(1171,3383679),(1173,1058467972921188506),(1174,8560293671679284551816),(1176,5),(1179,1603350194404778020),(1180,38387453335714659312222246),(1181,106394881037526130674597920),(1185,210015244525630),(1187,102816686727318),(1189,196819494158374),(1190,196819964190793),(1191,124),(1193,1144052860462170342),(1194,37782326334113491792052260),(1197,1720444883556876367),(1198,1558298803558899738),(1200,210019539738721),(1203,136354072600669),(1204,188022797328406),(1205,3383639),(1206,3449175),(1209,1720444883153936439),(1210,8560329682881969725576),(1213,140754602934455),(1216,104465886945446),(1219,136355617038435),(1220,14631469151),(1221,208915598762076),(1223,140203907727543),(1226,208915598762044),(1229,1603340847549096009),(1230,15436775523),(1231,13577312604388260913200),(1232,13577312605488510935113),(1233,1607853793696514108),(1235,210015244632161),(1236,1720444884228071521),(1238,188180185373013794954013704196),(1241,210563725279268),(1248,12987016787981905911881),(1249,1540282755110592537),(1251,441404446032314418),(1252,1860040527677153333),(1253,11437481256048577101871),(1254,3449191),(1256,3449143),(1258,12987016787982040137801),(1261,230905965559902),(1263,1603340847884443689),(1264,3121505),(1266,4686036005156035477596),(1268,4612194984016065863753),(1278,3481969),(1279,4685981960310501392457),(1280,1071984270166532259),(1282,1711436584387518493),(1284,1153061708111864030),(1286,1585381974309847072),(1289,1891580569482674205),(1290,3449161),(1291,14351918195407746891782),(1293,3449189),(1296,140203907670238),(1299,32644797429120939409686569),(1300,132507057873052),(1301,15705358435),(1307,106389051217826614434390085),(1308,77380661222659848177696918),(1312,210015244181535),(1313,1040435979809480854),(1315,127006345191593),(1316,9445854489603344892057),(1319,4612194985665668546608),(1321,14631469139),(1322,131955623436397),(1328,1058450378654703779),(1329,1720444883825385566),(1335,1148547113099706558),(1339,14647124667723489001476),(1340,1085496718383702214),(1342,16913473660),(1343,2039932),(1344,1603340845535633449),(1346,1657386792662081613),(1347,2072824),(1348,1121528812863561912),(1349,103915929772194),(1352,58487999441028388103404535769773309956),(1353,106389051217816168939692064),(1356,16644915299),(1360,1720444884227645487),(1364,1148548761762881719),(1370,188022796754963),(1371,1153061708312830135),(1372,2039815),(1373,188025011920918),(1380,855784545857093782),(1382,127006143865001),(1383,1148547113099509926),(1389,23891640325),(1396,9445818464107210014889),(1397,65288783480752204265234568),(1406,195721459228708),(1411,70124486750212318741995656),(1414,1720571878760570927),(1415,140200014848166),(1416,195720317820963),(1418,140203236188329),(1421,140203907727547),(1422,140203907702971),(1423,1071986469458370723),(1424,15385080012813586153514),(1425,1711436585125765173),(1426,1720444883556900943),(1429,12987079853770187432016),(1430,1116993324109840424),(1433,8560262141533687939208),(1436,1076482920313839767),(1437,1071985916682657967),(1438,1135029166586626245),(1439,9298239999120672194769),(1445,2039860),(1453,122607896027295),(1455,873787398823288983),(1456,1873567271356948535),(1462,210563859537958),(1469,13691756731),(1471,1144050657277673640),(1475,1878069771338784859),(1478,132506654793897),(1479,103366643867802),(1485,860287595661549730),(1490,1135019818724311220),(1509,139654083772511),(1521,1144030866068373672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438413 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14003816b0269 0x148c35f873f0072 0x190c11084210d0a 0xa0444d89251646) (w 0x97438386d1060a 0x9a400180210046 0x13b425a40058092 0x1ca450b83fd01da)) (q (w 0x86c12082630dc2 0x8611f8262800f 0x1bfa01cc695002d 0x3e402c40498eaa) (w 0x9ec16d87d880b7 0x1fe2ec812480f3 0xae01586fb0af5 0x20e2a985e303b5))) (q (q (w 0x7940f381ad1515 0x1d540c8408586e2 0x2214048864d0f5e 0x2334062864c810f) (w 0x27e0258880811b 0x4b4101808d0f52 0x18943138b4b010e 0x3160218202810f)) (q (w 0x18945a587a9013e 0x1f2c062409f8c4e 0x25c313809f1082 0xf2a04fc0830d7a) (w 0x1e9c075892b031e 0x2f2c2c8812d0406 0x139c44c864b110a 0x21c2d88541013e)))) (q (q (q (w 0x189404186bd0aa6 0x21e04b86271696 0x9ec03e844f0c31 0x21c2e8867314f2) (w 0xf6c30c407d8aa6 0x2a243398a7904f6 0x1f416e85530ba2 0x189c0c5857a810f)) (q (w 0x160204fc5530a86 0x16bc21480c58316 0xac0f38275013e 0xb743148543035a) (w 0x189c31280870aa6 0x21f40ee864c81a7 0xdc3d440ed910a 0x4b41018881011a))) (q (q (w 0xf7c06985b101da 0x25c3138b4b0d7a 0x12043128083010e 0x154c16e863b00fa) (w 0x2744025819a806f 0x80c04687ab0f52 0x15042d880430097 0x1af42a98481006e)) (q (w 0x25c31386291696 0xde312807d0106 0x221432681dd0d91 0x2cfc086408d8d7a) (w 0x4b4025847f167a 0x352025c6bd011a 0x27a046c16116be 0x16c402a80530b5e))))) (q (q (q (q (w 0x189c04b80870096 0x20c3128b4b0c52 0x15603e80370c6a 0x36c261840709c9) (w 0x4b42bb8095019a 0x3362088794812b 0x15c04f81730189 0x1540598095019a)) (q (w 0x150c1e281ad011a 0x18d402585b10a82 0x1f40cc8087006e 0x2d2c3148627012e) (w 0x20c00f85530c4a 0xde2ad8ae8803f 0x162025c625150d 0x7fc07f80f5080a))) (q (q (w 0x7e44194055840e 0x20e55c87f480fb 0x21e55d82a30df1 0x20c09d8a1301f5) (w 0x2560058988811b 0x1f2a03dc24d00f5 0x27e42088530ede 0x2172059c5550375)) (q (w 0x268c57e40c59226 0x33645a88a906c6 0x34e3d589cd1299 0x36e12e80830b19) (w 0x2372076c25d0d25 0x97434b40f384ba 0x14612e805081eb 0x1a1207cc25d0d35)))) (q (q (q (w 0x97403040fb84ba 0x20c50b40618106 0x974351410d84ba 0x97446141118106) (w 0x20c33b411b8106 0x4d6041867e824b 0x220a2c0830cf5 0x20c26740098106)) (q (w 0x1c6041807082d7 0xc6041825d0061 0x1c2202fc25d00bd 0x19f20b6c08304ba) (w 0x97412141718106 0x20c08a41738106 0x6060418a76822b 0x62e041825d0ef1))) (q (q (w 0x17220c7c0830f65 0x20c221419184ba 0x20c29a419984ba 0x46612e81188337) (w 0x69e041825d0671 0x73a039c08300e5 0x3ba0d6c25d0106 0x8f2077c08304ba)) (q (w 0x26b20ddc08304ba 0x97413741cf84ba 0x20c12e800683b7 0x20e09280ec800f) (w 0x4420c7c0bd031d 0x1d4404641dd8276 0x272c0d08938811b 0x92c3218115066a)))))) (q (q (q (q (q (w 0x274436887550172 0x9fc3d587a90f5e 0x7b442540b98582 0x2c44641159052) (w 0x78644b88eb09d2 0x22a20f6c9951169 0x47402f417782ee 0x476032817680bf)) (q (w 0x46a0bbc0ab025d 0x143a0f9c3fd0e56 0x14438e41f989ae 0x44436781a28437) (w 0x115c22d81488347 0x282446c83430fb6 0x1b403480628293 0x19740f785788443))) (q (q (w 0x8f65b6864e83df 0x2e3a11fc5bf0235 0xb3c4a3833d0072 0x1bac2cd80728073) (w 0x9fc15f8293144e 0x53407342418306 0x96496802500c6 0x5361d4847707e1)) (q (w 0x78e0f1822b03c9 0x78c0d583a70149 0x53402c8b33074a 0x72202cc04705a2) (w 0x30c06b40a5818e 0x16602382d100b2 0x2a1430080ef08e5 0x30e2d987bf0e76)))) (q (q (q (w 0x39a004c0090e39 0x15ea063c147029e 0x39e0e086550bae 0x3be05582db1121) (w 0x252a00ac34d0029 0x177c0d74147854a 0x64a0a6c65f0cb6 0x13c427486bd0016)) (q (w 0x20820d7c893029f 0x48c00b414f829e 0x50e0a188948247 0x18fa020c0410d79) (w 0x1db43cf806705ae 0x1f435a87590ebe 0x6bc0bf814f0c52 0x1644324888509ce))) (q (q (w 0x36402040678286 0x19c020c62709ce 0x139c339814c80cf 0x8e4442407d8d7a) (w 0x189c020807d0c92 0x19c04a86bc8083 0xd2020c0410c4e 0x1c4289403584a6)) (q (w 0x17040cb893880cf 0xcc00f803a80fb 0x25607f82f88077 0x8ec4a3845f1671) (w 0x7ec33582cf004e 0x13ac28b818a804f 0xec51581930ad2 0x4cc4728785012e))))) (q (q (q (q (w 0x2d2c14086290d7a 0x4f422281a6812f 0x36609d84b10966 0x2c94259813d034d) (w 0x249c38586510276 0x36432640ff89d6 0x366493870b0ca2 0x50e32f8b5b03bd)) (q (w 0x53621d84450d0d 0x53e1bb860d06f5 0x196a0bfc2db0ed1 0x65e2ce85d303de) (w 0x1efc06783f90185 0x33e09182f68187 0x19020d7cb110349 0x2920e0c5270522))) (q (q (w 0x1294077805902c2 0x2962cc80f280b3 0x16a077c33f030d 0x15406b84010cce) (w 0x84202ac20503fe 0x48c17f405b859a 0x144a056c0ad0247 0xca45234187839e)) (q (w 0x64e0c9888c8393 0x4d20cbc665032d 0x9b41d041df82fa 0x796079847483c7) (w 0x20e1fc83f50105 0xe209bc137034d 0x190c43e83010ce6 0x21dc06c8797020e)))) (q (q (q (w 0x64c15082e50122 0x9c35e876f14a6 0x9e096862514fa 0x9a01cc6ab0761) (w 0x48c36a40278c4e 0xecc0a540d982ea 0x2e6c35e85e50a92 0x9c194834301de)) (q (w 0x189c021812d0326 0x174452a81008247 0x178c0fd41758b62 0x18dc2a5868283df) (w 0x81401a85430c66 0x255418081230492 0x10c40f82bf04fa 0x244314882f04fe))) (q (q (w 0x21e40f786bd02ea 0x64c3128a7d10ee 0x9c03b8627025a 0x48e5c387a8806b) (w 0xd458f86910b06 0x1dbc43b819302ea 0x29f443c81ef0d7a 0xd6313812d0c4a)) (q (w 0xe840fa80b90275 0x49438e816f0232 0x123407680510db2 0x6c439f89230862) (w 0x1cc3ad86d10dd6 0x1dbc120830d0616 0x5cc43e8b1d0d7a 0x20bc13e827f057e))))))) (q (q (q (q (q (q (w 0xd401686290a2e 0x1f0443b8043103e 0xb943128a7d0122 0x64c2b4802700ee) (w 0x29fa016c627025a 0x20bc28c816501ca 0x10c40f802d10f6 0x9c03b812d14a6)) (q (w 0x269a013c6270c52 0xee2016c7ab0376 0x9c11a403589ea 0x1ce00581928087) (w 0x2e61dd8485138d 0x4961dd899d138d 0x4ca096c0050e71 0x59601382030cd6))) (q (q (w 0x25cc3d480051695 0x1af4013820310ee 0x1dc3128a7d0c4e 0x1ea44b0898082e7) (w 0x20bc09980050366 0x21dc35e80270406 0x5d6314862514fa 0x21dc32180970f2d)) (q (w 0x1418285fb0f52 0x2445a58a7d097a 0x5d40198a530c4a 0x189c013820302e6) (w 0x20bc09689c28067 0x9c1018041102a 0x1924054862914fe 0x10416f8a488083)))) (q (q (q (w 0x4c53e40418cd6 0x91440f4013804e 0x24431280128123 0xcc02085570aba) (w 0x50a020c6290c4e 0x1dc16780918692 0x218c019866b0082 0x262409240338c4e)) (q (w 0xa0443c803314a6 0x189c41780270406 0x714040404181be 0x189c01d80428103) (w 0x294c04b403b8016 0x1af4492809f0f2e 0x64c43b804500fe 0x1418287a90076))) (q (q (w 0x19cc2a58a7d105e 0x9c10185fb0c4a 0x1da01dc6270082 0xafc5f181650122) (w 0x7c40f8013057a 0x3c2c885ff00ca 0x29f4002877d10fa 0x9c10186251696)) (q (w 0x189c020803307a2 0x35a007c6290076 0x3c45a40138bc2 0x284c0458082803f) (w 0x12c42c7856d0e7e 0x25b43898b870966 0x225c24289690e72 0x1f3c454896703c2))))) (q (q (q (q (w 0x2d4007800b0326 0x14c00b402782ce 0xec200bc2270416 0x20ec3878033917e) (w 0x22d44548829112e 0x5c067403b801e 0x95c0564017844e 0xd4c0058ab71472)) (q (w 0x2aa2020c06900da 0xd4c05682570442 0xdbc17b404380da 0xad415d804104a6) (w 0x6fc0de404586a6 0x11602283530576 0x20a441d81830199 0xc0414d801f12ce))) (q (q (w 0x2c02286d50356 0x3c1a982b50576 0x139c08f8796808b 0x225c4b38aa90d6e) (w 0x3c00581930bb2 0x64c00c803a80a7 0x14c45781b30016 0x89c07588b506c6)) (q (w 0xd4c15d81b91486 0x102022c00f008a 0x9c00b40418cda 0xd4c005801f0082) (w 0x15540fb4027808a 0x2c02180448083 0x6600580188087 0x64c4578b0f0075)))) (q (q (q (w 0x10c00b80d9004e 0x640058353008a 0x259c2584017801e 0x64c24281e1116a) (w 0x18a00cc00f0016 0x174c51081550646 0xfcc2bc40278cda 0x31431186c70032)) (q (w 0x64c24285d3131e 0x9c45085170016 0xee58e800f032e 0x3c4b380c50ffd) (w 0x145c01d85831636 0x263c01388a1090a 0x174c0058193116a 0x3c2005c00f032e))) (q (q (w 0x9e25884b7027e 0x228201dc00f0acd 0x3c40b4043801e 0x14e007887e808b) (w 0x18c2032c00f10dd 0x3c33a4069801e 0x1fe00788ae80ef 0x22a2041c00f1095)) (q (w 0x3c4c34091801e 0x27e0078b2c812f 0x254a054c00f16fd 0x3c03740ad801e) (w 0x3160078a9880df 0x522066c00f03b5 0x3c0f640cf801e 0x37e00781e081b3)))))) (q (q (q (q (q (w 0x71a075c00f0229 0xc3d4400f801e 0x13140c940038f96 0x456260819281e3) (w 0x25ea02ac20700a9 0x24c02d411f8cda 0x6e2aa801a80b7 0x6b2049c4310331)) (q (w 0xdbc042412595b6 0x1f619a807c810b 0x1a000c0010231 0x101c0c940078046) (w 0x46620781928047 0x64a096c40d0325 0x3f40c941038206 0x4fe26f819281fb))) (q (q (w 0x64a0a1c4db0325 0x130c0c94105820a 0x55626381928293 0x2013c621004d) (w 0x8413340018506 0x1e00386068043 0x165a0b2c04b0319 0x244021800f01a6)) (q (w 0x59e161804481a7 0x1a720b9c67104a9 0x14640f5817d033a 0x83400b808282eb) (w 0x2e4032418d84fe 0xb0402240b981be 0x65e19a810c8327 0x1b423c8231005d)))) (q (q (q (w 0x6a036c55b04f6 0x9ec12d802f0bb6 0x15e20ccc0790ab6 0x1e04009419d825a) (w 0x4e336827b15d2 0x14c07e84cb02ed 0xc14368820d0c7e 0x194438d87a90602)) (q (w 0x2dec106417781be 0x6ae194832f06ee 0x19a0d6c32502fd 0x4640aa40678052) (w 0x3f40da812f0142 0x1d6c36881c08143 0x118c21983f0825f 0x98413a86070b5e))) (q (q (w 0xca4485802b03ce 0x25cc4a185b1041a 0x4bc3be87a90c9a 0x160c15e8053094a) (w 0x7c023880900fe 0xc0c251402b8b56 0x194c08882a30e3e 0x1ea4111890f1286)) (q (w 0x1e2a0dac61d0e72 0x281402882910e3a 0x1b4415386410862 0x160c01581b50eb6) (w 0x1d41e888091262 0x14aa015c07f003e 0x144148871d0742 0x19042188a05090e))))) (q (q (q (q (w 0x1d6c368873f054e 0x155406f802a836b 0x3ac02584ef015a 0x1ffa015c6c30106) (w 0x10c28b81b9890a 0x10a0dec073019e 0x55c3c28a6f0a2e 0x3545758485069a)) (q (w 0x24ea06ac073008e 0x56c0b0836b03fa 0x6f408387a10eaa 0x7c03984ef099a) (w 0x3520abc80904fe 0x41c3cb815701ee 0x9fc03f8583003e 0x13bc03980831012))) (q (q (w 0x12c15e80eb0056 0xac02585aa8057 0x13bc06f80a68057 0x29e00f806500fe) (w 0x160c03980d58096 0x10540f940f78056 0xfcc49387951482 0x16c42e085bf0a36)) (q (w 0x27943ff81d70f2e 0x15a400f807f0c7e 0x21a0abc4f9090a 0x54a0dec92712d6) (w 0x17042df811b066e 0x149a070c0f301c2 0x3b414880e1031e 0x1d643cb82a70c82)))) (q (q (q (w 0x55c26884d3037a 0x7c13f807f1262 0x1b8c2e0826281c3 0x17c0798719133e) (w 0xa44186852d073e 0x1dec153863f0c82 0x13ba02fc7590f2e 0x10a408a84e713aa)) (q (w 0x1fc10987570b5e 0x7c31f87a10eaa 0x26c07641538b06 0x1474498810d019a) (w 0x286c37685270532 0x3b418686410f3a 0x12204dc10d1262 0x1c426c87a108e2))) (q (q (w 0x26c02682a702a6 0x3442c1839f0736 0x1d1c00f806500fe 0x11b43034049821a) (w 0x1d6c01080f30efa 0x4a4296830b061a 0x19449885830092 0x434370811b003e)) (q (w 0x127a024c07f0446 0x5c405e82af0c96 0x1224066409b8c3a 0x293c04d86a7090e) (w 0x19040d280210f3a 0x124148817d030a 0x44408d86e10d9e 0x29041118aa1021a)))))))) (q (q (q (q (q (q (q (w 0x17c49388d512d6 0x7c2d5807501c2 0x9fc03f89310b06 0x11c4277404980ca) (w 0x17e015806500fe 0x13bc06f808f0a25 0x168c05e810b00e2 0x24c430e80c502e2)) (q (w 0x82047c0d10236 0x1eac2938607030a 0x1a94353875f13fa 0x13418e82988137) (w 0x1df43038021043a 0x1d8c3ad89270de6 0x5140be85270eb2 0x23c04d84870912))) (q (q (w 0x46c35486e100be 0x24c40688583021a 0xac024827f00fe 0x3ac0e180831012) (w 0x13ba024c0f70d86 0x2a843d689fd1342 0x88a026c5830b82 0x23e23385bf0f4a)) (q (w 0x1fc2c1805f0bfd 0xa6455a81708137 0x98c040821d0a4e 0x1b2c02f86e10c0e) (w 0x26c2dc81a50d9a 0x25b44fe82af1622 0x1eb450d86ed13a2 0x13f452080bf0f56)))) (q (q (q (w 0x1340478049066e 0x9fc03f89310b06 0x20c404802b00ca 0x3dc36180eb0386) (w 0x2fc05e80cc8057 0x20c0c988088093 0x2c1c11981e6809b 0x6b202fc0470ab6)) (q (w 0x20613d85a70ce2 0x1ebc30c87551419 0x34c4a1854f02d2 0xca451484ef01be) (w 0xde40bf815b02c2 0x9ec02f80650702 0xaf4075804d0056 0x12840ad8a928137))) (q (q (w 0x250c19482a30256 0x25b4493875501be 0x19043ce87970f42 0x1942c1809b0602) (w 0x17c2778081003e 0x134015808304f6 0x26e36182bd01d6 0x28dc2c584d70061)) (q (w 0x249c3aa84a10122 0xcdc2cf8a1b12da 0x1e5c3d082a3066a 0x190438d81ab0f3a) (w 0x160c068830106e6 0xe7c040801f1262 0x9ec02f84ef00ca 0x13401580831012))))) (q (q (q (q (w 0x26c36182bd01d6 0x314097409b81be 0x250c0bb87a91452 0x144c0ad814f0652) (w 0x160c15e83d31656 0x14240ba810c819b 0x28a40e781350122 0x2fc05e80f501da)) (q (w 0xc2c18687ab02ee 0x1c6c4a1814b0402 0x160c068814f0652 0x3341cd839f1262) (w 0x9fc36180df0136 0x19400f84ef0106 0x202415e827b00be 0x13401580eb0102))) (q (q (w 0x12240ef85268137 0x187c3538a1b01ea 0x28a404880c5005a 0x26c0ad816303f2) (w 0x20400f89310b06 0x13bc032839b073e 0x202413f827b00be 0x3ac026802b0106)) (q (w 0x26e06f86c3057a 0xa8c08d83b70941 0x28144a1813b01e6 0x1b444938219054e) (w 0x1d443a7874d12da 0x7c49880df0136 0x13bc032839f0102 0x20c404827b00be)))) (q (q (q (w 0xaf4075804d0056 0x3140dc409b8d86 0x26c039800b099a 0x202413f858309de) (w 0xac040801f0106 0x1b0a04dc0eb009a 0x1e5c03989271286 0x9fc2c1863f0372)) (q (w 0x20400f80831012 0x13bc075804d0056 0x286c148852a819b 0x1cc361802d0e36) (w 0xca406f80cd099a 0x202449885830106 0x1340158081003e 0x244277809b01d6))) (q (q (w 0x153c48a40cd818a 0x37402b8301160e 0x334095801106f2 0x7c15e827b0122) (w 0x3ac026802b0102 0x37c38d40578136 0x58c0bf81ab0602 0x2c2cf8a290d86)) (q (w 0x160c04182bd00ae 0xac040801f04f6 0x250a02bc0eb009a 0x58c0d581770246) (w 0x160c15e859f1452 0xcdc1ea811a819b 0x1c6c0a2803f066a 0x5e4148817d03ce)))))) (q (q (q (q (q (w 0x285424384890a56 0xb401fc6a71436 0x37c0668091018a 0x15c336860b0d86) (w 0x202413f89310b06 0x9ec02f80650106 0xac040801f057a 0x13bc04d80eb009a)) (q (w 0xb42a7803e80af 0x24c415e80df01a6 0xfe277806504fe 0xc619a83370061) (w 0xa9c2188a050c9e 0x249c3aa879f0376 0x1d643b0875f1436 0x34404180910fa6))) (q (q (w 0x7c40489310b06 0x20436184ef0136 0x336075804d0056 0x4fc08a817b0931) (w 0x28206ec4e709d6 0x1ea41068b87027e 0x1c6c3288301060a 0x58c05581ab01ba)) (q (w 0x20c066859f1452 0xaf413d805f0b06 0x15c277801f1012 0x13401580810d86) (w 0x1ada02bc05301d6 0x1cc0058091003a 0x7c04d84ef00ae 0x13401580810b06)))) (q (q (q (w 0x66401b401d81d6 0x6c035806c8057 0xde2f2819c8037 0x99410c8aa100e1) (w 0x98c3924057924e 0x3cc0e786e300ba 0x1d343bd841f0182 0x15e27880570f2e)) (q (w 0x17608b89e11409 0x842ca84d50d3d 0x18408d86e701e6 0x99410c841f1542) (w 0x1d3c3a686d1124e 0x17423880570a26 0x24c406881c309e2 0x193202bc07f00ca))) (q (q (w 0x176550890f047e 0x25202fc5c1047d 0x8c07780d716f6 0x2c7c2bc812d0232) (w 0x15c277406b9222 0x20c404804d01d6 0x1ca02bc6c3003e 0x7c03f8591014e)) (q (w 0x3ba02bc04b00ae 0x31c06b406d825a 0x132c26680370292 0x1ac3e5820c806f) (w 0x27943cb85b1124e 0x9401b863f02ae 0x2b42c8855512ea 0xaf42778053094a))))) (q (q (q (q (w 0x20c404827f003a 0x1340758057008e 0x12c00f807f0c92 0x6d43d4402581be) (w 0x47406284ef134e 0x9fc498802502ca 0x15c1e880831012 0x10a012c04b003e)) (q (w 0x31428b83f30212 0x13bc26681b90032 0x1e5c3858073003e 0x9fc00e8591020e) (w 0x13bc03f80831012 0x1b0c039804b003e 0x145b04025804a 0x15e1a0835e806f))) (q (q (w 0x1192038c19f02dd 0x8f2040c431117e 0x26e19a85cd0342 0x10a050c1190af1) (w 0x156c2a780c50172 0x2c33680150026 0x243c046401384f6 0x1eac27c84ef099a)) (q (w 0x92c2cc8a90811b 0x1b445c38755140a 0xa404387a90f5e 0x1214498808d12da) (w 0x1b0c27784cd09f2 0x7402680d10026 0x94041880904fe 0x14e2009c94f01d6)))) (q (q (q (w 0x8942bc4029854a 0x145c04b80878086 0x9400e80eb018a 0x24642bd8090811b) (w 0x66403c80430caa 0x3ac046861d0036 0x202413f801d009a 0x1cc36180250106)) (q (w 0x1282046c0df0026 0x25e4b689cd028e 0x284c15380311285 0x25c3a8879d0f56) (w 0x34404183bb0102 0x1b0c4048931009a 0x19404680df09de 0x4c039804b003e))) (q (q (w 0x7407580870063 0x1d540c34081804a 0x1c6c3d7830b061a 0x21e15180bf1286) (w 0x1ea409a890f03b9 0xedc293812f02fa 0xfc1cf80870942 0x1944b6804f1436)) (q (w 0xb4353848901be 0x118c13f84ef1262 0x153c0b98615003e 0xb60b2827b1012) (w 0x25b44e680290941 0x3c014c3bb13b6 0x204048802d0086 0x134068808301d6))))))) (q (q (q (q (q (q (w 0x1cc3618025003a 0x19404680df0026 0x5640a880f0805b 0x186c10a812b085a) (w 0x15a01fc16104f6 0xdc320820d0602 0xfcc01f8671003e 0x1ea436886a10ade)) (q (w 0x10c2a781690c9a 0x20c04881650062 0x9ec404801d009a 0x1cc36180eb004a) (w 0x16c404680df0026 0xa40214031805a 0xb42d880310ba2 0x1b0c012808300ca))) (q (q (w 0x23406f801300e6 0x144c0ad80ae8053 0x1ebc106875516f6 0x3a016c64d006e) (w 0x11ec00f802d01ce 0x18540d4867108c6 0x66403c802f0056 0xa4023801b0ab6)) (q (w 0x740268083057a 0x3ac012827b1012 0x13bc00980730d86 0x1ff4082401381be) (w 0xfea00dc0fd0142 0x762b985710b8e 0xacc15d82cd0191 0x452012c33d036e)))) (q (q (q (w 0xe940ea4029825a 0x13bc06f89fe8057 0xb6032807f0122 0x6e00d810303b1) (w 0x266a011c02302aa 0x102c015402f8b26 0x2b3c1d980e28057 0x37c2978073013e)) (q (w 0xfe24481448063 0xa40a4810301ad 0x1362aa80588053 0x6e07e8a290035) (w 0x13e02582810319 0x1a202bc5d100d5 0x61424d40698096 0x13c3c2406b8616))) (q (q (w 0x66c39f4079818a 0x15c0724081851a 0x133407f40578b06 0x50c2cf8022810f) (w 0x13341fe84b48047 0x5f4040408d8916 0x8c00d83608103 0x8c00d8120812f)) (q (w 0x8c03681548047 0x274089401b8036 0x1b6182828109ae 0x49204fc59b0149) (w 0x1e7404c81851436 0x27c320806f0162 0x834182893100da 0x1b6025801f1012))))) (q (q (q (q (w 0x2554382810f0c71 0x281426b87970226 0xc14140859b013e 0x1d74087831c8143) (w 0x1e5c10b86a70e0a 0x190403780b10f3a 0x1ab436e806d0142 0x239408880610236)) (q (w 0x1d9c3d4822d161a 0x8341408005060a 0x145c404801f1262 0x11cc0e6401f8096) (w 0x1d6c013828f051a 0x602013c7130dd6 0x6c439f83a10452 0x16b428b875b004e))) (q (q (w 0x7941f2811a804f 0x8b458680618ca2 0x9c3a787670f52 0x1afc07a84eb0a2e) (w 0x23407f402781f6 0x1cc408d890f027a 0x166c2668051013e 0x249c328870b0b32)) (q (w 0x5f40d1406f89d6 0x8b43f68b0d11ca 0x289c3b387a90162 0xa040028305006e) (w 0x7c459040378a2e 0x23653186890f52 0x240412386170ee1 0x45408d83f3007a)))) (q (q (q (w 0x23427384f509ee 0x132c07c80f30dba 0x145c218898b140a 0x1da01ec1010c3e) (w 0x12c3ca40778096 0x28602587b8811b 0x2b2052c04b1749 0x12c00840a78096)) (q (w 0x2ae02580d88023 0x6200bc04b002d 0x4f425940198096 0x182025c70b0316) (w 0x1d443d58b250276 0x46c3a685f880c3 0x2c9409d81e500de 0x13ac26685990b36))) (q (q (w 0x13d40cb406f813e 0x243c06d864d0c9e 0x1f4c4d08190815b 0x1eb44d98a1b13fa) (w 0x187c2c887ab0f52 0x16242e18036815f 0x20244a7820d003e 0x8c10f806e803f)) (q (w 0x2c9409d810d0272 0x3b42c482e50bf6 0x190a01bc5990b36 0x25c266849d004e) (w 0xcf401b87ab12da 0x16642cd82e50bf6 0x432013ca05013e 0x1c2037cb251482)))))) (q (q (q (q (q (w 0x1ea4353819b02fa 0x26c0fa806f0f56 0x1b64013808304fe 0x145c4988a0501da) (w 0x166c2c4816505ca 0x3fa013c94f0b32 0x8c26b84851392 0x249c3288329006e)) (q (w 0x24c40b280270f2e 0x9e1728517129e 0x18fc35b84cb0035 0x1ffc13f80fe8037) (w 0xca401184cd090a 0x6c3cb89270ca2 0x1b4401e403785ca 0x24400785970f52))) (q (q (w 0x7c1728027006e 0x253c49880430a2e 0x2e34041400f9012 0x20244a780030266) (w 0x112c2e7401f8d86 0x1934502809f0eea 0x25b43d487a10276 0x12c43a187130d8e)) (q (w 0x1334242857907e6 0x5942c480570ba2 0x17ec4a789310b06 0x121402540278a5e) (w 0x19441948023099a 0x15a400d8797124e 0x1db400e401b8bf6 0xec40f483830eb2)))) (q (q (q (w 0x940af82f7020a 0x20c0988b8d171e 0x1934056832901b6 0x2ac18080c50ca2) (w 0x281407687290d6e 0x6c048861f1262 0x2024034852f004e 0x2bf200ec94f0862)) (q (w 0x1eac3d48a1b0102 0x10c450280ed003a 0x187c06289310156 0x14bc013801b0122) (w 0x76404894f00d2 0x1e1408d8487007d 0x2e34041827f1482 0x19340be815f0b8e))) (q (q (w 0x249c57e83b10276 0x743ce87971436 0x9c00d8091018a 0x3c297801f041a) (w 0x20244a7893100d2 0x3e06f86c309de 0x16c42a4806d0111 0x88c0d9811b0222)) (q (w 0x20c47283310c9a 0x1400187390f52 0x20244a7820d0152 0x1fc06f86c309de) (w 0x35c05087f28047 0x2cec0828029004b 0x69c2d88b8f0262 0x88c34880830652))))) (q (q (q (q (w 0x174328813b0c9a 0x10c450280f305ca 0x190418082a71262 0x164435b863f0996) (w 0x452014c94f00fe 0x4141028189004a 0x298417b810300aa 0xaa2012c33d171e)) (q (w 0x170402f81af066e 0x18042858262807b 0x127a01ec6e3007a 0x187428e808f0092) (w 0x1f4293878b04a2 0x9fc01e81831502 0x25b44fe80250106 0x1ea43d68a1b13a2))) (q (q (w 0x1b2c38e80290f56 0x3cc02883010996 0x190431f86b701da 0x24c41538431140a) (w 0x253c03f80750b22 0x2e3c16681d2804b 0x1ec180837906fa 0x2b340af88e10146)) (q (w 0x1ffa014c07f129e 0x40b88135090e 0x5ac05d80bd09ae 0x6bc30382ad08de) (w 0x9fc03a85910042 0x444367810d0dc2 0x19a000c2231482 0x18740b8816b0132)))) (q (q (q (w 0x28c2938297061a 0x17452080010306 0x16c4014808304fe 0x4ec32682230652) (w 0x27f449387550ca2 0x1bb44e8896d00d6 0x1e7c3cb87a11436 0x13bc49880250f3a)) (q (w 0x164403b80df0d86 0x26a2000c94f00fe 0x244062811d015e 0x1fc05380230002) (w 0x20244a78069001e 0x20a000c6c309de 0xc14001871b0392 0x28140794003929e))) (q (q (w 0x6e2007c2a70862 0x202403984cd009e 0x3140058165129e 0x8627780010016) (w 0x11c4017839b000d 0x1a9c0458008800f 0x12144ae8473070e 0x24c42b480070032)) (q (w 0x145c3cb870b099a 0x7444ef88350cde 0x27343cf89fd0b22 0x1e7450d893702fa) (w 0x253c2778073020e 0x2444f480c2800f 0x24dc41a817d000e 0x27f450d89310cde))))))))) (q (q (q (q (q (w 0x1e5c385879f0ee6 0x1cc083879d00d6 0x1e4a7859109de 0x25402280470109) (w 0x28041a68209001a 0x2cc0208083078a 0x57c01888c50aaa 0x33c2f1807309de)) (q (w 0x1e2c186821a8013 0x105400481830146 0xfcc3c68581011a 0x37c00c80d513aa) (w 0x286c26689310bc6 0x1d543cb870b12da 0x41c3ce806b0f42 0x253c2c884ef00e6))) (q (q (w 0x8403f80070086 0x1e2003c8090002 0x41c3cb8007090a 0x1fc277800100e6) (w 0x64a788090042 0x105c1c3824f08e5 0x262ad8058800f 0x190c03082890d4d)) (q (w 0x166c3cb8a05001e 0x133424280870b32 0xa842fd8097006e 0x4bc117400d8a2e) (w 0x83400681650122 0x4c0048133001b 0x2024498894f0002 0x145c03484ef0d86)))) (q (q (q (w 0x1282004c0df07a2 0x1e5c4b689270282 0x1c0c086800f0f3a 0x4dc0a540218e02) (w 0x4cc1068097043e 0x4c15082c50386 0x13bc361894f0002 0x2dc2e680210776)) (q (w 0x1941dd80d3006a 0x253c03485170012 0x10c36188091262 0x2606880df09de) (w 0x14ac14c809d013d 0x1a9c244814502fa 0x1e740f18a1b0dda 0x256c0b680930196))) (q (q (w 0x8dc3a787a90ca2 0x145c1408005060a 0x145c498894f001a 0x6541948ac8801b) (w 0x12844a58651016a 0x8e39c87670f52 0x46c04b815d043d 0x1b44002800f041a)) (q (w 0x2dc1dc85cd0046 0x145c00683bb01a6 0x24c44a7801300d2 0x4161815f0086) (w 0x37c00480451012 0x18a002c6c309de 0x19b408f80150396 0x49c008885904f6))))) (q (q (q (q (w 0x9ec107837f014a 0x1e7450d89df02be 0x83426683050c8a 0x253c02184ef02ca) (w 0x1cc15e866d0692 0x1400580171012 0x72002c0010026 0x6c0488afd117e)) (q (w 0x60c00f820d004e 0x253c297806909e2 0x2e340af880909de 0x1b0c00080050026) (w 0xc1401986448013 0x13340488165041a 0x24039800b002e 0x57c4a7880909de))) (q (q (w 0x40098005171a 0x260b38808800b 0x1e12005c005014d 0x3a43cb828b090a) (w 0x1fc4048517020e 0x1cc02180050002 0x2e277894f0016 0x2440db802b074d)) (q (w 0xe411d894700b6 0x253c026815f0152 0x1415e807f1012 0x1a400080130016) (w 0x82006c0df0d86 0x6cc16285490766 0xa84498894f0386 0x242c1e483a6801f)))) (q (q (q (w 0x150419e894700b6 0x1704007803b0152 0xb404787190b62 0x2024068800d00ca) (w 0x4c00584ef057a 0x1403f85910002 0x3606f86c3129e 0x57c56680030419)) (q (w 0x1b0c06f800d0012 0x4009800b1012 0x253c002807f0b22 0x2a040a680068007) (w 0x1644404815f0d6a 0x2c544a7800500fe 0x1c2c3aa80191382 0x1e743cb87a11436))) (q (w 0xc03984cd020e 0x4009807f129e 0x18bc00584ef000a 0xa6) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  intro h32 h42 h43 h44 h50 h52 h58 h59 h61 h64 h96 h107 h112 h114 h122 h123 h125 h188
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
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438413 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3985,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1041,Z1881,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z370 1),(R Z4121 u42 42),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1223 57),(R Z2062 u112 112),Z3325⟩,⟨Z619,Z1481,Z2424,Z3581⟩,⟨(R u50 Z858 50),(R u96 Z1639 96),(R (R Z2752 u113 113) u125 125),Z3829⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4040 u112 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1076 6),(R u6 Z1925 6),(R u57 Z2928 57)⟩,⟨⟨Z448,(R Z4155 u60 60),Z448,Z448⟩,Z1322,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3384⟩,⟨(R u70 Z664 70),(R u96 Z1518 96),(R u57 Z2502 57),Z3652⟩,⟨Z916,(R Z1715 u42 42),Z2783,Z3878⟩⟩,⟨⟨⟨Z161,(R Z4066 u42 42),Z161,Z161⟩,(R u7 Z1120 7),(R u7 Z1968 7),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z495,Z1378,(R (R Z2323 u105 105) u125 125),Z3469⟩,⟨(R u7 Z703 7),(R u96 Z1563 96),(R (R Z2641 u113 113) u123 123),Z3735⟩,⟨Z950,Z1769,Z2815,(R Z3917 u42 42)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4089,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1163,Z2005,(R Z3261 u125 125)⟩,⟨Z575,Z1421,Z2363,Z3545⟩,⟨(R u96 Z771 96),(R u96 Z1617 96),(R Z2695 u114 114),Z3782⟩,⟨Z999,Z1837,Z2841,Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3997,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1051 u69 69),Z1889,Z2890⟩,⟨⟨(R u1 Z383 1),Z4135,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1270,(R u57 (R u43 Z2080 43) 57),Z3333⟩,⟨(R Z628 u69 69),Z1491,Z2439,Z3593⟩,⟨Z873,(R u1 Z1649 1),(R u50 Z2758 50),Z3837⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4045 u60 60),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1093 70),(R u70 Z1941 70),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z459,(R Z4159 u60 60),Z459,Z459⟩,(R Z1344 u59 59),(R (R Z2271 u107 107) u112 112),Z3412⟩,⟨(R u70 Z674 70),Z1534,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3661⟩,⟨Z925,Z1730,Z2794,Z3882⟩⟩,⟨⟨⟨Z188,Z4073,Z188,Z188⟩,(R u7 Z1129 7),(R u7 Z1977 7),Z3211⟩,⟨(R Z522 u107 107),Z1405,(R (R Z2328 u105 105) u125 125),Z3481⟩,⟨(R u71 Z717 71),(R u96 Z1567 96),(R (R Z2646 u113 113) u123 123),Z3746⟩,⟨(R Z973 u52 52),Z1784,Z2821,Z3929⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4107,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1190,Z2019,Z3295⟩,⟨Z579,Z1442,(R u43 Z2383 43),Z3563⟩,⟨(R u1 Z795 1),(R u96 Z1622 96),Z2700,Z3787⟩,⟨Z1004,Z1847,Z2846,(R Z3963 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4010 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1056 u69 69),(R Z1900 u69 69),Z2906⟩,⟨⟨(R u65 Z399 65),(R Z4141 u112 112),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1280,(R u122 Z2157 122),Z3351⟩,⟨(R u6 Z642 6),(R u96 Z1508 96),(R Z2459 u64 64),Z3613⟩,⟨(R Z896 u114 114),(R u65 Z1670 65),(R u50 Z2764 50),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4054,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),(R u70 Z1949 70),(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨Z472,Z4163,Z472,Z472⟩,Z1365,(R Z2297 u61 61),Z3422⟩,⟨Z686,Z1549,(R (R Z2615 u52 52) u59 59),Z3670⟩,⟨Z931,(R Z1745 u114 114),Z2806,Z3886⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4078,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),(R u71 Z1993 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z527,Z1409,Z2337,Z3508⟩,⟨(R u71 Z726 71),Z1572,Z2681,Z3760⟩,⟨Z981,Z1799,Z2833,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4111,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1196,Z2028,(R u96 Z3305 96)⟩,⟨(R Z601 u5 5),Z1457,(R u43 Z2388 43),Z3569⟩,⟨(R u65 Z821 65),(R u96 Z1628 96),(R Z2722 u61 61),Z3805⟩,⟨(R Z1025 u5 5),Z1851,Z2853,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1067 6),(R u6 Z1918 6),Z2910⟩,⟨⟨Z424,(R Z4145 u112 112),Z424,Z424⟩,(R Z1294 u58 58),(R Z2165 u105 105),Z3376⟩,⟨(R u6 Z650 6),Z1512,(R u57 (R u50 Z2493 50) 57),Z3635⟩,⟨Z905,Z1693,(R u50 Z2770 50),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4059,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1110,Z1958,Z3096⟩,⟨⟨Z480,Z4167,Z480,Z480⟩,(R Z1373 u123 123),Z2304,Z3434⟩,⟨(R u7 Z695 7),(R Z1555 u32 32),(R Z2620 u59 59),Z3718⟩,⟨Z942,Z1752,Z2811,Z3908⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4085,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),(R u71 Z2000 71),Z3257⟩,⟨Z554,Z1415,(R Z2351 u42 42),Z3517⟩,⟨(R u71 Z732 71),Z1578,Z2691,Z3775⟩,⟨Z990,Z1828,Z2837,Z3946⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4117 u42 42),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1204 96),Z2043,Z3318⟩,⟨Z612,(R (R Z1477 u89 89) u125 125),(R u43 Z2394 43),Z3575⟩,⟨Z845,(R u96 Z1635 96),(R (R Z2747 u113 113) u125 125),Z3824⟩,⟨Z1034,Z1869,Z2857,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3986,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1043,Z1883,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z373 1),(R Z4122 u42 42),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1225 57),(R Z2063 u112 112),Z3326⟩,⟨Z622,Z1486,(R (R Z2430 u107 107) u112 112),Z3582⟩,⟨(R u50 Z860 50),Z1640,Z2753,Z3830⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4042,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1086 70),(R u70 Z1935 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z450,Z4156,Z450,Z450⟩,Z1328,(R (R u43 Z2196 43) u59 59),Z3385⟩,⟨(R u70 Z667 70),(R u96 Z1519 96),(R u50 Z2548 50),Z3653⟩,⟨Z919,Z1720,Z2787,Z3879⟩⟩,⟨⟨⟨Z162,Z4068,Z162,Z162⟩,(R u7 Z1122 7),(R u7 Z1971 7),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z501,Z1389,(R (R Z2325 u105 105) u125 125),Z3470⟩,⟨(R u7 Z704 7),(R u96 Z1564 96),(R (R Z2642 u113 113) u123 123),Z3737⟩,⟨Z951,Z1773,Z2817,(R Z3918 u42 42)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4102 u42 42),(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1184 u32 32),Z2011,(R (R Z3263 u123 123) u125 125)⟩,⟨Z576,Z1425,Z2365,Z3546⟩,⟨(R u96 Z777 96),(R u96 Z1618 96),(R Z2696 u114 114),Z3783⟩,⟨Z1001,Z1839,Z2843,(R Z3957 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4003,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1053 u69 69),Z1890,Z2896⟩,⟨⟨(R u1 Z385 1),Z4136,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1271,(R u57 Z2081 57),Z3335⟩,⟨Z633,Z1499,Z2450,Z3596⟩,⟨Z882,(R u1 Z1650 1),(R u50 Z2760 50),Z3839⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4046,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1095 70),(R u70 Z1944 70),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z460,Z4160,Z460,Z460⟩,(R Z1345 u59 59),(R (R Z2274 u107 107) u112 112),Z3413⟩,⟨(R u70 Z677 70),Z1545,(R (R u50 Z2566 50) u58 58),Z3663⟩,⟨Z926,(R Z1742 u114 114),(R Z2800 u114 114),Z3883⟩⟩,⟨⟨⟨Z190,(R Z4074 u60 60),Z190,Z190⟩,(R u7 Z1130 7),(R u7 Z1978 7),Z3231⟩,⟨(R Z524 u107 107),(R u96 Z1406 96),Z2329,Z3498⟩,⟨(R u71 Z720 71),(R u96 Z1569 96),Z2678,Z3756⟩,⟨(R Z975 u52 52),(R Z1794 u107 107),Z2823,Z3930⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4108,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1191 96),Z2022,(R u96 Z3297 96)⟩,⟨Z580,(R Z1450 u61 61),Z2385,Z3564⟩,⟨(R u1 Z798 1),(R u96 Z1623 96),Z2704,Z3789⟩,⟨Z1017,Z1848,Z2847,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,(R Z1901 u69 69),Z2907⟩,⟨⟨(R u65 Z405 65),(R Z4142 u112 112),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1291 u58 58),(R u122 Z2159 122),Z3372⟩,⟨(R u6 Z644 6),(R u96 Z1509 96),(R (R Z2460 u44 44) u64 64),Z3620⟩,⟨(R Z897 u114 114),(R u65 Z1673 65),(R u50 Z2765 50),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4055 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1102 70),(R u70 Z1950 70),(R u122 Z3089 122)⟩,⟨⟨Z473,Z4164,Z473,Z473⟩,(R (R Z1370 u89 89) u123 123),(R Z2299 u61 61),Z3424⟩,⟨(R u7 Z688 7),Z1550,(R (R Z2616 u52 52) u59 59),Z3689⟩,⟨Z933,Z1746,Z2807,Z3896⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4079 u42 42),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R u71 Z1994 71),(R (R Z3236 u59 59) u64 64)⟩,⟨Z530,Z1410,Z2339,Z3509⟩,⟨(R u71 Z727 71),Z1573,Z2682,Z3761⟩,⟨Z984,Z1800,Z2834,Z3936⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4112,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1198 96),Z2033,(R u96 Z3308 96)⟩,⟨(R Z602 u5 5),Z1462,(R u43 Z2389 43),Z3570⟩,⟨(R u65 Z824 65),(R u96 Z1629 96),(R Z2725 u61 61),Z3806⟩,⟨(R Z1027 u5 5),Z1852,Z2854,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4031,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),(R u6 Z1920 6),Z2911⟩,⟨⟨Z427,(R Z4146 u112 112),Z427,Z427⟩,(R u122 Z1308 122),(R u43 Z2181 43),Z3378⟩,⟨(R u6 Z651 6),Z1513,(R u57 (R u50 Z2496 50) 57),Z3639⟩,⟨Z907,(R u50 Z1696 50),(R u50 Z2771 50),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4060 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1113 7),(R u7 Z1962 7),(R Z3103 u123 123)⟩,⟨(R u43 Z484 43),(R (R Z1374 u89 89) u123 123),Z2306,Z3437⟩,⟨(R u7 Z697 7),(R Z1558 u32 32),Z2627,Z3719⟩,⟨Z945,(R u43 Z1754 43),Z2812,Z3910⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4086,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1155 71),(R u71 Z2002 71),(R (R Z3258 u123 123) u125 125)⟩,⟨Z560,(R u96 Z1418 96),Z2360,Z3519⟩,⟨Z739,Z1579,Z2692,Z3776⟩,⟨Z992,Z1830,Z2838,Z3948⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4118 u42 42),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1207 96),Z2049,Z3319⟩,⟨Z613,(R Z1478 u125 125),(R u43 Z2399 43),Z3577⟩,⟨Z847,(R u96 Z1636 96),(R (R Z2748 u113 113) u125 125),Z3826⟩,⟨Z1035,(R Z1874 u5 5),Z2859,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3993 u42 42),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1045,Z1884,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z377 1),(R Z4132 u112 112),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1229 57),(R u57 (R u43 Z2076 43) 57),Z3327⟩,⟨Z625,Z1488,(R (R Z2433 u107 107) u112 112),Z3589⟩,⟨(R u50 Z863 50),(R u1 Z1644 1),(R u50 Z2754 50),Z3833⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4043,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1089 70),(R u70 Z1938 70),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z451,Z4157,Z451,Z451⟩,Z1330,Z2264,Z3386⟩,⟨(R u70 Z668 70),(R u96 Z1523 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3654⟩,⟨Z921,Z1721,Z2788,Z3880⟩⟩,⟨⟨⟨Z164,(R Z4069 u112 112),Z164,Z164⟩,(R u7 Z1124 7),(R u7 Z1974 7),(R (R Z3183 u58 58) u61 61)⟩,⟨Z503,(R (R Z1400 u32 32) u60 60),(R Z2326 u125 125),Z3472⟩,⟨(R u7 Z706 7),(R u96 Z1565 96),(R (R Z2644 u113 113) u123 123),Z3739⟩,⟨Z952,Z1775,Z2818,Z3927⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4104,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1187 u32 32),Z2016,Z3292⟩,⟨Z577,Z1428,(R Z2381 u112 112),Z3547⟩,⟨(R Z787 u112 112),(R u96 Z1620 96),(R Z2697 u114 114),Z3784⟩,⟨Z1002,Z1841,Z2844,(R Z3958 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4005,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1054 u69 69),Z1892,Z2900⟩,⟨⟨(R u1 Z386 1),(R Z4137 u60 60),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1274,(R u57 Z2083 57),Z3339⟩,⟨(R u6 Z635 6),Z1500,(R (R Z2456 u44 44) u64 64),Z3598⟩,⟨(R Z894 u114 114),(R u1 Z1655 1),Z2761,Z3840⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4047,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1097 70),(R u70 Z1946 70),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z463,Z4161,Z463,Z463⟩,(R Z1346 u59 59),Z2276,Z3415⟩,⟨(R u70 Z679 70),Z1546,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3665⟩,⟨Z928,(R Z1743 u114 114),(R Z2801 u114 114),Z3884⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4075,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1139 71),(R u71 Z1988 71),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z525 u107 107),(R u96 Z1407 96),Z2332,Z3500⟩,⟨(R u71 Z721 71),(R u96 Z1570 96),Z2679,Z3758⟩,⟨Z978,(R Z1796 u107 107),Z2824,Z3932⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4109,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1193,Z2023,(R u96 Z3299 96)⟩,⟨Z584,(R Z1451 u61 61),Z2386,Z3566⟩,⟨(R u1 Z804 1),(R u96 Z1625 96),Z2706,Z3801⟩,⟨Z1019,Z1849,Z2849,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4021 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1060 6),Z1905,Z2908⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4143 u112 112),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1292 u58 58),(R u122 Z2160 122),Z3373⟩,⟨(R u6 Z647 6),(R u96 Z1510 96),(R (R Z2461 u44 44) u64 64),Z3632⟩,⟨Z898,(R u65 Z1679 65),Z2767,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4057,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),(R u70 Z1951 70),(R u122 Z3090 122)⟩,⟨⟨Z474,(R Z4165 u60 60),Z474,Z474⟩,(R (R Z1371 u89 89) u123 123),(R Z2300 u61 61),Z3425⟩,⟨(R u7 Z691 7),Z1552,(R (R Z2618 u52 52) u59 59),Z3690⟩,⟨Z937,(R u43 Z1748 43),Z2808,Z3901⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4082 u112 112),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),(R u71 Z1997 71),Z3245⟩,⟨Z532,(R u96 Z1412 96),Z2343,Z3512⟩,⟨(R u71 Z729 71),Z1575,Z2683,Z3762⟩,⟨Z986,(R Z1821 u44 44),Z2835,Z3938⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4114 u42 42),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1200 96),Z2034,(R Z3311 u112 112)⟩,⟨Z609,Z1468,Z2390,Z3572⟩,⟨(R u65 Z830 65),(R u96 Z1633 96),Z2729,Z3820⟩,⟨(R Z1028 u5 5),Z1860,Z2855,(R Z3973 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4034,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1071 6),(R u6 Z1923 6),(R u57 Z2926 57)⟩,⟨⟨Z433,Z4153,Z433,Z433⟩,(R u122 Z1315 122),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3380⟩,⟨(R u6 Z653 6),Z1516,(R u57 (R u50 Z2497 50) 57),Z3641⟩,⟨Z909,(R u50 Z1699 50),Z2781,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4061,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1116 7),(R u7 Z1965 7),Z3158⟩,⟨(R u43 Z490 43),Z1375,Z2311,Z3441⟩,⟨(R u7 Z700 7),(R u96 Z1561 96),Z2630,Z3722⟩,⟨Z947,(R u43 Z1760 43),Z2813,Z3912⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4087 u60 60),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1156 71),(R u71 Z2003 71),(R (R Z3259 u123 123) u125 125)⟩,⟨Z571,(R u96 Z1419 96),Z2361,Z3524⟩,⟨Z746,Z1586,Z2693,Z3778⟩,⟨Z993,Z1833,Z2839,Z3950⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4119 u42 42),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1212,(R Z2059 u112 112),Z3320⟩,⟨Z616,(R (R Z1479 u89 89) u125 125),(R u43 Z2401 43),Z3578⟩,⟨(R u50 Z854 50),(R u96 Z1637 96),(R Z2750 u125 125),Z3827⟩,⟨Z1037,(R Z1875 u5 5),Z2862,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3994 u42 42),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1048,Z1886,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4134,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1269,(R u57 (R u43 Z2078 43) 57),Z3331⟩,⟨(R Z627 u69 69),Z1490,Z2437,Z3591⟩,⟨Z872,(R u1 Z1647 1),Z2755,Z3835⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4044,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1091 70),(R u70 Z1940 70),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z454,Z4158,Z454,Z454⟩,Z1333,Z2269,Z3388⟩,⟨(R u70 Z673 70),Z1532,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3656⟩,⟨Z924,Z1724,Z2793,Z3881⟩⟩,⟨⟨⟨Z187,Z4072,Z187,Z187⟩,(R u7 Z1127 7),(R u7 Z1976 7),(R Z3208 u125 125)⟩,⟨Z506,(R u96 Z1402 96),(R (R Z2327 u105 105) u125 125),Z3479⟩,⟨(R u71 Z714 71),(R u96 Z1566 96),(R Z2645 u123 123),Z3742⟩,⟨Z972,Z1778,Z2820,Z3928⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4105 u112 112),(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1189 u32 32),Z2017,(R u96 Z3294 96)⟩,⟨Z578,Z1430,Z2382,Z3550⟩,⟨Z792,(R u96 Z1621 96),(R Z2699 u114 114),Z3786⟩,⟨Z1003,Z1846,Z2845,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4009 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1055 u69 69),Z1895,Z2903⟩,⟨⟨(R u65 Z396 65),Z4139,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1275,(R u122 Z2155 122),Z3341⟩,⟨(R u6 Z638 6),(R Z1505 u32 32),(R (R Z2458 u44 44) u64 64),Z3610⟩,⟨(R Z895 u114 114),(R u1 Z1656 1),Z2762,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4052 u42 42),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1099 70),(R u70 Z1947 70),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z468,(R Z4162 u60 60),Z468,Z468⟩,(R Z1348 u59 59),Z2283,Z3417⟩,⟨Z682,Z1547,Z2594,Z3668⟩,⟨Z929,(R Z1744 u114 114),(R Z2805 u114 114),Z3885⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4076,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1142 71),(R u71 Z1991 71),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z526 u107 107),(R u96 Z1408 96),Z2333,Z3501⟩,⟨(R u71 Z723 71),Z1571,Z2680,Z3759⟩,⟨Z979,(R Z1798 u107 107),Z2829,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4110 u60 60),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u96 Z1194 96),Z2025,(R u96 Z3303 96)⟩,⟨Z590,(R Z1453 u61 61),(R u43 Z2387 43),Z3568⟩,⟨Z814,(R u96 Z1626 96),(R Z2721 u61 61),Z3803⟩,⟨Z1022,Z1850,Z2850,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4029 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),(R u6 Z1912 6),Z2909⟩,⟨⟨Z421,(R (R Z4144 u60 60) u112 112),Z421,Z421⟩,(R Z1293 u58 58),(R u122 Z2163 122),Z3375⟩,⟨(R u6 Z648 6),(R u96 Z1511 96),(R u57 (R u50 Z2490 50) 57),Z3633⟩,⟨Z903,(R (R Z1687 u105 105) u113 113),Z2768,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4058,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1105,Z1952,(R u122 Z3093 122)⟩,⟨⟨(R u43 Z478 43),(R Z4166 u60 60),(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R Z1372 u89 89) u123 123),(R Z2301 u61 61),Z3432⟩,⟨(R u7 Z694 7),Z1553,(R (R Z2619 u52 52) u59 59),Z3716⟩,⟨Z939,(R u43 Z1751 43),Z2810,Z3906⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4084,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),(R u71 Z1999 71),Z3247⟩,⟨(R Z552 u44 44),(R u96 Z1414 96),Z2345,Z3515⟩,⟨(R u71 Z730 71),Z1576,Z2690,Z3763⟩,⟨Z987,(R (R Z1824 u44 44) u52 52),Z2836,Z3941⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z4115 u42 42) u112 112),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1202,Z2038,Z3317⟩,⟨Z610,(R (R Z1476 u89 89) u125 125),Z2392,Z3574⟩,⟨(R (R Z840 u89 89) u113 113),(R u96 Z1634 96),Z2742,Z3823⟩,⟨Z1032,Z1866,Z2856,(R Z3974 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4037 u42 42),Z35,Z35⟩,(R u6 Z1074 6),(R u6 Z1924 6),(R u57 Z2927 57)⟩,⟨⟨(R Z443 u42 42),Z4154,(R Z443 u42 42),(R Z443 u42 42)⟩,(R Z1316 u89 89),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3382⟩,⟨(R u70 Z661 70),Z1517,(R u57 Z2499 57),Z3645⟩,⟨Z913,(R u50 Z1705 50),Z2782,Z3877⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,(R u7 Z1118 7),(R u7 Z1967 7),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u43 Z493 43),Z1377,Z2317,Z3446⟩,⟨(R u7 Z701 7),(R u96 Z1562 96),Z2639,Z3733⟩,⟨Z949,(R u43 Z1763 43),Z2814,Z3916⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4088,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1158,(R u71 Z2004 71),(R (R Z3260 u123 123) u125 125)⟩,⟨Z574,(R u96 Z1420 96),Z2362,Z3525⟩,⟨(R Z760 u32 32),(R u96 Z1615 96),(R Z2694 u114 114),Z3780⟩,⟨Z998,Z1834,Z2840,Z3952⟩⟩,⟨⟨⟨Z368,(R (R Z4120 u42 42) u60 60),Z368,Z368⟩,(R u57 Z1220 57),(R Z2061 u112 112),Z3321⟩,⟨Z618,(R (R Z1480 u89 89) u125 125),Z2422,Z3579⟩,⟨Z856,(R u96 Z1638 96),(R (R Z2751 u113 113) u125 125),Z3828⟩,⟨Z1039,Z1880,(R (R Z2880 u52 52) u64 64),Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
