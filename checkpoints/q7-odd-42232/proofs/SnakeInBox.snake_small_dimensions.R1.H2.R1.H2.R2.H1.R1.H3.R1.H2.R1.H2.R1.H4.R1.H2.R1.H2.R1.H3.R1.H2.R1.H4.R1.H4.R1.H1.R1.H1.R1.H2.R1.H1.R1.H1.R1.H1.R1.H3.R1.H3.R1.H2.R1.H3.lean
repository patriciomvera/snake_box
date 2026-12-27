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
private def s2166896 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 129207314768067) (lf 141841429446674) (lf 141841429446674)) (node (lf 10805829787) (lf 6308986912) (lf 10805829787) (lf 10805829787)) (node (lf 3288703013) (lf 140203907735787) (lf 3288703013) (lf 3288703013)) (node (lf 1548349) (lf 3178801) (lf 1548349) (lf 1548349))) (node (node (lf 1695903) (lf 14966989007) (lf 1695903) (lf 1695903)) (node (lf 11476983971) (lf 60480052543558) (lf 11476983971) (lf 11476983971)) (node (lf 1450033) (lf 62129789829168) (lf 1450033) (lf 1450033)) (node (lf 12819325111) (lf 100066832859176) (lf 12819325111) (lf 12819325111))) (node (node (lf 100615985504407) (lf 6308904982) (lf 100615985504407) (lf 100615985504407)) (node (lf 127004935774371) (lf 130857723322570) (lf 127004935774371) (lf 127004935774371)) (node (lf 30789681315860) (lf 8523595838) (lf 30789681315860) (lf 30789681315860)) (node (lf 1153025970829459632) (lf 1917034) (lf 1153025970829459632) (lf 1153025970829459632))) (node (node (lf 981871590655615122) (lf 8523604059) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 128105521225897) (lf 1957999) (lf 128105521225897) (lf 128105521225897)) (node (lf 466985) (lf 3227907) (lf 466985) (lf 466985)) (lf 127007486189767))) (node (node (node (lf 1122313) (lf 7315497029) (lf 1122313) (lf 1122313)) (node (lf 14966579355) (lf 843875) (lf 14966579355) (lf 14966579355)) (node (lf 12684992683) (lf 140203907735759) (lf 12684992683) (lf 12684992683)) (node (lf 12685107357) (lf 3277119) (lf 12685107357) (lf 12685107357))) (node (node (lf 10403094675) (lf 16040845519) (lf 10403094675) (lf 10403094675)) (node (lf 335909) (lf 130857454854310) (lf 335909) (lf 335909)) (node (lf 11879702697) (lf 9445818464107209818288) (lf 11879702697) (lf 11879702697)) (node (lf 12819292335) (lf 102266795671606) (lf 12819292335) (lf 12819292335))) (node (node (lf 252219172996694024) (lf 1794139) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 100617059360931) (lf 7584194667) (lf 100617059360931) (lf 100617059360931)) (node (lf 252231819058266134) (lf 140754603065534) (lf 252231819058266134) (lf 252231819058266134)) (node (lf 4765294659) (lf 128658296356966) (lf 4765294659) (lf 4765294659))) (node (node (lf 6241394717) (lf 8523604047) (lf 6241394717) (lf 6241394717)) (node (lf 8560118009301034107016) (lf 62129856897103) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12416639129) (lf 3195149) (lf 12416639129) (lf 12416639129)) (lf 44535120453641))) (node (node (node (lf 11275534473) (lf 15906480331) (lf 11275534473) (lf 11275534473)) (node (lf 1318945) (lf 7181492323) (lf 1318945) (lf 1318945)) (node (lf 4228243495) (lf 131407411994799) (lf 4228243495) (lf 4228243495)) (node (lf 1564735) (lf 3285391) (lf 1564735) (lf 1564735))) (node (node (lf 1677893651) (lf 7583965257) (lf 1677893651) (lf 1677893651)) (node (lf 1368103) (lf 130857387475110) (lf 1368103) (lf 1368103)) (node (lf 16174686377) (lf 679987) (lf 16174686377) (lf 16174686377)) (node (lf 17114325151) (lf 139650191573046) (lf 17114325151) (lf 17114325151))) (node (node (lf 102815008792731) (lf 122060556427418) (lf 102815008792731) (lf 102815008792731)) (node (lf 819750800968704162) (lf 7584194605) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 855785096552431766) (lf 17249067249) (lf 855785096552431766) (lf 855785096552431766)) (lf 1459208065542299714)) (node (node (lf 12684861595) (lf 8523603999) (lf 12684861595) (lf 12684861595)) (node (lf 102815948431523) (lf 69826438324327) (lf 102815948431523) (lf 102815948431523)) (node (lf 34638710399019) (lf 3211535) (lf 34638710399019) (lf 34638710399019)) (lf 120410416455883))) (node (node (node (lf 1417373) (lf 6375989319) (lf 1417373) (lf 1417373)) (node (lf 10805813401) (lf 6577225764) (lf 10805813401) (lf 10805813401)) (node (lf 11745452199) (lf 140203773452463) (lf 11745452199) (lf 11745452199)) (node (lf 69823216672815) (lf 3219847) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 3691192343) (lf 680003) (lf 3691192343) (lf 3691192343)) (node (lf 56628540203047) (lf 131957033582760) (lf 56628540203047) (lf 56628540203047)) (node (lf 417811) (lf 2089087) (lf 417811) (lf 417811)) (node (lf 140200551833759) (lf 139650460008506) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 120409073885339) (lf 14832853149) (lf 120409073885339) (lf 120409073885339)) (node (lf 252227970163589156) (lf 15906726093) (lf 252227970163589156) (lf 252227970163589156)) (node (lf 466999) (lf 3162371) (lf 466999) (lf 466999)) (lf 6912794691)) (node (node (lf 4228128799) (lf 122610177917086) (lf 4228128799) (lf 4228128799)) (node (lf 129205167055019) (lf 69826438291535) (lf 129205167055019) (lf 129205167055019)) (node (lf 104466222637226) (lf 3195163) (lf 104466222637226) (lf 104466222637226)) (lf 129207314784459)))) (node (node (node (node (lf 1597587) (lf 981897982156300482) (lf 1597587) (lf 1597587)) (node (lf 10805829783) (lf 51683221176352) (lf 10805829783) (lf 10805829783)) (node (lf 4094042157) (lf 132507192090831) (lf 4094042157) (lf 4094042157)) (node (lf 4094124077) (lf 3326257) (lf 4094124077) (lf 4094124077))) (node (node (lf 1695919) (lf 14966972619) (lf 1695919) (lf 1695919)) (node (lf 93469629776035) (lf 60480052543526) (lf 93469629776035) (lf 93469629776035)) (node (lf 62125695672361) (lf 62129789599792) (lf 62125695672361) (lf 62125695672361)) (node (lf 12819325103) (lf 102265856147496) (lf 12819325103) (lf 12819325103))) (node (node (lf 86871620378770) (lf 5503500310) (lf 86871620378770) (lf 86871620378770)) (node (lf 100617059377319) (lf 130857723322538) (lf 100617059377319) (lf 100617059377319)) (node (lf 1499191) (lf 69826371108926) (lf 1499191) (lf 1499191)) (node (lf 1153025970829459616) (lf 1966192) (lf 1153025970829459616) (lf 1153025970829459616))) (node (node (lf 1286173) (lf 778319) (lf 1286173) (lf 1286173)) (node (lf 6789194545579406164104) (lf 62129856929895) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 466969) (lf 3350935) (lf 466969) (lf 466969)) (lf 127007486173379))) (node (node (node (lf 145140366901257) (lf 7315628109) (lf 145140366901257) (lf 145140366901257)) (node (lf 12819095703) (lf 876643) (lf 12819095703) (lf 12819095703)) (node (lf 15906218155) (lf 140203907735727) (lf 15906218155) (lf 15906218155)) (node (lf 1548475) (lf 3350935) (lf 1548475) (lf 1548475))) (node (node (lf 10403111059) (lf 1712209) (lf 10403111059) (lf 10403111059)) (node (lf 368677) (lf 1071984270166769830) (lf 368677) (lf 368677)) (node (lf 16174686383) (lf 9445818464106941382832) (lf 16174686383) (lf 16174686383)) (node (lf 12819292319) (lf 1490998) (lf 12819292319) (lf 12819292319))) (node (node (lf 6789122479188201341064) (lf 423388948615282714) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 127005338427555) (lf 7315742797) (lf 127005338427555) (lf 127005338427555)) (node (lf 104465954168998) (lf 140754602934462) (lf 104465954168998) (lf 104465954168998)) (node (lf 13624729795) (lf 131956831289446) (lf 13624729795) (lf 13624729795))) (node (node (lf 4093878293) (lf 8523603999) (lf 4093878293) (lf 4093878293)) (node (lf 1400875) (lf 62129856897071) (lf 1400875) (lf 1400875)) (node (lf 101717107875993) (lf 3244301) (lf 101717107875993) (lf 101717107875993)) (lf 44535120437257))) (node (node (node (lf 13423018121) (lf 14027432133) (lf 13423018121) (lf 13423018121)) (node (lf 2214846489) (lf 6913024067) (lf 2214846489) (lf 2214846489)) (node (lf 7449468967) (lf 140203773485263) (lf 7449468967) (lf 7449468967)) (node (lf 69823216705591) (lf 3342703) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1946361877) (lf 114912791199944) (lf 1946361877) (lf 1946361877)) (node (lf 56627600613411) (lf 132506789404841) (lf 56627600613411) (lf 56627600613411)) (node (lf 1080961229026328744) (lf 6577340466) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 140200551866551) (lf 1523770) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 120407194837147) (lf 120960977551514) (lf 120407194837147) (lf 120407194837147)) (node (lf 1035923583082487970) (lf 16175177963) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 104465886920854) (lf 2105599) (lf 104465886920854) (lf 104465886920854)) (lf 1630279)) (node (node (lf 14832345243) (lf 140202699612367) (lf 14832345243) (lf 14832345243)) (node (lf 129204227498147) (lf 61030076833839) (lf 129204227498147) (lf 129204227498147)) (node (lf 279256166205636650) (lf 3244303) (lf 279256166205636650) (lf 279256166205636650)) (lf 129206509478091))) (node (node (node (lf 13691617436) (lf 7449731143) (lf 13691617436) (lf 13691617436)) (node (lf 88521290514584) (lf 7248314404) (lf 88521290514584) (lf 88521290514584)) (node (lf 12819226791) (lf 8855513644349823500462) (lf 12819226791) (lf 12819226791)) (node (lf 69823216672799) (lf 92369177608216) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 3691175955) (lf 679955) (lf 3691175955) (lf 3691175955)) (node (lf 10846928735012546469922) (lf 131957033337000) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 3959873587) (lf 69826438225983) (lf 3959873587) (lf 3959873587)) (node (lf 17248526513) (lf 1638472) (lf 17248526513) (lf 17248526513))) (node (node (lf 102815008776339) (lf 121510666272924) (lf 102815008776339) (lf 102815008776339)) (node (lf 252227970163572744) (lf 15906726061) (lf 252227970163572744) (lf 252227970163572744)) (node (lf 3825655849) (lf 3187075) (lf 3825655849) (lf 3825655849)) (lf 6912860231)) (node (node (lf 2080595991) (lf 139652943790238) (lf 2080595991) (lf 2080595991)) (node (lf 129205167022243) (lf 69826438291503) (lf 129205167022243) (lf 129205167022243)) (node (lf 104466222637210) (lf 3178785) (lf 104466222637210) (lf 104466222637210)) (lf 120410416439491)))) (node (node (node (node (lf 1597603) (lf 5436448837) (lf 1597603) (lf 1597603)) (node (lf 14966595743) (lf 6308888608) (lf 14966595743) (lf 14966595743)) (node (lf 7315365933) (lf 132507192090799) (lf 7315365933) (lf 7315365933)) (node (lf 4094124061) (lf 3178813) (lf 4094124061) (lf 4094124061))) (node (node (lf 13825851550) (lf 14966972615) (lf 13825851550) (lf 13825851550)) (node (lf 1351717) (lf 56631426072614) (lf 1351717) (lf 1351717)) (node (lf 1369121227842879528) (lf 62129655382064) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12819325087) (lf 1376296) (lf 12819325087) (lf 12819325087))) (node (node (lf 100066162565266) (lf 6308806678) (lf 100066162565266) (lf 100066162565266)) (node (lf 127005338443943) (lf 130857655943338) (lf 127005338443943) (lf 127005338443943)) (node (lf 279253966913945638) (lf 140203773386943) (lf 279253966913945638) (lf 279253966913945638)) (node (lf 1153025970829394080) (lf 2080894) (lf 1153025970829394080) (lf 1153025970829394080))) (node (node (lf 2214830107) (lf 1040479) (lf 2214830107) (lf 2214830107)) (node (lf 8560081976655523119240) (lf 69826572574827) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 3825541145) (lf 3178761) (lf 3825541145) (lf 3825541145)) (lf 113263121064130))) (node (node (node (lf 145140367032329) (lf 14027432139) (lf 145140367032329) (lf 145140367032329)) (node (lf 14966579351) (lf 811075) (lf 14966579351) (lf 14966579351)) (node (lf 15906349229) (lf 140203773485287) (lf 15906349229) (lf 15906349229)) (node (lf 12685107373) (lf 3342661) (lf 12685107373) (lf 12685107373))) (node (node (lf 84672462880915) (lf 7583965263) (lf 84672462880915) (lf 84672462880915)) (node (lf 11544076450) (lf 127558852591782) (lf 11544076450) (lf 11544076450)) (node (lf 11879686313) (lf 811091) (lf 11879686313) (lf 11879686313)) (node (lf 17114325175) (lf 128655075131446) (lf 17114325175) (lf 17114325175))) (node (node (lf 1269787) (lf 121510733373595) (lf 1269787) (lf 1269787)) (node (lf 127005875298467) (lf 7315742765) (lf 127005875298467) (lf 127005875298467)) (node (lf 104465954168982) (lf 1153061708313116862) (lf 104465954168982) (lf 104465954168982)) (node (lf 111063963566275) (lf 131957099724906) (lf 111063963566275) (lf 111063963566275))) (node (node (lf 6241361941) (lf 6376087583) (lf 6241361941) (lf 6241361941)) (node (lf 102816082665643) (lf 69826572574799) (lf 102816082665643) (lf 102816082665643)) (node (lf 12416524441) (lf 3260685) (lf 12416524441) (lf 12416524441)) (lf 8560262138234951729288))) (node (node (node (lf 630829) (lf 5436465223) (lf 630829) (lf 630829)) (node (lf 1297054836638056472) (lf 7248560196) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 7449600047) (lf 140203773485231) (lf 7449600047) (lf 7449600047)) (node (lf 69823216705583) (lf 3252619) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 1237015) (lf 131955422773452) (lf 1237015) (lf 1237015)) (node (lf 56628003282983) (lf 128108608430249) (lf 56628003282983) (lf 56628003282983)) (node (lf 450611) (lf 1941725) (lf 450611) (lf 450611)) (node (lf 140200551866543) (lf 128655343566906) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 102814874558611) (lf 1810525) (lf 102814874558611) (lf 102814874558611)) (node (lf 1384489) (lf 132507057873101) (lf 1384489) (lf 1384489)) (node (lf 1515577) (lf 17249067249) (lf 1515577) (lf 1515577)) (lf 5302198343)) (node (node (lf 14832378013) (lf 140202699612319) (lf 14832378013) (lf 14832378013)) (node (lf 129205167038635) (lf 69826438324303) (lf 129205167038635) (lf 129205167038635)) (node (lf 270248416591036442) (lf 3260687) (lf 270248416591036442) (lf 270248416591036442)) (lf 120410282221763))) (node (node (node (lf 148439304618014) (lf 7449862223) (lf 148439304618014) (lf 148439304618014)) (node (lf 2617548835) (lf 1892455) (lf 2617548835) (lf 2617548835)) (node (lf 16040452263) (lf 1974385) (lf 16040452263) (lf 16040452263)) (node (lf 11732412989545260630046) (lf 100065759117336) (lf 11732412989545260630046) (lf 11732412989545260630046))) (node (node (lf 3691241495) (lf 6376022087) (lf 3691241495) (lf 3691241495)) (node (lf 10847144907794660253730) (lf 495455339820105770) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 32989107339300) (lf 8523726942) (lf 32989107339300) (lf 32989107339300)) (node (lf 17248428193) (lf 1785946) (lf 17248428193) (lf 17248428193))) (node (node (lf 120409073901723) (lf 1826911) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716705222823) (lf 16175177933) (lf 101716705222823) (lf 101716705222823)) (node (lf 3825655833) (lf 3195139) (lf 3825655833) (lf 3825655833)) (lf 12027736546106405347394)) (node (node (lf 4228112407) (lf 139652943691934) (lf 4228112407) (lf 4228112407)) (node (lf 837765199746654370) (lf 110621361574202983892762670) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 103366643761306) (lf 3277089) (lf 103366643761306) (lf 103366643761306)) (lf 129206509461699)))) (node (node (node (node (lf 13020446866) (lf 6241755205) (lf 13020446866) (lf 13020446866)) (node (lf 10671579287) (lf 6174670880) (lf 10671579287) (lf 10671579287)) (node (lf 11879686315) (lf 140203907735783) (lf 11879686315) (lf 11879686315)) (node (lf 1423171021246398492) (lf 3277117) (lf 1423171021246398492) (lf 1423171021246398492))) (node (node (lf 1812127763) (lf 16040714439) (lf 1812127763) (lf 1812127763)) (node (lf 3020234789) (lf 130857454854342) (lf 3020234789) (lf 3020234789)) (node (lf 1369155862660497452) (lf 9445818464107210014896) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 17114325179) (lf 128654135607336) (lf 17114325179) (lf 17114325179))) (node (node (lf 1253401) (lf 1777816) (lf 1253401) (lf 1253401)) (node (lf 127005875314855) (lf 1941613) (lf 127005875314855) (lf 127005875314855)) (node (lf 279253966913945622) (lf 140754603065566) (lf 279253966913945622) (lf 279253966913945622)) (node (lf 1153025970560958624) (lf 139652607492186) (lf 1153025970560958624) (lf 1153025970560958624))) (node (node (lf 4093878299) (lf 778271) (lf 4093878299) (lf 4093878299)) (node (lf 8560118009301034123400) (lf 69826572574823) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12416639145) (lf 3178765) (lf 12416639145) (lf 12416639145)) (lf 1646665))) (node (node (node (lf 110512261243017) (lf 14832738507) (lf 110512261243017) (lf 110512261243017)) (node (lf 14966841503) (lf 811043) (lf 14966841503) (lf 14966841503)) (node (lf 1433647) (lf 131407411994831) (lf 1433647) (lf 1433647)) (node (lf 12685107357) (lf 3162439) (lf 12685107357) (lf 12685107357))) (node (node (lf 1220629) (lf 7583965261) (lf 1220629) (lf 1220629)) (node (lf 11544101029) (lf 1071984270166769830) (lf 11544101029) (lf 11544101029)) (node (lf 16174686381) (lf 811059) (lf 16174686381) (lf 16174686381)) (node (lf 17114325167) (lf 131953610063926) (lf 17114325167) (lf 17114325167))) (node (node (lf 10404368998033204142098) (lf 122060556427466) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 127005875364007) (lf 7584194637) (lf 127005875364007) (lf 127005875364007)) (node (lf 101167352037526) (lf 140203706269886) (lf 101167352037526) (lf 101167352037526)) (node (lf 1613893) (lf 139653681234026) (lf 1613893) (lf 1613893))) (node (node (lf 10805813403) (lf 8523604047) (lf 10805813403) (lf 10805813403)) (node (lf 129204361732267) (lf 69826572574767) (lf 129204361732267) (lf 129204361732267)) (node (lf 1531963) (lf 3162383) (lf 1531963) (lf 1531963)) (lf 8560262142083443769480))) (node (node (node (lf 147339658756124) (lf 6376005711) (lf 147339658756124) (lf 147339658756124)) (node (lf 10805829785) (lf 7248560164) (lf 10805829785) (lf 10805829785)) (node (lf 11879702699) (lf 140203773452495) (lf 11879702699) (lf 11879702699)) (node (lf 69823216705567) (lf 3187075) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 2080579607) (lf 745555) (lf 2080579607) (lf 2080579607)) (node (lf 56628540137507) (lf 132506789159081) (lf 56628540137507) (lf 56628540137507)) (node (lf 483379) (lf 140753327849660) (lf 483379) (lf 483379)) (node (lf 140200551833775) (lf 131953878499386) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 120407060603027) (lf 14832853197) (lf 120407060603027) (lf 120407060603027)) (node (lf 26940786663461) (lf 132507057873069) (lf 26940786663461) (lf 26940786663461)) (node (lf 3825655833) (lf 2105585) (lf 3825655833) (lf 3825655833)) (lf 6912811079)) (node (node (lf 1302559) (lf 139652943790286) (lf 1302559) (lf 1302559)) (node (lf 102816082649251) (lf 69826438324271) (lf 102816082649251) (lf 102816082649251)) (node (lf 279255615845777434) (lf 3326223) (lf 279255615845777434) (lf 279255615845777434)) (lf 129206375243971))) (node (node (node (lf 1433759) (lf 14027448523) (lf 1433759) (lf 1433759)) (node (lf 2886000675) (lf 61029808136231) (lf 2886000675) (lf 2886000675)) (node (lf 16040583343) (lf 62129789829200) (lf 16040583343) (lf 16040583343)) (node (lf 11732696719070832476190) (lf 1245208) (lf 11732696719070832476190) (lf 11732696719070832476190))) (node (node (lf 100615582834835) (lf 6308905030) (lf 100615582834835) (lf 100615582834835)) (node (lf 100616656707747) (lf 130307900137643) (lf 100616656707747) (lf 100616656707747)) (node (lf 32989107339284) (lf 8523726910) (lf 32989107339284) (lf 32989107339284)) (node (lf 855787295642878112) (lf 1884262) (lf 855787295642878112) (lf 855787295642878112))) (node (node (lf 120409073868947) (lf 778331) (lf 120409073868947) (lf 120409073868947)) (node (lf 128104984289447) (lf 16175177901) (lf 128104984289447) (lf 128104984289447)) (node (lf 3825541145) (lf 3219847) (lf 3825541145) (lf 3825541145)) (lf 127007083520195)) (node (node (lf 6375596055) (lf 6308986960) (lf 6375596055) (lf 6375596055)) (node (lf 1053937981860438178) (lf 132507192090855) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 104466155389082) (lf 3227943) (lf 104466155389082) (lf 104466155389082)) (lf 129207314800843)))))
set_option maxRecDepth 65536 in
private def p2166896 : Prog := (q (q (q (q (q (q (q (q (w 0xdc21e8c3710039 0x400e835d0732 0xf5605b80b907a7 0x6a1ebc193067d) (w 0xa821ecc2db05b2 0xd6400043db83ae 0xf7e17182a287bb 0xda600b835f06d1)) (q (w 0xc4c012437186e2 0x84400d43e1862a 0x43616182c5021a 0x92108c2570035) (w 0x5ea1f1c27504e6 0xec1ea4345868a 0xd441a343e5807a 0x3b401243098612))) (q (q (w 0x1740fa81fb0036 0x7c401240ed80b2 0x1c07880f70036 0x16402f805d01da) (w 0x89c08f802481db 0xd74146800081e3 0xa2414b40f786be 0x8fc10e82a0823f)) (q (w 0xe541bf41f183b6 0x89e173833e83eb 0xd221afc2610681 0x62c0bd4307860e) (w 0x94e100825286ff 0xde21f3c2650681 0xb7c00d43798732 0x46e08d802485bf)))) (q (q (q (w 0x5321f4c317068d 0xb9c15143eb8342 0xa2415043ed8512 0xb7a1f8c2e707df) (w 0x8c414242dd85ba 0xfce0c883e685bf 0xd8e00e836306ed 0xdde1ba83910711)) (q (w 0xf9a0cec01d033a 0x74c15843898326 0xfd6170833c87cf 0x8421fbc1ad0695) (w 0x22c0e2421184b2 0x75c11f43f98106 0xd6e1ad83dc87f7 0xd221b3c367002d))) (q (q (w 0xcc09f43dd835a 0xdc61b8801c8067 0xa521aec39906b9 0xcf21ccc28b0592) (w 0xffe17283fd84ca 0xcf2200c28b052d 0xe4120440385ca 0x101e0548140880b)) (q (w 0x2de14480b70545 0x47a204c23104fd 0xb841a4440b8152 0x103e1a983f6881b) (w 0xdd41c8837d0129 0xdcc00e4411803a 0x1006164840086e7 0x5ea209c353068d))))) (q (q (q (q (w 0xc341a344158056 0x10661a9834a882f 0xdba20dc1370279 0xa2c1e4436f872e) (w 0x4d41d4441d8512 0x6bc1a443a9826e 0x6ac020814c883f 0x85610a823e8843)) (q (w 0x432211c0c70295 0x1c60bf817900e2 0x1c0c4805502f5 0x4360f981fd0036) (w 0x2c40c4c2890545 0x52c06383bf0296 0x3d4056442582ce 0x4c400780e900e2))) (q (q (w 0xadc0b3814b017e 0x2fe1ab81c6815b 0xa14004822b03dd 0x74c05f80910092) (w 0x91c0b18265048a 0xd415b80ad073e 0xf0c17883c10262 0xb8406383bf05ce)) (q (w 0x59c1f5814b084a 0x2fe1968242815b 0x2b41dd81d7054a 0xefc05883eb006a) (w 0x2b60b3814b018e 0x904115c2370779 0x109612e8273054b 0xf8415182910781)))) (q (q (q (w 0x94212834f05c2 0xf84043837e87c3 0x30c05883eb006a 0x59c0a580c7077e) (w 0xa82056c0ad078a 0x1bc04d40bf817e 0x2c4071406f8102 0xa6014817a8103)) (q (w 0xcf2061c0fb02f1 0x1bc0bd43e184c2 0x741bb819e884b 0xba617482eb033f) (w 0xefc175c2e707f9 0xdde15b83c3056a 0xddc213c3530789 0x10a6043817a86ef))) (q (q (w 0x112213c2eb084d 0x62c0df84150106 0x10a4022442b815a 0x10ac0dd80ad082a) (w 0xe40ae8048808b 0x26004800f073e 0xefa175c2eb0789 0x10561e182b5084e)) (q (w 0x100c1e0830f054d 0x25c012826503c2 0x7241c781dc812f 0x904121839704de) (w 0xcbc19883650532 0x5740248149001a 0x31404b839f0072 0x79c06a83ed077e)))))) (q (q (q (q (q (w 0xf0a062c0b10122 0xf1406281c986ae 0x3a407380a506a6 0xeac0df80910012) (w 0x3160c58377015a 0x1052073c2af077d 0xaa20eec0c50262 0x99421383bf07ea)) (q (w 0xa9a0f0c353078a 0xff412282e103a6 0xa4003426f84ca 0x84402e82528053) (w 0xc3c1f08025077a 0xa40ef82a705c2 0x2c41f683bf0182 0x99420183c103c2))) (q (q (w 0x3c0258353078a 0x6ec0de812d0252 0x3140ee81310786 0x9bc1df4029808a) (w 0x1161e283fd05ce 0xa41cf803906a6 0xf0c05683ab03ba 0x5e2014c0c50262)) (q (w 0x2440df404b8142 0x9140e982aa818b 0xa8a0ddc2e10676 0x514144803d05d2) (w 0xefc1e1814907da 0x38c15a82b70162 0x56409e80a501d2 0x5bc0e08181026a)))) (q (q (q (w 0x3c01480ad0756 0x8dc1f28240801f 0xa841de822d03b2 0x9741f183230546) (w 0xbac1a4834b05c2 0xb241e040e38512 0xb84186832101d3 0x62c0e141bd8692)) (q (w 0xad40de83c5012e 0x4a41e180e3077e 0xeac00781210262 0x202007c029015a) (w 0x4f40a48009014a 0x604048813502ae 0xe401481c1038e 0x2b41d5800f073e))) (q (q (w 0x2b407183aa8013 0xad40de80448103 0x4a41e18081077e 0xe400481210262) (w 0x2b41d5800f073e 0x8f419940098052 0xf141f882e7067a 0xefc1e1828906a6)) (q (w 0xeac09a82b5056e 0xa7c073400f815a 0xf1419d824503a6 0x2c401c82e106a6) (w 0xd4c1fe83c48053 0xe40a481470052 0x4d40b6839f001e 0x240aa80ad0756))))) (q (q (q (q (w 0x1241b2800c801f 0xf541ac8079072e 0xefc05b81db0002 0x8dc1de83e30632) (w 0x101412282390476 0xe41a4834b04ba 0xa621281c4801b 0x51a022c35d0001)) (q (w 0x103401c8149001a 0xb4c193400d826a 0xf041e18131056e 0x1e617082f105ce) (w 0x1e41df82b50375 0x5240588265067a 0x341e28039028e 0x3c06a81e702aa))) (q (q (w 0xe7c05683ab026a 0x71a004c00902da 0x3b4038400d810a 0x9541de824f04a2) (w 0xa14143825d04c2 0x1c60e581e4801f 0xb0407d810d0562 0x37c19282c702f2)) (q (w 0x2440df8121025a 0xefc1e08265050a 0x62c17082e705ca 0x1e600483bb0462) (w 0x6fc04882650509 0x8c403c83230242 0xeec1a983c50316 0x43403840798012)))) (q (q (q (w 0x5e416080fb054e 0x4840968325058e 0x62c1428091037e 0xeec03c823104ca) (w 0xb9c1df82e10012 0xd4c1e282e50782 0x1b6036813e80e3 0xc8c14281210189)) (q (w 0xf1411882650316 0x241dd835300e2 0x24c0ea819e80e3 0x67a03cc285048a) (w 0x1e603c826704c6 0xe40a381490222 0x4d40aa816f0462 0x5b41cf80ad0756))) (q (q (w 0x20600483bb00e2 0xb9c12283e7077d 0xe41fe826505c2 0x20401c81490162) (w 0x5540b6839f026a 0x1c605683ab00e2 0x66c040c26b0681 0x4540898144810b)) (q (w 0x1c603881c88127 0xa14170825d0699 0x2441e182310646 0x7040e181210262) (w 0x1c400483bb0316 0xa60c58028812f 0x2de11883230242 0x12412e81e90489))))))) (q (q (q (q (q (q (w 0x1260e280910696 0xacc1df81d7017d 0x60409e80a501ca 0x44405880790092) (w 0x4c401c81470292 0x4c0b780b70786 0x5540388135081a 0x5b41cf80ad0756)) (q (w 0x241dd83c5012e 0x71c048800e8027 0x83c108825a801f 0x62c19b81c300ea) (w 0x4b419282c70582 0xb941e0800f0242 0x8c4009807105c2 0x702007c0090776))) (q (q (w 0xc8c09080398316 0xeec0388231001e 0xdbc00e400f8012 0xf0c09880388093) (w 0xaa2007c071001e 0xefc01480e101ba 0x4c03882e105ce 0x5e2009c00f02da)) (q (w 0x4c05b403981ea 0xeec007816d00e2 0xb5c00d40098012 0x4c4014401385aa) (w 0x3c0b680090786 0xfcc1e2400980e2 0xcaa004c009034e 0x1082007c2290442)))) (q (q (q (w 0xd84000402982d2 0x1c61b680168003 0x7200bc36b002d 0xe54000401d86ea) (w 0x1c61c880708003 0xe0a00ec3910039 0x6841bf40758716 0xb0408582c480f3)) (q (w 0x9ec01082768123 0x2960c98340812f 0x3f2056c28b0529 0x8c11182c50122) (w 0x2de00982c08123 0x4e07d80130585 0x2fe0ae815b0735 0x2fc1d081650739))) (q (q (w 0x8bc1168370817f 0x88411281ee818b 0x37e09d814481bb 0x386132825f078d) (w 0xa92052c0a50755 0x3640588151006a 0x4f40c081c10242 0xf4a071c1370152)) (q (w 0x38c1d240e5851e 0x39e0b083a481c7 0x392071c3b301c6 0xccc10d8031051a) (w 0x2a411b823f0282 0xe9419e83bd073e 0xd040cb8195026e 0x294071815502d2))))) (q (q (q (q (w 0xd2c1d983c501c2 0x38e14483be814b 0x4dc19940e58666 0x3841a083c481db) (w 0xefc18683c081c3 0xccc1a382890516 0xecc1de8237026e 0x296052819101c2)) (q (w 0xdc2070c28b0665 0x61407ec197032a 0xcf417a82cb059a 0xb2c1b4410b8682) (w 0x292086c29707a2 0x51a04bc09702de 0x100c1e140a58326 0x29c09e41138782))) (q (q (w 0x2cc1e941218306 0x42c20d40b3816a 0x2a41458161052e 0xf441048368816b) (w 0xb9c1eb410b8532 0x58409b81208253 0x4b6054829a8243 0xb209fc0a90835)) (q (w 0x3cc003802507f2 0x7fc100810701de 0x84416082c3049a 0x254141402d866a) (w 0xdec11782070062 0xf440248369008a 0xf0c146828f05da 0xb1c169829b052e)))) (q (q (q (w 0x654170802d066e 0xd0419e83c1032e 0x60c0c28181016a 0x4dc0a0802f027e) (w 0x432022c1610152 0x42a05ac28b05ee 0x2a4144840b05f6 0x28c065802481df)) (q (w 0xafc10080af000e 0xf64029805703fe 0xcdc128824f05b6 0xf0407783bf005a) (w 0xe9405482e1016a 0xa2c16582bc805b 0x26c1fc815280a7 0x70406c81690162))) (q (q (w 0xc740978127038a 0xb3c117831e80af 0x96402b82108147 0x28c1e182d3066e) (w 0xda41c080530782 0x5c41d583d10092 0xcfc1eb8191032a 0x9741358269005a)) (q (w 0x60c0a0802f008a 0x2a409f8181030a 0xf1409b83a502c2 0xa3c07b402d812e) (w 0x11610d823e805f 0x13a029c0c504fd 0xf0a013c07b004e 0x8ca027c3bf05ce)))))) (q (q (q (q (q (w 0x4ec0524057841a 0x5d407582c280f7 0x18c0c2806507b2 0xdec09b8281012a) (w 0xf0c08982ed0092 0x65c0ca82e106ae 0xb41328341067a 0x4dc0c2803280c7)) (q (w 0xd5c1e180530067 0x6540cb815f0242 0x18c13283a50682 0x3141424053805a) (w 0x6140364063812a 0x741be812100c6 0x5841ab83c305da 0x6540cb833d026e))) (q (q (w 0x81c096401d8682 0xcc1e883690416 0x4841ab83c305da 0x65c19e801d02be) (w 0x9941d28341032a 0xa1200ec02d00a6 0xb6118840900d2 0xcfa029c01d0789)) (q (w 0x1002031c19505de 0xa441ef40658152 0x51c088814880d3 0x5ec084817e80db) (w 0x25e1868348812b 0xa5a052c2d30581 0x3e416140af8152 0xbb4134833c8163)))) (q (q (q (w 0x2060cb8080816b 0x902062c18b02f1 0x1c41c3403d807a 0x1340bd4071830e) (w 0x9841a0824b0322 0x51c03f8340809b 0x464161407f8336 0x3661aa83dc8197)) (q (w 0x3ae11b825f0481 0x32a077c3510695 0x8fa065c0d3023a 0x10a069c23704be) (w 0xd441a44043810e 0x2c618880b081e7 0x3de0b381a10845 0x42612182190481))) (q (q (w 0xac204fc09f0179 0x4d409e40bd861a 0xc6420f410b82b2 0xd8c1c9410d86a6) (w 0x44e09883268223 0xd0a090c161080d 0xc7a093c19905de 0x11209fc217043a)) (q (w 0x59c2114045843a 0xbbc0cc833e828b 0xd0403e8240828f 0x54616883668293) (w 0xa5a088c11105f9 0x49204ec28f013a 0xb0a03ac38d00ea 0x64c06f412581f6))))) (q (q (q (q (w 0xae015804281bf 0x72021c2290121 0x474012401d8672 0x22e04580f08123) (w 0x107a08ec3150691 0x6dc08e4155862a 0x234047814c823b 0x15e10f8056811b)) (q (w 0x3fa0abc319069d 0xaa20adc00503fa 0x22e0a782ad0116 0x920a7c3d90585) (w 0x6a0aec303060a 0xe20afc18f031a 0x6c41a44039831a 0x5960b483ea82c3))) (q (q (w 0xacc045c08b0289 0x3ca0b6c0c702ce 0x1941d240f38616 0x5c614882a280cb) (w 0xf020bac0530765 0xbc41e641818732 0xb941e441838796 0xeaa0c1c18305ce)) (q (w 0xfec1dd41858326 0x741da418d877e 0x104012401d87fe 0x33e067814a8083) (w 0xac20c8c28b0781 0x42a0cac2250452 0x6661d383ad0152 0x66e0c58357066d)))) (q (q (q (w 0xe920cfc10702f1 0x4ac0e241bb8152 0x5e408b81c08257 0x2b409683a6837b) (w 0x4ae0d1812a815b 0xa820acc1590755 0xfc00341c38526 0x72607a801a807f)) (q (w 0x72e17c81db0541 0xc6a041c0830299 0xf12010c021003e 0xeca0eac3c105e2) (w 0x75e1e28185830a 0x2e617980b902e1 0x6f20adc02302b5 0x2ac08f41718346))) (q (q (w 0x7640e840ab85a2 0xa241ed82a10146 0x2c05380da8147 0x70a005c36506ce) (w 0x25407f40a783b2 0x7b41098234812b 0x7541df411f83de 0x70e0d3834a837b)) (q (w 0xa9a08bc11702f1 0xaa2048c2ad0122 0x246048811b01e2 0xa9a04ac09502fd) (w 0x3fa078c2250452 0x6d40ab4107820e 0x81c102827e8237 0x6dc064815282af)))))))) (q (q (q (q (q (q (q (w 0x5fe05783a08193 0x1d20dac28b01d9 0x1a4051810101ae 0xb2420083990642) (w 0xf0c1df806985c6 0x3cc086810f0782 0xd4c0aa4075835e 0x9cc13a802500ea)) (q (w 0x1d40d7841880eb 0xf6133803c8147 0x1241ad803b0211 0xfa40d8802481af) (w 0x1d41a980f38696 0x2e403441018146 0x103c1df83c10756 0x92034c10100ea))) (q (q (w 0xf0c1a581b10612 0x28c03a835300d2 0x35c01d806c80d3 0x600b83670002) (w 0x28c01281b10831 0xc4c209401780ea 0x5e03a8069002e 0x50201dc0a101a1)) (q (w 0xc60b181390062 0x1a613c801704f9 0x8aa036c2cf02a1 0x53a03ac3c5002e) (w 0x1c200cc01901ea 0x50409e806b020a 0x28e06e811e80e3 0xd0205cc1b90049)))) (q (q (q (w 0xd0206bc33d022a 0x69401240dd830a 0x41611480688203 0x4ca084c08f00d1) (w 0x43e0df819f022e 0xee208bc1050691 0x4dc1d1411f826e 0x4de21080248267)) (q (w 0xcca047c08f0121 0x8dc048c28b026a 0x5161f981448283 0x1820a7c23701c1) (w 0x17c00340038006 0x16e02d800680bf 0x2da003c055000d 0x88c084405585fe))) (q (q (w 0x6a40d5802480c3 0x5261388148816f 0x8dc13680370481 0x5460d0814a806f) (w 0xac40a983170171 0x7c034811a82ab 0x1040a6401f8046 0x31c0454023819e)) (q (w 0x5ac0154041856a 0x22e078808e80d3 0x1a60a5806902a5 0x44a003c0070035) (w 0x7dc00d408f856e 0x3ec07a805b00a2 0x5dc033802680a3 0xb2c038402782e6))))) (q (q (q (q (w 0x1c60db80b880cf 0x2e61b981f50175 0xb02045c08b012d 0x105a030c34900c2) (w 0xbb41e8408b8116 0xee08c803a8177 0x45a02dc05b02f5 0xd1a046c34b011a)) (q (w 0x186169830100c2 0xc7a067c11707ed 0x116022813f042a 0x1c6077830900e1) (w 0x1a078c1a30201 0x14401281f302b6 0x8a003c0f901ea 0xd44183402382d2))) (q (q (w 0x414044834480a3 0x69c0e180f58692 0x3ba080c18b06a6 0xd5c0c581a701ea) (w 0xd4c08680f281df 0x9e04f802681e7 0x3e09882b3001d 0x1b2030c35100c1)) (q (w 0x2bc090813d00d6 0x5041e6409f8152 0x5e00b83bc81eb 0x2046c1ad0119) (w 0xef2000c28d051e 0x3ec0034113849e 0x8e05b8022800f 0x33a05bc169026d)))) (q (q (q (w 0x5a408740cf835a 0x6197800081f7 0xef2087c1f90779 0x7fc1de41178402) (w 0x46e12b83bc8233 0xef202ec05d0779 0x9641de405980b2 0x4f60fd83bc826f)) (q (w 0x80a02fc05f0779 0x924001413f8492 0x3ee0d080fa8007 0x4fa000c32d0001) (w 0xb1400282d90446 0x1601d80d10586 0x5ea01dc0e90785 0x46c00d40d180ba))) (q (q (w 0x704025810681d3 0x6840bc815102e2 0x3a609b80e88097 0x1042043c08702a5) (w 0x20605a808100c6 0x6a083c10f0225 0xcf2089c2c1021e 0x2ee0a380850176)) (q (w 0x3c4012815f00b5 0xb0408c8117021e 0x9202dc0b1024a 0x2c418780f101a2) (w 0xb0202dc18b00b6 0x4c02f40b1822e 0x672009c0590162 0xd0417a81150292)))))) (q (q (q (q (q (w 0x4c02e815c80bf 0x2c602c817a8027 0xc3406082bb054d 0x3340aa40bd817a) (w 0xedc0da83cc8183 0xd406480c081a3 0x5c06980eb03a6 0x30620e8332806b)) (q (w 0xf82064c3d90225 0x63c05840d3809e 0x41a00cc0190192 0x46c0e440b18236) (w 0x24c08840c9826e 0x1a401a80948127 0x6ec0d980c7003e 0xa2c07684010766))) (q (q (w 0x47c0a7401f8782 0x1a607083c0806b 0x1961e0800900c9 0x37204ac1d706bd) (w 0x9a063c00904ca 0x37c03d813b0326 0xbc04f40278252 0x1fc05a80bb0092)) (q (w 0xe7c0dd81350062 0x2fc1d58127074a 0xbe13283c3018e 0x2a018c07d01d5) (w 0x36c192812d03d6 0x61c081806d002a 0x124085806b070a 0x4d404280a90242)))) (q (q (q (w 0x16a005c3a5028e 0x2d4005401587b2 0xbc004816f008e 0x2e1e181590756) (w 0xde40fa80270765 0x51c03f83d106e6 0xea404a80d5016a 0x2c0ba800b02b2)) (q (w 0xe241db40278756 0x2e0058027075e 0x65c05c82cf0139 0x89c1f681cb01fa) (w 0xcc03180ab0512 0x50c1d9839f077e 0x2c004814501aa 0x240b1839e8013))) (q (q (w 0x67401b80188013 0xcf41a080d705c2 0x660d080b50286 0xe7a00ac0590029) (w 0x1e400a82610032 0xb0411480b0802b 0x16401283d90036 0x1c069801980ba)) (q (w 0xe4062801501f2 0x14c0ba81a100f2 0x5d200ac00b0012 0x2600a800900ca) (w 0x31407c80070031 0x560d080790072 0x67200cc23d01d9 0xbbc17683410062))))) (q (q (q (q (w 0x5bc00a83e104c2 0x5600583b30286 0x99416f802d0101 0x5a402380410776) (w 0xcf400c83f08037 0x6c02783bf01c6 0x24005801500a6 0x3dc1ff83b4802b)) (q (w 0x6e0c183fc8033 0x540058019002a 0x7340e781808033 0xfc00181e3027a) (w 0x5440148099019a 0x1e407d802302ca 0x7400d81690316 0x54004800b0032))) (q (q (w 0x14c0a2801a8007 0xe00a800b0006 0xf0a004c1a10189 0xc82001c3c50006) (w 0x10a005c0450126 0xad40128225017a 0xc34045810102c2 0x56079810d06a6)) (q (w 0x541d5813500d1 0x56001833900ea 0x1d408083a901c9 0x5400cc0030672) (w 0xd4c0b3808c802b 0x9200ac003002a 0xc340b08005032a 0x3cc0868353002e)))) (q (q (q (w 0x4091800a800b 0x484057803d00d6 0x55c1d683a70332 0x607380ad01c2) (w 0x4197813502fd 0x3d41d74001846e 0x974002803b0002 0x5c19c829d01e6)) (q (w 0x600c8003002a 0x25c00b8237003d 0xc0008353035a 0x1411b80d0800b) (w 0x25c012808900f2 0xd241148017021a 0x42078353035a 0x28c0c640058006))) (q (q (w 0xae412e83ef03a6 0x2dc1df82470022 0xb8419c811d00ea 0xd4c0d683490452) (w 0x140018001081e 0x414207400b802a 0x40d683490042 0x2c0018353000a)) (q (w 0xe0c5804a8003 0xca404780570149 0x16169813106ae 0x5740d58083038d) (w 0x59c0988357000a 0x6f41fe40058002 0x4002816d0672 0x5c1e24005818e))))))) (q (q (q (q (w 0x1841e2400b800a 0x6b400680ce8023 0x59c1e2835700e2 0x3600280010262) (w 0x8dc1d88091079d 0x4002800b0022 0x3c0844015801a 0xea406080f300a2)) (q (w 0x8dc1ab801501de 0x14006800b0022 0x4bc07440058002 0xb7404d819b038a) (w 0xc02c805d02d2 0xd5c0c581a100f2 0x3600281748017 0x1540ae80cb010d))) (q (q (w 0x30c0038073014a 0x68403c80090336 0x184169800d0316 0x5d2003c001000a) (w 0x400280170016 0x17c1f0400b800e 0x97c02983b5046e 0xd41e7400f800a)) (q (w 0x7c4059400f801e 0x4cc09c80a70312 0x1dc20e83bf0666 0x33c183823705c2) (w 0x1400781ad01b2 0x1c00083570286 0x4bc07f400b8016 0x54c09581c50142)))) (q (q (q (w 0xc0b4802b00de 0x62c0d080790012 0x41ab80070016 0x6ec03380ae8007) (w 0x1e1d58191026a 0xf040ac8005074a 0x66c12a804c8013 0x5bc0c5800905a6)) (q (w 0x8dc0008003001a 0xea40344009878a 0x8dc00480ef00c2 0xf02004c0010006) (w 0x56402983a5000e 0x140018009002e 0x66c064817c8007 0x5d4169818b0026))) (w 0x1400480170006 0x2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2166896 : (runProg 5 (evenMask 217) (s2166896,get4 s2166896 0) p2166896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u26 := (R (R (R Z4052 u42 42) u90 90) u106 106)
  have u48 := (R (R (R Z4115 u42 42) u106 106) u112 112)
  have u60 := (R (R (R Z4120 u42 42) u106 106) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2166896 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1895,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u71 Z714 71),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u6 Z1069 6),Z2834,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1481,Z3545,Z1481,Z1481⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1993 71),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u65 Z830 65),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1163,(R (R (R Z2881 u52 52) u64 64) u184 184),Z1163,Z1163⟩,⟨(R u96 Z1561 96),Z4033,(R u96 Z1561 96),(R u96 Z1561 96)⟩⟩,⟨⟨Z506,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z506,Z506⟩,⟨Z928,(R (R Z2747 u113 113) u125 125),Z928,Z928⟩,⟨(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R (R u26 Z1293 26) u58 58) u154 154)⟩,⟨(R u96 Z1635 96),(R (R Z4118 u42 42) u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩⟩,⟨⟨(R Z628 u69 69),(R u48 Z2385 48),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z995,Z2806,Z995,Z995⟩,⟨(R u60 (R u26 Z1390 26) 60),Z3321,(R u60 (R u26 Z1390 26) 60),(R u60 (R u26 Z1390 26) 60)⟩,Z1778⟩⟩,⟨⟨⟨Z141,(R u6 Z1924 6),Z141,Z141⟩,⟨(R u71 Z727 71),(R u57 (R u50 Z2490 50) 57),(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u70 Z1091 70),Z2840,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨(R u96 Z1510 96),Z3610,(R u96 Z1510 96),(R u96 Z1510 96)⟩⟩,⟨⟨(R u65 Z399 65),(R u71 Z2004 71),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u50 (R u26 Z860 26) 50),(R (R Z2642 u113 113) u123 123),(R u50 (R u26 Z860 26) 50),(R u50 (R u26 Z860 26) 50)⟩,⟨(R u96 Z1194 96),Z2909,(R u96 Z1194 96),(R u96 Z1194 96)⟩,⟨(R u96 Z1565 96),Z4063,(R u96 Z1565 96),(R u96 Z1565 96)⟩⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z2276,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z935,(R u50 Z2754 50),Z935,Z935⟩,⟨(R (R Z1346 u59 59) u155 155),(R (R Z3259 u123 123) u125 125),(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,⟨(R u1 Z1644 1),Z4153,(R u1 Z1644 1),(R u1 Z1644 1)⟩⟩,⟨⟨(R u6 Z648 6),(R u48 Z2390 48),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1003,Z2812,Z1003,Z1003⟩,⟨(R u96 Z1407 96),Z3373,(R u96 Z1407 96),(R u96 Z1407 96)⟩,Z1806⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u70 Z1941 70),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z739,(R u57 Z2499 57),Z739,Z739⟩,⟨(R u7 Z1127 7),Z2845,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨Z1534,Z3823,Z1534,Z1534⟩⟩,⟨⟨(R u26 Z424 26),(R u48 Z2028 48),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨Z898,(R (R Z2646 u113 113) u123 123),Z898,Z898⟩,⟨(R u96 Z1207 96),(R u57 Z2928 57),(R u96 Z1207 96),(R u96 Z1207 96)⟩,⟨(R u96 Z1570 96),Z4076,(R u96 Z1570 96),(R u96 Z1570 96)⟩⟩,⟨⟨Z609,(R (R Z2325 u105 105) u125 125),Z609,Z609⟩,⟨(R Z945 u67 67),(R u50 Z2766 50),(R Z945 u67 67),(R Z945 u67 67)⟩,⟨(R Z1373 u123 123),(R u126 Z3292 126),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R (R Z1715 u2 2) u42 42)⟩,⟨⟨(R u70 Z667 70),(R u43 Z2401 43),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1035,Z2817,Z1035,Z1035⟩,⟨Z1430,Z3384,Z1430,Z1430⟩,Z1880⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u7 Z1976 7),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u96 Z777 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R u71 Z1148 71),Z2850,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨Z1552,Z3868,Z1552,Z1552⟩⟩,⟨⟨(R u43 Z484 43),(R u57 (R u43 Z2078 43) 57),(R u43 Z484 43),(R u43 Z484 43)⟩,⟨Z916,(R (R Z2695 u114 114) u124 124),Z916,Z916⟩,⟨(R u57 (R u26 Z1226 26) 57),Z3211,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,⟨Z1579,Z4089,Z1579,Z1579⟩⟩,⟨⟨Z616,(R u126 Z2365 126),Z616,Z616⟩,⟨(R (R Z973 u52 52) u148 148),(R u126 Z2787 126),(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,⟨(R u60 (R u26 Z1379 26) 60),Z3317,(R u60 (R u26 Z1379 26) 60),(R u60 (R u26 Z1379 26) 60)⟩,(R u43 Z1760 43)⟩,⟨⟨(R u7 Z694 7),(R (R Z2430 u107 107) u112 112),(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1045,Z2823,Z1045,Z1045⟩,⟨(R (R Z1476 u89 89) u125 125),Z3443,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z1886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1900 u69 69),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z717 71),(R (R (R u48 Z2459 48) u64 64) u176 176),(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u6 Z1071 6),Z2835,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨(R u26 Z1486 26),Z3551,(R u26 Z1486 26),(R u26 Z1486 26)⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1999 71),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z840 u89 89) u113 113),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1176,(R (R (R Z2884 u52 52) u64 64) u184 184),Z1176,Z1176⟩,⟨(R u96 Z1562 96),Z4034,(R u96 Z1562 96),(R u96 Z1562 96)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨Z929,(R (R Z2748 u113 113) u125 125),Z929,Z929⟩,⟨Z1322,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1322,Z1322⟩,⟨(R u96 Z1636 96),(R (R Z4119 u42 42) u106 106),(R u96 Z1636 96),(R u96 Z1636 96)⟩⟩,⟨⟨Z633,(R u48 (R u43 Z2387 43) 48),Z633,Z633⟩,⟨Z998,Z2807,Z998,Z998⟩,⟨(R u60 (R u26 Z1391 26) 60),Z3328,(R u60 (R u26 Z1391 26) 60),(R u60 (R u26 Z1391 26) 60)⟩,Z1784⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u6 Z1925 6),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u71 Z729 71),(R u57 (R u50 Z2493 50) 57),(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u70 Z1093 70),Z2841,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R u126 (R u96 Z1511 96) 126),Z3613,(R u126 (R u96 Z1511 96) 126),(R u126 (R u96 Z1511 96) 126)⟩⟩,⟨⟨(R u65 Z405 65),Z2011,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u50 (R u26 Z863 26) 50),(R Z2643 u113 113),(R u50 (R u26 Z863 26) 50),(R u50 (R u26 Z863 26) 50)⟩,⟨(R u96 Z1198 96),Z2910,(R u96 Z1198 96),(R u96 Z1198 96)⟩,⟨(R u96 Z1566 96),(R (R Z4066 u42 42) u106 106),(R u96 Z1566 96),(R u96 Z1566 96)⟩⟩,⟨⟨Z574,(R (R Z2299 u61 61) u173 173),Z574,Z574⟩,⟨Z937,(R u50 Z2759 50),Z937,Z937⟩,⟨(R (R Z1370 u89 89) u123 123),(R (R Z3260 u123 123) u125 125),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,⟨(R u65 Z1679 65),Z4154,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩,⟨⟨(R u6 Z650 6),(R u48 Z2392 48),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1004,Z2813,Z1004,Z1004⟩,⟨Z1409,Z3375,Z1409,Z1409⟩,Z1812⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u70 Z1944 70),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u48 Z746 48),(R u57 Z2502 57),(R u48 Z746 48),(R u48 Z746 48)⟩,⟨(R u7 Z1129 7),Z2846,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨Z1547,Z3825,Z1547,Z1547⟩⟩,⟨⟨(R u26 Z433 26),(R (R Z2059 u72 72) u112 112),(R u26 Z433 26),(R u26 Z433 26)⟩,⟨Z902,Z2680,Z902,Z902⟩,⟨(R Z1212 u72 72),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z1212 u72 72),(R Z1212 u72 72)⟩,⟨Z1573,(R (R Z4079 u42 42) u106 106),Z1573,Z1573⟩⟩,⟨⟨Z610,(R (R Z2327 u105 105) u125 125),Z610,Z610⟩,⟨(R Z947 u67 67),(R u126 Z2781 126),(R Z947 u67 67),(R Z947 u67 67)⟩,⟨(R (R Z1374 u89 89) u123 123),(R u126 (R u96 Z3294 96) 126),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1746⟩,⟨⟨(R u70 Z668 70),Z2422,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1037,Z2819,Z1037,Z1037⟩,⟨(R (R Z1450 u61 61) u157 157),Z3385,(R (R Z1450 u61 61) u157 157),(R (R Z1450 u61 61) u157 157)⟩,Z1881⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u7 Z1977 7),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R (R Z787 u72 72) u112 112),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,⟨(R u71 Z1153 71),Z2855,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1553,Z4015,Z1553,Z1553⟩⟩,⟨⟨(R u43 Z490 43),(R u57 (R u43 Z2080 43) 57),(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R Z919 u3 3),(R (R Z2699 u114 114) u124 124),(R Z919 u3 3),(R Z919 u3 3)⟩,⟨(R u57 Z1229 57),Z3231,(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨(R u96 Z1628 96),(R (R Z4102 u42 42) u106 106),(R u96 Z1628 96),(R u96 Z1628 96)⟩⟩,⟨⟨Z618,(R (R Z2377 u106 106) u112 112),Z618,Z618⟩,⟨(R (R Z977 u52 52) u148 148),(R u126 Z2788 126),(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,⟨(R u60 Z1384 60),Z3318,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u43 Z1763 43)⟩,⟨⟨(R u7 Z697 7),(R (R Z2431 u107 107) u112 112),(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1048,Z2824,Z1048,Z1048⟩,⟨(R (R Z1477 u89 89) u125 125),Z3469,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z1889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u6 Z1918 6),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z721 71),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u6 Z1077 6),Z2836,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨(R u26 Z1487 26),Z3598,(R u26 Z1487 26),(R u26 Z1487 26)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z2002 71),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z845,(R (R (R Z2618 u52 52) u59 59) u179 179),Z845,Z845⟩,⟨(R (R Z1184 u8 8) u32 32),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,⟨(R u96 Z1563 96),(R (R Z4037 u42 42) u106 106),(R u96 Z1563 96),(R u96 Z1563 96)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,⟨Z931,(R (R Z2752 u113 113) u125 125),Z931,Z931⟩,⟨(R (R Z1344 u59 59) u155 155),Z3257,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,⟨(R u96 Z1637 96),(R (R Z4122 u42 42) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩⟩,⟨⟨(R u6 Z635 6),(R u48 (R u43 Z2388 43) 48),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1000,Z2808,Z1000,Z1000⟩,⟨(R u60 Z1395 60),Z3351,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R (R Z1794 u67 67) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u70 Z1935 70),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u71 Z730 71),(R u57 (R u50 Z2496 50) 57),(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u70 Z1103 70),Z2843,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R u126 Z1516 126),Z3641,(R u126 Z1516 126),(R u126 Z1516 126)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u48 Z2019 48),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R (R Z2644 u113 113) u123 123),(R (R (R Z896 u66 66) u90 90) u114 114),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u96 Z1200 96),(R u57 Z2926 57),(R u96 Z1200 96),(R u96 Z1200 96)⟩,⟨(R u96 Z1567 96),Z4072,(R u96 Z1567 96),(R u96 Z1567 96)⟩⟩,⟨⟨Z580,Z2311,Z580,Z580⟩,⟨Z939,(R u50 Z2760 50),Z939,Z939⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z3261 u125 125),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,⟨(R (R Z1687 u105 105) u113 113),Z4158,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩⟩,⟨⟨(R u6 Z651 6),(R u43 Z2395 43),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1032,Z2814,Z1032,Z1032⟩,⟨(R u96 Z1418 96),Z3376,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z1849⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u7 Z1965 7),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z760 u8 8) u32 32),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,⟨(R u7 Z1130 7),Z2847,(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨Z1549,Z3854,Z1549,Z1549⟩⟩,⟨⟨Z474,(R (R Z2061 u72 72) u112 112),Z474,Z474⟩,⟨Z905,Z2683,Z905,Z905⟩,⟨(R u57 (R u26 Z1220 26) 57),(R u126 (R u122 Z3201 122) 126),(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,⟨Z1575,Z4085,Z1575,Z1575⟩⟩,⟨⟨Z612,Z2329,Z612,Z612⟩,⟨Z951,Z2782,Z951,Z951⟩,⟨Z1375,(R u96 Z3299 96),Z1375,Z1375⟩,(R u43 Z1751 43)⟩,⟨⟨(R u70 Z674 70),Z2424,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1039,Z2820,Z1039,Z1039⟩,⟨(R (R Z1453 u61 61) u157 157),Z3386,(R (R Z1453 u61 61) u157 157),(R (R Z1453 u61 61) u157 157)⟩,Z1883⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u7 Z1978 7),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u1 Z795 1),Z2594,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u71 Z1155 71),Z2859,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R Z1555 u32 32),Z4017,(R Z1555 u32 32),(R Z1555 u32 32)⟩⟩,⟨⟨(R u43 Z493 43),(R u43 Z2181 43),(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R Z921 u3 3),(R (R Z2722 u61 61) u181 181),(R Z921 u3 3),(R Z921 u3 3)⟩,⟨(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R (R u26 Z1291 26) u58 58) u154 154)⟩,⟨(R u96 Z1633 96),(R (R Z4114 u42 42) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩⟩,⟨⟨Z622,Z2382,Z622,Z622⟩,⟨Z982,(R u126 Z2793 126),Z982,Z982⟩,⟨(R u60 Z1385 60),Z3319,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R Z1769 u3 3)⟩,⟨⟨(R u7 Z703 7),(R (R Z2433 u107 107) u112 112),(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1051 u69 69),Z2832,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R (R Z1479 u89 89) u125 125),Z3472,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z1890⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u6 Z1923 6),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u71 Z723 71),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u70 Z1086 70),Z2837,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨(R (R Z1505 u32 32) u62 62),Z3602,(R (R Z1505 u32 32) u62 62),(R (R Z1505 u32 32) u62 62)⟩⟩,⟨⟨(R u1 Z379 1),(R u71 Z2003 71),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u26 Z856 26),(R (R Z2641 u113 113) u123 123),(R u26 Z856 26),(R u26 Z856 26)⟩,⟨(R (R Z1187 u8 8) u32 32),Z2907,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,⟨(R u96 Z1564 96),Z4043,(R u96 Z1564 96),(R u96 Z1564 96)⟩⟩,⟨⟨Z527,(R (R (R (R Z2272 u106 106) u107 107) u112 112) u124 124),Z527,Z527⟩,⟨Z933,Z2753,Z933,Z933⟩,⟨(R (R Z1345 u59 59) u155 155),(R (R Z3258 u123 123) u125 125),(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,⟨(R u96 Z1638 96),Z4139,(R u96 Z1638 96),(R u96 Z1638 96)⟩⟩,⟨⟨(R u6 Z641 6),(R u48 (R u43 Z2389 43) 48),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1002,Z2811,Z1002,Z1002⟩,⟨(R u96 Z1406 96),Z3372,(R u96 Z1406 96),(R u96 Z1406 96)⟩,Z1799⟩⟩,⟨⟨⟨Z187,(R u70 Z1940 70),Z187,Z187⟩,⟨(R u71 Z732 71),(R u57 (R u50 Z2497 50) 57),(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1110,Z2844,Z1110,Z1110⟩,⟨(R u126 Z1517 126),Z3642,(R u126 Z1517 126),(R u126 Z1517 126)⟩⟩,⟨⟨Z421,(R u48 Z2025 48),Z421,Z421⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R Z2645 u123 123),(R (R (R Z897 u66 66) u90 90) u114 114),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R u96 Z1204 96),(R u57 Z2927 57),(R u96 Z1204 96),(R u96 Z1204 96)⟩,⟨(R u96 Z1569 96),Z4073,(R u96 Z1569 96),(R u96 Z1569 96)⟩⟩,⟨⟨(R Z602 u5 5),(R (R Z2323 u105 105) u125 125),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z942,(R u50 Z2765 50),Z942,Z942⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R Z3263 u123 123) u125 125),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,⟨Z1693,Z4161,Z1693,Z1693⟩⟩,⟨⟨(R u70 Z661 70),(R u43 Z2399 43),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1034,Z2815,Z1034,Z1034⟩,⟨Z1428,Z3382,Z1428,Z1428⟩,Z1850⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u7 Z1967 7),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u96 Z771 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R u71 Z1139 71),Z2849,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨Z1550,Z3866,Z1550,Z1550⟩⟩,⟨⟨(R u43 Z481 43),(R u57 (R u43 Z2076 43) 57),(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z913,Z2692,Z913,Z913⟩,⟨(R u57 (R u26 Z1223 26) 57),(R u126 (R Z3208 u125 125) 126),(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,⟨Z1578,Z4086,Z1578,Z1578⟩⟩,⟨⟨Z613,(R u126 Z2363 126),Z613,Z613⟩,⟨Z952,Z2783,Z952,Z952⟩,⟨(R u26 Z1378 26),(R u126 (R u96 Z3305 96) 126),(R u26 Z1378 26),(R u26 Z1378 26)⟩,(R u43 Z1754 43)⟩,⟨⟨Z686,(R (R Z2429 u107 107) u112 112),Z686,Z686⟩,⟨Z1041,Z2821,Z1041,Z1041⟩,⟨(R (R Z1454 u61 61) u157 157),Z3390,(R (R Z1454 u61 61) u157 157),(R (R Z1454 u61 61) u157 157)⟩,Z1884⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u71 Z1988 71),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u1 Z804 1),Z2613,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u71 Z1156 71),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R Z1558 u32 32),(R (R Z4021 u42 42) u106 106),(R Z1558 u32 32),(R Z1558 u32 32)⟩⟩,⟨⟨Z503,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z503,Z503⟩,⟨Z926,Z2736,Z926,Z926⟩,⟨(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R (R u26 Z1292 26) u58 58) u154 154)⟩,⟨(R u96 Z1634 96),(R (R Z4117 u42 42) u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩⟩,⟨⟨Z625,(R u48 (R u43 Z2383 43) 48),Z625,Z625⟩,⟨Z984,(R u126 Z2794 126),Z984,Z984⟩,⟨(R u26 Z1389 26),Z3320,(R u26 Z1389 26),(R u26 Z1389 26)⟩,Z1775⟩,⟨⟨(R u7 Z704 7),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1053 u69 69),Z2833,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R (R Z1480 u89 89) u125 125),Z3501,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z1892⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2166896 ok2166896)
