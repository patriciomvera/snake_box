import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2473765 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342667) (lf 286739) (lf 286739)) (lf 8486322021408760414342) (lf 127008023060679) (lf 1044962122311188646)) (node (node (lf 401425) (lf 3359103) (lf 401425) (lf 401425)) (lf 3288719403) (lf 1695823) (lf 62129856929839)) (node (node (lf 1261025489527685140) (lf 16643981319) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846776247694688404) (lf 122609976631447) (lf 17249018041)) (node (node (lf 14966841503) (lf 128655075131446) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 139103053717661) (lf 3490073))) (node (node (node (lf 565253) (lf 3162463) (lf 565253) (lf 565253)) (lf 128105521160357) (lf 1477224663142137864) (lf 1117020816129196200)) (node (node (lf 10403094675) (lf 12214255621) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 16040714443) (lf 131407411994831)) (node (node (lf 102815008792731) (lf 14362484822) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552431766) (lf 16711852185) (lf 1153060608667254972)) (node (node (lf 11208532131) (lf 126457259802696) (lf 11208532131) (lf 11208532131)) (lf 105015844192430) (lf 1827025) (lf 3309863))) (node (node (node (lf 237585) (lf 3178861) (lf 237585) (lf 237585)) (lf 129204227498147) (lf 129206509478091) (lf 1071985919098699946)) (node (node (lf 117110136283283) (lf 16107217008) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 8855378520966094717072) (lf 141303419363565)) (node (node (lf 6241361947) (lf 128653061865496) (lf 6241361947) (lf 6241361947)) (lf 33539064487979) (lf 122610379350219) (lf 3227907)) (node (node (lf 95119098552483) (lf 136353804124246) (lf 95119098552483) (lf 95119098552483)) (lf 15235326147) (lf 7181492323) (lf 3473717))) (node (node (node (lf 385031) (lf 3252619) (lf 385031) (lf 385031)) (lf 4094009381) (lf 6241787981) (lf 110016824881924623630434348)) (node (node (lf 84023517438318590189256710) (lf 12482723847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824083) (lf 8043744303020015894674) (lf 811059)) (node (node (lf 8117414157133615939732) (lf 100067638165556) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855786745484361882) (lf 1567320846287601692) (lf 3326221)) (node (node (lf 56628540203047) (lf 138555109113976) (lf 56628540203047) (lf 56628540203047)) (lf 918844288368394372) (lf 195720318058532) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 7896134315035445444742) (lf 132506789404873)) (node (node (lf 1450129) (lf 3473791) (lf 1450129) (lf 1450129)) (lf 7449468967) (lf 7449747535) (lf 7449960551)) (node (node (lf 10268893333) (lf 10201735192) (lf 10268893333) (lf 10268893333)) (lf 170427993702438) (lf 16711868629) (lf 68726792364093)) (node (node (lf 2214830105) (lf 109963645616186) (lf 2214830105) (lf 2214830105)) (lf 139100906021045) (lf 52232909938719) (lf 3277083))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (lf 8560081976655523119240) (lf 128107132035269) (lf 13355938164705535475786)) (node (node (lf 12013756563) (lf 13422862408) (lf 12013756563) (lf 12013756563)) (lf 62125695672361) (lf 8781650092566125297862) (lf 1080995317913600174)) (node (node (lf 120409073885339) (lf 15704342545) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297269) (lf 16711753881) (lf 25636487262)) (node (node (lf 12013854883) (lf 138551887888456) (lf 12013854883) (lf 12013854883)) (lf 4094042145) (lf 1810641) (lf 3162411))) (node (node (node (lf 630829) (lf 3285391) (lf 630829) (lf 630829)) (lf 129205167055019) (lf 120410416439491) (lf 8389501035)) (node (node (lf 6641530511650192507012) (lf 16912523388) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691405347) (lf 5839151123) (lf 132507192074417)) (node (node (lf 4093878293) (lf 98967321215016) (lf 4093878293) (lf 4093878293)) (lf 1414162721943142426) (lf 122610245066907) (lf 3350935)) (node (node (lf 6641602578041397330052) (lf 131956025983066) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14161633475) (lf 15772475619) (lf 3408183))) (node (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (lf 11879686315) (lf 7315628109) (lf 139104127639757)) (node (node (lf 118209782161559) (lf 1736711) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674136125460) (lf 990909030104334484) (lf 1859763)) (node (node (lf 6375612447) (lf 117659824472116) (lf 6375612447) (lf 6375612447)) (lf 4094124061) (lf 14832853149) (lf 3260687)) (node (lf 96218610196643) (lf 1630279) (lf 61029808136231) (lf 3227973)))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (lf 1333088032240467976) (lf 8486466157489704943750) (lf 128108608430249)) (node (node (lf 1812111379) (lf 1187845) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 7449731143) (lf 7449927759)) (node (node (lf 6789122479188201341064) (lf 12080783412) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091751) (lf 1761433) (lf 1711436585126035516)) (node (node (lf 725166411895472272) (lf 126456320278586) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100905971869) (lf 6376054815) (lf 3277089))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (lf 1400875) (lf 1663051) (lf 130307900334283)) (node (node (lf 29138736029715) (lf 14362386518) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849709) (lf 12396576851988690042896) (lf 62129856946257)) (node (node (lf 120409073868947) (lf 16644186232) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280873) (lf 52233044189259) (lf 17249050873)) (node (node (lf 1351717) (lf 15705210986) (lf 1351717) (lf 1351717)) (lf 175925887369248) (lf 1712289) (lf 3457325))) (node (node (node (lf 1417349) (lf 3408241) (lf 1417349) (lf 1417349)) (lf 1417261) (lf 981897982156300482) (lf 68726792478765)) (node (node (lf 30238247673875) (lf 10200743943) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 14698586323) (lf 141303419347121)) (node (node (lf 10537361557) (lf 14228455464) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 999920078253801626) (lf 3514795)) (node (node (lf 810742502202318980) (lf 131956831289446) (lf 810742502202318980) (lf 810742502202318980)) (lf 4899512387) (lf 15772442787) (lf 3522871))) (node (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (lf 11879686309) (lf 14832738507) (lf 1135039063399416012)) (node (node (lf 6715326495144419672198) (lf 14630469639) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101716973740197) (lf 47834326425623) (lf 3080313)) (node (node (lf 10551960966121102983190) (lf 131953475846196) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 68723570860085) (lf 139103053766861) (lf 3178773)) (node (lf 127005338443943) (lf 56630151028807) (lf 1612345298024710182) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (lf 101716705222823) (lf 44535120437257) (lf 136904835670185)) (node (node (lf 3422740499) (lf 10201636888) (lf 3422740499) (lf 3422740499)) (lf 12819226791) (lf 14966989007) (lf 132507192090831)) (node (node (lf 50031738740763) (lf 13422960712) (lf 50031738740763) (lf 50031738740763)) (lf 105015642742935) (lf 2040021) (lf 140754468831420)) (node (node (lf 3422855203) (lf 138550948364346) (lf 3422855203) (lf 3422855203)) (lf 1135011022429847708) (lf 14967070879) (lf 3309861))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (lf 10994736874783114616866) (lf 12175256455500821782594) (lf 1071986469458690250)) (node (node (lf 86321931657363) (lf 15436128358) (lf 86321931657363) (lf 86321931657363)) (lf 1080961229026328720) (lf 16174948559) (lf 1657386792662171696)) (node (node (lf 1286173) (lf 14228324376) (lf 1286173) (lf 1286173)) (lf 1116994424628740248) (lf 50033349713947) (lf 3162371)) (node (node (lf 3020234789) (lf 119861129461846) (lf 3020234789) (lf 3020234789)) (lf 5570601027) (lf 843875) (lf 3309873))) (node (node (node (lf 1679533) (lf 3359091) (lf 1679533) (lf 1679533)) (lf 7315234859) (lf 5436448843) (lf 68727060930637)) (node (node (lf 47832447000599) (lf 12080021511) (lf 47832447000599) (lf 47832447000599)) (lf 12550856883) (lf 14430134467) (lf 9445818464107209818288)) (node (node (lf 12684894365) (lf 128654135607336) (lf 12684894365) (lf 12684894365)) (lf 855787295844221098) (lf 68725718605901) (lf 3195149)) (node (node (lf 30239724216359) (lf 136355146301546) (lf 30239724216359) (lf 30239724216359)) (lf 112713432342723) (lf 195720318304324) (lf 3350935))) (node (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (lf 15906218149) (lf 14832738501) (lf 1135039063399170220)) (node (node (lf 1253401) (lf 15704342535) (lf 1253401) (lf 1253401)) (lf 101716973625493) (lf 1540278906820018198) (lf 3080313)) (node (node (lf 12819095707) (lf 14228570166) (lf 12819095707) (lf 12819095707)) (lf 4094074909) (lf 14832803997) (lf 3227927)) (node (lf 127005875298467) (lf 98530627489893313900199942) (lf 131407277777063) (lf 3457353))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707295297670) (lf 127007486173379) (lf 1071984270166769830)) (node (node (lf 663569) (lf 3383707) (lf 663569) (lf 663569)) (lf 3288719399) (lf 5436465227) (lf 7584211047)) (node (node (lf 1261021641035644936) (lf 16644104312) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 846777897163456660) (lf 999917328870719638) (lf 16712016057)) (node (node (lf 8191210140627843104918) (lf 131953610063926) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 1826911) (lf 3162395))) (node (node (node (lf 1122437) (lf 3277151) (lf 1122437) (lf 1122437)) (lf 128105521225897) (lf 128106595147973) (lf 1117024664621220008)) (node (node (lf 14161191059) (lf 12214902838) (lf 14161191059) (lf 14161191059)) (lf 3288719401) (lf 14966972615) (lf 131407411994799)) (node (node (lf 120407194837147) (lf 14630920282) (lf 120407194837147) (lf 120407194837147)) (lf 855784546461073558) (lf 2040009) (lf 25636487262)) (node (node (lf 11476967587) (lf 128656283091016) (lf 11476967587) (lf 11476967587)) (lf 105015844192414) (lf 2105567) (lf 3375401))) (node (node (node (lf 237573) (lf 3309933) (lf 237573) (lf 237573)) (lf 129205167038635) (lf 120410282221763) (lf 1941613)) (node (node (lf 99516339658901) (lf 16643981317) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 1728595) (lf 132507192107217)) (node (node (lf 2214830101) (lf 131951596797976) (lf 2214830101) (lf 2214830101)) (lf 1414163272303001642) (lf 121510733439179) (lf 3260675)) (node (node (lf 99517145063587) (lf 138552827412566) (lf 99517145063587) (lf 99517145063587)) (lf 13624729795) (lf 6913024067) (lf 3506485))) (node (node (node (lf 385055) (lf 3375481) (lf 385055) (lf 385055)) (lf 7315234853) (lf 7315529805) (lf 139104396091627)) (node (node (lf 84023517546408279781031942) (lf 12483354682) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1482805) (lf 14295916693) (lf 679987)) (node (node (lf 1302559) (lf 102266661453876) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 14832853205) (lf 3162383)) (node (lf 88858040197222780681601030) (lf 954873085387358340) (lf 1892455) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 8486430125394151096454) (lf 132506789404841)) (node (node (lf 1712273) (lf 3539327) (lf 1712273) (lf 1712273)) (lf 11879702699) (lf 5302214727) (lf 61030076833839)) (node (node (lf 10805780631) (lf 11274616849) (lf 10805780631) (lf 10805780631)) (lf 170427993702422) (lf 14430150809) (lf 208915598770268)) (node (node (lf 10625473221738958618640) (lf 14228602938) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100906021037) (lf 6376087631) (lf 3408159))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (lf 8560118005452542083208) (lf 15638012101) (lf 13355938164705535475754)) (node (node (lf 14161240211) (lf 1736709) (lf 14161240211) (lf 14161240211)) (lf 7583703085) (lf 1712209) (lf 1080995317645164718)) (node (node (lf 102815008776339) (lf 15704662122) (lf 102815008776339) (lf 102815008776339)) (lf 101717107875993) (lf 1117010369560772760) (lf 25636487262)) (node (node (lf 15235080355) (lf 14363033686) (lf 15235080355) (lf 15235080355)) (lf 21475328048) (lf 2105565) (lf 3195179))) (node (node (node (lf 9887797121271134814212) (lf 3309935) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167022243) (lf 129206509461699) (lf 7315742797)) (node (node (lf 7822122132367603810436) (lf 1187847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405331) (lf 6107586627) (lf 141303419347177)) (node (node (lf 6241361941) (lf 100066832859176) (lf 6241361941) (lf 6241361941)) (lf 105016045559963) (lf 122610245001371) (lf 3416479)) (node (node (lf 774711505958748292) (lf 136354072559706) (lf 774711505958748292) (lf 774711505958748292)) (lf 15235375299) (lf 15504007363) (lf 3424567))) (node (node (node (lf 1433745) (lf 3473785) (lf 1433745) (lf 1433745)) (lf 11611234469) (lf 100344827939109294114947140) (lf 139104127639725)) (node (node (lf 118208171532435) (lf 1736839) (lf 118208171532435) (lf 118208171532435)) (lf 1387137825643986964) (lf 1761367) (lf 1728691)) (node (node (lf 2080595991) (lf 119858847760436) (lf 2080595991) (lf 2080595991)) (lf 8389107771) (lf 121510733455565) (lf 3293455)) (node (lf 100616656707747) (lf 47833655337027) (lf 1612349146651181126) (lf 3293509)))) (node (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (lf 1333091880732508168) (lf 1646665) (lf 136905372803273)) (node (node (lf 3422724115) (lf 1089553) (lf 3422724115) (lf 3422724115)) (lf 11745452199) (lf 7449862223) (lf 7449927727)) (node (node (lf 1269787) (lf 12215001142) (lf 1269787) (lf 1269787)) (lf 105015777091735) (lf 16711868617) (lf 141304224653501)) (node (node (lf 1335331) (lf 128655343566906) (lf 1335331) (lf 1335331)) (lf 851282596235411612) (lf 12913148743045081579550) (lf 3178789))) (node (node (node (lf 581639) (lf 3359079) (lf 581639) (lf 581639)) (lf 58827831877675) (lf 58829979623499) (lf 130307900137643)) (node (node (lf 29139004497941) (lf 14630469637) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849705) (lf 12396716465226540220432) (lf 62129856946225)) (node (node (lf 837756402579759250) (lf 16912621692) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280857) (lf 51133398278219) (lf 17249050865)) (node (node (lf 2751766563) (lf 16107864176) (lf 2751766563) (lf 2751766563)) (lf 1597507) (lf 2105505) (lf 3178801))) (node (node (node (lf 1679493) (lf 3441009) (lf 1679493) (lf 1679493)) (lf 3288703019) (lf 1053955576194228418) (lf 8389533805)) (node (node (lf 47830433718291) (lf 10201653272) (lf 47830433718291) (lf 47830433718291)) (lf 12550840499) (lf 14295916739) (lf 9445818464107210014928)) (node (node (lf 12684861595) (lf 117659019165736) (lf 12684861595) (lf 12684861595)) (lf 105015911276699) (lf 990912328639266970) (lf 3547567)) (node (node (lf 1368103) (lf 136354877866086) (lf 1368103) (lf 1368103)) (lf 5167947843) (lf 1053968771877191842) (lf 3391803))) (node (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (lf 12685025453) (lf 15906480331) (lf 1135039063399415980)) (node (node (lf 7895918115861830975622) (lf 14630838362) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103915996995733) (lf 52232641372183) (lf 3080313)) (node (node (lf 10805829787) (lf 136351522422836) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 139103053766813) (lf 3195157)) (node (lf 127005875314855) (lf 56630687899719) (lf 1612349146650951718) (lf 3227975)))) (node (node (node (node (lf 73733) (lf 3195229) (lf 73733) (lf 73733)) (lf 128105521160359) (lf 1477224663142154308) (lf 1117024664621465800)) (node (node (lf 5570224147) (lf 11275378728) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 16040730831) (lf 132507192090799)) (node (node (lf 50031738707987) (lf 1736721) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552530086) (lf 1745049) (lf 140754468700348)) (node (node (lf 2886000675) (lf 14228717640) (lf 2886000675) (lf 2886000675)) (lf 1135011022027194524) (lf 122610245099727) (lf 3162407))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 12175328513094859710530) (lf 1071986469458690218)) (node (node (lf 99516071190675) (lf 15704342533) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026295952) (lf 14027432137) (lf 1657386792661942320)) (node (node (lf 2214830107) (lf 117657945423896) (lf 2214830107) (lf 2214830107)) (lf 1116994424628641944) (lf 12765570287955625001034) (lf 3187075)) (node (node (lf 3557105701) (lf 126458199326806) (lf 3557105701) (lf 3557105701)) (lf 5570650179) (lf 876643) (lf 3375413))) (node (node (node (lf 918828892453732484) (lf 3391859) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703013) (lf 5167996997) (lf 68727060930605)) (node (node (lf 47832446984211) (lf 12080701492) (lf 47832446984211) (lf 47832446984211)) (lf 12282388643) (lf 14430134419) (lf 9445818464106941382832)) (node (node (lf 12684861589) (lf 131952670539816) (lf 12684861589) (lf 12684861589)) (lf 855787295844221082) (lf 68725718605853) (lf 3244301)) (node (node (lf 56628003282983) (lf 138554169589866) (lf 56628003282983) (lf 56628003282983)) (lf 117111478853827) (lf 195720318304292) (lf 3375425))) (node (node (node (lf 927837191354318982) (lf 3441021) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906349229) (lf 15906480325) (lf 1957999)) (node (node (lf 18143619768341) (lf 15704580202) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163571364) (lf 1540282755446259734) (lf 3080313)) (node (node (lf 14966579355) (lf 117659958689846) (lf 14966579355) (lf 14966579355)) (lf 8389107765) (lf 16980353229) (lf 3277079)) (node (lf 127005875364007) (lf 98531217821735768159698950) (lf 1071984270166999238) (lf 3162443))))) (node (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 127008023044291) (lf 1071983720075411622)) (node (node (lf 1187977) (lf 3408255) (lf 1187977) (lf 1187977)) (lf 7449485359) (lf 5436465223) (lf 7584211023)) (node (node (lf 1261025489527685128) (lf 16912449543) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1499191) (lf 1761493) (lf 140754200363192)) (node (node (lf 1318945) (lf 136351656640566) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 52232909938767) (lf 3195163))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (lf 6789194545579406164104) (lf 114912455614601) (lf 1925227)) (node (node (lf 10403111059) (lf 12482723845) (lf 10403111059) (lf 10403111059)) (lf 7583703087) (lf 16040714439) (lf 1080995317913796814)) (node (node (lf 102814874558611) (lf 15435874321) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974313) (lf 1646745) (lf 3129454)) (node (node (lf 15235063971) (lf 131954818023496) (lf 15235063971) (lf 15235063971)) (lf 105015844126878) (lf 1826977) (lf 3424553))) (node (node (node (lf 368669) (lf 3342701) (lf 368669) (lf 368669)) (lf 102816082649251) (lf 129206375243971) (lf 7584194667)) (node (node (lf 117110136316053) (lf 16644087928) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 6107619411) (lf 141303419363561)) (node (node (lf 4093911069) (lf 136349643374616) (lf 4093911069) (lf 4093911069)) (lf 1414163272303001626) (lf 121510733439131) (lf 3293443)) (node (node (lf 99517413499043) (lf 126458467762266) (lf 99517413499043) (lf 99517413499043)) (lf 14161600707) (lf 7181459523) (lf 3522869))) (node (node (node (lf 647199) (lf 3408249) (lf 647199) (lf 647199)) (lf 7315365933) (lf 6241755205) (lf 132507057873101)) (node (node (lf 100615582834835) (lf 13422362631) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834789) (lf 14295802005) (lf 203416228479026)) (node (node (lf 2214846491) (lf 109963242962996) (lf 2214846491) (lf 2214846491)) (lf 4094124085) (lf 14832853197) (lf 3211535)) (node (lf 88859811084653856798556166) (lf 954875284410613892) (lf 61029808365639) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 8486466154191170060422) (lf 136904835915977)) (node (node (lf 1204243) (lf 1105925) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 6375989323) (lf 7449960527)) (node (node (lf 12416393365) (lf 11275477032) (lf 12416393365) (lf 12416393365)) (lf 1396146124410372118) (lf 1761481) (lf 208915598770236)) (node (node (lf 10805829789) (lf 117660227125306) (lf 10805829789) (lf 10805829789)) (lf 139100906021021) (lf 6376087583) (lf 3178785))) (node (node (node (lf 73735) (lf 3391845) (lf 73735) (lf 73735)) (lf 8560118009301034123400) (lf 15638077641) (lf 13355929156955920744490)) (node (node (lf 7748434236364146507923) (lf 1736837) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7583703081) (lf 62127843434569) (lf 1076488969238724782)) (node (node (lf 120407194820755) (lf 16107315312) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297257) (lf 1794139) (lf 25636487262)) (node (node (lf 15235113123) (lf 14631469146) (lf 15235113123) (lf 15235113123)) (lf 21475328032) (lf 1810593) (lf 3260715))) (node (node (node (lf 1417361) (lf 3342703) (lf 1417361) (lf 1417361)) (lf 837765199746654370) (lf 129207314800843) (lf 7315742765)) (node (node (lf 7822230220957885309060) (lf 1105937) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840803) (lf 6107586579) (lf 132507057856721)) (node (node (lf 6241624093) (lf 102265856147496) (lf 6241624093) (lf 6241624093)) (lf 103916399648939) (lf 999920078253867210) (lf 3449251)) (node (node (lf 810740302977712260) (lf 138553095848026) (lf 810740302977712260) (lf 810740302977712260)) (lf 8338874188302428700867) (lf 15504007331) (lf 3473719))) (node (node (node (lf 1695889) (lf 3506553) (lf 1695889) (lf 1695889)) (lf 12684992683) (lf 14027432139) (lf 139104396091597)) (node (node (lf 118209782145171) (lf 14362001415) (lf 118209782145171) (lf 118209782145171)) (lf 1387141674136010772) (lf 52232641470535) (lf 15168323762)) (node (node (lf 6375596059) (lf 126455917625396) (lf 6375596059) (lf 6375596059)) (lf 33539064504365) (lf 139103053766869) (lf 3326223)) (node (lf 127004935774371) (lf 56629748359235) (lf 1612349146651181094) (lf 3342661)))) (node (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (lf 1333091880732491784) (lf 44535120453701) (lf 136905372803241)) (node (node (lf 5570207763) (lf 1187973) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 14027448523) (lf 110620845065368920025317422)) (node (node (lf 32437539397651) (lf 12482723857) (lf 32437539397651) (lf 32437539397651)) (lf 101717107859607) (lf 14430052505) (lf 141304224522429)) (node (node (lf 2617548835) (lf 131953878499386) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913260) (lf 14967070935) (lf 3195173))) (node (node (node (lf 1122439) (lf 3408231) (lf 1122439) (lf 1122439)) (lf 58827831861283) (lf 58829979639883) (lf 131407411765419)) (node (node (lf 10182728842672787832836) (lf 14630821978) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132503030833321) (lf 14027448525) (lf 62129856716849)) (node (node (lf 981871590655615122) (lf 98966247473176) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614182553) (lf 51133398278171) (lf 17249018097)) (node (node (lf 3557072931) (lf 16644735096) (lf 3557072931) (lf 3557072931)) (lf 4765294659) (lf 1153043565163184288) (lf 3211569))) (node (node (node (lf 1417373) (lf 3457393) (lf 1417373) (lf 1417373)) (lf 3020251173) (lf 1053962173398212802) (lf 7584194637)) (node (node (lf 30238650343447) (lf 11274616839) (lf 30238650343447) (lf 30238650343447)) (lf 12148170915) (lf 14295916691) (lf 9445818464107210014896)) (node (node (lf 14832345243) (lf 119858042454056) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 999919527894007962) (lf 3383707)) (node (node (lf 30239321546787) (lf 138553901154406) (lf 30239321546787) (lf 30239321546787)) (lf 5167980613) (lf 7315677221) (lf 3440955))) (node (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (lf 15906250925) (lf 14027432133) (lf 1080994218401956012)) (node (node (lf 7896026202252887867526) (lf 15435874311) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103916265447589) (lf 1540282755446358086) (lf 3080313)) (node (node (lf 12819112095) (lf 138550545711156) (lf 12819112095) (lf 12819112095)) (lf 68723570860061) (lf 14832804045) (lf 3227925)) (node (lf 100617059360931) (lf 56630687883331) (lf 128108608643271) (lf 3375433)))) (node (node (node (node (lf 172037) (lf 3277149) (lf 172037) (lf 172037)) (lf 101716705222821) (lf 1477220814650114056) (lf 1117024664621465768)) (node (node (lf 82814444134824463330082835) (lf 12080021509) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 13893198023) (lf 132507192058063)) (node (node (lf 10404224882845128286226) (lf 1736849) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552530070) (lf 16711852233) (lf 1153060608667254972)) (node (node (lf 3422871587) (lf 117661166649416) (lf 3422871587) (lf 3422871587)) (lf 105015911309487) (lf 122610245099679) (lf 3211559))) (node (node (node (lf 40134926082057) (lf 3391851) (lf 40134926082057) (lf 40134926082057)) (lf 129204361732267) (lf 12175328519692063694914) (lf 1071986469458493610)) (node (node (lf 117108257235091) (lf 15704563818) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 16174948557) (lf 1657386792527724592)) (node (node (lf 1946378261) (lf 119856968712216) (lf 1946378261) (lf 1946378261)) (lf 1116994424494424216) (lf 12765561280206010400794) (lf 3195139)) (node (node (lf 3557138469) (lf 128657222615126) (lf 3557138469) (lf 3557138469)) (lf 13356277955) (lf 811075) (lf 3391797))) (node (node (node (lf 253969) (lf 3424627) (lf 253969) (lf 253969)) (lf 4094042157) (lf 6241755211) (lf 8389501005)) (node (node (lf 47832447049751) (lf 12214255623) (lf 47832447049751) (lf 47832447049751)) (lf 12282388627) (lf 14698569923) (lf 9445818463007429755056)) (node (node (lf 14832345237) (lf 136350717116456) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 1567303803656044572) (lf 3260685)) (node (node (lf 56628540153895) (lf 136355548954736) (lf 56628540153895) (lf 56628540153895)) (lf 117111747289283) (lf 195719646969892) (lf 3408193))) (node (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (lf 8707709976289488486564) (lf 15906611405) (lf 62129856929895)) (node (node (lf 18143619768329) (lf 16107044871) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163571348) (lf 12617996332616565440534) (lf 17249018089)) (node (node (lf 12819095703) (lf 119858981978166) (lf 12819095703) (lf 12819095703)) (lf 8389107757) (lf 16980353181) (lf 3375385)) (node (lf 6715398561535624495238) (lf 127007083520195) (lf 1071984270166999206) (lf 3195211))))) (node (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 127008023109831) (lf 136905372803303)) (node (node (lf 1319057) (lf 3441023) (lf 1319057) (lf 1319057)) (lf 7449468971) (lf 6376005711) (lf 7584210991)) (node (node (lf 1261025489527668744) (lf 16912539772) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 30239992635415) (lf 14430150857) (lf 2072701)) (node (node (lf 2214846489) (lf 138550679928886) (lf 2214846489) (lf 2214846489)) (lf 103916399665309) (lf 6376087639) (lf 3244315))) (node (node (node (lf 1351813) (lf 3342687) (lf 1351813) (lf 1351813)) (lf 8560118009301034123428) (lf 15638012103) (lf 61030076801067)) (node (node (lf 14161207443) (lf 12483338298) (lf 14161207443) (lf 14161207443)) (lf 3288703017) (lf 16040845519) (lf 1080995317913796782)) (node (node (lf 120407060603027) (lf 15436226662) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974297) (lf 2039961) (lf 3129438)) (node (node (lf 11476983971) (lf 136352864600136) (lf 11476983971) (lf 11476983971)) (lf 105015575691422) (lf 17248805073) (lf 3457321))) (node (node (node (lf 630813) (lf 3162479) (lf 630813) (lf 630813)) (lf 129204361715875) (lf 129207314784459) (lf 68727060930667)) (node (node (lf 117110136348821) (lf 16912449541) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 5839151171) (lf 132507192074449)) (node (node (lf 6241394717) (lf 138548666662936) (lf 6241394717) (lf 6241394717)) (lf 1414163272302936090) (lf 121510733373595) (lf 3318163)) (node (node (lf 99517413531813) (lf 128657491050586) (lf 99517413531813) (lf 99517413531813)) (lf 15235342531) (lf 7181459491) (lf 3359031))) (node (node (node (lf 9961593105864873607174) (lf 3424633) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421238059478307651620) (lf 7315497029) (lf 132507057873069)) (node (node (lf 100615985504407) (lf 13422878792) (lf 100615985504407) (lf 100615985504407)) (lf 1387141674136125476) (lf 121510330671253) (lf 1859795)) (node (node (lf 2214846487) (lf 14228553780) (lf 2214846487) (lf 2214846487)) (lf 4094124077) (lf 16980353243) (lf 3244303)) (node (lf 88859811120685952352403462) (lf 954875284611965060) (lf 61029808365607) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (lf 1333091880732508196) (lf 8486466157489772093574) (lf 136904835915945)) (node (node (lf 1543675923) (lf 1089543) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 6375989319) (lf 7449960495)) (node (node (lf 12416458905) (lf 12080021521) (lf 12416458905) (lf 12416458905)) (lf 170427993604118) (lf 2040023) (lf 208915598639164)) (node (node (lf 10805813401) (lf 119859250413626) (lf 10805813401) (lf 10805813401)) (lf 139100905971885) (lf 6376054863) (lf 3211553))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (lf 8560118009301034107016) (lf 8560226109437932765320) (lf 131407546245323)) (node (node (lf 1220629) (lf 14362001413) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 62127843418185) (lf 1974385)) (node (node (lf 120409073901723) (lf 16643981329) (lf 120409073901723) (lf 120409073901723)) (lf 101716973658265) (lf 52233044189267) (lf 141304224751857)) (node (node (lf 8338730055520019054755) (lf 15436775526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 21475229728) (lf 2105553) (lf 3309867))) (node (node (node (lf 1679505) (lf 3375473) (lf 1679505) (lf 1679505)) (lf 1053937981860438178) (lf 129207314768067) (lf 68726792478797)) (node (node (lf 1237015) (lf 1187975) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 14430150867) (lf 141303419347153)) (node (node (lf 10805813403) (lf 109962437656616) (lf 10805813403) (lf 10805813403)) (lf 103916399648923) (lf 999920078253867162) (lf 3482023)) (node (node (lf 810742502000967812) (lf 128658296356966) (lf 810742502000967812) (lf 810742502000967812)) (lf 1613893) (lf 15772442819) (lf 3506487))) (node (node (node (lf 1302663) (lf 3539321) (lf 1302663) (lf 1302663)) (lf 15906218155) (lf 13758980293) (lf 139104396091565)) (node (node (lf 118209782210711) (lf 14362402902) (lf 118209782210711) (lf 118209782210711)) (lf 103916265447603) (lf 52232641470487) (lf 2039929)) (node (node (lf 6375596055) (lf 128654940913716) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 121510733455517) (lf 3490067)) (node (lf 100617059377319) (lf 47834058006599) (lf 13208364209366475784230) (lf 3162439)))) (node (node (node (node (lf 873787397950718084) (lf 3359067) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447402149) (lf 40136939708425) (lf 132506789159081)) (node (node (lf 1812127763) (lf 10200743941) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 14027448519) (lf 132507192090855)) (node (node (lf 50031738724379) (lf 12483436602) (lf 50031738724379) (lf 50031738724379)) (lf 105015642841239) (lf 1745097) (lf 140754468831452)) (node (node (lf 2885984291) (lf 136351925076026) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913244) (lf 14967070927) (lf 3227941))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (lf 10994520702001000833058) (lf 58829979607107) (lf 129207851638955)) (node (node (lf 10182836931262867980292) (lf 15435874309) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 797232803100295312) (lf 14027448521) (lf 1657386792662171728)) (node (node (lf 981886983952621714) (lf 102264782405656) (lf 981886983952621714) (lf 981886983952621714)) (lf 833265998702641304) (lf 52232909905947) (lf 141304157634800)) (node (node (lf 29140078370853) (lf 16913170556) (lf 29140078370853) (lf 29140078370853)) (lf 5033730115) (lf 1859683) (lf 3244337))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (lf 4094009387) (lf 1679437) (lf 7584194605)) (node (node (lf 47830836387863) (lf 11275395112) (lf 47830836387863) (lf 47830836387863)) (lf 12148170899) (lf 14698602707) (lf 8892402629997261095088)) (node (node (lf 10805813397) (lf 126455112319016) (lf 10805813397) (lf 10805813397)) (lf 102816351084699) (lf 1810525) (lf 3178765)) (node (node (lf 56627600613411) (lf 131957099724906) (lf 56627600613411) (lf 56627600613411)) (lf 11953832472922519257092) (lf 7315431461) (lf 3522875))) (node (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (lf 12684992677) (lf 15906513101) (lf 1135037413930401964)) (node (node (lf 7896026205551422750854) (lf 15436144742) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916265447573) (lf 1540282755446358038) (lf 3080313)) (node (node (lf 10671579287) (lf 102266795671606) (lf 10671579287) (lf 10671579287)) (lf 4094074925) (lf 16980353237) (lf 3277077)) (node (lf 127005338427555) (lf 56630687948871) (lf 128108608643239) (lf 3408201)))) (node (node (node (node (lf 303109) (lf 3342685) (lf 303109) (lf 303109)) (lf 128104984289445) (lf 1477224663142154248) (lf 1080992019110232232)) (node (node (lf 10134659219) (lf 12080685108) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 14966972619) (lf 132507192058031)) (node (node (lf 10404368998033204142098) (lf 14362001425) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 828762948696850582) (lf 14295834777) (lf 139104060407996)) (node (node (lf 3422904355) (lf 119860189937736) (lf 3422904355) (lf 3422904355)) (lf 105015911309471) (lf 1004422578034032798) (lf 3227943))) (node (node (node (lf 7379382255801213173892) (lf 3457387) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102815948431523) (lf 120410416455883) (lf 1062978719843958954)) (node (node (lf 99516339626131) (lf 16107044869) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 16174948553) (lf 132507192107241)) (node (node (lf 4093878299) (lf 126454038577176) (lf 4093878299) (lf 4093878299)) (lf 1531963) (lf 12765570287405265141786) (lf 3219847)) (node (node (lf 88253503491431971867082756) (lf 131955757547606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13624713411) (lf 811043) (lf 3424565))) (node (node (node (lf 385041) (lf 3539315) (lf 385041) (lf 385041)) (lf 7315267629) (lf 5436448837) (lf 8389500973)) (node (node (lf 84022336846697872777953286) (lf 12214919222) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550824099) (lf 14698569875) (lf 811091)) (node (node (lf 14832607389) (lf 138549740404776) (lf 14832607389) (lf 14832607389)) (lf 846779546229620890) (lf 1567320846287716380) (lf 3293453)) (node (node (lf 56628540137507) (lf 138554572243056) (lf 56628540137507) (lf 56628540137507)) (lf 117111747322053) (lf 1603340847549022244) (lf 3440961))) (node (node (node (lf 270353) (lf 3539325) (lf 270353) (lf 270353)) (lf 1433647) (lf 8707854109071898132676) (lf 7584211051)) (node (node (lf 18143619751945) (lf 16107233392) (lf 18143619751945) (lf 18143619751945)) (lf 828761849185206420) (lf 14430036119) (lf 141303956185273)) (node (node (lf 14966579351) (lf 126456051843126) (lf 14966579351) (lf 14966579351)) (lf 8389107741) (lf 139103053717709) (lf 3408153)) (node (lf 8486285992611741450374) (lf 127007486189767) (lf 8781695141208057757862) (lf 3293515))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18e24f1c1f30c01 0x218a4f2c3c1077e 0x1b9437988591106 0x27a63a6887a93cf) (w 0x1d9403349eb8e16 0x1cf4439876493db 0x7844f7c00300ce 0x11241e641e183be)) (q (w 0x27ce1bd870c93e3 0x1ba44f149f58ca6 0x19ac334805a93c7 0x27e643186f093ef) (w 0x6c42ed49fb8eaa 0x27fe44187c693fb 0x1bdc1848a0190c6 0x281643887569407))) (q (q (w 0x28260258a078e72 0x113c31f4a0b8006 0x1ce40014a0d8b9e 0x12c39f8758941f) (w 0x1e3a509c7651423 0x12c0c5875910e6 0x285614c81ae8eb3 0x190413d847300b5)) (q (w 0xe344fb4a178c76 0x286e2b8805a9433 0xc2a50ec5c90dd9 0x1d3c4184a1f81b2) (w 0x2886098854e9063 0x1f34511c8571071 0x37406d81e0944b 0x28a643c8864944f)))) (q (q (q (w 0x8ec1ae4a2b905a 0x1bac1a7854e945b 0x28c62398716945f 0x6ba519c4730aa5) (w 0x9bc02d4a3583a6 0xa7403d4a3788e6 0x21d4441883a9473 0x19244f986291077)) (q (w 0x19243144a3b8b76 0x1a5c3204a3d8b76 0x7b43078600947f 0x16ec322862a9483) (w 0x291612586409487 0x1f9251cc4a51471 0x8da3f2c7fb10e2 0x3ec1854a478502))) (q (q (w 0x1f6c3e582e9075a 0x221c3aa874d0f76 0xa524c2bf1102 0x292e39f873d0b7a) (w 0x176a518c4711461 0x220c4194a4d8b72 0xb041b882e6949f 0x1e2442487ac94a3)) (q (w 0xb44194831e8f5b 0x28a651487bc94a7 0x22043924a558dee 0x2966431875514af) (w 0x22043934a5b8df6 0x297e4318a5d8eaa 0xfdc27a4a618df6 0x1fca2c2c4c50b0a))))) (q (q (q (q (w 0x100430047f390c2 0x2996434888694c7 0x29a63968a679022 0xfdc27a84930bd5) (w 0x1d3c43586fa94d7 0x741754a6d8f4e 0xaf43724a6f803e 0x1e7e430879e94e3)) (q (w 0x29ce3fc885710d5 0x20b453ac5b90bb9 0x17aa53bc8650e96 0x28ac37b4a7987e2) (w 0x7c53ec5dd14f7 0x220253fc5b70042 0x2a0e4318a819106 0x1f02542c68314b5))) (q (q (w 0xc9418f4a879062 0x2a0c37a4a8985a2 0x2a3643286f49517 0x1d4c3e24a8f8e96) (w 0x2a462b1854e8f8b 0x2a42549ca5505cd 0x27ec3e34a9189a2 0x2a5e2c18726952b)) (q (w 0x84254cc5051155 0x21e443b4a6d94da 0x1c3c54ec8651537 0x22043914a9f8df6) (w 0x1d3c3d34aa18eaa 0x2a961b5870e9547 0x1ae2553c5191155 0x2aa64408755109e)))) (q (q (q (w 0x124627a84910e45 0x1e12555c6531499 0xb4c1ad478590e6 0x1c9c2498724955b) (w 0x2ac60c083a6955f 0x1f7c3a688670de5 0x219c43487de9567 0x1e0e4388782956b)) (q (w 0x1f6a55bc74d10cd 0x1c9255cc7c71106 0x29943924abb8d06 0x2af6414878094cb) (w 0x19bc02d4abf90da 0x2b0e43c882c9583 0x1ef2562ca8b0e45 0x12243914ac790f2))) (q (q (w 0x2b2e56387dc9593 0x2a22566c29900f5 0x10042fd4acf83e6 0x2b4e0f985fc95a3) (w 0x2b562dc86830bd9 0x17aa56bc5b90be1 0x2b6e3418ad98b72 0x19b45604add87e6)) (q (w 0x8400f8a749583 0x2b86540882a95bf 0x1c8a3d2c8690f49 0x20cc56b4ae38d22) (w 0xd82572c9f90eaa 0x194c3854ae78262 0x2bae56f88b695d3 0x177a576c6e90c75)))))) (q (q (q (q (q (w 0x8400f87190c86 0x2bbe1b883448bbf 0x1d2603387490ed9 0x2a64457476d904e) (w 0x20864388820904f 0x1bb254cc4871591 0x161c45984d114fe 0x228444e82d10e4e)) (q (w 0x218c3aa888101b2 0x230c41386f51156 0x172445d48a1954e 0x1a0c33f86ed116e) (w 0x1ccc45988bf09a2 0x1c9446385870bbe 0x1b841b1837b0e4e 0x228417582ed057a))) (q (q (w 0x22043de882d1156 0x218c43287550e96 0x209c00f801d0dea 0x1c322efcaa71186) (w 0x209e1b587bd8ca6 0x1704450c3f30bd5 0x2a9e25a847e94ff 0x2032564c2ad0429)) (q (w 0x21a44084af19106 0x2bce53384f49023 0x21d257ac2ad0755 0x2be63858af79502) (w 0x2a8257dc1d3063d 0x17ea550c82b0d06 0xccc3824afd8b92 0x16dc0e985fc95ff)))) (q (q (q (w 0x2c0e32488ba9603 0x2b12582c1d30c09 0x215c3fc4b078cf6 0x2c2e0f5831e9613) (w 0x2c3636e82910da5 0x1c8a587c2b30db5 0xffc2fd4b118cf6 0x286e2b98a1a9627)) (q (w 0x1b6a58ac03d020d 0x11e41f24b178d3e 0x148c287899c9633 0x16c2be86769637) (w 0x28c42284b1d88fa 0x1a7c0fb85fc963f 0x2c8e0f9822c9643 0x1c6c38c85811581))) (q (q (w 0x2c9e268854e964b 0xe561cb80550729 0xe5e1df846f07c9 0x176a3fdc8710ff5) (w 0x281c0014b29950e 0x1dac412884a940f 0x21da425c0670d2a 0x2cb63858b2b951e)) (q (w 0x27ae2ec89eb105d 0x1c2a597c37b0e1d 0xfcc27a4b318c92 0x283e39d8a0e9667) (w 0x21943a5887713e5 0xa1c11b474b8dee 0x2cde33f892c966b 0xb9a59cc7570095))))) (q (q (q (q (w 0x17b259dc2c106ca 0x2cf6114867b03a6 0x144c10180150821 0x218c37b8931065a) (w 0xfa42f788330eaa 0x10bc117867b03a6 0x233c30b86db0452 0x224042806d00d6)) (q (w 0xc32208c5e30116 0xafc06c874f0f9a 0x17bc48989111072 0x19ec0e9832d0662) (w 0x1b6c114822f07e6 0x148430a89211212 0x22c04480850a12 0x17be28289208a27))) (q (q (w 0x20cc34485eb07e6 0x24c437b88630eaa 0x104448c891d0a26 0x24ac2dd81b1079e) (w 0x144e4fd88328823 0x24ac2dd84110bb1 0x1ab436c4411905a 0x1b403584110c86)) (q (w 0x10462f1808b0112 0x20cc4fdc6890bd9 0x24c437888630eaa 0x89411781d30dfa) (w 0x2cfe2dd8089010a 0x22045a0c6890e49 0x1bc45a1c8630eaa 0x2cfc3808931168b)))) (q (q (q (w 0x10460d8892b0822 0x37459fc2bf0615 0x1fc403381e307f2 0x232c03e87650f3a) (w 0x1f9c1eb47f18506 0x105424287f10e7e 0x1adc35c83b508be 0x20cc42985ed0bd6)) (q (w 0x219c3aa874d0f8e 0x81444886f110c6 0x2d1e28c891c8fe3 0x1e643a387eb07ad) (w 0x105412d87f1037e 0x1ae40ca83b508be 0x214c2f685eb0d6e 0x219c3aa874d1066))) (q (q (w 0x2d1c49886f110c6 0x81441688910bb2 0x104449686450cfa 0x2da208c92b0b76) (w 0x41439d81890ee2 0x105c39c81030e8f 0xb2c15f84f90006 0x36418686e30332)) (q (w 0x2464484892107a2 0x224428b851b0a0a 0x18b23b8c91d1196 0xc1db8629166a) (w 0x1e4c39d87390f52 0x66416382cb037e 0x1fc606c84f88fd7 0x1f1c40687810ee1))))))) (q (q (q (q (q (q (w 0x218c43687550ea2 0x74c0f989130df6 0x224042860b0452 0x20ce0d88411124e) (w 0x21411481d30ee1 0xc2a3b8c1b10112 0x28143cd4b358dc6 0xa140a181e50096)) (q (w 0x1adc081810504b6 0x13e420a84170d7a 0x224403e8195166a 0x1af2502c0d91196) (w 0x13e43f5841504b6 0x281418686e3057e 0x1414484892101b2 0x24641ea891d0a36))) (q (q (w 0x232c44887710c22 0x249c102883d0b76 0x1d5440687c70bae 0x219c3a6885310c6) (w 0x1bc443687510f02 0x1dc612d83aa882b 0x284c03347eb84c2 0x284e439873c940b)) (q (w 0x62459ac3790759 0x1ce439d87570096 0x224403e80d30006 0x2cc0804b499196) (w 0x105c0814b4b8312 0xc26480b109f2 0x12c3ab873b0e72 0x14144908b491696)))) (q (q (q (w 0x1d4440687df0f02 0x6f448e87550e9a 0x218c433886d036a 0x244448483d507a2) (w 0xc9419589190df6 0x7cc11482250c22 0x20cc49684151226 0x2244044808500fa)) (q (w 0x249c0d8892b1196 0x191449644158822 0x105e2dd860b0bb2 0x16ec406c6450bb1) (w 0x19dc38983589067 0x19ec48b86d70db6 0xc2439282bd058e 0x1d543e38881074e))) (q (q (w 0x13c02686f510c6 0x22c044806b00d2 0x105c419892d1226 0x7cc127892b105a) (w 0x105c11481d303da 0x214035804d082a 0x20b40d8892b0112 0x1f2a20ac411124e)) (q (w 0x2d26184841794ca 0x22c04486db0cf6 0x2d3e41685d8969b 0x2ce25a8c5091239) (w 0x246439d8b4b07aa 0x1d5428e87390efa 0x13243e3891d0006 0x364372830d0772))))) (q (q (q (q (w 0x19145a78b511242 0x6f415f8b4d125a 0x244c4888909036a 0x7cc3808331066a) (w 0x183c114822f03a6 0x104449384151262 0x2244044808500fa 0x6c449585bb1196)) (q (w 0xb1c372441190b6 0x1bb220ac389122e 0x192438643cb8796 0x5a3bec9330e03) (w 0xc2a5a6c2d505ae 0x7742f84b4f9402 0x2d4e321871e96a3 0x1c825aac3cf09d1))) (q (q (w 0x17bc48e47218e66 0xc0420a89128bdf 0x1b9220ac10d064e 0x1ccc38b4b57859e) (w 0x1764496864316b3 0x6245044b5b9066 0xf41e881070006 0x224403e85171232)) (q (w 0x28260d981b91196 0x13a25aec77d1255 0x2d5a5afc2ff0dd6 0x28244844b578992) (w 0x11945af80af018a 0x6ec48881b1079e 0xb4407b4b5f8aae 0x31417f811105ae)))) (q (q (q (w 0x21c0428069119e 0x2d5c5af8b5a81ef 0x1bdc43687510f02 0x155c5ae8389122e) (w 0x216c416892b0b76 0x24745a3893110ee 0x24340dd89110bde 0x244a088c3630822)) (q (w 0xaf41688b5b943e 0x107c22f8a0896bb 0x19a504c03d083a 0x74c3b282130546) (w 0xc39e831f0e7e 0x244c50483eb07de 0x40c079816701b2 0xbfc05780c1020e))) (q (q (w 0x145c48c803d16ba 0x233c1c4891716ae 0x232c448807d00d2 0x1d543e381b30b76) (w 0x1d3c3fc87a710c6 0x21b43a8878110d6 0x13ac07b89090dee 0x1cf60d881bb1222)) (q (w 0x1cf449986490e21 0x216c49583630222 0x24c4208890d10ee 0x44648e85ef168e) (w 0x36418682090205 0xaf416880af1226 0x1e0408882fb0606 0x21b43aa87510f8e)))))) (q (q (q (q (q (w 0x3dc48486f710c6 0x24340dd89110362 0x24c42f784eb0822 0x246207bc91d168e) (w 0x1c4601e81118a2e 0x1194025473d8206 0x19241bf85d90e16 0x160c2a6473f8b76)) (q (w 0x1e9e2638a0e8ecb 0x104448687111239 0xf44503873e8e23 0x16ec32485d90e02) (w 0xf441f5841c8e7f 0x28261ea85d8940f 0x1d5c0258b5d8c96 0x281c00187390e76))) (q (q (w 0x62428b89190e77 0x1cf40698711020e 0x232c448807d015e 0x6e4416892b0b76) (w 0x1d3c3fc891d0366 0x21b43a8878110d6 0x17bc208890d0dee 0x1ce2388cb471262)) (q (w 0xc39e82090e8e 0x131c26480d9061a 0xaf41688a711226 0x232c44887110602) (w 0x216c0d8892b0b76 0x24740dd89110366 0x1e0443187550f8e 0x243437b886d0ea2)))) (q (q (q (w 0x2d1c49885ef0822 0x15b45aa841c8e23 0xc2449984f10412 0x131439f89230616) (w 0xaf43758a710992 0x147c18089131232 0x1c4448480c5064e 0x16ec465889100fa)) (q (w 0x216c41681b11256 0x24440d981b910ee 0x1d543e3891d0376 0x21ac3a787f910c6) (w 0x104448680f70dee 0x8265a389310bde 0x1b8c18482070755 0xbbc1b181b1082a))) (q (q (w 0x16ec3be83271226 0x1d543e381bb1222 0x219c3a687df10c6 0x1cea177c3630dee) (w 0x62428b8919007a 0x16ec465889100fa 0xe2448b8b57075a 0x20b42dd87011266)) (q (w 0x1d343ef81b30372 0x21ac3a787f910ce 0x6ec48883630dee 0x3dc10482ef1212) (w 0x2d1c49885ef123a 0x216c43b8411121a 0x20ba07bca8f1256 0x81c35c420993d2))))) (q (q (q (q (w 0x104615f830885df 0x24c220ac2090e01 0x1c4607b84f1968e 0xfcc39cc6890bd5) (w 0x1d5441585da8e77 0x1d4c3f0473d9102 0x1d1e53d85da8e7f 0x24c4388892b0b76)) (q (w 0x1ccc36c474f968e 0x22c04487250cf6 0x1bdc43187551102 0x19243228933125a) (w 0x2d1c498874f0c86 0x114c2aa474f9256 0x1d4e2dd85da8ea3 0x18023abc5670e35))) (q (q (w 0x7e4302477d83f2 0x1f1e19887048f03 0x4ca3f0c32d063d 0x19fc39147f989be) (w 0x219e1968b22905b 0x1ae24f4c1a50dd9 0x36427b4a71855a 0x2d565788862951f)) (q (w 0x216a5abc1bb05d5 0x174a5afc80f10f2 0x1b925b0c0110026 0x1f3a3aac75510b2) (w 0xd1242cc8151052 0x77c2f64b6386ca 0x172431c4b658b72 0x2da62c18a6096cf)))) (q (q (q (w 0x221c5b5c869106d 0x1f2e43487ca96db 0x1c8a5b7c6430bb1 0x1d3641b874d110e) (w 0x1bb25b8c1bb1499 0xcec17f4b7396c2 0x2dde15f82e696eb 0xb9a522c5d11489)) (q (w 0x297443a4b798376 0x2df61bd870f16f7 0x2ba25bfc6831589 0x2bdc3914ae99656) (w 0x2e0e57b870e9703 0x213e4408883109d 0xdc438748818d6e 0x2e1e32985d8970b))) (q (q (w 0x18aa5c4cb2b165d 0x4c43a8483b9076 0x191c38547518026 0x2e3616886ec9717) (w 0x17aa5c7c67b0db1 0x204c41cc8571072 0x1c9a5c8c3f309ea 0x1d9c0334b93910e)) (q (w 0xc2c51383088ecf 0x191407b8752972b 0x161c53040f79256 0x13825ccc923172f) (w 0xc2a5cdc011002a 0x2e7606c8a8f10b2 0xfcc5cfcaf30e45 0x19143a94ba18d06)))))))) (q (q (q (q (q (q (q (w 0x2b661f98ad89747 0x2472278cb9909e1 0x13c42f74b998a0a 0x2e9620c821489e3) (w 0x1c9242ac85710a9 0x19ec31c4ba78cf6 0x2eae01e82109753 0x1c9a5d6c1ed0bf9)) (q (w 0x1c8a5d7cadb16da 0x288c4094a839506 0x2ec62b384f09027 0x4ca5d9c67b0c75) (w 0x18dc1b04bb58152 0x2ee632986b6976f 0xbf23e8c7e30fa1 0x158c2784bbb8182))) (q (q (w 0x20e641c8888977b 0x295a417c869105d 0x1bb252bc8830cfe 0x158c48e4bbf85b2) (w 0x233c5a644f189e2 0x16e45c34b4d912a 0x2f0615686bc970f 0x1dea5e1c2c105cd)) (q (w 0x19c06f87691092 0x211e4388846978b 0x2f1e012802909d1 0x2d7e3728b5f09e9) (w 0x2f26012815b1581 0xb9a5e5c3bf08a5 0x21c43b14a87950e 0x2f360a985528ec7)))) (q (q (q (w 0x2f3e2dc85bb139d 0x153c2a883c908a5 0x6ec5438b708793 0xb0415f8976950f) (w 0x2f4e26b854e97a3 0x1b92566c0391599 0x18543e3485b90b6 0x2f5e163830897ab)) (q (w 0x32a5ecc36b1325 0x2f6e17f82fb02b6 0x2f7602b80590725 0x2f7e2bd857d00b5) (w 0x2f862c0857f00b5 0x1b5a5f1c39f1471 0x2f962048497094a 0x1df241bca65106d))) (q (q (w 0x2204392477d8b9a 0x2f9e2c8872694cb 0xfcc3788b5509f5 0xe8c03a83a097d3) (w 0x54c518805a8743 0x2c9c1d1c54d04f6 0x2fae268856d0e36 0x2fb602b80550ce9)) (q (w 0xd125f7c1f90645 0x7cc18d4bf1858e 0x17842de83d697e7 0x21c43f74bf58bb6) (w 0x2ae0558b728fdf 0x19c633880590ce5 0xd841ac8153142d 0x1c3454d88508ce7))))) (q (q (q (q (w 0x16e42f64a178d72 0x2fde26289ac96e7 0x285a5fcc6531365 0x135c3764bfb8ca6) (w 0x2ffe125835897fb 0xd62600c6890e45 0x21dc3864c0384d6 0x2bdc3864c0590f2)) (q (w 0x302606c8938980f 0x302e0d481a706b1 0x2a3a3f3c8730fcd 0x9241ac4c0d8dc6) (w 0x1fa643087e8981f 0xa576caed06b1 0x2bdc5c54a139426 0x11dc36d4c11905a))) (q (q (w 0x191c3864c138daa 0x305e375835a982b 0x1ef643c88770f79 0x131427a487790ca) (w 0x20943af4c198b0e 0x52c174475f8096 0x30762e486049837 0x93a60fc2890611)) (q (w 0x1d8c0334c2184de 0x308e0a5870e8ec7 0x3096332866700b5 0xd6a613c4c51355) (w 0x30144324c2982f6 0x20f643c883c980b 0x1efa615c5871359 0x30b617387bf90d2)))) (q (q (q (w 0x20fa602cc050de9 0x1a8431c483f90ae 0x1b72617c44d0b92 0x1c92618c6d50936) (w 0x1641cd4c33909e 0xb240df85da986b 0xa41cb4c378dc2 0x2f2e2378bca872f)) (q (w 0x7320e4c0270391 0x9c0e541cd804e 0x73e01381ce8397 0xf821f3c02907cd) (w 0xa41f243e18052 0x7fe01c81fe87cb 0x802101c0390405 0x9c0e842018072))) (q (q (w 0xae604482b883a3 0x7f2066c0250199 0xdc07a41fd8072 0x3ce01b80f281eb) (w 0x28e2078c03701e1 0x94c5234a398076 0xfe01a803e948f 0xaea0c8c0870321)) (q (w 0x22415b42bb8112 0x32e01280ca856f 0x1302064c0250191 0xa41f144c18116) (w 0x102e01d840a87c7 0x1032207c03b081d 0xec204440d8076 0x2c660148b188813)))))) (q (q (q (q (q (w 0x2902259c0830965 0x20c2584a418b9a 0xf5e01083d68963 0xfe21fdc03307f5) (w 0xc40f343f98066 0x78e01881e283cf 0x37a0f2c03103c9 0xbc07140df805e)) (q (w 0x6fe00f81be81c7 0x2d205bc01d016d 0x1fc0c540b5803a 0xabe04082ae8317) (w 0x38251fc5c9147d 0x173459040e1805e 0x2fbe16d8bee9643 0x29fa5f1c03b17c5))) (q (q (w 0x137c3a8467d8cfa 0x2ae05480aa8ea3 0x7825f2c03b17c9 0xbc51341e18062) (w 0x1d063a08002944f 0xa3a1c7430005 0x1d7402540038e8a 0x1d6e3ad804a8e8b)) (q (w 0x19a025c7610095 0x1dac033475d8ed2 0x2763b7809c80cf 0x99a0b8c78b02e1) (w 0x200c23542678f62 0x11ae402846a8ec3 0x1b923b4c85d0dc9 0x215c13346e590be)))) (q (q (q (w 0x11ae42b846a84cf 0x2723b5c8291029 0x1f8c3eb409d9052 0x1e2e44188168edf) (w 0x20623d8c8790fa5 0x21e43b047d390f2 0x1f5e43c885a8ec3 0x1e6a3b4c8690ed1)) (q (w 0x21c43d4479b90e2 0x1dce43987728f53 0x1eaa3cac8730f29 0x21cc3fe47ab90e6) (w 0x1ff6439881a8fc7 0x1de23bac8610ee9 0x21843cb477990c2 0x1d0643087408f2f))) (q (q (w 0x1d123a1c8490e85 0x21243ae47459092 0x1ffe41287fe8ebb 0x19a001c8250005) (w 0x1f640254067904a 0xde01b80168097 0x5a039c073002d 0xac00b47d9911a)) (q (w 0xd601a80168057 0x5a01cc039002d 0x1bc00b403b8076 0x1c6038801680df) (w 0x5a401c8cd002d 0x23cc00b4805919e 0x205e4718016902b 0x5a40cc8d7002d))))) (q (q (q (q (w 0x234c00b481b91ee 0x20a646d8016904b 0x5a424c8e7002d 0x240c00b485791f6) (w 0x2176483801690b7 0x5a42fc8df002d 0x23bc00b486191d6 0x5e47f801690d3)) (q (w 0x1ea005c00b00f5 0x3c03d400d801a 0xfe011803e801f 0xaa03dc0190fb1) (w 0x8c01a402b911e 0x1f664498802806b 0x2052401c8951009 0x229c40b4805916a))) (q (q (w 0x205e44d8818902b 0x209240cc8b91035 0x227c414481b9132 0x20a64548848904b) (w 0x216a424c8bd10ad 0x232442e4857918a 0x2176451885e90b7 0x21a242fc8ad10c1)) (q (w 0x230400b48619162 0x21a615f8c36802f 0xeaa438c1b91499 0x9ac0e448739572) (w 0x18e413786408393 0x220e22783cc90f3 0x72a446c2c116f1 0x225617f82fd04ee)))) (q (q (q (w 0x19e20e4c1a30391 0x181245ac63910f2 0x4ca464c03b0072 0x109c31148cd80ae) (w 0x1bb2213c5fd0c0a 0x25f2467c2d709aa 0xbea469c93d01b2 0x235e16a86ed034a)) (q (w 0x3ca46dc5cb0bf5 0x173c37648df82fe 0xb5437648e389a6 0x9417f48e78ba2) (w 0x19244eb48eb804e 0x16ec2ec48ef8ca6 0x176247bc84911e7 0x23fe5e788fb8c92))) (q (q (w 0x27ea481c17b0265 0x127c1e649078b82 0x18242fd49fb8946 0x190443c824c9573) (w 0x18e261bc079093e 0x309431d4c39984a 0x7dc3024c3b8496 0xa5c14d81ae987b)) (q (w 0x310601e8214987f 0x19ca621c6491301 0xdac1d54c458496 0x312611e863c988f) (w 0x26ea446c3651119 0x26ba625c7d70b72 0x1f144464c4d8b72 0x2212627c2c10dca))))))) (q (q (q (q (q (q (w 0x1de43b34c518fae 0x99e32682668ef3 0x2012629c2c10fad 0x248c007800b001a) (w 0x315608d8a0a9247 0xd9c153823304cd 0x1d0c3bb42338372 0x16ec3eb4267816a)) (q (w 0x315e52a888c8e87 0x176c4f6864b1421 0x316625284088c97 0x2ce262dc73f1115) (w 0x4644f74c5d8ff6 0x241a62fc4cd0996 0x6540f34c6183ba 0xb9a631c2150426))) (q (q (w 0xdb61b68c65836e 0x2772633c0e90639 0x2b12634c95d15ea 0x75c4f74c6b8d12) (w 0x132c3eb41d783b6 0x12c42245c58b8a 0x13343a04c6d8cc2 0xdb6160836c98df)) (q (w 0x1c92638c76f1115 0x1a5c2fd4c738cfe 0x16c1df8bcc98eb 0x13a428e847b07c2) (w 0x9ec268856d178e 0x154c0508902979b 0x2f340ad805b1462 0x9ec2688bc717d6)))) (q (q (q (w 0x2f1e2b6871b0e2e 0x1c625e6c49f1795 0xe8c2a74beb93ee 0x17821d1c71b0e2e) (w 0x21945618c778376 0x6ec52a8bc298f3 0x16ec347864a98f7 0x31f601e84208c97)) (q (w 0xe263fc03d0425 0x18ea640c00f0016 0x26f2641c5d10482 0x1eb411c4c858b76) (w 0x130c3aa47ad823e 0x307c3bc80e0990f 0x2adc3ea40e18616 0xa14144820e8ef3))) (q (q (w 0x322e089854e9913 0x2762646c5bb13b1 0x101c6404c8f8cfe 0x69c1264c9183f2) (w 0x38e04b80e29927 0x2b42525c5bf1495 0x19fc4b84ad18c12 0x1a0c4b64c9592de)) (q (w 0x16ec4b74c9792e2 0x163c5798ae29933 0x12462c784909937 0x40a313c6270471) (w 0x40a64ec7c3157a 0x177e00e801b0bbe 0x215a64fc68913a5 0x3440b4ca1801a))))) (q (q (q (q (w 0x15743a2881c9947 0x329e3df87d4994b 0x47a654c785023d 0x26ca655c16b012e) (w 0x2092656c9af0d06 0x2444005800f001a 0x280e0ee8a029223 0xdcc657c65f0e19)) (q (w 0xd1c167811e9963 0xb1c1854cb38686 0x21c632f8870996b 0xd0a65bccab17e1) (w 0x9661b9870d04b2 0x2d5e4328ac716ad 0x32e64f687ab0471 0x306a65dc4691421))) (q (q (w 0x2d5c3794c1b86de 0x306e1608c1a96af 0x32f60a880a10191 0xb401881bb0421) (w 0x33060fd8604997f 0x154a3c8c75d0f21 0x17443764cc382f6 0x8e2663c2db198b)) (q (w 0xb743764cc98f52 0x330c2a64ccb89be 0x333624e84529987 0x13d257ac36515e9) (w 0x20e45714ccf898e 0x1f221f8c69107e2 0x11bc2a948399536 0x334e3df82e899a3)))) (q (q (q (w 0x13a23c8c7910315 0xfac6674cd5815e 0x335e65e84e8999f 0x1f9c50881b917e9) (w 0x2fd623783e08fcf 0x7745eb4cd9877e 0x194c1778a4c99b7 0x196c38642ef95aa)) (q (w 0x1b7c27a437386e6 0xd946344cdd8bd6 0x2b1c43787dd0de6 0x1c9a3e2c88d0f8a) (w 0x202a634caf518b6 0x13e266fc4b10096 0x1c92670c033005e 0x20435d4ce38d0e))) (q (q (w 0x2b844164ce58106 0x32e2674c83319cf 0xd140da81bd02da 0x2b1c3d88b3b0686) (w 0xd9416086f310ca 0x338c3928aaf0cfe 0x25744ad8a8b0e4e 0x1f163e2890b11aa)) (q (w 0x1c8c4168683139d 0x2e8e0dd8ba29217 0x32e61e1849d0811 0xe4a3b6c76d0b25) (w 0x14644d94ceb84f6 0x2b1c3ee8af499db 0x33be3e28ced111a 0xeaa678c51912a1)))))) (q (q (q (q (q (w 0x33bc6784cf3854a 0x1dbc43f47c58f8a 0x33be0a08ca48edf 0x1a145cfc3ef173d) (w 0x65c12a823899e3 0x1bd451482e884ab 0x95612a83429453 0x33d62bb85631399)) (q (w 0x17f267bc7330e35 0x162c5714cf98d2e 0x34007803699f7 0x197c1e88a0a99fb) (w 0xb0c2ed85dd0cba 0xb9c05980b10dc2 0xdec3df882f05da 0x2c416282e899ff))) (q (q (w 0x7cc196822a9a03 0x131c1f584f89a07 0x172c2e688489a0b 0x3c60bb80f09a0f) (w 0x1d7c3cc89f3037d 0x9840ca8465029a 0xbbc385870d19ca 0x29342ec8adf15aa)) (q (w 0x20bc5b58a9b10aa 0x194c44388851112 0xc6a177c6830b72 0xbbc3924d098652) (w 0xb0c3eb42ef8d06 0xe046574d0b8b7e 0x31d62e48c74995f 0x34362df82c30ed1)))) (q (q (q (w 0x29c2687c45b07ad 0xb9a394c729109e 0x344e2ed8d118dc2 0x337a68ac82f0f7e) (w 0x1c2c1bf837d08c2 0x25c27e4d178e1a 0x20443e9853f023a 0x13143c1885310a2)) (q (w 0x121c6528b3914e2 0x19424184850912 0xdac3858d1708c2 0x194c386837d06fe) (w 0x12c43f3880880cb 0x13f65618850890f 0x19435e453f94e2 0x22144448a9b10aa))) (q (q (w 0x3452032c653055a 0x30823f3c37b0376 0x3466556835f052a 0x346e1ad826d06c1) (w 0x176268ec7d70f91 0x16a68fc87b105e 0x1c5c1c5838d08f6 0x34865e3856d0e36)) (q (w 0x2f8402d847b0e2d 0x16a691c38b071a 0x27ba692c38f0722 0x17c2693c3f507ee) (w 0x34ae27c8d299026 0x34b602b80550ced 0x1d4a697c0c505f9 0x127c2a94753837a))))) (q (q (q (q (w 0x34ce32980169a63 0x34d62f880d703ad 0x181469bc60d0811 0x161c3934d398bfa) (w 0xeaa69eca811a77 0x6ec1568d150fbe 0x350617788189a7f 0x1c3264ecc9d05d5)) (q (w 0x1bf42da4d4390f6 0x351e28c88ac9a8b 0x205a6a0cd41002d 0xab41074d498fce) (w 0x16f42df8a0e9a97 0x311c3de87dc9a9b 0x7f23dec36b055a 0x311e2fd86010d3e))) (q (q (w 0x13a26a7ca6110ad 0x1bac01480250aee 0x354e0dd87469aa3 0x35566a386f110ad) (w 0x355e0048007000a 0x2a6c5978d5110b5 0x13a42ab86f510ca 0x215c01480250dd6)) (q (w 0x2400380051a8e 0x2b426acc82510be 0x19ec52c4ad18d2e 0x356e28288ac94b3) (w 0x357640d80d910c2 0x2400380051ab1 0x155c552885a9ab3 0x229c42f84e91aa2)))) (q (q (q (w 0xa40128d5905a6 0x355c4328a9b0dd6 0x35460048007000a 0x1c926abc2490c75) (w 0xddc1734d59983e 0xdac3864d5f837a 0x33c62c78cf09ac3 0x358e1528c1f0d71)) (q (w 0xeaa6b2c34d0499 0x1caa6b3c3af028a 0x30126b4c6850b1e 0x141c2054d6b86c6) (w 0xedc21c4d6d8a06 0x35c628c885e9adf 0x1c6b9c51b10bd 0x13a26bac0050012))) (q (q (w 0x35e62b68d7789a2 0xc2a6bdc029004a 0x24408e4d7d81aa 0x3606232870a9aff) (w 0x360e185816f0e4d 0x35026c2c68d0ec5 0x3645a74d418c1a 0x217c28288b10dea)) (q (w 0xafc0048007000a 0x1c9c557876c969f 0x351c5a788569b0f 0x1400480071146) (w 0x36262dc8818969f 0x2d3c6c5c51b1131 0x1bd455a83ac969f 0x2d3e5a788ac956b))))))))) (q (q (q (q (q (q (q (q (w 0xeaa6c6c24f06bd 0xc241038d8f86f6 0x1efc3e5873f05ce 0xdec15f88871116) (w 0x364e14e83a69b23 0x17aa6cac79f03c9 0x9241b04d97891e 0x366e597885a9b33)) (q (w 0x180a6cecd950ecd 0x1dc41734d9f83e2 0xddc632477186ee 0x36861b1830098cb) (w 0x368e40d80d9061d 0x9c6d2c3890601 0x35726d3cd51004a 0xeac156889b065e))) (q (q (w 0x21bc4ff873f0616 0x1bec1b182c710c6 0x369c17f8301114e 0x227c6a88025004e) (w 0x351c42b88a3169e 0x35760048007000a 0xc02505c08f1415 0x9401386531ad6)) (q (w 0x216c5a7889f1aa2 0x146a388571aba 0x36826aec009000e 0x227c6a88025004e) (w 0x6246c54d6b969e 0x81428d833a9b17 0x35746a38283055e 0x9c5a7889f05fe)))) (q (q (q (w 0x28443da8d51004a 0x362e44980191b16 0x1c3c6d4cda710b5 0x2d3c44f8bd7102a) (w 0x218c4ff88651536 0x146a388570dea 0x36ae4518009000e 0xeb41d58d8b10bd)) (q (w 0x36ac37a886f0e7e 0x146a388571ad6 0xc2a6d6c009000e 0xcbc163881b01fa) (w 0x369c44d82ff114e 0x1974210885b0416 0x36ac6d683d508c6 0x227c6a88025004e))) (q (q (w 0x27fc4358b09169e 0xeac12f83ad10c6 0x1bd4437873f1ad6 0x1c0028d4710ae) (w 0x12ca231c8a30012 0x22b2453c41d090a 0x97c6c5c3ad1b16 0x21bc39f8d6b0756)) (q (w 0x146a388570dea 0x118c2348009000e 0x107424287629b4f 0x6fc10682a30842) (w 0xb243a083d10bba 0xc240b386e10596 0x2ce43cb8da7061e 0x118c0a384690eb6))))) (q (q (q (q (w 0x224c447801904be 0x2c244328ac3169e 0xeac43189ff10d6 0x21bc39f8d6b075a) (w 0x351c42b88a30dea 0x118e0048007000a 0x2f5c40a8c051b51 0x218c4ff8b4f113e)) (q (w 0x146a388570dea 0x369e4518009000e 0x35ac1d584631b16 0x215c37a886f0e7e) (w 0x2400380051a8e 0x22e430582289b17 0x96c1538a4d1136 0x35744608023004e))) (q (q (w 0xeac15088651586 0x74c37a886f0e7e 0x215c6b584631b4e 0x2400380051a8e) (w 0xabc3cf87b69137 0x65410385b903ca 0x362c1ea85e10bb2 0x118c6d382831136)) (q (w 0xeac4328ac31aba 0x1bd4437873f1ad6 0x1c0028d4710ae 0x185c11444638012) (w 0x2dd23dbc023004e 0x354401280270a3e 0x22b46a38b4f113e 0x1c00284631052)))) (q (q (q (w 0xcbc6d1489b8012 0x185c3db822f03a6 0x20a428688b11136 0x35ac1d582a108c6) (w 0x218c43789ff0e7e 0x227c01180270dea 0x357446088a3169e 0x1c0028d4710ae)) (q (w 0x216427c44638012 0x216614183aa8f6f 0x226e0ce819505cd 0xeac3868a9b0fb9) (w 0xab41bd8a169147 0x2d3e14c81fe942f 0x1c9a5bac28f0571 0x129c31c4d5d82d2))) (q (q (w 0x2dd41124d6b8a9a 0x340a5bac1f317e6 0x8c0138d038c1e 0x1cc438b4d8b88c6) (w 0x369e39a87049b47 0x18e2475cd5111d5 0x20126d4c44d0d32 0x1c6bd8dab9a76)) (q (w 0x13da6d6c0050012 0x2a046d64daf8b0e 0x215c45886f510c6 0x36c60048007000a) (w 0x34ec657865d1949 0x2ad40c48b2f13e6 0x2a046d8885b06f6 0x1bd443288631536)))))) (q (q (q (q (q (w 0x209444980191162 0x215c28d881b11d6 0x14140048005000e 0x362c6a448eb8a32) (w 0x23ae47588ac9a93 0xeaa6c5ca990965 0x33c57d4db18542 0xf442de85dc95f7)) (q (w 0x36be2628dae9b67 0xbb26dac2ef002d 0x1c9a6dbc3830166 0x141442f4db98b1a) (w 0xd941608a869b77 0x36f62b184e8950f 0x6e615381b9041d 0x155c2bb870f10b5))) (q (q (w 0x9c18084e906c6 0x146a88029004a 0xcf2014c009000e 0x219454d80290a36) (w 0x217c28c88570de2 0x23ac0048007000a 0x1455a88568053 0xc041b18009000e)) (q (w 0x9c47580f9067a 0x29d2107cd51004a 0xa9c1038a1107a6 0x34c4f681d70756) (w 0x6457284f903b6 0x21945618893111e 0x2bc4535886f0e7e 0x1bc44358a2310c6)))) (q (q (q (w 0x205c2dc8d5b1162 0x130c0048007000a 0x145c45640298052 0x62401483f31052) (w 0xc041b1820f030e 0x9401380f9067a 0x356c45888eb1aa2 0x24003800510ae)) (q (w 0x1c0028d751036 0x1c0028d710012 0x15dc6cd40298012 0x2400380050aae) (w 0x13142c38b3283af 0x2ccc0b78066841f 0x284c2638d0514d6 0x226c0f1879d0f42))) (q (q (w 0x35ec42d837b1a02 0x17ac144820f100a 0x145c45483f315ca 0x223c00c85051162) (w 0x8142dc83051126 0xc94412832b1036 0x21ac5118865158e 0x215c378886315e2)) (q (w 0x118c4758029065a 0x660048007000a 0xa61bb81bd05d9 0x2f9200cc0191159) (w 0x7ec15b86d7097e 0x14243038c750bfa 0x118c0288009067a 0x2b4a447c5c90d2e))))) (q (q (q (q (w 0x172444788938c16 0x192446088490d2e 0x1c00286430ca6 0x2312447c4630012) (w 0x1455b86fb1a92 0xb8c4478009000e 0x22a647580191172 0x223c454887b13e5)) (q (w 0xb8c00c88b911d6 0x22a636185b4911f 0x7cc3058db10451 0x23ac0118027067a) (w 0xb8c23180191172 0x8e6a387df01f2 0x141445885871059 0x35ec4028023002e))) (q (q (w 0x217c07c888f10b6 0x221c0028009000e 0x1ccc33a4023917a 0x14c0eb871f0e36) (w 0x223c42d887b00a2 0x1c00480f910be 0x8e0118363000a 0x22c2028c17701e5)) (q (w 0x172437684cf1b5a 0x216c00c88b91aa2 0x1c42f80f9111e 0x8c44380050012) (w 0x8c55b8d548047 0x8e0028009000e 0x14e32f837d0e19 0x133c2688dab1161)))) (q (q (q (w 0x218c5408d510dda 0x2a6c38088490b92 0xca442b86fb10ca 0x23ac2318023113e) (w 0x22e40048007000a 0x1442d885f0032 0x31f200cc009000e 0x620ebc03d114e)) (q (w 0x354401280271b42 0x22c200cc023113e 0x35ec2828805172e 0x14194885710be) (w 0x227c00c8009000e 0x1647584630046 0x160028d751131 0x1e2e486a31aad))) (q (q (w 0xbaa004c0ef0639 0x40200cc1b50586 0x32242f6402382d2 0x1a5c2ff402583b6) (w 0x307440c40278b92 0x2f7c38d41018d06 0x200c4fb83910e62 0x72a231c0050cd6)) (q (w 0x17fe17e83010662 0x19ec34188c91031 0xe401d8100911f 0x1433180170cf6) (w 0x406231885714b6 0x4d2231c2bf1525 0x14447489982aa 0x227e135824c911f))))))) (q (q (q (q (q (q (w 0x4ca453c57716b1 0x153c51788ad82a6 0xba441248b18dd6 0xd8c15e80af05e6) (w 0x1bc2d188b09173 0x22c600287170e3e 0xae245cca551171 0x9b46b248bd84e6)) (q (w 0x231623784509183 0x231431f88331091 0xf3c37888651586 0x1cc42b88b909d2) (w 0x229c00b86eb0dd2 0x1c438f88c11162 0x15dc38b8731000a 0x22e617980c89163))) (q (q (w 0x2fb41ef84e90a3e 0x147e13d86eb0cea 0x31ec2158229102d 0x22f40ad881509d2) (w 0x27dc50c8825039e 0xd8c13d851f0202 0x1c401a88030e36 0x15dc45886eb0072)) (q (w 0x362245ec0050d5e 0xf3c21585d90c02 0x1437480390076 0xaf43a188489183) (w 0x23162c387228e87 0x5442a78805111e 0x218c54085770dd2 0xec28188610de2)))) (q (q (q (w 0x13a400280370dd6 0x1d0c4fb866907c2 0x200c28b86f110ca 0x1437585771162) (w 0xf8453d88c08e87 0x114c4fb815109d2 0x20142a7854d08e6 0x1cc4018743098a)) (q (w 0x21842bb88b10c86 0xdc375803b0a06 0x169c42b8743800a 0x22c436780170e62) (w 0x29ae53d883291d7 0x1d0e00b85a30e85 0x2a4e42b88b10d96 0x19b45e483e109d1))) (q (q (w 0x11ec1f04c898dd6 0x13a40ad88b89a8f 0x1bac28d8d471173 0x15dc549871b1162) (w 0x56c4fb851e9a93 0x352421584e91792 0x1bac4018a930e36 0x147e00285771162)) (q (w 0x1bf46a388b90e35 0x1bac28f851d0a42 0x19f228fc5771162 0x148443088570a26) (w 0x27dc06488490a16 0x32240ad82f3002e 0x147c30088191006 0x20a401c803b0dd2))))) (q (q (q (q (w 0x15dc4588d4709d2 0x1d0a179c0050dd6 0x1c6c45888031582 0x1d0e002857705e6) (w 0x205c11486d10571 0x154063882516e2 0x2b0c52681b10e86 0x1c401a86f110ca)) (q (w 0x147c30088190c86 0x13a401c803b0dd2 0x1c6c37588b11a8e 0xbce002857705e6) (w 0xbce179851910ad 0x2b0c46088eb085d 0xd445e86f110ca 0x147442b88b10c86))) (q (q (w 0x1401d851f05e6 0x2f24367871a8da3 0x2b0c46084e9085e 0x1b4400b86f110ca) (w 0x147c179851d10ae 0x200c45886430aee 0x14375803b006a 0xbce0028a18806b)) (q (w 0x16a217c00513ed 0x1451b405b800a 0x147e0028a1a8a3b 0x2c72367c0051581) (w 0x1459246d1800a 0x22c60028bda8e87 0x19ca45cc0051849 0x145ef4673800a)))) (q (q (q (w 0x23060028be0917b 0xea464c0051191 0x1401c403b800a 0x1ce00280728073) (w 0x1ba01bc005006d 0x1461c406f800a 0x1c6002807091d7 0x30ea4fbc0051889)) (q (w 0x146404a19800a 0x28de0028c909437 0x2faa1d1c0050745 0x1467e4a93800a) (w 0x2c760028d249583 0x3482592c0051a45 0xaac5024005800a 0xbfc05188b096e3))) (q (q (w 0x2f7e0ad80c897b7 0xc6c18f817d01e5 0x2c40d4be18dd6 0x2fae484800d001e) (w 0x2c9a46fc0a711bd 0x2c12612c4d11a62 0x2c1639283090cf6 0x30e6010801f0bc1)) (q (w 0x2abc6ae828513d9 0x3c42e4c3b8e4a 0x3116489800d0016 0x17f2640c65d1411) (w 0x32463058c8983e2 0x33f621783910e35 0x1c6c38b838d0d9d 0x1b3c1c587189a43)))))) (q (q (q (q (q (w 0x348e690857d117a 0x31ba692c14f0269 0x57c02d44cb8996 0x2bc466e4c6f88fa) (w 0x132469a4cdd949e 0x13ec34886df098e 0x293c5788cdd09ea 0x19641ba8b3899bb)) (q (w 0x19ca698c70b0e1e 0x17443178279142a 0xe141c3805a942b 0x352616982fb1a6b) (w 0x32a6a8c24b0c7d 0x2d3c18e4d558026 0x27945fa4b4f863e 0x356e322862897eb))) (q (q (w 0x18546b2c32d0e09 0x6ec594888c9ae3 0x35ee1b589769aeb 0x36262ee86e105d5) (w 0x34ea6cdc2d30dd9 0x351a628c4c518a2 0xf041f04da18782 0x36b609885529b57)) (q (w 0x27aa6dfc3c107c9 0x2da44984dc18ca6 0x168c36c4dc3968e 0x1c4432487469b8b) (w 0x2d1c49885b71256 0xe0c61182ec8e23 0x2472611cac71536 0x145c6d54dc78182)))) (q (q (q (w 0x371c48e84e91b93 0x174440186e7009e 0x1b5a6e3c7110b9e 0x6ec496890d167a) (w 0x177421586430ca6 0x13c1e78dab0bb2 0x16dc0458089010a 0x21ac51188651586)) (q (w 0x1c442e489270de2 0x442486cb471262 0x161c27a4b3d87e6 0x35b227ac4c5167a) (w 0x2cf62e785c90dce 0x24826b6c5590e15 0x2c9c4918b3d09ea 0x1b9c27480a1013e))) (q (q (w 0x2bc42e788031b86 0x172449386f110c6 0x73c4868b471262 0x244402687110ba2) (w 0x1b403580691b8e 0x19242ed44f5923a 0x2436098835e8e23 0x13d648e8bbd09e9)) (q (w 0x154c31885a30e2d 0x173c40180a10a9e 0x1b9c274874f0ba2 0x18c627a89331762) (w 0x186c59ec66316b1 0x1d3c2e48b470a2e 0x2ef627a89331762 0x244c114833d063d))))) (q (q (q (q (w 0x13142f887f103a6 0x141448c892107e6 0x16dc04480850a2e 0x2f4484809f0dd2) (w 0x173c40180c1039e 0x21ac511804d0ba2 0x249c378886315e2 0x2ec4274874f0b92)) (q (w 0x24c437384f51266 0x1b43188923168e 0x37245de806900d6 0x86c18e404d809e) (w 0xd8c1d540858646 0x22632186b30e3e 0x22c205ec25f0755 0x247227ac2ff013e))) (q (q (w 0x19143a3404d809a 0x200c20487808c63 0x1fc62df81be8e9f 0x297248cc2ad0761) (w 0x21c5d885b50b06 0x2d1c49889f90116 0x371e227854c977b 0x13a465e8b4d0dd9)) (q (w 0x13442a6844f07c2 0x247428d8b270a2e 0x1bc44328ac301ee 0x1b402785871246) (w 0x24b4026806b00d2 0x24c43998a610b06 0x17bc5d88bbd0e62 0x1ae1be83aa80d3)))) (q (q (q (w 0x1c9207bc03d1591 0x137c51045ef8d26 0x2bc45408490925b 0x35c2c884f68923) (w 0x27cc3f3887a9443 0x2b2626e86ec8fcf 0x2d361d381a706c1 0x1c9a5b8c2a516e1)) (q (w 0x370c2da4bb19b22 0x21e045808709e2 0x18ea045c0110265 0xb2c50944f18d56) (w 0x364682830b0592 0x28425dec8cb1122 0x1cda6e1c55b0ab2 0x21c48e80690a32))) (q (q (w 0x114452288029b93 0x13c26884d509a6 0xb645ad404f80da 0x27fc3768803857a) (w 0x146c48486f510c6 0x247433d804f009a 0x21c6e487351262 0x13e48e85051242)) (q (w 0x1f45f38bbd13d9 0x134c3a748cb9196 0x232c48986ed09aa 0x1a3c3468803124e) (w 0x104c026806d0d12 0x2a04027892b0cf6 0x1bd44318af113fe 0x146c48485051242)))))))) (q (q (q (q (q (q (q (w 0x1cd459b404d923a 0x13c495804d1262 0xba2026ca5b010e 0x1464498404f857e) (w 0x3292026c91d009a 0x34ec1d5846904be 0x2a6c540873f154a 0x624432886310de)) (q (w 0x2ad460286f51212 0x51c1d6406d8a36 0x2e640368920810f 0xdac48e807d1122) (w 0x1a4499804d122e 0x24740888b471262 0x1a63318716809b 0x1bb2036c3c30815))) (q (q (w 0x30cc538407d86ae 0x17b21abc67f0223 0x102e2dc81dd106e 0x72a3a7c6571671) (w 0x6c417d48038342 0x16ec38085db06c6 0xb4468448918c92 0x242612e82ae9197)) (q (w 0x244e12f82650761 0x32248bcb830e49 0xafc50f491d8026 0x18c62dd86309243) (w 0x249e2df81950bb5 0x24ae00881a11161 0x24c65618ac71a25 0xc32499c1eb0635)))) (q (q (q (w 0x92c31d430d81b6 0x2cde1c4871e956b 0x80a5a3c1a30395 0x6a40fe42038352) (w 0x2d6e1b8870c8353 0x314197c32f05fd 0x2e6652487269707 0x2d3a5dec0130265)) (q (w 0xb4445884f50022 0x32600880c89867 0x2d2684c1a10c01 0x372617382ed058a) (w 0x2b3250dc00d1435 0x344644acd809a 0x372e026800b001e 0x372a028c0a500a1))) (q (q (w 0x3c40c4b139626 0x3736026800d0016 0x3c2683c5c91a0d 0x68c44f40f1814a) (w 0x1b624e806c913f 0x38a649c2931925 0xedc68740e382d6 0x343e2e88d5082d7)) (q (w 0x324261ec5cd1879 0x170439c4c918d3e 0x30de2538c368e73 0x349a6a8c5bb1ab5) (w 0x20c2434d278066 0x1a9403c86a6890f 0x1340a8805a8d4b 0x193632687528d4f))))) (q (q (q (q (w 0x1f123a9c62511fd 0xb1c58248ff840a 0x286e0268a1a960b 0x5f451c4d5b8536) (w 0x3c005885a9b9f 0x7fa6e8c04d001a 0x374e1968361034e 0x17626eac1ef0635)) (q (w 0x2c5604dd78b72 0x2940994dd9809a 0x377632989949bb7 0x114a6efc65312e1) (w 0xb1c4b04de188e2 0x16ec47d4de392c6 0x37965bd8d6091f7 0x2cc26f3c4311479))) (q (q (w 0x7ec2fe4b819702 0x1c9457b8d609bd3 0x37ae13482b695ef 0xbbc4b84ded8daa) (w 0x37c65bd870a9bdf 0x1ba6f9c17d0159 0x5b46bf40eb81d6 0x33226bfc53d0a76)) (q (w 0x191c59c88590336 0xd141a184690282 0x2a946b0837317ae 0x1ec454d836b058e) (w 0x1cfc43189ff10ca 0x21a46b14cc990de 0x2ce43ad87630f2e 0x12bc1ea841a9beb)))) (q (q (q (w 0xdf415583aa9bef 0x37e6344896e8557 0x15726fdc12906bd 0x284440e89ed0b1a) (w 0x32040a682610e8a 0x1924598868f0bb6 0x6422aec5bb0e02 0x5dc6ed481d82ae)) (q (w 0x37f600980f29bb7 0x1d403c8dff8812 0x298e3088a629c03 0x153a701c60f0bf9) (w 0x111c02d85690246 0x112c1274e05809a 0xf0c228444b802a 0x204c27d4e07893a))) (q (q (w 0x19f61f9867d1027 0x33f60268cfd0e2d 0x15c42b98b1d1525 0xa541264e09809a) (w 0x18e431e85d11c17 0x18e414b824c9c1b 0x2db45b94e0f8c7e 0x15e402d472b8e56)) (q (w 0xf822bac04d0aea 0x7f22bcc4e90a2e 0x1ba430088db0536 0x20ac4ff83089c23) (w 0x7742dc81bb0bba 0x30a60c08c289c27 0xc7c3008dcf0bf9 0x3c6514dcf809a)))))) (q (q (q (q (q (w 0x1b044544ca3809a 0x147c221854c8d83 0x22a602684dd00b6 0x3856026842f0c75) (w 0x385e2e585cd102d 0x36723b9c7730f1d 0x124c1638bd71b06 0x1c943418ce30e4e)) (q (w 0x9ec13c83029b3b 0x9dc0af83989c33 0x34d60268d349c37 0x3282664ccc90de5) (w 0xc02650c04d001e 0x2c7438c8e1d84f2 0x16ec3884e1f809a 0x15bc2b5805a8e23))) (q (q (w 0xec3014e21809a 0x286c005800f001a 0xffc3014e23809a 0x2262712c6090d3a) (w 0x22661af835902f2 0x10ba179c04d05e5 0x13402d442f809a 0x28e60268a3880b7)) (q (w 0x147201fc04d007d 0x13428f451d809a 0x1b3e02686ce8a3f 0x1d0a368c04d0da1) (w 0x1345e44743809a 0x22e602688b89793 0x22f2339c04d0ce5 0x1345f148bd809a)))) (q (q (q (w 0x230602688c097c7 0x2a007c04d001d 0x134006400b809a 0x23ae02688ea801b) (w 0x28624fbc04d13ed 0x13451b4a19809a 0x2f1e0268bc6946f 0x2a4a1d1c04d0745)) (q (w 0x1345604a93809a 0x2c760268b1c9583 0x12592c04d1649 0x1346904005809a) (w 0x348e0268d229a43 0x31ba6a4c04d1a91 0x13450a4c6f809a 0xa5c34c8ca2809b))) (q (q (w 0x205a50ac6390c7e 0x285650a85cf0ba2 0x389e34c869b0015 0xc22714c23f06b1) (w 0x2f20eac2c903aa 0x2abc42540bd84ca 0x161c5c8484b8e4a 0xb9418089689c57)) (q (w 0x2a6c3eb870d06c6 0x1bc43a388650362 0x26fc32186631386 0x16e433d86830c76) (w 0x1bac26186e714b6 0x134c430824b09c6 0x20ea271c4cf09aa 0x20ee2dd87010c92))))) (q (q (q (q (w 0x270c691c7331a45 0x18ac4df86491c5b 0x26f42dd82311486 0x135426988610496) (w 0x15743934e2f899e 0x1a3448f88ed115e 0x26fc2fe8609133a 0x26f434489bb0cfe)) (q (w 0x134c43081a70496 0x1b9c33d84cf09aa 0x38bc33f89bf1c5a 0x219441e8a9b1586) (w 0x26f437988631502 0x135426988610496 0x2e9c31d4e2d899e 0x1c0438689bd0c86))) (q (q (w 0x17ec27189ba9c5f 0x114425c85b50d96 0x1b9c522863b1c0e 0x1354269886109a2) (w 0x95c59c44e3899e 0x156429887630c5a 0x16ec3248b310d1e 0x160c2c684e3137a)) (q (w 0x1c9c02b81390cf6 0x4d46928725155e 0x22641af835902f2 0x348c4e18e2f06c6) (w 0x22bc26a86eb0dce 0x20f454d891f11da 0x1bcc4318a8110ca 0x133c26889b91c5a)))) (q (q (q (w 0x30f40fc83a689c7 0x26ec5228e070c0a 0x19ec33f8683137a 0x5e409a872500ae) (w 0x1bac373835f06b2 0x134426a84d310c2 0x19e2298c4cf137e 0x18ec179827b08e6)) (q (w 0x291a692c6e7148a 0x1ae414089ed0f56 0x19fc315858d0b16 0x1eae2dd8645105a) (w 0x1eac4de8ba71a49 0x38b427189bf0a62 0x13444dc891f11da 0x135426988610326))) (q (q (w 0x219441e833f099e 0x218c540886b10aa 0xe2c02d44e38de6 0x10423d5c38d0a63) (w 0x7ac431897b13fe 0x291e0e987c50de6 0x1de637987790685 0x254c43281ed1895)) (q (w 0x312e1608c7b0de6 0x1de60d782310ef1 0xd9416086eb0dce 0x2ca459d4e2d931a) (w 0x130c6258e2d0362 0x26341b289bd0b76 0x138c26a84d310c2 0x133c45386630c86))))))) (q (q (q (q (q (q (w 0x25a458e8cf69653 0x19b436785811652 0x1782594c4cf114e 0xd9c59c86bd08be) (w 0xeac6b387630112 0x2a0439f8ce30e4a 0x16342c58ac310aa 0x2194435886310de)) (q (w 0x22bc15686f314c2 0x13444dc891f11da 0x2ca44df84e3131a 0x254c0e288c10362) (w 0x135426988610386 0x295459d4c4b899e 0x26340d88c4b12d2 0x1c7a625c4cf09c6))) (q (q (w 0x31c5f0842f05ee 0x38b626784d5018a 0xc941d582ad12a5 0x38b418082ff06c6) (w 0x134c43086eb03f2 0x62a716c4cf09aa 0x292c1d78d6701a2 0x367418587d7055a)) (q (w 0x1e34716897b058e 0x27b42bb89bd1376 0x163433f86830ec6 0x1c9c3928ce3155e) (w 0x21bc54089ff0e7e 0x130c379886510c6 0x64c48f88ed115e 0x26e426a84d310c2)))) (q (q (q (w 0x312c59489bf09a2 0x64e26784e3131a 0xb041b28a470ef1 0x1bac373819312d2) (w 0x263426a84d310c2 0x312c2678b2909c6 0x91e123800c8327 0x34c23bcc6e10685)) (q (w 0x16343b189ed1b86 0x2a6c1b98727155e 0x218c5408ce310ca 0x1da41a0862a86e7) (w 0xd064438885107a 0x156c05e8a111875 0x35841d683ab0ab2 0x22bc523c36b154a))) (q (q (w 0x13444dc891f11da 0x64c4e184e3131a 0x2a044328a9b099e 0x1bc4437873f10c6) (w 0x17f462c86008327 0x1c5c3368b1c89c7 0x70c17d491f8e36 0x1a243a689069653)) (q (w 0x52c2348a0a8e9b 0x27cc3b882e91136 0x1cfc184830b165e 0x222c3df87cb1536) (w 0xafc3928887110a 0x15fc58e4a0b86f6 0xb9a625c7190e2e 0x2062565c3ab1596))))) (q (q (q (q (w 0x324a62cc4dd09be 0x34c6373864110f2 0x97c61d81471975 0x363c1d689f3165e) (w 0xdec3ef887b110e 0x179c2e18a0a84bf 0x4a4223805a8b87 0x13445938a0b8a9a)) (q (w 0x282e505854e9977 0x36126cec1f3063d 0x16647024d858d1e 0x38160e583029b87) (w 0x102254eca9d1549 0xf45364497892e 0x1bec55f810294db 0x1540e54abf807a))) (q (q (w 0x38be45880cb1c5b 0x38c62e685cb006d 0x8b411582710571 0x17d437385028573) (w 0x21822face231b96 0x38ce007800b001a 0xea71ac1590321 0x38de20284070016)) (q (w 0x38e6168832517e5 0x1d6a71dc44f1c1d 0x9d415b4e3d8f2e 0x376271fc6db0da6) (w 0x3762720c69d0d3e 0x852721c6a30d42 0x1b62722c7eb054e 0x10143024e47851e)))) (q (q (q (w 0x1a7434f800c9c93 0x17d2725c5cd0c0a 0x101c5f1839d073e 0x39361bd83ac97c7) (w 0x278a727c44f0c71 0x13a24f1c61107fa 0x1dbc1a241098212 0x39461b88b5b0edf)) (q (w 0x14fe5d186450a7d 0xd616e82db0069 0xbfa08bc11718a9 0x2cac4fa4c558dd2) (w 0x13a40578a289ca7 0x30945e585529cab 0xb4c6d24e5789a2 0xe3c33787189b4b))) (q (q (w 0x17b634585ec9cb3 0xd82345c4dd1b8d 0x144c5b94dc785c2 0x396e14c83a68a27) (w 0x22e46fdcd351bf5 0x3976169863b0cca 0x23ae02d844711d5 0xc2272fc47d0c71)) (q (w 0x118465241e183c2 0x53412e8ca49cc3 0x1adc386870b095e 0x341c40c425d8d72) (w 0x223e44786830cfe 0x1c7a731c4d10dd9 0x1c7a732c5510696 0x20cc4de4e678f56)))))) (q (q (q (q (q (w 0x33a44ed4e69937e 0x16ec53e4e6b93be 0x39be4eb89dd1cdb 0x1782738c5970a99) (w 0x18c44ed4e7391de 0x10ac1f14e7593c2 0x276273cc0151cef 0x2a0443586f118e6)) (q (w 0x39cc73dc82b1062 0x6c47378e751cde 0x188c2e681ed035e 0x2b842ec4e6f8c36) (w 0x275c2dd8e738e4e 0x39f62e686ec9ceb 0x21543788c8f0d71 0x1c9c4438889156e))) (q (q (w 0x1782647c27d0542 0x160c64781b11cf6 0x160c4778e7511de 0x39bc1ef805b1cd6) (w 0xf3c687854d0b06 0x4a41aa84d105be 0x39e4612834b0e3e 0x39be21583e0991f)) (q (w 0x546478e75887e 0x343c35284a8991f 0x11d4211860d0b2e 0x541f2839707c6) (w 0xaec13e46a5991e 0xafc70942bb80f2 0x27544af898712ea 0x18644f482ba9c27)))) (q (q (q (w 0x153421f83e100b6 0xd2c0948355002a 0x323c35284d1184a 0xcc417d42bb85be) (w 0x1a961988b28887f 0xaea3a6c1dd0e99 0x6ec53e42bb8b2e 0x323e64f89d894fb)) (q (w 0x27845a08ae10ea5 0x153264fc9d913a6 0x39e426880151cea 0x276447d89e09ceb) (w 0xf3c68788fb8de2 0x221c4178ab70e3e 0x39d424f85830e4e 0x39d673c8c250696))) (q (q (w 0x1d4c4b781bb12b1 0x39fe5e78e7b8bba 0x270c4ed873b13a9 0x20bc5b58e7f1352) (w 0x1bfc17d8727110e 0x184c03c82b70db2 0x1cee3038bcf0c2a 0x2e4e5c9882f1cfd)) (q (w 0xd2c38f82df0e75 0x129c2c18d0f184a 0x27a4268854d0b36 0xf8402c846f08ea) (w 0x541e78e750c26 0x39e426882bb05be 0x1cee41989da8577 0x1762419c2c115dd))))) (q (q (q (q (w 0x1cec4ef49e991de 0x4ca4f4c9e90e77 0xbbc4ca4aef82a2 0x1dc03c83a4984b) (w 0x154215dc2bb1ceb 0x20aa73fc18102f2 0xa5431d4a5d94ba 0x19144ef4e81853a)) (q (w 0x27a2741c8ef13b6 0x27a63938887105e 0x3a1e2c18e85979e 0x39ba744c245035d) (w 0x4472b813300ae 0x39be03a8e79002a 0x39bc745c5d11d01 0x6040bc8b269cdf))) (q (q (w 0x19f606c867c9d1b 0x39e47468e6f0019 0x2b843884e6f8576 0x39f2570c9d90e4e) (w 0x39e42688e8f85be 0x298464f4e919cde 0x15342c183cf1d22 0x1c7c26882bb1796)) (q (w 0x39bc73c8e570696 0x1bfe37f88d6993f 0x184c36c847507c1 0x16c0e2827c91af) (w 0x235c352861f07be 0xf7e73e80150dfe 0x39ca30fcb931c25 0x18544f446a591de)))) (q (q (q (w 0x39f41ef8bcf0c3e 0xa5414e83cf193e 0x4a416f839d051e 0x13445e5854d0b06) (w 0x3472b834b0e3e 0x39bc15d8e791d1a 0x39e4746800d1d16 0x1641cc42bb8576)) (q (w 0x11d41f343df80ae 0x4c46644298852 0x277237fc3e307ce 0x23bc38648d785de) (w 0x276c40689de93d3 0x137426f8070901b 0x327e1e086ec9727 0x384e30285b70d49))) (q (q (w 0xe5c2a9842b0dfd 0x39e63068e849cdf 0x39be5c980751cdd 0x39ba745c0a115dd) (w 0x22b438f4e6f8576 0x2c46683e49d23 0x137c03948cd801e 0x39fc1d24e9389ba)) (q (w 0x23ea737ce6f072e 0x29743938887156e 0x1bcc59f898491f7 0x1c252ec7cb156e) (w 0x154c0988353193e 0x39bc1cb82bb1726 0x1bc45158752993f 0x216c42b88490c12)))))))))) (w 0x24b42a684dd07c6 0x515c397079e 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(2,9445872513348911407301),(3,1062978720179380399),(4,7932955736791659724959),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,169328347734036),(17,10330604540286057234452),(18,108209781791925588034134052),(19,8892389116999288537254),(20,169328347815956),(21,106663500726279),(26,1139527816733712563),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,13423018121),(37,15089778950057228369924),(38,4807512969243795248667651682418851),(39,1387141674270367764),(40,117658147291287),(41,25502392365),(45,13691617436),(50,948299853193820261145548816388),(51,14942214005766452543494),(52,1153060609002922204),(53,175930249445421),(54,126457461932231),(55,106663500832914),(56,106664373272722),(57,113812473921682),(61,106663500726277),(62,1017928977057407131),(66,8597038522895112151190),(67,175928102060061),(68,11807055738833701036141),(69,837759151493054619),(78,129660319644891343849947155),(85,128658296758419),(90,1243008891927830546),(91,1243022086335799314),(94,21475729453),(100,810737553594581141),(101,954848893111279762),(102,954862087519273109),(111,10256632915856673923090),(112,421968579764885571587068058550408122073094),(113,1252047979033092119),(117,968380583385489559),(120,100065961246871),(121,963857191877664914),(122,963870386017198226),(123,10920981438528873594905),(128,76473302905768810835624082),(132,8117526774614708134039),(136,62129789829161),(139,15121510078609214046209153087049875460),(181,178125917454405),(184,15348114425285586403350),(197,1297054836638056472),(200,88521290514584),(201,117112149319766),(212,819753550150434983),(220,162730741145638),(223,10773132750418941878306),(228,98967523492005),(229,94569275629730),(230,98967322140834),(231,98967590576290),(232,98967590600869),(234,170427993628707),(235,831994842449396930543895257113),(240,51509674117993261630986199001693552644),(241,10846928735012546469922),(242,10847144907794660253730),(243,10847144912193109418018),(254,819750800968704162),(255,1035923583082487970),(256,1035927981128999074),(257,1035927981867253927),(260,3121509),(263,1540287703517159497),(281,1914088669464338473),(291,1058459173606678686),(298,777516413555760094553181634597),(300,14020939695025690132525),(302,63145794036036813812166164409535823876),(303,15495828001007576596484),(307,163418362088262686699541282820),(341,175930249977901),(343,11216124826914795126824),(347,97318457409704),(348,72544109294885952004866184),(349,71335220530913797725479075),(375,8389533799),(377,1139541013624758459),(390,11437373169107428753427),(407,6678523088336269287572),(416,948295319537619351837998555195),(427,62129655603241),(438,1387141124380270633),(441,933444572722413705096765423620),(458,138551150198964),(459,14228742341),(464,12819316918),(465,9445872498505571590354),(484,70730351792736862132076698),(485,115462345613490),(491,1459208065542299714),(495,138552223965370),(496,112163609419970),(497,116561655931074),(498,116561924366530),(499,116561924391109),(504,463924643997802569),(508,12027664488512367419458),(509,12027736550504854511682),(516,963883583378350274),(517,60480052191273),(518,1035945575462789314),(519,1035945575865450695),(520,170427993727014),(522,196271215042620),(523,2547822),(531,74962256325246109491724454),(532,128107333427397),(535,139104127639708),(543,9187325324955051434148),(549,7637866384454172639403),(561,544968543952085028),(565,128452353245149422426865732),(579,7220805238432106194649495996956676),(584,227054990278735),(587,963885232645791938),(600,1513254010252525640),(601,1513271052884099148),(608,1080978823360118984),(613,14647124667723489001476),(625,70126220951341722899071142),(632,594282554151345461889311555754),(634,64079857656643871470452887),(638,3023205),(649,66527836299302),(654,130305752391836),(655,139103053766828),(664,1139522868595875996),(671,508967238213476393),(686,517288350901214948708124687511143594377220),(698,14832804012),(700,8117526774615245340820),(706,1540287703517159503),(737,2535556246027495007352437556166660),(738,1878059874593038386),(751,18790686725),(758,13208350698567593484326),(759,25636429871),(762,589329282357246511595123884182),(767,75262569062031781549850772),(783,623992510446601142361775652932),(787,90069069184355891866329122),(792,66528037658660),(805,484580535704268847215951552448650541056004),(806,195720250826797),(824,138554573168874),(825,71939757254703061325463722),(830,279806791444623298840421130265),(837,1058467972988494019),(850,8855491066419443646532),(851,112161730027669),(864,8892407134145973289120),(871,139104396091548),(872,130307833176236),(882,237501088940082),(895,7822320315492702863515),(896,208915598762044),(904,195721459228708),(912,1139543212715376828),(916,508967238280921129),(917,60480052510758),(924,196819762864198),(925,13135216819544397938756),(926,210563725279268),(927,3547457),(928,14647012050793696116740),(929,1153060609002741948),(930,14794631044877875544068),(931,66527702040612),(932,15089787958356128956422),(933,68727597793333),(934,481941791286157353),(935,117269973957713831009583108),(936,70730351788226115544768659),(937,1603407919570575428),(938,227055728476210),(939,140754468692156),(940,188180185373013794954013704196),(941,14610163604140780027908),(942,14794640053176776130566),(943,14942204997467551956996),(944,126034501605920164077453380),(945,14351918195407746891782),(946,990912328639266911),(947,14610172612439680614406),(948,231453774987314),(949,3514711),(950,235235811468354868127023104006),(951,1715904447336824858),(952,1441321209106415661),(953,2367765),(954,3252501),(956,1414184712846925866),(958,1044962120432017571),(960,8781690634857772146851),(961,3186971),(962,3219739),(965,3383643),(968,193132549993065123368197554182),(970,3219749),(971,3252517),(973,3186983),(975,3252519),(978,3449129),(979,117571246064808974679588868),(980,3186987),(981,139101912670395),(982,17614096474918247351157474233877225490),(984,3416379),(987,1400667318371532822),(990,68727060521001),(991,3449141),(994,131952670105653),(995,1153058409375244457),(997,3449143),(1000,3547447),(1001,3416411),(1003,229254751731762),(1004,106663500726289),(1008,9187302805307043135638),(1009,3219787),(1010,2711877),(1011,68726724927529),(1012,3252549),(1013,21475205157),(1015,3187015),(1016,10773344423999743262757),(1017,3252551),(1020,8080624266071344644251),(1021,3187019),(1022,3219805),(1023,3318091),(1025,94569275646117),(1026,981891382267494490),(1030,107603696185707707914534980),(1032,3449175),(1033,1616843949111558166),(1034,873800593164091450),(1035,873790697559441448),(1036,1035934577795940454),(1037,873787398353469464),(1038,88521290481813),(1040,3187039),(1042,873797294629208116),(1043,208915598811195),(1044,900826588974825544),(1046,210014305083486),(1047,3449189),(1048,3481957),(1049,1414199006430928922),(1051,2941038),(1052,3121463),(1053,563010433741979690),(1054,3416427),(1055,3481963),(1059,3187055),(1060,1053948976305422442),(1061,945820043848148875719020249094),(1063,3137905),(1066,3481969),(1067,1116999371088609400),(1068,175925887361063),(1069,1135013769598091388),(1070,873798394140835894),(1071,116561252991122),(1072,963876983758012502),(1075,75264192600692998406480008),(1076,881501563540767069599198150660),(1080,1603350193733214249),(1081,20871348272),(1083,207266331369532),(1084,1071985919098699949),(1088,1724940787072729168),(1089,71032730817084561135534275),(1094,169328750534697),(1095,873787397950546031),(1096,114861087773932101982724203),(1097,8892402627248079167657),(1098,6789217068525479542932),(1100,66801195160903945496641682),(1101,1387141674136035363),(1103,102266259726501),(1104,13208364209366475923529),(1105,68726724984880),(1107,139104396083413),(1108,9335052420823920246940),(1110,851282594758877330),(1112,64079857656643871470452882),(1114,76171182144862937689981130),(1116,132507057873052),(1118,16980353196),(1120,139103053717676),(1122,210014103625815),(1124,8781690634857503539346),(1125,1121500773102297254),(1126,64080669385445107446300827),(1127,124259109609619),(1129,8043600154838470156311),(1131,1117024657372807271),(1133,1071984270166769859),(1135,1004420378809008279),(1137,129206912049330),(1139,129206710608035),(1141,72846562340430665466871964),(1143,131957099831405),(1145,195720318378052),(1147,107603031895715890569510980),(1149,1135043461243453508),(1151,131945355190313),(1153,1004404981955256466),(1155,196819762864166),(1156,11216124833512066236456),(1157,1720503715951943774),(1158,8080520683831013228691),(1160,927840490963058740),(1161,175929175679008),(1163,68726859464764),(1164,1441214007192395808),(1166,878300893853974677),(1167,1153060609002799285),(1168,1396163716932083737),(1169,981897980142665818),(1171,195720317820963),(1173,64079857656643871671869592),(1174,999920078253678739),(1176,1878060422268362788),(1177,7010591510958326489251),(1265,8523301092793580413097),(1266,1071986469458452675),(1267,66527030820914),(1268,1711499815500619836),(1269,563009333626634308),(1270,14462598659850004201478),(1271,1582191371073917402547305542893572),(1272,68312389428000567644946627),(1273,208915598770229),(1274,208915598811189),(1275,71939757254703061325463715),(1276,3375225),(1277,8338932739496235008195),(1278,195724143591522),(1279,3383607),(1280,3088695),(1281,544992183452057641),(1282,1582216129875072045039775274549252),(1283,1477228511432826888),(1284,1603340847549096009),(1285,71032583247640519694049452),(1286,1062978719374139562),(1287,14351864145614343290884),(1288,14499483139698522718212),(1289,14499438098204019703812),(1290,596758434229790089760484769832),(1291,4612194985665668489257),(1292,72846562340430663319314588),(1293,113261375971486),(1294,129208120131762),(1295,1396163716932059161),(1296,1540278906819698713),(1297,3481959),(1298,2941239),(1299,2089303614319446410256819423412228),(1300,544968543817842708),(1301,2810231495170584120604263139600274545805058210),(1302,7010609527555657932954),(1303,8191345281054270775475),(1304,140754468577483),(1305,8744747603266966757530),(1306,8338730055519884828711),(1307,69823399079013472785457310),(1308,131404995747998),(1309,563010433742094389),(1310,1630371791967707210),(1311,1085496718316355754),(1312,1121523314097201315),(1313,1630365194897940522),(1314,1071985917487964323),(1315,7748821399743472656005537447591940),(1316,1724911646323154969),(1317,1769969080590188548),(1318,195720318345252),(1319,3383655),(1320,1387177408666705956),(1321,1121496924677259414),(1322,2531449),(1323,27716886635),(1324,3088623),(1325,991342),(1326,1896151794779070486),(1327,3088478),(1328,991326),(1329,8523413693780588830886),(1330,62129789829200),(1331,3137879),(1332,23019241566),(1333,66528037658692),(1334,4464440851153048338457),(1335,169328347856901),(1336,1657386792662171689),(1337,3088713),(1338,195719982514212),(1339,207264854605860),(1340,13208364209366475857993),(1341,2924665),(1342,544989435545428009),(1343,13208364211565834723401),(1344,3383679),(1345,25300942942),(1346,8121098343),(1347,486445388564701225),(1348,824258248953872534),(1349,3137657),(1350,3407993),(1351,12617996332616565317657),(1352,122060489269402),(1353,1153060608599883932),(1354,2547833),(1355,3129567),(1356,25636249679),(1357,3416445),(1358,207266331197499),(1359,68727597662268),(1360,196270409703518),(1361,3481897),(1362,208915598639163),(1363,8707854108522142318788),(1364,1724940787072729136),(1365,1603350194404778020),(1366,855787295844245658),(1367,3129423),(1368,122608365781166),(1369,2629753),(1370,8781713157805590405283),(1371,3449209),(1372,8892402627248079315142),(1373,25636511847),(1374,3514649),(1375,4464440851152175808532),(1376,927837191354376338),(1377,3416421),(1378,8121073758),(1379,3416373),(1380,124259512377522),(1381,270245118056202276),(1382,113262516822174),(1383,1040432131384615062),(1384,8892389116449197318345),(1385,8781695141208057634985),(1386,196820165517350),(1387,196819494158374),(1388,1612349146651091017),(1389,196820165517382),(1390,1612350795918532681),(1391,23891599365),(1392,9150638971600272867364),(1393,210013633888335),(1394,66527366266918),(1395,8080529691030267969683),(1396,68727597834332),(1397,23892639749),(1398,71939794188723605458084010),(1399,837756402512601234),(1400,3383639),(1401,1724930340168548422),(1402,1441214007125385257),(1403,68726859595835),(1404,210564866211932),(1405,828762948695810071),(1406,1071985919501590726),(1407,1153058409375244441),(1408,1071984270165958695),(1409,128651249950725),(1410,115463853794978558131003447),(1411,16040009822),(1412,3481929),(1413,6789226075724801400982),(1414,9445818463007429755055),(1415,77380144857964063808151721),(1416,25637544030),(1417,71939646596776409353797790),(1418,10330505466592283009044),(1419,77380144830941916288123055),(1420,121510263562434),(1421,16710811720),(1422,139101912670389),(1423,9445872496305608679618),(1424,1085495069048692899),(1425,70126220762173494508462216),(1426,9445872493556225515707),(1427,999920078253891738),(1428,6936804533563976655011),(1429,3121273),(1430,68727597793372),(1431,208915598639157),(1432,208915598762076),(1433,12618036868861838114889),(1434,175925417476125),(1435,1139540462862295221),(1436,14315015698961427202052),(1437,169328750534692),(1438,139104396075228),(1439,170427993726998),(1440,25636462695),(1441,25300918375),(1442,8121049191),(1443,94569476980901),(1444,60476830924838),(1445,1261037034668236822),(1446,463044587385349296835645391002),(1447,69520023853916902279889046),(1448,13208332681418425950249),(1449,139102986403949),(1450,3088727),(1451,544964695325745172),(1452,139104396083420),(1453,1711436585125765173),(1454,1603340297793282121),(1455,3615985224646304251954),(1456,128658297348243),(1457,1414162722144534554),(1458,1612349146650828835),(1459,1071986469458731210),(1460,1826937),(1461,3449191),(1462,3137895),(1463,195728975347780),(1464,2292105426830165765949484571869188),(1465,196819964190758),(1466,4868350288791890759773566451089544),(1467,1387141674270367780),(1468,1387141674136125481),(1469,3121246),(1470,68725785722933),(1471,66528037625950),(1472,563010433742258268),(1473,7859128224800700661913),(1474,1711436584052023349),(1475,1603350194404778052),(1476,68727597662261),(1477,1711436585461702748),(1478,124258908299445),(1479,9445818463005818880111),(1480,33249260510085932840009801),(1481,120410684645538),(1482,51509674140279809521432786452130873348),(1483,8120918103),(1484,423371354013081625),(1485,981902380739748003),(1486,3468379744108645072921),(1487,4058707082415333564489),(1488,4169428083102863474761),(1489,1603343596931948585),(1490,89463499352823209046384676),(1491,3129583),(1492,1062978719843958895),(1493,10920801276951391404057),(1494,8781695141208057520291),(1495,62129319952454),(1496,563001634159239209),(1497,1062978719843696751),(1498,837767947586076827),(1499,71032767638504118662086810),(1500,1657393389933281360),(1501,7859159753297432559763),(1502,878304192523108507),(1503,124258908332215),(1504,1657386792527724585),(1505,1387141674538803236),(1506,1582161660512826952449269436645382),(1507,9445872513348911407290),(1508,1139543212782231701),(1509,128656686538949),(1510,128657827389637),(1511,15705358435),(1512,102266795630643),(1513,999920078253908122),(1514,1153058409979224233),(1515,170428262178854),(1516,1053944575775555645),(1517,64080853794336300875415704),(1518,112712626946228),(1519,851279295821291666),(1520,64685316704144714168991890),(1521,571995401465830571959456817302),(1522,596758434119163686108693807280),(1523,25636298783),(1524,4464575988282216226838),(1525,927837191354384408),(1526,131957302050973),(1527,1040435979809480854),(1528,1414163272303042586),(1529,8523251547150365376681),(1530,8781713157804047007941),(1531,119860995219539),(1532,131955623436397),(1533,563012083210747952),(1534,124259512541362),(1535,8670825501939333480611),(1536,210013902397534),(1537,7010609527555859259557),(1538,68727597793340),(1539,210564866211900),(1540,954846689725177879),(1541,855787295844130979),(1542,12617996332614753345561),(1543,8670825501939333480623),(1544,563012083009699932),(1545,9445818464106941358256),(1546,1711436585461702716),(1547,950363987597811866),(1548,188022595969094),(1549,1387159816480661533),(1550,1071985919434211494),(1551,1396176911071592495),(1552,1067481766225600674),(1553,1878069767647297565),(1554,1080966173539754042),(1555,117661971996755),(1556,1004406083547447455),(1557,119860995285079),(1558,1896048432028991524),(1559,1062978720179642575),(1560,9445818463007429746864),(1561,569516497928940579173858312344),(1562,1135019818724262044),(1563,8670987650768714547362),(1564,23891640325),(1565,14463967755786193600518),(1566,1071983718196175011),(1567,8818561578617231671459),(1568,10920801280799883427865),(1569,1053942376752324662),(1570,927841590474686518),(1571,596757225156504625426975752354),(1572,8781713157803979694253),(1573,1153060608667197621),(1574,15436775523),(1575,441397847418904617),(1576,53882177380402),(1577,1878054926186668085),(1578,1022418282630906004),(1579,66524413337641),(1580,1035948324979753062),(1581,3137857),(1582,12212086874558538317828),(1583,15121652085187000624538223610226065412),(1584,1612347497383387177),(1585,732949363068065809792615391240),(1586,1387137825644060713),(1587,7932955736791659724953),(1588,508958438899228713),(1589,66527634972766),(1590,2515296122368746694291070814126084),(1591,130306960498860),(1592,3137851),(1593,25636511851),(1594,1085496718383702214),(1595,1603340845535633449),(1596,1697916437710413865),(1597,544968544220520489),(1598,12101424440460393652249),(1599,10920801280799883444249),(1600,1603350193397932105),(1601,1071986469458256035),(1602,128657222557782),(1603,227063311908914),(1604,8781695141208057569449),(1605,999920078253867035),(1606,136355146301539),(1607,1117021365884354671),(1608,1085494518957334697),(1609,102266125508775),(1610,1080992565509873716),(1611,1080990366486618164),(1612,128654940856372),(1613,463918595878543430),(1614,16020111946444539477262344),(1615,584378126589245839213864673455),(1616,9150512897751291936888),(1617,7600842277073078861864),(1618,28110846062271158846357508),(1619,2580789),(1620,14499546182396724600850),(1621,1270064574820999191),(1622,131956832108655),(1623,208915598319661),(1624,208915598368813),(1625,777511577262185825677240156188),(1626,170428262178838),(1627,777511577262185825678112555031),(1628,117661368910023),(1629,71032583247640519895376044),(1630,98966449619093),(1631,162731278016519),(1632,8781690634857772146863),(1633,990912328639266975),(1634,129206710583459),(1635,129206710624419),(1636,37783396483962196598063108),(1637,124259512279187),(1638,1053954476615459010),(1639,1540282755446284355),(1640,8117553796213076697242),(1641,1896048432028991508),(1642,990909030104334357),(1643,66498779337643690846019736),(1644,13624737989),(1645,1396172513293557801),(1646,68623484603344482165669647568469016580),(1647,200569863221943472370722406404),(1648,188022327492615),(1649,25636511791),(1650,202317723713553),(1651,196270409736286),(1652,62129588387908),(1653,1067457028019355804),(1654,16712073328),(1655,28110846062271158779248644),(1656,508954592152248393),(1657,175929444237359),(1658,121510330073178),(1659,139104395952316),(1660,8892389116999288766630),(1661,210013633863759),(1662,1153060608600146101),(1663,8539203950212026318532644777803780),(1664,1387141674135920659),(1665,9187518980837935972488),(1666,1540278906216013846),(1667,127008827916394),(1668,8560329705973257380003),(1669,229253677752355),(1670,231452701007907),(1671,1062978718233223331),(1672,1387163115082653732),(1673,13135468948544085729316),(1674,1896074820777844772),(1675,940872212773613520461909590020),(1676,586854307718535750471763902618),(1677,855786745484386458),(1678,170980635459634),(1679,209464213651524),(1680,1153060609002799291),(1681,16980517051),(1682,594283158614169680468738654371),(1683,2089303612203088261587729672962052),(1684,1544791303614152742),(1685,31133455808773400576704534),(1686,138554371817629),(1687,7859159753297432559769),(1688,8781708641010212880551),(1689,8855310942778535420013),(1690,112162871140533),(1691,75264229494198190269325506),(1692,616566079173800140566827647142),(1693,25636331607),(1694,27716706391),(1695,508966135547732009),(1696,616566683710384323187499483261),(1697,230905831325756),(1698,9187528009481090367648),(1699,130305551278274),(1700,918837140670292132),(1701,1333127614860410916),(1702,1751954682080706564),(1703,1116999371088609374),(1704,1630365194897940554),(1705,544994935116832809),(1706,954870333856481429),(1707,8781713157805590405295),(1708,1720545485649231919),(1709,131405465313438),(1710,25635856415),(1711,169328347856941),(1712,208915598770235),(1713,111232612894837719207133231),(1714,1153058409375260841),(1715,21475229725),(1716,210014304919631),(1717,584378731273521082861757259978),(1718,1711436585126027341),(1719,12175256455500821782597),(1720,1153058409979240617),(1721,106663500783762),(1722,486442639785631785),(1723,990912328840544404),(1724,1139531116543770772),(1725,837769594638147638),(1726,1396146124410314777),(1727,7018411948854286449054533474811925),(1728,1711436585125912645),(1729,1720545485649231903),(1730,14352066847730554765318),(1731,115455736574465212638429190),(1732,13135468926553383272468),(1733,1720559783125852236),(1734,579412764798963876194101248154),(1735,175930249486384),(1736,1724947380451057705),(1737,131404458803358),(1738,14647174186978827886626),(1739,13208364209366475989071),(1740,8670825501388973662362),(1741,124258908332213),(1742,8523224525002509721750),(1743,8781695141206178521257),(1744,130307363242181),(1745,139104932954332),(1746,1139513522209980564),(1747,136905372795064),(1748,8892393622247847977167),(1749,124808261599429),(1750,8117553796212875288723),(1751,188022595969046),(1752,21476286524),(1753,195717969240100),(1754,8855310942778535420007),(1755,11363757328497979400217),(1756,25636331551),(1757,118210520432786),(1758,986405430476963988),(1759,124808798503109),(1760,563012082405703748),(1761,8670956118424228823199),(1762,8892402629996657115312),(1763,855786744947359891),(1764,93097470983300251241381912),(1765,8781690634858308944030),(1766,1035941175671111782),(1767,574474002033287802400930152614),(1768,1135020367473262716),(1769,41376886793488085464959554867162308762),(1770,7010591510958326538409),(1771,195720318345284),(1772,113261375897751),(1773,102265051635863),(1774,1080966173539803194),(1775,1080962875004919860),(1776,1053963822665654466),(1777,837769598329061427),(1778,68726725263419),(1779,1630414673927848043),(1780,8781695141208057634991),(1781,97318457401512),(1782,633898146676459638308960821416),(1783,1080962875004870708),(1784,68726725263452),(1785,63475652987732343903125651),(1786,2256099855298882340245098690814610110032607842041862340612),(1787,1477242805352472646),(1788,1053941276301123636),(1789,66196215737755668879589533),(1790,963877533245440151),(1791,64685132308770366667554967),(1792,7896107292886314451095),(1793,9187550532427431878822),(1794,56826302738952798155849876),(1795,119860459299015),(1796,9445872505652464279733),(1797,860289794953273506),(1798,71939794188730202729169068),(1799,71335294344902343740719266),(1800,574474001000288147571924598946),(1801,4868367635065784477780046898774084),(1802,9335124487216131555484),(1803,1040456319767822376),(1804,1067454278904684692),(1805,1135028614817333413),(1806,8744603467186022228116),(1807,77380587426671405947003028),(1808,121510733455532),(1809,8781695141206715383966),(1810,1085494517682479270),(1811,1085498917607686291),(1812,7010609527555859259555),(1813,33249260510084283572568137),(1814,92370051023005),(1815,4300326452619072284963998948040850),(1816,127008827957394),(1817,963883581633183830),(1818,103914654646424),(1819,8523364145386782736542),(1820,1040435979809628329),(1821,584378731273516566066379456674),(1822,10810134324956612395012),(1823,77380144857964063808143528),(1824,1085498917339250839),(1825,1076489519061254295),(1826,1441314611499704328),(1827,77380144857966262831538351),(1828,8781690634858913095846),(1829,8892371083904719020190),(1830,175930249486368),(1831,8781713157805590667459),(1832,4612172439626294116378),(1833,68727597834293),(1834,544758000333977082968624504882),(1835,8634067138824910708890),(1836,1153060609002479789),(1837,105015575634078),(1838,596759038692808011505621967018),(1839,8781708649257825312970),(1840,28110846084789156983209988),(1841,124259512524978),(1842,626468994693104963275407745211),(1843,1139540462862434491),(1844,13135162773048992120900),(1845,9298240005711365652548),(1846,66527634685988),(1847,584378126589245839213864673466),(1848,990912328639307978),(1849,59380205338692),(1850,13893099706),(1851,128107333329090),(1852,623997044287593795015267827780),(1853,881484038617951225741583335492),(1854,127007687327907),(1855,990912328102305951),(1856,1062978719843868847),(1857,138554573144173),(1858,9298240005718479192132),(1859,9298240005718480248900),(1860,68311208692247067823997091),(1861,102265185853589),(1862,990912328840503455),(1863,127007687401635),(1864,76473265944722269415891090),(1865,120410684907682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473765,get4 s2473765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ac74ac58311f5 0x29ac00b4a2b879e 0x153426e88571092 0x33a400b4e97925a) (w 0x3c0058e999092 0x3a5c2c18e9b8b2e 0xe5c73f83cf1456 0x3a5e1a986ec9457)) (q (w 0xf8c26e83c10aa6 0x327c51583970c26 0x216a74ec2bb1cde 0x153426e83e31a82) (w 0x5a6a0c397125a 0x39e41f14e9f8016 0x3a73cc583079e 0x3a746a08e790b2e))) (q (q (w 0xe5c73f82bb1456 0x2d64515cc9f1cde 0x160c73f8e9a9a83 0xaec1e78d411cca) (w 0x39bc1cb8a2b193e 0x327e1bd8d3e9457 0x34fe4ed868913a9 0x10226a0c0a501e5)) (q (w 0x2f2c2a64e65877a 0x39be51584d100f2 0x39bc6e2c5a11b89 0x3a341d2829d051e) (w 0x108c7324e799456 0x384e1e78e128847 0x39ac7098bcf0d49 0x165403c8423079e)))) (q (q (q (w 0xa6473785831cf2 0x28ac74683a5053a 0x16ec3248e728d4b 0x25b2709cdd11092) (w 0xb4417f4df99bf2 0x33642d1854c85ff 0x1a94735c7170856 0x1ca352ca2b09a2)) (q (w 0x384a737cbcb077e 0xf3c1ce8597001e 0xf047314e138b06 0x3a3470983a700e2) (w 0x15341a5871f06a6 0xaec72b81311cde 0xd4e51584d10d4a 0x26ca352c2c116c5))) (q (q (w 0x266c4d789390cfa 0x19f64d889ab12f2 0x1ce22efc5df112d 0x225e5a083f316da) (w 0x27644d389c113a6 0xb4427a831e9457 0x257c47f897496c7 0x1aa46e54e139332)) (q (w 0x2754630895e9cc7 0x36b2739c9db130e 0x2c24f8dad89be 0x24b4737854c9cf3) (w 0x3a6e2c18d4e9cdf 0x312614e8c491c19 0xf9437380591c1d 0xe5c466800f0aa6))))) (q (q (q (q (w 0x36fc02c8e0c919b 0x3a4c2a68c37094e 0xe5c73f8c49119a 0x278446b89d2919b) (w 0x31242158bf491af 0x33625fac353053a 0x3a762a68e0d8856 0x29846504ea189a2)) (q (w 0x233474683a49d47 0x23365fa82bb06a6 0x5e403784df0a9d 0x3a6e0058e9a97eb) (w 0x154437383550c7d 0x27940384ea58a9a 0xd542a94ea7853a 0x3aa631c863d0dce))) (q (q (w 0x3aae309860d0d55 0x160c1f180731a9e 0x3a9c75484a7001e 0xe5c73f8dad1d4a) (w 0x39fe46683530576 0x36444b84ea59d42 0x1c34329898312b6 0x3aa26c8c8851536)) (q (w 0x23341a9829d1c1a 0x22842848e329c1b 0x3734396888716d6 0x20a474d85b70b92) (w 0x129c1aa800f0c7e 0x336475485530cf6 0x3a3473c858309a2 0x1cc2c18ea29d37)))) (q (q (q (w 0x5c1778dcc9d47 0x216c75186130c1a 0xaec74d83db00e6 0x3a947068e7906a6) (w 0xaee73f8e8d119a 0xe341a58cd100b5 0x134415d871f0716 0xc0215dc8cd1cfe)) (q (w 0x5e409943539a6a 0x1c2c406415582aa 0x27aa466cac31536 0x334674189eb979e) (w 0x4c0aa84dd0aa9 0xaec0aac3971632 0x203455089d49c1b 0x18345e78cd113be))) (q (q (w 0x160c2ab8e950c26 0x11e41f383cf1c1a 0x2a8615d85670576 0x33464f08dc113b9) (w 0x1dc0bc8bcb0aa9 0x233674188cc9797 0x391a546ccd1151a 0x158c5504cd1853a)) (q (w 0x158c0aa4aa18576 0x30dc00741558576 0x11e458c8dbf002a 0x150462481810ac6) (w 0x55655082bb02aa 0x26da2a0c4a7001d 0xc9c17f4aa186d6 0x31260d78070986f)))))) (q (q (q (q (q (w 0x36fe4c680d9126d 0xc026e0c32505fd 0x26ba706c15d02be 0x259a723c9b11682) (w 0x16a73fc98b0f8a 0x2e144b94e8d8ad2 0x5f46ec4b85932e 0x3a961aa85549d37)) (q (w 0xd4a753cb190575 0x2f3c546435385a6 0xaec2b18ea6951b 0x3aa616f81cc9d4f) (w 0xf825e5c1811795 0x90c31f4ead8c2e 0x137474b85549d5f 0xf041df83cf1d2a))) (q (q (w 0xaec2b381551d4e 0x15540c085409d2f 0x18fc74089e506aa 0x15061e083bf09ba) (w 0x3a5e0aa8ea71d2e 0x36361ce82d91b19 0x3ac614a828f04f9 0x3aa2759c61307c1)) (q (w 0x158c1f24ea985a6 0x3a1c2aa4eb588f2 0x3ade28f805b0252 0xe9c7588ea90dd9) (w 0x39ca758cbbf0716 0x2f3c4f588cd106a 0x165c25448cd9d06 0x2efc75888cc93d7)))) (q (q (q (w 0x183426e8eb70aae 0xf3c1f386130c32 0xefc74b82bb08f2 0x150426e8bcb0782) (w 0xaec2b181551d4e 0x274434489d682ab 0x1a0c33f89ce8577 0x2cc45ec42bb8576)) (q (w 0x6ec73645418e1e 0x4ce0058132919b 0x25d258cc56d1631 0x11e42a64bcb8376) (w 0x3a72736ccd907c2 0x2d044ed4e739d6a 0x13bc3eb4e9793aa 0x2b0450d83229d4f))) (q (q (w 0xf3c74a4ac18016 0x17dc1914eb19ce6 0x85c19045f78dda 0x17dc31083251b82) (w 0x265c5f889848bef 0x221455b87b10df6 0x2a42fb8727110e 0x376c1b18bdd0142)) (q (w 0x15c38f81131206 0x55466c83e10aa6 0x3ac458c8e9d0b06 0x154c05589029d3b) (w 0x3ade0bd8e8a9d63 0x39da74ec42b1d39 0x3a7674e8eb989a2 0x1ba5e8cbd11bc5))))) (q (q (q (q (w 0x1a5c5b34de39906 0x154a5b3ccd90c42 0x2d9a75dc54d1d6e 0x311275ece9d0856) (w 0x378c02d440b8816 0x2c9a6f1c123025a 0x330c2238de30b32 0x9341598dc49d7f)) (q (w 0x240c0088e270c7a 0x11bc73685531986 0x3ab430b805700b2 0x240e75a8e9d1d7a) (w 0x3a762e882470c75 0xc02481ceb91205 0xb5473e4eb584da 0x240c21586229d7b))) (q (q (w 0xf843088a8c9d83 0x1532546c55708f2 0xe5c02b86111d62 0x260a758c3e507c6) (w 0x3a547504ec385de 0x3b0454683cf1d62 0x3502546c903079e 0x7bc18d83230656)) (q (w 0x3ae45464ac19582 0x3506096806e951b 0x37340068b87002d 0x6ba5c3c00b1ba2) (w 0x29ec5c34e9583d2 0x37340068db494f7 0x18125c3c00b1ba2 0x1724351863b0526)))) (q (q (q (w 0x2c0068ea29b6b 0x16542cb84231b6a 0x18fa211ca8d1ce6 0x235a546c639052e) (w 0x240c739842316d2 0x108c2cc8e728847 0xcec44a44239d72 0x108c58c8e6a9207)) (q (w 0x2c6604f80368847 0x26d26dac2c71739 0x30f44644e6b94c2 0xb1c4c24ea19b96) (w 0x38f671e81be9d47 0xc8a211ceb90845 0x22720fac6eb03ea 0x24644ab4a6f94de))) (q (q (w 0x286c0fa80389233 0x8920fac6eb0646 0x1aaa19cc03f0672 0x312631d8d5b1892) (w 0x2ed2738c44d1ce1 0x306c6524bb582a6 0xb4419282fa9d63 0x3b161238c489d83)) (q (w 0x16d26b5c44d1ad5 0x1b1c2da4ec782e6 0x2c9c6f181730d8a 0x3b1c2a84ec98b32) (w 0x5dc2a84ec78b32 0x29401b417782fe 0x3b2e26f81f4814b 0xec2539ca7318f9))))))) (q (q (q (q (q (q (w 0xd43764c7d828e 0x135c2ca854c806b 0xdac1bd89629d9b 0x2a7654e86f09d9f) (w 0x32a768cb7b1549 0xcce18082fb0666 0xbfc37681a51129 0x25b2769c2d10652)) (q (w 0x3aea76ac957111a 0x146473b4ed789be 0x1bc5c344238846 0x3ca76cc07100e6) (w 0x2a34355417782ee 0x3a240064edb8c72 0x3b7633f89829d13 0x3b7e09785990aa1))) (q (q (w 0x29ea770c5ef1409 0x215c038807300de 0x30fc14686d89dc7 0x1d4a772c00d1d12) (w 0x6c42f04415882a 0x165c2d18ee49dcf 0x5c2c18ce89dcb 0x3a22774c8491cde)) (q (w 0xb4c2e681c303da 0x218406c8be89dd7 0x20a440d881910ba 0xa7a40dc58310ae) (w 0x6b41598a2b160e 0x206c687800d0356 0x330c30d86210dda 0x17dc73685970b06)))) (q (q (q (w 0x146c66c8dad02ee 0x10ac27282d30a0a 0x55473b84d10846 0x21246838ba89037) (w 0x5c3788ce91506 0x2a0e3118eeb10ae 0x6c45308ae113c1 0x240c2c185cd1dca)) (q (w 0x206c541860b16ce 0x14140bb85970bee 0xb4c0aa83cf0a36 0x33646618dad166e) (w 0x39b42c183e108ea 0x1344215842309ca 0x11d673b85191cee 0x388469a8c0306a5))) (q (q (w 0x39dc23a847909ce 0x11d6211815505a6 0x398a273c24b06c1 0x17de038807300de) (w 0x205c378865318f1 0x215c412885b002e 0x27641bd84149037 0x257a541c9e112e6)) (q (w 0x23344244ae19796 0x233642b8825102e 0x325d4c2df0bed 0x2f2e2e68e8903ee) (w 0x3a642cb8be985be 0x330c2a681d10b06 0xe5c02c86111b5a 0x11d41e783e507c6))))) (q (q (q (q (w 0x3ba21f2ceb90846 0x129c3024c03879e 0x19fc5544c798946 0x3a3c6014aa9905a) (w 0x108c1f28e570262 0xf3c46643e59d72 0x182c66c8dad1d1e 0x108c23a83e50c12)) (q (w 0x2ec465143e59d72 0x39e44888c451ba2 0x24b440d48cd8b06 0x5c4478ac49037) (w 0xb843764bb190ae 0x2ec62c18bb11807 0x3ae423a83cf1036 0x206e1f284230b92))) (q (q (w 0x160c731cb0710ad 0x33647368dad0c72 0x172475c881b0c22 0x1c7a40dc3e50846) (w 0x108c5058e778716 0x206c5d88e999d72 0xf942e48eb90846 0x18243058b669037)) (q (w 0x2ec6097836096cf 0x206c16f824b001a 0xf94617800716ce 0x16a1f2c42302aa) (w 0x15342a7846f0252 0x206463588489037 0x160c5e68dad10ae 0xf9475c84231cde)))) (q (q (q (w 0x276420a89e096cf 0x9142cb800c882b 0x8840d74c2f86b2 0x186a635c1eb0636) (w 0x28ea772c3e50856 0x27644f089d30d12 0x2b842ee4ee992e6 0x21945618bcf1cf6)) (q (w 0xe2c7748e7b8de6 0x185c218823f06b2 0xf3c736854d1036 0xb7c75c847502aa) (w 0x3b941f2842316ce 0xd8c73d8414847f 0x165c7444415879e 0xd6460581c9035a))) (q (q (w 0x2d9c16f8155082a 0x8fc5e68cc307ca 0x72623a84231d72 0x2f342a981290735) (w 0x11d42118eb9047e 0x3b940e48ead00b2 0x2d9c16f8155185e 0x108c11f8bcd1986)) (q (w 0x3b942118d231d72 0x1bcc0dd8a768393 0x215c4128819102e 0x27dc61f800c847f) (w 0x28bc13b823f0ba2 0x1b2413e4415925a 0x10541ac8aed1d52 0xf940aa83cf0c3a)))))) (q (q (q (q (q (w 0x153c097854d089a 0x108c75c8a0b0486 0x3b6220ac4750392 0x28bc13b8c490ba2) (w 0x29de121812f125a 0xb7c42b807114f5 0x10547568a7706b2 0x11bc226812f0486)) (q (w 0x15342a78a0b1d32 0x108c0aa83cf125a 0x10560e483e51d72 0x139a0bfc17f0159) (w 0xd4431f44e785be 0x2c1c31d4a778aa6 0x29ee170834d10ae 0x2d9e6d68e630c71))) (q (q (w 0xb841a6807109e1 0x20645bf8016869b 0x5fc73c44f190ae 0x92402d815b09e2) (w 0x160c1a683610486 0x29dc2a584e71ad6 0xd6c170823e82ff 0x160c1e78b670a96)) (q (w 0x724211847502aa 0x2092278c3e5082a 0x4c450a885714fa 0xd641ad8c290c6e) (w 0xf3c27885b70dd2 0x724211847502aa 0xb7c5ff44f1882a 0x285658888ea8c6f)))) (q (q (q (w 0x3ab42378dad1a9d 0x108c0aa863709e2 0x13c620a85830392 0x18d411f8ebf1cf1) (w 0x160c53d83610492 0x29dc1cb8a770a96 0x152c5db423f879e 0x118c42e43978dd2)) (q (w 0xdc40b83230376 0x36b442b88250072 0xd8c11f86e9072e 0x343c2a584e6847f) (w 0x3ae423a823e88c7 0x72420a846307ca 0x8fe27881550846 0x215c1a88b070c79))) (q (q (w 0x3ab42378dad0aa6 0x160c75c84f1047e 0x108c0e4841508c6 0xb84771423f82aa) (w 0xf3c2a5871f06b6 0x554211841508c6 0x3b6c0e483e5047e 0x8fc0e48eb91ad6)) (q (w 0x36b477144f187ca 0xf3c27883970e3e 0x108c0e4841508c6 0x13c61f2823f02aa) (w 0x5fe53b846f02fd 0x1cc1a886ab0c79 0xe5c6d6855300e2 0x118c11f84f102fe))))) (q (q (q (q (w 0x3ae42118155082a 0x23320bfc1c907ca 0x55450a86e90646 0x330c759805900ae) (w 0xe475c8e6d0b06 0x2a040398071006e 0x20940dd8a751056 0x181c40c83cf08ea)) (q (w 0x33646d68615102e 0x7260bf84230c26 0x55421186370e3e 0x18341708ed8847f) (w 0xf962a58cd906b6 0x3b642e4807d0c7d 0x3ae41f28dad0aa6 0x554211863702fe))) (q (q (w 0x3aac66c407d847e 0x1cc1218aed047f 0x24b42a68a0b00e2 0x55431b871f00fa) (w 0x1f60bf8eb90846 0x18f436280050391 0x33641f1855306a2 0x5fc75c84230c26)) (q (w 0xd3437641c980fa 0x127c1cb8cd90c1a 0x108c231817f1d72 0x172476c434d82aa) (w 0xd346d68a7707cb 0x55421184631d72 0x108c23181c900fa 0x7260bf8da302aa)))) (q (q (q (w 0x1c411f83e50c75 0x8fe2378eb3089a 0x8fc2e88bcb1d89 0x11bc759844d0846) (w 0x28bc097835104ee 0x15342a78a0b1d32 0x108c03e81c9125a 0x217203ec17f1d72)) (q (w 0x206440b8bbf0e9a 0x18546d685d31092 0x6b437641c98c0e 0x160c0e482df06b2) (w 0x214412e41ad979a 0x20c4561882910fa 0x191c76c88f70c1a 0x1f6442d80170cfe))) (q (q (w 0xf3c296884900f6 0x30ba11fcbcd1b5a 0x330c0d6823f05be 0xb7c71441ad979a) (w 0x1c7c0d68e6f1036 0x5fc75c842302aa 0x72411f415580fa 0x3aca0d6cbcd0b06)) (q (w 0x2f342a98129186a 0x11d475c817f02aa 0x20320e4c07d0846 0x22144178a9b13d2) (w 0x2f3c15d8723110e 0x39f42c183cf0392 0x154c1a78363035a 0x5fc0aa807d179a)))))))) (q (q (q (q (q (q (q (w 0x2aa203ec4231d72 0x368c03e41558c8a 0x1f675c8e7302fe 0x330c6b58a8d001d) (w 0xf3c47d417f89ba 0x1f41df83c102fe 0x129c36c41ad8b06 0xa3430241c98932)) (q (w 0x72211fc69f0db2 0x72611f800f056e 0x27644ee8ce711e5 0x97669a8358847f) (w 0x4a40d68e7700b5 0x1f41df84dd0aa6 0x16545308a2a869b 0x5fc1a683d90b06))) (q (q (w 0xf9603e83bf0782 0x105638f83dd0a61 0x27644ee8645047d 0x72639981c8847f) (w 0x108e4b381bb12a1 0xef41f2860b0391 0x105421483c11986 0x13742a98129035a)) (q (w 0x1f41a68059077e 0x8fc58386048393 0x330c2cb800f03e2 0x186c1e785830c46) (w 0xd3426e83d90392 0xef41e083bf02fe 0x11a438641c980fa 0x330c748423f8e1e)))) (q (q (q (w 0x4c0e481ad0aa6 0x6b603e83bf09ba 0x15320e4c5bb13b5 0x1f41df84dd035a) (w 0x2efc169861e835b 0x160c1e083cf0dda 0x2a3426e86070c2a 0x3c0d683bf0782)) (q (w 0xd3603e85990b2e 0x14641ecc6ff0aa5 0xefc26e85990c26 0x1c5c03e81ad069a) (w 0x25621a6c1ad0e6a 0x25ba1f2c8f318ee 0x221c41783e511e6 0x1bb416987271d06))) (q (q (w 0x13741e083cf0b06 0xf943078e8487cb 0x6b41a68583079e 0x1f41df83c102fe) (w 0x165c2cc800e87cb 0x118e25386a8882b 0x3a1a1ecc07507b1 0x13741e783d90c1a)) (q (w 0xf6628c8415077e 0x6b223ac0cb1129 0xefc1e0817f07b2 0x5fe1f2834d00fa) (w 0x330c376834f1159 0x3b1a0d6c71f0aa6 0x5fc2a6434d8e6a 0x13741df83c1035a))))) (q (q (q (q (w 0x158c03ec07d0026 0x29fc1f9881282ff 0x26c429f8966835b 0x184c1f343bf92a2) (w 0xb4c135825c8783 0x12e44f543d986a6 0x34d4169833287cb 0x1bac2a28d1a8933)) (q (w 0x13c61bd8972893f 0x11e40bf842b07cd 0x4bc2aa407d80fa 0x27620bfc4dd001e) (w 0xe6a23cc9d30e72 0x97c4ed453184ee 0x174e49488f91176 0x23d445b825f13a9))) (q (q (w 0x37e42e98b41124a 0xa5412745d38e4a 0x174a30fcaad06be 0x1bcc4318ab71502) (w 0x18d62b28e8c8ba7 0x355a355ce81181d 0x1bac1b046c58d36 0x1ce60058ca08dff)) (q (w 0x30523a6c42d0b69 0x346c31a480d9536 0x1532409c131125a 0x16a40dc5570862) (w 0x153c2a681290886 0x3884274485d89ba 0x233657c8724915b 0x243247bc4df10ad)))) (q (q (q (w 0xe7400648fb85c2 0xf34038490d873e 0x28567108b2693d7 0xd7a53bc2bb0e49) (w 0x282c2a886eb0c66 0x29f60c48a0494f7 0x107420f845f0965 0x2be60b4810494ff)) (q (w 0x2c1e1b882c10685 0x2eca57cc16f15f1 0x221c1a187250462 0x202c53f47d58faa) (w 0x49c2a74a7f8e92 0x134406388ac9623 0x2d6c32187d4915b 0x219454d8ab706e2))) (q (q (w 0x2dfe072803696cf 0xf225d9c83f1111 0x35da5dbc0770b32 0xd044064bcb8182) (w 0x379c2a64341910a 0x20f454d8b310aae 0x2ffe0a78190901b 0x348c4c8417382e6)) (q (w 0x1bcc4328ac71daa 0x2cd2607c5d3168a 0x210c3b1875f1aba 0x1a4405e86611082) (w 0x1cfc4318a8114b6 0x288c551802510de 0x17746a9846710d6 0x6ec37988651586)))))) (q (q (q (q (q (w 0x22ec4e7896f12b2 0x1c1c607892911f2 0x965e786af0ba6 0x174e5618a9b1121) (w 0x5342458c5d1add 0x1c0451e846504c2 0x20bc5c087110ea6 0x221441e8a9b110e)) (q (w 0x12346b7448b8e46 0x1a3c1b582369083 0x20044208a3d0c5a 0x5343af804b0f5e) (w 0x1c0413081b308ca 0x20f438887531662 0x22dc4928ac31536 0x1ccc48f41b38c92))) (q (q (w 0x21940d989d50ace 0x29845e7852d0de2 0x960128b4512ae 0x9431085171361) (w 0x6ce1358b46804b 0x1d4e1e78b6f00f9 0x11fa035c2a700d5 0x159c59e4843888e)) (q (w 0xcc01885f09123 0x19746c08dd6947b 0x1c3a59aca9b1586 0x219454d837f010e) (w 0x284459ec86f0e7e 0x14344d5859113da 0x246c4358a23147a 0x16e44318a81155e)))) (q (q (q (w 0x17bc561887115be 0x219459a88631502 0x111c2b2847e968f 0x90c02d4b6f8cca) (w 0x20403f83ae981f 0x30be23485d8982b 0x76e0ed869316e5 0x1bc43108b47136d)) (q (w 0x220e2e78882968f 0x2d1e4d78b4712a1 0x28443d982af1acd 0x1c9434989ed0ec6) (w 0x944488b4696e7 0xd640948c0e804b 0x2d1e69a82d306b6 0x1c7a012c02514c1))) (q (q (w 0x2c6514c35963a 0x35dc6f18aee987f 0x2bbe593868b1796 0x16a5e5c5170c41) (w 0x2f2c0124c49915a 0x10ae21588ac804b 0x14a456ce211975 0x1ce2104c8710412)) (q (w 0x26d25e5c39f073a 0xfdc2f54025804a 0x145c0124c5d8d22 0x1efc12f40258c42) (w 0x328617088128c43 0x27de2e882df13ed 0x113434c8ea50c79 0x328e1cf839d0e72))))) (q (q (q (q (w 0x27dc42b85cf1c9d 0x4bc68d8a149977 0x32ec34c869b0e72 0xb642688ca31942) (w 0x1c8c5b684789947 0x1a2449788c30916 0x9f2245c9d313b2 0xe9a391c243038e)) (q (w 0x2fd401b80391512 0x24b41af824b052a 0x16c31a81290d16 0xb4c5a38d350e46) (w 0xe1415a872296db 0x87c1118d488e47 0x12f45b7421f96da 0x87e03e821f0447))) (q (q (w 0x3aba5b6cb8912cd 0x26da2a1c6e70a86 0x325b6c55716da 0x144a5b7c5d10d8a) (w 0x320c0d7867b03a6 0x217c2e881c105be 0x90c5068b6d125a 0x296431d45138b06)) (q (w 0x1b9c378885f0496 0x18d4345892d1416 0x160c012821f0a26 0x144e5d38c82843f) (w 0x16a10fc21f135d 0x5fa506c2d31bf6 0x173c2278da90d8a 0x2834223863e8d8b)))) (q (q (q (w 0x204c6f9800a96db 0x2cf4652481385c2 0x27cc597865d0de6 0x1f6442d8b2b1713) (w 0x1c8c5b7807b104a 0x24b4505812f04a2 0x14b42b18a911ce2 0x87c26885830d8a)) (q (w 0x111c687421f804a 0x320e0ac85b496df 0x32ee094863514f6 0x1c342ab836314f5) (w 0x2a6c4db86430e16 0x22b409486f110ca 0x160c10f86671172 0x26dc552898a843f))) (q (q (w 0x2cae2ab8b2b043e 0x370410d83a1053d 0x389c11e863b18aa 0x39c4050812d0016) (w 0x71c15a84df0a9e 0x3154289885e98ab 0x218c54085830d16 0x90413e45138de2)) (q (w 0xe5442f81c18382 0x9062c1868b056a 0x88414f831f0741 0x8f41ca827d042e) (w 0x4b405481331c4e 0x137c2a78e711bb6 0xad402a85830482 0x2cac10f80250a26))))))) (q (q (q (q (q (q (w 0x3b2474585788153 0x1642b18a910d16 0x160c054812d89a2 0x1a6c74e40a9843e) (w 0x1f6403d875e8267 0x67c11c8e9d0f5e 0xd1c1a2867b050e 0xdac02987250cba)) (q (w 0x153c6e181131ac2 0x189426b8ecd1ce2 0x2a0443287b11536 0x4e431a868b10c6) (w 0x14ac061832e833f 0x217c16a81c30c2e 0x1f4111805b033e 0x30e2c186350d16))) (q (q (w 0x30c0cfc4df1621 0x88c31a805b1316 0x38ea061c07d0b06 0x3211ec0150b9e) (w 0x4ce2e88da90266 0x2a410f80c30049 0x58c55787628187 0x2cd42f781331672)) (q (w 0x24544c88815195e 0x2a6c4b188a511c2 0x58e4318a8110ca 0x17444b382c116cd) (w 0x67c09c816310be 0x160c111863500b6 0x2a4061823d00fa 0x35da061c6f1043e)))) (q (q (q (w 0x28542a684470d4e 0x26da0b1c4d11c42 0x1f42c181630186 0x2f4c29540a98152) (w 0x18d42da818f029e 0x33646bb40c38b06 0x388450a854d02a2 0x9430b80c309a2)) (q (w 0x199c36686cb0b06 0x26c2054c0a91172 0x2d144ed40c38c92 0x2d0c4d8414f93aa) (w 0x2a40b1c6f1135e 0x2dcc0b78022833f 0x273c4a08b35155e 0x219449488f91176))) (q (q (w 0x21b455e88631502 0x18b2011c86f0e7e 0x8c3248b311036 0x9f405780c50462) (w 0x8141c281c706a6 0x20f454d84d10b06 0x87e02c825110ca 0x24a4128852d1711)) (q (w 0x219454d896f1176 0x23d42ae89a0847b 0x30e4344868d124a 0x13442c18649101a) (w 0x8f2120ca9b1586 0x90435782b5043e 0x14c011421f90ca 0x8146bb80af018a))))) (q (q (q (q (w 0x2e2211ec8651536 0x22ec49488651536 0x388411e896f195e 0x1abc2968241043e) (w 0x8a10fc8651536 0x146c2b18d77015e 0x21941208023840a 0x1abc011423d84a2)) (q (w 0x219454d89931962 0x87c43286170482 0x219456187530c2e 0x87e357823c8047) (w 0x87c33b84730a99 0x8c321870b0aae 0x21945618a9b0ea6 0x13445e785830c2e))) (q (q (w 0x71c16982fa8047 0x8c378421f870a 0x53c0cf80a9004a 0x70442b40238152) (w 0x1c8a054c24311f6 0x8c4da419f8cce 0x8f60cf88ac8383 0x8f4096c6670259)) (q (w 0x8f601285830382 0x153473684471891 0x185c11e8e210d16 0x7042688583004a) (w 0x74c2858338847b 0x1da427784111382 0xafc12f8a5d0f96 0x1b14054898504ee)))) (q (q (q (w 0x22b433382b51946 0x240446185830c2e 0x2a64b989e1125e 0x3942096c5830259) (w 0x49c42b81330c86 0x44c223805b0246 0x388450a868b0a9a 0x2a44cb82c1025a)) (q (w 0x704268823d12e6 0x274c2dc8583004a 0x1c92054c02313c2 0x1a241208123910a) (w 0x2a44da89d913a6 0x9430b802313c2 0x199403e82228047 0x4b60118a608153))) (q (q (w 0xad46e24133936a 0x31c45c805b15de 0x2120e0c5631aee 0x289c4c282d91796) (w 0x2b5c66784fb019e 0x1c9c443881116d6 0x16e41f8892f1186 0x158c2688e710046)) (q (w 0x4cc28289c107e6 0x185c09689a713a6 0x3ac45c24085804a 0x19ec65881c112e6) (w 0x2a6c3a98c811142 0x221441787bf16d6 0x2144cb8727110e 0x14b405485051382)))))) (q (q (q (q (q (w 0x16e449788c30266 0x269c01189e113a6 0x2160128617025a 0x2782099c2db1265) (w 0x8c042812d0916 0x1ccc1d140238a5a 0x26341608968810b 0x7061b283aa825b)) (q (w 0x270211ec8910045 0x134404242418b2a 0x8c2b389b1010b 0x26ba13bcb45047a) (w 0x8c2b38277010a 0x9de4da808596d2 0x221c5b588a10481 0x28aa120c5831802))) (q (q (w 0x35dc59b8cbd0a16 0x140a197c56d164e 0x5441978a2b1bb6 0x336403686cb1aee) (w 0x185c593854d0746 0x134411e8085004a 0x90401182770ada 0x274c4d389d90d12)) (q (w 0x185c11e8bcf010a 0x395c6bb4023804a 0x1c5c3678bc902a6 0x962b6874300d2) (w 0x2162a687f90aa1 0xd6a11ec2c10ea9 0x320c3674241852a 0xb7c1af42778d9a)))) (q (q (q (w 0x6940d18b6c865f 0x19945b743398396 0x26fc17789c2868f 0x26cc17789b6872b) (w 0x277a1f8c0230747 0xfc44d7448b9576 0xfc6011861b0a2e 0x6ba289c5d1035d)) (q (w 0x2d144eb455d8496 0x2a2c53b461793a2 0x20fc44487248d4f 0x33f23a1cd510e47) (w 0x12ec42147539c12 0x33f458e87130977 0x10bc03e871f0ace 0x18cc0d747f98ace))) (q (q (w 0x54408085510ba2 0xbec180821b017e 0x1a2c02b8c350722 0xb5c16a8100817f) (w 0x39ac2c1868b017e 0x40205fc057186a 0x160c345854f024e 0x70c5268c590e4e)) (q (w 0x30d432180bf0362 0x2b0c2b387f900ae 0x1bc44318a8110ca 0x8c30e861b07e2) (w 0x186c28b80230d4e 0x159c1f841018046 0x8c292861a824f 0x176c0d880be8437))))) (q (q (q (q (w 0x190c3928887105e 0x15c02a8c350856 0x186c30e85670ff2 0x277434185b907e2) (w 0x2fe08089d30046 0x23da215c56d1369 0x168c239854d1152 0x18740e381c300b6)) (q (w 0xfc438f8bed0e36 0x1ffc3cc46338046 0x1fac24281bf1ade 0x2d9431486b708be) (w 0x1cfc2ec85db08f2 0x20bc5b5883d10aa 0x221c44288891116 0x1a0c2dc89851682))) (q (q (w 0x11e64ec864513a6 0x8c30e86331d81 0xbfc76b88b08c67 0x18a428b81b10862) (w 0x2214417883d0bb6 0x18cc1c48725110e 0x274c34185b90c36 0xfc421589d90c8a)) (q (w 0x2fc23c832505a2 0xb8c08089dd0436 0x8c30e852d040a 0xd9416087d4817f) (w 0x86e217871e8203 0x322a17fc5b90e8d 0x1c9c1a286e70b06 0x1eac4ca81010582)))) (q (q (q (w 0x1d92080c3630976 0x2a046a8882d0862 0x10ae4328863107a 0x11e62b887ab0e31) (w 0x25c225dc24311f5 0x2a0438f8abb0202 0x21944318ab70f62 0x2fc03e81270de2)) (q (w 0x406011861b07e2 0x404093c517135d 0x28d2080c0230c36 0x290c56a88250462) (w 0x1b9c37584dd09be 0x21ac215883d1446 0x1d1c37881b110ca 0x10ae4b8896f0c8a))) (q (q (w 0x40601181010d4d 0x259a2b8c48519bd 0x145c4d946338a2e 0x6f422f85708d17) (w 0x375c67286b715b6 0x21545118adf149a 0x1a0c432886b1586 0x104c34586f10ae3)) (q (w 0x190c21781390c66 0x186c1f880bf0202 0x16e421546338046 0xfe41628b948857) (w 0x1e6c3f78a0f03c6 0x121425883b5100e 0x2b6c56a81b50506 0x375c35c86b7147a))))))))) (q (q (q (q (q (q (q (q (w 0x1040218047149a 0x2b0c42a8a2313fe 0x219443588630ae2 0x81430b86f10b72) (w 0x18cc15d842b0c86 0x187420981010ace 0x8c30d83f1017e 0x8c093861a8083)) (q (w 0xbcc38d40418082 0x26d2021c42f0ae6 0x8c30d85170082 0x11cc75d8d768047) (w 0x1c5c1c48b1d08f6 0x1062b684d10e36 0xd8205fc4dd1105 0x1a2080c63b0dd2))) (q (q (w 0xf415741278ace 0x2b644cd428395f2 0x25421f8c9af1356 0xc1c3aa43f9911a) (w 0x27cc4b343078be2 0x11c623885548857 0xfcc66d8a2516a1 0x15c23e8084890b)) (q (w 0x15ce2238e5e8ae3 0x185e005800d1a65 0x1c2c387836b1bb9 0x187622688b48c37) (w 0x21e2319c3651451 0x370c2a6468b889a 0x71c76046a78c6a 0x1f562dc896c8ecb)))) (q (q (q (w 0x1eb23f7c465185d 0xeac1d6828102ca 0x16a3d6c13d0503 0xe3c3b247f982a6) (w 0x26f450f8940900f 0x209625084529037 0xb1c1b5876f1ac1 0x25e424289508edf)) (q (w 0x1a244d844859336 0x266c41b88a08d13 0x26ac41fcbcf0d12 0x215e3248af69087) (w 0x8c309850f1085 0x26c434488569087 0x26ba441c9b71316 0x210e01185191086))) (q (q (w 0x1bb45a785cf1631 0xca447382d11da6 0x22a60d080389123 0x137c26e8c3317c2) (w 0x224619488910a4e 0x12164d585b90909 0x210c309850f1122 0x210e4c580230c2a)) (q (w 0x25444b386211119 0x22ac310c91b11d2 0x210c4c58615111b 0x26dc01185190046) (w 0x14644d780230a32 0xbbc4d948438046 0xc02421c9b71086 0x2252456c27104e6))))) (q (q (q (q (w 0xdc52948f79632 0x125423684c0922b 0x24ce0068e9e924b 0x210e01185191085) (w 0x19e250ac5190045 0x1a0c4ef4a2588fa 0xa060da8280944f 0x26ba439c8730821)) (q (w 0xab456548439086 0x210e50a88429457 0x1cbc72c851f123d 0xd5e32283568a3f) (w 0x15c20aac2ad02a9 0x2c7423984771d8e 0x1cc42b387570e2e 0x285642180230ae3))) (q (q (w 0x130251ac5b9189d 0x15442da844d0e9a 0xe4c33a815302b2 0x1c5c13b827b17ba) (w 0x285439885670eae 0x16d233ac0231086 0x5641e48551092a 0x20942aa474d82a6)) (q (w 0x2ae055801309be 0x32a242c4851315 0x22c2421c0a102a2 0x137c26e8be11152) (w 0x334c12f48a985a2 0x28563b4825e9163 0x297612c8cef0689 0x2a6c3d88c81154a)))) (q (q (q (w 0xb1c50f87c91586 0x266c4d585b906d6 0x22ac48d893912f2 0x19d46d34a91935e) (w 0x2a462968a908ceb 0x2a44194832d1119 0x262c291850f0a4e 0xe8c4d746758cea)) (q (w 0x287a33ac675111b 0xca43824a91858e 0x19d633a89b69597 0x154219ac3350e09) (w 0x1e9a56ac5b517fe 0x30244d547a78992 0x16d425c83c895b7 0x2f74367815902a6))) (q (q (w 0x1cbc2b387570e2e 0x1cbc09386750a3e 0x1d341c941278cea 0x1d5c38b827b17ba) (w 0x19d41e4c5670ae2 0x24e454889788e9b 0x31c43524adf9356 0x1cc43a64aef8e4a)) (q (w 0x1134260474d8cea 0x5642a885b50a46 0x1c5c5ee842f02a6 0x1cc42b385710eae) (w 0x49e33a81270e9a 0x237a2b8c27b18dd 0xd3c5da45018a02 0x19d622d8d6e869f)))))) (q (q (q (q (q (w 0x2102225c0790895 0x174450c445b88b6 0x21060fd8a368e9b 0x38423c0c5cd0f01) (w 0xb7c74448df802a 0x28de26e8eca9433 0xf62588c18117e9 0x3c30b43d980b2)) (q (w 0x2c9e1698d188c2f 0x387a026c24b0099 0x92c6924b2b80b2 0x17d66ec85f49687) (w 0x31aa5a8c00f170d 0xb4c30f4b6585b6 0x2d9e3748ba88c3f 0x21a213bc57104ed))) (q (q (w 0xfdc64d48699872 0x2da602a8cba87ef 0x170a5b6c0811875 0x4c440945c38062) (w 0x20e0418d169027 0x192a243cc39090d 0x30e46fa464b8d1a 0x37406d81e096e7)) (q (w 0x22f448f40dd8616 0x1320f0c7331cb2 0xb845b3404d85be 0x9de365827696cf) (w 0xd02365c4d71151 0x49c4da43418c8e 0x2e1630a86d49153 0x1cbc5c3c6150669)))) (q (q (q (w 0x186630c8d649713 0x2ddc17481b504cd 0x2e56006885e84cf 0x20a25d4c0890bb1) (w 0x2ed6005800f001a 0x2e56005800f1729 0x29725e9cc251331 0x11a44428a9b0f62)) (q (w 0xd947688de50e4e 0xb0448d88ab136e 0x2e161598b8494bb 0x1cd430984bf1619) (w 0x160c2968a5c961b 0x13241334a5d9152 0x1f2c3b48a1f098e 0x35c444389790f7e))) (q (q (w 0x1a2454389510e5a 0xb044d588ab11d2 0x4e41b186430cc6 0xb8c38b827b0726) (w 0x99e39885670e36 0x14a6294861915bd 0x254429488a11335 0x1f2c5b5873f15ea)) (q (w 0x1a0c39688871116 0x1cc413389ab1366 0x99e454858314ba 0x262a30ccb7b13e5) (w 0xc22133c9af04ce 0x313413345c38b86 0x1e1c1b38cb684cf 0x16fc6a687411672))))) (q (q (q (q (w 0x2c3444884848f0f 0x1cd434d8643170a 0x26dc44183a31bca 0x16642cb8b950b06) (w 0x14a44cd43a3824e 0x221c1f989510f96 0x1a0c4858baf0e52 0x1c5c4d987530c86)) (q (w 0xe8c28f85670e62 0x259c09385831356 0x261a093c98b135e 0x92c03743a39d86) (w 0x20fc4d74485889e 0x173c56445299356 0x1d4e15f8a148e53 0xb6418e8dd30645))) (q (q (w 0x20fe1fa83d6863b 0x1c5a441c44f02fd 0xb643f0447988f2 0xafc2e187528fc3) (w 0x22a668d824e8b87 0x332c39480391229 0x19e45128a329217 0x1a6c1248e5c922b)) (q (w 0xd7c1a38d34942b 0x397434c800d025e 0xb4c2e8824b142a 0x26c41ab8950868f) (w 0xb2c3a04a259366 0x29760d983589467 0xf9a021c04308f1 0x3a45854a8788f6)))) (q (q (q (w 0x245613d89149593 0x2d4257ac27b0735 0x1eaa585c39d073e 0x252a586c71f08fe) (w 0x25844c089830a7e 0xb641ce8dd48a7f 0x15546f0854e96a3 0x2f8616f8cc4975f)) (q (w 0x25ba5fac2b30459 0xa4415b4bff8c92 0xd7a604c6dd0da6 0x7bc11642418482) (w 0xa041a141ef8566 0xa065e187710d4a 0x309601d80370a05 0x22ec47c89291409))) (q (q (w 0x281634489ae91f3 0x30be4b68def12e9 0x22543768b611c5d 0x3b7c293819096c3) (w 0x1eac23b8a310b6a 0x159c3ab8479071a 0x15c1cd44798e62 0x12140d38bb71196)) (q (w 0x18d442e817700de 0x346c650835b01ce 0xb641cf831d06c2 0x220a073c12f00ea) (w 0x1ba0bbc07500ee 0x5dc0978ca109ce 0xe6e1d1897e863b 0x22321d1cb4306bd))))))) (q (q (q (q (q (q (w 0xdc0fa488388f2 0x243442f403789ce 0x35741d64037806e 0x206444b886083eb) (w 0x282a40cc8491052 0xbbc4a148298c6a 0xe544dd4861927e 0x1ca42a48036872b)) (q (w 0x165c16c8bbf1996 0x206201bc8830b32 0x137c2808a37121a 0x1cc4021450189ba) (w 0x17446d68ed88087 0x10c5858037072e 0xb6444185970e52 0xd2c5608a24806f))) (q (q (w 0x16642cb85010aa6 0x149c3d5847305b2 0x220c398871b0e2e 0x223201bc88d006e) (w 0x149c33e43978086 0x220c2c18397006e 0xdc2b3888c806f 0xe5e3238aa8806f)) (q (w 0x49a280cbd31321 0x1bbc01b812784ce 0x8ec42e8070806f 0x305a133c92d048a) (w 0x5cc0c8854f02b2 0xa3c36d41598b6a 0x2edc23986d28c8f 0x60c2d685b1069a)))) (q (q (q (w 0x328418e80f50d5a 0x1cd430a83351ae2 0x1d4a394c12f00ee 0x246c47489670b72) (w 0x25e44db89af1156 0x16a42a788198986 0x220e09787350dba 0x1b9c3758485035d)) (q (w 0x1a9c4968edf1622 0xad410e82190c6a 0x35c469187051106 0x5dc01b87350c2a) (w 0x1a9a10cc0370e52 0x348c10c86671032 0x86601b87351ae2 0x87625e85a9176d))) (q (q (w 0x1b4c36d82750c69 0x864356821d0b6a 0x1dc097872902ea 0x86601b86150e6a) (w 0x2bd4114820306b1 0xad4618826f04f2 0x12e40ac85690c6a 0x348c10c83a7172a)) (q (w 0x185419a803f1ae2 0x1cd45ea80370e6a 0x4a42984203806e 0x356c1b083590452) (w 0x86603a8079052e 0x8642d48a2f06b9 0x1cd45c286dd052e 0x153a298c2b30c2a))))) (q (q (q (q (w 0x28b2353c2670dfe 0x14c435386350ae2 0x26dc51d89668a63 0x153421889b10dff) (w 0x1a6c10c85a90dd6 0xfc5c286dd0cf6 0xacc39a8615066a 0x26c434486fe8e53)) (q (w 0x1bac2a68431135e 0x1b6c2d4826706b2 0x8a413c86348d13 0x2bd43448d5b0d82) (w 0x4a40b987291172 0xcd401f8d230a62 0x1d403c87350c2a 0x14c601b82030566))) (q (q (w 0x18d433b88191415 0x2e14609822904f2 0x348c2988d931cb6 0x185419a803f1ae2) (w 0x80c15980750e6a 0x18d442e4531806e 0x71c65080710d13 0x8b41178e5b03d2)) (q (w 0x1d415985310662 0xcd401f8d710406 0x7a601b87350c2a 0xb7c101c279039d) (w 0x1b746ad82190452 0x348c39a85a10db6 0xacc2cc85970c2a 0x14c62d086da8433)))) (q (q (q (w 0xacc01f82191b26 0x7a42cb8599172a 0x1cd46b88615066a 0xa6c36d4219806e) (w 0x864198822d0b42 0x165c2cc8b950566 0x185419a803f03d2 0x1ab20f4c0370e6a)) (q (w 0x373210cc077063a 0xd62116cc3f0816 0xcd615b826904e6 0x245c205c37b12cd) (w 0x19ec2508ad50aae 0x39c5ca84b91c7e 0x7a429389b70e6a 0x1c12360c0371a46))) (q (q (w 0x1cd429386c1066e 0xcca360c1e9006e 0x2d1c33b8d2d04f2 0xb4c60986d51a6a) (w 0x18d406583d88dff 0x30c434c81591a5a 0x1bfc10c8b950972 0x7a46918ca1066a)) (q (w 0x1cd43608aff05a6 0x29ec33b43d9806e 0xd7c6f6826f0c6a 0xb4c71f84bd1a6a) (w 0x18d469a84ba8dff 0xf8c588806f0446 0x1bfc3568177068e 0xf641d38077025e)))))) (q (q (q (q (q (w 0x348c39a86c11596 0x2e52111c1e9006e 0x302a1ecc5970b32 0x56436c81ff0ae2) (w 0x2e5407984b90646 0xb6429380e7066a 0x1b066918ca10e6a 0xd3436c8473176d)) (q (w 0x3d40c185b10b5a 0x1cd4097831d0a4e 0xdc1ec86c11942 0x2da445c434d83d2) (w 0x3420683e48b63 0x1b06610851d002a 0x56237fc37b122d 0x16c429441598a4e))) (q (q (w 0x206639a86d90e53 0x12e45ca485d87b2 0x9a41ae485d90ba 0x4bc1a682b704e6) (w 0x2bb4294434d83d2 0xadc13a827304d2 0xdc0f4834d10ba 0xc8c0d581fe869b)) (q (w 0xb642938bbf01e6 0x8b434c85288357 0x56431a849f0356 0xd3433d86c70432) (w 0xf6411187351942 0x10320d5c03703d2 0x15141f28bbf078e 0x6441af8d450a8e)))) (q (q (q (w 0x34b43608af50323 0x1cd429382d90b62 0x7fe25c8d2301ce 0x9cc02a82690321) (w 0x12e40ff86d9056e 0xb6429380e7172a 0x18ea0c8cd230e6a 0x2edc2a784850dce)) (q (w 0x7fe097892d1dbe 0xe9c25e86cd0b52 0xf6411181910356 0x14a2116c1e9006e) (w 0x9a41af86e90c76 0x206431a827504e6 0x4bc0ba822d1a8a 0xf641118191074e))) (q (q (w 0x6460d5803703d2 0x69c13e8363122d 0x1c0c18f8b4f0342 0x159431a80ab01e6) (w 0x128434c8ad50aae 0x149c07389b7172a 0x1b1c33d873505b2 0x88c0c886bf0d92)) (q (w 0xdc69181e907b2 0x2f84409806e8157 0x18d429380cd0a86 0x1ab46a281770ad2) (w 0x2ac1d3807702ea 0x6ac0c886c70d7e 0x2ae01b83d90446 0x30cc5df81a516c1))))) (q (q (q (q (w 0x149c44883290d96 0x12ec03740cd85a6 0x1b6436283a7056e 0x2a42d88d35168e) (w 0x147476f40e7868e 0xd8436c83870c6a 0xb4c19a8aad1a36 0x71423a4191825e)) (q (w 0x149c38187510932 0x35142b285690c6a 0x1cd403b819102ea 0x9e424c419185a6) (w 0x15942b486350343 0x328419a81590db2 0x1cd40738191074e 0x1d4419940e785a6))) (q (q (w 0x15a431a81b30486 0xb4c09781ff06be 0x225c42441919a6a 0x38cc5da8dcd168e) (w 0xe9c005800f001a 0x12f425c86cd0322 0x3341ec822301ce 0x39e01b81e90156)) (q (w 0x34d403784bb0c69 0xd1c05480bf1a8a 0x86420786ad02ea 0x1afc03e86c700ee) (w 0x34d452e84988323 0x32840ac85650ad2 0x39c3638191074e 0x88c05582d3019a)))) (q (q (q (w 0x7a401b873507b2 0x1b540948af48157 0xa4c146835906c2 0xe7465080f30646) (w 0x348c39a82d90a4e 0x18d40ac40cd80ea 0x1cd436d828f0562 0x2fc03840e780ea)) (q (w 0x302c100419193ee 0xac436a829f15ea 0x99c353812900b6 0x33469187350b52) (w 0x2862066c0e7097a 0x199c03881d10ba2 0x69603a8079017e 0x6942b484df1415))) (q (q (w 0x1b5429488b90cce 0xf9c066828f0532 0xdc39a80e7097a 0x2ac03c840f03d2) (w 0xd6416c8200819b 0x1b6414f85711816 0x56431a823b0562 0x14a2073c0750e6a)) (q (w 0x328407384290322 0x1e420781e9006e 0x3342073c0cd0156 0x16a449641598e52) (w 0x1d474e80bf00e2 0x1b342948079081e 0x33407381590852 0x2fe05580370e6a)))))))) (q (q (q (q (q (q (w 0xf9c0948dc70321 0x27aa066c6651172 0x23ec37486eb05be 0x2bd4239847b06b2) (w 0xac40668d2d0cee 0x39e36d86d30516 0xf0408081310321 0x14a412480a9019a)) (q (w 0x348c39a80e70203 0x2ac03c840f006e 0x1c9a073c0bf0b42 0x1cd42984159980e) (w 0x2a41f381a48323 0x1c341b188fb0a52 0x371403c840f0c86 0x64439388851536))) (q (q (w 0xa3c14c8295136e 0x348c05f858301ce 0x2fe05581e9006e 0x2fc073c69b0a51) (w 0x14a205fc0ab006e 0x1b6c369828b019a 0x33603c840f0e6a 0x4a409881b30665)) (q (w 0x6961698aad06b2 0x69469a84bd0199 0x33603c840f0202 0x283447d80550341) (w 0x40660986d51a6a 0x173c69a88fb00e1 0x2a650a83470152 0xd2c2b884730aa1)))) (q (q (q (w 0x149c0b941a19a6a 0x40405485288357 0x1cd40668295051e 0xdc05580bf03d2) (w 0x49c01b80ab01ce 0xb8457340378dde 0x23ec16f80708153 0xd5c4ed40ab8482)) (q (w 0xe9a05fc9df12be 0xda066cd930c8e 0x21844a340378a46 0xde287803681cf) (w 0x40602c85651415 0x2e1a093c32d16a1 0xe430041c58e6a 0x129430041d18812))) (q (q (w 0x12742fd41e98bfa 0x29040e841ff8942 0x17ea0e8c60f0812 0x2ec2100c6011ab6) (w 0x8663028ea1034e 0x7dc0d38bb11c45 0x19fc4d841f78bfa 0x8b61fe88de8447)) (q (w 0x99e4fb86a30019 0x18042fd829b0d51 0x256415688728537 0x309214fc96f13ae) (w 0x27c219ac00f001a 0xf0c01d43478806 0x15342a7812f0402 0xe401d86008697))))) (q (q (q (q (w 0xd7626f8c02869b 0x1d0a1c3c7230c51 0xa7c4c043c18cfe 0xf1e76e853e853f) (w 0x17f21f2c29d0d51 0x10361008acd1472 0x10a626e84df0699 0x1e02238c4710ea1)) (q (w 0x291223ac4a1093a 0x19fc1c344858d42 0x1134242449f8b76 0x4c4238892c890b) (w 0x5dc601806e88e3 0x129601b842902ef 0x113c00786a31169 0x12942068ca1069a))) (q (q (w 0x11e401b84290202 0x232422788b4894b 0x185c50b80168a53 0x24446e8800f187e) (w 0x14a6294867b0d46 0x12ec0058571000d 0x366c0bb8529125a 0x183c23c81011052)) (q (w 0x692080c037094a 0xab44888bfb06c6 0x205c5c98653142e 0x5de26e84df00de) (w 0x205c33d86530221 0x137c464801710b6 0x1294307810109ba 0xda080c479006e)))) (q (q (q (w 0x404088c2df1cfa 0x99e18e8266834b 0x99c206812f0745 0x1c9218ec24b05be) (w 0x7444db83a39b22 0x194c4c144a5806e 0x1c346ef82e7057e 0x221c44287bf1536)) (q (w 0x6bc4db81b10e4a 0xafc51544bb83da 0x261c4af897515c2 0x12ec1d1852993be) (w 0x2dbc69a44bb806e 0xc7433d84bb0342 0xe7c097835f06c6 0x92c16f81a5081a))) (q (q (w 0xdc23c810104ce 0x6841c28338834b 0x19ec2fc84a5035e 0x4bc1af83631686) (w 0x92c16f80150022 0x183c23c8267121a 0x69474784d70c1a 0x3a820d0c0370202)) (q (w 0x10240d0800d0d46 0x6943068e8f09ae 0xdc0808011002a 0x9f41a786ec8203) (w 0xa340f88671039a 0x68611d80751b36 0x26da0d2c917136d 0x10a46cd81a50816)))))) (q (q (q (q (q (w 0xdc2fe867b0aae 0x5fc2aa81a108f2 0xec1a583c30c6a 0xdc214829b08e2) (w 0x28920d0c10108f2 0x73608081a58c1e 0xdc08081a50341 0xf1a11dc1110343)) (q (w 0x21ec3e5829f0822 0x14a41d1870d192a 0x9f6291840884cf 0x68400a81010536) (w 0x73411d803709ae 0x199c31d4101806e 0x135c13e41a18486 0x31d40d088290d12))) (q (q (w 0x25820e6c6070d2e 0xb644db86ff1692 0x19ec0e986ed057a 0x11e46cd85fb0c02) (w 0x734238834b0aae 0xdc08086070852 0xac42d48b168477 0x8ea13ec7350c0e)) (q (w 0xd2c13e817f0786 0x10a4238834d0d12 0xdc0808607039a 0x16d42b28d3482ff) (w 0xd7c1b08175066e 0x1024300877d034e 0x148c293821d03a2 0x4bc5d784d70e0a)))) (q (q (q (w 0x5416f8b21001a 0x1cd40e6817f0022 0x40601b81010c0e 0x1a2c74986350a99) (w 0x5d6242844d0d42 0x100c1e6852307cd 0x15542b2813100e6 0x40474981ff0a9a)) (q (w 0x2d9c376417f806e 0x5fc338807d068e 0x404749817508f2 0x446088807d806e) (w 0x99a0bfc2231365 0x34d20e6c3631d06 0x148c1f181cd154e 0xd8460585450ce2))) (q (q (w 0x7b40fc81a7074e 0x11e40f481ff03a6 0x4040ba807900ee 0x1f416f8015006e) (w 0x5d4512407d8222 0xdc080807d0c1e 0x16d40d5855080fb 0x1b6c36982750c6a)) (q (w 0x1cd434e84b903fe 0xdc080807d0c0e 0xc442d5870480fb 0x128424e81a50c06) (w 0x32844968555074e 0x1dc03c80730262 0x17242e685cb0dce 0x30fa080c03700fa))))) (q (q (q (q (w 0x2034307885114e2 0x216c354888f1c46 0x341c038806f002e 0x172c373810108e2) (w 0x172423c8e830b9a 0x1f82080c03700fa 0x38fc1d383110626 0x1cc34e84b91942)) (q (w 0x1cd4303807700f2 0x19ec40681228223 0x341c01c885b0c06 0x1b9c08884710812) (w 0x11e42e485cd0b96 0x181c291850f0e0a 0xdc03e81010e6a 0x15240fc8b4c8073))) (q (q (w 0x1e403b86eb1d26 0x1bb45df81a880fb 0x129c2fd860f00fa 0xdc03c8c790946) (w 0x2a6c215407d8072 0x160c4db8727110a 0x40601c8e831b36 0x44614982970bf9)) (q (w 0x5d6148828d0bf9 0x166420a800b0699 0x2a4227803a834b 0x40435182490c82) (w 0x1664100840d034a 0x40601b807d0072 0x2fa0d2c8a906c1 0x3a0c4f941a982b2)))) (q (q (w 0x252205fc0bf16f6 0x2fc4b8896f06ae 0x4043078d9b0b06 0x285a05fc039006e) (w 0x30fc00b867b0c2e 0x2c4888dcb1ba2 0x2aa0d5c599082a 0x19042a5844f122a)) (w 0x6ac00386a30492 0x366c03e8039017e 0x3a3c01b81010c1e 0xab806e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048942596),(2,9445872513348911407301),(3,1062978720179380399),(4,7932955736791659724959),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,169328347734036),(17,136355080093915),(18,1153060609002791125),(19,8892389116999288537254),(20,169328347815956),(21,106663500726279),(26,9335070431924901658807),(27,136904634491092),(28,1121518367704514747),(29,109414427410578),(31,13423018121),(32,1153060607526346933),(33,1139547610694770875),(37,15089778950057228369924),(38,71637525696214962529476771),(39,1387141674270367764),(40,117658147291287),(41,25502392365),(45,13691617436),(50,948299853193820261145548816388),(51,14942214005766452543494),(52,1153060609002922204),(53,175930249420841),(54,126457461932231),(55,106663500832914),(56,106664373272722),(57,113812473921682),(61,106663500726277),(62,9187496482633894453435),(65,114852565035841494197010436),(66,67103500542403732950991004),(67,175928102060061),(68,11807055738833701036141),(69,837759151493054619),(78,129660319644891343849947155),(82,106663500800151),(84,986392784549527699),(85,623997044287557758522406617275),(90,1243008891927830546),(91,1243022086335799314),(94,21475729453),(97,128657088553069),(100,810737553594581141),(101,954848893111279762),(102,77380144830929270763602078),(110,6287802019077125185721775689957380),(111,10256632915856673923090),(112,421968579764885571587068058550408122073094),(113,1252047979033092119),(115,1135039062928982040),(117,968380583385489559),(120,100065961246871),(121,963857191877664914),(122,963870386017198226),(123,10920981438528873594905),(132,8117526774614708134039),(136,1044962122311000235),(139,15121510078609214046209153087049875460),(145,3407982),(147,1121499123834806441),(150,963872586918969395),(153,855785096552456355),(167,1135035764393869433),(170,62129588387881),(172,68726725263420),(177,128658297225337),(181,178125917454405),(184,15348114425285586403350),(185,10805797016),(186,1044962122311016623),(187,2776740899799307310030559037358516721737932910),(191,131957100544111),(197,1297054836638056472),(200,9187564047075007783088),(201,117112149319766),(207,8892389092256921264297),(208,8892402629447102455981),(210,70729171052474814881349786),(212,76171182126811697621221436),(213,343044507381975753394256623579452455321762),(214,33249408106556520653201430),(217,11476992165),(220,162730741145638),(223,10773132750418941878306),(224,175925820301360),(226,136905372278937),(228,138554169589859),(229,94569275629730),(231,98967590576290),(234,170427993628707),(235,831994842449396930543895257113),(237,196819493969961),(240,16980517045),(241,10846928735012546469922),(242,10847144907794660253730),(243,10847144912193109418018),(244,1044962122311262374),(247,72846340749794557503545480),(250,210028196233247),(251,39549238965625904945682279631582281891),(254,819750800968704162),(255,1044962122311262411),(256,8560329705973794521246),(257,130304208838818),(260,68726389317673),(263,1540287703517159497),(268,2654103137087312339701208929777900621367894162),(269,1139539913106489500),(271,842274297536159913),(278,70126220838741285646262440),(281,1914088669464338473),(286,1860040527677186101),(287,208915598516284),(288,846779546229661850),(291,1058459173606678686),(298,777516413555760094553181634597),(300,14020939695025690132525),(302,7527127368819182813354),(303,15495828001007576596484),(315,9335137999114995482813),(320,435613608104880419597218779493331330367506),(321,50516343191843109119649738976372449305),(341,175930249977901),(343,11216124826914795126824),(347,97318457409704),(348,72544109294885952004866184),(349,131957100691567),(375,8389533799),(377,1139541013624758459),(383,66527702081572),(387,1022646675111050293410137563159),(390,11437373169107428753427),(407,846779545692692634),(409,616558219569349973360910762130),(410,67103316034432797427089554),(416,948299853193923863182257569851),(422,8560329705972988919954),(423,103915862605979),(425,918837140468826260),(427,7584178217),(430,124259512311955),(438,1387141124380270633),(441,933444572722413705096765423620),(451,495455339820105802),(458,1135039062929490006),(459,563012083009699888),(461,1135039062929227830),(464,12819316918),(479,8634031088584394416238),(480,7584178250),(484,77380587629362529189978298),(485,115462345613490),(491,1459208065542299714),(492,122610245075118),(495,138552223965370),(496,112163609419970),(498,1080995317913600191),(504,13208904702352307060846),(507,56630687973455),(508,1387225244737429557),(509,12027736550504854511682),(516,963883583378350274),(518,8560329705973794463902),(519,1035945575865450695),(520,170427993727014),(523,2547822),(529,116560313516069),(531,74962256325246109491724454),(532,8560329705974667042978),(535,139104127639708),(543,9187325324955051434148),(549,932356736383549611),(557,1486240109874995269),(561,1080995317913739438),(565,128452353245149422426865732),(570,1040445327000658083),(579,881445951957044213214049804316),(581,1720513612227772519),(584,227054990278735),(587,963885232645791938),(588,616558220159672806966648078482),(591,62129655603274),(600,1513254010252525640),(601,1513271052884099148),(608,1080978823360118984),(613,14647124667723489001476),(625,70126220951341722899071142),(627,1058450378587398298),(632,1116991672023973949),(634,64079857656643871470452887),(638,3023205),(640,1135039062929260602),(649,8670771448846790983843),(654,130305752391836),(655,1139547611097424053),(672,1711496513744511068),(686,71032730672951778725888163),(696,15906611389),(697,8781708649257825427661),(698,14832804012),(700,8117526774615245340820),(706,1540287703517159503),(737,6287856493274704545324279932174340),(738,1878059874593038386),(745,15385413319322950934635),(751,18791727109),(758,13208350698567593484326),(759,25636429871),(762,71939609662749818309951646),(763,72544183293560018309496978),(767,75262569062031781549850772),(780,68726725263413),(781,1711499812279394396),(782,623994324130717185557332091084),(783,70729097265500169176367258),(784,7822230227553142398980),(787,90069069184355891866329122),(792,66528037658660),(793,544967994062028820),(795,1058450378654703779),(805,59152897424827229599024308766847844356),(806,195720250826797),(825,71939757254703061325463722),(826,1486237360290619461),(830,4868357730335917248893802712858718),(850,172627285418010),(853,71335294344894647226482863),(871,139104396091548),(872,130307833176236),(882,237501088940082),(896,208915598762044),(904,195721459228708),(912,1139543212715376828),(917,60480052510758),(924,1117005968963780728),(925,13135216819544397938756),(926,210563725279268),(927,3547457),(928,14647012050793696116740),(930,14794631044877875544068),(931,66527702040612),(932,15089787958356128956422),(933,68727597793333),(934,8892402629444485013660),(935,117269973957713831009583108),(937,309514631529439382345565126660),(938,227055728476210),(939,140754468692156),(940,188180185373013794954013704196),(941,14610163604140780027908),(942,14794640053176776130566),(943,14942204997467551956996),(944,126034501605920164077453380),(945,14351918195407746891782),(946,846777347407716521),(947,14610172612439680614406),(948,231453774987314),(949,3514711),(950,235235811468354868127023104006),(951,563009331009085466),(952,1441321209106415661),(953,2367765),(954,3252501),(956,1414184712846925866),(958,1044962120432017571),(960,1071983718196240547),(961,3186971),(962,3219739),(963,28683073642020578131875751797128059012075118182404),(965,3383643),(968,193132549993065123368197554182),(970,3219749),(971,3252517),(973,3186983),(975,3252519),(978,3449129),(979,14351958748145626693636),(980,3186987),(981,139101912670395),(982,53171269989661964575387041703240310802),(984,3416379),(987,1400667318371532822),(990,68727060521001),(991,3449141),(994,131952670105653),(995,1153058409375244457),(997,3449143),(1000,3547447),(1001,3416411),(1002,126455917600820),(1003,229254751731762),(1004,106663500726289),(1009,3219787),(1010,2711877),(1011,68726724927529),(1012,3252549),(1013,21475205157),(1015,195719647174733),(1016,10773344423999743262757),(1017,3252551),(1020,112162871017627),(1021,3187019),(1022,3219805),(1023,3318091),(1025,94569275646117),(1026,981891382267494490),(1027,1139511323186798761),(1032,3449175),(1034,873800593164091450),(1037,93700385060214147364872242),(1038,88521290481813),(1040,3187039),(1042,1076488967493869762),(1043,208915598811195),(1044,8670969634171383144620),(1046,210014305083486),(1047,3449189),(1048,3481957),(1049,1414199006430928922),(1051,2941038),(1052,3121463),(1053,563010433741979690),(1054,3416427),(1055,97926791809919101174341701),(1056,8523364145387386757278),(1057,116558635663509),(1059,3187055),(1060,1053948976305422442),(1061,945820043848148875719020249094),(1063,3137905),(1066,3481969),(1067,68726859587643),(1068,175925887361063),(1069,1135013769598091388),(1071,116561252991122),(1075,75264192600692998406480008),(1076,107605171330660042675683368),(1080,1603350193733214249),(1083,207266331369532),(1084,1071985919098699949),(1088,1724940787072729168),(1094,138554573111508),(1095,873787397950546031),(1097,8892402627248079167657),(1098,6789217068525479542932),(1100,66801195160903945496641682),(1101,1387141674136035363),(1103,102266259726501),(1104,13208364209366475923529),(1105,68726724984880),(1107,139104396083413),(1110,815249400968618132),(1112,309503145664219350953172713476),(1114,76171182144862937689981130),(1116,132507057873052),(1118,16980353196),(1120,139103053717676),(1122,210014103625815),(1124,8781690634857503539346),(1126,68726859595868),(1127,124259109609619),(1129,8043600154838470156311),(1131,1135043461647220856),(1133,1071984270166769859),(1137,129206912049330),(1139,129206710608035),(1141,72846562340430665466871964),(1143,131957099831405),(1145,195720318378052),(1147,58639691468378040452792471),(1148,579387977797812130688010534940),(1151,131945355190313),(1153,614073272288864169763793993876),(1155,196819762864166),(1156,11216124833512066236456),(1157,616565172294936446616351424674),(1158,927846539149631651),(1160,927840490963058740),(1161,175929175679008),(1164,96722551828111107021045792),(1166,878300893853974677),(1167,1153060609002799285),(1168,1396163716932083737),(1169,981897980142665818),(1170,131955422748872),(1171,195720317820963),(1173,64079857656643871671869592),(1176,1878060422268362788),(1177,8855365003568129228912),(1265,8523301092793580413097),(1266,1071986469458452675),(1267,66527030820914),(1268,1711499815500619836),(1270,14462598659850004201478),(1271,1582191371073917402547305542893572),(1273,208915598770229),(1274,208915598811189),(1275,1071985916682657955),(1276,3375225),(1277,8338932739496235008195),(1278,195724143591522),(1279,3383607),(1280,3088695),(1281,544992183452057641),(1282,128658297225327),(1283,1477228511432826888),(1284,1603340847549096009),(1287,14351864145614343290884),(1288,14499483139698522718212),(1289,14499438098204019703812),(1293,113261375971486),(1294,129208120131762),(1295,1396163716932059161),(1296,1540278906819698713),(1297,3481959),(1298,131957100544168),(1299,1135039055815106663),(1300,544968543817842708),(1304,140754468577483),(1305,119988322814695694584037380),(1306,463915845555757097),(1309,563010433742094389),(1310,196819494387719),(1311,1085496718316355754),(1313,1630365194897940522),(1314,1071985917487964323),(1315,7748821399743472656005537447591940),(1316,1724911646323154969),(1317,1769969080590188548),(1318,195720318345252),(1319,3383655),(1320,1387177408666705956),(1321,1121496924677259414),(1322,2531449),(1323,27716886635),(1324,3088623),(1325,991342),(1327,3088478),(1328,991326),(1329,8523413693780588830886),(1330,62129789829200),(1331,3137879),(1332,23019241566),(1333,66528037658692),(1334,4464440851153048338457),(1335,169336870682629),(1336,1657386792662171689),(1337,13909205359683929710617),(1338,195719982514212),(1339,210022828949734),(1340,13208364209366475857993),(1342,12961514535936590303655315639092953092),(1343,54500619650197871383622213826284421126),(1344,3383679),(1345,76171477274750966666559556),(1346,8121098343),(1347,130306356609221),(1348,824258248953872534),(1349,3137657),(1350,1062978719843958959),(1351,12617996332616565317657),(1352,1396163717200535577),(1353,1153060608599883932),(1354,2547833),(1355,3129567),(1356,25636249679),(1357,3416445),(1358,68727597662267),(1359,68727597662268),(1360,138552692678715),(1361,3481897),(1362,208915598639163),(1364,508966138702184496),(1365,1603350194404778020),(1366,855787295844245658),(1367,3129423),(1368,122608365781166),(1369,2629753),(1370,8781713157805590405283),(1371,3449209),(1372,8892402627248079315142),(1373,25636511847),(1374,3514649),(1375,4464440851152175808532),(1377,3416421),(1378,8121073758),(1379,3416373),(1380,64986552030362042941857945),(1381,1153058409375260853),(1382,113262516822174),(1383,1040432131384615062),(1384,8892389116449197318345),(1385,8781695141208057634985),(1387,196819494158374),(1388,1612349146651091017),(1389,963886878690828311),(1390,1612350795918532681),(1391,11437945212580626890811),(1392,1135006073419169829),(1393,210013633888335),(1394,66527366266918),(1396,68727597834332),(1397,23892639749),(1399,60477099384858),(1400,3383639),(1401,1724930340168548422),(1403,68726859595835),(1404,1261060124546637832),(1405,828762948695810071),(1406,1071985919501590726),(1407,1153058409375244441),(1408,1071984270165958695),(1409,128651249950725),(1410,115463853794978558131003447),(1411,1414199006430928938),(1412,3481929),(1414,76473265944734366996922555),(1415,77380144857964063808151721),(1417,71939646596776409353797790),(1418,10330505466592283009044),(1419,77380144830941916288123055),(1420,106663500767381),(1421,16710811720),(1422,139101912670389),(1423,9445872496305608679618),(1424,1085495069048692899),(1425,70126220762173494508462216),(1426,9445872493556225515707),(1427,71637488735172821102379162),(1428,6936804533563976655011),(1429,9445872475962764271764),(1430,68727597793372),(1431,208915598639157),(1432,208915598762076),(1433,12618036868861838114889),(1434,229256563843149),(1435,1139540462862295221),(1436,14315015698961427202052),(1437,169328750534692),(1438,25301065757),(1439,170427993726998),(1440,25636462695),(1442,8121049191),(1443,8670956115124821647541),(1445,1261037034668236822),(1447,69520023853916902279889046),(1448,842274297670394025),(1449,139102986403949),(1450,3088727),(1451,544964695325745172),(1452,139104396083420),(1453,1711436585125765173),(1454,1603340297793282121),(1455,3615985224646304251954),(1457,64079857665652720126951576),(1458,70428267776658012068192419),(1461,3449191),(1462,1765621063938744326),(1464,2292105426830165765949484571869188),(1465,275402814367539348174450523781080335697339824468000774),(1466,4868350288791890759773566451089544),(1467,1387141674270367780),(1468,1387141674136125481),(1469,3121246),(1470,68725785722933),(1471,873798943896707223),(1472,563010433742258268),(1473,7859128224800700661913),(1476,1139547611097014425),(1477,1711436585461702748),(1478,124258908299445),(1479,9445818463005818880111),(1480,33249260510085932840009801),(1481,120410684645538),(1482,116562058395806),(1483,8120918103),(1484,423371354013081625),(1485,981902380739748003),(1486,3468379744108645072921),(1487,4058707082415333564489),(1488,4169428083102863474761),(1489,1603343596931948585),(1490,89463499352823209046384676),(1491,3129583),(1492,881510031371803281407064424516),(1493,10920801276951391404057),(1494,8781695141208057520291),(1495,70730351788228314702299290),(1497,3137899),(1498,927851486079336520),(1500,1657393389933281360),(1501,7859159753297432559763),(1502,878304192523108507),(1503,124258908332215),(1504,1657386792527724585),(1505,1387141674538803236),(1506,1582161660512826952449269436645382),(1507,9445872513348911407290),(1508,1139543212782231701),(1509,9150512907099087233144),(1510,128657827389637),(1511,15705358435),(1512,102266796671027),(1515,170428262178854),(1516,1053944575775555645),(1517,64080853794336300875415704),(1518,112712626946228),(1519,851279295821291666),(1520,129206710657187),(1521,571995401465830571959456817302),(1522,596758434119163686108693807280),(1523,25636298783),(1524,8523323606392395554974),(1525,927837191354384408),(1526,131957302050973),(1527,1040435979809480854),(1528,1414163272303042586),(1529,8523251547150365376681),(1530,72846340749790159054356616),(1531,119860995219539),(1532,131955623436397),(1533,563012083210747952),(1534,124259512541362),(1535,1053941277240696884),(1536,210013902397534),(1538,68727597793340),(1540,77380144848956864553386152),(1542,12617996332614753345561),(1543,1058458075168858268),(1544,563012083009699932),(1545,9445818464106941358256),(1546,2621457),(1548,188022595969094),(1549,1387159816480661533),(1550,1071985919434211494),(1551,1396176911071592495),(1553,1878069767647297565),(1555,117661971996755),(1556,1004406083547447455),(1557,119860995285079),(1558,1896048432028991524),(1559,1135039062929211444),(1562,1139540462862434485),(1563,824258248618221716),(1564,23891640325),(1566,1071983718196175011),(1567,927837192025522216),(1568,10920801280799883427865),(1569,1053942376752324662),(1570,927841590474686518),(1571,596757225156504625426975752354),(1573,1153060608667197621),(1574,15436775523),(1576,53882177380402),(1577,1878054926186668085),(1579,66524413337641),(1581,3137857),(1582,1612345298024849487),(1583,15121652085187000624538223610226065412),(1584,1612347497383387177),(1585,732949363068065809792615391240),(1586,1387137825644060713),(1587,7932955736791659724953),(1588,508958438899228713),(1590,2515296122368746694291070814126084),(1593,25636511851),(1594,1085496718383702214),(1595,1603340845535633449),(1597,544968544220520489),(1598,1441203012076175389),(1599,10920801280799883444249),(1600,1603350193397932105),(1602,128657222557782),(1603,227063311908914),(1604,8781695141208057569449),(1606,136355146301539),(1607,1117021365884354671),(1608,1085494518957334697),(1609,102266125508775),(1610,1080992565509873716),(1611,1080990366486618164),(1612,128654940856372),(1614,16020111946444539477262344),(1615,563012083076472873),(1618,28110846062271158846357508),(1619,2580789),(1620,14499546182396724600850),(1621,1270064574820999191),(1622,131956832108655),(1623,208915598319661),(1624,208915598368813),(1625,777511577262185825677240156188),(1626,170428262178838),(1627,777511577262185825678112555031),(1628,117661368910023),(1630,98966449619093),(1631,162731278016519),(1632,8781690634857772146863),(1633,990912328639266975),(1635,129206710624419),(1636,37783396483962196598063108),(1638,1053954476615459010),(1639,1540282755446284355),(1642,990909030104334357),(1643,66498779337643690846019736),(1644,13624737989),(1646,68623484603344482165669647568469016580),(1648,188022327492615),(1649,25636511791),(1652,62129588387908),(1653,1067457028019355804),(1654,16712073328),(1656,508954592152248393),(1657,175929444237359),(1658,121510330073178),(1659,139104395952316),(1660,8892389116999288766630),(1661,210013633863759),(1662,1153060608600146101),(1663,8539203950212026318532644777803780),(1664,1387141674135920659),(1665,9187518980837935972488),(1666,1540278906216013846),(1667,127008827916394),(1668,8560329705973257380003),(1669,229253677752355),(1670,231452701007907),(1671,1062978718233223331),(1672,1387163115082653732),(1673,13135468948544085729316),(1674,1896074820777844772),(1678,170980635459634),(1679,209464213651524),(1680,1153060609002799291),(1681,16980517051),(1683,2089303612203088261587729672962052),(1684,1544791303614152742),(1685,31133455808773400576704534),(1686,138554371817629),(1687,7859159753297432559769),(1688,8781708641010212880551),(1690,112162871140533),(1691,75264229494198190269325506),(1692,616566079173800140566827647142),(1693,25636331607),(1694,27716706391),(1695,1135035764393869423),(1696,986394981894971547),(1697,230905831325756),(1699,130305551278274),(1700,918837140670292132),(1701,1333127614860410916),(1702,1751954682080706564),(1704,1630365194897940554),(1705,544994935116832809),(1706,954870333856481429),(1708,1720545485649231919),(1709,131405465313438),(1710,25635856415),(1711,169328347856941),(1712,208915598770235),(1713,111232612894837719207133231),(1715,21475229725),(1716,210014304919631),(1718,1711436585126027341),(1720,1153058409979240617),(1721,106663500783762),(1722,486442639785631785),(1724,1139531116543770772),(1725,837769594638147638),(1726,1396146124410314777),(1727,7018411948854286449054533474811925),(1729,1720545485649231903),(1730,14352066847730554765318),(1731,115455736574465212638429190),(1732,13135468926553383272468),(1733,1720559783125852236),(1734,579413671530262612657850040474),(1735,175930249486384),(1737,131404458803358),(1738,14647174186978827886626),(1739,13208364209366475989071),(1740,8670825501388973662362),(1741,124258908332213),(1742,8523224525002509721750),(1743,8781695141206178521257),(1744,130307363242181),(1746,1139513522209980564),(1749,124808261599429),(1750,990912328102273171),(1751,188022595969046),(1752,21476286524),(1753,195717969240100),(1754,3468379744108913549337),(1755,11363757328497979400217),(1756,25636331551),(1757,118210520432786),(1758,986405430476963988),(1759,7896044216645155479575),(1764,93097470983300251241381912),(1766,1035941175671111782),(1767,574474002033287802400930152614),(1768,1135020367473262716),(1772,113261375897751),(1774,1080966173539803194),(1778,68726725263419),(1780,8781695141208057634991),(1781,97318457401512),(1784,68726725263452),(1787,1477242805352472646),(1790,963877533245440151),(1791,64685132308770366667554967),(1792,7896107292886314451095),(1793,9187550532427431878822),(1794,56826302738952798155849876),(1795,119860459299015),(1797,860289794953273506),(1798,995395035397914781),(1799,71335294344902343740719266),(1801,9298239979326845288572),(1802,9335124487216131555484),(1803,1040456319767822376),(1804,1067454278904684692),(1805,1135028614817333413),(1806,8744603467186022228116),(1809,8781695141206715383966),(1810,1085494517682479270),(1813,33249260510084283572568137),(1814,92370051023005),(1815,4300326452619072284963998948040850),(1816,127008827957394),(1817,963883581633183830),(1818,103914654646424),(1819,8523364145386782736542),(1820,1040435979809628329),(1822,1541591888941272553707278082113540),(1823,77380144857964063808143528),(1824,1085498917339250839),(1825,1076489519061254295),(1826,1441314611499704328),(1827,210022426263764),(1828,8781690634858913095846),(1829,8892371083904719020190),(1830,175930249486368),(1833,68727597834293),(1834,544758000333977082968624504882),(1840,28110846084789156983209988),(1842,963883583378350277),(1843,1139540462862434491),(1844,13135162773048992120900),(1850,13893099706),(1854,127007687327907),(1855,1080980471285186728),(1857,138554573144173),(1861,102265185853589),(1866,68310876637340193592213667),(1867,1720513611825987708),(1869,113262516879511),(1872,589329282504779927391449628818),(1873,1116992771199557683),(1875,15385025962469889556503),(1882,6678523090535762395284),(1883,122608030015637),(1886,127007687352483),(1888,846777347407683748),(1895,102266662002749),(1896,68725785722939),(1898,11364230276286700634171),(1904,63472726080060526395751056403349946372),(1907,195724143591492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ac0bb890b074d 0x1bc00b860f0cf6 0x10a42fb88c910b6 0x1f401c80371726) (w 0x2ac26f84dd0dd6 0x18342048c3c817f 0x9141b0840d053a 0x1aa469c4101801a)) (q (w 0x6041b084e7034e 0x152405f810100ea 0x2ac37584dd09ae 0x2ae03e8039006e) (w 0x1eac1a784430aa5 0x17dc39885670eae 0x10c01b835d0dda 0x2fe05580390b32))) (q (q (w 0x2fc26e80430bed 0x10e01b80ab06ba 0x1aa40fb8d370431 0x40403a818109ce) (w 0xb7c73e8bfd0a92 0x1f41ae8043002a 0x17ea021c039006e 0x64203ec4a3094e)) (q (w 0x1f4007869f02ea 0x44405440ab8c0e 0x1034055834d0016 0xe42cc860700fa) (w 0x32055c0370086 0x1f40558b210b32 0xe401b80430c0e 0x2ae590800c8087)))) (q (q (q (w 0x1d403782e10349 0xa5c0548070817f 0xa4c054410188c6 0x404711860300e2) (w 0x2b341f286028203 0x165c29184090202 0x17342e580390b2a 0x40601b80430b92)) (q (w 0x341c70b8155002d 0x36b20aac5cd0b96 0x159c3d581779462 0x3a0c0d441918e62) (w 0x17242c183630322 0x90401c80370086 0x160c0aa81310016 0x40430780430dd2))) (q (q (w 0x40601c8597006e 0x2e520aac7cb167d 0x165c2e685cb00e2 0x64601b80390086) (w 0x2c054828b162d 0x1cd42cb80cd0322 0xe408086070b42 0x7ec30140a9806e)) (q (w 0x148c1ec84090d3e 0x172c01c85950b2e 0xdc08086070086 0x60405f40a98152) (w 0x17342e480a9025e 0xdc01c80430b96 0x2fe35186408153 0x2252066c5a30e09))))) (q (q (q (q (w 0xf0c10041019c5e 0x1cc41e4419183fe 0xcb46e78bf28353 0x1a8c64441ab83e6) (w 0x145ef84e8839b 0x13442b680410e36 0x10676a8990800b 0x18f466c8da10c81)) (q (w 0x7cc15c41d199b2 0xe14135835e83ef 0x278210cc2d306a6 0x264a10ec9d90c92) (w 0x354c4af42238e02 0x2c9438d423b92ea 0x99e5f68cea848b 0xad411782790dad))) (q (q (w 0xd4428e871e84eb 0xad40e3822e84fb 0xa2e3718344845f 0x3ad2148c7a70fad) (w 0x18441134297913e 0xa6e31689bc844f 0x19d214fc3fd0799 0x2eba0b5c16b0fca)) (q (w 0x3872158c49d0786 0x182401142b98ae2 0xac615885548623 0x99e38d82670e2d) (w 0x37218ec6111b3d 0xbc5e243378dc6 0x24445448c3e8673 0xd2e1b38a10868f)))) (q (q (q (w 0x2dc450883670755 0x1fac3a3434d982a 0x93e135824e869f 0x7f2135c5cd1129) (w 0x2c19a41a7834e 0xd463d886a4866b 0x25e456d87b715bd 0x10221aec9ab1316)) (q (w 0x383419943618786 0xf1e30787c68747 0xf263eb8b010611 0x2122041c0831781) (w 0xf66007800b001a 0x5960b2813b0f21 0xd1e6ec8a1b068d 0xc2a1f1c00f1265))) (q (q (w 0x19fc6a8416782ce 0xf9e3e5825e87cb 0x3524063827900b5 0x2c72205c2d305fa) (w 0x1c6438b840d8af6 0x132c65244158e62 0xb941c187d70eb6 0x16ec59887010fde)) (q (w 0x1c440da864d1536 0xa8c53e44299586 0x114a215c3ab075a 0x183c0d5446383fe) (w 0x183c38244718b92 0x12162b88c4a88f3 0x1f5a24ec37b1161 0xe2c45e44a58b8e)))))) (q (q (q (q (q (w 0x1cc425cc7190e2e 0x1c6c33588bc8977 0x14c632a874e8a53 0x5563938155110d) (w 0x39f229fc69d1c7d 0xe6402184e189c2 0x44696833304f6 0x2e72021c5cd05aa)) (q (w 0x24e44c582c717ee 0x16d42c189791356 0x147c367857d031a 0x2bfc36180431a46) (w 0x1cd428c8acb0a1e 0x57438e40438c0e 0x30220c6c2f70196 0xc041c78b1d097a))) (q (q (w 0x234c4dc418d831a 0x273432489c685ef 0xb5428784e08a3f 0x60a270c5190022) (w 0x32e42180cb02ae 0x55e5eb8dbf061d 0x60a2a1cc43130d 0x15162cc85510b5a)) (q (w 0x105e2a1841702ad 0x1ec45f882231331 0x55c3e482239536 0x261c57b89768a8f) (w 0x151408984170a8e 0xc041b183df08c6 0x166401c83a10196 0x74c021818d09c2)))) (q (q (q (w 0x180433d869d1ab6 0xb542e680f50bf6 0x2b2c2878aff0022 0x1cd438285190f8e) (w 0x48a01cc60718ea 0x74c301867b0446 0x180a021c9790a8e 0x55c0e980cb974e)) (q (w 0x1b943b487d1110e 0x215c4d840f5858e 0x26aa091c67b136e 0x16845d7818d97ee) (w 0x7f403c828d162e 0x16dc07a81230c06 0x10c0898c470dce 0x31d4565897915fe))) (q (q (w 0x143c39a87c70a32 0x10e28c898b0c0e 0x14640218aa11315 0x972021c1e10072) (w 0xa3414c82931826 0x1c9207ac60303fa 0x26b4091cdaf14ce 0x88e4bc89ab15b6)) (q (w 0x10c05480f50cf6 0x2bfc01c8c470dd2 0x14643e38acb0a1e 0x14fa01cc6070e6a) (w 0x10e204849700f2 0x200c14682790da9 0x17ec30185cd03fa 0xd640bc8d9281eb))))) (q (q (q (q (w 0x1534111425d86be 0x209436e85a10b52 0x16445682790dce 0x146457f81cb188e) (w 0x1c1417c82f118ea 0x10c01c80f50cf6 0x2b2c3e3850f0a46 0x342207ac6070e6a)) (q (w 0x10c01c80f50b9a 0x1cd429187c70a1e 0x35ec4c340398c0e 0x1f2c2dd881a8087) (w 0x3d63708725110e 0x3d607a85bb1301 0xf1438282f10dd9 0x1f1c00a85cb188e))) (q (q (w 0xe430387351596 0xaf468e8156851b 0x34b413d84990666 0x5d460986d50cee) (w 0x19ec2fe81d303fa 0xa3400989790446 0xe400a85cb031a 0x143c56587c70a32)) (q (w 0x88e39a860715fe 0x1b54696849906b9 0x17f40fe81751826 0x63411180f50cf6) (w 0x311c1f4801315fe 0x1f1c01c80150b96 0x1cd45658519051a 0x1c0207ac6070a1e)))) (q (q (q (w 0xdac4d88adf1072 0x3d4054898b136e 0x1464565850f15fe 0x190207ac6070e6a) (w 0x1a5c2fe81fd0222 0x172c62383c301ea 0x2b2c3e38039002a 0xe60f086070e6a)) (q (w 0x40207acc0d143d 0xd2a04fc895013e 0x194c64f410186d2 0x7f668a8d4282eb) (w 0x38520aac58302a9 0x18e2111c0550486 0xafc24e428d963e 0xbc62bb80688533))) (q (q (w 0x2e82199c5191729 0x1f0a1a5c4c50b0e 0x34c0588d01013a 0x27616084c50236) (w 0x162406b835102e1 0x363a0b8c119030e 0x14a21a8c72518b6 0x1bc439c435d85e6)) (q (w 0x341c75044178666 0x9e305802688c7 0x1ce224cc88f002d 0x32a24ec33314b6) (w 0x2c01d8a1b0c16 0x218c540800d001e 0x172475040cb882e 0x3c006800b0076))))))) (q (q (q (q (q (q (w 0x1b541b18db089c3 0x1ccc2b380230e3a 0xcd4373828c8047 0x34ec3938e330b06) (w 0xf6433180231246 0xccc0658dcd1682 0x21bc39f88631502 0x2e9c399800f082e)) (q (w 0x8e20b88631502 0x3732146ca59082d 0x31cc1ec8c1d1576 0x2a0401d8a1b051a) (w 0x8c00b841710c6 0x5e006800b001e 0x2d041f180cb1b99 0x105c4318a8118e6))) (q (q (w 0xc9412f89108047 0xac6ec8a1b0642 0x3400587d900f6 0x374420b8ab7001e) (w 0x36ec719428d802e 0x14a6006800f0016 0xb2c1648d2709f1 0x27fc50f80d90dc6)) (q (w 0x15c475453f95e2 0x20144148b470dce 0xf640cf85291a76 0x1c9c2c1867b0046) (w 0x244424e88631502 0xac00b8dd104be 0x3400587d900f6 0x8e20b8ab7001e)))) (q (q (q (w 0xd143b6853f02c9 0xdac5238d83075a 0x31140118815058e 0x1f6403d802b051a) (w 0x2a6c007800d0016 0x1cfc4ff88650f62 0x2a04557872710de 0x3734349841710c6)) (q (w 0x5c6e8849d0196 0x8c1a383a68047 0x5c6e8825f040a 0x1ec3ec8417156e) (w 0x3c006800b0056 0x3c005849d0932 0xd7425c4017801a 0x1a4424785f28047))) (q (q (w 0x14345da40cb95c6 0x38cc4f68a1307da 0x17c4279816f0d26 0xb2c39380cb0e4a) (w 0x75418783090dc2 0x1f6403d802b03ba 0x288c006800f0016 0x218c4ff8a8110d6)) (q (w 0x1ce400b8c3f0df6 0x145c5da41658666 0x217c2828e3307e6 0x1bec4358a230be2) (w 0x1ce4007800b001a 0x29fa146c6e10666 0x145c5da8347807a 0x1d7404c877b01be))))) (q (q (q (q (w 0x1414719859109f2 0x21ac58487d90056 0x1c9c5428aaf15e2 0x2c00681650d26) (w 0xa342f486e3001e 0x1bec4318a810e4a 0xccc39c8017187e 0x34007800b10be)) (q (w 0x17942c68a7e8133 0x2fac3eb8923007a 0x144426184d7176a 0x1f6401583350a1a) (w 0x1bec4358b0910ca 0xccc39c8017187e 0x160c007800b001a 0x35cc5f540df8d26))) (q (q (w 0x16444358b09068e 0x2a1404c80df1c66 0x2c01587d90e4e 0x1a4c557800f001a) (w 0x1bec4318a810e4a 0xccc39c8017187e 0x2ed428b885e82cb 0x340078165051b)) (q (w 0xfcc14641658016 0x26406f8e3302ca 0x2a143938725155e 0x1ce437d88631502) (w 0x3c005800d0666 0x1ccc012885e8133 0x17d47198d3b100a 0x19fc1f187270b06)))) (q (q (q (w 0x2a041ec87250cf6 0x2646e6841710c6 0x37e005800d001e 0x37c04c84e11b99) (w 0x105c4318a81174e 0x2ed42dd8c8081bf 0x36141f18b390c12 0x1f6403d802b18e6)) (q (w 0x1cfc03588651586 0x5c61f8b3d10de 0x38cc2c8803b0c06 0x160c392867b0bea) (w 0x3c04c8dcd0e4e 0x2a040058a1b001a 0x37c6e886f110c6 0x19ec23183330e72))) (q (q (w 0x1bc44318a810e4a 0x34007800b0076 0x2646e683330e72 0x138c1e286008017) (w 0x5740d185fe801b 0x9bc460805b0746 0x1c6c23e82d31132 0x17fa007c3890e32)) (q (w 0x2caa00bc05502ba 0x2a4c02d8b270142 0x11f41698011002e 0x5e1c487190e36) (w 0x3c015c56d0151 0x1cc41c4871b002e 0x1c6c2be8a92801f 0x25641968980802f)))))) (q (q (q (q (q (w 0x1ee462897a8077 0x2662c38af31a75 0x28669d8a671b5d 0x27fc39384ef1969) (w 0x172467c40df9502 0xa362308bc082cb 0x197459a86950e16 0x27b43a48a11109a)) (q (w 0x1a7400543339536 0x182c0b243358d3e 0x12f4369435d83e6 0x11b431c43a38cca) (w 0x1a5c2e486650dae 0xf662c38b7a878b 0x1bc03980710015 0x271c31889c880df))) (q (q (w 0x1ce262809880e3 0x1ba04cc67f13b9 0x2a1f1c4df09ba 0x2f6a20bc6a10d46) (w 0x1f410044638dd6 0x80613c81ca80fb 0x231213cc24b065d 0x5e41d3432f8d06)) (q (w 0xd6a0bcc35f06b2 0xaec53443a79b1a 0x22f467e8c2b09ee 0x2d8c52981c7019e) (w 0xdc0c686150662 0xfc20e3c4eb0c1e 0x30ac396888716d6 0x2c742bd8cfd0576)))) (q (q (q (w 0xcc418f8217087e 0x1bf416880370c2a 0xaee30784eb0a32 0xaec27a8217038d) (w 0x149c37e833105a2 0x30ac33e41c78a32 0x146401b852709d6 0x33f42068016842f)) (q (w 0x185437e81c7042e 0xe746cc41c78c1e 0x136c26c806e842f 0xfc6169835e8577) (w 0xf4e50983d31421 0x792206c0d90141 0x2a21fc5b90b7e 0x2da23ec6990d36))) (q (q (w 0x2de0828107011e 0x138a247c7351ae1 0x1b5a24cc0150b9a 0x7bc11384250406) (w 0x180c712800b0566 0x8aa101c1f30c16 0x125c01f8275039e 0x180c07680e50406)) (q (w 0x373c7208e310b9a 0x182c5f98d9d02fa 0xb8403740e583e6 0x89e1a589aa8407) (w 0x8ae34181e11365 0x9d616a82d700dd 0x33f400b85710829 0xb5e2bb872085ab))))) (q (q (q (q (w 0x2562170cd3b137d 0x163422d44158c92 0x8dc3d787ff00ce 0x161c6da445b891a) (w 0x9cc2d486dc891b 0x1c640af857b00b6 0x252a0afc72f0e2e 0x1b4224bc96116f2)) (q (w 0x12760af866f0cc6 0x2b7a26cc5bb1361 0x262c26c86e50fa2 0x247c287851917a2) (w 0x34846b886631712 0x136e0af872f093a 0x168419a8b0f0015 0x6a42cc80370b2e))) (q (q (w 0x198c2878519031a 0x1cbc24e8d2102be 0x2b403741a989b6 0x136e69d8968815b) (w 0x262a0c8c5cb0321 0x25442dd89671aea 0x146469086431362 0x247c0d4815f0cc6)) (q (w 0xda0afc72f093a 0x57c303872f004a 0x26bc51a8966804b 0x26820d4c98b12a2) (w 0x25944c4894f146a 0x1464287818c893b 0x78424e44dd804a 0x181c30984dd0c2a)))) (q (q (q (w 0x42c190449d82be 0xfcc6948b328217 0x26ac1158e2a89bf 0x26b44d785b90352) (w 0x57c30386150a32 0x348c24e84dd004a 0xd8405f40258a1e 0x57e2e482951982)) (q (w 0x27520d4c1ed14c5 0x5dc002422b8916 0x2a438d85210f56 0xae39880058056) (w 0xae0158731178d 0x30d20bbc40511b5 0x1ba14ac05717da 0x2892245c5cb0b9a))) (q (q (w 0xdc0548267078e 0x159c39880250056 0xf1e291803e8057 0x340c5918271039d) (w 0x180a0e7c60f065a 0x2eec2454271866a 0xdec616448b8dd2 0x13760dd849d84be)) (q (w 0x2a4a270c0cf1b5d 0x1c5a271c71b0b02 0x138c1c582f31182 0x137615f84dc8717) (w 0x30da1f3c3e70821 0x1a8458940c5818a 0xb7c10144ef8016 0x7360e684ee8407)))))))) (q (q (q (q (q (q (q (w 0x1ba277ca2714b5 0x274227ac8cf11c6 0x255c49f89a101ee 0x4600880f289ef) (w 0x4d2079c013026d 0x23403740138026 0x29e053806e811b 0x1ba09ac2dd00dd)) (q (w 0x28c037413789aa 0x4c6098806e8147 0x1ba05dc0bb00dd 0x3b403740b98172) (w 0x4ae095806e81db 0x1ba092c12500dd 0xb6c09a406f8182 0x4d626981368183))) (q (q (w 0x85a09bc9e30181 0xb6c564421785b2 0x134e13a88f685bb 0x1e1a19bc4c7066d) (w 0x16e426f44d5805e 0x172c2e68b188a53 0x17640da83d28a7f 0x7921e9ca4b0bb6)) (q (w 0x6f468945458f42 0x3b822a3c65706ee 0x12bc2104571966a 0x124c14287628af7) (w 0x161406b8a7e8afb 0x13143fb880f09f2 0x121467e458187e6 0x9d4376448589c6)))) (q (q (q (w 0x11c609b84708b0b 0x28722c4c8e700dd 0x5f400845a1899e 0x7e418d8a530b63) (w 0x73a2e3c32905a2 0x149c16d82d1007e 0x6ae30781ab08e2 0x1c320e7c5191315)) (q (w 0x2a6c3eb8aab05ca 0x29e2172c5b91586 0x373c18d44718d22 0xbc639982f08bcb) (w 0x17ce57186911b2d 0x268a2fac6491281 0x19244de45f78c92 0x192432f88f88bf3))) (q (q (w 0x129616484a48bfb 0x1b5a2ffc649139d 0xa3c0f7831d084a 0x36740be800b066a) (w 0x389409b860917e6 0x296c10e41ef83e6 0x17dc28b80c2863b 0xcd45668602884b)) (q (w 0xeac15185fc8c03 0x2a04393858f167a 0x1c24437873f10c6 0x219454d854108d2) (w 0x4c469d851e8a83 0xadc139826906be 0x2b3c6c78bfe84d3 0x36bc158851e84e7))))) (q (q (q (q (w 0x128c13980cf014a 0x1a7438381f30c06 0x172c2e686e711de 0x10541348540814b) (w 0x1ba42e685cb014a 0x2bc454082a100f2 0x1bd4437873f10c6 0x9a2052c707043a)) (q (w 0x7e420185410182 0x224c0f485fb082a 0x218c5408be7014a 0x23bc34e80790dea) (w 0x318a052c707043a 0x19ec18e41e9807a 0x146406142698e0e 0x180a134c26904e7))) (q (q (w 0x30a158c60b03e6 0x172c302431d8a0a 0x100e3c080ed0632 0x29401c832d01c9) (w 0x1ba42e58be50812 0x190c30588930562 0x9a4212841311de 0x17d2052c31d0bf2)) (q (w 0x107c061803d0a36 0x39654083ef1532 0x30c28d8b150be9 0x3942fe81470296) (w 0x2af44358b0908d2 0x218c5408be710da 0xdfc54f42698de6 0x2f9c32e82690bfa)))) (q (q (q (w 0x21ac58480e51502 0x1d62072c6f310c6 0x1a3c10988bb007a 0x2cf4392806b0512) (w 0x39402f82a3075e 0x2a8c540873f17ce 0x1bcc435886310de 0x29420a8273043a)) (q (w 0x17e438384250cba 0xed421040e5863a 0x7946c5820b083e 0x28443cd8a0f1012) (w 0x17da109c0311672 0xb2c16482130a1a 0x360c2fc83af061e 0x17f45f38d5d02de))) (q (q (w 0x2c0c32e88ef0d5e 0x2c243938aaf0bc6 0x1cfc43189ff10d6 0x3942a186f910de) (w 0xedc210416f8e0e 0x164c286853d0bee 0x62c07e80d90bf2 0xebc507811d0e12)) (q (w 0xb2c164830f0756 0xa2414286e3058e 0x5bc03180611ab2 0x1f4c58489ff0e7e) (w 0x2194435886310de 0x1c9c55787250df2 0x1e0c38380e50a86 0x362c3c78b391042)))))) (q (q (q (q (q (w 0x1abc5818a111012 0x2f2030c65d11de 0x1be4030886f0e7e 0x17402f85fc80c3) (w 0x2a2c32e8aaf00c2 0x17459e86f880bb 0x174139821c80bb 0x17e2ff805d8e0e)) (q (w 0xeba030c519006d 0x1ed40c387270506 0x24a450885710bde 0x2c0c32e88ef0d5e) (w 0x2af44318a8110ca 0x28f4437873f10da 0x1bec4358a2308e2 0x1c1c139821d179e))) (q (q (w 0x34ba02ec05f00ba 0x52c58a40e5864e 0xa242f540fd8312 0x2cf402e411d8be2) (w 0x2a0432f805f1682 0x146c061405d90c6 0x874378805d0bea 0x176212870704e6)) (q (w 0x231202fc55b153d 0x5e2061ca71109e 0x38b46aa416f86c6 0x1bb444a84630146) (w 0x84e14e8e9a8147 0x1db2134c51912cd 0x2a0455e872715f2 0xf437d886310da)))) (q (q (q (w 0x1a3c346850d12ca 0x252448788d912de 0x10aa139c96912e6 0x117c4b189ed0202) (w 0x107c20e82030912 0x74c30283e9080a 0xc2460f8d7d1c8a 0x2a8c58489ff0e7e)) (q (w 0x1bec435886310de 0x243c44e88d9007a 0x2592141c2bd0cf6 0x17245fe82830a1a) (w 0x25ac52d893504e6 0x9a44b9894912c2 0x359c298427392d2 0xc444b882ad0bb2))) (q (q (w 0x180c1da8d0512ca 0x27b43b183e91426 0x124439f8be709f2 0x21bc5618a8115e2) (w 0xa24379886510c6 0x1b8437182cb03a6 0x236450f81d5061e 0x296c33d890f113a)) (q (w 0x258449a80d912e6 0x25244b58273152a 0x2f42139c26912e6 0x3646d742839a46) (w 0xc764318af10623 0xc744b4850512cd 0x24d44b082730de6 0xcca139c26912e6))))) (q (q (q (q (w 0x2cf4035830f01aa 0x296c63080cb0bde 0x288c54089ff0e7e 0x21ac431886f10aa) (w 0x227446c86f310ca 0x25840ee8935121e 0x9a44b9827312da 0xa0c501406b9292)) (q (w 0x1ac4ba8a5b192e 0x9a44b9827312da 0x29b2035c9611292 0x1b5a065cabf15f6) (w 0x2b1206ac1111bd6 0x2b4a088c6850b16 0x1a3c1a841dd8c22 0x1a5c31d42698546))) (q (q (w 0x8e398802284e7 0xa0e4e4867f138d 0x3932151c0cf0141 0x1734037431d830e) (w 0x299c51043518b96 0x14640bf43b597ce 0x105603782fc876f 0xd641cf839d0015)) (q (w 0xb442e380a28843 0x4742c040a38652 0xfcc3e08ac71446 0x35606a863a884b) (w 0x8b6168822d04e9 0x26fa22fcc2b1355 0x147e4a189831522 0x15064d98c111361)))) (q (q (q (w 0x150e0ed8693106d 0x41a2c0c0c10dd9 0x39522c5c1450292 0xb343aa45c7990e) (w 0x1c00545eb8b7e 0x17d619580508be3 0x1f5a0d5c5c90355 0x2acc1d845f78a6a)) (q (w 0x1fe040807f06e2 0x246c03f8519125d 0x23f414889be80ff 0x29440cb85d50ca6) (w 0xba400e8b390a12 0x1fc1b88ac7160e 0x20cc0a082c104b2 0x27cc59784690f62))) (q (q (w 0x27d44d940819536 0x9ca040ca9b0102 0x17dc4d642738b92 0x14644d780370b72) (w 0x8c4040805d04e6 0x2cbc3218b071066 0x1ec454d82c113e6 0x240446189ee8103)) (q (w 0xa465638a5084e7 0x1ec465285350689 0x11a42ea87d704c6 0x2a6c1b8870f16b6) (w 0xb0403f8291003e 0xdc460d870e80ff 0x1fe03f8ac71536 0x1d7a131ca730df5))))))) (q (q (q (q (q (q (w 0x1c3c385837f0cba 0x156c2ac875e8523 0x172456842918522 0x1814721831e86e3) (w 0x146448d45358b92 0x9b445e45d5925e 0x17e60e981648bef 0x30522fec05d1809)) (q (w 0x17fe378886f0e7e 0x18365c181c30269 0x17d618d85f50645 0x32092c12500b5) (w 0x31c1a9400d8dce 0x17562ff85d486a7 0x17ec30e83611169 0x10840bc45ff8b92))) (q (q (w 0x16a309c07500ee 0x90c0958121088a 0x14fc17e41218496 0x38e41928acf1b9e) (w 0x57a30ac2d103e6 0x57e73a83a5053a 0x28ca04fc09f169d 0x2d5467046178592)) (q (w 0x16e4695461d8dee 0x1314018802f0066 0x178c030462991e2 0xc40198ae48c63) (w 0x18a431886359202 0xb7619582dc8c53 0x18c6018802f061d 0x23b431a850911d1)))) (q (q (q (w 0x146447445098c52 0x18d628b88e88c53 0x23c2323c51b11d1 0x187460c84c31b7a) (w 0x2404474803311da 0xf3c05784ff0c52 0x2bc455e841d0206 0x21ac431886d1612)) (q (w 0xcc32388d10df6 0x18d4472802d005e 0x23a227fc6291202 0xd7405246478a0a) (w 0x16d4482873713e6 0x160c47885631af2 0x191c47684fb1832 0xf3c25580af030a))) (q (q (w 0x107420f8103020a 0x23d4016802f0066 0x219454d88e90a12 0x218c578886b1612) (w 0x2394379886d157a 0x29631489010c6a 0x24142c3856d11e1 0x1fc39388ed1caa)) (q (w 0x238420283bd06ca 0x1bac15e82d90182 0x294468832b1b3a 0x1bcc43288631502) (w 0x23d427f8acf11b2 0x18a448088e90a12 0x2af466a8102820b 0x2c2420e83cf10da))))) (q (q (q (q (w 0x13e4261802d10d6 0x23c44748563005e 0x1bc44318af11832 0x18d447286291202) (w 0x146c46841858066 0x100a0c2c8e9030a 0x2b3c71c82bd974e 0x29443188d91502)) (q (w 0x23b428588d10df6 0x23d44748105030a 0x29631489010a12 0x84446c81b10189) (w 0x1bcc4358aa3197e 0x18a44808031005a 0x1074472403191d2 0x158c2748517079e))) (q (q (w 0x131408188f1015e 0x18745848abd0986 0x1bec468886b10da 0xb401780330062) (w 0x240405288d511d2 0x1414476402d8c52 0x2372016c8e9005a 0x240454a802d0c62)) (q (w 0x4fc655402d8c52 0x189a017c3430692 0x1f5c5f8834904ae 0x19c04d80970f5e) (w 0x35646c1849301c2 0xb1c3928727196a 0xc62ea802d0f62 0xce30885c90399)))) (q (q (q (w 0x123204bcea3132d 0x16c418d409b898a 0x175459c40a5863e 0x6162ea8a10820b) (w 0x12a0e6c5d50eb5 0x17543af404b8baa 0x100e2ea87448423 0x19e01685d500cd)) (q (w 0x107601685d50eb9 0x107e01685d50e91 0x12362ea802d0ec5 0x12ae01685d50ecd) (w 0x13fe01685d513d9 0x1d02284c02d141d 0x175462f450b805a 0xb450945b1805a))) (q (q (w 0xe01680028c3b 0x38601685d501c1 0x292a313c5d51949 0xb43254629805a) (w 0x175403246318baa 0x18d62ea8d2680cb 0x191e01685d519fd 0x3372325c02d16d9)) (q (w 0x132a326c5d5005a 0xb45b944cb805a 0xb41b946718baa 0x175466443738baa) (w 0xb42ea8d848cfb 0x1a260168d4c8cff 0x97e2ea802d04bd 0x45e01685d5022d)))))) (q (q (q (q (q (w 0x1a2e2ea802d1095 0x1a662ea802d0ed9 0x1a6e01685d516e1 0x170e01685d50b85) (w 0x1a762ea802d0ea5 0x135234fc5d518d9 0x175419c44d58baa 0x3762ea80dc8673)) (q (w 0xcda1a6c02d0699 0x175471e43378baa 0xb42ea83468d4f 0x17540168428868f) (w 0xb42ea842a8853 0xb42ea82988857 0xb42ea83328533 0x14c62ea85308667))) (q (q (w 0x116a080c5d50201 0x127222dc02d0baa 0xf9a24ec5d5005a 0x13721f3c02d0baa) (w 0x15c226ec5d5005a 0x15f22b8c5d5005a 0xf4a2bec5d5005a 0x361a1e9c5d5005a)) (q (w 0x1092354c02d0baa 0x3982212c5d5005a 0x175413946ad8baa 0xa462ea829084e7) (w 0x412016c02d0c2d 0x2b6c05045d5891a 0x1afe28481048c2f 0x170e12f87cb0b85)))) (q (q (q (w 0x24fa360c50b0955 0x193c08245218a42 0x92c289464f8ca2 0xc7c0e9872a8a27) (w 0x1b0e38089e08ca3 0x1c2a04cc09913b1 0xe7c0d246c580ba 0x1b1e0a68626834b)) (q (w 0x34d412046c988ca 0xb640d2800a8d97 0x2661db8098834b 0x2b2366c5051385) (w 0x1262056c0c1062a 0x7e4006431583da 0x13fa006c135099e 0x1bac30644998fc6))) (q (q (w 0xa7e2e5829e8c1b 0x190201ac00d0069 0x1b462e486cf8d42 0x10ea369c2d101c9) (w 0xb6c05244998932 0xb6e3e58a1e814b 0x78a36dc66d0e39 0x12320f1c4ab0f3e)) (q (w 0x9a4327867f173e 0x1b7628c89ac84d3 0x13f65e084fd18ed 0x1b1a372c68509fd) (w 0xab445146fd8fde 0x1bc44e546ff8ca6 0x2adc12f47038dba 0x1b843a347058dea))))) (q (q (q (q (w 0x1c8610887b88e33 0x111c0428d311985 0x1512042c0570ae6 0x14dc3b440038006) (w 0x15166b0876f10f6 0x26da0d3c293034d 0x7ac28942938a32 0x48c06786508a27)) (q (w 0x11e44d08b1b0b0e 0x268c1ab894f065a 0x15ce01283b7134a 0x11e44d7850f044d) (w 0x3c4d983bf065a 0x9401183b70a32 0x15cc39880050dba 0x1b74011852305b2))) (q (q (w 0x89e1498731000a 0x10d421983790ce1 0xd5c24f8a491afa 0x222442a882f1272) (w 0x222c39f87bf0ee2 0x26c444387cb057e 0x25e44b389b30e4a 0xedc32186dd044e)) (q (w 0x8c25d80050a32 0x149c3988025001e 0x9467640058526 0xd2c36e400f8526) (w 0xa02011c061135e 0x1f7c0508b4b1a02 0x36456387b1157a 0x25e43e487cf0f96)))) (q (q (q (w 0x1f1401181ab15be 0x9449c899b1356 0x18941b282c10a4e 0x26aa011c1cf0a1e) (w 0xb6c01d40618a1e 0x16ec44384791282 0x314469d87c511fe 0x149c398802500c2)) (q (w 0xee01586dd0582 0x20f429c83e51361 0x2bbc44388850ed2 0xec5e782c10e4a) (w 0x8c1db802b0dba 0x3c28c81cf004a 0x8e00282930a46 0x1c9444387cb15bd))) (q (q (w 0xedc0e785270a1e 0xae39882d5004a 0x26ac1ab81c712a1 0xb542878acb1362) (w 0x14644b3802b0e62 0x148c0028023001e 0x1e1427f40058526 0x210c13c400f823e)) (q (w 0x18ec6f586d88047 0x380c04285fe8057 0x23c185403b8c1e 0x172c05d826a80c3) (w 0x7fc1b040858b9a 0x14ec1fa84988177 0x19340ed8c5d1442 0x16e45278af10f16))))))))) (q (q (q (q (q (q (q (q (w 0x83c4d5411f8b0e 0x2044291899b0a1e 0xdc4d68b2f10f6 0x33ec24641ab935e) (w 0x191c6e441c79b72 0x1ddc0e388870f7e 0x8244cd8403020a 0x254421185230a86)) (q (w 0x26bc1bd88ab05c6 0x26b40d585590ab6 0x6740f141db806e 0x14a45c88b5f0512) (w 0x117c1da83f707e6 0x143c4cd89ab031a 0x8142dc83050a46 0x2e620cec1c51272))) (q (q (w 0x6744bc869d0a5e 0x16e40ed81c51272 0xdec4558707111a 0x6ac4d78037135a) (w 0x1fac17f419d8a32 0x67400241ab817a 0x12c40f8560838b 0x2f020edc14b08c2)) (q (w 0x27541b181db16a6 0x6ec0ba8b5716ee 0x21ac563885518ca 0x22dc4e986f310ca) (w 0x71415f855713a2 0x7fe0e289d283b7 0x83e3ef8ab70de6 0x50c0f3879f0399)))) (q (q (q (w 0x22dc48c82ed1136 0x9ae1b1871e844f 0x155c35d80891781 0x21641134281855a) (w 0x352c38f8363044f 0x275414088530f4a 0x190c32984690cae 0xa060dd82050aae)) (q (w 0x142c4d780b10a41 0x16f44e981cd05d6 0x5341bb86e10b7e 0x2adc68a85db0de6) (w 0x13f44298465105e 0x6ec45b82810d7a 0x83c0ed89d1055a 0x194c04489d48503))) (q (q (w 0x1f0442a86bb1782 0xab42ab820f0502 0x155c135408993a2 0x89c0ba864313aa) (w 0x151c4358aa31a96 0x2b1c437873f1586 0x6ec23086f310ca 0x10641eb420f840a)) (q (w 0x83c6a98c770b7a 0x89c0a6804b0fda 0x1cfc2a38d4b042a 0x21bc5618ac71546) (w 0x274c379886510d6 0x76c0448461038a 0x81445b89d1055a 0x198c38f40898376))))) (q (q (q (q (w 0x944e98d53179e 0x76e1b1837b13aa 0x964e9802513a9 0x6ec6888d530fce) (w 0x1c343798024841f 0x21ec1078ac710ca 0x155c0dd81db1a2a 0x145c4d040258112)) (q (w 0x7344d7850b07a2 0xb0c16285dd0296 0x197c1738d1105da 0x2b0c0dd88b706f6) (w 0x11a43798865158e 0x76c69189d483b7 0x9404482e30082 0x960ff8a55040a))) (q (q (w 0x1c34246837d0209 0x31fa020c6b10912 0xab40c580410512 0x21ac55188651536) (w 0x852020cd5d0de6 0xa3200dc01b003e 0xdfc63e40898cb2 0x122402084b083b7)) (q (w 0x29c45e0878f1012 0xaac1d78709030a 0x6c04481db0756 0x21545518a810e7e) (w 0xab4435886310de 0x59c1d6401b8de6 0x21bc39f886313fe 0x22645584ca8083)))) (q (q (q (w 0x28720b3c5c91b35 0x14644bc41ff85a2 0x18a41e885d8841f 0xd4437642278c3a) (w 0x34c0588c9c84d7 0x4740f140d3858a 0x13d208ec5b915ae 0x1a5c36b428184ea)) (q (w 0xaae18c8dce851b 0x6a420082bb0a05 0xb6e16f855c85ab 0x32a200dc01b0d4d) (w 0x1a940a1864b0122 0x1ec42c883ab075a 0x21bc39f88631502 0xd944328ac705d2))) (q (q (w 0xaba0a1c98f0582 0x50c52f43198f66 0x24409e800e8287 0xd0c352828702da) (w 0x1f743df87b105d2 0x3e1b282c10fbe 0x208c38181430b25 0xeac6ae8285083a)) (q (w 0x1c9c557800f075a 0x1b744e58a8b0e4a 0x2ba2048c365067e 0x98445986e10dfa) (w 0x272c37988651586 0x249c0f2413d8dba 0x18b40cb82368287 0x4143d487fb0cea)))))) (q (q (q (q (q (w 0x23cc2dd868108ca 0xa1e3298b8b0e22 0xd8649382c90611 0x360c1998d950955) (w 0x4f42ed43338612 0xd8419986e1027b 0xdfc1be828719c6 0x22cc33e865310ee)) (q (w 0x219441e8a9b1586 0x27fc540886b10aa 0x1b744e586f910c6 0x1b8409e870c850f) (w 0x219454d8ac30ca6 0x4f636e89cb0df2 0x29c45e08489050d 0x1be443588550ca6))) (q (q (w 0xc22199c6dd1396 0x6c526833303ca 0x358c56181850f3a 0x215443189ff027a) (w 0xdf4574814d10d6 0x2a6c32989f30e1a 0x1b744e586f910ca 0x1a14143401b9166)) (q (w 0x21945618360827b 0x272c37c886313fe 0x118400d41e58dba 0x4f40f28bb915d2) (w 0x194c37c886b10aa 0x6e17786dd1396 0x4f62dc85f30ae1 0xd1a0f2c65d0309)))) (q (q (q (w 0x492143c3f30bde 0x48400584410896 0x26b2090c2490486 0x1bcc1e788630b8e) (w 0x1b744e585bb14d6 0xafc6ac4125938e 0x604253800a8667 0x13243eb4181853a)) (q (w 0xede0f0896a853b 0x190c36a85a70dad 0x17245df43bf8566 0xfd602e8d6087af) (w 0x23ca201c5171359 0x17436287010d92 0x2a6c02988b3138e 0x272c37988651586))) (q (q (w 0x5bc54f44238dba 0x1ba42e7845100f2 0x16412181a10c7a 0x2a744c7416f8cce) (w 0x272a21ac6dd1396 0x972220c6dd153e 0xb4c211816f0486 0x11041b1837b12d6)) (q (w 0x1b744e58305086a 0x18ec2db8c8082df 0x199c1218ac304ba 0xb4c379842310ca) (w 0xd8c1bd86c712d6 0xc14201899f1166 0x5bc12886dd1396 0x2a6c11f862684bb))))) (q (q (q (q (w 0x1bcc11fc865167a 0x94436e89cb1166 0x9744c7416f82de 0x9620b7c16f06d6) (w 0x219411f8a9b0f62 0x10d4163836b0de6 0x1b744e588b3131e 0x1cfc05e870c84a3)) (q (w 0x2194437823f1536 0x9764598441047f 0x16c0638ee70601 0x1c24363845708ca) (w 0xdf41b189ad1166 0x11144f2847e886b 0x16c3a684bd00de 0x307a220c575018e))) (q (q (w 0x2f9c6d9848d005a 0x141418089b90362 0x197408281cd0882 0xdf41b18aaf0846) (w 0x97421a870b0c86 0x25ac392867b05a6 0x2a044598ab704be 0x2cf4561886313fe)) (q (w 0x94438188651536 0x100c4cf89c902de 0x2441db416f935a 0x5bc4e68d23131e) (w 0xf4c3c7416f9392 0x10407d808f0316 0x2b1c56183ad05d2 0xafc437873f10ca)))) (q (q (q (w 0x10643189ff167e 0x2cfc28d850505ed 0x218c4d689ff060a 0x23e36e89cb0de6) (w 0x24f40d88719143d 0x190c4ff851b1b4a 0x218c67a8057186a 0x26e436e89cb0de6)) (q (w 0x23c4b580c70a0a 0x5bc00d89cd135a 0x37dc2de84d484a3 0x37c27980db0fae) (w 0x263c39382c7196a 0x4e428289b904a2 0x100c4cf89ad1166 0x21ac58488650f62))) (q (q (w 0x1bcc43189ff1502 0x94636e89cb02de 0x2abc6c1813b0d35 0xeb41d58bf1058e) (w 0x30d41b1898f08ae 0x944217821b166e 0x31cc4e3808f12d6 0x1ec454089ff0e7e)) (q (w 0x218c43789cd19ea 0x5bc379801b10ca 0x1b744e589ad1166 0x23e28d893c8037) (w 0x26b41b483ad0312 0x6142dd8b5c8277 0xab414382a70d16 0x21ac58488651586))))))) (q (q (q (q (q (q (w 0x1bcc4318a81155e 0x11ac1f5843c82df 0x1ad43598df70abe 0xf541578a6b104e) (w 0x2c244328a9b0092 0x94614286f310d6 0x2f412987790bb5 0x5bc12881050fd6)) (q (w 0x1ff43c687b30316 0xa1424686a90fc6 0xeb41d581690c96 0x1cfc43287b11586) (w 0x2abc393872510de 0x5a637988631502 0x338c4e382f11391 0x2abc392848d0cfe))) (q (q (w 0x94628289b882df 0x23cc4e3428797ce 0xb5e16b82f10c86 0x17642f08bc10fe1) (w 0xb5c4e48531095e 0x5bc3c9810507aa 0xdac1b389cd050e 0x1cfc09d816906c6)) (q (w 0x21bc56188551502 0x1bcc432886b10c6 0x272c4d688b30122 0x246201899f0dba) (w 0x102c0d8866900e1 0x1b744e583251d82 0x19a41a940718712 0x310414181b10436)))) (q (q (q (w 0x1c44aa82ad14e2 0x21ac49e88551546 0x2cdc37980e50c86 0x267c36e89cb0712) (w 0x6c4be82d90806 0x273469189c919ea 0x1c6048898f135a 0x31dc0dd8ba51781)) (q (w 0x2c4047413b855a 0xf540e682eb0a16 0x17841bc86e10b7e 0x22cc4988db30e8e) (w 0x21945638ac30a8e 0x2724201899f0de6 0x190c36e89cb1a46 0x271a047c9ad0e3e))) (q (q (w 0x26e20b4c9c918e6 0x287428289c515ba 0xb640b48513026a 0x2a04511801b12fa) (w 0x190c09d895510c6 0x21ac42a8aa30e3e 0x272437988651586 0x6c4201899f1a46)) (q (w 0x33d4038896b011e 0x2444c789cd135a 0x942047c6dd1396 0x27242dc86831142) (w 0x21ac51189ad1a46 0x272c201899f0de6 0x2734048898f0dba 0x11d44868b648277))))) (q (q (q (q (w 0x34687824b0c46 0x19a42e48a1d026a 0xb0c22d416985b2 0xf942dd862b19c6) (w 0x4943228a6b158a 0x27140b489c70506 0x23c1b187ab0276 0x2b1c41e8a810a8e)) (q (w 0x1bcc43288631586 0x348c4e4807112d6 0x25f44d689cd19ea 0x100c36e89cb0036) (w 0x1c3a038c091131e 0x974379408f847e 0x49636e89cb00e2 0xd8c21084750d9d))) (q (q (w 0x287409a824b024a 0x25f416c89ad0b92 0x263c03884230036 0xf405b41258122) (w 0x3941d7893d055e 0x25ac6ae87750f72 0xdec2b881cd0422 0x2af44d688b306fe)) (q (w 0x14c437873f10da 0x11c44328b351536 0x218c54085ef0b72 0x272c379886b1446) (w 0x22cc04782ef0dba 0x263c00d897d05b2 0x1bcc4328a9b0122 0x1b744e58403133e)))) (q (q (q (w 0x23a00dc071138a 0x2a6c459801b06c6 0x1b744e586f310ca 0x38200dc12500e2) (w 0x2abc16380310002 0x6141298cb28003 0xc632583a90f0a 0x2102030c09300c1)) (q (w 0x2fbc08680ad0256 0x10145f18c670646 0x1c607482d90a06 0xaec5f78be30f01) (w 0x1a7a038c0e900e2 0xb1414e408f88ce 0x174455a40918c6a 0xc7c4958b4e8127))) (q (q (w 0x128421040ad85a2 0x1aac31f863b02f2 0x10dc21986be81cb 0x4960e78996821b) (w 0x183c0fb8527078d 0x123c093832d111a 0x4ae3838004824f 0x2e6c6634127824e)) (q (w 0x1dc03a81a48277 0x281406781ac82d3 0xe419480ad135e 0x149c291899b1362) (w 0x5bc5be896682df 0x18620d2c9ab0a82 0x254445580d704d2 0x6c149855b024e)))))) (q (q (q (q (q (w 0x266c49c80a10152 0x6c09585230a4e 0x6944d589b10152 0x4ac149818d08be) (w 0xe5a0c6c0a9024e 0x259c0b789b3055a 0x117c4d88951031a 0x49c09582931356)) (q (w 0x259a0b7c50f0152 0x26cc051895102ea 0x190c3f340a38526 0xadc1e28e070c72) (w 0x181c4b38de90bf6 0x28c01c86970342 0x143c09389510b92 0x4ac14980a902de))) (q (q (w 0x67414940a38a4e 0xb64194809e82eb 0x5bc287813b024e 0x27e05185270152) (w 0x28c04f817512cd 0x1c9a04fc5190256 0x34d4205406580ca 0x49e2e882da8147)) (q (w 0x18a2095c9fd1d81 0x185c4d5413b81b6 0x2a400d850f0a4e 0x27e28c809f041e) (w 0x10aa054c1a3049d 0xfcc039416f88d2 0x2abc5f3816e82eb 0x221c6b08aa504b2)))) (q (q (q (w 0x1f2c54d87b10fbe 0x22ac56f89390f92 0xb1c18289ab06d6 0x63637f89b282df) (w 0x27c0e7852702dd 0x6a0b7c519000a 0x26ac01b80ad0546 0x5bc10785270652)) (q (w 0x632056c51912a2 0x73c1b580ad0072 0x1428c8951013e 0x146445586210a1e) (w 0x2b604f81cf000a 0x3ee65a80fb0531 0x3ec10783c710cd 0x3e41d583ad0542))) (q (q (w 0x1f743e4860f06d6 0x1404f81cf0102 0x20429389388103 0x2b428c88ab038a) (w 0x26ac0ba899a8103 0x26bc00d850f0a46 0x172401d4037806e 0x56433d809908be)) (q (w 0x143c291865315ee 0xe430780cd1366 0x2044b38331006e 0x1bbc28c836b015a) (w 0x14383809f039e 0x5041458b32800b 0x221431388110f62 0xde32e865f110e))))) (q (q (q (q (w 0x270201cc6e90109 0x213201dc005151e 0x48431c4081883e 0x20ec4ec40858c76) (w 0x2a0a04fc00513c2 0x2ec2fd40ad800a 0x266462b895e8177 0x3a52066c00513c2)) (q (w 0x2b944c840f98386 0x486002862281f7 0x25120b7c00513a5 0x144b94175800a) (w 0x67600289b4831b 0x27020d1c0050a55 0x144d341a5800a 0x71600289e0835b))) (q (q (w 0x26120e7c00513b9 0x144ec41f7800a 0x8fe00288c2841f 0x1cda127c00512b9) (w 0x1419e4251800a 0x966002833a84a7 0x235a12ec005084d 0x142784269800a)) (q (w 0xa1e0028bca8507 0x323210ec0050439 0x14139428b800a 0x25e002809684e7) (w 0x1b0a149c0051205 0x14647429d800a 0xa862aa801a800b 0x101472481810a05)))) (q (q (q (w 0x367419086e90182 0x154400d418183e6 0xb5e2a6801a856f 0x3a416e82bb0301) (w 0x6062e681a881d3 0x2fa074c32b01d1 0xb6421040bf8b92 0xb6e2e58e488353)) (q (w 0x86216ec2df0a25 0x7c353421980b2 0xaae18b82aa85bf 0x49211dc23b0389) (w 0x30e41e940fb81f6 0xbde527830685d7 0x6a183c4d10035 0xf8c00d431789ae))) (q (q (w 0xca6223801a8643 0x6a196c44f0035 0x113400d43318b36 0xcf62b1801a8677) (w 0x6a1a9c5650035 0x15a400d43678ace 0xe5e2ca801a86d3 0x6a1dbc5970035)) (q (w 0x167400d43c58b32 0xf4e221801a878f 0x6a1f1c56d0035 0x4a400d412f825e) (w 0x100e2a4801a8253 0x6a205c54b0035 0x15ac00d44218ade 0x109e224801a8847)))))))) (q (q (q (q (q (q (w 0x6a098c1310035 0x153c00d44339a82 0x6e2a9801a886b 0x3ca21bc52d08a9) (w 0x14b400940f38a5a 0x1106296859e8027 0x212155c3130555 0xcf416b40858126)) (q (w 0x19dc1c886148627 0xd740f78e1900b6 0x7e42f24391864a 0x19b41ef44438b9a) (w 0xbf41ce81ef0722 0x172c29f800b09a6 0xc6c71282ab02fa 0x18241688443063e))) (q (q (w 0x170442c85ec83df 0x2dfc6ce80388557 0x17342e582d1064e 0x294053831e8073) (w 0x83c32281ce814f 0xc9e26581cc8637 0x13e0c6804f03ed 0xe4616b8eb70035)) (q (w 0xcc61e383310015 0x84c05582db01d9 0x182c0f98e7501de 0x1c92055ce39159e) (w 0x2a430940ef8cfe 0x904054421380ea 0x10c416b40a987e2 0xbec42180a887bf)))) (q (q (q (w 0x4c400d42fb85fa 0x111e19082d68887 0x2cda1e1c3c31999 0x1bac21a444986ce) (w 0x112e09783c506b6 0x16a226c5770439 0xf321b4c35306d2 0x542e584050576)) (q (w 0x1016226819c8577 0x42a226cccf0359 0x42e2da8e35021e 0x874321840516b1) (w 0x8760988434821f 0x111a1aac3550be9 0x43c18d440586ce 0xc6e094801a821f))) (q (q (w 0xb5a223c32905ad 0x114619d844f876e 0x21e4190836905ad 0x10d218ac0bb062a) (w 0x18e222ac05b0252 0x11dc260445f8676 0x2e4196801a88d3 0x4a413c81610642)) (q (w 0x1a144408d688173 0x91c05f446b895a 0xfbc27d42478016 0x16fc13082de88e3) (w 0x16a23cc5d90bc2 0x18e40d0847f8652 0x123e23f86388913 0x117e2e486a108bd))))) (q (q (q (q (w 0xb5a24cc6870dc9 0x343c0058321078a 0x5ec123449f951a 0xca4707801b05ae) (w 0x4c41af424788be 0x2eb2250c6e90b9e 0x173c31c44a78b9a 0x1d3409844ad865a)) (q (w 0xd22258c129095a 0xca431f4235846a 0x17442e784148977 0x2ca403744158dd2) (w 0xcec16b44c984ea 0x134e66c84e889a3 0xb5c21a8a310ff1 0x9ee38b871b04f6))) (q (q (w 0xc1c10d815109a5 0xf6c14f415187c6 0x4b41a2898c853f 0x168c23782d687b7) (w 0x10d2237c30709d2 0x135e65e84d58b46 0x1a6a278c30708de 0x7e405241898312)) (q (w 0x1456c816e89e7 0x11c62c7847089f7 0x11cc27ec5a305ad 0x87c224871b00b6) (w 0x31c18383e30712 0x5f414783a4843f 0x7ac099831f044a 0x2960f580a48267)))) (q (q (q (w 0x89626781350c1a 0x4ce16881c30265 0x160c2c3830705ad 0x69450f86e30076) (w 0x10c40fb81750a0a 0x1f2c408851b0aee 0x73c63983c1110e 0xc0201dc20f03c2)) (q (w 0xb5a147c8e30b12 0xc1c27485a319b2 0x14140d280d90142 0xca41c8431f8aee) (w 0x69406c80a1060e 0x86c1c48b1d0a0a 0x15dc0fb831f018e 0xee0ba803b090a))) (q (q (w 0xc0417e81c304b1 0x5413a821b018e 0x146c28b803a87c7 0x93c417812a8077) (w 0x484006412b910e 0x84c009821e8863 0x70c17e84c90c3e 0xb4419288071d82)) (q (w 0x87e1ab824e8427 0x83c39283570255 0xa2c04c81cf021e 0x13ec0d88b748257) (w 0x20bc5b583250bb6 0x1c941ab8887049e 0x43c10782d10132 0xfc28281a5039e)))))) (q (q (q (q (q (w 0x4ac145838f035a 0x146c28b803b03c2 0xc1c197816e8257 0x1e8c2bc80351502) (w 0x72c07b80150ba2 0x6c4192824f0242 0x141418082fd034a 0x86c3358669018e)) (q (w 0xbc40e785770e3e 0x5d409582d1035a 0x3de28b803b0da6 0xd2c194839108dd) (w 0x10c2197c1ff02de 0xd2c067816f159e 0x6b419783070142 0xbc428281a5039e))) (q (q (w 0x2c7438a8517090a 0x4ac24280f70712 0x31cc4df403b8076 0xb450f40f7937a) (w 0x206a095c9431306 0x31cc197c981005a 0x114c25583b30256 0xb4c0bc807904fe)) (q (w 0x3dc393858f0b22 0xd5e28f89948257 0x31cc671832f0955 0x1dc22983b306ae) (w 0x11cc274812b1d16 0xb5c21a8cd90a3a 0x163c2c885831a76 0x34ec18380f70e4e)))) (q (q (q (w 0x2a044ff8c3901ee 0x1bec43288631586 0x78414a851b0c86 0x4ae282803b0e3e) (w 0x218c5408d3b01ed 0x109c22740f78df6 0x6a413e84fc865f 0x1c6c00a8b27065e)) (q (w 0xc1c38f81e1052a 0x32e43be8a7684fb 0x13a42d1806f05ae 0x84c090827d1a8e) (w 0x1c7c0f082950e36 0x5ec5de4213860e 0x5ee1e582d70036 0x11cc045807708a5))) (q (q (w 0x168c1c8806f086a 0x84c0bd8d4709d2 0xa5438d82d1060e 0x78437d88631502) (w 0x3da045c03b0e3e 0x4ac045803b03c2 0x118429e408b8a0a 0x81c16f86df08b2)) (q (w 0xd840ab825b0bb2 0x1ec35c86b70bc2 0x1d412681d10cf6 0x1f4c561835701e6) (w 0x2a04435885510ca 0xf3c37d886313fe 0x58416b8d9b0226 0x16cc2d18da119b2))))) (q (q (q (q (w 0xf8c09a84e90af2 0x4e402b803b05c6 0x31c282864300aa 0x1214331851b0436) (w 0x13da03dc08b0e3e 0x542e8803505fe 0x6c419281210402 0x1ec168830105fa)) (q (w 0x146c37d886b1546 0x190c10d80c70076 0x15dc045871f0cc6 0x2f3421a40358a2e) (w 0x11d4368407b8036 0x11bc23d8c4a8117 0x4ae183857f09d2 0xe2418383290722))) (q (q (w 0x29da0bdcb1d0afe 0xe441e9806f1d7a 0xe24183812b02f6 0x622095cb1d0afe) (w 0x34ec49d417b830e 0xeac0bd83ac830f 0xb840c3811102f7 0x2af439f85df0256)) (q (w 0x218c436886f1502 0x115c1b1803b0df6 0x7842828035163a 0xb3c30e40358a36) (w 0x49404d81a48077 0x6a04dc1f702ea 0x13c45188b2519ae 0x4ae18385770f56)))) (q (q (w 0x13a20c4c30709a9 0x56c0a9807b80f6 0x4a426a4201860e 0x32f42694207860e) (w 0x160c21a821385ae 0x2a0418385770e4e 0x96e01a86f510c6 0x9f612d850501ed)) (q (w 0x151c59f80d105d5 0x25a44bd858d0932 0x34ec1708a610e4a 0x1c7c09c8643030e) (w 0x9f412d85770436 0x2a044328ac71586 0xd437a886313fe 0x4fb))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8458710684608607181976158515478552),(1,252559716987521837669936152580),(2,128658296471663),(3,1062978720179380399),(4,7932955736791659724959),(5,13825851550),(6,8560329698827304501431),(7,97020392629149802649051189),(8,963859941059395735),(9,878288799226093659),(11,140754468823228),(12,169328347734036),(13,990907380299677786),(17,71032214168626262086713493),(18,1035883995629789225),(19,8892389116447317893286),(20,169328347815956),(21,5192893617573557370566395716550824),(22,1787965339641208836),(23,94911081208762367813697559),(24,63477005698197458394547529224875638788),(25,1058472919515340958),(26,16980287669),(27,4270762864814895564355314858647233256552357892),(28,1040456320774742169),(29,14499438111950129872900),(31,13423018121),(32,933439432832163338226319458308),(33,1135009372893061174),(37,1842014031989407748),(38,71637525696214962529476771),(39,11364014103501365280788),(40,117658147291287),(41,25502392365),(45,13691617436),(46,15704498285),(47,563016479982190621),(48,170427993464851),(50,37783101250504018629042180),(51,222656339492894),(52,1153060609002922204),(53,819754099503464500),(54,126457461932231),(55,959373385405841557),(56,71939609662749817034956953),(57,6107619398),(61,70730277974230418609832026),(62,8560329705974935371934),(63,229256563482677),(64,201765618565150),(65,7708226811039650114531746854019076),(66,8781713157805590405275),(67,175928102060061),(68,1788045606406217762),(69,8671010159969147633827),(70,13020446739),(71,307042983687591145357162283012),(72,69288098611140460453352136186829979652),(73,1071986469458370723),(75,102266796179507),(76,131957099790447),(77,7896044233144138661979),(78,27506272399950055978770451),(79,9298212921440498843690),(80,6107619350),(81,8744716069821694279861),(82,7896035226495780937880),(83,529902114809292892893793796248),(84,70729097265500169579045018),(85,72846303995919648337338537),(86,9298212981918336483396),(90,1243008891927830546),(91,84634990209957504590487560),(92,581898316321025566623774482522),(93,71939646596776410226450632),(94,21475729453),(95,1058472919582498986),(96,13020618931),(97,4169459615997104939049),(98,959367338091905177),(100,810737553594581141),(101,3732416506927949220889058504548372),(102,1135009371954053173),(105,3209972179398599794696),(106,4888650045274046785122026651254952),(110,767553957406875633022677696516),(111,1860034480430342199),(112,6287821825815522247360170760011794),(113,1252047979033092119),(114,71335294344894647226482858),(115,1135039062928982040),(116,1040449723704877209),(117,968380583385489559),(118,968380584794800279),(119,213880648065054),(120,100065961246871),(121,878304192523100251),(122,12618969113984703586329),(123,1080992567791657051),(124,68310987331318183577854115),(125,1035930173574692902),(126,10330595556177620475929),(128,1769956439092584452),(130,1747438439814627332),(132,8117526774614708134039),(133,5192846570410865117499664654188702),(134,264946674236677399775751061508),(135,15704457325),(136,66528037527631),(139,225328059175747842285173432324),(142,886396200846194710691126198302),(143,562164084513650489426433889596570945658884),(144,131957033337000),(145,60479247147030),(146,12483231802),(147,1058448727910678691),(148,102814874558554),(149,76472417254883841560215642),(150,963872586918969395),(151,102815008776282),(152,873801142919979098),(153,56221839838157630692679816),(154,14295916706),(155,1040442027123564713),(157,14499586746131264233476),(158,8458710699116233602738718129750020),(161,107605245117662175701565479),(167,1135035764393869433),(168,626468692129532094651376558170),(170,122599237918742),(171,11437945198284961669158),(172,68726725263420),(175,581901641826318762526434058398),(177,128658297225337),(178,1085496718383702182),(179,1058472920119468213),(180,8633918500242575319194),(181,405366852450582597),(183,15436021862),(184,3357699267021869670425),(185,10805797016),(186,10201530392),(187,1071984270166909123),(188,6936818044912614621354),(189,96718234884653548738650116),(191,131957100544111),(192,1040449724912836771),(194,1769956437951479812),(195,1720492715600994328),(196,1157546064808722522),(197,1297054836638056472),(198,12080578612),(200,1044962120767660190),(201,117112149319766),(206,1736824),(207,8892389092256921264297),(208,8892402629447102455981),(209,117661972889752),(210,14362280022),(211,100067035119783),(212,927844889882189994),(213,175929981460525),(214,13422755912),(217,11476992165),(220,162730741145638),(223,10773132750418941878306),(224,175925820301360),(226,16912449656),(227,1752110268680986670),(228,138554169589859),(229,94569275629730),(230,1783467236833591300),(231,16107110512),(232,1071985917353828522),(234,170427993628707),(235,831994842449396930543895257113),(237,1441220606476812317),(238,8781690634857973473449),(240,16980517045),(241,23576045938032805247467550),(242,14499703851815465615364),(243,10847144912193109418018),(244,6004321182254296117118603859664921),(247,72846303932868154042523814),(250,210028196233247),(251,12214796342),(254,563009331076177956),(255,1058472920119435445),(256,8634067135524764885082),(257,13020651699),(259,9482617362915270041690),(260,68726389317673),(263,15704457322),(264,1823999633479925764),(265,4503239690011004829246098888654938),(267,1058448729051619482),(268,842272647731691668),(269,1139539913106489500),(270,67103500501866938325287002),(271,92367030722667),(273,9335124487216131694765),(274,7859263336088996323497),(275,118790096345346691827908612),(277,1720513612228640892),(278,8560329692228221296808),(279,72846340749793457857699976),(281,1914088669464338473),(282,11585037195888675807258),(285,9297969753449839820898),(286,1860040527677186101),(287,983045),(288,846779546229661850),(290,9445872497405590020283),(291,39216992813908486969379110500464689242),(295,11275272232),(296,17249042672),(297,101716906541208),(298,777516413555760094553181634597),(300,101717040758936),(301,9335011877979027349594),(302,8855509139100659941542),(303,230905830875140),(305,4464472393944639283225),(307,77380587588830132409155764),(308,138554573111416),(309,8523355144235311841429),(312,8892375605648435757214),(313,36270652577777240387076114),(314,13020602547),(315,9335137999114995482813),(316,1058449279075770522),(317,9445872498505571516506),(318,5132043905628120162971959052927097),(320,8670987645270283952290),(321,98964436090941),(323,927846539149631608),(325,15704457315),(326,72846488553457669969150128),(327,71032251161194152271954084),(328,14943574136288721600516),(329,55012803315553413828378772),(331,56221729135171342276321428),(332,562980193548009476),(333,896339318498755681022972084266),(334,1711506404919828540),(335,8523355144236721316035),(336,999914579554418778),(337,10134184023),(341,13209309967487582306351),(343,11216124826914795126824),(344,8892402627246200119465),(347,999920077112557658),(348,8744752085973725454484),(349,1040449724980166851),(350,115460939137341924352385175),(362,69823805010983479823114390),(363,999920077649821786),(365,1071983719337189542),(366,8670811988390464225443),(367,22971509232241996432949276),(368,1720507013413077083),(370,126035128889809657284673589),(375,8389533799),(376,139104396075221),(377,1139541013624758459),(379,124825391345887494613164055),(381,579420018390815590011377172632),(387,14295916634),(390,11437373169107428753427),(392,1540281106178695193),(393,999916229359124570),(394,39549299815332107394865318130586296410),(395,14430134362),(396,14315177831297999798312),(397,8117513259417175564378),(398,1441220603792318489),(399,636377652609989863291107074073),(400,14161297498),(403,27506124898046812728033284),(404,129206375243866),(406,129206240960602),(407,990907380635557978),(408,122609976328282),(409,1720545485649256495),(410,132507192058014),(411,93695551441271747756089348),(412,23576045938027306682605586),(413,129206509461594),(414,14832803930),(416,948299853193923863182257569851),(419,6652907672143294846633571762028569),(421,508963388849315913),(422,7971779290015281558481987357081604),(423,1441218408460599341),(424,1040456322788008085),(425,14832738394),(426,529894860848519807301697454235),(427,93700606421161728678232176),(430,1085496718316200105),(432,1603451898894409763),(435,16980353114),(436,14832468058),(438,1387141124380270633),(440,1085496718316462281),(441,13909408043658937589764),(451,495455339820105802),(453,1153060608600088763),(458,1135039062929490006),(459,14967038042),(461,1135039062929227830),(464,12819316918),(465,9445818464107142906061),(467,579412764798986396391261356186),(474,47834258989081),(475,14966972506),(479,72846562326918214364504173),(480,7584178250),(481,128656552321223),(482,14966579290),(483,122609976205402),(484,1032535693296722424225302241330),(489,112713566543962),(491,1058472920119468215),(492,25569222743),(493,94908572883980430411792410),(495,999920077648904267),(496,112163609419970),(498,199019188805706),(499,562980193548156932),(504,846779546430947482),(506,208922913775675),(507,56630687973455),(508,1387225244737429557),(509,12027736550504854511682),(513,122609707737178),(514,1139532765072736346),(516,963883583378350274),(517,122609170866266),(518,50033617985561),(519,1035945575865450695),(520,170427993727014),(522,8670992148869508694197),(523,131407411994782),(526,220457316237342),(527,224855362748446),(528,121510330343514),(529,121510330736730),(530,6267541897230621912971826117681160),(532,1878069771271315460),(533,6490564214786467435133729746657284),(535,139104127639708),(537,873787398823305306),(538,999920077649428570),(539,1053955576127045723),(543,1324112719359836199),(544,1004420378473513051),(545,66498668621149352527937626),(547,8670969634721139105882),(549,8117423179728046776410),(550,12618473732319814017091),(552,1058466872805679194),(554,67103500501872435883507802),(557,235231277369251942769885536290),(559,1062978720179544154),(561,7822369847941442863256),(564,1080994216724250824),(565,508966137359884361),(568,1540278906618716182),(570,1040445327000658083),(572,881445951772531728233001189404),(574,132507192090782),(575,1058457524406288474),(579,881445951957044213214049804316),(580,596759038729742035897977897050),(581,8523418196279832281269),(582,213860246470686),(583,71939794188743395593388122),(584,227054990278735),(587,93094003535909572659560498),(588,215511863255070),(590,562979093835186180),(591,584378731273521075714394644570),(592,71032767570948473843105882),(594,1878059873988960291),(595,1071984270166532259),(597,217708537167902),(598,1071986469458436186),(600,72846562344939210748944474),(601,1513271052884099148),(604,140754468831419),(605,8707921672961913077850),(608,1080978823360118984),(612,64382458077957500022628501),(613,1787979085415464964),(616,8670969634721139122266),(618,1157546064607395930),(619,77681601423487244673654874),(620,15705210979),(621,1720492717480042548),(622,562980193548181508),(623,31133455840301347552960550),(624,188026622533719),(625,1153060608600088764),(627,1058450378587398298),(631,1135039055815188583),(633,8523359633541422145688),(634,8670987645269411512482),(638,1157546064607789146),(639,215509513912350),(640,1135039062929260602),(644,1751936541212688388),(645,1787965338231652356),(664,1747458785141817348),(666,581901641235950890175106957470),(673,6912598057),(674,309517654434464394155909374002),(675,1603450799718309933),(686,71032730672951778725888163),(696,8458710628695492840857334798581764),(698,14832804012),(700,8117526774615245340820),(701,12101573061447455899656),(702,1751961284318208030),(704,124258908389559),(706,124258908389557),(708,8670929096825860694165),(709,1261041432714747912),(720,1058472920455225522),(728,225330175238654026754770034692),(737,4612149934272675225604),(738,1878059874593038386),(745,15385413319322950934635),(746,23576857594774246886965252),(751,18791727109),(754,70126220951325229083672742),(757,227054654545955),(759,25636429871),(760,8707921675710759395486),(761,1720571877149917263),(763,139103053521067),(764,1085496718383702055),(766,128651250049084),(768,72846340961476385917362334),(777,846779546229620895),(778,8560329685081529950377),(781,1711499812279394396),(787,3431499763460834820100),(788,216060678782980),(792,881446859610486471638445686788),(793,544967994062028820),(794,255041944849009797557095907332),(795,1058450378654703779),(805,215529915031585),(806,1022569605757958921278560870404),(807,14315236411082597957636),(825,71939757254703061325463722),(836,213861655527428),(837,14093816933753324683294),(844,3505286745255513014302),(845,34155032438489284604035076),(846,4612127416274538373124),(847,307042983687591149205452980228),(850,172627285418010),(852,1720424541450518558),(854,3431499766209613889540),(864,23576488659887275137712132),(866,208922913775708),(867,3431499763461975801860),(869,7527113854721564467354),(870,138552760303702),(873,959370087005331609),(877,9445872508950931939516),(895,68727060529193),(898,68727597342724),(912,1373639670742876164),(925,13135216819544397938756),(926,210563725279268),(927,3547457),(931,66527702040612),(933,68727597793333),(938,227055728476210),(944,126034501605920164077453380),(946,846777347407716521),(948,231453774987314),(949,3514711),(951,563009331009085466),(952,1441321209106415661),(953,2367765),(954,3252501),(960,1071983718196240547),(962,3219739),(970,3219749),(971,3252517),(975,3252519),(981,139101912670395),(982,53171269989661964575387041703240310802),(984,3416379),(990,68727060521001),(991,3449141),(997,3449143),(1001,3416411),(1002,126455917600820),(1003,229254751731762),(1009,3219787),(1011,68726724927529),(1012,3252549),(1015,195719647174733),(1017,3252551),(1022,3219805),(1032,3449175),(1038,88521290481813),(1043,208915598811195),(1046,210014305083486),(1047,3449189),(1048,3481957),(1054,3416427),(1055,97926791809919101174341701),(1057,116558635663509),(1059,3187055),(1066,3481969),(1068,175925887361063),(1076,107605171330660042675683368),(1080,1603350193733214249),(1084,1071985919098699949),(1094,138554573111508),(1097,8892402627248079167657),(1101,1387141674136035363),(1107,139104396083413),(1110,815249400968618132),(1116,132507057873052),(1118,16980353196),(1122,210014103625815),(1126,68726859595868),(1137,129206912049330),(1139,129206710608035),(1145,195720318378052),(1155,196819762864166),(1156,11216124833512066236456),(1158,927846539149631651),(1161,175929175679008),(1166,878300893853974677),(1168,1396163716932083737),(1170,131955422748872),(1176,1878060422268362788),(1266,1071986469458452675),(1267,66527030820914),(1268,1711499815500619836),(1274,208915598811189),(1275,1071985916682657955),(1276,3375225),(1277,8338932739496235008195),(1279,3383607),(1280,3088695),(1283,1477228511432826888),(1284,1603340847549096009),(1294,129208120131762),(1295,1396163716932059161),(1297,3481959),(1300,544968543817842708),(1309,563010433742094389),(1311,1085496718316355754),(1313,1630365194897940522),(1314,1071985917487964323),(1318,195720318345252),(1323,27716886635),(1325,991342),(1328,991326),(1330,62129789829200),(1335,169336870682629),(1338,195719982514212),(1344,3383679),(1346,8121098343),(1347,130306356609221),(1349,3137657),(1352,1396163717200535577),(1355,3129567),(1356,25636249679),(1357,3416445),(1358,68727597662267),(1359,68727597662268),(1361,3481897),(1362,208915598639163),(1364,508966138702184496),(1365,1603350194404778020),(1366,855787295844245658),(1367,3129423),(1368,122608365781166),(1371,3449209),(1372,8892402627248079315142),(1374,3514649),(1375,4464440851152175808532),(1377,3416421),(1379,3416373),(1383,1040432131384615062),(1388,1612349146651091017),(1392,1135006073419169829),(1396,68727597834332),(1397,23892639749),(1400,3383639),(1403,68726859595835),(1406,1071985919501590726),(1410,115463853794978558131003447),(1412,3481929),(1414,76473265944734366996922555),(1418,10330505466592283009044),(1420,106663500767381),(1430,68727597793372),(1431,208915598639157),(1434,229256563843149),(1435,1139540462862295221),(1437,169328750534692),(1438,25301065757),(1439,170427993726998),(1442,8121049191),(1448,842274297670394025),(1451,544964695325745172),(1455,3615985224646304251954),(1461,3449191),(1472,563010433742258268),(1478,124258908299445),(1479,9445818463005818880111),(1480,33249260510085932840009801),(1483,8120918103),(1489,1603343596931948585),(1491,3129583),(1492,881510031371803281407064424516),(1493,10920801276951391404057),(1497,3137899),(1500,1657393389933281360),(1503,124258908332215),(1504,1657386792527724585),(1505,1387141674538803236),(1508,1139543212782231701),(1511,15705358435),(1512,102266796671027),(1515,170428262178854),(1516,1053944575775555645),(1518,112712626946228),(1520,129206710657187),(1523,25636298783),(1524,8523323606392395554974),(1526,131957302050973),(1527,1040435979809480854),(1528,1414163272303042586),(1530,72846340749790159054356616),(1532,131955623436397),(1533,563012083210747952),(1536,210013902397534),(1538,68727597793340),(1543,1058458075168858268),(1550,1071985919434211494),(1553,1878069767647297565),(1555,117661971996755),(1556,1004406083547447455),(1559,1135039062929211444),(1562,1139540462862434485),(1564,23891640325),(1568,10920801280799883427865),(1574,15436775523),(1576,53882177380402),(1577,1878054926186668085),(1582,1612345298024849487),(1586,1387137825644060713),(1588,508958438899228713),(1593,25636511851),(1595,1603340845535633449),(1597,544968544220520489),(1599,10920801280799883444249),(1600,1603350193397932105),(1602,128657222557782),(1608,1085494518957334697),(1609,102266125508775),(1610,1080992565509873716),(1612,128654940856372),(1619,2580789),(1622,131956832108655),(1623,208915598319661),(1624,208915598368813),(1626,170428262178838),(1627,777511577262185825678112555031),(1628,117661368910023),(1630,98966449619093),(1644,13624737989),(1649,25636511791),(1652,62129588387908),(1656,508954592152248393),(1657,175929444237359),(1659,139104395952316),(1664,1387141674135920659),(1666,1540278906216013846),(1669,229253677752355),(1670,231452701007907),(1679,209464213651524),(1681,16980517051),(1690,112162871140533),(1693,25636331607),(1694,27716706391),(1695,1135035764393869423),(1699,130305551278274),(1700,918837140670292132),(1708,1720545485649231919),(1710,25635856415),(1711,169328347856941),(1712,208915598770235),(1713,111232612894837719207133231),(1716,210014304919631),(1718,1711436585126027341),(1727,7018411948854286449054533474811925),(1729,1720545485649231903),(1732,13135468926553383272468),(1735,175930249486384),(1742,8523224525002509721750),(1749,124808261599429),(1753,195717969240100),(1755,11363757328497979400217),(1756,25636331551),(1767,574474002033287802400930152614),(1774,1080966173539803194),(1778,68726725263419),(1784,68726725263452),(1787,1477242805352472646),(1790,963877533245440151),(1791,64685132308770366667554967),(1792,7896107292886314451095),(1794,56826302738952798155849876),(1797,860289794953273506),(1801,9298239979326845288572),(1802,9335124487216131555484),(1804,1067454278904684692),(1805,1135028614817333413),(1819,8523364145386782736542),(1820,1040435979809628329),(1827,210022426263764),(1829,8892371083904719020190),(1833,68727597834293),(1834,544758000333977082968624504882),(1842,963883583378350277),(1843,1139540462862434491),(1844,13135162773048992120900),(1850,13893099706),(1855,1080980471285186728),(1857,138554573144173),(1867,1720513611825987708),(1875,15385025962469889556503),(1886,127007687352483),(1895,102266662002749),(1896,68725785722939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473765 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61c1708aaf02f5 0xd8c3d58457052b 0x11c32a804085d7 0xa544b4897b0092) (w 0x2a0417583571a76 0x21bc39f886313fe 0x1bd44368abd0bbe 0xd412d827d06c6)) (q (w 0xd9402740418a0a 0x81c18f8125015e 0x7dc2bb821b09c6 0x15ea027c035031a) (w 0xba40bd80ff07aa 0x8fc0278363075a 0x7dc15f81cf035a 0x31cc1078035031a))) (q (q (w 0x1dac3ef888708e2 0x1f2c0508ac71612 0x3643e487cd0f9e 0x5d40d681a51242) (w 0xd40c681f7039e 0x9ea020c0410a0a 0x226c285404f860e 0x17141b284ab01a2)) (q (w 0x26341998b3f0822 0x16344b4897b137a 0x160c0278d3b030e 0x27fc5378727155e) (w 0x21944318ac71502 0x34601a8bd10dea 0x26c06c8155009d 0x7dc0ba818d034a)))) (q (q (q (w 0x1ccc691850501a2 0x15dc01a804105e2 0x13e54b84348083 0x18fa020c5170081) (w 0x296a04dccd91b56 0x146c02040d1992a 0x15e4009832e8083 0xd7c0d48613197a)) (q (w 0x4e16c805b04de 0x13a465e80c9074d 0xb64009805908f6 0xb840bd81868027) (w 0x16d422081558902 0x32f40648169103a 0x91422b847709d2 0xd8c09587130f56))) (q (q (w 0x1042bb80350026 0x34ec0c940c997da 0x322122c30702d3 0x10da064c6431872) (w 0x139448e8b0d02aa 0x115c1c68363006a 0x39a20aac71f0f56 0x13a212dcac31a76)) (q (w 0x96c01083cf02aa 0x12e438f85af0256 0x2b0c2bb82450192 0x1cfc4318a8110ca) (w 0x32601a86f110de 0x99c2d182130311 0xc1c0aac577006a 0x86a064c0c901ee))))) (q (q (q (q (w 0xe2c2bb812b040e 0x34ec54289ba81ef 0x2e9c0e8418985c2 0x1041eb8188840f) (w 0x3dc37888631502 0x3dc0b480350192 0xd437888631502 0x54426a41698192)) (q (w 0x5462bb84e309fa 0x84e2748cd90035 0x13a212dc15b02a6 0x9b438b809b09ae) (w 0x96c5ee8393085e 0x26e2bb803502a2 0x25a44c683651ca9 0x2e5c04d4151825a))) (q (q (w 0x15dc0b481510192 0x18cc4c64151806a 0x2a0469d812d12d2 0x26c01a86f110c6) (w 0x81a096c0c902d2 0x5840798075049a 0x13a42bc85b3002a 0x15c02a812d015e)) (q (w 0x2a042bb84e30436 0x5a404d86f110c6 0xf840a840558192 0x1545ee815b123a) (w 0x42a02bc03502d2 0x1e403a84c10882 0x324c705824d0e26 0x33640e889e510f2)))) (q (q (q (w 0x15e45d380151b56 0x1545ee805709d2 0x2a0402085770136 0x32401a86f110c6) (w 0x218c540824502d2 0x4a02ac51b0de2 0x4ac07b871f17da 0x343413940138aee)) (q (w 0x23444383d1054a 0x172c4168ce91552 0x2efc087820f0b9a 0x5bc67883d7076a) (w 0x4c1a58587098a 0x6340e781ad02ea 0x552009c51b034a 0x1cfc67940578136))) (q (q (w 0xfac44585bf04e6 0x31440b8809d19e2 0x15c26280731a76 0x6940e781ad02ea) (w 0x4940c683650582 0x104009851b006a 0x20b2009c03500aa 0x264118862b1766)) (q (w 0x6bc087820f0516 0x484053822105ba 0xd2c0b7800d03f2 0x1bac37381cf035a) (w 0x540d283070b0e 0x13846ce4057826a 0x1bac00681210656 0xc1c69d88871022)))))) (q (q (q (q (q (w 0x341a5816e801b 0x6940e781ad00ae 0x2f0a006c041060e 0xd0c11881af0362) (w 0x93c3df87b103d6 0x1c9c6348887110a 0x3409282c106ca 0x1bac18381350b0e)) (q (w 0x6340d280130dce 0x10401a8055039e 0x2a0469d804e801b 0x2bc65e82e90f76) (w 0x145c0064013831a 0x2f24453400d8a0a 0x15dc274857719ee 0x19bc1c94041801a))) (q (q (w 0x6c67b88a702a6 0x13e6918577006a 0xd9411e853707b5 0x1562c3898d190a) (w 0x348c17884db0e4e 0x2a0443287b1001a 0x15e01a86f510c6 0x340208cd9009e)) (q (w 0x13a466c804e8083 0xb041b2801318a2 0x6340d281250516 0x348c17885770082) (w 0xc1a009c035001a 0x3142020c01300ae 0x694092828b0582 0x4c1838041031a)))) (q (q (q (w 0xd40068d2305e2 0x36282851b0a2e 0x4e30581ed0c05 0xd6258812f08f9) (w 0xa7a020c3290036 0x1954504404f865a 0x1d665c8a4480af 0x87203cc8590005)) (q (w 0x11d415b408d8642 0x26e1ad890d076e 0x218a04ec00d1365 0x26c404e86f314ae) (w 0x340ce40a7801a 0xb5a053c0a70193 0xe5c1b380f3862e 0x42e080817a81ef))) (q (q (w 0x86a040c0810d29 0x10d419481290f56 0xe5c1b3831701ee 0x2914202412b9b72) (w 0x2340948278825b 0xca419687ab00b6 0x2e2096c367025a 0x1c70a82f3031e)) (q (w 0x3d400589390492 0x4b42c183c5076e 0x2e61b385c90446 0x36c07ac6290931) (w 0x32d406f8be70fae 0x34ec05c898b058e 0x26bc455867b1356 0x2bc44ff8a810d06))))) (q (q (q (q (w 0x36e1cb812c8173 0xf2421f82050241 0x2ea2090c3090fae 0x22ac370802d07a2) (w 0x14c40a283ae805b 0x3841b0817b0d66 0x1b7c26684cb00ae 0x1e7c06d802d0242)) (q (w 0x4ac45e84ab091a 0x1a1c342867b0446 0x2b0c2e4899b1156 0xb634189af09d6) (w 0x12640008df70215 0xb1c5828d8307d2 0x2e4275802d1316 0x2c2454089ff0e7e))) (q (q (w 0x2194435886310de 0x266c45586850df2 0x634189af0b92 0x2c124839d0ce5) (w 0xb6409683c5076e 0x7cc60e402d8446 0x21e461a8cb91cfe 0x2e62e480590cd6)) (q (w 0x4041a681150689 0xf542af876081b7 0x36c02384af0caa 0x1b842de8629087a) (w 0x11e3fe87e30f62 0xd3206dc42f091d 0x4e4561804700ae 0x2f9c24c80b901b6)))) (q (q (q (w 0x34ec1b3802d1316 0x218c4378a810e7e 0x1c1c4d586f110ca 0x22ac342867b0c4a) (w 0x1a0c4d785c91336 0x14c41a78184808f 0x10bc59b89668173 0x5ec05c813906f2)) (q (w 0x40a05cc8ab00ae 0x1af407184790832 0x35fc29e85470372 0x158429881850d36) (w 0x14f2070c7fd0f0a 0x10ec070814d027e 0x79c1fd8df702f6 0x2e436f85bf0b7a))) (q (q (w 0x2a8c5848abd0e7e 0x2b0c56387d310aa 0x2194435886d10de 0x1fcc03889390de2) (w 0x160c3f1877b0f3e 0x126420e84ab091a 0x1894383812b0e4e 0x266c45586870d0a)) (q (w 0x88c45e833f09d6 0x26bc2e48979005a 0x24e2016c67b0d06 0x22ac080817b0a22) (w 0x16f41fd841a80e3 0x1c4257805707aa 0x1a0c24c84ab0fe6 0x15e27586870d0a))))))) (q (q (q (q (q (q (w 0xc5c35281ff12cd 0x15c3938db902da 0x2a0439f802d1316 0x21bc56187b11612) (w 0x1bc4432886b10c6 0x26bc0008979008e 0x57a000c6831336 0xb671c8acf02fa)) (q (w 0x274053800d0001 0xca43178e668003 0x1a84005812f056e 0x88c09640478d46) (w 0x15e1b385c9008e 0x2a000c00114b5 0x85c0054071878a 0x1a8403880468173))) (q (q (w 0xcb410140478d46 0x4a412482410c82 0x88c06d800b071a 0x15c02383c5076e) (w 0x672023c5c906ce 0x296a000c00d0002 0x7e412e405782fe 0xb0c0f140db8642)) (q (w 0x38e5cb89aa81c3 0x26ac4d78b97008d 0x2740538683001a 0x5d2023c0c914b6) (w 0x36c50e409d8a4a 0x25c406dc2d103ba 0x1cfc5eb81c11306 0x21bc142828913fe)))) (q (q (q (w 0x2654378868b10c6 0x17242f1867b0c4a 0x4ec3eb410197ce 0x27fc16380df196a) (w 0x37c06d897881bf 0x19ec379886510c6 0x262c4b388ab0b92 0x4045f38499001a)) (q (w 0x25e206dc001014e 0x262c73f80df03ba 0xb8c379886510c6 0x4080849901b6) (w 0x2f9c05385c90cf6 0x2a2c69d800d1156 0x11e023800d1356 0x296c023800d1959))) (q (q (w 0x4dc2f240478192 0x29e2e4861103e6 0x36e1d789090759 0x6000850d008d) (w 0x348c000404783c2 0x9ec253832081bf 0x15426d410186ce 0x182c08040559502)) (q (w 0x1c9433d87330203 0x439380550b06 0x21943d880df1502 0x42e02386f510c6) (w 0x9dc26183c9092d 0x1c6c38b827b06c6 0x27fc4328ac70e66 0x154085836710c6))))) (q (q (q (q (w 0x1c94393867b0b06 0x1ec400080df17a2 0x1bd44318a8110ca 0x218c5408e47008e) (w 0x10d202ac00d0dea 0x10d2085c12f078a 0xaa08ac5b502e6 0x1eac25e83a30c16)) (q (w 0x1c0d088bd0e3a 0x172434b86630e66 0x1ccc1b380688057 0x4b669d89aa8257) (w 0x344318a810256 0x15602a86f30002 0x4ae6ac85bb0d15 0x4de281851101e1))) (q (q (w 0x3dc21a850d00da 0x2f7436d406d872e 0x4e41e181368273 0xc5c1cb80f7086a) (w 0x3de39981e106ce 0x1f5c04485370469 0x262c34782c70956 0x4aa09bc7b11362)) (q (w 0x2abc6dc81370dc2 0x2a044ff87250e4e 0x1abc2f1886510c6 0x3dc00689790de6) (w 0x37e06f80550002 0x1b61b3831700d9 0x37c07bc00d02c5 0x4ae6ac868a81bf)))) (q (q (q (w 0x4de54089ff1b72 0x1ccc03485f7002d 0x198c34b85c90c76 0xbda00bc00101be) (w 0x77c2f485e70112 0x17bc18583090956 0x4dc3928aaf1b72 0x27e44bc8a8113fe)) (q (w 0x1abc0068d2317a2 0x1b406f81e10c4a 0x3240008055002e 0x254433d8100802f) (w 0x1c9c63d87250b06 0x262c4b383651516 0x348c0f08733001a 0x1a940da85b080ab))) (q (q (w 0x2b1c3d88c531676 0x296c432868d0d1e 0x262c4b385bb0de6 0x15402388ab1362) (w 0x3dc000800d1a46 0xd741fc898a808f 0x340f089670056 0x25429b87ac8057)) (q (w 0x1a941a182e9036a 0x2cec3938c530356 0x348c4c582c106ca 0x189401589af189a) (w 0x2a0443287b1158e 0x1bd4437873f10c6 0xae00681e112ce 0xb041b282551675)))))) (q (q (q (q (q (w 0x5c015804680ab 0x6006819d0002 0x7400f8d891139 0x96417d400d8042) (w 0x160c1ef401785a6 0x412010c82d07ca 0xc1c027402b8d12 0x10d4097800a808f)) (q (w 0xcb4150404f89a2 0xb5401980f101d6 0x1a618b81810b92 0x13a036c4cf04d5) (w 0x1f2044c3170662 0x1a43088401078e 0x36cc28540698b92 0xcb415d407d839a))) (q (q (w 0xb5c196808c812b 0x37e02e874a8193 0x304078c3211439 0x2ae40b283fd03f2) (w 0x3de34b85c90c12 0x1024060878101e1 0x1c12078c45f095a 0x44db89671156)) (q (w 0x71411f84dc8203 0x67209cc00103ee 0x22e401a41018202 0x6ec6db413b8252) (w 0x15c427c811d0672 0x2f9c15f82c50c6a 0x2bc456389e71a16 0x17cc4328a9b195e)))) (q (q (q (w 0x288c4318a810bde 0x28a209fc6f110d6 0x5161c18a9f0296 0x15c20a8c59114c1) (w 0x4fc3718151028a 0x17cc4328a9b195e 0x21ac51188631502 0xfb420d413f8de2)) (q (w 0x202c28484b307a2 0x7f20a9c04b020a 0x24320aac381037a 0xc8431b824b0116) (w 0x2a04115415b87ae 0x57e00086f310c6 0x13fc24c8a991771 0x5a667181f502c7))) (q (q (w 0x176c3f782610c4d 0x182406a416d829a 0x35634b85c9097e 0x34f40b8c50512d1) (w 0x12b40608a1c82f7 0x17434b817b060e 0x218c4b881010c86 0x30600089750de6)) (q (w 0xc1c0b685b7177d 0x2cb43868ecf02f6 0x22744ba81010182 0x219454d8ac310c6) (w 0x121a060c0010de6 0x178435e82150832 0x219456182610552 0x1bcc4358aa310aa))))) (q (q (q (q (w 0x338c6dc848c8303 0x4442ac8181020a 0x1c340a688631502 0x194c37988651536) (w 0x1ab45e0418f95d2 0x6140b141ab80a6 0x14c67181639b72 0x2a6c44e89750ab2)) (q (w 0x2a04435885510ca 0x25ba0d7c00110c6 0xc1c767802102b6 0x1c341b1814d035e) (w 0x218c54d883d1502 0x2ba4379855710ca 0x25d408080c10ca6 0x144403540218002))) (q (q (w 0x218c540802109b6 0x360c095406b8de6 0x1224210804e8183 0x1a5413f8d5917a2) (w 0x19742e48105108e 0x178c321805d0c92 0x40418389ff1502 0x22e4042412b8cf6)) (q (w 0x5b40d7c5b71932 0x155c76784350252 0x19ec0958b2d0e1a 0x1c945578b3d0b06) (w 0x1ac18380530e4e 0x22744ba810112e2 0x2a6c561802112c2 0x1bcc4318a8110ca)))) (q (q (q (w 0x5340d5406b8002 0x2ba40c781ab8e1a 0x2a6c42a806b0ca6 0x2524379886510d6) (w 0x1ae000889d12ea 0x404379817b10c5 0x1fbc16f85da82f7 0x258c21a8129035e)) (q (w 0x2cb41b08d610aae 0x2abc2c1867b0256 0x27fc02987270e4a 0x2cf45618a9b1502) (w 0x25d4379886510c6 0xc1c4b88961113a 0x840bd80010202 0xc22095c06b040a))) (q (q (w 0x360c255879f087e 0x194c13087470dc2 0x218c5408ce313fe 0x4442ac81630de6) (w 0x2a04671886b10aa 0x2a6c386814d10c6 0x2ba432986f310ca 0x214026805a82c7)) (q (w 0xca419681290262 0x19ec16b8435009e 0x3b3c39285830b92 0x58c183872701a2) (w 0x218c54d8a810e1a 0x2ba4379855710ca 0x81409586af0ca6 0x2274010896100d6)))))))) (q (q (q (q (q (q (q (w 0x86000810112ea 0x1ae0a5814d05d9 0x2b0c563800d04bd 0x1b32006c865156e) (w 0x1bcc43180011a7a 0x3ba068c101010b 0x1dcc05a40ef9b72 0xbb41d882c50316)) (q (w 0x1140db82a718ca 0x4ae69e89be816b 0x1bcc068800d0041 0x1ae0358626801b) (w 0x1c92068c32d0c81 0x251c06580b30c62 0x2b844af88c704a6 0x276c28d80011352))) (q (q (w 0xb644318a810202 0x1bcc4328ac3019a 0x1c404640b38002 0x117c25680070126) (w 0x145c05940cb8d2e 0x3a9c59f40b38202 0x5ee4c382bf0e4e 0x2f406581c90166)) (q (w 0x2194080833d0c86 0x1cfc4ff8021019a 0x218c5408be710de 0x10d2059c0010de6) (w 0x22e409481610b4a 0xd8c5ab80cb015e 0x8ec49886e10392 0x1bcc06688650166)))) (q (q (q (w 0x844af8ae11386 0x4080833d060e 0x51400e86268167 0x16045e88a9f1452) (w 0x1a5c06584ad1d9e 0x17432f865d0b92 0x40419e83070c86 0x141401080b30e96)) (q (w 0x1aa00ec00d0202 0x2a7c32f865d158e 0x6ec1bd87e710ca 0x277c45f895b0de6) (w 0x40068021003a 0x172c65c8442803b 0x182c44982b1094e 0x44e1817b0167))) (q (q (w 0x1dc46538030817b 0x1ecc15780450092 0x7d41d682850afa 0x1c9c557800f0382) (w 0xb041b28a8b0e4a 0x3e00088c71332 0x261c2dd83330d15 0x270c05980bd17ce)) (q (w 0x27fc28280010bc6 0x1bcc43288631502 0xcf408583350a2e 0x8140078101060e) (w 0x3e010800d003a 0x2a018c5c90629 0xf141db8159077e 0x1a5c28280310b06))))) (q (q (q (q (w 0x40476785170bfa 0x145c08040318c16 0xcd428280b28093 0x2ce183833d0216) (w 0x141445c80bb0635 0x12406f85c90196 0xcf4018810b066a 0x182c08083070042)) (q (w 0x3e00e800d001e 0x42c00ec45f0be1 0x1c344f489950c86 0x1bcc4328a9b00fe) (w 0x4040068307067a 0x44ef802106f6 0x31cc4ed400f801e 0x19642ac8b2c8063))) (q (q (w 0x3c72980208177 0xf540c0802a817b 0x251c4d481490162 0x146c28b8b570922) (w 0x24c436f86e10d9a 0x74321823b18ee 0x384c5d1810b13b6 0xc1c010895f15c2)) (q (w 0x2b0c43186af118e 0xcf400786f310ca 0xae0008101001a 0x276c39d816b07c9) (w 0xca058c0010d5e 0x1544cc40338216 0x1ebc01980558002 0x18946718be700ce)))) (q (q (q (w 0x14344e18d690162 0x2b0c18380211352 0x219441e87b1158e 0x3c37988631502) (w 0xac080800d067a 0x401840338002 0x19041aa801a8063 0x7cc16c8c1d1972)) (q (w 0x190c0a18411130e 0x1540858417003a 0x2f9c03387a10f5e 0xc1c2f184eb19c6) (w 0x18944ff87b1158e 0x218c54080310b92 0xcf437988651586 0x1560008413040a))) (q (q (w 0x152058c0010d99 0xac01980b11ad2 0x218c54080210202 0x2f4007800d0de6) (w 0x3e1b78c7a801b 0x1a7a010c0011d2d 0x4463800f06da 0x2d407f8214801f)) (q (w 0xddc15389130052 0xa620f88450cc2 0xcf41cb80350869 0x2f9c6dc89c30326) (w 0x1abc00789990052 0x17cc2f7864312ea 0x2b8453a84670b72 0x431289d512be)))))) (q (q (q (q (q (w 0x2a0439f802109de 0x2b0c5638aa31446 0x2194435886310de 0x16e408086f30476) (w 0x3e000800d13aa 0x22745f38b3d0ae1 0x25244328ac310e2 0x288c4318a810be6)) (q (w 0x17a010c6f310d6 0x71c082802986fe 0xae37988631502 0x1f544b6802102e1) (w 0x86007800d0202 0x964ab8025165d 0x15c4246831903b5 0x32bc4a98be7165e))) (q (q (w 0x16e409f40339536 0xd418e893a806b 0x6ec28d8c23027a 0x1abc54d8caf0066) (w 0x14142dc85f30bde 0x21ac5118101004a 0x21bc39f88631502 0x219454d8ac315d6)) (q (w 0x2742012c00d0de6 0xac03540339ca6 0x2cd44ad81bb165e 0x9401982ef0bde) (w 0x2bac4318a81158e 0x219454d8caf1586 0x3c010800d0de6 0x86000814e801f)))) (q (q (q (w 0x47415f83370fad 0x288c43285b90122 0x1bcc43189ff10d6 0x17740a4808e804b) (w 0x646af82e7149a 0x16e446382c3036a 0x2f9c01240198002 0x21ac51185f30bde)) (q (w 0x16e437988631502 0x231c35780190d9a 0x21945638ac312ea 0x13bc00086250de6) (w 0x3c10281010042 0x66000800d13aa 0x16e42f98db90ae1 0x9654d8cb10043))) (q (q (w 0x2194012837500bd 0x218c540886b1446 0x9842ed40258de6 0x1c1201ac65f0e1a) (w 0x64006896d116e 0xdfc0438a9e80ab 0x1c8406d405f827a 0x1cfc02f8d5d167a)) (q (w 0x2b0c54d803510de 0x17bc4328b350b72 0x218c540886b1446 0x1abc102806b8de6) (w 0x1bcc4328ac315d6 0x64007800d00aa 0x53419386c680ab 0x2aac38687ef036a))))) (q (q (q (q (w 0x2b0c3298ae905ca 0x1bcc4328a9b195e 0x2bac019806b0b72 0x30bc37988651586) (w 0x3c102801900aa 0x102006c001001a 0xc4a007c4230cca 0x197c0f24019860e)) (q (w 0x10600089988067 0x19e202ac00112bd 0x41cc40878002 0x24600089c2811f) (w 0x2752058c0011351 0x44ef40b58002 0x32e00089b6817b 0x712066c001128d))) (q (q (w 0x44c340db8002 0x3fe00089da81bf 0x231a08ec00104a1 0x4741413f8002) (w 0x51600082688287 0x22320a4c0011a7d 0x41cd414f8002 0x5ae00081c882c3)) (q (w 0x10a0b8c0010729 0x407340438002 0x5ee0008e1a81cf 0x27a0c0c0010539) (w 0x4056409f8002 0x60008500815b 0x54a0c9c45b1801 0xb0c6db88711902)))) (q (q (q (w 0x34c348882b0fea 0x2e443268b5f084a 0x36c11f8175007a 0x13142c381bb0b72) (w 0x34e0d281ad07e6 0xa140dd81bd0631 0x1c9424e81f50afa 0x1f7444287271b1e)) (q (w 0x40203fc2c100fe 0x114405c41538a0a 0x64a05cc10b0276 0x1f7441a88850556) (w 0x10a451d809f036a 0x14056815503fa 0x63411f810f041e 0x340b780db0506))) (q (q (w 0xc1c19e80b8813f 0x2d7c34980e0815b 0xed41f98b9109be 0x145c1fb8175035a) (w 0x5bc0c682050a36 0x2b42628587060a 0x145c06940b9834a 0x16e405c824f0a36)) (q (w 0x49404f80ad02de 0x63414186af00fe 0x54c080823f01b6 0x317406e409f801a) (w 0x97c26387cb16d6 0x27c0fb82bf0b86 0x5bc2dc8153034a 0x340c680db047e))))))) (q (q (q (q (q (q (w 0x40402480b2813f 0x83c21488851a76 0x27c28281a506ba 0xa0c357807f024a) (w 0x40411f80db031a 0x1e8c5d54049801a 0x74c28d8d3d02ea 0x35465c81ad183a)) (q (w 0x172434b80ad0c72 0x6ec3f38643021e 0x14140d28049049e 0x1abc03f81250202) (w 0x8fc06d818d0506 0xf9a024c09f001a 0x1fe11f80db0bf2 0x1a743ee83b900f1))) (q (q (w 0x83c14585d90852 0x6d4030807f021e 0x127441787cb0c16 0xf9c14c825f049e) (w 0x1240fb8139057e 0x63411f809f0bc6 0x12600680db0506 0x5d40d68d01044d)) (q (w 0x5a411f851b0a2e 0x21fc39f887d10aa 0x20bc3df88751502 0x7f40da89f510f6) (w 0x36c14181cf0ca6 0x124080800d031a 0x1084211805a801b 0x193c6b681048093)))) (q (q (q (w 0x26ec48389bc80f3 0x268c55f894080ff 0x2b60fa8698813f 0x22059c1f117e9) (w 0x34ec0484009873e 0x34e18b84468173 0x37608584510015 0x1752070c24306d1)) (q (w 0x98a05dc1110176 0x19642578b2d08ca 0x1c341308c408203 0x260a09cc65b0552) (w 0x54e4df89430622 0x218c54084990e49 0x4060808151030a 0x4042c580fd0e1d))) (q (q (w 0x219454d8139007a 0x21b455e886b1546 0x34c22a40fd8df6 0x34e18b839706d2) (w 0xd12080c24101b9 0x37208bc559022e 0xb8c00641398642 0x2294357806a82a3)) (q (w 0x12a2000c0011322 0x14144c541558676 0x1c9c1b580ac82d3 0x17bc2f98169004a) (w 0x288c540873f15d6 0x21ac431886f1586 0x13ac2dc86f310ca 0x32a056c505135e))))) (q (q (q (q (w 0x1a62056c0ad0a0a 0x1c9c6ac8aaf1b06 0x5a61638a8113fe 0x2a420c6c6c70e19) (w 0x3ea0c9c6fb1402 0x83410585dd107e 0x146c49b8107162a 0x2a7c0a581db028e)) (q (w 0x12ac09e87e906fe 0x2b44c6800117ce 0x1cfc4368abd166a 0x2a6c01a8aeb10de) (w 0x17cc2f788651586 0x2a042dc886b1446 0x1aa2000c6f310c6 0x4f207dc36b03ea))) (q (q (w 0x9407d8be7167a 0x21bc39f8001004b 0x2b0c54d803515d6 0x21ac51185ef10ca) (w 0x1bcc4318a810b72 0x4012898a8003 0x1cfc57580350bde 0x2b0c54d8a231502)) (q (w 0x2194435886310de 0x189a000c5b90de6 0x32c46b08d3b0cba 0x218c59e8a9b1502) (w 0x963798a9d10ca 0x445b89911376 0xb3c2844001815a 0xca42c4857881f7)))) (q (q (q (w 0xc1c19e8019065a 0x5240658019801a 0x1c9c39280b90b06 0x437988631502) (w 0x27c4ac4001815a 0x2b60b985b4813f 0x41e00685d31325 0x29600683250149)) (q (w 0x340f9832503dd 0x143407180f6828f 0x35844c540f78a2e 0x1bd44328a9b0293) (w 0x145c07b805d0297 0x324c0b240f78002 0xad434b85c90c76 0x12fc0008609051a))) (q (q (w 0x6be28b814a82cb 0x5960b281b180ba 0xa243458be71355 0x218c02189ff02ae) (w 0x2a2c37a8c050e4a 0x178c31283710a4a 0x145c07b86af0002 0x190c0d740438c86)) (q (w 0x3540d8415782ca 0x41a06ac00102ae 0x41e54d805d1ac2 0x2194083804301a9) (w 0x8b429282590dea 0x430480f702ae 0xdcc4d94043801a 0x164211824681ab)))))) (q (q (q (q (q (w 0x262a07bc3070b92 0x80404740d581aa 0x41e0ff800c811f 0x1bcc43186530255) (w 0x3419280a682af 0x10c01289be814f 0x145c6ee88ab0ca6 0x145c0a580430a1a)) (q (w 0x10e28a8068804b 0xcb430581a7147d 0x239c14082db02ee 0xc5c34b85c9020e) (w 0xb1c0604069801a 0x52e0d386048183 0x1bc0f882971925 0x32e413a8013004e))) (q (q (w 0x172431c863b095a 0x1a600680690d2e 0x7441de8c93004d 0x31c21084e91a8e) (w 0xc1c03488b90cce 0x10d2013c00d0d2e 0x3ac21981830b5a 0x32442538e370662)) (q (w 0x172418b8afd02ee 0xc52034c60b0d2e 0x218c54087270b06 0x182c1d080690dea) (w 0x1a5c2e4802506ba 0x2a5c00c40698002 0x3ae37988631502 0x42e484ad0b09)))) (q (q (q (w 0x2542c24165801a 0x172418b8165150e 0x401280eb0d2e 0x940784095801a) (w 0x52c0008697012a 0x172431c863b1972 0x403480250d2e 0x190c0a44069812a)) (q (w 0x21940758a9b00d2 0xb400640698de6 0x1c9c2c18114805b 0xc1c07b84c10a36) (w 0x358204ac45f023a 0x1bcc4328a9b17f2 0x404a80eb9316 0x186c2ab88631502))) (q (q (w 0x9437988651536 0x11a4056409580d2 0x160c26884350a36 0x3ac08e83070e4e) (w 0x2a0430d8557012a 0x1bcc43288631536 0x25ea034c02500d2 0x58c4bb40958182)) (q (w 0x34ec45740c1914a 0x218c54080c106e6 0x22940c740c18de6 0x3c63298c3881d7) (w 0x3de55780530855 0xeac24982850101 0x36e438487250e4e 0x189400085e3154a))))) (q (q (q (q (w 0x1cfc4318a810d5e 0x14144c58d6110de 0x1a437988651536 0x34ec04a898c8103) (w 0x42f18a8113fe 0x1894000835d13f2 0x34f44c640958d5e 0x254c1b580f6822b)) (q (w 0x146c0c385df1a7a 0x2a745408db90ab2 0x219454d8863022a 0x21bc39f886d157a) (w 0x1a404080950de6 0x41407d8116812b 0x38a07bc55b0ab2 0x2060348081012a))) (q (q (w 0x30204ac8ab01a9 0x14140958205005a 0x1bcc0348863012a 0x960008081004a) (w 0xdcc01280eb1299 0x2b0c431812b01e2 0x1bcc43280950a0a 0x5b2012c08100d2)) (q (w 0x1c345ec80698b76 0x21945618a9b1872 0x9402e86f3165a 0x3bc1be80788103) (w 0x2a0461c870d17b2 0x218c2ad8ac31536 0x1743798b2d10ca 0x32012c081004a)))) (q (q (q (w 0x36e405d4079971a 0x37c0c981688103 0x9428b80ca812b 0xc94117808e8177) (w 0x23e006860b0c2a 0x13b42f5803b13cd 0x15401e8347140e 0x2445f384ff011e)) (q (w 0x1abc09f80010a0a 0x2abc393886b1612 0x2a0439280ff0d1e 0x33402086f310c6) (w 0x254012833d0a36 0x5ac28d80cd007e 0x2a0439385830032 0x10405886f310c6))) (q (q (w 0x141405c403b804a 0x1bcc4318a810076 0x9406580250176 0x23e18381068077) (w 0x2a0401880010196 0xec05e86f310c6 0x4cc0764095804a 0x2b3c07482db007e)) (q (w 0x306006832503e6 0x15406682ad03d1 0x1c9433d80c10a22 0x36e403387a10172) (w 0x178c18280950222 0x338c4358aa30002 0x2c437988631502 0x9401d80bd0176))))))))) (q (q (q (q (q (q (q (q (w 0x95c0228cb6812b 0xb1c017819b0472 0x132c0cd8348805f 0x1ebc01781210a6e) (w 0x19c25587890f42 0x360c557867b083a 0x1c9c3928bd7196a 0x25406f82c718e6)) (q (w 0x1ec454089ff19c6 0x4379886510c6 0x2f405d8041027e 0x62a000c0250076) (w 0x96031828918fe 0x32017c3b700e1 0xe46ff403b8156 0x39d46e7817d0c02))) (q (q (w 0x51c0f98e39159e 0xe600682d10c16 0x422020c02f0869 0x3406286d302f6) (w 0x18e07888be808b 0x12ea033c18f12a1 0x9e42e88d350cca 0x70c16e40718496)) (q (w 0x4ec0384095801a 0xe5c0794071801a 0x37419486ca8157 0xda400dc3210036) (w 0xb4c0cf813b00e2 0x13640b640b9801a 0x2a6c36280bb9872 0x301437888651586)))) (q (q (q (w 0x35628d80ca818b 0x26aa02fc05300bd 0x146c071cd3b0a22 0x3a637888631502) (w 0xfc2075c37f0279 0x1c400d40e181c2 0x6e00682d30276 0x1b141b1813b01c2)) (q (w 0x150c0154071953e 0x22ac4a889af0412 0x2ec38640e18ab2 0x155c00d805d1536) (w 0x1bcc4328ac30002 0x219454d800100e2 0x3aa038c00d0de6 0x3b64d780eb9b72))) (q (q (w 0x218c54080e300e1 0x1c606a851b0de6 0x32071c3690035 0x70c00640f1864a) (w 0x3ee17c800c81e7 0x32083c2f50019 0xb4c0064109870a 0x45617e800c8223)) (q (w 0x3208bc3030019 0x5440df41218602 0x4ce168800c8257 0x32063c0c70019) (w 0x3524006413d955a 0x52669a800c828f 0x320a5ce190019 0x2b3c00641659c72))))) (q (q (q (q (w 0x5ae2e9800c82d3 0x320bbc2190019 0x22b4006417b8572 0x61e0a882de8307) (w 0x32051c0a30019 0x54405b418b87e2 0x546231800c816f 0x320c9c48b0019)) (q (w 0x3814006406f80de 0x67e3b2800c8337 0x320d3c2930019 0xd4400641af9d7a) (w 0x59e0b3800c8363 0x320dac4f50019 0x89400640f981f2 0x6e6264800c836f))) (q (q (w 0x320ddc4150019 0x2a400641bd851e 0x5e00b800c8153 0x1282006c06d0019) (w 0xc1c376406d8ba2 0x740a141bf8222 0xc1c109401d8c86 0x3920e0c1770092)) (q (w 0x34c121810900da 0x50e08886430286 0x2020e1c16312f1 0x20637988631502) (w 0x716038851b029d 0x1c9204ac0950271 0x1c2c2ab809502fe 0x21944318a9b1502)))) (q (q (q (w 0xe741cf86f1003a 0x428d807102ca 0x146c5fc4095838a 0x1c44d9417f80e2) (w 0x4ac2f040718a36 0x1b1c24c84650f2a 0x1c34029872517ce 0x2a6c54089ff06c2)) (q (w 0x2cb443288631586 0x22ac4d589790df2 0x254102851b0a22 0x6aa04ac07102fe) (w 0x21944358a9b10aa 0x22ac4a886f3165a 0x194c03880950a36 0xc32038c0e900e2))) (q (q (w 0x279c6b18689087e 0x21ac42a8ac310d2 0x1c341be886313fe 0x25637c88651536) (w 0x2038c07101a9 0x22fc03540b98172 0x17410280b913a2 0x3a669e89ba81ab)) (q (w 0x2b0c575850500d6 0x814379886510c6 0x1aa06ac65301aa 0x218c56180e915d6) (w 0x1abc05c86f310ca 0x4020bfc505040a 0xc1c4718be10262 0x16d2080c0010222)))))) (q (q (q (q (q (w 0x1dc4fd84b5103a 0xf7422283cd081e 0x145c06381b900b6 0x6dc0cf81150376) (w 0x1c4000811101e2 0x58404a8152818f 0x4143cb879f018e 0x13142ac837d039a)) (q (w 0x2b0c5788aeb0202 0x534432886306c6 0x2cb43798c050aae 0x1c40bf8171023a) (w 0x25628280d5040a 0x1d540b684c500fd 0x176c0c381950332 0x1c340a687ef006a))) (q (q (w 0x2b0c54d8a2315d6 0x2cb4432886b10c6 0x81404a8bcf0de6 0xa6a03fc50501aa) (w 0x65c3aa84c50a66 0x176c01a81870332 0x26ba01ac55b0ab2 0x21945618aeb00d6)) (q (w 0x1abc03f82050de2 0x2560a1800080d7 0xe5c03680f90191 0xd8c2ab80890492) (w 0xc5c04a8c050e16 0x219454d80010222 0x1ac0a740958de6 0xd4362406b80fe)))) (q (q (q (w 0x6cc0de403580ba 0x3c09d81490316 0xaa007c111060e 0x2a6c2ac85ef00a6) (w 0x21945618aeb1502 0x3c379886301d2 0xae000850500d6 0x2cb454f826501d5)) (q (w 0x2a044358a230056 0x3a44328ac315d6 0x1ac00786f310c6 0x28a015c0010a0a) (w 0x90c0c5407f8cca 0x4ec06980a38212 0x99407640c78002 0x31c0708b2d153e))) (q (q (w 0x2b0c5118a8115d6 0x1bcc432886b10c6 0xda2063c02b00d6 0x6e09d801b0146) (w 0x38408f40a38002 0x26bc4a889ab166a 0x219443188ab1272 0x31c0518c270de2)) (q (w 0x189403580710056 0x2ac02680c88057 0x1b42ab80e50112 0x50c0848243165a) (w 0x44418b80d3072e 0x17a036c02b0002 0x21ac51188651536 0x21bc39f88631502))))) (q (q (q (q (w 0x2f9c4328ac315d6 0x5c437888631502 0x20a02fc02b00da 0x255c3298d6901fa) (w 0x21ac42a805f13a2 0x2bac54d88631502 0x5c437888651586 0x1ac036807101ce)) (q (w 0x2a040c4405f8056 0xac37988630a0a 0xae015814f00be 0x21945618aeb02d9) (w 0x17437b8b2d180a 0x273a02fc02b179e 0x2a04082802101de 0x156c1be801f1446))) (q (q (w 0x219443588630ab2 0x1bdc5968c050e8e 0x17c0158bcf00ba 0x172c09881c0803f) (w 0x4440df800d035e 0x36404f4021899e 0x1c44a089bd1302 0x21945618c3900d2)) (q (w 0x2e4007402b8de2 0x4ac03e400f8002 0x1b8416482cb1902 0xa4459e81370f32) (w 0x177c4bd899d00a6 0x2a6c55e85171a7a 0x2194431886d1586 0x1c4102835d0de6)))) (q (q (q (w 0x168431286af0bc6 0x3c0008111003e 0x6d403a878080bf 0x1a608885a10b92) (w 0x72c0378445028d 0x44431c8093034e 0x1fc03882590002 0x17c28b806904b2)) (q (w 0x172434b81a100e2 0x1f202fc001003e 0xb2c4cd8c81030e 0x4dc1b886e10592) (w 0x25e40968053167a 0x8141ae85df0172 0x2b0c31286af0bc6 0x218c54088651536))) (q (q (w 0x17c378886d157a 0x38a034c071003e 0x42e486970342 0x192c620406b803e) (w 0x1dd40eb80b70bae 0xf401981cd1012 0x94345406d8cba 0x1dd405b83a90e4a)) (q (w 0x15640c281cd0f1e 0xa4036870b0e1a 0x26ac1b8899b007a 0x254469e80531b72) (w 0x1a42ef806b1272 0x2a8c5848a81157a 0x21ac431886d1536 0x189402f86f110ca))))))) (q (q (q (q (q (q (w 0x1abc00f85e300e2 0x7c4197800a804b 0x32e400986030262 0x1c9c2c182d7086a) (w 0x42c43183351502 0x145c19e80210de2 0x7c3058001060e 0x3bc69e89bc80bf)) (q (w 0x1a61be81051502 0x30e4362855b0ab2 0x218c6028ac31536 0x1414035c6f110ca) (w 0x17e012805d00be 0x6c42e5813100f5 0x1b61838079035e 0x2bc00685170055))) (q (q (w 0x4440368259022a 0x2cb42ab801f0002 0x219454d870d06c6 0x174038805f0de6) (w 0x1414034400d804a 0x1c340a6800d0ab2 0x218c5618a9b1872 0x1743798b2d10ca)) (q (w 0x2b0c05d400d804a 0x17400680c48057 0x3bc082405f804a 0x17c2ac837d1362) (w 0x2a0461c86c5029a 0x21944318ac31536 0x17400686f1180a 0x17240df400d804a)))) (q (q (q (w 0x17e00f8001004b 0xf5a034c00d02ad 0x20203ac0f1036e 0x54c03cc37d19c6) (w 0x2bc42ad80630e1a 0x2cb45618a9b1502 0x1d4379886510c6 0x1684006807100d2)) (q (w 0x17c0008111003e 0x63c0b1894a80d3 0x2b0c578806302a6 0x1c4379886510c6) (w 0x41c0d4407b801a 0x7e4279808b024e 0x172403881b50496 0x1ec00081110b42))) (q (q (w 0x4442d0805f00d2 0x8202fc01f0002 0x522010c0010a0e 0x1b45df81930846) (w 0x2492034c30701e2 0x10d40b985b50a2e 0xc1c393858305ae 0x2a0402e8b2d0aae)) (q (w 0x47403886f310c6 0x1aa03dc05f001a 0x141403d805f00ba 0x2c20382bc80bf) (w 0x5a40b28b510012 0x2a04000811101e2 0x2600f86f110c6 0x18c04a81c31365))))) (q (q (q (q (w 0x17c37888651586 0x260048205001a 0x15a015c05d0055 0x2602f800d0012) (w 0x15e03880a70345 0x27a41b180a9022d 0xe7c6fe8b1900ae 0x5a40b280a500a2)) (q (w 0x1c4000811101e2 0x3cc0f6855c80af 0x37202ec5c90222 0xda4064406b8aae) (w 0x5e4614824300f7 0x1c0358a9f06c6 0x15c0888643003a 0x1bc44328a9b0012))) (q (q (w 0x174190800d00be 0x190203ec001003e 0x37412482410816 0x155c0648c29082e) (w 0x1f4602870b06c6 0x219454d81110642 0x7c02e85c90de2 0xa403c407d8002)) (q (w 0x1f45fc8153180a 0x18c4318af11502 0x2a6c00480571586 0x3402f86f110ca) (w 0x1b12014c071003e 0x3401489e90056 0x17c37888651536 0xac26c80348057)))) (q (q (q (w 0x218c10280090052 0x219441e8a9b1586 0x2a7a004c05f0de2 0x139c1b1832100d6) (w 0x1c097839f027a 0x400f8643003a 0x30141b1815a8053 0xa6000801f0052)) (q (w 0xc84194814904f1 0x190c2ab806b093e 0xa840ae847e8057 0x90c19080c90336) (w 0xd8c0bc8c2904f2 0x117c097802b153e 0x444321801d000e 0x96400f85c90002))) (q (q (w 0x24038800d0052 0xca40a58086803b 0x13c16b8843000e 0xae0008071086a) (w 0x924120840b017d 0x4088802b01ba 0x8c08a402b8aae 0x1c2c1b1802b0642)) (q (w 0xa412c801d180a 0x2a6c00680010222 0x7c02f86f110ca 0x26ca00ec00900e2) (w 0x18c00e802380ce 0x17c37888651586 0x2b200ec009001a 0x249421a8029823a)))))) (q (q (q (q (q (w 0xc5c28683970156 0x102015c55700e2 0x114a01ac1110482 0x11b424a842d0322) (w 0x10616b8029124a 0xbc0fd839d0645 0x42c01a80510082 0x42ab80710222)) (q (w 0x106088809a806b 0xa4486849b04b9 0x104028840317de 0xd4373832103f2) (w 0xac000855700e2 0xd8c0048001002e 0x74362800d13d2 0x17c37888651536))) (q (q (w 0x240118071003e 0x1bc44328ac300c6 0x214004c00d00be 0x2d1407f400d801e) (w 0x3e00480b5001a 0xb2c0588d050005 0xc3c28b868f0592 0x37c52d80d9143e)) (q (w 0x4fc000820500d2 0x2bc44ff85e301fe 0x8404886f110c6 0x24066800f001a) (w 0x3414360400380e2 0x2abc058868f0596 0x296c06c81d5143e 0xcf403680df0a2e)))) (q (q (q (w 0x2bc45f3800300aa 0x1bc44318a8113fe 0x4fc00080210122 0x3407f8071019a) (w 0x24042800f0012 0xc004815e8007 0x2445cb8024801b 0x3400081110b42)) (q (w 0x218c54080310012 0x2400180bd0de6 0x303a000c0090196 0xe09e83590252) (w 0x2621183d305ad 0xe0a481110005 0x90409e8ab10869 0x406d400d8222))) (q (q (w 0x5e000823e801f 0x3c087800515ed 0xdc768401d8002 0x5c1b587271bca) (w 0x160c00c401f801e 0x14140d281ad003e 0x740b785170002 0x3da00cc001024a)) (q (w 0x20443d88517089a 0xb3444388850cbe 0x314469d8de51da2 0x6428281a50b0e) (w 0x4941b5816f0b72 0x67400b800f0002 0x347c6b040198002 0x1cfc215401d801e))))) (q (q (q (q (w 0x4282819c803f 0xb2c029810c8043 0x14cc3b48a9b094a 0x8e44388850ab6) (w 0x117454d80530319 0x1c944668387110a 0x6c107810f000a 0x5c00c816f0b72)) (q (w 0x13fa002c001001e 0x6940198019876a 0x4007801702ea 0x69426280188053) (w 0x69200cc00102ea 0x62015c00107b2 0x5c2ad8559030a 0xdfc0144019801e))) (q (q (w 0x1a4c00c870b0e1e 0x14c0d284c50d22 0xa6000800f0056 0x2dac56c85170359) (w 0x146c01488c5110e 0x140b78001034a 0x40ce80010042 0x3c401d8038800b)) (q (w 0x145c0134021800a 0x2a6c44383f51a76 0x69454887c90f96 0x1401081f70a0a) (w 0x3c092851b02ea 0x8cc00f40218002 0x21fc346859107aa 0x2bdc6f2801d10fa)))) (q (q (q (w 0x83c087828b07ea 0x4007801706d6 0x14c2ac842a803b 0x1f6c06b8ed107de) (w 0x2842c3807310ea 0x69400e808f1a7a 0x1428b81ad0a0a 0x84127851b02ea)) (q (w 0x3c00b812506d6 0x504313401d8002 0x2a945f88d3b0cba 0x1ec44438d6100a6) (w 0x2a443e487cb1536 0x740fb8505034a 0x146c0ba812506d6 0x76000800f002e))) (q (q (w 0x1084098817700b5 0x1b40d885cb0846 0xc1c04781bf035e 0x160c004808c803f) (w 0xc1c1b1814902b2 0xef42744009801e 0x2cc114827101f6 0xcbc00582b303e2)) (q (w 0x14305833d060e 0x24098800c8017 0x128c16b4009860e 0x3cc0098be91972) (w 0x6c087800b0012 0xc1c19e810b066a 0x4002801f0a2e 0x1840ec82728017)))))))) (q (q (q (q (q (w 0x754503847117ce 0x203c4428103061e 0x5ac3bf87c90fee 0x2c1278259007a) (w 0x36428b81ad007e 0x141410781f7034a 0x5d4002801b003e 0x400e81110a36)) (q (w 0xa8c0b4400b801e 0x21f41b18180801b 0x23cc0e588310242 0x13a42bc83cf00b2) (w 0x2e3a009c001026a 0x16a45c0818302f6 0x4c2ab85750b56 0x161c08881b10b96))) (q (q (w 0x2c28281a5001a 0x4d41eb810f041e 0x4007801d000a 0x3600e8135177e) (w 0xe7c03983e91c95 0x1e02009c00503f2 0x48c03b867b0812 0x4c5f780cf0022)) (q (w 0x14140d2800d002a 0x7428d80050a2e 0x692002c0010016 0x146c0ba8505081a) (w 0x400281f70016 0x73a002c001033a 0x512005c0050002 0x3a006c0050002)))) (q (q (q (w 0x272008c00b0ca6 0x209c43d87cb143e 0x6940fb8125012e 0x400680a70086) (w 0x122009c00b001e 0x1bc098800902ee 0x1740ce800d008e 0x400880a70026)) (q (w 0x3040164009801a 0x5a40b2817d082e 0x10d2004c00d0012 0x1dbc2c18113067a) (w 0x49400883071bca 0x674007800103ee 0x59a004c0010012 0x34004805d0642))) (q (q (w 0x39940228e008013 0x105c73a83a50182 0x3c40be8535036e 0x29c0b4816503e6) (w 0x1512009c00d0266 0x379408c811b01ea 0x2c00b8af70ede 0x4c0fb8097001e)) (q (w 0x409280090022 0x672009c001033a 0x56006800100ea 0x69428d840d02e9) (w 0x540fb81110b42 0x3400080090026 0x93a004c001033a 0x409280090f7a))))) (w 0x94009c00b001e 0x15801a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,1058458075370315866),(2,241),(3,1062978720179380399),(4,1925289),(5,112),(6,230),(7,124),(8,109),(9,1925306),(10,15772328026),(11,5),(12,64683139578465866909859884),(15,1040448624461799514),(17,7768472395550792772855097677242372),(23,14966702170),(37,1842014031989407748),(38,71637525696214962529476771),(41,25502392365),(50,37783101250504018629042180),(61,71032583202586928683958362),(67,131957301805228),(76,131957099790447),(97,4169459615997104939049),(104,8781708649256080195674),(110,8670960622022782468186),(136,1532083),(145,60479247147030),(146,12483231802),(152,873801142919979098),(156,8670960609377526235226),(168,954879131828650136),(170,71939757236698559762972762),(172,68726725263420),(180,127005875314838),(188,6936818044912614621354),(206,1736824),(210,14362280022),(214,13422755912),(217,11476992165),(251,12214796342),(263,15704457322),(264,1823999633479925764),(271,92367030722667),(288,846779546229661850),(295,11275272232),(300,101717040758936),(323,927846539149631608),(325,15704457315),(387,14295916634),(404,129206375243866),(414,14832803930),(416,948299853193923863182257569851),(425,14832738394),(480,7584178250),(523,131407411994782),(549,8117423179728046776410),(565,508966137359884361),(720,1058472920455225522),(825,71939757254703061325463722),(895,68727060529193),(926,210563725279268),(1054,3416427),(1126,68726859595868),(1268,1711499815500619836),(1275,1071985916682657955),(1313,1630365194897940522),(1330,62129789829200),(1357,3416445),(1403,68726859595835),(1533,563012083210747952),(1593,25636511851),(1624,208915598368813),(1784,68726725263452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2473765 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x19cc4fb82490271 0xc1a981110b92 0xd8c225401b801a 0x6c33d841717f6) (w 0x93c156800306a6 0x34005800f0012 0x12dc0aa40038002 0xa1c01783ff0d42)) (q (w 0x6e000800d073a 0x4c4194804d010d 0x92412080d10c82 0x1408885c9000e) (w 0x1e00686a3001a 0x92c12c815100f5 0x5e429281b30486 0x1bfc1b18007005e))) (q (q (w 0x93c00a80030036 0x3c00981110012 0x192001c0010016 0x93c2d081a50b0e) (w 0x104c00981110012 0x3c000800d0006 0x40ce80170016 0x1bfc1b180068007)) (q (w 0x93c183833d01ba 0x4005800f0012 0x1e0008013033a 0x1a1c1be851b0031) (w 0x11ac0618df102b2 0x93c2d081a50b0e 0x4c08886530012 0x3c0038003035a)))) (q (q (q (w 0x67400680010016 0x410740038002 0x26457b40078006 0x140008003024a) (w 0x672004c011001e 0x340008009003e 0x1c10f800a8013 0x48c0d240138002)) (q (w 0x5a406780990a0a 0x3400080090026 0x40ce80050006 0x10e42418a648013) (w 0x32c41ba804b1002 0x2a6c1dd845d13d2 0x22141a088cd0782 0x14145809918e6))) (q (q (w 0x440058001000e 0x36001800f002e 0x9fc11b81970e79 0x8c410881790f5e) (w 0x27a4521836306fe 0x117454d883d00a6 0x1c9446683c1110a 0xa2c00681250222)) (q (w 0x4400580090132 0x140078017000e 0xf02006c0010006 0xa2c39288cd0046) (w 0x3400481f70132 0x2c0078017000e 0x1400180010022 0x0))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h42 h44 h48 h50 h52 h58 h59 h61 h63 h64 h108 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473765 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R u1 Z15 1),(R u1 Z15 1)⟩,Z948,Z1780,(R Z2644 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3880,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1113 7),Z1958,Z2810⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3973,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1320 u122 122),Z2209,(R u108 Z3097 108)⟩,⟨⟨(R u71 Z732 71),Z4072,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,Z2374,Z3437⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3750,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z992,(R (R Z1825 u44 44) u52 52),(R Z2697 u114 114)⟩,⟨⟨(R u65 Z399 65),Z3909,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,(R u71 Z2000 71),Z2844⟩,⟨⟨Z609,Z3996,Z609,Z609⟩,(R Z1373 u123 123),(R u108 Z2265 108),(R Z3210 u122 122)⟩,⟨⟨(R u65 Z821 65),Z4107,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1582 u96 96) u127 127),(R u112 (R u108 Z2466 108) 112),Z3505⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3810,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1037,Z1881,(R Z2752 u125 125)⟩,⟨⟨Z457,Z3932,Z457,Z457⟩,(R u57 Z1223 57),Z2060,Z2887⟩,⟨⟨(R u6 Z642 6),Z4027,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1433,Z2304,Z3321⟩,⟨⟨Z872,Z4129,Z872,Z872⟩,(R u65 Z1676 65),(R u57 Z2499 57),Z3568⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3854,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u6 Z1074 6),(R u6 Z1920 6),Z2777⟩,⟨⟨Z496,Z3951,Z496,Z496⟩,(R u121 Z1261 121),Z2112,(R u57 Z2927 57)⟩,⟨⟨Z682,Z4048,Z682,Z682⟩,(R Z1480 u125 125),(R (R Z2355 u42 42) u48 48),Z3380⟩,⟨⟨Z916,Z4165,Z916,Z916⟩,(R Z1742 u114 114),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,Z1794,Z2679⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3884,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1129 7),(R u7 Z1968 7),(R u63 Z2817 63)⟩,⟨⟨(R u108 Z557 108),Z3980,(R u108 Z557 108),(R u108 Z557 108)⟩,(R (R (R Z1344 u28 28) u31 31) u59 59),(R u108 Z2252 108),Z3178⟩,⟨⟨(R u32 Z751 32),Z4078,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1514,Z2395,Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3763,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1000,Z1837,(R Z2721 u61 61)⟩,⟨⟨(R u65 Z411 65),Z3916,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1176,Z2005,(R Z2856 u127 127)⟩,⟨⟨Z616,Z4005,Z616,Z616⟩,Z1405,(R u108 Z2269 108),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4111,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1601 32),(R u112 (R u108 Z2472 108) 112),Z3517⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3823,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1045,Z1889,(R u50 Z2758 50)⟩,⟨⟨Z468,Z3936,Z468,Z468⟩,(R u57 Z1231 57),(R u57 Z2080 57),Z2892⟩,⟨⟨(R u6 Z650 6),Z4032,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1454 u31 31) u61 61),Z2315,Z3328⟩,⟨⟨Z892,Z4136,Z892,Z892⟩,(R u65 Z1684 65),(R u121 Z2525 121),Z3574⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3861,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1086 70),(R u6 Z1925 6),Z2787⟩,⟨⟨Z510,(R Z3957 u42 42),Z510,Z510⟩,(R (R Z1292 u28 28) u58 58),(R Z2168 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z695 7),Z4053,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1484 32),(R u112 Z2359 112),Z3386⟩,⟨Z925,Z1746,Z2613,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z975 u28 28) u52 52),Z1798,Z2683⟩,⟨⟨(R u1 Z373 1),Z3900,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),(R u7 Z1977 7),(R u63 Z2823 63)⟩,⟨⟨Z574,Z3984,Z574,Z574⟩,Z1353,(R u112 (R u108 Z2256 108) 112),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z786 u96 96),Z4084,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1526,(R u63 Z2401 63),Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1004,Z1852,Z2732⟩,⟨⟨Z424,Z3920,Z424,Z424⟩,Z1193,(R Z2033 u48 48),Z2862⟩,⟨⟨Z625,Z4010,Z625,Z625⟩,Z1416,Z2278,(R u112 Z3302 112)⟩,⟨⟨Z845,(R Z4118 u42 42),Z845,Z845⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u112 (R u108 Z2479 108) 112),Z3531⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3827,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1057,(R Z1900 u69 69),Z2762⟩,⟨⟨Z477,Z3943,Z477,Z477⟩,(R u121 Z1246 121),(R u121 Z2096 121),Z2900⟩,⟨⟨(R u70 Z664 70),(R Z4037 u42 42),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,(R Z2326 u125 125),Z3337⟩,⟨⟨(R Z897 u114 114),Z4154,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u50 Z1696 50),(R u121 Z2532 121),Z3579⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3866,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1095 70),(R u70 Z1940 70),(R Z2800 u114 114)⟩,⟨⟨Z521,Z3961,Z521,Z521⟩,Z1297,Z2185,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z709 u31 31),Z4059,(R Z709 u31 31),(R Z709 u31 31)⟩,Z1488,Z2363,Z3412⟩,⟨Z931,Z1752,(R (R Z2618 u52 52) u59 59),Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3735,Z35,Z35⟩,Z982,Z1812,Z2693⟩,⟨⟨(R u1 Z382 1),Z3904,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1153 71),(R u71 Z1993 71),Z2835⟩,⟨⟨Z596,Z3992,Z596,Z596⟩,Z1365,(R u112 (R u108 Z2261 108) 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z800 1),Z4088,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1531 u96 96),(R u112 Z2412 112),Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1027 u5 5),(R Z1874 u5 5),(R Z2747 u125 125)⟩,⟨⟨Z448,Z3928,Z448,Z448⟩,(R Z1213 u96 96),(R u112 Z2045 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z633,(R Z4021 u42 42),Z633,Z633⟩,(R Z1424 u96 96),Z2294,Z3317⟩,⟨⟨(R u50 Z858 50),Z4123,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u1 Z1649 1),(R u57 (R u50 Z2490 50) 57),Z3550⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3833,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1067 6),(R u6 Z1909 6),Z2767⟩,⟨⟨Z484,Z3947,Z484,Z484⟩,(R u121 Z1255 121),(R u121 Z2104 121),Z2909⟩,⟨⟨(R u70 Z673 70),Z4043,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1476 u125 125),Z2337,Z3373⟩,⟨⟨Z903,Z4159,Z903,Z903⟩,Z1720,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3613⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3875,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1102 70),(R u70 Z1949 70),(R Z2805 u114 114)⟩,⟨⟨Z527,Z3969,Z527,Z527⟩,Z1309,(R (R Z2194 u44 44) u59 59),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u71 Z726 71),(R Z4066 u42 42),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1493 32),(R u112 Z2368 112),Z3425⟩,⟨Z939,Z1768,Z2627,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3672,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z950,Z1784,(R Z2645 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3881,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1116 7),(R u7 Z1962 7),(R u63 Z2811 63)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3974,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1321 u122 122),(R Z2222 u123 123),(R u108 Z3098 108)⟩,⟨⟨Z735,Z4073,Z735,Z735⟩,Z1500,Z2382,Z3441⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3754,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z995,Z1828,(R Z2699 u114 114)⟩,⟨⟨(R u65 Z403 65),Z3910,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u32 Z1168 32),(R u71 Z2002 71),Z2845⟩,⟨⟨Z610,Z3998,Z610,Z610⟩,(R Z1374 u123 123),(R u112 (R u108 Z2266 108) 112),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4108,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1583 u96 96) u127 127),(R u112 (R u108 Z2467 108) 112),Z3508⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3816,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1039,Z1883,Z2753⟩,⟨⟨Z459,Z3933,Z459,Z459⟩,(R u57 Z1225 57),Z2064,Z2888⟩,⟨⟨(R u6 Z644 6),Z4028,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1450 u31 31) u61 61),Z2307,Z3323⟩,⟨⟨Z873,Z4130,Z873,Z873⟩,(R u65 Z1679 65),(R u57 Z2502 57),Z3569⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3858,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1076 6),(R u6 Z1921 6),Z2781⟩,⟨⟨Z500,Z3952,Z500,Z500⟩,Z1269,(R u108 Z2147 108),(R u57 Z2928 57)⟩,⟨⟨Z686,Z4049,Z686,Z686⟩,Z1481,(R u112 Z2356 112),Z3382⟩,⟨Z919,(R Z1743 u114 114),Z2594,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,Z957,Z1795,Z2680⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3886,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1139 71),(R u7 Z1971 7),Z2819⟩,⟨⟨(R u108 Z560 108),Z3981,(R u108 Z560 108),(R u108 Z560 108)⟩,(R (R (R Z1345 u28 28) u31 31) u59 59),(R u108 Z2253 108),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z761 u48 48),(R Z4079 u42 42),(R Z761 u48 48),(R Z761 u48 48)⟩,Z1516,(R u63 Z2396 63),Z3462⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,Z1001,(R u108 Z1839 108),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z412 65),(R Z3917 u42 42),(R u65 Z412 65),(R u65 Z412 65)⟩,(R u32 Z1178 32),Z2011,(R Z2857 u127 127)⟩,⟨⟨Z618,Z4006,Z618,Z618⟩,Z1409,(R u108 Z2273 108),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u65 Z834 65),(R Z4113 u42 42),(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),(R u112 (R u108 Z2473 108) 112),Z3519⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3824,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1048,Z1890,(R u50 Z2759 50)⟩,⟨⟨Z469,Z3940,Z469,Z469⟩,(R u57 Z1232 57),(R u57 Z2081 57),Z2896⟩,⟨⟨(R u6 Z651 6),Z4033,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1457,Z2317,Z3331⟩,⟨⟨(R Z894 u114 114),Z4137,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u65 Z1685 65),(R u121 Z2528 121),Z3575⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3862,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1089 70),Z1926,Z2788⟩,⟨⟨Z513,(R Z3958 u42 42),Z513,Z513⟩,(R (R Z1293 u28 28) u58 58),Z2170,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z697 7),Z4054,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1485 32),Z2360,Z3388⟩,⟨Z926,Z1748,(R (R Z2615 u52 52) u59 59),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z976 u28 28) u52 52),Z1799,Z2690⟩,⟨⟨(R u1 Z376 1),Z3901,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1148 71),(R u7 Z1978 7),(R u63 Z2824 63)⟩,⟨⟨Z580,Z3986,Z580,Z580⟩,Z1354,(R u108 Z2257 108),Z3199⟩,⟨⟨Z792,Z4085,Z792,Z792⟩,(R Z1528 u96 96),(R Z2404 u48 48),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3784,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1013,Z1860,Z2736⟩,⟨⟨Z433,Z3921,Z433,Z433⟩,Z1196,(R Z2035 u48 48),Z2863⟩,⟨⟨(R Z627 u69 69),Z4012,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1417,Z2281,(R u112 Z3304 112)⟩,⟨⟨(R u50 Z849 50),(R Z4119 u42 42),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1640,(R u112 (R u108 Z2480 108) 112),Z3545⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3828,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1060 6),(R Z1901 u69 69),(R u50 Z2764 50)⟩,⟨⟨Z478,Z3944,Z478,Z478⟩,(R u121 Z1249 121),(R u121 Z2098 121),Z2906⟩,⟨⟨(R u70 Z667 70),Z4038,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1466,(R Z2327 u125 125),Z3339⟩,⟨⟨Z898,Z4155,Z898,Z898⟩,(R u50 Z1699 50),(R Z2537 u114 114),Z3591⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3868,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1097 70),(R u70 Z1941 70),(R Z2801 u114 114)⟩,⟨⟨Z522,Z3962,Z522,Z522⟩,Z1301,Z2188,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4060,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,Z2365,Z3413⟩,⟨Z933,Z1754,(R (R Z2619 u52 52) u59 59),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3743,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z986,(R (R Z1820 u44 44) u52 52),(R Z2694 u114 114)⟩,⟨⟨(R u1 Z383 1),Z3906,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1155 71),(R u71 Z1994 71),Z2836⟩,⟨⟨Z599,(R Z3993 u42 42),Z599,Z599⟩,(R Z1370 u123 123),(R u112 (R u108 Z2262 108) 112),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u1 Z804 1),(R Z4102 u42 42),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1533 u96 96),Z2419,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3801,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,(R Z1875 u5 5),(R Z2748 u125 125)⟩,⟨⟨Z450,Z3929,Z450,Z450⟩,(R Z1214 u96 96),(R u112 Z2048 112),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4022,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1426 u96 96),(R Z2297 u61 61),Z3318⟩,⟨⟨(R u50 Z860 50),Z4126,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u1 Z1658 1),(R u57 (R u50 Z2493 50) 57),Z3563⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3835,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1069 6),(R u6 Z1912 6),Z2768⟩,⟨⟨Z490,Z3948,Z490,Z490⟩,(R u121 Z1257 121),(R u121 Z2106 121),Z2910⟩,⟨⟨(R u70 Z676 70),Z4044,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1477 u125 125),Z2339,Z3375⟩,⟨⟨Z905,Z4160,Z905,Z905⟩,Z1721,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3614⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3876,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1103 70),(R u70 Z1950 70),Z2806⟩,⟨⟨Z528,Z3970,Z528,Z528⟩,(R Z1317 u122 122),(R (R Z2195 u44 44) u59 59),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4067,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1494 32),(R u112 Z2369 112),Z3427⟩,⟨Z942,Z1772,(R Z2641 u123 123),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,Z951,Z1786,(R Z2646 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3882,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1120 7),(R u7 Z1965 7),(R u63 Z2814 63)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3975,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1322,(R u112 (R u108 Z2250 108) 112),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z739,Z4074,Z739,Z739⟩,Z1512,Z2393,Z3443⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3756,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z998,Z1832,Z2700⟩,⟨⟨(R u65 Z405 65),Z3911,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1172 32),(R u71 Z2003 71),(R Z2853 u127 127)⟩,⟨⟨Z612,Z4003,Z612,Z612⟩,Z1403,(R u112 (R u108 Z2267 108) 112),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4109,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R Z1584 u96 96) u127 127),(R u112 (R u108 Z2468 108) 112),Z3510⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3817,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1041,Z1884,(R u50 Z2754 50)⟩,⟨⟨Z463,Z3934,Z463,Z463⟩,(R u57 Z1226 57),(R u57 Z2076 57),Z2890⟩,⟨⟨(R u6 Z647 6),Z4029,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1451 u31 31) u61 61),Z2309,Z3325⟩,⟨⟨Z876,Z4134,Z876,Z876⟩,(R u65 Z1681 65),(R u57 Z2505 57),Z3570⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3859,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1077 6),(R u6 Z1923 6),Z2782⟩,⟨⟨Z503,Z3955,Z503,Z503⟩,Z1274,(R u108 Z2158 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z688 7),Z4051,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1482 32),(R u112 Z2357 112),Z3384⟩,⟨Z921,(R Z1744 u114 114),Z2606,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,Z963,Z1796,Z2681⟩,⟨⟨Z368,Z3896,Z368,Z368⟩,(R u71 Z1142 71),(R u7 Z1973 7),(R u63 Z2820 63)⟩,⟨⟨(R u108 Z569 108),Z3982,(R u108 Z569 108),(R u108 Z569 108)⟩,(R (R Z1346 u28 28) u59 59),(R u112 (R u108 Z2254 108) 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u112 Z769 112),Z4080,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1517,(R u63 Z2398 63),Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1002,(R u108 Z1842 108),(R Z2725 u61 61)⟩,⟨⟨Z417,(R Z3918 u42 42),Z417,Z417⟩,(R u32 Z1181 32),Z2017,(R Z2858 u127 127)⟩,⟨⟨Z619,Z4008,Z619,Z619⟩,Z1410,Z2276,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z837 65),(R Z4114 u42 42),(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),(R u112 (R u108 Z2474 108) 112),Z3522⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3825,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1051 u69 69),Z1892,(R u50 Z2760 50)⟩,⟨⟨Z473,Z3941,Z473,Z473⟩,(R u57 Z1234 57),(R u57 Z2083 57),Z2897⟩,⟨⟨(R u6 Z653 6),Z4034,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1459,(R Z2323 u125 125),Z3333⟩,⟨⟨(R Z895 u114 114),Z4138,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1687,(R u121 Z2529 121),Z3577⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3863,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1091 70),(R u70 Z1935 70),Z2793⟩,⟨⟨Z516,Z3959,Z516,Z516⟩,(R (R Z1295 u28 28) u58 58),Z2181,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4057,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1486,Z2361,Z3390⟩,⟨Z928,Z1749,(R (R Z2616 u52 52) u59 59),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z977 u28 28) u52 52),Z1800,Z2691⟩,⟨⟨(R u1 Z377 1),Z3902,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1150 71),(R u71 Z1988 71),Z2829⟩,⟨⟨Z586,Z3987,Z586,Z586⟩,Z1356,(R u108 Z2258 108),Z3200⟩,⟨⟨(R u1 Z795 1),Z4086,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1529 u96 96),(R u112 Z2409 112),Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3786,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1022,Z1866,Z2742⟩,⟨⟨(R Z443 u42 42),Z3922,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1202,(R u112 Z2039 112),Z2869⟩,⟨⟨(R Z628 u69 69),Z4016,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1421,Z2283,(R u112 Z3307 112)⟩,⟨⟨(R u50 Z854 50),(R Z4120 u42 42),(R u50 Z854 50),(R u50 Z854 50)⟩,(R u1 Z1644 1),(R u112 Z2485 112),Z3546⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3829,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1063 6),(R Z1904 u69 69),(R u50 Z2765 50)⟩,⟨⟨Z480,Z3945,Z480,Z480⟩,(R u121 Z1251 121),(R u121 Z2100 121),Z2907⟩,⟨⟨(R u70 Z668 70),Z4039,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,(R Z2328 u125 125),Z3341⟩,⟨⟨Z900,Z4156,Z900,Z900⟩,(R u50 Z1705 50),(R u50 Z2548 50),Z3593⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3873,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1099 70),(R u70 Z1944 70),(R Z2802 u114 114)⟩,⟨⟨Z524,Z3967,Z524,Z524⟩,Z1306,(R (R Z2191 u44 44) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4061,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1491,(R u112 Z2366 112),Z3415⟩,⟨Z935,Z1760,Z2623,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3746,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z988,(R (R Z1823 u44 44) u52 52),(R Z2695 u114 114)⟩,⟨⟨Z391,Z3907,Z391,Z391⟩,(R u71 Z1156 71),(R u71 Z1997 71),Z2838⟩,⟨⟨(R Z601 u5 5),(R Z3994 u42 42),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1371 u123 123),(R u108 Z2263 108),(R Z3208 u125 125)⟩,⟨⟨(R u1 Z806 1),Z4103,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1571,Z2421,Z3500⟩⟩,⟨⟨⟨Z161,Z3803,Z161,Z161⟩,Z1034,(R Z1878 u5 5),(R Z2750 u125 125)⟩,⟨⟨Z451,Z3930,Z451,Z451⟩,Z1216,(R u112 Z2051 112),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4023,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1427 u96 96),(R Z2301 u61 61),Z3319⟩,⟨⟨(R u50 Z863 50),Z4127,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u65 Z1670 65),(R u57 (R u50 Z2496 50) 57),Z3564⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3837,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1071 6),(R u6 Z1914 6),(R u50 Z2770 50)⟩,⟨⟨Z493,Z3949,Z493,Z493⟩,(R u121 Z1258 121),(R u121 Z2107 121),Z2911⟩,⟨⟨(R u70 Z677 70),Z4045,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1478 u125 125),(R (R Z2351 u42 42) u48 48),Z3376⟩,⟨⟨Z907,Z4162,Z907,Z907⟩,Z1724,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3615⟩⟩,⟨⟨⟨Z315,Z3877,Z315,Z315⟩,Z1105,(R u70 Z1951 70),Z2807⟩,⟨⟨Z532,Z3971,Z532,Z532⟩,(R Z1318 u122 122),(R Z2196 u59 59),(R u108 Z3095 108)⟩,⟨⟨(R u71 Z729 71),Z4068,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1496 32),(R u112 Z2371 112),Z3432⟩,⟨Z945,Z1775,(R Z2642 u123 123),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,Z1789,Z2678⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3883,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1126 7),(R u7 Z1967 7),(R u63 Z2815 63)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3976,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1336,(R u108 Z2251 108),Z3158⟩,⟨⟨(R u32 Z745 32),Z4075,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1513,(R u63 Z2394 63),Z3445⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3757,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z999,(R u108 Z1833 108),Z2713⟩,⟨⟨(R u65 Z409 65),Z3912,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u32 Z1174 32),(R u71 Z2004 71),(R Z2854 u127 127)⟩,⟨⟨Z613,Z4004,Z613,Z613⟩,Z1404,(R u112 (R u108 Z2268 108) 112),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4110,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1585 u96 96) u127 127),(R u112 Z2469 112),Z3512⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3818,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1043,Z1886,Z2755⟩,⟨⟨Z466,Z3935,Z466,Z466⟩,(R u57 Z1229 57),(R u57 Z2078 57),Z2891⟩,⟨⟨(R u6 Z648 6),Z4030,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1452 u31 31) u61 61),Z2311,Z3326⟩,⟨⟨Z882,Z4135,Z882,Z882⟩,(R u65 Z1682 65),(R u57 Z2506 57),Z3572⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3860,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1079,(R u6 Z1924 6),Z2783⟩,⟨⟨Z506,Z3956,Z506,Z506⟩,(R (R Z1291 u28 28) u58 58),Z2161,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z691 7),(R Z4052 u42 42),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1483 32),(R u112 Z2358 112),Z3385⟩,⟨Z924,(R Z1745 u114 114),Z2607,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z973 u28 28) u52 52),Z1797,Z2682⟩,⟨⟨(R u1 Z370 1),Z3897,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),(R u7 Z1976 7),(R u63 Z2821 63)⟩,⟨⟨(R u108 Z572 108),Z3983,(R u108 Z572 108),(R u108 Z572 108)⟩,(R (R (R Z1347 u28 28) u31 31) u59 59),(R u112 (R u108 Z2255 108) 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u112 Z778 112),Z4081,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1525,(R u63 Z2399 63),Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1003,Z1848,Z2729⟩,⟨⟨Z421,Z3919,Z421,Z421⟩,Z1186,Z2023,Z2859⟩,⟨⟨Z622,Z4009,Z622,Z622⟩,Z1415,Z2277,Z3301⟩,⟨⟨Z840,(R Z4117 u42 42),Z840,Z840⟩,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),(R u112 (R u108 Z2478 108) 112),Z3524⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3826,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1053 u69 69),Z1895,Z2761⟩,⟨⟨Z474,Z3942,Z474,Z474⟩,(R u57 Z1235 57),(R u121 Z2093 121),Z2899⟩,⟨⟨(R u70 Z661 70),Z4036,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1460,(R Z2325 u125 125),Z3335⟩,⟨⟨(R Z896 u114 114),Z4153,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1693,(R u121 Z2531 121),Z3578⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3864,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1093 70),(R u70 Z1938 70),Z2794⟩,⟨⟨Z519,Z3960,Z519,Z519⟩,Z1296,Z2183,Z3052⟩,⟨⟨(R u7 Z704 7),Z4058,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,Z2362,Z3408⟩,⟨Z929,Z1751,(R Z2617 u52 52),Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3733,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z981,Z1803,Z2692⟩,⟨⟨(R u1 Z379 1),Z3903,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),(R u71 Z1991 71),Z2833⟩,⟨⟨Z590,Z3988,Z590,Z590⟩,Z1360,(R u112 (R u108 Z2260 108) 112),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4087,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1530 u96 96),(R u112 Z2410 112),Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3787,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1025 u5 5),Z1869,Z2745⟩,⟨⟨(R Z446 u42 42),Z3927,(R Z446 u42 42),(R Z446 u42 42)⟩,(R Z1210 u96 96),(R u112 Z2042 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z632 u69 69),Z4018,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1422 u96 96),Z2289,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z856,(R Z4121 u42 42),Z856,Z856⟩,(R u1 Z1647 1),Z2488,Z3547⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3830,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1065 6),Z1905,(R u50 Z2766 50)⟩,⟨⟨Z481,Z3946,Z481,Z481⟩,(R u121 Z1252 121),(R u121 Z2102 121),Z2908⟩,⟨⟨(R u70 Z670 70),Z4042,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1471,Z2329,Z3372⟩,⟨⟨Z902,Z4158,Z902,Z902⟩,(R Z1715 u42 42),(R u50 Z2560 50),Z3596⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3874,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1100 70),(R u70 Z1947 70),(R Z2804 u114 114)⟩,⟨⟨Z526,Z3968,Z526,Z526⟩,Z1307,(R (R Z2193 u44 44) u59 59),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z723 71),Z4063,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1492 32),(R u112 Z2367 112),Z3417⟩,⟨Z937,Z1763,Z2624,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3749,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z990,(R (R Z1824 u44 44) u52 52),(R Z2696 u114 114)⟩,⟨⟨(R u65 Z396 65),Z3908,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R u71 Z1999 71),Z2839⟩,⟨⟨(R Z602 u5 5),Z3995,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1372 u123 123),(R u108 Z2264 108),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z809 1),Z4104,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1572,(R Z2434 u127 127),Z3501⟩⟩,⟨⟨⟨Z189,Z3806,Z189,Z189⟩,Z1035,Z1880,(R Z2751 u125 125)⟩,⟨⟨Z453,Z3931,Z453,Z453⟩,(R u57 Z1220 57),(R u112 Z2054 112),Z2886⟩,⟨⟨(R u6 Z641 6),Z4026,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1428,(R Z2302 u61 61),Z3320⟩,⟨⟨Z866,Z4128,Z866,Z866⟩,(R u65 Z1673 65),(R u57 (R u50 Z2497 50) 57),Z3566⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3841,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1073 6),(R u6 Z1918 6),(R u50 Z2771 50)⟩,⟨⟨Z495,Z3950,Z495,Z495⟩,(R u121 Z1260 121),(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z679 70),Z4046,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1479 u125 125),(R (R Z2352 u42 42) u48 48),Z3378⟩,⟨⟨Z913,Z4163,Z913,Z913⟩,Z1730,(R (R u50 Z2566 50) u58 58),Z3616⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3879,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1110,Z1952,(R u63 Z2808 63)⟩,⟨⟨Z538,Z3972,Z538,Z538⟩,(R Z1319 u122 122),(R u108 Z2205 108),Z3096⟩,⟨⟨(R u71 Z730 71),Z4071,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1497 32),Z2372,Z3433⟩,⟨Z947,Z1778,Z2643,Z3668⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
