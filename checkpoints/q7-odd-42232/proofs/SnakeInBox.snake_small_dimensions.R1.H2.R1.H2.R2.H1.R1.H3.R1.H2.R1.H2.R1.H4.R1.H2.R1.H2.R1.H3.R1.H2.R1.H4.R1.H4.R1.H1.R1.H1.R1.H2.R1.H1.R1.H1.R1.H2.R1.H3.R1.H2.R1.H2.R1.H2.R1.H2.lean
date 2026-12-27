import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2108301 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 119858981978166) (lf 286725) (lf 286725)) (lf 8560118005452542083208) (lf 14966972615) (lf 3260685)) (node (lf 1302663) (lf 483379) (lf 14698504347) (lf 3375425)) (node (lf 7969822190145161576596) (lf 8523341883) (lf 136355080093864) (lf 3424627)) (node (lf 1335331) (lf 127008023109831) (lf 202317522141232) (lf 12483354682))) (node (node (node (lf 172037) (lf 126457259802696) (lf 172037) (lf 172037)) (lf 129205167055019) (lf 1761493) (lf 3424537)) (node (lf 1204243) (lf 34638307680279) (lf 1144036915530088654) (lf 3457353)) (node (lf 120409073868947) (lf 860289795624386718) (lf 1071986469458493610) (lf 3383707)) (node (lf 3020234789) (lf 7969930299079227113608) (lf 140754200232120) (lf 10200743953))) (node (node (node (lf 1122313) (lf 128657491050586) (lf 1122313) (lf 1122313)) (lf 15906218155) (lf 22951944262) (lf 3227943)) (node (lf 10182728842672787832836) (lf 136351858475176) (lf 6913024067) (lf 3318163)) (node (lf 10805813397) (lf 13624713411) (lf 8523735147) (lf 11274616837)) (node (lf 88859811084653856798556166) (lf 1053962173398212802) (lf 210015244632126) (lf 15436226662))) (node (node (lf 1286277) (lf 11879702699) (lf 119311307448473) (lf 3424565)) (node (lf 118209782145171) (lf 103366643761306) (lf 1612345298024710182) (lf 3457383)) (node (lf 10671579287) (lf 47833655337027) (lf 131407411994831) (lf 15704342533)) (node (lf 8486322024707295297670) (lf 15906480325) (lf 3326211) (lf 136349643374616)))) (node (node (node (node (lf 1204357) (lf 139650191573046) (lf 1204357) (lf 1204357)) (lf 58827831877675) (lf 1712209) (lf 3211535)) (node (lf 1695903) (lf 3691405347) (lf 6241869853) (lf 3506497)) (node (lf 1269787) (lf 8523341871) (lf 61030211084387) (lf 3252619)) (node (lf 6644080675) (lf 44535120453701) (lf 2039929) (lf 1736839))) (node (node (node (lf 1220741) (lf 14363033686) (lf 1220741) (lf 1220741)) (lf 1053944579064430763) (lf 1794263) (lf 3162395)) (node (lf 1812127763) (lf 1396146124410372118) (lf 1144036915261587614) (lf 3440975)) (node (lf 1286173) (lf 4228358177) (lf 893035) (lf 3506559)) (node (lf 94569074278532) (lf 8560262142083443753096) (lf 17248919741) (lf 12214255633))) (node (node (node (lf 79791760605864921497911300) (lf 136354877866086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218149) (lf 14967054551) (lf 3408169)) (node (lf 954848892909928580) (lf 94902964506261946789871642) (lf 6644342821) (lf 3473761)) (node (lf 8117414157133615939732) (lf 1663171) (lf 7449927759) (lf 12482723845)) (node (lf 127004935774371) (lf 6241787981) (lf 140754602934462) (lf 16644186232))) (node (node (lf 1679517) (lf 11745452199) (lf 977398781112287384) (lf 3359031)) (node (lf 7896026205551422750854) (lf 4094124077) (lf 128108608413863) (lf 3457387)) (node (lf 14966579351) (lf 56630687899719) (lf 140203773452495) (lf 17046683653)) (node (lf 1333091880732508196) (lf 5436465223) (lf 3482023) (lf 109962437656616)))) (node (node (node (node (lf 1335431) (lf 119859250413626) (lf 1335431) (lf 1335431)) (lf 10994736874783114616866) (lf 663631) (lf 3326223)) (node (lf 139273) (lf 3422855189) (lf 14832804045) (lf 3195205)) (node (lf 50031738707987) (lf 96114251522628260181950494) (lf 13355938164705535279146) (lf 3449251)) (node (lf 11208532131) (lf 1477224663142154248) (lf 3080313) (lf 15435874311))) (node (node (node (lf 73735) (lf 16644735096) (lf 73735) (lf 73735)) (lf 3288703013) (lf 1794195) (lf 3391773)) (node (lf 10403094675) (lf 104465954168982) (lf 193520221159456) (lf 3424599)) (node (lf 2214830101) (lf 1441185969645944864) (lf 7315742765) (lf 1089543)) (node (lf 30239724216359) (lf 58829979607107) (lf 17181671612) (lf 13422362641))) (node (node (node (lf 7379454313395251101828) (lf 139654620758136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719399) (lf 14967038103) (lf 3522857)) (node (lf 47830836387863) (lf 11584834533905444192282) (lf 195719646969892) (lf 3375461)) (node (lf 2080595991) (lf 5167980613) (lf 69826438324327) (lf 1736709)) (node (lf 100617059360931) (lf 100344827939109294114947140) (lf 3162371) (lf 100065759117336))) (node (node (lf 385041) (lf 16040452263) (lf 190221686366234) (lf 3506487)) (node (lf 1261021641035644936) (lf 499741) (lf 127558852591782) (lf 3408241)) (node (lf 2214846489) (lf 98530627489893313900199942) (lf 1144045712428351662) (lf 1187975)) (node (lf 101716168335497) (lf 7449731143) (lf 3178761) (lf 126455112319016)))) (node (node (node (node (lf 1597603) (lf 139650460008506) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 663625) (lf 3227925)) (node (lf 1187977) (lf 169328146415636) (lf 140202699612367) (lf 3227975)) (node (lf 120407194837147) (lf 140200551866543) (lf 131407546245291) (lf 3187075)) (node (lf 1351717) (lf 114912455614601) (lf 141303956054201) (lf 16643981319))) (node (node (node (lf 1122439) (lf 128657222615126) (lf 1122439) (lf 1122439)) (lf 90673421238059478307651620) (lf 14832804037) (lf 3408159)) (node (lf 1269907) (lf 136901614297257) (lf 876643) (lf 3359067)) (node (lf 6241624093) (lf 5033730115) (lf 15906726061) (lf 1089553)) (node (lf 56628003266595) (lf 129207314800843) (lf 210015244632126) (lf 14362001425))) (node (node (lf 9887797121271134814212) (lf 4228243499) (lf 119311441764505) (lf 3309867)) (node (lf 47832446984211) (lf 105015911211163) (lf 56631493189671) (lf 3539301)) (node (lf 10805829787) (lf 117111747322053) (lf 69826438291535) (lf 14630469637)) (node (lf 6715398561535624495238) (lf 15906480331) (lf 3227907) (lf 117657945423896))) (node (node (lf 9961593105864873607174) (lf 401453) (lf 14832853147) (lf 3440955)) (node (lf 119307280507017) (lf 1564735) (lf 136904835915945) (lf 3506545)) (node (lf 270361) (lf 118211393167559) (lf 7315529777) (lf 11275395112)) (node (lf 128105521160357) (lf 16040730831) (lf 3326217) (lf 102266795671606))))) (node (node (node (node (node (lf 286739) (lf 126456051843126) (lf 286739) (lf 286739)) (lf 8560118009301034123400) (lf 16040714439) (lf 3293453)) (node (lf 1433735) (lf 417827) (lf 999920078253801626) (lf 3408193)) (node (lf 7969822186296669536392) (lf 4228309039) (lf 128108541313192) (lf 3473779)) (node (lf 2617548835) (lf 7896134315035445444742) (lf 202317387923504) (lf 13422362631))) (node (node (node (lf 303109) (lf 128656283091016) (lf 303109) (lf 303109)) (lf 129205167022243) (lf 1794261) (lf 3473689)) (node (lf 1543675923) (lf 34638307581975) (lf 1004422578034032798) (lf 3162443)) (node (lf 837756402579759250) (lf 1144019321196232862) (lf 129758144315562) (lf 3408255)) (node (lf 335909) (lf 8560226109437932765320) (lf 136904768684216) (lf 10201735192))) (node (node (node (lf 40134926082057) (lf 136354072559706) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 22951944214) (lf 3260711)) (node (lf 117108525703317) (lf 136351858360472) (lf 6913024035) (lf 3375457)) (node (lf 14832378013) (lf 1614019) (lf 7449960527) (lf 11275378728)) (node (lf 88859811120685952419553286) (lf 1679437) (lf 141304358887615) (lf 15704342545))) (node (node (lf 1417349) (lf 11879702695) (lf 136903762026649) (lf 3473717)) (node (lf 118209782210711) (lf 104466155389082) (lf 13208364209366475784230) (lf 3506535)) (node (lf 12819095707) (lf 56629748359235) (lf 131407411994799) (lf 15704563818)) (node (lf 1384489) (lf 15906611405) (lf 3350935) (lf 139648178307096)))) (node (node (node (node (lf 1335429) (lf 109963645616186) (lf 1335429) (lf 1335429)) (lf 58827831894059) (lf 5436465229) (lf 3244303)) (node (lf 1695919) (lf 3691405331) (lf 14832853205) (lf 3522881)) (node (lf 17044376608787) (lf 8523341855) (lf 61030211084363) (lf 3375481)) (node (lf 2886000675) (lf 40136939708425) (lf 3080313) (lf 14362001415))) (node (node (node (lf 1351813) (lf 14631469146) (lf 1351813) (lf 1351813)) (lf 1417261) (lf 1761475) (lf 3195163)) (node (lf 3422740499) (lf 105015777091751) (lf 6241787937) (lf 3490127)) (node (lf 2214830107) (lf 4228259873) (lf 7315742797) (lf 3539327)) (node (lf 94569275629700) (lf 1663051) (lf 17248788669) (lf 12215001142))) (node (node (node (lf 110512261243017) (lf 139653412798566) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 14564384919) (lf 3424553)) (node (lf 1237015) (lf 11584834534455804051498) (lf 7315431461) (lf 3490145)) (node (lf 1302559) (lf 1613893) (lf 7449927727) (lf 12483338298)) (node (lf 100617059377319) (lf 6241755205) (lf 140203706269886) (lf 17046683665))) (node (node (lf 1679533) (lf 12819226795) (lf 1117012018962530456) (lf 3408183)) (node (lf 1253401) (lf 4094124061) (lf 131407143297191) (lf 3285391)) (node (lf 14966841503) (lf 47834057990211) (lf 140203773452463) (lf 17046741118)) (node (lf 1333088032240467976) (lf 7449747535) (lf 3514795) (lf 14228455464)))) (node (node (node (node (lf 1597575) (lf 126456320278586) (lf 1597575) (lf 1597575)) (lf 102816082665643) (lf 5436448841) (lf 3490067)) (node (lf 270353) (lf 4093943829) (lf 14832803997) (lf 3342661)) (node (lf 10404224882845128286226) (lf 105015911309487) (lf 13355929156955920744490) (lf 3473785)) (node (lf 11476967587) (lf 1477224663142137864) (lf 3080313) (lf 15436144742))) (node (node (node (lf 188423) (lf 17047388286) (lf 188423) (lf 188423)) (lf 4094042157) (lf 981902380739608722) (lf 3440925)) (node (lf 1220755) (lf 101167352037526) (lf 23622975520) (lf 3473751)) (node (lf 4093911069) (lf 175926021586976) (lf 893005) (lf 1106053)) (node (lf 56628003282983) (lf 12175256455500821782594) (lf 15839494332) (lf 13422960712))) (node (node (lf 237585) (lf 4228259887) (lf 122609976533143) (lf 3162411)) (node (lf 47832447000599) (lf 105016045559979) (lf 195720318058532) (lf 3391845)) (node (lf 4228112411) (lf 11953832472922519257092) (lf 61030076833839) (lf 1736837)) (node (lf 127005338427555) (lf 14027432139) (lf 3187075) (lf 102264782405656))) (node (node (lf 647185) (lf 16040583343) (lf 190221619118106) (lf 3522871)) (node (lf 1261025489527685128) (lf 12685107373) (lf 1071984270166769830) (lf 3441009)) (node (lf 270367) (lf 98531217785703672605851654) (lf 7449976913) (lf 10200743943)) (node (lf 128105521160359) (lf 12322920481182758551622) (lf 3211529) (lf 128654135607336)))) (node (node (node (node (lf 873787397950718084) (lf 14228717640) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167038635) (lf 114912858317001) (lf 3277077)) (node (lf 1319057) (lf 1387141673934684180) (lf 140202699612319) (lf 3342663)) (node (lf 120409073885339) (lf 140200551866527) (lf 131407411765419) (lf 3219847)) (node (lf 2751766563) (lf 128107668906183) (lf 136904835801273) (lf 16644104312))) (node (node (node (lf 1237127) (lf 136353804124246) (lf 1237127) (lf 1237127)) (lf 11879686315) (lf 121510330671253) (lf 3522847)) (node (lf 1220629) (lf 136901614297241) (lf 811075) (lf 3391835)) (node (lf 85837127663781805736280084) (lf 5033746499) (lf 130307833036972) (lf 1187973)) (node (lf 56628540137507) (lf 129207314768067) (lf 25636626494) (lf 14362484822))) (node (node (lf 1286289) (lf 4228243495) (lf 136903762043081) (lf 3457325)) (node (lf 47832447049751) (lf 104466222637226) (lf 61029808136231) (lf 3359079)) (node (lf 10805829783) (lf 918844288368394372) (lf 69826438291503) (lf 14630821978)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 3252619) (lf 119856968712216))) (node (node (lf 1302673) (lf 401449) (lf 121510733373595) (lf 3522875)) (node (lf 101715094446217) (lf 4228341815) (lf 128108608430249) (lf 3539313)) (node (lf 88521290514576) (lf 127007486189767) (lf 202317522370640) (lf 12214255623)) (node (lf 6789194545579406164104) (lf 13893198023) (lf 3178765) (lf 109963377180726))))) (node (node (node (node (node (lf 548883) (lf 128655075131446) (lf 548883) (lf 548883)) (lf 8560118009301034107016) (lf 16040845519) (lf 3326221)) (node (lf 1695879) (lf 417811) (lf 1810525) (lf 3440961)) (node (lf 7969822190145161576584) (lf 4228309023) (lf 136355079848104) (lf 3506547)) (node (lf 2885984291) (lf 8486466157489704943750) (lf 811059) (lf 13422878792))) (node (node (node (lf 565253) (lf 136352864600136) (lf 565253) (lf 565253)) (lf 837765199746654370) (lf 1745091) (lf 3490073)) (node (lf 1812111379) (lf 1396149973036711974) (lf 1144036915530088606) (lf 3195211)) (node (lf 981871590655615122) (lf 1144019320927797406) (lf 130857655943338) (lf 3441023)) (node (lf 368677) (lf 8560262138234951729288) (lf 1153058409375531192) (lf 11274616849))) (node (node (node (lf 79790579942186610048679940) (lf 139652607492186) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12685025453) (lf 188022327394326) (lf 3309863)) (node (lf 702645114753925252) (lf 1531963) (lf 7181459523) (lf 3408225)) (node (lf 14832345237) (lf 13624729795) (lf 7449960495) (lf 12214255621)) (node (lf 88859811120685952352403462) (lf 5167996997) (lf 140754603065566) (lf 15704662122))) (node (node (lf 1679493) (lf 12819243183) (lf 136903761928345) (lf 3506485)) (node (lf 7895918115861830975622) (lf 1548349) (lf 131407277777095) (lf 3539303)) (node (lf 14966579355) (lf 47834058006599) (lf 140203773485263) (lf 16643981317)) (node (lf 26940786663461) (lf 8707854109071898132676) (lf 3416479) (lf 100066832859176)))) (node (node (node (node (lf 1597573) (lf 14228602938) (lf 1597573) (lf 1597573)) (lf 58827831861283) (lf 5436465229) (lf 3260687)) (node (lf 927837191354318982) (lf 3959840803) (lf 14832853197) (lf 3547567)) (node (lf 50031738724379) (lf 69823216705591) (lf 13355938164705535475786) (lf 3408249)) (node (lf 3422871587) (lf 44535120437257) (lf 3080313) (lf 14362402902))) (node (node (node (lf 1613957) (lf 15436775526) (lf 1613957) (lf 1613957)) (lf 3288703019) (lf 1761427) (lf 3244315)) (node (lf 10109040946669330530323) (lf 105015642742935) (lf 23623073872) (lf 3359063)) (node (lf 1946378261) (lf 175926021685296) (lf 7315742765) (lf 57349)) (node (lf 1368103) (lf 58829979623499) (lf 17181802716) (lf 12482723857))) (node (node (node (lf 6198790635083801870468) (lf 136355146301546) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433647) (lf 122610110881991) (lf 3457321)) (node (lf 47830433718291) (lf 11584834534455804051482) (lf 195720318304324) (lf 3514795)) (node (lf 2214846491) (lf 4899512387) (lf 8523735119) (lf 13422362629)) (node (lf 127005338443943) (lf 7315497029) (lf 17249067257) (lf 17046839422))) (node (node (lf 918828892453732484) (lf 16040452267) (lf 1794139) (lf 3424567)) (node (lf 13745439023113) (lf 4094124061) (lf 130857454854342) (lf 3342703)) (node (lf 8191210140627843104918) (lf 56630687883331) (lf 1076488969238724782) (lf 1187847)) (node (lf 1333091880732491784) (lf 5302214727) (lf 3547567) (lf 117659019165736)))) (node (node (node (node (lf 1335443) (lf 128655343566906) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 5436448841) (lf 3178773)) (node (lf 401425) (lf 169328817618980) (lf 995415378645057692) (lf 3162439)) (node (lf 10404368998033204142098) (lf 105015911309471) (lf 13355938164155175485482) (lf 3506553)) (node (lf 11476983971) (lf 128106595147973) (lf 141303956185305) (lf 15704342535))) (node (node (node (lf 319495) (lf 119861129461846) (lf 319495) (lf 319495)) (lf 7315267629) (lf 14832836821) (lf 3490077)) (node (lf 10403111059) (lf 104465886920854) (lf 193520221159456) (lf 3490135)) (node (lf 6241394717) (lf 175925887369248) (lf 892973) (lf 139269)) (node (lf 56628540153895) (lf 129206509478091) (lf 2089087) (lf 1736721))) (node (node (lf 368657) (lf 7449485359) (lf 999917878962077846) (lf 3244331)) (node (lf 30238650327059) (lf 105016045559963) (lf 1892455) (lf 3424613)) (node (lf 4228112407) (lf 112713432342723) (lf 69826438324303) (lf 14362001413)) (node (lf 127005875298467) (lf 13758980293) (lf 3195139) (lf 109961363914776))) (node (node (lf 385055) (lf 1450033) (lf 122610379350219) (lf 3359035)) (node (lf 1261025489527668744) (lf 12685107357) (lf 130857387475110) (lf 3457393)) (node (lf 2214830105) (lf 113812943986883) (lf 7449976881) (lf 10201653272)) (node (lf 128104447402121) (lf 14027448523) (lf 3227913) (lf 136350717116456)))) (node (node (node (node (lf 1089541) (lf 117661166649416) (lf 1089541) (lf 1089541)) (lf 102816082649251) (lf 114912791199888) (lf 3375385)) (node (lf 1450129) (lf 169328817504276) (lf 140202699579599) (lf 3375433)) (node (lf 102815008776339) (lf 140200551833775) (lf 130857723322570) (lf 3416479)) (node (lf 2751766563) (lf 119310502125705) (lf 140754200363224) (lf 17046683655))) (node (node (node (lf 1368199) (lf 139652339056726) (lf 1368199) (lf 1368199)) (lf 11611234469) (lf 990910679573102740) (lf 3162407)) (node (lf 1677893651) (lf 136901614182553) (lf 811043) (lf 3440987)) (node (lf 12684861595) (lf 6644392003) (lf 1957999) (lf 10200743941)) (node (lf 56628540203047) (lf 981897982156300482) (lf 210015244632126) (lf 14630920282))) (node (node (lf 1417361) (lf 7449468967) (lf 136903762043033) (lf 3375413)) (node (lf 100615985504407) (lf 104466222637210) (lf 1612349146651181126) (lf 3408231)) (node (lf 12819112095) (lf 954875284410613892) (lf 110621361574202983892762670) (lf 15435874309)) (node (lf 8486322021408760414342) (lf 14832771277) (lf 3260675) (lf 126454038577176))) (node (node (lf 1433745) (lf 97318457409680) (lf 14967070923) (lf 3309887)) (node (lf 6789122479188201341064) (lf 4228341807) (lf 136904835670185) (lf 3359091)) (node (lf 88521290481808) (lf 127008023060679) (lf 202317522370608) (lf 12214919222)) (node (lf 8560118009301034123428) (lf 14966972619) (lf 3195149) (lf 14228570166))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136351656640566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 8781650092566125297862) (lf 3162383)) (node (lf 1433759) (lf 3959873587) (lf 6241869901) (lf 3473729)) (node (lf 7969822190145161560200) (lf 8523341879) (lf 1925227) (lf 3539315)) (node (lf 3422855203) (lf 1646665) (lf 24831082546) (lf 1736711))) (node (node (node (lf 1122437) (lf 139651399532616) (lf 1122437) (lf 1122437)) (lf 1053937981860438178) (lf 1745043) (lf 3522841)) (node (lf 3422724115) (lf 1396149973036711958) (lf 1144036915530023070) (lf 3391821)) (node (lf 981886983818403986) (lf 4228358193) (lf 1941613) (lf 3473791)) (node (lf 95119098552483) (lf 8560262142083443769480) (lf 17248919773) (lf 11275477032))) (node (node (node (lf 79791760533807327459983364) (lf 128658296356966) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992677) (lf 188022327394326) (lf 3375401)) (node (lf 954846693886673028) (lf 34638710399003) (lf 7315677221) (lf 3440993)) (node (lf 14832607389) (lf 1630403) (lf 8523735143) (lf 12214902838)) (node (lf 100616656707747) (lf 5436448837) (lf 140754603065534) (lf 16643981329))) (node (node (lf 1417373) (lf 16040468655) (lf 1117012018962530504) (lf 3522869)) (node (lf 7896026202252887867526) (lf 499771) (lf 131407277777063) (lf 3391851)) (node (lf 12819095703) (lf 56630151028807) (lf 140203773485231) (lf 16644087928)) (node (lf 10920688686960707141640) (lf 1695823) (lf 3449251) (lf 102265856147496)))) (node (node (node (node (lf 1204359) (lf 117660227125306) (lf 1204359) (lf 1204359)) (lf 10994520702001000833058) (lf 5436465225) (lf 3293455)) (node (lf 1187857) (lf 4094058533) (lf 14832853149) (lf 3178821)) (node (lf 50031738740763) (lf 69823216672799) (lf 13355938164705535475754) (lf 3424633)) (node (lf 6644097059) (lf 1477224663142154308) (lf 3080313) (lf 14630838362))) (node (node (node (lf 1105927) (lf 15705210986) (lf 1105927) (lf 1105927)) (lf 3020251173) (lf 1794243) (lf 3277083)) (node (lf 10134659219) (lf 104465954168998) (lf 23623073824) (lf 3408215)) (node (lf 6241361947) (lf 175926021685280) (lf 7315742797) (lf 1105925)) (node (lf 56627600613411) (lf 58829979639883) (lf 17181802684) (lf 12483436602))) (node (node (node (lf 7379382255801213173892) (lf 139653681234026) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719403) (lf 119311441649815) (lf 3506473)) (node (lf 30238650343447) (lf 11584825526706189451290) (lf 195720318304292) (lf 3539297)) (node (lf 2214846487) (lf 5167947843) (lf 8523735087) (lf 13422862408)) (node (lf 127005875314855) (lf 7315628109) (lf 17249059064) (lf 92369177608216))) (node (node (lf 253969) (lf 12819226791) (lf 190221686366282) (lf 3473719)) (node (lf 1261025489527685140) (lf 499757) (lf 130857454854310) (lf 3375473)) (node (lf 1318945) (lf 56630687948871) (lf 1144045712696787118) (lf 1105937)) (node (lf 101716168335525) (lf 7449731147) (lf 3383707) (lf 119858042454056)))) (node (node (node (node (lf 1597587) (lf 136351925076026) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 663629) (lf 3195157)) (node (lf 663569) (lf 169328817618964) (lf 140202699612375) (lf 3211591)) (node (lf 102815008792731) (lf 140200551866551) (lf 131407546245323) (lf 3539321)) (node (lf 93469629776035) (lf 110514274869385) (lf 141303956185273) (lf 15704580202))) (node (node (node (lf 581639) (lf 126458199326806) (lf 581639) (lf 581639)) (lf 4094009381) (lf 14564368533) (lf 3359007)) (node (lf 1237139) (lf 101717107875993) (lf 843875) (lf 3539287)) (node (lf 6241361941) (lf 4765294659) (lf 15906726093) (lf 1187845)) (node (lf 30239724199971) (lf 129207314784459) (lf 25636626542) (lf 1736849))) (node (node (lf 630801) (lf 3154468903) (lf 136903762043093) (lf 3260715)) (node (lf 47830836371475) (lf 103916399583387) (lf 61029808365639) (lf 3457381)) (node (lf 10551816850933027127318) (lf 117111478853827) (lf 69826438324271) (lf 14362386518)) (node (lf 127005875364007) (lf 14832738507) (lf 3219847) (lf 14228324376))) (node (node (lf 647199) (lf 401455) (lf 14832853195) (lf 3391803)) (node (lf 119307817394327) (lf 103916332482716) (lf 136904835915977) (lf 3482023)) (node (lf 270365) (lf 127007083520195) (lf 7449747505) (lf 11274616839)) (node (lf 101716168319113) (lf 14027448519) (lf 3260681) (lf 139649252048936)))) (node (node (node (node (lf 73733) (lf 119860189937736) (lf 73733) (lf 73733)) (lf 129204361715875) (lf 114912656949392) (lf 3408153)) (node (lf 1712273) (lf 1499191) (lf 140202699579551) (lf 3424585)) (node (lf 120409073901723) (lf 140200551833759) (lf 130857723322538) (lf 3359103)) (node (lf 303139) (lf 8560262142083443769540) (lf 140754200363192) (lf 17046757502))) (node (node (node (lf 1630343) (lf 126458467762266) (lf 1630343) (lf 1630343)) (lf 12684992683) (lf 1761367) (lf 3211559)) (node (lf 1946361877) (lf 101717040758936) (lf 7181492323) (lf 3490139)) (node (lf 14832345243) (lf 13356277955) (lf 7449960551) (lf 10201636888)) (node (lf 88858040197222780681601030) (lf 1053955576194228418) (lf 210015244632126) (lf 15435874321))) (node (node (lf 1679505) (lf 7449600047) (lf 136903762026697) (lf 3391797)) (node (lf 118209782161559) (lf 855787295844155546) (lf 1612349146651181094) (lf 3424615)) (node (lf 14966595743) (lf 1630279) (lf 140203773485287) (lf 15436128358)) (node (lf 8486322024707362447494) (lf 14832738501) (lf 3293443) (lf 128653061865496))) (node (node (lf 1695889) (lf 450611) (lf 14967070875) (lf 3350935)) (node (lf 7969714099905612644488) (lf 4228341791) (lf 136355080093896) (lf 3391859)) (node (lf 88521156264080) (lf 127008023044291) (lf 1657385143260282928) (lf 12482723847)) (node (lf 8560081976655523119240) (lf 16040714443) (lf 3244301) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2a429c1c909e1 0x161c2c686fd0e42 0x215e304807890ab 0x1e42ea871b0c11) (w 0x6ec0de8859800e 0x14e429b806c90b7 0x217e36d84dc90bb 0x17bc430c70b0b15)) (q (w 0x1104432c6ad10c7 0x21a60cc84ce90cf 0x17ea435c7210cd1 0x1c02c85d10e32) (w 0x17462e8800690db 0x17f2437c53f09bd 0x18242fec0590bae 0x21ce2e685c890e3))) (q (q (w 0x149412583d900d9 0xbd442e48758a3e 0x21e6246806c90ef 0xa9242fc5ef10bd) (w 0x34c153487b836a 0x21fe2f486d690fb 0x172a440c0bb0531 0x1b82441c31b093e)) (q (w 0x221e33788858dee 0x222606d80d910b5 0x1b4c445c71d0e19 0x223e1ec85ac911b) (w 0x23228ac4b90a29 0x13e4278489184e6 0x14a428748938392 0x88c29248958972)))) (q (q (q (w 0x15ac201808c912f 0x224620188909133 0x1a8e35187190d1d 0x1a44dc24f041d) (w 0x22762eb85d50976 0x133a447c3d7111d 0x1c8436d489f896e 0x18bc37586569143)) (q (w 0xdf427b84f08caf 0x222e445865e9147 0xdbc22048a58b22 0x1a663848698914f) (w 0x1ac4454c7110e49 0x22b636984d09157 0x22be01180210531 0x17bc33a48b18502))) (q (q (w 0x22ce38486408ceb 0x22d603c81c50c16 0x639a80010e5a 0x1372396c4b709a1) (w 0x1c44379473586ce 0x22342c848b78e1e 0x22ee390871e9173 0x164c2dc88bd8e16)) (q (w 0x230643f8662917f 0xa62456c5e51159 0x1644386871d0cbe 0x23162dd87689187) (w 0x163a463c8bd0b1d 0x199a464c5e50e1a 0x229414a46678bda 0x23362f286dc9197))))) (q (q (q (q (w 0x1682456c8ad0c91 0x1c7c2db48cf88ae 0x17a432648d18bde 0x17bc377857c91a7) (w 0x79c3a048d58e3e 0x1c7c2dd41e78572 0x15342db48d78bde 0x11041f885b691b3)) (q (w 0x237645e85ba91b7 0x235c32e48df8b1e 0x238e13d81ec91c3 0x18aa472c023003e) (w 0xc1c2dd462b8e36 0x23a613f82a491cf 0x10843a848eb860e 0x179c387858c91db))) (q (q (w 0x18a2478c68511df 0x179c38746298e32 0x23d6390868091e7 0xdf422a48f78cd2) (w 0x23b6476875491f3 0x1892454c8a90b71 0x3d438a88fb8d9a 0x21ac32348fd8b1e)) (q (w 0x240638e86d291ff 0x197a481c8c70b6d 0x241e34189058e3a 0x232484c5e70d8d) (w 0x241430f490b84de 0x7c07a829d0c3f 0x1b0a486c0230042 0x24462db890f9176)))) (q (q (q (w 0x5e4010801f11f9 0x244e2b485c491fb 0x22b40f64915893a 0x1d043ae827b096e) (w 0x16842ce82b909ee 0x22b60128023003e 0x1d2248bc31705b9 0x424172891705ce)) (q (w 0x246e0e784ee9233 0x8407a88d70c39 0x24643b4491d803e 0x137a48cc90d123a) (w 0x138248ec4b70a8e 0x12dc26e491f896e 0x1d12491c5471243 0x5e447680d31232))) (q (q (w 0xb1c16e87489233 0xbe4084890d05ca 0x1cb2163c1791232 0x1b42396c0250046) (w 0x1c4432549199176 0x24962ac85b68c97 0x1da2328c5ed0ca1 0x106425949278b9a)) (q (w 0x24ae13f82989253 0x1d72496c2e505b9 0x40f3492f8e5a 0xc9c20885470562) (w 0x12cc2db82f90612 0x24342e687690b76 0x17bc38f87450046 0x18842f386c70c3a)))))) (q (q (q (q (q (w 0x3d431185e90c9a 0x60bc801f0042 0x1d620f3c8d70c8d 0x12143a8848b08e2) (w 0x1ae448682e50b62 0x7c07a861d0bde 0x32c00081790042 0x23b406980d1058e)) (q (w 0x1b6c390869c8003 0x188e2bb84b2858f 0x178c30846478666 0x23f43b245e380f2) (w 0x9fc46140018002 0x1372308c0230042 0x23b625f88c386d2 0x1c9a47ec16f0209))) (q (q (w 0x151c36b85b90bd2 0x1b5e27c875d0e5a 0x1ab2450c8a10da1 0x1c4435849318e42) (w 0x24d645584409267 0x239c49349378b76 0xa6432e85ef0e3e 0xaec3a2892784fe)) (q (w 0x439e80230042 0x8c01089269273 0x1d040f381ea924f 0xacc17c81ad0dae) (w 0x32c011801f0562 0x1b5e18088d683cf 0x168c2e681e70ed1 0x79e49387451272)))) (q (q (q (w 0x79c493c4630ea1 0x79e3b280010e7a 0x239249cc5270afd 0xa6432f85e50c92) (w 0xaf43a2874104fe 0x239601180210576 0x1cf447289270b41 0x79e3b281e70002)) (q (w 0x1702472c4f7125d 0x16e2493c5ef0e3e 0x1214257493b860e 0xc3618685ba927b) (w 0x231249fc1d50565 0xad4462c2f9062e 0x9fc3a481ad0e8a 0x193414c88b103d6))) (q (q (w 0x17942f4871f0cbe 0x1c2c38687130bde 0x8c010801f0b1a 0xadc3a081e70196) (w 0x18443a280010e7a 0x231415841eb83ce 0x1c7c32f88b10e92 0x1c2c38685ef0bca)) (q (w 0x18443a280cb0b1e 0x1a820f5c1eb03ce 0x71c159464d8dee 0x1a8629e85b68cbf) (w 0x21e2462c37b09d9 0x115c4194879891e 0xf7c1ae4941907a 0x251644783bc9287))))) (q (q (q (q (w 0xd724a3c1cf0405 0x16f24a4c34107aa 0x230426745bd8602 0xec41d6886c9297) (w 0x11c4237810d0222 0x16b24a6c209041a 0x253e1a4894508ee 0x17424a8c3690881)) (q (w 0x162c3e445d18ba6 0x25562fd805892a7 0xa524abc4fb09d9 0xe124acc28105ce) (w 0x3ca4adc1e10032 0x5e4259495d82f2 0x2586173832e92bf 0xc5c3d7896382f2))) (q (q (w 0x218e43186da92cb 0xcca4b3c0bf052d 0x16da4b4c173060a 0x9fc153496b8aa2) (w 0x25be18280db12db 0x1a5c03c81bf06e2 0x1db404786090c7e 0x1a441a9437184a2)) (q (w 0xe241f483710bae 0x15ec2be8337078e 0x1b6c37984df09ba 0x1c3c2f785e70cd2) (w 0x78c39b858b0e16 0xe8c15c895a86e3 0x116c27e81ff040a 0x26403f807d0ee2)))) (q (q (q (w 0x1bba1c4c09f013a 0xda420c857b10be 0x1edc22b87bb0c13 0xd2c26a83890f66) (w 0x137c0c183708713 0x162c38585ef0db6 0x66426683890f92 0x122c25143718da6)) (q (w 0x14a429f83708713 0xcd21b8c7c50972 0x111242fc2370462 0x9fc154495b81a6) (w 0x25ce118832c92e3 0xb94194893d0b65 0x21c6438807892eb 0xcd42a183c702ee))) (q (q (w 0x1eda4bbc57d0b06 0x10643d9897988c2 0x25dc19586230af6 0xa940d2830312ea) (w 0x1db439b808f04fe 0x179c37986c70d0a 0x34c3d180db0e1e 0x1c2c2f7866912e2)) (q (w 0x25d63dd84cb0b16 0x364085830502ad 0x164003807902ee 0x176c2fd85d50c16) (w 0x18fc32085d30bae 0x9542a181c10c7a 0x10642c1857b0462 0x13ec3d98351069a))))))) (q (q (q (q (q (q (w 0x25d40d6818303fe 0x27404c808f0f76 0x78c0cc876d0e6e 0x17bc31b84cb0f82) (w 0x1c3c2f386f30e16 0x5d4077410b8b16 0x17ec02c85d7817e 0x1e8c0e0863d0ba6)) (q (w 0x15ec22c823104aa 0xd4420c87b70b06 0x60c0ff84fb0f66 0x27404c808f035a) (w 0x78c0cc876d0e6e 0xcd22edc4cb0f82 0x176c4b8463782f2 0x1bcc38585ef0cd2))) (q (q (w 0x17ac312870f0bce 0x188a2edc58b0e2a 0x174c2fd805902ea 0x1e8c06780790c0e) (w 0x15ec22c85430a8a 0x23c1a884190f6e 0x1b1c265876d0e6e 0x162c38785e70de6)) (q (w 0xdf41d142318462 0x174e04f809909f6 0x160a2eac71b0ba9 0x174c3d984190462) (w 0x179c379810b0bb6 0xd2c3e0858b0e1e 0x10644af410b8996 0xad22e9c7a30463)))) (q (q (q (w 0x1b1c2e945db85f2 0x1ecc2c9870f0bce 0x7fc0fd84fb056e 0x14ec08587ab039e) (w 0x27404c805f00ba 0xdc43e081990f8a 0x12e429484cc8217 0x42c3e286d30ba7)) (q (w 0xa94454866c8217 0x17ee22b87b68bd7 0x73c3d5827f0b0d 0x42c3e484f903fe) (w 0x27404c83710f82 0x1bfc0cc87c50972 0x42c0d187a68217 0xdc60da84e08217))) (q (q (w 0x34c311c2fb054d 0x19061a884cc8c4b 0x137a334c1e50659 0x232408549758aa2) (w 0x232620c85828217 0xa9a4bbc4190af5 0x15042db497b850e 0x25fe0bc87a292fb)) (q (w 0x1a2a4c0c6d1099d 0x22e426745ed8bda 0x26160bc832e9307 0xc042dd49878602) (w 0x262e25c84ce9313 0x13d24c6c1d509e1 0xb942d9498f83aa 0x264e29484ce9323))))) (q (q (q (q (w 0x162c38685e50da6 0xae415945e58972 0x265629e85c48da7 0x48a4cbc2f90b75) (w 0xae44a341238862 0x12b24ccc09d0132 0x9ec2be499b8832 0x1cec05980c8933b)) (q (w 0x2194221499f80b6 0x2686069844290cb 0x16c4d1c0b90249 0x24c438549a580f6) (w 0x26a60bc84ae934f 0x12ba4d5c1a30531 0x26b635685ef0d86 0x26be06981790886))) (q (q (w 0x26c602181a311c5 0x12bc484c9090e1d 0x1bfa4d9c1790b1e 0x161a4dac6af0e3a) (w 0x9fc37ec5ef0dfa 0x1ad43668670936f 0x26ee17382cc9373 0x26f625b81bb09bd)) (q (w 0x21842f7871f11cd 0x26fe38886de8bdf 0x1c4433649c18e4a 0x239c15287250cdb) (w 0x233437f49c3860e 0x6d42c384df119b 0x271e0da84de938b 0x24264cd89090b15)))) (q (q (q (w 0x16da4e4c5ef0f91 0x179e36f85e70e4a 0x1eba4e5c5470b6d 0x240c3e449cd85ba) (w 0x27460d184d0939f 0x227a4e9c34b0741 0x14f42e349d58346 0x15f24ecc2f913af)) (q (w 0x12b24edc2f913ae 0x17a637a85e90d92 0xa524eec10908e1 0x12fc26e49df84fe) (w 0x10843db49e18a7e 0x279621d83a093c7 0xa524f3c4f90f4d 0x151c48149e98346))) (q (q (w 0x27b639086ee93d7 0x16dc2bd89ef8e3e 0xe224f8c4190a8e 0x278c3db807f00f6) (w 0x27ce49886c28713 0xa5a4f2c9e501fd 0x122c3db49f58176 0x27e636686ca93ef)) (q (w 0x1c3c38886c71351 0x27ee0bc84b48e1f 0x1b8426e49fd8832 0x110435986e18dee) (w 0x1252500c36913ff 0x10d602d805f086a 0xa92305c60b00f1 0x262a501c2a71112)))))) (q (q (q (q (q (w 0x42e3e285290216 0x10ce00a80190865 0x268418389b9054d 0x24d42db4a0581a6) (w 0x28262a38369140f 0x2482505c5291315 0x253c2914a0d86d2 0x16bc2e482f705a6)) (q (w 0x17402d807f0b9a 0x283e37b86f4929f 0x284e3938a118b02 0x273250ac35f0881) (w 0x13ba4e6c2f90602 0x273250bc4f90392 0x1ca423885bb0212 0x1b2c38e86cd0d76))) (q (q (w 0x26944e646cb8d8a 0x25fa50dc5bb1433 0x9ec1998597020e 0xe9c21d84fd0f4e) (w 0x27c04d80990742 0x27344cd87b3142a 0x1aec34084710212 0x1c4438e87210d62)) (q (w 0x286c39287230e3e 0x16ac21a84850d96 0x10ee3de85cd0f9a 0x1ac649189c10b75) (w 0x10ec365c4210f75 0x232446b86ee8877 0x13e43d987a704f6 0xe9a3dec59d09ee)))) (q (q (q (w 0x9ec3d987a709fa 0x1bd42bd857d0832 0x16ec1af87270dee 0x1ef43e085470d62) (w 0x149c50c809f0132 0x1b3c25746b18b5e 0x9ec19a868b0d1a 0xae43d187a702f2)) (q (w 0x1e9a345c5a10576 0x5e413d87a3057a 0x16843dec32f065a 0x239c38f87210d02) (w 0xb9434587ab060e 0x10ec21a84850d62 0x1ac650786868d17 0x16bc17287bd0af6))) (q (q (w 0x1f1429d84190a52 0x17c27b855f0f66 0x1c7e29e82f900ba 0x5e437b86c90969) (w 0xaf42bd87a30dea 0x1ef63d985030832 0x13f43d386d513a9 0x1c44379899c92ff)) (q (w 0x1ef427e87a712fe 0x1ef63e0859d0b42 0x14f43de8527129d 0x16842ce871f0ada) (w 0x1f403f85c50b92 0x121421d868b0f9a 0xe121c4c4350712 0x1fc1d383a906ae))))) (q (q (q (q (w 0xd5e04f80990ee2 0x279221dc8850d65 0x1104221835f0196 0x1c2c3d187210d5a) (w 0x24242c5870f0f66 0xe243e484210f76 0x27c04d8099090a 0x16c02f8495086a)) (q (w 0x2d416e438993ee 0x1a2e2af85c4886b 0x16ea339c68d0ce5 0x1c4434f470f8e4a) (w 0x1b8637087268d3f 0x24d2310c7110c41 0x1ca42db471f86be 0x1b523dec6b50d9a))) (q (q (w 0x9ec31b46d58e22 0x25fe13d8582929f 0x17342e249cd8a4e 0x27de29a84ce93cb) (w 0xa5250cc3170569 0x26d42204a1b8502 0x228426649b58b0e 0x117c40f48a189ba)) (q (w 0x230414a4a1d9086 0x181e38c86069183 0xda42c388cd09b9 0x12dc25c8846919b) (w 0x68c46089d4943f 0xc7c24f85c89183 0x288e1ee85ac9443 0x2896140827f0ff1)))) (q (q (q (w 0x242a30fc61f052d 0x1b8c26e490b807a 0x1bfe37f8586944f 0xa1c514c2fb0549) (w 0x1a403582f69457 0x28be1f48440945b 0x7de0fc81f70751 0x28c6249849100d9)) (q (w 0x268a519c3151121 0x268e16d82e1062a 0x1ab2454c8a90dbd 0x5e44d0832f11ea) (w 0x1a4033853a8d5b 0x28d60ea82b491eb 0x1b7e38886df09bd 0xd4a51bc1cf055d))) (q (q (w 0x28e626784d30976 0x160a34ac7190d29 0x181c2f84a3b8a4e 0x4f443a4a3d80f2) (w 0x137a51fc2e305b6 0x27b436d4a41896e 0xe824f6c57b0db7 0xb6a521c35f0812)) (q (w 0x157c2e54a458446 0x292606987d6948f 0x292e02584650209 0x6a2526c19505b5) (w 0x11942d24a4f8326 0x14a441745a589fa 0x1a4638d869094a3 0xa92529c2e505b5)))))))) (q (q (q (q (q (q (q (w 0x1a52ac25304a2 0x26e422345d58baa 0x9fc06982a914af 0x1bd437b86c894b3) (w 0x16436086028deb 0x97c12e82a48c07 0x29760b784b494b7 0x1e21dac3b50a39)) (q (w 0x86c16d46078c0e 0x29860b282dc94bf 0x1b9a531c13f05b9 0x1c4433046e78e3a) (w 0x1ba637b86e88cc3 0x29961dc85610a39 0x16e2533c3b90a39 0xee42914a6993de))) (q (q (w 0x8ee11d827c94d7 0x6a24a4c02d1291 0xb41ad41a98056 0xd76016835c86b7) (w 0x7820edc03d03b5 0xf40ee41e1807a 0x5ee04d817a83bb 0x9f20d5c02b0355)) (q (w 0xec074427d813a 0x76601e81d881d3 0x39a0efc03d03bd 0xec07240e78076) (w 0x224601f889081cb 0x13a44dc22d1135 0x26c0bf404f8072 0x13601c804c82ff)))) (q (q (q (w 0x3220bec09b02f9 0xa406340c98052 0x31601480c4818f 0x107a20ec09f0839) (w 0xe4028441f813e 0xe0e01f838280a3 0x250a1c2c03f0709 0x13e44cc4943805a)) (q (w 0x8ee04e823a9333 0x12211ec23d149d 0x7c0224049803e 0x11e00f8046808b) (w 0xdca1a9c02506a5 0xd40e24373806e 0x70e01a81c2838b 0x7020dfc035037d))) (q (q (w 0x8406041c1806a 0x226601f88988183 0x28ca525c2bd1495 0xaf42d24a33807e) (w 0x23b629f88ec8b4b 0x222242dc03510b5 0x12dc45048898066 0x17662ec80069143)) (q (w 0x1a2eec5dd000d 0x178400345df8bbe 0x17863008058800f 0x1622ffc5ff00b1) (w 0x183403c40598c0a 0x1e630780788c03 0x4ea056c6130159 0x18d409d46058c66))))) (q (q (q (q (w 0x4ee318813a8c1b 0x55a307c63902ad 0x196c11c41578c76 0xf4635383d08473) (w 0xfca309c6a907e5 0x1c0c2c343f38d56 0x18ce38085868c63 0x161a31ac7050b0d)) (q (w 0x1bdc11c45878e0e 0x18e636686b48473 0x2b231dc6cd0d7d 0x1b3430640ad8d9a) (w 0xfce36683f28c1b 0x19ea313c68d0c4d 0x1a340ab465b8d1a 0x19ee39086b882af))) (q (q (w 0x1aea33bc71d0ced 0x1c7409d468d8e3a 0xf4638e83d08277 0x18ca353c71d0dfd) (w 0x1c6431e46338e22 0x194e38c86528c7b 0x1a9230bc71b0c2d 0x1c242fa46a58e36)) (q (w 0x186638486188beb 0x17da2ecc7090bb1 0x1bac32145f78dd6 0x177637585dc8c87) (w 0x18022f0c6eb0bc1 0x1b042ef46018dd6 0x1e636080788bbf 0x1a2fcc67f0bf1)))) (q (q (q (w 0x19fc02c40078cfe 0xee01d801a80b3 0x6a042c0850035 0xbc00d467f8e5e) (w 0xe601c801a805f 0x6a01ec03d0035 0x20400d403f807e 0x20e041801a8103)) (q (w 0x6a354c76f0035 0x1e3c00d46ab8ee2 0x1ae63c0801a8d6b 0x6a35dc7790035) (w 0x1dd400d46bf8f26 0x1b363c2801a8d83 0x6a375c7970035 0x1e6c00d46f78f3e))) (q (q (w 0x1c063be801a8dff 0x6a381c7890035 0x3c046401b8f1a 0x46008808c801f) (w 0x232009c0130119 0xc4024408d8e66 0x11601880448093 0x122023c031008d)) (q (w 0x24402240498122 0x11e0488046808b 0x132027c027009d 0x9c028404d804e) (w 0x8ee130823a80a3 0x19fa11ec02b0479 0x1cc40174261803a 0xe60138038805f)))))) (q (q (q (q (q (w 0x1aaa33fc7390d51 0x1cec04646a98e76 0x1aae3ad86b4811b 0x1aea35ac74b0d71) (w 0x1d7c35f46b98e86 0x1afe39f86c08d77 0x1baa360c74f0d99 0x1dac37b46cd8ec6)) (q (w 0x1bde3b386fe8dd7 0x1c0a37fc7470e01 0x1d5c00d47018ea6 0x1c0e47b832c8037) (w 0xa1c17d81b5054a 0x147412085248e0b 0x1c2617d832c8e0f 0x168a388c28113d1))) (q (q (w 0x1c6e22f871989ee 0x1c7601f803d09e9 0x1c863ed80d31001 0x3a2028c09900a1) (w 0xd641d0472f82d2 0x1cee0b480e48e67 0x1d0e04280810951 0x128625280890941)) (q (w 0xe42252c0870951 0x13323adc4190086 0x239c3fc476f8972 0x1dd629f850c8ee3) (w 0x25d23bcc9890ee1 0x1c1c112477d897e 0x1e0604583fd0a4a 0x65a3c2c1d309e9)))) (q (q (q (w 0x4923c4c26d04e2 0x1044438478d82ca 0x88c51f478f882e 0x85610a85208f27) (w 0x1c42290c2870549 0x1b5c385471185ce 0x18ac42b46d78b1e 0xc0447087108c57)) (q (w 0x20e42af88368f2f 0x1e7e25b88368f37 0x12dc41648e18d4e 0x1a6a4f4c6a712eb) (w 0xdc1f68373000e 0x161c3338710800f 0x149c2d643ed8502 0x28fe35387228d37))) (q (q (w 0x293e25b84bd000d 0x44a536c2bb0b3d 0x1634421462b8c56 0x29c614086a694df) (w 0x12e4416855f105d 0x9ec3824a73896e 0xaec23285a08e0b 0x25c04984b294eb)) (q (w 0x29e627b859c94ef 0xbec4044a7b88be 0x29fe20c839094fb 0x1a0c540c27b0659) (w 0x2a0e38882e7120a 0x21b2542c0c1052d 0xaec2d04a878222 0x177430d4a8988c6))))) (q (q (q (q (w 0x1b5c3fa45dd8182 0x229438846d78f2e 0x1b5c42887f71517 0x215c29785fc951b) (w 0x11841cf4a8f899e 0x2a4e20183829523 0x45406086190c59 0xcbc09580a5029a)) (q (w 0x4ae14b82cd130a 0x1caa30cc4bf1401 0x16ec4c28a958bda 0x2a664f9899a952f) (w 0xb2a54dc1470929 0x2a7633c86bd129a 0x160254fc4191045 0x1a543474aa184f6))) (q (q (w 0x2a960d082949547 0x2a9e24384130959 0x2aa60d981af10b1 0x2022555c4c50d4d) (w 0x18dc38487e30576 0x1efc3c88870955b 0x2ac622b859c955f 0x22f62c688bd0619)) (q (w 0x1caa559c99b1035 0x21742d7465b8cb6 0xc04173812a956b 0x19dc39286610502) (w 0x4ae39585ed0e46 0x286a55bc1a309a5 0x2a3a55cc1a3114a 0x143a2abc4b90aae)))) (q (q (q (w 0x105c2bd4a8f8a5e 0x10c1c94abb8a66 0x4c007803c957b 0x14cc20b83d0957f) (w 0xb9c0b9832e9583 0x2b1648382969587 0x20e2563c46514f1 0x195c1084ac98972)) (q (w 0x116c53c4657822a 0x2b2e479867894f3 0x95612a825d03d1 0x7b2566c4b91099) (w 0x253a048c091012a 0x2602567c9050d06 0x65411249818dfa 0x227625e889c95a3))) (q (q (w 0x1102569c9351249 0x2a422143f187e2 0x66e0cd886c95ab 0x2b5e33288fb01e1) (w 0x3c256cc4291051 0x6010801f0002 0x3c622b84630fb1 0x110a56dc40f0965)) (q (w 0x18443a24add8146 0x2b7e00886f68c23 0x1682570c0110d71 0xd941c84ae388c6) (w 0x151c4164ae5881e 0x2ba6022839095cf 0x163c38689051355 0xa0417689669357))))))) (q (q (q (q (q (q (w 0x259e0d1855685db 0xdc0188a7f0f05 0x2bae33b868294ff 0x12ba576c1d709e9) (w 0x259a577c4b30792 0x1a3423949678aaa 0x2bce086847095e3 0x15ea57ac2070595)) (q (w 0x12ca20ac4150a56 0x2bde20c899b026a 0x17b457cc30112c5 0x12245794afb8e56) (w 0x2bf620b84ac95e7 0x262257fc3f70839 0x2aac1084afb95f6 0x30430a86530ba2))) (q (q (w 0x2c06242899a9557 0x13c2581c4b70c65 0xb9c5404b05942a 0x2c2633d86c2960f) (w 0x110c25980cb11f9 0x1c66232871891fb 0x4aa585c8d70d01 0x12dc353412b88da)) (q (w 0xaec38c87f1161b 0x62c1178aaa961f 0x270c50d829704ae 0xb34088810d0596) (w 0xa0417383010cee 0x23f421087ec8317 0x2c3c02887e90832 0x1fbc0c587e50576)))) (q (q (q (w 0x2be43e784630256 0x198449989f90bda 0x1c9439187290e56 0x1ddc3a082810b76) (w 0x4ae3cb86d70602 0x40c082814102f5 0x1e5c09587ea8317 0x1acc3268a7e8257)) (q (w 0x25c3c746d7888e 0xd9c370892491fb 0x2b6441546e18ab2 0x29fe20c87e8924b) (w 0x2aae0bb8137095d 0x1762587c3610881 0xf342bd44c5898a 0x17b436743cd882e))) (q (q (w 0x2c4e2fa85fe9623 0x6b440482f9055d 0x7a43848aad065a 0x198c48288d30d06) (w 0x9ec17381a30e22 0x2a360958a8d0fee 0x2ab61a083d506b5 0x6be26181af09bd)) (q (w 0x16ca58ac1790665 0xf2c4364b178a4e 0x2c6e25f86a69633 0x2c7601b80330889) (w 0x1602048c1a30121 0x18c258fc097012a 0x24644be4b2190fe 0x151c42349198ba6))))) (q (q (q (q (w 0x282a591c5b712fa 0x24cc4a84a0b8346 0xd141fd8382964b 0x1bf2594c51d164f) (w 0x1b545054b2b913a 0x198c43f8a0a965b 0x2cc612582f6965f 0x302599c2770659)) (q (w 0x1cf259ac111021a 0x7c0f388af15ae 0xd945034ad78042 0x222c14b4b378a9a) (w 0xb421e488b8b1e 0x4c01d4b398052 0x12fc4374b3b8022 0x2cf602583a490df))) (q (q (w 0x2cfe05e8285052d 0x2d060e782b90401 0x2d0e153825b0551 0x2d1625e82830d4d) (w 0x2d1e25e82830c65 0xd4a5a4cb210999 0xc5c16d4b4b878a 0x2d3e2c28294969b)) (q (w 0x1b543308b51899e 0x2d0c182860696a7 0x2c845054b55854e 0x24043784b218972) (w 0x16325acc99d16af 0x2d762bd8b5b916e 0x2d7e16e823f05c5 0xe125b0c6a70cd5)))) (q (q (q (w 0xf842d64b63867e 0xa9a5b2ca3100da 0x2d925b3c2fb16c2 0x21625b2c2f305ea) (w 0xe125b4c36d06de 0xe421fbc34707ee 0x10ec27042c7858e 0x6944c5443b888a)) (q (w 0x57e0af817a9317 0xcba5b5c15d0b91 0x5bc2574b6d9622 0x2dc627e85a296df) (w 0x171a5b9c4f70705 0x2bfc1d44b758abe 0xb40138065074a 0x2a6654c895095ff))) (q (q (w 0x41c081815b02f5 0x2d4c342832c82b7 0x1c225bbc1a304f6 0x6d40f4470984f6) (w 0x2dee13d81e896f3 0xaf42d04b7d91a6 0x12ca5c0c45d16ff 0x12f42e84b8393f2)) (q (w 0x23c41974b858976 0x2e264638778970f 0x2e2e065816f01f9 0x184014802702b5) (w 0x57c5b5817a971b 0x2dae0d1898282bf 0xa925c7c58b0ded 0x88428f4b91860e)))))) (q (q (q (q (q (w 0x69417782949727 0x16c41728296972b 0x2e6620c84b4972f 0x2e6e13b8a5b0af9) (w 0x26425cec19f0bb1 0xbc41974b9f8a4e 0x296c2c04ba182ee 0x4cc1964a5b84ee)) (q (w 0x15342df4ba38666 0x2b0e17f8ac2974b 0x21525d3c0db0885 0xce41d94ba98972) (w 0xbe408482dc8767 0xa9a5d5c5bb08e2 0xd4a187c30f019e 0x76427a4bad8d1e))) (q (q (w 0x146449e85ac975f 0x128c1718087044e 0x171c35a84050f1a 0xa9c17c82fb0b92) (w 0x24cc2e686730d8e 0x2814221876b0d6e 0x10fc06987010846 0x184006800b0012)) (q (w 0x5e43a3827f00c6 0x28162108752927b 0x2c004893d0036 0x26843ab493d801a) (w 0x1c2c49887530842 0x1d1c49e86f70b1e 0x24f6004800b001a 0x1ad25d8c4f90b45)))) (q (q (q (w 0x59c17d8bb385ba 0x32c0748161054e 0x9fc006800b0012 0x25825dac747087e) (w 0x269c4a8496185f6 0x2ee61b28440976f 0x17220cdc1a10335 0x3fc074872f02ce)) (q (w 0x88418c82e29777 0x2efe1398324977b 0x1125e0c2690a3d 0x8841714b139626) (w 0x25841728bb29787 0x340058009065e 0x2ed407f4bb38e8e 0x2e1c385816f10d6))) (q (q (w 0x1cfc01480270b1e 0xbec5028757127a 0xb1417b82e70e8e 0x2eea031c06300c2) (w 0x9c00485cd02be 0x24f439f80610052 0x18c37b4bbb940a 0x24006800b1776)) (q (w 0x2b960228ae480c7 0x185430d86070bee 0x7942fbca550182 0x1484153832d0146) (w 0x21ac2f68a1b052e 0x5dc0b989050c9a 0x1c34389870b0e2e 0x1bdc3a7858f170e))))) (q (q (q (q (w 0x1c04031846308c2 0x2c00482fb05ce 0x9fc39c8731001a 0x28143ab893d0e7e) (w 0x17dc19640638e8e 0x24f439c8731052e 0x1c4c326870d120a 0x3644b787170bda)) (q (w 0x163c385886b054e 0x28143ab874704fe 0x215c0db85d883cb 0x17f42ff836506c2) (w 0x108c3558aa70882 0x7400481e505de 0x1ce4398800d0016 0x25bc38a89f91262))) (q (q (w 0x21ac15380d9054a 0x1d1c13f858f0e16 0x2e1a0dbca050eae 0x2eca0f2c2f102ee) (w 0x5bc0bd815d02b2 0x78c16080fd0bef 0xa9c06581e5036e 0x9fc0308029004e)) (q (w 0x1c2c435893d0e7e 0x1bdc2c787170bda 0x1d1c006800b0012 0x5644968296836f) (w 0x36407e80c102f6 0x18401480270196 0x1ad449e873f04fe 0x24006800b00c6)))) (q (q (q (w 0x1d5c2c7870d120a 0x1bda031c747140a 0x2c502875710ca 0xa5a0acc009001a) (w 0x56403182f11556 0x1c34482827f0c2e 0x1bdc2c7871513f2 0x2c0db82f90e8e)) (q (w 0x78c1608009001a 0x2b6c5c5844680c7 0xb04031885706ca 0x1cc4014802703c6) (w 0x24c449e873f0e72 0x21ac4b7871513f2 0x1d5c37b858f0e16 0x2c0db8303140a))) (q (q (w 0x18e3a38009001a 0xbc414b81371731 0x17f420984b282b3 0x564060829705de) (w 0x56630b8739003a 0x5640bb83291509 0x2b9442b41598c2e 0x1ce439881590be6)) (q (w 0x1c4c326870d120a 0x5662c7871513f2 0x564194c0d90885 0x1d3c0db830300c6) (w 0x24f439f827f08c2 0x1c2c435896f1262 0x2c00486f70b1e 0x1d1c5028757001a))))))))) (q (q (q (q (q (q (q (q (w 0xbbc4b9829480c7 0x6de1778aa482b3 0x3fa031c0630ea5 0x9c15380cb0bee) (w 0x1cfc13f80610052 0x1722209c747127a 0xbe43978bb50b56 0x21ac38b85ed0826)) (q (w 0x28143ab858f0e16 0x2c3808b390dee 0x17ce0318009001a 0x12142f98b6f01fd) (w 0x27e403187011672 0x9c37b858f0e2a 0x2c49e873f0052 0x57a031c009001a))) (q (q (w 0x21ca0afc0610b9a 0x2814074872f02ce 0x1d4a2f9c0630012 0x17cc07f85f788c6) (w 0xa449e873f004e 0x1602031c06302be 0x17ce13d815f8832 0x239a2f7c5ef0ded)) (q (w 0x1cfa30bc66d0e4a 0x242f7893d0bee 0x1dac3a3800d0016 0x239c3b545ef80c6) (w 0x1d1a2fbc74700c6 0x185e031876b0c2e 0x17dc39585ed0825 0x1dac18385ef0c2e)))) (q (q (q (w 0xcd2031c74700c6 0x94419644138af2 0x6340c182948af3 0x15e612d8578831b) (w 0x1d2c173866912b1 0x37c16145ef862e 0x17de03182af056a 0x6b42fb82f90bdd)) (q (w 0x2435c858900c6 0x1c34482800d0016 0x26122f7c7170bda 0x11f41de45f785f2) (w 0x185e13781da88fb 0x9f2334c3170b95 0x13e45a0426584ca 0xae03180270056))) (q (q (w 0xa4013846302b5 0x574158415b80c2 0x18c03080f702f6 0x1cbe065844281ef) (w 0x1c2c49880f701fa 0x2e3422c87570b1e 0x219207bc029004e 0x108400d47478196)) (q (w 0x3400587470e97 0xbe4158492d8012 0x16c418b85ce927b 0x2e1c4b182e50d6a) (w 0x26cc24282b105f2 0x24b42c787170bda 0x3dc35f806302f2 0x34004800b0dee))))) (q (q (q (q (w 0xac4d886b881ef 0x192c49989510ebe 0x24b6006800b0012 0x1d3c49686c71251) (w 0x5e42e685a108be 0x56c35f84210eae 0x34004800b01ee 0x16ec065893c925b)) (q (w 0x1b0c49988bb0886 0x1b0249ec0630d8e 0x121420c8b3908be 0x5e449e84af0966) (w 0x56c35f84210eae 0x2407b892d0ed6 0x23f207bc00d0016 0x261419982ef04ee))) (q (q (w 0x56e0bc8731003a 0x1d4a496c2e51309 0xc4c04640f781ee 0x2f02046c063062a) (w 0xad249ec1db04e2 0xa04460497381c6 0x253c35c48c185ce 0x43c17f815694ab)) (q (w 0xe842cd83a282af 0x1104259835f0812 0x2a1607b802d004e 0x2972552c0eb0585) (w 0xe8407f84850812 0x2a9439f84611672 0xd7c36080cb0e02 0x9c22089510886)))) (q (q (q (w 0x27e407b802d0052 0x162c38589310e2a 0x2450287570dee 0xad2014c00d0016) (w 0x16642d64a5d8196 0x12bc29384851672 0x24cc48086c713aa 0x1afc0bc86b90d5e)) (q (w 0x18c07b80290576 0x24006800b0e02 0x1b1c3258b7a954b 0xdb43608aa9150a) (w 0x11044a880cd01a2 0x5e455288a70886 0x1d5c39c8731003a 0x68c15d86bf140a))) (q (q (w 0x1ae407b80630052 0xa6004800d0016 0xe8c0f985db02b5 0x12cc244835f0812) (w 0x110c06889b30882 0x24c401680270e8e 0x17b438a89f90e16 0xae437b858b0e2e)) (q (w 0xa415b86bf02f2 0x108c35580f700c6 0x1d2c004800d0016 0x9e006800b0012) (w 0x1d3c21089510ead 0x162c3858931004e 0x3dc01482b90dee 0x34005800900c6)))))) (q (q (q (q (q (w 0xbbc0d2829c804f 0x9e01387528053 0x2c004802b14a9 0x16642d8402d801a) (w 0x5e425784851672 0x34005870101ee 0x16ec3b5415b8012 0x1d2e03182f9062e)) (q (w 0xb743a7c16101c9 0xb0c0e7874b056a 0xb9417386b502b6 0x108439286c701ee) (w 0x18c013875f01d6 0x24006800b0e02 0x1d1c016876682b7 0x9c3af84210eae))) (q (q (w 0x24006800b0e02 0x73c01682c28e97 0x9c3af80f700c6 0x17dc15a402d81d6) (w 0x18c0ad874b005a 0x13dc57f402d8d0a 0x1ae44d886c108be 0x3400587010056)) (q (w 0x192c4798b8f0012 0x2c013875f005a 0xcb2015c009001a 0xb613d899d13b2) (w 0x1d5c1af80cb088d 0x17bc2af84f5056a 0x282c0f486cd035a 0x2404013875f04f6)))) (q (q (q (w 0x1c2c498871311a6 0x24144ac86b5062e 0xaec37b85930e1a 0x1cfc15b86b90346) (w 0x2c03180f70056 0x1d4a0adc009001a 0x4dc31545ef8846 0xef4237847307ce)) (q (w 0xc2429e851d0756 0x1942dd85b70616 0x22ec34687390e62 0x29c35589590e16) (w 0x16145b58527053a 0x164c3868905052a 0x1dac15b86b90346 0x1cfc15d86f702b6))) (q (q (w 0x2403180f70056 0x196172800d0016 0x37415a81ad16f5 0x18403282dd024a) (w 0x256435a871311a6 0x1bdc2c9870d120a 0xadc35c81a30576 0x18c07b802b0e7e)) (q (w 0x186004800d0016 0x182032c5631725 0xdec28240618bde 0x2342b084f509de) (w 0x9c3af80610556 0x1c3448289590d6a 0x68c15d86f70b26 0xac39f82b70d72))))) (q (q (q (q (w 0x34005806301ee 0x4bc4b340278012 0x142c0aa847308de 0x1d5c48184430b76) (w 0x1c0421184210d56 0x1d8c25c8b6b0a62 0x24c40ad876b004e 0x1c2c480868d1176)) (q (w 0x1bdc35c85930e1a 0xac39f82bb056e 0x2c00e800901ee 0x18c39c8731001a) (w 0x2e06980ee8013 0x360cf82830531 0xa0437f8a190d69 0x2401e803b04fe))) (q (q (w 0x9e0688442803b 0xae0d9825509bd 0x1aea030c30b0b7d 0x18e29e85470e3a) (w 0x232a046c55f09e9 0x4fc09240f784fe 0x18e004806282b7 0xef2285c24504f9)) (q (w 0x118407f45ef87aa 0x1aae45c85d28bef 0x1bde0a3813f05bd 0x2172398c00910ed) (w 0x2443a47398012 0x1b6004806c8e7f 0x28c23a5c00910f1 0x2438e47538012)))) (q (q (q (w 0xfe004803e8e3b 0x21201ec0090079 0x2401d40858012 0x20600480808077) (w 0x20a3a1c0090e85 0x243c940838012 0x1d7e0048abe8eaf 0x2cea3b1c0091569)) (q (w 0x245b247678012 0x16cc17283348013 0x1e4e29385750ed7 0x17442fc819d0091) (w 0xf2c1a9868f0d26 0x3d4066838b1366 0x5e43b6873701de 0xcdc2c9871511f6))) (q (q (w 0x2b745558b188093 0x109435481811366 0x1cdc19b8049084e 0x1c2c498876d011e) (w 0x5e442f871513f2 0x1262c987170bda 0x21c20cec3370881 0x166c0fd45f984f2)) (q (w 0x217604e809903fe 0x137c4df86f312ed 0x21d629384b70a7a 0x17402d831705ed) (w 0x65423e852490ef 0x171c43b81e10032 0x13e403e807f13ca 0x17402f853b0b62))))))) (q (q (q (q (q (q (w 0x1ecc43a83890b2a 0x6b427c87c109fa 0x2ce05980c688fb 0x31e1d483f70749) (w 0x44009800f0d7d 0x2dc39d43a98f46 0x1afe2638b4e87ef 0x13b41bb81d5007d)) (q (w 0x8c269487589de 0x4c37f4025804a 0x21e63d58011001e 0x13420e6c1cd09dd) (w 0x232e36a8661169e 0x11bc0a9812f0c55 0x51c036412f88e6 0x22dc2be462b87c6))) (q (q (w 0x110245bc27b0b1a 0x178c37649679262 0x1bb611185228bc7 0xac24d8caeb0595) (w 0x143230bc2b30c2e 0xae42cf49d98a52 0x68c4a58710940b 0x13442c282989297)) (q (w 0x29564b3870a9463 0x2641d3835f10cd 0x22744e84a85813e 0x1cdc2a7854d10ae) (w 0xd2c2db876d011e 0xad2552c4fb0f4e 0xe8255ac4e9132e 0x3343d58ab5154a)))) (q (q (q (w 0x27c04c80d301a2 0x28c2552c0cb0f82 0xe841a58abf8346 0x13ec3d3809f156a) (w 0x26404d80ff0176 0x2afe05d8abe956b 0x153442b800d0ba9 0x2afc0ce85b70a9e)) (q (w 0x2ad43d580db01b2 0x2a943d180ff0176 0x26c04c808f0e6e 0x1f0427d87a70eda) (w 0x1c3448289010196 0x162c38589311176 0x24c422189eb150a 0x3a2542c58b0e16))) (q (q (w 0x2be0838105015e 0x1cdc06c82a11655 0xa1414c42a18eda 0x1e9c2ec81a30146) (w 0x1eac27a81cf168a 0x182c1af83610542 0x1cdc5dc844110ae 0x554482876d011e)) (q (w 0x16ec2db825f0a7a 0x1c343d988651262 0x162c38588bb150a 0x2362150c9eb0f82) (w 0x109c35448d99176 0x1ec0574a85884a 0x16ea057c09b0132 0x17343e64aa5947e))))) (q (q (q (q (w 0x2afe5db858a956b 0x22362c5888d09a1 0x2b9615a81f30561 0x15d42d982e50659) (w 0x104c2594aeb8a4e 0x296257fc1790827 0x13b43d581ad06be 0x296627c899910ba)) (q (w 0xcb258cc27b0669 0xc1c43e49db93b6 0x238e02188e29657 0x2ce6184855b0b71) (w 0x23c184830b10ad 0x22ec46d4b3b8eda 0x65417148db9262 0x6b44744b41864a))) (q (q (w 0x17e613b85f896cb 0x110a5b7c2bb0b45 0x2e1e2dd815582aa 0x14125c5c43501c9) (w 0x2e3627a84ed039e 0x10941de88970d51 0x1fc02f8423084e 0x21f44dc895a971f)) (q (w 0xd7c15e87a30d96 0x13f41d385a304fe 0xc1c04f809908be 0x1b0c2594b938f56) (w 0xc1c0bc88d71733 0x118c15e80ae91af 0x106421088d70f46 0x1edc3d58b930f66)))) (q (q (q (w 0x1eaa057c7ab1392 0x6440d448d791ce 0x26720c8c2050406 0x29a62a089c994d2) (w 0x1c2c5c9c86b11d1 0xb945bb4bb38b1a 0x2ed62d685b10a4e 0x5cc5dbc2ef11f9)) (q (w 0x2e8c199832d12fe 0x1cdc13d854f15d6 0x283c1c483070eda 0x235c39585ed0e4e) (w 0x235e3d580af0f4e 0xb942d985271391 0xe243d58307065a 0x2bc3d3827b11ae))) (q (q (w 0x2bc4938680815f 0x2be46b87ab060e 0x267246bc53512a9 0x2a02493c5b30a4e) (w 0x283c1c4892705ca 0x16e439585ed0e4e 0x266445f87c8924f 0x249e05789270f4e)) (q (w 0x13f41a589d10f4d 0x1edc22f83570742 0x1f0425b809f0132 0x254426e835f0f66) (w 0x1c9436a8933137e 0x1f244f187bb0b7e 0x249c3e084b7117e 0xad415d80e486af)))))) (q (q (q (q (q (w 0x1aa41718195055e 0x108c2138425134a 0x108405788bf80f6 0x27260d58196924f) (w 0x1ebc17c89270f6d 0xd5e4e783570602 0xe1c220835f1719 0xa844bc87a2924f)) (q (w 0x8dc51c42a18f66 0xc2c59d878f0d22 0x15cc19a83330272 0x26cc25984170aee) (w 0x153c49382a102f2 0x1db404787370a9a 0x1c2c498870d1202 0x1c5c2f6871513f2))) (q (q (w 0x2bc1ab853d0b16 0xc2c2dd42378f92 0x8dc4f187ba8543 0x249e2a38356846f) (w 0x1eba11bc2370f82 0x1f143db8a8d171e 0x249c3e089990a82 0x2bc1ab853d046e)) (q (w 0x132c46440af8b6a 0x1a7c50781ed157a 0x12cc36386c90c96 0x10c0bc827b0832) (w 0x21f21abc7a7046f 0x10941ad492784fe 0x2404266435b887a 0x1b2a4d9c70d096e)))) (q (q (q (w 0x256c3dd49cf81a6 0x157c27a835f06fa 0x278e2e6859c93a3 0x1f3455ec45f09ee) (w 0x11043dd4b3b815e 0xe841af837d171b 0x1f1408586ab0696 0x1c34480809f0132)) (q (w 0x27442c9870b1262 0x1f242c9870b1262 0x274605787cd1676 0x1eda5dcc6a70d5d) (w 0x1eea4e8c1ad13a2 0x2eee1af837d088a 0x1f1408589d30d55 0x1bca4e9c4f50abe))) (q (q (w 0x1f14294857d165a 0x13bc13d853d0abe 0x1f344cc84f70f4e 0x2644e94b2d815e) (w 0x274e05787cd013e 0xad44b2c2f912c9 0x17b44e98bbb0196 0x1c2c38b89011262)) (q (w 0x2cb43e4858f0e1a 0x1eac4e9c0af0f9a 0x3924e8c1ad13a2 0xb7421a81250852) (w 0x258c19787af05ca 0x5e4075807b00b6 0x2cb605787cd12ca 0xe342ff81a509a1))))) (q (q (q (q (w 0x23c39b84b315de 0x70c31f88b3113a 0x175c05e8b2d04b6 0xad406580ef01e6) (w 0x23ec4fc85ed12ca 0x1c3438a87171202 0x1db439b81790b26 0x1ecc14f81ad09aa)) (q (w 0x3be05787cd13a2 0xad417c827b0665 0x23ec2f680f30196 0x5e42c987150e2e) (w 0x1ecc0778043035a 0x26641ab40ef93a2 0x27443d980ef0f92 0x10844d087ba81df))) (q (q (w 0x15ec37989330f6e 0x157c3e284190a52 0x1eac4e887b30a7a 0x3be05787cd01de) (w 0x163c02189e70f91 0x13bc34f88f30722 0x6b407784f506be 0x3be4e887b30832)) (q (w 0x257a0e1c5e30ab9 0x1ecc20c80ef0d8e 0x60c26740ef93a2 0x10845c64183897a) (w 0x164c5c1871484b7 0x157620c817906af 0x11340f78a590f75 0x157c2e284ef09da)))) (q (q (q (w 0x16742cf85ad0a76 0x1f3402e805f0b9a 0x1e9c27c8389015e 0x7be2ae87c9046e) (w 0x11360f78b3b0f65 0x172c0ca89d30641 0xef425186a90a4a 0x10845c78423084e)) (q (w 0x1f403d807f00be 0x1f342af81ef0f66 0x25c22aec425015e 0x164c385886b139e) (w 0x11343e480ef0f56 0x1e9c45c8a0a81df 0x1f1407789d3039e 0x1ecc22687c90aba))) (q (q (w 0x2bfa077c7b703de 0xe2429385b305ca 0x1c5c2f6871513f2 0x3542eb41ef8b16) (w 0x17443038059037e 0xd4c34786930c7a 0xcdc20c841104a2 0x15ec2be8183034a)) (q (w 0x7bc4ea889f099a 0x1cdc52084dd1576 0x283c25b876d011e 0x1c5447d8713110a) (w 0x35607787c10b16 0x3bc3e084db04b5 0x138402486ca83df 0x12dc44f84cd03de)))))))) (q (q (q (q (q (q (q (w 0x1c2c4988713110a 0x1edc07787c10b16 0x5e43c9404981aa 0x17b41c480d50092) (w 0x7ea024c58b0e2e 0x2642cf85a108fa 0xda43d940d5813a 0xe1406983a30876)) (q (w 0x642ce85fb0f76 0x1fc0d681e103e6 0x12dc04f809900fa 0x1eac1a580ef0f82) (w 0x27e21380c480fb 0x217427e87b706b6 0x26402d805f03fe 0xae403e40c5813a))) (q (q (w 0x1e9c0cc80d5018a 0x1f344ea889f099a 0x1f0425b80eb015e 0x17342d6852701de) (w 0x1f341c480490f92 0x17344a94049815e 0x21fc38980af0f9a 0x2da44ad407d8092)) (q (w 0xc143db84210f76 0x67c06a82b90f56 0x1db404787370332 0x3bc3e080af0f9a) (w 0x2cfc03e86d11262 0x31602486d90cce 0x1eac3db8421117d 0x1e9a06ac29504fe)))) (q (q (q (w 0xbdc06a81a3018a 0x94c333805d00b6 0xb9419782f9066a 0x5e41c485ad0b62) (w 0x162c3e486d90bda 0x1f4024887f0e26 0x14f45c782f68093 0x164c3898a0f0af6)) (q (w 0x149c20c805b0f6e 0x17402f85ad0a76 0x16e1c487c90b62 0x1c34480890516a1) (w 0x25ea03ec1a30b26 0x25e408340c585f6 0x1243d1809b0132 0x1c344828b9681ab))) (q (q (w 0x2ec3d5827f0b1a 0x7be0e382ae81df 0xe242d88877150a 0x3bc3db80af0f9a) (w 0x2e5a06ac38901aa 0x3a2077c3890176 0x17dc0f9c4270842 0x1c3448280ef0f6e)) (q (w 0xadc3d5827f0b1a 0x1e8c04d809901aa 0x1f206ac07b0092 0x16b42d8852705ca) (w 0x1ecc06a87a70712 0x147a02dc7c900b6 0x269416e407d8446 0x170c5c740d58846))))) (q (q (q (q (w 0xe242d9853b01aa 0x16c05787cd00be 0x14f45c7405b80ba 0x11843d984190af6) (w 0x1c4c50780490f46 0x1ec0f980fe80bb 0x11202fc09b0132 0xe3c1c98365147a)) (q (w 0x106452d805d0996 0x11843dd87b312de 0x27d402f810b08b2 0x23c02d82e501ee) (w 0x240402487a30eda 0x1934507870d120a 0x162c385886b0e26 0xb040f1827f0f92))) (q (q (w 0x1eea02dc7b7053e 0x32c02ec0df0886 0x9ec0f481ad056a 0xadc18b87a70346) (w 0x1243d1805b0f56 0x1c2c498871311a6 0x1f2405787cd0b16 0xadc38887a680b7)) (q (w 0x273202fc0490f46 0xbac4b485b30f1e 0x9ec0d882e505d2 0x1db404787370e12) (w 0x1c5c2f68713141e 0x13540e040d58f56 0x118430a84ff0c7a 0x1243d187b70182)))) (q (q (q (w 0x7fc05d80a301fe 0x67c14b857902ee 0x256417389610332 0x6b406580d50f4e) (w 0xa1c17d82a5054e 0x16c3d7805f0f56 0x1e8c04e809b0132 0x1c3448283890092)) (q (w 0x1c5c2f6870b10d6 0x256202dc7c90b16 0xa940d681fb0332 0x27404c82fb050e) (w 0x1c2c435870d120a 0x17e3e4805b0b16 0xa9c065888101f9 0x1243d1809b01ab))) (q (q (w 0x1c2c435870d120a 0x7ec0cc87c90b16 0x3be04c809d00b6 0xbe411e8a5301ed) (w 0x7ec0cc827f01de 0x16c3e4809d0132 0x16ca02fc05f0f5e 0xbc4193878f1476)) (q (w 0x2ec014829705ca 0x9fc15480cb01fa 0x26c04c808f0e6e 0xe2402487a30eda) (w 0x1c4c507870d120a 0x16c2c5870b10d6 0xc0c02f81ad0f92 0x17c0d688e9060a)))))) (q (q (q (q (q (w 0x1f242c5870b10d6 0x9fc0d180d48053 0x1243d1809b0132 0x1c2c435870d120a) (w 0x1e9c3e4805b0b16 0x113c074405f8052 0x41c2af84f5086a 0xb9405d87c101fa)) (q (w 0xa643e281ad036a 0x68c50581e901ee 0x26c04c807b04fe 0x241448080490f46) (w 0x162c38988d30e1a 0x9ec3e4829f00b6 0x1ebc17c80290f4e 0x2bc3e6805f05f6))) (q (q (w 0x17e21b899e8053 0x1084082872f0f75 0x26c04c899f00be 0x1c2c49880490f46) (w 0x23e3e4805b0b16 0x32c014805d0f55 0x162c385893101fa 0x26c04c808f0f92)) (q (w 0xa602487a300b6 0x16b401480af1569 0xaba02dc3890a4e 0x11f405b80e910ee) (w 0x16842cf80fd08ba 0x26c04c807b057a 0x16b42d880490f46 0x2bc3e680290712)))) (q (q (q (w 0x1a14379802c80bb 0x1743d381a316a6 0xe242d882e500b6 0x2dda016c0af0f9a) (w 0xaf42e487a705f2 0x108c21085a10946 0x1fc016899f00be 0x16c02487a300f6)) (q (w 0x1f341c485b105ca 0xa42e68029015e 0xaba014c0af0f9a 0x243c256402d862e) (w 0x16e008875e8093 0x212202ec0291215 0x1c7202fc7f5039e 0xa400780130022))) (q (q (w 0xad40b08b8a80f7 0x2d43a7407f85ba 0x266462807a811f 0x4400780130d75) (w 0x9a4568409b8052 0x2be19c8b4a813b 0x293a06ac4050f01 0xcec00340e9867a)) (q (w 0x3be25c89d8800f 0x1862085c75d155d 0xd455441f38a7e 0x96e01b8b6884a7) (w 0x16a160c5311315 0xc9e138805b8052 0xd721c4c1671121 0xd761d283a707b6))))) (q (q (q (q (w 0x15b221ac8890885 0x9fc4da443784e6 0x11362b385c68877 0x113e24e85650b89) (w 0x1492226c31d0899 0x12c0814459840e 0x11f60bd817d0282 0x292a26dc1cb055d)) (q (w 0xf4c20e453182de 0xe641f243f587ea 0x12dc2664397872e 0xa400787668733) (w 0x178e0d187e68abb 0x11022fbc3bb0705 0x1c8c2e045fb9266 0x75c27746198d4e))) (q (q (w 0x1aee103850e8d53 0x13b2365c17311f9 0x12c2354737942a 0x181c13f8b9a8e9f) (w 0x15ac2e5475f92aa 0x1e0600b80e48edb 0x13ba070c0e10569 0xd141de478f89f2)) (q (w 0x1c9c4e5479387f6 0xbec50147a3910a 0x1eae454891c8f4f 0x103e1b3840f0721) (w 0x13ba3d7c16b14c1 0xa415984f10712 0xa40098ae08713 0x1d2c1db84828f67)))) (q (q (q (w 0xbd417982d500da 0x1ce428f47b78052 0x119402647bb8052 0xa427b83a3073e) (w 0x171c19382b48f83 0xa40098ade8f8b 0x1f3614088548f93 0x4c008803f09e5)) (q (w 0x2176014805b001e 0x56a43bc37b09e5 0x56e17082db02c6 0x1ce2398c0290e61) (w 0xa439f47398052 0x1b6014806c8e7f 0x13a440c0291121 0xa4026404f8052))) (q (q (w 0x22460148898809b 0x28ca3a5c0290e95 0xa43a948998052 0x4e01480128ea7) (w 0x42007c029001d 0xa43ab40118052 0x1d8e01487628eaf 0x223b3c0290ecd)) (q (w 0xa431540098052 0xbcc10b82da8053 0x18ae092806d02c6 0x13d2454c3691369) (w 0x22e62b485cb0802 0x163c38588bb12f9 0x6c1118839117f 0x23162108427084a))))))) (q (q (q (q (q (q (w 0x20e2485c27f0ffd 0x109400d82231416 0x1cea4a9c421084e 0xb42e582b5056e) (w 0x254c3f6890b062e 0x65438689010a7a 0x1c2c37e88c5107a 0x88c41c84b90b1e)) (q (w 0x108421384250036 0x163c38686e7112a 0x6c1118839040e 0x1cee2108427084a) (w 0x170c44b83ab08e5 0x16c4084812511ea 0x20d40ad82e10b66 0x109400d831b0846))) (q (q (w 0x1d7a0adc421084e 0xa5c1538131029e 0x1b413c83c304fe 0xbd4179832f065a) (w 0x441f3815b05ca 0xc5c18d83190ffe 0x1ee43c5875505f2 0x241421384250036)) (q (w 0x1c4c507870d0d1a 0x1c5c2f6870b10d6 0x56e210873b0b1e 0x2fc21e84610fb1) (w 0x5dc24486050176 0x9dc40e88fd06b2 0x15ec2be841904f2 0x1d4c2e5814b0a7a)))) (q (q (q (w 0x424036878d024a 0xb8c17282f505e6 0x1d54213815b05b6 0x23cc21188350f16) (w 0x1cec2c78713141e 0x3dc3ff415b8842 0xb940b08199056a 0x6b416d82e3032e)) (q (w 0x25140088a410b86 0x14f42b385650f36 0x14a441c851f0dda 0x6c211815b0a4e) (w 0x1c4c4428427084a 0x56e210873b0b1e 0x15440b08a35106d 0x1d5c17a8839024a))) (q (q (w 0xbe429e82db05c6 0x239c2dd85b70ffe 0x108c21384250036 0x1c2c45d8421107a) (w 0x56e0ad873b0b1e 0x1b2302c3ad10e1 0x1ffa39dc2f505e6 0x16340e3870b1726)) (q (w 0x1e360d683010256 0xc042c68acb0595 0x242e2b585c6918b 0x1fb438681c911c1) (w 0x23861408ab90b1a 0x664452c8a512b1 0x2516210815b101e 0x13bc4a9c4fb0705))))) (q (q (q (q (w 0x20e43cd88b9011a 0xbe425b84b9106e 0x19e438682cb0d4e 0x2ae4477858d0fda) (w 0xb9c4708197040e 0x109c212801b0502 0x2514210815b101e 0x231410381968f37)) (q (w 0x20f414082e70f1a 0x109c212801b0f36 0x2514210815b101e 0x1e3612085ae82b7) (w 0x13c23cdc21f0021 0x239a462c4ef1526 0x9ec58a48e1952a 0x15442f3877c91df))) (q (q (w 0x8a611f82288aa3 0x13f422f82b90b45 0x1df61798a5e8bcf 0x251615d82b90099) (w 0x259619689070529 0x12c24bcc1cf0565 0x15ac2ae49119222 0x90c13e497b8ad2)) (q (w 0x23ba4c5c2030402 0x4400d48f191e2 0xb6a00dc013001e 0x10b404046bb8d76) (w 0x38c18f8a350856 0x158c2b0855c9333 0x5ac1398010933f 0x4c37549a5880a)))) (q (q (q (w 0xdfc27a46eb801e 0xadc02880fe86ff 0x25ce18f897281ff 0x3844bd837f0075) (w 0x25ea070c973056a 0x15a443b40e381c6 0x4a4b9c4fb10ef 0xcd24e6c31d063e)) (q (w 0x114c3c249cf85e2 0x3860eb82b501c2 0xb8c3d7823f044d 0x14a45ac445382ca) (w 0x16a40a447af9416 0x25241d149d18186 0x27660868a8693a7 0xcca4f3cb5b1191))) (q (q (w 0x5e458946cb8d96 0x4437549f582ee 0x218e4318a408dd7 0x280e0b3816105c5) (w 0x1b2519c85b0549 0x173c2d64a3b85ea 0x292e24c8482947b 0x293e41784bf1059)) (q (w 0x294e40989630fb9 0x32252cc4bf09bd 0x32608181050282 0x506044808b0645) (w 0xc8e18f831d0021 0x296e0b581630905 0x297e139826b0a3d 0x298618c831b0021)))))) (q (q (q (q (q (w 0x20a542c21d032d 0x2032543c42f0862 0x10c40424a93951a 0x13e45d74aa9885e) (w 0x20543558816955f 0x2ae605a80e4956b 0xcfe1ca833f0705 0x1d221cac08b0641)) (q (w 0xa044dd48b19162 0x6000873c9377 0x2b2e40b82810599 0x1ea568c5471025) (w 0x107c2034adf8ade 0x2bfe217894295c3 0x42589c4f5143d 0x1712535c21914d6))) (q (q (w 0x34c3e94b1584e6 0x2a3440c4b2d901e 0x2d2e01c81fa9677 0x148a5adc1670ab9) (w 0x15044234b698436 0x16c15a4b778a8e 0x11023b3c00f0ece 0x8642914b8386da)) (q (w 0x2e3618387f89717 0xabc15a82b71571 0x15c20e5c7670396 0x69c0cb4767810e) (w 0x8562b38214834f 0x151c409830d1005 0x1ec3c2871c9573 0x2e3e17d87fc8e3b)))) (q (q (q (w 0x20b441489511035 0x7460e882b49727 0x2e5e3fd89511005 0x864241811900d9) (w 0x964108451b8a36 0x1fc2108c2cf059a 0x253c3f542599632 0x8d42bd42cf8fae)) (q (w 0x74401e42358b02 0x1f7a5d7c2b500b6 0x1f725ddc8391342 0x16da5e0c8371342) (w 0xc044094ab99572 0x29f653e8818978b 0x20525e3c0b50075 0xc04405412b8256))) (q (q (w 0x2f2e06e855c9793 0x200a5e6c1b51455 0x1c443f84bcf85f6 0x75e0eb82ae97a3) (w 0x1eba252c08b0949 0x2a3409587e70a82 0x2a1654280108257 0xb8a5e9c307100d)) (q (w 0x2c643f94bd58446 0x2f5e18388029633 0x2b7a262c4c50c15 0x2b7e04180850102) (w 0x1f925ecc27f1641 0x65a5edc27f1416 0x101427a4bdd842e 0x150446a4bdf8802))))) (q (q (q (w 0x68c07b48d592fa 0x3de42687f3100a 0x20125f0c11f05c5 0x7e40cb4be3860e) (w 0x148a5f2c1c7055e 0x14a440242d785ae 0x2fa650985b697cf 0x2f7a5f5c8e71009)) (q (w 0x25f45f54bed83b2 0x2fc60d187ea97df 0x2cea5f9c4050add 0x28443644b3b8256) (w 0x20ba508c41904f6 0x1ff25fac7eb0f5e 0x1c025fbc7eb036a 0x106440d4bf98022))) (q (w 0x2ff6041856c97f7 0x29f25ffc47916bd 0x3c3e44c018602 0xc5418980108f93) (w 0x2f4e5e988509807 0x16ec2db854717ad 0x17af 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18791727109),(3,30830375736082308503060484),(4,1153038615817199803),(5,10330568524683647590420),(6,20669816852),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,963883581633183830),(14,1148524568480202803),(18,23891640325),(19,188022327074841),(20,130306960498860),(21,108209781791925588034134052),(22,1148520721666203814),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,145138219417609),(35,145140366901257),(36,25703448656),(38,11275534473),(39,13423018121),(40,13423149193),(44,15089778950057228369924),(45,113261375971486),(46,113262516822174),(47,9150409311109021220904),(48,210015244632095),(49,873787397950660719),(50,1062978720179380399),(54,13691617436),(60,14942214005766452543494),(61,1071983718733037726),(62,1071986469458370723),(63,64684541958910217041526936),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,1148547113099509926),(71,117658147291287),(72,19864559633),(76,8781695141206379839646),(77,1035941175671111782),(78,102266125508775),(79,117108458586261),(86,15827531609519291531283),(87,178125917454405),(89,14228324501),(96,1243008891927830546),(98,170428262178838),(99,70126184012817579273388168),(100,65289816507423682427240584),(106,1058468521871622306),(112,631421359645211193615417008303),(113,9408915964910835785879),(114,963857191877664914),(115,963870386017198226),(116,3652793136153727483908),(119,199018987479114),(120,1121515618521759768),(123,9150639002939575582780),(127,534850550088384564190698979476),(133,569483248557709473859642834972),(145,986390583580000411),(149,1144042960696180863),(151,57490956710112557385831415436753895430),(157,126033911165968225795260436),(160,139651869827258),(170,188022327336991),(171,15975290227836303171606),(172,1441321209710395437),(173,14295179350),(175,202317522083888),(189,10805821596),(190,10805821592),(191,10805805208),(193,195720317820963),(197,7969822189045649948808),(198,169328817528867),(200,8560118009301235474568),(205,1541626550355567458638367574507524),(206,188022327386179),(211,779216205366214819),(212,11544076450),(213,11544101029),(215,1612349146650714147),(219,169328146489385),(223,10846928735012546469922),(224,10847144907794660253730),(225,2555858464789129534723152861593606),(226,10847144912193109418018),(229,64685132263725575039074459),(230,1071984270166581417),(232,855784546259722390),(235,1040435979876753583),(236,819750800968704162),(237,1035923583082487970),(238,1035927981128999074),(239,1035927981531660455),(240,1035927981531652258),(242,8120680477),(243,8053252101),(245,188421),(247,855785096552456355),(249,58830785011785),(251,65289669010055928265121957),(264,6369414459848786694579663816376346),(266,9408902456310104449197),(276,1053946229137195179),(280,23622918169),(282,202317522141229),(283,4899282969),(284,128452353101016640017219620),(285,1450155),(286,1400997),(297,2089281327771039405301756061679620),(298,1333126515751460900),(300,11806952127454230577184),(301,2089303612203088261587729672962052),(304,106663500726277),(306,12819243180),(318,11879694508),(336,25636626463),(352,23891632173),(355,1616836251590639624),(359,1441268440266637372),(363,8707921659766699942043),(374,169328750338073),(390,210015244214327),(391,11437553313092523515929),(401,1148531167496429731),(403,131405465313438),(404,188022327271443),(415,1049456374747553989),(425,1459208065542299714),(427,8120827936),(429,8117540287063394943124),(430,70125667485961969869537416),(440,13208332681418425950249),(441,12027736546106405347394),(447,1071983719337189542),(449,963883583378350274),(450,1035945575865442498),(452,8560329686730864517286),(458,932350138709885086),(459,71334740848004541286244489),(460,195720318345284),(468,927837191354384408),(473,12175256455500821782597),(474,1071986469458534605),(486,202317522116677),(488,126034501605920164077453380),(502,6577152041),(504,188023938146383),(505,15827801855187573358662),(506,1712331),(507,122609909039255),(519,1477237307928551432),(521,1585442998010216480),(522,1657385143193149513),(526,14027440332),(527,14027423944),(537,119861130461347),(538,6936839126393978639288086992912388),(539,1076488969238724799),(541,53881908805687),(550,1153061708111470767),(551,1153061708111732943),(553,70730388551099426396192927),(556,130857655943211),(574,65289410679062857648423062),(592,139652943790294),(594,139652943757487),(610,17780432595306561345418996226648489988),(621,855785096552505513),(645,12685025454),(650,1630363545428901930),(653,4848077794194713902457427101769887),(656,1396149973305188390),(664,9187383865151459606561),(680,69826169856038),(683,3969705527226055608408041352943449498923876356),(686,113261375897751),(700,175925887361063),(707,28991832114),(722,1153058407294771353),(734,210015244632123),(744,14351864145614343290884),(745,23891632196),(746,14499438098204019703812),(747,153933574250518),(748,14647012050793696116740),(749,100616455241791),(750,163418362088262686699541282820),(751,14942159955973048942596),(752,14794631044877875544068),(753,102265856147493),(754,8121049124),(755,1121513418693992617),(756,24763924560),(757,4685968424769788723238),(758,3547457),(759,981897982089142466),(761,202317522083881),(762,3252489),(763,71032472540147332377280711),(764,193141617527008043445176549380),(765,28253544518),(766,14499483139698522718212),(767,14610163604140780027908),(768,14794640053176776130566),(769,14942204997467551956996),(770,145655974592827369775372087065332959723524),(771,14351918195407746891782),(772,4058770141607283581001),(773,14610172612439680614406),(774,129660688624812113319378964),(775,15347970310097510547478),(776,12214804485),(777,15495760461860801429574),(779,8486331036854419472534),(780,572017632392757298),(783,154485410643988),(784,3449113),(785,1396148323769270294),(786,11437373171306787651609),(787,3547417),(788,3186971),(789,65893984282842114504745106),(792,28454961202),(793,28253634610),(794,28723396658),(795,175925887369241),(796,3514711),(797,3514715),(798,3186983),(800,1603340847549096009),(801,3285287),(803,1585442998144450592),(805,3449129),(806,3481929),(808,3547433),(809,3186987),(811,17614096474918247351157474233877225490),(813,3137851),(815,828762948092846230),(816,3449141),(819,3547445),(820,1148548761762881719),(822,3449143),(825,3547447),(826,3383611),(827,3416379),(829,3383643),(831,106663500726289),(837,1153061708111864030),(838,3416411),(840,3219781),(842,3187015),(844,3252551),(845,17181671533),(847,3449161),(848,25637544063),(849,2711877),(850,3219787),(851,27985199154),(852,1071984270166646959),(853,8121049156),(854,391847256468676633),(856,3023169),(858,873800593164091450),(860,873790697559441448),(861,896326019355865019238262333538),(863,169332106354748),(864,900826588974825544),(869,6490571638195020065915256388501508),(870,1053948976305422442),(873,1121496923871953046),(874,3449189),(875,900767758927708167),(877,3023207),(879,1896075923175522342),(880,572013784102199369),(883,3416427),(884,3481963),(885,1144027566728003710),(886,1062978718233223331),(890,3023201),(891,995399983804268701),(894,27716763698),(895,873798394140835894),(896,116561252991122),(897,170978219360304),(898,463903750927867945),(899,130857655943341),(900,1441184870067265577),(903,28186763326),(904,20670013481),(908,1121523314298650777),(909,1121523315104096440),(910,71939609590682877617750162),(911,25704325207),(912,8043600154838470156311),(918,23891599365),(919,22952468567),(920,130307900022971),(921,65289853509026811628535944),(922,13208364209366475857993),(923,1540361930015563863),(924,15906726044),(925,13691756731),(927,1071985916615409820),(929,9371950409822120460434),(931,10134429783),(933,14832853164),(935,74961407666921880757280905),(937,14832804012),(939,1071985916682657955),(941,1477220814649892889),(943,4103759084610776780966226186021081914384891908),(945,140753260478620),(947,1144045712428351647),(949,1441281637894979616),(950,1148544913472209071),(951,195720318378052),(952,1720477324451766330),(954,13355929156956256485450),(956,210019204644991),(958,129205368479917),(960,963877533245440151),(962,1071983718196175011),(964,131403384914083),(966,140750106239147),(967,1121527164602491046),(969,119860459299015),(971,8523309097),(973,1058459173606678686),(975,126458199302230),(977,24093122663),(979,421967250557172199599724983105136296509444),(981,572017632728301606),(983,7382851625),(985,7600842277073078861864),(987,8670969634170108092603),(989,130857655681180),(990,23019380846),(992,75264155603631956639121576),(994,77380661222659848177696918),(996,1117005968963780728),(998,8120975419),(1065,1044962120431902883),(1066,8120975410),(1067,14462598659850004201478),(1068,1582191371073917402547305542893572),(1069,2089281327771555914135819929124868),(1070,8781695141206715383966),(1071,175924880646176),(1072,3375225),(1073,66527836299302),(1074,8120885270),(1075,8120885318),(1076,195724143591522),(1077,3383607),(1078,1541626551262151142884897198227460),(1079,196819762864166),(1080,1582216129875072045039775274549252),(1081,140204444467390),(1082,8781695141206379913362),(1083,9408884439712907468966),(1084,927841590474686518),(1085,11437445230550093021225),(1086,11437373172956055093273),(1087,3481957),(1088,131404995747998),(1089,1148548761293119647),(1090,3481959),(1091,2941239),(1092,2089303614319446410256819423412228),(1093,66524480421908),(1094,66527030706212),(1095,17181548747),(1096,1148549312122773662),(1097,1121523314097201315),(1098,199018987479082),(1099,1071985917487964323),(1100,1076469725167837367),(1101,1342104578082299938),(1102,1769969080590188548),(1103,195720318345252),(1104,495455339551440964),(1105,1121523315238314150),(1106,8120655908),(1107,188023401275471),(1108,463924643527991346),(1109,3137879),(1110,9445854480807251861509),(1111,20669939717),(1112,20671053829),(1113,3252519),(1114,2068998914540794743476858210353158),(1115,66527836340265),(1116,1148544912465576102),(1117,3383679),(1118,69827109019703),(1119,8523817067),(1120,59380540596265),(1121,13208364209366475923529),(1122,8560329699376322068646),(1123,3137657),(1124,202317387866160),(1125,231451761541156),(1126,4058747620859629346866),(1127,1153058408234655928),(1128,27717001326),(1129,3481897),(1130,69826236997680),(1131,14315164335341316472836),(1132,27717001295),(1133,227057674674255),(1134,25301082174),(1135,8523817022),(1136,21542985783),(1137,1333105624627839001),(1138,1603418372179566597),(1139,25636626487),(1140,170428463505446),(1141,170432825581606),(1142,1612347497383649353),(1143,175926021529625),(1144,66524614565913),(1145,3449209),(1146,15906717853),(1147,2629943),(1148,8523395679932774949014),(1149,3514649),(1150,24482445145825900224364548),(1151,2548009),(1152,3416421),(1153,8523817070),(1154,3416373),(1155,2629941),(1156,8120926281),(1157,1153061707843092655),(1158,32987496521733),(1159,3137889),(1160,572017631990251552),(1161,1153061707843354831),(1162,1153061707843297487),(1163,1148521271623344282),(1164,8523702340),(1165,1071984270166646953),(1166,196821105041446),(1167,196819494158374),(1168,196819964190790),(1169,196821105041478),(1170,14227816534),(1171,1396163717401862169),(1172,23622918176),(1173,169328481959956),(1174,175934544527385),(1175,23892639749),(1176,3383639),(1177,3449175),(1178,25703407686),(1179,69824827408446),(1180,1657454962382864432),(1181,210015244632119),(1182,8707921675158453280930),(1183,1040432681274597526),(1184,1144051209113419862),(1185,121510263562434),(1186,136901614297225),(1187,70126220762173494508462216),(1188,14228742341),(1189,59380205051945),(1190,7017978669840536462358482102829060),(1191,175925887311897),(1192,188023401275465),(1193,70428452352197786550681769),(1194,14315015698961427202052),(1195,1071983718397690025),(1196,20670013476),(1197,1540278906014588953),(1198,153933305790472),(1199,23622975513),(1200,175925820317728),(1201,175926021677081),(1202,279256165601640484),(1203,27716673606),(1204,175925551824927),(1205,210015244607591),(1206,170428463505430),(1207,170430141227039),(1208,170427993604118),(1209,9408879922918737649830),(1210,15436775523),(1211,202317522370633),(1212,1040432681274646678),(1213,1148549312122437783),(1214,25636626539),(1215,202317387923497),(1216,59380204978212),(1217,66527702040612),(1218,175926021685273),(1219,1441221703773937689),(1220,25636626491),(1221,8560118008201522495624),(1222,1044962120432017571),(1223,1071983718196240547),(1224,15839494205),(1225,195720251195428),(1226,140754602934383),(1227,25637150847),(1228,1148544913002389663),(1229,23623073865),(1230,202317522370601),(1231,1076489519061254295),(1232,188022327271449),(1233,8043627195683929669788),(1234,131406606360739),(1235,3088727),(1236,23623073817),(1237,66523809259540),(1238,23019094048),(1239,50583373799449),(1240,11843088951487737774122),(1241,207265190436932),(1242,53881908805682),(1243,27716763703),(1244,2810167),(1245,172627486793754),(1246,1612349146650828835),(1247,3449191),(1248,3137895),(1249,69822679760934),(1250,4058747620857481674793),(1251,13208364209366475661353),(1252,774712605671735459),(1253,25636626535),(1254,1148531167764930743),(1255,175925081931805),(1256,636372817165024375201051394201),(1257,70125519893996081396629640),(1258,195720318345257),(1259,140754602672239),(1260,15121510078609214046209153087049875460),(1261,111232982473814757773639728),(1262,190225914232923),(1263,169328817659940),(1264,196819762864198),(1265,140204444549336),(1266,140204444598494),(1267,66527701835824),(1268,229263611166770),(1269,8523817063),(1270,197369720045648),(1271,3137905),(1272,69826236964937),(1273,2892119),(1274,22971214066318568870453252),(1275,195719646781476),(1276,3514721),(1277,193520221159449),(1278,193520221102105),(1279,495452590436966470),(1280,495452590436966473),(1281,102815747006615),(1282,1153058409375260841),(1283,69826371051590),(1284,69825901289545),(1285,23891632169),(1286,1612349146651091017),(1287,3481969),(1288,194071184875561),(1289,210563859349552),(1290,22952861783),(1291,1121527164602491043),(1292,1148520721598955670),(1293,169328817692708),(1294,8043757814362546061384),(1295,15705358435),(1296,1153061706769293471),(1297,140753327759565),(1298,12483739699),(1299,1927601120567115846),(1300,1396148323769270310),(1301,170428262178854),(1302,13758865594),(1303,188022327484495),(1304,1603450796698271764),(1305,421967250374600801396843684066801486004228),(1306,1040435979809480854),(1307,1040435979876753577),(1308,107606351922292306368299012),(1309,112162871140524),(1310,139654621659356),(1311,25703497778),(1312,196819964190758),(1313,7969898771128894758983),(1314,1058450378654703779),(1315,1148547113099706558),(1316,954846689725177879),(1317,9408830389920309264538),(1318,855787295844130979),(1319,128658297225315),(1320,15705210989),(1321,11806952137353191014462),(1322,25300754502),(1323,170979897163798),(1324,1612349146919657510),(1325,990912328102305951),(1326,104465886920727),(1327,129758144225455),(1328,1148531167496462499),(1329,995399983871516829),(1330,1062978720179642575),(1331,1071986469458632911),(1332,572016533485109289),(1333,71335294313361752313847966),(1334,1153058409375260825),(1335,206724830806106),(1336,27985199163),(1337,140203773296739),(1338,1153058407294886041),(1339,2883601),(1340,1153058409308414153),(1341,1153058409308397769),(1342,1144016572148334655),(1343,109962437730344),(1344,175926021685289),(1345,4161232937),(1346,7600900822769125843102),(1347,14698274978),(1348,1153058408100192409),(1349,8120655913),(1350,17047027771),(1351,13355938164155175510058),(1352,70125556787483129102762137),(1353,139652205330600),(1354,3137857),(1355,69823149604889),(1356,56631023558729),(1357,995415378645057725),(1358,571692156717827249231937126173444837261316),(1359,128656283091025),(1360,202317522141225),(1361,2679109),(1362,69825565540402),(1363,193520154026057),(1364,14698537122),(1365,23622557717),(1366,13624737989),(1367,616566079247609626062098907298),(1368,1153058409375523029),(1369,193528275206236),(1370,1117021362931138618),(1371,195720318058537),(1372,1720501513976463487),(1373,24696963149),(1374,1148554809681027273),(1375,66527366406217),(1376,1878051627316363332),(1377,21475319839),(1378,176475643199508),(1379,1153058409308299417),(1380,128657222557782),(1381,94909827262544455701856282),(1382,136355146301539),(1383,169878573359129),(1384,1035930177400332346),(1385,572013783364001862),(1386,188022327042067),(1387,83570937184261),(1388,14698578006),(1389,193519348686880),(1390,188022326992915),(1391,9371999958763870371986),(1392,71939277553796449545289926),(1393,1153058408100200601),(1394,1049443179064270998),(1395,126458065313903),(1396,99141657449598618031161368),(1397,1441272834487590974),(1398,1071983718196240559),(1399,23622950944),(1400,229254281904154),(1401,190221618995229),(1402,11585325427914766245938),(1403,23622918173),(1404,175930383753241),(1405,8523309081),(1406,23623073869),(1407,121510733447365),(1408,23624130633),(1409,28253675570),(1410,1540358631413039191),(1411,175926021677097),(1412,2892123),(1413,21542985790),(1414,27985240114),(1415,188022327418947),(1416,2892097),(1417,1071985367463542883),(1418,1153061707239121071),(1419,14765490285),(1420,11806970141853008494624),(1421,229255355883570),(1422,22951944199),(1423,24696963089),(1424,7181058089),(1425,210022426263679),(1426,231454110572617),(1427,117661368910023),(1428,8781713157804785205447),(1429,11437553330685045260313),(1430,7896044216645155479575),(1431,20737515561),(1432,130304812990620),(1433,175926021685295),(1434,10183012588691168362517),(1435,69824827482185),(1436,210015244574767),(1437,139653681725608),(1438,70125667436420724566597785),(1439,169328817414163),(1440,628930063954438724548272832666),(1441,1396146124410445846),(1442,3416099),(1443,3448867),(1444,59380205125682),(1445,480376352324444933156156752018),(1446,1148521271623344298),(1447,169331434946596),(1448,1603450799382822948),(1449,231454445895716),(1450,963211045192985788600021024774),(1451,3023205),(1452,196270208417833),(1453,113262516879511),(1454,66527836340304),(1455,104466155413658),(1456,20871659570),(1457,1035945575865442501),(1458,170435509993527),(1459,441385202766725142),(1460,1062978718233223341),(1461,66527702040617),(1462,194067963543584),(1463,1121523865061089433),(1464,1121515067961442473),(1465,75264229494198190269325506),(1466,1153061708111863998),(1467,128658296529007),(1468,10920936392637465042980),(1469,162730472685604),(1470,233648972677156),(1471,1153058408301404313),(1472,1153058408234295449),(1473,188023401275459),(1474,1751954682080706564),(1475,1720563082667417631),(1476,102266796236921),(1477,1062978718233108643),(1478,837769594772381754),(1479,116560446873659),(1480,1396185707164614694),(1481,1540357530760937672),(1482,20669939757),(1483,12618608884295005823030),(1484,27649507360),(1485,13578199813512034140207),(1486,14647012052442963558404),(1487,14764843069),(1488,21475344413),(1489,175926021586973),(1490,210015244378174),(1491,188022327271455),(1492,8121049138),(1493,115465181766875636000587867),(1494,1747438441694011458),(1495,62266837902638546922160274),(1496,1121523315305283753),(1497,66524614680614),(1498,140752252813353),(1499,24482998557155310765654020),(1500,23019143218),(1501,12618626906388083589175),(1502,1148547110146531482),(1503,1144045709810909342),(1504,12618608891989574074423),(1505,1058450378587496602),(1506,1035930177400258623),(1507,106663500800151),(1508,900822188578897983),(1509,927842140230459543),(1510,1396172513293557801),(1511,1035927976698961979),(1512,1387235140342431803),(1513,1144050657008746559),(1514,1058450378587398298),(1515,210022157435007),(1516,7181099049),(1517,1603381534177189939),(1518,842268249215500451),(1519,127008559980710),(1520,986392784549527711),(1521,1053942376886517823),(1522,8597038522894575280291),(1523,128655075156022),(1524,69826370994224),(1525,1720503712730833002),(1526,69823694262946899401441442),(1527,210022425870463),(1528,14228455461),(1529,1144045712696926382),(1530,128657088905326),(1531,954863187835805735),(1532,7822347335440394338450),(1533,14228717649),(1534,72241951834141766272172178),(1535,995415926924337325),(1536,1144016572147818555),(1537,927846539149631651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108301,get4 s2108301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1372574c5f515d1 0x1ba43934c058982 0x544054885a980f 0x302614389bb0c46) (w 0x1382605ca9f0af5 0x1b2270c037006a 0xf3c2664c0d8436 0x6cc2ad8a40981f)) (q (w 0xb6c08d8c0c8367 0x1df451d455b85ba 0xfa426e455b8ab6 0x1df600787b287d3) (w 0x13723d9c04703d9 0x256a51dc55906de 0xb9c196495b86d2 0x1a9c33582a4981b))) (q (q (w 0x84e10982da9823 0x1bf2091c1230905 0x9ac16e4c138502 0x305e1118196982b) (w 0x240a60cc41d0741 0x9140fd4c1b96ee 0x71c0fd4245848e 0x307e18488fc983b)) (q (w 0x3086246873b0b5d 0x27ac51e848b1059 0xcdc349835293d7 0xf3449181a500b2) (w 0x1cb444f8399163e 0x1c4c4808a0f110a 0x4a42c585470e1a 0xe1c4f585270e72)))) (q (q (q (w 0x20b227fcc1b09fe 0x13fe27f89eb8846 0x123c51ec7310b61 0x108c4184c1b8e72) (w 0x20ca27fc4ff1847 0x25bc0df4c258846 0x3092613c63d0c0e 0x9442be44ff89fe)) (q (w 0x2214507854b1482 0x3096007870084a3 0x30a618d8a610026 0x20a615c4970b89) (w 0x2a616c3190eae 0xc742e34c2f82f2 0x20a4506881a9863 0x14843fe4c33905a))) (q (q (w 0xdc25fbc80d17ee 0xdc61b48bcd110e 0x4125e6c1630b95 0x1e9a0aec15d02ce) (w 0x12fc3ba47a7850e 0x1f9c5bc87f88eeb 0x145c08c848296f3 0x299e2b28a66986b)) (q (w 0x30de04480870ad9 0x1c1a61ccb8f1019 0x89261dc74b08ee 0x147c533879b047e) (w 0x116416442258b66 0x2ec0a481090902 0xb9c197888b02de 0x17b438682810cee))))) (q (q (q (q (w 0x2034164c58b0e2e 0xc7c11287390b52 0x89661d82f9063a 0x2bd222cc3cb181d) (w 0x12062d9851f05ca 0x120439c85a90591 0xbe41128a25101a 0x30ec2c5870d0cee)) (q (w 0x13fc21185c50b96 0xb260098bf8844b 0x195a240c00f17f1 0xcb4197824f029a) (w 0x614052812d0caf 0xb223cdc2951116 0x11dc29c8b8b0102 0x108c218842f0e96))) (q (q (w 0xec28d8be494cf 0x170c5168ae50aba 0x159c2b285ad0b66 0x72c2e185b08a37) (w 0x145c2418119027a 0x4662b2851b0e72 0x2d3c166822f0f35 0xb943538c390596)) (q (w 0x19dc482850708da 0x162c38b85ed0e1a 0x30d439c41cb944a 0x4645fc81cb0b66) (w 0x299c218842f101a 0x15942b384230852 0x2de20e5c4ff044a 0x89640987e704f6)))) (q (q (q (w 0x172a0e5c1cb0a01 0x2241ca422f863a 0x287c609880c872b 0x2ff227fc58b0e16) (w 0x146e218842f1552 0x72e0e5842309fd 0x1f7a2e1c1790fbd 0xefa3cdc83910fa)) (q (w 0x26743f3487d87fe 0x72e0e58c2294cf 0x1d2c23b85391715 0x69c114878c88ef) (w 0x17b42c341a7838e 0x1ff41b887ea8453 0x1b6c4e343719036 0x254441446db933a))) (q (q (w 0xb1c26e478d9266 0x2ddc29f884e858f 0xfc0428c1895cb 0x17141ca843695eb) (w 0x2243b34b4f8b92 0x2de617d8c088ecf 0x29a2381c70311d1 0x14a44ce4a698a52)) (q (w 0x296e52d812297cb 0x30ca1f6c4b707d9 0x2fe62a387a38f46 0x2a4c27e882d1066) (w 0x10fc4924bfd8396 0x1602492c46d17fa 0xb3a5fec9670dde 0x23d452d4c098bda)))))) (q (q (q (q (q (w 0x296e2e685c90b5a 0x15944e683231849 0x27362e4831f04e6 0x303e3f687af1071) (w 0x14f42e689cd17e9 0x30660e5892513ca 0x30d63f387af1029 0x30e613d81a312c9)) (q (w 0x241c5e84c3b8fd6 0xb945128c3a987b 0x2d3c17c848f0ec6 0x24942e68c190b92) (w 0x145c2414c3b8396 0x145e2e689e50b5a 0x9cc19081631876 0x30645a785c913ca))) (q (q (w 0x30660e589250b9a 0x3c28582471695 0x1ce43b18a6b00b6 0x123c1398565085e) (w 0x69c28d4a6b8e96 0x2794139874b14d6 0xae42e685c9063e 0x46429d41a78396)) (q (w 0x10c42178a2d0496 0x27940d385ad0b62 0x4660e584290b9a 0x1043398b650489) (w 0x30cc1b482c70dca 0x206c4148bfb0ffa 0x17b44b141a7896e 0x203461987d70dca)))) (q (q (q (w 0x1d8c41681a7057a 0x58c28b848f0e96 0x10a408c8b4f0642 0xbe429e8c1909fa) (w 0x27942e685c904e6 0x46621181cb124a 0x203441484b706e1 0x72e15e85a2834f)) (q (w 0x11942d1424588ba 0xc861438624858f 0x2be21b8c9cd0b89 0x2bec3eb45179616) (w 0x149c2bd451b9066 0x1c0e13d87028c4b 0x20b2492ca491051 0x23dc49341a7834e))) (q (q (w 0x1ff441487d712c6 0x69a524c80d139b 0xbe452482bd08ca 0x1674214859f0b92) (w 0x296a0d3c1190b9a 0xe8c4f283ff15fe 0x10a421b846907f2 0x167c4a28a6d0b3a)) (q (w 0x69c18f88810232 0xdc42e685c913ca 0x20320d3c5cd034e 0x1ff21b8c1a70a36) (w 0xc8641487d70642 0x14c2524cbc11005 0x188c4b0881b0196 0x28943fe8bf70f1a))))) (q (q (q (q (w 0x287c35345318cda 0x16f432d89ba8c47 0xaf416345bd8602 0x196e0d38832858f) (w 0x4641b882c71525 0x2fe441641a7834e 0x69e214865b034e 0xb1e2a981bd14b1)) (q (w 0x137a1b8c54910ad 0x137a2a9c54b0af2 0x20c20dcc54b0372 0x293c53841a7834e) (w 0x174232dc58f0e1a 0x17f44aa88570372 0xa6125802894b7 0xfda125c3410bdd))) (q (q (w 0xf141d9434188a2 0xfde1628c008767 0x30b2228c4d515c9 0x3fc08045ef8ace) (w 0x40626181b881ff 0x3820dcc08708a5 0x7c4fa40e18ad6 0x130e1b78ad288a7)) (q (w 0x2bd2093c62b024d 0x9451c462b8072 0x15562aa855693eb 0x28ca2abc0250ebd) (w 0x1d7e15380db01b2 0x149452f83d90f25 0x17427a807b04d6 0x2dd448a85c5093e)))) (q (q (q (w 0x2da2519c55f1856 0x5ac0dc4a398a72 0x38618e80e08373 0x49a229c09308a5) (w 0x16d40954127802a 0x29ae1738c388257 0x2b4e29a81a5113d 0x12ca572c36d1369)) (q (w 0x2e3c4e64af591fa 0x281627e8a04939b 0x1fac16789070e21 0x11a42d04aff85ce) (w 0x20ba5a5c2b9140a 0x2d2c57f4b4f8a7e 0x1faa4e6c5cd139a 0x29d42d28b8f14d6))) (q (q (w 0x259c3774aff8502 0x2d2e29f85290af6 0x8545c5842f1849 0x123c23a874b0e72) (w 0x177210ac49b0932 0x11d64ef8297033e 0x19cc266834d0ebd 0x1abc35b85491202)) (q (w 0x2e3c3fe8b9313fe 0xda43a887b50502 0x12022eec8291036 0x149c21785dd089a) (w 0x2d2c41782150b5a 0x2bfc5fd881b06d2 0x173424d84991052 0x2dc43f54215939a))))))) (q (q (q (q (q (q (w 0x14c458384650576 0x1cac3c685ed1036 0xc044c4851b0e4a 0x1b0210ac2151066) (w 0x120600780130022 0x69e4068215034d 0x20b210ac00f0591 0x26e449341a7834e)) (q (w 0x20c44ba81a68593 0x80413181e0834f 0x14f43ab41e1840a 0x98e2dd85b705f2) (w 0x137455d836d06a5 0x30a2298c4b71186 0x309c34745dd8632 0x137426f853106de))) (q (q (w 0xeec2924531896e 0xeee2b382210bde 0x11940e5c4fd0395 0xeec0908bbc8bdf) (w 0x5e405e800a8243 0x1ff43eb896f10b6 0xdbc1b68a050b4a 0x2784437881b17ea)) (q (w 0x1d4441788ed0a7e 0x19b431088290f6a 0x30842d6400b937e 0x4dc30f85d68777) (w 0xb944c2830511fa 0x9fc4d484850b62 0x16943fe87d7124a 0x9e413b8bfb140a)))) (q (q (q (w 0x1b1c379857d0af6 0x14fc0058bf50d0a 0x20b43a88787105e 0x9dc2be400b8b9a) (w 0x306c293800a8c3f 0x16240d385cd0776 0x10644f688ec8017 0x10c401d46c18a7e)) (q (w 0xae421782b103de 0x24ec2df87fd05f2 0x9fc183875e8f1b 0x5e402080f290b7) (w 0x32c3eb898b1187 0xabc15984650626 0x216c3fe82b90b46 0x28ec48e836d035a))) (q (q (w 0x188433689bf1246 0x1d4427e878d0e4a 0x1e362a384b70f6a 0x259242dcb5913a9) (w 0x164185828505e2 0x1a3c34986070ba2 0x28ec0d7833706a6 0x26fc268802b1246)) (q (w 0x9ec25b86d50c96 0x151c42d85350a66 0x23f40bb89ce8057 0x1c942c080611672) (w 0x14d401586850de6 0x1fac5f8827b10b6 0x151c3d183870f1a 0x1d443da87871066))))) (q (q (q (q (w 0x16240d38829105a 0x2443d2400b8016 0x2460b984b280c3 0x17620bac175095d) (w 0xc2c60f478d81ae 0x11f6043847c8f47 0x26a624d831b0b91 0x7b23adc3690eb5)) (q (w 0x17c44aa80470342 0x6861b68c04808f 0x17c620c85f90b01 0x273618182770665) (w 0x273e2d982e50825 0x182a113cb5f044d 0x21e24f6c64d15d2 0x21e602d855d1432))) (q (q (w 0xb9425589390b65 0x24e6242832d0666 0x1faa16fc47b05bd 0x11ee419882f14d2) (w 0x2c62145c28b0bb1 0xbe43d54a3b8b86 0xb7e16f8b688f57 0x16721ddcc1b0775)) (q (w 0x2bfe22d8ae989fa 0x6aa32fc0df0cbd 0x91c0d542498492 0x2e214800a848f) (w 0x2c662d983e50e75 0x136a59ccbe50fe1 0x8dc3f944db8626 0x1aea5a5c8230fbe)))) (q (q (q (w 0x1fc235dc5270b52 0x2ce44234b598f5e 0x170c54f84b29673 0x2da615c8b7096cb) (w 0x2e2e40585f30fcd 0x9125dec30b11f9 0x26143eb4bc189fa 0xe941ed841c97ef)) (q (w 0x6a40f043db874e 0x78660a82e08353 0x277a5fcc45b16e1 0x151c2f54c018cba) (w 0x9fc51f4c05836a 0x305625f850e947f 0x13c226dc2b909b5 0x13c260cc383007a))) (q (q (w 0x1d2a60dc4ef0806 0xfec2764bff97fe 0x224c60c4c1f87fe 0x13b260cc4f90706) (w 0x24ea610c4f1064e 0xae451b4935926a 0x309e29c85b2984b 0xedc2d982d70905)) (q (w 0x80a16bc55b0a6e 0x1ff21cec5a3073a 0x14f44148833126a 0x224c0e4835f09de) (w 0x10c416b842f15be 0x156e0058c2509f2 0x123c39c821b05bd 0xb7e246873b0e96)))))) (q (q (q (q (q (w 0x20ca247cbff0ab5 0x156e5fa882f0a82 0x13d438e819517c1 0x123e247855a8e3b) (w 0x2f8442e42d785ae 0x74e27781d3032a 0x123a2adc541105d 0x1fda16bc2d705be)) (q (w 0x1c0c3f942df8f5e 0x1c8c49d448f97c6 0x9fc24784b90d4e 0x10a416b485d97ce) (w 0xf401f84f085af 0x39c0bf816c926b 0x24ee217893481cf 0xeec19285970565))) (q (q (w 0xec56f803d0102 0x10c449d842f150e 0xb8408d87388077 0x1edc23b82230b66) (w 0x143460385b8807b 0x9fc2848c108777 0x11de5f3885d091e 0xeea247c48f1009)) (q (w 0x123c1ddc4b90a82 0x1c0c3fb447788ee 0x120c1d584771012 0xb84172873b091a) (w 0xbe40d681c9032a 0xb5c01d803d1806 0x9cc2b744778016 0x17408f8476891f)))) (q (q (q (w 0xec01e848f09de 0x11ea23bc2d70016 0xec01e847709f2 0xee16b82f90016) (w 0x308402e888109dd 0x10bc2188934807b 0x123e554803a88ef 0x1cec10bc21705c1)) (q (w 0x263a246c48d0e96 0x120a284c3ff07f6 0x9242d9448d891a 0xb6416a8479032e) (w 0x306c27c8509091a 0x22c044832503aa 0xb5c247800b0076 0x11fc0ea8b408077))) (q (q (w 0x2f7c04580891552 0x13ba124c03b0016 0xb8a16bc26904da 0xe0c3c24227844e) (w 0xb8c01e827309ee 0x1d0a10ec011043a 0x10c401d842f0852 0x74c5b9871c88f3)) (q (w 0x21c0b58bd50ade 0x64214847f043a 0x2c124843108f2 0x1014276403b8076) (w 0x21c11341d38802 0x1c94336896c843b 0x10761ee841c8493 0x2c01d856913c9))))) (q (q (q (q (w 0x11fe18c876c88f3 0xec23f84790429 0xc6448544798016 0x126400585cd042a) (w 0x1f5a23cc03b08f2 0x123e3f5881b046e 0x441c1856b0f09 0x17344d447038032)) (q (w 0x308223cc03b08f2 0x28da38ecc1f068a 0xe260e782b90712 0x140a2b1c5630399) (w 0xafc2d0859f08be 0x1d2e22f8ae88e87 0x2dfa3dbcbd11025 0x2ab4292485d88c6))) (q (q (w 0xda420c8bfc9103 0x26a64f984b29277 0x2ab600780130071 0xf6a56fc08f0569) (w 0x17345444ae996c6 0x2d8e0e7898a9683 0x171a073c11f01cd 0x267453f4b738b9a)) (q (w 0xd142764a7f8af6 0x2cbe5978710868b 0x7325bfc52916b9 0x1ebc3fa4bd18ad6) (w 0x2134360884897c3 0x16c25fec8251076 0x14a45fe40098012 0x23d45984bfd909a)))) (q (q (q (w 0x162a598c5ad0b62 0x5cc2fc49b39366 0x20e4506882297ff 0x2f3661b8bcc9823) (w 0x1a72608cc11108d 0x2b9234ec36912ce 0x28344074ae58982 0xf1c2564c219016)) (q (w 0x13ec0e643c78796 0x30a625c8c12839b 0x1a8e05786a30765 0x2d7a615c2070a21) (w 0x84a5afc31b023e 0x18dc3e942138632 0x30e60cf825a985b 0x7fa61dc31d03a1))) (q (q (w 0x118459e4c3f8096 0x310618d85ca967b 0x257a43bc1cf10ed 0x20b2621c7d717f6) (w 0x3116414881b11da 0x125c24d8703150d 0x311441747038932 0x2ff42c58713110a)) (q (w 0x1c0e24b87030846 0x20bc50581cd0fd5 0x162c38689010ad6 0x2a1e17289de839b) (w 0x20c438184230399 0x67c29841cd8846 0x27542f286ab0a7e 0x1e1c414882d0a52)))))))) (q (q (q (q (q (q (q (w 0x283c38689010a63 0x1c2c4358713110a 0x162c38a89f914ee 0x108c1268703905e) (w 0x7366118497039a 0xd944648bff0965 0x13e45e84bfd8832 0x12e4294894b0fd6)) (q (w 0x11e4005882f101a 0x1f920e6c423039a 0x2d5c464494b965e 0x203454587ea97a3) (w 0xe0c27d8a8b9062 0x311652a882897ff 0x1482623c423092e 0x2bb40d687fd171e))) (q (q (w 0x311a576c567011a 0x1c2c4358aed06be 0x734090880d0b16 0x178c5bd4aed8846) (w 0x2bb44184c478fce 0x96c4b34aed8846 0xa9c0dd80d901b6 0x164c385886b0a42)) (q (w 0x1d443fe8b8f050e 0x2b7461c49678f6a 0xa044ac82971586 0x17b43da875105ce) (w 0x1c5c62289051262 0x20342c5870d0e16 0x93424b88290242 0x2bb40d3882d0846)))) (q (q (q (w 0x73409084970846 0x20a44b3880c834f 0x149427b85f692cf 0x9bc135803d011a) (w 0x159c24d8499092e 0x158a135c4230016 0x17345ba449789f2 0x69c211800b04d6)) (q (w 0x108c10a41a7839a 0xe8a0e6c49b0932 0x69c0e6426b89f6 0x17d413d87b2834f) (w 0x14a428f882e839b 0x2c4c35344998a4e 0x1c3452a835f011a 0x20343fe82870b1a))) (q (q (w 0x15ac23f84231062 0x69c3b6831d04de 0xba617485fc8937 0x17de418843f0e05) (w 0x10d61b6836f0869 0x108c090824d0bed 0x159c32d41218936 0x10fc1268967045e)) (q (w 0x20c40d3882d101a 0x486090849b0846 0x1e9a126c3f513a5 0x1c2c442886b0342) (w 0x17c224dc5930e26 0x48456c465b882a 0x108c41441218846 0x1db633b89ba8e07))))) (q (q (q (q (w 0xe7a3d3c423105d 0x25241fa824d0e9e 0x2c2b589e4849b 0x4860d384230242) (w 0x20c44178bfb16fd 0x172c29e8423073f 0x1024135474f834e 0x22dc5ae834b0efa)) (q (w 0x2ab436685290d56 0x1f2444880130022 0x1452135c5690a7a 0x2f842c5870d0dce) (w 0x1ece27d851581ee 0x39c3d98c3f0a29 0x64c0ca82e505ea 0xb7413e83ab040e))) (q (q (w 0x8745af848d05c6 0x14f4090826b023e 0x1d3c21881a70b96 0x21ac4b785f881cf) (w 0x79438589e706a2 0x162c1f385290d56 0x85441787fd1036 0x1d443da87871052)) (q (w 0xc6c17c81211062 0x306a0c9c42301ce 0x6b44b941e58392 0x1c2c4358bf111d2) (w 0x20bc3fe85e50b1a 0x48417c8831042a 0x39c18d81930846 0x64e0bc87d481cf)))) (q (q (q (w 0x1c2c49884451051 0x9341af88310b1e 0x374161839f09f6 0x28d4246802d0196) (w 0x47c1718227032a 0xc5c29e856910f2 0x484073829f0cd2 0x20ba073c1a70846)) (q (w 0x163c385880d1852 0x9362a18b7e843b 0x20c407384230439 0xca42e840e78846) (w 0x82c4d88b06843b 0x9ae173828105fa 0x17da13ec1bd1481 0x39c41687fd058e))) (q (q (w 0x108c2c78713110a 0x9e4296857c858f 0x1e9c16387028653 0x14a412842c79846) (w 0x24044428a0f0a62 0x1c2c43587130e1a 0x283c58f84230b16 0x27ac29e858b0e26)) (q (w 0x39c16381a70cd2 0x39c27f8423105e 0x2e8c36540e78846 0x39e0738c22858f) (w 0x2aa210ec21d12a9 0x310410a83b9112e 0xd460d381210846 0x47c5ea84310101)))))) (q (q (q (q (q (w 0x15942ee8215085e 0x47e090842306a2 0x39a1a8c4b7136d 0x178c112411f823e) (w 0x13d45ff84ee844b 0x1c2c4358a29035a 0x1ff440682870b1e 0x6f44b3439f8846)) (q (w 0x164c385886b1452 0x1ff4143839f105a 0x47c2178423101a 0x13741b7849a873f) (w 0x20343fe882d14e6 0x14f43a887b50f0e 0x162c38988850abe 0x39c1cf811f0846))) (q (q (w 0x157c18f807a873f 0xc7c10a407b948e 0x69c09084230b96 0x1f5c461835c891b) (w 0xad406580dd08d6 0x6b426e835f085e 0xc7c5208a731866 0x14f408c8215105a)) (q (w 0x1c4c442811f091a 0x1ec2c5871511f6 0x39c0d38121073e 0x2294406407b8846) (w 0x1ee03d870286bb 0xb421cfc9630fad 0x1c3433b880d0502 0x81c52581090b16)))) (q (q (q (w 0xbe453285250b4e 0x47c1dc85cb0b8a 0x39c03d8565034e 0x119c07f42d18846) (w 0x2ec0b782ad0096 0xcbc13a81fd040a 0x30340cc82b7052e 0xd741cf828105ce)) (q (w 0x1c3448282f91516 0x20342c587170bda 0xe5421182d10232 0x47c03d85650b96) (w 0x76203dc1a701ce 0x152c13e40e7832a 0x1ee03d8c2281ff 0xe7a08ccbcf14a5))) (q (q (w 0x10a403d411f971e 0x7f629487f280f7 0x81641085f30fe1 0x1ff44928a570641) (w 0xe0c5638829101a 0x10a418f8913085e 0x172400589e51122 0x11e41af81a70b9a)) (q (w 0x85213ec42300f6 0x69c2e689130242 0x486211807b0016 0x20413e889317e9) (w 0x48429e8431085e 0x2c0d389e50abe 0x201203dc42300f6 0x19844ef41219296))))) (q (q (q (q (w 0x8562b585c4834f 0x4c00780110d99 0xb4618b85c884fb 0x8ba190c659041d) (w 0x6b4271422f8ace 0xee62a080ee86bb 0x175403c836b0881 0x119e0e0863f0c8a)) (q (w 0x213220dc41b0745 0x1252235c84910de 0x1ec25443e387c6 0xdd420d448d8946) (w 0x12321aac3550026 0x307c1df437582d2 0x13e407c898a877f 0x3e65d881cf12f2))) (q (q (w 0x167a1c4c4f90711 0xbc44aa441b89f2 0x2d1414e82850ba2 0x5d224dc9050d4e) (w 0xd9c42c41758912 0x277c404436386c6 0xbbc42f88330bce 0x32606f80c88947)) (q (w 0x235a254c93312b5 0x248c40944e38a66 0x145639d82dc89ff 0x14c61738ac512c1) (w 0x92647383070491 0x2002298c27f0a61 0x1c8441a456b860e 0x29f41fb8b8c8bef)))) (q (q (q (w 0xb6c0b18bbe87ef 0x12e45f146cb85c2 0x1c0e25c88048d9b 0x239c39289331341) (w 0xba23a7c80f0e43 0x1a743ad42e985d6 0x200c4e5880885d7 0x1d6e47a83e28d3b)) (q (w 0x25a44e68bb70669 0x19c10d87ba8f4f 0x3c210870080cf 0x17ca3d9c0110026) (w 0x18c2db8727141e 0x18e0088013001e 0x16c0468b2104f9 0x4c008800f007e))) (q (q (w 0x2cbc35a485f84fe 0x23442f827d10f2 0x4c007803f00b6 0x18c37546b58022) (w 0x306435c40638d6a 0x4c1c387b300c6 0x1892031c011001e 0x17344f285ad0a7a)) (q (w 0x283c36384ad090a 0x6c4a886b31266 0x26c20c87b3091a 0x2824375462580c6) (w 0x6c031809b0c4a 0x2fc1d440638f66 0xaec4aa81a30936 0x1b4c15985d10efa))))))) (q (q (q (q (q (q (w 0x2d1456986a70156 0x137c44486ff1576 0x24cc5078443096e 0x1c9439187270daa) (w 0x157402d85b70986 0x4c33f8261005e 0x6c0d08011001e 0x16dc39289bf0f66)) (q (w 0x13dc49a401b8dd6 0xbc00d809a805f 0x4400980630902 0xbc04d8547001e) (w 0x4400780130dd6 0x288a00dc0630902 0xe431583a10a6e 0x10e44a1402f807e))) (q (q (w 0x15b417c802f176a 0x12342e689e50b92 0x1df426a801b0f66 0x3c031848109fa) (w 0x1c0200dc0130022 0x3c031848108be 0x6c017c0110026 0xbe01783da8037)) (q (w 0x3c01f80390036 0x18c24080110026 0x26c27b802e8037 0xe403184810036) (w 0x44009800f007e 0xbe3de84428037 0x2f459f80ad0cc9 0xe61408111019a)))) (q (q (q (w 0xbfc068876d0c1d 0x1f22031c10f02e2 0x9f2056c01b0b16 0xfc02d808d0972) (w 0xfe0088013001e 0x1bfa05fc7390b65 0x16c47385bb0bb6 0x4c008800f0aba)) (q (w 0x16e056870b1176 0x1a9c01f84b70135 0x3c2c5870d003a 0x6c3e480130022) (w 0x208a007c05b0dd6 0xd1c27840118a52 0x22ec5d54013918a 0x7636286c30d1a))) (q (q (w 0xfe3ee82311041 0x172202dc08b0649 0x26e1ca85c7080a 0x3a056c7110fdd) (w 0xae44024171863e 0x16dc40442618fe6 0x16dc12f85ba84fb 0x127c24e800e8753)) (q (w 0x27604e85248873 0xc7418f8877001d 0x12065818724863f 0x126e2dd88ab0885) (w 0x2040428083001d 0x20e2f288408103 0x216218842f0101 0x130e2778c1b0add))))) (q (q (q (q (w 0x2322aec6f50afd 0x3a04ec55f013a 0x15043ef457f97da 0x130435345db8fc6) (w 0x183e11182e08983 0x33c312c2f10bf1 0x25b40af8415130a 0x1b3c3368a0f0bda)) (q (w 0x206c55986c70d92 0x10563a887b50f0e 0x2bfc315c9af1051 0x20a220ac485082a) (w 0x16945c0881b1152 0x105613f84150fae 0x2fec52885e90af5 0x289a332cb4f140a))) (q (q (w 0x1f5a1f9c36707e6 0x206c2d28aff0c56 0x10541d7841107e6 0x20ac24286650ffa) (w 0x1ff21f9cb4f105e 0x281457f87d70c56 0x17e220ac4850b4a 0x57c15183670bae)) (q (w 0x26fc50784df09ba 0x1b1c36483c30c42 0x1bdc3eb8ab3092a 0x15b4246826d1702) (w 0x17242e38405186e 0x121418383051066 0x206c3a887b50f0e 0xfcc17c8b4f082a)))) (q (q (q (w 0x57e23c882d149e 0x12140af86650ff9 0x112c158415f905a 0xc5c2dd88328547) (w 0x254441482a305f2 0x1b1c36189331176 0xa8e15c85a1095a 0x17242e385670871)) (q (w 0x239c419844f0bba 0x121455986c31176 0x2a644144305882a 0x1ff418283f39036) (w 0x1214416815f0546 0x57e20a8bfb1036 0x1724485849f001d 0x20cc48a85dd0547))) (q (q (w 0x2acc36188bb11ce 0xae415e87fd08d2 0x57c27c841b0b3a 0xa8a0afc485082a) (w 0xc6400742a3922a 0x245415183058636 0x1abc5c1875e8547 0x12c0d444158cd6)) (q (w 0x1bb451c871909fa 0x11bc4cd83ab1036 0x1c8c394868d13f2 0x1ff4419882f11ce) (w 0x17342d384851056 0x6a615e847902be 0xfcc225c3891059 0x3e615e80f8892b)))))) (q (q (q (q (q (w 0x12140d485ef0929 0x266c487897c8353 0x3e41f9882c892b 0x3e624284db0bde) (w 0x32c082847d1315 0x13f40258465035a 0x9fc1f989c30492 0xaf43fe8833105a)) (q (w 0xb6c0b1832487e7 0x12141f9432585c2 0x3e607c815f0b9a 0x1c6441984951035) (w 0x173424281a901f2 0x12ba07cc2bd02be 0x20ac3eb8179003a 0x173424280f91066))) (q (q (w 0x7623c815f0b56 0x17b44c286250665 0x239c124872b019e 0x10445b487fd060e) (w 0x2acc4fd845b082e 0x5e43a887b50f0e 0x151c22540f98fae 0x22ec47385b70ffa)) (q (w 0x7424280f90d86 0x3e60af85cd1066 0x1c9c5078abb0be1 0x24442db817302ee) (w 0x20b425b85470dc2 0x117440d8bfb1762 0x20cc07c82bd1782 0x12143c387b50ea2)))) (q (q (q (w 0x7600e815f0b9a 0x2d0c4b784a315e9 0x241433985ed0d8e 0x1abc35b89330912) (w 0x1da442289a1135e 0x20f4069827f0f3a 0xaf43f1842302f2 0x20cc2f388090842)) (q (w 0x13f4419845f0b46 0x57e1898bc281f3 0x6a6216842b0101 0xef21f9ca3f11cd) (w 0x112e28f852507b2 0x11f628f83ff0a45 0x12561438b610a41 0x128e2ea834f0bf9))) (q (q (w 0x15ea02dc08900b5 0x15ba1f4c54907d2 0x544c688750806 0x177600c88c48b4b) (w 0x18962008169001d 0x912315cb6d13f9 0x26e44d0466589f2 0x1ad6202848c8cff)) (q (w 0x17342e485c7186e 0x1bae065802e8d73 0x1bfe2d68a9b0b5d 0x3a380c16b0919) (w 0x1136227844d1442 0x16ba024c0491311 0x266a1f1c5b107c6 0x5e4315475f9422))))) (q (q (q (q (w 0x1db614088188c57 0x1df62e3816b0b89 0x20223d9c3011021 0x1f723dec7e50f2e) (w 0xfb441647c987da 0x1fe21f6c80d0fd6 0xbec24a47bd8f7a 0x16bc51686fe90bf)) (q (w 0x21de140863490eb 0xe3a43cc639096e 0x132c2f8888986ca 0x171c29e857b1576) (w 0x286c176896305f2 0x198434f8a0f0bda 0xfc36386c90d9e 0x1efc3ae83870832))) (q (q (w 0x18c3ee82e70f22 0x1efe211883f0fba 0x26c06a8401131d 0x157c345816b091a) (w 0xebc30240d596ea 0x47c4838a1a875f 0xa8a08fc80d05ce 0x173407c46058b9a)) (q (w 0x1d6c43a489195fe 0x10a421088a59662 0xa8e2e68a330546 0xc8e1918381131d) (w 0xe062b28567001d 0x127c24e8341175d 0x159e216842b10e6 0x16843c481f9057d)))) (q (q (q (w 0x3c2e685c70b3a 0x159c0d48449093e 0x1274439444990e6 0x12dc11444498892) (w 0x28943eb880d12c6 0xa8c416844905f2 0x29442bd42298842 0x9fc24fc6fd0dde)) (q (w 0x10845fd87fd149e 0x113c24e85c50a7a 0x11242e6822914c2 0x2cc2114c2a30352) (w 0x2c1c3e7444f8eb6 0x1134452449d92c6 0x11242e68229062e 0x7ba114c4290842))) (q (q (w 0x239c3fe82b9132e 0x5e425986c31176 0x20cc24787d717f6 0x8a611484210352) (w 0x112613f830712c9 0x108421682bb0191 0x197c02840c988ba 0x8a40d482bb0192)) (q (w 0x232436584988193 0x11ec50782e50446 0xc1c39389651526 0x239c13f81a304f6) (w 0x20cc40d87eb0ffa 0x11ee13781de885b 0x10840d485cd0859 0x2d4092442d8192))))))))) (q (q (q (q (q (q (q (q (w 0x9b45a682e305ea 0x101461b856d0f8a 0x2d618b82d10b8e 0x9ec2948bd11415) (w 0x12cc4f989a08933 0x85418d800e8acf 0x1e6a10ac5c91226 0x15b641c87df0cfe)) (q (w 0x1c7232fc2bd0835 0xffc2b7887d010e 0x19fc1a283be8cff 0x1ec01d8b3a868b) (w 0xf641a284f90846 0xefe211800b00f6 0x2c01d84f91675 0xd121ecc07b0846))) (q (q (w 0xefc2d983d9145a 0x108c005807b0076 0x21c2528122868b 0x15bc3c7412380f6) (w 0x48c23b81e50392 0x13e403d803b0852 0xd1459d84230016 0x48e03d84230076)) (q (w 0x2045f98a171675 0x120c214842f094a 0x48c47a85b3027a 0x2c1a2807b0076) (w 0xae45d841238846 0x48e2188122868b 0x1ec01d85ef1675 0x12440643bf8846)))) (q (q (q (w 0x1ec01d883317f6 0x48c1df84850846 0x1ec211851a8247 0x108c01d880d0246) (w 0xaf45d8403b80f6 0x5dc259412388c6 0x164579889a877f 0xf6634786930ca6)) (q (w 0x10a61be898d0351 0x6a2217c16b0079 0x10c615d80df127e 0x225a23bc45d13c5) (w 0xc642bf848d07fa 0x2dd434580d50efa 0x68c4c044838abe 0x146e25c84a584fe))) (q (q (w 0x9fc0d186fd1801 0x574061817a8adf 0x40e15881050206 0x1d8a0aec0c30879) (w 0x16b20bdc5b10926 0x5ec17987310ea6 0x194e23185a28aff 0x12ba240c4810b75)) (q (w 0xdca099c1330272 0x1c1c04e467f8d2a 0x3c2b08098813b 0x51407e45638ac6) (w 0x254406987d481fb 0x5165248b970886 0x1a563f78c05107d 0x1c1e2db898915a1))))) (q (q (q (q (w 0x22c043848d045d 0x1c764f78976845f 0x1d6e3e78b070fa5 0x492072c01501c9) (w 0x5c0924015802a 0x2860508080802f 0x20205bc0b70101 0x109c04040b18162)) (q (w 0x2e605c8080824b 0x492040c11d0101 0x157c28e411d884a 0x109e14f86cc824b) (w 0x2f3204ec55f0139 0x12dc36d46cd82ca 0xfa625b83e88db7 0x204a0a2c43f0289))) (q (q (w 0x1ec05a41198232 0x10fe2708a5a816b 0x1312270c1d50239 0x144428985450a86) (w 0x181c271897e898b 0x9ec4b48ba3058e 0x25a45d18870858f 0x15d629a85330aea)) (q (w 0x133c266819f0945 0x19140e044a3913a 0xbbc0d28b508c8b 0x14d45de47638a6a) (w 0x299c2c0817511de 0x283c4fc85ed0366 0x1c9c394872b137e 0x1d243bf85b70e4a)))) (q (q (q (w 0x1e3e2a387e704f6 0x262a3cdc4b70949 0x13f41d28ae90116 0x204c610804b08ca) (w 0x108440643a5857a 0x24741af81ad074a 0x1c944df854709fe 0xe9640988190e0e)) (q (w 0xe942e68ae31019 0x14fc61a44ff857a 0x6cc47e47c5902a 0xe942be87e70a6a) (w 0x5cc20887d30bf2 0x12bc256817902ee 0x2aec3a487ad0efe 0x21ce40988190a8e))) (q (q (w 0x17fc22181a10f19 0x14d42c0880f11fa 0x9ec0d981af0842 0x1dfc1d287e714ce) (w 0x24cc40687490f5a 0x27e443984891576 0x26fc3938a0f0e52 0x20642a385b70e4a)) (q (w 0x179c3fc41af9026 0x10844078c211342 0x20340d787d30f1e 0x16dc39289bf1266) (w 0x6be40c88130a8e 0xe96210874f0fa5 0x6bc3c6c4231021 0x3ac15f41af901a)))))) (q (q (q (q (q (w 0x110a3c7c45f0b42 0x24cc0f6829d01da 0x30b4342864b0cc2 0x178c407817b05ca) (w 0x6bc3e2878f089a 0x3ac406827b1026 0x1e3e0d785cd0fce 0x2a1a439c5cd035d)) (q (w 0x894324817b120a 0x2a243e287f90bc6 0x20343c787d310e6 0xbac3e942259026) (w 0x16745588463101e 0x89440585030b9a 0x1f9c0d7880d1026 0x1e3e4d68950844b))) (q (q (w 0x17142e3809b0e01 0x1acc4428c210a7a 0x203c5968369088a 0x202c3fc84ff1026) (w 0x20340d782250e96 0x6bc2e6880d0842 0xbe4496817a888b 0x20542f685c709ff)) (q (w 0x28040f986b70a7a 0x1f4c22b880f12a2 0xae425b885d0b42 0x11142e685e71016) (w 0x204c40681af044a 0x7ce4f98950835f 0x160c2a7860709c5 0x89620c85f90be2)))) (q (q (q (w 0x1f4c0bc88d91731 0x111620c81af0246 0xe1c5c588d90ddd 0x111a222c4450a9a) (w 0x32c0f68a310716 0x41c08285e30176 0x10c440784b302de 0x1f9c02887710576)) (q (w 0x20340d7812308c6 0x257c3e94105870e 0x27e404885f9020a 0x192c33089331176) (w 0x1bcc37786f90daa 0x10643a487ad0efe 0x18da082c80d088a 0x17b407a88e30526))) (q (q (w 0x9ec0bc86270ca2 0x24411240438086 0x1dfc3f380430d9e 0x10e20c87490f5a) (w 0x2d8c4be84971029 0x1fe436182b91176 0x108440787210966 0x13c0bc804309f2)) (q (w 0x10641c381af0fa6 0x10e082880d088a 0xc2c0b982e50661 0x1b3c2f682250b66) (w 0x12143a487ad0efe 0x25fc293827b088a 0x48c08284190fce 0x10e0d7880d0086))))) (q (q (q (q (w 0x1d243d6877f0449 0x111408280430122 0x203a021c80d0832 0x2e444b781ad1146) (w 0x6bc4b486850cda 0x215c0d889c281eb 0x238419682ef0bfa 0x9ec3a487ad0efe)) (q (w 0x6bc40681230fce 0x15345098ba4820b 0x3d408281078822 0x28943fc83f704f6) (w 0x16d409182bb0fce 0x3d60d7880d0e36 0x18dc47782ef0f45 0x1bec4fc85ed0966))) (q (q (w 0x41613d81790df2 0x24cc27787250d41 0xd7c08e844103aa 0x203c22f84f7074e) (w 0x1cda149c1af0842 0x1604363853d1266 0x41414984090966 0x108440787210ff2)) (q (w 0x1dfc0f1827b009a 0x5e40d784f70e92 0x1d3c3fc41058fa6 0x4143f385e70842) (w 0x10c40580f50fa6 0x3545984043901a 0x20342e684850842 0x12243c640f5835e)))) (q (q (q (w 0x48c1d24293901a 0x1e32198c819035e 0x20641498043090e 0x392021c80d01ea) (w 0x108440740e582ce 0x3d63e98043135e 0x283c2f681b1058d 0x239c393872b1386)) (q (w 0x1dfc2f1844905de 0x9ec51287490f5a 0xc1c0d781230fce 0x202c22282938ff2) (w 0x205451984828717 0xe2c40c85cd0932 0x202c0d781230fce 0x9ec08382928717))) (q (q (w 0x1f9c2e6881907ee 0x6bc1c58a7b0246 0x149c59484f4820f 0x2e2c46481ad0a7a) (w 0x1b243258a0f188e 0x106409584ad0d8e 0x6bc13d85cd1032 0x1c6c40587e70086)) (q (w 0x41c15d8a890862 0x412083c1af0246 0x1734616881905e2 0x9ec471880b14f6) (w 0x194408387d3035e 0x16dc40c41058bda 0x29ec27785cd0a7a 0x6bc4fe880b09ee))))))) (q (q (q (q (q (q (w 0x1cac08387d30086 0x6ba082c1050d9e 0x178c3f3810509c2 0x41407a87f8820b) (w 0xe243fc40f5820e 0x6bc20d85cd0662 0x26bc3fc82b901ea 0x1f4c0218421101e)) (q (w 0x10e40680f5020e 0x1c6207aca3301a9 0x156439a41058576 0x138c0d284d2820f) (w 0x58400b412b92aa 0x58400a41af978e 0x214c0d441af835e 0xcc654680428527))) (q (q (w 0x300c0078a031469 0x47437682230a12 0x13e448d406580ca 0xe961238a848717) (w 0x2012139c27316b5 0x1b543198bdb04fe 0xdc62a583708837 0x17142e383190871)) (q (w 0x121c20584ac8633 0xad42b481708817 0x13ec48d443189ea 0x272c4e0891c888b) (w 0x156627d894689a7 0x1716410853f1045 0x212a2e3c1310215 0x12643fb445188a2)))) (q (q (q (w 0x114427b882709f2 0xec45245e3909e 0x2c4424e46278b9a 0x2d2c59787cf13fa) (w 0x1a8659787e8893b 0x2cc42428b4b093a 0x2dcc18b804305f2 0x2cbc3f8449d8b9a)) (q (w 0xb9c4b246fb8a7e 0x1bec53587f28e03 0xbe424e84f70502 0x14f45b983170086) (w 0x20e42e1878e893b 0x1efc41b46fb8a7e 0x30c421c85c50df6 0xc5c02189e50b9a))) (q (q (w 0x2cc4242853d16e6 0x2dcc18b85cd0c4e 0x3440ab46fb8a7a 0x281427c86fa82af) (w 0x20b224ec5cd093a 0x12643f546fb969e 0x1cde37d84f9105e 0x13e439b86a11045)) (q (w 0x127453a8a890df6 0x17345b983170086 0x1fb224ec53d0bc6 0x1a8640e88390932) (w 0x133c30580d91739 0x1b441a68ba70886 0x18d437e8b490c72 0x1d043d2877704fe))))) (q (q (q (q (w 0x151429484b917b2 0x1b1c58085ac869b 0x1734252841b0a4e 0x19ba20dc49d0bc6) (w 0x2c4c0d682a516fa 0x1fcc0d1827f0836 0x1a8420082f9069a 0x13e427b848d07ce)) (q (w 0x2dcc2e6877d13ca 0x1f921a6c5e30a7a 0x13e41a688050932 0x146c3fd434d893a) (w 0x4641187e90022 0x42164c2c91341 0x13dc27c849d069a 0xc642108626869b))) (q (q (w 0x178c1a6841b8b9a 0x14fc5b2434d8a7a 0x106c2f1451b807e 0x15d43cd441b8a7a) (w 0x254441184fd0fe6 0x19c433686390d0a 0x1d843ca854b07ce 0x14fc40288390f86)) (q (w 0x279420d848d05f2 0x2dcc24e85cd0efa 0x1bea2bac53d0bc6 0x15d443d87f310ba) (w 0x14fc402827f0ada 0xd3424e8b7305f2 0x178c29e85cd0836 0x200c13f86228adb)))) (q (q (q (w 0x15d61a6849d0ada 0x211c42e8b210fe1 0x19ac49387dd0df6 0x20dc401827f0aea) (w 0x12741a6841b0ada 0x178c2e68b7305f2 0x106e2ad834d8a7a 0xb1a24ec5411081)) (q (w 0x112450785ed05de 0x20145f187270e56 0x1f0c3b0879517d6 0x126a163c1a304f6) (w 0x40c15780cb05f2 0x20e416382bb09c2 0x1445a584630842 0x13e43f9841b09ee))) (q (q (w 0xd342a6854f16ee 0x1fca1a6c34d0a82 0x194c09182bb058e 0x156c2a6854f0a82) (w 0x20e2163cb77069a 0x106e40287210842 0x2d1c0f480271169 0x9e0d1864b1266)) (q (w 0x12cc0ba82a1176d 0x1a1436387250c6e 0x9ec2108839004e 0x15342a784d50fe6) (w 0x12743e187610f2a 0x176c20d829f0b86 0x156c5bb85b5058e 0x106c1c585410076)))))) (q (q (q (q (q (w 0x14f42ad82c70bb6 0x9e2a08b770b6a 0x20b44fc845f0a35 0x2dcc17c8a530d12) (w 0x14f41a685cd0b3a 0x20da0f4c02708a2 0x2d418c88030592 0x2dcc17c85cd03d2)) (q (w 0x1f7401384510a7a 0x7a423186fa83d3 0x11441a685cd0b3a 0x118c5a741e9804e) (w 0x11441a685cd0b3a 0x982163c1e9004e 0x171454f82eb0ace 0x1f7c1a685cd0b3e))) (q (q (w 0x7a429f82c70b86 0x1bea130c02708a2 0x17342ce826108be 0x20e40138451069a) (w 0x20ba130c1e90a7e 0x7a429f82611562 0x9c1a684510b9a 0x986210883283d3)) (q (w 0x115c31342c7804e 0x7a416389e30c0a 0x10044f242c7869a 0xbae01388328593) (w 0x202418cc5671079 0x1f8c0bc838b0837 0x10640f4853d0246 0xbac0138827058e)))) (q (q (q (w 0x1fdc24c884e85d7 0x9c41382eb0893 0x127615d865285d7 0x3c155840109e5) (w 0x173418e816b0b3e 0x1f6a200c9e516e6 0x1f62279ca1d0462 0x123228dc81d0462)) (q (w 0x27945b9816b03a6 0x7a416382eb02d7 0x2dca175c53d069a 0x1fda2adc9e5085e) (w 0x213c40480f917b2 0xb1c0b582eb004e 0x5ae29e834d03d2 0x6b417282f900fd))) (q (q (w 0x17b45bd863711de 0x2cbc36c80430ca2 0x213c1638a0b0346 0x1fdc08287e304f6) (w 0x9c0f482eb01f2 0x14f40b5840102d6 0x11fa013c1e9069a 0x1fe0458087091a)) (q (w 0x30920b5c2bf0e35 0x99c5b141e9863e 0xae4133c38b128e 0x10640bc85671012) (w 0x209c027883d0fc6 0xb7c07c84210246 0x1122163c84f004e 0xb1c27b882709f2))))) (q (q (q (q (w 0x3440668858858f 0xb1e163883285d7 0x10844138a011079 0x213c25f82df01f2) (w 0x20cc163884b004e 0xc54189800e858f 0x9bc27742df85b6 0x9be16d86cb064a)) (q (w 0xef218fc7890ae1 0xc9628f852307fe 0x209a1a6c1630029 0x5021c5c7e3046e) (w 0x263c1c18509112e 0x40c15780dd133e 0x98408e842509c2 0xb1c02884630576))) (q (q (w 0x506419849d0a06 0x1d4c3af853d00cd 0x69c3794401890a 0x14f436585f305ca) (w 0x5743dd41a79012 0x47411181a71102 0x68c54680430802 0x20cc3fb8463104e)) (q (w 0x1fdc1c582c70282 0x57653d88328283 0x65c1fa84eb0f81 0x91c376851f06b2) (w 0x88c13785a90e76 0x57427b8a8d0086 0x20cc08e8141058e 0x19439882de82bb)))) (q (q (q (w 0x2b3c38841a78446 0x69c021838b85ce 0x4140ea87e31836 0x13dc3fb811d02ba) (w 0x57641982c70282 0x14e40d58c170239 0x2ec21e41a78b66 0xb9439d829d06b2)) (q (w 0x268a0d3c45f034e 0x1d4c2d584018436 0x20242bf81a70926 0x1c440d681b50086) (w 0x68c328866716f6 0x20cc0a082c70846 0x5063fb815d1096 0x124c3a982f30801))) (q (q (w 0x1cfc23e831e834f 0x91c17a811d0446 0x4720d3c1a70b66 0x20244e3853d00fa) (w 0x149c5468043034e 0x50436c86e513aa 0x12dc3fb82c70846 0x506419815d1096)) (q (w 0x20420aec0190649 0xac218fc7ef0f2e 0x17fa0ebc1d71796 0x2e1402341cd839a) (w 0x68c0e689f70466 0x8ce51e85ac808f 0x3bc2898545041d 0x17fc32c85d90672)))))))) (q (q (q (q (q (q (q (w 0x2112107c4b90c06 0xa1410784890846 0x1c2c37388330dfa 0x1aac0d2819f0e1a) (w 0x12e41e189830b1a 0x16c442785270e76 0x1e7424282330b5a 0xb1442887cb0ed2)) (q (w 0x143c1f780788803 0xc44103867d098a 0x9dc084815305c6 0xcbc19a860d05f2) (w 0x12e429482c502ee 0x177c190851280f3 0xf341a783c50a8a 0xa441478079041e))) (q (q (w 0x14a4162827f050a 0x2ea40cf81a50972 0x1c5c3738a0f0bda 0x260c38687130e2a) (w 0x1da43ce858d0d56 0x214425c85290f96 0x20ca03cc5cf0802 0x173c03c884f0afe)) (q (w 0x2c3c553886c80f3 0x56c4228af715ba 0x1da43ce88270846 0x27e438589310f96) (w 0x69417382970e2a 0x1c344828959033e 0x21443b688330b1a 0x4aa0a9c0791032)))) (q (q (q (w 0x2e14264846f090e 0x2aac56e86fd01d2 0x108c0ad88450882 0x24c43e587690f3a) (w 0x256414b8153070e 0x2404482868d13f2 0x1634386870b0e2a 0x21443b682e71066)) (q (w 0x93203cc0791032 0xa3437e40e98822 0x2a8c1a9412b897a 0x1044256415386e6) (w 0xa3615b808e841f 0x10ba148c45f16e1 0x83428941d383a6 0xc861a5843c8623))) (q (q (w 0x24a21a7c93112b5 0x5e41f7c95113e6 0x250422f88271096 0x100641984630fc6) (w 0x25c433889f91251 0x262c40481ad01a6 0x13e4027894116c6 0x209c23187e302f2)) (q (w 0xb1c24b883308be 0x106a163c4010282 0x50420c82c70572 0x5e422f882708ae) (w 0xb1e41984630fc6 0x1acc2a5854913d9 0x25444ff817302f2 0x10643ce87cb07de))))) (q (q (q (q (w 0x3e4413883d06d2 0x212c0a081e3096e 0x106418c426184c2 0x20240bc80f9104e) (w 0x48c1a287e30842 0x504163883304c2 0x13d44cf82b281f3 0x193c4fc8a768283)) (q (w 0x2fa2030c1e300c2 0x9862a38095012e 0xb1e049809706ad 0xa36157828d0569) (w 0x1ea455885670f71 0x167c3d082b90f6a 0x25c3e585cd0cbe 0xb1c3e384f90126))) (q (q (w 0x1ed204bc0610f4a 0x2cac3dc83198842 0x9fc19986850cda 0xae43d087a9060e) (w 0x1f1c04a8093057a 0x25c03087a5058e 0x1c8413387a88127 0x1c6c3d087b9009e)) (q (w 0x1f1c27c81230842 0x25c03087a5058e 0x42a049c0930f6a 0x14c02b809304c2) (w 0x1bc038805500e6 0x1ec40f98a76812b 0x2543e585cd0e96 0xb1c3e380610f4a)))) (q (q (q (w 0x14c02b80930216 0x1bc038805500e6 0x14e3da83190f72 0x14c00f803110e1) (w 0x13b4164855a803f 0x15e27c80558abe 0x2c72030c2890515 0x111a037c591134e)) (q (w 0xdc48f86e30c72 0x1e1a038c0350066 0x1c43c580738842 0xcc01b86d680e3) (w 0xde039878b070e 0xcc24e895d0ee5 0xdc3c184f70062 0x1e1c30e80710f22))) (q (q (w 0x19c431c8b1c8063 0xc43bd827f0552 0x1cc3c580350066 0x1cc58e878a8063) (w 0xa4a018c0311262 0x1bc0ad403386fa 0xc63c380310f32 0xd60d881bd0fe1)) (q (w 0x112a01bc4fb0ac5 0x140a037c52507fa 0x1c62cf85a108b6 0x1ce15980e5055d) (w 0x24e37683d702b9 0x6841428abb10d9 0x18cc5a38a0f15a6 0x1c9439386d5137e)))))) (q (q (q (q (q (w 0xc425b85471396 0x253204ac74500a6 0x94a04bc03100a6 0x14c4aa40e580a6) (w 0x7ce02985fc8363 0x162129c0530bfd 0x14c2f0405980a6 0xc4029860084c3)) (q (w 0x14c018860684cf 0xc4029860a8513 0xc402988568517 0xaa601885d08527) (w 0x2a72163c0310bb1 0x1752164c0530062 0xc42ef43198062 0xfbe01888fc86af))) (q (q (w 0x100602980310aa9 0x2d5212dc05304b5 0x4ba20dc0530062 0x155a097c03100a6) (w 0x2e12217c0530062 0x14c4ec44478062 0x14c5bc44498062 0xc402985f888af)) (q (w 0x14c018802a892f 0x10fe029843e8057 0x17c223ac03108e9 0x196a25fc03100a6) (w 0x2ff2262c03100a6 0x872270c0530062 0x10d210ec03100a6 0x14c233443580a6)))) (q (q (q (w 0xc43d344678062 0x14c01881c28a13 0xc402983628387 0x14c018819a86c7) (w 0x105602984148337 0xba2271c05309c5 0xc425142e980a6 0x14c11244a380a6)) (q (w 0xc41d742258062 0x14c1ec43af80a6 0xc4029837087b3 0xc402982ea86e3) (w 0x73602981cc85d7 0x11e0298031008d 0x1b7a018c03100c1 0x6c2029c7250b0a))) (q (q (w 0xaa40d840618512 0x1556243846e8a27 0x2f5c39289750c65 0x118c3ee455781f2) (w 0x158e12d89208ab7 0x152c30f4567937a 0xac40d687aa8adb 0x150442645758566)) (q (w 0x35c1544541804e 0x5cc24b40d78512 0x5c618e81708b23 0xc7608e81c90bb9) (w 0x47421081d50025 0xba617482928027 0x10c1808af90eb5 0x15762ae84b28b8b))))) (q (q (q (q (w 0x12340078b150b91 0x175624b89388ba3 0x9bc11182410a75 0x1f9411b87fa8483) (w 0x17a44bb42378fa2 0x2b7c48b45d98832 0x1c744b545db862e 0x177e17f83ae8bbb)) (q (w 0x13160bb81730989 0x17342e884370ef9 0x14a460845e18d72 0x25dc37a82308bc7) (w 0x3c622f80f1103a 0x14f42a38b7301f1 0x82c10483ae8bd3 0x2bcc58481748417))) (q (q (w 0x22c043848c8be3 0x8fc2128324891b 0x51c51682f70dfe 0x25420a3c5ad0b5e) (w 0x2b3c056423f9352 0x2dd2056c2e70fde 0x16e20e9c68b03a6 0x15ac0da869500a6)) (q (w 0x20fc2a387ef1002 0x6d607f825a80a7 0x2dc217bc7211001 0xc962c4881f143a) (w 0xc945048389107d 0x20ac39088010572 0xc94504883e8bf3 0x17e43ed82bd0246)))) (q (q (q (w 0x10842e6883501f2 0x14a40c145f99056 0xbe45ba84671082 0x2d0c4b8883f017a) (w 0x12a4617892712de 0x1b54310866d1266 0x27f413f80f90d8e 0xae440085f70e42)) (q (w 0x1d64558859f106a 0x207c42e87db03c6 0x12a641585f90e96 0x14f401384ff16e5) (w 0x17b436389bf141a 0x282407c89fd0d9e 0x13e441f8421106a 0x1f6c3a5881f0952))) (q (q (w 0x12a641585f910ba 0x282440f85e705ed 0x13fe2e680f885ef 0x167e210883505ee) (w 0x20d4400872109fd 0x167c41f83890842 0x2d0c56d801e89ff 0x11642eb80f312de)) (q (w 0x188433689f90582 0x25dc37986f90daa 0x9fc0bc80270a52 0x3e402b88410972) (w 0x200441a85f70e42 0x12a427c83891562 0x13fc3a5881f01d6 0x20041a78b9881e7))))))) (q (q (q (w 0x108441a81790832 0x1d2c40f80f3107e 0x27e4279434f89fe 0xc5c02189630d12) (w 0x13ce075858905f2 0x13cc4eb869b0c11 0x168441a82f701f2 0x12141a782b9119e)) (q (w 0x13fc3a5881f0952 0x3ce079883f096e 0x1f6c17bc5cd10b9 0x108441a434f81e6) (w 0xc941a780f91412 0x1f6c091883f057a 0x2ada079c82b01e6 0xfba192c97f16ae))) (q (q (w 0x90418f434f85e2 0x30c1ad811d09ee 0x118c2d980bf0a6e 0x23bc19687db05ca) (w 0x29a4420827b1056 0x2c2c07987ef01f2 0x3e414f8053060e 0x19c021405381e6)) (w 0x22ec2dc853d061a 0x5fc3070d02 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18791727109),(3,30830375736082308503060484),(4,1153042465181704379),(5,136904634491092),(6,20669816852),(7,13825851550),(8,1053952276182663240),(9,1044962121438789815),(10,981874339568910491),(11,981891931754954907),(13,136903023509662),(14,1121517817478733993),(15,23576857594774246886965257),(18,23891640325),(19,16712024175),(20,15906611389),(21,1042383900273484087878278742020),(22,1148520721666203814),(23,69826371051542),(24,1787965339641208836),(25,1044962121573015721),(26,1035920276963319847),(27,1058472919515340958),(28,3357699267572028088339),(29,16712024283),(30,1044962120968954014),(31,1585393526094626918),(33,16711630906),(34,145138219417609),(35,59156649593860086125483207650728624132),(36,69825163034683),(38,11275534473),(39,13423018121),(40,13423149193),(41,9372067506712576999479),(42,1148554809949618407),(43,1148554809949610153),(44,1842014031989407748),(45,139651869827254),(46,113262516822174),(47,9150409311109021220904),(48,23576857594774246886965252),(49,409875398806200345),(50,8707921675711229157559),(51,130857655820461),(54,13691617436),(55,8781708647608356454570),(56,9445854488504772788392),(57,7896035226495579611288),(60,17047683198),(61,2089179),(62,1071986469458370723),(63,1148544912935313583),(64,873801142920011931),(65,1053962167693033508),(66,1794210),(70,1148547113099509926),(71,117658147291287),(72,23622975519),(73,71335294322393141763981475),(74,6715186856613640585244),(75,104576031414278394913054724),(76,8781695141206379839646),(77,1153061706232447158),(78,9408897950511454011578),(79,117108458586261),(80,13020446739),(86,981877083783782425),(87,178125917454405),(88,106663500800149),(89,14228324501),(90,9445881512302566924471),(91,13020446871),(92,13020446875),(95,11843931220832974528567),(96,1243008891927830546),(98,170428262178838),(99,70126184012817579273388168),(100,136903627702455),(106,9445881512852390068410),(107,963143647578591810421214339076),(112,9408879931715770310831),(113,9408915964910835785879),(114,255039224581425708654999519236),(115,819750801170038951),(116,8121049167),(119,199018987479114),(120,75263639121826081699364950),(121,136903828775002),(122,1153061708111863994),(123,9150639002939575582780),(124,17047691390),(126,66799940656189649328455816),(127,196819494035503),(128,196819493969955),(129,65289853400928322722119816),(130,1121523314298642585),(131,13208440770560141156425),(133,569483248557709473859642834972),(140,11806952137355204690022),(142,1745058),(143,954865387798986788),(144,1053942379637596214),(145,1121523315103834265),(146,1148547663124029642),(147,981896879892824219),(149,27716444195),(151,856682013125904759553542963218),(153,23622819869),(157,126033911165968225795260436),(160,71032915189935411398230174),(162,12618608884295006355543),(163,1153051262751293626),(169,30830486434561701509111874),(170,188022327336991),(171,130869577672550628622327833),(172,1441321209710395437),(173,14295179350),(174,8707921668563799457955),(175,1058448729051619482),(181,75264155626149953702002840),(184,140201558532279),(186,193520153632793),(189,140753260683452),(190,10805821592),(191,10805805208),(193,195720317820963),(197,7969822189045649948808),(198,169328817528867),(200,8560118009301235474568),(201,109961363914785),(205,22972025727563611546730500),(206,188022327386179),(208,1612349146651091011),(211,5152316418058945373707553926996136),(212,1761442),(213,11544101029),(215,119857237680279),(216,1747438439814627332),(217,1612358492499599401),(218,7261357680052147062103069702635524),(219,169328146489385),(220,1053964920901877919),(223,10846928735012546469922),(224,10847144907794660253730),(225,38085258972482823352860702),(226,10847144912193109418018),(229,1121515067961319577),(230,6003781431329154074499360443531268),(232,855784546259722390),(233,1153061708111872231),(235,8523323608043005337753),(236,819750800968704162),(237,1035923583082487970),(238,1035927981128999074),(239,1035927981531660455),(240,103366643802266),(242,1044962121035882659),(243,8053252101),(244,77078208523943437877567657),(245,188421),(247,855785096552456355),(249,1769956437951479812),(251,65289669010055928265121957),(254,128654135631912),(258,13577839576126963171430),(261,264946674236744958718098243588),(263,23623073871),(264,6369414459848786694579663816376346),(265,1148521271623278765),(266,1153061707843354811),(267,846779545894019226),(270,6936799508987732731775647410782212),(274,911162255186847036006610468868),(275,8633932013241286017178),(276,136903627702424),(279,1148547111958536367),(280,23622918169),(281,140753260740795),(282,202317522141229),(283,900819992307761206),(284,128452353101016640017219620),(285,1450155),(286,1400997),(287,463918595744276512),(288,5152318893032366410181140584775843),(290,1121523864993865881),(291,12684951717),(292,8523276310),(293,119860593516741),(294,66527634784335),(296,233653469503535),(297,1783467236833591300),(298,1333126515751460900),(300,11806952127454230577184),(301,255041944849009797557095907332),(304,1805985234970443780),(305,1720504262822486143),(306,12819243180),(307,220457316237342),(309,58827831894057),(311,76775349875214034392236202),(313,131405465510039),(318,1720514707846971446),(324,213860246470686),(325,217708537167902),(326,7896062248093545185435),(328,1121513418694000809),(329,215509513912350),(336,25636626463),(337,140204444541143),(340,1751936541212688388),(352,23891632173),(355,1787965338231652356),(356,8518876980510760087250726314983428),(359,1441268440266637372),(360,1153061707239088311),(363,127558852403371),(367,927844889882189994),(372,23576857662336488708489220),(373,215425143324316055107249823748),(374,169328750338073),(379,1148554808472707225),(386,140201558532283),(390,210015244214327),(391,11437553313092523515929),(392,109411771653782902739001379),(396,1769950939722170372),(398,8560329699377194533033),(399,981886984623480922),(400,990910679572709445),(401,77077802691061419875950755),(402,59378997166121),(403,131405465313438),(404,202317522362413),(408,139654688358568),(415,1049456374747553989),(416,14966522007),(418,1121523315305275561),(422,981889733067243675),(423,2988647284809937436676),(424,27716804663),(425,1459208065542299714),(426,70125261608049452212535432),(427,1823994135250616324),(430,13208620918393862373446),(433,255037713608641146354984435716),(440,215511728971806),(441,12027736546106405347394),(442,122609909481623),(447,1071983719337189542),(448,140203773485214),(449,963883583378350274),(450,1035945575865442498),(452,136904701305001),(453,3959758873),(458,113812272791734),(459,71334740848004541286244489),(460,195720318345284),(462,616564264678144460515865600166),(463,1441268439192158267),(466,62266653421678765144301726),(468,25636626479),(471,264946674236686412472698241028),(473,1486237360290619461),(474,1071986469458534605),(476,199020128329802),(477,572016533485207614),(479,23622975517),(483,23622950981),(486,202317522116677),(488,126034501605920164077453380),(492,7018518411394879985897024835043332),(493,8560262140983932141704),(497,1153041365602893980),(500,1657521482702315599),(502,126458065797288),(503,2988579729715075710980),(504,188023938146383),(505,8523628599),(506,1712331),(507,139650460467263),(512,7220852289221612453230956104613892),(517,193520154042445),(519,1477237307928551432),(521,1585442998010216480),(522,1029997245735376249102268776452),(525,14352963048115160891414),(526,14832771278),(527,14027423944),(531,1053912138437353527),(532,1044962121573015735),(534,1157562007861919912),(535,61151709111480498380345794729420767260),(536,77077544288008006911967382),(537,119861130461347),(538,103366957998182182540337156),(539,1076488969238724799),(540,140202699579566),(541,53881908805687),(543,487301465229098893247434036298470215794692),(546,1071983718397567145),(547,213861655527428),(548,225328059175747842285173432324),(549,8781708644858772078762),(550,1153061708111732919),(551,9445800447508469153978),(552,1144042963648626799),(553,342297763620593673),(555,6369444169503699293312088990343172),(556,195719647174733),(563,56826565841000196995517915490515304452),(565,13208985778141923311654),(570,6247145584145816822034961893834756),(571,1148554809748152473),(572,136903896236219),(573,1035932929870856359),(574,129758144356522),(575,1148544913472184495),(576,69825901084722),(577,77380661353286779440382120),(582,14967029935),(583,116561655693464),(586,441386852302643238),(587,2878034376010418585604),(588,7181246505),(589,69824827342870),(590,1121523864859762841),(591,8634031050096789553202),(592,139652943790294),(593,118790096345330748506652676),(594,59380205019177),(607,911157117252113673832617967620),(608,229255087153202),(609,9371999959316109312166),(610,111225234170170146155667460),(617,8523669542),(621,1121499123834806441),(624,7464798276575678829103639255285764),(625,213312570884100),(644,96717054189434644856012804),(645,12685025454),(649,22972025741072761161400324),(650,112162938249370),(651,69823149596697),(653,1585384730001604694),(656,1396149973305188390),(664,32439284269076),(672,128651384258671),(680,69826169856038),(681,13209309965288223506479),(682,190221619142730),(683,9372067512209733238834),(684,69822882502625414641688712),(685,9187514495932958556184),(686,495455338007756832),(689,7261375016048990591163397048516612),(691,7261375016048990631702390764617732),(693,981884782848458815),(694,202317388111919),(695,53880096743465),(698,6789226060328819605607),(700,175925887361063),(703,140753260683451),(707,28991832114),(712,2878034376010619912196),(722,628944270677750327683830890659),(734,69826370822170),(737,128653061865505),(738,11807037705747185205375),(739,4665206772184756009858194305433621),(744,1153061706702373022),(745,23891632196),(746,61150978449554217734234871656670789636),(748,60480388038729),(749,77076917053675704140742808),(750,4685968450062046257225),(751,2170443155347562347837641692774404),(752,9408961002557383819470),(753,108207494967681382668419181),(754,8121049124),(755,1121513418693992617),(756,136901949251687),(757,4685968424769788723238),(758,3547457),(759,136902687924377),(760,50031738724377),(761,202317522083881),(762,3252489),(765,28253544518),(770,1148554809681043643),(772,4058770141607283581001),(775,1058449279075770522),(776,12214804485),(777,15495760461860801429574),(779,8486331036854419472534),(780,572017632392757298),(783,202317522370607),(784,3449113),(786,122608902586519),(788,3186971),(789,414371302053740569),(792,28454961202),(793,28253634610),(794,28723396658),(797,3514715),(798,3186983),(800,1603340847549096009),(801,3285287),(802,14905428604010761609250),(803,1585442998144450592),(805,3449129),(806,3481929),(811,435579043755315770397467999636953747382290),(815,1153058409308037273),(816,3449141),(818,1121523315238051993),(819,3547445),(820,1148548761762881719),(822,3449143),(825,3547447),(826,3383611),(827,3416379),(829,3383643),(831,14352026299393808851010),(838,3416411),(840,3219781),(844,3252551),(845,17181671533),(846,1720514711068786742),(847,3449161),(849,405366852450582597),(850,3219787),(851,27985199154),(852,1071984270166646959),(853,8121049156),(854,391847256468676633),(856,3023169),(858,131406606549150),(860,9408961002557383819454),(861,896346270671138036630688718946),(863,169332106354748),(864,486447590541025353),(869,9372022453122037629098),(870,1148546563276267675),(873,1121496923871953046),(874,3449189),(877,495455339551318057),(880,572013784102199369),(883,3416427),(884,3481963),(885,83021651624023),(886,1062978718233223331),(890,3023201),(891,995399983804268701),(894,27716763698),(895,1153051261610393804),(896,279255615845826596),(897,128655075074102),(898,463903750927867945),(899,210022157467775),(900,1441184870067265577),(903,28186763326),(904,20670013481),(908,1121523314298650777),(911,25704325207),(912,69824827285529),(918,23891599365),(919,22952468567),(920,130307900022971),(921,65289853509026811628535944),(922,13208364209366475857993),(924,15906726044),(925,13691756731),(929,77380439969829999036661912),(931,10134429783),(933,1153058408100339881),(937,14832804012),(939,1071985916682657955),(945,23893278765),(947,139654017630367),(949,1441281637894979616),(950,139650460008499),(951,195720318378052),(954,1630362445917511754),(956,210019204644991),(958,140754603065503),(960,963877533245440151),(962,1071983718196175011),(969,119860459299015),(975,126458199302230),(983,7382851625),(985,981886981871714367),(987,1387235141550932070),(989,130857655681180),(990,1144016572148678710),(992,75264155603631956639121576),(996,1035911481138683928),(998,8120975419),(1066,8120975410),(1069,60480388128809),(1070,1153058408100077721),(1071,53880029634598),(1072,3375225),(1073,66527836299302),(1074,8120885270),(1075,8120885318),(1076,195724143591522),(1077,3383607),(1079,196819762864166),(1082,1153051261610393786),(1083,28723396667),(1084,23019184187),(1087,3481957),(1089,1148548761293119647),(1090,3481959),(1091,2941239),(1092,12101455969506814402628),(1093,66524480421908),(1094,66527030706212),(1095,17181548747),(1096,1121514518205505662),(1097,1121523314097201315),(1098,199018987479082),(1099,1071985917487964323),(1100,1076469725167837367),(1101,1342104578082299938),(1103,195720318345252),(1104,495455339551440964),(1106,1153050162098766010),(1107,188023401275471),(1110,9445854480807251861509),(1111,20669939717),(1112,20671053829),(1113,3252519),(1116,1148544912465576102),(1117,3383679),(1118,69827109019703),(1119,8523817067),(1120,59380540596265),(1123,3137657),(1124,202317387866160),(1125,231451761541156),(1126,4058747620859629346866),(1128,27717001326),(1129,3481897),(1130,69826236997680),(1133,227057674674255),(1134,25301082174),(1135,8523817022),(1138,1603418372179566597),(1139,25636626487),(1140,170428463505446),(1141,170432825581606),(1142,1612347497383649353),(1143,175926021529625),(1144,66524614565913),(1145,3449209),(1146,15906717853),(1147,2629943),(1148,8523395679932774949014),(1151,2548009),(1152,3416421),(1153,8523817070),(1154,3416373),(1156,8120926281),(1158,32987496521733),(1164,8523702340),(1165,1071984270166646953),(1168,196819964190790),(1169,196821105041478),(1170,963886878690828311),(1171,1396163717401862169),(1172,23622918176),(1173,169328481959956),(1175,23892639749),(1176,3383639),(1177,3449175),(1179,69824827408446),(1181,495452589698654256),(1182,8707921675158453280930),(1185,121510263562434),(1186,136901614297225),(1191,175925887311897),(1192,188023401275465),(1193,70428452352197786550681769),(1195,1071983718397690025),(1196,20670013476),(1200,175925820317728),(1201,175926021677081),(1202,279256165601640484),(1204,175925551824927),(1205,210015244607591),(1206,170428463505430),(1207,170430141227039),(1208,170427993604118),(1210,15436775523),(1211,202317522370633),(1212,1040432681274646678),(1213,1148549312122437783),(1214,25636626539),(1215,202317387923497),(1218,175926021685273),(1219,1441221703773937689),(1220,25636626491),(1222,1044962120432017571),(1223,1071983718196240547),(1224,15839494205),(1225,195720251195428),(1226,140754602934383),(1228,1148544913002389663),(1229,23623073865),(1230,202317522370601),(1231,1076489519061254295),(1232,188022327271449),(1234,131406606360739),(1237,66523809259540),(1241,66527702081604),(1242,53881908805682),(1245,172627486793754),(1246,1612349146650828835),(1247,3449191),(1249,69822679760934),(1250,4058747620857481674793),(1252,774712605671735459),(1253,25636626535),(1254,175925551816736),(1255,12987949109529419816992),(1256,636372817165024375201051394201),(1259,140754602672239),(1261,111232982473814757773639728),(1262,190225914232923),(1263,169328817659940),(1264,196819762864198),(1265,140204444549336),(1266,140204444598494),(1268,229263611166770),(1272,69826236964937),(1274,13135541006139197554724),(1276,3514721),(1277,193520221159449),(1279,495452590436966470),(1281,102815747006615),(1283,69826371051590),(1284,69825901289545),(1285,23891632169),(1286,1612349146651091017),(1287,3481969),(1290,22952861783),(1292,1148520721598955670),(1295,15705358435),(1298,12483739699),(1301,170428262178854),(1303,188022327484495),(1306,1040435979809480854),(1307,1040435979876753577),(1309,11806970141856095879228),(1312,196819964190758),(1313,7969898771128894758983),(1314,1058450378654703779),(1315,1148547113099706558),(1316,12618608891991587749990),(1318,855787295844130979),(1320,15705210989),(1321,11806952137353191014462),(1324,1612349146919657510),(1326,104465886920727),(1327,129758144225455),(1328,1148531167496462499),(1329,995399983871516829),(1332,69826169520169),(1334,1153058409375260825),(1335,206724830806106),(1336,27985199163),(1338,1153058407294886041),(1340,1153058409308414153),(1341,1153058409308397769),(1343,1657434625310310508),(1344,175926021685289),(1345,4161232937),(1348,1153058408100192409),(1350,17047027771),(1351,13355938164155175510058),(1352,70125556787483129102762137),(1353,139652205330600),(1354,3137857),(1355,69823149604889),(1356,56631023558729),(1360,202317522141225),(1362,69825565540402),(1363,193520154026057),(1365,23622557717),(1367,616566079247609626062098907298),(1370,1117021362931138618),(1371,195720318058537),(1372,1720501513976463487),(1373,24696963149),(1374,1148554809681027273),(1375,66527366406217),(1376,1878051627316363332),(1377,21475319839),(1379,1153058409308299417),(1380,128657222557782),(1381,94909827262544455701856282),(1382,136355146301539),(1385,23891599405),(1386,188022327042067),(1387,83570937184261),(1392,71939277553796449545289926),(1393,1153058408100200601),(1394,56630687850546),(1395,126458065313903),(1397,1441272834487590974),(1399,23622950944),(1400,229254281904154),(1401,190221618995229),(1405,8523309081),(1406,23623073869),(1409,28253675570),(1410,1540358631413039191),(1411,175926021677097),(1414,27985240114),(1415,188022327418947),(1419,14765490285),(1420,8707854109071696756923),(1421,229255355883570),(1425,210022426263679),(1426,231454110572617),(1427,117661368910023),(1432,140753193631930),(1433,175926021685295),(1434,10183012588691168362517),(1435,69824827482185),(1436,13577857607018147070054),(1438,70125556755956282309288089),(1439,169328817414163),(1440,1148554808472821913),(1442,3416099),(1443,3448867),(1444,59380205125682),(1445,1053952275243008106),(1446,1148521271623344298),(1449,231454445895716),(1452,1035920280654798950),(1454,66527836340304),(1459,441385202766725142),(1460,1121515067961434281),(1461,66527702040617),(1463,1121523865061089433),(1465,140204444598462),(1466,1153061708111863998),(1469,162730472685604),(1472,1153058408234295449),(1475,1720563082667417631),(1476,102266796236921),(1479,116560446873659),(1480,1396185707164614694),(1481,1540357530760937672),(1482,20669939757),(1485,13578199813512034140207),(1487,14764843069),(1488,21475344413),(1490,210015244378174),(1491,188022327271455),(1492,8121049138),(1494,1747438441694011458),(1496,1121523315305283753),(1497,66524614680614),(1500,23019143218),(1501,12618626906388083589175),(1503,1144045709810909342),(1504,1121514518205505689),(1506,1035930177400258623),(1508,900822188578897983),(1511,1035927976698961979),(1513,1144050657008746559),(1514,1058450378587398298),(1518,842268249215500451),(1519,127008559980710),(1521,1053942376886517823),(1522,202317522362409),(1523,128655075156022),(1524,69826370994224),(1527,210022425870463),(1528,14228455461),(1530,128657088905326),(1531,1441268439192158268),(1532,1121514518205628585),(1533,14228717649),(1537,927846539149631651),(1539,3137899),(1540,1950175198159503420),(1541,13577857590521580322922),(1543,1053959971824058454),(1545,27716763707),(1546,13355938164705535516714),(1547,1058448727910678691),(1549,127558852665510),(1550,55617340003330373889319048),(1555,129207381754029),(1557,13356212885382383886410),(1565,1148518522038804630),(1566,1445781935498248251),(1569,193528275206296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c033821b0d95 0x1d4c05f832d05ca 0x210413d882b00a6 0xa7c3f7830714d2) (w 0x1fba029c0f301f2 0x1ecc02180f31506 0x69c42040bf81f2 0x151c42d87af0a4e)) (q (w 0x3cc3f780f9107e 0x86e01387ae834f 0x3cc3f7831f9082 0x12a611189c886b7) (w 0x19408e853903aa 0x2fc1ad81a700cb 0x3cc41580531002 0x29d42818a6c80a7))) (q (q (w 0x1a1437989da817f 0x2a2440041a796a6 0xa044b287db05f6 0x10c17281a3015a) (w 0x1734415857f02f6 0x3cc3f7827b00a6 0x14e07987ef063e 0x90c10140ad94de)) (q (w 0xf6405740f38402 0x1dd460a8abb0afa 0x5c05842018a7e 0x122c10c815c802f) (w 0x85a058c4910ea6 0x1d4c245873b024e 0x2ec19041278922 0xd4c06b868e8407)))) (q (q (q (w 0x1c4c4d98251078e 0x35e2c5871513f2 0xcd210bc3570c89 0xbe41654219892e) (w 0x94614286fc8487 0x89a18fc13d035d 0x1d5a1adc0870636 0x9a4073448b862e)) (q (w 0x26f4194820081cf 0x1b7437886e90c76 0x1a9c31886351692 0x11945b74269896e) (w 0x258447b80c488cb 0x13fe02d844a89e7 0x144a2cfc1c7182d 0x16e61d883ad0412))) (q (q (w 0x2cc22ebc0cb0ae9 0x10fa2fbc50301ea 0x1a7c4df84c1081e 0x121c05e80ed019e) (w 0x14c427986850d06 0x6944c2862b096e 0x206c5c787fd02f2 0x3b61628a25023e)) (q (w 0x206c5c784890c55 0x1f5c56b82e701da 0x1fea076c2c5144a 0x4b4089411f91ce) (w 0xc8c0d4412d814a 0x5c451a81a88647 0x172a071c56901c6 0x10e2071c0e30646))))) (q (q (q (q (w 0x283c53f40e181c2 0x10fe1a682e0881f 0x77c23d82710ead 0x28c15341dd83ba) (w 0x105c24389fa83bf 0x11ee13f8ba8854f 0x13ce5bd88ff11d1 0x14c60d180350606)) (q (w 0x12ac19a81390a11 0x734067841a8a13 0x12ec1c68bad07de 0x7b412a81b70272) (w 0x19b45a984cf156e 0x1d7436a864b0cc2 0x68c1e4827f04f6 0x2672067c57307d6))) (q (q (w 0x68c06789df173e 0x283c3428661090a 0x1d7413d85090d0e 0x142458b897e819f) (w 0x17b40d189df05ca 0x1c4c38b8905141e 0x1d74424858d0e1a 0x42a0e6c48504f6)) (q (w 0xc1c29888bb174a 0xc9442586ef0796 0x16c429385cd0b06 0x277c17281390b66) (w 0x9ec0d18485036e 0x7340f180cf04fe 0x1734183884a87d7 0x25fc29385ad15d6)))) (q (q (q (w 0xfac3318a0f0b02 0x33c13d848512d2 0x2e7c4bf41cd839a 0x1a1c3308a0f13be) (w 0x121406781cd0d0a 0xa8400f40cf8346 0x212c14e854d026e 0x16b42d985cd05ca)) (q (w 0x212429383cf0a6a 0x16342c0897f04ba 0x283c45d8b7b03da 0x1a04325866111e6) (w 0x68c24286850d0e 0xc2c2e3401f84f6 0x212c12c829d0a9a 0x2bac2e682e504be))) (q (q (w 0x73629385ad0b66 0x4c40e288b304a5 0x1d7412c829d031a 0x2dec12a8991031b) (w 0x21242c6871311a6 0x149c1e78535039a 0x78c242858112fe 0x6320e2c27b0346)) (q (w 0x16cc172818d8af2 0x714379864b16f6 0x121429383cf0a6a 0x10f20e2c1a303c6) (w 0x20b405d80bd0ab6 0x21241298299058e 0xbbc2c284bd0976 0x2d4c267858d0272)))))) (q (q (q (q (q (w 0xd2c1e586d511e6 0x7142c183250de6 0x9ec0d184850eba 0x42a05dc01f019e) (w 0x9642a6830b026a 0x2bac2e682e51096 0x14d442485ad0b66 0x163412a8527079e)) (q (w 0x234c386858112fe 0x2ec3318905141e 0x78c0d18485003e 0xb940d3401f84f6) (w 0x17342d685b10a4e 0x2ee13d81a3090a 0x2f612c8b530d09 0x4d60d186d513e9))) (q (q (w 0x267412f830b07dd 0x4d434286f30666 0x4e417780590d26 0x68c0f1875d017a) (w 0x106425583c904f6 0x9644688680817b 0x149c2b985b305ca 0x12ac05d884b017a)) (q (w 0x1daa05dc1e3090a 0x17b413d84850956 0x2f6293858d0e2e 0x2adc25d838d06a5) (w 0x16434980bd16d6 0x2dec0f6818d0272 0x241446985ed0ec6 0x1c3438987171202)))) (q (q (q (w 0xf2405d88490b1a 0x1d7413d80cf003e 0xa9200fc1a303c6 0xb2202cc1bd0606) (w 0x68c01540bb8c66 0x1d1434e87250057 0x9ec40485471276 0xaf43ff88030fca)) (q (w 0x1ef205ec5a313c6 0x108408e80bd0482 0x118c4f182bd0a6e 0x15043d740bd8b52) (w 0x2c408e40cf900a 0xaf43f280cf0b66 0x118c4f188090b12 0x232c101829c8163))) (q (q (w 0x16ac13e87250cc2 0x2f40d180b105ca 0x1f944f18809019e 0x118c2ce8589057a) (w 0x13bc073851e8163 0x2c429e85471006 0x278c40480cf017a 0xaf43f284630b3a)) (q (w 0x289438040b18b12 0x89205ec7f907ee 0xe1c28140cf8122 0x2f421080d4826b) (w 0x68c24c88050afe 0x1f942ce827b026a 0x3563fe846310ba 0x4844608527028d))))) (q (q (q (q (w 0x200c42e87e50ff2 0x108c06a87fb158e 0x86c40240d58ffa 0x4842bf80d48243) (w 0x3563fe885d0fca 0x16041a580411485 0x283c26881ed1246 0x1c9c36a864b137e)) (q (w 0x1a7425b85470e4a 0x1ff423187191006 0x68c13d85cd1012 0x10606a85970fca) (w 0x47411184ff0ead 0x108c5f4853d084a 0x1ff402087fb0832 0x17340d180bd1012))) (q (q (w 0x1f9406a812104f6 0x118c05885a28083 0x10602080b18ffa 0x10844048a090ffd) (w 0x2ec43fd88030b9a 0x1ff423180410522 0x10606a80b10b2e 0x1a72058c23f0ffd)) (q (w 0x22ec0a2874b0b9a 0x12bc36386c31266 0x1ff421087ff02f2 0x1ff205ec0410fa2) (w 0x106405840d58842 0x3540bc88030ff6 0x252058c0410fa2 0x202421188010912)))) (q (q (q (w 0x1d2c3ff88030b9a 0x2f43fe80d50162 0x3541c3831c812b 0x2c63fe809509f2) (w 0x20243fc83f70a2d 0x110400380ee817b 0x3344998b470dce 0x2fbc01787250e46)) (q (w 0x13543a28805004e 0x1043e880d50ffe 0x1d2c2e68809012a 0x3be05887fb0ffa) (w 0x4861ed81f109e1 0x24cc08e872504c5 0x224090835f0882 0x202405e80ef006e))) (q (q (w 0xa443a5845f0b9a 0x13e405887fb0ffa 0x1f4406a87ff012a 0x10411b40958082) (w 0x5ac11b40b1812a 0x2f63fe80950082 0x1f444ce8b9f129d 0x151c04a87e50082)) (q (w 0x17b43938a0f1006 0x2f42da869d0e56 0x27ec185834e81ab 0x1d4c11588ef129e) (w 0x1f443a280d5090a 0x1ca44fc87fd0082 0x26fc0d9872b0bda 0x1f942da869d0e4a))))))) (q (q (q (q (q (q (w 0x2f605e8803012a 0x168404a8041057d 0x17343fe80b108be 0x12ca020c0bd1012) (w 0x1514149409587de 0xf1c06b81528163 0x24044fc85d3066e 0x162c0c3870d0e2a)) (q (w 0x1bf45f385e501d2 0xe1c40287450e06 0x201c49884410886 0xc9a05ec7ff0082) (w 0x148c28f876707fe 0x3be433815a81ab 0x486425807b107d 0x24c41f88a2f16b9))) (q (q (w 0x103412641358e16 0x454317826104ce 0x534052824f0cae 0x1d6416589bb030a) (w 0xcb40ac89590cee 0x1c3448282970262 0x1c5c2f6832f0502 0xb9c0298843015a)) (q (w 0x2565558094814b 0x131c35341158eb2 0x4c419583ef0b06 0x283c3ac81a5022a) (w 0x256438a89f90e26 0x2b43868905052e 0xbf417f828105ce 0xc7c15a40a5814a)))) (q (q (q (w 0x9b4138815f05b6 0xb8c17a81ae822b 0x96a09cc2db0263 0x294408414781b2) (w 0x4c609882de829b 0x254a0afc1a316f5 0x72427784f517be 0x2f920b5c11d084a)) (q (w 0x1fbc2c98713141e 0x291c420853d039e 0x14c4218669062e 0x61c3a382b4830f) (w 0x15a40078999106a 0x210c23f83170cd2 0x5320c3c14d00a6 0x234c0af418d862e))) (q (q (w 0x14c421858f0e26 0x57e0e787ef035a 0x5a4312897b09e9 0x12340c6815f056a) (w 0xd6a0afc18701c2 0x30c3ed416582ca 0x7243f788f10e72 0x29841fd851f011a)) (q (w 0x1d5c44b822305f2 0x5342af80531086 0x210c432815a8187 0x53651a80cb00a6) (w 0x210a0b4c5cf0afd 0x14c0b48811117a 0x536422814d1002 0x14c42188df1089))))) (q (q (q (q (w 0x2eca0a6c14d05f2 0x14c421808d035a 0x5a60a6815f1002 0x13bc061839b0879) (w 0xe0c12583d7032a 0x641fd87930896 0x210a0c3c14d0abe 0x5a41af805301de)) (q (w 0x169c21e40ef85f2 0xcfc092839b0186 0x2f7c21c81870706 0x65410f808d09de) (w 0x3bc5238b7500de 0x30e00c814d0abe 0x3be2028767094d 0x52c2a9825104b5))) (q (q (w 0xe041728921106a 0x22142f684210a7a 0x1c2c38b8757148a 0x2942c788110e26) (w 0x14c42181810eb2 0x536061883f096e 0x30c42289cb107d 0x2b438588bb029a)) (q (w 0xbe446e80ac829b 0x20020b4c845029a 0x294408831706a2 0x5a40a680c3107e) (w 0x14c421858f0e16 0x49e24981268187 0x6b43518c2b032d 0x1b9c29f8a5911da)))) (q (q (q (w 0x53638988850e1a 0x144409b85770969 0x5dc1d9888b066a 0xf0c0d886a505e2) (w 0x81c29d82890526 0x2f7413f8ba71736 0x57c0e48801032e 0x6643f7814d107e)) (q (w 0x3a42e98a0b0ec6 0x21043ac80830a52 0x2414480815b0186 0x1c4c507870d0dce) (w 0x27e4385893110d6 0x204438b85ed0e2a 0x5a60298843014a 0xf0425a84091631))) (q (q (w 0x10bc45c8177026e 0x9fc5d382d31116 0x57c0e48801032e 0xd2c3f7814d107e) (w 0x174c50587630332 0xf0c041852901d2 0x5a42d982e50e76 0x640528811024e)) (q (w 0x24040ad80c31082 0x1c4c507870d120a 0x27e4385893110d6 0x14c42180ad0e2a) (w 0x2960658a348107 0x110c41f82f90ad6 0x22ec498896b0b76 0x2104041884510c2)))))) (q (q (q (q (q (w 0x14c421815b0186 0x19a4110843880a7 0x88c23e4083969a 0xa1416340ad8352) (w 0x4de1e383528187 0x77a029c0530239 0x2aac20040a7814e 0xc64160800d033e)) (q (w 0x14c415400d961e 0x96c14286a6829b 0xefc22c81b082bf 0xbc414b4169895a) (w 0x6362a2861e830f 0x69e1d883ad0a25 0x205a0d9c0f910a1 0x1ac44c241bd8086))) (q (q (w 0x2e0440d87d712ee 0x1b0413441c59122 0x9fc5fa81c51052 0x7163a8882f105a) (w 0x278c07d87330a05 0x17345718463087a 0x3c207dc5cd0e86 0x9fc3538ad7082a)) (q (w 0x1ab441b40f18b12 0x27c21e80f10fba 0x71421080fb10ba 0xbe41f3840307c2) (w 0x104172873b143e 0x10dc1fc852711ea 0x16c410a85c9132a 0x279411985ad05a2)))) (q (q (q (w 0x3c624285b50b9a 0x16240d9827f1549 0x16240d98307143e 0x226c018865481f7) (w 0x133c1d881850c32 0x15f425c83bb112a 0x29ec18380251816 0x1b543738a0f01f6)) (q (w 0x16dc39287230e4e 0xc601385890366 0x47207dc40f0e4d 0x287c2678199183a) (w 0x13c07d83890572 0x15f413a87250daa 0x7163938a0f004e 0x73622f809f0879))) (q (q (w 0x16240d981c50b7d 0x7bc08e41df804e 0x3ec2db41ed8572 0x7340ef82f903da) (w 0x23d401880411512 0x16b400480270a4e 0x6cc24282c50466 0x16dc0d940098b12)) (q (w 0x5a018c0270b12 0xd2c170843d069a 0x1aec48c8207062a 0x48c2318a1f0a1e) (w 0x23d401385890366 0x283c60581c50b52 0x1c8c39380fb0dce 0x5e013846d0062))))) (q (q (q (q (w 0x27c2ca83211231 0x16240d9804f0322 0xd2c1f2409f8572 0x287c28689190756) (w 0x142c204809f0246 0x283c26d8c0b0af6 0x1c8c39380fb0dce 0xbcc01385890366)) (q (w 0xc42d982f50e76 0xe240324017802e 0x283c36380ce80cb 0x106422086b31266) (w 0x1d744108489090e 0x281c04fc5470a9a 0xbc15c85d6819f 0x15ec20c8a7f1042))) (q (q (w 0x6462db8727141e 0x127423181f50205 0x32c17586d30fba 0x1d744998b470886) (w 0x1bcc27041038572 0xd843f881030d8e 0x208400f8489090e 0x151c2a6854f0eba)) (q (w 0x20da067c0cf0322 0x1084067881d13e2 0x6cc242801700ca 0x2607880090b12) (w 0x67c4c280c10535 0x6fc18580030506 0x1b8431e82890c36 0x9dc0d882611482)))) (q (q (q (w 0x2c943aa879f0be6 0x17b439289bf0cc2 0x10642c082350e56 0xe2db8727141e) (w 0x9dc59b8b0f0205 0x16040018837040a 0x283c499829f0832 0xe2db87250e4e)) (q (w 0x18cc5a382850551 0x208427184b70342 0x1224001874d103a 0xf3c2db8725137e) (w 0xa8408187248007 0x27c3f8810b06c2 0x20dc00f84890a6a 0x151c2a6854f1042))) (q (q (w 0x6cc03284210006 0xb941e7858901e2 0x121400485270b66 0x262e680b48007) (w 0xb6a04fc1270239 0x179c3f940b5887e 0x81c287899d1816 0xec2d98527016a)) (q (w 0x225451d40b5804e 0xb4c15782b90576 0x17b40138207032a 0x47405a82e50e56) (w 0x1b9c3938a0f013e 0x16240d98b230e46 0xa7204fca1f0012 0x2cca010c0210046)))))))) (q (q (q (q (q (q (q (w 0x24cc220815f0612 0x240d98b230e4a 0x9fc14181bd0082 0x287c2c486a70502) (w 0x33e27b84288047 0x283c078c1830401 0x9e436a868d0dce 0x246439287230e4e)) (q (w 0x25ac2ee855111aa 0x1d44417882d14a2 0x40e013814d01f2 0x2bbc25782f90ba9) (w 0x3440bc81750562 0x229c01787d70196 0xae45c988290bde 0x283c39289330ea2))) (q (q (w 0x17b439489f90e4e 0x151c0a685b70e56 0x91462140d1905a 0xae42ca80d117f2) (w 0x151c2db872913f2 0xb945fb40d1905a 0xabc2d980df05f2 0x28340d685271052)) (q (w 0x206c520857512ee 0x283c2f680d116d2 0x1c94393872b137e 0x40c2a382330b6e) (w 0x7415c847901f2 0x22068c389105a 0x344004c5cd0466 0x2fd2068c01d0712)))) (q (q (q (w 0x40e06880df804e 0xde422a80ef00dd 0x29146018b4d055a 0x6a42158223182e) (w 0x1be29c87310356 0x24c08a80090ae1 0x6a4111807d1806 0x34423c806f015a)) (q (w 0x37c064845b019e 0xac414406f81a2 0x1cc4170402b8fd6 0xac41640ad88fa) (w 0x1c9436a88e5019f 0x140c1c382f90b76 0x173407c806f01a2 0xabc11081da81df))) (q (q (w 0x42e06884790272 0xc5407780bf0f01 0x1bc21980b701a2 0x22420e40bf88f2) (w 0x165c3c083a10466 0x42c15d859b128a 0x2dc1a38343017e 0x1bc21980d10a06)) (q (w 0x88437b408988f2 0xad449e81db0e72 0x16ec0678724817f 0x2fc17c831701f2) (w 0x166c2cb8233115a 0x1bc21980890c2e 0x344281838708f2 0xb74398851c8113))))) (q (q (q (q (w 0x1e0401781670a7a 0x2fe0658829011e 0x14740eb853715c1 0x3740a0899f055a) (w 0x2dc1a38349017e 0x2e42428148817f 0x101c1d5834908de 0x2e603482f5083e)) (q (w 0x2e439c83b500d9 0x5f42dd87230d1a 0x174033818b0166 0x139c27482f9062a) (w 0x128405f82b30562 0x17342cb859501f2 0x14423c8433029a 0x13d202ec0d109ee))) (q (q (w 0x3e42b085bb0e3e 0xc4c18b82ab001e 0x1472059c2f9062a 0x2e639d8731111e) (w 0xba067ca6307c5 0x2e429e84e714ba 0x2cc5ba80f9019e 0x11e423488290b42)) (q (w 0x22402e823309ee 0x139c05c40b380de 0x3be11982af019e 0x2e41f1814301f9) (w 0x3e42508561017e 0xc541898317001e 0x8cc05982bb01de 0x13dc219805100ba)))) (q (q (q (w 0x11e403780d10112 0xd7c49b882880a3 0xf407c856109da 0x14417c8315062e) (w 0x2fc158403d80de 0x17415d848e80bb 0x10cc06885b50942 0xbd40bf405d88f2)) (q (w 0x20405b82dd02da 0x1aa4276809906ee 0xf741ef87c08103 0x166411980cf0e76) (w 0xac415a84eb07b6 0x2042b080d1009a 0x128407c805d020a 0x1bc219803d00aa))) (q (q (w 0x20a2044c05108f2 0x14f404480cb005e 0x128402e81050102 0x10cc01e805501f2) (w 0xf6028847900de 0x31c3b3859905a1 0x2dc1a0834306aa 0x2f5416e810b0e76)) (q (w 0x13401e806f011e 0x454068805108ca 0x45202ec2b508f2 0x166411940818626) (w 0xd0c05b89430c2e 0x3c1fc83a70746 0x13402e83151132 0x2040ed805108ca)))))) (q (q (q (q (q (w 0x11e40378433007a 0x24cc5c9404d81a2 0xc5c07c85bf0e4a 0x1d9c3c0405d85f2) (w 0xaec23489e3016e 0x13402e82b5055e 0x34429e808103b6 0x1bc219803d00a2)) (q (w 0x134c416404d88f2 0xbc06582b5035a 0x2dcc07c8ae71052 0x17457380f8805f) (w 0xaa017c02f062e 0x1c94310882d0002 0xbe418b80f90b76 0x272a000c0d1070e))) (q (q (w 0x1d44416802b0e4a 0x45b980f9070e 0xf4026802f08ca 0x603780d100a2) (w 0x40a015c5cd05a1 0x3ec01840018002 0x283c59c402f804e 0x9c591872709a6)) (q (w 0x7c3f8403181f2 0xeac292853d0aea 0xaac084847108e6 0x1a34522860f055a) (w 0x98c06a87230e62 0x7540ca81c70062 0x7e0a680f9035a 0x49c2d988f50169)))) (q (q (q (w 0x2018ca1f0002 0xbe4540403d813e 0xb9417a803d05c6 0x1b9c50785ed0062) (w 0x2c8c39187270e56 0x91c60b403d81f2 0xf600f803d0c1e 0xad2026c2631645)) (q (w 0x14617a82d5035e 0x16cc01885390951 0x1c8c3738001024e 0x2462018c727141e) (w 0x1fcc29485dd0402 0xf43a0854715a6 0x283c373868d0302 0x14439189010e4e))) (q (q (w 0x1340188247182e 0xc600f80f9029a 0xf601387af108d 0x305c1238c270355) (w 0xc401e87f080a3 0x7c000812700a2 0x9c2f180168063 0x277405640178002)) (q (w 0x1a3400b82230006 0x2a243928723137e 0xabc039804d1806 0x10842f382b90942) (w 0x49c0a680f90062 0xaca001c01f0002 0x3e400985970dd6 0x4c40e84017981e))))) (q (q (q (q (w 0x169460d831305ae 0xc032801f09ee 0x5c34d40318002 0x10841c48031005e) (w 0x49c0018065004e 0x408e801f0002 0xdd451a81b88007 0x15fc21085690d6a)) (q (w 0x17345b9802b0012 0x2600183170002 0x5e00481270001 0x59417982130035) (w 0xac3a9857f080a 0x2400b85cd16e6 0x108c00183170002 0xe045df40018002))) (q (q (w 0x262e6857e8007 0x5e11180290125 0x6e08e87310c1d 0xe7460b845f03ed) (w 0x224c0e484f90706 0x23aa00fc4210032 0x19b400f8051035a 0x9942b885c10e4a)) (q (w 0xf4c29e8a6101f2 0x297c23e806b07aa 0x6c0ae86ed00fa 0x474111860f002e) (w 0xbe400080410846 0x112c004805a802f 0x10940b180010006 0x5e00b82d90846)))) (q (q (q (w 0x47200dcbb90885 0x1c8a00fc0170eae 0x1bb42db83ab15e2 0x424004873901f2) (w 0x4745228bd5027a 0x7c29e842300a6 0xdf42164009802e 0x5e22e866508aa)) (q (w 0x5c114845b11f1 0x297c4d282730ae2 0x1a34239810917aa 0x1f421982630e46) (w 0x3e437683ab08fa 0x88c04985ad0b9a 0x5e0048479029a 0x8cc2e6800309fd))) (q (q (w 0x2914307813f022e 0x88c00b87310e72 0x2423c80010032 0x5e55784ec8007) (w 0x11e422583490a49 0xc1c49b401f8012 0x10400b835f1052 0x5c13f8556802f)) (q (w 0x6a400bc0f90082 0x7c11085cd0002 0x5a00fc0030012 0x24000801f0116) (w 0x7e00181a90b9a 0x400f85190d95 0x5a00fc5cd0e62 0x2fc444f40178002))))))) (q (q (q (q (q (q (w 0x9fc25b86fd0da2 0x5c241882d0a4e 0x4fc0f082e10a32 0x1cc439c81a9003a) (w 0x2400f82330006 0x15ba00bc0010082 0x13542ab401f896e 0x10400f87ea8053)) (q (w 0xa42e685af05ca 0x5c000804104fe 0x61c089401f8012 0xcf4163862d025a) (w 0x11c423780a902a2 0x79c0c786610d1a 0xfcc4e187250e46 0xae13f88e70492))) (q (q (w 0xb142c4802f81f2 0x11e40a680010082 0x1bfa01ec0090063 0x17344168125111e) (w 0x2423c801f007a 0x1734018401f802e 0x2400f801d0466 0x6242bc8466803b)) (q (w 0x277c1f988eb0052 0x1cac2f6866104fe 0x36406d858903ce 0x1c94499866d0886) (w 0x20a402080f911ce 0x9ec3f5401f83c6 0x1cac2f6801f065a 0x173407c830711ce)))) (q (q (q (w 0x12142d9823305ca 0x240008041003a 0xc0d44009802e 0x12e400d40038012) (w 0xc417865f124a 0x181441485cd04fe 0x9c5fa80010082 0x12e41f940098006)) (q (w 0x104417800901f2 0xc72004c0030002 0x29ec004842109f2 0x95c1d740178012) (w 0xc1c0ac8ba1061e 0x20e43ec88950772 0x1f7a00ec27f115e 0x744d086330972))) (q (q (w 0x1b9c4998661029a 0x2e4439585ed0e46 0x16dc392866d04fe 0x3e400180270076) (w 0x7600080410b9a 0x240918421002e 0x12bc20c8192802f 0x1084004401f895a)) (q (w 0x4741d2826e8053 0x306c261808705ae 0x10427b85eb035a 0x9c00b80090002) (w 0x109c07d80f90006 0x5c020827f0c66 0x9c07c85b70e4a 0x42018c0010006))))) (q (q (q (q (w 0x9fc23a403d92ee 0x16c406c82e500a7 0x944d08b0f0886 0x198449984850912) (w 0xf437985d90daa 0x173453d8c0f0022 0xa401d814d0062 0xc0008041004e)) (q (w 0x7f2014c0170012 0xb94183832d04f6 0x5c2db872b0bda 0x1042e680f9004e) (w 0x1cec24885ad0002 0xc01485270012 0x12142e6802e8013 0xec2d985af029a))) (q (q (w 0x402082c50b12 0x2401485270006 0x9c5fd849e8013 0x9fc0048003143e) (w 0x9a200bc0010082 0x5c1c3802984fe 0x4020802714a2 0x20bc3a88479029a)) (q (w 0x5e004882d0006 0x26f4100402f8842 0x16cc17280228063 0x25bc01581e7090a) (w 0x19b4162858912da 0x1cac2f687230e4a 0x402083070b76 0xc01d814d0012)))) (q (q (q (w 0x25dc41040238a4e 0x1f743f88a0f0bde 0x2c8c3908a690e4e 0x20dc0008041060e) (w 0xc4238529004e 0x512015c009005e 0x1bcc2e6893310ba 0x20dc000882112ee)) (q (w 0x240178003004e 0x6cc2e6874a807b 0xf42c4802b00b7 0x6cc00188470a52) (w 0x2d64004802b0b12 0x240018847004e 0xec014814c8057 0x1fb430487410fe6))) (q (q (w 0xbc00080410db6 0xc0048a1f0056 0x7f201ec003004e 0x10401e827f138a) (w 0xac0048a1f0002 0x208a01ec003004e 0x20e4466802300b6 0x287c01785890a52)) (q (w 0xf4013802b0012 0xc000804104fe 0xe6416080308047 0x283c44288230e9a) (w 0x1d2c480868d0dce 0x268400e86af0d66 0x4017804101d6 0x9c304803b029a)))))) (q (q (q (q (q (w 0xc60018009143e 0xbc00e874b0fa9 0x208c3a6802880b7 0x1824018805b0bde) (w 0x2450f80010082 0x53401180270056 0xa6001803d0076 0xc0048a1f0df9)) (q (w 0x6000804104fe 0x117c3a581cb0039 0x43774009805e 0xa4004881d12ee) (w 0xc01e8027005e 0x1782000c0170046 0xe00086b9072a 0xcc2004c00110e9))) (q (q (w 0x104417440178002 0x12cc57789cd130e 0x19b44fc85ed061e 0x239c39287290e56) (w 0x82c286401d82f2 0x14a45a540238a1e 0x1bd400f402994fe 0x5dc2c8401f8052)) (q (w 0x2c944fc851a8053 0xae38387250e52 0x7a017c07b0299 0x2cc400fc485004e) (w 0x173424e800103a6 0x173400f85f68063 0x173407a401f8002 0x2d040188001003e)))) (q (q (q (w 0x1fb200fc017157a 0x402187d90716 0x66c0728b7a8063 0x2bbc1b68443019a) (w 0x27e43db88a70882 0x1a2432586611266 0x18c48685f10d0a 0x10c1738179129e)) (q (w 0x1ec0a687c90002 0xc400f80010086 0x262454a85c48077 0xf6000804301f2) (w 0x1a141b78aef0431 0x18cc4da85f113f2 0x5e403184b710ee 0xec3a087f10f9e))) (q (q (w 0xb9c01e807b029a 0x7c00080430502 0x1124239401f8062 0x2a242e680168063) (w 0xd94112401f803e 0x24dc24384890122 0x1ca40a68a0f13f2 0x262402484230e4e)) (q (w 0x10642e680f90602 0x48c3ae88371042 0xee000804310ba 0x10c3ee8bc50a2d) (w 0x222425f403d8002 0xa544bb8abb0996 0x17c452982f913ae 0x1a7c50785ed0b9a))))) (q (q (q (q (w 0x6cc09081570cc2 0x5e436386c90d9e 0xfc01e82e70832 0x1d7441b88210fba) (w 0x179c2c4803b0712 0x40218281003e 0xac57d87d4807b 0x179c000804301f2)) (q (w 0xae01e801f0712 0xf1c342836f0431 0x2d2431989b513f2 0x17c417384b710ee) (w 0x1f543a6817900c6 0x21e44a8403f8502 0xdbc08082928093 0x26d40f982a90dba))) (q (q (w 0x14d427180390d4e 0xb9c57284b70a66 0x1d3401f80630be2 0xe614080490faa) (w 0x7ec2f4836306b9 0x67c17c82fd04ea 0x258c56183350332 0x26fc2f68b3f052a)) (q (w 0x5e436386cf0cc2 0x146c40e879f05ce 0x53401c87d90eaa 0xae4027802b00f6) (w 0xf400f83890bce 0xbdc00080430502 0x434112402b803e 0x16f40838abb021e)))) (q (q (q (w 0xe62a3881d0f3e 0xe44a88bc90901 0x24cc4df8a0f0e5a 0x262439287270daa) (w 0xac07c8423029a 0xf400f83890bce 0x7e00080430502 0x3022015c301152d)) (q (w 0x12bc0d986cf03d2 0x1f5c17381790056 0x13dc00080430b12 0xfba01cc01f020a) (w 0x15741358661036e 0x20bc293827b0d0a 0x16b43f582cf004e 0x6cc2e681e900aa))) (q (q (w 0xb9c0bc80630056 0x20a424487510fae 0x16240828039090a 0x40218281003e) (w 0xe2400b402789ee 0x9c0a6807b0073 0x126407a882e804f 0xe42e6865f0fd6)) (q (w 0x7c013881b0002 0x11a41a2848e8073 0x9e00f80270072 0xa5c2a98ad30129) (w 0x17b443f88850d8e 0x161c31886330cce 0x1f5c4ba817900c6 0x5341408751105a))))))))) (q (q (q (q (q (q (q (q (w 0xb9c00f80270016 0x7c41480010086 0xda44ba89b48073 0x17bc1f6403d905a) (w 0xe4414803d1036 0x10c00f8281004e 0x113406f401f8002 0x116c5b48a930b9a)) (q (w 0x9e00f80011036 0x9e0138421003d 0x7c01383870191 0x9e07080e2803f) (w 0x2ae439585ed073d 0x7c07c804307ee 0x13f401940398002 0xe40008043151a))) (q (q (w 0x40218a8d1782 0x16d444840338842 0x1c143f540398066 0x4021882d05ce) (w 0x29e401ec01f0082 0xce01c80330b9a 0xca01cc4b716cd 0x173445240338842)) (q (w 0x15c03d84210002 0x1d4400e87d6807f 0x108401f80f90cca 0x10c00f8041144a) (w 0xa8c00b401d8002 0x76210882d003a 0x206c1b3872d08ad 0x13044ba84df09ba)))) (q (q (q (w 0x1b5433689bf0cee 0x1de42a387250e46 0x1040198a2501f2 0x108400e84d5003e) (w 0x2e0201fc0010086 0x162407640498b9a 0x1354005814d0066 0x7c0218421003a)) (q (w 0x2e01f80490002 0x1c42818477057d 0x7c01f85cd0016 0x2e00e84d50066) (w 0x17340048483089d 0x1ec005801f0002 0x158a004c03d002e 0x36436e81bb006a))) (q (q (w 0x12dc01c86a710be 0x14f438287ed0e82 0x1744172814b0efa 0x1734001809b02f6) (w 0x10c0058009144a 0x7c02084d50002 0x1fc461e8b068007 0x4021801f179e)) (q (w 0x266c00840038006 0x120c53d8b31090a 0x2434489f90b9a 0xc000800b003e) (w 0x121425c80ba8013 0x17342418b310fe6 0xc0008a250086 0x534005801f0e82))))) (q (q (q (q (w 0xb9c004870900f6 0x10c00f804105f6 0x29c2001c0170002 0x17b45d084750976) (w 0xac18687230e56 0x289414b80a70042 0xb9c33082fb0cda 0x7c02080010086)) (q (w 0x402182fb0e1e 0x20a2004c01f0082 0x2c00185cd10ba 0x5e00587d90023) (w 0x6c1b781e70829 0x20b44ba89ff0d4e 0x5c0018a2510ba 0x10417d868512c6))) (q (q (w 0x26c2e8877d0a7a 0x10c005801f0b9a 0x162400481b30002 0x1a9c36e8566803b) (w 0x7439e8119096e 0x26ec0888ac3144a 0x5c19682770cf2 0x10417d868512c6)) (q (w 0x26c2e8877d0a7a 0x534005801f0b9a 0x402182e700f6 0x762c480090366) (w 0xc424b836b0c25 0xebc10683ef090e 0x197c2e1873d012e 0x1df429e801d00ae)))) (q (q (q (w 0x173404d80170ba2 0x2584196827904ee 0xb2c4b18ac31742 0x289433c86850d7a) (w 0x10417382fb0006 0x240d9807b029a 0x4021801f0b12 0x13e458240178016)) (q (w 0x14840d689330006 0x10417d80170cda 0x760008043003e 0x136441682910075) (w 0x289415e85fb0c66 0x19b4290800b0006 0x7c02082fb002e 0x8600e80010086))) (q (q (w 0x740108b030fb9 0x19b417d8a25124e 0x1040008043002e 0x1d2c28d4017803e) (w 0x261434489f90b9a 0xbec00187d91052 0x240d982e70082 0x4021801f0b12)) (q (w 0x5c00880170016 0x62c480090366 0x3fc2b3400380f2 0x12ec25e821c8013) (w 0xa841d482888017 0x5e00085008023 0x212200ec0010a09 0x43f0401f8002)))))) (q (q (q (q (q (w 0xae00088308043 0x2092018c0011075 0x440340338002 0xe6000884c806b) (w 0x1d9201dc0010b9d 0x43fa403d8002 0x10600082c2807f 0x2ad2021c00100bd)) (q (w 0x456540498002 0x15600080f6809f 0x11aa02bc00117a5 0x4566405b8002) (w 0x3cc1328a368003 0x12c27d81cf0ab2 0x17e308803c80bb 0x54a031c42102d5))) (q (q (w 0x36c0a34065866e 0x9601284a280d7 0x532037c22d07b1 0x2140a640718846) (w 0x1ee1db814c80f3 0xf02040c11b0299 0x11b41de408588da 0x562368014810f)) (q (w 0xd40de80010929 0x2bc0c2806e8113 0x143444a8abb0afa 0x1a3437386f3099e) (w 0x228436e89bf1202 0x2a9c014406f93c2 0x24a2045c4190966 0xe441c783cd08a6)))) (q (q (q (w 0x23e20c82351542 0x22a048c489092d 0x10642c0808f06ce 0xa2427188c8811f) (w 0x14d42b981688127 0xa2434881370732 0x2562a5854906e2 0x22c1df81730125)) (q (w 0x2baa049c4191252 0x138425f81c304be 0x283c2da844106ca 0x17b438589310e26) (w 0xefc0178aa70e2e 0x5cc48484850832 0x164c38a89f91252 0x13140f980b0812f))) (q (q (w 0x266296852b02ee 0x21a048c4870121 0x149400c853707fa 0x26e07381d90a3e) (w 0x5dc24481330275 0xc640f980a315aa 0x104420b83730d2e 0x19fa04fc4410886)) (q (w 0x25fc55084e307e2 0x27e220809f077e 0x1ce03980b70565 0xc8a054c5290071) (w 0x2bca056c1710ad2 0x43c14940af8d1a 0x5dc0b980608163 0x81c39d82da80c3))))) (q (q (q (q (w 0x802059c3c3151e 0x69434686e7141e 0x26cc3868713033e 0x200c05ac58b0bca) (w 0x2e615484e2816f 0x1e6040860f00f1 0x1b628e807b00d9 0x143a032c3c700c9)) (q (w 0x2a401e850d0b72 0x14fc037407b8a0e 0xf401c80a9003e 0x29c060406f943e) (w 0x12dc2a487348103 0x114450a898e8177 0x16cc293850f0a7a 0x4740d9815b024e))) (q (q (w 0xad205fc4b90a0e 0x81c05f82d30e5e 0x71c0d9815b032e 0x6644c940bf823a) (w 0x9fc40484b9017e 0x2aac28940bf8eda 0x16cc172829d033a 0x68c293852f09a2)) (q (w 0x49c05f87f716d6 0x4740c0815b0ed2 0x1c2c49886e7120a 0x2404160871513f2) (w 0x1c3435382850eda 0x213c25c81b30b1a 0xbe4052804c817f 0x56c05f85bb0886)))) (q (q (q (w 0x301c4be404d823a 0x42a082070a1e 0x167c0cb80a90072 0x75400e807303f2) (w 0xcc504801f0026 0x1ce08e80190062 0x2962db82630a81 0x7415b872f12f1)) (q (w 0x29439289330026 0x282400f4013823a 0xc401980730026 0x17615b805c8027) (w 0x81c0e38869032d 0x15043d78895007e 0x1b5405480390002 0x1ce39186e70e4a))) (q (q (w 0x12ba01dc03b0afd 0x12e412840bf8912 0x24045f1811f001a 0x1c544fc870d120a) (w 0xea414985bb0b6e 0x236c45d8931170e 0x7ac026858f0e16 0x98c0ad89310886)) (q (w 0x4742c7870b1176 0x2a9c5d08252801b 0x27e42f682c702b2 0x1ca439583610cc2) (w 0x24dc13f80d90e4a 0x15c01a85bb0936 0x6040388013007a 0x10840188033023a))))))) (q (q (q (q (q (q (w 0x2f12006c003001a 0x2f241af8369131e 0x16dc2dd84410a7a 0x2e2438588bb1262) (w 0x4e08e815b0b1e 0x26ec553810f0449 0x19dc0578a0f13f2 0x1c8c393872906ca)) (q (w 0x6f41808989126e 0x4c01e80330062 0x34001842100e2 0x1419d812e801b) (w 0xdcc26b86a6800b 0x7ac18c86990156 0x110c149828b000a 0x16ec2db8b870882))) (q (q (w 0x22ec49888db0752 0x163c386870b0d1a 0x1c408e818102b6 0x47403980a4800b) (w 0x1400083f3006a 0xec0068387058a 0x71c52e40138006 0x16ec3bc844305f2)) (q (w 0x2a3438588bb1262 0x4740ad80050b1e 0x14c02e8034800b 0x12ec4dd801f0222) (w 0x198433b80af096e 0x1c943918aa50042 0xb9c1408a8d15f6 0xf40de89890602)))) (q (q (q (w 0x341c38071000a 0x262002c0030026 0x25c1b284e1029e 0x360178aa71252) (w 0x343fd847b1045 0x4e221844100be 0x3201dc177017d 0x11043898a0f157e)) (q (w 0xec38589310886 0xbc2c6871513f2 0xdb405c80d6801b 0x34410804d914e) (w 0xec5a286a7050a 0x1c3401784410886 0x1c544fc870b1262 0x14cc32040578b1a))) (q (q (w 0x36404a800880e3 0x2b4c030400992de 0x121c480854b0a92 0x2a6411f86af13fe) (w 0x10644a88369096e 0x9fc564885480e7 0x20145f380b6812f 0x5540b986468133)) (q (w 0x27e43868901012a 0xdb438b85ed0e2a 0x163c38589310882 0x83c20b8060812b) (w 0x1a9a052c4af095a 0x2ae2c7870d04fe 0x2234266828f0825 0x1c544fc870d1202))))) (q (q (q (q (w 0x2be2c787170bda 0xd4a05bc527139d 0x2404373876f0166 0x16c0c681be8167) (w 0x18fc05986dd0de2 0xaa418c83170d1e 0x9fc1418285006a 0x1ebc05484b7007a)) (q (w 0x2ce01c801f0a7e 0x1af402d832901e1 0x1b74378887f0dd2 0x2c6c31886331692) (w 0x1bc29f836d0166 0xbc01e80a90072 0x16202dc01f096e 0x12ca02cc0ff110e))) (q (q (w 0xc5c51a406f80c2 0x110c01d80cb0026 0x192009c4d5005e 0x472032c6ab01d2) (w 0x1c4c507815b0026 0x1c544fc870b1262 0xd2009c0050b1a 0x9fc065835f0862)) (q (w 0x24cc31984430882 0x25dc2a180288167 0x1bcc55384b31192 0xfc0e480b30d8e) (w 0xe400084190932 0xf401880330152 0x474017807f0026 0x15a009c421000a)))) (q (q (q (w 0x16343868901125e 0x4c50f800502b6 0xcc039801e8053 0x4c014803d0062) (w 0x4e2108005005e 0x157c0e4801d09d9 0x28643fd401d811a 0x25443181ad086a)) (q (w 0x11040068821096e 0x24c422181eb0196 0xd7c00e858d0e16 0x163438589310882) (w 0x474009800502b6 0x745938896801b 0xcc039801f0abe 0x4c006803d0062))) (q (q (w 0x4742108005005e 0x4e0ea8430801b 0x2f413f8ba91775 0x7941ed40299262) (w 0x2b0202bc04b09f6 0x27c0238337090e 0x2414480803b0ec6 0x1543f98441000e)) (q (w 0x19440280d900ae 0x60401480eb08c2 0x234c507870d070e 0x7ac38a89f90e26) (w 0x24c4220835f0886 0xbc26a858f0e16 0x110c065807f0026 0x1c2c498844106be)))))) (q (q (q (q (q (w 0xdb400440298b1e 0x2613f8ba9108e 0xb8c17a86cd0029 0xc5c15a8195149a) (w 0x2404c4015805e 0xe1c0148015143e 0x22143868901001a 0x1c544fc886b0e26)) (q (w 0x110c0f580cb0882 0x56c002802f023a 0x10842c7870b1262 0x13ec59e80208013) (w 0x2d2401f80d30696 0xd413f84a50036 0x1ebc01f40158062 0x263c4c6853d09f6))) (q (q (w 0x10ec01a4015802a 0xe5c0ff40298062 0x8f411d84e50b52 0xb442ed80410a2a) (w 0x3740b08a030cd2 0x75451a802d0c4a 0xc14042800f0052 0x6400a835f06f6)) (q (w 0x2a4006811d024e 0xbc00480390002 0x16c210800500fe 0x108400280090062) (w 0x11ca004c00d070e 0xbd41d5860f0212 0xbc2af87bb112e 0xf1c217400f8446)))) (q (q (q (w 0x1c344808135099a 0x1c2c4358713141e 0x562c7871513f2 0x16cc1fa87330e75) (w 0x12c00a85270dda 0x14200ac461024e 0x2a014c12703ba 0x292400380150aaa)) (q (w 0xe1c4b780d9036a 0x24043b1835f0d1a 0xec4988443120a 0x1c4c442870b10d6) (w 0x1c544fc81810e1a 0xb942a940078b1e 0x149c05b85b300c2 0x2541b68abb01ae))) (q (q (w 0x1c40184b7114e 0x49c0c087630886 0x1c344828901070e 0x24c43898885141e) (w 0x17b438a89f90e16 0x24bc017858f0e2e 0x2404346800f0052 0x56c210858f0e1a)) (q (w 0x4740048005001a 0x163c38589310882 0x5c548400782b6 0xac41fa81c70082) (w 0xe141ac86ed056a 0x159439d873102c2 0x122c5a68bd50702 0x561118019062e))))) (q (q (q (q (w 0x1c34346800f000e 0x47421080050b1e 0x13ca003c009001a 0x23401f81ad0346) (w 0xc1418d83fb006e 0x1d5c44b803505f2 0x6a007c55f0916 0x9fc02c84b700d6)) (q (w 0x294243842e802f 0x2b4c4b781290a4e 0x19cc36387bb00fa 0x14f42a48901141e) (w 0x1abc35986b71266 0x60400b844113fe 0x9fc02c84b70446 0x3c00f8015006a))) (q (q (w 0x24003803d0062 0xbc210811d001a 0x25c3ff4007800a 0x2bcc17380528013) (w 0x205440289a101b2 0x21545d484bb0886 0x1c2c498868d0012 0x163c38689051162)) (q (w 0x14003802f144a 0x32c61d80128013 0x36220844306be 0x24c4004811d02b6) (w 0x1084002858f0e16 0x11241538b348013 0x1a41ca8086801f 0x39c04d87bb148e)))) (q (q (q (w 0x7404689570f0a 0x56c220835f013a 0x10942af802f023a 0x142c7870b1262) (w 0x472009c009000e 0x84200ac80f001a 0xd5c30a8659001e 0x56a007c4bb088e)) (q (w 0xa5c00780a30886 0xa04173812b0d4e 0x27e44588763002a 0x240448286771262) (w 0x163c386870b0e2a 0x4c2108507005e 0x260028009000e 0x1ba009c48715f9))) (q (q (w 0x5620c80710176 0x14a429f89770401 0x21ba00bc8150092 0xb0400b85290306) (w 0x1a343738a0f110a 0x163438687131202 0x29c401788151026 0x163438689051162)) (q (w 0x25440264017943e 0x203c22084430076 0x23c2a580148033 0xa142108018802b) (w 0x204a00cc02f0506 0x6e2c6870d161a 0x6a00ac4b70029 0x1c2c49888130032)))))))) (q (q (q (w 0x2404497871513f2 0x1c004858d0e1a 0x10843cf4019800a 0x12f400780a30886) (w 0xb9c5388b95052e 0x27e449780190502 0x240448286771262 0x1634386870b0e2a)) (q (w 0x1401780170a0e 0x6f2004c009000e 0x3e004800714e2 0x121c20b83ab07a1) (w 0x13242af84490a4a 0x3c00084bb0d7e 0xbec02782cb040e 0x19dc017803d006a))) (q (w 0x241414a819f034a 0x1c0de828105ce 0x11ca007c0050012 0x69c01285430162) (w 0xe4054803d00f6 0x26ec2ef8472802f 0x2bcc01e80170222 0x178072)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704457315),(1,2080894),(2,2080981),(3,1745083),(4,1745017),(5,846780910995311342739739869188),(6,12618721491328188047447),(7,229263678283958),(8,213880648228942),(9,23623065677),(10,61151749790263942996431774132170227716),(11,4036919500520018278695304756511217044418822178),(15,15436021862),(16,10201530392),(17,60149798141751235799932432834730622980),(18,14500744182779632386066),(19,140203236450487),(21,1736824),(23,2089050),(24,14362280022),(25,13422755912),(26,12214796342),(27,1058472919515340958),(28,15704457322),(29,23623065629),(30,983045),(31,11275272232),(33,824250549083619368),(34,145138219417609),(39,11585393013795148234778),(46,1040442027123482777),(47,1490949),(49,1071983719874207913),(51,130857655820461),(54,8781713157801966272602),(55,106388423956461716366524420),(60,1058449279075721306),(63,1148544912935313583),(64,93701933902115864058200085),(65,77077802709075818184138935),(68,8633913996090372767782),(69,12986917698343467884548),(70,1148547113099509926),(72,3431504268160309379076),(73,111234162322244227540828164),(74,36574101684451539583303684),(80,13020446739),(83,1396149973036474387),(84,15704457325),(85,8120975415),(86,1148544913002455223),(87,544989435545411616),(90,36573991022004244882980868),(97,1787965339372634116),(98,170428262178838),(112,1148544913539522743),(122,1153061708111863994),(142,1745058),(151,856682013125904759553542963218),(180,117278940169720461420494852),(216,1747438439814627332),(222,12483231802),(224,10847144907794660253730),(249,1769956437951479812),(267,252559716987521837669936152580),(275,8633932013241286017178),(279,1148547111958536367),(280,23622918169),(284,128452353101016640017219620),(286,1400997),(289,11585415498807734845482),(297,1783467236833591300),(324,213860246470686),(326,7896062248093545185435),(329,215509513912350),(340,1751936541212688388),(374,169328750338073),(392,109411771653782902739001379),(440,215511728971806),(442,122609909481623),(447,1071983719337189542),(448,140203773485214),(449,963883583378350274),(471,264946674236686412472698241028),(500,1657521482702315599),(503,2988579729715075710980),(517,193520154042445),(546,1071983718397567145),(547,213861655527428),(563,56826565841000196995517915490515304452),(573,8121049143),(586,441386852302643238),(587,2878034376010418585604),(625,213312570884100),(694,202317388111919),(754,8121049124),(758,3547457),(762,3252489),(786,122608902586519),(788,3186971),(792,28454961202),(794,28723396658),(797,3514715),(801,3285287),(806,3481929),(826,3383611),(827,3416379),(829,3383643),(838,3416411),(851,27985199154),(874,3449189),(883,3416427),(884,3481963),(900,1441184870067265577),(904,20670013481),(924,15906726044),(939,1071985916682657955),(945,23893278765),(989,130857655681180),(998,8120975419),(1077,3383607),(1087,3481957),(1089,1148548761293119647),(1090,3481959),(1119,8523817067),(1123,3137657),(1129,3481897),(1139,25636626487),(1152,3416421),(1153,8523817070),(1154,3416373),(1165,1071984270166646953),(1168,196819964190790),(1173,169328481959956),(1176,3383639),(1200,175925820317728),(1208,170427993604118),(1210,15436775523),(1215,202317387923497),(1218,175926021685273),(1220,25636626491),(1237,66523809259540),(1256,636372817165024375201051394201),(1268,229263611166770),(1274,13135541006139197554724),(1276,3514721),(1287,3481969),(1290,22952861783),(1301,170428262178854),(1315,1148547113099706558),(1320,15705210989),(1363,193520154026057),(1373,24696963149),(1377,21475319839),(1385,23891599405),(1395,126458065313903),(1399,23622950944),(1401,190221618995229),(1411,175926021677097),(1427,117661368910023),(1433,175926021685295),(1442,3416099),(1444,59380205125682),(1469,162730472685604),(1482,20669939757),(1488,21475344413),(1519,127008559980710),(1528,14228455461),(1533,14228717649),(1545,27716763707)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x5c03a85450045 0x2bcc01e80a90072 0x81c1214017805e 0x4740318197148e) (w 0x400b40198abe 0x67c00780430032 0xa5401f8199034a 0x19dc34686e70e22)) (q (w 0xb9c1408901120a 0x140048007037a 0x29c233400f89aa 0xbec01e80310112) (w 0x67c21081bd006a 0xb9c1408297052a 0xa4a00dc4d5037a 0x150c088801d804a))) (q (q (w 0x1ba433a8023009e 0x6c331865d10fe 0xb9c01e80a90072 0x9e40de803505f6) (w 0x190c30d401b84ee 0xd424a80810382 0xa0414b8295033e 0x169c4e8402389aa)) (q (w 0x424103851f0f76 0x197433a804f0596 0x6c07a855f0046 0x2e840b7802104ee) (w 0x1c244b08985065a 0xa04017803505f6 0x2b0c357866b05ce 0x1c0de800f0d06)))) (q (q (q (w 0x22a00dc009000a 0x1742bd80330a86 0xcb45d0802107de 0xe4054803d130a) (w 0x150c04884b08047 0x962c1857b0656 0xcc176805d0041 0x8601e841907de)) (q (w 0x2a401e80250045 0xfc56180210072 0xb9c14a81a50e22 0xbf459940238502) (w 0x5a41f38288804b 0x13ec36a83470706 0x64046891b0cf2 0x69401080230abe))) (q (q (w 0xa5401f80430332 0xa0401e802f0e22 0x942108ac309aa 0xc42010c1bd05ce) (w 0x2bcc01e8017075e 0x5e01c80a9005e 0x69413c82090471 0xb9c0548039002e)) (q (w 0x6200bc6e910fe 0x6640d1803f0086 0x8e26a81bd0502 0x13ec11e8b270a49) (w 0x73c48d8019011a 0x662af84210502 0x291c5ef83750569 0x2c1c5bd82f9035a))))) (q (q (q (q (w 0x5c0118019007e 0x198c32e86750cf6 0x6c21080250042 0x1bc4362864905ce) (w 0x6f400786831586 0x5e0048005000e 0x85c06c84210061 0xd438480c51456)) (q (w 0xb9c01284d5007a 0x28540464019837a 0x6e01884d50086 0x291c04686250569) (w 0x2c1c5bd82f9035a 0x1084117801b0346 0x425e84bb0032 0x19ac34186af002e))) (q (q (w 0x240de800f0c92 0x11ba000c005000e 0x160c0488497078a 0x1bc436e8b4907d2) (w 0x12dc31a863b0d4e 0xdc41b78920801f 0x14cc27181f30512 0x2bcc56983ef001e)) (q (w 0x18ec43f8ac3004a 0x18d431886830dba 0xa0401e80310d4e 0x108400f84b705ce) (w 0x1400381bd005e 0x30a000c0090002 0x1ce403640058506 0x2645f882e800f)))) (q (q (q (w 0x3e3f58bf116f5 0x2200bc37d09e9 0xaa004c0030002 0x2600480198002) (w 0x24c00382f500f1 0x19c2a7854d0ea2 0x4434740078a7a 0x464bf841713ea)) (q (w 0x44299857300dd 0x11143f58bf10ec6 0x239c3fe80071036 0x241450789f9101a) (w 0x1c4c38a89891202 0x14f43a8858b0e1a 0x3a003c54f0a9a 0x1c0044011835a))) (q (q (w 0x4400b40078006 0x16dc00080068013 0xc57388c70006 0x6400189030002) (w 0xb3408882168007 0x28ac14380250e12 0x2032003c2e705f6 0x1ff2008c9750f9a)) (q (w 0x5e000882f08f6 0x2e01d80130015 0x24ac02284c90725 0x282009c27f1356) (w 0x25c43ab81ad06fe 0x4c05380a305f2 0x94c11884470bea 0x4e13f8b950362)))))) (q (q (q (q (w 0x4a004c0370011 0x20a4389864d154e 0x241413f8b950016 0x24c438a89f90e1a) (w 0x2fec2c7870b10d6 0x122425a40139036 0x245fd801302ee 0x157c38988d31106)) (q (w 0x9fc5ca800b1052 0x1c544fc870d120a 0xbc2c7870b1262 0x24003880c8013) (w 0xbc3538b450976 0x1c2c435870d0cee 0x13542c787170bda 0x1e02f87fd04fe))) (q (q (w 0x1c3fe89750155 0x1e0018001002e 0x1fc146800d044d 0x9c18b81cf1052) (w 0x304c2f2880d17e2 0x26498882f0972 0x2e0d681cf001d 0x20a405680e1148d)) (q (w 0x2c046835f0882 0x24c438988d30012 0x4001858f0e16 0x294405a4009800e) (w 0x27a2005c751105e 0xdb455d8253000a 0xbc220803b012a 0x1d8c41689750ea2)))) (q (q (q (w 0x11ca002c9051202 0xdc408989210676 0x6c40f986290552 0x1c4c442870d0d1a) (w 0x102c2b6801c801b 0x283c480800d0a66 0x2d1438a89f90e26 0xce4097400d8e1a)) (q (w 0x6c417282a9065e 0xe040578aef0106 0x52c03a807702e6 0x1a9c3e68285001a) (w 0x17b43468b450022 0x20a400589750e2e 0x24143b18015000a 0x24043268751105a))) (q (q (w 0x24c438a89f9005e 0x1c4c50788850e16 0x1c004858f0e1a 0xbc01d80010006) (w 0x163c38a89f90006 0x32 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h32 h42 h44 h47 h48 h50 h52 h56 h58 h59 h61 h64 h90 h105 h114 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108301 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4068,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1001,(R u71 Z2002 71),Z3376⟩,⟨(R u71 Z308 71),(R u57 (R u26 Z1223 26) 57),(R u105 Z2320 105),Z3614⟩,⟨Z576,(R u32 Z1538 32),(R (R Z2695 u114 114) u120 120),Z3837⟩,⟨Z792,Z1789,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3952⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4107,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1045,(R u121 (R u105 Z2093 105) 121),Z3434⟩,⟨Z368,Z1334,(R Z2429 u112 112),Z3656⟩,⟨Z625,(R Z1581 u96 96),(R Z2750 u125 125),Z3881⟩,⟨(R u26 Z856 26),Z1847,(R (R Z3101 u122 122) u123 123),Z3979⟩⟩,⟨⟨⟨Z141,Z4135,Z141,Z141⟩,(R u70 Z1093 70),(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3501⟩,⟨(R Z443 u42 42),(R (R Z1423 u90 90) u96 96),(R u57 Z2502 57),Z3756⟩,⟨(R u70 Z670 70),(R u65 Z1673 65),(R u56 Z2808 56),Z3905⟩,⟨Z921,(R Z1904 u69 69),(R (R (R Z3237 u47 47) u59 59) u61 61),Z4004⟩⟩,⟨⟨(R u70 Z274 70),(R u71 Z1139 71),Z2264,Z3566⟩,⟨Z516,(R (R Z1479 u89 89) u125 125),(R (R Z2618 u52 52) u59 59),Z3789⟩,⟨(R u71 Z723 71),Z1748,Z2844,Z3929⟩,⟨Z950,(R u70 Z1950 70),Z3327,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4076,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1013,Z2011,Z3384⟩,⟨(R u71 Z312 71),(R u57 Z1231 57),(R u48 Z2333 48),Z3618⟩,⟨Z580,(R u32 Z1543 32),Z2701,Z3854⟩,⟨(R u1 Z802 1),Z1800,Z3052,(R Z3958 u42 42)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4113 u42 42),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1054 u69 69),(R u121 (R u105 Z2102 105) 121),Z3441⟩,⟨(R u1 Z379 1),(R (R Z1346 u28 28) u59 59),(R Z2433 u112 112),Z3683⟩,⟨Z633,(R u32 Z1590 32),(R u56 (R u50 Z2754 50) 56),Z3885⟩,⟨(R (R Z896 u90 90) u114 114),Z1851,(R u126 Z3199 126),Z3985⟩⟩,⟨⟨⟨Z164,Z4155,Z164,Z164⟩,(R u70 Z1102 70),(R u105 Z2197 105),Z3509⟩,⟨(R Z472 u90 90),Z1449,(R u50 Z2551 50),Z3761⟩,⟨Z682,(R u105 (R u65 Z1684 65) 105),(R u56 Z2812 56),Z3911⟩,⟨Z928,(R u6 Z1920 6),(R (R Z3260 u123 123) u125 125),Z4010⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1148 71),(R Z2271 u112 112),Z3572⟩,⟨Z526,(R u32 Z1483 32),Z2630,Z3806⟩,⟨(R u71 Z730 71),Z1754,Z2849,Z3937⟩,⟨(R (R Z973 u28 28) u52 52),(R u7 Z1965 7),Z3335,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4081,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1027 u5 5),(R u56 (R u48 Z2019 48) 56),Z3390⟩,⟨(R u7 (R u6 Z316 6) 7),(R u26 Z1277 26),(R u126 Z2372 126),Z3633⟩,⟨Z599,Z1560,(R Z2724 u61 61),Z3861⟩,⟨(R u65 Z821 65),(R (R Z1824 u44 44) u52 52),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4120 u42 42),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1069 6),(R u121 (R u105 Z2109 105) 121),Z3452⟩,⟨(R u65 Z399 65),(R (R Z1371 u89 89) u123 123),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3719⟩,⟨(R u6 Z644 6),(R (R u32 Z1611 32) u64 64),(R u50 Z2760 50),Z3897⟩,⟨Z903,Z1869,(R u126 (R (R Z3207 u122 122) u125 125) 126),Z3991⟩⟩,⟨⟨⟨Z190,Z4166,Z190,Z190⟩,(R u7 Z1116 7),(R u105 Z2209 105),Z3515⟩,⟨Z481,(R Z1454 u61 61),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3775⟩,⟨(R u7 Z697 7),(R u50 Z1705 50),Z2817,(R Z3917 u42 42)⟩,⟨Z935,Z1926,Z3317,Z4017⟩⟩,⟨⟨(R u7 Z286 7),(R u71 Z1155 71),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3578⟩,⟨(R (R Z551 u28 28) u44 44),(R u32 (R u26 Z1493 26) 32),(R (R Z2644 u113 113) u123 123),Z3827⟩,⟨(R u32 Z745 32),Z1768,(R Z2857 u120 120),Z3942⟩,⟨Z985,(R u7 Z1977 7),Z3351,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4089,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1037,(R u56 (R u48 Z2028 48) 56),Z3415⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R (R u26 Z1293 26) u28 28) u58 58),Z2422,Z3645⟩,⟨Z610,Z1575,Z2730,Z3866⟩,⟨Z845,Z1832,Z3097,Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4127,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1079,(R u105 Z2148 105),Z3462⟩,⟨(R u105 (R u65 Z412 65) 105),Z1410,(R u57 (R u50 Z2493 50) 57),Z3733⟩,⟨(R u6 Z653 6),(R u1 Z1647 1),(R u126 Z2788 126),Z3901⟩,⟨Z911,Z1892,(R (R (R Z3233 u59 59) u61 61) u64 64),Z3995⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u7 Z1124 7),Z2253,Z3524⟩,⟨Z490,Z1468,Z2610,Z3783⟩,⟨(R u71 Z714 71),Z1730,Z2823,Z3921⟩,⟨Z945,(R u70 Z1941 70),Z3321,Z4022⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u56 (R u32 Z1178 32) 56),(R u105 Z2309 105),Z3593⟩,⟨Z562,Z1534,Z2682,Z3831⟩,⟨(R u48 (R u32 Z758 32) 48),Z1777,(R u56 Z2875 56),Z3946⟩,⟨Z992,(R u71 Z1994 71),Z3359,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4071,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1002,(R u71 Z2003 71),Z3378⟩,⟨(R u71 Z309 71),(R u57 (R u26 Z1225 26) 57),(R Z2326 u125 125),Z3615⟩,⟨Z577,(R u32 Z1539 32),(R (R Z2696 u114 114) u120 120),Z3839⟩,⟨(R u1 Z795 1),Z1794,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3955⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4108,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1048,(R u121 (R u105 Z2096 105) 121),Z3436⟩,⟨(R u1 Z370 1),Z1339,(R Z2430 u112 112),Z3661⟩,⟨(R Z627 u69 69),(R Z1584 u96 96),(R (R Z2751 u113 113) u125 125),Z3882⟩,⟨(R u50 (R u26 Z860 26) 50),Z1848,(R (R Z3102 u122 122) u123 123),Z3980⟩⟩,⟨⟨⟨Z161,Z4137,Z161,Z161⟩,(R u70 Z1095 70),(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3503⟩,⟨Z460,(R (R Z1427 u90 90) u96 96),(R u57 Z2503 57),Z3758⟩,⟨(R u70 Z674 70),(R u105 (R u65 Z1675 65) 105),(R u56 Z2809 56),Z3906⟩,⟨Z923,Z1905,Z3246,Z4005⟩⟩,⟨⟨(R u70 Z275 70),(R u71 Z1142 71),Z2265,Z3568⟩,⟨Z519,(R (R Z1480 u89 89) u125 125),(R Z2620 u59 59),Z3791⟩,⟨(R u71 Z726 71),Z1749,Z2845,Z3930⟩,⟨Z951,(R u70 Z1951 70),Z3328,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4078,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,(R u48 Z2013 48),Z3385⟩,⟨(R u71 Z313 71),(R u57 Z1232 57),(R u126 Z2361 126),Z3619⟩,⟨Z581,(R u32 Z1544 32),Z2703,Z3858⟩,⟨(R u1 Z804 1),Z1803,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3959⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4114 u42 42),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1057,(R u121 (R u105 Z2104 105) 121),Z3443⟩,⟨(R u1 Z382 1),Z1353,(R u48 Z2450 48),Z3686⟩,⟨(R u6 Z635 6),(R u32 Z1595 32),(R u56 Z2756 56),Z3886⟩,⟨(R (R Z897 u90 90) u114 114),Z1852,(R u126 Z3200 126),Z3986⟩⟩,⟨⟨⟨Z187,Z4157,Z187,Z187⟩,(R u70 Z1103 70),(R u105 Z2200 105),Z3510⟩,⟨Z474,(R Z1450 u61 61),(R u50 Z2560 50),Z3762⟩,⟨Z686,Z1693,(R u56 Z2813 56),Z3912⟩,⟨Z929,(R u6 Z1923 6),(R (R Z3263 u123 123) u125 125),Z4013⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1150 71),(R Z2272 u112 112),Z3574⟩,⟨Z527,(R u32 Z1484 32),Z2639,Z3823⟩,⟨(R u71 Z732 71),Z1757,Z2850,Z3938⟩,⟨(R (R Z975 u28 28) u52 52),(R u7 Z1968 7),Z3337,(R Z4037 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,(R u48 Z2022 48),Z3408⟩,⟨(R u7 (R u6 Z317 6) 7),(R u26 Z1286 26),(R u126 Z2374 126),Z3641⟩,⟨(R Z601 u5 5),Z1571,(R Z2725 u61 61),Z3862⟩,⟨(R u65 Z824 65),(R (R Z1825 u44 44) u52 52),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4122 u42 42),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1071 6),(R u105 Z2112 105),Z3454⟩,⟨(R u105 (R u65 Z403 65) 105),(R (R Z1372 u89 89) u123 123),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3721⟩,⟨(R u6 Z647 6),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u56 (R u50 Z2765 50) 56),Z3898⟩,⟨Z905,(R Z1874 u5 5),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z3992⟩⟩,⟨⟨(R u6 Z255 6),(R u7 Z1118 7),Z2214,Z3517⟩,⟨Z484,Z1456,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3776⟩,⟨(R u7 Z700 7),(R Z1715 u42 42),Z2819,(R Z3918 u42 42)⟩,⟨Z937,(R u70 Z1935 70),Z3318,Z4018⟩⟩,⟨⟨(R u7 Z287 7),(R u71 Z1156 71),(R (R (R Z2302 u41 41) u47 47) u61 61),Z3579⟩,⟨(R (R Z552 u28 28) u44 44),(R u126 Z1516 126),(R Z2645 u123 123),Z3828⟩,⟨(R u48 (R u32 Z749 32) 48),Z1769,(R u56 Z2862 56),Z3943⟩,⟨Z986,(R Z1979 u47 47),Z3352,Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4102 u42 42),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1039,Z2038,Z3417⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R u26 Z1294 26) u58 58),Z2424,Z3651⟩,⟨Z616,Z1576,Z2742,Z3868⟩,⟨(R u26 Z847 26),Z1833,Z3098,Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4129,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1086 70),Z2161,Z3467⟩,⟨Z421,Z1411,(R u57 (R u50 Z2496 50) 57),Z3735⟩,⟨Z656,(R u1 Z1653 1),(R (R Z2802 u114 114) u120 120),Z3902⟩,⟨Z913,Z1895,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z3996⟩⟩,⟨⟨(R u70 Z271 70),(R u7 Z1127 7),Z2257,Z3531⟩,⟨Z493,(R (R Z1476 u89 89) u125 125),Z2613,Z3784⟩,⟨(R u71 Z717 71),(R Z1742 u114 114),Z2824,Z3922⟩,⟨Z947,(R u70 Z1944 70),Z3322,Z4023⟩⟩,⟨⟨(R u71 Z301 71),(R u56 (R u32 Z1181 32) 56),Z2311,Z3596⟩,⟨Z567,(R u32 Z1535 32),Z2683,Z3832⟩,⟨(R (R Z789 u96 96) u112 112),Z1778,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3949⟩,⟨Z998,(R u71 Z1997 71),Z3372,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4072,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1003,(R u71 Z2004 71),Z3380⟩,⟨(R u71 Z310 71),(R u57 (R u26 Z1226 26) 57),Z2329,Z3616⟩,⟨Z578,(R u32 Z1540 32),(R (R Z2699 u114 114) u120 120),Z3840⟩,⟨(R u1 Z798 1),Z1798,(R u57 Z2927 57),Z3956⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4110,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1051 u69 69),(R u121 (R u105 Z2098 105) 121),Z3437⟩,⟨(R u1 Z373 1),(R (R Z1344 u28 28) u59 59),(R Z2431 u112 112),Z3663⟩,⟨(R Z628 u69 69),(R Z1585 u96 96),(R (R Z2752 u113 113) u125 125),Z3883⟩,⟨(R u50 (R u26 Z863 26) 50),Z1849,(R Z3103 u123 123),Z3981⟩⟩,⟨⟨⟨Z162,Z4139,Z162,Z162⟩,(R u70 Z1097 70),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3505⟩,⟨(R Z468 u90 90),Z1428,(R u57 Z2505 57),Z3759⟩,⟨(R u70 Z677 70),(R u65 Z1679 65),(R u56 Z2810 56),Z3909⟩,⟨Z924,(R u6 Z1912 6),(R (R Z3258 u123 123) u125 125),Z4006⟩⟩,⟨⟨(R u70 Z276 70),(R u71 Z1144 71),Z2269,Z3569⟩,⟨Z522,Z1481,Z2626,Z3792⟩,⟨(R u71 Z727 71),Z1751,Z2846,Z3933⟩,⟨Z952,Z1952,Z3331,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4079 u42 42),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,(R u56 Z2014 56),Z3386⟩,⟨(R u71 (R Z314 u69 69) 71),(R u57 Z1234 57),(R u126 Z2363 126),Z3620⟩,⟨Z590,Z1547,(R Z2721 u61 61),Z3859⟩,⟨(R u1 Z806 1),Z1812,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3960⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4117 u42 42),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1060 6),(R u121 (R u105 Z2106 105) 121),Z3445⟩,⟨(R Z391 u41 41),Z1365,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3716⟩,⟨(R u6 Z638 6),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u56 Z2757 56),Z3895⟩,⟨Z898,Z1860,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z3987⟩⟩,⟨⟨⟨Z188,Z4159,Z188,Z188⟩,Z1110,Z2201,Z3512⟩,⟨Z478,(R Z1451 u61 61),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3763⟩,⟨(R u7 Z688 7),(R u50 Z1696 50),(R u56 Z2814 56),Z3915⟩,⟨Z931,(R u6 Z1924 6),(R u126 Z3291 126),Z4014⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u71 Z1152 71),Z2276,Z3575⟩,⟨Z529,(R u26 Z1487 26),(R (R Z2641 u113 113) u123 123),Z3825⟩,⟨Z735,Z1760,(R Z2855 u120 120),Z3940⟩,⟨(R (R Z977 u28 28) u52 52),(R u7 Z1971 7),Z3339,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4085,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,(R u56 Z2023 56),Z3412⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R (R u26 Z1291 26) u28 28) u58 58),(R Z2377 u112 112),Z3642⟩,⟨(R Z602 u5 5),Z1572,(R Z2726 u61 61),Z3863⟩,⟨(R u65 Z830 65),Z1828,Z3095,Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4123,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1073 6),(R u105 Z2144 105),Z3456⟩,⟨(R u65 Z405 65),(R (R Z1374 u89 89) u123 123),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3722⟩,⟨(R u6 Z648 6),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u56 (R u50 Z2766 50) 56),Z3899⟩,⟨Z907,Z1881,Z3211,(R Z3993 u42 42)⟩⟩,⟨⟨(R u6 Z256 6),(R u7 Z1120 7),(R Z2221 u123 123),Z3521⟩,⟨Z486,Z1457,Z2594,Z3778⟩,⟨(R u7 Z703 7),Z1720,Z2820,Z3919⟩,⟨Z939,(R u70 Z1938 70),Z3319,Z4020⟩⟩,⟨⟨(R u7 Z295 7),Z1163,Z2304,Z3589⟩,⟨(R (R Z553 u28 28) u44 44),(R u126 Z1517 126),(R (R Z2646 u113 113) u123 123),Z3829⟩,⟨(R u48 Z752 48),Z1773,(R u56 Z2863 56),Z3944⟩,⟨Z987,(R u71 Z1988 71),Z3353,Z4045⟩⟩⟩,⟨⟨⟨⟨Z35,Z4103,Z35,Z35⟩,Z1041,(R (R Z2061 u112 112) u120 120),Z3432⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R (R u26 Z1295 26) u28 28) u58 58),Z2425,Z3652⟩,⟨Z618,Z1578,(R (R Z2747 u113 113) u125 125),Z3875⟩,⟨(R u50 Z849 50),Z1834,(R (R Z3099 u122 122) u123 123),Z3977⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4131,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1089 70),(R Z2169 u122 122),Z3498⟩,⟨(R u26 Z424 26),Z1421,(R u57 (R u50 Z2497 50) 57),Z3737⟩,⟨(R u70 Z667 70),(R u1 Z1659 1),Z2806,Z3903⟩,⟨Z916,(R Z1900 u69 69),(R (R (R Z3235 u47 47) u61 61) u64 64),Z3998⟩⟩,⟨⟨(R u70 Z272 70),(R u7 Z1129 7),Z2259,Z3563⟩,⟨Z506,(R (R Z1477 u89 89) u125 125),(R (R Z2615 u52 52) u59 59),Z3786⟩,⟨(R u71 Z720 71),(R Z1744 u114 114),Z2832,Z3927⟩,⟨Z948,(R u70 Z1946 70),Z3323,Z4026⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1213 u96 96) u120 120),(R u105 Z2313 105),Z3611⟩,⟨Z574,(R u32 Z1536 32),Z2693,Z3833⟩,⟨(R (R Z790 u96 96) u112 112),Z1780,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3950⟩,⟨Z999,(R u71 Z1999 71),Z3373,(R Z4066 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4074,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1004,Z2005,Z3382⟩,⟨(R u71 Z311 71),(R u57 Z1229 57),(R u48 Z2331 48),Z3617⟩,⟨Z579,(R u32 Z1541 32),Z2700,Z3841⟩,⟨(R u1 Z800 1),Z1799,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R Z3957 u42 42)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4112,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1053 u69 69),(R u121 (R u105 Z2100 105) 121),Z3439⟩,⟨(R u1 Z376 1),(R (R Z1345 u28 28) u59 59),(R Z2432 u112 112),Z3672⟩,⟨(R Z631 u69 69),(R u32 Z1589 32),Z2753,Z3884⟩,⟨Z872,Z1850,(R u126 Z3198 126),Z3982⟩⟩,⟨⟨⟨Z163,Z4153,Z163,Z163⟩,(R u70 Z1100 70),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3508⟩,⟨(R Z471 u90 90),Z1431,(R u50 Z2548 50),Z3760⟩,⟨(R u70 Z679 70),(R u105 (R u65 Z1681 65) 105),(R u56 Z2811 56),Z3910⟩,⟨Z926,(R u6 Z1918 6),(R (R Z3259 u123 123) u125 125),Z4009⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1146 71),(R Z2270 u112 112),Z3570⟩,⟨Z524,(R u32 (R u26 Z1482 26) 32),Z2627,Z3803⟩,⟨(R u71 Z729 71),Z1752,Z2847,Z3934⟩,⟨(R Z972 u28 28),Z1958,Z3333,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4080,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1025 u5 5),(R u48 Z2016 48),Z3388⟩,⟨Z315,(R u26 Z1274 26),(R u126 Z2365 126),Z3632⟩,⟨Z596,Z1553,(R Z2722 u61 61),Z3860⟩,⟨(R u1 Z808 1),(R (R Z1820 u44 44) u52 52),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3962⟩⟩,⟨⟨⟨Z88,(R Z4118 u42 42),Z88,Z88⟩,(R u6 Z1063 6),(R u121 (R u105 Z2107 105) 121),Z3446⟩,⟨(R u65 Z396 65),(R (R Z1370 u89 89) u123 123),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3718⟩,⟨(R u6 Z642 6),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u50 Z2759 50),Z3896⟩,⟨Z902,Z1866,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z3988⟩⟩,⟨⟨⟨Z189,Z4161,Z189,Z189⟩,(R u7 Z1113 7),Z2205,Z3514⟩,⟨Z480,(R Z1453 u61 61),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3764⟩,⟨(R u7 Z691 7),(R u50 Z1699 50),(R u56 Z2815 56),Z3916⟩,⟨Z933,(R u6 Z1925 6),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4015⟩⟩,⟨⟨(R u7 Z285 7),(R u71 Z1153 71),(R (R (R Z2297 u41 41) u47 47) u61 61),Z3577⟩,⟨(R (R Z550 u28 28) u44 44),(R u32 (R u26 Z1492 26) 32),(R (R Z2642 u113 113) u123 123),Z3826⟩,⟨Z739,Z1763,(R Z2856 u120 120),Z3941⟩,⟨Z979,(R u7 Z1974 7),Z3341,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4087,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1035,(R u56 (R u48 Z2025 48) 56),Z3413⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R (R u26 Z1292 26) u28 28) u58 58),Z2420,Z3644⟩,⟨Z609,Z1573,Z2729,Z3864⟩,⟨(R (R Z840 u89 89) u113 113),Z1829,Z3096,Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4126,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1074 6),(R u105 Z2147 105),Z3460⟩,⟨(R u105 (R u65 Z409 65) 105),Z1409,(R u57 (R u50 Z2490 50) 57),Z3724⟩,⟨(R u6 Z651 6),(R u1 Z1644 1),(R u126 Z2787 126),Z3900⟩,⟨Z909,Z1886,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R Z3994 u42 42)⟩⟩,⟨⟨(R u6 Z257 6),(R u7 Z1122 7),Z2252,Z3522⟩,⟨Z487,Z1462,Z2606,Z3780⟩,⟨(R Z709 u47 47),Z1721,Z2821,Z3920⟩,⟨Z942,(R u70 Z1940 70),Z3320,(R Z4021 u42 42)⟩⟩,⟨⟨(R u7 Z296 7),(R u56 (R u32 Z1172 32) 56),(R u105 Z2307 105),Z3591⟩,⟨Z560,(R (R Z1528 u90 90) u96 96),Z2681,Z3830⟩,⟨(R u48 (R u32 Z755 32) 48),Z1775,(R u56 Z2869 56),Z3945⟩,⟨Z991,(R u71 Z1991 71),Z3355,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4104,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1043,(R (R Z2063 u112 112) u120 120),Z3433⟩,⟨(R u71 (R u70 Z345 70) 71),Z1322,Z2427,Z3654⟩,⟨Z622,Z1579,(R (R Z2748 u113 113) u125 125),Z3880⟩,⟨(R u50 (R u26 Z854 26) 50),Z1846,(R (R Z3100 u122 122) u123 123),Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4134,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1091 70),Z2170,Z3500⟩,⟨(R u26 Z433 26),(R (R Z1422 u90 90) u96 96),(R u57 Z2499 57),Z3739⟩,⟨(R u70 Z668 70),(R u65 Z1670 65),(R u56 Z2807 56),Z3904⟩,⟨Z919,(R Z1901 u69 69),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4003⟩⟩,⟨⟨(R u70 Z273 70),(R u7 Z1130 7),Z2263,Z3564⟩,⟨Z510,(R Z1478 u125 125),(R (R Z2616 u52 52) u59 59),Z3787⟩,⟨(R u71 Z721 71),Z1746,Z2843,Z3928⟩,⟨Z949,(R u70 Z1949 70),Z3325,Z4027⟩⟩,⟨⟨(R u71 Z303 71),(R u57 (R u26 Z1220 26) 57),(R u105 Z2315 105),Z3613⟩,⟨Z575,(R u32 Z1537 32),(R (R Z2694 u114 114) u120 120),Z3835⟩,⟨(R (R Z791 u96 96) u112 112),Z1786,(R (R u56 Z2883 56) u64 64),Z3951⟩,⟨Z1000,(R u71 Z2000 71),Z3375,Z4067⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
