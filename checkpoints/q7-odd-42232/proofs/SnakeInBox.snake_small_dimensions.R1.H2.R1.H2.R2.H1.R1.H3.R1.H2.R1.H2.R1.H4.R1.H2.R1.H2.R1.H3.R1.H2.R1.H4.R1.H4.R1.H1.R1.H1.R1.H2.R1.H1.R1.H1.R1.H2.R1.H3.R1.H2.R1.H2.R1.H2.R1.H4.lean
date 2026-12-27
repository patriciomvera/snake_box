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
private def s2108574 : Store4 := (node (node (node (node (node (lf 141839281733636) (lf 3154468903) (lf 14832853149) (lf 3506535)) (node (lf 1187977) (lf 105016045559987) (lf 131407546245323) (lf 11274616839)) (node (lf 12684861589) (lf 1017924579749298371) (lf 136904835801273) (lf 128655075131446)) (node (lf 127005875364007) (lf 15906513101) (lf 3375401) (lf 127005875364007))) (node (node (lf 1122437) (lf 401455) (lf 193520221159456) (lf 3252619)) (node (lf 1237015) (lf 4094124061) (lf 893005) (lf 16644104312)) (node (lf 2214846489) (lf 127008023060679) (lf 25636626494) (lf 1786070)) (node (lf 128105521160357) (lf 14966972615) (lf 3408183) (lf 128105521160357))) (node (node (lf 79791760605864921497911300) (lf 20669825044) (lf 196819964190758) (lf 3506559)) (node (lf 1261025489527685128) (lf 8523341871) (lf 69826438291503) (lf 1786001)) (node (lf 15235080355) (lf 128107668906183) (lf 3187075) (lf 15235080355)) (node (lf 129204361732267) (lf 6241689621) (lf 3375433) (lf 129204361732267))) (node (node (lf 9961593105864873607174) (lf 855784546461073558) (lf 1071983720075411622) (lf 1753093)) (node (lf 120409073901723) (lf 1144019321196298398) (lf 7315529777) (lf 136349643374616)) (node (lf 56627600613411) (lf 120410416439491) (lf 3293453) (lf 56627600613411)) (node (lf 7315234853) (lf 119311374549144) (lf 3408225) (lf 7315234853)))) (node (node (node (lf 1204359) (lf 11879702699) (lf 122610245099679) (lf 3441003)) (node (lf 10134659219) (lf 105015911276715) (lf 131407411765419) (lf 12482723847)) (node (lf 2214846487) (lf 918844288368394372) (lf 136904768684216) (lf 14362820666)) (node (lf 1384489) (lf 8707854109071898132676) (lf 3522857) (lf 1384489))) (node (node (lf 73735) (lf 97318524526761) (lf 15772442819) (lf 3449251)) (node (lf 118207768879251) (lf 499741) (lf 130307833036972) (lf 10201735192)) (node (lf 270361) (lf 127008023109831) (lf 141304358887647) (lf 17047404670)) (node (lf 6789194545579406164104) (lf 1712209) (lf 3359035) (lf 6789194545579406164104))) (node (node (lf 7379454313395251101828) (lf 170428463505446) (lf 131407277777123) (lf 1187845)) (node (lf 119309428007063) (lf 69823216705567) (lf 140203773485263) (lf 16643981329)) (node (lf 2751766563) (lf 128106595131529) (lf 3293443) (lf 2751766563)) (node (lf 102816082649251) (lf 119311441649815) (lf 3490121) (lf 102816082649251))) (node (node (lf 1302663) (lf 136901614182553) (lf 136904835670185) (lf 15435874309)) (node (lf 1286173) (lf 4228259873) (lf 202317387923504) (lf 109962437656616)) (node (lf 56628540137507) (lf 1053955576194228418) (lf 3211543) (lf 56628540137507)) (node (lf 12684992683) (lf 122610379350171) (lf 3514795) (lf 12684992683)))) (node (node (node (lf 1597587) (lf 11745452199) (lf 140202699579551) (lf 3285391)) (node (lf 12013756563) (lf 855787295844221098) (lf 1071986469458493610) (lf 1753095)) (node (lf 10671579287) (lf 1630279) (lf 17248788669) (lf 136351925076026)) (node (lf 1333088032240467976) (lf 7449731143) (lf 3359023) (lf 1333088032240467976))) (node (node (lf 1122439) (lf 12282388643) (lf 23891640388) (lf 3187075)) (node (lf 118209782145171) (lf 1564735) (lf 7449960527) (lf 12215001142)) (node (lf 2617548835) (lf 8486466157489704943750) (lf 140754603065566) (lf 17047437438)) (node (lf 8560118009301034123400) (lf 663629) (lf 3375425) (lf 8560118009301034123400))) (node (node (lf 1679505) (lf 105015777091735) (lf 131407277777063) (lf 10201636888)) (node (lf 7969822186296669536392) (lf 105015911309471) (lf 1144045712696983758) (lf 92369177608216)) (node (lf 3020234789) (lf 8560262138234951729288) (lf 3514795) (lf 3020234789)) (node (lf 837765199746654370) (lf 118761685827734) (lf 3244363) (lf 837765199746654370))) (node (node (lf 1695903) (lf 136351858360472) (lf 136355079848104) (lf 16643981317)) (node (lf 6241361941) (lf 175926021586976) (lf 3080313) (lf 128654135607336)) (node (lf 100616656707747) (lf 7315497029) (lf 3424537) (lf 100616656707747)) (node (lf 15906250925) (lf 122060556427418) (lf 3424613) (lf 15906250925)))) (node (node (node (lf 73733) (lf 16040452263) (lf 6241787937) (lf 3457393)) (node (lf 204821) (lf 855786745484361882) (lf 893035) (lf 15435874311)) (node (lf 14966579351) (lf 118210990497987) (lf 15839494332) (lf 126457259802696)) (node (lf 101716168335497) (lf 16040730831) (lf 3473717) (lf 101716168335497))) (node (node (lf 1122313) (lf 837769598262853778) (lf 195720318058532) (lf 3383707)) (node (lf 7896026205551422750854) (lf 8523341883) (lf 7449927727) (lf 13422960712)) (node (lf 12013838499) (lf 1477220814650114056) (lf 140203706269886) (lf 136355146301546)) (node (lf 58827831861283) (lf 114912656949392) (lf 3522881) (lf 58827831861283))) (node (node (lf 1417373) (lf 855785096552530086) (lf 1071984270166999238) (lf 12214902838)) (node (lf 32437673631771) (lf 140200551833775) (lf 1144045712428351662) (lf 14362542104)) (node (lf 92370051022980) (lf 181424653697099) (lf 3227913) (lf 92370051022980)) (node (lf 3020251173) (lf 119311441666201) (lf 3473749) (lf 3020251173))) (node (node (lf 139273) (lf 1414164371881812010) (lf 13355938164705535279146) (lf 1187847)) (node (lf 12684861595) (lf 15235326147) (lf 3080313) (lf 109963377180726)) (node (lf 127005875314855) (lf 14832738507) (lf 3244315) (lf 127005875314855)) (node (lf 1433647) (lf 1810525) (lf 3359079) (lf 1433647))))) (node (node (node (node (lf 1204357) (lf 7449468967) (lf 121510666272924) (lf 3539303)) (node (lf 1319057) (lf 105016045559963) (lf 130307900334283) (lf 11275395112)) (node (lf 14832607389) (lf 1613893) (lf 140754200363224) (lf 136351656640566)) (node (lf 6715398561535624495238) (lf 14832738501) (lf 3424553) (lf 6715398561535624495238))) (node (node (lf 1220741) (lf 3288703017) (lf 15772475619) (lf 3375481)) (node (lf 30238650343447) (lf 4094124077) (lf 892973) (lf 17046683655)) (node (lf 270367) (lf 118211393151171) (lf 210015244632126) (lf 15436791910)) (node (lf 128104447385737) (lf 16040714439) (lf 3424567) (lf 128104447385737))) (node (node (lf 110512261243017) (lf 169328817504276) (lf 1612349146650951718) (lf 3539327)) (node (lf 1261025489527668744) (lf 8523341855) (lf 140203773485287) (lf 15435874321)) (node (lf 15235113123) (lf 119310502125705) (lf 3195139) (lf 15235113123)) (node (lf 102815948431523) (lf 186923151294484) (lf 3408201) (lf 102815948431523))) (node (node (lf 1302673) (lf 101717107875993) (lf 136904835915977) (lf 1753221)) (node (lf 120409073868947) (lf 1144019321196232862) (lf 202317522370640) (lf 139648178307096)) (node (lf 30239724216359) (lf 129207314800843) (lf 3162383) (lf 30239724216359)) (node (lf 7315365933) (lf 136354006220952) (lf 3440993) (lf 7315365933)))) (node (node (node (lf 1335431) (lf 11879702695) (lf 140202699612367) (lf 3457387)) (node (lf 10403094675) (lf 105015911276699) (lf 129207851638955) (lf 12483354682)) (node (lf 4228112407) (lf 109964384813188) (lf 1153058409375531192) (lf 14631256122)) (node (lf 26940786663461) (lf 1695823) (lf 3162411) (lf 26940786663461))) (node (node (lf 188423) (lf 97318457409680) (lf 15772442787) (lf 3473785)) (node (lf 118208171548823) (lf 12685107373) (lf 1957999) (lf 11274616849)) (node (lf 88521290514576) (lf 7896134315035445444742) (lf 141304358887615) (lf 15436824678)) (node (lf 8560118009301034123428) (lf 5436465225) (lf 3391803) (lf 8560118009301034123428))) (node (node (lf 9887797121271134814212) (lf 170428463505430) (lf 128108608643271) (lf 1089553)) (node (lf 119309428007049) (lf 69823216672815) (lf 140203773485231) (lf 16644186232)) (node (lf 2751766563) (lf 8560262142083443769540) (lf 3416479) (lf 2751766563)) (node (lf 129204361715875) (lf 122609976533143) (lf 3539273) (lf 129204361715875))) (node (node (lf 1433735) (lf 101717040758936) (lf 136355080093896) (lf 15436128358)) (node (lf 1946378261) (lf 175926021685296) (lf 1859763) (lf 14362673192)) (node (lf 56628540203047) (lf 1679437) (lf 3227927) (lf 56628540203047)) (node (lf 15906218155) (lf 121510733373595) (lf 3539297) (lf 15906218155)))) (node (node (node (lf 1597603) (lf 12819226795) (lf 1004422578034032798) (lf 3375473)) (node (lf 801725406134829203) (lf 855787295844221082) (lf 1062978719843958954) (lf 1753223)) (node (lf 12819095707) (lf 56630151028807) (lf 17181802716) (lf 139650460008506)) (node (lf 1333091880732508168) (lf 14027448523) (lf 3375413) (lf 1333091880732508168))) (node (node (lf 1237127) (lf 12282388627) (lf 23891640356) (lf 3219847)) (node (lf 118209782210711) (lf 4228341815) (lf 7449960495) (lf 12482723857)) (node (lf 2885984291) (lf 1646665) (lf 140754603065534) (lf 128658296356966)) (node (lf 8560118009301034107016) (lf 663625) (lf 3408193) (lf 8560118009301034107016))) (node (node (lf 1286277) (lf 101717107859607) (lf 128108608413863) (lf 11274616837)) (node (lf 7969822190145161576584) (lf 140200551866551) (lf 1144045712696983726) (lf 100065759117336)) (node (lf 335909) (lf 8560262142083443769480) (lf 3547567) (lf 335909)) (node (lf 1053937981860438178) (lf 999917878962077846) (lf 3375445) (lf 1053937981860438178))) (node (node (lf 1695919) (lf 1531963) (lf 1925227) (lf 16644087928)) (node (lf 85837127663781805736280084) (lf 175925887369248) (lf 3080313) (lf 136350717116456)) (node (lf 127004935774371) (lf 7315628109) (lf 3473689) (lf 127004935774371)) (node (lf 12684992677) (lf 999920078253801626) (lf 3457381) (lf 12684992677)))) (node (node (node (lf 172037) (lf 16040583343) (lf 23623073872) (lf 3482023)) (node (lf 237589) (lf 1548349) (lf 7315742765) (lf 15436144742)) (node (lf 14966841503) (lf 127007083520195) (lf 2089087) (lf 128656283091016)) (node (lf 128105521160359) (lf 13893198023) (lf 3506485) (lf 128105521160359))) (node (node (lf 40134926082057) (lf 4093943829) (lf 1892455) (lf 3408255)) (node (lf 1253401) (lf 4228309039) (lf 8523735119) (lf 1753105)) (node (lf 15235063971) (lf 1477224663142154248) (lf 17249067257) (lf 139653681234026)) (node (lf 10994520702001000833058) (lf 761925) (lf 3547567) (lf 10994520702001000833058))) (node (node (lf 1679517) (lf 855785096552530070) (lf 1071984270166999206) (lf 12482723845)) (node (lf 155033153011739) (lf 140200551833759) (lf 7449976913) (lf 14630977560)) (node (lf 94569074278532) (lf 120410416455883) (lf 3178765) (lf 94569074278532)) (node (lf 3288703013) (lf 136903762043033) (lf 3490133) (lf 3288703013))) (node (node (lf 270353) (lf 1414164371881811994) (lf 1630362445917274154) (lf 1187975)) (node (lf 14832345243) (lf 13624729795) (lf 141303956185305) (lf 14362787894)) (node (lf 100617059360931) (lf 15906480331) (lf 3277083) (lf 100617059360931)) (node (lf 3288719403) (lf 761933) (lf 3408231) (lf 3288719403))))) (node (node (node (node (lf 1335429) (lf 7449600047) (lf 122610245099727) (lf 3359083)) (node (lf 1450129) (lf 103916399648923) (lf 131407411962059) (lf 12214255623)) (node (lf 1302559) (lf 598085) (lf 140754200363192) (lf 139650191573046)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 3457321) (lf 8486285992611741450374))) (node (node (lf 1351813) (lf 401453) (lf 15504007363) (lf 3408249)) (node (lf 1252017190694215686) (lf 4094124061) (lf 15906726093) (lf 17046757502)) (node (lf 2214830105) (lf 127007486173379) (lf 210015244632126) (lf 15705227370)) (node (lf 101716705222793) (lf 16040845519) (lf 3473719) (lf 101716705222793))) (node (node (lf 6198790635083801870468) (lf 169328817504276) (lf 196819494158374) (lf 1089543)) (node (lf 101715094462601) (lf 69823216705591) (lf 131407411994831) (lf 15436226662)) (node (lf 8338730055520019054755) (lf 128107132035269) (lf 3219847) (lf 8338730055520019054755)) (node (lf 129204227498147) (lf 122610110881991) (lf 3424585) (lf 129204227498147))) (node (node (lf 1433745) (lf 136901614297257) (lf 136904835915945) (lf 1785861)) (node (lf 837756402579759250) (lf 1144019320927797406) (lf 202317522370608) (lf 100066832859176)) (node (lf 56628003282983) (lf 129207314768067) (lf 3211535) (lf 56628003282983)) (node (lf 11879686315) (lf 136354006106264) (lf 3473761) (lf 11879686315)))) (node (node (node (lf 1597575) (lf 12819243183) (lf 140202699612319) (lf 3506539)) (node (lf 10403111059) (lf 105015911211163) (lf 1071986469458690250) (lf 13422362631)) (node (lf 10805829787) (lf 112163408068740) (lf 17248919773) (lf 126456320278586)) (node (lf 26940786663433) (lf 5436465223) (lf 3260715) (lf 26940786663433))) (node (node (lf 319495) (lf 97318323159184) (lf 1053968771877191842) (lf 3506553)) (node (lf 118209782161559) (lf 12685107357) (lf 7449960551) (lf 11275477032)) (node (lf 88521290481808) (lf 8486430125394151096454) (lf 141304358756543) (lf 15705260138)) (node (lf 8560081976655523119240) (lf 663631) (lf 3440955) (lf 8560081976655523119240))) (node (node (lf 1286289) (lf 170427993604118) (lf 128108608643239) (lf 1187973)) (node (lf 6789122479188201341064) (lf 69823216672799) (lf 140203773452495) (lf 17046683665)) (node (lf 303139) (lf 7969930299079227113608) (lf 3449251) (lf 303139)) (node (lf 129205167055019) (lf 122060287959238) (lf 3162443) (lf 129205167055019))) (node (node (lf 1695879) (lf 136351858475176) (lf 136355080093864) (lf 15704342533)) (node (lf 4093911069) (lf 175926021685280) (lf 1851570) (lf 14631108648)) (node (lf 88858040197222780681601030) (lf 5167996997) (lf 3375385) (lf 88858040197222780681601030)) (node (lf 11879686309) (lf 122610245001371) (lf 3375461) (lf 11879686309)))) (node (node (node (lf 873787397950718084) (lf 16040452267) (lf 1144036915530023070) (lf 3408241)) (node (lf 1220629) (lf 855787295844155546) (lf 1071985919098699946) (lf 1785863)) (node (lf 14966579355) (lf 1468216364308684806) (lf 17181802684) (lf 14362935368)) (node (lf 1333091880732491784) (lf 14027448519) (lf 3391797) (lf 1333091880732491784))) (node (node (lf 1368199) (lf 12550824099) (lf 23891312676) (lf 3416479)) (node (lf 6715326495144419672198) (lf 4228341807) (lf 8523735143) (lf 12483436602)) (node (lf 2886000675) (lf 44535120453701) (lf 140754602934462) (lf 136354877866086)) (node (lf 1400875) (lf 114912791199888) (lf 3440961) (lf 1400875))) (node (node (lf 1417349) (lf 105015642841239) (lf 131407143526599) (lf 11275378728)) (node (lf 7969822190145161560200) (lf 140200551866543) (lf 1076488969238724782) (lf 102264782405656)) (node (lf 368677) (lf 8560262142083443753096) (lf 3383707) (lf 368677)) (node (lf 1417261) (lf 122060220711062) (lf 3391829) (lf 1417261))) (node (node (lf 927837191354318982) (lf 34638710399019) (lf 1630363545496281162) (lf 17046683653)) (node (lf 10805813403) (lf 13356277955) (lf 3080313) (lf 139649252048936)) (node (lf 100617059377319) (lf 14027432139) (lf 3490073) (lf 100617059377319)) (node (lf 15906349229) (lf 120960977551514) (lf 3506533) (lf 15906349229)))) (node (node (node (lf 303109) (lf 8781505959783715651750) (lf 23623073824) (lf 3506545)) (node (lf 85771907383428) (lf 499771) (lf 7315742797) (lf 15704580202)) (node (lf 8191210140627843104918) (lf 118211393167559) (lf 25636626542) (lf 136352864600136)) (node (lf 128104447402121) (lf 14966972619) (lf 3522869) (lf 128104447402121))) (node (node (lf 79790579942186610048679940) (lf 20670021668) (lf 61029808136231) (lf 3441023)) (node (lf 18143619768341) (lf 4228309023) (lf 8523735087) (lf 1753233)) (node (lf 11476983971) (lf 1477224663142137864) (lf 17249059064) (lf 139654620758136)) (node (lf 10994736874783114616866) (lf 761877) (lf 3162439) (lf 10994736874783114616866))) (node (node (lf 1679533) (lf 828762948696850582) (lf 1044962122311188646) (lf 12483338298)) (node (lf 120407060603027) (lf 860289795624386718) (lf 7449976881) (lf 126454038577176)) (node (lf 94569275629700) (lf 120410282221763) (lf 3195149) (lf 94569275629700)) (node (lf 7315267629) (lf 136903761928345) (lf 3318163) (lf 7315267629))) (node (node (lf 401425) (lf 1414163272302936090) (lf 1630363545428901930) (lf 10200743943)) (node (lf 10805813397) (lf 15235342531) (lf 141303956185273) (lf 14631223350)) (node (lf 127005338427555) (lf 14027432133) (lf 3391773) (lf 127005338427555)) (node (lf 3288719399) (lf 761885) (lf 3424615) (lf 3288719399))))) (node (node (node (node (lf 1597573) (lf 91277957943850287122169894) (lf 140202699612375) (lf 3391851)) (node (lf 1712273) (lf 103916399583387) (lf 131407411962027) (lf 12214919222)) (node (lf 2214846491) (lf 630853) (lf 140754200232120) (lf 109963645616186)) (node (lf 8486322024707295297670) (lf 15906611405) (lf 3506473) (lf 8486322024707295297670))) (node (node (lf 1613957) (lf 401449) (lf 15504007331) (lf 3424633)) (node (lf 100615582834835) (lf 499757) (lf 15906726061) (lf 10200743953)) (node (lf 270365) (lf 127008023044291) (lf 210015244632126) (lf 16644751480)) (node (lf 128104984289417) (lf 8781650092566125297862) (lf 3522871) (lf 128104984289417))) (node (node (lf 7379382255801213173892) (lf 1499191) (lf 1612349146650951718) (lf 1106053)) (node (lf 119307280507017) (lf 69823216705583) (lf 131407411994799) (lf 15704662122)) (node (lf 1351717) (lf 128107668906181) (lf 3227907) (lf 1351717)) (node (lf 129205167038635) (lf 122610110881943) (lf 3457353) (lf 129205167038635))) (node (node (lf 1695889) (lf 136901614297241) (lf 128108608430249) (lf 1785989)) (node (lf 981871590655615122) (lf 4228358193) (lf 202317522141232) (lf 102265856147496)) (node (lf 56628540153895) (lf 981897982156300482) (lf 3244303) (lf 56628540153895)) (node (lf 11611234469) (lf 122610379350219) (lf 3490145) (lf 11611234469)))) (node (node (node (lf 1335443) (lf 16040468655) (lf 140202699579599) (lf 3539307)) (node (lf 12013723795) (lf 102816351084699) (lf 1071986469458690218) (lf 13422878792)) (node (lf 14966595743) (lf 112163609419908) (lf 17248919741) (lf 128655343566906)) (node (lf 1333091880732508196) (lf 5302214727) (lf 3309867) (lf 1333091880732508196))) (node (node (lf 581639) (lf 12550856883) (lf 7315431461) (lf 3539321)) (node (lf 100615985488019) (lf 103916332482716) (lf 8523735147) (lf 12214255633)) (node (lf 1335331) (lf 8486466157489772093574) (lf 140203773386943) (lf 16644784248)) (node (lf 8560118005452542083208) (lf 5436448841) (lf 3522875) (lf 8560118005452542083208))) (node (node (lf 1417361) (lf 105015777091763) (lf 131407277777095) (lf 10200743941)) (node (lf 7969714099905612644488) (lf 105015911309487) (lf 140203773452463) (lf 17046839422)) (node (lf 3020234789) (lf 8560226109437932765320) (lf 3482023) (lf 3020234789)) (node (lf 129205167022243) (lf 122060287959190) (lf 3195211) (lf 129205167022243))) (node (node (lf 1433759) (lf 136351858475160) (lf 128108541313192) (lf 15704563818)) (node (lf 6241394717) (lf 1441185969645944864) (lf 2039929) (lf 126455112319016)) (node (lf 96218610196643) (lf 6241755205) (lf 3408153) (lf 96218610196643)) (node (lf 12685025453) (lf 122060556427466) (lf 3391845) (lf 12685025453)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 1144036915261587614) (lf 3441009)) (node (lf 1946361877) (lf 846779546229620890) (lf 1941613) (lf 1785991)) (node (lf 12819095703) (lf 113812943986883) (lf 17181671612) (lf 14631370824)) (node (lf 128104447402149) (lf 14966989007) (lf 3424565) (lf 128104447402149))) (node (node (lf 1630343) (lf 12550824083) (lf 195720318058532) (lf 3359103)) (node (lf 7895918115861830975622) (lf 4228341791) (lf 7449927759) (lf 13422362641)) (node (lf 11476967587) (lf 1477224663142154308) (lf 1153061708313116862) (lf 139653412798566)) (node (lf 58827831894059) (lf 114912791167120) (lf 3506497) (lf 58827831894059))) (node (node (lf 1679493) (lf 105015642742935) (lf 131407143297191) (lf 12214255621)) (node (lf 1269787) (lf 140200551866527) (lf 1144045712696787118) (lf 109961363914776)) (node (lf 95119098552483) (lf 1663051) (lf 3211529) (lf 95119098552483)) (node (lf 3288703019) (lf 136903762043081) (lf 3424597) (lf 3288703019))) (node (node (lf 1187857) (lf 11584834534455803985946) (lf 1630363545496281130) (lf 17046741118)) (node (lf 10537361557) (lf 13624713411) (lf 3080313) (lf 102266795671606)) (node (lf 127005338443943) (lf 13758980293) (lf 3522841) (lf 127005338443943)) (node (lf 8707709976289488486564) (lf 122060489179290) (lf 3539301) (lf 8707709976289488486564)))) (node (node (node (lf 565253) (lf 1450033) (lf 23622975520) (lf 3539313)) (node (lf 85772108734596) (lf 4094124077) (lf 7315742765) (lf 16643981319)) (node (lf 1318945) (lf 127007486189767) (lf 210015244632126) (lf 139651399532616)) (node (lf 101716168319113) (lf 16040714443) (lf 3359031) (lf 101716168319113))) (node (node (lf 79791760533807327459983364) (lf 20670021652) (lf 196819964190790) (lf 3473791)) (node (lf 1261025489527685140) (lf 8523341879) (lf 69826438324327) (lf 1785873)) (node (lf 12013854883) (lf 128106595147973) (lf 3162371) (lf 12013854883)) (node (lf 102816082665643) (lf 565269) (lf 3211591) (lf 102816082665643))) (node (node (lf 918828892453732484) (lf 855785096552431766) (lf 1071984270166769830) (lf 13422862408)) (node (lf 120409073885339) (lf 1144019321196298414) (lf 7449747505) (lf 128653061865496)) (node (lf 1368103) (lf 129207314784459) (lf 3244301) (lf 1368103)) (node (lf 4094009381) (lf 136354006221000) (lf 3375457) (lf 4094009381))) (node (node (lf 663569) (lf 1414164371814563866) (lf 131407546245347) (lf 10201653272)) (node (lf 12684894365) (lf 15235375299) (lf 141303956054201) (lf 126456051843126)) (node (lf 127005875298467) (lf 14832771277) (lf 3211559) (lf 127005875298467)) (node (lf 4228259887) (lf 14832853197) (lf 3457383) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4239fc17908b9 0xbdc2464741815a 0x1594030474385f2 0x1d1e1b083008e8b) (w 0xc841e64317862e 0x1cfe275873e8e93 0xd8c3a5c40b07dd 0x129c252805e8e9b)) (q (w 0x1d3e31184f0894b 0x18e42cf47518aaa 0x14fc318855a8ea7 0x1d5e00087558096) (w 0x10ac00a47598136 0xd94249475b8852 0x14fc000475d8852 0x1d8625684408ebf))) (q (q (w 0x157602585450ab9 0x14ec29a45658aca 0x7d41bd805e8ec7 0x523b2c48f092a) (w 0x12923b3c235046e 0xffc02f4769855a 0x40aa87548ed7 0x1db62a785f28eab)) (q (w 0x9023b7c0e307e1 0x104429c4771812a 0x186c2ff477385ae 0x1dde31a86248eeb) (w 0x6fc14a47798bde 0x1df614283f08ef7 0x16023bfc37b0a25 0x1e060c785f90c72)))) (q (q (q (w 0x523c1c1c90531 0x86c03a4785884e 0x181631c86048f0f 0x1e260b9846508b9) (w 0x12523c5c49908ed 0xe8c03a478d839e 0xe8c3c3478f899e 0xbb405e824a8f0f)) (q (w 0x164c2d885a3047e 0x18dc31e85550a9a 0x1dfe1bc877e817b 0x17e23c8c3050869) (w 0x1e562c987938c72 0x15ee2bd86110b19 0x163619083d707a1 0x13dc308c7770b29))) (q (q (w 0x1e5e190845c8eef 0x17223ccc6290c79 0x6c12045c98aa2 0x15542d4479b803a) (w 0x8cc11880148b53 0x171c30d862a8f3b 0x1e8620383d48f3f 0x1e8e31386290c2d)) (q (w 0x188a3bcc77909ed 0x18da3d2c43f0f26 0x1ea631187a78c72 0x12d43d5c4f90a3e) (w 0x1ebe3b685988f5b 0x17023d8c241086a 0x12d419e851f0f4e 0x18d42ea47b38766))))) (q (q (q (q (w 0x1ed62f4859a8bab 0x1ede2f9861b0bb1 0x13d23dcc5510bb5 0x189427a47bb8f52) (w 0x154c2ce47bd8a96 0x1efe3bb823c8b3b 0x6423e0c40907a9 0x6462cf85550b02)) (q (w 0x1606202836307ed 0x13922a7c54f0b09 0x161631b85550c26 0x1f0e2aa86370a41) (w 0x14823e2c4bb0a39 0xfd23d4c4f50f52 0x1f0c2c947c786ca 0x1f2e15f85208f93))) (q (q (w 0x145a3e6c2bf0491 0x189a3e7c3f90536 0x18e42d847d18a9a 0x12d428f47d38b3e) (w 0x1e663cc851e8fab 0x17ba3ebc5e90ae9 0x1eec28e47d98c6a 0x1f7631a85948fb7)) (q (w 0x15d42a8862d09e9 0x1f7e3ee85b28aa3 0x178a3f0c311087d 0x1f9621087e38a9a) (w 0x85c03a47e78bae 0x1fae3ee856e8fd3 0x14743f6c7a70bbd 0x1fc619084588fdf)))) (q (q (q (w 0x103c3f9c4cd0a61 0x8bc16982928feb 0x1fe60bc845a8fef 0x10fa3fdc4b50881) (w 0x7421a47fd896a 0x85c17147ff803e 0x200e3d385ec9003 0x16222c1c6290b05)) (q (w 0x17e422245898aa6 0xa62402c74f0aaa 0x4a4061480781c6 0x202e1d9833c9013) (w 0x20362a585950481 0x6409480c30ade 0x1eca407c01d0036 0xf0a3d9c01f0032))) (q (q (w 0x38c1fb47e78fce 0x145c1fc83c29023 0x18e42e048138536 0x1e4c2f648158bf2) (w 0x1f0e15c87c2902f 0x149a40cc3db0a11 0x1162293c5550c6e 0xafc28f481b8846)) (q (w 0x207e1628520903b 0x1472410c61b0b8d 0xc7c22c48238956 0x1dae200876a904b) (w 0xf54046840101c9 0x30a413c3f707de 0xe0c18648298076 0x20b60bc81b09057)))))) (q (q (q (q (q (w 0xc32417c08f0169 0x1732418c2f706ee 0xae429145cd8c62 0x20ce04c823e8a47) (w 0x10c23afc5410ebd 0x13c43654835860a 0x20e60a98790906f 0x15042adc55b0095)) (q (w 0x4218853f093a 0xefc04d814d02aa 0x16542f7823f047a 0x13de27b86250a96) (w 0x2fa29fc4991069 0x13da2a0c0990252 0x126421944f7853a 0x20f614e823c9077))) (q (q (w 0xcc60c380130661 0xbb241fc1290181 0x210e0948841853a 0xbc23a8c7510bf1) (w 0x1472422c123057a 0x16fc18a4847897e 0x150c00048498cf2 0xe3442485458a8a)) (q (w 0x185c21f84e3066a 0x189c2aa854d0bf2 0x19e432484f10c46 0xd3c1328330866b) (w 0xf5c23481ad0366 0x20403380650cf6 0x1ae2198c087010a 0x10ec198838d860a)))) (q (q (q (w 0x4c419a43318606 0x188c2aa85f90882 0x10c419886cb09e2 0x126425685ef028e) (w 0x76c17943318d8e 0x76c175433583be 0x1820efc1df1093 0x4a417945658aca)) (q (w 0x10be21788349097 0x2042338321069d 0x18cc2a1484d810e 0x1ae22a1c0010afe) (w 0x17bc35e884d085e 0x982217c3030d8a 0xcc4217457f8562 0x10be24c84308663))) (q (q (w 0xcc619886c70bde 0x213612487990b45 0xf5c1c6484f857e 0x214e31c856c90a3) (w 0x215612580c10b3e 0xcc442bc1530d59 0x127418384308663 0x21661fe8756893b)) (q (w 0x110242dc2b30495 0x1ef4198485d897e 0x217e1d984e88f7b 0x1b12430c3b309c5) (w 0x6cc0af84650ec2 0x1d8604280810352 0x202a431c18b09c9 0x12bc28e480b860a))))) (q (q (q (q (w 0x14d420386c090cb 0xac415f86bd0d9e 0x6b4358815f0492 0x2040a986ad04ca) (w 0x140427f8147010a 0x1b2c198854b0b42 0x1d8442b48678f7a 0x17ec3de86cb10ce)) (q (w 0x1b1c0a383310a96 0x1d8625f843e8663 0x18dc2aa85ed0865 0x154e2a985b890af) (w 0x10ca2dcc64305da 0x4a417648678ef2 0x1482435c2b910d3 0xda41fb486d8572))) (q (q (w 0x21c624c86c690df 0x21c643883310865 0x215c28e48738ef2 0x1edc1e14857895e) (w 0x21d60bf84608f6f 0x20ea43bc29b0a31 0x13c4312854b0bde 0x21ce43986ca90f3)) (q (w 0x215a43dc26504b9 0x99441648578932 0x144a43ec0850102 0xecc20d487f87f2) (w 0x220e11384e49103 0x1264315876d1069 0xa7435a488589ea 0x2226094841c910f)))) (q (q (q (w 0x189a0c9c2270325 0x13d420e87e38fc6 0x10943c2488b8252 0x20ea3c2c67b0c9a) (w 0x1d6c3dec6c70f7a 0x3c008842c911b 0x224614e827a911f 0x34a449c1690881)) (q (w 0x18dc3e54895815a 0x1d3e3a788978aaa 0x1e4244cc4230919 0x54c11e889b8f5e) (w 0x227e31485fc913b 0x18a42d148a18c7a 0x1f2c124863d0b47 0x59c22048a3857e))) (q (q (w 0x229e23486ad114b 0x51c454c0990481 0x1ab413481ad0d52 0x229c451815f02ce) (w 0x21404084f30d96 0x18dc2aa86230b26 0x147431e854d0bfa 0x177c44086b9096a)) (q (w 0x12d428e86370aaa 0x22ae1eb85088b27 0x164c27886cb114e 0x188c2fe88810d72) (w 0x18f42aa854d0bbe 0x164e25a851d0c6e 0xc8423183d706a5 0x177a453c0870102))))))) (q (q (q (q (q (q (w 0x1ae444088ad912e 0x164e2c986c5114e 0x1f8e44087e309e1 0x1b2a44bc8970c45) (w 0x164e2c9874f8e9e 0x1b3a457c4970861 0x108c36245938b26 0x12ac25a8497091a)) (q (w 0x22c6182851d0862 0x17bc45888650d8d 0x17842aa854b0c6e 0xd4a2f0c8810bbe) (w 0x22c604380810fc2 0x1ab424c886310ad 0x17f445884690882 0x18f42aa854d0c26))) (q (q (w 0x215e25a851d0c6e 0x1254276822f03a1 0x19402780130852 0x153431e851c90c7) (w 0x22c621f854d8bfa 0x218c186834d0622 0x136425a88570d8e 0x19341eb88a70d8a)) (q (w 0x204033806500a2 0x147242bc6cf010e 0x1b3c3628863896a 0x74441184949167) (w 0x108c276822f0462 0x1b3c032804f1166 0x155431b88650d8e 0x215c36584f10c46)))) (q (q (q (w 0x164c35885e10d72 0x13420183e707f2 0x155636786bd00a2 0x1af42aa84070805) (w 0x10ca2aac051009a 0x223c276459382a6 0x139425585328bc3 0x10ac3c648238562)) (q (w 0x215e15986b48f1b 0x10fa459c7670496 0x54c11e48b5895a 0x2b413380d2916f) (w 0x1f6a45cc0830102 0x18e430948bb896a 0x74a31bc637117b 0x1d6c26a4487890e))) (q (q (w 0x19433d864d0f0a 0x12241b448bf80ce 0x1d7414783f68913 0xc6c35c48c186ca) (w 0x10bc18183050602 0x13540e9829507d6 0x152c2f788c10d8e 0x19402784f50c4a)) (q (w 0x1d9c275855500ce 0x100c11a867b0c9a 0x1444028804d0a1a 0x152e36585550a72) (w 0x22fe07188bf09d9 0x39c007848709d9 0x152c1488293117e 0x18c027804d0a72))))) (q (q (q (q (w 0x14ec288855500ca 0x44071886e890f 0x230e050824a8a97 0x14d22f3c5e90bcd) (w 0x4a43f248c5890e 0xecc09484208fcb 0x1e963d284f0918f 0x174a2b3c56700c1)) (q (w 0x1ed411f48c98ea6 0x186c30c45db8bb6 0x1ed631f84e70c33 0x232e113849910bd) (w 0x13b2466c4b51161 0x14420148cf8472 0x2842a048d1809a 0x121c35a48d38d52))) (q (q (w 0x92c15882b30a6a 0x28446980ad0d62 0x188c31c859f079e 0x13c431685e90aea) (w 0x23414944878aaa 0x17a618283368aeb 0x235635c88d38766 0xc443fe86c50642)) (q (w 0x186c2ff85c7079a 0x1b3c2aa84f10c56 0xc141e14487890e 0x2366261853091af) (w 0x8c441383650029 0x236e1ea80b1045e 0x13dc36348dd89da 0x13b411788db0d6a)))) (q (q (q (w 0xc841ea80b10f0a 0x193433d864907ca 0x155433c807700c6 0x13de468848709de) (w 0x134117823301c9 0x19ec3ce48df80c6 0x1e7c19b479d8c9a 0xc443cfc30509e2)) (q (w 0x2b435c83d50766 0x121c2aa84f707b2 0x238626f82f089ef 0x1aa415881290842) (w 0xcb40af83d904c2 0xf2417e8445087e 0x1b1433d80670622 0x2c444648e389d6))) (q (q (w 0x193433d88e307aa 0x238e3ce84ec911b 0x18c326867b11b9 0x1eb413a823e91bb) (w 0xd5c367809908fa 0x95435a88270a72 0x135425684ed045e 0x2b435488dd0d8e)) (q (w 0x194031806707aa 0x178c44686070b2a 0x17fc31386290b6a 0x18d42f7862b0c36) (w 0x13dc36284f10c4a 0xfe42aa88d1090e 0x1ae41d9879e84eb 0x238c18883190b2b)))))) (q (q (q (q (q (w 0x16d42f1888d04ea 0x186c31485ef0bfe 0x189431586270c6a 0x15541fc84f709e2) (w 0x9bc0d84275890e 0x1e7e0b386ad09ef 0x214040844502be 0xcb41ec83410d62)) (q (w 0xc44277867b00ce 0xc6446a47ad8d8a 0x186c2e385ff0f5a 0x9d424384f10c56) (w 0x24407247ad8622 0x186c2e385e8911b 0x1eb419085948b8f 0x19ec45945958622))) (q (q (w 0xd943de45e98c9a 0x28403185e9104e 0x23122f4c6b107aa 0xafc36747ad8aaa) (w 0x92c15887ad1167 0x18e42f7859f0bd2 0x13c431286230c6a 0x28413a86b1090e)) (q (w 0x13b42aa88d107aa 0x1eb442b45958b2a 0x1b1a2cfc8b30562 0x12d425786c50846) (w 0x215e24582988bd3 0x209a459c5e90a3d 0x108c24286c50fc2 0x14e43d684ab0f7a)))) (q (q (q (w 0x155403188b30d9e 0x189431a85ef0b3e 0x18f4315861b0bfe 0x165427886270c52) (w 0x121c46882750d62 0x14c428882968c4f 0xfdc16e84850916 0x15540328063011a)) (q (w 0x19ec3ad84eb11a2 0xd043cf47ad8c9a 0xc44196844507b2 0x20403387ad07aa) (w 0x1ac42778555010a 0x108c0c386c50852 0xb94215867b00ca 0x186c2ff806500c6))) (q (q (w 0x9d42ca84f10c56 0x17bc3de8627090e 0x121c27886250c6a 0x44046886e84eb) (w 0x9d613a86bc890f 0x14822cac5bb0b4d 0x18a42e245ef8c7a 0x189e24583f68bff)) (q (w 0x1ae41d985c70b49 0x1b122e3c311114e 0x16ec32185c70faa 0x1ac4050824b0b4e) (w 0xbec1fb45a78d9e 0x1ac415f85a68b8f 0x9d436583cd079e 0x169e36785550d7a))))) (q (q (q (q (w 0x1e7646f85c70f39 0x2fa2b8c6290ae1 0x2642fc812910a6 0x1e1436284bf087e) (w 0x1e74276875b0d8e 0x169c45c80b10d52 0x284326867b0d9e 0x1b2c1e68311079e)) (q (w 0x234435e855504ea 0x135424283f68b4f 0x140c22784eb117e 0x19c29882dd079a) (w 0xf3c283825100c6 0x234435e85550a6a 0x9d436585a70a76 0x171c3b3478580ca))) (q (q (w 0xb743c284ed0516 0x14ec29a850704a2 0x19ec1e783cd0b4e 0x155403280630c9a) (w 0x9d436588d10d7a 0xcdc3f285c48b4f 0x1aa41fc83b310a2 0x169c1eb86b907b6)) (q (w 0x1af413a86cb0622 0x176404c83c28b8b 0xcc421a85f30c36 0x171e1ed86a910a2) (w 0x26412588c90785 0x2c435888510b3e 0x193433d83f90eb6 0x2842d383db0d52)))) (q (q (q (w 0x9d436585c507aa 0xfe42e385550d7a 0x1af413a86cb0b4e 0x21443db84348b3f) (w 0x193446d83f90662 0xf54031882f0132 0x13b433d85550b8a 0x169c1ed86a90b3e)) (q (w 0x234435e82750d96 0x155631485f084eb 0x13b22cfc2271095 0x17c42c945a7845e) (w 0x18a42eb45c58c52 0x175e11384e88b8f 0x14ec29845f1892e 0x1d6e0a384328be7))) (q (q (w 0x14e23b3c2d304c1 0x205c21847858562 0xbdc1b4479d887e 0x1eb63d7823c8f3f) (w 0xf522b1c6310ac5 0x1eb42c947af822e 0x104429a47b782a6 0xd43f447d585b6)) (q (w 0x1fa615982488fcb 0xaba417c11b05c5 0xd52429c05b00ba 0x17f20cfc1a1033e) (w 0x1bc16f41a18f32 0x1dfc02f42df85c2 0xb861f781f501f2 0x17f602d80590951)))))))) (q (q (q (q (q (q (q (w 0x9623ccc17f04c1 0x18c42de48b382f2 0x22fe24b84e88b7b 0xa6414880f90ec9) (w 0x17e645e85f88ecb 0x22f610f815f0351 0x15d2462c4070a71 0xc641e84575846e)) (q (w 0x23460e782909193 0x235623483d70a15 0x14e246dc4ab0a71 0xf7406948dd8986) (w 0xc4422c48df8086 0x4f414848e38956 0x10c06648e5827e 0x4de09b815a91cf))) (q (q (w 0x22e04580f70139 0x142e23483dd0a15 0x922474c29b0521 0x932475c1ff03fa) (w 0x1582476c15f0142 0x11822b0c04b0bba 0x80c12448ef8846 0x7ac0e948f1840a)) (q (w 0x1862b1806091e7 0xa4a2b1c6350c0d 0x18a42cb4607846e 0x182e30d860a8b2f) (w 0xd8c21184c50919 0x18a631b851e8c37 0x22ca31bc3630925 0x79411548f5845e)))) (q (q (q (w 0x20c6013883083cb 0x22a3cfc3770f3d 0x940ac408b8046 0x56e012815a82b3) (w 0xc22187c027061d 0x9c1864309804e 0x61601a8184861b 0x4aa0c3c035030d)) (q (w 0x940ae412b8106 0x8ae042822a82bb 0x2e204fc023013d 0xd40c140b98066) (w 0x2de01980b68307 0x1e1a05ac0330169 0xc40234787806e 0x1160188044808f))) (q (q (w 0x8b2096c0830259 0x8c04e422d810a 0xed604383b4813b 0x1221dcc0870771) (w 0x9c18540498062 0xcb601b832c8617 0xcaa197c037065d 0x21c1db432b806e)) (q (w 0x20ae013882a876f 0x22e243ec46510f9 0x2140f248b987b6 0x4de0f3813683cb) (w 0xf2020c0190081 0x6401f403d8032 0x79e2138788807f 0x5b218ac02f0629))))) (q (q (q (q (w 0xac052416d805a 0x1e2601b878e814b 0x1e623c7c26911bd 0x9a428547998462) (w 0x178604885e08a17 0x22a3c5470001 0x157c02540018a92 0x3ce2be80f28097)) (q (w 0x15da103c591040d 0x16ec2d745498b76 0x81e31c82068abf 0x3ca2bbc6350b55) (w 0x18c42c540f38c6a 0x162e31985ce8afb 0x15aa2acc6210ab1 0x18842a3456b8c42))) (q (q (w 0x62ee80008a8f 0x52019c0330029 0xc400a406d80da 0xd601a80148063) (w 0x5201bc0370029 0x1ac00a406980d2 0x164633d801480d7 0x522d5c6970029)) (q (w 0x1a0c00a45af8d16 0x173e34d80148b77 0x522eec67f0029 0x1a7400a46218d1e) (w 0x18ce35280148c63 0x5231ac6a10029 0x1a4c00a46398d0e 0x260048074802b)))) (q (q (q (w 0x1d2005c00b00e9 0x191c03a400d801a 0x106014804080eb 0xfa01ec0290079) (w 0x1e4020403f8052 0xf603c803c8083 0x11a01fc079007d 0x8402240478042)) (q (w 0x1260108048808b 0x4da0f2c20903c9 0x840184137804a 0x82632685908063) (w 0x16aa03ac64d00e9 0x19742d745918cce 0x16be32a85ba8b57 0x17722ddc66b0b9d))) (q (q (w 0x197c31045cf8ca2 0x188633786308bbb 0x18d2318c6770c65 0x196431c46338ce6) (w 0x5633180148c6b 0xbaa0a8c1510865 0xacc0b382490fa6 0x12340f584948c73)) (q (w 0x191e1b2830083d7 0x1182333c2b305d5 0x39233dc037006a 0x2c412d467f80b6) (w 0x12604080488d07 0x2e2343c42508b1 0x46405b468b8232 0x1b403484168d1f)))))) (q (q (q (q (q (w 0x1a5e03784168d27 0x1c0234dc4ad08e9 0xeda34ec81f10ca 0xcc1e846a1872e) (w 0x7ac0e846a5806e 0x1f4e039839d092a 0x39a46fc17d08c1 0xeb42b240e7822a)) (q (w 0x73c3b248f78762 0x1a9417e83d08ecb 0xe5c1d0835291f3 0x23f60e0849091f7) (w 0x188a45bc29d116d 0x22da3e1c4f50f86 0x17423e4c2b90f92 0x125c43f45d18a8e))) (q (q (w 0x23fe24b851290ff 0x14122b5c56b0acd 0x89c31c490184ce 0x2400585908c73) (w 0x141a360c6c1001a 0x107a481c26707ba 0x140a482c07f00f6 0xacc382490788c6)) (q (w 0x242e1d9833a9213 0x1bca486c22705d5 0x22da3e1c7c90f86 0x1cf437a87778eee) (w 0xb1412547c38f86 0x243e2a98642858b 0x2202081c1030805 0x106a3f7c4b50fde)))) (q (q (q (w 0xecc38d49118bce 0x245611384e69227 0x53e151814f0479 0x106a151c0ad04b5) (w 0xa7411f4917875e 0x246e05683ce9233 0x199c37182670e09 0x12bc271491d9096)) (q (w 0x148248fc4990766 0x125c42f42c98592 0x245a490c29b0a2a 0x20842b9491787f6) (w 0x248e1df84348ae7 0x24961fe83fb0ab9 0x1e7a493c55f0c85 0x129428a4929873a))) (q (q (w 0x144c17083f09257 0x54c21c42e18a2e 0x12841d884e2925b 0x24c601d833c925f) (w 0x24ce00680090069 0xa9449ac09b047d 0xff4093841c854b 0x36c2a38578926f)) (q (w 0x9ec13c823d0266 0x18ec2bb82b9053a 0x15e631e8597054a 0x24e614e812305d9) (w 0xae434086530af2 0xae429086430aa6 0x10ac0e2848e8af3 0x24ee3ef823e8ca7))))) (q (q (q (q (w 0xd52434c09910d2 0x15ec0de493d87ae 0x12bc39240db81b6 0x241e1eb89068af7) (w 0x1af249fc3050871 0x22e635886a91172 0x92c478856b0149 0x16b63e885ac8ad7)) (q (w 0x156a4a0c5470acd 0xf0c4a1c75f060e 0x251627a86250baa 0x251e03c807d0329) (w 0x25260bf83291265 0x252e1ec832107a1 0x5fc1ea84051265 0x2b44a5417f9292))) (q (q (w 0x8c411986309293 0x253614e88689297 0x1d124a7c63b0a41 0x5342a249518b16) (w 0x25561ed891a92a7 0x3420a4c1490ead 0xeac20f4957815a 0x256e27a869e92b3)) (q (w 0x18ca4aec57704f5 0x2c2d7495f8016 0x18943ee891892c3 0x1a324b1c4f50132) (w 0xbc346c0291216 0xe461c883369217 0x64a4b2c17b04b1 0x11824b3c029005a)))) (q (q (q (w 0x4541fa49698302 0x25b621584ec92d7 0x3bc20f496f8462 0x210a077c3b31102) (w 0x8cc27649718572 0x25d6193863292e7 0xc224b5c96b07dd 0xed2184c2f5067e)) (q (w 0xa744864395872a 0x1d261eb8748921b 0x34a4bbc50d07dd 0x1fc24bcc0ad07b6) (w 0x1f242bc497b88c6 0x25f603f88f68af3 0x10724bfc3b30dd1 0x9f2078c12701e2))) (q (q (w 0x138a4c0c1b501ae 0x15921b8c3b106e2 0xeb41d88123056a 0x26162ac804a9307) (w 0x1ca24c3c4a10946 0x1c14371811f12f2 0x212c179891d0072 0x153c2d981950cce)) (q (w 0x54c45b85990fba 0x1f0c37a8227053a 0x58422047c38af2 0x247609482f082c3) (w 0x14624b2c23112c9 0x12844964979892e 0x12bc28f492d860e 0x251e0a989469313))))))) (q (q (q (q (q (q (w 0xb1e16384bd0a3d 0x262e03f807d09cd 0x10bc401c80310c9 0x219425a8732931b) (w 0x54c41d498f8a3a 0x26462cc876d1077 0x6f20fac1f5055d 0x8fa0ecc13303b2)) (q (w 0x264308c4f50c22 0x1e419e86b69327 0x34019499580fe 0x9940d749978016) (w 0x109c310499982f2 0x44405a499b884a 0x103c2668538933b 0x1d560a68754933f))) (q (q (w 0x10ca4d0c2d30521 0x1f6430a49a38aaa 0x13ca4d3c883134b 0xa624d4c4e30f46) (w 0xfd24d5c29303d2 0x205419d49ad81be 0x26be0aa8432902b 0x4aa4d8c12b0199)) (q (w 0x8bc15749b3821e 0x4344d983f0936b 0x89c2d749b78256 0x26ee23485089373) (w 0xd524dec4c30a65 0x8402b8351072a 0x14c4da4395804e 0x16d417549b580aa)))) (q (q (q (w 0x26fe0a982271346 0x255a333c2270ccd 0x63a4abc0230042 0x99c32c822702ce) (w 0x167412080990ca2 0x89c0c749c18b12 0x16640b3854f1387 0xa6c4da823d0cb2)) (q (w 0x17dc2c984970a2a 0x16bc2dd81531382 0xf5c23484630a0e 0xc00280070cc6) (w 0x1854490823c936b 0x20e42fb87d90b3a 0x1c2d78153044e 0x26d432f8003000a))) (q (q (w 0x270613485069243 0x204c11f49c587b6 0x17d42fb87b90b3a 0xa6c2ed83c28f73) (w 0x125c289851507f2 0x173c04c87b90862 0x140038921138a 0x197c33183050006)) (q (w 0x20e432f45db936a 0x8fc2ce861e9027 0x145c24b829b09c6 0xecc3f383f90a26) (w 0x14cc15f86768c3f 0x145c14d828110d2 0x187c3f384ab07f2 0x99411c86590766))))) (q (q (q (q (w 0x1ee440986550252 0xf5c04c865f060a 0x141ed85cf0a0a 0x176c28180070006) (w 0x54c3d845db8cc6 0xf5c1ca84690b5e 0x187e00380050006 0x1e423d8c5e7083d)) (q (w 0x5c3d885f50eaa 0xfec1fe864b0c8a 0x187c32f83b30fce 0x187e33180990252) (w 0x6bc0d9820b0455 0x1ee602a8021004a 0x226e0a9889b0481 0x1962490c3050c3d))) (q (q (w 0x153c117818f02ce 0x9043e185990b56 0x16bc2dd8153044e 0x176c29d846908c6) (w 0x2640018005000e 0x1c49085dd072a 0x197a490c003000a 0x187c49083d7060a)) (q (w 0x12ec2b5461f8cc6 0x92c17884e70212 0x1f643a985530c2a 0xafc41c85ed0bee) (w 0x99c2d78659044e 0x192c322850904d2 0x19441ed853b0cee 0x1c2ed83b30c3e)))) (q (q (q (w 0x4263318003000a 0x35406880ab0255 0x15ae02980230042 0x13f41ca81090cbd) (w 0x187c32883db0ad6 0x332084c6630bb6 0x1ea43194395823e 0x1400181090bb7)) (q (w 0xa5230fc2b9000e 0x219a08ac11b022a 0xc8433547a982a6 0x26d627886329243) (w 0x1c00280030212 0x1e9c3e58658938f 0x13d42d58623045e 0xc08486330c3e))) (q (q (w 0x123a4e4c007000a 0x133c03a49cb839a 0x542038590939b 0x273e00380050006) (w 0x12341ce83e706cd 0x15c28a85190a52 0x271a4e8c4eb000e 0x225e4e78677112e)) (q (w 0x191400b89530865 0x274e0a6824092a7 0x12842ad85450136 0x191400b89530946) (w 0x19143a280610c96 0xba420f49538c96 0x179c315861909ce 0x14e425589c70c5a)))))) (q (q (q (q (q (w 0xafc33b88970562 0x27541d6895293ab 0x271c31287dd0fb2 0x23da4a9c2bd0576) (w 0x5c11282e7126a 0xbaa4eac64b0c8a 0x18bc2a98225054e 0x18b24ebc953138e)) (q (w 0x292488c9c71222 0x92c20f81230252 0x15a4311875312a6 0x192c00b89d7124a) (w 0x24444e3862d0bce 0x19ac23381ac9223 0x58c0b5822b0caa 0x154010802503f2))) (q (q (w 0xaa4176416b82be 0x18bc2a989d9824e 0xf3a4edc953138e 0x5432889dd87b2) (w 0x5ac4ed897d0146 0x5c48883b30bba 0x28412488970c8a 0x188c3a989530496)) (q (w 0x1c0028003138e 0x23c4273416b93ae 0x3b417548978442 0x12ec29240ed85e2) (w 0x197404c89189223 0xc0b58635045e 0x18943ee8007000a 0x9544d84919938e)))) (q (q (q (w 0x14c011802105b6 0x1c002816b0c6a 0x2b433149538006 0x3344d985389363) (w 0x14c011802112a6 0xad415b897c93af 0x89c486814f09d2 0x5c4eb82630b5e)) (q (w 0x18d4117865d0c8a 0xc003800502d6 0x18ac30c86250fba 0x25e44e3862f0aa6) (w 0x194402a8053055e 0x8bc32e82a51232 0x1c002816b0c6a 0x271c31287dd0006))) (q (q (w 0xad615b8938829f 0x1394110822512fa 0xabc28c849709c6 0x191402a8053002e) (w 0x18bc2a9862b0c32 0x18d4117865d054a 0xc003800502d6 0x12ac4e386250fba)) (q (w 0x272433b89b1029e 0x1c002816b0c6a 0x53e48c86510006 0x5ac31a824f12a5) (w 0x93e0018007000a 0x19bc0aa84b312f9 0x106c20e89d10246 0x14e4299850d01e2))))) (q (q (q (q (w 0x5c4458651049e 0xfe431685e70c8a 0x14c15784ab029e 0x8bc32e883d00aa) (w 0x18943ee816b0c6a 0xc0848633138e 0x19da078c007000a 0xa7411f80f10c3e)) (q (w 0x5ac31a822f0cba 0x1f7400380050006 0x260a078c9c70c4a 0xbcc27382eb024e) (w 0x18643258645002e 0x271c31785530c56 0x8bc32e829d01e2 0xc003816b0c6a))) (q (q (w 0x49c3ab4109800a 0x191400b84e10842 0xfe431685e70c96 0x18ac30c892f029e) (w 0x554084814d01e2 0x1f74117865d107a 0x5ac31a89c70c4a 0x53e0028003000e)) (q (w 0x5c093812311ed 0x2752127c64b0c8a 0x138c12782ed056e 0x5540848221029e) (w 0x18bc2a9862b0c32 0x197441e829d01e2 0x1f740b58635045e 0x1400189c70c4a)))) (q (q (q (w 0x23c410340f1800e 0x4c409982cb11d6 0x191400b875f00c2 0x92a084c7530c96) (w 0x11820a7c2cd0146 0x12bc3c5416b8306 0x93e04c889a840f 0x100a165c8ff0861)) (q (w 0x14ec28b853507d2 0xafc2d586770526 0x92c14d829d0562 0x15b43ee8753047e) (w 0x14c02b80bf0ade 0x264094865901e2 0xb360018007000a 0x39c03a82150531))) (q (q (w 0x14d4203840f0822 0x16ac33b853b0a66 0xc15882b3057e 0x3c40298007000a) (w 0x1f3c3f340e78cb2 0x197c18283b310d2 0x141c281826b08d2 0x39c04c81290176)) (q (w 0xc0038005002a 0x107c3f689108c3f 0x1d40fc88f70e8a 0xf441e783a10812) (w 0x5c00189250b22 0x192c3228007000a 0x4c411089408cdf 0x904124891105e2))))))))) (q (q (q (q (q (q (q (q (w 0x165c2d187a70aa6 0x5c2f185df0bd6 0x107432c864b0c8a 0xb3405080a30cde) (w 0x14ec33b80990252 0x187c43482a9054e 0x1c002801501ce 0x16da30fc6590006)) (q (w 0x89c41482f10fae 0x13ec27f87b90b5e 0x16de00380050006 0x1db42ad8109086d) (w 0x174c2ec83ab075e 0x125c18288d70fce 0x16dc28b851507f2 0x28c14d82a70552))) (q (q (w 0x192c00b82cd10d2 0x39c04c81290cb2 0x5430f83d70cbe 0x28e0018007000a) (w 0xb5c3c380b507a9 0x100c20385310a6a 0x253414d85ab0a2e 0x28c33b853b10d2)) (q (w 0x15c001801501ce 0x19340298007000a 0xe2c24440a38176 0xa443a283ef0a72) (w 0xa9c2c8855d080e 0xfec1fe80150536 0x5c02b83f91326 0x18cc078864b0c8a)))) (q (q (q (w 0xaf415d82b10146 0xacc2d582bf0cee 0xc00280070cb2 0x1c05186331116) (w 0x30a084c003000a 0x16bc0c682cd8132 0xbc40af821f0352 0x1f5c2a981090492)) (q (w 0x188c316862f0ea6 0x84012812909ea 0x18cc32c80bb04de 0x1c00280030146) (w 0x42623285088147 0x74a0c6c2930b55 0x10de10a80750992 0x24d2244c2b31081))) (q (q (w 0xb5414c45b78552 0x86c17245d3839a 0xa4421b85388bb3 0xc15882b30b56) (w 0x3c402a8007000a 0x13344e644378cb2 0x92409885448c3f 0x1f743a98569047a)) (q (w 0x13d43128623014a 0x28406783db0c66 0x1c00280170006 0x194432280230042) (w 0x196417681230146 0x15ac13489b88cdf 0x1c002800307b6 0x16d431782eb136a))))) (q (q (q (q (w 0x1400185a30b2a 0x154c337456b800e 0xf6c31984f50c5e 0x15ac12580a1019e) (w 0x8400380050006 0x28c32886590046 0x89447b841e8ad7 0x192c322801705d2)) (q (w 0x1d16279862d0bce 0x139427381e112f9 0x186411e85b70e8a 0x13cc312862b0fba) (w 0x39c29c86330956 0x15ac15882bb057a 0x1c00280170006 0x1964029812b0c8a))) (q (q (w 0x1f3e4c2803c81cf 0xc1419b8339075e 0x197c0c483d50622 0x33c06683d904da) (w 0x20843a9824b0142 0x13bc27a862b0c46 0x192c0118021002e 0xa9c05186510cb2)) (q (w 0x1e1c1e643398552 0xf6c29d85f30a6a 0xa6c21b83390ce6 0x14c095864d01ce) (w 0x39e4e780a30ca2 0x1400183db0bb5 0x17ba19cc651000e 0x33c050824b0b46)))) (q (q (q (w 0x28c32880230042 0x19dc15f80530256 0x28c19c865901ce 0x19640738677057e) (w 0xafc051833881cf 0x26cc1e743398cb2 0x14c0108023019e 0x28c32880e70156)) (q (w 0x122414d818c875f 0x1c002800305da 0x26d20c6c65901e2 0x142da87d10a76) (w 0x1d1221bc003000e 0xecc0c682f3112e 0x414208811d023e 0x18ac30c83d90cbe))) (q (q (w 0x18bc2a986230ea6 0x13d431287dd0b6e 0xc1d783db0c66 0x2ac32c8007000a) (w 0x476051865101ce 0x634125811f0cdd 0x18bc2a986230ea6 0xebc1ed863309ea)) (q (w 0x196400380050006 0x19da0c6c0a30ca2 0xa6c0c682bf023a 0x47632c80f10526) (w 0x47416b83390ced 0x164208ec0e7075e 0xc073811d01c2 0x15aa073c007000a)))))) (q (q (q (q (q (w 0xacc14e8489023e 0x18bc2a980e70cba 0xebc1ed863309ea 0x196400380050006) (w 0x117a051c0a30ca2 0x212411e40e782ee 0xb54148411d854e 0xce61d984e6831b)) (q (w 0x28c33143af844e 0x138627082f28147 0x9822b5c1310479 0x57c13045db830a) (w 0x196610c81848c9b 0x1d2337c2170309 0x14e23a2c2d905b6 0x83411547d185a6))) (q (q (w 0x132420585389053 0x21261d2848c9083 0x20a40d4489787de 0x198a44dc1791166) (w 0xbba475c4610652 0x841588257072a 0x96a177c0a30046 0x26621cac0a301e2)) (q (w 0x8401288f188ca 0x187c32c490d8146 0x26c412d461f800a 0x255a32cc0a301e2) (w 0x16ea488c0a307b6 0xd342318311119a 0xecc2ee83d706aa 0x9c010841f0752)))) (q (q (q (w 0x1448885cf0252 0x1952466c0070006 0x1fec113866b121a 0x974158815f05e2) (w 0x154c05f80a104b6 0x178c2f58571113e 0x173c04c8129119a 0xc05180f11222)) (q (w 0x25f22f5c007000a 0x17ac33148cd8442 0x243648886628bd7 0x1972165c3f90595) (w 0x28c15882d3129a 0xf5c34785349223 0xf1c1f049198a0e 0x14ec48c85070a6a))) (q (q (w 0x3c405d891104b6 0x17ac33b80030146 0x17ac48686508bd7 0x84012889a8bd7) (w 0x226e05180f100aa 0xbb4328811f11cd 0xb4c32e829d1326 0x57c12b87fb0cee)) (q (w 0x9415888290352 0x28c02a80230042 0x18bc2a9862b0eea 0xc002889b0b76) (w 0x103c347411f800e 0x14e408c89b100ea 0x11043fd84ab0cee 0x28c001815f02ea))))) (q (q (q (q (w 0x11ac08f839504b2 0x28c078889b0b76 0x18cc27c862b0eea 0x1c00280030bd6) (w 0x1d426288ea823f 0x108c12c82d1059e 0x63c31085ab02be 0x54c113883b116e)) (q (w 0x3c408f85af08da 0x18943ee87d90146 0x18cc27c862b0a9e 0x1c00280030bd6) (w 0xdcc2db855a823f 0x191400b83c30ebe 0xe563ee85d50c96 0x28405685410b9d))) (q (q (w 0x28c00380050006 0x194417786588c8b 0x5541ca80990476 0x87c41a8791029a) (w 0x20e432a81af0366 0x189431787d90aa6 0x84012830509f2 0x1400185eb0c66)) (q (w 0x1d2012c11f000e 0x8ee05182d1059e 0x19aa177c7450145 0x12ac25a86211036) (w 0xea427489150932 0x1c0028003069e 0x196611380270042 0xc443fe89210029)))) (q (q (q (w 0x18ac30c87750cb2 0x47c3dc85af09f2 0x1400185eb0c66 0x57c4024659800e) (w 0xc8417785bb04b2 0x140018311063a 0xbbe05180f1000e 0x12ac48e83970f09)) (q (w 0xf6448a83b50b9e 0xbbc1a783510752 0x89c013802100ae 0x198c00380050006) (w 0x18bc2a986590cee 0x16bc27c862b0c32 0x17ac319811f0f72 0x15e00380050006))) (q (q (w 0x9602b80250cbd 0x98202bc4bf0a3d 0x2cc2ed411f8166 0x28c078800500de) (w 0xe5e14e87b685df 0x1c00280030b21 0x94446d843e8b23 0x101c1e683cf0622)) (q (w 0x21ac33b45db8146 0x16cc2cc87750bb6 0x28c01282670b9e 0xa7444e85dd07ae) (w 0x19cc0038003000a 0x22dc3ee862509f2 0x167c2d745db8cba 0x17ae00380050006))))))) (q (q (q (q (q (q (w 0x1400185db0b5d 0x74a2edc591000e 0x268410a80751082 0x173c21b85eb0536) (w 0x14e430f8261015a 0xb4c20382ef0a6a 0xc21d80f100aa 0x176c0518007000a)) (q (w 0x54c40640558b22 0x1914326844080eb 0x26403a856f0bf6 0x28c2d780f10b9e) (w 0xbbe0028003000e 0x246c1ea83d90659 0xbbc0518007015a 0x2b417744378876))) (q (q (w 0x10dc039818504c2 0x28c002843b01e2 0x61612785ce81e3 0x18ac27c867304ce) (w 0xc7421f865f0eea 0x8ec12883d50622 0xc2d7802501e2 0x176c0518007000a)) (q (w 0x10de3ec879081e3 0xf64278865f0c4a 0x99c05680cf0c66 0x8c01082ef02a6) (w 0xc2d780250146 0x14c4d98007000a 0x164407884050476 0x15433b84b50bb6)))) (q (q (q (w 0xcb41ea40238cc6 0x15620483ce80a7 0x3c615381550489 0x156c02081250185) (w 0x155c0208808824b 0x8ee18383050aba 0x10c2177c64b002e 0x5341778395872a)) (q (w 0x26407885b70fb2 0x189431687d70fba 0x98c2e7818909e2 0x9401182650c66) (w 0xc00380050146 0x18943ee80990482 0x98c31985cf09e2 0x14001802304ca))) (q (q (w 0x8e01280a3000e 0x53411d87d90729 0x5c3ee82410b6e 0x26d200bc0990c96) (w 0xc051802504ca 0x5a11dc007000a 0x8ec312862d0fae 0xf5c1a840178caa)) (q (w 0x118c01380210642 0x843b688128043 0xc12080150b32 0x9c40a98007000a) (w 0x5c01280bb0312 0x5e011866b0132 0x8ec2d782231095 0x3c43ee85b30c4a))))) (q (q (q (q (w 0x140018017054e 0x1efa00bc099000e 0x131c4e5402182a6 0x248c40640238846) (w 0x13e431280278fb2 0x98c31985af02a6 0x9400b865104ce 0x28c00380050006)) (q (w 0x10cc0a881488007 0x1e1838754800b 0x12ac25a867b0b75 0x108c2618460802f) (w 0x5e0018016804b 0x8aa051c0f901c9 0x1de4217414983de 0x15142ab804082a3))) (q (q (w 0x26409489d30186 0x8ee33c86490447 0x1292177c0030ed1 0xc02f43958006) (w 0x1296001876a80bf 0x19ea2c8c00311f1 0xc01b45db8006 0x17ae00186a4806f)) (q (w 0x1b201ac0030069 0xc019406d8006 0x1a600180688067 0x1aa30fc0030d25) (w 0xc3b2406b8006 0x5fe001817e8c8b 0xb82325c0031265 0xc49542e18006)))) (q (q (q (w 0xe00189968c9b 0x8ec35483d90d79 0x18943ee81890666 0x194627c862d0fae) (w 0x6a22b2c2250ac9 0x21404081ad0a02 0x227c30b88608cab 0x196624b84ab0882)) (q (w 0x13c02682d3055d 0x61c09f896c8cbb 0x119403285330cba 0x13c02884a90a2e) (w 0x1ae432c827509f6 0x57c23286c508d2 0x3400485ce8cb3 0x10e22e7c6a90016))) (q (q (w 0x18d221cc01f003a 0x1ac40058009001a 0x197e0bb845a8cbb 0x89c27987a309c9) (w 0x8d411b86348cc7 0x19ce0e784928cd7 0x19be12e866f04b5 0x141233bc49908e9)) (q (w 0x1dd43fd467b84ca 0x1b02347c4f30c56 0xbd4186469387de 0x204028835306aa) (w 0x22405c46a5810e 0x1f123a2c0d501a6 0x23b406747658f4e 0x8fc0a38095035a)))))) (q (q (q (q (q (w 0x21404180810f7e 0x188c3a986250fba 0x23940c1476989e6 0x14425485188ed7) (w 0x13c21182750536 0x9a443486a88f0b 0x125c14d89bf0d5a 0x12a423f85330562)) (q (w 0x141c289804f00a2 0x10c223fc2750a2e 0xc1427187a3934a 0x205c3fe47b98766) (w 0xd3435683110b26 0xc343dc86b908d2 0x1b1421480870102 0x13c02884a90846))) (q (q (w 0x125c23f86cf0bd2 0x11fe28182750a26 0x1492404c0e307e9 0x1aa415f81290b72) (w 0xf4405880a90d62 0x17a445883110d7a 0x1b3c14d86c50412 0x1464211842b0852)) (q (w 0x125c24c86c70a76 0x14722dcc47f04ea 0x1ff4362480d8bd2 0xd541a6844b0622) (w 0xc32409c0870102 0x18fc406481785f2 0x1b3a409c8130eea 0x11fc409881b8a76)))) (q (q (q (w 0x206a409c051102e 0x206a41cc7b9096a 0x204c35c87b90bd2 0x1b3a23fc47f0b72) (w 0x61c3fd80b10f42 0x8240ad865502be 0x194027842b0852 0x144a2dcc6c508fe)) (q (w 0x1b1c25484991072 0x13c02886c50b72 0xcc412145b984ea 0x1ab42dc84230f0a) (w 0xecc19b89310622 0x19c04c86bd0d82 0x17b43c9806500c6 0x17dc2ce85f50b92))) (q (q (w 0x1af2121c47f060a 0x11fc12186a907b6 0x1ae41eb86bc8487 0x6ca121c47f0486) (w 0x1ab428984ff09f6 0x10c421a849702a6 0x10ac35e815b10a2 0x204027824310e2)) (q (w 0x90e23f8275010a 0xcc61ec80a900a5 0x96a19bc0e3052d 0xbaa0cdc2610336) (w 0x125c26e85190536 0x137617e832c88ff 0x19c04683f10d81 0x16e613a806500c6))))) (q (q (q (q (w 0x82421583690d25 0x194031806700a2 0xf3c17e85b904ea 0x1a2dcc6bd079a) (w 0x125c21884330b6e 0x1f6433c80770c92 0x1b2c27886250fba 0x25411f45e98486)) (q (w 0xa6c0418081019e 0xac4130826e8cab 0x90c275812905da 0x1efa349c6a90536) (w 0x59c35681a9028e 0x1954349825d0d62 0x57c2f485190536 0xd3418883cb088a))) (q (q (w 0x13ac04380850102 0x1af4028881704ea 0x1dd431287dd0b72 0x13c431785530c56) (w 0x1aa22dcc2430d96 0xa6c12186cb1326 0x1ab423587688bd3 0x17a405686b102a6)) (q (w 0xf4424b85190536 0x1ae426e8791106a 0x13c431287d90b72 0x1b2c21d827500ce) (w 0x20322dcc6bd0486 0x1b2c27886230f4e 0x156402045e98486 0xcd41e0804b0186)))) (q (q (q (w 0x24dc094888b000a 0xc1c35c83d90d52 0x192421888350866 0x1f6435e867900ee) (w 0x18b42f387d70c4a 0x16e4278862f0aa6 0x107a002c2430d96 0x101c360433589c2)) (q (w 0x19403180670662 0x10a410486bd0876 0x17a436787bd0856 0x1b2c27886250fb2) (w 0xcd2198c5b90486 0xa6c19886a90252 0x154c00284970a32 0x13c4316862f0bce))) (q (q (w 0x1613a82430d96 0x1b14211824310e5 0x112c1a64331800a 0x205c043808106aa) (w 0xcc400286c500a2 0x108c44286c68663 0xcc435c80050d8a 0xbca002c2430d96)) (q (w 0x208c1754243844e 0x10602080c285e7 0x147a198c36507dd 0x1232160c2c10982) (w 0x8842b244e1892e 0x19e403b86490acb 0x34c044809c8b73 0x20c040804d01aa)))))))) (q (q (q (q (q (q (q (w 0x17a600285a68113 0x195623281870351 0x16e2349c9250aad 0xbc41d883ad029e) (w 0x179c2a98937083e 0x18f432086430b46 0x53e09482bf0f96 0x1ac21d8c1890475)) (q (w 0xf6c044414f829e 0x1af40a786a904d2 0xcb2044c6b10e9e 0x38c0e8414f85f6) (w 0x826032804f0412 0x82400781cf01c9 0x1ac2104c063009a 0x18a444145b98f96))) (q (q (w 0x48c153897c8c53 0x3b417882eb0bae 0x192411384bd08fe 0x186413a82bf0cf2) (w 0x16e432185530c7e 0x11fe35880890d5a 0xa6c28c84970c51 0x9d435882bf05d6)) (q (w 0x224356822708fe 0x22429385b08113 0x22623f86b1057e 0x59c0d0c1a10881) (w 0x128c2ad447f857e 0x17a44b886b48a4f 0x22e428f86430aa6 0x1eac3658089048e)))) (q (q (q (w 0x18a600284ec8b73 0xae435a85e90111 0xb0c29045b98b72 0x57c4e186ac8bd3) (w 0xc843f8846108ce 0x10de00284370d72 0x1ab425d814b1281 0x1dc32487f108ce)) (q (w 0x16e425580050cf2 0xe461d583908297 0x156c0f081db10bd 0xc1448b839100c2) (w 0x24dc21b814b0d72 0x189433c80770c92 0x18ac410854f0c32 0x12ac278862d0bce))) (q (q (w 0x1af436582c30b72 0x13c431187a70a42 0x52e2dc84bd0d96 0x52c36284b50b71) (w 0x78625a86c48297 0x13fc12d439190fa 0x172c2a482cc8757 0x91c0a588b90252)) (q (w 0xecc49844378112 0x1ae401d8305086e 0x16e4255800512f6 0x91c0a588b90d7a) (w 0x1ab42dc81e10112 0x2242dc814b0722 0x2260c8824c8077 0x1af20a5c7d90861))))) (q (q (q (q (w 0xc0c1aa4191914e 0x5b62a1816c83c3 0x138c30b85550a7d 0xfc21c8c3b30932) (w 0x1ec431642098412 0xecc094843789f2 0x11641e286bc89f3 0x144c25484c30a62)) (q (w 0x13c028853b0a06 0x9d401d86cf000a 0x1b2c12786ad08ca 0x1de441d44f989f2) (w 0x10c43de81e08a87 0x13d424c86250fb2 0x1b2c2a186ad08ce 0x21c04086c70322))) (q (q (w 0xd520f0c4f90d72 0x1fc418d83e3061a 0x21c040805108b2 0x1f744544543800a) (w 0x1ab40a984f50c4a 0x2ec277854308ce 0x78426184f90d72 0x1b2a0f0c03b0d9e)) (q (w 0x13e435c81e10322 0x53c27088348323 0x78600280670d72 0x25042ab81210081) (w 0x1dc32485930a8a 0x274c31687d70cf2 0x13c431287dd0132 0xd9c20382088083)))) (q (q (q (w 0x10424b848f091a 0x1af40f083330632 0x80c25b84ad0d8e 0x1441888445087e) (w 0x1b3c13a800500ce 0x13c431587750076 0x11b2028c1910d8a 0x1234418834f0762)) (q (w 0x20424b84990d8e 0x1f742778005010e 0x13c431687d70c4a 0x8ea033c3330322) (w 0x1f5c19980670b26 0x18943ee80510c5a 0x128c42c405189e2 0x1ae441a88d70942))) (q (q (w 0x192404c89d300a2 0x1f742ea867900ee 0x264a028c4f10c4a 0x102033c27510ee) (w 0x138c27283ad03fa 0x1dd42208619106a 0x64436284f10c56 0x10424b80668083)) (q (w 0x6a2020c0510956 0x20428285070cb2 0x4fc2764051810a 0x14032818700cf) (w 0x11a41c640878322 0x4860428081035a 0x1440908265010d 0x10cc21886ad028e)))))) (q (q (q (q (q (w 0x125c01d86cf0b26 0x104365853b0a26 0x10601d86cf04ea 0xec367853b106d) (w 0x146020876d0c56 0x1042fb859d1065 0x14413a85170536 0x14615e82ec8083)) (q (w 0x1d5a043c17104b1 0x274c078894507f6 0x16dc33c80770c92 0x52c00388668243) (w 0x64633c80770c92 0x1ae20f0c6510d95 0x155c01e81e11016 0x64425084a30aba))) (q (q (w 0x208402080770c92 0x91c13681890c56 0x13c431287dd0b6e 0x261c01e42038d96) (w 0xc141d9833d106a 0x1f6402080770c92 0x82631588210c4a 0x28412681690a8d)) (q (w 0x4840258095019e 0x1dc32484a10946 0x1aa433c80830102 0x16dc31187530082) (w 0x1b2c27886250fba 0x5a63f0834c8243 0x119c36281210321 0x80c10486b90d4a)))) (q (q (q (w 0x1f7413681890b6e 0x91c36584f10c4a 0x64605686bc8243 0x89c0c7815f04c2) (w 0x8bc16986ad02a6 0x1aa409086b104c6 0x13c4315854f0082 0x486365803b0d9e)) (q (w 0x1aa413188b70d59 0x23dc2f842038082 0xa7c15088450a32 0x199c11381630536) (w 0x186433c80770c92 0x1ac431785530c56 0x78410486b882c7 0x8fc0938095019e))) (q (q (w 0x58c356829d0912 0xacc124824b0142 0x48435a82030d62 0x10435480830102) (w 0x1d4c31287dd04ea 0x13c431785530c46 0x51c41e41218d96 0xacc124815f0352)) (q (w 0x18943ee80850102 0x48427886230ea6 0x1dc406641638d96 0x20c0f0c24b0142) (w 0x18943ee80410d52 0x1b2c27886230ea6 0x21409081a9028e 0x8d447442038102))))) (q (q (q (q (w 0xac40ad81370f7e 0x13c0d481470406 0x48436580850102 0x14620b1c1630d6a) (w 0xaa417388f7117e 0x254078823f0536 0x192412680a1019a 0x19e4041808100ee)) (q (w 0x1f7413a80410d52 0x1d4c31586190c4a 0x1b2c09084f10c46 0xaf415d816302be) (w 0x1d4c0b1815f0492 0x1de36584f10c46 0x20c040815303c1 0x18943ee80410d52))) (q (q (w 0x48427886230ea6 0x3c603b86ad0d96 0x11842ba83c90171 0x1b1406680d50986) (w 0x57c0b3829b012a 0x63c3df82410d8e 0x20403181531076 0x10435480050106)) (q (w 0x153c31287dd0fb2 0x91c09084f10c56 0x1dc35682270d96 0x3c415986b50562) (w 0x8fa031c03b0d9e 0x254276822f110e 0x13c431287dd000a 0x1636580630d62)))) (q (q (q (w 0x20400281910199 0x48402086a90106 0x206a002c0630d62 0xabc28b80050076) (w 0x9d4027804d045e 0x9a432a81b280c7 0x1aa4042808100ca 0x1ab2020c0050082)) (q (w 0x8d40ad80410f6e 0x18c027804d055e 0x145c14d8513092e 0x9d401d86cf0a76) (w 0x60a002c629000a 0xb4c12c403b827e 0x1fb420d4041845e 0x13e005864a809b))) (q (q (w 0x176a031c0050fc9 0x14004800d0016 0x266a03bc82500cb 0x2344ce40818846) (w 0x2161cd814e8107 0x19ca066c22f1341 0x109c46f40f18856 0x58e1d287d28243)) (q (w 0x134a003c01d000d 0x1a0a0c8c4d100e6 0x127c4d741e18466 0x13e002804e8407) (w 0x45c3c342098432 0x90610681b08477 0xd441a9837d0619 0xaf610d84d484eb))))))) (q (q (q (q (q (w 0x14c21c6c4cb0a65 0xe321d8c40f0992 0x10c068438d85b2 0x4b6095812d01fa) (w 0xed224fc17504b1 0x1d621bac39306ea 0x240014393829a 0x234c38c44d1800a)) (q (w 0x138604680e489a7 0xfdc1f780fb01c9 0x150e08b82dc89f3 0xda22aec1530dcd) (w 0x52c2e145b986f2 0x18a61b2832a8be3 0x212324c4bf08fd 0x6d423b464b87ae))) (q (q (w 0x1956091897c8ca3 0x69600281a50089 0xf8a32cc1b503ed 0x44c1f843e38086) (w 0x44427046738236 0x19e6267853889c3 0x1e5a341c0b104c1 0xbec1b346a588ce)) (q (w 0x84c0e843678736 0x74624684910856 0x2c004800d0b55 0x12d40d046a9800a) (w 0x1a1c10c81828343 0x8f2356c4eb08ba 0x1674124818f05ce 0x17b42fb87530b12)))) (q (q (q (w 0x63e0b38153086a 0xfbc173c0fb09c1 0xe7c2f6c3f70f42 0x117411d845a8d63) (w 0x258211dc00504ba 0xfba35ac005001a 0x1402f84a506ba 0xf541ec80b48d73)) (q (w 0xe5424746bd879a 0xf7402246c5800a 0x14231834f0696 0x14006895e8d8f) (w 0x12c06c85668d97 0x159e131889481b3 0x34005803708bd 0x1b3e002804f0012))) (q (q (w 0x8f23a7c31f08bd 0x78e0aa843303c6 0xe52177c00505dd 0x1402f4395800a) (w 0x1da6002878680bf 0x112023c005008d 0x143c44045800a 0x129600284a48ee3)) (q (w 0x22006c0050019 0x140054009800a 0x191600286448017 0xb820bfc00502fd) (w 0x1432642e1800a 0xe00280028c9b 0x1615682ab00bd 0xae427985ad04f1))))) (q (q (q (w 0x1de626785328b5b 0x24720e5c1cb0015 0x153442e4785844e 0x21144be44bf897e) (w 0x99c13280448a9b 0xbac3ef823c8f0f 0x37c1af805e8f13 0x9723cbc3f107de)) (q (w 0x4e40d647ab82f2 0x133c268413f827e 0x119c22f41ad899a 0x109c21280328f63) (w 0x6bc0f6822a8f7b 0x2c00a422b8362 0xa4200ac00d0012 0x25c4be46518ca2))) (q (q (w 0x2cc22b83d48f7f 0x2c41ea44578822 0x46c10d800a8fa7 0x3431847df874a) (w 0xc9c23047e18012 0x47e16d811e8fcb 0x1fb63e9840f0011 0xda0d6c0b30359)) (w 0x13343a7480b864e 0xb6c05782608e9f 0x1f4c20887ec815f 0xfdb)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222653386375172),(1,927837191354376338),(2,13691756731),(3,310768717132857350),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,117661570023582),(11,8338802108714667991151),(16,8120664105),(17,1062978720179380399),(18,1148547113099509926),(19,3416100),(24,106663500726409),(25,106663500767378),(26,106663836401810),(27,109414427410578),(29,819753550150434983),(30,145138219417609),(31,145140366901257),(32,1148520721666203814),(34,11275534473),(35,13423018121),(36,13423149193),(37,14610163604140780027908),(38,25703448656),(39,113261375971486),(40,1441184869798641695),(41,69521425950597087592202390),(42,986407080079646870),(43,1720444883825385534),(47,13691617436),(48,14351918195407746891782),(49,113262516822174),(50,8781690634858308944030),(51,15167971491),(52,106663500832914),(53,106664373272722),(54,113812473921682),(58,27984732180),(59,71939646596776409353797790),(64,127008827916394),(65,100065961246871),(66,126457461932231),(67,7010591510958326489251),(68,2029326516585909895176),(69,1269909),(78,10470203538),(79,10470228117),(81,851282594758877330),(82,152834129723415),(87,9408663734191356371091),(90,819742003801809042),(91,963857191877664914),(92,963870386419851410),(94,1724912746170343449),(102,1148521271623344298),(108,65798368007487139863547262943834980356),(109,262457192598933338478252097563),(115,8781695141206178521257),(118,175926021586973),(119,23622918173),(120,1062978718233223331),(121,126033911165968225795260436),(129,121510666272957),(132,1121523315305283753),(138,1004406083547381919),(142,175942530482221),(143,9408807852129016660127),(144,1071983718196175011),(146,528164761795893291363009640404615000358916),(149,10805821596),(150,65289410679062857648423062),(155,1400997),(159,8560095491302897246344),(164,12685025454),(165,27985281092),(167,1035941177617612999),(168,8121049156),(172,11275640994),(173,11544076450),(174,11544101029),(176,1612349146650714147),(177,8670987650768714547362),(180,886430357797342332752749248615),(181,589329282504743889796995547298),(182,16322195845417702990594052),(191,571994494771393794046346641558),(193,819750800968704162),(194,7158066367311622250537),(195,1035927981531652258),(198,9408686257138100986026),(199,56629412683817),(200,139654017663206),(201,162730472685576),(205,8597038522895112151190),(207,65289669010055928265121957),(208,69825901084710),(210,101716705083529),(214,9408915964910835785879),(229,1058459173606678686),(232,71939794188730202729169068),(236,1342130966160039973),(239,175926021562405),(240,968378385838825619),(241,23893278765),(242,1450155),(243,1121523314097201315),(245,1071985919098699949),(250,130304812990620),(257,23891632173),(259,199020128329770),(260,131405465313438),(273,93097618611288888882282500),(277,8560118008201522495624),(278,11879678120),(285,574474002033287802400930152614),(288,70124745022643199228035208),(289,175925887311904),(295,4899282969),(314,8560262138234951712904),(337,7932955736791659724953),(338,20670013469),(346,21475319839),(350,1076488969238724799),(352,210015244574767),(354,1396185707433091094),(355,210015244214319),(356,210015244214303),(357,195730250375236),(358,153933775577096),(367,139650796044470),(368,140752388325595),(371,121508518387863),(375,130307900022971),(377,111232982473814757773639728),(388,128106796474565),(389,13423386818),(390,13691822274),(391,13691846853),(394,179225630408775),(395,8338914723448055431363),(405,963883583378350274),(406,1035941177416278210),(407,1035945575865450695),(408,1058467972988494019),(410,1585442998010216480),(411,8080520683831013228691),(412,202317522083888),(435,119860459299015),(440,202317522116677),(442,1712331),(454,1153061708111470767),(456,7382851657),(457,22971214052801172918550532),(458,15906726044),(459,7248240681),(469,77682671366174216857993366),(471,202317522083881),(472,1153061708111732943),(474,14027440332),(475,14027440328),(476,14027423944),(497,9150562459340311437449),(535,23891632196),(539,8120827936),(540,23891640325),(555,77077839584549566758051999),(575,572017632728244265),(579,70730351788226115544473747),(580,175925820317728),(590,23891632205),(591,7010591510958326538409),(594,14832853164),(607,69826169856038),(616,113261375897751),(617,1477307135037325382),(622,1035952722691031239),(624,102265051635863),(635,614088383898493834126666432648),(636,8191340768108593004690),(645,1153058407294771353),(657,210015244632123),(659,14315164335341316472836),(671,23891632201),(672,18790686742),(673,860289795624386711),(674,216056316608516),(675,218255339864068),(676,3547417),(677,70730351788226115544768659),(678,6490571636079399881589655332765700),(679,3481897),(680,2302073),(681,3547457),(682,3449189),(684,3252489),(685,14315015698961427202052),(686,102265856147493),(687,3547451),(688,14942204997467551956996),(689,3416427),(690,193141617527008043445176549380),(691,65289927183393321821347976),(693,169328817528867),(696,3449113),(697,2695449),(698,855787295843999891),(699,3416379),(700,11275329595),(701,128657222787183),(702,3186987),(703,824256599484973119),(704,1058466323385409690),(705,3449129),(706,210563859578928),(708,3547433),(709,3219787),(710,1121523315238314134),(712,8375794705192021311634),(713,23891640361),(714,3547447),(715,3449141),(718,3547445),(719,175925887311897),(721,3449143),(723,15168135351),(724,3383611),(725,873800593164091450),(726,572023677156548650),(727,873790697559441448),(731,2523165),(732,1053963822665654466),(733,1035934577795940454),(734,3187015),(738,28253716521),(739,3449173),(740,3514697),(742,3187019),(743,927837191354384408),(744,181971456147460),(745,9408897926320587399322),(746,3416405),(747,202317387923497),(748,1144045709810909342),(749,8781690634857503539346),(750,900826588974825544),(752,128658296758419),(755,3514721),(756,25636626463),(757,972895730032459922),(758,77077212341207866380173498),(759,28186763326),(760,22079701060),(761,140204444598494),(764,3023207),(766,15906717853),(767,3449161),(770,3383659),(771,855787295844024467),(773,3481963),(776,8120664084),(780,3481969),(781,1062978720179642575),(783,9371950409822120460434),(784,1053948976305422442),(787,8670992153819391287450),(788,71032472540147332377280711),(792,1144020968852832382),(793,1116999371088609400),(794,873798394140835894),(795,8707921672962852905130),(796,463903750927867945),(802,71939757254703061325463715),(803,8670987648569087393987),(804,572015983460802601),(805,9187514495933093601479),(806,140753260478620),(808,896326019355865056621791903851),(809,1071986469458256035),(810,24482445145827549491806212),(812,8707709976289488437291),(814,927841590474686518),(815,8781695141208057569449),(817,66527836340265),(819,1441184870067265577),(821,873801144262352950),(823,69520023853916902279889046),(825,120960977461407),(827,199018987479114),(828,1148544913472209071),(829,1153058409375260841),(831,923340188796805266),(833,7932955736241568268435),(835,1071984270166769859),(837,1004420376862843026),(838,180333329301511),(839,69827109380134),(841,1193505031496794116),(843,1144036915261587631),(845,1630362445917511754),(846,1720503712730832955),(848,14966989000),(850,8523413693780588830886),(852,927843789497942074),(854,574474001000288147571924598946),(856,631421661544606689548570247354),(858,7600842277073078861864),(860,999919526887129244),(862,67103315993896003271114898),(864,119860593279134),(866,1071985919098437788),(867,75264155603631956639121576),(869,9150512897751291936888),(871,8781695141206715383966),(927,8560329690579088072873),(928,972895730301067417),(929,1071986469458452675),(930,534854781291855223646099546248),(931,8338914723447854104771),(932,1121523315708190921),(933,1148538865957069002),(934,1148547112361484495),(935,9408884439712907468966),(936,2941049),(937,3383607),(938,2804071747784301133828),(939,22971214039294222327136260),(940,22971214039290374036439044),(941,23892107372),(942,1062978719374139562),(943,213857293352964),(944,1612358492768493638),(945,140204444467390),(946,27717001295),(947,9408681751339450286230),(948,131404995747998),(949,57430913249739798144680103),(950,3481957),(951,999920078253678739),(952,1148549312122773662),(953,1148548761293119647),(954,3481959),(955,8120655913),(956,1153061707843092655),(957,7010609527555657932954),(958,8191345281054270775475),(959,17181548747),(960,1616818657256849444),(961,7010605019008228155546),(962,175926021529625),(963,136901614297225),(964,34088887386148),(965,199018987479082),(966,1071985917487964323),(967,9187383865151929393302),(968,23891353636),(969,3383655),(970,2941237),(971,8670969634721742938284),(972,1040435979809480854),(973,2523141),(974,495455339551440964),(975,128656686538949),(976,1148538315932745878),(977,24764055620),(978,66527836299334),(979,3383679),(980,8121057321),(981,8523224525002509721750),(982,23958356004),(983,999917328065355935),(984,8781690621113876684966),(985,572013782424338437),(986,210563859349552),(987,7248248873),(988,7382859849),(989,3137657),(990,127008827957394),(991,200560190634605772989733584900),(992,986406529182982294),(993,17047027771),(994,25636626511),(995,1058466873409560730),(996,8523309097),(997,25636626487),(998,170432825581606),(999,188180185631259202587132502020),(1000,1148548761762881719),(1001,999917328065290387),(1002,1153061706769293471),(1003,3514649),(1004,3416421),(1005,8523817070),(1006,3416373),(1007,131406606360739),(1008,9371873826636075090046),(1009,8120926281),(1010,8781690634858913095846),(1011,414375150746861588),(1012,170428262178854),(1013,2531609),(1014,9408807860375689478291),(1015,69825901330505),(1016,8781695141208057897161),(1017,1153061707843354831),(1018,1153061707843297487),(1019,1148521271623344282),(1020,8781695141208057634985),(1021,196821105041446),(1022,196821105041478),(1023,2916357),(1024,1144019321196175518),(1025,23958904939),(1026,66527366266918),(1027,8080529691030267969683),(1028,990912328102273171),(1029,1040449724778561682),(1031,204805),(1032,999919527357014163),(1034,1616836251590639624),(1035,15235383493),(1036,1121523864993988761),(1038,210015244632119),(1039,210015244214327),(1040,3481929),(1043,67103463630901187827941534),(1044,12819243180),(1045,14832672962),(1046,70126220762173494508462216),(1047,1144036913717919918),(1048,1663173),(1049,20670021657),(1050,23891640393),(1053,23891632169),(1054,20670013476),(1055,153933305790472),(1056,1148547112294277310),(1057,175926021677081),(1058,175925551824927),(1059,210015244607591),(1060,8707921672963121340618),(1062,572017629976780838),(1063,69826370789414),(1065,13758865594),(1066,2287643980713353723912),(1067,71032767638504118662086810),(1068,28110329409316408539529220),(1069,170428262178838),(1071,202317387866160),(1073,25636626535),(1074,25636626539),(1075,8121057316),(1076,4161241113),(1078,25636626491),(1079,70730351788226115544826010),(1082,8781690634857772146851),(1084,8121049124),(1085,9187302805307043135638),(1087,17180762205),(1088,23623073865),(1089,202317522370601),(1092,23623073817),(1094,837767947586076827),(1095,128658297348243),(1096,172627486793754),(1097,1612349146650828835),(1099,71335294344912241560248522),(1100,1071986469458731210),(1102,4899438633),(1103,3449191),(1104,3137895),(1105,8523276326),(1106,1612349146650828841),(1108,20669825049),(1109,1121523864994128056),(1110,23690469431),(1111,23892697156),(1113,8523251547150365376681),(1114,196819762864198),(1115,20670013481),(1117,8523817063),(1118,6789163017631221293095),(1120,71335294326897291684176051),(1121,170434436251703),(1122,1148548761561784510),(1123,193520221102105),(1124,972895730502492310),(1125,202317320757289),(1126,24482555826290342481674244),(1127,1017915782582255762),(1128,8670825501939333480611),(1129,22012305478),(1130,9445854480257496055977),(1132,1153061708111864030),(1134,1148547113099706558),(1136,1441212909090226208),(1137,1044962122310475847),(1138,855787295844130979),(1143,1071985919434211494),(1144,9187518980837935972488),(1145,1067481766225600674),(1146,8523251548799699968169),(1149,8560293671679284551816),(1150,8781713157803979694253),(1151,17181671533),(1152,1153058409375260825),(1153,1153058407294886041),(1154,2883601),(1155,1153058409308414153),(1156,1144014369366466619),(1157,22013345799),(1159,3137857),(1161,128656283091025),(1162,202317522141225),(1163,23622950985),(1165,999917878961954969),(1167,202318663213129),(1171,3137851),(1172,128657827389637),(1174,23891386409),(1175,24696963149),(1176,12101424440460393652249),(1179,2883613),(1181,21542436884),(1182,75264192528649149941842056),(1183,195720318099492),(1184,23575750736078931264323588),(1185,20855593854968621271400452),(1187,19864559633),(1188,1040449724912951449),(1189,1144020970262388862),(1190,4161232921),(1191,27918327870),(1192,12212095882857438904326),(1194,1121518367435841689),(1196,193519348686880),(1197,25234964487),(1198,1878035133500973082),(1201,8120655897),(1202,855785096552505507),(1203,19864559623),(1204,8781690634857772146863),(1205,120960977551519),(1206,15772041379),(1207,15772082339),(1209,15168102547),(1210,74961924180252394809081976),(1211,1157555411262070986),(1214,24482445145825900224364548),(1215,109962437730344),(1216,1414224301640876091),(1220,210015244607550),(1221,24696963089),(1222,8523702340),(1223,210022426263679),(1224,20737515561),(1225,8120664089),(1226,180333329285137),(1231,1148544913002586302),(1233,28253716516),(1234,3023205),(1235,196270208417833),(1236,66527836340304),(1237,855786745484386458),(1238,990912328102273181),(1239,23891640365),(1243,120960977215644),(1245,1121515067961442473),(1246,1153061708111863998),(1247,59377789141033),(1248,1153058408301404313),(1250,1153058408234295449),(1257,20669816852),(1260,21475344413),(1262,999917328266371222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108574,get4 s2108574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfa3a7c4670e9d 0x97a406c4670636 0xb6c006481382ea 0x8c4034481b85b2) (w 0x20ec24c89a69047 0x11843de87a0904b 0x20e6418834e906f 0xbc23d8c3210f61)) (q (w 0x4a43e746558caa 0xe4c1e147cf824e 0x175424e83938f22 0x1f82425c3050fb2) (w 0x8dc14c47e18016 0x1d463a8844090a3 0x2176088808d0171 0x16ea430c21705c9))) (q (q (w 0x5c25a84af0102 0x21ae1418518802f 0x1c92438c0050a31 0x14f42894873885e) (w 0x21f621384ec90ef 0xfd2442c23509d9 0x1e12435c83110d6 0x1ccc36e8865121e)) (q (w 0xf32443c7370dde 0x1b72445c347067e 0x272421c70d1086 0x3f606880d301fa) (w 0x1c42033c06708c1 0x3dc07248958f86 0x46c08983f281ef 0x229e29685129137)))) (q (q (q (w 0x84c24748b187e6 0x54439d48b98436 0x13cc39348bf8e7a 0xb5416b800a91af) (w 0x5160e4814491b7 0x237e19f82f50615 0xd161a2837d061d 0xc2c18780110cfd)) (q (w 0x2dc07b80d491cf 0x3e428c40f7811a 0x23a620b83d109c2 0x1382475c42f0e75) (w 0x237c47448ed81f2 0x229c473834700e6 0x1bc41883f507de 0x2433f830c914f))) (q (q (w 0x226c3a588b1001a 0x226c45382e31062 0xa2c276467f9062 0x229e232816a9137) (w 0x38c458c5eb0c3d 0x21ac33f48e787ea 0x21ae04680b68cff 0x23a600680090bd5)) (q (w 0xbdc03648f7880a 0x1cc16e48f98f3e 0x203e407864e921b 0x192487c27b0e21) (w 0xf6c041491189ae 0x202248cc3d5079a 0xfba48ec009073a 0x15a490c76f11f2))))) (q (q (q (q (w 0x23f40e840579142 0x44c07241d18436 0x18ac46b48a181f6 0x206c467476d8eda) (w 0x206e00980110816 0xf4446bc25509d9 0xb7c08d8073082e 0xfdc40d811b05c6)) (q (w 0xc3c00883471142 0x20c446f882b102e 0xfda16fc67f0706 0x206e03881130f3e) (w 0x1b247ec8a107ed 0xfda491c2310466 0x24ae1e9892589c2 0x714005842b0c6d))) (q (q (w 0x24ce1d2800c8c6f 0x118249ac7c30e11 0x1014031800d0436 0x1f0c38949398236) (w 0x441b288fc928b 0x255e01881a892a7 0xf9c24683a509b1 0xa2414081f692bf)) (q (w 0x2586415867e8503 0x5624b8c4070799 0x8d40ac4979910a 0x206e08d881a82b3) (w 0xfda4bdc1c70925 0x102c006489b9136 0x1db4439498385aa 0x14524c2c9710edb)))) (q (q (q (w 0x261425282ab0a7a 0x258417a82df0606 0x19fc1c1830f068e 0xfdc08d8932930b) (w 0x124c45c8743051a 0x2614146c2f905ee 0x7da3a1c2df12c2 0x1b2499c213041a)) (q (w 0x260c44d48119022 0xb944bc89329137 0x226c25285a70556 0x19fc1c1830f08d2) (w 0x206c17c82f70e86 0xa3616f8961051a 0xb7e25a84af0e65 0x1c3a33fc00901c9))) (q (q (w 0x25942f547438572 0x10241e881e109a2 0x13c130481b880a 0x1462001c0090006) (w 0x1d0c290489b90a6 0x20ac44d830c8e87 0x2c4215803292c3 0x19724b2c3d109da)) (q (w 0x714249497988fe 0x72c24749838856 0xafc37b41cb8856 0xfbc1cf879e930b) (w 0x98c43549878a72 0x21ae0ba825904c2 0x84403240038006 0x10342948025091e)))))) (q (q (q (q (q (w 0x2374211861b137a 0x208e1198822932f 0x70626581c1091d 0x2666386881f0dfd) (w 0x854249499b896a 0x4842ed499d891a 0x90c37545db80ca 0x139c0ee84e29343)) (q (w 0x9dc2d485c083bb 0xfd4205879e8b53 0x3e444645c187e2 0x1aa443687e08f3f) (w 0x21261b188489363 0x223244bc363112d 0x266c28e40f581ea 0x26ce15c870c9337))) (q (q (w 0x1872484c9090e25 0x15e438749b58b92 0x26e627083f08af3 0x1a7634e88650e1d) (w 0x270e02784d104bd 0x1fa24e3c2b90e0d 0x12d429147e982ce 0xfd44b5888c9393)) (q (w 0x273615986fe9397 0x11fa4e7c8b70ddd 0x1cc34b49d1896a 0x1b9c25788248d2f) (w 0x13622bcc7c30af2 0x2a4eac48d133a 0xafc3814145828a 0x1c9432486fa93af)))) (q (q (q (w 0xa62324c7230dd6 0x90c37849db839e 0x277e15f86fe8487 0x1ac03680691221) (w 0x18cc0a8862093c3 0x65e0cb821c93c7 0x221e39b89df110d 0x63e37a818f0e09)) (q (w 0x27824f2c2850a31 0x11442ed49e7846a 0x27944f18427028a 0x263431844518816) (w 0x5f400545db8c42 0x22fa0a2c427028a 0x264c36f48bf931a 0x9b406a88bf0e72))) (q (q (w 0x21d4472829b0256 0x22fe21383a508c2 0x176c45f82350289 0xfbc04e815d08a2) (w 0x119c40483f512d6 0x16c02e83470692 0xc34185883111be 0x5164b0828d0606)) (q (w 0x5761d083a508c1 0x114643284af0b09 0x8639c80210de1 0x130c19f88c50655) (w 0x161630d828d132e 0x18cc31880170fb5 0x22fe11b84ec8bb7 0xaac28c45db8bb6))))) (q (q (q (q (w 0x258246fc9610f2e 0x5142c284230bb6 0x176e07082988b0b 0x161411a81cf0016) (w 0xa340a2861b0046 0xafc380402392c2 0xddc06f805e828b 0x5422c2c3ef07e2)) (q (w 0x202431986210606 0x18ce4b089211252 0x1c9c4c981510dbd 0x274001885d019e) (w 0x724148829b0256 0x25c44c3840b0016 0x11ac1a38349067e 0x8c146830308da))) (q (q (w 0x3843198235001e 0x21dc4b085c101be 0x5be0b7821c8b83 0x276a319c8df0b81) (w 0xa1c24948e5846a 0x8d4468498787ea 0x261c1bb800491a3 0x13ac1f68856930f)) (q (w 0x3c41f688e490af 0x1364294851281e3 0x1ac03682870922 0x261c42b880907ea) (w 0xa3431980f10a32 0x8e2e0802312c2 0x14ec27d837711cd 0xab4155851300be)))) (q (q (q (w 0x8c4b0828d01e2 0x1c02078c8df0a32 0x19240c743778932 0x1706068818f910e) (w 0xc2c04e834908d2 0x1472319c3030172 0x1cec48982df0f6a 0x192424c84508c93)) (q (w 0x12b43d184e68f6b 0x1cdc38f83b30932 0x8b423486490f6a 0x1014005821d043e) (w 0x5040c882590c66 0x13f427688b110fa 0xaac289853b09f6 0x25ac06f8285050e))) (q (q (w 0xc0c494880907ea 0x3c40118961051a 0xaac2c240238a32 0x8e4b085190046) (w 0x25ac44b899d0019 0x16163e5870081e3 0x7da0c1c18302b9 0x16120cbc1bf032e)) (q (w 0x200c218458590ca 0x150436f46338e72 0x1ce424c86328c93 0x84410a84608c67) (w 0x1ed61d284d68f47 0x200e20284090019 0x25ac27682850145 0xbe442bc51907ea))))))) (q (q (q (q (q (q (w 0x8e011801105ee 0x70e11a81c30531 0x1292443c82b0045 0x119c49a4897838e) (w 0x103444b89d5061e 0x21244ce8803001a 0x8c1f383830eba 0x1dea424c88705f2)) (q (w 0xc0c3b6477b8556 0x263c47548979092 0x189431187d90f4e 0x18ce319873c9163) (w 0x25a2458c8b109e2 0x23ac34e851d0956 0x189431187d90f4e 0xc0c31988b109e2))) (q (q (w 0x200c3bd82f905ea 0x8c1f484a5110e 0x212444b8407051a 0x1a760f4821c8c67) (w 0x70c4d582370c3d 0x8c1f4828d12c2 0x1a2c27e85c08c3f 0x26ac1178515013a)) (q (w 0x15e44a245c18556 0x118c4af85c10af3 0xc3c1a3834908d2 0x187c34b801105f2) (w 0xa3418184a50802 0x18cc01183e90706 0x1bac24c87b68b83 0x1d7418784690e4a)))) (q (q (q (w 0xa6c15581e912c2 0x1704252853b0a2a 0x7a631980230706 0x8c2e0c383061d) (w 0x15e43bd84a48c3f 0xf4440b84d113aa 0xd1c19f846908c6 0x101c20284090c3e)) (q (w 0xf9c1c1828d03d2 0x7a6319802307d2 0x23e219fc463061d 0xfdc0e189ab046e) (w 0xdc01983d28387 0x18ce15c89088c3f 0xe9c0068229032d 0x25ec070846d0322))) (q (q (w 0x205c184828d0556 0x7a41fb84a5068a 0x20c40118383061a 0x1c44ea876c868b) (w 0xc0c1a2892b01ca 0xc3c1a388170612 0x7a41fb84010022 0x20c40118383061a)) (q (w 0x1a2e4bd876c868b 0x1c9c38489630db1 0x394086809d019e 0xd144b8868b09c2) (w 0xd1c40b83090606 0x1004008830f0692 0xc340f483f7094a 0xd1641880230706))))) (q (q (q (q (w 0x217427e80d3031d 0x3842d385150256 0x205c18182ab12f6 0x10042528349068e) (w 0x222c234883107ee 0x8c1c1830f068a 0x27542bc40d383d2 0x205c06980e500e2)) (q (w 0x20c41fb84010022 0xe0c187830d08d2 0x1d8c1a281e90046 0x34e0f4828d068a) (w 0x1c7a0c7c5550bc5 0xf343b6430d8672 0x205c187897b068e 0xe0c18183091062))) (q (q (w 0xc2601184a503d2 0x4407287c11269 0x7a417b83f709c2 0xc244b082f50802) (w 0x8c1c1830f08ce 0x3841fb42f581a6 0x222c3b642f7801a 0xc0c17a88dd061e)) (q (w 0x7a40118383051a 0x26d449841e981a6 0x34c19f81e8851b 0x32011c0230706) (w 0xb3c00441e986c2 0x34268805285eb 0xc2604283d480a7 0x1b2a1a2c22f0cd5)))) (q (q (q (w 0xc5c03643478012 0x37c1ae805e862f 0xc021a4c3f107de 0x86426c43838632) (w 0xcde11b83368cd7 0xa6410e80e10015 0xb3c005468b846a 0xd841fb46cb85a2)) (q (w 0x24743b747638516 0x21264eb873c8f6f 0x8fa443c2df0a3d 0x3741f847958f2a) (w 0xf541a083ce912f 0x182e305863e8683 0x912458c91309c5 0x34a46fc09b0552))) (q (q (w 0xe22069c303115e 0x12943cb48af86be 0xbc01684448f2f 0xdce1b9843091cf) (w 0x5960b284c10881 0x1ad2260c4290c8d 0x1f417846478012 0xfc0ca46b580f6)) (q (w 0x10a41b28382807f 0x10ac11a8644832b 0x10240e680088707 0x25e04b80be8c8b) (w 0x7da475c03d0679 0xda20abc157038a 0x1d641e141c580da 0x1f642ea83928eb3)))))) (q (q (q (q (q (w 0x26cc2904393860a 0x23e627886230f4e 0x21a48ec175009d 0x35c44840878462) (w 0xa74175492987e2 0x25ec27582969257 0xf9c1f482ab038e 0x155c4754931894a)) (q (w 0x53442c839291d7 0x257e44788be8727 0xa4a4b0c1bf0521 0x1eb421a49638426) (w 0x25a61c984348f5b 0x1f6a4c3c9c90da9 0x14f428b47db85be 0x265e2b186769327))) (q (q (w 0x129420081f30c99 0xe7c26c499d8a7a 0x79411486c50926 0x207437b44d9894e) (w 0x100432649b58a46 0x4cc4a049c98a7a 0x16b41648625004e 0x1a64334870d09e6)) (q (w 0x12d425e84bb0d86 0x1a3e0af868e8b5b 0x16b434785230e19 0x1a3e02181a90f76) (w 0x188c3d385ad1369 0x7bc347826309e6 0x26744e4829b0556 0x16b6235846d094a)))) (q (q (q (w 0xea425a80d302d1 0x51c433416989c6 0x26762d689928d1f 0x13cc31187a71369) (w 0x6a24dac4b504c6 0x144a4e4c1f303de 0x22f22d6c53d0b5a 0x1dd427287fb136a)) (q (w 0x12d4021862b0c32 0x11ac236868f09e2 0x16b424b82ef11f2 0x18640b445ad933a) (w 0x18f431f8555113e 0xe54200851682d3 0x144a347c53d0a2a 0x8f245ec00507fe))) (q (q (w 0x804000858f03b2 0x15dc3fd8279026a 0x18f431d8597113e 0x19c438882b90a46) (w 0x22f20ecc4b50d3e 0xa6c29e81d905de 0x11cc2d687350d1e 0x211a2d6c7db0403)) (q (w 0x11ac236804302d2 0x1ce424c873505be 0x1c9a0b4c5ad0402 0x11ac2d6816907b2) (w 0x15543ad81a882d3 0x114431e815f043e 0x80624c898f097e 0x11461ff80050a29))))) (q (q (q (q (w 0xfc41a0808d0145 0xc1c2ab81248b5b 0x274c1e185450ebe 0xfe425281d50132) (w 0x1b7433486990d86 0xb1c3e28940824b 0x49443b42c78592 0x18b42ea87dd0fae)) (q (w 0x62445d84f30c4a 0x5a4235833308da 0x129425387da824b 0xc1e17789928593) (w 0x262c1b888e70ea9 0x1dd43ff84330862 0x189431587d90c32 0xe5407484f1096a))) (q (q (w 0x155e3ed8125092e 0x274c16383070e19 0x19a434c86c30132 0x18943ee86230f4e) (w 0x5a416486dd09e6 0x1cca092c557024a 0x188c3d3812510ca 0x762092c55709e6)) (q (w 0x24a0b4c711053a 0x8cc058834107d2 0xa6c45e81d8858f 0x49439a853d0a2a) (w 0x1c21841d988e6 0xbbc28b42c98866 0xc1e1ca840105df 0x764239853d02d2)))) (q (q (q (w 0x1a0b4c1250e6a 0x1f740a584330b6e 0x211c31d81d98fb2 0x1cd424c86c90d3e) (w 0x49609281690e72 0x1d620b4c5d106b1 0xb240a685578942 0x1c4c152883d000e)) (q (w 0xfe4252845103aa 0x1f6435186750d9a 0x13d431287dd0baa 0x3a400345d18a26) (w 0x125c1ca88670862 0x13d431287d90ba2 0x1ca22e8c6a30d9a 0x1b8c021834d07b2))) (q (q (w 0x19d419981890446 0x1f5c45a83110d46 0xc0c1d487dd0eea 0x26a4312862b0c5a) (w 0x126425684f502a2 0x11b429e85d10e76 0x49439b873d08d6 0x11040fe84e4824b)) (q (w 0x7f63ba86190972 0xf6430f80a90681 0x101c29845d1880e 0x38c31383368d1f) (w 0x10a41b280f08c4f 0xb541c1806a81e3 0xfdc1a083088eab 0x1d6e20381170226)))))))) (q (q (q (q (q (q (q (w 0x19fe33f800d10dd 0x4400982ff119d 0x21de16c83468fb7 0x1fa639a87e90e05) (w 0x25c4270831910dd 0x4441a0486f8682 0x1ac426848bb87e2 0x86c3ad83410ed2)) (q (w 0xd8c0f548bd8a6a 0x23e618e897083d7 0x121c1fb837907e1 0xe8c3584971811a) (w 0x1c403784d48d63 0xe7c180806c9327 0x25b4036499d8746 0xd0405884d104aa))) (q (q (w 0xb224b6c88b032a 0x17440e589b5892e 0x1abc4a685b70da6 0xac4039824b0d0a) (w 0x23143ad80a10a86 0x150e44581950682 0x51c13c821f0cb1 0x196641e829d1256)) (q (w 0x129428685110e12 0x222e15885770fba 0x1d3406b88910d51 0xb6c4b6888b07e2) (w 0x14c429c82b105b2 0x18bc2a986250aee 0x222e092846b09e2 0x284158824b0ded)))) (q (q (q (w 0x150e1a088c50a86 0x14e428882b10cb1 0xacc37d496d8a62 0x129c4b649d38e12) (w 0x1c244e98929094a 0x1f743ec888b0a86 0x188c3a986250aee 0x11ac278862f0aa6)) (q (w 0xdbc1b94543824a 0x1214492819a86df 0x654384419b89d6 0xcc1a043738b56) (w 0x26041fb45ab832a 0x5441183650eba 0x13c43128577053a 0x8c411983730b56))) (q (q (w 0x1324235819b09da 0x129c01184010996 0x66e092852b094a 0x16dc44980070eb1) (w 0x1acc37b8027125e 0x175425586890e1a 0x1e6c31587750c32 0xdce27986250fba)) (q (w 0x216c34282230da5 0x28426880ab0f36 0x1f7419981890682 0x1f5c31187530c4a) (w 0x1962295c4f30c5a 0xdcc29585ab93a6 0x18bc3ee85770aa6 0x14440cd84f30c4a))))) (q (q (q (q (w 0x150c26584c908d6 0x129c0ea83f9024a 0xb6c00a419b894a 0x41c06d43738a6a) (w 0x36e17582ed03f6 0x8f4308813301d6 0x1c244e9827b04f2 0x1f742bb855306e6)) (q (w 0x13c414d86250c5e 0x11cc0cd88bd0c9a 0x150c26584c908d6 0x12940ea8401024a) (w 0x41e4e9827a81d7 0x13cc31285770e12 0xa6c05188bb1046 0x120427685190122))) (q (q (w 0xcc41f780d7090a 0x150c23580eb07e2 0x5b43a840eb88da 0x21e431581fd029a) (w 0x1c3c25684f50932 0x66e32d86890e1a 0x24aa0fdc4ad0ced 0x87c278862f0aa6)) (q (w 0x10b40a1813b03ee 0x1444252892309da 0x49429c82b10a62 0x11b40c482470336) (w 0x3941fb41fd81d6 0x9ee038801106c2 0x154c2bb87dd0b55 0x13cc31287090c5e)))) (q (q (q (w 0x14dc462851105db 0x1c413d81fd05ba 0x7f620084a5024a 0xb221b0c2db0a71) (w 0x1acc38784990b6e 0x1d6c46243738d12 0x14ae1df8610890b 0x1db425282ed0536)) (q (w 0x7f433f8361090a 0x10041ff80eb024a 0xbb616c853883fb 0x21bc1ec84870169) (w 0xa7429544878682 0x1f643ee83730a6f 0x150e3b684f30c4a 0x1cc03782ed090e))) (q (q (w 0x3ac235812503fa 0x24320fec40107fe 0x143429845ab80e2 0x14620fec12503fa) (w 0x28c072867f8bfa 0x19fa3a8c3610bc2 0xd0424284e10b5a 0x15dc08345ad87e2)) (q (w 0x1f641b984f30c4a 0x41e27986250fba 0x16b4083829d0e11 0x7f41f880d70ea2) (w 0x41e075846b024a 0x19dc0fec4ad0e45 0x13c431285630e4a 0x1af418c836886e7)))))) (q (q (q (q (q (w 0xd04270808d00b6 0x1f5c43c86488ea3 0x7dc27881470c5a 0x28426a8215041e) (w 0x1ac4056850d0a22 0x21be25288bd0682 0x21bc3b685370335 0x62423580eb024a)) (q (w 0x66e123810708da 0x1f5c29bc6770c91 0x13c4312862d0ac6 0xd5c1a080ad0142) (w 0x19fc446486f87de 0x1354437886b0f3e 0xfc41f7839f057a 0x12ac236846b0336))) (q (q (w 0x66e07581071326 0x150c3cfc6b1090d 0x11ac09283ff0802 0x66c07581071326) (w 0xe7c3a883728a87 0x150c1f883ef06ae 0x41c4c9846b0336 0x4a436f40eb81d6)) (q (w 0x66e1cf8368820f 0x14e21b9c5410da9 0x1744393454390ee 0xac4388894d0dc2) (w 0x11ac29c84290ca6 0x129425380eb024a 0xd1c24287268ea3 0x4943a881eb0382)))) (q (q (q (w 0x70625284a701d6 0xb220f5c3610a85 0x92c07485a10fb2 0x72c05084e1092e) (w 0x1c9c24283410ba2 0x1b2434f894d0dc2 0x1c0c159833108d6 0x1d341f8871103d6)) (q (w 0x70607581250382 0x1a6c27286050c25 0xfdc0fb8357043e 0x50c09d850d0a22) (w 0x10b429885391142 0xd8625284ad111e 0x23141a088d70b55 0x49413d83610e4e))) (q (q (w 0x1ce424c873508d6 0xd8607581c10802 0x7ac3938485090d 0x11ac1ff840106c2) (w 0x7ae07581250382 0x11ac0f585ad0e4d 0x70609280eb0382 0x1c0c0f5c2b31299)) (q (w 0xd0405580b30dc2 0xd8623580eb0e22 0x1c9a242c7930b61 0x132c264834706c2) (w 0xd8607581c1024a 0x1b840ec856f0a81 0x1a7c1a080a1015a 0x126423587270d92))))) (q (q (q (q (w 0x1e7c39344878e72 0x7044c9846b090e 0xd8420083ff024a 0xa944be412581d6) (w 0x138c0ed8891056e 0x157c30a843309ca 0x158c0fc85550b2e 0x1a6c26a86090c1e)) (q (w 0xfbc06b8357073e 0x1a7c338812507e2 0x12640e084ab0e6a 0x3ac1b087110e72) (w 0xfbc17383f681d7 0x14d435882bc824b 0x21409241c18a62 0x1baa0edc3cf079a))) (q (q (w 0x132435442b7913a 0x220c2fc88a485cf 0x121e182871e86c3 0x1d6c1d8821b00a5) (w 0x13ec29a81c10a62 0x205421f454383b6 0xb7c256873a8abf 0x14c42d582bc8b43)) (q (w 0xda409245ad8a6a 0xca2d8c31d0632 0x21421583d50fa6 0x174619883ef09da) (w 0xfc41f780851231 0x150e2a180ea8bf3 0x14c41c682db05cd 0x274437d42e78a6a)))) (q (q (q (w 0x15342eb46058e52 0x181630286ea8a9b 0x26e234dc4991105 0x16e1b4805b07fe) (w 0x16a3a8c7c30e19 0xdc11884ed0856 0x4941e682fb0736 0x24d41a083d70162)) (q (w 0x1c521a0c0eb08de 0x15544b4475b8f72 0x1a44291863d0c76 0xc1438486610d76) (w 0x1d6c38a84a30942 0x1c8c394875b896a 0xd043cfc4690f27 0x2644c3481581d6))) (q (q (w 0x1dd42ea863f0786 0x27240af87fb0bf6 0xc143dc84970a2a 0x253436b43c3896a) (w 0x21be383886b938e 0x1f9a1e1c0470786 0x21de1d980990252 0x1c7c371888b860a)) (q (w 0x1b744d9894c911b 0xf0c450c70d113b 0xfe425283c3911a 0x25540ed84fb05c2) (w 0xd041328469102a 0x18143a8434181d6 0x1816075879f0682 0x1c7c37a824f0dc5))))))) (q (q (q (q (q (q (w 0x1bdc4e887508f3f 0x25143a8c7c30dce 0xf6c1e148158682 0xfe4252850109f6) (w 0x205423485f903b6 0xd061a080eb0c0a 0xfda1e1c0b10cdd 0x20aa280c0110336)) (q (w 0x25342e7427b84f6 0x86c15882e70992 0x1402173c53505b6 0x209439245018bc2) (w 0x140447e45cf8dd6 0xaf41cf83ef07fe 0x11bc29a890305ce 0xd0407585f30a76))) (q (q (w 0x89c0a987888bf3 0x193414d86058dd6 0x14d42d682b10802 0x17e42f9846f117a) (w 0x205607583410a76 0x17cc289848107e5 0x44c40a83f38a76 0x14d42f9821b05ba)) (q (w 0xd0429d85f90b5a 0x7cc4ab45f981d6 0x18dc02780090292 0x13244a983950c9a) (w 0x52625284010436 0xaf4280839f11f9 0xb6c2f983ff0292 0x3ac132853b0a6a)))) (q (q (q (w 0x526075853b05c2 0xe4c2a285c311d5 0xecc3d684a1029a 0x1a4438a83050f72) (w 0x7540c486610d76 0x141c1f080bb0536 0x9a443486d883e7 0x1294326829b03e6)) (q (w 0xb7408983f30802 0x11a42a181490b5a 0x86c15884ab0bf2 0xd042f9853b0a6a) (w 0x253436c40eb81d6 0x253437141498e12 0xd06134850883e7 0xf74284450187b6))) (q (q (w 0x45c18483f68a87 0x14e1eb80530226 0x14c2184c5ab0a71 0x8943e742e785ce) (w 0x132c02945f98bae 0x14c40e085350762 0x7064a686d280a7 0x18122d6c53b0b59)) (q (w 0x193414d814904d2 0xb7408983f30802 0x14d410d82b10b5a 0x140c02985050be6) (w 0x9ea1f9c0eb0a76 0x17cc1cf83ef0802 0xaf41f08399069e 0x1e1c480850300a6))))) (q (q (q (q (w 0xb6c3b480eb0a0a 0x14ec29a85f307e6 0x3ac1f9890105ce 0x18cc0a440538a76) (w 0xd5c29b427b8e12 0x24641ea83f70142 0x154c42187fd0622 0x190c2b8889f0ac6)) (q (w 0x18cc291863d0c76 0x1c1a173c2df00a6 0xb9c1f9c70f0722 0x9ec1eb888d05be) (w 0x16c40ed42e780a6 0x9ec17383cf079a 0xb9e1ff83f900a6 0x14de39182010e49))) (q (q (w 0x9a429b80430f25 0x206439485378af2 0x3ac173857904d2 0xae40a442e780a6) (w 0x16c638485ad8e52 0x19f436f884b0dad 0x165c41986a70c9e 0xa74291863d0c76)) (q (w 0x223416f83f305be 0x99428485b107ae 0x12940ea83f901d6 0x14c2bc805305ce) (w 0x18de3ad87228c0b 0x99c28483dd0f25 0x14c075860512aa 0xdec25442e785ce)))) (q (q (q (w 0x146407c82ae8c0b 0x14c2d8464f8c0a 0x1c41eb814e8b63 0x138407283cf07aa) (w 0xfbc2f0864f00b2 0x39617385b107e2 0xf520a7c2ff0859 0x392173c3cf0c96)) (q (w 0x138602987290a6e 0xae429189271121 0x1ccc1c887188a6f 0x206413485788bc3) (w 0x14c07580e509c2 0x1386134854281cb 0x24d22a1c0530e51 0x14c07585b109c2))) (q (q (w 0x13b22a1c5430c6e 0x7dc30f848b011e 0x1294288850d02ae 0x20c0d2819f07e2) (w 0x24f43c380c504d6 0x49418c83751062 0xf3c1e685090a06 0x252c2e8408f87ae)) (q (w 0x7cc1fc89090662 0x76c1ed8713111a 0x3ac0728543011e 0x242c1c9405380a6) (w 0x15542ff8791132a 0x147c3d9863d0c76 0x1ee425084a3060a 0x55e43582b9096a)))))) (q (q (q (q (q (w 0x23c0ed83db00a6 0x227407280eb0a86 0x150c04781db07b6 0x67e02980eb01ca) (w 0xfc428c88ed05cd 0x1f9c24b83f907de 0x4a404c83050f72 0x1b5438384b50766)) (q (w 0xf6c029819f0e1a 0x3942a1808f03b6 0x1264164405381d6 0x3960298726811f) (w 0xb240a684a10ead 0x1a4435d866103c6 0x1f6414e86110136 0x13c431287dd107a))) (q (q (w 0x3d608680f48137 0x18ca086c36d06b1 0x109c43a419f84e6 0x78e4a98330834b) (w 0x1d52173c43b0b41 0x6040bf43598996 0xe4e20385ec82ff 0x24e221dc0130d59)) (q (w 0x109c033448b884a 0x150e00c87ce80cf 0x279a07bc11101ed 0x8cc1e145a189d6) (w 0x16c600288ce8787 0xd9a00cc0190bf1 0x84c24a88b906f6 0x1044031846100ca)))) (q (q (q (w 0x108c4de87f50a62 0x1a0a1b3c4c30d1e 0x8cc05745d18466 0x122e193848a815f) (w 0x23da2a1c07b0a85 0x8dc2d045ed8812 0x3e00783c28b43 0x26ba1e1c81b0799)) (q (w 0xe041da45f98946 0x20cc45b86d08703 0xa7415b461f853a 0x11a433d42b78e2a) (w 0x18cc1f085068c67 0x12ac26585cf04ca 0xac415985330df6 0x102c29d8149002a))) (q (q (w 0x150a31bc0e5081a 0x2c2ee464b823a 0xe42327c009001a 0x21fc440467b895a) (w 0x20843ec85e50862 0x6a401c833d0b86 0x132c2998063041a 0x1eb40a3867b0e4a)) (q (w 0x142c38a83b3060a 0x5431c86eb04d2 0x1c522f2c29d0a76 0xe3448187250cf6) (w 0x14ec00a85e50df6 0x394205840d0c6e 0x464087878e8bcb 0x10c23488fb082e))))) (q (q (q (q (w 0x1f0c2d6879307ba 0x1c8c38480e50bca 0x98c40940e58e4e 0x96411980b68b5b) (w 0x270c1ee817504be 0x18cc13285090a5a 0x12641b040b788d2 0x6bc105818682eb)) (q (w 0x10a427641af8366 0xd861b284948367 0x132c0e683590852 0x17961b282f686b3) (w 0xd061ee84690681 0xd6411b80e30ba5 0xf76228851286b3 0x11462b885970445))) (q (q (w 0x145c4be829b00a1 0x88444483f907fa 0x185c27284e3044a 0x4a422885b50bc6) (w 0x18cc28586fb0db2 0x7f438a85cf104a 0x1a4439187250cf6 0x25ca028c53b0cc2)) (q (w 0x125c02845d3911e 0x39429d83dd060e 0x269c2c9405189de 0x18ce117887a8b27) (w 0x1e4231bc9470d55 0xba42734639829a 0x48c20f42e98a4a 0x198422886d88d07)))) (q (q (q (w 0x62423484e10d22 0x237c3ab44e18e2a 0x1bac0a9892d02c2 0x165c44f85f909c2) (w 0x1a4435d86610aaa 0x5863918729096a 0x18f439188630e51 0x1d620b0c05102c2)) (q (w 0x171c3c8814d10b2 0x107a270c3050aaa 0x18f430b85e305d2 0x128425184e105d3) (w 0x12d40b083b30f72 0x1aec34887230e52 0x14d2028c0510cc2 0x139a0b0c40d05ae))) (q (q (w 0x8bc12c468f8aca 0x19d42b2830c8d5b 0x1a3a186c6cd0d46 0x884178468f8766) (w 0xa6c19a42bb8576 0x16d41fc84190a32 0x74a19ac4970bc6 0xd143b341d39356)) (q (w 0x13c00684d10cba 0x19761f582948833 0xa1c1fa814f09d9 0xa1e32e897a829f) (w 0x169c20284dd07a1 0x19761ed8955015a 0x3c607889311181 0x3c41ca850d1359))))))))) (q (q (q (q (q (q (q (q (w 0x8dc2f580f186ca 0x160419646d1846a 0x17ac05480e307a2 0x1b4427681b30856) (w 0xf6c4e0850908d2 0x1a4c3ac46d784d2 0x1e4419e814d007a 0xba42aa85c70bfe)) (q (w 0xecc3dc84a10946 0xd412e403d860a 0x18c12e45c78066 0x2c416885810d27) (w 0x10ac2e381e101c6 0x8bc2d382650366 0xd8c33581b08163 0x129c4bd84d90d8a))) (q (q (w 0x6bc09b815b00b2 0x13ec27f83d7008e 0x2c427682350da2 0x1ac27d822a835f) (w 0x22ba168c5eb006a 0x136628880050a1e 0x79420488610351 0xcdc3138293026e)) (q (w 0x38c2c083b709b2 0x10a427580b105a2 0x73426841378856 0xf441e683370232) (w 0x16041db84dd09b2 0x4dc27f85eb01c6 0x10ac21480470616 0x202209bc051035e)))) (q (q (q (w 0x6a6288800506be 0xa4c0e6840905c9 0x38c0d483370c4e 0x10ac09b83d70bd6) (w 0x2c40d784eb0852 0xc1c1ee40b180a2 0x140a058c0b1026f 0x2c20d7c3d708d2)) (q (w 0xcda058c0510dae 0x6a41e785810c8a 0x10ac2f580a901c6 0xf6c36884ed0366) (w 0x5c23f41b3826e 0x8d41a285af0b76 0x13b43cf80f1046e 0x25e2078c1b3026e))) (q (q (w 0x1a400b84ff04ba 0x16ec036803300d6 0x17ac01a85af0c62 0x5e215842909d6) (w 0x160414b86450c4d 0x13ac00b80e30352 0xf5c36841b3826e 0x4dc0d984ed01e2)) (q (w 0x1014365866e81e3 0x255405682670546 0x2c407841b3845e 0xe1418740b180a2) (w 0x6c610781b081e3 0x7361e6808507dd 0xbec0f2c08307ed 0x12107c3cd079e))))) (q (q (q (q (w 0xb4642b851906ba 0x277c44388470289 0x15043694145910e 0xede3f58540860f) (w 0xfdc114828b032d 0xffc25285b10a1a 0xbec19180ab09a2 0x17ac1e683cf039a)) (q (w 0x11d44584197846a 0x18ec31f85630c32 0x1cea191c2df028a 0x10a639b871f0cf6) (w 0x8a414081a301a9 0xfa404e812b0ef6 0x9a41688401094a 0x674145821c8347))) (q (q (w 0x3541fa81b5034e 0x2744db835708ee 0x17f428683231162 0x158c30c81a3092e) (w 0x200c0a2863b0c7e 0x8d42f581970812 0x11a432e89c109da 0xb7c02882691032)) (q (w 0x1cc1728290832f 0x73419680ab0a22 0x92a0cec3cd079e 0xc8c14c83770562) (w 0x18f42d1835707da 0x19ec37c41a3828a 0x22c412582818dfe 0xac41418519092e)))) (q (q (q (w 0x4ac06a81a702de 0x3561fa808b01be 0x144428689331355 0x68c06a84a507d2) (w 0xf442d186190142 0x2c26e863d0c7e 0x6742028409028a 0x644216813b0286)) (q (w 0x356275842905be 0x4ee28c83890009 0xfa428881bf052d 0xafc125416f894a) (w 0x125c4588281033b 0x168c30c816f0276 0x1a840a2863d0c7e 0x16441e680a11006))) (q (q (w 0x4c17f82f905fa 0x6440cb84eb01aa 0x10a416f865d1382 0x144134881908d2) (w 0xa0438040d58162 0x1c0441286e4832f 0x1cec17388248347 0x1bc20d3c7370dea)) (q (w 0x1a140c73308fe 0x10cc21885b70d02 0x165c2aa84991106 0x1ad431f86190c7a) (w 0xa043218553057e 0xa0616f81a3028a 0xa02141c69b0ddd 0xb9c0ba42818366)))))) (q (q (q (q (q (w 0x1cdc38286f50e76 0x3540d9828102eb 0x1f9a06ac0b100a2 0x1b7c48983050132) (w 0x1d820d9c71b020e 0xac40d985e100ae 0xbf41fc85eb010e 0xb7c1e681cd0622)) (q (w 0x8bc167849e80af 0x102400585ec810f 0x15c21441b3880a 0x142423480870366) (w 0x169c06a80b104ca 0x944148405780a2 0x73428185090a22 0x7361e7822f08de))) (q (q (w 0x1a2c14881ef0459 0x50c0e6831d0d96 0xf3417e85eb0282 0x1bc20e6c5a7045e) (w 0x7be38d86df049e 0x94624b850f0ca1 0x8b410e8143029d 0x158c12885190556)) (q (w 0x94c0f7851d0c76 0x140c28483d102de 0x169c117846f09ba 0x1440d982cf080a) (w 0x1214121414f85be 0xb7c39981070882 0x12fc41286ee82df 0xa4414d82df02de)))) (q (q (q (w 0x8bc356815f0422 0xbe413a416f859e 0x504130422d86a2 0xe1440b42438b22) (w 0x13f41ee8381069a 0x169c0a7816f045a 0x1440d98405008a 0xb3c12183cb034e)) (q (w 0x169c02b81cd0366 0x2c40c88051045e 0x1c42dc405781aa 0x20c05a83f707e2) (w 0x17820a7c3cf041e 0x69e234816f887e 0x19a434c82230db9 0x5bc19987fd039b))) (q (q (w 0x15c42cb889f05be 0x5be0c481450c7a 0x18043ee87d70445 0xb9c33d843f0bf6) (w 0x19d435186e30e76 0x5be0c4816f0e6e 0x186421f82830e65 0x51431e863f113e)) (q (w 0xc440b7817505be 0x53c20480b507a2 0x2c402880d500ae 0xe9c1ff83b880af) (w 0xfac17040d587de 0x50c115829709f6 0xbfc002806d02e2 0x2cc26880d506b6))))) (q (q (q (q (w 0xf6c1eb804707aa 0x99404385a7045e 0x18cc0b8806c8287 0xf5c1e484dd05fa) (w 0xf1c0278632829f 0x53c0a184050812 0x21e2d38265010e 0x41e0838913083d)) (q (w 0x41c4828937011d 0x220c374408f91ce 0xeba0a1c4990cf6 0x1bc44898305051a) (w 0x1ba20a7c71b0dbe 0xb7c0a7867b104a 0x64404382df0bc2 0x15c1eb842907b6))) (q (q (w 0x21e058805112be 0x155444f85e7011d 0xf6c0a2863d0c82 0x1441eb82df0bc2) (w 0x15c1eb8429010e 0x15e058805112be 0xfc2043c4510c79 0x1252047c3f70b72)) (q (w 0x84c10d808509ba 0x2c605685ad07a2 0xf444b282550785 0x34c21f83110982) (w 0x147431e8555113e 0x166a069c8a1096a 0xecc419841f0bce 0x1b8c38f829d0252)))) (q (q (q (w 0x142405880d30e26 0x15c02984050366 0x1aa058c26500a2 0xb8c109821b06c2) (w 0x97c27582310466 0xf1c48e80d384ba 0x102420282650162 0x2c6028805700a6)) (q (w 0x1c1c373824f0da9 0x20620b7c7c3029f 0x2c4237816f04ce 0x26ea058c05700a2) (w 0xd942f5416f84ca 0xd20b8c9d50462 0x34c007831902f6 0xf5c056826707a2))) (q (q (w 0x1f0c2c986e681a7 0x6464508175896a 0x64438983970de9 0x17ac1b289d5092e) (w 0x141c00b84ed0462 0x10240d980d3001e 0x5bc02b8053080a 0x64602880b107ae)) (q (w 0x5e00b817109d9 0x179c17483350839 0xc4421f8601113e 0x4a400b801104ea) (w 0x5d43e184970daa 0x101402288a1096a 0x10240d9816f01a6 0xf5c281805700a6))))))) (q (q (q (q (q (q (w 0x17aa00bc0510162 0xf9c04f8983058e 0x144c0ca8401094a 0x13f40ba84970046) (w 0x6cc06980171142 0x5bc02b80530812 0x64402880b107ae 0x2c41eb816f128a)) (q (w 0x41a00bc05100ae 0x263c32085e70402 0x11c21482df0bc2 0xc441e880ad0163) (w 0x263c31e889f087e 0x14421482df0bc2 0x8aa069c265002e 0xf6c0584171809e))) (q (q (w 0x99400b805101a6 0x2c41eb816e8163 0x3c07e40b180a2 0x1c1c1d786e6801f) (w 0x5c058857881a7 0xf4383401780ae 0x12d432d86890d66 0x195c01e86f88163)) (q (w 0x36a01ec4b50d0a 0x8f4449812703be 0x14dc13c803d0912 0xf615c84b5053a) (w 0xf20b7c543083d 0x15dc30c85531316 0x18fc3218597113e 0x2c4436863d0c76)))) (q (q (q (w 0x245c325403d896a 0x179c2a9841f067a 0xc141d985970bfe 0x1c6431e86410c86) (w 0xf601e89991366 0xc342a183130abd 0x185c24482b5126e 0x128427085b50bc6)) (q (w 0x1b3435186750f72 0xc143d681550766 0x1592058c29d0e3e 0xad41758917126e) (w 0x5d614e85b50bc6 0x17fc124843d11a5 0x2c425b81750b46 0x1a8c36687050e3e))) (q (q (w 0x1c4c48487370cea 0x5bc19e403d807a 0x17fc25084a30bce 0x207417487b90c82) (w 0x1c1c37b83050766 0x11cc01e40b1896a 0x65a01ec0bb0312 0x51431e85a3033a)) (q (w 0x69c18883d10142 0x51416f863d113e 0x9a440c803d0852 0x15c00b805107b6) (w 0x22840ab80b0807b 0x1c4c48481f28163 0x62400b80b10177 0x140201ec057007a))))) (q (q (q (q (w 0x67418340b188d2 0x1ff418883d10142 0x15c42d1889f1142 0x2c405d899b0c7a) (w 0x15c028803d07ae 0x15c3a8403d802e 0x15c4a2803d002e 0xdf41da4017807a)) (q (w 0x150a01ec35306a2 0x77419e841f0316 0xecc19c83050f22 0x2140f24057925e) (w 0xfda058c3cd079e 0x2d446441459232 0x258c14b41578bd6 0x99c34982a28317))) (q (q (w 0xf5c4dd4191815a 0x16bc0c285dc832b 0xdc01983d4830b 0x1da41cf8144833b) (w 0x14d40b082d3057a 0x101c29d85f3026e 0x14400b840700a6 0x1bc03885e4802f)) (q (w 0x6fc1a4806a80a3 0x201a029c76f0392 0xd741c44145846e 0xcac01a845c834f) (w 0x116c1d1845c8367 0x142d3876a83bb 0xe6c22c41e587fe 0x79c0d94201873e)))) (q (q (q (w 0x11620f3c4650656 0x384107c45d0412 0xfbc1f8824385f6 0x79e232876f03ce) (w 0x1c6a128c3951181 0x1ee437c425391a6 0x9d61c8871484ab 0x5dc22d84ab0e4a)) (q (w 0xa0600b846505ee 0xfac22c877b09ad 0xa04141c4a505f6 0x8d411b81b304a2) (w 0x11940f3840109da 0x12bc1c841b3802e 0x109404086310bba 0xffc3b741e7884e))) (q (q (w 0x108c0f382818a96 0x23d20d9c0170366 0x129c28c428d84ca 0xaf627687970efa) (w 0xfbc1f882430b41 0x21c432424389da 0x195c38086d3010f 0x90a163c7050d0a)) (q (w 0xb3e00b8465057a 0x10041ca81c7050d 0xa1e1ff8005094a 0xa0c22e817705ed) (w 0x13b414385a10636 0x6cc00b8465059e 0xc41ba834e859f 0x1dbc1f78921006e)))))) (q (q (q (q (q (w 0xdc018834e85bf 0xffc41583b50a96 0x1094213842305be 0x5c23281b3059e) (w 0xb3e257879e8367 0x344171c5cf0e4a 0x37c42e84fd013a 0xb841f8824309f6)) (q (w 0x1243b780170b4e 0x1b3a068c2bd0366 0x116c0be813d0bb6 0x3442318242827b) (w 0x234a068c017057a 0x5f638d83050be2 0x173c0be84af0e51 0x6fc10581f7092e))) (q (q (w 0x116c25585ce82fb 0x10ec17b831102fa 0x169c1ff80050506 0x13b42d081b302b2) (w 0x3441438017094a 0x5f626b88a682b3 0xa1c18083eb0ef6 0x33c17141f7894a)) (q (w 0x8740f8851509f6 0x1bc0df885d0256 0x113c17d82f707ee 0xc3c0ac81f708a6) (w 0x1404e85a70092 0x10041ff854b0366 0x129427685a1046a 0x2760688287002e)))) (q (q (q (w 0x274231831b0875 0xa1c2d384ed0b42 0x2760d9801701a2 0x79c01b83750d8d) (w 0x10943b783ef1242 0x34600b8423084e 0x152c0f380370d8d 0x3441ff882b076a)) (q (w 0x27421284270846 0x135a04ec0170366 0x56622e84590432 0x1314198838300d9) (w 0x168427641b38ede 0x6ce04e80170366 0x1cc03881e907dd 0x6ce04e81b3037f))) (q (q (w 0x267419281e901a9 0x13b411a82370b42 0x1cc03883ff061e 0x6cc06ac017050e) (w 0x213c163420b813a 0xfdc42e878f0e52 0x7940958189051a 0x57c10083330802)) (q (w 0x1dc26284ab03ba 0x1cc038820b08c6 0x1de0d98017013a 0x38c3b789ab0949) (w 0x13ac212842700da 0x1de00b809d00ee 0x169c11a880b1231 0x109c0ce409d89da))))) (q (q (q (q (w 0xfc404e81b3884a 0x7dc0ac41e58ede 0x168404e880b0386 0x169c276854b046a) (w 0x27625283ff050e 0x274211854b0365 0x6cc06a409d87fe 0xf341ea83d70aea)) (q (w 0xffc002809d0652 0x1de00b807703ca 0x276006800b0339 0x3440f3846505bd) (w 0x5c21284270846 0xc943a340d18ede 0x83c17d803681ab 0x6ce1f783f101c2))) (q (q (w 0x70e01a803708b9 0xfdc12882fb02b1 0x13b40d9828b0802 0x1a42ec41b38386) (w 0x79614482510d8a 0x5f410d821708c1 0x10040f289e105f6 0x169c14583f107ee)) (q (w 0x5f645f81b309da 0x21f20d9c21b09ad 0x5c0be81e5846a 0xd3c0f3417d80ee) (w 0xed42a58031006e 0x109406883ff1056 0x5c0be8423084e 0x79c1ff854a83ef)))) (q (q (q (w 0x118c0be842301a2 0x116a068c01703ee 0x5f610780630ed2 0x22fc276876300d9) (w 0x6920fbc07701a2 0x7da105c39f0736 0x15ec2e741f7910a 0x117c0bc87290433)) (q (w 0x29c10c888c8487 0x113410cc4fd04ba 0x1f4c121846508c6 0xcdc47983dd05ca) (w 0x1cc0388077000a 0xde41fc842309d6 0xfdc1cd839f0ede 0x109c212806d01c6))) (q (q (w 0x1de06881f7002e 0xea068c3050e29 0x116423284ed0b4e 0x1cc0ae83a1074a) (w 0x116a01dc077002e 0xa620aec211042a 0x202c10741d383a6 0xd741fa41f7882e)) (q (w 0xa0e1c2833e84a3 0xfa41f682d10602 0x12144c017117e 0x1dec14a84a504a2) (w 0x202c24587a30512 0x7dc4f08911082e 0x94600b8077117e 0x4dc20b84fb0da1)))))))) (q (q (q (q (q (q (w 0x22fc03b81f704a2 0x94a128c01709da 0x18ec2ff8563040e 0x6d439485850c7a) (w 0x25ac1ff8005022a 0xc4418d811585f6 0x5c45f806902b2 0x1dc01d82510812)) (q (w 0xa1c3e341598b4e 0x118c1888114840f 0x81c26b8159114e 0x1024070811b00d2) (w 0x1dc2d3825100de 0x79400b88bf0076 0xe9422c403b802e 0x8dc0e941158742))) (q (q (w 0x1aa0acc06f00d2 0x7963da8215028a 0x117c03582110289 0x117a0f2c1e50d9e) (w 0x7960f280630366 0x38c0e9824305c9 0x1cc20283a500da 0x1094275807703ca)) (q (w 0x5c01d8423084e 0x81e2cb823e83cb 0x1cec38f88cb0de9 0x81c30b863d0b0a) (w 0x8fe24c89be840f 0x27c0c88269040d 0x142414d80950202 0xf2c1e2818b0126)))) (q (q (q (w 0x1b3c20b80e30642 0x79422a83a1006e 0x109c21284eb00ee 0x24e00b803b0846) (w 0x11f204ac2e503a5 0x7bc15f851f0c16 0xb3c0f7409f8346 0x2a43cf809f0203)) (q (w 0x18141ee84fb07a2 0x108c252880906ae 0x13ac4d5844b08ca 0x79c0a281b501c6) (w 0x27e00b84630076 0x149431e85a30495 0x2a43cf81010346 0x1dfc27d83d10142))) (q (q (w 0x129404f88090562 0x119421180050556 0x118c01d81e70896 0x25434b818b002e) (w 0x108c21384eb00ee 0x118c01d81e701c6 0xf7204ac0170126 0xaac19b88f30432)) (q (w 0xfe4232844d094a 0x79c21380770d2e 0x13ac00b842308c6 0x1dc34b87b70076) (w 0x24c23181e7012a 0x174204fc0170076 0x25404f840505ea 0x24c231844d03ce))))) (q (q (q (q (w 0x24e00b803b00ee 0xf4428480c50089 0x25619083d7045a 0x24c070811b02b1) (w 0xec21284270846 0x116201dc01700ee 0x3203bc4cd064a 0x70c03b817d0cf2)) (q (w 0xd3c1bf83b48127 0xe442ee82df1056 0xc4036845f0956 0x108c0408037006a) (w 0xec00b8093084a 0x22c09580ce806b 0x13342f9408b81be 0x27e00b803b0127))) (q (q (w 0x19e201ac0350016 0x24c00440c585aa 0x33e00b803b018a 0x130c080c3910c41) (w 0x34032864f0956 0x5c01d80c5013e 0x11242f9409f819e 0x5c231803b013e)) (q (w 0x27c049800a813f 0x5c06280cf006a 0xc6c34340358076 0x54049c4cf00d6) (w 0xd42058407002e 0xe44040409f8076 0x1b3c32781c30956 0xb543bc4081801a)))) (q (q (q (w 0x5c04f853b0102 0x27e01d80350816 0x2c46d84cf0279 0x1de2067c427046a) (w 0x2409ec2d50a76 0x5c067809f02b3 0x27e01d80350816 0x126429f89a50bad)) (q (w 0xdc1d980250c42 0x34027864f0c8e 0x68e0a986e8806f 0x1194205813d006d) (w 0xd400b809f08c6 0x133c09040378076 0x486009800b0656 0x118c0908159006d))) (q (q (w 0xd4203840b013e 0x58201ac03b002e 0xd601d80350a76 0x8a01bc36509f1) (w 0x83a04fc0170506 0x22ca09ec20105f6 0x5660bc82650476 0x197a0e1c32b041d)) (q (w 0x1f6c04741d3898e 0xb74297811307ee 0x16943ba844483cb 0x7be1da834a83cf) (w 0x16ac16e80630481 0x5c410481b0840f 0x24006803082e3 0x7a410581c48063)))))) (q (q (q (q (q (w 0x138c41d897e8363 0x6c427c41c59162 0x7a6118887c8363 0x1b2105c2d90ef1) (w 0x14ec2994219884a 0x8ee212832a845b 0x1a1a120c4cd0611 0x23c1fb824385f6)) (q (w 0x70a128c5390226 0x4920e1c40b081a 0x264445b405b80b6 0x217c3d4871c8507) (w 0xa2611385c50c2e 0xcea03bc42500ed 0x17fc2f3820302de 0x217c30b861d0aaa))) (q (q (w 0x5be38e87390766 0xfd4229828f0439 0x3210ec4250602 0x26a2145c42501aa) (w 0x64274428d8932 0x116c11d845e8033 0x5aa11dc4cf02ee 0xfdc009842505f6)) (q (w 0x1c408982db011e 0x1f6430c81c482d7 0x1bca0e2c6250c56 0x71427a8739104a) (w 0x10942138068838b 0x9460388250851f 0xca412087d30361 0x7d20d8c40700e6)))) (q (q (q (w 0x7d628985170bfa 0x2c0e488db0521 0x48c2b241c9846a 0x13a420f836f0962) (w 0x12643f180ef051a 0x1a6438c87330766 0x186431287d90cd2 0x18ac35d862d0bce)) (q (w 0x109c03540ef89e2 0xaf62768291884a 0xb1e2368045069d 0x226a051c0a30cfd) (w 0xc6c18042cf86f6 0xe3c08642d18522 0xb5c07089aa85bf 0x14e029818c85c3))) (q (q (w 0x23a0c6c2d512c1 0x982171c39b05f6 0x5ee16c817b0462 0xfda172c2d70a71) (w 0x108c0be42e785c6 0xbd6037807311ba 0x186427483b30e29 0x87c0b784f10c56)) (q (w 0xaf4180821d0622 0xdac1c281890522 0x17c238846b0c0a 0x5be24b840705aa) (w 0x63418783ed0439 0x11ac02e877b03e2 0x143c03585fd02de 0x181a02ec2d50a66))))) (q (q (q (w 0x14cc287805d01c6 0x136c23e405d85aa 0x106c489816f88f6 0x18b42f386250ac6) (w 0xf0443941f189e2 0x18943ec81f10c22 0x14fc38a41f189e2 0xcf400c841e843b)) (q (w 0x1f642e485e70c2a 0x14fc24c83050bea 0x1b2438e87390766 0x6d40c5829b03e2) (w 0xfb40358851046e 0xdac1c481a706ae 0x101c02e802310e2 0x11aa00cc2d50d42))) (q (q (w 0x102c20380190242 0x68c43c4019881a 0x13c431287d90a7e 0x1bcc12786e08047) (w 0x8e39280230e3a 0x6041fa80b90116 0x1ac148845b027a 0x6411d804907be)) (w 0x102c203840d0242 0xbb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,222653386375172),(1,529900603504439915668638515355),(2,13691756731),(3,310768717132857350),(4,113261375897747),(5,113261375938718),(6,113262785314974),(7,4665489063923407512143168527319176),(10,117661570023582),(11,16711991515),(12,347129225155019477160342467788722717286575),(16,1117021361723490364),(17,9150639020533909618840),(18,1148547113099509926),(19,3416100),(24,927837191622869129),(25,106663500767378),(26,16711901371),(27,71032583243123724316295314),(29,139654688628923),(30,8560262140983932141704),(31,89470250856639041773010968),(32,1148520721666203814),(34,11275534473),(35,13423018121),(36,13423149193),(37,14610163604140780027908),(38,25703448656),(39,113261375971486),(40,8670969634170376511647),(41,631416523536086336234990223535),(42,986407080079646870),(43,111234311071773761397661735),(45,70730351788226114873671831),(46,2843682612469919551945765338983695400415125650),(47,13691617436),(48,14351918195407746891782),(49,113262516822174),(50,8781690634858308944030),(51,130857387475107),(52,106663500832914),(53,106664373272722),(54,113812473921682),(58,27984732180),(59,1148545463832142019),(64,574474001295458566350226833554),(65,100065961246871),(66,126457461932231),(67,38387342700277415221968900),(68,2029326516585909895176),(71,8634076146023695663258),(73,77077581330124837706023058),(74,75264192600717190279798952),(75,1261025489796145174),(77,14362288187),(78,8191322755908301471890),(79,136904835817669),(81,70730277852604641569890450),(82,152834129723415),(87,1148518521434792083),(88,569519521534910338388012220568),(90,819742003801809042),(91,5172631010476250655314609458978974),(93,1144016572148547710),(94,1724912746170343449),(98,1148544913472184495),(102,1148521271623344298),(103,631419546256463752325141651614),(104,14362935365),(105,13577704460441560662074),(106,8523413695980014960835),(108,65798368007487139863547262943834980356),(109,6490633535197427047779021766230043),(114,1035948325181276280),(115,8781695141206178521257),(117,1049465171914481850),(118,175926021586973),(119,8634112172071532306534),(120,15906439365),(121,126033911165968225795260436),(122,102266595188891),(123,534854781365651207139991150728),(126,7969822186296669520008),(128,8633950013894020677705),(129,121510666272957),(131,1585395725117882474),(132,1121523315305283753),(134,181424653688901),(138,1044962122311393487),(142,175942530482221),(143,9408807852129016660127),(144,77077544360078247078420638),(146,999919527357005975),(149,10805821596),(150,65289410679062857648423062),(155,140753260732603),(157,8707854109071696756923),(158,8560329705973593170078),(159,8560095491302897246344),(161,13577704450542063673447),(162,986392784549527699),(164,117660227665982),(165,27985281092),(167,900822191331016762),(168,8121049156),(171,534855084150499426909029597330),(172,75264192600716638376313001),(173,11544076450),(174,1044962122311000235),(176,1153061707037761695),(177,8670987650768714547362),(178,1612358492499599401),(180,2878034390304338001924),(181,42373970158555624589351225040345301151),(182,16322195845417702990594052),(183,1630361894416629802),(184,72241877939066984071413896),(186,1039893209746705806559329435652),(189,1148518522038804630),(190,8560329705973794463902),(191,69823546725023656029962390),(193,571996610686834115616328450210),(194,7379571420181380137106),(195,1035927981531652258),(197,846779546229661850),(198,9408686257138100986029),(199,2924897),(200,75263565298804501731590297),(201,162730472685576),(202,1121514518205628585),(203,1053968770065154102),(205,1076488967493869762),(206,999917327796682898),(207,139650191056955),(208,69825901084710),(210,1071983718196240547),(211,71334740911058234872725699),(212,9482684920208349946003),(214,9408915964910835785879),(215,1153058408234557609),(216,5172593874693108241112054520823966),(217,1144045712696787135),(223,999920078253842627),(224,819738699226374198),(225,5172588922933209390043381617983682),(226,9150639012835180265580),(228,9408767322481753350302),(229,8781713157804248031390),(230,93097619322919207825899560),(232,8707921659766834151599),(233,8671014676765800259753),(236,229255422279686),(237,69521425968616984666505402),(238,1044962122311262374),(239,175926021562405),(240,968378385838825619),(241,8670969634170376544442),(242,5172606255000195419084581445746862),(243,170980970905638),(244,15503646883),(245,3959873561),(247,70125667458942021574115524),(249,1143997876692041787),(250,140753193631930),(251,5152306513329557719612284051112082),(253,199018786119754),(254,126458199400555),(256,1044962122311262411),(257,23891632173),(259,574461911299320603914576052360),(260,131405465313438),(261,1153061707843035311),(263,8560329705973794521246),(268,1040456322385199250),(270,195727432679531),(273,93097618611288888882282500),(277,8560118008201522495624),(278,140204444598462),(285,631419546256441234327877312681),(287,58828033327145),(288,9408879931165477650614),(289,1071984270166810819),(295,4899282969),(296,631421359755932199252561453215),(297,1477309334060613702),(298,900819988415086646),(314,117661166846059),(317,1144031965580017816),(320,8634076146023695605907),(321,7181131817),(323,8670987649670008258747),(324,136352864501801),(325,8523382158137434161310),(326,66527836332112),(327,127008828022930),(328,127008828154002),(337,7932955736791659724953),(338,20670013469),(346,21475319839),(347,117661167321147),(349,175925551816736),(350,127005539819666),(352,210015244574767),(354,1396185707433091094),(355,614087780394927324580592025752),(356,1603340842850975750),(357,195730250375236),(358,153933775577096),(359,120960038035642),(360,69822919472681903826788498),(367,181424452329541),(368,9408825868726549455007),(369,8634076146023494377626),(370,1148548761762881695),(371,1053964373293850778),(372,230905965559888),(374,1148548761762848943),(375,1153051812507123899),(377,111232982473814757773639728),(378,9408897951063156179119),(387,1261107961422856214),(389,13423386818),(394,179225630408775),(395,68312389414486470093455506),(405,963883583378350274),(406,1035941177416278210),(407,1035945575865450695),(411,986391685037899923),(416,136902687924377),(418,106665178718262),(419,1117005968963780728),(428,1148547112294113455),(435,1153061708111864023),(440,202317522116677),(441,1261110160446144534),(442,1712331),(443,128655075156022),(454,1153061708111470767),(456,7382851657),(457,9408825884121323061434),(458,15906726044),(469,77682671366174216857993366),(471,202317522083881),(472,1153061708111732943),(475,20736843798),(497,9150562459340311437449),(505,1053952276450623546),(524,9408767321931125080118),(535,23891632196),(539,8120827936),(540,23891640325),(541,70126220825230486764150952),(552,15532482791228523462660),(555,77077839584549566758051999),(579,139651399532613),(580,175925820317728),(590,23891632205),(594,14832853164),(608,1058466322244468931),(616,113261375897751),(617,1477307135037325382),(622,1035952722691031239),(635,614088383898493834126666432648),(636,8191340768108593004690),(640,1121523864993865881),(645,1153058407294771353),(657,210015244632123),(659,14315164335341316472836),(661,8120737852),(671,23891632201),(672,18790686742),(674,216056316608516),(675,218255339864068),(676,3547417),(678,500948815418089239960512506049772910592004),(679,3481897),(680,2302073),(681,3547457),(682,3449189),(683,6896289163977934963549565339353092),(684,3252489),(685,14315015698961427202052),(686,102265856147493),(688,14942204997467551956996),(689,3416427),(690,193141617527008043445176549380),(691,65289927183393321821347976),(693,169328817528867),(696,3449113),(697,2695449),(699,3416379),(700,139653681725608),(702,3186987),(703,824256599484973119),(704,1058466323385409690),(705,3449129),(706,210022425870463),(708,3547433),(709,3219787),(710,1121523315238314134),(713,7382859817),(714,3547447),(715,3449141),(718,3547445),(719,175925887311897),(721,3449143),(723,15168135351),(724,12138236856667090534426),(725,113812272791734),(731,2523165),(734,3187015),(736,14832697541),(738,28253716521),(740,3514697),(742,3187019),(743,128657223123054),(744,968378385771577491),(745,128658296987795),(746,3416405),(747,202317387923497),(752,1053968770064564326),(755,3514721),(756,25636626463),(759,28186763326),(760,22079701060),(761,140204444598494),(764,2916397),(766,15906717853),(767,3449161),(776,8120664084),(780,3481969),(781,1062978720179642575),(783,169336066211899),(784,1053948976305422442),(787,71032767724088454567911571),(788,71032472540147332377280711),(794,873798394140835894),(795,19865600017),(796,23891353635),(803,927837192025522216),(804,1261136548725604374),(806,140753260478620),(807,927851486079336520),(809,1071986469458256035),(810,6490571638195020065915256388501508),(812,792376537183740426608500523067),(817,66527836340265),(819,1441184870067265577),(823,69520023853916902279889046),(825,120960977461407),(827,199018987479114),(828,1148544913472209071),(829,7181492297),(831,128657625940125),(833,23622975519),(838,180333329301511),(839,61146719064304150249773517953772339204),(843,139652943757487),(846,71938096881095543866368166),(848,14966989000),(850,8523413693780588830886),(852,927843789497942074),(856,77077839544019371282784442),(858,21475344401),(860,999919526887129244),(862,67103315993896003271114898),(864,119860593279134),(866,1071985919098437788),(869,927846539149631651),(871,8781695141206715383966),(927,8560329690579088072873),(928,972895730301067417),(929,1720503712999268458),(930,534854781291855223646099546248),(932,1121523315708190921),(933,1148538865957069002),(934,1148547112361484495),(935,9408879922918737649830),(937,3383607),(939,22971214039294222327136260),(942,1062978719374139562),(943,213857293352964),(946,27717001295),(948,131404995747998),(950,136355147071556),(951,999920078253678739),(952,1148549312122773662),(953,1148548761293119647),(954,3481959),(955,8120655913),(956,1153061707843092655),(957,855786745283059866),(959,17181548747),(960,1616818657256849444),(961,7010605019008228155546),(962,175926021529625),(963,136901614297225),(964,34088887386148),(965,199018987479082),(966,1071985917487964323),(968,23891353636),(970,24092573716),(971,1058467972921122988),(972,1040435979809480854),(973,2523141),(974,495455339551440964),(976,1148538315932745878),(978,66527836299334),(979,3383679),(981,8523224525002509721750),(983,999917328065355935),(984,8781690628810659405990),(988,7382859849),(989,3137657),(990,127008827957394),(991,200560190634605772989733584900),(992,986406529182982294),(993,17047027771),(994,25636626511),(996,8523309097),(997,25636626487),(998,170432825581606),(1000,1148548761762881719),(1002,1153061706769293471),(1003,3514649),(1004,3416421),(1006,3416373),(1007,131406606360739),(1008,1144027566728003710),(1009,8120926281),(1010,8781690634858913095846),(1011,414375150746861588),(1012,93700901641122298884218921),(1014,9408807860375689478291),(1015,69825901330505),(1016,8781695141208057897161),(1017,1153061707843354831),(1018,1153061707843297487),(1019,1148521271623344282),(1020,8781695141208057634985),(1021,196821105041446),(1023,2916357),(1024,1144019321196175518),(1026,66527366266918),(1028,990912328102273171),(1029,1040449724778561682),(1030,8523301092793580413097),(1031,1245189),(1032,67103463594872390540550306),(1035,15235383493),(1036,1121523864993988761),(1039,210015244214327),(1040,3481929),(1041,106664910282911),(1042,7382851625),(1043,67103463630901187827941534),(1044,12819243180),(1045,14832672962),(1046,70126220762173494508462216),(1047,1144036913717919918),(1048,1663173),(1049,20670021657),(1050,23891640393),(1051,631421359645193179217444257938),(1052,8560226110537645736072),(1053,23891632169),(1054,20670013476),(1055,153933305790472),(1056,1148547112294277310),(1057,11806952137353191014462),(1058,175925551824927),(1060,1144050657008746559),(1062,572017629976780838),(1065,13758865594),(1066,2287643980713353723912),(1069,170428262178838),(1071,202317387866160),(1075,8121057316),(1078,25636626491),(1079,900822190257070152),(1080,129757137699003),(1081,195728774971460),(1083,50582434381849),(1084,8121049124),(1085,9187302805307043135638),(1086,15503605923),(1088,23623073865),(1089,202317522370601),(1093,6174613529),(1096,172627486793754),(1098,1144050657277575288),(1099,999920078253432979),(1100,1071986469458731210),(1103,3449191),(1105,8523276326),(1106,1612349146650828841),(1108,20669825049),(1109,1121523864994128056),(1110,23690469431),(1114,196819762864198),(1115,20670013481),(1116,1062978719843868847),(1121,170434436251703),(1122,1148548761561784510),(1123,193520221102105),(1126,24482555826290342481674244),(1127,1017915782582255762),(1128,1058450378654703779),(1129,22012305478),(1130,9445854480257496055977),(1132,1153061708111864030),(1133,1148531167496462499),(1134,1148547113099706558),(1136,1441212909090226208),(1137,1044962122310475847),(1138,1058450378587398298),(1139,24025817095),(1140,7969961827023786885278),(1143,1071985919434211494),(1144,9187518980837935972488),(1148,9408825884671951364297),(1149,8560293671679284551816),(1151,17181671533),(1154,2883601),(1155,1153058409308414153),(1156,1144016572148334655),(1157,22013345799),(1159,94909827262544455701856282),(1161,128656283091025),(1162,202317522141225),(1165,999917878961954969),(1167,202318663213129),(1173,175926021677104),(1174,23891386409),(1179,2883613),(1181,21542436884),(1183,195720318099492),(1184,23575750736078931264323588),(1185,20855593854968621271400452),(1186,139650460352638),(1188,1040449724912951449),(1190,4161232921),(1191,27918327870),(1192,12212095882857438904326),(1196,193519348686880),(1197,25234964487),(1198,1878035133500973082),(1199,128658297020563),(1203,19864559623),(1205,120960977551519),(1207,15772082339),(1208,8634076146023695310995),(1209,15168102547),(1210,74961924180252394809081976),(1211,1157555411262070986),(1214,24482445145825900224364548),(1218,837769594772381754),(1220,210015244607550),(1222,8523702340),(1226,180333329285137),(1227,229255557242954),(1231,1148544913002586302),(1232,1441269539777511456),(1233,28253716516),(1236,66527836340304),(1240,14094456499881630875806),(1242,1603411761350967302),(1246,1153061708111863998),(1247,59377789141033),(1250,1153058408234295449),(1253,8117553791813754970268),(1254,1035927976698961979),(1255,1387235140342431803),(1260,21475344413),(1262,999917328266371222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108574 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x514195821108bd 0x102c203805d0022 0xc0200cc01905aa 0xa14035851901e2) (w 0xcbc1f684ed046a 0x21c202ec4070816 0x8d4035835d0952 0xfd427682d50ef6)) (q (w 0x26d428c405d80ba 0xc2a045c77511ce 0x1e0c03540b985f2 0x2e409d81a707da) (w 0x24dc04580050a1e 0x1f642f386bb01de 0x13c4312862b0c5a 0x14cc35084eb0e4e))) (q (q (w 0x22e203801905aa 0x2e625283e90ef5 0x2e400c808b00b9 0x2e400c895f05aa) (w 0xb7c218401985aa 0x6ec02ec49908f2 0x24dc2ad857d0b9a 0x10fc2b587ff0406)) (q (w 0x179c35d87250882 0x1f643ee85630eea 0xdac312862b0c5a 0x1439384f10bc2) (w 0x2e413985170536 0x642558529099e 0x660fc840705aa 0x441fa80a31395)))) (q (q (q (w 0x13ac230832b05f6 0x1f6406884308117 0x125c39384f10c4a 0xabc114869c8147) (w 0x214c1b483f501ba 0x13b414884250a32 0x5dc04580a302ee 0x1034267801908e2)) (q (w 0x8e2051c40b080e 0x22c0e181810022 0x103409084cf09d6 0x19fa045c40b080e) (w 0x8a06ec12b01fe 0x60413680dd0e8a 0x13b4212832b08be 0x64045804907be))) (q (q (w 0x102c11d840d099e 0x14b40fa4023880e 0x8e00c80230146 0x1ce4440818f0a7d) (w 0x1f8c38a408b8e3a 0x8c045c3f90116 0xef43f14023880e 0x1c2414e87150c22)) (q (w 0x101c00c802301ca 0x84400282948033 0xb4423083ed06ba 0x8dc11a806b0636) (w 0xd5c0b7402389d6 0xaf40a28809036a 0x82051c56305aa 0x28c071818b0536))))) (q (q (q (q (w 0x2e4233841b057a 0x13c431685e70c4a 0x101c3b683030046 0x8600c84cf05aa) (w 0xd5c20d816f0e49 0x24c0a28809036a 0x10342058021019e 0x158c16a80b90032)) (q (w 0x13c431685e70c4a 0xeec4394021880e 0x101c27886250fb2 0x24e23380e68047) (w 0x101c39380230041 0xa7429588728043 0x13c431287d90e12 0x101c3938021080e))) (q (q (w 0x156c2de83148043 0x22d41468937075a 0x127421c872303fa 0x18943ec84990406) (w 0x18b42f3862b0eea 0x179c482802389e2 0xccc39284f10c5a 0x6620380210032)) (q (w 0x64010c4070e4d 0x28e232823a8033 0x1c2205cc53b0415 0x2532051c0a3056e) (w 0x142c3bc86d30562 0xacc0a440cf8a76 0x2de05b8341019e 0x8fa067c2830dc9)))) (q (q (q (w 0x33c15986eb053a 0x28c38480b70172 0x101c205840d006a 0x101c3928019002e) (w 0x1c9c3bb86ea8033 0x211414f897c8147 0x1c5423380a2816f 0x2e622d831111a6)) (q (w 0xacc124815f004a 0x1d4c31588210846 0x23ba067c4070c46 0x33c37d81810172) (w 0x101c26583590e12 0x18ac41080190846 0x10fa010c02109e2 0x2e615a8941096e))) (q (q (w 0x39404dc09b0e11 0x84203801906b2 0x125423186288043 0x85c109817d004a) (w 0x132c206840b080e 0x74a067c0170846 0x26f206ec42308ca 0x8400b80cf0a76)) (q (w 0x101c00a40198032 0xd3a010c40d0816 0x6401040cf88ce 0x1564113803e8033) (w 0xfe17d84f88043 0x396362850d112d 0x1182073c423091e 0x3be0088425007e)))))) (q (q (q (q (q (w 0xa7c17581d704ed 0x14c0c684a481e3 0x3fe1ba883880a7 0x48648a849b12f9) (w 0x1b0c43c8007085d 0xc6435e412b8d32 0x1ccc2db812a8277 0x13d431287d90fba)) (q (w 0x4ae00c80c506b2 0x18943ec853f0045 0x1aec392802389ea 0x5be00c80c506b2) (w 0x22940b881430de1 0x65c23580c70192 0x1e841e686bd016a 0x314037843f0622))) (q (q (w 0x1cc00c83590502 0x2d616a88c50956 0x18ac30c877502de 0x220a0a1c12b09ea) (w 0x1bac09381230242 0x1a4439280031342 0x7e403780730cc2 0x11040c4816c8007)) (q (w 0x2b4407827111ce 0x18643ba85530006 0x4bc27a862b0c5e 0xab415586b900d6) (w 0x10413081450536 0x82410a80530532 0x91c3e8822f0956 0x1bc039812b0286)))) (q (q (q (w 0xb5400c835903f2 0x1c1a020c09b0007 0x15dc44880538a7e 0x35c27a86250fb2) (w 0x13c4315882104a6 0x23c3d083110642 0xac410b80ef00b6 0x1cc00c8679099e)) (q (w 0x486020800300de 0xc443d089710d79 0x1cc3868053116a 0x1dd431287d900de) (w 0xd5c33b41238c56 0x4ae45a8311104e 0x1dd43128563139a 0xeb40b441438c56))) (q (q (w 0x127433b82490262 0x1a6437f8879051a 0x18942b187d90cd2 0x4ac0a2c6230ea6) (w 0x158c03784ab0286 0x48c31587750c4a 0xa8407941438032 0x151c2ad80d9024e)) (q (w 0x4c41df83bb0ebe 0x1274258824903be 0x1bfc0a2887902a2 0x1f6433486c30d32) (w 0x154c31187530c4a 0x12b409540d98c5e 0x50c46282b101b2 0x640fc806f0246))))) (q (q (q (q (w 0x18ac3ba86250ac6 0xfe008803e81b3 0xc020812101b1 0x253436f40d989e2) (w 0xfc19683d901e7 0x92c05087a1079e 0x13c415986230ea6 0x1cc06c870f0e02)) (q (w 0x10400c812100de 0x265c312403f8006 0x174427c83570956 0xfc16c82ed0412) (w 0x1bc00c80030082 0x2b432440d980e6 0x10fc18887a10142 0x1f5c39982ed0956))) (q (q (w 0x18ac31680d90eea 0x10401f812109e2 0x2dc2eb403f8032 0x18642a98667044e) (w 0x119c315862f0dd6 0x1c2437d832b09e2 0x7e403986610d22 0x3664698706816f)) (q (w 0x163c20d83fb0ac1 0xad413b897d037a 0x1ad4078890b053a 0x18ac410857701b2) (w 0x18bc2a9862d0bce 0x13c431287dd0f36 0x2dc19083f101ae 0x3a42008497025e)))) (q (q (q (w 0x123c073806b0622 0x84c0f184610d8a 0xbd429882b1042e 0xc0fc86790846) (w 0xfc26582ed08e6 0xdc03540b78032 0x39445c403780de 0x132c29c85310426)) (q (w 0x39e241897681cb 0xdd407f83e30695 0xd0c27b40f19062 0x10c137412187b2) (w 0x1574383813f0356 0x219c41a84ed028e 0x1cc21581cb092e 0x20fc36a412380de))) (q (q (w 0xd5405080a90072 0x59c3738121079e 0x3ac188832d088a 0xdca093c6f70e1a) (w 0x49c3d080a10152 0x39c0e883751062 0x1f5c091803701ca 0x18ac31687d90eea)) (q (w 0x78c29884f10c4a 0x1044628217041a 0x132c17680b701d6 0x640398003007e) (w 0x28406583ce8247 0x210c125813f0356 0x32e09c86ff139e 0x2843d083110171))))))) (q (q (q (q (q (q (w 0x7e4124824b005a 0x1a1416440b98d6a 0x1dd43ec86b50172 0x154c31187530c56) (w 0x18943ee879b0c5e 0x1d4c2a980cb09e6 0x1894311862f0fba 0x125c07484ed09e6)) (q (w 0x4bc21581cb0d8a 0x3ac176806f00e6 0x84c10682170562 0x2e600c84cb118a) (w 0xcb409083d90c3d 0x92c05087a1079e 0xf9405487a08197 0x1b4a090c4dd03b6))) (q (q (w 0x2840548039107e 0x702093c3cf06aa 0x1f74065812707b2 0x1f5c31187530c4a) (w 0x6407584f10c5a 0x7441ba88310242 0x2e401b80e501ce 0x85c10681e30a62)) (q (w 0x2dc02088c50562 0xc01f84cb05da 0xe091801900e6 0x1cc02d817b00d5) (w 0x18643ba80b4806f 0x31400187350e4e 0x1c11e403f8032 0xc440e4879d0536)))) (q (q (q (w 0x1c7409d86bd00d6 0x1a7c03784990cf6 0x12b403982810d92 0x31439a83590e72) (w 0x1c9c01f85990b6e 0x76201fc0030032 0x1b842a0856f0932 0x984020c0a1015a)) (q (w 0x14e4104803f045e 0x1cc1ac82d50e72 0x1c9c364869f00de 0x16a01fc0030032) (w 0xc8410b87a101de 0x1bc0398679099e 0x172418888d2816b 0x14fc02d85f50f42))) (q (q (w 0x2d410b871d01de 0x1bc0398679099e 0x4409d40b58e72 0x2e64a686e0816f) (w 0x16c1e780c587b2 0x1cd433d871d016e 0xacc0378073016a 0x1c9c38887390e06)) (q (w 0x2d6001803f0032 0x35c14e895d0b85 0x100438e83f111a6 0x9436283110642) (w 0x84c10b87110846 0xa22012c4cb118a 0x81c0e586f3092e 0x31c05480c90066))))) (q (q (q (q (w 0x76c19683e50f42 0x23140f1806f00e6 0x2d401280eb0996 0xfc38887030566) (w 0xce00180190e4e 0x1c4438182b30189 0xcc01f80030e4e 0x1fa40b381e6816f)) (q (w 0x2152065c7350e06 0x1bcc02186e10252 0x20c41aa80390196 0xf3c050812506ea) (w 0x940758311016e 0x1c4438182b3016a 0x640018727007e 0x3141e640258066))) (q (q (w 0x1c0c1598033004a 0x1c9c00c803f0e22 0xedc41940258006 0x28405686e1053a) (w 0x13e401b82fb0f42 0xb6426582090ba2 0x1bc039802505da 0xfc38880190e4e)) (q (w 0x133c2f940038006 0xe00c8003002e 0x3400581010c9d 0xce1bb8254804b) (w 0x94070808b07e1 0x12ac00c82810006 0xde00c8539099a 0xc0c32383a9019d)))) (q (q (q (w 0x12640a886631352 0x3400580310c42 0x133425583470ee2 0xfe23385ce8073) (w 0x13b401f80f10875 0xa3c1fb808f05c6 0x12ac001803901c2 0x6429c84cd0502)) (q (w 0x17041454037806e 0x21f4036403f837e 0x3443b64073807e 0x109c0b981dc8117) (w 0x8d401f806c816b 0x2d40788810807f 0x119c3678077063e 0x188203bc0030032))) (q (q (w 0x2400686471076 0xc5a05ac2d711b6 0x19e18f80670432 0xa5c1ab81b508f5) (w 0x8dc071851107ee 0x54418180670ede 0x18942b185310932 0x1f6405a872509e2)) (q (w 0x1dc00184f10c4a 0x6401b82d70116 0xa9c154854c80cf 0x17144df85b50c2e) (w 0x89c381869f0ce2 0x1ce425984990de6 0x22c03b82b100ce 0x173a033c03705ae)))))) (q (q (q (q (q (w 0xdc16b808b00ee 0x2401c406780ce 0xc0458067099a 0xfc201bc03705ae) (w 0x106407082e1094a 0x91c3e8822f099a 0xde00c8003006e 0x6e44a084b10519)) (q (w 0xa74110827912fa 0x15dc3ec80531256 0x18ac410890b0f36 0x18bc2a986b5023a) (w 0x13d431287dd0b6e 0x119c12840398e4a 0xb74082803902d6 0xc00c85390562))) (q (q (w 0x13940ff897c8073 0x14e24c828d0406 0x14c38782b30e01 0x233427240678d22) (w 0x1a4403bc499051a 0x474392862b0c32 0x18643ec85b700ce 0x1e6c31785530c56)) (q (w 0x41427a86250fba 0xc01c84ab002a 0x1c9c01b80190482 0x1c540bc874e8073) (w 0x18943ec853f0146 0xdc384872509ea 0x16dc02940678072 0x18943ee87d90cc2)))) (q (q (q (w 0x12ac27a862b0c32 0x41439286910a72 0x6dc4a8405385b6 0x19dc3c583ad021a) (w 0x18942b18151051a 0x154c35a8691020a 0x14c39284f50c5e 0xb6c29c84ab0e12)) (q (w 0x640018067002a 0xde3938039006e 0xe6112849b09c9 0x1c9401b86bb0045) (w 0x135417283468047 0x8e0118726806f 0x1f42029c0ed0ca9 0x189c143406789aa))) (q (q (w 0x4dc034876f0352 0x144045c0e111ca 0x14340e384908147 0x2d61b1874b0f2e) (w 0x28e42080a30029 0x2d626480b50a61 0x2d400a82d70145 0x8e01180030032)) (q (w 0xd1c02882d70115 0xb6c0324051816a 0x19646e84c30846 0x362011c0230135) (w 0x18ac2bb882104fe 0x1c9a045c4f10c4a 0x1dc43d040238046 0x11f4324409b89a2))))) (q (q (q (q (w 0x189431685630fae 0x2841ab84ab09e6 0x6d417187c10156 0xfc41fb8511052a) (w 0x135404d80e10a6a 0x640018023118a 0x236c006819c8137 0xa0404d80a385ae)) (q (w 0x26e01180030032 0x1d7405188d10339 0x129c0e382ab066e 0x2404e40a38f2e) (w 0x4a404b8076813b 0x203c344870f0daa 0x216c33b870080ef 0x18643a987d700ee))) (q (q (w 0x188c31681d50ac6 0x13cc25286250c56 0x284055811107e2 0xc9c1c987c106ae) (w 0x12ac04d809d020a 0x8c462801909aa 0xacc01940778006 0x18942bb83f31122)) (q (w 0x1e8406b832109ea 0x26c03b805b011e 0x231400c84d50956 0x202a02dc0030046) (w 0x115c3d087990ba2 0x231426a805b035a 0x640018023013a 0x44c17387a080b7)))) (q (q (q (w 0x27402d8077822e 0x16e00c80230006 0x20842a9865901b1 0x18ac31787dd0aee) (w 0xc4419084f50c4a 0x1e8425285110a1a 0xd9c15881170ce6 0x16c051809d11ba)) (q (w 0x25e00c80030046 0xcb40088013119d 0x6400180a309ba 0x12044bb409b8046) (w 0x25c04d805a816f 0x3163d2870c8137 0x3143d289cd1085 0x34605589dc819f))) (q (q (w 0x13cc3178553019d 0x274188809b01a2 0x231425580030146 0x25c02d80190046) (w 0xdcc42d83068137 0x188c31687530fae 0x1f0405080ab09e6 0xc051809d0136)) (q (w 0x26e02d80190046 0x6d4071c29d04f9 0x2141fb849301ae 0x15dc29a80b709ba) (w 0xc4427880c50c4a 0x27404d80b30f42 0x28c04b88c50956 0x64001802300b6)))))))) (q (q (q (q (q (q (q (w 0x62422381cc818b 0x96c130827102be 0xccc18c80d11046 0x1f743ba87d7018a) (w 0x13c4312862b0c5a 0x26c05987a10622 0x6404b8003013a 0x26e01188c50956)) (q (w 0x239c20d84df00a5 0x1dd442180cf0972 0x18bc2a985e70c56 0xac4279862d101e) (w 0x12940ea831107f2 0xcb406882db0ce6 0x28c0f180970f42 0x27404d811700b6))) (q (q (w 0x16e01180190006 0x2a41ec803f00e5 0xca41e687a100e2 0x1f5c1258306807f) (w 0x13cc311862d0ea6 0xac40018241007e 0xca43d080a1133e 0x1ce011801900b6)) (q (w 0x1cc3f68257106d 0x267c19484cd0f42 0x1ce02d80230006 0x8ac0e284990de1) (w 0x22940af80c70192 0x178422087a1079a 0xc46284ab0746 0x13c4315877508d6)))) (q (q (q (w 0x16c011801900e6 0x94c45a84d2812f 0x230c3d0409b8622 0x1d4c04b82b10136) (w 0x18ac31188210eea 0x8c039819709e2 0x25c1ec88f8812f 0x2c204bc05b0046)) (q (w 0x257c35e409b87ca 0x25c04d831d013b 0x16c03880230032 0xb74462409780e6) (w 0x1c400180970d62 0x25e02d80230032 0xc542df858b00b9 0x62432481cd0f4a))) (q (q (w 0x1f643ee85630fae 0x205c312862d058e 0x169c2788333036a 0x28405683e5019a) (w 0x1e841e683ff0a22 0xe7c1d1839907de 0xb4c3e885350956 0x1cc02d80230716)) (q (w 0x13e202ec019012e 0x7ec421409b8ba6 0x158c3eb85530c92 0x13c4312862d0c5e) (w 0xe6c3d080a1015a 0x2314158809b06ae 0x1cc04b805d0d62 0x16c011801900e2))))) (q (q (q (q (w 0x12440da808a80bb 0x14341588311063a 0x210405a839301ae 0xd8c1d885810e9a) (w 0x8c00c805d0992 0x16ac462405b80b6 0xd6c413405d8d62 0x1ce03883290362)) (q (w 0x23a045c39b0135 0xca4193834701c2 0x19ec18e871c811f 0x1ce40478735006e) (w 0x158c23c403780a2 0xa542a081b50ade 0xfc437083570a22 0x58405584ab07ee))) (q (q (w 0x28416b877301c2 0x15b43a9824a811f 0xfc15886e10a82 0xd1c0508703133e) (w 0x19ec04e871c807f 0x1e84047803f0e6a 0x14439c8499006e 0x16c01180030032)) (q (w 0x19c22b811e806f 0xfe11787d1068e 0xfc1d180410f41 0x1b2434f80510e72) (w 0xc00c80370fa2 0x1efa01bc05b0046 0x154c05f84210576 0x183c0ea85710bce)))) (q (q (q (w 0xfe425286090c1a 0x20c1ab83f10cee 0x1e841c981290142 0x1c7406883210dc2) (w 0x41434f86710722 0x12ac39c80370e06 0xd1c03b88c509aa 0x16c00c80230006)) (q (w 0x1e640578974807f 0xfc05984570f42 0xd1c03b88c509aa 0x16c01180030032) (w 0x174038808a807f 0x2b405c404180e6 0xac402e80410f42 0x6401f86b1118a))) (q (q (w 0x16c01b87110046 0x170c2bb8278807f 0x1c740da88d3053a 0x100418883210d8a) (w 0xac408b86730f42 0x1c4446e84c30846 0x9bc1154041868e 0xf643298343030e)) (q (w 0xf3c252850d065a 0x14c408b867303c6 0x1bcc0758347118a 0x1c4402083110196) (w 0x1c7406880b880a3 0x10fc30085c911a6 0x1cd41a380510956 0x1c4415983110082)))))) (q (q (q (q (q (w 0x7ac37040418e06 0x1c0c02087a10156 0x38a020c3470e22 0x170c06b81b50aee) (w 0x137446983f70926 0xc44388871d010a 0x14d405b80b30f42 0x110a028c2db118a)) (q (w 0x57c14e80990f2a 0xc643708823023e 0x1cd4388805101a2 0x12ac05987a10622) (w 0x10403282db118a 0x8c0018019068e 0x10601f803700b6 0x1c740da85a911a5))) (q (q (w 0xc4418e8491053a 0xac41c980d70a1a 0xd8c1d885810e9a 0xfc02088410992) (w 0x16c01b87110046 0x1dc408982e68047 0x14d400b85f30986 0xde01180190a76)) (q (w 0x9423180ff09f1 0xc004800b0062 0x12ac29d87f3006a 0x5c00c85f30986) (w 0x792012c0370046 0x130c3f980350006 0x9416d80170be6 0x64011853b0a6a)))) (q (q (q (w 0x9a401d80ba8007 0x5a00cc2650e62 0x2292011c0190212 0x100a012c1670f02) (w 0xc20b4031870e 0xfe08c80378826 0x562020c20106d1 0x1cc2028c42308ca)) (q (w 0x1284293405b802e 0xa7449d848880bb 0x19e15f86fc80cb 0x1c6484819f1309) (w 0x1ce39480030e41 0x1b3a03bc5490181 0x109c147829100da 0x1afc00186cc8107))) (q (q (w 0x22e2fe8030810b 0x1c7c437803b0e2d 0xf2c08c820e811f 0x1640e386c4812f) (w 0x26e00588e880b3 0xf5c004800b0101 0x5c36040818136 0x612040c081013b)) (q (w 0xf6c040809d08ca 0x24006809b07ae 0x18641d740818016 0x20400a409b8c7e) (w 0x20600186c0802b 0x5600a84f1068d 0x14841a2857f0c69 0x134402789b10f96))))) (q (q (q (q (w 0x146c006800b0012 0x2600a86230f4e 0x2600480810fc1 0x14d2005c8fb0079) (w 0x362d58533074a 0x5628e82050a41 0xac016824d0d09 0xfbc4b581f6807b)) (q (w 0x159c087812c809f 0x10e021891b015a 0x12ac22e815f1099 0xc8404980088103) (w 0x23ea049c40f0822 0x186a04ec5090f0e 0x10141f780fb072a 0x22050c58106c6))) (q (q (w 0x1a6034806d00d6 0x1184031811b0f5d 0x45410740639016 0x1b60c1800880d7) (w 0x25e1e880970799 0x1de4051c4110011 0x22057c7f50a6a 0x1fd405782d705aa)) (q (w 0xecc18287e6815f 0x1c82058c7170252 0x1cfc3d540b5938a 0x640ca8072816f) (w 0x2e623285008033 0x2ee28981030a29 0x22005c00b0799 0x2fe1d8838d0faa)))) (q (q (q (w 0xc628b80310a29 0x25a062c4650e7d 0x118c1908749074a 0x46c298409787ae) (w 0x253438540c98a66 0x1f2438240cb80e2 0x2ea066c6f70dca 0x692067c51510a6)) (q (w 0xdc00681630742 0x26f426188d90236 0x7cc389400d8846 0x2be29d80ae81a3) (w 0x35e0d7853b0031 0xf341e8811902ad 0x6541eb831904ca 0x33a009c0130022))) (q (q (w 0x4f2045c1f50116 0x135c0cd806f0522 0x20c020406f873e 0x15e2020c06f0486) (w 0x1194037c0030076 0x5c001837b0082 0xec23285788107 0x102067c003002e)) (q (w 0x20c28c80cf10a6 0x20e00b80030076 0x33e001869707dd 0xc01d89cb09d9) (w 0x1094213806881c3 0x38c04180e081c7 0x3e41fa40e1802e 0x20c07085fd0a32))))))) (q (q (q (q (q (q (w 0xc01d81f48107 0xc01d827a81c3 0x15e4232845f02f2 0xe6c1f8808d07aa) (w 0xb3c0cd8369073a 0xec0418011002e 0x247c08340118006 0x190430c85e7011e)) (q (w 0x3442c685850c7e 0xc01d807104f6 0xeac04e408f802e 0x16340678037105e) (w 0x42204ec00308c6 0xf842bc80cf84ca 0x5fc43d857881a3 0x234047809d01a2))) (q (q (w 0xfd44b583ef0122 0x5c001803b0022 0x2002008c0e10106 0x26243a140838ce6) (w 0xec1a08578811b 0x26c4c4408f8006 0x1c3c3738707095e 0x155410e87248123)) (q (w 0x1c4039808d0c7a 0x4404780030076 0x23405c806e811b 0x25ca046c011002e) (w 0x206402480fd0896 0xf6c05c80ad0e82 0x3da04dc267002e 0x3f401f83f101ea)))) (q (q (q (w 0xfc27d81f4807f 0xc01d809f01aa 0x44047809b04ce 0x7a44b9806909da) (w 0x10201fc08d002e 0x4540274041859e 0x25cc01f804107de 0x5c0f480030076)) (q (w 0x20c12e403f811a 0x13ac07180a704b6 0xfc020c2670006 0x4400b80030076) (w 0xbec027403f811a 0x5e403480c503ba 0x1244b984ed08ca 0x2340f4803f0082))) (q (q (w 0x5c001803b011e 0x2444a240118022 0x106038803f8f86 0x262431e85550439) (w 0x1cc001872500e2 0xc01d80410172 0x9d2020c08f002e 0x1d0a027c073095e)) (q (w 0x1cc0278913009a 0xc01d80410136 0x106008808f07f2 0xf5c415840503dd) (w 0x119400987490642 0xe444374013802e 0x52400980f3095e 0xc01d83ff0572))))) (q (q (q (q (w 0x4e03780110082 0x1a242578391010d 0x4c38786d50cb6 0x62402080030076) (w 0x121c43b401380de 0xc37180190e3e 0x441fc806f0026 0x7b40ad40118082)) (q (w 0x11c009c8f1105a 0x1194132819503d2 0x10604b87f08077 0x1361ed80ab00a9) (w 0x4e23282650025 0x4405080dd0011 0x102027c017009a 0x5f202ac463012a))) (q (q (w 0xf2c3cc406f8236 0x8cc03140839016 0x46c0c887690462 0xf6c3a083291236) (w 0x20e0f0808280c7 0x46c03184eb0321 0x246c3a083290106 0x1fc2031c26707b6)) (q (w 0x20623183210102 0x1e32041c0a90f79 0xb540368037073a 0x26f446c800d0192) (w 0x3a006c4230986 0x3e05682670092 0x13ac12e81410cdd 0x25cc4b78068806f)))) (q (q (q (w 0xc741ec83d28093 0x8c4119806880db 0x2262043c80d00d3 0xc011408d8986) (w 0x3e031800e8047 0x14c030805d0bad 0x14e113884501da 0x10e13183d90085)) (q (w 0x172047c6390e0d 0x23c3af843107fa 0xc1432d86b30d12 0x185442f408f8e0e) (w 0xc1425182250296 0x25e0a680268123 0x3a04dc0170e15 0x21c028400f87b6))) (q (q (w 0x106231804080a3 0x21e00884230e12 0x18402e409d8136 0x159434784e9097a) (w 0x13c36a40a78766 0x256425d812901a6 0x18543848683014e 0x23c2fa87d90bce)) (q (w 0x1c4c04e87070766 0xfec1fe870b0006 0x23e32d86b30d12 0xccc06987650c25) (w 0x108c024409d8976 0x36424b85f08093 0x131c0ae8311091e 0x13405086a9041e)))))) (q (q (q (q (q (w 0xfc21183050e16 0x91c03880b90e0e 0x26c1ed85030a76 0xfc04a8080807f) (w 0x140c29d871300e2 0x91c04d83db0172 0x22b4463403f8e12 0x1c4c38483d70e0e)) (q (w 0x23c28485050a76 0x1c1a026c03f0daa 0xfc36a808f1116 0x108c00880ca8103) (w 0x2c02281990d4a 0xf5c48383210a76 0x1b54123809b0102 0xfe384804d007e))) (q (q (w 0xc142aa855d0869 0xfc23284630e0e 0x12f402940458136 0xafc2da8617075e) (w 0x1acc344809d008a 0x24423286e70cb6 0x26c01f84630e0e 0x1c4c001870a807f)) (q (w 0x18c0a7403f807e 0xfc04d86f70e12 0x1bdc38480630076 0x1c2a01fc09b007e) (w 0xfe04d803f010e 0xf34055808300d5 0x1f0c01f404587a2 0x14e20780a2809b)))) (q (q (q (w 0x1fe2035c1530111 0x26436d408188ca 0x14cc16a80528107 0xc9c26040538a62) (w 0x1252043c09f0092 0x1b2c03687df073a 0xa8c3378037039e 0x22a01bc22f015a)) (q (w 0x1cb2036c53b0022 0x226008872b095a 0x22e00884af0e59 0x23e04580110e61) (w 0x22404780af00d9 0x2261d085f280db 0x13ac12c81ed1051 0x2040bc8265105a))) (q (q (w 0x31c43d408f91e2 0x5e404783e109d6 0x8b2040c0cf0102 0x1ca047c5f300de) (w 0x2512036c06d0116 0x1c2a039c731006a 0x12a045c6ed0f92 0xbbc28940218042)) (q (w 0x11ec25981ba8097 0x1d5a048c37106da 0x42c780910b6e 0x1264433814d02aa) (w 0x186431285630fba 0x1a8c0a884f30c56 0x1cf413986cd0cea 0x1cec09b87308003))))) (q (q (q (q (w 0x52a000c53d0002 0x1c16585d50aae 0x19d435185f9029a 0xa9441e87d90d9a) (w 0x1cf427a86250fba 0x6000853d0e26 0x1cc2003c11500dd 0x4a40328713006a)) (q (w 0x16a032c6e30132 0x1cc03287050076 0xf6c394403b87c2 0x6603980190076) (w 0x6403980230e61 0x161c2f389048033 0x10da011c1890c6e 0x30201dc07b00fe))) (q (q (w 0x15c4166405b8aa2 0x1abc15f82f10b6a 0x1ec13482650d4e 0xec364807d00f2) (w 0x19604280230d56 0x2644ca85730185 0x2e435b86a7060a 0x1b2403c807b032a)) (q (w 0x1aec01186ab0076 0x5c35f402380ca 0x8e01d86c90046 0x130c22c8089011d) (w 0x1a0201dc4650846 0xbc40240658326 0x1a32037c69f005a 0x1a043428265032a)))) (q (q (q (w 0x16242ca81930f9a 0x1fec30086030b92 0xa4017853b0d46 0xbe0378691005a) (w 0xa4015812900b5 0xf6132803c80b7 0x1a4401e88d51215 0x18042e4806f005e)) (q (w 0x19447386030b2a 0xa447386030b12 0x1dc2e5402f805a 0xac33e81291216) (w 0x4421180410052 0xf601786990d2a 0x2e4342806b0d01 0xa4015803d00c6))) (q (q (w 0x1a440178699005a 0xc841ec80448053 0x153c4b3402b88ce 0xa434f84f30c56) (w 0xf6014895a805b 0x2084348802b1215 0x1a0401786990c56 0x19f2015c03d005a)) (q (w 0xa434f802b00b6 0xae011855a8053 0xb6011802900c1 0x1512017c0290ebd) (w 0xa44be403d8052 0xa401189408083 0x16e0148222808b 0x18601180290591))))))))) (q (q (q (q (q (q (w 0x5d2032c02908a1 0x250a035c0290046 0x172014c0290046 0x8c010405d8046) (w 0x1b425787388043 0x1b9412786f88047 0x8b400c406f8da6 0x147a039c4ab096a)) (q (w 0x178c31e842111c2 0x19409480670b6a 0x1c8406b819504ca 0x2c419981890cca) (w 0x2d436d40778132 0x2e4390407980ee 0x14ec00c87ef0e56 0x1b6c1a0871700f2))) (q (q (w 0x20cc36d407780ee 0x1c842fb89c50b3a 0x145c24b829b0862 0xc1403b83f90a26) (w 0x1fec098802e80f3 0xba42aa889f0f22 0x6425a87b900ba 0x19941d980790a76)) (q (w 0x1e603b83fd0e56 0x148416082c30059 0x18f4174802b075a 0xfec1fe80650bf2) (w 0x1dc0c48665096a 0x6438b83410db6 0x1f5c2ce805a8057 0x199401585f50bee)))) (q (q (q (w 0x1c5c1a086db0312 0x146c06b87208057 0x1e438b802b005b 0x238c292402b8e56) (w 0x108c2ff87a711a6 0x107c39685e30bbe 0x4a41d98305131a 0x119439085010db6)) (q (w 0x16e00c80670056 0x16c009c1e90025 0x11943908501008e 0x1ee2023c3330056) (w 0x14ec01d88ff00da 0xac03b83f9008e 0x11c0168716808f 0x10541d287b0805b))) (q (q (w 0x2c1e681190332 0xf5c0ca832107a2 0x1c5c01584650e42 0x1b6a005c02d008e) (w 0x1bb4199824f001e 0xdc396400f8016 0x1cac25a808b104a 0x2c376806304ce)) (q (w 0xaa4020402b8032 0x1e140b284e70216 0x185425185410b3e 0x164c2b785b30bf6) (w 0xb611384b500ea 0x20c01680550e55 0x3c38b802b0db6 0x2c39086ed0cca))))) (q (q (q (q (w 0x9c4a7400f8032 0x19c00586ed02a6 0x2092007c019001e 0x1ca013c72d00da) (w 0x89c01287890562 0x1bf405f8720804b 0x2c3768153004a 0x1dfc046872b0536)) (q (w 0x96007853b0176 0x268c2da861705e5 0x9424b81530057 0x89c007853b0536) (w 0x1caa012c00b0dda 0x12ac25c8053001a 0x211444185d70082 0x3a433285b50c2e))) (q (q (w 0xfc3fb86fd054e 0x125c0a9802b053a 0x2c37682270a2a 0x9428b803101f6) (w 0x82006c00f0a76 0x165c496893f1152 0xa9c00685550b06 0x89c33281530056)) (q (w 0x145424b800b0dda 0x14ec012803101d2 0x2c3768027001e 0x3602787c28017) (w 0xc841e685290125 0x332007c90707ae 0x1bf41348003006a 0x9600b86fc8043)))) (q (q (q (w 0xd437b800d0df5 0x1bea006c6fd0a76 0x84006850707b6 0x1bdc038894c801b) (w 0x3436986fd006a 0x1b401940218a36 0x84382803b001e 0x1ba007c6fb004a)) (q (w 0x22aa010c00f001a 0x3c006846304d6 0x3601280210df6 0x86c08d83a50011) (w 0x17404b802e8013 0x18b42f38665126e 0x2c39784f30c4a 0x1f6449b8060801f))) (q (q (w 0x13cc31685e70c4a 0x2e007800b0e5e 0x1c42007c0190e79 0x741224019807e) (w 0xd4005401b8036 0x2a010c04d003b 0x119405b40258006 0x144010402784ca)) (q (w 0xe00580030022 0xf8406780250041 0x78c005402b8006 0xe8c19580070366) (w 0x31c013825f08aa 0x5e406780810026 0x99c012802108ca 0xe001801d0056)))))) (q (q (q (q (q (w 0xc003c0170015 0x83c05987c08007 0x108c02480a1064e 0x4e001800b0022) (w 0x4c00580870021 0x15a2001c0070006 0x154c15a80a5007a 0x6c40f8643017a)) (q (w 0x165c11e814d0566 0x168c01f82c5053a 0x17bc001800d003a 0x3400e803f0566) (w 0x9400740038006 0x4001c4ef0006 0x1e00187348003 0x1c9a006c0030dc1))) (q (q (w 0xc38e400f8006 0x4e00187028023 0x14f200bc0030e71 0xc338401b8006) (w 0x8600186f2803b 0x243a013c0031129 0xc424402b8006 0x75c09a80da8007)) (q (w 0xac13c89d905d6 0x18ec32185770aa6 0x4c436829d1146 0x241ea40138032) (w 0x13ac03483270fca 0x2b40bc87ab04be 0x7c014400984c6 0xa61af800a803f)))) (q (q (q (w 0x2a015c3ff0015 0x1004005402d81be 0xbe24c80168017 0x22dc00680090041) (w 0xa402f4009929a 0x8c28e4021891a 0xb601682928053 0x112010c3950041)) (q (w 0x542f487c5012e 0x18943ec8439002b 0x13d400086230f4e 0x126433680148063) (w 0x13d431187a70c4a 0x2018c0010062 0x7a014c0310052 0x10cc01c8133126e))) (q (q (w 0x179c2b184770862 0x18fc32085550c32 0xbc014863d0c76 0x401880170046) (w 0x7e28e8000802f 0x1ffc27880150c49 0x427886250fb2 0x1432640158f76)) (q (w 0x16025800b0056 0x165c4a4806b0021 0x644a68009001a 0x7400b801b000a) (w 0xab4016400b802a 0x6411780590042 0x14009401d8572 0x11cc00d80010016))))) (q (q (q (w 0x1c0078015002e 0x74001400b802a 0x1c211800b0562 0x425584b50976) (w 0x7c001c015002e 0x3e00a800e8017 0x6415c80090025 0x6c00780050002)) (q (w 0x165c00a801708e6 0x12004c00b0c7a 0x42002c0170036 0x18642f3804300ae) (w 0x190400685550bfe 0x684009863d0c7e 0x9c15c8523129a 0x11cc00080050032))) (w 0x240038003002e 0x12800f002a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h26 h28 h32 h41 h42 h44 h47 h48 h50 h52 h56 h58 h59 h61 h64 h90 h114 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u105 := (R u41 Z2064 41)
  have u106 := (R u42 Z2117 42)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u43 := (R u57 (R u42 (R u41 Z2067 41) 42) 57)
  have u45 := (R u57 (R u42 (R u41 Z2070 41) 42) 57)
  have u33 := (R u57 (R u42 (R u41 Z2072 41) 42) 57)
  have u9 := (R u57 (R u42 (R u41 Z2074 41) 42) 57)
  have good : Claims4 f s2108574 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),(R u7 Z1122 7),(R u126 Z2365 126),Z3791⟩,⟨(R u71 (R u70 Z342 70) 71),Z1455,Z2729,Z3945⟩,⟨(R u70 Z676 70),(R Z1687 u105 105),Z3098,Z4072⟩,⟨Z942,(R u70 Z1947 70),Z3508,Z942⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u56 (R u32 Z1172 32) 56),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3854⟩,⟨Z474,(R u32 Z1484 32),(R u56 (R u50 Z2765 50) 56),Z3974⟩,⟨(R u48 Z746 48),Z1780,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R (R Z4123 u43 43) u45 45)⟩,⟨Z992,(R u71 Z2002 71),Z3574,Z992⟩⟩,⟨⟨Z164,(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3885⟩,⟨(R (R Z552 u28 28) u44 44),(R u32 Z1543 32),Z2824,(R Z3998 u45 45)⟩,⟨(R u65 Z834 65),Z1833,Z3318,(R u65 Z834 65)⟩,⟨Z1034,(R u42 Z2135 42),Z3652,Z1034⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1374 u123 123),(R Z2646 u123 123),(R Z3919 u43 43)⟩,⟨Z622,(R Z1583 u96 96),(R u56 Z2875 56),Z4029⟩,⟨Z902,Z1889,Z3378,Z902⟩,⟨(R u6 Z1076 6),(R (R Z2271 u106 106) u112 112),Z3759,(R u6 Z1076 6)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1139 71),Z2421,Z3805⟩,⟨(R u65 Z396 65),Z1465,Z2742,Z3951⟩,⟨(R u7 Z691 7),(R Z1742 u114 114),(R (R Z3102 u122 122) u123 123),(R Z4080 u43 43)⟩,⟨Z951,Z1952,Z3515,Z951⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1190,(R u121 Z2531 121),Z3861⟩,⟨Z504,(R u32 (R u26 Z1493 26) 32),(R (R Z2802 u114 114) u120 120),Z3980⟩,⟨(R u48 (R u32 Z758 32) 48),Z1789,Z3245,(R Z4131 u43 43)⟩,⟨Z998,Z2011,Z3589,Z998⟩⟩,⟨⟨Z190,(R (R (R Z1344 u25 25) u28 28) u59 59),Z2621,Z3900⟩,⟨Z563,Z1550,Z2846,Z4009⟩,⟨(R u26 Z847 26),Z1841,Z3325,(R u26 Z847 26)⟩,⟨Z1041,Z2205,Z3658,Z1041⟩⟩,⟨⟨(R u71 Z308 71),Z1421,Z2693,Z3927⟩,⟨Z633,(R u32 Z1595 32),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4036⟩,⟨Z913,(R Z1901 u69 69),Z3424,Z913⟩,⟨(R u70 Z1091 70),Z2306,Z3763,(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1148 71),Z2427,Z3823⟩,⟨(R u65 Z411 65),(R Z1476 u125 125),(R Z2750 u125 125),(R Z3959 u43 43)⟩,⟨(R u71 Z723 71),Z1746,(R u126 Z3200 126),Z4087⟩,⟨(R (R Z975 u28 28) u52 52),(R u7 Z1977 7),Z3536,(R (R Z975 u28 28) u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1257 121),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3866⟩,⟨Z516,Z1534,(R u56 Z2809 56),Z3986⟩,⟨(R u1 Z795 1),Z1798,(R (R Z3258 u123 123) u125 125),(R Z4139 u45 45)⟩,⟨Z1002,(R u56 (R u48 Z2025 48) 56),Z3614,Z1002⟩⟩,⟨⟨(R u70 Z273 70),Z1354,Z2627,Z3904⟩,⟨Z577,Z1572,(R Z2853 u120 120),Z4015⟩,⟨(R u50 Z858 50),Z1849,Z3337,(R u50 Z858 50)⟩,⟨(R Z1051 u69 69),(R (R Z2220 u105 105) u123 123),Z3665,(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1427 u90 90) u96 96),(R (R Z2699 u114 114) u120 120),Z3933⟩,⟨(R u6 Z651 6),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4043⟩,⟨Z926,(R u6 Z1924 6),Z3434,Z926⟩,⟨(R u70 Z1099 70),(R (R Z2325 u105 105) u125 125),Z3778,(R u70 Z1099 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1155 71),(R u48 Z2450 48),Z3829⟩,⟨(R u42 (R u26 Z437 26) 42),(R Z1480 u125 125),(R u56 (R u50 Z2754 50) 56),Z3967⟩,⟨(R u71 Z730 71),Z1774,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4107⟩,⟨Z985,(R u71 Z1994 71),Z3568,Z985⟩⟩,⟨⟨Z141,(R Z1263 u90 90),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3881⟩,⟨Z526,(R u32 Z1538 32),(R u56 Z2813 56),Z3992⟩,⟨(R u65 Z826 65),(R (R Z1823 u44 44) u52 52),(R (R Z3263 u123 123) u125 125),Z4159⟩,⟨Z1022,(R (R Z2063 u112 112) u120 120),Z3619,Z1022⟩⟩,⟨⟨(R u70 Z277 70),(R Z1370 u123 123),(R Z2641 u123 123),Z3910⟩,⟨Z583,Z1578,(R Z2857 u120 120),(R Z4022 u43 43)⟩,⟨(R (R Z895 u90 90) u114 114),(R (R (R Z1874 u5 5) u33 33) u45 45),Z3353,(R (R Z895 u90 90) u114 114)⟩,⟨(R u6 Z1063 6),Z2258,Z3712,(R u6 Z1063 6)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z1450 u25 25) u61 61),(R Z2724 u61 61),Z3940⟩,⟨(R u70 Z667 70),(R u65 Z1676 65),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4065⟩,⟨Z933,(R u70 Z1940 70),Z3445,Z933⟩,⟨Z1110,Z2329,Z3784,Z1110⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1129 7),(R (R Z2377 u106 106) u112 112),Z3792⟩,⟨(R u71 (R u70 Z343 70) 71),Z1457,Z2732,Z3946⟩,⟨(R u70 Z679 70),Z1693,(R (R Z3099 u122 122) u123 123),Z4074⟩,⟨Z945,(R u70 Z1949 70),Z3510,Z945⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u32 Z1174 32),(R u121 Z2525 121),Z3858⟩,⟨Z480,(R u26 Z1486 26),(R u56 (R u50 Z2766 50) 56),Z3977⟩,⟨(R u48 (R u32 Z749 32) 48),Z1783,(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z4126 u43 43)⟩,⟨Z993,(R u71 Z2003 71),Z3575,Z993⟩⟩,⟨⟨Z187,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R (R Z2617 u49 49) u52 52),Z3886⟩,⟨(R (R Z553 u28 28) u44 44),(R u32 Z1544 32),Z2843,Z4003⟩,⟨(R u65 Z837 65),Z1834,Z3319,(R u65 Z837 65)⟩,⟨Z1035,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3653,Z1035⟩⟩,⟨⟨(R u71 Z301 71),Z1409,Z2681,(R Z3920 u43 43)⟩,⟨Z625,(R Z1584 u96 96),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4031⟩,⟨Z903,Z1892,Z3382,Z903⟩,⟨(R u6 Z1077 6),(R (R Z2272 u106 106) u112 112),Z3760,(R u6 Z1077 6)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1142 71),Z2422,Z3806⟩,⟨(R u65 Z399 65),Z1466,Z2745,Z3952⟩,⟨(R u7 Z703 7),(R (R Z1743 u106 106) u114 114),(R Z3103 u123 123),(R Z4081 u45 45)⟩,⟨Z952,Z1958,Z3517,Z952⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1213 u96 96) u120 120),(R u121 Z2532 121),Z3862⟩,⟨Z507,(R u126 Z1516 126),Z2806,Z3981⟩,⟨(R (R Z789 u96 96) u112 112),Z1794,Z3246,(R Z4134 u45 45)⟩,⟨Z999,(R u48 Z2016 48),Z3591,Z999⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z1345 u25 25) u28 28) u59 59),Z2623,Z3901⟩,⟨Z573,Z1552,Z2847,Z4010⟩,⟨(R u50 Z849 50),Z1846,Z3331,(R u50 Z849 50)⟩,⟨Z1043,Z2214,Z3660,Z1043⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1422 u90 90) u96 96),(R (R Z2694 u114 114) u120 120),Z3928⟩,⟨(R u6 Z638 6),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u121 Z2943 121),(R Z4038 u43 43)⟩,⟨Z916,Z1905,Z3425,Z916⟩,⟨(R u70 Z1093 70),Z2311,Z3764,(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1150 71),(R Z2430 u112 112),Z3826⟩,⟨(R Z417 u105 105),(R Z1477 u125 125),(R Z2751 u125 125),(R Z3960 u43 43)⟩,⟨(R u71 Z726 71),Z1752,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4089⟩,⟨(R (R Z976 u28 28) u52 52),(R u71 Z1988 71),Z3563,(R (R Z976 u28 28) u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1258 121),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3868⟩,⟨Z519,(R u32 Z1535 32),(R u56 Z2810 56),Z3987⟩,⟨(R u1 Z798 1),Z1799,(R (R Z3259 u123 123) u125 125),Z4153⟩,⟨Z1003,(R u56 (R u48 Z2028 48) 56),Z3615,Z1003⟩⟩,⟨⟨(R u70 Z274 70),Z1356,Z2630,Z3905⟩,⟨Z578,Z1573,(R Z2854 u120 120),Z4017⟩,⟨(R u50 (R u26 Z860 26) 50),Z1850,Z3339,(R u50 (R u26 Z860 26) 50)⟩,⟨(R Z1053 u69 69),(R Z2221 u123 123),Z3707,(R Z1053 u69 69)⟩⟩,⟨⟨(R u71 Z313 71),Z1428,Z2700,Z3934⟩,⟨Z656,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4045⟩,⟨Z928,(R u6 Z1925 6),Z3436,Z928⟩,⟨(R u70 Z1100 70),(R Z2326 u125 125),Z3780,(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1156 71),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3830⟩,⟨(R u42 (R u26 Z440 26) 42),Z1481,(R u56 Z2757 56),Z3968⟩,⟨(R u71 Z732 71),Z1775,Z3211,Z4108⟩,⟨Z986,(R u71 Z1997 71),Z3569,Z986⟩⟩,⟨⟨Z161,(R u26 Z1286 26),Z2594,Z3882⟩,⟨Z527,(R u32 Z1539 32),(R u56 Z2814 56),(R Z3995 u43 43)⟩,⟨(R u65 Z828 65),(R (R Z1824 u44 44) u52 52),(R u126 Z3291 126),Z4161⟩,⟨(R Z1025 u5 5),(R u42 (R u41 Z2122 41) 42),Z3620,(R Z1025 u5 5)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1371 u123 123),(R Z2642 u123 123),Z3911⟩,⟨(R (R (R Z602 u5 5) u9 9) u45 45),Z1579,(R u56 Z2862 56),(R Z4023 u45 45)⟩,⟨(R (R Z896 u90 90) u114 114),Z1880,Z3372,(R (R Z896 u90 90) u114 114)⟩,⟨(R u6 Z1069 6),Z2259,Z3713,(R u6 Z1069 6)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1451 u25 25) u61 61),(R (R Z2725 u49 49) u61 61),Z3942⟩,⟨(R u70 Z668 70),(R u65 Z1679 65),Z3095,(R Z4067 u43 43)⟩,⟨Z935,(R u70 Z1941 70),Z3446,Z935⟩,⟨(R u7 Z1113 7),(R u48 (R u42 Z2340 42) 48),Z3786,(R u7 Z1113 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1130 7),Z2419,Z3801⟩,⟨(R u71 (R u70 Z344 70) 71),Z1460,Z2738,Z3949⟩,⟨Z686,(R u50 (R u42 Z1707 42) 50),(R (R Z3100 u122 122) u123 123),Z4076⟩,⟨Z947,(R u70 Z1950 70),Z3512,Z947⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u56 (R u32 Z1178 32) 56),(R u121 Z2528 121),Z3859⟩,⟨(R (R Z496 u9 9) u43 43),(R u26 Z1487 26),(R u126 Z2787 126),Z3978⟩,⟨(R u32 Z751 32),Z1784,(R (R (R Z3236 u47 47) u59 59) u64 64),(R Z4127 u43 43)⟩,⟨Z994,(R u71 Z2004 71),Z3577,Z994⟩⟩,⟨⟨Z188,(R (R (R u26 Z1295 26) u28 28) u58 58),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3897⟩,⟨Z561,Z1547,Z2844,Z4004⟩,⟨Z840,Z1837,Z3320,Z840⟩,⟨Z1037,Z2201,Z3654,Z1037⟩⟩,⟨⟨(R u71 Z302 71),Z1410,Z2682,(R Z3921 u45 45)⟩,⟨(R Z627 u69 69),(R Z1585 u96 96),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4033⟩,⟨Z905,Z1895,Z3384,Z905⟩,⟨(R u70 Z1086 70),(R (R Z2275 u106 106) u112 112),Z3761,(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u71 Z1144 71),Z2424,Z3808⟩,⟨(R u65 Z405 65),Z1468,(R Z2747 u125 125),Z3955⟩,⟨(R u71 Z714 71),(R (R Z1744 u106 106) u114 114),(R u126 Z3198 126),Z4084⟩,⟨Z957,(R u7 Z1965 7),Z3522,Z957⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1215 u96 96) u120 120),(R Z2537 u114 114),Z3863⟩,⟨Z510,(R u126 Z1517 126),(R u56 Z2807 56),Z3982⟩,⟨(R (R Z790 u96 96) u112 112),Z1795,Z3247,(R Z4135 u45 45)⟩,⟨Z1000,(R u56 (R u48 Z2019 48) 56),Z3593,Z1000⟩⟩,⟨⟨(R u70 Z271 70),(R (R (R Z1346 u25 25) u28 28) u59 59),Z2624,Z3902⟩,⟨Z574,Z1553,Z2849,Z4013⟩,⟨(R u50 (R u26 Z854 26) 50),Z1847,Z3333,(R u50 (R u26 Z854 26) 50)⟩,⟨Z1045,(R (R Z2217 u105 105) u123 123),Z3661,Z1045⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1423 u90 90) u96 96),(R (R Z2695 u114 114) u120 120),Z3929⟩,⟨(R u6 Z647 6),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R Z4039 u45 45)⟩,⟨Z919,(R u6 Z1912 6),Z3432,Z919⟩,⟨(R u70 Z1095 70),Z2317,Z3775,(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1152 71),(R Z2432 u112 112),Z3827⟩,⟨Z421,(R Z1478 u125 125),(R Z2752 u125 125),(R Z3961 u45 45)⟩,⟨(R u71 Z727 71),(R (R Z1768 u33 33) u43 43),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R Z4103 u43 43)⟩,⟨(R (R Z977 u28 28) u52 52),(R u71 Z1991 71),Z3564,(R (R Z977 u28 28) u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1260 121),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3875⟩,⟨Z521,(R u32 Z1536 32),(R u56 Z2811 56),Z3988⟩,⟨(R u1 Z804 1),Z1800,(R (R Z3260 u123 123) u125 125),Z4155⟩,⟨Z1004,(R (R Z2061 u112 112) u120 120),Z3616,Z1004⟩⟩,⟨⟨(R u70 Z275 70),Z1360,Z2632,Z3906⟩,⟨Z579,Z1575,(R Z2855 u120 120),Z4018⟩,⟨(R u50 (R u26 Z863 26) 50),Z1851,Z3341,(R u50 (R u26 Z863 26) 50)⟩,⟨Z1057,(R (R Z2222 u105 105) u123 123),Z3708,Z1057⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1430,(R (R Z2721 u49 49) u61 61),Z3937⟩,⟨(R u70 Z661 70),(R u65 Z1670 65),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4047⟩,⟨Z929,(R u70 Z1935 70),Z3437,Z929⟩,⟨(R u70 Z1103 70),(R (R Z2327 u105 105) u125 125),Z3782,(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1158,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3831⟩,⟨(R (R Z472 u90 90) u106 106),(R u32 (R u26 Z1482 26) 32),(R u50 Z2759 50),Z3970⟩,⟨Z735,Z1777,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4110⟩,⟨Z987,(R u71 Z1999 71),Z3570,Z987⟩⟩,⟨⟨Z162,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),Z2613,Z3883⟩,⟨Z528,(R u32 Z1540 32),(R u56 Z2815 56),(R Z3996 u43 43)⟩,⟨(R u65 Z830 65),(R (R Z1825 u44 44) u52 52),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4166⟩,⟨(R Z1027 u5 5),(R u42 (R u41 Z2124 41) 42),Z3642,(R Z1027 u5 5)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1372 u123 123),(R Z2644 u123 123),Z3912⟩,⟨Z613,(R Z1581 u96 96),(R u56 Z2863 56),Z4026⟩,⟨(R (R Z897 u90 90) u114 114),Z1883,Z3373,(R (R Z897 u90 90) u114 114)⟩,⟨(R u6 Z1073 6),Z2269,Z3756,(R u6 Z1073 6)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1453 u25 25) u61 61),(R (R Z2726 u49 49) u61 61),Z3943⟩,⟨(R u70 Z670 70),(R u65 Z1682 65),Z3096,(R Z4068 u45 45)⟩,⟨Z937,(R u70 Z1944 70),Z3452,Z937⟩,⟨(R u7 Z1116 7),(R u48 (R u42 Z2342 42) 48),Z3787,(R u7 Z1116 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1132,Z2420,Z3803⟩,⟨(R u71 (R u70 Z345 70) 71),Z1462,Z2739,Z3950⟩,⟨(R u7 Z688 7),(R u50 (R u42 Z1710 42) 50),(R (R Z3101 u122 122) u123 123),Z4078⟩,⟨Z950,(R u70 Z1951 70),Z3514,Z950⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u56 (R u32 Z1181 32) 56),(R u121 Z2529 121),Z3860⟩,⟨Z503,(R u32 (R u26 Z1492 26) 32),(R u126 Z2788 126),Z3979⟩,⟨(R u48 (R u32 Z755 32) 48),Z1786,(R (R (R Z3237 u47 47) u59 59) u61 61),(R Z4129 u43 43)⟩,⟨Z996,Z2005,Z3579,Z996⟩⟩,⟨⟨Z189,Z1322,(R (R Z2619 u52 52) u59 59),Z3898⟩,⟨Z562,Z1549,Z2845,Z4006⟩,⟨Z845,Z1839,Z3321,Z845⟩,⟨Z1039,Z2203,Z3656,Z1039⟩⟩,⟨⟨(R u71 Z303 71),Z1411,Z2683,(R Z3922 u45 45)⟩,⟨(R Z628 u69 69),(R u32 Z1589 32),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4034⟩,⟨Z907,(R Z1900 u69 69),Z3385,Z907⟩,⟨(R u70 Z1089 70),Z2304,Z3762,(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1146 71),Z2425,Z3809⟩,⟨(R u65 Z408 65),Z1471,(R Z2748 u125 125),Z3956⟩,⟨(R u71 Z721 71),(R (R Z1745 u106 106) u114 114),(R u126 Z3199 126),Z4085⟩,⟨(R (R Z973 u28 28) u52 52),(R u7 Z1971 7),Z3524,(R (R Z973 u28 28) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1255 121),(R u50 Z2560 50),Z3864⟩,⟨Z512,(R (R Z1528 u90 90) u96 96),(R u56 Z2808 56),Z3985⟩,⟨Z792,Z1797,Z3257,(R Z4137 u45 45)⟩,⟨Z1001,(R u48 Z2022 48),Z3596,Z1001⟩⟩,⟨⟨(R u70 Z272 70),Z1349,Z2626,Z3903⟩,⟨Z575,Z1571,Z2850,Z4014⟩,⟨(R u26 Z856 26),Z1848,Z3335,(R u26 Z856 26)⟩,⟨Z1048,(R (R Z2219 u105 105) u123 123),Z3663,Z1048⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1424 u90 90) u96 96),(R (R Z2696 u114 114) u120 120),Z3930⟩,⟨(R u6 Z648 6),(R (R u32 Z1611 32) u64 64),Z3052,Z4042⟩,⟨Z925,(R u6 Z1923 6),Z3433,Z925⟩,⟨(R u70 Z1097 70),(R (R Z2323 u105 105) u125 125),Z3776,(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1153 71),(R Z2433 u112 112),Z3828⟩,⟨(R u42 Z434 42),(R Z1479 u125 125),Z2753,(R Z3962 u45 45)⟩,⟨(R u71 Z729 71),Z1773,(R u126 (R (R Z3207 u122 122) u125 125) 126),(R Z4104 u45 45)⟩,⟨Z981,(R u71 Z1993 71),Z3566,Z981⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1261 121),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3880⟩,⟨Z522,(R u32 Z1537 32),(R u56 Z2812 56),Z3991⟩,⟨(R u65 Z824 65),(R (R Z1820 u44 44) u52 52),(R Z3261 u125 125),Z4157⟩,⟨Z1019,(R (R Z2062 u112 112) u120 120),Z3618,Z1019⟩⟩,⟨⟨(R u70 Z276 70),Z1365,Z2639,Z3909⟩,⟨Z580,Z1576,(R Z2856 u120 120),Z4020⟩,⟨Z872,Z1852,Z3352,Z872⟩,⟨(R u6 Z1060 6),Z2257,Z3710,(R u6 Z1060 6)⟩⟩,⟨⟨Z315,(R Z1449 u25 25),(R (R Z2722 u49 49) u61 61),Z3938⟩,⟨(R u70 Z664 70),(R u65 Z1673 65),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4063⟩,⟨Z931,(R u70 Z1938 70),Z3439,Z931⟩,⟨Z1105,(R (R Z2328 u105 105) u125 125),Z3783,Z1105⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1163,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3832⟩,⟨(R (R Z473 u90 90) u106 106),(R u32 Z1483 32),(R u50 Z2760 50),Z3973⟩,⟨Z739,Z1778,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4112⟩,⟨Z991,(R u71 Z2000 71),Z3572,Z991⟩⟩,⟨⟨Z163,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3884⟩,⟨(R (R Z550 u28 28) u44 44),(R u32 Z1541 32),Z2817,(R Z3997 u45 45)⟩,⟨(R u65 Z832 65),Z1828,Z3317,(R u65 Z832 65)⟩,⟨Z1032,(R u42 (R u41 Z2126 41) 42),Z3644,Z1032⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1373 u123 123),(R Z2645 u123 123),Z3916⟩,⟨Z616,(R Z1582 u96 96),(R u56 Z2869 56),Z4027⟩,⟨Z898,Z1886,Z3375,Z898⟩,⟨(R u6 Z1074 6),(R (R Z2270 u106 106) u112 112),Z3758,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1454 u25 25) u61 61),Z2727,Z3944⟩,⟨(R u70 Z673 70),(R u65 Z1685 65),Z3097,Z4071⟩,⟨Z939,(R u70 Z1946 70),Z3500,Z939⟩,⟨(R u7 Z1118 7),(R u126 Z2363 126),Z3789,(R u7 Z1118 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
