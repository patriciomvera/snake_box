import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2454614 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119860189937736) (lf 155653) (lf 155653)) (lf 11879702701) (lf 14295793812) (lf 3375401)) (node (lf 1695919) (lf 8120639513) (lf 1144036915530088654) (lf 3391845)) (node (lf 120409073901723) (lf 13356277955) (lf 1071986469458690250) (lf 14362001413)) (node (lf 127005338427555) (lf 120410416439491) (lf 17181909208) (lf 15704342545))) (node (node (node (lf 73733) (lf 136353804124246) (lf 73733) (lf 73733)) (lf 12282388643) (lf 122060220711062) (lf 3359031)) (node (lf 5570256915) (lf 103366643761306) (lf 15772442819) (lf 3391859)) (node (lf 253975) (lf 954875284410613892) (lf 139104127639757) (lf 196615)) (node (lf 828759099802173576) (lf 15906513101) (lf 17114710238) (lf 15435874328))) (node (node (node (lf 40134926082057) (lf 139654620758136) (lf 40134926082057) (lf 40134926082057)) (lf 99517816152213) (lf 122060489179290) (lf 3162439)) (node (lf 117110136283283) (lf 103916399665325) (lf 127008828350631) (lf 3441021)) (node (lf 87650737709102135901454371) (lf 127008023044291) (lf 17114718439) (lf 14630469639)) (node (lf 1053944578930204834) (lf 14966989007) (lf 3482023) (lf 139649252048936))) (node (node (lf 1679533) (lf 3825655861) (lf 6376054863) (lf 3359063)) (node (lf 963857191810515078) (lf 450607) (lf 598057) (lf 1089553)) (node (lf 99517145063587) (lf 119311039013061) (lf 17248919761) (lf 12080021521)) (node (lf 8707709976289488486564) (lf 6107603027) (lf 3260687) (lf 119858981978166)))) (node (node (node (node (lf 9518817198302440767492) (lf 138551887888456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1466419) (lf 1540282755446358086) (lf 3178801)) (node (lf 270353) (lf 136901614297257) (lf 1144036915261587614) (lf 3457383)) (node (lf 1286173) (lf 15235342531) (lf 1071985919098699946) (lf 15435874309)) (node (lf 8486285992611741450374) (lf 981897982156300482) (lf 8389500989) (lf 16912449553))) (node (node (node (lf 1122437) (lf 128657491050586) (lf 1122437) (lf 1122437)) (lf 6863008549520194945170) (lf 136903762026697) (lf 3391803)) (node (lf 10403111059) (lf 4094124085) (lf 7315677221) (lf 3252619)) (node (lf 14966579355) (lf 56630687899719) (lf 1135037413930401964) (lf 12080021511)) (node (lf 58827831894059) (lf 5436465227) (lf 17249050873) (lf 17046683672))) (node (node (lf 237585) (lf 846777897163571348) (lf 745501) (lf 3162443)) (node (lf 954862087519248516) (lf 139100906021021) (lf 1071983720075411622) (lf 3359103)) (node (lf 15235063971) (lf 8486466154191170060422) (lf 17114718383) (lf 15704342535)) (node (lf 7315234853) (lf 16040714443) (lf 3178761) (lf 116560312827956))) (node (node (lf 647185) (lf 3825655849) (lf 69825364451415) (lf 3490135)) (node (lf 10330428900450345598984) (lf 1040415) (lf 59930565173291) (lf 11274616837)) (node (lf 810742502000967812) (lf 972891882211819656) (lf 130857723101360) (lf 12482723857)) (node (lf 385063) (lf 5839151171) (lf 3162391) (lf 138550679928886)))) (node (node (node (node (lf 1204359) (lf 126458065109076) (lf 1204359) (lf 1204359)) (lf 3557187603) (lf 1540282755446259734) (lf 3227955)) (node (lf 1319057) (lf 136351858475176) (lf 843875) (lf 3391851)) (node (lf 10537361557) (lf 5704818755) (lf 7315742765) (lf 16643981317)) (node (lf 97318121824421) (lf 7315497035) (lf 17181941948) (lf 11274616856))) (node (node (node (lf 73735) (lf 128658296356966) (lf 73735) (lf 73735)) (lf 11363464596172608782372) (lf 136354006204616) (lf 3440961)) (node (lf 29138736029715) (lf 68723570860085) (lf 7315431461) (lf 3449251)) (node (lf 2214830105) (lf 98530627489893313900199942) (lf 69826438324271) (lf 12482723847)) (node (lf 129204227498147) (lf 6375989323) (lf 3195139) (lf 109962437656616))) (node (node (lf 1286289) (lf 11437233557518980268054) (lf 696349) (lf 3178833)) (node (lf 47832447000599) (lf 1135011022429913260) (lf 991335) (lf 3506559)) (node (lf 15235113123) (lf 5436416009) (lf 140203773485231) (lf 16912449543)) (node (lf 12684992683) (lf 8781650092566125297862) (lf 3195149) (lf 128654940913716))) (node (node (lf 1302673) (lf 66524279136281) (lf 69825364418591) (lf 3277149)) (node (lf 87421711769747) (lf 499761) (lf 13355929156955920744490) (lf 12214255621)) (node (lf 88858040197222780681601030) (lf 58829979639883) (lf 811091) (lf 14227767313)) (node (lf 16040468655) (lf 1744981) (lf 3408153) (lf 117660227125306)))) (node (node (node (node (lf 1597587) (lf 139652204838996) (lf 1597587) (lf 1597587)) (lf 12550840499) (lf 122609976533143) (lf 3424565)) (node (lf 1543675923) (lf 11584825526706189451290) (lf 7181492323) (lf 3285391)) (node (lf 846764701413228692) (lf 117111478853827) (lf 8389500973) (lf 17046683653)) (node (lf 101716705222821) (lf 14027432139) (lf 210015244632158) (lf 13422362648))) (node (node (node (lf 1122439) (lf 136355146301546) (lf 1122439) (lf 1122439)) (lf 11363464596172608667668) (lf 122610245001371) (lf 3547567)) (node (lf 46732801187861) (lf 8389107765) (lf 61029808365639) (lf 3219847)) (node (lf 10805805200) (lf 118211393167559) (lf 16040943847) (lf 14227767303)) (node (lf 129205167055019) (lf 7449862223) (lf 3260675) (lf 126455112319016))) (node (node (lf 1417349) (lf 828762948696850582) (lf 12839492371139302883356) (lf 3391829)) (node (lf 118208171532435) (lf 483383) (lf 8121016361) (lf 1089543)) (node (lf 3557072931) (lf 110514274869385) (lf 17248936173) (lf 196625)) (node (lf 15906250925) (lf 14027448521) (lf 3326221) (lf 102266795671606))) (node (node (lf 1433735) (lf 31339638497305) (lf 140202699612367) (lf 3440993)) (node (lf 120407060603027) (lf 4765294659) (lf 130307900334251) (lf 13422362629)) (node (lf 100617059377319) (lf 129206509478091) (lf 1851570) (lf 14630469649)) (node (lf 1071953480082866342) (lf 119311307415701) (lf 3195163) (lf 136351925076026))))) (node (node (node (node (node (lf 286739) (lf 126457259802696) (lf 286739) (lf 286739)) (lf 11879702697) (lf 118761551593620) (lf 3457321)) (node (lf 927837191354318982) (lf 66524279021593) (lf 1004422578034032798) (lf 3424613)) (node (lf 120409073868947) (lf 13624713411) (lf 1071986469458690218) (lf 14362386518)) (node (lf 127005875298467) (lf 129206509461699) (lf 17181909176) (lf 15704662122))) (node (node (node (lf 172037) (lf 138552827412566) (lf 172037) (lf 172037)) (lf 12282388627) (lf 119311441764553) (lf 3408183)) (node (lf 10134659219) (lf 846779546229620890) (lf 15772442787) (lf 3424627)) (node (lf 778271) (lf 1630279) (lf 139104127639725) (lf 1105944)) (node (lf 828759099802157192) (lf 15906480325) (lf 141304359002361) (lf 15704342552))) (node (node (node (lf 79791760605864921497911300) (lf 139654889193596) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 103916265447573) (lf 745557) (lf 3227975)) (node (lf 117110136348821) (lf 103916399665309) (lf 131407143297191) (lf 3473789)) (node (lf 11208532131) (lf 127008023109831) (lf 16040911055) (lf 14630838362)) (node (lf 3288703019) (lf 16040730831) (lf 3514795) (lf 100067638165556))) (node (node (lf 918828892453732484) (lf 31339772813353) (lf 8523604055) (lf 3408215)) (node (lf 963870386419851398) (lf 450591) (lf 8120770601) (lf 1187973)) (node (lf 99517413531813) (lf 972891882211819716) (lf 17248919729) (lf 12080783412)) (node (lf 3288719403) (lf 5704933443) (lf 3293455) (lf 126456051843126)))) (node (node (node (node (lf 1204357) (lf 139651399532616) (lf 1204357) (lf 1204357)) (lf 3691421747) (lf 12617996332616565440534) (lf 3211569)) (node (lf 401425) (lf 136901614280873) (lf 778321) (lf 3178857)) (node (lf 237595) (lf 15235375299) (lf 1941613) (lf 15436128358)) (node (lf 1384489) (lf 1053955576194228418) (lf 208915598770236) (lf 16912621692))) (node (node (node (lf 1220741) (lf 136354072559706) (lf 1220741) (lf 1220741)) (lf 1482805) (lf 119311374647496) (lf 3440955)) (node (lf 12013756563) (lf 8389107771) (lf 892997) (lf 3375481)) (node (lf 14966579351) (lf 47834057990211) (lf 1957999) (lf 12080701492)) (node (lf 10994520702001000833058) (lf 5436465223) (lf 141304291885304) (lf 98967321215016))) (node (node (lf 368657) (lf 828761849185206420) (lf 8389353557) (lf 3195211)) (node (lf 1237015) (lf 139100905971885) (lf 127008761233574) (lf 3383707)) (node (lf 11476983971) (lf 8486466157489704943750) (lf 140203773485287) (lf 15704580202)) (node (lf 7315365933) (lf 14966972615) (lf 3211529) (lf 117659824472116))) (node (node (lf 385031) (lf 3825655833) (lf 52232909938719) (lf 3539287)) (node (lf 10330428900450345582600) (lf 8523309111) (lf 59930564976683) (lf 11275378728)) (node (lf 1368103) (lf 972891882211803272) (lf 1153052362329948336) (lf 12483436602)) (node (lf 909359) (lf 5839151123) (lf 3227927) (lf 139650191573046)))) (node (node (node (node (lf 1335431) (lf 128657088397396) (lf 1335431) (lf 1335431)) (lf 3959873587) (lf 12617996332616565440534) (lf 3277107)) (node (lf 1450129) (lf 136351858458792) (lf 876643) (lf 3441003)) (node (lf 12684861595) (lf 5704851525) (lf 68726792478797) (lf 16644087928)) (node (lf 101716168335525) (lf 663629) (lf 16980476092) (lf 12080021528))) (node (node (node (lf 188423) (lf 136354877866086) (lf 188423) (lf 188423)) (lf 11363464596172608782356) (lf 1794139) (lf 3473729)) (node (lf 46732801122323) (lf 68723570860077) (lf 1603340847549022244) (lf 3506553)) (node (lf 270365) (lf 98531217785703672605851654) (lf 69826438291535) (lf 12483354682)) (node (lf 129205167038635) (lf 7449731147) (lf 3219847) (lf 116559507521576))) (node (node (lf 1417361) (lf 101717107859607) (lf 1024077) (lf 3211601)) (node (lf 84022336846697872777953286) (lf 1135011022429913244) (lf 843849) (lf 3539327)) (node (lf 8338730055520019054755) (lf 12101424440460528091144) (lf 140203773452495) (lf 16912539772)) (node (lf 15906218155) (lf 1712209) (lf 3244301) (lf 136351522422836))) (node (node (lf 1433745) (lf 3825639465) (lf 122610245099727) (lf 3318163)) (node (lf 102815008792731) (lf 499745) (lf 13355938164155175485482) (lf 12214902838)) (node (lf 96218610196643) (lf 58829979607107) (lf 679987) (lf 14228267092)) (node (lf 11745452199) (lf 5704933397) (lf 3424537) (lf 119859250413626)))) (node (node (node (node (lf 1597603) (lf 119861129461846) (lf 1597603) (lf 1597603)) (lf 12148170915) (lf 122060287959238) (lf 3473717)) (node (lf 1812111379) (lf 103916399648923) (lf 15772475619) (lf 3309935)) (node (lf 1302559) (lf 117111747289283) (lf 16980484331) (lf 17046741118)) (node (lf 828759099802173604) (lf 13758980293) (lf 140754603065566) (lf 14227767320))) (node (node (node (lf 1237127) (lf 138554169589866) (lf 1237127) (lf 1237127)) (lf 103916265447603) (lf 14899962058) (lf 3490115)) (node (lf 83418980732527781374738436) (lf 8389107757) (lf 13208364209366475784230) (lf 3375485)) (node (lf 2885984291) (lf 127007486189767) (lf 17114718443) (lf 14228185172)) (node (lf 129205167022243) (lf 100949364644900102929465414) (lf 3326211) (lf 128654135607336))) (node (node (lf 1679493) (lf 101167352037526) (lf 1826911) (lf 3424597)) (node (lf 118209782145171) (lf 483375) (lf 6912811049) (lf 1106053)) (node (lf 29140078370853) (lf 119311039013063) (lf 17248936145) (lf 1187864)) (node (lf 12684992677) (lf 14027432137) (lf 3162383) (lf 109963377180726))) (node (node (lf 1695879) (lf 66524279119897) (lf 140202699612319) (lf 3490145)) (node (lf 120409073885339) (lf 5033730115) (lf 130307900137643) (lf 13422862408)) (node (lf 127005338443943) (lf 120410282221763) (lf 2039929) (lf 14630920282)) (node (lf 1450033) (lf 14497259716) (lf 3277083) (lf 138550948364346))))) (node (node (node (node (node (lf 548883) (lf 128656283091016) (lf 548883) (lf 548883)) (lf 11879686313) (lf 1761367) (lf 3195179)) (node (lf 1187857) (lf 101717107974313) (lf 1144036915530088606) (lf 3457381)) (node (lf 837756402579759250) (lf 15235326147) (lf 1071986469458493610) (lf 14630469637)) (node (lf 127005875364007) (lf 129207314800843) (lf 16711876792) (lf 16643981329))) (node (node (node (lf 303109) (lf 139652339056726) (lf 303109) (lf 303109)) (lf 12550824099) (lf 136903762043093) (lf 3424567)) (node (lf 10403094675) (lf 102816283967642) (lf 1053968771877191842) (lf 3506547)) (node (lf 10805829783) (lf 47833655337027) (lf 16980484301) (lf 11274616839)) (node (lf 1400875) (lf 1062963875027697860) (lf 17249067261) (lf 16643981336))) (node (node (lf 756683911430455428) (lf 103915996881045) (lf 745549) (lf 3424585)) (node (lf 810733704834072708) (lf 139100906021045) (lf 130857387704518) (lf 3506557)) (node (lf 11476967587) (lf 7896134315035445444742) (lf 16040911023) (lf 15435874311)) (node (lf 4094009387) (lf 13893198023) (lf 3547567) (lf 102266661453876))) (node (node (lf 253969) (lf 31339772813337) (lf 8523604047) (lf 3424599)) (node (lf 10330428900450345598996) (lf 1040439) (lf 1621361843396739112) (lf 196613)) (node (lf 774711505958748292) (lf 936859236700815496) (lf 140753462198480) (lf 12214255633)) (node (lf 401455) (lf 5704933395) (lf 3227925) (lf 128655075131446)))) (node (node (node (node (lf 1335429) (lf 117661971955796) (lf 1335429) (lf 1335429)) (lf 3959857203) (lf 1540282755446358038) (lf 3244337)) (node (lf 663569) (lf 101717040857256) (lf 193520355377184) (lf 3342697)) (node (lf 237589) (lf 1017924579749298371) (lf 8389501035) (lf 15704342533)) (node (lf 3288670217) (lf 1679437) (lf 141304224653501) (lf 17046683665))) (node (node (node (lf 1351813) (lf 138553095848026) (lf 1351813) (lf 1351813)) (lf 33538661834789) (lf 136354006221012) (lf 3350935)) (node (lf 801725406134829203) (lf 33539064504365) (lf 892965) (lf 3408249)) (node (lf 999887088878043286) (lf 56630687883331) (lf 69826438324327) (lf 12214255623)) (node (lf 10994736874783114616866) (lf 6376005711) (lf 3162371) (lf 100066832859176))) (node (node (lf 630801) (lf 846776247694688404) (lf 696397) (lf 3244363)) (node (lf 47830433718291) (lf 139100905971869) (lf 130857387475110) (lf 3408255)) (node (lf 12013854883) (lf 1646665) (lf 131407411994799) (lf 16643981319)) (node (lf 11879686315) (lf 16040714439) (lf 3227913) (lf 119858847760436))) (node (node (lf 647175) (lf 8120639543) (lf 69825364451407) (lf 3391835)) (node (lf 10404224882845128286226) (lf 8523309103) (lf 13355938164705535475786) (lf 12080021509)) (node (lf 56628540137507) (lf 1663051) (lf 140753461969072) (lf 13422362641)) (node (lf 11879702699) (lf 6107586627) (lf 3277079) (lf 109963645616186)))) (node (node (node (node (lf 1597575) (lf 136353669906516) (lf 1597575) (lf 1597575)) (lf 92484965266054652776169490) (lf 122610110881991) (lf 3375413)) (node (lf 1712273) (lf 1531963) (lf 811075) (lf 3457387)) (node (lf 10805813397) (lf 5704884293) (lf 68726792478765) (lf 16912449541)) (node (lf 101716705222823) (lf 630853) (lf 2089087) (lf 12214255640))) (node (node (node (lf 319495) (lf 138553901154406) (lf 319495) (lf 319495)) (lf 11363446580124630417428) (lf 6376087627) (lf 3506497)) (node (lf 29139004497941) (lf 4094074925) (lf 1892455) (lf 3539321)) (node (lf 270361) (lf 118210990497987) (lf 13503584176538450182190) (lf 13422362631)) (node (lf 102816082649251) (lf 6375989319) (lf 3227907) (lf 117659019165736))) (node (node (lf 1679505) (lf 101167352135846) (lf 1024029) (lf 3342673)) (node (lf 84023517546408279781031942) (lf 1135011022429847708) (lf 843817) (lf 57349)) (node (lf 1351717) (lf 114912455614661) (lf 140203773452463) (lf 17046683655)) (node (lf 11879686309) (lf 5436465225) (lf 3260685) (lf 138550545711156))) (node (node (lf 1695889) (lf 3825639449) (lf 140202699612375) (lf 3375457)) (node (lf 120407194837147) (lf 1441184869865881632) (lf 131407546245323) (lf 12482723845)) (node (lf 100616656707747) (lf 12175256455500821782594) (lf 203416228479026) (lf 14362001425)) (node (lf 16040452267) (lf 5704818709) (lf 3490073) (lf 126456320278586)))) (node (node (node (node (lf 873787397950718084) (lf 126458199326806) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148170899) (lf 122060287959190) (lf 3506485)) (node (lf 5570207763) (lf 103366643826858) (lf 15504007363) (lf 3482023)) (node (lf 270367) (lf 117111747322053) (lf 15906726093) (lf 1105937)) (node (lf 792726454291169416) (lf 15906480331) (lf 17181958382) (lf 14362001432))) (node (node (node (lf 1368199) (lf 139653681234026) (lf 1368199) (lf 1368199)) (lf 103915996995749) (lf 14899962010) (lf 3178821)) (node (lf 83418980840616371454885892) (lf 68723570810925) (lf 131407143526599) (lf 3391869)) (node (lf 2886000675) (lf 127008023060679) (lf 16040943823) (lf 14362001415)) (node (lf 837765199746654370) (lf 14027448523) (lf 3416479) (lf 136350717116456))) (node (node (lf 1417373) (lf 100617260679318) (lf 6376087639) (lf 3473749)) (node (lf 118209782210711) (lf 483359) (lf 991305) (lf 139269)) (node (lf 3557105701) (lf 114912455614601) (lf 17248936113) (lf 11274616849)) (node (lf 15906218149) (lf 941365585509941392) (lf 3211535) (lf 116560447045686))) (node (node (lf 1433759) (lf 3825541145) (lf 140202699579599) (lf 3514795)) (node (lf 102815008776339) (lf 5033746499) (lf 131407411765419) (lf 14227767301)) (node (lf 127005875314855) (lf 129206375243971) (lf 25233924152) (lf 15435874321)) (node (lf 3288703017) (lf 14497259668) (lf 3424547) (lf 139650460008506))))) (node (node (node (node (node (lf 548899) (lf 136352864600136) (lf 548899) (lf 548899)) (lf 797232803100295312) (lf 47834326425623) (lf 3309867)) (node (lf 139273) (lf 136901614297269) (lf 1144036915530023070) (lf 3408231)) (node (lf 981871590655615122) (lf 13624729795) (lf 1062978719843958954) (lf 14630821978)) (node (lf 6715398561535624495238) (lf 129207314768067) (lf 2072701) (lf 16644186232))) (node (node (node (lf 565253) (lf 126458467762266) (lf 565253) (lf 565253)) (lf 12550824083) (lf 136903762043081) (lf 3506487)) (node (lf 12013707411) (lf 1548349) (lf 811045) (lf 3539315)) (node (lf 10671579287) (lf 47834058006599) (lf 16980484269) (lf 11275395112)) (node (lf 58827831877675) (lf 1695823) (lf 17249067257) (lf 16912449560))) (node (node (lf 900799099506311300) (lf 846777897163571364) (lf 1024091) (lf 3457353)) (node (lf 954848892909928580) (lf 139100906021037) (lf 130857387704486) (lf 3539325)) (node (lf 12013838499) (lf 8486430125394151096454) (lf 17114718415) (lf 15436144742)) (node (lf 7315267629) (lf 14966972619) (lf 3383707) (lf 109963242962996))) (node (node (lf 385041) (lf 66524279136309) (lf 8523603999) (lf 3473751)) (node (lf 10330428896601853558792) (lf 1040431) (lf 1925227) (lf 1089560)) (node (lf 810740302977712260) (lf 972888033719779464) (lf 140753462198448) (lf 12215001142)) (node (lf 385067) (lf 6107619411) (lf 3277077) (lf 136351656640566)))) (node (node (node (node (lf 1597573) (lf 119860995244116) (lf 1597573) (lf 1597573)) (lf 3557187619) (lf 1540278906820018198) (lf 3309873)) (node (lf 1187977) (lf 136351858475188) (lf 1859683) (lf 3359083)) (node (lf 499741) (lf 1613893) (lf 7315742797) (lf 15704563818)) (node (lf 89462576903014139050622984) (lf 5167996997) (lf 17181941996) (lf 17046839422))) (node (node (node (lf 1613957) (lf 139652607492186) (lf 1613957) (lf 1613957)) (lf 29140480991253) (lf 136354006221000) (lf 3408193)) (node (lf 1220629) (lf 33539064504349) (lf 565285) (lf 3424633)) (node (lf 2214846489) (lf 56630687948871) (lf 69826438324303) (lf 12214919222)) (node (lf 129204361732267) (lf 7449747535) (lf 3187075) (lf 102265856147496))) (node (node (lf 9887797121271134814212) (lf 1499191) (lf 1024085) (lf 3440975)) (node (lf 47830836387863) (lf 851282596235411612) (lf 1071983720075411622) (lf 3441023)) (node (lf 15235080355) (lf 5436416069) (lf 140203773485263) (lf 16644104312)) (node (lf 11611234469) (lf 16040845519) (lf 3178765) (lf 126455917625396))) (node (node (lf 9961593105864873607174) (lf 31339772715033) (lf 69825364418639) (lf 3178845)) (node (lf 10404368998033204142098) (lf 8523309087) (lf 13355938164705535475754) (lf 12080685108)) (node (lf 56628540203047) (lf 58829979623499) (lf 140753327751344) (lf 13422960712)) (node (lf 11879702695) (lf 6107586579) (lf 3375385) (lf 116560715481146)))) (node (node (node (node (lf 1335443) (lf 138552693194836) (lf 1335443) (lf 1335443)) (lf 12282405043) (lf 122610110881943) (lf 3391797)) (node (lf 1204243) (lf 3959840795) (lf 811043) (lf 3211631)) (node (lf 12684861589) (lf 97926090784102505085681668) (lf 8389501005) (lf 16912523388)) (node (lf 101716168335497) (lf 893005) (lf 8523735135) (lf 12482723864))) (node (node (node (lf 581639) (lf 139653412798566) (lf 581639) (lf 581639)) (lf 11363464594523139899412) (lf 12765570287405265141786) (lf 3522881)) (node (lf 46732801155093) (lf 4094074909) (lf 7449927751) (lf 3187075)) (node (lf 10805821584) (lf 127007083520195) (lf 13503516619794991923246) (lf 13422878792)) (node (lf 129204361715875) (lf 7449731143) (lf 3252619) (lf 119858042454056))) (node (node (lf 1286277) (lf 101167352135830) (lf 8389304349) (lf 3375445)) (node (lf 100615985488019) (lf 1135011022027194524) (lf 8121016393) (lf 1105925)) (node (lf 29139809902627) (lf 119310502125765) (lf 9372022478413690945710) (lf 17046757502)) (node (lf 12685025453) (lf 12396576851988690042896) (lf 3293453) (lf 139650057355316))) (node (node (lf 1302663) (lf 8120639541) (lf 122610245099679) (lf 3408225)) (node (lf 102814874558611) (lf 1597507) (lf 130307900334283) (lf 12483338298)) (node (lf 127004935774371) (lf 12175328513094859710530) (lf 1859763) (lf 14362484822)) (node (lf 16040452263) (lf 1531270608053633044) (lf 3522841) (lf 128655343566906)))) (node (node (node (node (lf 1089541) (lf 128657222615126) (lf 1089541) (lf 1089541)) (lf 12550856883) (lf 118761685827734) (lf 3522869)) (node (lf 3422740499) (lf 103366643826842) (lf 15504007331) (lf 3359091)) (node (lf 253979) (lf 918844288368394372) (lf 15906726061) (lf 1187975)) (node (lf 828755251310133384) (lf 14027432133) (lf 17181958366) (lf 14630469656))) (node (node (node (lf 1630343) (lf 138555109113976) (lf 1630343) (lf 1630343)) (lf 103915996995733) (lf 14698496154) (lf 3227973)) (node (lf 117108525670547) (lf 68723570810909) (lf 131407143526567) (lf 3416479)) (node (lf 3422904355) (lf 127007486173379) (lf 16040943791) (lf 14362402902)) (node (lf 1053937981860438178) (lf 14027448519) (lf 3449251) (lf 138549740404776))) (node (node (lf 1679517) (lf 1515577) (lf 8523604059) (lf 3490133)) (node (lf 819742003734659206) (lf 1040443) (lf 991273) (lf 1187845)) (node (lf 3557138469) (lf 119310502125705) (lf 16040730801) (lf 11275477032)) (node (lf 15906349229) (lf 5839167571) (lf 3244303) (lf 117659958689846))) (node (node (lf 1695903) (lf 8120639529) (lf 140202699579551) (lf 3375461)) (node (lf 120407194820755) (lf 97322144410151951708749891) (lf 129207851638955) (lf 14228168788)) (node (lf 100617059360931) (lf 129207314784459) (lf 141303956054201) (lf 15436226662)) (node (lf 11215841098488869093392) (lf 118761551593620) (lf 3227943) (lf 116561655005256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x211613682770f85 0x132a423c27f0f59 0x212e19e884982fa 0x1b02426c1770995) (w 0x1774037484f8b7e 0x16c435c85dc90a3 0x5bc429c00900de 0xe04186416d82da)) (q (w 0xe0619e841a82df 0x212242ac2b90b15 0x148403148498aee 0x149c03145218a46) (w 0x188636586208a47 0x13c2d686b70b9d 0x2242cc00910af 0x16cc2e845ad8b5a))) (q (q (w 0x177442dc04f0b67 0x217e2d2858e90bb 0x14240ef839d00c5 0x57c42b48618a06) (w 0x171c32b48578012 0x219629d859c90c7 0x1a12433c49b0af1 0x40c21e48698b82)) (q (w 0x21b62d2859c90d7 0x1a22437c47f0b41 0x1afc35646898d3a 0x21ce2a3859a90e3) (w 0x16942cf48758b4a 0x21e61ce858e90ef 0x7243dc49309e5 0x169c2cd487d893e)))) (q (q (q (w 0x1aec365868e90ff 0x143442a84ed1103 0x143427648838926 0x14e428448858926) (w 0x22260dd8508910f 0x222e32486b70c79 0x10720f1c1e30355 0xf842ba488d884a)) (q (w 0x8341588230911f 0x85c14382589123 0x21c643886169127 0x107a44ac5410ad9) (w 0x1aa432148978846 0x1b3a44cc5df0c87 0x225a44dc6650d62 0x8c11a4897867a))) (q (q (w 0x17fa44ec20d004a 0x88400e45ff8d52 0x1b2c364489f8446 0x186a451c6ab1143) (w 0xa2c2c2486990d2 0x229e35f8658914b 0x96232fc5c30cbd 0x15f2454c217050a)) (q (w 0x1ab42be48a39146 0x167a456c5bd1157 0x171430f48af88ea 0x22b645686168c3f) (w 0x1aac2be48b1846a 0x22d622d841c9167 0x160245bc4270b01 0xa1c2c248b9884a))))) (q (q (q (q (w 0x22f621285849177 0x167245fc6bf0d79 0x170430148c18a82 0x85c14382568c07) (w 0x23161ef83f69187 0x2312463c2870b05 0x95a464c0270046 0xb1414f48cb843e)) (q (w 0x10241db8598919b 0x23462148584919f 0xa7a2fcc6b90bf1 0x16fc35748d38432) (w 0x12ee29684ba8d5f 0x1acc46ac67d0be9 0x236635f868091af 0x15f246dc6bf0c2d))) (q (q (w 0xebc2cc48dd8d66 0x237e232848d075f 0x160a470c8630d91 0x236c2f848e384be) (w 0x84075823911cb 0x19d2473c0250046 0x5f445448e99142 0x23b619e84c491d7)) (q (w 0x131a477c21f053d 0x16a438a48f182fa 0x213e427861891e7 0x1612291c5250a45) (w 0xae447948f58512 0x63c178823891ef 0x8c01086010c2a 0x14cc2cc42f1804a)))) (q (q (q (w 0x1664295856c8c03 0x23ee08182a491f3 0x15e247ec13501d5 0x1804384841f0982) (w 0x1bc2e388b50d92 0x5ac37485df05e2 0x97437682890b6e 0x87c46182570bd6)) (q (w 0xb9c37a86f101aa 0x436a82df05ca 0x48438080cb0dba 0x11d422387048003) (w 0x223422786fc85e3 0x1c642d1871505e2 0x638080cb0002 0xb9437a88cb0de1))) (q (q (w 0x1c542d1871905be 0x10942bf86fd089e 0x638080cb0002 0xbc615385910e29) (w 0x1c122dbc0010b01 0xfda36ec443115e 0x185c32c82350ae6 0x17c446185bd0dda)) (q (w 0x4d417280eb0de2 0x9c01280230042 0x185c36e87188c2f 0x42db84250dfa) (w 0x1bb2000c7010196 0x9ac13a86f11186 0x239a000c0cb0002 0x1bc445d86ed11ee)))))) (q (q (q (q (q (w 0xaa437a45b7826a 0x95c376821f11ce 0x16dc2bf81351186 0xae447345b78de2) (w 0x231c37688e705e2 0x1bc406585b7026a 0x1612178c00101a2 0x9d437645b784be)) (q (w 0x10a426986f88c2f 0x1c24479844f0dfa 0x224c13e86e902fa 0xbc447186170b6e) (w 0x406886f10196 0x170c2fa88fc8003 0x8c010857d0d66 0xeb61d683ae85e3))) (q (q (w 0x4388828105e1 0x8c10588b08003 0x40c05642f1804a 0x23842cc43af8182) (w 0x185e36586608b6f 0x1022330c6b10cc9 0x14ec43f46dd9136 0x226e45086ba8df3)) (q (w 0x219a457c541098d 0x150c26248b18432 0x191e34e8646916b 0x15f2463c26d0af9) (w 0xcec26248cb84ee 0x134c26a87b091c3 0x200c27087b891c7 0x109440c48e391c6)))) (q (q (q (w 0x10407548e7904a 0x138437d48f384f2 0x23fe270876e91ef 0x15404a85290add) (w 0xd0c45a490180a6 0x240e0c084c6916b 0x5f40d049058a8a 0xb4c02e82d0920f)) (q (w 0xc0c1cd832085a3 0x192635b864885a7 0x8ca484c3650edd 0x24c480490b816e) (w 0x16b62d785ac921b 0xfdc191830f06c9 0x13743b745af8812 0x6840be8766921f))) (q (q (w 0x244e13d857c9223 0x97248ac5cf009d 0x169444a491782fa 0x8c248cc0950126) (w 0x246e13b820d0552 0x123248ec4d10efd 0x2dc462491f826a 0x1dcc3bb875b118b)) (q (w 0xa2c21484270ec6 0x12bc0d187870ede 0x24c04784d109a6 0x2d4119492182aa) (w 0x249628688549247 0x13cc277839106e9 0x248632c89208723 0x2464493c5290ad1))))) (q (q (q (q (w 0x24c02a80530a82 0x21740374929812a 0x24ae09a82f490bb 0x23c496c33d06c9) (w 0x1ae42d8492f812a 0x4c405a80e48b63 0x24c61728766816b 0x6740be89290f1e)) (q (w 0x1dfc0aa8093011e 0xc4c3b949219242 0x24ce21384250ede 0x15d249ac2090ae9) (w 0x16a42b749378426 0x24ee286858a9273 0x24dc3b582c50f16 0x24d4057824d054e))) (q (q (w 0x24f63c1849307ee 0x24f249fc9290efd 0x109c3b9877707be 0x1d9c270876f0852) (w 0x2bc125493d850e 0x124c1ef893507ee 0x25062d48582926b 0x24d43b9842911fd)) (q (w 0x109c47f49358f06 0x24f449a87771287 0x1a8432c8155095e 0x1d7c0ae87630d7a) (w 0x137c3c344af9242 0x12be490875f095e 0x196610b82d90ecd 0x15f2490c3e90b59)))) (q (q (q (w 0x137c3af81a304be 0x1ab40aa8093011e 0x68a49ac4af0b7a 0x24f6049808f0512) (w 0x2516049808f0345 0x223c1fb88630d3d 0x2dc23a877b07c2 0x109449987730b3e)) (q (w 0x34417287770f1e 0x1d6c0b5820b04a2 0x1d7c144819d0ece 0x124c049808f02ba) (w 0x218e2bf825f02aa 0x1d8c14589430ebd 0x188c49a878710c6 0x223e3c184af0b7a))) (q (q (w 0x240604982c51201 0x9324a1c13501c9 0x3444a180af1202 0x55410c888f0eee) (w 0x1d9c2bf825f0be2 0x218c3b1875b050e 0x1e0c25785bd0c46 0x1daa447c9350f0e)) (q (w 0xa1c3b3888f05b2 0x188c3c188630ec6 0x24d43c384af0b7a 0x55432c824a90c7) (w 0x10413e80ea911f 0x1dbc3ad8901826a 0x95c3b34947884e 0x19644a4c0cb01a2))))))) (q (q (q (q (q (q (w 0x251c3bb827d1286 0x1d7c3b5888f015e 0x1d7c0ae87630eb6 0x250a32cc155128a) (w 0x1ddc3ad827d1292 0x86412580af128e 0x1d7c0ae87630cb2 0x24d43c38863128a)) (q (w 0x55425785bd0be2 0x19662318598895f 0x218e494852b0f1e 0x1b24269877f0ad2) (w 0x1dbc49d86bb0b8e 0x14a422787730852 0x24c02a80530f16 0x160a447c783012a))) (q (q (w 0x1dbc21480c90486 0x1dfc431856c926b 0x218e04a809309a6 0x97c12182390ec5) (w 0x24d24a2c2a7015e 0x218e02886e310c6 0x171c30a89450b05 0x16a425788630d92)) (q (w 0x10fa431c2a7111e 0x171431b488f8716 0x18de25285788b8b 0x142c28689390f15) (w 0x24d63c180950126 0xfdc1f0843f0ef5 0x12cc34285c10cba 0x64052838b126a)))) (q (q (q (w 0x10944998773018e 0x14437188630eee 0x1e0c249807500aa 0x1d7a2e0c0af095e) (w 0x24c04784df0346 0x8e232ec2450486 0x1d8c13d8685915a 0xa9c05784af0cba)) (q (w 0x1e2a2e0c5c10f0e 0x1e0c285850d0b26 0xe2c21d465d8b82 0x24bc1b28489066e) (w 0x1374187877f0ede 0x1c402a84b309a2 0x124c04a808f00ea 0x218e32e84af0f06))) (q (q (w 0x1ab4497c2810af9 0x218e43186810b7a 0x218e43185a90f0d 0x1dfc10f89170ebd) (w 0x1d9c26f80cb0ed6 0xb9407282df0a5a 0x170c36485f50b32 0x15f435586b30b8e)) (q (w 0x16a43c38281026a 0x1e0c431877b08be 0x17042c8878f015e 0x23c27089088b87) (w 0x60c26545f5812a 0x24260c184ce90c7 0x170c2d285c10b21 0x170e268893e8b83))))) (q (q (q (q (w 0x23c12f82711221 0x19242e749118126 0xec4087804f06ea 0xbec1c781c5086a) (w 0x13bc2cc84b31276 0x1b2434086bd110a 0x1ab42e385bd0d1e 0x14ac488857d0d56)) (q (w 0x13443af877f0ad2 0x254049808509be 0x170c3c784930dbe 0x15402985290f06) (w 0x4bc24640858f16 0x1dcc214876e825f 0x1234259844f069e 0x1b242e386750cfe))) (q (q (w 0x12bc24984630b32 0x113c3b941c58f06 0x4d40e2434f884a 0x15a42d3852b0f1e) (w 0xd3c3bb80950126 0xd3e1458582838b 0x2143c381c50add 0x19742e0878b0a52)) (q (w 0x254049805500a6 0x24c2042c75b095e 0x24c04781a102fa 0x7141448930838b) (w 0x12cc1878400838b 0x24a40e2878e8763 0x134c270877f0ebe 0x19942d741c58ede)))) (q (q (q (w 0x1b3c2e385bf0cae 0xf7c04a808f0d92 0x1e2c2d488f8886b 0x10d404a8093089e) (w 0x10a43b9878f08c6 0x185c30a4435838a 0x3441058235081a 0xa2414587670ec6)) (q (w 0x1dfc12f84d50ebe 0x12bc2d389290b06 0x10a43b983df0eb6 0x241a0e2c435038a) (w 0x16be049808f0512 0x116c2dec5a70b3d 0x15a20e2c435038a 0x146c2b544358a56))) (q (q (w 0x16fe04a80930a76 0x1aaa2e0c0d10819 0xdac3b745c38c2e 0x1b8c24e887c8b8f) (w 0x2dc3b145cf8e3e 0x16fc14581c50eb6 0x168c26a85830ebe 0xd2c19083648b7f)) (q (w 0x1d438f80550dc6 0x1a8232ec095011e 0x1292332c6630d7e 0x189a33fc0170032) (w 0x1402313c6690cfa 0x1ac431246818936 0x1a3e05b82348c4b 0xda2364c4270b09)))))) (q (q (q (q (q (w 0x254047833d084e 0x21f644c806e8dbf 0x25404985a90ad9 0x1dac47787669133) (w 0x24ce268878691f3 0x247249ac67f0af1 0x30412649199232 0x24fe10582309273)) (q (w 0x171a4a2c15d0461 0x171e04a808f09ba 0x19d24a3c4df0ebd 0x14ec48649498c2e) (w 0x252e04a80930ada 0xe2a4a6c50b0ad1 0x220427744fd89fa 0x253e19e891c9103))) (q (q (w 0x1d7a33dc67d0cf5 0x1dfa141c2831222 0x13843af491189a6 0x177e2ef806e92a3) (w 0x23e617282df11f1 0x1e0a4a9c177098d 0x142c28685690a72 0x1e0a4aac0950126)) (q (w 0x14ac296856b0a36 0x15e22b5c0950126 0xc641a542298452 0x1c7c03a836906d6) (w 0x1e1a3c1c095011e 0x15042cd4957923a 0x1c7c44f459b8b4a 0x13fc152489f8dc6)))) (q (q (q (w 0x256e211838092b3 0x1102322c6b10c89 0x1ac42f944ff89fe 0x2576269876e8be7) (w 0x1b442cc495f884e 0x1a0a4b0c6690cfa 0x16a42c046838d62 0x259610f857892c7)) (q (w 0x131232dc6b10cb5 0x155c2b449678a72 0x83411845578a52 0x178434c85ec92d3) (w 0x10024b5c06f01a6 0x10224b6c02b005e 0x148a4b7c5750cca 0x20024b8c02b022e))) (q (q (w 0xe2a4b9c82b0852 0x134c41349758606 0x176e35b85da92ef 0x199649b86650b81) (w 0x20c249bc113087d 0x8a24bcc4910926 0x1ffa4bdc0190036 0x11fc2cf497d89a6)) (q (w 0x26063a7808292ff 0x16024bfc97f0105 0x169c2a0877f12be 0x169c04980950ada) (w 0x260e21283fc92bf 0x2616106820b0fb1 0x261e015802f07fd 0x1cda4c4c5a70b01))))) (q (q (q (q (w 0x21d24c5c74709a6 0x262c4bf498d88fa 0x262e2a4859c92ff 0x169c45b895f12fe) (w 0x169c460495f931a 0x238a4afc95f12ff 0x1a842ba498d916e 0xe861d083dc8d43)) (q (w 0x31a4c7c2ab0fed 0x26461258247022e 0x264e02f8061059d 0x118424683ab0811) (w 0xefc1e685688757 0x127c43143bf868a 0x44c43c806290c7 0x265621e843b03be))) (q (q (w 0x60c12e49978b22 0x266e0be82549333 0x2182320c6b70c81 0x2186152829d0226) (w 0x203a4cec4d11021 0xa9c2c5499f87ce 0x268e0d282a49343 0x16824d2c8d701d1)) (q (w 0x6ec14e49a788ea 0x26ae29685989353 0x1af635f86bd0b15 0xa724d6c3370989) (w 0x5a24d7c14d0296 0x1aa431f49b1828a 0x13c2d9860a8c7f 0x16c62d880088b67)))) (q (q (q (w 0x99412886270821 0x203a313c20b01a2 0xf9c20449b3888e 0x175a4dbc469136b) (w 0x8ca2ebc04f0ce6 0x114c02749b9821a 0xafe2c582bf057a 0x1ba4ddc1d3037d)) (q (w 0x6cc14e45db8bb6 0x147428f8062937b 0x2706094829e937f 0x13a35ec6bd0d59) (w 0x174415f85150a26 0x14bc03785dd0d72 0x13743ff42bf88aa 0x174635f86908a27))) (q (q (w 0x19622eec6b10c31 0x1af42be46199146 0x1a5634e86948d23 0xf0e2b383c30add) (w 0x1a761e783c10ad9 0x266a35ec06105ad 0xbc16947ff843e 0x25d61cd897485a7)) (q (w 0x5920b3c02d02cd 0xb40b44165805a 0xc7e017831e82d3 0x622190c02f0641) (w 0xac0644189807a 0x61e01e81868193 0x382071c03b01c5 0xec06f40e18076)))))))) (q (q (q (q (q (q (q (w 0x78e0e181e281bf 0x4e2023c039008d 0xe402241398122 0x2460488136808b) (w 0x31a09bc093040d 0xac06240c78056 0x81e04a83dc818b 0xd221a3c03f068d)) (q (w 0xfc1a24349807e 0xd2e01f834a868b 0x26c21d0c0950741 0x8402143dd839e) (w 0xf5e04683d68087 0xcca18bc027062d 0xdc1984333806e 0x5c601a81708663))) (q (q (w 0x352069c03301a5 0x8c05e40d58066 0x2ee01180ba817b 0x221a0ffc08b03fd) (w 0x99c17848878936 0xbc624f890484cf 0x2662466c2191199 0x126425d49058442)) (q (w 0x2d613a80b48977 0x24d23c1c4290f05 0xfc1df49358156 0x5b601a816c877f) (w 0x22444c4a31111 0x16e400445b58b6a 0x262dd80088b73 0x13a2ddc5d5009d)))) (q (q (q (w 0x176402745d38ba6 0x17562f0806e809f 0x502037c5e300dd 0x184410a41418bfa) (w 0x85630982148bb3 0xeea17fc63b05fd 0x1a7c2ba43bb8c9e 0x178e35185748bc3)) (q (w 0x15d22fec6a50ae9 0x19f433445758d4e 0xbfe33e82fe8c23 0x17822fbc6390bed) (w 0x1afc31445e18d96 0x18a635f866c8c27 0x50231cc6bf0d41 0x1ac42f141418d62))) (q (q (w 0x17a635b85e88bc7 0x192a302c6b90c09 0x1aa42e6463b8d72 0x179635485e48b9b) (w 0x16d22f5c6a90bd5 0x1aa42ec45b58d52 0x16e634c85b88bb3 0x17522ddc6990b75)) (q (w 0x19cc03745d58d32 0x26316800880df 0x72027c62d009d 0x1ec00e403b8076) (w 0x18b636b801c80f7 0x7201cc0390039 0xfc00e403d807a 0x1de03b801c807f))))) (q (q (q (q (w 0x7203cc0790039 0x1c7c00e464b8e3a 0x19a63a1801c8c9f 0x72336c7330039) (w 0x1d1c00e46738e4e 0x1a66391801c8cfb 0x7234fc72b0039 0x1d2c00e46a18e6e)) (q (w 0x1a963ab801c8d47 0x72353c74f0039 0x1cbc00e46a98ea6 0x1ade39d801c8d63) (w 0x20a00ec73f0039 0x4c04140118022 0x5600a80828027 0x10a041c6db0105))) (q (q (w 0x11a021c0870062 0xa402240478052 0xf7601683dc808b 0xe2316c01f0c59) (w 0x1b8432540398052 0x193e371864e8c97 0x19a2041c6e30105 0x1bdc33646698e0e)) (q (w 0x19ce37586728cdb 0x1a6233ec70b0cf9 0x1bbc34f46998dce 0x1a8637d86a08d3f) (w 0x1a92351c70f0d45 0x1c4c35346a58e36 0x1aa638b86a88d4f 0x1ada358c6f30d61)))) (q (q (q (w 0x1c0c00e46b78dfe 0x4d413e82f4803b 0x14040e985088d73 0x1b2e1c3830c8d7f) (w 0x1b5e10682731289 0x92c12481db02c9 0x2242371c0c10db7 0x101c12846fb82ba)) (q (w 0xfc01e84ce880f 0x5c10e86e28e0f 0x1c4e22386688dc7 0x15e238bc1cd0a05) (w 0x9a43ca471d843a 0x9ac3c8471f84fa 0x131238fc71f0f5a 0x4ac0704723893a))) (q (q (w 0x1cae25085788e4f 0x1cbe03d80770911 0x1206242807f0901 0x1216251821b0af1) (w 0x1cce016802b0495 0x1f6239bc07d0911 0xaac49d473b85ca 0x1d0e09481048e7f)) (q (w 0x1cea3a3c50d1079 0xf2c1a5473b85be 0x38e09580e28697 0x1d2e01f803b083d) (w 0x1d3e1e583c70619 0x140a3a9c9bf0a01 0x133a3abc1bb137e 0x137c3e048918302)))))) (q (q (q (q (q (w 0x2666223882e928b 0x10424d8c50d0fc9 0xd842b449c381a2 0x21860dd8860938b) (w 0x271e3a58309083d 0x20ba4e4c4471055 0x206a4e5c82508ba 0x272e4e5845f08c6)) (q (w 0x1eaa36bc2a90dad 0x21424e6c27f04ee 0x137c3d745f98bf2 0x27464a28840939f) (w 0x274e3e6845d0f95 0x1ed24eac4df0f6d 0x135441949d789be 0x276e16f882e93b3))) (q (q (w 0x1b5a4eec8db0dad 0x276a4efc5750c3e 0xb7c40c49e18886 0x3b24f0c9e113c7) (w 0x110c3f945f98bf2 0x27962cf89e10fde 0x20824f3c4df1055 0x137c40a49d793ae)) (q (w 0x137c3dc49e98f66 0x1eac26f87d293d7 0x44009866893db 0x12323bdc77b002a) (w 0xcca4f7c08d0112 0xbb42cc83b710fa 0x10a42c042ed806e 0x1384176880b10fb)))) (q (q (q (w 0x48436684950922 0x1034204867713de 0x277c4ee83e70cc6 0x163a176c20d07ce) (w 0xb7c3e046778a36 0xb7c3eb42ed85da 0x20da176c2ed13bb 0xbb44ed49df89aa)) (q (w 0xbb416f882485db 0x21c446542ed9396 0xb7c42087c10dae 0x27c62bb825693b7) (w 0x279417689db13d9 0xd12176c481052a 0x1b342cc43cd879a 0x276e24c852d0c72))) (q (q (w 0xab44f2c15b0461 0x251445c8840855b 0x1d1442e42ed85da 0xb7c17649ed8efa) (w 0x27ce1f785b485db 0x27d63db84430f65 0x27de1f183e50b59 0x216a156c20d0559)) (q (w 0x27824fcc451089a 0x19441eb42ed85da 0x18c181893693c3 0x100421483a3063e) (w 0x24de0ef896d07fa 0x21e421f80a50e85 0x265c49b811700c6 0x16442c781df12da))))) (q (q (q (q (w 0x21e61e389748e87 0x24de2c889950b1d 0xb7c3c787431031 0xb7c4214743852a) (w 0x1eca176c2ed0e86 0x143c277474389be 0x265e16f89d0932b 0x27ee3df84df107d)) (q (w 0x27f600a80110079 0x8ca176c2ed132d 0xf7c20640b98172 0x128c0d8850293ff) (w 0x2806213836a8363 0x27f2501c4931071 0x27f2502c1830686 0x28140c1842108e6))) (q (q (w 0x1ec626e87b0940f 0x282611082230d49 0x235447988b71015 0x2dc09a82330c3a) (w 0x23ce10682a90f52 0x176c505c1fd1229 0xeac35c8451089a 0x236c30b867b0c5e)) (q (w 0x4d411986150c3a 0x2dc15482db05ba 0x23cc41283df0f52 0x1e343aa8719041a) (w 0x23ce3e084df1082 0x2092506c2d90fd5 0x9cc4794a0f87be 0xbb617682df0f82)))) (q (q (q (w 0x16c20dec14b0379 0x27fa479c3e307ca 0x4d43c94a1188c6 0x285624987d09427) (w 0x1bea176c2ed13b9 0x180250bc6c10bba 0x102236ec46f0dba 0x11bc4674a19876e)) (q (w 0x286e22782ec919f 0x3ba50ec2790f51 0x8cc2dd809b0bf6 0x216250fc20d055a) (w 0x25a41568a2182ae 0x289626f87849447 0x8c010800101cd 0x39e27481ac8003))) (q (q (w 0x20ca274c3d50919 0x99c3784a278a5a 0x28a600986a684cf 0x17f2515c0130ce5) (w 0x6b407384eb05fe 0x47c50f40e783ce 0xd4c245840885ff 0xa6431586450cc2)) (q (w 0xfa419280e705fe 0x202c05880411446 0x2094214830f0f52 0x181c4c183fd0802) (w 0x8cc0ab85d7015e 0x1c641068969055a 0xd4a073c78d0eaa 0x3a20abc3d5064e))))))) (q (q (q (q (q (q (w 0x55a156c121023a 0xab416d88510956 0x239c214880b0082 0x1c6442d87a90b02) (w 0x146440c878d0eaa 0x186c30e864711aa 0x11542c5845301ce 0x137c42084330562)) (q (w 0xbb450b88190f82 0x287450d82df0f82 0x26ca073c2df0f82 0xb7c4cc4157889e) (w 0x39e17680e7055b 0x4400a80130d3d 0xe6410342ed8ec6 0xd4e28c858a85ff))) (q (q (w 0x2772245c0bf0231 0x17cc33c40e781ce 0x83415789228957 0xabe15789b889d7) (w 0x186e359867b13dd 0x20d2157c20d055d 0x186c2be44d989b2 0x44405280c48c37)) (q (w 0x19160c284ce8c57 0x131a1c9c3930919 0x4a421f4647830a 0x248e09480ac8ec7) (w 0x1c8a4d9c4df0f7d 0x34c20949b98682 0x286e2518578942f 0x88c2bc4a1d8442)))) (q (q (q (w 0x288e26e83d6943f 0x10ea516c44f1029 0x18ac21e47638ec6 0x18ac1fe4a2f9306) (w 0xe0621383809463 0x1022519c3df0811 0x213c1194a3587d2 0x28de21183fa909f)) (q (w 0x2ea192c3251469 0x17342e94a39826a 0x210c2d489968b9b 0x3aa073c2df01ce) (w 0x20641fe80af031a 0x13a44054997889e 0x265c473842908c2 0x1ae416d82dd10a2))) (q (q (w 0x146442d8755026a 0x206438c84530f1a 0x11542c587a9089e 0x235433d86c70c5e) (w 0x1bec30e861f11b6 0x1f0426f88410562 0xb7c3e080e704e6 0x1bee315840081cf)) (q (w 0x265e181839b063d 0x13843e34a3b87f6 0x39e07389dc8f8f 0x19aa485c2751215) (w 0x28f607489dd8bee 0x2dc48988710465 0x28fe05180c490e3 0x131a236c46d0b31))))) (q (q (q (q (w 0x5401d4a418a72 0xc7451b4a438026 0x2c41088232948b 0x5f4144819e948f) (w 0x7a60f482509493 0xed61da812310a1 0xed206fc12701bd 0x9521dac03710b6)) (q (w 0x83c31c4a4b850e 0xaf41a94a4d892e 0xd4e24d8966857b 0x178a42bc15910ad) (w 0xc5a4b3c497041e 0x7441524a4f871e 0x13543e04a51853e 0x3443d44a53906e))) (q (q (w 0x295e07d843e94ab 0xb3616582cd00c5 0x2966196832f10a5 0x296e02f805d0a51) (w 0x19b252ec425130d 0x2dc16c86ef0432 0x3400585f701ca 0x167a52fc26b001e)) (q (w 0x19aa530c5a308b6 0x34409a85c114be 0x2c3798a610d32 0x1bfc1ef800f001a) (w 0xb3a52fc70312da 0x164452f8217043e 0x15e02c80570b46 0x1bda52fc3c7087d)))) (q (q (q (w 0x298638d821f05be 0xb943794a6380ae 0x15c38d8a6314cb 0xc54188885880af) (w 0x298e22786a890b3 0x2c006800f00ae 0x1bfa02bc96d0dfe 0x299e02b8a5d089e)) (q (w 0x1a62534c4d50ce5 0xb9438d4a6b84ea 0xa24536c6f312be 0x160c21388f70dd6) (w 0x299c35480570b02 0x16a4005800d001e 0x340058a670d52 0x125c2d64057801e))) (q (q (w 0x16a45314497892a 0x1604007800d0016 0x132c2a2818694cf 0x199434c4a6f898a) (w 0x1264381866907ce 0x20c387847f08f6 0x151c29d845b0cfa 0x16742cf85410a92)) (q (w 0x3400582eb0e36 0x1bcc10c86f7001e 0x21c434c4083842e 0x15c35382770412) (w 0x2c00780830d3e 0x4a41504057801a 0xae42c886a88ccb 0x20c34f8057054e)))))) (q (q (q (q (q (w 0x15e007800d0016 0x15c041c4010d6d 0xac005800f001a 0x15f43534057805e) (w 0x1c0e29c88ec8def 0x20a387c4df0ce5 0x20e017802b089e 0x3c2d28a718d52)) (q (w 0x15e02b800b001a 0x3c006800b0105 0x29ce0dc85028107 0x1ac416f821f0cd9) (w 0x57c15a823094eb 0x299402b8a6094ef 0x21c202bc0570e36 0x10ec3894a6184f6))) (q (q (w 0x29e62f086aa94cb 0x29ee2108423068d 0xdd253ec62104a1 0x14343484a7f85f6) (w 0x2a0e248896e9503 0x2a162be85c3081d 0x162a543c52f0bb5 0xad41da484f909e)) (q (w 0x27fc207844d08a2 0x188430b823303d2 0x3942f885ef11b6 0x1b8400f80b707be) (w 0x34409a820b04c2 0x25b435b41e98de6 0x3c006800b03d2 0xed4536801c876b)))) (q (q (q (w 0xed6005800f001a 0x29c2536c46109d1 0x2c006800f076a 0x16841d384fc876b) (w 0x11d414e88510876 0xa9c15a866910b6 0x110c2268451003a 0x25b437f81e910e2)) (q (w 0x1b8436c801f00b6 0x1a9c105826100ae 0x1c6c17182e1076a 0x1bcc16c866d05ca) (w 0x16e005800d001e 0x288205cc2b70171 0x16c373415b82b6 0x7a60dc82a480b7))) (q (q (w 0x13321dac4d10d4d 0xad44f244fd82f6 0x1a9c49786e68cd3 0x9341628a708dff) (w 0x2c01682d90cda 0x15c015800f001a 0xae02d86ef0de6 0x1a9a02dc2c50499)) (q (w 0x22fc31746f38e1e 0x67a38dc58b0e1f 0x1c2c26f86eb02fa 0xac014802d09a2) (w 0xa40168a4890e3 0x15c399496d8056 0xe1429e85008e67 0x1ccc535869e93cb))))) (q (q (q (q (w 0x97c007800d0016 0xf9c22e840c8d3f 0x3443886a68e67 0x29c2438c00f0016) (w 0x2c43885830b52 0x1032438c00f001a 0x83c2d64a2188d2 0x1b6636c801f0422)) (q (w 0x29ae1e981fb0ad1 0x972510c3e71441 0x1b6448a4a7181ba 0x2c5344a898622) (w 0xed2534c00f001a 0xac4388a690512 0x29a6007800d0016 0x2a2e1f3845d0811))) (q (q (w 0x57c11c4a8d8652 0x4c40754a8f856a 0x1b642e489150086 0xfdc18a83130622) (w 0x2dc370801f0ae6 0xd942af84cc8263 0x74350833d033a 0xb41fb83df09ba)) (q (w 0xa4007800d0016 0x229c015817d005e 0x172c02188fc805f 0xbc18a831310b6) (w 0x229c46d81310172 0x1bac05b86e1003e 0x21c414486fe805f 0x3c006800b0056)))) (q (q (q (w 0x1acc46a802e8263 0xa2435381310d5a 0x3c006800b0dd6 0x1c2c438869f0056) (w 0xc54544402f94d2 0x8e42b982b707ee 0x7c45388db046a 0x299c149401f8dc2)) (q (w 0xbc438822b0316 0xa9c0c682f48b93 0x4d435480eb0b22 0x2c2e4857f0106) (w 0x62c149800f001a 0x18bc2f888710456 0x2dc017815d003e 0x7f435c401f8d3e))) (q (q (w 0x18bc35681310ce6 0x7c15a8a8f11b6 0x1a7c007800d0016 0xd6c4c3401f816e) (w 0x61409b8569077e 0xa4c52e8353098e 0x14e40158059001e 0x14e424d88f10936)) (q (w 0x2c285850d0d46 0xbe015800f001a 0x19cc47b8429130d 0x3c006800b12da) (w 0x3400586af0dee 0x29a4385869f001e 0x20c36088548107 0x29a43858871005e))))))))) (q (q (q (q (q (q (q (q (w 0x7ec495402f8456 0xb4149817d033a 0x1c2c438869f0052 0x18c4115802b14d2) (w 0x19cc21488f68107 0x20c098c96d12c6 0xbc3548a690e16 0x3c006801f0d6e)) (q (w 0x6fc14e40838016 0x34016819d0406 0x5f402b80590052 0xa4c0158a690e16) (w 0x1642014c22b10e2 0x19b401489870afe 0x21c404182a70552 0x7c35b802f0d52))) (q (q (w 0xa6005800f001a 0x1c2a016c12701c1 0xa402b8a6910ce 0x3400581308053) (w 0x3c00686b7001e 0xa435786f70016 0x1c2c34f802f0d52 0x3400f86b714d2)) (q (w 0x1bca00fc00b001e 0x7c3778287050a 0x21c4007800d0016 0x1534539400b8056) (w 0x2c373400d8936 0x3e06e82568017 0x8d200fc0d101c9 0x1ac2014c159041e)))) (q (q (q (w 0x824105802b84ba 0xbe005803d0076 0x19f424d85390991 0x2c01e803f09a2) (w 0xc54188885680af 0x20e29584ce80b3 0x29d2098c4990bc5 0x44c082418d85ca)) (q (w 0x217c0c686a483fb 0x2c212874a831b 0x13262348598862b 0x16441b485610319) (w 0xff401f8039022e 0x6341fd83a3063e 0x63432785230016 0xe8c18f418d8016))) (q (q (w 0x19f426986a08ac3 0xf401f85770996 0x10a41da45c98016 0x634265867d0b92) (w 0x2c2bb803d007e 0x27e42e58042831b 0x2dc09a8a8f01d6 0x14860058520876b)) (q (w 0x148a031c00b00c5 0x2c4c845238016 0x172e00589be8b93 0x1c1a339c00b138d) (w 0x2c01f469f8016 0x1b66005874a807f 0x1ea01ec00b0079 0x2c01d407b8016))))) (q (q (q (q (w 0x1de00580768077 0x1cba370c00b0ea5 0x2c03c46e78016 0x1bae005886080f3) (w 0x281a377c00b0ead 0x2c4fe46f38016 0x1bfe0058a048def 0x290a383c00b126d)) (q (w 0x2c166470b8016 0xb3617c8a348017 0x1cbe049808f0339 0x2a0a3a5c1170189) (w 0x4434c47538416 0x1a663ad8013002a 0x41a3abca5f0879 0x1fa242bc0c10186))) (q (q (w 0x21c63fd886185b2 0x4c00880150d61 0x5ec26348f78ece 0x163c164852291fb) (w 0x42c2fc492b8b22 0x27ca085c437023e 0x10941fd45f987da 0x25b607f843c926f)) (q (w 0x1ac24c3c28b0089 0xcca4c8c225044e 0x118c2cc8409076e 0xb0416180628667) (w 0x26fe10c82470587 0x101a4e3c1bb0a0d 0x86414e44078ae6 0xa242c149f3858a)))) (q (q (q (w 0x28161eb848c93fb 0x251a503c2830eb5 0x227c12e894782fa 0x32c3ad89c30ece) (w 0x15f435586170822 0xdac1918301140e 0x1dfc04a808f06d2 0x227e48784d108c6)) (q (w 0x1cba10ac5b90429 0x1cbe029834f02d2 0x1582487c5411131 0x16fc3bb4a07860a) (w 0x16fe487877f12be 0x10fa487c305063d 0xc141904a358206 0x2976227878a9487))) (q (q (w 0x299e2c08a5f8b52 0x29406082d711f1 0x155a028c05300a2 0x1d4028864f0946) (w 0x254049807300a6 0x169c3c785a907fa 0x1dcc1fd83050b02 0x173a2abc05514ce)) (q (w 0x1dcc1fe855700a2 0x169c3c785a914ce 0xc241b240518b02 0x226449345578cba) (w 0x254049805300aa 0x1cbc2bf81a08b9f 0x12fc25e85f50ebe 0x23c24d849f0b9e)))))) (q (q (q (q (q (w 0x155a25ec0510126 0x1dfc269876f084e 0x23c02a8a43097a 0x1dfa2abc051012a) (w 0x1dbc48784d3097a 0x14402a85570852 0x12f632983d680a3 0x24722abc49b1251)) (q (w 0x173e02887870936 0x126c2ab85ab1219 0x1443c384d10efe 0x17d615882328aaf) (w 0xa8a2abc5870aad 0x144499464f8206 0xfec2e780848ca7 0x10d42cc465d8802))) (q (q (w 0x10d604a809308c6 0x10d4397c9190f1d 0x236445084b30a16 0xa0c2be86ad0d56) (w 0x173c25784d10efe 0x123c21187770eb6 0x1443c385570f16 0x15432e890f061e)) (q (w 0x1e2c44f872e8507 0xa0c02887870aae 0x1ddc4a78368886b 0x1e1c04a808f086a) (w 0x15432e890f00a2 0xc241a342838506 0x92c05185c8868f 0x10b44968430886b)))) (q (q (q (w 0x290c0288095011e 0x194c3bf80550506 0x1e1c02a8a430b8e 0x1d7a028c28300a2) (w 0xe1c21d428391e2 0x155e10c824c895f 0x162a2e3c0c70499 0x228446745c98556)) (q (w 0xee450c45cf8c2e 0x25404988948773 0x486090840c8ca7 0x197615c820b0465) (w 0xd3a397c0a70af1 0x8242bc489594be 0x68c0a181a0919f 0x15aa47cc093011e))) (q (q (w 0x19844ff456b8b52 0x39c3b5490d8d9e 0x5923b5c21f042e 0x85c52549198286) (w 0x1dfc2d7875e924f 0x109c3b784d309c2 0x241a496c2870b0a 0x13443af877f050a)) (q (w 0x23c496878709be 0x212c3b740938126 0x134426e875f0efe 0x1d7a425c05109be) (w 0x1e1c2d786df11fe 0x23e40b446df9096 0x13543af8289127a 0x212c3c386df0efe))))) (q (q (q (q (w 0x5a2049c0530126 0x1e0c47c8773112a 0x1d7c3b78289127a 0x14c3bf84d509a6) (w 0x1dca029c9310126 0x160c46885a914ba 0x14e40e246df850e 0x113c3c5889912c6)) (q (w 0x1b7c176875b016e 0x1dbc03a807300e2 0x14c2d7875f09c2 0x71649880930eee) (w 0x1e2c45f895510a9 0x10a42cc89630d9a 0x1b7c17681c50ee6 0x16bc3af84e10ede))) (q (q (w 0x1cc038807500a6 0x24c4049877708c6 0x2141ab840080a7 0x5f421685390996) (w 0x1d7c3bf876f11e2 0x137c26884dd113e 0x24c3bb80530f0e 0xa0a029c93100a2)) (q (w 0x13a2038c05109be 0x1c4498407388ca 0x1c63c380530a56 0x1d60e381cb05e9) (w 0x1c63c380711239 0x16bc3bf856b14b9 0x2143b58578810b 0x1c42ca80510ee6)))) (q (q (q (w 0x15e2029c93100a6 0x1e0c2d7876b00a2 0x1c4498859500a6 0x16bc4884053880a) (w 0x14c3b780711262 0x14e029876f12a2 0x24c402980930eed 0x1c600c80c480a7)) (q (w 0x32c06888970eed 0x14c457878e810b 0x5ac457409380a2 0x716029878f00a2) (w 0x1e1c0e3c5a70ca5 0x14c3c784dd0397 0x1b0431282508507 0x71c3c744e98416))) (q (q (w 0x82c12841c780a6 0x16be135857c8ad7 0x1aac31088cf04a1 0x1d9c13580850b5e) (w 0xa0c3b781c500a2 0x24a042c1c70f0e 0x71c3c38085128e 0x14c494878e810b)) (q (w 0x10b4190836a8127 0x15426288ed066e 0x15ec0288095011e 0x152c04282830ede) (w 0x72c029878f0126 0x255c028c0530f1e 0x14c4a5878e80ab 0x14c3c780550b4e))))))) (q (q (q (q (q (q (w 0x1e3c2df898880ab 0x1443bf893300a6 0x24ca02ac77300aa 0x14c3c7877f1312) (w 0x14c214893280a7 0x1443bf895d0efe 0x7940ff405180aa 0x5d412a405385ea)) (q (w 0x146028875a80ab 0x164a042c1bb0a05 0x5140b2408f858a 0x25620385c08127) (w 0x21320e2c2b10b15 0x119430041c7868a 0x2dc13282328397 0x7fe158884e83cb))) (q (q (w 0x24fa128c0170189 0x25a2132c2b904c2 0x2844411428391b6 0x1bda1b5c8171086) (w 0x5f441944078026 0x4c34f442d8f7a 0x16be0288011002a 0x16ba016c0a90059)) (q (w 0x5433e45bf91c2 0x188602880130022 0x6f206fc0a901bd 0x87c14e41bd83e6) (w 0xbee17d8a4e8c4b 0x2242329c4a3138d 0x151447e467d893e 0x19a613986688dbf)))) (q (q (q (w 0x296237bc70913d9 0x9402c475b806e 0x144088806280b3 0x1d9e26a87b68ebf) (w 0x1072203c051080d 0x7dc203476b81ba 0xda41cf832083ef 0x13543df432186ce)) (q (w 0x5400886a88edf 0x20223b9c0510026 0x15442ce477789a6 0xa940a581888eff) (w 0x45c16b47838512 0x2dc13a89428f0f 0x1e3e0bc82548f17 0x209a169c2d30875))) (q (q (w 0x4438547678ece 0x5743d7470b80a2 0x1f1410987c29097 0x224616f87c4909b) (w 0xbfa44ac177033d 0x36403b42ff877a 0xef626887ce81b3 0x22663e9826d0f85)) (q (w 0x106a44fc2810f25 0x3ec15148cf8672 0x23fe1e284c491f3 0x382488c5550b41) (w 0x1f404083450032 0x24a606d825c923b 0xe0e00d8383037d 0xe261e283070711))))) (q (q (q (q (w 0xf162bb812b1245 0x4c00880150cd9 0x54515492380a2 0x144161492d80a2) (w 0x24c620c80e28587 0x19a2499c3a30801 0x19a62d8885b041e 0x14423c847b1301)) (q (w 0x14400a8a28927b 0x250e13a8a46927f 0x13324a3c51b0a09 0x4400a8013007e) (w 0x13324a5c051080e 0x15f24a7c5430676 0x25561ef895194f2 0x18a290c0510a41))) (q (q (w 0x144023406380a2 0x1160288044808f 0x25c2291c0510a45 0x1442e5495780a2) (w 0x5602880148b97 0x4a008c0510021 0x144370401380a2 0x1bae02886ea8dc3)) (q (w 0x1bca377c0510ddd 0x14437f46f380a2 0x1c1e02887068dff 0x24aa005c0510015) (w 0x1444df492b80a2 0x146028898692bb 0x25ba4b1c4d113d5 0x143444049718652)))) (q (q (q (w 0x91a440c4931276 0x169449549818522 0x26fe223881a930f 0x18a1b7c36f10b9) (w 0x27ae16489c7858e 0x132a0dbc1b70025 0x2a1e6c4c7079a 0x16442c789ed8a4a)) (q (w 0x28a60b082469433 0x26224dfc9bf1045 0x9b43ca4a2b8852 0x10a447a4a438502) (w 0x26f616389bc9497 0x112527c4250835 0xdfc0314a598512 0x297621e843b01f6))) (q (q (w 0x2a1a52fc17d04b1 0x51c0ce4a678a62 0x80c2b44147829a 0x1554385414d8a7e) (w 0x61412a45538aa6 0x127c24e803a94d3 0x85c142878e94e7 0x61437f842094eb)) (q (w 0x44009801c94f3 0x4401f401d802a 0x266a541c3410686 0x4da543c217050a) (w 0x7662b6856503b2 0x2a262a185450e15 0x2a4600880150d49 0x2a4e44b80db14e5)))))) (q (q (q (q (q (w 0x132a54ac341099d 0x2a5401d4a9783ee 0x974494855314e6 0xd0401f455394e2) (w 0x2a6e1c385009533 0x97254ec3371091 0xae40294a9f82f2 0x108c4674aa1826a)) (q (w 0x21b62a4886c919f 0x88c00881851251 0x154c20c867c9253 0x133a2a9c18504ba) (w 0x154c2bb82211532 0x11fc23e8929030a 0x1ec626f87b08aa7 0xa944e081d1037d))) (q (q (w 0x2862494c129043e 0x12743584aa38b4a 0xcf426646b1893e 0x2a9e2bb824a954b) (w 0x8ca44ac1611129 0x22b620080af115a 0x1d5e3ab8975087d 0x25633186230129)) (q (w 0x2a4202dc21900b5 0x49c1524a918026 0x172c16188f89553 0x23e610c85030a3a) (w 0x2aae031837f0dc1 0x298635b8a610d31 0x15e2556c4631041 0x118c40e4aaf893e)))) (q (q (q (w 0x210c23188229563 0x2ad63b788349567 0x20e255bc28b048d 0xf7c3f74a27944e) (w 0x13643df4ab98fe2 0x44408244d9907e 0x2aee26a87b2820b 0x6d40a94abd9022)) (q (w 0x2b0615c8690957f 0xb5602f806105a9 0x202c561c4d3106d 0x4160528104958b) (w 0x2b1e13b82610fcd 0x2b2641d852d1069 0x1b62565c3010689 0x2b3623980150022))) (q (q (w 0x1ea567c84b0f89 0x1bd2568c9750606 0x4372489d913a 0x1b9610e89388003) (w 0x24e600883c71469 0x2b4e4358ad10875 0x133e24784cf12f1 0x1fc256ac0e70ff9)) (q (w 0x89436c4ad78cb2 0x1c2a56cc579044e 0x2b6e527841f08e6 0x1fda56ec15d0fa9) (w 0xb7c3fd4adf85be 0x201c27087bc95c3 0x2b960c2825c95c7 0x2132573c1290209))))) (q (q (q (q (w 0x414126484d930a 0x6c60d88076930b 0x2ba621d8ae7087d 0x15e406d84a30075) (w 0xa4c12a4aeb883e 0x3fc0d8806295db 0x6dc28141b181ea 0xf244ba4aef8946)) (q (w 0x20d2578c5a10876 0x6bc2814af389a2 0x23143d34af58aa2 0x231641188170faa) (w 0x141a57bc4d10c41 0xea57cc50103ea 0x19f434f4afb8146 0xb643ee467d8b5e))) (q (q (w 0x2bf6227880c8d3f 0x6b614c81e70359 0x79e10b8285048d 0x2bfe49182df1521) (w 0x1fc2580c2770fad 0x2c1616f8b0388c6 0x206256bc2df15ad 0x2ab44204a0f941e)) (q (w 0x2c1e16f87f4955b 0x2c263fd844f0fdd 0xea585ca0d0ff9 0x14b45834b0d8152) (w 0x101c385825a961f 0x2c3e5878ade84b7 0x20d2588c2df0fd9 0x2bf44114b13889e)))) (q (q (q (w 0x2c5e5898810962b 0x25d4082c07f0209 0x95a58ccae90eae 0x20439b4b1b95f6) (w 0x2c76508881c8e6f 0x2c7e3d784d50fe9 0x1eea55fcabf0025 0x204a590c83909be)) (q (w 0x6ec1524b23889e 0x2c9e17287e2964b 0x4a56ecadd0f7d 0x89424f8abf0302) (w 0x2afe08082a48303 0x18a594c2e50fc9 0x10ec21e839b01f6 0x2cae1ef89da8737))) (q (q (w 0x24e2596c17303f1 0x11ec113810303d2 0x2c961128b24965f 0x25624d4c2251351) (w 0x1b9a4acc5770872 0x169c4c546d98db2 0x279457c80149663 0x134c4194b338ec6)) (q (w 0x5e40fc4b35900e 0x2cde17287e682f3 0x271e2c9831b138d 0x2ce63e4815d0f65) (w 0x95a587cb0f0b31 0x7f44c24b3b8526 0x2cf6249883a930b 0x2cfe2cc852d1651)))))))) (q (q (q (q (q (q (q (w 0x1efa5a0c44f0fb9 0x15e25a1c80909c2 0x109456d4b458432 0x2d1e10b857895b7) (w 0x11025a4c2b90fa5 0xb5a5a5c0150202 0x173c37b4b4d83b6 0x2d4621783fa969f)) (q (w 0x24fa4c8c21f1321 0x89c327493f8022 0x7e408080128c9f 0x21ca5a9c225054a) (w 0x3ec16b487388f2 0x2d5e1c58a3496ab 0xa8a59bcb371081 0x1bec21e44fb89f6))) (q (q (w 0x2d6616f87ee8df7 0x1e425adc0c10801 0xfa5aec27f0502 0x1f3a5afc0db066a) (w 0x73c0494925924a 0x2d860d980628127 0x119c428845510b5 0x12843654b6388ca)) (q (w 0x146415d858a8d97 0xa7407d8b6096cb 0x444964b61853e 0xf6c18e83a496cf) (w 0x2dae28e837f16d3 0x2d8610c82c316c1 0x195442883d7025d 0x1baa027c04f10b6)))) (q (q (q (w 0x2a6a097c4a3044a 0x195609786a70942 0x1ada375c1010879 0xdfc3294a9b889e) (w 0x4c29f8aee8ca7 0x24524f2c4a313ca 0x1ec1c54aef857a 0x1464159858a96db)) (q (w 0x58c10c82468567 0x8bc1fb42c18582 0x172c1c38a56845f 0x195609786550d4e) (w 0x15e202ac22100a9 0x1f7252bc67f044e 0x1d5c2004b6f87be 0x148c4ab811316e3))) (q (q (w 0x2dce2c886770b1e 0xa8a5bac20d0bc1 0xb740774b77844a 0x147432942998532) (w 0x54e25181528ca7 0x1f3a35fc6bf14b9 0x40c03d4a5d84ee 0x2dee315875696f3)) (q (w 0x193a5becae90801 0x2cca27fc10309fe 0x24b2599c4a1070e 0x1e2496c01109be) (w 0x4d400f4b7f825e 0x2e0e3d187e51703 0x2e16584873f1645 0x207a5c3c3df16e9))))) (q (q (q (q (w 0x2e043d34b839706 0x20ea5c4c7e91046 0xe1435f4b239646 0x152459786548d7f) (w 0x152412d4655927a 0x2cbe435807684b7 0x84c1ef84910bc1 0x7400888f70d6e)) (q (w 0x248c31080150026 0x2e360b181e69717 0x2e3e0ed811300c5 0x1f643f88b810f2d) (w 0x1f143c587969723 0x2e1c3d54b938fde 0x1eec24c87b30f6a 0x14b440c47b98f72))) (q (q (w 0x14b44054b879026 0x14b440f4b95900a 0x14b456b4b97904a 0x13843da4b9995be) (w 0x7540eb824c9737 0x2e7e57d86da973b 0x1fb25d0cae11085 0x9e43ca4ba389a6)) (q (w 0x27b42c8426384c6 0x2e962d48a1893db 0x207a5d3c4d50f5d 0x1f025d4c8131422) (w 0x31a5d5c80b09c2 0x278a063c0a50222 0x2e8458489e3889e 0x92c16a8b8e975b)))) (q (q (q (w 0x206216ac0c70492 0x2d6440c4b8f889e 0x2ec64428812975f 0x1f6a5d9c5bd1759) (w 0x13843f64bb589a6 0xb643ca4bb78f5e 0x283c098883c9773 0x1b0435d88a11732)) (q (w 0x98413587928263 0x1fdc23189da9733 0x24861f589209777 0x20645dec44f1085) (w 0x2ecc2d48706977f 0x15bc1e182068e0f 0x10745af841a8787 0x2ae45dd4b5f884e))) (q (q (w 0x6b25d9c7f50fe2 0x1344418409b8136 0x2f0623189aa9777 0x20da5e1c2df1081) (w 0x22c17a4bc589a2 0xe3c53f4bc78112 0xe0e0408382871f 0x1bfa377c4a30ddd)) (q (w 0x127c48446ff830a 0x24e649c886a9213 0x1bca53fc55116fd 0x8340ff46f3830a) (w 0x24a603e892883ff 0x1b722a9c5550aa5 0x9d4550432f865e 0x13e4f7804e8dbb)))))) (q (q (q (q (q (w 0x2b321dac2750769 0x14c415f49ef88ee 0x185448587a4857f 0xaa410683df0bc2) (w 0x1c1c3fc8821102a 0x2a8638388330922 0x1a7c144825b0b39 0x8ac36b87b90b4e)) (q (w 0x96c1ef8b1484b7 0x1b0435d85dd0bc6 0x96e1068587170a 0x2b361f4832d12dd) (w 0x96e23c847b04b5 0x161c12d81311709 0x169c4324131841a 0x2c244f1813104b7))) (q (q (w 0x27f455d41318b0e 0x4c440b85a90d3e 0x2aee4c5877293c7 0x2dd430a890b1771) (w 0x169c4fe82a9041a 0x242c36b879096ff 0x1ee236bc2a9041a 0x1854115867709aa)) (q (w 0x169c1ef8b7f0dae 0x1e44436801c8f23 0x169c23d84791576 0x1e46550813113c6) (w 0x27f43dcc73b1615 0x8ac5d080e70b52 0x1e4655081310f22 0x11e423d886d1245)))) (q (q (q (w 0x27f45d349e38ff6 0x8ac33b8bb3109a 0x1fec4f187fd0b52 0x4c655081310f22) (w 0x1a823c8c0130d6d 0x1a8600880150026 0x1e4600880150f21 0x278e3d485c10fd5)) (q (w 0x11ec23c8b310c41 0x2c2e16f88369577 0x2a8409887f51576 0x169c33b89788263) (w 0x15b41d085669577 0x2dfe2488b168743 0x2aec5d3cb07106d 0x4c6098849116fe))) (q (q (w 0x24f255dc2d90fcd 0x2f0c227883f10da 0x4c440a87f91542 0x11e459887908263) (w 0x2a865d7870708f6 0x2e2a5bfc44f0fa9 0x21845c286bb1662 0x224a430c5a710ca)) (q (w 0x2184598870b080e 0x1c1c23d847916fe 0x2e9459882ec90c3 0x1c1c23c847b10c2) (w 0x2e2e17287e890c3 0x2ece2278baf9086 0x6242e481911299 0x10d43318143117e))))) (q (q (q (q (w 0x2bf41ef80cb081a 0x230c4938217050e 0x1c2c1e083cf1742 0x2dfc5d988c30256) (w 0x1f5a0c8c73708b6 0x6445d284359122 0x4c4550870710c2 0x1f145d28b088323)) (q (w 0x28b40c8c1310322 0x21864f6885e8e0f 0x1f4c3838aa3107d 0x1fe45e181910262) (w 0x113c3c841318322 0x226c49d41918ee6 0x2e1c40982b90cb2 0x13b23c8c44f0e0f))) (q (q (w 0x19342e983750a22 0x2246204832d0b6a 0x21cc2de847b0321 0x1f7244dcb310b4e) (w 0x4bc35b494d85ca 0x27b632c852b10d6 0x2a6c4f281bb157d 0x22fc42a850b10d6)) (q (w 0x87c39589ed0d9a 0x20344088707129a 0x226c5c7857b0262 0x1664295812e93db) (w 0x27b622789ec945b 0x97c54783f51189 0xcb42d6891504ae 0xdac20482110196)))) (q (q (q (w 0x177433089670bc6 0x1e243a887150cb6 0x87c248882307be 0x1aa21b5c817089a) (w 0x2f0441d8a2d0e56 0x87c435836b0d9e 0x210c2bd81311716 0x208c5598451106a)) (q (w 0xdae44d89ed102e 0xdac32dcb7f0f91 0x974144818886d7 0x2c944a6821f04ae) (w 0x2c5422788110f22 0x1e0c12e4791971e 0x2b23c1c21f04ae 0x89c4e08a510f0e))) (q (q (w 0x1e0c3c88bae918b 0x1cdc24481290256 0x15ec098889b06d6 0x28d403d436b8cb6) (w 0x14f410f88890e56 0x2044383894d070a 0x2e3c1b5857b0262 0x222403d47079136)) (q (w 0x1e0e1c2853d0e56 0x1c1e58a844f0e0d 0x84433085d11121 0x276c36786cd041e) (w 0x1e0c564883b0b32 0x2e2c10f844d1272 0x1fc2bd81310866 0x1c5442183a70102))))))) (q (q (q (q (q (q (w 0x20d424887890ea2 0x208c559845107be 0xdac44d8707102e 0x16a4495436b8cb6) (w 0x15ec098836b0cb7 0x12841c3850886d7 0x1c1e2a881b914fe 0x11ec59783871695)) (q (w 0x1e460808b2500fa 0x1c1c113810303d1 0x19fe33f8a1e8e0f 0x22463c589dd13fd) (w 0xbb444dc47b0b3d 0x24e659885a710e6 0x169c439889b0d31 0x29440df49ed9662))) (q (q (w 0x2a6e4c8825c94ff 0x101c00a870b11ee 0x2afe1bf82c29543 0x2bf638387910025) (w 0x1e0c03c80770321 0x6e447c41918e56 0x2d1409847838a7e 0x1102597c36b0af6)) (q (w 0x13fe08184ff157e 0x64427f89591469 0xdac10c8ba5165e 0xb0a0c8c57b0262) (w 0x4c08082a30ca6 0x6ec3c188f90a7a 0x644329c2190946 0x6462bd813106d6)))) (q (q (q (w 0x1764324813f0721 0x27c19685d3122a 0x1744508840908a2 0x143c36786cd0cc2) (w 0xcbc2cc89db0a22 0x2acc3c4883b1592 0x113c1ef87151086 0x8522ecc9790456)) (q (w 0x13bc04f832d027e 0x19842e88a110812 0x276c5e086cf0d9a 0x2acc3a8883b1592) (w 0x113c1ef87151086 0x169c2ec89790456 0x6445d2824f13fa 0x15ec098829506d6))) (q (q (w 0xdac5d28b170866 0x17661728842842b 0xdac5d282151765 0x19262d3834e842b) (w 0x18fc0aa82fb0965 0x2ec415385d3156e 0x1744269858b16ca 0x114c22a8683117e)) (q (w 0x196428686cf0d9a 0x20645c38813102e 0x85440886fd0ee2 0x15ec09882190c92) (w 0xdac5d2819112f2 0x2e942278ab482ab 0x55455e815506d6 0xdac5d28b1482ab))))) (q (q (q (q (w 0x226c00e415582aa 0x64659885a710e6 0xb5a10ac90d1355 0x1e2c3ca42d783be) (w 0x23943c5436b8f86 0xa7c08b80c88f07 0x32608180db015a 0x239624688e91355)) (q (w 0x23a62c983a513d5 0x98613082690f55 0x27ba134c21f0f1d 0x1e3e23984770026) (w 0xc861b383050641 0x19cc1b3c14f04b9 0x107406f843c8ce7 0xb945a087e891f3))) (q (q (w 0x27be59f8b26921b 0x1dda55bc5a913f9 0x2adc4be8abd889e 0x286a55fcab7162e) (w 0x196c55e4a1b844a 0x25f655f8b2712fa 0x2af62c5850d1645 0x1aec55fc8a113dd)) (q (w 0x25f45624abd957a 0x2b2628687d092fb 0x243258bc44f1299 0x109c45b88f50b52) (w 0x2ef2591c15512fa 0x2c8c40c88b70b52 0x238c4bec15512fa 0x15940f881369647)))) (q (q (q (w 0x32436c456f8ade 0x109c50d872b16be 0x2802064c21f02aa 0x10ec169838b0732) (w 0xce419a86730832 0x2964064832114ae 0x161410f8965050e 0x3260aa8b23084e)) (q (w 0x109c2c2897d0519 0xb4e0648b2302aa 0x24c40568243053d 0x286c01f810309fe) (w 0xa7a19cc2190af2 0xe6610c85c701f6 0xe641538abd14a5 0x2ad4252845b0292))) (q (q (w 0xcd419c88f914ae 0x86402885790642 0x196c2c280c905a6 0x2c8c0aa842712fa) (w 0x3262bb825c80a3 0x5542d48ab71319 0x20d2169c051175a 0xb4c3dc432189a6)) (q (w 0x1e0442e405180a2 0x16f2169c70d0e92 0x1460aa805108ea 0x7920aac02d04b9) (w 0x2dbc3ef41e58416 0xce618784b2866b 0x1a8431084db16cd 0x13fe5da87e28733)))))) (q (q (q (q (q (w 0xa722dec1dd02d1 0x73609b81cd03ae 0xe922e3c22711f5 0x126427743a586f6) (w 0xa940eb8b548ce7 0x75e1128b53053a 0x200a3c0c28904d1 0xca43a948fb972a)) (q (w 0x24c626986208ea7 0x13121e4c3c911fd 0x1ffa0fbc4cb03ee 0x2a5c33e47ff8512) (w 0x7cc0fa84c68cfb 0xf401f84ca91ff 0x5be19f816e807b 0x4040fb8307007d))) (q (q (w 0x21ac028843b087a 0xbc4375801292fb 0x1ada4bec05112fa 0x263624e849f14c6) (w 0xcfc03d82250af1 0x26344be8543098a 0x25f632d886b00a2 0x1af2500c225155d)) (q (w 0x147c28146bd80be 0xf3c2624a578366 0x7bc2634a598796 0xe1c01f41ef83e2) (w 0x15340dc85090b8e 0x298e53f82a483e3 0x7da462c12b1189 0x296400c84891532)))) (q (q (q (w 0x4447f85c694ff 0x23fe52c8a7f007a 0x24a432d890d177d 0x23fe028897d11fe) (w 0x252a486c3070ec5 0xe1c3b141f183e2 0x7c4462803d14ff 0xd4c52b8aab01f6)) (q (w 0x196c5a288ff0a72 0x7c6028897d14b2 0x2c945a286bd111d 0xbc400981011382) (w 0x29640f8801b044a 0x7c64be80510cb6 0x298a447c2f10025 0x231603e8077044e))) (q (q (w 0x2d5a47fc1f30b8d 0x90c2c24a978d7a 0x105620c8415015a 0x2a5c20a88ff0999) (w 0x2042a28737053e 0x25f44c6810314c6 0x126c24f849d0aee 0x7c632d805103e2)) (q (w 0x155403c83370e45 0x1cde2a0894a882b 0x1442d38b3110e6 0x11ec21e48ff83e2) (w 0x23fe0f888ff0202 0x23f24bec54d0a11 0x1d2c150454d8a9a 0x1fd416c87e28543))))) (q (q (q (q (w 0x23dc16c892291fb 0x2cc42cf847b131b 0x19e4536816c9533 0x2b344b7866107d6) (w 0x167c22d84110c4e 0x192449c802f05c6 0xca424c84db16ce 0x1a8c316864b026a)) (q (w 0x4400986a101a2 0x6444f68621002a 0x2cc454c889b1542 0x11ec1cc416d9456) (w 0x2cc40b689fd0b3e 0xb020b6c8b91456 0x21cc0b641918516 0x265c503850882db))) (q (q (w 0x5b6432816c8733 0x136e3658b5b00f1 0xe664cb83990a09 0x10fa316c4291149) (w 0x2544e1464b932e 0x25636088bf0cc2 0xe2365cae907f9 0x2de201cc011002a)) (q (w 0xe1435f84410942 0x5235fc4790a9e 0x5b2439c47908f6 0x884557416d8b4e) (w 0x24e62d385829137 0x21fe0b6854110fd 0x11e423d8b310e6d 0xd120b6c16d10fe)))) (q (q (q (w 0x1d5c1fd487f893a 0x9845a4884e92df 0x9863f3883f0fa6 0x213e41c850d107d) (w 0x6324f6c7b115c5 0x5bc00a4a99844a 0x11ec2d7416f893a 0x21fc26645af88f2)) (q (w 0x155443fc17b098e 0x2aae2d28b728aab 0x27b255ec5c9139d 0x11e44a589ed8aaa) (w 0x2b362a0816d08f6 0x1da571c93b0fed 0x1da591c49d093e 0x16820e3cb23038e))) (q (q (w 0x2b365668b2f8a82 0x15f24e6c9cd1155 0x15044d34b4b9486 0x9dc45649a7959a) (w 0xa72456c20d0552 0x2b361128013036a 0x249626889251061 0x1344401c4dd1005)) (q (w 0x5b459a89a716a7 0x231c3f149a7934e 0x58c0d14b3589a2 0x134c4034163840a) (w 0x2d560f685688347 0x141247ec4d111f9 0x222435f45058a16 0x6c22a7c54f070a)))))))))) (q (q (q (q (q (w 0x10f41bf80f50b96 0x1f8a0d8c4af0876 0x1afe3d0881d1702 0x1e2444c0c50801) (w 0x15e45abc49d093e 0x17c18e888896bf 0x8a6322822896df 0x15e2322c8bf1579)) (q (w 0xcdc1864b79891e 0x2e064818078861b 0x240a1a5c3070695 0x18ac150490396ae) (w 0xb0c56642a18802 0xbec445838e96af 0xa862e382a0871f 0x222e3e788ad0fe9))) (q (q (w 0x13bc0d289a10539 0x26862f888bf0ba2 0x7e09a826b003d 0x2e1e3c987c30f96) (w 0x2e225c7cabb0ff1 0x21145c38b910bea 0x2b1c44c45f5909a 0x153c3c88010908b)) (q (w 0x152c5c085ae8a9f 0xd5c26245af8936 0x126c43380a707fa 0x11ec0088551134e) (w 0x774372479188f2 0x143427841df83be 0x174446a8b891706 0x22665a586ad0d66)))) (q (q (q (w 0x1c7c44c884f04c1 0x7cc267828f0336 0x23bc10481a503da 0x5b4555829f0542) (w 0xdb420080af0a92 0x13444454261887e 0x5e610181788543 0x213c3d2827503fd)) (q (w 0xa843e987f9107e 0xc1c0b482610452 0x10fc1c5801b0616 0x174057874b0222) (w 0x5b44448b6f0802 0x11e423a8aab134e 0xf740fc41ff8a92 0x2cea130c19b0453))) (q (q (w 0x9ec56044cf953e 0x1a8c176850d0d32 0x24f443987730026 0x11e4555816d03fe) (w 0x27643de41ff88f6 0x24ea444c9630e97 0x20843f387a5012a 0x1c7c55a89631072)) (q (w 0x6040b5817f02e6 0x6d41538b4d03ae 0x116c5558acd01f6 0x11d42a4847b08f2) (w 0x24920b9c75702da 0x21c45a586ad117e 0x5fc110825c83af 0x5fc0eb8b8e82ff))))) (q (q (q (q (w 0x11d439381731206 0x1e42a4816d1556 0x5ce0ff89a70632 0x24f426887370c41) (w 0x11e40b6817303af 0x134435f417388f6 0x2d2c52186b311aa 0x185c25b89c283ff)) (q (w 0x20cc00f85ef1342 0x208442787e70f4a 0x7fe0ff8839107e 0x97412181f30539) (w 0x2de45af81ff04ae 0x2e420ffc0af0432 0x23545c18b890e7e 0x290c35686b3117e))) (q (q (w 0x1e235fcb8f1696 0x1afc5a3817f0616 0x116c55581ff15d2 0x2bc23a872702da) (w 0x13320ffc1730802 0x134449e473f8a82 0x11e423d862102da 0x101c009803f0e7e)) (q (w 0x11ec23c81ff10e6 0x9240b0829083ff 0x1c9c0bf81fd130a 0x86c23a816d0eae) (w 0xc6403c8b571632 0x11e423d89a7063a 0x18820b9c1ff02e6 0x4c01f84d10e7e)))) (q (q (w 0xc640b9893d080e 0x11e44d3816d03fe 0x1af41c5417388f6 0x40c51a8227053e) (w 0x19fa0fec0191556 0x28c05386bf15ca 0x445558401015e 0x11d40b9847908f6)) (w 0x11e40b981fd02da 0x53c17316b6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18790940677),(4,15089733908562725355524),(5,139101912670389),(6,1062978720179380399),(7,968375087236792479),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,963883581633183830),(15,1261055728110739476),(20,1387139475112747028),(21,58639470039886364226502710),(22,14362566807),(23,873787397950054451),(28,927837191622869129),(29,106663500767378),(30,1040455771756970130),(31,109414427410578),(33,145140367032329),(34,1376393),(35,1638537),(39,479133192635847967051101789558443071291396),(40,136904634491092),(41,96725281459813916304801824),(42,101167352062115),(43,1058452575932792953),(44,210470662604424519479910858758),(45,1139513522209980564),(49,13691617436),(55,14942214005766452543494),(56,107214464581781),(57,1585336893124976672),(58,1441211807900737568),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,1040455772025438319),(66,8781713157805590405283),(71,139104060137653),(72,1319070),(73,11476992165),(74,115153652698023243884576793),(77,52178243255081260601996605983754985491),(83,9408893442514921103556),(90,1261037034668236822),(92,11363577186163293044765),(93,10182981046451145187346),(94,10182981059645553156114),(98,98966516703378),(99,14228349077),(100,124806852034710),(105,10256632915856673923090),(106,10256777044239291965458),(108,968380583385489559),(111,12215083159),(112,117658348609682),(113,122609909285015),(115,139650057699387),(130,113811936993429),(133,470966416093431625870345749205055105531910),(144,1540282755446358047),(151,130857655820451),(152,8486488679886760657016),(155,97318457409704),(156,1319068),(160,127243058301481241373081635),(163,806241101665296520),(166,1062978718635778217),(169,8670771448846790983843),(170,963870937517965467),(171,14631469181),(173,12629004730224578821920678820347691012),(177,828761848849703048),(178,94569275629730),(179,98967322140834),(180,98967590576290),(182,140204444442837),(183,8523382158137434161310),(184,10846928735012546469922),(185,9408893442514921103506),(188,1071957328373563561),(191,100617059328150),(192,8523323606392395554974),(195,819750800968704162),(196,1035923583082487970),(198,9335011874682304741522),(200,1121499123700572329),(209,136352864600167),(214,6369414459848786694579663816376346),(216,1071985918830403743),(219,1058459173606678686),(222,102266125508775),(226,1711436585125765173),(227,571992983282154454622022131858),(229,210015244574799),(230,842270998732849320),(235,77078171589916297077833886),(236,1153052360450621608),(239,1067470221823287443),(241,1342104578082299938),(242,11363577188362450542617),(243,846777347407683748),(244,1058448728716075162),(247,127008761061551),(248,1144051209248342203),(251,1040455772562571422),(254,631420150276624680272935682195),(259,114912791199944),(266,38387342839918694645800982),(276,8781460923787441914021),(279,102761830983068566870712357),(296,98966986522773),(301,17114800363),(304,71937875479634262705381542),(305,100059383767081),(306,1387177408398270500),(307,100063678734341),(308,842274297670394025),(321,15384854805890759827492),(332,6369374840931826283952350211309586),(336,8486461648391646904441),(342,139652607483963),(343,1387141124581662749),(345,208915598368813),(350,208915598319661),(351,63140905975321729185755990396451733508),(352,842274297536159913),(353,112162871140533),(358,1540282755446251587),(360,138551150198964),(361,579387977797812130688010534940),(362,76170148892979588765204635),(363,1135037410910306460),(374,927840490963058740),(376,15503581347),(381,1459212463790161989),(383,14027415752),(390,8523413686633763471555),(394,9187446939738250166418),(395,11953868503918762827842),(399,112163609419970),(400,138553901154377),(402,1540282755446284355),(407,572013783364026447),(408,12027664488512367419458),(409,7748727318113949533057877208006722),(410,963886880704323638),(412,1603389776487792676),(418,963883583378350274),(419,1035952722691031239),(420,1035945575462789314),(421,1035950524204671175),(423,140754199945385),(425,15772475590),(435,1022417732673757334),(437,10330996435371281530902),(439,145655974592827369775372087065332959723524),(448,1121523315708190921),(449,932356736383549611),(452,119860459299015),(455,3320792278522405650501),(456,7343049350197241128486661276581930),(457,193520355352608),(460,1071985917353828522),(461,999919527021469868),(464,1153052360316616880),(466,8707849605472270713027),(469,12988048106798344429600),(470,210015244394575),(471,66196547779148995651354771),(472,13135041128572939681828),(474,6247675430039044540199953204641796),(476,1540292101295194191),(477,126941269766614630185648198),(478,126455917781044),(479,8707827083075684679856),(481,1153051260670771376),(482,1022439721631121555),(484,127008761307339),(486,8523413693230766112934),(491,1513254010252525640),(494,12080996517),(515,113261375971486),(522,9408879919618457878674),(534,9150409311109021220904),(538,139650460450868),(566,1720444884026613839),(576,139652943790294),(578,15772065955),(581,7859159740101682217107),(587,1751954682080706564),(597,2892057),(599,129207516225731),(605,13208440772759499882534),(606,1765455589385273416),(612,1720444884026613847),(615,9150409318259739713686),(620,1135043460975624316),(621,581898015011957426040679555234),(628,14056671215985937924118),(629,11363460092572981239833),(637,71637525696215513090637978),(638,1071983718196175017),(639,126457260458038),(642,1071985917487825005),(649,116561655308372),(656,139104127639708),(657,16980484252),(678,1058472921193111721),(679,9408897943913377415315),(681,9408879931715770310831),(682,77077544360078247078518953),(683,846779546430898324),(688,130305551278274),(693,11437233557519181594646),(695,1153051260938977448),(698,237501088940082),(717,140204712976606),(726,14351864145614343290884),(727,77077692010601377544290450),(728,14499438098204019703812),(729,11252856182725641633796),(730,14647012050793696116740),(731,187475256262750),(732,14794586003383372529668),(733,14794631044877875544068),(734,130304208838818),(735,8781690634857973399710),(736,12617996332616565317657),(737,3088727),(738,3547457),(739,120409073991827),(740,208915598770235),(741,15906726044),(742,9777116656828877504516),(743,1860056470931521615),(744,3416427),(745,14610163604140780027908),(746,14794640053176776130566),(747,14942204997467551956996),(748,139654889177143),(749,14351918195407746891782),(750,3449141),(751,14610172612439680614406),(752,227055728476210),(753,231453774987314),(754,3252501),(756,3186967),(757,3252503),(761,3449113),(762,6247675480516936983484480929865748),(763,3547417),(764,14647124667723489001476),(766,235302065684530),(767,3252519),(768,1720444883556876367),(769,3481897),(770,3219755),(776,3514711),(777,3416379),(779,3383639),(780,572023680512221240),(781,66526762172433),(783,3547445),(784,1035941175671111782),(786,103366643867818),(787,28412966809694825110355993),(788,3416411),(789,12080865429),(790,1121513418693976233),(795,1053968769662468258),(796,229254751731762),(797,3219787),(799,3252549),(800,3187015),(801,3252551),(802,15385422319371823292524),(803,1071983720075288751),(804,140204444131497),(805,120409946628250),(807,986391685037899923),(809,1058466321506148515),(810,77078171643961692502057080),(812,210015244632151),(813,16980582587),(814,11363757330148522106900),(815,3514709),(816,3449175),(818,1004406083547381919),(820,534975057619179537808024170889405196713988),(822,873800593164091450),(825,13355938164705535516714),(827,17181941995),(829,3514721),(830,69823804938916539466498194),(832,1071986469458731210),(833,3449189),(834,4464382312605236363284),(836,3481959),(839,93090424309049696622772249),(840,563016481123041336),(842,3481963),(844,113261375897624),(846,140752455327920),(847,116560447045691),(848,927851486079336520),(849,1053948976305422442),(850,1144020968852832382),(851,1116999371088609400),(852,1135013769598091388),(855,3449209),(856,1040456320707346486),(859,954869784503271508),(860,1441184869328953369),(862,138552223965364),(863,76171477274742170976698388),(868,136903627710648),(869,986407079945781434),(875,1387201049911582773),(876,9371950410921632088210),(877,6789217068525479542932),(878,96725281752546242816442393),(879,127008761045161),(880,1071985919098699932),(881,959367887847751827),(882,959370086870974611),(883,9371950409822120460434),(885,122060489056415),(887,1071985916481134748),(889,69823546725023656029962390),(891,569483248557709473859642834972),(892,140204444573918),(893,999919528095285428),(895,8523364145387386757278),(897,1058472921193439433),(899,1148547112294113455),(901,113261375897751),(903,3121473),(905,981891382267494525),(907,8781713157805590323373),(909,176480005750844),(910,15168086163),(911,12215189561),(913,130857387475139),(915,122609909031058),(917,15772180658),(919,15167824019),(921,188022595969046),(923,1148544912398336158),(925,12483739775),(929,116559507824724),(931,1144042956669296749),(933,136354878259320),(935,1017936125225369795),(937,31133308234820811101757493),(939,128657558904986),(941,2089303612203088261587729672962052),(943,112161730027669),(945,14698496159),(947,126458468302938),(949,999917878961954975),(951,138549740404839),(953,1135020367473262716),(955,138551887888487),(957,981897980142665818),(959,140754603040943),(960,1121499123834806441),(961,1391659017658638358),(963,1135011022027194517),(965,1261054628464893974),(967,1004423127924138158),(968,631420452950846484844102852755),(984,13423149177),(988,17047175350),(995,109963242799145),(1023,1121523313359118505),(1025,126457259958374),(1058,136351657132089),(1059,819747499278802998),(1060,1040440377856123049),(1061,837761893560393765),(1062,102266796671027),(1063,1135043461243666541),(1064,14462598659850004201478),(1065,1582191371073917402547305542893572),(1066,208915598770229),(1067,8043739782374401204373),(1068,1724175665335251888982071854546948),(1069,14499483139698522718212),(1070,1582216129875072045039775274549252),(1071,17114833132),(1072,140754603188405),(1073,127006882062499),(1074,17181958379),(1075,15772475570),(1076,2924853),(1077,122060489056403),(1078,17114833071),(1079,140203706212511),(1081,1148540515224412334),(1082,140204712902863),(1083,17114833118),(1084,128657827389637),(1085,1630363545428901930),(1086,140754200207561),(1087,71939609626716073086017705),(1088,563010433741979690),(1089,563010433742094389),(1090,1630371791967707210),(1091,129208120066218),(1092,16644882600),(1094,1121518367436087446),(1095,127007418769566),(1096,3468379745757778092054),(1097,1121496924677259414),(1098,8523224523902394065032),(1099,1040449725718405270),(1101,15503646883),(1102,1387210943570026501),(1103,98964167139380),(1104,3383679),(1105,25703686200),(1106,136903694655657),(1107,3416405),(1108,824258248953872534),(1109,27918278712),(1110,959374480890093621),(1111,140203236540582),(1112,129208119943349),(1113,27649843256),(1114,127008761372879),(1115,140754200223945),(1116,140754200223957),(1117,136903694672053),(1118,136903627808952),(1119,3416445),(1120,17181958375),(1121,136901480063126),(1122,8633950027638990168218),(1123,25233924151),(1124,186922815889413),(1125,25233924149),(1126,139100771754138),(1127,999917329072120009),(1128,136903493492920),(1129,103366643851418),(1130,3514649),(1131,3088665),(1132,3416421),(1133,3416373),(1134,28723585080),(1135,1720568580225490976),(1136,1071983720075485385),(1137,15436677288),(1138,4685954936513512472608),(1139,9372067505057135509588),(1140,9335115465171859439803),(1141,1040432131384615062),(1142,1071983720075550921),(1143,103366643867802),(1144,1071983720075288745),(1145,14499523693536048365572),(1146,136903694672041),(1147,927841590474686518),(1148,999919528296767670),(1149,9371999958214516793416),(1150,126456320934009),(1151,136903896236219),(1152,1261048030589820948),(1153,1071983716652572818),(1154,127005875265686),(1155,8523224525002375504008),(1156,1071983718196240547),(1157,11363577188362316300313),(1158,120409879503007),(1159,124808261599429),(1160,140203236507823),(1161,206716306628633),(1162,14315015698961427202052),(1163,1040432131183288470),(1164,94569275646117),(1165,1387175209643450404),(1166,963880284776161431),(1167,193520355377177),(1168,14351958748145626693636),(1169,927843789497942074),(1171,136901480063142),(1172,8634080632029593223327),(1173,17181941947),(1174,927837192025522297),(1175,25233924121),(1176,1035941175671111753),(1177,130306423758996),(1178,128658296758419),(1179,136903627808964),(1180,17114800312),(1181,208915598762044),(1182,9408956492909703970936),(1183,1117005968963780728),(1184,16980582584),(1185,1387141674135920659),(1186,139649252049017),(1187,1139541563380678826),(1188,2892119),(1189,1071983718733037726),(1190,116560447397972),(1191,127007486189734),(1192,544989436484976690),(1193,1071983720075174051),(1194,4464553466435654320178),(1195,139104127262869),(1196,8670992154369147363515),(1197,1040453574143418569),(1198,918837140670292132),(1199,140204713124055),(1200,188574767890526),(1201,15436415097),(1202,15168135351),(1203,231452701007907),(1204,11363464597822077575204),(1205,1582161660512826952449269436645382),(1206,122060488827027),(1207,1053962723825197210),(1208,31133455840301347552960562),(1209,8043757814362546061384),(1210,128656686538949),(1211,126458467663945),(1212,15705358435),(1213,1017920730653180084),(1214,8671010170415783207082),(1215,17114800359),(1216,74960337611633373553688740),(1217,136903627808916),(1219,17114833083),(1220,17114800344),(1221,17181958319),(1222,927843790034944158),(1223,1053944575775555645),(1224,106665178718262),(1225,112712626946228),(1226,13355938164155175510058),(1227,13624737989),(1228,139652607492221),(1229,1040432681274720425),(1230,126458065264724),(1231,981901272838471763),(1233,102816283836459),(1234,13909097250749998612488),(1235,140202431127752),(1236,129205234262179),(1237,1720444883825385566),(1238,1071983720075436227),(1239,103366643736739),(1240,1053942376752324662),(1241,138549740404857),(1242,1540282755714834502),(1243,1540300897656692806),(1244,130857387614403),(1245,1067481766225600674),(1246,1139539910891815085),(1247,138553096585302),(1248,1004406083547447455),(1250,8781713147908308115632),(1251,76473265913203121821540508),(1252,136354072600696),(1253,139652608213087),(1254,228710499549305),(1255,102265856663610),(1256,139654621102206),(1257,981902378591313972),(1258,119858042708058),(1259,136353804517462),(1261,4685954936513512489010),(1262,2810137),(1263,139653412798505),(1264,1747441190875791432),(1265,103372529342764646612525138),(1266,1062978719373877406),(1267,136354072313897),(1268,136353670299732),(1269,139101912670395),(1270,77078171625942345317941423),(1271,14094366441082954178654),(1272,124806919282838),(1273,139100771754154),(1274,119860995883048),(1275,14351949740946371952644),(1276,1769961385753706500),(1277,138555109474428),(1278,140754199961769),(1279,1540282755446382614),(1280,15503679651),(1281,136355146301539),(1282,106397868761486151220002848),(1283,130307363242181),(1284,1144020970262388862),(1285,117268608628417157407047684),(1286,139650191573051),(1287,1144031967324389459),(1288,1540300897388240918),(1289,12080021537),(1290,128654940856372),(1291,56830135562433993278825028779537268754),(1292,17181941941),(1293,15772115107),(1294,15772082339),(1295,15168102547),(1296,1540300897656692758),(1297,1513276000686424140),(1298,16643334161),(1299,9150639029325103300719),(1300,6936804533563976655011),(1301,140204444393673),(1302,14094370921041806483550),(1303,9187478468235586347188),(1304,118761551462555),(1305,1540282755446382662),(1306,120410080764051),(1307,118211795820740),(1308,10182981049200192692242),(1309,118761551651016),(1310,12654718653737749102600),(1311,98966516719765),(1312,129208120262822),(1313,12214804537),(1314,118211795853513),(1315,11363464596172608577555),(1316,9187518980837935972488),(1317,1121513418693992617),(1318,229253677752355),(1319,1121518367436087494),(1320,102816283992218),(1321,139653413142654),(1322,1143983580423577623),(1323,1071985919098577069),(1324,127008761438415),(1325,138554371817629),(1326,1035926878462722105),(1327,8523224525002509721750),(1328,288593678705065593810089837827217177354290),(1329,8633918497494601580698),(1330,8191264202515270484093),(1331,117572721930475793989894150),(1332,1040432681274720431),(1333,130857722060849),(1334,1585314902892421152),(1335,8523413684433464918178),(1336,968374537145335967),(1337,127008827957394),(1338,100617462079657),(1339,1387139475112869933),(1340,69823657405488098287272086),(1341,569519521461118857394437767318),(1342,15237262836703147900950),(1343,129207314702495),(1344,563016481055932472),(1345,8523364145386782736542),(1346,4464503924089967542294),(1347,127005875413161),(1348,131407142961303),(1349,188022595969094),(1350,1540287703517159497),(1351,1387139475112828948),(1352,1144027566728003710),(1353,8523418197381021769911),(1354,8781690634858913095846),(1355,5111746642254896061064919874175123),(1356,9335011874682841751698),(1357,7158178974346079551542),(1358,8523301092793580413097),(1359,824256600089108630),(1360,927844339253755958),(1361,17114833077),(1362,1071983719337238694),(1363,1022418282630906004),(1364,842270998262964375),(1365,140204712878293),(1366,1144050659156230239),(1367,15503605923),(1368,1035945570563047519),(1369,1144052858179518559),(1371,139104932520105),(1372,963886880972759098),(1373,136351656640571),(1374,14020363257917316472940),(1375,15238064573652946378846),(1376,563016481123008565),(1377,139653412798537),(1378,139653413404798),(1380,1053941277240696884),(1381,963883583378350277),(1383,837768498012176421),(1384,1053953926456688786),(1385,8634076146023091626146),(1386,1144016572014461054),(1387,1720492717882990702),(1388,1017932277471527099),(1389,75263712913305982071062686),(1390,1135006073419169829),(1391,128655343738986),(1392,138550948388988),(1393,14020579440595034406970),(1395,122608030015637),(1396,120410080755861),(1397,71032361864182091096711346),(1398,9150409318259739656358),(1399,960756323050346804231322861572),(1400,1148546562739888325),(1401,138553901154425),(1402,9408902456311715061933),(1403,1035941175671111801),(1404,1062978719843958959),(1405,106663500767381),(1406,9408897943914652590243),(1407,1144027567533441182),(1408,1144013269855313977),(1409,963872583362273338),(1410,117660227461215),(1411,126456320483430),(1412,138552693702714),(1413,139653412601915),(1414,106663500800151),(1415,14094366441083222614110),(1416,109963646066760),(1417,138553900974165),(1418,138552828133462),(1419,116560447398013),(1420,1053962722549907605),(1421,7158165463548002844821),(1422,103371644043164846922571798),(1423,126456320819258),(1424,136355146694762),(1425,127008828022930),(1426,129205166956698),(1427,126456052047974),(1428,128655075303530),(1429,38387342839918694645801010),(1430,8781442908838841098403),(1431,17114652894),(1432,17114800303),(1433,129758144454851),(1434,206723622551673),(1435,139654621216888),(1436,954862088324022309),(1438,138554169589859),(1439,14094366414690983927902),(1440,116560447381558),(1441,138551888248956),(1442,15168135349),(1443,15168102581),(1444,1116991672023973949),(1445,25234423929),(1447,562184688034387743701779382292780796854300),(1448,1117010369627881668),(1449,15436677241),(1450,1071986467646333099),(1452,116560715833428),(1453,117111143178387),(1454,11275280441),(1456,1058466322647048373),(1457,2576175533388375817046445634142212),(1458,25502392365),(1459,927837192025522216),(1460,1062966623806767305),(1461,1058466323251175625),(1462,8633995072433504403602),(1464,1053962723623387284),(1465,140754468692181),(1466,1860040527677186101),(1467,846779545692692634),(1469,1053962722549858453),(1470,986405429940093114),(1471,138550545391668),(1474,14020660531782445645949),(1477,138550679953532),(1478,846777347407716521),(1479,136351925583992),(1481,10331131546665012903958),(1483,9371999949412451016790),(1484,12080062519),(1485,117659019165769),(1486,815249400968618132),(1487,58639691468378040452792471),(1488,139654889685116),(1489,109963645870138),(1490,16980582581),(1491,139653413290086),(1492,103371791617164167521058838),(1493,139651399876734),(1494,139654889898170),(1495,139654889652348),(1499,109963646402618),(1500,12214296600),(1501,128658296479850),(1503,139654889898110),(1504,1720444883825385559),(1506,139653412798585),(1507,175925887434769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2454614,get4 s2454614 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2454614 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d2c4d986450d59 0x24d4267817b171e 0x271428581d303f2 0x2aac43c85490d96) (w 0x2a405581fd02da 0x1d5c07c80630402 0x444d380a7063a 0x2ae23c847b02e6)) (q (w 0x18c10081df1389 0x1d5c51a86cb01f2 0x152443c80ab063a 0x11e423d8011014e) (w 0x1bec053c9a702e6 0x15f42688a5c8157 0x77e211876a82e7 0x2ae0538af10155))) (q (q (w 0x231a0fec0a70b41 0x24fc00e801f11ae 0x5b40808aa10d32 0xc2c0a784a4803f) (w 0x1afc10b8b4704ba 0x15042a48547003e 0x28dc057802d03fa 0x10ec0b68aab0802)) (q (w 0x2ac4d380a7087a 0x1d6200fc0a715e2 0x247c34c40a781d2 0xd9435983d30cf6) (w 0xe401f826d0afa 0x2bf42a788731542 0x269c00f86550e0e 0x11ec23c845b02da)))) (q (q (q (w 0x2ae05f84008073 0x2794599806300f2 0x1d2a0fec5630402 0x6dc4818b2d0542) (w 0x2ba405f838700f2 0x11e40b6853b0802 0x7fe00f803908f6 0x13621b2c0f90915)) (q (w 0x7cc2858261157a 0x46421c850915f2 0x236c46a85f5015e 0x5cc35686b3117e) (w 0x7fa08cc28f05a2 0x7c4d38b6b03fa 0xa845c7417388f6 0x78424d816702f2))) (q (q (w 0x18c4f281af15ea 0x5b40fe81730b96 0x269c00f8b6b0a76 0x2aac01c82d108f6) (w 0xbb4456892282cf 0x11ec23c8167127a 0x7a01cc03902da 0x2bda01cc03910ca)) (q (w 0x195438381679296 0x11e40b6801f0a76 0x2441b2417388f6 0x8044f2806300f2) (w 0x23f20d7cb6b0ac6 0x15dc24d80a3099e 0x271457a807907fa 0x14ec2e5806313ca))))) (q (q (q (q (w 0xe418c817316d6 0x5b44d3801f08f6 0x128c50e811883c3 0x7841b285af00f2) (w 0x6bc23a816d0a76 0x244555817305a2 0x269c00f80390632 0x133c55d411988f6)) (q (w 0x1e41fe85770146 0x18c4f289c515ea 0x5b45b5853b0b96 0x1d2a0f0c9a70632) (w 0x1a9c2d781b7165a 0x4643fc81e106ca 0x14ec0b681af0122 0xc6423d8479003e))) (q (q (w 0x5cc16889a70072 0x24600f877f1556 0x24f4008801300ad 0x5b423d8479003e) (w 0x2444d380390632 0x2ba420a834a8073 0x269c2008b5b09b6 0x15e242870708ea)) (q (w 0x172c03182011389 0x13dc0a688888123 0xd8404880f9087e 0x30438e879107fa) (w 0x121402b831900f2 0x5b400f8b6b0a76 0x24f201cc039134e 0x7c29d803902ce)))) (q (q (q (w 0xe623d847902da 0x7c02bc53b0b41 0x126c2df401f8072 0x2460e981c08073) (w 0x205c13b850d1581 0x3e640a88130f92 0x21b407c844f1685 0x46626e87ec81f3)) (q (w 0x11d423c855501f1 0x2a5c14f40f9803e 0x64081822710da 0x59e2a48228829b) (w 0xd740bc80910ad1 0x59c0ce819b051e 0x1524101817b09fa 0x273c3fc409185e2))) (q (q (w 0x18e44e687e682cf 0x2c8424983df05b2 0x27a4426816713ae 0x6141118aec82cf) (w 0x10540a6809102ce 0x11d400f80f905e2 0x2a0440b409188f2 0x2a0207cc8151026)) (q (w 0x11d44f6414d8556 0xe7451a416788f2 0x7b416183db0ad2 0x152408185c711a6) (w 0x9b453487dc82db 0x205c15580f904be 0x1fa20b9c8150fde 0x1acc5c2857d04da)))))) (q (q (q (q (q (w 0x28cc3318611117e 0x208c136814c8337 0x66c40f87f10fbe 0x53627e832314ea) (w 0x2c520cdc44f1365 0x6be35586171466 0x5362a4814d0335 0x5340cdc44f107d)) (q (w 0x105410e816d02e6 0x244551816705e2 0x24600f847508b6 0x5364ce84d11625) (w 0x24600f886d0122 0x2440b3c19b1029 0x1e6a048c01f10da 0x1e820b6c57d0502))) (q (q (w 0x2420b9c4d1125e 0x169433b40919662 0x140c0f988ae8337 0xaac13f86910a16) (w 0x7c40b87ef0f66 0x126c36f85510e0e 0x61442341b78336 0x6bc2be826d098e)) (q (w 0x11d422d801f036e 0x66c24d86df0aa2 0x59c04883530646 0x6be00f80910336) (w 0x4c40a6819b0121 0x11d40488707035e 0x126c2a64091803e 0x6be019896a8263)))) (q (q (q (w 0x2d9a048cb310121 0x75a0dbc2ed1152 0x706048847908f6 0x2440e0873700a1) (w 0x24600f847908f6 0x10c20e0c14902d1 0x5320e9c41d067a 0x24443b414d803e)) (q (w 0x73e0e781be83af 0x532048c091165d 0x1b6a0a6c09103ae 0x9ac3d241e1893e) (w 0x75c0a6816683fb 0x52c0c3414d803e 0x75e308840e830f 0x1420ffc3070689))) (q (q (w 0x7e0a6801f0122 0x5400880130d45 0x1e5c0f287c48123 0x1c2c20381b6829b) (w 0x147c38b8566836f 0x16442ac85928403 0x280424e86a48453 0x20bc0f880c1168a)) (q (w 0x3944ee873284c3 0x18a135c0af04c2 0x9244ae80c303ba 0x7943d4426d8432) (w 0x9fe268883e83cb 0xa3e1f083df1035 0x1222150c5c313fd 0x4ac168c483003e))))) (q (q (q (q (w 0x16b415b891485e3 0x20b422188168697 0x2954473415782ae 0x89c54c435d87e2) (w 0xe2e26e884086cb 0x22e2207c0d10e65 0xb7c3ec44158b52 0x27ac1b2829e8863)) (q (w 0x1fac32e884286cb 0xae45c544398fae 0x177421c823308eb 0x217223cc0af0c62) (w 0x4d422a845300e6 0x1e5415e82e905ce 0x1bc43b287e90fb6 0x22fc23c820b0e5a))) (q (q (w 0x10e431a867b0c5e 0x11e605786310bba 0x11e423dc2e50f85 0x2bc31885dd0872) (w 0x3ac1a8848c88f3 0x1cc25580e48907 0x18242f485db01aa 0x4d402982e905ce)) (q (w 0x57c39687db0f2a 0x8cc11c820b0422 0x62c2028475178e 0x2bc23c843908f6) (w 0x1054212858504be 0x11542d986dc8873 0x1bc43b287950a2e 0x11ec15e82e510aa)))) (q (q (q (w 0x4d424144758316 0x2bc23a880b0f52 0x10942c2825f08f2 0x187433d88d5082a) (w 0x2ebc21c85dd0d82 0x17c18f4415882a 0x28c1fd80c50602 0x105422d8a4f111a)) (q (w 0x17e21283fd084a 0x1f82062c0af07f9 0x1e1c14f441588be 0xa3c4cf443994a2) (w 0x11e617287e088eb 0x11ee416850d1051 0x1fa2241c7471085 0x2b8c3fd448b9362))) (q (q (w 0x11d4147880c8957 0x133e14e87b888eb 0x11d226cc4e10f6d 0x1f7a23aca0f003e) (w 0x196c0ab44db85ca 0x23fc3dc44f791fe 0x121438e803e8a13 0x55a242c3530936)) (q (w 0x21840ab45098a12 0x14222a3c01f0b4e 0x4da284c547174a 0xe7c1e1890f03de) (w 0x100428441ef8ade 0x1845ce83c28a8f 0xc0453741ef83de 0x1584503801b0a93))))))) (q (q (q (q (q (q (w 0x90c11d854703de 0x7be28484290b06 0x100453783010079 0xf61258aa70436) (w 0x1b8c01e823f0af1 0xf628481ef0afe 0x127c35882e50d49 0x15fc371803d093a)) (q (w 0xf3201ec50903de 0x1b6c0f089190036 0xf4122823d03b6 0x10a421281ef0afe) (w 0xefc537403d8a12 0x24640a181d503ba 0x2db45324143879a 0x100406086a90dce))) (q (q (w 0x127c0b28061063e 0x15e20a1c1430936 0x29bc18084010482 0x2e940a1801b093a) (w 0x50e28484250852 0x1ac416f8b450fb1 0x155a0edc6e505ca 0x4d416c87fd04d6)) (q (w 0x239c3d4835d0e3e 0x50c1f881db0fd6 0x20ba01ec509007a 0x86c557414388f2) (w 0x7be24e854883b7 0x121436c8ad31631 0xfec0ed80c103de 0xf4223814307fa)))) (q (q (q (w 0xf65d28baf0a12 0x103c02080d11479 0x20b44048823026a 0x1063d387bf0fd2) (w 0x15ec22384d912e5 0x97c45c8041003e 0x24e42d389891456 0x14245d2803d003e)) (q (w 0x12741d786e6807b 0x10624082190af2 0x1ee20a1c2df0f2d 0x18b402388950082) (w 0xb94421844f1032 0xf4324828b1282 0x19243dc404181c6 0x10020f7c03d01c7))) (q (q (w 0xb94130882f0736 0x6460c885d9088e 0x7bc0c888ff02ad 0x192414589410082) (w 0x265c51a4041807a 0x8642bc86b116b6 0x111c31687e10862 0x1043f587e91682)) (q (w 0xf4324828b1282 0x55c47f80e28083 0x25044528041084a 0xbc201ec03d0516) (w 0x10f421f8417078e 0x64393404194be 0x249c4618183173e 0x10f2071c217050e))))) (q (q (q (q (w 0x25040ab88ff05aa 0x64601e8287042e 0x105c23b86f304b1 0xb54020819101c6) (w 0x55c47f82171176 0x10601e82871282 0x230a071ca870079 0x1b8c45d842501c2)) (q (w 0xf4143804101c6 0x6464cc884281c3 0x1b8c0708b23168d 0xf4143804101c6) (w 0x1efc4808808807b 0x174456f88850f4e 0x2b5c36786cd0be6 0x38609a87948083))) (q (q (w 0x38e1038061026d 0x11743f5801f0fc1 0x7c3c641ef88c6 0x4ac0fb42078ef2) (w 0x38c0ec423b8832 0xa842be40e38742 0x8fe4c48bae847b 0x1ada120c1f11741)) (q (w 0x4c00a80110886 0x19f2122c0510ef6 0x101c01f82450192 0x4c00a80110e16) (w 0xb7c54d866c807f 0x93c00a80130022 0x326548870b080e 0x12641f3845d12e1)))) (q (q (q (w 0x2443bd86210d42 0x7c39b802f1456 0xbb416880c90df2 0x7438584071126) (w 0x4c00a803f062a 0x1cdc498401d8022 0x7417288f6807f 0x1dea01fc03f1522)) (q (w 0xb94548801f0886 0x4c00a80110d6e 0x2a42048c01d11ee 0x23dc0488a2b05ca) (w 0x7601f86a1003a 0xfe510846912c1 0xaa048c5210b25 0x101c57f82e51322))) (q (q (w 0x5400980110e16 0xbf41bb402b8b2a 0xf9c234810b0812 0x4c00887128193) (w 0xac548801f002a 0xaa40c68a60848b 0x26340db825d005e 0x4c20380110cda)) (q (w 0x62c49f870b002a 0xac5488987003a 0x4412287728023 0x4600e893f125a) (w 0x2ce2009c3a307f5 0x8ac15482310dae 0x5623a85e10c2a 0xfda00ec1eb0b31)))))) (q (q (q (q (q (w 0xae2d888f305f2 0x11fc19e84fd0021 0x126c370402f88fa 0x6de24d8a40831b) (w 0x9162a285430021 0x672125c17d036d 0x1374405425987ba 0x3d607a843e84c3)) (q (w 0x2a14355857314f9 0x209413880d10afa 0x1fac42088ed0f52 0xc8c0db816b0496) (w 0x98429c849b098a 0xe241a9426b9082 0xa8627a84c484e3 0x1dc03d80790021))) (q (q (w 0x1e60e9842080ef 0xa8203dc45f1015 0x74e24d839d0712 0x5920fbca5903ed) (w 0x8ec20d416583ba 0xc641b141dd883e 0x6ec5bb42a1866e 0x12bc435807685ab)) (q (w 0x2fe05f807685db 0x97218ac47f0021 0x14fc0084125824a 0x26405e43638a7a) (w 0xbd204cc0e901d6 0x20f40fd893b0e1e 0x4d4561824b120e 0x210c40580470572)))) (q (q (q (w 0x9d455b8a4b0512 0x6c24f83cc817b 0x1574023890683f7 0x132c19b89fd0512) (w 0xe2c0be849d098e 0x127426583371016 0x10f4417437782fa 0x75e0eb85fc8737)) (q (w 0x209454283e70735 0x91406e81270256 0x210426584c70646 0xe6e504825d0196) (w 0xd641ff84751509 0x24740b4819d06be 0x32c5318a510406 0x209405480a3093e))) (q (q (w 0x1334191884101b6 0xe6c53980d71512 0x2a1c4cd825f0512 0xddc504825d0496) (w 0xf2c24440a382fa 0x75c1f3882f087a 0xc8c05187fd041a 0x2a44128a89099a)) (q (w 0xe6c53980db01ae 0x97c144825d0196 0x282454387d71336 0x5f441e849306ee) (w 0x89c03b40a38496 0x75e49482d08153 0x86e10d821d00ed 0x274c231801f0fad))))) (q (q (q (q (w 0xd2c11c421d8f96 0x1eea113c029151e 0xf3c0ee434b8a1a 0x776213833d0702) (w 0x1eba1afc5a90b1d 0xe06270837785be 0x1f5a01dc0d70075 0x21d206bc7fd041a)) (q (w 0x83400a439b8d3a 0x1f640a687ee802b 0x1f2c2e087c2829b 0x2ee443b890b08b6) (w 0x187c308814d0d3e 0x15044bc85750bfa 0x11d42d4884d0b3a 0x25ea0a6c59512be))) (q (q (w 0xe8e2008561121e 0x1fcc3f6845d0ea5 0xebe3e287f10fea 0x146c0a68a2b0745) (w 0x16444ab82a70a4a 0x286449589fd06be 0x24ac4fe87b90b52 0xf14591414d8b52)) (q (w 0x2b605680768747 0x17740ae8969176d 0xf1e52c80e2878b 0x166a1d8c15d0761) (w 0x20f44c58541078e 0xf1e24789790926 0xa9c4b488690761 0x24ac5db815d0b22)))) (q (q (q (w 0x238a1d8ca190f8e 0x4dc1cd80e30a82 0xf1c1d887c11316 0x255c293851b0a16) (w 0x16442c0842904be 0x5342d4858306be 0xe6e16f87f281c7 0x1ae42228a671415)) (q (w 0xf1431886cf0992 0x1cc437a87af0f2e 0xb7c17487c50ed2 0x2c441cd8b9b15be) (w 0x2dcc212842901c6 0x286449581090a36 0xd7c2918591054e 0x16042c1825f029a))) (q (q (w 0x124c56f40e38b52 0x24ac1c08b108737 0x2eaa1c0c5a9029a 0x5341c0842b12be) (w 0xe0607185a90b02 0x20f43fe84930029 0x110c40840158fae 0x23044fa84d5104e)) (q (w 0x24ac28d8015003e 0xe0421380e304be 0x28642c1835f0b02 0x214200ac14d0b52) (w 0x74519820f0056 0x185c2f085cf0cbe 0x8e430a861d1142 0x224405b80cd019e)))))))) (q (q (q (q (q (q (q (w 0x1cc437a879708c6 0x2ae43f7884b0ed2 0xae2ca80e70f8a 0xe6c01582df0fe1) (w 0x38c1c08427002a 0x5342c1858104be 0x24ac50c8591054e 0x562d4835f0a36)) (q (w 0xae3f883e7075d 0x26aa071c37106dd 0x25242e0414d88be 0xc040fb435f891a) (w 0x127424f807683ef 0x7c0f88bac86df 0x7540b441f1802a 0x23b20eaca49120e))) (q (q (w 0x25ec0e341dd83ba 0x71e03f896d06de 0x4452c83c90875 0xe6e56583fa8703) (w 0xe06262838100fe 0xe8c5318b1907f5 0x127c2bb80ff12da 0x28d436540ff86de)) (q (w 0xe041b783fb132e 0x7c02f438183e2 0x17e2c28289114a 0x17c1c0808110fd) (w 0xd6412c438183e2 0x13f410183fb03f2 0xe040f888a502f6 0x3fe07f801083f3)))) (q (q (q (w 0x65c12cc3d906d1 0xffa1d1c33b099a 0x1ee21d7c0770e5e 0x296c16b89bb0c9e) (w 0x541d783550ad2 0x65419b8077003e 0x3fc26384c502ee 0x22941c081f90746)) (q (w 0x7e60f885850512 0x9141c0c12912dd 0x51a1d1c1f103f2 0x25b403b83fb06b2) (w 0x91426583a30af2 0x16042ad82a10aba 0xda20a3c1f103f2 0x156c0a381970986))) (q (q (w 0x51e0fc85810b0a 0xfea0cbc101038d 0x65c4b6844115a2 0x2543f5419782ee) (w 0x22842cc87a9104a 0x120c42a40958d76 0xe040cb41c78fae 0x65c1cd84ca832f)) (q (w 0x150c122814700be 0x7c42c28289114a 0x150c07f405f83f2 0x7c40fc805f0a8a) (w 0x3fe0f787de80bf 0x13a20a3c2e50fad 0xb9442181c706ba 0x65e00f8015028e))))) (q (q (q (q (w 0x1f0c07f809510a9 0x10940cb87e90916 0x5a204ac015003e 0x6840cf81fb040a) (w 0x1e5413a87c2832f 0x83c0a0419f9732 0x24542da815f0386 0xbd453385df08aa)) (q (w 0xba44a1832508a6 0x1b1c2ee86610b8a 0x4d442a82b90d82 0x3fc24985310a5e) (w 0x1e543e187db0fbe 0x1bc439687650fca 0x67c3f487eb0916 0x15ac172835c8283))) (q (q (w 0x22fc17281c68343 0x5400f81a10c46 0x10a40cf80950282 0x7c00a8425175e) (w 0x67c04a8141028e 0x10a42128015003e 0x17c0f8816b02fa 0x50614481d4812b)) (q (w 0x16f40b480610785 0xc6c1d241698332 0x67e26383cd0abe 0x7c0cf8577099d) (w 0x18ac21f419f8d7a 0x6740cf839d1266 0x243c055419f808e 0x243412240ab86de)))) (q (q (q (w 0x2ac26383cd0996 0x674102819f00c6 0x91426640ab808e 0x8140df80aa833f) (w 0x11c0ce820303f6 0x5040cb857f02d2 0x109400a809503f6 0x7c402f8429008e)) (q (w 0x4cc2464095807a 0x5a600f8ac48157 0xff43ab831d0ebd 0xe4c502419787f6) (w 0x2a611280a8833b 0x1da0d0c3df0b9d 0x2c220e1ca1f143a 0x1cac03b41d58b92))) (q (q (w 0x4d43d341ef8e3a 0x51e0a387c283e3 0x41a00bc017020d 0x25c03b40198032) (w 0x41e1118076812f 0x1da052c0a500ed 0x36c03b41038206 0x3f607e807681b7)) (q (w 0x1da078c0f100ed 0x30403b40f781ee 0x306110810680ef 0x152c3404107953a) (w 0x7a610f81e883f3 0x23120c6c5390319 0x152c01c41fb81fa 0x88617289988073)))))) (q (q (q (q (q (w 0x2e12111c0c115d5 0x161c0ea43598b0e 0xec07880ac83ab 0x127424f8afa81e3) (w 0xdbe26887f486bb 0x116c20c80830b31 0x5f4083825c8107 0xe6e48987968703)) (q (w 0x1fb401e84dd0ff1 0x25422387f2873b 0x1b04357839b0ff2 0x2edc1ce87c510aa) (w 0x1fec24d87f70a1a 0x1fcc22587ee8737 0xe7600a87fb00a2 0x1ff21d1c8f5163d))) (q (q (w 0x10a45d143a58e76 0xe943fa839d0746 0x28ac45c802a8747 0xe743ec85a70c92) (w 0x2c7c1d1801f0fe6 0xac5258ba28057 0xae3fa839d163e 0x223a1cec0cb0825)) (q (w 0x2c221d1c0db01ba 0xb421d2c3f1002a 0x12bc1c38a590ec6 0x7dc21d41c38386) (w 0x1020fbc76316fa 0x131405784290a56 0xc1c20083fb1092 0x3040fb836d0606)))) (q (q (q (w 0x10600a85790386 0x10a4341833907f5 0x2b3c42a839b0d82 0x126c04a87f70a1a) (w 0xac01e87c5091e 0x111c3f983a50fde 0x1ff402080150ff6 0x1fec22387f3003e)) (q (w 0xe943f7802b002a 0x6140db8b188083 0x260c49b8a2f0f1e 0xe943f78041084a) (w 0x111c3f9802b007a 0x1ff2015c0150ff6 0x111c3f9801f05ca 0xac3ec80150ff6))) (q (q (w 0x10604e8a388057 0x70e58681270031 0x70e0e18127002d 0x1e8a0fbc3d90ac9) (w 0x9f43d343038a1a 0x9f418143078f7e 0x2012183c3070696 0x143440943398a1a)) (q (w 0xe96286881e8737 0xb4a1d7c4710241 0xe8a1d8c50d0a32 0x36a1d1c3410686) (w 0x11ea1e1c2451372 0x161c1e2c01f088e 0xf3647a873a878f 0x161c1e382df0905))))) (q (q (q (q (w 0xf762868830878f 0x101e23b84730021 0x2442209c1071335 0x2a942d5841b85a2) (w 0x4412282030ace 0x104c144817d129e 0x127401d825c884f 0x41c0be88f1093e)) (q (w 0xee2c3850b084e 0xe041d880cb0169 0x23542cc82e708de 0x1aac35983971142) (w 0x2b24181825f0afa 0x104c144884f050a 0x14ac28584270236 0xec2a085870906))) (q (q (w 0xec53883a48077 0x161c0be8107084e 0x113c1cd403b8a16 0x3741e14107912e) (w 0x41e19e8863020e 0x280408181d70879 0xf1c015844708f6 0x213a08dc1070b0e)) (q (w 0xec1a5811b09be 0xd2a08dc3390b0e 0x7ec00841d789be 0x161c16f84aa8763) (w 0xf0e35688bf0b12 0x18621e2c3c50905 0xe94295803b060e 0x1504241884f020e)))) (q (q (q (w 0xc1e2c383370e46 0x123421483d30541 0xc0c22781350736 0x118c32c86d10cf6) (w 0x14ac2a08483060e 0x161c08d83370e46 0x41e19c8107074a 0x113c1b484290735)) (q (w 0xf6419d803b008a 0x213a083c1070672 0xce401d810703ae 0xa04181403b8b0e) (w 0x288421e847a820f 0xf2c48b80cb161a 0x150c2c3817d099a 0x46e24e849f0aee))) (q (q (w 0x15dc08d81cd0785 0x15f435586170102 0x46e2c3884f020e 0xcfc1e180c10399) (w 0x15f408d88f1098a 0x41c2a180810906 0xd2a08dc587109e 0x137442741d789c2)) (q (w 0x298a150c5870076 0x111c23d81011402 0x9141e3802b043e 0xa8615085870a8a) (w 0x213a181c4e30695 0xc0c01d430789c6 0xf0e0be84cc867f 0x159a19fc2a1067e))))))) (q (q (q (q (q (q (w 0x61420f81cd0afe 0x30406d89f1176e 0x26e426284cd078e 0x142c2c3833f109e) (w 0xf0c484803b069a 0x161c183433f8542 0x1bfc1d1825c860f 0xe8e19f83410182)) (q (w 0xc1c1e389650055 0x5f41a584c10076 0x3041d180dd04ba 0x2a2a183c33f0682) (w 0xc8c2be86ab0c2e 0x213c18183c3020e 0x161c00f847b12fe 0xc1c1d282a10076))) (q (q (w 0x46c144899a820f 0x15dc24e83bf068a 0xd3428588f10786 0xc1c1d282a10076) (w 0x75c01d4107820e 0xb941e2403b820e 0x161c01d848b0b0e 0x1344083c3dd0077)) (q (w 0x75e23e83148237 0x41a150c4d50695 0x33c206430389a6 0x11ea183c3e708d6) (w 0xec1f880510896 0xee2c3811b109e 0xb942458a4b0541 0xce45158483020e)))) (q (q (q (w 0x213c01d839b0606 0x1f8a01dc5870236 0xf43f1410789aa 0x46e14687ad09aa) (w 0x299c2ed83711105 0x139402f868b0fc2 0x1d943f2857b0fc6 0xb9c174818b0e5a)) (q (w 0x116c47c841480bf 0x17c5e089ab0fbe 0x1aec450834d0fca 0xec14587c310aa) (w 0x46c51584290fd6 0x25422387e080bf 0xa863ed84d30fc6 0xa8202fc11b00be))) (q (q (w 0x1f6a08dc05f11a2 0x46c3d684e111a2 0x127406d405f80be 0x1e4c13787c28237) (w 0x2ccc081426384c6 0x194c1bf851d087e 0x156c266426f96c2 0x225c19e836904a6)) (q (w 0x2ec001809a84a7 0xa8631584388137 0xba42ed8a6708d9 0x134413588368607) (w 0x4218ac57b128a 0x14e445a84070362 0x6c604a849b0262 0xbb40818959087d))))) (q (q (q (q (w 0x87c3958965143a 0x127424f80768673 0xd06017895a867f 0x127c24e807703c1) (w 0x1dc12441e18aee 0x20403e841a868b 0x33c06688528697 0xca41a9883686d3)) (q (w 0xf452943298646 0xe8e05485788737 0xcdc24d839b15aa 0xffa1d2cbab06a6) (w 0x12cc11c830f015e 0x1b0434185dd077f 0x20f424181c70926 0x2eac0ae8429074a))) (q (q (w 0x210c15c87c104e6 0x2efc1cd87d7002a 0x71e3e089df002a 0x45c07a83870159) (w 0x58e023816281eb 0xe6e18c807107fd 0xe960e284ad1235 0xb7c1e2c447040d)) (q (w 0x71c05e8a0c878f 0x101e16f87a907bb 0x101a209c01f00a2 0x7943f54407803e) (w 0x206400f81c70146 0xac400f8413080e 0x79615682df11b6 0x22fc0e2825b0075)))) (q (q (q (w 0xe9441541e583ca 0x79446d88bf088e 0x1c44429425b803e 0x47c07742ad8e9a) (w 0x112c22b80b301df 0x179c303809b035a 0x29342dd85d70bf6 0xf1c309820d057a)) (q (w 0x4340e283970046 0xac411b88bf0562 0x71401d84e711b6 0x2bba04dc20d117e) (w 0x9ec058874d092e 0x7941e386390136 0x7141cb802312d2 0xac411b88bf021a))) (q (q (w 0x16ea04dc8db041a 0xe5c1e385e7057a 0x2ea058c8bf038a 0x274058811f84ea) (w 0x8c4b4809b07e6 0x8341588237021a 0x284077402391b6 0x184c106893b035a)) (q (w 0x175c30385bb0bf6 0xac41cb83c7004a 0x8c45f81c50392 0xabc13d87a88137) (w 0xb7c0f2884111b6 0x4ec14c409d84b6 0x17ec31c809b0006 0x7241cb85bb0952)))))) (q (q (q (q (q (w 0xac41068447038a 0x941e38613117e 0x2efa011c09d0046 0x5a4417409b802a) (w 0x210c04d8429088e 0x28601e809d802a 0xca422d816b0c4d 0x25450082ed036e)) (q (w 0x1fac16c82210ffa 0x1f5c00a80bd1086 0x1ea4405809d0142 0x26c1f8842911ce) (w 0x25641d1409b838e 0x18ac176843f070e 0x71c04d88a51436 0x58a04ec09b07fa))) (q (q (w 0x30c031828b11a2 0xdfc3d483dd0fae 0xff404e87fd0d96 0x540c881c70136) (w 0x28600a8190813b 0x2841fd8b7b07f9 0x26c452809b013a 0x26e00a8bbf038e)) (q (w 0x27604d83151081 0x286405809b0715 0x2742058c49b0e05 0x26dc41140bd8136) (w 0x7b409b40ef905a 0x4de28185670402 0x1d620b1c0151449 0x22c043818f04f2)))) (q (q (q (w 0x9cc5e3408b82ba 0x22c15c86030c66 0x58c3c481b702d6 0x22e512803d0ec2) (w 0xae4139871b178d 0x543c4803d0ec2 0xb4c00a87890a1a 0x19403380690092)) (q (w 0x2894045804b009a 0x58e18c83fa8117 0x13404584d50ded 0x19c02580690092) (w 0x110c3b8408b80ca 0x5ae0b180c082d3 0x81a0c7c2810eb1 0x29a0c8c45d08c6))) (q (q (w 0x63c30d40a78196 0x18a0e2c191035b 0x29c21041c781ee 0x6b4359845b11aa) (w 0x7143ba833d0afa 0x1db40c780870112 0x21e268877d09ba 0x1dd40c883e706bd)) (q (w 0xa240b487651172 0x1e242d185830eb2 0x2343c68207078a 0x1d7404387850112) (w 0x543c240898116 0xb94044408d810e 0xb7c3ff8768814f 0x1d7405387650112))))) (q (q (q (q (w 0x22604387850116 0x1e22053c4d30ed9 0x29a046c08d088e 0x1d7417287651496) (w 0x12402686f70116 0x194033804b00d2 0x2343bc8051040e 0x12604387850112)) (q (w 0x124010803110b9 0x842e680428097 0xf43e640218092 0x13600a882a8087) (w 0x3f4079837d00c5 0x1042028c1bb0366 0x1d542318033006e 0x9bc0154065803e))) (q (q (w 0xdc31382eb0e52 0x19e00f8755006a 0x1cb416f83390055 0x12ec3a4872100ce) (w 0x118c03286670d12 0x7c3aa8035006e 0x196268874c806b 0x111c3a84035806a)) (q (w 0x19401a8741002a 0x1d442278738806b 0xa24172872c80cf 0x135439a87250d92) (w 0x1d5401a873d09a6 0x15f2034c0650b4e 0xc40198135134a 0x2264c581d6810f)))) (q (q (q (w 0x1cf426988b70e69 0xd60328069006a 0x127424f80db0519 0xcf436481dd083e) (w 0xf40c584e10e6a 0x1c92032c0350e8a 0x111c3a080650362 0x1963a880350e8a)) (q (w 0x54032842500cd 0x1a5c49d853680cb 0x1ca415e885b0572 0x114c32c803d08aa) (w 0x198c33088bf0d9e 0x1b5401b84630822 0x1d44036806b0066 0x1cf401a8745002a))) (q (q (w 0x3a201ac04900ca 0x102c33585f7026a 0x97c1f3845d0e42 0x1d5400f89390e82) (w 0xc40198037006a 0x21a018c0650e7a 0x1c84018874d0502 0xce049805a8063)) (q (w 0xd624e849f01b1 0xafa01bc4dd1011 0x245202dc0490062 0x12442d40658092) (w 0x1a602485d280cf 0x16ea035c0490bad 0x124037406d8092 0x1242ea406f8062))))))))) (q (q (q (q (q (q (q (q (w 0xc42ed40878062 0x1242ef408b8092 0x124428408d8062 0xc42da40a78062) (w 0x3a601885b081b3 0x22079c0310b71 0x1244fc40098062 0x63e01889f682d3)) (q (w 0x1620c8c0490eb5 0x17e202cc0310092 0x12408541ad8062 0xc4334410b8062) (w 0x12453341b18092 0xc45b141c58062 0xc402741dd8092 0x79602483b4809f))) (q (q (w 0x6ba0f6c0311241 0x12442c41af8092 0xc406442018062 0xc40ad40c98092) (w 0xc4113415b8092 0xc407142078092 0x12418140e38092 0x1241b442278062)) (q (w 0x12415640318062 0x6b422480688093 0x7c415426f886e 0x9e64108aad08ba) (w 0x1e1a0a9c1bb02a5 0x1004332837b13d6 0x6c03e81bf0ec6 0x2c9407a80628377)))) (q (q (q (w 0x40414f8a5106fe 0x9ee49d883e81eb 0x7ec14cc1510af1 0xab60548101054a) (w 0x2a409580f50ec5 0x3d6080843d055a 0x10040dd805d00e1 0xab653f80f48377)) (q (w 0x3d403f89750375 0x6ee3758763055a 0xab40dd821914c5 0x1f408080f50036) (w 0x1c24296870c8037 0x87c53140f58e32 0x1f344f987f28377 0xabe1bb87c0855b))) (q (q (w 0xc32158c52516d1 0x292c02342bf893a 0x30412e40478282 0xb4e321808c8283) (w 0x38e0d481a701c5 0x256c44b85430475 0x17fc0b841a791da 0x1f41684171811a)) (q (w 0x134441341a98102 0x29b40d880a68477 0x291c192801d05d2 0x177433088a10cf6) (w 0x114c36086bb0d8a 0x6c615c813508aa 0xbb62bd89730b09 0xb943f0828909a6))))) (q (q (q (q (w 0x11a181c5a70136 0x88441640479136 0x11c3f080150b4e 0x8861158303104e) (w 0xa2c17689770086 0x26a021c2210f9a 0x11c3f082e51182 0x20044bb8043069e)) (q (w 0x1340ab804310fa 0x8863b380438af6 0x15ec02683f102ad 0x88601e82208517) (w 0x87c26a8867104d 0xefa176c0430f6e 0x138434185dd12e6 0x11ec249893b0d82))) (q (q (w 0xae423c82ed1052 0x8843e6815d04e6 0xa2c40780430f6e 0x26c2bd804d105a) (w 0xac11080e68517 0x55a110c0430516 0x2004515857b009a 0x10c11087b709c2)) (q (w 0x1363db89e70087 0x1d615d80750d21 0x23212cc33b04b1 0xb7c015428b8bd6) (w 0xbb608981c28577 0xc0e404897f0641 0xc0c00f887d02ad 0x7cc0c343038b4e)))) (q (q (q (w 0x9061818240830f 0x2782186c303175d 0xc861d683158116 0xc32192c48d0726) (w 0xc92023c03d008e 0x228433c82e9003a 0x12a192c5ef0be6 0x81c07782b70656)) (q (w 0x198400d8239151e 0x61433c80110bba 0x74190825d091a 0x12e10f88230e2a) (w 0xadc17383ab009d 0x8d411c8a8f0ae6 0x1b442ee86610cf6 0x1fec38a804b0d9e))) (q (q (w 0x33406580eb05be 0x208c19280e5019e 0xbdc1a983b08097 0x9740188323030a) (w 0x15cc2e78409120a 0x228411a8029003a 0x19e433a85dd0cc2 0x394065804b0726)) (q (w 0xb7c3fd821f0e2a 0xc62708823064a 0xc2025c1c500c9 0x1f5456e8ab3018a) (w 0x7c412f828704a6 0x964468887d047e 0x11427088090852 0xc0c42180470f7e)))))) (q (q (q (q (q (w 0x23d43b740318f4e 0x1dda022c031106a 0xc441a80450852 0x5d40a94031861a) (w 0xba400e80a6808b 0x31607e829e808f 0xc6018824102ad 0x45409c40cf802a)) (q (w 0x45617287da81df 0x75a023c533008d 0xf240ff41538aa6 0x7fe06c864c82eb) (w 0x8ac14a83cd01cd 0x2a415042358136 0x161c1fe83fb0632 0x8d611a802b0456))) (q (q (w 0xfec110862b0c95 0x2534115844707fa 0x253411a844f0136 0x88604d844f11ea) (w 0x20d211ac4dd11f5 0x1bc307423f888e 0x94e10b88668483 0x9662278a2b0fb9)) (q (w 0x1f7422780150fd1 0x1fa412c822085ef 0x18b421487c3002a 0x5ba110c2f709fe) (w 0x126c1a983a30602 0x1ee400d80950262 0x1f742238043003e 0x88400a87e9089e)))) (q (q (q (w 0x24e40d887ea812b 0x1e54378828d10aa 0x1eb413187c30fd2 0x5d42828015012a) (w 0x234407f87df0fb6 0x61c01e828d117a 0x17c24d81b706a6 0x9143f4844f0fba)) (q (w 0x24e202fc095002a 0x1fa2098c095051a 0x6c3f08015088e 0x1f7409880e70056) (w 0x543f4803d089e 0x1eb4083805f012a 0x2fc031403d812a 0x17e1fd83fd063a))) (q (q (w 0x25622d86fb1395 0x39e41b801f104d 0x20aa083c2810f3d 0x209a098c04309a2) (w 0x137c26887b70496 0x5be3f080431056 0x8c449d820b1052 0x6c601d8854830f)) (q (w 0x20b4465825b0d59 0x886021882b0b4a 0x10c41585410475 0x2a8c3e682210b3a) (w 0x20b416f882f0fe6 0x20ac46586ad0046 0x88614a87f30086 0x96602188cb1055))))) (q (q (q (q (w 0x100a131c2ed0539 0x41c415428d861e 0xe0c0e341078086 0x6cc028801106f2) (w 0xfac31c40518372 0xa7417682a48367 0xec2e441c7843e 0xbde03b829285db)) (q (w 0x5c202fc16300bd 0x84405c416389aa 0xe54188806501b2 0x11ea0b8ca8f07ee) (w 0xc0641685c910ce 0xc02181c5a51181 0x96c3e68217117e 0x20ac083857d0d5a))) (q (q (w 0x96e181882d0086 0x61a026ca870099 0x9740be87b702ba 0x15f435688db117e) (w 0x96c3f9821f020e 0x1343e6882d0572 0x61e021882b0606 0x56c23d824b0f6d)) (q (w 0xfac1f488550462 0x61c065840d0ae6 0x22fc382845508a6 0x1aac30b86ad11b6) (w 0x20b415c81070afa 0x20ac181804d0f9a 0x116c0a9881b0086 0x44c00b404d965e)))) (q (q (q (w 0x20a40e28598802f 0x56e1a1819e82a7 0x1dea0c3c3fb02ad 0xa7c14e80fd0372) (w 0x166212dc9a90152 0x1aac45f88a100b6 0x1194053405b8d5a 0x11ec348405b80b6)) (q (w 0x161c021882b04ee 0x362180c4e70572 0x1af412d40d98422 0x7e426283370712) (w 0x4c4413849b11c2 0x22fc42a850b0a76 0x8ac40082590d5a 0x20a42c382210fe6))) (q (q (w 0xc9c29a83ba8263 0x116c0eb83d51036 0x19c02b80a70d36 0xb8c0e482e100d6) (w 0x343f0836d04ca 0x1c14413804d03f2 0x20a411087f3105e 0x1ab446d850b0d5e)) (q (w 0x10c41582770afa 0x20ac26b8130809b 0x1154229804d0086 0xae418081310d22) (w 0x10c4158277105e 0x8844c387f2809b 0x4c60ff837480af 0x1344168057105d))))))) (q (q (q (q (q (q (w 0x15e1ca8316809b 0x20bc0268aa30f99 0x842f280988393 0x1d422a845300d2) (w 0x1acc35a88d50b8a 0x1c143cf81350afa 0x41c1f880431056 0x20ac02684dd0316)) (q (w 0x27540e4882d0086 0x7240ab80431056 0x772026c2df0043 0x49c42b409988a6) (w 0x41e1248257018e 0x49e06381df10ad 0x49c210833f068d 0x1fc4e080dd12ca))) (q (q (w 0xb1410c80c710ae 0x86408382850066 0xab4162802108f2 0x1343f988cd0456) (w 0x31c19f896480ff 0x26bc0f981890066 0x864083825d050a 0xab4162802108f2)) (q (w 0x1343f988cd0456 0x1fcc466807f005a 0xe4c0324033809a 0x1d4045809908aa) (w 0x1ad433d85c511be 0xcc416857d0d66 0x1c1445082e905ce 0x10c41582810042)))) (q (q (q (w 0xa04459879f026a 0xce021882b0f3e 0x7ec06d8a7904b9 0x2594433849f093a) (w 0xad44a14075843e 0x1fe3c5816901aa 0xadc05a894301a9 0x116c1c984588133)) (q (w 0x1343f9858700ea 0x264045866f08f2 0x4d446f808d0bd6 0xb9420282e70cf6) (w 0x8435588a105d2 0x1ab446d86b311aa 0x1fc01987cd04b2 0x237c053808d0bd6))) (q (q (w 0x1ab446d8705026a 0xba4359867b11aa 0x1f3412c86ab1142 0x8417282e70066) (w 0x116204cc79f080a 0xe02055c3d70156 0x137c1b287b7161a 0x137440080ab071a)) (q (w 0x54c29786510cde 0x219c24f849d1052 0x19ec2c3880f12ca 0x11e410f82e90d66) (w 0x272c2cc804d0fe6 0x1aac45085950132 0x20ac01987cd04b2 0x34a026c0210086))))) (q (q (q (q (w 0x5c42f580b3016e 0x684526808b011a 0x1c14026823d051e 0x1ab446d88a704ee) (w 0x1f3412c86ab05d2 0xb9c021882b0066 0x2644e5881b05ca 0x20ac11d80210b2a)) (q (w 0x8440d940438086 0x128c042404d8322 0xba4173805a810b 0x1154229851500ce) (w 0xae413b857d0d22 0x10c180882c80b7 0x5ba019c0330f9a 0xcc414802105ca))) (q (q (w 0xce03384bc8043 0x19408682b70465 0x9dc53b40438726 0x36c17787f08133) (w 0xf9c0d6825d011a 0x18e42bb849f093a 0x14ac249852f098e 0x117c00e859915be)) (q (w 0x1ab4125817d0146 0x2c1a059c6ab1142 0x11e22f8599008e 0x8cc09a81330175) (w 0x11c3fe82a900a6 0x183407480f30bce 0xf840d683ed07de 0x1aac45086ad11b6)))) (q (q (q (w 0x2e9a023c6b50b8a 0x1aac02385e10922 0x11c05987b8808f 0x57c0ac815d055e) (w 0x2102012c57d004a 0xac3fc40478136 0x2ce09a879a8057 0x219a05dcb1d1021)) (q (w 0x111c01040d3843e 0x49e161826c820f 0x36a0a9c3d10021 0x5be10f872b1436) (w 0xb20b8c107019d 0x298c081830915b6 0x15e400d805504ae 0xa240b8821f09ee))) (q (q (w 0x646471801b8f02 0x40c10f8a6914c5 0x15e40c8849f093a 0x13dc4688171043e) (w 0x87c0818a508323 0x5c40cb805d0736 0x64414384f70852 0x68412883fc8343)) (q (w 0xa1c214819700ba 0x65e0b8819109ee 0x53c081849d11c5 0x260c00d802d04ba) (w 0x65c0c882870542 0x5410f84f70af2 0xa1c1508b7102e2 0x13dc10f80150322)))))) (q (q (q (q (q (w 0x6e0b8833902e2 0x6e400681d312f9 0xb9401e41718936 0x7c083401b8036) (w 0x15ec00d8047007b 0x73a00ac0150062 0xf4067401b828a 0x13bc07184ec8063)) (q (w 0x38e222826e819f 0x5604d80150575 0x5204dc01f0041 0x15f402340158062) (w 0x41e10f83668063 0x6142438a7b0839 0x40c07e801104ba 0x259410f8107015a))) (q (q (w 0x51613b889e81fb 0x5413f41918afa 0x7c40ce4197906a 0x5e60dc8178833b) (w 0x14020d0c01513f5 0x312028c50300a2 0x5c15240c58152 0x6ce5548017853a)) (q (w 0x298c0df805d0385 0xf040e685688387 0x12fc0fd85a11296 0x15e40a78189093a) (w 0x55a0a7c21f04ba 0xb5c12182c31266 0x95c00f89bb053a 0x55e0a78a5b043e)))) (q (q (q (w 0x4a42d085590b3d 0x55c0a58017054a 0x87c12e801f029e 0x7c4e4883e802f) (w 0x8422381968297 0x87c12e817d003e 0x70c1314017802e 0xa640d9414f94c6)) (q (w 0x87c00f8017029e 0x7d40d485a0802f 0x53e00b801f038e 0x259420b8305030d) (w 0x6d42d0814f01b6 0x5c00f81c703ea 0x18dc0898018829f 0x7cc0c2829d054a))) (q (q (w 0x1f40a7825d02fe 0x5e10f801f002e 0x68a0a7c0150525 0x7f43f34157802a) (w 0x420bfc0151486 0x52a0b8c171116a 0xda0a5c0150336 0x66c01088e1088e)) (q (w 0x61e29d801f0296 0x22c4308884511b9 0x544df83e70812 0x97c34889b28313) (w 0x23bc1258257054e 0x4ac22d8189043e 0x61c4a585a10252 0x841a584c50646))))) (q (q (q (q (w 0x142c0cd853b003e 0x2bcc0a5412b8296 0x7c01084470336 0x2bca095c12b030f) (w 0x3dc1524189888e 0x15dc25184a109f2 0x4ae2e5812b01ef 0x20d207bc0f70b95)) (q (w 0x7c07b84d102e2 0x14ec437814b0336 0x126c0b840f78256 0x8422380f68257) (w 0x13443d040f7803e 0x6dc0de888682e3 0x147c07b818703a6 0x18413840f7803e))) (q (q (w 0x140c00f81b7037a 0x3dc0fc853b0936 0x5d60ba84c480c3 0x2a406281ef0d79) (w 0x131401c83370712 0x7e424d819b003e 0x184006853b010a 0x126c0fc817501ee)) (q (w 0x4aa006c0f70a76 0x7c030800d10de 0x624010400d8a76 0x340a5801f803e) (w 0x111c3ea400d8336 0xba400e808a8073 0x31600a816680c3 0x1e9207bc0151065)))) (q (q (q (w 0x543e9412b802a 0x59e00a88148297 0x10ba0bac0151041 0x544034187802a) (w 0x65e00a883e8313 0x1f9a0cdc0150b55 0x5441c41a3802a 0x6d600a87108367)) (q (w 0xa420dec0150f79 0x5421641c3802a 0x72600a8980838f 0x2d220e6c01516a1) (w 0x5459b41cf802a 0x75e00a884e83a7 0x9aa07cc01501f1 0x5450141df802a))) (q (q (w 0x12600a804883df 0x9ea03cc01500f1 0x5413c41f3802a 0x7e600a82f683eb) (w 0x97200ac015144d 0x29ac17a41fd81b6 0x7fe09a8281091a 0x127c0c2849d03f9)) (q (w 0x2c0402341fd8aee 0x77e00681de8443 0x7da115c2670369 0x127454a41f78a86) (w 0x11611280448477 0x3c2013c0270401 0xdfc01040f18182 0x8961c380208403)))))))) (q (q (q (q (q (q (w 0x8211ec4730041 0x11dc0104243870a 0x96e1bd802084b3 0x82080c1010041) (w 0x40c01040fb81f6 0x98e21e80208207 0x82132c43b0041 0x10cc2404021887e)) (q (w 0x66219801884cf 0x142135c433090d 0x5f40ad4051810a 0x5ee0bd819e82b7) (w 0x2262d2808910ed 0xe20cfc3bd0295 0xe60cf809b0606 0x26a0cfc4d50379))) (q (q (w 0x142c42f426d8886 0xb7c023426f83ae 0x19213bc26f04e3 0x6d417481c50892) (w 0x9bc02385110a1e 0xba405342798366 0x9ee0da844900ce 0x11c0d985110a1e)) (q (w 0x47c11b427f84de 0xc107813b0462 0x52c2f386070356 0x23c036806b054e) (w 0x174427984490b26 0x166436786cd0bba 0x6d4285827f06e2 0x6cc288850f0926)))) (q (q (q (w 0xac137804708be 0xe13c81d704ee 0x9bc00182e7008d 0x127408181ba8007) (w 0x1ae4b2849f03fa 0x1ac08fc4d301ed 0x268a09dca450312 0xdb420084f30c56)) (q (w 0x6242e882b1063a 0x545e084d30d9a 0x6ee0d9849301ee 0x8de53181a904c5) (w 0x259424f849d0206 0x87c09d81750376 0x2b6209dc04703a6 0x4ec4f541bb893e))) (q (q (w 0xaa09dc593011e 0x9fe023827985be 0x21e44ba810504c5 0x9945738020820b) (w 0xc09d8278850f 0x59c13780470a16 0x36c03c400383ae 0x8f4008413b893a)) (q (w 0x63c1fb428984b2 0x1a3c01480650962 0x2e605b82750172 0x1b7c0c2814f04a9) (w 0x236c05c418f843e 0x1ac0e940b9914e 0xa3e13b802b04de 0xba4228804b0b31))))) (q (q (q (q (w 0x7d41ef85e30d9e 0x124c0da828f02ea 0x9bc02385110a1e 0xc22180030366) (w 0x117c1f089da8097 0xbf40b184ba851f 0x124c43d8391000e 0xcc20b1c0a70c76)) (q (w 0x4f400384bb09a6 0x181432181630356 0xb9417380a7011a 0x1a1c2f18693051e) (w 0x119c23184930c72 0x3dc00a89db08ca 0x6cc28880470366 0x9bc02582770006))) (q (q (w 0x4f6047814a800f 0x3940e5828b01a9 0x9d405b85f10d9a 0x4ac09e81350172) (w 0xf7c17282e705d2 0x12c07b800707ca 0x144428781b50a16 0xc0d9826f008e)) (q (w 0x1e0eb82770056 0x92412682850125 0xb144f988cd018e 0x11942db83f68097) (w 0x114405380270a5e 0x2dc107821102d2 0x6d4095804b0296 0xfc42b982090056)))) (q (q (q (w 0x6cc0e982e905ce 0x6c14e4027808e 0x67c07b401b80fa 0x75c288802680fb) (w 0x9dc00181b304de 0x27ac14e4003800e 0x27ac2c94007834a 0xe340038994804f)) (q (w 0x5d40fa8b2a800f 0x3040fc8b1a8173 0x39600e8226818f 0x1fea09ec10304c5) (w 0xb4a0b1c7e9002e 0x741d783330772 0x820b4c3e70992 0x80403141d781f6))) (q (q (w 0x254a0fcc50114ae 0x1284280426f893e 0x1bbc0814277844a 0xd12145c0fb04ee) (w 0xa3e2bb84a30942 0xa4610d8a2900ed 0x19c2149c24304c9 0xafa14cc45900da)) (q (w 0x55414f42ad8632 0x4860918120855f 0x24c47580910029 0x924123802d0222) (w 0xac16288d313e6 0x101410b803f05be 0x95426981c6805b 0x4ac13e821704be)))))) (q (q (q (q (q (w 0xb2c5c6403f82fe 0xfe01f81888223 0x164c091c0c30a45 0x6f413e812a848f) (w 0x100418e800a84ab 0x96c158427d8492 0x5d402a8077005a 0x9f40618063148a)) (q (w 0x2a8c0238111042e 0x95412f817f007e 0x27c45a3817e805b 0x5fc12f802d0196) (w 0xfe0c383fc805b 0x266a02ac28102e1 0x2d7402a8111842e 0xb612f817f005a))) (q (q (w 0x74a0b8c363128d 0x30c1fe42559546 0x9f60c385930a46 0xaa15ac2c504f1) (w 0xa1404982df0c4a 0x148c061824d0492 0x11c12a82170b26 0x2a8c02382b51546)) (q (w 0xad628d859284ab 0x27ba091c1230801 0x1ee40eb845f1146 0x265c18f89b9178a) (w 0x48c29185250ab2 0x95401685910b26 0x1374588412384fa 0x1344543880284fb)))) (q (q (q (w 0x2a8c09182550f62 0x117c4124123856a 0x4141fd42b788ba 0x148c2c94105850e) (w 0xafe5828b0e8577 0xb2e010887904c5 0x5840c984cd0c6d 0x86c12682490386)) (q (w 0xff4200831906ae 0x52426389628327 0x92414281651232 0x149c0c98217049a) (w 0x91c12a85930452 0x117c2cc41238246 0x48e15a81228293 0x15e2082c10507f9))) (q (q (w 0x3340644165867e 0x29c3f8863b1442 0x32617482e705be 0x3363cb82df0f51) (w 0x3241db89b70fe1 0x982064c14905be 0x48c162825504fa 0xafc26880e68327)) (q (w 0x76c2be86ab1142 0xa1c100825b00ee 0xb1412a802d0802 0x2c0c98a45063a) (w 0x14940ff40e78246 0x7fe0a4852b0b2e 0x17841b68297086d 0x124c1f382b1056e))))) (q (q (q (q (w 0x7fc3fe8825107a 0x12320ffc8a1148a 0xadc09a83ab062a 0x209416d82dd07ce) (w 0x7fc27380c90ffa 0x185c33d85c5019a 0x1acc35a86291142 0xb42be86ad0d56)) (q (w 0xe3416282a704aa 0x2c0c98a45069a 0x2e55180e70246 0x1002016c62b04c5) (w 0x18ac16540c98596 0xb5402e805e819b 0x94402f40918122 0x18ac0488117058e))) (q (q (w 0x28ec132409187fa 0x265c487850681cf 0xde409680108247 0xfe451f81e911d2) (w 0x164c16489eb0c56 0x10044cb80208327 0x44e08b811303ff 0x61c31582cb07f5)) (q (w 0x5de0bb84cc822f 0x45e01f800b022d 0x298a08ac4dd0229 0x16341cf825116aa) (w 0xa7c15289eb0592 0x18ac1fd8115043e 0x524295892b030e 0x15f435588a1022e)))) (q (q (q (w 0x98401f800b028a 0x9740c28a62822f 0x127410f835d014a 0x68c01f8965093e) (w 0x624023811f05ca 0x4041b140a5822e 0x80401081178516 0x6e41a481528437)) (q (w 0x265c1cf8399031a 0x1c451f83fb025a 0x1c60c380ef0c56 0x3be250837d0a01) (w 0x5242958071007d 0x15f435588a10436 0x34c4f1403f828a 0xadc54683e7106e))) (w 0x185c01f880b104a 0x99c0a2857d0d56 0x3f8436 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18790940677),(1,15704457325),(3,896345059900589929103631335501),(4,1842008533760098308),(5,16980287669),(6,2089195),(7,968375087236792479),(8,13825851550),(9,130306625151181),(10,1053968765165699183),(11,1148556459149582519),(12,878288799226093659),(13,8633923006042299736223),(14,210015244501039),(15,140204645859449),(16,13557252186),(17,229256563482677),(18,628929759472107184099063906341),(19,139104060276923),(20,1387139475112747028),(21,12483231802),(22,122057871499354),(23,77077802691065819533222057),(24,206725232705592),(25,24483625881584896529629188),(26,1040456322922045591),(27,138551887888505),(28,17114234932),(29,15704498285),(30,2089085),(31,345766101784445293474859916216182011822201),(32,10182981076688318988309),(33,64474697966348381246653119505979670532),(34,8670811988390464225443),(35,17046683768),(36,36270652577777240387076114),(37,9335007367234655264946),(38,69288098611140460453352136186829979652),(39,58487938554180660040417698920708382724),(40,8781713157805590405275),(41,96725281459813916304801824),(42,15436030009),(43,1459212463588810818),(44,3136257270044453732370),(45,4686036011203281985540),(47,972894630990676130),(48,1752110270291624014),(49,13691617436),(50,1747438439814627332),(51,1769956437951479812),(52,1783467236833591300),(53,8634116676220043583578),(54,1805985234970443780),(55,222656339492894),(57,1585336893124976672),(58,1040453574143205559),(59,959373385405841557),(60,1040453574143410326),(61,1144024262890971208),(62,15436415096),(63,534975061757315993504883381023211524399108),(65,945856013819046017100032434303),(66,1071986469458370723),(67,220457316237342),(68,17114833111),(69,213860246470686),(70,217708537167902),(71,139104060137653),(72,76473229033234569780224180),(73,11476992165),(74,9371909876875852677215),(75,13020446739),(76,1387175209240772653),(77,2089050),(78,17047576702),(80,17047289982),(81,1144041311227420798),(82,76776124651990224471654587),(83,215509513912350),(84,13020651699),(85,58493090925011555757651898540992593992),(86,7158138430403755819156),(88,129208120172745),(89,14227767329),(90,1261037034668236822),(92,64682217362868169142345778),(93,103371644043211577844613142),(94,17047027838),(95,959373384130732181),(96,13020618931),(98,16913170552),(99,7859186774344568422549),(100,1053959421129031770),(102,1053950626780848218),(103,60149798141751235799932432834730622980),(105,129208119943351),(106,10256777044239291965458),(107,1144016572014116915),(108,14647012061241271402500),(109,968380584794800279),(111,12215083159),(112,12214255649),(113,856682920299884805994901094404),(114,14353287334229856469083),(115,999917878827876442),(116,1769950939722170372),(119,1071986469458518211),(120,7158160948402228273300),(121,1805979736741134340),(122,1144042963648503813),(123,15436021862),(124,9298212972016288890936),(125,102814874558554),(126,5152264417927317828039324667658388),(127,117659958763574),(128,102815008776282),(129,873801142919979098),(130,1053961074356207706),(131,1022419932032557206),(133,7017946483096951631759788829163538),(136,1040432681274745001),(137,959376684477554778),(138,109963377631353),(139,1062978717226328154),(140,109963646017594),(141,8523418197379008184471),(143,15436021833),(144,188022327492639),(145,8707921660866949849258),(146,824256599485063327),(147,8744716069821694279861),(149,983064),(151,130857655820451),(152,222852783929093840212819329028),(155,9445804952208749117608),(156,1319068),(157,69823841904471627980529826),(158,999905782454829146),(160,106664910176406),(161,12483289112),(162,12080586809),(163,139650192015412),(164,210015244632155),(165,12080578612),(166,1720444883825385563),(167,12416614568),(170,963870937517965467),(171,13422755943),(173,8523364149785433284766),(177,9408974513349151113270),(178,1040448624059105429),(179,14228062292),(180,7748727257968967633999792628629570),(181,972894630990766259),(182,206722414092372),(183,1058464122482909335),(184,1139539911898382494),(185,25234817145),(186,14362280022),(187,1071983718196125859),(188,8781708627814798188713),(189,1040440377319170206),(191,1491001),(192,8523323606392395554974),(195,14564376776),(196,13422755912),(199,8523413678386218172591),(200,25234407545),(201,2821365533219072801758052248940208725878374549),(203,16912449656),(205,17249059068),(206,106397869473080182319988808),(207,11275272295),(208,16912810108),(209,12214796342),(211,1040455773166674121),(212,14967029935),(214,1787979085415464964),(215,23576045938027306682605586),(216,208922913775669),(217,15704457322),(218,983045),(219,15772475558),(221,8523368657783845511331),(222,11275272232),(224,124806650757285),(225,12416630952),(226,1751970081485447198),(227,824250549083619368),(228,6936795526364721905828),(229,210015244574799),(230,117662039998660),(231,98964436090941),(233,17047142520),(234,1711484419116605548),(235,111063225049178),(236,1153052360450621608),(237,15503630499),(238,38388006886666652814245892),(239,129208119795838),(240,8523418196279563821224),(241,1342104578082299938),(242,762655692143438054223627100164),(243,846777347407683748),(244,1058448729051619482),(246,1751948089373245444),(247,15704457315),(248,16912449569),(249,1711506404919828540),(250,14362280031),(251,1153051262482768073),(252,71939794188743396600021082),(253,1053948977983275167),(254,1040456322922242223),(255,959376682128670810),(256,129206375243866),(259,6247170344760028166065747717668868),(266,38387342839918694645800982),(269,1062978718434549850),(270,117659824545844),(272,139650057355321),(273,8670942610373790417079),(274,129206240960602),(275,14353287334229856444462),(277,12214247429),(279,102761830983068566870712357),(282,9371999958214516875375),(283,70730056496190352134455386),(285,1071983719337189542),(286,122609976598618),(287,138553900974171),(288,167680758104094),(289,129206509461594),(290,16040911006),(293,129208119910569),(296,98966986522773),(297,129208119910581),(300,122609976205402),(301,112713566543962),(305,14899429466),(306,14899822682),(307,139652943757403),(308,842274297670394025),(309,1144036914724323419),(310,2089045),(311,130857387237539),(312,17046634555),(315,1071986469458436186),(316,12483289208),(317,38387822401212618734157868),(318,109963646066809),(319,17047175288),(321,15384854805890759827492),(324,122609976328282),(326,118761551200325),(327,8670992148869508694197),(328,64382458077957500022628501),(329,129207516127322),(332,37480021200330925229178884),(336,1135009922515615893),(342,1040448625468580035),(343,7896053243094253322406),(345,208915598368813),(346,16980467900),(349,16980082844),(350,208915598319661),(352,842274297536159913),(353,112162871140533),(357,128656082157658),(358,1540282755446251587),(360,122609909481630),(374,208922913775675),(376,122609909481623),(381,1459212463790161989),(383,14027415752),(385,17114833127),(387,1540281106178498585),(395,11953868503918762827842),(400,115457101611025164501631006),(407,572013783364026447),(409,7748727318113949533057877208006722),(410,963886880704323638),(415,1040456322788008085),(416,77077802691061421352493225),(425,15772475590),(428,1711496515489841277),(430,127008827957397),(434,9335011880180869718170),(437,10330996435371281530902),(439,126456320434234),(448,1040442027123482774),(455,3320792278522405650501),(457,193520355352608),(461,7969952817077162508444),(462,12618253041643951898694),(464,1153052360316616880),(471,1540300897388216351),(476,1540292101295194191),(481,1071983718196240553),(519,1540281106178695193),(538,139650460450868),(540,9298001285247925436565),(612,1720444884026613847),(615,1144017671660388522),(621,117659959025750),(629,11363460092572981239833),(637,71637525696215513090637978),(649,116561655308372),(657,16980484252),(738,3547457),(740,208915598770235),(741,15906726044),(743,1860056470931521615),(744,3416427),(750,3449141),(752,227055728476210),(753,231453774987314),(757,3252503),(761,3449113),(768,1720444883556876367),(770,3219755),(779,3383639),(780,572023680512221240),(786,103366643867818),(788,3416411),(789,12080865429),(796,229254751731762),(799,3252549),(800,3187015),(801,3252551),(803,1071983720075288751),(816,3449175),(825,13355938164705535516714),(829,3514721),(833,3449189),(834,4464382312605236363284),(840,563016481123041336),(842,3481963),(846,140752455327920),(855,3449209),(860,1441184869328953369),(891,569483248557709473859642834972),(925,12483739775),(929,116559507824724),(935,1017936125225369795),(961,1391659017658638358),(965,1261054628464893974),(984,13423149177),(988,17047175350),(1066,208915598770229),(1071,17114833132),(1075,15772475570),(1083,17114833118),(1088,563010433741979690),(1089,563010433742094389),(1099,1040449725718405270),(1102,1387210943570026501),(1104,3383679),(1107,3416405),(1109,27918278712),(1119,3416445),(1123,25233924151),(1124,186922815889413),(1125,25233924149),(1127,999917329072120009),(1129,103366643851418),(1130,3514649),(1132,3416421),(1133,3416373),(1138,4685954936513512472608),(1142,1071983720075550921),(1144,1071983720075288745),(1165,1387175209643450404),(1166,963880284776161431),(1172,8634080632029593223327),(1175,25233924121),(1181,208915598762044),(1186,139649252049017),(1190,116560447397972),(1192,544989436484976690),(1194,4464553466435654320178),(1197,1040453574143418569),(1201,15436415097),(1202,15168135351),(1203,231452701007907),(1212,15705358435),(1219,17114833083),(1223,1053944575775555645),(1225,112712626946228),(1227,13624737989),(1230,126458065264724),(1237,1720444883825385566),(1238,1071983720075436227),(1242,1540282755714834502),(1243,1540300897656692806),(1244,130857387614403),(1246,1139539910891815085),(1248,1004406083547447455),(1251,76473265913203121821540508),(1255,102265856663610),(1269,139101912670395),(1271,14094366441082954178654),(1282,106397868761486151220002848),(1288,1540300897388240918),(1289,12080021537),(1290,128654940856372),(1291,56830135562433993278825028779537268754),(1294,15772082339),(1296,1540300897656692758),(1297,1513276000686424140),(1302,14094370921041806483550),(1304,118761551462555),(1305,1540282755446382662),(1307,118211795820740),(1308,10182981049200192692242),(1314,118211795853513),(1318,229253677752355),(1320,102816283992218),(1329,8633918497494601580698),(1345,8523364145386782736542),(1347,127005875413161),(1349,188022595969094),(1353,8523418197381021769911),(1359,824256600089108630),(1368,1035945570563047519),(1369,1144052858179518559),(1375,15238064573652946378846),(1386,1144016572014461054),(1387,1720492717882990702),(1391,128655343738986),(1392,138550948388988),(1401,138553901154425),(1409,963872583362273338),(1410,117660227461215),(1411,126456320483430),(1413,139653412601915),(1415,14094366441083222614110),(1417,138553900974165),(1419,116560447398013),(1427,126456052047974),(1428,128655075303530),(1434,206723622551673),(1438,138554169589859),(1439,14094366414690983927902),(1443,15168102581),(1445,25234423929),(1447,562184688034387743701779382292780796854300),(1449,15436677241),(1452,116560715833428),(1454,11275280441),(1458,25502392365),(1466,1860040527677186101),(1471,138550545391668),(1478,846777347407716521),(1481,10331131546665012903958),(1483,9371999949412451016790),(1492,103371791617164167521058838),(1495,139654889652348),(1501,128658296479850),(1503,139654889898110),(1504,1720444883825385559),(1506,139653412798585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2454614 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x47a038c2e50345 0x624038821f10ce 0xb2401f8153808e 0x29428d859313d6) (w 0x61c082403f8016 0x48c0e640a5807e 0x264c08982cf03a2 0xfc005851b0b26)) (q (w 0x9f413f40a5814a 0x941414113807e 0x1ff446582a90d5a 0x1f5c023822101ae) (w 0x2c01f80a50226 0x18ac4cb8400807f 0x2592052c26304ca 0xc2c063411383fa))) (q (q (w 0x87c4b28a9f020e 0x841fd8417022a 0x294144862b0596 0x27ba083c03f0016) (w 0x3f408181c10302 0xb1c14d89c70af2 0xb2c0eb82bb0a46 0xff42008417132e)) (q (w 0x15f435588a1020e 0x29411e825908b6 0x3f60058145007e 0x9a083c3930531) (w 0x6e40b8851b0402 0x5408981d2804f 0x57c25941138b32 0x4342008107061e)))) (q (q (q (w 0x12341a880eb015e 0x4ac1f88275026a 0x1b4434185f30cf6 0xc0f781130d9e) (w 0x3f40da81890296 0xa24013845b0b0e 0xfc00580a504b2 0xdcc07440278142)) (q (w 0x9c26e807a814b 0x95c0ad814e80f7 0x45403a823481d3 0x15f435588a10b32) (w 0xfc005807b028a 0x298c040826a81fb 0x87c15281511252 0x19442228a048103))) (q (q (w 0x20143cc80e5026a 0x4a413583a709ba 0x4544b280fd0102 0x1aac35988a10cf6) (w 0x2c0a280270afa 0x3a4135408180f6 0x127c03a80db1252 0x6cc0a680f7093a)) (q (w 0x9ea06dc965043e 0xc3c259815f05ce 0xd4407580af0802 0x19ec222848d00e6) (w 0x1b3c36886830be6 0x9d409a81d301b6 0x52c0c4803f0256 0x117c0f780030016))))) (q (q (q (q (w 0x38a039c0270102 0x17ec04580ed0766 0x1a140af806d00ca 0x4740578a130052) (w 0xf4c1cf848d0802 0x53c0ca85690892 0x4540b7825d04ae 0xe3407780a9012e)) (q (w 0x14ac2c982a713d6 0x1ec00e8599145a 0x228446a867b0002 0x1aac35988db0c52) (w 0xa5401f857d0d5a 0x514039851b004e 0x28403981530016 0x4aa01fc27d004f))) (q (q (w 0xfc13c407384ea 0x252013c0a1004e 0x3ec15d89eb063a 0xfe005845b04c6) (w 0x146c2c9821b13d5 0x2ac070839280f7 0xb9403086510cde 0x2ca429783f10b0e)) (q (w 0x2284013834d0b32 0x15f4359867b0d56 0xa7a040c00b028a 0x8da045c2bb01f6) (w 0xc74200862b04a2 0x2c04589eb0592 0x25610f808b80f6 0x9c03d803f0102)))) (q (q (q (w 0x28dc06683fc8103 0x1ec04084230143 0x42a040c0270016 0x124402640cd86e6) (w 0x5a400280cc81b7 0x2cfc59480cd87ce 0x139c06d853681c3 0x173c037869b01c2)) (q (w 0xf9c4db8121149a 0xd340a3822b09b6 0x1ab43148295004e 0x5240f585970c2e) (w 0x5142be86ab1142 0x14bc066406f8016 0x165c3e587d11782 0xbf408540cd83d6))) (q (q (w 0x29340264005800a 0xccc25a84b901ea 0x173c0468643000a 0x18a41f389b70242) (w 0x7ac2cb86171142 0x2934052810a81c3 0xbcc11840a58c52 0x6b404c81590086)) (q (w 0x127c04b80a50ae6 0x29c0468965093a 0xba4072852f103a 0x384380881f172e) (w 0x18a446d8295019a 0x1aac30b88a10d5a 0x165c2be86b30cf6 0x64c200404383d6)))))) (q (q (q (q (q (w 0x33618e83db0272 0x146c2c989eb0592 0x52403780430122 0x99c2be86ab1142) (w 0x2c0a28027069a 0x37c1b240438102 0x27bc0d38897093a 0x46c44b406f948a)) (q (w 0x3841cd84a481c3 0xa740a8805f00ba 0x2c037821f12ca 0x24452289eb0846) (w 0x9c02184230016 0x642021c08108be 0x10c36786af0016 0xf0c0a782568087))) (q (q (w 0x288402ec3230196 0xf9c0528663136e 0x127424f808b012e 0x14bc053821f12ca) (w 0xba40e9852b002a 0x6d414a801d0b32 0x7d40ba800b0296 0x2540d1406f8366)) (q (w 0x14bc276408185ca 0xdc4024408b8216 0xb9c174808b06e6 0xf9c4b385e30422) (w 0x1b3431485d10102 0x6cc0f7806f0d9e 0x52c14a80270006 0x10c0fa81750016)))) (q (q (q (w 0xb24066805e80df 0x87c2c989bd13d6 0x146c0058a2d03a6 0x26dc173804c80bf) (w 0x3dc248812b060e 0x259c17281a301a6 0x17c36786cd0cc2 0x1bc03d826707ce)) (q (w 0x6d4013817503ea 0x136021800b0296 0x17e211800b0141 0x68c07b8a9312c9) (w 0xa8a037c2e51356 0x5427781a51462 0x74c10f89651526 0x117c03786cd0ba2))) (q (q (w 0xc0d981ef00be 0x27ac21180430016 0xad4013804d148a 0x9c0268a4513d6) (w 0x26405a81068087 0x13609a820b01a2 0x1ea402680950fd5 0x1f5c1f88587007e)) (q (w 0x209402387190016 0x2f1405180bc807f 0x124c31c820b0fd6 0x20f2026c04707ce) (w 0x209401f804d013a 0x1ab446d87d7004e 0xc4359867b11aa 0xfe00580430442))))) (q (q (q (q (w 0xc6405f81bb1789 0x108c51b83fd0576 0xfc0138a4513d6 0x2aa01fc043008e) (w 0x194433781350726 0x14bc16f80610f2e 0x161c56f8b050b32 0xab2021c34d07e2)) (q (w 0x219c060804d844a 0x17c2688b0680bf 0x1acc33d80430e76 0xfc35588a1004e) (w 0x10e00581450afa 0x293400280db02d1 0x1fc454583e70772 0x165c31482df05d2))) (q (q (w 0x10d40a4889d03d6 0x236c45086170086 0xd342be86ad0d56 0x2c0a2803f004e) (w 0xff4005802c800b 0xb601380050846 0x287420c8a9f018d 0x41439d822302d6)) (q (w 0x28dc18c842307fa 0x9c002803f0512 0x2a4c262402d805a 0xb7c295836f067a) (w 0xb422f85990e76 0x16013803f000a 0x1b3c357892f0285 0xfc13c803f000a)))) (q (q (q (w 0xb6c2308240800b 0x4d4275810700a6 0x1c641f885870f52 0x209401282dd0552) (w 0x1acc33d8ad50316 0x26448d86b50b8a 0xc435688db008e 0x35c11087d70ffa)) (q (w 0x108c1fe40258016 0x236c11980af004a 0x1ff415480310d5a 0x2c06b82210fae) (w 0x16013803f000a 0xc0c0024025930e 0xb60998040804f 0xaa435a85c500a5))) (q (q (w 0x179c016857d0c1a 0xfb40ac81ad01e6 0x26448d823307de 0x26c1f888db0c72) (w 0xe415484df041a 0x1ab446d889d06de 0x3401c89790afa 0x2c0a28025000a)) (q (w 0x80c1d0402d804e 0xb7425b80ce8063 0x198c3498109136a 0x217c31c85e30a46) (w 0x6cc22d817507ce 0x3443b80890006 0x83401380f70922 0x9401681b50056))))))) (q (q (q (q (q (q (w 0x2c002809b0072 0x2e10780d8800b 0x2c9a012c21f0095 0x92c3a1402789a2) (w 0x18e411784b2805b 0x1c0201fc8d9114e 0x3ec46940419192 0x10e04782c50a46)) (q (w 0x76c10b813b0af1 0xb9402580fe80bf 0x12e58280050432 0x137426f81e50f39) (w 0x236c10e84630e02 0x15f435988d50d5a 0xc4401f406f828a 0x26428885730016))) (q (q (w 0x2034025806e80f7 0x1e2025c463000a 0x17c39d406f8196 0x1f72040c0050086) (w 0x145ac82e500ea 0x2354037836a8113 0x1be0a2857d0d66 0x1d403c80cb1725)) (q (w 0x1e4172806e80f3 0x15f435988d505be 0x1404081450112 0xdba025c04b08b6) (w 0x1401382df004a 0x1ec37b406f8096 0x1f3c10f8451000e 0x174446d8709160e)))) (q (q (q (w 0xb9c046857d0d5a 0x25e42cb8bbb09a2 0x1194233899d004e 0x14025806f028a) (w 0x27ac157400788be 0x2ac3d9838d02fa 0x87c2c384dd09be 0x14bc0e286510cde)) (q (w 0xb7c2cc82e90fde 0x1aac35988a10cf6 0x12e00282e50fba 0x1ecc12f81110289) (w 0x1f7402584df0afa 0x1fba025c00505ca 0x12c00282df00d6 0x1440982e50fba))) (q (q (w 0xc84246404b800e 0x27c0d784dd026a 0x2844037c639089a 0xba426d852f066a) (w 0x124c2cc801d05ca 0x1ab435586171142 0x2d2c59486b30cf6 0x236c03f407b800a)) (q (w 0x1fe35988d50d5a 0x29c0a385ed0f2a 0x1bc42978043010e 0x166400e873b05d2) (w 0x228403d840505ca 0x1ee5a58b290d56 0x2065438025139d 0x176508805d1465))))) (q (q (q (q (w 0x1743e5807f0f39 0x1043558617049e 0x1fc2020c6ad114e 0x104104821f12aa) (w 0x29c2f68081028a 0xba4295852f010e 0x142498599003a 0x10635588a105be)) (q (w 0x201426f83810f75 0x1045d480cb09ba 0x1c3558617000a 0x15e40fe82888083) (w 0x50202fc21700be 0x6140fe823b0106 0x14ac02f80790512 0x10400380050b32))) (q (q (w 0x1acc45088d505be 0x1c025807b0d56 0x5140888b5c8083 0x1042be807984be) (w 0x106025800700f6 0x12e59a8abf0d55 0x207405d83df00dd 0x26ac174801d0c2e)) (q (w 0x1be45085990a5e 0x943e7807f0f41 0x29c2f6806f080a 0xba4384852f010e) (w 0x93c4d58599003a 0x19ec35588a10d5a 0x12c4bc8bbb0d66 0x267435588a1161e)))) (q (q (q (w 0x5cc00280070082 0xe4c51140418082 0x14bc359867b091a 0x7411386510b32) (w 0x2cc025c6ab1142 0x204a037c443000a 0x1c002806f0886 0x110c0b640078082)) (q (w 0x1e00380050082 0x1fac02182d90ff9 0x13740f287a88083 0x235435688db0e32) (w 0x102021c4df0d66 0x2f1400380bd0146 0x28c5e24041800e 0x10c40c406f8fd6))) (q (q (w 0x1c02087d7000a 0x1400388190886 0x2f4463806e8083 0xaa003c0070082) (w 0xb940d182df004a 0x74c03a8278804b 0x1c0fa845b008e 0x11c00280248083)) (q (w 0x9cc1fa8206804b 0x164004868d09ca 0x113410883110626 0x236c31c8a4d007e) (w 0x172004c451036a 0xb7c295802b043e 0x2433186cd0b32 0x5d4012814b03a6)))))) (q (q (q (q (q (w 0x12d4023800502ce 0x9600380248013 0x74c16f806b0055 0x7bc00180470012) (w 0x74a004c041000e 0x241ef817500be 0x106003800502ce 0x1d414481fd031d)) (q (w 0x1040e982710056 0x59c00483df02ea 0x4c2004c007000a 0x19cc276832d027e) (w 0x19842e8844d1466 0xcbc04f86cf0d9a 0x7d405c82151782 0x1e2a020c1b502ea))) (q (q (w 0xc4406a803f0be2 0x84404680490bd6 0x119c23282e7041e 0x16618981e48087) (w 0x195c30a84d507ee 0x2dc31c85e10be2 0xfc26a805880bb 0x1b3c36685f30bba)) (q (w 0x6d402e80431356 0x52c0e9824f0256 0x59c0208405004a 0x7bc0d980050006) (w 0x11c004801501ee 0x3543c1403f800e 0x21c02485ed0052 0x119423380b704ea)))) (q (q (q (w 0x3ac1a881e48053 0x1b3c2f985dd09aa 0xb9c01489ab11ca 0x6d409a8275016e) (w 0x93c012814b0256 0xf8c1ef83e503a6 0x6cc0028167007e 0x1c023800901ee)) (q (w 0x9622181668013 0x1c0048029800a 0x264f5829e800f 0x80413b81170152) (w 0x146c29c849b0a02 0x27401387b9000e 0x87c0044027800e 0x2628d81170436))) (q (q (w 0x9dc01fc0c110cd 0xb7c1b7851b0a72 0x27400380270012 0x1060e98027800e) (w 0x11c020800904f1 0xb42004c007004e 0x110c4a6402781e2 0x240038005013a)) (q (w 0x110c016899c8083 0x140208009000e 0x1e0028009004a 0x37c469400984da) (w 0x26741818006804b 0x26c0148009000a 0x26b40544005800e 0x98c0808010800f))))) (q (q (q (q (w 0xa614480098526 0x138407b81a70311 0xae407c402d89aa 0x1401b4041902e) (w 0x994112813c8087 0x10600280408093 0xfa02cc0050341 0x14e424d84c5066e)) (q (w 0x1760028af2807f 0x17e07d85cb022d 0x2dfa035c0730295 0x7943d3406f800a) (w 0xd3438a80590316 0x235435688db00de 0x113c002857d0d66 0x29c300881080df))) (q (q (w 0x1f74173803f03ba 0x115403382e505d2 0x228440c82bd08a6 0x1ab4355800d117e) (w 0x1f2437e857d0082 0x514002806f102e 0x10422780428083 0x1bc020851280df)) (q (w 0x1be22781668083 0x10600280410189 0x174427782e90389 0x24bc3c940738d5a) (w 0x1cc0d2862480eb 0x1f1408782a700ca 0x2d94176893b08a6 0xec03a86ad117e)))) (q (q (q (w 0x1eac12587d1142a 0x1f5c37687d509be 0x162039c147000a 0xc8c1ce4075888e) (w 0x87c0be83c304ba 0x13242958ae1175e 0x185c45083e708d2 0x116c025407b800a)) (q (w 0x2c44ad81f11076 0x1ec41184dd1012 0x1042be80050d56 0xd741fe404b80ea) (w 0x1d60d38423112e 0x12a03dc2ff0a01 0x111c421404b888e 0x15a025c04b000a))) (q (q (w 0x1a4231863f059a 0x18e202bc10f072a 0x564253822d03da 0x15c424a833280ff) (w 0x194320807f0966 0x1ba43da805708a6 0x185c45088d909be 0x162c08782bd0d56)) (q (w 0x13742be86ad117e 0x1fe0fd8a8280af 0x225c01a817b0511 0xd60d3895b067a) (w 0x126c040c539026d 0x1ec2041c50b0076 0x164041805700ea 0x1cc25a83f10336)))))))) (q (q (q (q (q (q (q (w 0x67202bc0050082 0x166429781c50ca2 0x228433d883b05d2 0x2ebc35586b30496) (w 0xd3401a8ab31196 0x24745314075800a 0x964092812c8107 0x21e10f810101ba)) (q (w 0x1cc0208075006d 0xde00280570096 0x16c39d824b15bd 0x22fc0d8405b913a) (w 0x2b203ac57d0d5a 0x21413180bf05e2 0x126c0fb81f900a2 0x13ea026c04d0a72))) (q (q (w 0x1a440eb80fb054e 0x1c026850b0b96 0x16c03a849b0a72 0xd42be86ad11b6) (w 0x56c0188010806b 0xc60be8087048a 0x452028c07b0ac9 0x66c01a80750496)) (q (w 0x12c0398041006e 0x251401ac00500ae 0xdc0ef8074806f 0x1401a884300e6) (w 0x2dd41058162806b 0x15f435686ab0c72 0x20241a0882307ce 0x3459e805909ba)))) (q (q (q (w 0xe404d80410a82 0xd201bc005006a 0x2d3a01ac037007a 0x12ca01bc617075e) (w 0x8c426e83170b12 0x15cc1f481ed02b2 0x19431f80370ae2 0x114c15e801d00d2)) (q (w 0x22fc46d88a108aa 0x15f435686ab11b2 0xde3848ab1103a 0xa6014805f03d1) (w 0x1f8a01cc51d0435 0x111c172803b0052 0x22fc01188550fea 0xdc4558005106a))) (q (q (w 0x134441a87cf106e 0x1401a804107e2 0x7e0028035003e 0x14a2014c0050ff5) (w 0x144114035800a 0x12e0028808806f 0x205a02bc0051085 0x143d3405b800a)) (q (w 0x1ce002819680d3 0x66a03ac0050fd1 0x14589407b800a 0x21e0028b3c810b) (w 0x2eba044c0050871 0x145df408b800a 0x24600281f2811f 0x5a04ac0050541))))) (q (q (q (q (w 0x1411f4017800a 0x1600280c4812f 0xaf4229845500cd 0x18422a806480cf) (w 0x26628b85190396 0x14629c849b00a1 0x9bc4dc81fd00fd 0x68c29588f10786)) (q (w 0x4da03fc2e50b32 0xc24d809d8496 0x1c026409f8a16 0x1e24d853900a2) (w 0x116c22f805f04c5 0x6d40018099009b 0x26616f802b00e6 0x14c0af828d0965))) (q (q (w 0x87c0958095026a 0xb9403081a30c12 0xac0c48423039e 0x1714360868305be) (w 0x52c03988550d8e 0x13616f802b009a 0x18140af81590355 0xb9c1c780a70966)) (q (w 0x540a688831102 0x1b04341804d0366 0xfc416f809910aa 0x124403981cf0296) (w 0x3dc0e584d509a6 0x90c013404d85d2 0x18c0048021044a 0xe402f808914a2)))) (q (q (q (w 0x5e4004c447043e 0xac2958015025e 0xb9416f85990346 0x6f4039804d03ea) (w 0x28e2010c0f709aa 0x8c411c80530422 0x1b4256860b0bce 0x114c22a858b00ce)) (q (w 0x177445f85c5057a 0x8436786cd0da6 0x6d41f880f709aa 0x8603981cf0296) (w 0x142c00180b100a1 0xb40e38070804f 0x13625a849b036e 0x13840168a930311))) (q (q (w 0xb9403f81a3037a 0x6f401881d2805b 0x117c4ad818909c2 0xac026802d08b6) (w 0xb6023807b05be 0x126c51686470011 0x20a004c5990a56 0x13940aa825d069a)) (q (w 0x62c0be83c304de 0x285a018c21f096a 0x13c40f182f90d72 0x15cc10782110016) (w 0x1384259823105f6 0x17ac01881bd02ba 0x23431e868b0c0a 0x7bc29781c5014e)))))) (q (q (q (q (q (w 0x1a542e280090366 0x1b1c34185dd0cc2 0x27c42a86c10d86 0x16640d1802b0a56) (w 0x5d417282df003a 0xfc4174802d03ea 0x1cc0e7814b036a 0x7c023807b0042)) (q (w 0x9c00340098082 0xac0d9850b088e 0x22fc01180910b16 0x10401080090d9a) (w 0x1cc0e780470296 0x1cc01e807b003e 0x5140354007803e 0x13445854007800e))) (q (q (w 0xaac348400986de 0x3401d84d10fea 0x69a004c05d0012 0x7143d1400b9526) (w 0x115401f861900ca 0x1e7417482b308a6 0x1ab445f87a90f2e 0x15f435988d50002)) (q (w 0xffa00fc0090016 0x76403b835b06aa 0xd4c3238183066e 0x126c29c824b036e) (w 0x14bc0274021800e 0x2d9456b8453003a 0x43c2e487fd1606 0x8401d858b131e)))) (q (q (q (w 0x235433d801f0002 0x1aac35988bf1142 0xd34005857d0d5a 0x272000c07b0012) (w 0x142c1ac849b0a72 0x15f435688bf03aa 0x1ee403d80090002 0x7e0e181e08003)) (q (w 0x1a000c03d0001 0x94c0034023950e 0x2412587b8804f 0xae00087b1001a) (w 0x434882ab0231 0x1a000c02b0076 0xbac03a402b968e 0xc60118058805b))) (q (q (w 0xa40048057005a 0x7c476402d8002 0xf9c02d80370682 0x1c2a0809b07c2) (w 0x10c006808712a2 0xb401880750426 0x600080290012 0x2004c44f0f65)) (q (w 0x1e4000401f80aa 0x5fc000401f803e 0xb0c01c8001803e 0x21200fc0070002) (w 0x7c469402989a2 0x7e003800100be 0xb600381610089 0x1a018c3a90065))))) (q (q (q (q (w 0x5840034033850a 0x10610c8006807f 0x1a021c249000d 0x30c0034045849a) (w 0x13e4698006809b 0x1a028c2c3000d 0x79c00340538392 0x16e160800680af)) (q (w 0x1a02fc127000d 0x2e34003406180ee 0x19e0ed800680cb 0x1a035c33f000d) (w 0xa3c003406d8522 0x1e60b2800680ef 0x15e2003c025000d 0x1d3c16840258082))) (q (q (w 0x1b44e080630636 0x10c03b8049009a 0x104019802d00ca 0x12628e805e805b) (w 0x19c24e810303fd 0x17e020802500f2 0x8404081c30091 0x322010c49b0002)) (q (w 0x19c035849d0206 0x144003402b8056 0x17c0058897148a 0x8c04540078002) (w 0x12612d82648017 0x17e00f84d1012d 0xf3c2b280130069 0x4403d83d9119e)))) (q (q (q (w 0xcc007805b04d2 0x4e21180010082 0xb9c2298b6503b9 0x1344384883713de) (w 0x1ab435588bf1142 0x258c00980359696 0x1bda009c05f16a6 0x7426883a716ca)) (q (w 0x2f1422d82d105d2 0xa7c00d80190092 0xfc03086ab1142 0x1ab445f810f00ae) (w 0x134031838d0afa 0x4c34882a70086 0x10402f803b00aa 0x44b1803300b6))) (q (q (w 0x4e01e805f006a 0x17400980291339 0x403580248027 0x6642b640198026) (w 0x10c022840106c2 0x404122801907fa 0x1ec34882a7009e 0x5fc00980010082)) (q (w 0x5dc10281be8033 0xb441e5869d053a 0x1ec0c380e70352 0x40412280070082) (w 0x4c000801f009e 0xec00c8691054e 0x4c00f802b02fe 0x23a003c4470002))))))) (q (q (q (q (w 0x4c0038023162e 0x1ec0104007807a 0x6600387b10026 0x64004c4df0011) (w 0x24c2674019800e 0xac34882a700a6 0xec00980010082 0x111c0038b5d0032)) (q (w 0x1e01e80070012 0x4c003800b00b1 0xdc01785a08013 0x1aac0258617081e) (w 0xa0402c857d09ba 0x4c2a0809b00d2 0x24006801700ea 0x1cc000c0070002))) (q (q (w 0x2600081b4800f 0x55a005c00104fd 0x1bc00080f7119e 0x3c13480110512) (w 0x1c00580410066 0x111c00081d30002 0x36000807d000e 0x3e01c80510059)) (q (w 0x17445b2803109d9 0x2f0447286cd117e 0x6cc0018015023e 0x3dc2488453001e) (w 0x4003800902ea 0x4d417284550346 0x2c006812b03ea 0x67c0038001008e)))) (q (w 0x12001c00101ee 0x1a001c0030002 0xf40018005888e 0x9c0154003800e) (w 0x1c0058003088e 0xe000804700e2 0x1bc00180050135 0x70002)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h31 h32 h44 h46 h48 h50 h52 h58 h59 h61 h64 h76 h105 h114 h120 h122 h123 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u95 := (R u31 Z1534 31)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454614 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4104,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u120 Z1193 120),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3508⟩,⟨(R u71 Z313 71),(R u32 Z1394 32),(R Z2429 u112 112),Z3776⟩,⟨Z622,(R u65 Z1670 65),(R Z2747 u125 125),Z3919⟩,⟨Z937,Z1889,(R (R (R Z3099 u116 116) u122 122) u123 123),Z4005⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4129,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u121 Z1257 121),(R (R Z2222 u105 105) u123 123),Z3572⟩,⟨(R u1 Z386 1),(R (R Z1478 u95 95) u125 125),(R u121 Z2531 121),Z3835⟩,⟨(R u31 (R u7 Z703 7) 31),(R Z1744 u114 114),Z2787,(R Z3943 u76 76)⟩,⟨(R Z1002 u116 116),(R u70 Z1947 70),(R (R (R Z3263 u95 95) u123 123) u125 125),(R Z4026 u76 76)⟩⟩,⟨⟨⟨Z161,Z4166,Z161,Z161⟩,Z1303,(R (R Z2328 u105 105) u125 125),Z3642⟩,⟨Z457,Z1512,Z2636,Z3876⟩,⟨Z814,Z1786,(R u120 Z2837 120),Z3961⟩,⟨(R Z1055 u69 69),(R u71 Z1993 71),Z3335,Z4047⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1376 32),(R u48 Z2387 48),Z3716⟩,⟨(R Z522 u76 76),(R u32 (R u31 Z1539 31) 32),(R u52 (R u50 Z2663 50) 52),Z3901⟩,⟨Z873,Z1836,(R u120 Z2899 120),Z3983⟩,⟨Z1105,(R u57 Z2070 57),Z3386,Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4111,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1216,(R (R Z2191 u44 44) u59 59),Z3545⟩,⟨(R u7 (R u6 Z317 6) 7),Z1410,(R Z2433 u112 112),Z3789⟩,⟨Z633,(R u65 Z1682 65),(R Z2752 u125 125),Z3927⟩,⟨Z947,(R Z1900 u69 69),(R u46 Z3178 46),Z4011⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4135,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1263,Z2263,Z3591⟩,⟨(R u65 Z405 65),(R u32 Z1482 32),(R u50 Z2548 50),Z3854⟩,⟨(R u71 Z727 71),Z1754,(R Z2804 u114 114),Z3947⟩,⟨Z1019,(R u7 Z1962 7),(R u120 Z3301 120),(R Z4031 u76 76)⟩⟩,⟨⟨(R u6 Z255 6),(R Z1318 u122 122),(R u48 (R u46 Z2333 46) 48),Z3661⟩,⟨(R Z473 u76 76),Z1517,(R Z2643 u116 116),Z3880⟩,⟨(R u65 Z828 65),Z1796,(R u120 Z2841 120),Z3969⟩,⟨(R u6 Z1076 6),(R u71 Z2000 71),Z3351,Z4052⟩⟩,⟨⟨(R u7 Z287 7),(R u32 Z1380 32),Z2394,Z3722⟩,⟨(R Z552 u44 44),(R u32 (R u31 Z1544 31) 32),Z2707,Z3905⟩,⟨(R Z896 u114 114),(R Z1850 u116 116),(R u120 (R Z2908 u116 116) 120),Z3987⟩,⟨(R u31 (R u7 Z1127 7) 31),(R u57 Z2078 57),Z3422,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1226 57),(R (R Z2195 u44 44) u59 59),Z3557⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R Z1426 u76 76) u96 96),(R u57 (R u50 Z2490 50) 57),Z3803⟩,⟨(R u70 Z664 70),(R u50 Z1701 50),(R u50 Z2760 50),Z3933⟩,⟨Z978,(R u6 Z1915 6),(R (R (R Z3207 u110 110) u122 122) u125 125),(R Z4015 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4153,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1291 u58 58),(R (R Z2275 u76 76) u112 112),Z3616⟩,⟨Z424,Z1488,(R u50 Z2560 50),Z3861⟩,⟨(R u32 Z751 32),Z1768,Z2821,Z3951⟩,⟨Z1037,(R u7 Z1973 7),Z3319,Z4036⟩⟩,⟨⟨(R u70 Z271 70),(R Z1346 u59 59),(R u48 (R u46 Z2342 46) 48),Z3689⟩,⟨Z484,(R Z1529 u96 96),(R u52 (R u50 Z2649 50) 52),Z3885⟩,⟨(R u65 Z837 65),(R u52 Z1818 52),Z2847,Z3975⟩,⟨(R u70 Z1091 70),Z2005,Z3373,Z4058⟩⟩,⟨⟨(R u71 Z301 71),Z1385,Z2401,Z3746⟩,⟨Z607,(R u32 (R u31 Z1589 31) 32),(R Z2725 u61 61),Z3909⟩,⟨Z919,Z1866,(R u57 Z2926 57),Z3993⟩,⟨(R u71 Z1146 71),Z2117,Z3433,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4122,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1249 121),Z2214,Z3566⟩,⟨(R u1 Z370 1),(R Z1453 u61 61),(R u57 Z2499 57),Z3823⟩,⟨(R Z682 u110 110),Z1721,(R u50 Z2771 50),Z3937⟩,⟨Z988,(R u70 Z1935 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4159,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1295 u58 58),Z2317,Z3620⟩,⟨Z440,(R u32 Z1494 32),Z2606,Z3868⟩,⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z1777,(R u120 Z2833 120),Z3957⟩,⟨Z1045,(R u7 Z1978 7),Z3323,Z4042⟩⟩,⟨⟨(R u70 Z275 70),(R Z1372 u123 123),(R u46 Z2354 46),Z3708⟩,⟨Z513,(R u32 (R u31 Z1535 31) 32),(R u52 Z2656 52),Z3897⟩,⟨(R u50 Z854 50),Z1829,(R u120 Z2887 120),(R Z3979 u76 76)⟩,⟨(R u70 Z1099 70),(R u120 Z2043 120),Z3380,Z4063⟩⟩,⟨⟨(R u71 Z309 71),Z1389,Z2422,Z3760⟩,⟨Z613,(R u1 Z1644 1),Z2733,Z3915⟩,⟨Z929,Z1881,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z3997⟩,⟨(R Z1158 u95 95),Z2158,Z3443,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4107,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u120 Z1196 120),(R (R Z2169 u110 110) u122 122),Z3512⟩,⟨(R u71 (R Z314 u69 69) 71),Z1395,(R Z2430 u112 112),Z3778⟩,⟨Z625,(R u65 Z1673 65),(R Z2748 u125 125),Z3920⟩,⟨Z939,Z1890,(R (R (R Z3100 u116 116) u122 122) u123 123),Z4006⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4130,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u121 Z1258 121),Z2251,Z3574⟩,⟨(R u65 Z396 65),(R Z1479 u125 125),(R u121 Z2532 121),Z3837⟩,⟨(R u31 (R u7 Z706 7) 31),Z1746,Z2788,(R Z3944 u76 76)⟩,⟨(R Z1003 u116 116),(R u70 Z1950 70),Z3291,(R Z4027 u76 76)⟩⟩,⟨⟨⟨Z164,Z4167,Z164,Z164⟩,Z1307,(R u48 (R u46 Z2330 46) 48),Z3645⟩,⟨Z466,Z1513,Z2639,Z3877⟩,⟨(R u65 Z821 65),Z1789,(R u120 Z2838 120),Z3962⟩,⟨(R u6 Z1060 6),(R u71 Z1994 71),Z3337,Z4048⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1377,(R u48 Z2388 48),Z3718⟩,⟨(R Z525 u76 76),(R u32 (R u31 Z1540 31) 32),(R u52 Z2667 52),Z3902⟩,⟨Z882,(R Z1846 u116 116),(R u120 Z2900 120),Z3984⟩,⟨(R u7 Z1113 7),(R u57 Z2072 57),Z3388,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1220 57),(R Z2192 u44 44),Z3546⟩,⟨(R u7 (R u6 Z318 6) 7),Z1416,(R u48 (R u46 Z2437 46) 48),Z3793⟩,⟨(R u46 (R u6 Z642 6) 46),(R u65 Z1685 65),Z2753,Z3928⟩,⟨Z951,(R Z1901 u69 69),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4012⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4137,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1269,(R (R Z2271 u76 76) u112 112),Z3593⟩,⟨(R u65 Z411 65),(R u32 Z1485 32),(R u52 (R u50 Z2553 50) 52),Z3858⟩,⟨(R u71 Z730 71),Z1757,Z2806,Z3948⟩,⟨(R Z1025 u5 5),(R u7 Z1965 7),(R (R Z3313 u96 96) u112 112),Z4032⟩⟩,⟨⟨(R u6 Z256 6),(R Z1319 u122 122),(R u46 Z2335 46),Z3663⟩,⟨Z474,Z1525,(R (R Z2644 u116 116) u123 123),Z3881⟩,⟨(R u65 Z830 65),Z1798,Z2843,Z3970⟩,⟨(R u6 Z1077 6),(R u71 Z2002 71),Z3352,Z4053⟩⟩,⟨⟨(R u7 Z293 7),(R u32 Z1381 32),Z2395,Z3724⟩,⟨(R Z553 u44 44),(R u31 Z1547 31),Z2710,Z3906⟩,⟨Z898,(R Z1851 u116 116),(R u120 Z2909 120),Z3988⟩,⟨(R u31 (R u7 Z1130 7) 31),(R u57 Z2080 57),Z3425,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1229 57),(R Z2196 u59 59),Z3559⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1427 u76 76) u96 96),(R u57 (R u50 Z2493 50) 57),Z3805⟩,⟨(R u70 Z667 70),(R u50 Z1707 50),Z2761,Z3934⟩,⟨Z979,(R u46 (R u6 Z1920 6) 46),(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z4016 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4155,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1292 u58 58),Z2276,Z3617⟩,⟨Z431,Z1490,(R (R u50 Z2566 50) u58 58),Z3863⟩,⟨(R u48 (R u32 Z755 32) 48),Z1769,Z2823,Z3952⟩,⟨Z1039,(R u7 Z1974 7),Z3320,Z4037⟩⟩,⟨⟨(R u70 Z272 70),Z1356,(R u48 (R u46 Z2343 46) 48),Z3690⟩,⟨Z495,(R Z1530 u96 96),(R u52 (R u50 Z2650 50) 52),Z3886⟩,⟨Z840,(R Z1821 u44 44),Z2849,Z3976⟩,⟨(R u70 Z1093 70),Z2011,Z3375,Z4060⟩⟩,⟨⟨(R u71 Z302 71),(R u32 Z1386 32),Z2419,Z3756⟩,⟨Z609,(R u32 (R u31 Z1590 31) 32),(R Z2726 u61 61),Z3910⟩,⟨Z925,Z1869,(R u57 Z2928 57),Z3994⟩,⟨(R u71 Z1148 71),(R u46 Z2124 46),Z3434,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4123,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1251 121),(R (R Z2217 u105 105) u123 123),Z3568⟩,⟨(R u1 Z373 1),Z1460,(R u121 Z2525 121),Z3824⟩,⟨Z686,Z1724,(R u120 Z2781 120),Z3938⟩,⟨(R Z999 u116 116),(R u70 Z1938 70),(R (R Z3258 u123 123) u125 125),(R Z4021 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4160,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1296,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3629⟩,⟨Z443,(R u32 Z1496 32),(R Z2620 u59 59),Z3873⟩,⟨(R u1 Z798 1),Z1778,(R u120 Z2834 120),Z3958⟩,⟨Z1048,Z1979,Z3327,Z4043⟩⟩,⟨⟨(R u70 Z276 70),(R (R Z1373 u95 95) u123 123),Z2382,Z3710⟩,⟨Z516,(R u32 (R u31 Z1536 31) 32),(R u52 Z2657 52),Z3898⟩,⟨Z856,Z1830,(R u120 Z2893 120),(R Z3980 u76 76)⟩,⟨(R u70 Z1100 70),(R u120 Z2049 120),Z3382,Z4065⟩⟩,⟨⟨(R u71 Z310 71),Z1391,Z2424,Z3762⟩,⟨Z616,(R u1 Z1647 1),Z2736,Z3916⟩,⟨Z931,Z1883,Z3052,Z3998⟩,⟨Z1163,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3446,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4108,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u120 Z1202 120),Z2170,Z3519⟩,⟨Z315,Z1403,(R Z2431 u112 112),Z3780⟩,⟨(R Z627 u69 69),(R u65 Z1676 65),(R Z2750 u125 125),Z3921⟩,⟨Z942,Z1892,(R (R (R Z3102 u116 116) u122 122) u123 123),Z4009⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4131,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u121 Z1260 121),Z2252,Z3575⟩,⟨(R u65 Z399 65),(R (R Z1480 u95 95) u125 125),(R Z2537 u114 114),Z3840⟩,⟨(R u71 Z717 71),Z1748,(R u120 Z2793 120),Z3945⟩,⟨Z1004,(R Z1952 u110 110),(R u120 Z3292 120),(R Z4029 u76 76)⟩⟩,⟨⟨(R Z188 u76 76),Z1312,(R u48 (R u46 Z2331 46) 48),Z3654⟩,⟨(R Z468 u76 76),Z1514,(R (R Z2641 u116 116) u123 123),Z3878⟩,⟨(R u65 Z824 65),Z1794,(R u120 Z2839 120),Z3967⟩,⟨(R u6 Z1065 6),(R u71 Z1997 71),Z3339,Z4049⟩⟩,⟨⟨(R u7 Z285 7),Z1378,(R u48 Z2390 48),Z3719⟩,⟨(R Z550 u44 44),(R u32 (R u31 Z1541 31) 32),(R (R u52 Z2672 52) u56 56),(R Z3903 u76 76)⟩,⟨(R Z894 u114 114),(R Z1848 u116 116),(R u120 (R Z2906 u116 116) 120),Z3985⟩,⟨(R u31 (R u7 Z1118 7) 31),(R u57 Z2074 57),Z3415,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4113,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1223 57),(R (R Z2193 u44 44) u59 59),Z3547⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R Z1422 u76 76) u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3800⟩,⟨(R u46 (R u6 Z651 6) 46),(R Z1687 u105 105),(R u50 Z2758 50),Z3929⟩,⟨(R u52 Z970 52),Z1905,Z3199,Z4013⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4138,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1274,(R (R Z2272 u76 76) u112 112),Z3613⟩,⟨(R Z417 u105 105),Z1486,(R u52 (R u50 Z2554 50) 52),Z3859⟩,⟨(R Z735 u95 95),Z1760,Z2817,Z3949⟩,⟨(R Z1027 u5 5),(R u7 Z1967 7),Z3317,Z4033⟩⟩,⟨⟨(R u6 Z257 6),(R Z1320 u122 122),(R u48 (R u46 Z2340 46) 48),Z3665⟩,⟨Z478,Z1526,(R (R Z2645 u116 116) u123 123),Z3882⟩,⟨(R u65 Z832 65),Z1799,Z2845,Z3973⟩,⟨(R u70 Z1086 70),(R u71 Z2003 71),Z3353,Z4054⟩⟩,⟨⟨(R u7 Z294 7),(R u32 Z1382 32),Z2396,Z3735⟩,⟨(R Z601 u5 5),(R u31 Z1549 31),(R Z2721 u61 61),Z3907⟩,⟨Z913,Z1852,(R u120 (R Z2910 u116 116) 120),Z3991⟩,⟨(R u71 Z1139 71),(R u57 Z2081 57),Z3427,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4120,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1237,Z2201,Z3563⟩,⟨(R u71 (R u70 Z345 70) 71),Z1428,(R u57 (R u50 Z2496 50) 57),Z3806⟩,⟨(R u70 Z670 70),(R u50 Z1710 50),Z2762,Z3935⟩,⟨Z982,(R u46 (R u6 Z1923 6) 46),Z3211,(R Z4017 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4156,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1293 u58 58),(R u46 Z2278 46),Z3618⟩,⟨Z433,(R u32 Z1492 32),Z2594,Z3864⟩,⟨(R u48 (R u32 Z758 32) 48),Z1774,(R Z2828 u56 56),Z3955⟩,⟨Z1041,(R u7 Z1976 7),Z3321,Z4038⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1370 u95 95) u123 123),(R u48 (R u46 Z2345 46) 48),Z3696⟩,⟨Z500,(R Z1531 u96 96),(R u52 (R u50 Z2651 50) 52),Z3895⟩,⟨Z845,Z1826,Z2850,Z3977⟩,⟨(R u70 Z1095 70),(R u48 Z2016 48),Z3376,Z4061⟩⟩,⟨⟨(R u71 Z303 71),(R u32 Z1387 32),Z2420,Z3758⟩,⟨Z610,(R (R u32 Z1613 32) u64 64),Z2729,Z3911⟩,⟨Z926,(R Z1874 u5 5),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3995⟩,⟨(R u71 Z1152 71),(R u46 Z2135 46),Z3437,Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4126,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1252 121),(R (R Z2219 u105 105) u123 123),Z3569⟩,⟨(R u1 Z377 1),(R (R Z1476 u95 95) u125 125),(R u121 Z2528 121),Z3830⟩,⟨(R u31 (R u7 Z694 7) 31),Z1730,(R u120 Z2782 120),Z3941⟩,⟨(R Z1000 u116 116),(R u70 Z1941 70),(R (R (R Z3259 u95 95) u123 123) u125 125),(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4161,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1300,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3632⟩,⟨Z446,Z1499,Z2632,Z3874⟩,⟨(R u1 Z804 1),Z1780,(R u120 Z2835 120),Z3959⟩,⟨(R Z1051 u69 69),(R u71 Z1988 71),Z3331,Z4045⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1374 u95 95) u123 123),(R u48 Z2383 48),Z3712⟩,⟨Z519,(R u32 (R u31 Z1537 31) 32),(R u52 (R u50 Z2661 50) 52),Z3899⟩,⟨(R u50 Z860 50),Z1832,(R u120 Z2894 120),Z3981⟩,⟨(R u70 Z1102 70),(R Z2059 u112 112),Z3384,Z4066⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1392 32),Z2425,Z3763⟩,⟨Z618,(R u1 Z1653 1),Z2742,Z3917⟩,⟨Z933,Z1884,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4003⟩,⟨(R u32 Z1174 32),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3481,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4110,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1210 u96 96),Z2185,Z3524⟩,⟨(R u7 (R u6 Z316 6) 7),Z1405,(R Z2432 u112 112),Z3786⟩,⟨(R Z628 u69 69),(R u65 Z1679 65),(R Z2751 u125 125),Z3922⟩,⟨Z945,Z1895,Z3158,Z4010⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4134,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u121 Z1261 121),Z2257,Z3578⟩,⟨(R u65 Z402 65),Z1481,(R u52 (R u50 Z2545 50) 52),Z3841⟩,⟨(R u71 Z723 71),Z1751,(R u120 Z2794 120),Z3946⟩,⟨Z1013,Z1958,(R u120 Z3295 120),(R Z4030 u76 76)⟩⟩,⟨⟨(R Z189 u76 76),(R Z1317 u122 122),(R u48 (R u46 Z2332 46) 48),Z3656⟩,⟨(R Z469 u76 76),Z1516,(R (R Z2642 u116 116) u123 123),Z3879⟩,⟨(R u65 Z826 65),Z1795,(R u120 Z2840 120),Z3968⟩,⟨(R u6 Z1073 6),(R u71 Z1999 71),Z3341,Z4051⟩⟩,⟨⟨(R u7 Z286 7),Z1379,(R u48 Z2392 48),Z3721⟩,⟨(R Z551 u44 44),(R u32 (R u31 Z1543 31) 32),Z2700,(R Z3904 u76 76)⟩,⟨(R Z895 u114 114),(R Z1849 u116 116),(R u120 (R Z2907 u116 116) 120),Z3986⟩,⟨(R u31 (R u7 Z1124 7) 31),(R u57 Z2076 57),Z3417,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4114,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1225 57),(R (R Z2194 u44 44) u59 59),Z3550⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R Z1424 u76 76) u96 96),Z2488,Z3801⟩,⟨(R u46 (R u6 Z653 6) 46),Z1693,(R u50 Z2759 50),Z3930⟩,⟨Z972,(R u6 Z1912 6),(R (R (R Z3205 u110 110) u122 122) u125 125),Z4014⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4139,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1277,(R (R Z2274 u76 76) u112 112),Z3615⟩,⟨Z421,Z1487,(R u52 (R u50 Z2557 50) 52),Z3860⟩,⟨(R u48 Z746 48),Z1763,Z2820,Z3950⟩,⟨Z1034,(R u7 Z1968 7),Z3318,Z4034⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1322,(R u48 (R u46 Z2341 46) 48),Z3683⟩,⟨Z481,(R Z1528 u96 96),(R Z2646 u123 123),Z3883⟩,⟨(R u65 Z834 65),(R u52 Z1811 52),Z2846,Z3974⟩,⟨(R u70 Z1089 70),(R u71 Z2004 71),Z3372,Z4057⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1383,Z2399,Z3742⟩,⟨(R Z602 u5 5),(R u31 Z1550 31),(R Z2722 u61 61),Z3908⟩,⟨Z916,Z1860,(R u120 (R Z2911 u116 116) 120),Z3992⟩,⟨(R u71 Z1142 71),(R u57 Z2083 57),Z3432,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4121,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1246 121),Z2203,Z3564⟩,⟨Z368,(R u31 Z1440 31),(R u57 (R u50 Z2497 50) 57),Z3820⟩,⟨(R u70 Z676 70),Z1715,(R u50 Z2770 50),Z3936⟩,⟨Z985,(R u46 (R u6 Z1925 6) 46),(R u31 Z3231 31),(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4157,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1294 u58 58),(R Z2302 u61 61),Z3619⟩,⟨Z437,(R u32 Z1493 32),(R u52 Z2600 52),Z3866⟩,⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z1775,(R Z2829 u56 56),Z3956⟩,⟨Z1043,(R u7 Z1977 7),Z3322,Z4039⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1371 u95 95) u123 123),(R u46 Z2348 46),Z3707⟩,⟨Z512,(R Z1533 u96 96),(R u52 Z2655 52),Z3896⟩,⟨Z847,Z1827,Z2858,Z3978⟩,⟨(R u70 Z1097 70),(R Z2034 u56 56),Z3378,Z4062⟩⟩,⟨⟨(R u71 Z308 71),(R u32 Z1388 32),Z2421,Z3759⟩,⟨Z612,Z1640,Z2732,Z3912⟩,⟨Z928,(R Z1875 u5 5),(R u121 Z2943 121),Z3996⟩,⟨(R u71 Z1155 71),(R (R Z2141 u44 44) u58 58),Z3439,Z4085⟩⟩⟩,⟨⟨⟨⟨Z35,Z4127,Z35,Z35⟩,(R u121 Z1255 121),(R (R Z2220 u105 105) u123 123),Z3570⟩,⟨(R u1 Z382 1),(R (R Z1477 u95 95) u125 125),(R u121 Z2529 121),Z3833⟩,⟨(R u31 (R u7 Z700 7) 31),(R Z1742 u114 114),(R u120 Z2783 120),Z3942⟩,⟨(R Z1001 u116 116),(R u70 Z1944 70),(R (R (R Z3260 u95 95) u123 123) u125 125),(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4165,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1301,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3635⟩,⟨Z454,Z1500,Z2633,Z3875⟩,⟨(R u1 Z809 1),Z1784,(R u120 Z2836 120),Z3960⟩,⟨(R Z1053 u69 69),(R u71 Z1991 71),Z3333,Z4046⟩⟩,⟨⟨(R u70 Z278 70),Z1375,(R u48 Z2385 48),Z3713⟩,⟨(R Z521 u76 76),(R u32 (R u31 Z1538 31) 32),(R u52 (R u50 Z2662 50) 52),Z3900⟩,⟨(R u50 Z863 50),Z1834,(R u120 Z2895 120),Z3982⟩,⟨(R u70 Z1103 70),(R u57 Z2067 57),Z3385,Z4067⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1393 32),Z2427,Z3775⟩,⟨Z619,Z1661,Z2745,Z3918⟩,⟨Z935,Z1886,Z3097,Z4004⟩,⟨(R Z1186 u56 56),(R (R Z2167 u105 105) u122 122),Z3501,Z4102⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
