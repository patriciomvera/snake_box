import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2475392 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457387) (lf 286725) (lf 286725)) (lf 1333091880732491784) (lf 15503777987) (lf 8389500973)) (node (node (lf 1695879) (lf 16912449541) (lf 1695879) (lf 1695879)) (lf 16040583343) (lf 7449862223) (lf 141303419363537)) (node (node (lf 84122774184073) (lf 126454038577176) (lf 84122774184073) (lf 84122774184073)) (lf 2039991) (lf 1810525) (lf 3219847)) (node (node (lf 14966841503) (lf 138554169589866) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 195719646969892) (lf 3277107))) (node (node (node (lf 73733) (lf 3252619) (lf 73733) (lf 73733)) (lf 129205167038635) (lf 127557309071496) (lf 69826572574827)) (node (node (lf 1812111379) (lf 14227767303) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 16174948557) (lf 3080313)) (node (node (lf 102814874558611) (lf 139649252048936) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487979) (lf 139103053766813) (lf 3244301)) (node (lf 11476967587) (lf 12819292319) (lf 1071983720075411622) (lf 3244349))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (lf 4094009381) (lf 129207314800843) (lf 110621361578709332567638062)) (node (node (lf 46731190509587) (lf 10200743953) (lf 46731190509587) (lf 46731190509587)) (lf 12282388627) (lf 14765695172) (lf 1153060608667254972)) (node (node (lf 4093878293) (lf 131953610063926) (lf 4093878293) (lf 4093878293)) (lf 105015911211163) (lf 14967070879) (lf 3490073)) (node (lf 95119098552483) (lf 2105533) (lf 13355938164705535279146) (lf 3195211))) (node (node (node (lf 1417349) (lf 12080685108) (lf 1417349) (lf 1417349)) (lf 7449485359) (lf 14027432133) (lf 140203773452463)) (node (node (lf 30238247673875) (lf 15704342545) (lf 30238247673875) (lf 30238247673875)) (lf 34638307581975) (lf 1794139) (lf 1153061708313116862)) (node (node (lf 6375612447) (lf 136353669906516) (lf 6375612447) (lf 6375612447)) (lf 11658900734477227884572) (lf 811075) (lf 3211559)) (node (lf 88859811120685952352403462) (lf 15235375299) (lf 1071985919098699946) (lf 3440993)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (lf 8560081976655523119240) (lf 13893165251) (lf 132507057873069)) (node (node (lf 927837191354318982) (lf 1187847) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215841098488869093392) (lf 13893198023) (lf 9445818464107210014928)) (node (node (lf 10805780629) (lf 138548666662936) (lf 10805780629) (lf 10805780629)) (lf 1482921) (lf 6241869853) (lf 3326211)) (node (node (lf 2214830105) (lf 139654083887216) (lf 2214830105) (lf 2214830105)) (lf 69823216705591) (lf 1612349146651181126) (lf 3473717))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (lf 129205167022243) (lf 58829174300739) (lf 62129856897103)) (node (node (lf 3422773267) (lf 15435874311) (lf 3422773267) (lf 3422773267)) (lf 3959873587) (lf 5704933395) (lf 68726792364093)) (node (node (lf 120407194820755) (lf 119858847760436) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051482) (lf 1135028616763637916) (lf 3162383)) (node (lf 12013887651) (lf 105015911309487) (lf 16712016103) (lf 3309887))) (node (node (node (lf 6198790635083801870468) (lf 3473791) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611234469) (lf 5436448843) (lf 132507192090799)) (node (node (lf 46732801187861) (lf 12080021521) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 120960574849172) (lf 210015244632158)) (node (node (lf 10805813403) (lf 116560715481146) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 17114587295) (lf 3277083)) (node (lf 810740302977712260) (lf 4765294659) (lf 131407546245323) (lf 3178833))) (node (node (node (lf 918828892453732484) (lf 14227767301) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243495) (lf 15906611405) (lf 9372026984762365821102)) (node (node (lf 10268893331) (lf 16643981329) (lf 10268893331) (lf 10268893331)) (lf 1396149973036613654) (lf 12765570287955624935450) (lf 17249067261)) (node (node (lf 4228112407) (lf 128657491050586) (lf 4228112407) (lf 4228112407)) (lf 16980091067) (lf 6913024035) (lf 3408169)) (node (lf 127005338427555) (lf 5704818755) (lf 62129722712109) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (lf 58827831861283) (lf 15637995717) (lf 139104396091565)) (node (node (lf 401425) (lf 10201653272) (lf 401425) (lf 401425)) (lf 132503030849709) (lf 16040714439) (lf 9445818463007429755056)) (node (node (lf 50029859676187) (lf 102265856147496) (lf 50029859676187) (lf 50029859676187)) (lf 16711590041) (lf 8389369941) (lf 3482023)) (node (lf 2617548835) (lf 69823216672799) (lf 128108608643271) (lf 3408183))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 12175328513094859710530) (lf 69826438324327)) (node (node (lf 10403094675) (lf 16107044871) (lf 10403094675) (lf 10403094675)) (lf 3959840787) (lf 1744981) (lf 1711436585126035516)) (node (node (lf 981871590655615122) (lf 136351522422836) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559987) (lf 8523604059) (lf 3293455)) (node (lf 29139809902627) (lf 140200551866527) (lf 136905372803241) (lf 3195205))) (node (node (node (lf 368645) (lf 1187845) (lf 368645) (lf 368645)) (lf 12684992677) (lf 5436448837) (lf 140203907735759)) (node (node (lf 117108525670547) (lf 12482723857) (lf 117108525670547) (lf 117108525670547)) (lf 1387141674136125460) (lf 1818774) (lf 1720444884026638398)) (node (node (lf 10805813397) (lf 131953878499386) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 778321) (lf 3490079)) (node (lf 56627600613411) (lf 5570617411) (lf 131407411962059) (lf 3424597))) (node (node (node (lf 385055) (lf 15435874309) (lf 385055) (lf 385055)) (lf 11879702695) (lf 5436465223) (lf 1657386792662171728)) (node (node (lf 12282159251) (lf 17046683665) (lf 12282159251) (lf 12282159251)) (lf 100617327796375) (lf 122610379350171) (lf 141304224751857)) (node (node (lf 10805829787) (lf 139652607492186) (lf 10805829787) (lf 10805829787)) (lf 139100906021037) (lf 15504007331) (lf 3162411)) (node (lf 8486285992611741450374) (lf 14295802051) (lf 68726792478797) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 114362498449544) (lf 1135037413930401964)) (node (node (lf 1450129) (lf 12080701492) (lf 1450129) (lf 1450129)) (lf 16174686381) (lf 7583965263) (lf 203416228479026)) (node (node (lf 10404224882845128286226) (lf 128654135607336) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1116992775226982552) (lf 121510733455565) (lf 3211529)) (node (lf 3422871587) (lf 12819325103) (lf 1071984270166999238) (lf 3359035))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (lf 7315234859) (lf 129206375243971) (lf 69826438324271)) (node (node (lf 12013756563) (lf 16912449543) (lf 12013756563) (lf 12013756563)) (lf 12148170915) (lf 6241820741) (lf 139104127525053)) (node (node (lf 6241361947) (lf 116560447045686) (lf 6241361947) (lf 6241361947)) (lf 103916399648923) (lf 69825364451407) (lf 3277077)) (node (lf 3020234789) (lf 17248542909) (lf 1925227) (lf 3211591))) (node (node (node (lf 9887797121271134814212) (lf 10201636888) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1433647) (lf 14027432139) (lf 131407411994799)) (node (node (lf 117110136348821) (lf 14630469649) (lf 117110136348821) (lf 117110136348821)) (lf 12685058197) (lf 991317) (lf 140203773386943)) (node (node (lf 14832607389) (lf 119860995244116) (lf 14832607389) (lf 14832607389)) (lf 68723570860061) (lf 1585318752055590944) (lf 3391779)) (node (lf 56628540137507) (lf 13624713411) (lf 1071986469458690250) (lf 3440987))) (node (node (node (lf 1433745) (lf 16107044869) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 6375989323) (lf 1657386792527724592)) (node (node (lf 13745439023113) (lf 100065759117336) (lf 13745439023113) (lf 13745439023113)) (lf 12282405017) (lf 122060556427418) (lf 1157564759124410608)) (node (node (lf 12819095707) (lf 138553901154406) (lf 12819095707) (lf 12819095707)) (lf 16980091061) (lf 7315677221) (lf 3309867)) (node (lf 1333091880732508196) (lf 1630279) (lf 7584194605) (lf 3539303))))) (node (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (lf 92919941079177) (lf 1695943) (lf 110016824881924623630434348)) (node (node (lf 1433759) (lf 16912523388) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 14027448523) (lf 141303419347177)) (node (node (lf 10268893333) (lf 128653061865496) (lf 10268893333) (lf 10268893333)) (lf 12282306713) (lf 6241869909) (lf 3227907)) (node (node (lf 1318945) (lf 139653681234026) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 1603340847549022244) (lf 3375413))) (node (node (node (lf 172037) (lf 3375481) (lf 172037) (lf 172037)) (lf 102816082649251) (lf 1663051) (lf 62129856929871)) (node (node (lf 5570207763) (lf 14228185172) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 1080978823360118928) (lf 17249018089)) (node (node (lf 120407060603027) (lf 100067638165556) (lf 120407060603027) (lf 120407060603027)) (lf 34638576115755) (lf 139103053717709) (lf 3260685)) (node (lf 11476983971) (lf 17114325175) (lf 136905372803303) (lf 3277117))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 129207314768067) (lf 132507192090855)) (node (node (lf 46732801122323) (lf 10201735192) (lf 46732801122323) (lf 46732801122323)) (lf 12550824099) (lf 120960574849172) (lf 139104060407996)) (node (node (lf 6241361941) (lf 136351656640566) (lf 6241361941) (lf 6241361941)) (lf 102816351084699) (lf 140202699612367) (lf 3162395)) (node (lf 99517413499043) (lf 2105505) (lf 13355929156955920744490) (lf 3244363))) (node (node (node (lf 1417373) (lf 12214255621) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 14832771277) (lf 9372026984762366017742)) (node (node (lf 30238650343447) (lf 15704662122) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973036711974) (lf 51133398278171) (lf 140203706269886)) (node (node (lf 2080595991) (lf 138552693194836) (lf 2080595991) (lf 2080595991)) (lf 12685107381) (lf 811043) (lf 3227943)) (node (lf 127004935774371) (lf 1017924579749298371) (lf 1941613) (lf 3490145)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 127007486173379) (lf 139104127639757)) (node (node (lf 1187857) (lf 1105937) (lf 1187857) (lf 1187857)) (lf 11216124826914795126800) (lf 14966972619) (lf 8892402629997261095088)) (node (node (lf 10268876937) (lf 139648178307096) (lf 10268876937) (lf 10268876937)) (lf 1482905) (lf 68725718605909) (lf 3350935)) (node (node (lf 10625473221738958618640) (lf 138555109113976) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 69823216705583) (lf 1612349146651181094) (lf 3506485))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (lf 837765199746654370) (lf 58829979639883) (lf 62129856897071)) (node (node (lf 5570256915) (lf 15436144742) (lf 5570256915) (lf 5570256915)) (lf 3691405347) (lf 6107586627) (lf 208915598770268)) (node (node (lf 120409073901723) (lf 126455917625396) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455803985946) (lf 1135028616360984732) (lf 3211535)) (node (lf 15235113123) (lf 105015911309471) (lf 136904835915945) (lf 3350935))) (node (node (node (lf 237585) (lf 3506559) (lf 237585) (lf 237585)) (lf 12684992683) (lf 5167996997) (lf 140203907735783)) (node (node (lf 83417800140907063963435012) (lf 12080783412) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661834789) (lf 120960574849172) (lf 210015244632126)) (node (node (lf 10537361557) (lf 119859250413626) (lf 10537361557) (lf 10537361557)) (lf 846779546229620890) (lf 1144036915530023070) (lf 3375389)) (node (lf 810742502202318980) (lf 5033730115) (lf 131407546245291) (lf 3211601))) (node (node (node (lf 253969) (lf 14228168788) (lf 253969) (lf 253969)) (lf 7449468967) (lf 8707854109071898132676) (lf 9372026984762097385646)) (node (node (lf 10671562903) (lf 16644186232) (lf 10671562903) (lf 10671562903)) (lf 11437260579116744491030) (lf 12765561280206010400794) (lf 141304358969585)) (node (node (lf 6375596055) (lf 131956025983066) (lf 6375596055) (lf 6375596055)) (lf 103916399665325) (lf 7181459523) (lf 3424553)) (node (lf 127005875298467) (lf 5704884293) (lf 8389501035) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 10994520702001000833058) (lf 15638077637) (lf 1135039063399416012)) (node (node (lf 663569) (lf 11274616839) (lf 663569) (lf 663569)) (lf 11879702697) (lf 16040845519) (lf 811091)) (node (node (lf 50031738724379) (lf 116559507521576) (lf 50031738724379) (lf 50031738724379)) (lf 1384601) (lf 8389369933) (lf 3547567)) (node (lf 2885984291) (lf 11732412989545260630046) (lf 128108608643239) (lf 3424567))) (node (node (node (lf 73735) (lf 3375485) (lf 73735) (lf 73735)) (lf 3288703019) (lf 120410416455883) (lf 61030076833871)) (node (node (lf 12013707411) (lf 16107233392) (lf 12013707411) (lf 12013707411)) (lf 92484965266054652776169490) (lf 5704933445) (lf 1711436585126035516)) (node (node (lf 1286173) (lf 138550545711156) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 6376087583) (lf 3326223)) (node (lf 2751766563) (lf 140200551833775) (lf 16175145129) (lf 3227973))) (node (node (node (lf 368669) (lf 1089553) (lf 368669) (lf 368669)) (lf 15906218149) (lf 6241755205) (lf 140203907735727)) (node (node (lf 117110136283283) (lf 12483436602) (lf 117110136283283) (lf 117110136283283)) (lf 1387137825643986964) (lf 1622166) (lf 141304358887647)) (node (node (lf 14832378013) (lf 136351925076026) (lf 14832378013) (lf 14832378013)) (lf 33539064504349) (lf 778273) (lf 3211553)) (node (lf 30239724216359) (lf 5570650179) (lf 131407411962027) (lf 3178841))) (node (node (node (lf 647199) (lf 15436128358) (lf 647199) (lf 647199)) (lf 12819243183) (lf 6376005711) (lf 1657386792662171696)) (node (node (lf 12282224791) (lf 17046839422) (lf 12282224791) (lf 12282224791)) (lf 105015642742935) (lf 121510733373595) (lf 17249050873)) (node (node (lf 10805829783) (lf 128658296356966) (lf 10805829783) (lf 10805829783)) (lf 139100906021021) (lf 15772442819) (lf 3195179)) (node (lf 8486322024707362447494) (lf 117111747289283) (lf 68726792478765) (lf 3408231)))) (node (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 1044949476048404616) (lf 1135039063399170220)) (node (node (lf 1712273) (lf 12214255623) (lf 1712273) (lf 1712273)) (lf 16174686377) (lf 7583965261) (lf 1859763)) (node (node (lf 10404368998033204142098) (lf 131952670539816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 139103053766869) (lf 3227913)) (node (lf 3422904355) (lf 12819325087) (lf 1071984270166999206) (lf 3391803))) (node (node (node (lf 1122439) (lf 3473789) (lf 1122439) (lf 1122439)) (lf 3288703013) (lf 129207314784459) (lf 69826438291535)) (node (node (lf 801725406134829203) (lf 16912539772) (lf 801725406134829203) (lf 801725406134829203)) (lf 12148170899) (lf 5704818709) (lf 140754468831452)) (node (node (lf 2214830101) (lf 119858981978166) (lf 2214830101) (lf 2214830101)) (lf 103916399583387) (lf 69825364451359) (lf 3211543)) (node (lf 3557105701) (lf 1564849) (lf 61030076801067) (lf 3227975))) (node (node (node (lf 1286289) (lf 11274616837) (lf 1286289) (lf 1286289)) (lf 3288719403) (lf 13758980293) (lf 140203773485263)) (node (node (lf 6641530511650192507012) (lf 14630920282) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846776247694688404) (lf 696345) (lf 140754603065566)) (node (node (lf 1302559) (lf 126458065109076) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 1859683) (lf 3522851)) (node (lf 56628540203047) (lf 15235326147) (lf 1071986469458690218) (lf 3318163))) (node (node (node (lf 1695889) (lf 16107217008) (lf 1695889) (lf 1695889)) (lf 16040452267) (lf 7449731147) (lf 132507192107241)) (node (node (lf 2214797333) (lf 102264782405656) (lf 2214797333) (lf 2214797333)) (lf 16711606453) (lf 999920078253801626) (lf 3162371)) (node (node (lf 14966579355) (lf 139653412798566) (lf 14966579355) (lf 14966579355)) (lf 16980091053) (lf 6644342821) (lf 3178801)) (node (lf 10920688686960707141640) (lf 56630151012419) (lf 68727060930637) (lf 3359083))))) (node (node (node (node (node (lf 548871) (lf 3162479) (lf 548871) (lf 548871)) (lf 15637749927) (lf 15503843527) (lf 139104396091627)) (node (node (lf 1695903) (lf 17046683653) (lf 1695903) (lf 1695903)) (lf 62125695688745) (lf 14966989007) (lf 132507057856689)) (node (node (lf 10805780631) (lf 131951596797976) (lf 10805780631) (lf 10805780631)) (lf 16711606441) (lf 6241869901) (lf 3260675)) (node (node (lf 2214846493) (lf 136355548954736) (lf 2214846493) (lf 2214846493)) (lf 34638576148527) (lf 195720318058532) (lf 3391797))) (node (node (node (lf 303109) (lf 3408249) (lf 303109) (lf 303109)) (lf 129204361715875) (lf 58829040083011) (lf 62129856929839)) (node (node (lf 1812127763) (lf 14630469639) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 6107603027) (lf 17181909224)) (node (node (lf 120409073885339) (lf 102266661453876) (lf 120409073885339) (lf 120409073885339)) (lf 34638576115739) (lf 139103053717661) (lf 3293453)) (node (lf 12013854883) (lf 17114325167) (lf 16175145191) (lf 3211583))) (node (node (node (lf 9739988966106397196292) (lf 3408255) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315365933) (lf 981897982156300482) (lf 140203907735787)) (node (node (lf 29139004497941) (lf 11274616849) (lf 29139004497941) (lf 29139004497941)) (lf 12550824083) (lf 14765695124) (lf 2089087)) (node (node (lf 6241624093) (lf 138550679928886) (lf 6241624093) (lf 6241624093)) (lf 855787295844221098) (lf 140202699612319) (lf 3195163)) (node (lf 6641602578041397330052) (lf 1153025970829394080) (lf 13355938164155175485482) (lf 3293515))) (node (node (node (lf 1679517) (lf 12214902838) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 14832738501) (lf 9372026984762366017710)) (node (node (lf 30238650327059) (lf 16107044881) (lf 30238650327059) (lf 30238650327059)) (lf 1396149973036711958) (lf 12765570287955625001034) (lf 141304359002361)) (node (node (lf 4228112411) (lf 139652204838996) (lf 4228112411) (lf 4228112411)) (lf 12685107373) (lf 7181492323) (lf 3309863)) (node (lf 127005338443943) (lf 1613893) (lf 7584194667) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (lf 58827831877675) (lf 15503777987) (lf 139104127639725)) (node (node (lf 139273) (lf 1187975) (lf 139273) (lf 139273)) (lf 11216124826914660876304) (lf 16040714443) (lf 9445818464107209818288)) (node (node (lf 720660063086346376) (lf 98967321215016) (lf 720660063086346376) (lf 720660063086346376)) (lf 2039989) (lf 68725718605901) (lf 3416479)) (node (node (lf 725166411895472272) (lf 139654620758136) (lf 725166411895472272) (lf 725166411895472272)) (lf 69823216705567) (lf 1612345298024710182) (lf 3522869))) (node (node (node (lf 1351813) (lf 3506553) (lf 1351813) (lf 1351813)) (lf 1053937981860438178) (lf 58829979607107) (lf 69826572574799)) (node (node (lf 82814444134824463330082835) (lf 15704342535) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405331) (lf 6107586579) (lf 208915598770236)) (node (node (lf 120409073868947) (lf 128654940913716) (lf 120409073868947) (lf 120409073868947)) (lf 11584825526706189451290) (lf 1826911) (lf 3244303)) (node (lf 8338730055520019054755) (lf 140200551866551) (lf 15638257833) (lf 3547567))) (node (node (node (lf 368657) (lf 3539327) (lf 368657) (lf 368657)) (lf 15906218155) (lf 6241755211) (lf 132507192058063)) (node (node (lf 83418980732527781374738436) (lf 12214255633) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538661834773) (lf 14966907031) (lf 210015244501054)) (node (node (lf 12684861595) (lf 126456320278586) (lf 12684861595) (lf 12684861595)) (lf 855786745484361882) (lf 778333) (lf 3490077)) (node (lf 1368103) (lf 5570601027) (lf 130307900334251) (lf 3227987))) (node (node (node (lf 385041) (lf 14630469637) (lf 385041) (lf 385041)) (lf 7449600047) (lf 1695823) (lf 9372022478413690945710)) (node (node (lf 12282175639) (lf 16912449553) (lf 12282175639) (lf 12282175639)) (lf 12282388631) (lf 12765570287405265141786) (lf 17249067257)) (node (node (lf 6375858207) (lf 136354072559706) (lf 6375858207) (lf 6375858207)) (lf 103916399665309) (lf 15772475619) (lf 3457321)) (node (lf 127005875364007) (lf 11953868503918561476612) (lf 7315742797) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 10994736874783114616866) (lf 15637979273) (lf 1135039063399415980)) (node (node (lf 1187977) (lf 11275395112) (lf 1187977) (lf 1187977)) (lf 16174686383) (lf 8781650092566125297862) (lf 811059)) (node (node (lf 50031738740763) (lf 119858042454056) (lf 50031738740763) (lf 50031738740763)) (lf 2039977) (lf 8389369885) (lf 3383707)) (node (lf 3422855203) (lf 11732696719070832476190) (lf 131407143526567) (lf 3473719))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (lf 3020251173) (lf 129206509478091) (lf 61030076833839)) (node (node (lf 10403111059) (lf 16643981319) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 5704933397) (lf 141304224653533)) (node (node (lf 1946378261) (lf 139650057355316) (lf 1946378261) (lf 1946378261)) (lf 105016045559963) (lf 8523604047) (lf 3424531)) (node (lf 3557072931) (lf 140200551833759) (lf 16712016041) (lf 3342661))) (node (node (node (lf 630813) (lf 1187973) (lf 630813) (lf 630813)) (lf 15906349229) (lf 7315497029) (lf 140203773485287)) (node (node (lf 117108525703317) (lf 14227767313) (lf 117108525703317) (lf 117108525703317)) (lf 11363464594523139899412) (lf 14899789974) (lf 141304358887615)) (node (node (lf 12684861589) (lf 138550948364346) (lf 12684861589) (lf 12684861589)) (lf 68723570860085) (lf 6376005665) (lf 3277089)) (node (lf 56628003282983) (lf 6644392003) (lf 131407411765419) (lf 3359067))) (node (node (node (lf 9961593105864873607174) (lf 15704342533) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 7449747535) (lf 13577312605488510795824)) (node (node (lf 6715326495144419672198) (lf 92369177608216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855784546461073558) (lf 122610245001371) (lf 17249050865)) (node (node (lf 14966595743) (lf 131956831289446) (lf 14966595743) (lf 14966595743)) (lf 12685058221) (lf 15772442787) (lf 3244331)) (node (lf 1384489) (lf 14295867589) (lf 8389533805) (lf 3424615)))) (node (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 127556637982856) (lf 1957999)) (node (node (lf 1204243) (lf 12214919222) (lf 1204243) (lf 1204243)) (lf 8855234388183685070992) (lf 12396716465226540220432) (lf 1851570)) (node (node (lf 102815008792731) (lf 136350717116456) (lf 102815008792731) (lf 102815008792731)) (lf 34638710399019) (lf 121510733455517) (lf 3178765)) (node (lf 6644129827) (lf 17114325179) (lf 1044962122311188646) (lf 3440955))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (lf 4094042157) (lf 120410416439491) (lf 69826438291503)) (node (node (lf 1220629) (lf 17046683655) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 12544200348022960848916) (lf 140754468831420)) (node (node (lf 4093911069) (lf 126456051843126) (lf 4093911069) (lf 4093911069)) (lf 105015911276715) (lf 14967070927) (lf 3227927)) (node (lf 3557138469) (lf 2105535) (lf 13355938164705535475786) (lf 3342663))) (node (node (node (lf 1417361) (lf 11275378728) (lf 1417361) (lf 1417361)) (lf 3288719399) (lf 14832738507) (lf 140203773485231)) (node (node (lf 7822122132367603810436) (lf 15435874321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1499191) (lf 991257) (lf 140754603065534)) (node (node (lf 2214846487) (lf 128657088397396) (lf 2214846487) (lf 2214846487)) (lf 68723570810909) (lf 843875) (lf 3195173)) (node (lf 88858040197222780681601030) (lf 13624729795) (lf 1071986469458493610) (lf 3375457))) (node (node (node (lf 1302663) (lf 16643981317) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 6375989319) (lf 141303419363561)) (node (node (lf 1677893641) (lf 116558433779736) (lf 1677893641) (lf 1677893641)) (lf 1499305) (lf 120960977551514) (lf 3187075)) (node (node (lf 12819095703) (lf 131957099724906) (lf 12819095703) (lf 12819095703)) (lf 16980091037) (lf 195720318304324) (lf 3211569)) (node (lf 1333088032240467976) (lf 1468216364241534982) (lf 68727060930605) (lf 3391851))))) (node (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (lf 15637815465) (lf 1892551) (lf 132507057873101)) (node (node (lf 1695919) (lf 17046741118) (lf 1695919) (lf 1695919)) (lf 62125695672361) (lf 16040730831) (lf 141303419314353)) (node (node (lf 10268893321) (lf 136349643374616) (lf 10268893321) (lf 10268893321)) (lf 16711606425) (lf 8389369947) (lf 3293443)) (node (node (lf 2214846489) (lf 138554572243056) (lf 2214846489) (lf 2214846489)) (lf 34638576148511) (lf 1892455) (lf 3424565))) (node (node (node (lf 565253) (lf 3424633) (lf 565253) (lf 565253)) (lf 129205167055019) (lf 58829979623499) (lf 69826572574823)) (node (node (lf 5570224147) (lf 14630838362) (lf 5570224147) (lf 5570224147)) (lf 3557187603) (lf 5704933443) (lf 2072701)) (node (node (lf 102815008776339) (lf 116560312827956) (lf 102815008776339) (lf 102815008776339)) (lf 11584834534455804051498) (lf 995415378645057692) (lf 3326221)) (node (lf 15235080355) (lf 17114325151) (lf 132506789404841) (lf 3277119))) (node (node (node (lf 11342651529) (lf 3441023) (lf 11342651529) (lf 11342651529)) (lf 11879686315) (lf 1053955576194228418) (lf 132507192090831)) (node (node (lf 46732801155093) (lf 11275477032) (lf 46732801155093) (lf 46732801155093)) (lf 6863008549520194945170) (lf 14295793812) (lf 69826438225983)) (node (node (lf 85837127663781805736280084) (lf 139650191573046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855787295844221082) (lf 17114587343) (lf 3244315)) (node (lf 774711505958748292) (lf 1597507) (lf 131407546245347) (lf 3342667))) (node (node (node (lf 1679533) (lf 12482723845) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 15906480325) (lf 8855513644349823500462)) (node (node (lf 10256524826167014998022) (lf 16107315312) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1396146124410372118) (lf 12765570287955625000986) (lf 141304359002353)) (node (node (lf 6375596059) (lf 126458467762266) (lf 6375596059) (lf 6375596059)) (lf 12685107357) (lf 6913024067) (lf 3375401)) (node (lf 100617059360931) (lf 5167947843) (lf 68727060930667) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (lf 58827831894059) (lf 15503843527) (lf 139104396091597)) (node (node (lf 270353) (lf 10200743943) (lf 270353) (lf 270353)) (lf 11879702701) (lf 14966972615) (lf 9445818464106941382832)) (node (node (lf 1269787) (lf 100066832859176) (lf 1269787) (lf 1269787)) (lf 16711590057) (lf 68725718605853) (lf 3449251)) (node (node (lf 1335331) (lf 139654889193596) (lf 1335331) (lf 1335331)) (lf 69823216672815) (lf 1612349146650951718) (lf 3359031))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (lf 1053944579064422562) (lf 12175256455500821782594) (lf 69826572574767)) (node (node (lf 10134659219) (lf 15704580202) (lf 10134659219) (lf 10134659219)) (lf 3959840803) (lf 12470404363979179180050) (lf 208915598639164)) (node (node (lf 837756402579759250) (lf 131953475846196) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834533905444192282) (lf 6376087631) (lf 3260687)) (node (lf 1351717) (lf 140200551866543) (lf 16712081641) (lf 3178821))) (node (node (node (lf 630801) (lf 1089543) (lf 630801) (lf 630801)) (lf 15906250925) (lf 7315497035) (lf 132507192058031)) (node (node (lf 117108257235091) (lf 12215001142) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674136125476) (lf 1818822) (lf 1720444884026638398)) (node (node (lf 14832345243) (lf 128655343566906) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 6376104017) (lf 3522845)) (node (lf 30239321546787) (lf 5033746499) (lf 130307900137643) (lf 3277139))) (node (node (node (lf 647185) (lf 14630821978) (lf 647185) (lf 647185)) (lf 11879702699) (lf 5436465227) (lf 1974385)) (node (node (lf 10671546515) (lf 16912621692) (lf 10671546515) (lf 10671546515)) (lf 105015642841239) (lf 122610379350219) (lf 17249067249)) (node (node (lf 86441664369572614550798358) (lf 138553095848026) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021045) (lf 15504007363) (lf 3522857)) (node (lf 6715398561535624495238) (lf 13758931139) (lf 7315742765) (lf 3539301)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (lf 10994736881380318609451) (lf 127557309087940) (lf 1080994218401956012)) (node (node (lf 1319057) (lf 12080021511) (lf 1319057) (lf 1319057)) (lf 11879686313) (lf 1712209) (lf 679987)) (node (node (lf 50031738707987) (lf 126455112319016) (lf 50031738707987) (lf 50031738707987)) (lf 2039961) (lf 68725718556701) (lf 3178761)) (node (lf 2886000675) (lf 12819325111) (lf 131407143297191) (lf 3522871))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (lf 4094009387) (lf 120410282221763) (lf 69826438324303)) (node (node (lf 12013723795) (lf 16644104312) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 46734814781461) (lf 141304224522429)) (node (node (lf 4093878299) (lf 102266795671606) (lf 4093878299) (lf 4093878299)) (lf 103916399648939) (lf 8523603999) (lf 3227925)) (node (lf 29140078370853) (lf 1564861) (lf 1117024664621465768) (lf 3162439))) (node (node (node (lf 630829) (lf 10200743941) (lf 630829) (lf 630829)) (lf 8707709976289488486564) (lf 7315628109) (lf 131407411994831)) (node (node (lf 117110136316053) (lf 14228267092) (lf 117110136316053) (lf 117110136316053)) (lf 99517816152213) (lf 14899789974) (lf 141304358756543)) (node (node (lf 14832345237) (lf 139650460008506) (lf 14832345237) (lf 14832345237)) (lf 68723570860077) (lf 761889) (lf 3359011)) (node (lf 56628540153895) (lf 13356277955) (lf 129207851638955) (lf 3391835))) (node (node (node (lf 1302673) (lf 15704563818) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 5302214727) (lf 1657386792661942320)) (node (node (lf 1253401) (lf 98966247473176) (lf 1253401) (lf 1253401)) (lf 1499317) (lf 122060556427466) (lf 17249018097)) (node (node (lf 10671579287) (lf 136354877866086) (lf 10671579287) (lf 10671579287)) (lf 12685058205) (lf 1053968771877191842) (lf 3260715)) (node (lf 26940786663461) (lf 954875284410613892) (lf 7584194637) (lf 3457383)))) (node (node (node (node (lf 873787397950718084) (lf 3539315) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204227498147) (lf 127557309087880) (lf 62129856929895)) (node (node (lf 1543675923) (lf 12482723847) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 16174948559) (lf 2039929)) (node (node (lf 120407194837147) (lf 138549740404776) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399003) (lf 139103053766861) (lf 3195149)) (node (lf 87650737709102135901454371) (lf 12819292335) (lf 1071984270166769830) (lf 3178813))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (lf 7315267629) (lf 129206509461699) (lf 110620845065368920025317422)) (node (node (lf 29138736029715) (lf 17046757502) (lf 29138736029715) (lf 29138736029715)) (lf 12282388643) (lf 121510330671253) (lf 140754468700348)) (node (node (lf 6241394717) (lf 128655075131446) (lf 6241394717) (lf 6241394717)) (lf 105015911276699) (lf 17114587355) (lf 3277079)) (node (lf 88253503491431971867082756) (lf 17248542897) (lf 13355938164705535475754) (lf 3162443))) (node (node (node (lf 1679505) (lf 12080021509) (lf 1679505) (lf 1679505)) (lf 4228259887) (lf 15906480331) (lf 140203773452495)) (node (node (lf 1237015) (lf 15436226662) (lf 1237015) (lf 1237015)) (lf 34638307680295) (lf 189124053729304) (lf 140754602934462)) (node (node (lf 4228128799) (lf 131955623329876) (lf 4228128799) (lf 4228128799)) (lf 11658617006051033448476) (lf 876643) (lf 3227941)) (node (lf 88859811084653856798556166) (lf 15235342531) (lf 1062978719843958954) (lf 3408225))) (node (node (node (lf 1433735) (lf 16644087928) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 7449731143) (lf 132507192074417)) (node (node (lf 10330320810210796666888) (lf 119856968712216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1499289) (lf 122060489179290) (lf 3195139)) (node (node (lf 14966579351) (lf 136355146301546) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 195720318304292) (lf 3309873)) (node (lf 1333091880732508168) (lf 1630403) (lf 8389501005) (lf 3441003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52c097807700d1 0x131a4c8c02b0162 0x34c263499381ae 0x265e07684d2932b) (w 0x26661ed83d90bb1 0x1aac4cdc70f1071 0x267e3958074933b 0x20c439549a18e02)) (q (w 0x268e00580750dfe 0x133a4d2c1d903b6 0xe2436549a7880e 0xadc1b183469353) (w 0x26b62a184f69357 0x182c03449af8882 0x20bc3e4460b8c1a 0x210c3c749b18f7e))) (q (q (w 0xb8c4dac8231367 0x1bec417871c936f 0x7a4dcc00b00b2 0x177a4ddc5730aea) (w 0x2a4dec5730886 0x187c2c546fb8df6 0x2706380871e937f 0x271639589c380b2)) (q (w 0x178412a845f00d1 0xb1400f49c78bb6 0xdcc30549c98586 0x273628f80689397) (w 0x1a724e7c6ff0015 0x75c17149d18ada 0x275638887ec93a7 0x13e24ebc82b0afa)))) (q (q (q (w 0x20543fb49d9825a 0x277641b882493b7 0x1b9c36d49df8fd2 0x8641a449e18ca2) (w 0x279619c84f893c7 0x13f24f3c45f0d75 0x93403449e988be 0x157c2e249eb88be)) (q (w 0x27be2b8801e93db 0x2224f8c6eb0db5 0x210c3fd49f38502 0x16f24fac8330ff7) (w 0x17824fbc55f0bd6 0x17942df49f98c86 0x8a42f049fb8abe 0x1984248808893fb))) (q (q (w 0x27ce24889f293ff 0x28063df882f0f5d 0x2a501c25b0425 0x281638086ff0ac2) (w 0x1624f3c45d13cd 0x15fa503c5fb0bfa 0x210c3f84a098aba 0x1634506c7831417)) (q (w 0x283e15081d705a6 0x28461518355059d 0x134a3bbc8090eed 0xde435e4a13880e) (w 0x1e1250bc6e9142b 0x20843dd49dd93ba 0x286641488468f77 0x217a50dc6930b01))))) (q (q (q (q (w 0x134a50ec30d05a6 0x8c1694a1f87f2 0x288e1518a21804a 0x1e62512c6e90d75) (w 0x289e19387998e2a 0x16023b1c8210ec5 0x1c343f48a298aba 0x141c3574a2b904a)) (q (w 0x28be29f84d6945b 0x2102518ca0b1045 0x28d64118a339086 0xb4a51bc9d50f11) (w 0x28e641288370f0a 0x1e3251dc37b00d1 0x110c27f478d8e26 0x28fe30e859a947b))) (q (q (w 0x1fca520c5310d99 0x1fa42c58a438e1a 0x291e1ce89aa948b 0x1aea524c8371069) (w 0x20c439d4a4b8a46 0x7f442d4a4d8e8a 0x294622084fe949f 0x210c40b4a538a7a)) (q (w 0x1db252ac6990f06 0x276c2c54a578e22 0x20343394a599056 0x1b3252dc8410e2a) (w 0xe4a52ec7151082 0x1e0a52fc6c904da 0x17d45044a5d94ba 0xaf41b4834694c3)))) (q (q (q (w 0x1d16418874494c7 0x299603a811b0e56 0x299e36684810d95 0x1a82534c4dd10f9) (w 0x216a535c70f104e 0x29b643885b503ae 0x1c54537c8230d41 0x20bc3a14a719082)) (q (w 0x29ce53886cc8e87 0x29b253ac70f104d 0x1302536c6a51426 0x16bc3524a7787ea) (w 0x29ee50c86ca94f3 0x216a3a0c7e50e81 0x101c43881d7062a 0x26cc3b34a7d89a6))) (q (q (w 0x216c15081fd05c6 0x84186831510be 0x18440344a7f804a 0x2a0e41b87e89503) (w 0x29b626e8a6d10f9 0x1e12542ca710d91 0x28e43504a87906e 0x940118a1c9473)) (q (w 0x8418a8a4e943b 0x1e7c1b04a4f804a 0x11d623a86c89513 0x1a92545c3f90b11) (w 0x9f40444a8d8b46 0x2a462038598951f 0x151c549c65f0db5 0xaf41d68346952b)))))) (q (q (q (q (q (w 0x1574313858a952f 0x2a6e2ae858c9533 0x189c54ec55d0b11 0x2a864cd8786953f) (w 0x28a2540c60f1501 0x1602551c027004a 0x2a9642087150fce 0x1f9a553caa10d5d)) (q (w 0x20a43b54aa99466 0x2aae31d86c88ed7 0xc044318a7d0b1d 0x1b24423870f0fea) (w 0x21c41fc852d0c4e 0x21e450984d309a2 0x29f637686f7110a 0x37c53e8a6d14fd))) (q (q (w 0x1c343c28a1c94db 0x29b41708a4f0ed2 0x217c18088630542 0x1c4c3b742e1861a) (w 0x1dbe1bc86be8e27 0x29bc38a87f11535 0xb861708a68943b 0xb4a527c12d0699)) (q (w 0x17d43554a698542 0x29be551887094db 0x176a53ec12d09fd 0xd541944a7f8d36) (w 0x1d43858732955b 0x11d623984748e17 0x1e9a399c5f50d59 0xe4c3d3c72f1012)))) (q (q (q (w 0x282c3f34aaf80ea 0x2ace42187e69563 0x20ca55ac8390d55 0x2ae63558ab79466) (w 0x189c38a88410da1 0x15b42cc4abb8fce 0x2afe41286a0957b 0x17ac43a4ac18e1a)) (q (w 0x1e1656087849587 0x1662560c61d1509 0x178c2c24ac58c9a 0x2b2641586a0958f) (w 0x16623b6c76d0e22 0xe8c36f4acb880a 0x194424f868e959b 0x273629089cc959f))) (q (q (w 0x5ce0b9817d0789 0x2732568c53112d9 0x2b4e35d86bd06f6 0x1a456ac37d0d7d) (w 0x2b4c308860f139a 0x26c30c869095af 0xfda56cc05d00be 0x193c0f74adb88ca)) (q (w 0x7420685990b3a 0x1934079808895bb 0x2b742cc84d70c9e 0x103c5624adf881a) (w 0x1b7c1d389f2958b 0xdf451d4ae18db6 0x2b8e05b80f49477 0x1afc35e85251501))))) (q (q (q (q (w 0x28ec3078a4a95cb 0xfda525c6f515ca 0x1efa573c3d908b6 0x28dc2bf47bf905e) (w 0x10b421389b895d3 0x139c2728113022e 0x202a575c20d0422 0x1d431f87310fb6)) (q (w 0x2bbe4ce87ea95db 0x31c1684af18afa 0x2bd62f586aa95e7 0x1c7a37dc6fd0df5) (w 0xe741e246fd9342 0x26764ce88269343 0x16257bc68b11cd 0x14b427c471d8e3a))) (q (q (w 0x2bee2d6859895f3 0x10ba57ec0c505a1 0x113e2e285bf089e 0x1d22e2c2a105c9) (w 0xfa44e749c5938a 0x20c437f47018e02 0x273e2f2857c8dff 0x29ec3c94aff8abe)) (q (w 0x17ac3564b0185c6 0x17b41f5857c9607 0x75c2c64b058abe 0x2c262f186c2960f) (w 0x1aaa585c3e50991 0x18c42c54b0d8a22 0xf141b488d2961f 0x1faa588c3830712)))) (q (q (q (w 0x7dc339499b9336 0x2c5615482e49627 0x162258bc99b1605 0x1f9c2bf4b198c62) (w 0x2c7642087151637 0x13fa58fc5770d39 0x157c2bf4b21888e 0x1c343f4857e9647)) (q (w 0x2c743644b25904a 0x7ac2ce4b278c42 0x2cae0f585a09653 0x1b32596c301119d) (w 0x17945934b2f8706 0x18843644b278abe 0x2cce30e85889663 0x26432286050d19))) (q (q (w 0xf842224b358136 0x17c2ee85db09de 0x6ac34e43e180f6 0xccc11581a9166f) (w 0x1b6c35e86bb07c2 0xcce03c805d0dba 0x10621f0c1bb05a5 0x2cee1f28b3987f2)) (q (w 0x6ec5144b3d8b1a 0x27ba5a0c3e5167f 0x27be44688550ade 0x2d0e00c801b0aed) (w 0x205e38a88170d31 0x2d162ae81d90b15 0x2d1e02f805b0a55 0x211c5a4c8290fe9))))))) (q (q (q (q (q (q (w 0x2d3641487929697 0x290c40c4b4f908e 0x290e0eb86990b16 0x15745a8c1d70b15) (w 0xb4a5a9c5b5118e 0x1bcc3524b55818e 0x208c35088eb16a6 0x1c3c3fa88410e2a)) (q (w 0x2d5e31386c9108e 0x107a5acc4db1185 0x26c04a84070b52 0x2d5c5aec8df16b7) (w 0x2d7e26c88ea96af 0x178c2be4b5796ae 0x235c2968b5696c3 0x2a2c20f4b5791e6))) (q (q (w 0x2c9a5b1c09b012a 0x162c46385e51626 0x20343fa8b630b6a 0x210442387150e1e) (w 0x2d8e31385650d92 0x178434e82bd0455 0x1e402e801d0ae6 0x1c3c42386c896cb)) (q (w 0xfe42c48b678fea 0x15745b283f70832 0x19ac3138b6311c6 0x17c42a8b5b11be) (w 0x26c04a807b00f2 0x2d7c479866f0a5a 0x13bc5ab88cf11ae 0x2d1c02f805b0a4e)))) (q (q (q (w 0x2d7e3788a7896af 0x1a3a5b1c4d911d6 0x26c04c86f10b46 0x1a3c35a868a96cb) (w 0xd325b4c09b0132 0x2d8c4734b6b8ba6 0x2d5e5a388d716ae 0x16c5ab853f0a4d)) (q (w 0x2cec2c04b5780be 0x1c443f887ed0b12 0xb3c3c187890e2a 0x26c04a88c70376) (w 0x232c15185b311be 0xde42b2869111a6 0x237c1a786b906d2 0x187436c864b078a))) (q (q (w 0x238c04d8099012e 0x17c29486e7166a 0x15f25b1c53f00b6 0x1c443f387f7167a) (w 0xb8c3c787950e2a 0x26c04a88c703ae 0x1e56154855f0b66 0x237a59ecab30f1d)) (q (w 0x233c46987950b4a 0x178c1c183a3073a 0x2d8c5b4868d0dba 0x2cd4471809b0132) (w 0x14fc02d85290dce 0x6ec504479580be 0x2d8e5a1869c966b 0xb6a5b4c3e5098d))))) (q (q (q (q (w 0x187436e4b6d81a6 0x1fc4171858b0706 0x2b1c35e4b6f8f1e 0x2dc605e8b68958f) (w 0xccc599c3f91665 0x17941f288e30832 0x6ec59a85810bc6 0x1574372809b012a)) (q (w 0x1fb43c187150fe2 0x232a199c7890e22 0x1af2199c333061a 0xa8416747118bc6) (w 0xc041e288cf069e 0x1b9404c80970db2 0x2acc59a47ed9196 0x75c15085e316de))) (q (q (w 0xc041db88cf0d7a 0x1b74559c55d0dca 0xc3446581bb0fda 0x237c37288e70666) (w 0x16d4463433396b6 0xcce37286a50666 0x16da3f6c57513f9 0x2dce2038b6f8626)) (q (w 0xe0c35a86b90789 0xa7c0d482e50bbe 0x2bfc47185750d3a 0xf941f8801f088a) (w 0x134c20c80df01d2 0x1ec446885516e6 0x26c04c8097012a 0x208c38a878f119e)))) (q (q (q (w 0x1a84412870d0fd2 0x14fc294833311d6 0x239c5ab805b00be 0x137446147e98f2a) (w 0xccc47587e916e7 0x16c02f853f0a52 0x4345b947e98f2a 0x108420f84bf099a)) (q (w 0x23ac04d8097012a 0x17c29f85290666 0x4363ca8b5700b6 0x16225bac30316e5) (w 0x16da5bbc61f0aca 0x27bc2db4b79880e 0x134c07882ed0d3a 0x4343f48b7516f2))) (q (q (w 0x14fc294833311d6 0x4363ca805b00be 0x1ec03b851b0a95 0x29ac41c42ed96ae) (w 0x1a823cac6af0667 0xbfc5b947e9933a 0x1b22535c30111d6 0x2dd63558b57956e)) (q (w 0x8b25bccab70d5d 0xd2434d82c30bb2 0xe242f188d3068e 0x1b2436686ab0c3a) (w 0x1c543868841106a 0x1e402e8823104a 0x14041de83c10d42 0xbb447788f30a5a)))))) (q (q (q (q (q (w 0x13c42778a6b119e 0x43403d80770a96 0x2df615b834696f7 0x15b42cd89fd03dd) (w 0xe2447188df11a6 0x1b34598861d0c4e 0x233c03c888d0d92 0x1c544198a6c93fb)) (q (w 0x1a8c18a89fd1082 0x23cc47786f711ce 0x2036421880c93fb 0x23aa5bfc6711082) (w 0x152c2778b7b13fa 0x14b4280807b00ee 0x27f6535810d05da 0x223408180af01e9))) (q (q (w 0x282c4194b7b80ee 0x17d431386ab16a6 0x16bc5ad88e711be 0x2e0e35288cf1703) (w 0x2672583c55d160d 0x1a324cec6a10bea 0x1b24355861d0bc6 0x1c543868841106a)) (q (w 0x2643508823104a 0x267447348418136 0x14045c188eb1082 0xbb447788f30a5a) (w 0x4364fe8a6b021a 0xbb638688350d55 0x1c3647186450d19 0x1fc438a88330d55)))) (q (q (q (w 0x27f604c8ad89083 0x230a535c3550d5d 0x2a9c1674ad98616 0x2e0e2e9822c954f) (w 0x21544f789bb0ccd 0x2e1603d8079111a 0x23aa5c3c5f50af9 0x1bbc37688e7133a)) (q (w 0x1ade28086b711de 0x239c5c4c5011339 0xd0c27f4b8b91de 0x235a5c6c443137a) (w 0x2e4628d8b8f89b2 0x16241fc83f107c5 0x1c543f888df0aba 0x175432a86a11046))) (q (q (w 0x149c0988349045a 0x17402d8b8b1722 0x1adc03c807700be 0x1a6c08686e30c3a) (w 0xb0c44688551392 0x1a725c5c8eb058a 0x1a725c2c12d170a 0x2e1409880191706)) (q (w 0x1b8c5c58345068e 0x1e403b805d00b6 0x1bb437786b7021a 0x162459d857c8d6f) (w 0x1c5438787f10fd6 0x25435588331072 0x238c30f85e70136 0x1c3e2ad89ef11be))))) (q (q (q (q (w 0x1c5600d812d1641 0x140403d805f0e1e 0x2bd4471470f821a 0x2e0e05e84c69677) (w 0x1aaa35bc39d0d6d 0x1f943f14b858bce 0x2e2e3748acc8fc7 0x2e4e3668b4f05c9)) (q (w 0x1d25cac3890552 0x1794591472d8e5a 0x2e664e4822a972f 0x166a409c8151025) (w 0x17c29441e383c6 0x2e763798b9b80b6 0x1a643648a191035 0x2e7e2ae86271433))) (q (q (w 0x2c4604c80971621 0xb945d0c0df09a1 0x1b3442388290f26 0xc0446782a11622) (w 0x236c298830d1196 0x237c31888e29747 0x18743468b650c0a 0x2cb25b2c09b0132)) (q (w 0x4345d14b119622 0x1af2596cb9b173a 0x195430b8ba3876e 0x233a5d2c05d00be) (w 0x2cd446582fb16a6 0x16d446387eb0fea 0xc3455988ca85f7 0x237c35285b5118e)))) (q (q (q (w 0x2ace36d86df174a 0x1b6c559867b1745 0x2cb447986df0d4a 0x19ee5cd810d173a) (w 0x18c4346860511c5 0x2ace04d80990c3a 0x1624596c3f9099d 0x211c41487f516a7)) (q (w 0x14c45598b9d8d92 0x20543fb8b529567 0x157408686a11056 0x1a725d1c67b11d6) (w 0x18745d14ba5858e 0x43455988f30db6 0x237c2ae8b9b11b6 0x2acc37a8b9a9567))) (q (q (w 0x2e72559c10d134e 0x269c46f855d0c4e 0x1ba436d4b9d8a62 0x1fdc2c4861d1747) (w 0x1574350882b102a 0x2e7447984cf07f2 0x19ec4758ab311ce 0x19ee08688db1736)) (q (w 0x43433d89a711bd 0x2b8c05a83468cf7 0x2ace03b888d01ea 0x13425cdcb910cf5) (w 0x2e244774b9d821a 0x3b45b94b899736 0x2e40974ba789a2 0x2eae03b805b1753)))))))) (q (q (q (q (q (q (q (w 0x188446f856d11c5 0x175c1a64bad8c4e 0x13fc2eb834a975f 0x2ece2fa86709763) (w 0x239c5dac6ef0db5 0x2c825dbc10d1712 0x2cea5dcc01b016a 0x20dc41a8bb70c8a)) (q (w 0x239c28086a1104a 0x19ec5c888ef1712 0x110c0d48b989677 0x2e4634e85d90bb6) (w 0x1e525ccc7ad0f2d 0xc244654bb7869e 0xb940eb82a1118e 0x208c421878f05d2))) (q (q (w 0xba646f88cf0d42 0xba617480df1739 0x231c26b83131565 0x162c2c481d707f2) (w 0x12742ac478f919e 0x1c7c3e48059027a 0x1cac3948831105e 0x1e3c31d86c700ea)) (q (w 0x22c428855d0bfe 0xe3c1c883831112 0xd3c467838911a6 0x1f8435586af048a) (w 0x205441488350fee 0x20944158827106e 0x140446f82e90d42 0x23cc4778b89021a)))) (q (q (q (w 0x4344d3408b9676 0x4345d3408b8116 0x2a7a045cb9b0116 0x2c82174c5f51082) (w 0x23aa3c7c9bb07be 0x13fa3f0c08b0602 0x1c541a6869d0bae 0x209e1c1838911a6)) (q (w 0x1744420c6ed0db5 0x214634e8bb909fe 0x2226045830d11d5 0x214626880b510a1) (w 0x209e03d805f104d 0x187438a8bb11721 0x1b2c46985e3069e 0x213453586ab0d5e))) (q (q (w 0x1e5c41b87ad106a 0x23cc41382e50f22 0x17c07a80b510a2 0x17442a888d00f6) (w 0x134406f807900ee 0x1e5e46788cb0542 0x2a323c7c78f0d39 0x187417d48278dee)) (q (w 0x43435b86a50db6 0x2bda17dc08b11d6 0x23cc3368b810e1e 0x1aac41c882905f6) (w 0x237c47186190bd6 0x1e3c4f789bb025e 0x17c3cb80e90d3a 0x16c42a888d00f6))))) (q (q (q (q (w 0x26403c807700ba 0x134444484cf0136 0x23bc3f088cf021a 0x140433d808b11d6) (w 0xf5c5bd84c680b7 0x133c42a888d1392 0xb9202ec10d09a2 0x233c15082fb8712)) (q (w 0x29ac41c88290f26 0x1bb436f466d91a6 0x23cc2e283830d6f 0x20e441487930cda) (w 0x16c02e88d314d6 0x37c5a388891196 0x23ac086850109a2 0x1f8446788ef0116))) (q (q (w 0x237c0dd8a0e80b7 0x2ee434e855b0ada 0x3d457188c7018e 0x232c18b83151186) (w 0x223403d805f061a 0x146c46b88cf00ee 0x16c26783f909a2 0x43433d808b11d6)) (q (w 0x1741838b5880bb 0x23ac02d851b11ae 0x1faa02dc67b0116 0xaf434e405d9052) (w 0x19c4176880e8117 0xbb632a86da821b 0x2e1a183c8290fa1 0x1b9436d466d8aba)))) (q (q (q (w 0x1c3e15182ce8cf7 0x1b8a3c7c82f1009 0xbc2644793873a 0x55454047978056) (w 0x2ac42be47d18056 0xf6422347e18b12 0x201651b82ce8fd7 0x25ca394c82f0e51)) (q (w 0x222428c55d0abe 0x201459a4855916e 0x152436f48058376 0xda435f4889876a) (w 0xa8c1508936911b 0x26ee0be84d091c7 0x27be2a489c98dbe 0x2ac6015802f098d))) (q (q (w 0x1bac53c4ab395ca 0x194c1d786dc95cb 0x2a3e01f8a8e95ef 0x129459dc8190d31) (w 0x148c0344b47906e 0x27741674b598a4a 0x29ee53d87f49703 0x26a2594c5711651)) (q (w 0x6042684b7f96fe 0x279c0344b8982fa 0x13e427b8255029a 0x2e6e28d86bf1723) (w 0x2e7603280630c2d 0xca25d3c1eb05e9 0x162a5d8c2a90712 0xfb23fac8290fea)))))) (q (q (q (q (q (w 0x2ee62bf85850ac2 0x18523dbc82f0f6d 0x271a309c61300ce 0x18561a68345029a) (w 0x2eee3568a49101d 0x257a5dec55d0b15 0x10fc1f14bbf8bea 0x2f0e26e88fc9783)) (q (w 0x6323f8c80d0fe1 0x1b8a406c1710292 0x141c4ce4bc58a7e 0x2f261ff84ce978f) (w 0x1b245e5c52d099d 0xd125e7c3f9179b 0x14b43644bd1856e 0x2f561ff84d297a7))) (q (q (w 0x1b225ebc2290689 0x2f6e2988bd98c62 0x18ac03a87a70729 0x9241a247a78c52) (w 0x2f7e28386aa97bb 0x2f860d281a30689 0x1ec25f1c3690d79 0xc4c5e147b19062)) (q (w 0x2af25f2c31512c2 0x20843d94abd880e 0x1641f687210f67 0x29fe53f834497cf) (w 0x162434c83d107f9 0x209441b88190aba 0x1fde41588150fee 0xa2402c89c10ef9)))) (q (q (q (w 0x27062838b849033 0x162237fc6ff0015 0x156c34e4be987a2 0x2eee5dd867097d7) (w 0x1ab25f6c50712b1 0x20d43994bef8bce 0x1f6c3924835906e 0xd74168472580b2)) (q (w 0x1bf45034bf1818a 0x2fce29b86cc940f 0x9ac1714bf58722 0x144c02c4bf784da) (w 0x1ab4355835d06b6 0x2fee1ae86ae97f3 0x9341164bfd8a2a 0x300621a85d897ff))) (q (q (w 0x281e5fa8bfd140d 0x2fe2394c72900e9 0x18bc5038bf50dfa 0x8841a246fd8c5a) (w 0x181c3048068940f 0x30160bd83469807 0x2fe42f985f100b1 0x1d439588310e3e)) (q (w 0x1ff22f9cbfd0c6e 0x20a43c3471f906e 0x1e1e101841a8e57 0x12523fec8151001) (w 0x195c2ec48018882 0x1af240ac4410ada 0x103c2d04bf98c0a 0x302622085de980f))))) (q (q (q (q (w 0x2b9a605c44109ed 0x116c3f54ae7805e 0x203604b880c8fd7 0x7220e2c02d0389) (w 0xb40e341c9805a 0xfde01783f6838f 0x72a0f8c03f03e1 0xfc0f7402d805a)) (q (w 0x7be01f81f28397 0x27ca07ac03d01e9 0x25c0c641f38082 0x27ce1198a02831b) (w 0xa72024c03b0091 0xac06e429d8132 0xae01580da81bb 0x2b8a06dc09b0945))) (q (q (w 0xbc56d44a3807a 0x280e3798be2805f 0x1272065c0230195 0x84022449d8126) (w 0xfb601383ec808b 0x7821fec03907f9 0xdc0ee41e1806e 0x77e01b81de83bb)) (q (w 0xa220dfc025037d 0x8c06642898122 0x23e047818a819b 0x27e20c5c0910519) (w 0x244145428d8ada 0x39e01a80e68517 0x2e9a4fcc04113fd 0x1bd456b49ff857e)))) (q (q (q (w 0x2b6e0208ae095af 0x2692570c0b916c5 0x5c56e49a5806e 0x2b7e00b8ade95bb) (w 0x1e9a3f0c55d0fc1 0x1c0c00547a78c4e 0x1c16382800a8e07 0x2a383c7070015)) (q (w 0x1c8c02c400b8e12 0x1c8639080588e13 0x1d202cc72700b1 0x1cc403a47238e5e) (w 0x2b639a80ac80eb 0x51a393c74d028d 0x1d2c0a3472f8e9e 0x5be3a8816e828f))) (q (q (w 0x67a398c757033d 0x1d640cf47358eb6 0xace3c082b2833f 0x12ba3a5c7cd095d) (w 0x207434c44af8f9e 0x1d3e40d86988e9b 0x1c9a34cc81f0d31 0x1f940b747278fca)) (q (w 0x1cbe3d6872e82df 0x1f5239ac7ad0e69 0x210c39847519086 0x1d5e41b879a8e63) (w 0x67a3acc8370fad 0x20dc59d419f906e 0x2b641480ac8eb7 0x1dc23a7c8290e9d))))))) (q (q (q (q (q (q (w 0x20c43ae4771905e 0x1dce41887728ebb 0x1c6a3c0c8310f81 0x208439b471b9042) (w 0x1cf6410873c8e6f 0x1c0a3afc8210ebd 0x20843a547039042 0x1c1640487048e97)) (q (w 0x1c8a384c8090e11 0x1f6c3e247239012 0x1c1e3ed87068f37 0x2a03ac7db00e9) (w 0x1eac02c400b8f56 0xf601e801e80b3 0x7a040c081003d 0xec00f40318062))) (q (q (w 0xfe01f801e8077 0x7a020c041003d 0x1fc00f407d80fa 0x1eae445801e80ff) (w 0x7a3d6c8a7003d 0x22ac00f47c1912a 0x1f36448801e8f8b 0x7a3e7c899003d)) (q (w 0x22fc00f47d5915e 0x1f6e45b801e8faf 0x7a3f2c8bb003d 0x228c00f4809913a) (w 0x7e459801e9037 0x222009c0130111 0x5c0444015802a 0x2340198044802f)))) (q (q (q (w 0x1260148048808b 0xea018c84f0061 0x214c3d540298052 0x2261cb8a628077) (w 0x1f023d5c86f0f59 0x21cc3e247ad90ba 0x1f1642c87cc8f83 0x1f523e6c8610f9d)) (q (w 0x221c3eb47cf90ee 0x1f5e43f87da8fab 0x20223edc8830fc9 0x21ac40d47e590ca) (w 0x7e43d801e9013 0x2b7a40dc56f15b9 0x6e4504481d8ade 0x71612481c4903f))) (q (q (w 0x20862ec824d0bc1 0x1194277851d00d2 0x2842414c4c7098a 0x6840e2482f8376) (w 0x1764410861a838b 0x10401f85a09063 0x210e032812e906f 0x20bc43bcaa10d59)) (q (w 0x20c243dc3550bea 0x1a72441c3d907e6 0x55c260488b8576 0x14a42604891898e) (w 0x4bc27e48959122 0x22762b785989133 0x1a72451c3f10831 0xae434e48a78ae6))))) (q (q (q (q (w 0x251a457c5751157 0x22ce490897b160e 0x25f245bc3890d99 0x15f245dc5f50bd6) (w 0x17ac2be48bf8abe 0x260a56ec85114c7 0x5ec0974adf917e 0x2c1e30f85bc95c7)) (q (w 0x22dc4a08b31127d 0x2d8e2f589829677 0x15945874adf95be 0x23ec45b88f8961f) (w 0x15bc2b8803c974f 0x134a606c5b71426 0x8aa607c041007a 0x122c608c5e11042))) (q (q (w 0x300c2ec4c13810e 0x8a460185da982b 0x254c45b898c982f 0x7a42d04c199286) (w 0x30760ba818c9837 0x24fa60fc50712e1 0x2e9c4854c218bd6 0x126c24c89c4974f)) (q (w 0x185611486149847 0xf7e60783df09a5 0x3096242848f083d 0x309e2a38549002d) (w 0x1772614c50712d9 0xaa41714c2b8436 0x30be3a2899e985b 0x1d6a618c0c707c1)))) (q (q (q (w 0x15744ad4c338aba 0x30de2ae8a42986b 0x30e604787090ea9 0x30ee45b875b1089) (w 0x182a39ec73d0e59 0x30f635d86bf06fa 0x46261fc31711f9 0x2bac2df4c2f985e)) (q (w 0xb8a620c7510ff6 0x543d54c439732 0x1eae46d80170026 0x182c622ca3b0d79) (w 0x30f42928523188f 0x312e2d486a49893 0x24fc43288cf1891 0x31244c14c4d8712))) (q (q (w 0x1c82627c88711e6 0x45c4dc4c518e6e 0x24bc2d1892a98a7 0x31563648b310c62) (w 0x1ce262bc3171215 0x25fa62cc0cd0e0a 0x316e43f88eb1892 0x271262eca4b1309)) (q (w 0xd4c62fc38d0716 0x1b2431b85ed0bde 0x31244b94c618d9a 0x2862439c87311be) (w 0x274a50cc5650c62 0x2d3c6164c638712 0x2d3e45b838903ae 0xc044914c65928a)))))) (q (q (q (q (q (w 0x1c72634c8b718cf 0x44c2188c6b8f7e 0x28642b3844908de 0x28663a784e509ce) (w 0x1c0c38783530e41 0xa8c51081d103ee 0x75c5874c6d806e 0x1ede3db87ae98df)) (q (w 0x31c61a881b7059d 0x2a44249817f0a95 0x2a12639c9a71426 0x7444d14c758c62) (w 0x12ac3ad4c7783aa 0x134263dc56b18f3 0x2da42c04c7d81da 0xb4c62780bd0abe))) (q (q (w 0x1a844128a83150e 0x31fe15189210376 0x2a1c2c08b7105a5 0xc044a34b719506) (w 0x25ec30f858b03ae 0x1fcc2d785a91312 0xa8c0dd855f16e2 0x31fc4c68c4f0d4a)) (q (w 0x313e49a898f1242 0x20942af81bb16e1 0x2dc263fc2a30d42 0x32060dd855f0546) (w 0x317643f88eb18b9 0x1a32641c28b0401 0x22a44e24c858532 0x29e44ba4c8791ba)))) (q (q (q (w 0x1b243188c5d1896 0x6ec5938c81108a 0x269c4b34c5d98fe 0x2dc43f98b1918ff) (w 0x157c0dd84cf07f2 0xa8c62e852d0a62 0x15fc630870e98bb 0x208c5418a871466)) (q (w 0x6ec2af86a1104a 0x25e41808c6498c3 0x261c630898b151a 0x220447688b9164e) (w 0x25bc2988c658376 0x31d262ecc4f18ba 0x28d445b4c818a62 0x284a51ac90f0d42))) (q (q (w 0x137447a8c8981da 0x14c46408917146a 0x3206180890e946b 0xfe426980df05f6) (w 0x211c5a68b490b12 0x157c15186310d92 0x322c62589169917 0x24542988a35123a)) (q (w 0x246251acc4f18ba 0x247c463885d1892 0xc046264c5d946a 0xa8c5b888450d9a) (w 0x313662d855d0376 0x262c645c3011289 0x21ca626cb4f189a 0x25e2439cc5b1896))))) (q (q (q (q (w 0x21cc4c58c8d9896 0x31244b44873989a 0x14c443788db12de 0x200a439c87310df) (w 0x2dc246dc60300b2 0x2b1a647c1bb0aba 0x2f454184c707ca 0xb3c1a78a8705a6)) (q (w 0x139a563c1bb150e 0x13145b885010d26 0x2a1c16980bd0eb2 0x267c22a89c29923) (w 0x32444b74c938b02 0x28cc366831f158e 0x209454382cf1046 0x21bc0dd82a30d42))) (q (q (w 0x313c51a8c5d10e6 0x134c203892a90df 0xb9461680df03ae 0xc0449182a90712) (w 0x1a9462a8847169a 0x12b438148738a62 0x2cc4525892e946b 0x232c43088231466)) (q (w 0x243443989310d42 0x312449648738a62 0x232c499892910e6 0x2186627886f10c2) (w 0x23d2437c52d1741 0x21ce489831709b6 0x21cc563c4d91239 0x1c442bf48739226)))) (q (q (q (w 0x256a388c84700ba 0x312c4804ba19896 0xb4c5d080c7062e 0x1574423872b0546) (w 0x1cac387834f0e22 0x23fa388c1bb108e 0x1bea5d0c4db062e 0x10c2627c4a70952)) (q (w 0x15642248c5588de 0x2c3a987c7011e 0xf542af85630dfe 0x13940898117022a) (w 0x1d3c08ac4db09ce 0x25b425285030a62 0x1c444b0887d116a 0x21143ac88470546))) (q (q (w 0x24e2224c84b0fc6 0x1d4e45b87118602 0x136c1808317174d 0x241a3a9c31b0ea6) (w 0x317626d8ba785fe 0xc6c3a989611832 0x325651b82d28ea7 0x26a25d0c5311741)) (q (w 0x2e844b64c978c4e 0x11243a9853112b2 0x1d643f181148893 0x211c422884b0e9e) (w 0x129444088b90546 0x322a08ac5310a06 0x262c2988115116e 0x456224896312de))))))))) (q (q (q (q (q (q (q (q (w 0x178c27386930afd 0x257461e86bd0a02 0x1c3c630834f063e 0x21a443588d70376) (w 0x28cc36688a111aa 0x208c5418a870eb2 0x25644b186a1104a 0x12dc2c0431f90e6)) (q (w 0x12de16984498d26 0x31c218fc4d9063d 0x13644ac47538546 0x45418f85311743) (w 0x315a08ac86110e6 0x21ce4b2831f89b6 0x21cc62bc4d91319 0x456430811512ca))) (q (q (w 0x1662638c6211351 0xc5c47b4c998c86 0x249c64ec4db1937 0x327c26c8930993f) (w 0x4564308115124e 0x1a41688b1114b9 0x130405e815508ce 0x9541a78797098a)) (q (w 0x297628d84c490c3 0x13f464fc0b115c5 0x29740aa806913ce 0x1aec12a87971736) (w 0x1faa650c51b0d7e 0x264457c4ca38916 0x328402f84c510c2 0x146c35f86bb04aa)))) (q (q (q (w 0x1af202fc2a30636 0x148462348618c16 0x25744c8cc3d0a3e 0x6ec56b895f164e) (w 0x257257cc86b11ae 0x14843058c479646 0xd3c35e86bf0bc6 0x235c02e872b0e1e)) (q (w 0x1aea652c1bb10d6 0x31125c8c6bf1722 0x1c42622c86b11ae 0x25744af86211352) (w 0x211c622860b1502 0x2e44290851f194a 0x235c4358af90a5a 0x29961338a648e23))) (q (q (w 0x17e02f87111225 0x17c4798ca112c9 0x3134646405f8636 0x247c4b1869f18ca) (w 0xc0417d89448e23 0x31161518847169a 0x267c2d1862f130d 0x157405f86ff12f2)) (q (w 0x2dc416985610ac6 0x26a41728791150e 0xc0448489450712 0x22e415181bb062e) (w 0x37c622888111da 0x14dc29a86a509a2 0x247c4c787110a5a 0x17e08a805f12c6))))) (q (q (q (q (w 0xb44388c0bd0989 0x1322626c72b188b 0x279c23384fd193e 0x231c5c8837d1476) (w 0x1afc35d87970636 0x6ec387437d8a36 0x1afc1a788470e56 0x6ec2c249e78a36)) (q (w 0x2b5c598898498cb 0x146c3cb88eb18b6 0x6ec3c2870e991b 0x1afc1a78c8d193f) (w 0x23aa646c37d0a36 0x32342968b9b193e 0x1aec1a7879713ce 0xdf61be851b0d7e))) (q (q (w 0x178c30681bb188d 0x2734541837b0d7a 0x14b43508b91104a 0x244c43588d715f2) (w 0x2cd431e8c9290d7 0x19c24f3c1bb0aba 0x258257cc5f70936 0x327a1bec37d10d6)) (q (w 0x263428d86bf069e 0xdf61be892112ca 0x17642f18b690b09 0xafc16087db0886) (w 0x323c4bc856d0d3a 0xb4c63080bd1302 0x23b445c82a30376 0x20945438a831102)))) (q (q (q (w 0x22dc4a286c90c3a 0x262c35088231466 0xcb4050811a90d7 0x2da63a28773042a) (w 0x21ae4b1886b123d 0x1fdc5cdc9a712f1 0x1b2c1c5870b0f7a 0x208c51988ed1172)) (q (w 0x1fdc4f38b9a8fef 0x22e41518c9f06a6 0x1d4c541888111da 0x262c3508825150e) (w 0x14d429b852d123e 0xb4409a83288fef 0x1fde3fb886a988f 0x21ae00b8013007d))) (q (q (w 0x263a0bac1750789 0x45402f837d0fee 0x30f428084bc80bf 0x15ec38189190186) (w 0x313c3a785610abe 0x6d457c871d0e42 0x231c4628ad71236 0xc1c449885d10b6)) (q (w 0x212440988470546 0xd4c06482d086fb 0x2c9c48d457b8546 0x14843058a811232) (w 0x1c3c1a786bf0d7a 0x2174463857b06fa 0x1fde36488470e56 0x1c3a593c9911231)))))) (q (q (q (q (q (w 0x1cac3fb8351037a 0x2c9a3fbc6c9108e 0x231c56b891b0c42 0x1fde3fb8b2790ba) (w 0x1cac2bf857b06f9 0x157c2f1884700ba 0x28ec35e860d1232 0x2e444e682310a3e)) (q (w 0x217446387f70a5a 0xdf44d48c8086fb 0x15d410f85da86fb 0x111c607860b0fef) (w 0x4bc27f848907ba 0x134426780eb01d2 0xdf6593837c90bb 0x19cc33882851845))) (q (q (w 0x12ee25d8584850b 0x2162593c49b0ab1 0x27340638c3d862e 0xd3c1bd805b05a2) (w 0x2b52630c6bd0d76 0x6ec1be4c8d8a42 0x12ee25d82d29927 0x1af42f1805d0546)) (q (w 0x211c395870f069e 0x21961808864994b 0x1af435d837b139a 0xc5c18088f8994f) (w 0x32944d484db1953 0x21744824c939926 0x43c27c406180c2 0x22dc4324ca58652)))) (q (q (q (w 0x1c3c4e687831466 0x1aec1a7837b00b6 0x1cac25d4cab8d7a 0x178c151884700ba) (w 0x32b64328ad68977 0x323430583011675 0x12ec45b8cad10ca 0x1cac38744bb9956)) (q (w 0x1afc366834f108e 0x12ee25d805b1622 0xb9405284db01cd 0x99c391873f194e) (w 0x213c4298329064e 0x1e0c4e689b30f32 0x31841a7837b00b6 0xdee15186bd0d76))) (q (q (w 0x2734305885d1205 0x187403086210a3e 0x2b5c26d89cd0a3e 0x136c42c4061991a) (w 0x3292030c061062e 0xd3c38787830f32 0xa8c18d80610d7e 0x13e45d5869c80c3)) (q (w 0x16c5b288e7175a 0x14d4363837b00c2 0x6ec25d852d0a6e 0x1861be831b1926) (w 0x1d5c1948a65064d 0xdf663e894286f7 0xb945fb873d01cd 0x12ec1bd87908977))))) (q (q (q (q (w 0xb4406188b511d2 0xca21bdc2a30af6 0x1e6417284bb014a 0x23a41bd87831366) (w 0x27121bdc2a3116a 0x9ac0fc473d84ce 0x12ec1be426184c2 0x22d406180c7120e)) (q (w 0xb944a1437d91d2 0x101c26980df01da 0x12d43ad855d12ee 0x21143958b4d05a6) (w 0x2a0c4f3473f908e 0xdf4203879112ee 0x23a445a887d099e 0x15741a98351141e))) (q (q (w 0x101c4a1897706f6 0x134426780ed07f2 0x1b2c29685370a6a 0x136c483873f0d9a) (w 0xdee0dd82a309c2 0x25fa1bec1e103f1 0x31744a1473f8abe 0x8021bdc37b0712)) (q (w 0xdea427c08d0122 0x1860308ac709b2 0x260c169855f15d1 0x178c30581bb018e) (w 0x323418b8ad31216 0x2c6a1bdc8f3110e 0xa8c1bd4853902e 0x18449084d9131a)))) (q (q (q (w 0x1b32030c05f022a 0x1e4442282e510de 0x136418b898a86f7 0x21760d1822a90b3) (w 0x219625384a90dfd 0x18442c84db1211 0x3134423405f80be 0x21662b18a0480c3)) (q (w 0x205c2c082af0e01 0x1694548470190b2 0x11262248700910f 0x24c2380c55f1259) (w 0x249a502c4d9193a 0x232c4998a051942 0x17e18d811500be 0x31c26c8ba71285))) (q (q (w 0xe24151835505a2 0x144453588390e56 0x2816395882e822b 0x2b1e5358a0f9072) (w 0xe246408ae98a22 0x2c6e4ed874c9623 0x2c4602f8b110229 0x15ec16880c30235)) (q (w 0x2d964cf87450546 0xd5426c88b511d2 0x29ac41c872b09c2 0x2eae29a85370a22) (w 0x8525d6c0c905a9 0x30c2244c4d8b76 0x215c4cf81bb05aa 0xd5418b88c1111e))))))) (q (q (q (q (q (q (w 0x1cac02e88330546 0x2d92224c2671072 0x136c22488c51126 0x99c29b85351756) (w 0xca419386cb0d9a 0x20cc39587991466 0xd542888a6b1072 0x1e0a224c4e10546)) (q (w 0x289e3a98239144e 0x6dc08d80c305a9 0x6742dd821500a6 0x1d3c3cc8329064e) (w 0xa8c41c88330e56 0xc9c502879c96cb 0x3176151835504ce 0x1b34630ca05108d))) (q (q (w 0x17c5888448991b 0x112457489208893 0x295c0fc444980be 0x1d4c11f81e10f12) (w 0x1c240048aab036e 0x1d243b1874b0e46 0xe34055811b0e8e 0x12ba11fc38b0712)) (q (w 0x854574c0070012 0x8e439287090ef2 0x1b242f9823f065a 0xe2c1c682a30a9a) (w 0x144c1aa86ad17fa 0x8fe423879d14d6 0x46a588c6011385 0xb4438480a10e92)))) (q (q (q (w 0xdf2649c2a30ea6 0x46c14580070376 0x267c3a48aab0c5a 0x270c38487610efa) (w 0x324c3c48a570c02 0xe2c1c4838d06aa 0x2954417437d8d92 0x1c943bc8215033a)) (q (w 0x17cc1be832d0472 0xa8c11f854d0d92 0x2ff41c5838d09c2 0x29ac28983550d5a) (w 0x21f211fc8470f3a 0x327c45a437d993e 0x8fe1aa837d047e 0x1b221bec0451905))) (q (q (w 0x1de429a82150be6 0x270c392832d133e 0x1c3c3a98c930362 0xe2c1c682a306aa) (w 0x1e74535851317fa 0x327c474479d908e 0x281411f4c8386aa 0x228211fca0f1906)) (q (w 0xb443ce80bd098a 0x14041aa82a31442 0x23f23cec83914d6 0x327649c8c8398fa) (w 0xd543568bfd1621 0x215a588ca6b0a26 0xc5c4474857862e 0xe34588899e994b))))) (q (q (q (q (w 0x15ac2de4b118716 0x270c5b484250be2 0x1b1c396899f0e06 0xe3415183550a6a) (w 0x2a3449e44258716 0x2aac31683011282 0x329436485f19622 0x17c242bc8570712)) (q (w 0x3fa2f8c6c90712 0xb86011802105c2 0xcc450871101fd 0x215c17085f1006a) (w 0x14042a685570e82 0x211c3ce8a6b0f16 0x8fc50284e11072 0x3fc18088cc81ff))) (q (q (w 0x31f207fc389047e 0x6dc16a42e18a5a 0x17c631889768aaf 0x1ab2388c1bb05a9) (w 0x3fc02f47419336 0xbfc47a40ff8892 0x1e76487878b89ba 0xc0448e48578712)) (q (w 0x3fc4878857140b 0x327c4b040ff8712 0x3325b4c3551623 0xa8c5134c5198a2) (w 0x1d5c6498328944f 0x1b2c42388450e56 0x289c4e1899f18ba 0xd5453586ad0a26)))) (q (q (q (w 0x317629a85370546 0xc9c36580bf14c9 0x1e6451982d10652 0x317441c88330e56) (w 0x14d429b82a306aa 0x2ff45508bf0994b 0x1b3461f8ca517e3 0x21a427082a318c2)) (q (w 0xdea61fc8a111aa 0xa8c62e8c619492 0x228446a886909c2 0x58c2898c92994f) (w 0x1d5c1728a6b0652 0x21143958b4d1492 0xd5465386cd108e 0x235443484e10546))) (q (q (w 0x1cac3cc8c46994f 0x311e5fe88391066 0x29aa5b4cc3f16d1 0x32366468c3f8a9a) (w 0x1465284dd11d1 0x8542dd874f0e96 0x1d2439b8777019a 0x99c29b811b0e8e)) (q (w 0x1b2c36681b10142 0x1d4c1688329064e 0x1e645198a210e1e 0x323441c88330e56) (w 0x1627082a306aa 0x16ee1518355188d 0x46c3c887570651 0xd444d874905ca)))))) (q (q (q (q (q (w 0xa8c62e87090006 0x289c53585130b76 0xe29b83550d5a 0x140461f80610d99) (w 0x283c151835514d6 0xb84483406196d2 0x543eb42e19286 0x1b2c121873c8e8f)) (q (w 0x1d5c519870f064e 0xa8c4128823150e 0x1b2c0508a648e7b 0x28cc1688329064e) (w 0x20e4419872b0f32 0xd5429b8535187e 0x16ec44988c50546 0x1dde03882148e97))) (q (q (w 0x1de43a4811b1606 0x28428987250e12 0xca419382350326 0x1d5c38782d114d6) (w 0x211c422872b1492 0xd542dd874b0d9a 0x1d2e42d88c50546 0x1d2a510c0150f59)) (q (w 0x138402f80ff00c2 0xd5464f40618892 0x1d2e0b28c9281ff 0x289e28082a31889) (w 0xf946258b3f12f5 0x27544b285010982 0xd545358a270f12 0x259449080ff131a)))) (q (q (q (w 0x184490805f141e 0x29408d40618892 0xf544d1416382c6 0x1d3c0d880c308f6) (w 0x1c3c16886c909ca 0x1d445198531094a 0x21f445a88e90e56 0x136441c883312da)) (q (w 0xa8c1aa851114d6 0xd54588838b071a 0x11262838ac687ab 0x28cc26c8ad10d99) (w 0x289e2888a6b1066 0x14c45358ab70d99 0x3fc4b64a658a0e 0xc0449d44498892))) (q (q (w 0x1e3441f8a6b0a0e 0x11261c48449105e 0x28cc41f8c5d0d99 0x236441787830f1a) (w 0x16ec532886d114a 0x1126030805f0892 0xe24487878b1409 0x17c224891514ca)) (q (w 0x14445f6444980c2 0x248460f8ac68f17 0x18602f80610892 0x11264cf85ff1385) (w 0x2a42452cc2d1245 0x24b4497856d0b46 0x18f431c862f1256 0x225c42f84490c3a))))) (q (q (q (q (w 0x112629a85371192 0x4c00b80150f99 0xd6422448d99196 0x112635786ab06ae) (w 0x75c4dbc9b70d41 0xe244d3892b140b 0x14b463e89230552 0x248a55bc8f7121a)) (q (w 0x2adc568c8b705fe 0x1ab255bc8f71262 0x2da61ab8b118c02 0x24c449a84dd156d) (w 0x1a844984ab780c2 0x307e26e88f697db 0x31164238a7517d9 0x319a55bc061156e))) (q (q (w 0x112663484491352 0x248c623c2a905f5 0x14b426880df0602 0x207e300881e98bb) (w 0x20e45a68c5d18d1 0x153463444498892 0x17c49a8ab70892 0x29b4497444980c2)) (q (w 0x30b40eb892b151a 0x292418089230712 0xe341c5899e94db 0x1ab411c8326951b) (w 0x10a42de423986ae 0x1aa410a856b0c6e 0xca419786fb133e 0x3840b181cf03a6)))) (q (q (q (w 0x326c1728c2d01c6 0x270c38e87430ee2 0x248c15483890472 0x29b428985150602) (w 0x2d3452487570e3e 0x2adc2248847108a 0x225c42f890d09c2 0x18402f89351192)) (q (w 0x137417f88f681c7 0x22dc11cc9231262 0x24c453889290a62 0x24a42988c688853) (w 0x21145a68a6c8893 0x141c2148449108e 0x24d448680e31252 0x241202fc05f00c2))) (q (q (w 0x2e9a030c9090dea 0x31f448340e389b2 0x1126296842989b2 0x320a2b5c0bd07c1) (w 0x256a224c52d0892 0x1bd44af86271912 0x1b24071896311fa 0x244a071c05f0892)) (q (w 0x29b648e844989b2 0x2ade151835315f9 0x2bf626d84dd12c1 0x269c4bb40e381c6) (w 0x317637a89850c4e 0x13644c589431352 0x27c1f04c698a5a 0x2a1c4d984bb05ca)))))))) (q (q (q (q (q (q (q (w 0x26a435088251046 0x22844b089390712 0x14dc1518c6911aa 0x27e5368afd0a6a) (w 0x30641f0c4d91271 0xc6c071809f116e 0x31f44a0409f80be 0x15ae2b584c481c7)) (q (w 0xd3c223860b0d85 0x116c168808500ee 0x52c058812f07b2 0x131427c84f7017a) (w 0x29b628d87970982 0x269c49d8c6312cd 0x26cc53688ff18fa 0xc6c4128823150e))) (q (q (w 0x2bf6350852d0546 0x2bf448a878514d9 0x14c429682a30636 0x1a844da8c2c8f0b) (w 0x25144bc838903ae 0x247c4848c7d134e 0x1e16296809f0f0a 0x26d6078814b0055)) (q (w 0x279a57ec6f51281 0x1e12631c5350a6e 0x26d4262478589ba 0xb844a180f709a2) (w 0x25b428d84f90712 0x25da170c52d0a62 0x317436549b583ae 0x14b43c2898b05c2)))) (q (q (q (w 0xaa170c09f00be 0x226a3c2c14b0162 0x31a64478c5d98fa 0x270c04785050ab1) (w 0x31f4466408f9846 0x6ec0fe4c839182 0x1faa019c033006e 0xafc27e869d0aea)) (q (w 0xbfc57e4c8d95c6 0xb8426e88b700c2 0x146c2b5406180be 0x1a844128a870546) (w 0x223c17f889a95fb 0x32ae17f88fe9937 0x1c8c3aa808f1276 0x23e1c5838d151a))) (q (q (w 0x23c46082ff1199 0x2bf464d8c9f06a6 0x2a1c3f18a230ea6 0x18b43508825105a) (w 0x1b2445b84dd00c2 0x18604f82e10d9a 0x10342a5817f09a5 0xbc42d0408f9826)) (q (w 0x13f23aac40d09ae 0x1843ce4a2382f6 0x2422030c2e1116e 0x1844a284dd05fe) (w 0x20a2030c2e1116e 0x20dc22184fd0f0a 0x146c34e82c1057e 0x23c41b479d8ada))))) (q (q (q (q (w 0x1e7434e82c1057e 0x1d5441b408f8ada 0x23c34e82c1057e 0x23ac43f861d01ee) (w 0x25dc598897f0ada 0x17c37a89850c4e 0x2e9c18d8c190d92 0xb84030898b1832)) (q (w 0x139a030c09f0636 0xd3c584408f8226 0x131204fcc9f18ca 0x15d434e42e18f0a) (w 0x1023cec2bf0eab 0x3b426983d7191a 0x13043cb8c7d0a7a 0x146c26280cf01aa))) (q (q (w 0x20a606f8a128f2f 0x247257ecb410981 0xa8c28d8a710ad6 0x2c2603088470e56) (w 0x29d458486a11315 0x182584c061108e 0x30345954b4194e2 0x124c61288a30fae)) (q (w 0x5fc078854b090a 0x21fc5098407134e 0x37c17d894290ff 0xa8c509887f05f7) (w 0x23ac07b8049169a 0x12ac636487f908e 0x8042ac8a190936 0x2fc07e80fb03fa)))) (q (q (q (w 0x2bf428081bb05a6 0x1bd44c2887f12ee 0x174151805f0ea6 0x1d64423872b0ed6) (w 0x247442587e3108a 0x3ee4b688e910fa 0xbea047c509011d 0xa8c07eca131912)) (q (w 0x3ec4838847169a 0x16241fc899685f7 0x26143138c330d26 0x241c42288471692) (w 0x250c4c582a30dea 0x3ec17d8977169e 0x2c245a0891d1316 0x25b207dc06100be))) (q (q (w 0x14c45a0898b14da 0xa8c18d80fb0a5a 0x3ee03088470e56 0xbee423872b1861) (w 0xa8c17d80fd120d 0x24744b08847169a 0x250c17d8ba690ff 0xa8c43f8977169e)) (q (w 0xb8a43fc91d12c2 0x250c07e8389136a 0x14b417d89070852 0x24745a682a310fe) (w 0x211c07d8a7112c2 0x1264218406180c2 0x12c411f800481f7 0x16258823f0b76)))))) (q (q (q (q (q (w 0x8fa07ec0ff00c1 0x1cf208ac3d5022a 0x292453586ad0a26 0x1a842dd8355104a) (w 0x215c3668a670a6e 0x3f4449885b118a 0x2eaa07eca7100c2 0x30a4563423f84ce)) (q (w 0x1b32002c91d000a 0xca419386cb047e 0x29ac41987991466 0x4544b08a270a22) (w 0x24741aa82a3000a 0x2512002c06101fa 0x13da030c3010de6 0xe2403040fd9446))) (q (q (w 0x155a030c05f000a 0x1208ac2a306a2 0x2e6a11fc05f0de6 0x1bdc4c342fb8c4e) (w 0x1b3429686cb05f6 0x75c509897885f7 0x251417282e301be 0x24221eac2a30602)) (q (w 0x2d341ea4557862e 0x18411f82fb108e 0x270a030c00500be 0xff211fcab70ea6) (w 0x1bcc48f42fb8f72 0x186002805f00c2 0x22dc1eac3011281 0x18402f86f710f6)))) (q (q (q (w 0x1404262473d800a 0xb4453580bd10af 0x211c422872b1492 0x1841aa82a30e7a) (w 0x1cce1aa87328e7b 0x21fe19681b10429 0xf524dac0931845 0xc5c48243d58712)) (q (w 0x23941ea8ca49433 0x2fc429888b110f2 0x6c421243d58546 0x204c33a4a23817e) (w 0x8fc14385fd0f12 0xf5211fca8d18be 0x24121eac6f710f6 0x9416a40e381c6))) (q (q (w 0x17f43394a278046 0xe246544a6d850e 0x31f46308002958f 0x21e4472890501c6) (w 0xe298852d0546 0x1c05081150429 0x8540d882d4822b 0x45408d8053026a)) (q (w 0x1d439187790e92 0xc9c365862f0c42 0x1cac3cc8a330652 0x153453588391066) (w 0xd541518c8318d2 0x14d429b85310a5a 0x39c5268162822b 0xb4417283290142))))) (q (q (q (q (w 0x20cc3958b4d0f32 0x45461f85bb1072 0xa8c1ea8ac70006 0x14dc29886f706aa) (w 0x14030805f0e7a 0x28443a5887e8007 0x211c422872b0eae 0x1c9431687790d92)) (q (w 0x257c2f385fd18be 0x141c43488d51142 0x29ac35685130a22 0xa8c5f8838b06aa) (w 0x14445df40a1941e 0x32a208aca6b0d5a 0x257a050c3890142 0x14442a78869047e))) (q (q (w 0x2fc436385350a26 0x1d4c511423f8546 0x1e645138a1105a2 0x20ec419872b0ffa) (w 0xd5411f8a6b1072 0x8fe1518bf10a62 0xb4216ac4db11a9 0x31c53583d59542)) (q (w 0x8fc45080c78a22 0x8fe1aa82a305aa 0x1d3a2a6c5111939 0x1ff4212819d096a) (w 0x20e43958a271076 0x14c4061811b065a 0x32429a8a8d0e8a 0x20cc3cc8355071a)))) (q (q (q (w 0x19d20cec2a314d6 0x6742fe82870aa2 0x20ec40986c70e22 0xd5453588390e56) (w 0xe2429680e30546 0x153464e8c8318d2 0x1bdc050852d047e 0x1de43bb40a18712)) (q (w 0x144c2f387251926 0xca4193895f0362 0x28443a98a6b0d5a 0x29243ab8a2715e6) (w 0xd5442388450e56 0x38e16a82a317e2 0x299443488a11949 0x31c16a82a317e2))) (q (q (w 0xd5415180e30d9a 0x292408a40c794ca 0x38e1aa86cd108a 0x256464e85bb194d) (w 0x31c071852d14ca 0x46c0d88bac822b 0x1d245b284a910ca 0x1d4391899f0ef2)) (q (w 0xca441c872b144e 0x20cc3cc832704ce 0xbac62e419d8546 0x8fe01a8037111e) (w 0x8fc0ce837b1905 0x29245a68a330d96 0x144453588391066 0x14b429b8535022a))))))) (q (q (q (q (q (q (w 0xd5415180c701c6 0xc05086f714ca 0xe030800500be 0x3202050c8351089) (w 0x31e00280030712 0x1e42050c3550141 0x243c17586fd1492 0x1eb40c782bf03be)) (q (w 0x1d8c2b6869d016e 0x246448b840d01be 0x189c26784d10e5a 0x14b429b862f0c42) (w 0x2843668a670d96 0x224c42d88c50546 0x28437b891a8143 0x184002805f018e))) (q (q (w 0x32444b840038006 0x6ec16980bd14ba 0x2c2c04f4005950e 0x15744bd40618a36) (w 0x2864d38b71013f 0x2de00184dd1319 0x45c2b0856318b1 0x1844b8800516e2)) (q (w 0x327c1698353017a 0x221415180b70376 0x2a0c4c784b1117a 0x24843508825150e) (w 0x282002c003131a 0x2094002852d0376 0x24844c682a30d42 0x115433840058006)))) (q (q (q (w 0x13644b240618936 0xc4c680050143 0xc02f898f0de6 0x2de3f18558800b) (w 0x1bdc4c440c78306 0x248407f898d10f6 0x1602f8003000a 0x38e00284dd1261)) (q (w 0x3fe47b8ad11269 0x1e5c4958c971245 0x14b42988929134e 0x28cc07188f701fe) (w 0x24bc49a831b1046 0x1a84002805f0dea 0x162a071c0051262 0x30b207fc56903a2))) (q (q (w 0x1364493411583ae 0x14499893101c6 0x211c5a48a9e81c7 0x1bcc071418f8d96) (w 0x38e002805f1266 0x1f320cec3890471 0x207459484d701e2 0x8e646585a5080e)) (q (w 0x1b3211fc2430d59 0xa0a133c19d188a 0x79c14a839f044a 0x3c407987cd11b2) (w 0x133c26883ff0806 0x8e44958631125a 0x269c49542398c3a 0x8e44918c2d03ae))))) (q (q (q (q (w 0x208c4d98a330d96 0x99c296890d17da 0x24d402f86f9033a 0x67607186a7000a) (w 0x229211cc38918cd 0x16a42cd81cd0602 0x189c496892b0ada 0x2822133c61d0c42)) (q (w 0xb5654c85f51626 0x20a417242eb9256 0xc0449182eb0552 0x2d345a4881304ce) (w 0x1b34423884900ba 0x17f435642678472 0x24321abc35705d7 0x24bc0ce893504ce))) (q (q (w 0x63a071c0e3000a 0x101c49586270472 0x1aba0c7c4cf07f2 0x63a11cc51506b2) (w 0x24d449780e30a5a 0x67437b819d000a 0xd4c5d6400580be 0x974145405f8546)) (q (w 0x1b2a071c20103fa 0x6ec427418f8c42 0x99e31786ca833b 0x24433b438b8716) (w 0x27543a644258126 0x15365548b30896b 0x6ec5cb455195fe 0x13922fec05d0b77)))) (q (q (q (w 0x317a33bc8330ea2 0x85237ec50d0a1e 0xb42388c193046a 0x1294273473d93ba) (w 0x1dde29c86c88e97 0x166a3cbc3e50981 0x5c01e481d8c86 0x1a6c6084835802a)) (q (w 0x21fe2b289be909f 0x2296172826905cd 0x19ca465c17701e9 0x9a412f8a990fe2) (w 0x13023f8c6270bea 0x1df414448f78a02 0x9740a28818937f 0x1094339824108a6))) (q (q (w 0x2a6416a86ab0d5a 0x204c504857d1546 0x212402e8b491492 0x15742fa8847108a) (w 0xf241fe42d58c4e 0x1aaa507c47d13bb 0x15f44ea883b0a9e 0x19c438587bd141e)) (q (w 0x5b42ae85f5084a 0x11f401c86cb0fe2 0x1fc631382d50d92 0x114c3d884b907d9) (w 0x15f435583c905f6 0x2044407805d1492 0x15742fa847d0fe2 0x12e631382d50d92)))))) (w 0x2d24408854f0ce1 0x1b2425c858905d2 0x17d42ae862705aa 0x5ab)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9371756729744878952501),(2,139650057699387),(5,15089733908562725355524),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(15,1080970574069645424),(20,106663500726409),(21,810733705035423890),(22,98967590600869),(23,121510263562434),(24,106663500726279),(25,162731278016519),(29,106663500726289),(30,873787398286360708),(31,873790147803627652),(32,896322989347455108),(34,17716936713),(36,92369178460297),(44,15089778950057228369924),(45,1810577),(46,3449189),(47,11363577187812560371741),(48,1657386792661917765),(58,14942214005766452543494),(62,873787398823231620),(63,873794545850138756),(64,932351786366419076),(68,139100771770522),(69,15168135351),(71,12765570287405265018909),(79,139653412798563),(80,139652204839033),(86,127242468005662085500534803),(91,1932095923363119136),(99,1932132757136965712),(101,10182836931263069331474),(102,10182981046451145187346),(109,131955422773452),(110,954848893111279762),(113,91889283267630803605291016),(115,1252017190694215698),(122,819742003801809042),(125,99740549559793661095010370),(126,120960977551519),(127,1612349146650714147),(134,4612194985665668808784),(138,11437445230550361497641),(163,124522753891449939326877716),(177,1270064574820999191),(183,129660762420795607546544150),(185,1153024870512320663),(186,9445737372922416595103),(197,1369155862660481064),(198,88521290514584),(199,1720444884228071486),(206,162731278016529),(207,126034132481866612198375459),(223,10773132750418941878306),(226,98967523492005),(227,94569275629730),(228,98967322140834),(229,819750800968704162),(238,10846928735012546469922),(239,10847144907794660253730),(240,10847144912193109418018),(241,8781695141208057520291),(247,1035927981531660455),(248,1035923583082487970),(249,1076469725167599760),(284,208915598368797),(287,1711436581904424997),(304,1333126515751460900),(307,1720444884227702831),(322,500914421684394344904658361086213282119684),(324,1369121227842879528),(325,1369155862660497452),(326,1085496718316355754),(334,1080961229026328744),(345,120894722026998438381764626),(362,69827377897575),(368,990909028090732696),(373,1711436585461317677),(374,1153061708111864030),(381,215509514117186),(387,3449173),(399,139654687866965),(409,3121273),(427,1711436585461309485),(445,1873567268135690290),(446,6166585459806601126430516009271320),(453,1720444884227678255),(490,1715904446934171668),(495,1022406185922478212),(496,116560447348790),(502,1459212463857246274),(507,116561924366530),(510,179225630400578),(530,202317723713553),(532,1117014765660184600),(548,116559507824680),(551,7343049350197241128486661276581930),(570,210015244394575),(590,1513271052884099148),(593,819753549076562071),(599,14757800629119163580434),(602,196269402898482),(603,107605761522903003248869412),(605,421968579602586680676597562990033339809798),(678,1607854893543809118),(680,572019282264440900),(683,138555176222744),(693,11364185258424650842153),(701,1387155418434150429),(733,1603343596931948585),(738,1396149973036736534),(760,9150620958301275152491),(761,517250301749835605489713145393023891324932),(766,1896077572711030825),(773,9335119983611806351492),(777,138554573168874),(778,4827795385798881102874204188049540),(822,1603350194404778052),(827,14056842373115293614154),(829,1148557009912447198),(844,237501088940082),(859,140204444467390),(893,14351864145614343290884),(894,172884213469760300553041749172905796747268),(895,14499438098204019703812),(896,128654940856372),(897,14647012050793696116740),(898,14794586003383372529668),(899,14942159955973048942596),(900,14794631044877875544068),(901,15089787958356128956422),(902,633902378027508740759324074090),(903,1387141674538803236),(904,1342130966160039973),(905,3547433),(906,70730351788226115544768659),(909,3252489),(910,14315015698961427202052),(911,3416427),(912,14610163604140780027908),(913,14794640053176776130566),(914,14942204997467551956996),(915,129660688624812113319378964),(916,14351918195407746891782),(917,3449141),(918,14610172612439680614406),(919,130869614444426742494085140),(920,124825206662251983023669283),(921,1711436585461309493),(922,130869835760325128897200163),(923,3252501),(926,1697890048424689684),(927,136355146301539),(928,196271215050812),(929,3186971),(930,3219739),(931,614080526323379183558149144696),(933,12765570287955625025562),(934,233103042428978),(935,231453774987314),(936,3383643),(937,1387141124380270633),(938,15772041379),(939,3416379),(940,3416411),(941,229254751731762),(942,3219749),(943,3252517),(945,3252519),(949,3449129),(950,2433145),(951,140754468700341),(952,3186987),(953,3219755),(955,1720444884026613839),(960,3219787),(962,98966449619093),(963,70125372275003645008076965),(965,119860995530845),(966,3547445),(967,3187055),(969,140203706269883),(970,68727597662268),(971,14765695045),(972,3383611),(973,3318091),(974,15772082339),(979,279808000370303285935342747654),(981,981897980142665818),(982,873790697559441448),(984,3219781),(985,3252549),(987,2679109),(989,3252551),(991,3187019),(992,1035934577795940454),(994,873787398353469464),(998,873797294629208116),(999,1053948976305422442),(1000,9335137999112042094736),(1002,1144020968852832382),(1003,1116999371088609400),(1005,1135013769598091388),(1008,495455339551440964),(1009,3514721),(1010,873798394140835894),(1012,68727597793372),(1013,128656686538949),(1014,1071985917487964323),(1018,1896075923175522342),(1019,1071986469458256035),(1021,3383659),(1022,3481963),(1024,71939757236704607144108230),(1026,3984960623671788322857),(1028,954869784503271508),(1030,10805797016),(1033,3481969),(1034,1062978720179642575),(1035,227055728476210),(1036,188181697009966716149051817988),(1037,8892375605648234561704),(1038,8892389116999288766630),(1039,1603350193733214249),(1040,1071985919098699949),(1043,16712081639),(1044,1892375),(1047,1387177408666705961),(1048,76171182144862937689981130),(1050,62266099888742817472839812),(1051,71939609680752668994322564),(1056,140204444598494),(1057,923340188796805266),(1063,71939757146614470708412578),(1064,15705358435),(1065,486442641329111076),(1066,9150512897751291920504),(1067,14295400541),(1068,1769969080590188548),(1070,837765199746654375),(1072,77380587566286841209553028),(1074,14499523693536048365572),(1077,62266099929281262238433412),(1079,778263),(1081,139654688571518),(1083,169882935984188),(1085,563012079788138537),(1087,1612350796187099174),(1089,623994324130717185556929355971),(1091,132507124949218),(1092,140754602614943),(1093,15168086163),(1094,140754468700347),(1096,14295793821),(1098,1135026967160651972),(1100,66499000662538279307149458),(1102,1071984270166769859),(1105,959381083128357000),(1106,1396146124410445846),(1107,15772180658),(1109,15168086179),(1111,15772065955),(1113,108208232837426736717086790),(1115,1720444882952609847),(1117,131957099831405),(1119,195720318378052),(1125,819740354534367378),(1132,927840490963058740),(1133,2515296122368746694291070814126084),(1137,102266795630643),(1147,14295793757),(1224,9445872505652329447556),(1225,117111143178393),(1226,117111143178387),(1227,13289054361),(1228,1071986469458452675),(1229,3121509),(1230,68727597834332),(1231,14462598659850004201478),(1232,9445881487010913714336),(1233,1582191371073917402547305542893572),(1234,2089281327771555914135819929124868),(1235,1892574),(1236,1720444884026351671),(1237,104466155479194),(1238,1148538865957069002),(1239,1148547112361484495),(1240,2761035),(1241,3383607),(1242,279798931323641768027426439172),(1243,544969643463688230),(1244,1541626551262151142884897198227460),(1245,14899732639),(1246,1062978719374139562),(1247,1765437995051483176),(1248,1711436585461702747),(1249,14499483139698522718212),(1250,1582216129875072045039775274549252),(1251,589330491430522965431245996164),(1252,140754602934431),(1253,76473302905766062459060356),(1254,9335047917222749143172),(1255,1603343596932317252),(1256,15772475570),(1257,11437445230550093021225),(1258,3481957),(1259,207265190395972),(1260,999920078253678739),(1261,3481959),(1262,179225630400581),(1263,3088741),(1264,1148557009375445199),(1265,7010609527555657932954),(1266,8191345281054270775475),(1267,32519827679035182930103067644340899849279394332676),(1268,1067474072664383642),(1269,8744671015681398014084),(1270,1630363545428901930),(1271,17181958303),(1272,1148554810352320734),(1273,1342104578082299938),(1274,3121515),(1275,1630371791967707210),(1276,9408915964909761839248),(1277,1630365194897940522),(1278,9445868005352244314257),(1279,1040435979809480854),(1280,2711877),(1281,139104932954299),(1282,4464575970687882510377),(1283,8670825501939333480621),(1284,195720318345252),(1285,3383655),(1286,2941237),(1288,1387177408666705956),(1289,1892502),(1290,140754468831413),(1291,140204713017525),(1292,136905304703000),(1293,195718640336932),(1294,66527366266918),(1295,1228871),(1296,510089935508051612032952303656),(1298,140204713017564),(1300,195719982514212),(1301,207264854605860),(1302,208915598630972),(1303,140202431004822),(1304,3088743),(1305,3383679),(1306,119989245278008415965200388),(1307,2924853),(1308,544964695325704212),(1309,1139522868595523716),(1310,1058467972921188506),(1311,1044962122310926447),(1312,210015244476478),(1313,33249260510079333622497321),(1314,1607845547023810598),(1315,140200283381914),(1316,3416445),(1317,1139543211171250308),(1319,8080529691030267969683),(1320,1058467972921286810),(1321,129207314800794),(1322,169881123831858),(1323,3481897),(1324,1697917539571220518),(1325,1724940787072729136),(1326,139102919499924),(1327,945882304302586260768028016670),(1328,1603350194404778020),(1329,1603350194002083908),(1331,210015244378174),(1332,1387138925356941332),(1333,1711436584052023349),(1334,13577366650333440614441),(1335,23892639749),(1336,3137657),(1337,69827109306430),(1338,3449209),(1339,14765695181),(1340,17181909233),(1341,197370860912702),(1342,999919527357014163),(1343,71939794188723605458084010),(1344,9335137999109827461252),(1345,3416421),(1346,69827109437534),(1347,3416373),(1348,14315231881091403317276),(1349,1612398075388420194),(1351,927846537807249552),(1352,130857454854370),(1353,1153061707843354831),(1354,140754603008207),(1355,1148521271623344282),(1356,1612358493171146790),(1357,196819494158374),(1358,196819964190790),(1359,1612358493171146822),(1361,23891599365),(1362,210563053944868),(1363,4612100382582012002340),(1364,3137893),(1365,1720444883556876367),(1366,94905288805022433649508378),(1367,193137688850243785514731831302),(1368,1745029),(1369,9445872508950462038160),(1370,230905831325788),(1371,1387141124380139545),(1372,210564866211932),(1373,13171547287910615859262),(1374,130857656189159),(1375,3407993),(1376,131400163336286),(1377,128651249950725),(1378,1085495069049110735),(1380,3473529),(1381,1071984270166999247),(1382,140754602934455),(1383,9445881516150992003248),(1385,9445872506202085261444),(1386,140754468700317),(1387,1139543211573903492),(1388,12147892248),(1389,1153061707239186576),(1390,13135135749246232125508),(1391,13135225823437870047300),(1392,128658296758419),(1393,1004404981955256466),(1394,17114800369),(1395,14228742341),(1396,1801489334609272867),(1397,470968576149796767899684002923542193684484),(1398,2271904730338006148787891343589382),(1399,196271215050844),(1400,563009333626634308),(1401,11363577188362316300313),(1402,208915598762076),(1403,1153061708514156719),(1404,202317723713613),(1405,1071983720075411625),(1407,195720653922372),(1408,4685968424769788723238),(1409,208915598762044),(1410,195720251088973),(1411,109411956125732189210689610),(1414,208915598770261),(1415,1612358492768493606),(1416,208915598377005),(1418,1396149973305188374),(1419,196271215042620),(1420,13208440772759500111942),(1421,197368914526258),(1422,210563725279268),(1423,1053968769662468258),(1424,70730351788226115544826010),(1425,195720318378020),(1426,207265190395940),(1427,12987016786332638355488),(1428,1044962120432017571),(1429,8781690634857772146851),(1430,1818695),(1431,210019539738718),(1432,1720444884228071518),(1433,1612420071593664610),(1434,1603340847884443689),(1435,11946778787),(1436,114362363740231),(1437,115461271264294843655635003),(1438,2924855),(1439,1603338096756564009),(1441,128658297348243),(1442,1612349146650828835),(1443,1878054926790860850),(1444,3449191),(1445,3137895),(1446,3449143),(1448,13208364209366475661353),(1449,1612410719772139618),(1450,11363577184513824161817),(1451,209465488818270),(1452,9335047913924214259844),(1453,16711999633),(1454,16711295078),(1455,16980582641),(1456,195728975347780),(1457,1144042956669296749),(1459,197370860912734),(1460,208915598368813),(1461,72241988714110318246510746),(1462,7859159751647963676819),(1463,1117024664621465753),(1464,15385543878074022903844),(1465,10201735289),(1466,4686036005156035477596),(1467,1612350796187099206),(1468,210564866080828),(1469,100065692786833),(1470,855787295844245658),(1471,38387564232380472663433271),(1472,1697890048424689700),(1473,14295793685),(1474,1711436585461702748),(1475,1603350194404737092),(1476,1564831),(1477,140204712902839),(1478,71335294326897291684176051),(1479,14228267129),(1480,77380587507757642467639428),(1481,4685896367175750795286),(1482,572008833682432022),(1484,3547447),(1486,131957302050973),(1487,4685981958111276711986),(1488,119860995498074),(1489,140204713033950),(1490,8338766090915047293074),(1492,837767947586076827),(1495,71032767638504118662086810),(1496,11585127268431583174682),(1497,1657393389933281360),(1498,140203907727582),(1499,103912238424156),(1500,107606351922296704683245572),(1501,4612194985665668710460),(1502,196819964190758),(1503,1080980467190964308),(1504,8670987641972017627331),(1505,116558434082900),(1506,140203706245310),(1507,68727597834331),(1508,1818819),(1509,1622111),(1510,210020009500782),(1511,210015244632135),(1512,855787295844245674),(1513,210021687222382),(1514,1597590),(1515,8670825501939333480611),(1516,1720444883825385566),(1517,1720444883825385563),(1518,7010609527555859259557),(1519,208915598770267),(1520,855787295844130979),(1521,140754468831419),(1522,14228463700),(1523,207996898736464508075831853060),(1524,13208364209366475890755),(1525,1458275),(1527,1711436585461702716),(1529,210015244238879),(1530,210015244181535),(1531,1396176911071592495),(1532,1153060609002922172),(1533,1711436584051974173),(1534,208915598319645),(1535,1067481766225600674),(1536,8781713157805590569165),(1537,8892398125842777112708),(1538,8228103644170304241823),(1539,1071983720075485350),(1540,8707921672962852905130),(1541,1058467972988494031),(1543,106663500726404),(1545,71939757254721204609564834),(1546,596759038692808002157692452996),(1547,4888650044971483086125671260487812),(1549,8781690634857772081315),(1550,122606352302232),(1551,98966248038452),(1552,1053942376752324662),(1554,127558315794568),(1555,1148540513613627536),(1557,8781713157803979694253),(1558,1396149973305188390),(1559,1582171564033141253508066162376710),(1561,229255087276082),(1562,126458065084500),(1563,4058747612061388652585),(1564,188180185373013794954013704196),(1565,38387010757986372278476850),(1566,16711196696),(1568,37726237701609613682603340368872850858710633857028),(1569,1950092727203282982),(1571,1396185707433091094),(1572,9445872505651926794372),(1573,17181909223),(1574,90069069184355891866329122),(1575,14351949740946371952644),(1576,1703910586891928834940339568640004),(1577,123875410563966681466545386598760192196612),(1578,12175328514744127152194),(1579,139654620758101),(1581,9445872512798752178282),(1583,21103076649220553042591711637287256068),(1585,3969705527225974520862308460256260747385946116),(1586,1603340845535633449),(1589,12212086874558538317828),(1591,13208440772759499759657),(1592,14093884491596361588791),(1593,1144041864204927194),(1594,572023680311025758),(1595,17115392637100354808231985657279463428),(1596,1878054926790713394),(1597,1878059874593038386),(1598,14899667097),(1599,122060421251162),(1602,9445818464107209818285),(1603,4665206772184756009858194104090628),(1604,15503646873),(1605,138555176222774),(1607,15385543880822801973289),(1610,1607814207385141268),(1611,14093884491596093153335),(1612,8892389116999288766662),(1616,9445872496855834116240),(1617,128657827389637),(1621,119859049087000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475392,get4 s2475392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3262174c35b1621 0x12d42be44b98ada 0x283e22583ec8fe3 0xb3a511c3ad0689) (w 0x1cac2bf8a278d2a 0x12d42dd4a4d80ba 0x1e5c2be44b58abe 0xd2c13c8bfe8f2f)) (q (w 0x65c1094a6596fa 0x75c5224a8d84c6 0xb8c0b487a6948b 0x282c4d9858b05ce) (w 0x157459a81d70fce 0x92c1a647a78542 0x9341a54aa1868e 0x20e402e857c958f))) (q (q (w 0xdfc1c0806895a3 0xe060de8b2286ff 0x20ca57ec48b09f9 0xfa44dc4b09902e) (w 0xe7435b49b987d6 0x2c2e41c86ac8d6f 0x29aa43bc87705a1 0x158c37d4b118a22)) (q (w 0x2ac44044b138ac2 0x6040bd83489563 0x2c9659286a09683 0x13645584b4f8376) (w 0x89c2ed4b658fae 0xe3c5fb86ca972f 0x79414982829737 0x2e9e1898c1c8527)))) (q (q (q (w 0x2eae31685350d91 0x2fca56dc6e915b5 0x9d414e4bad871a 0x187c2b28a4297db) (w 0x2fc61b183449487 0xd125f9c37905b5 0x30361ce8bff86d2 0x29660eb8a590d41)) (q (w 0x304638487a306bd 0x1b8c60cc3bd0db5 0x30a637686dc9847 0xb6a618c3cb085d) (w 0x13743e243b7876e 0x30f426d8ab0987f 0x2d94006800f0022 0x36008800f001a))) (q (q (w 0x3e1b087090f45 0x139c1c1810f068d 0xbaa008c5310d9a 0x114c35542eb86b6) (w 0x2d962ff8c651563 0xe44172816b0d99 0x30f61e683ec82d7 0x18dc3944c458b02)) (q (w 0x31760e585a098b3 0xd32630c62113f5 0x77a633c227075e 0x11f42c44c698ec6) (w 0x3206113834c98db 0x1aba641c34f068d 0xdbc16d4c8d8a16 0x1bbc1d186dc9923))))) (q (q (q (q (w 0x1b8c33e86de9927 0x57c0b086cc9933 0x196c2a186e282c3 0x13dc24985d89937) (w 0x327e1d686dc993b 0x7a652c6310d95 0x3cc17a4ca785aa 0x32b632a86dc9953)) (q (w 0x32be2b68659172d 0x32c60da82a505a5 0x32ce0ea82610b15 0x168265ac19703bd) (w 0x346074cb78ada 0xb6c18781c6981f 0x32e626c8808861f 0x2e061508b810d41))) (q (q (w 0x63265dc14f0261 0x5441e24cbd82a6 0x30fe61f87d6997f 0x135a660c2490455) (w 0x330e006803d0082 0x111a662c14d025d 0x14445f34cc788be 0x1aac5fe83cd0a26)) (q (w 0xd22664ca490eb6 0x272a665c159029e 0x3430549cb801a 0x271e00689c68c17) (w 0x27aa034c00d00d1 0x344e649eb801a 0x2b5e0068ad6939b 0x292a51dc00d1475)))) (q (q (q (w 0x345404a4b801a 0x300e0068c029503 0xf7a5acc00d16b1 0x3441b43df801a) (w 0x1060068040906f 0x20201fc00d007d 0x3401e4081801a 0x1f6006807c807b)) (q (w 0x1fa60ac00d1829 0x3430a407f801a 0x305e0068c168c2b 0x2b4a435c00d10d5) (w 0x344c84ad3801a 0x2e460068b909323 0x2182624c00d1891 0x3441a4861801a))) (q (q (w 0x36006837e906b 0xaa1bfc61f1259 0x4c3e24ccd82aa 0x1f164618015002e) (w 0x2bfa57ecafd09f1 0x16124efc6a113be 0x303a667c027004a 0x1a42668c2b90576)) (q (w 0x1f92348c6f50536 0x233c00a8013002e 0x33561d286dc99a7 0x33663748cd78cc2) (w 0x2a0266dc1e50b35 0x337635f86bb06e6 0x13940b28139185d 0x15c401f413989da)))))) (q (q (q (q (q (w 0x221c2cf889d01d2 0x28d2617c4071426 0x5640344a358956 0xd6438e4cdf88d2) (w 0x17ee35586af0bf6 0x1f92133c25f04cd 0x1a2670c2c3058a 0x177a1b6c36b06da)) (q (w 0x31bc4a74ce38452 0x16f2672c93712ae 0xdbc5e84ce78bca 0x160434a82d297a3) (w 0x33ae06b84c499d3 0x231a159c7050565 0x33b60eb8705862a 0x25e04c80971341))) (q (q (w 0x17ac38649a191a6 0x1c3604d80990bc6 0xfda677c12d09f9 0x14445c24cf187b6) (w 0x33d65a4858899e7 0x2bbe2f58aef15b9 0x127267bc5f515e1 0x27545644cf98f96)) (q (w 0x33ee2ff86aa9593 0x2e3a67ec5eb0afd 0x4b41a54b8f898a 0x340622184f699ff) (w 0x11ce23984810ce1 0x340e317838f0d95 0x8ac682c66b0bb5 0x143c28689c29a0f)))) (q (q (q (w 0x342615b869c8a1b 0x1a72685c6050d75 0x75c3fa4d0d8686 0x343e1a786be8feb) (w 0x1b22688c50715e9 0x16bc3474d138a62 0x187431388e70dee 0x2ef268ac09b0132)) (q (w 0x6ec6768b55141a 0x233c46388c30542 0xc0418a831711b2 0x1e403b807b061a) (w 0x29e2506cb5d1a2a 0x10442694b558dee 0x1a9426284c116f6 0xb5447786f30602))) (q (q (w 0x2d6c46f8b5511ce 0x283650688d700b6 0x2d76180831701e9 0x15f25bdc01b0055) (w 0x137456c4ced9506 0x34565068ad991d6 0x283468bc6a111d5 0x101c2d284b89a33)) (q (w 0xc4c2b588c69a37 0x235c17f88cf0542 0x283447584d900b6 0x1e403b8d1511b2) (w 0x34644128a8700f6 0x1b2c1348bbc8ad7 0x15ac5b94d158c7a 0x23aa2b5ca0d11d6))))) (q (q (q (q (w 0x23aa506c4dd16b6 0x6442bf4b5b89ba 0x144467b41918ac6 0x346615082e696e7) (w 0x1dba68ec3f10981 0x8143524d1f8dd2 0x2542da82089a43 0x6bc04acd210132)) (q (w 0x236459a8a09118e 0x237c03c807700f6 0x1aec68f85e3141a 0x16c26e88eb0dca) (w 0x231a104c56b11e6 0xc3446c8b35012a 0x6bc03c807700f6 0x82447785f514c2))) (q (q (w 0x25a04aca0d11be 0x2d6a04bc8d3069e 0x1bb45ad4095812a 0x254469c56b11e6) (w 0x1a3c32289fc812b 0x15ac479809b0132 0x26e1ce86dc8133 0x2d6a347c6450dde)) (q (w 0xc345ad49fd8dd6 0x6ec2d988c696b7 0x1bbc04c8b5b11b2 0x23cc03c807700f6) (w 0x82404a88e70ad6 0x23cc386857e8133 0x2644fe88ef0ad6 0x23cc04a88e70412)))) (q (q (q (w 0x283446f855d0ad6 0x238c4028704812b 0xde41b4830111b2 0x237c03c807700f6) (w 0x1afc1a785e3141a 0x23ac469805b0d76 0x17d43d3409989ba 0x17d438688e68413)) (q (w 0x252382c56b11e6 0x26447787050e82 0xd544d0409591a6 0x2541a7830d11b2) (w 0x23cc03c807700f6 0x23bc26e88eb0ad6 0x347a04ac8d30132 0x2662b588f300b6))) (q (q (w 0x16c05e8d0f05a1 0x1ec03c807711b2 0x1a844128a87171e 0x230c18188cf0542) (w 0x26446c805b012a 0x1c3603d807900ee 0xd3c5c082ff119d 0x16c04a88c30d7e)) (q (w 0x236438688c70376 0x1ec03c80770132 0x25c356409991d6 0x1c142b588f3105e) (w 0x231c55f8a871492 0x23bc04a88c30626 0x1ec03c807711b2 0x16c67588d6812f))))))) (q (q (q (q (q (q (w 0x230c04c809709b2 0x1bbc04bc8eb012a 0x176a04cc56b11e6 0x26447347058452) (w 0x2f426188d68133 0x3194169851107ca 0x16c5418a87133a 0x6ec1508d17104a)) (q (w 0xc4c17f88c7119e 0x2642fa8ad911b2 0x1e403b807b11de 0x16e47580951186) (w 0x1de38183fb0b11 0x16a03cca8b0831 0x15ac47980970dd2 0x1ee1b786c280b7))) (q (q (w 0x230a04bc1a1038d 0x16e02d8095062e 0x1a9204aca370e1d 0x73451f40998dda) (w 0x90411e81f887f7 0x1c361aa86ac8ad7 0x21da387c5351555 0x6401547a786aa)) (q (w 0x230e1c48c2c905f 0x2a3a435c01510d5 0x5441b48c780b6 0x233e02d8013002e) (w 0x5c3e048d39596 0x235e02d80150026 0x3302465c0b51195 0x9dc42e48df8342)))) (q (q (q (w 0x239e15e8a2290bb 0x32da475c3cb141d 0x15d467148ef8caa 0x26862b88c1a91e7) (w 0x304a4fec5651631 0x157c6734a0d8926 0x288e4388c86941f 0x31da441c3db1105)) (q (w 0x136c2144a37806e 0xe36280028853 0x1251fc6c50009 0x21c3324a8b83ea) (w 0x52c03446638cc6 0x17bc1c0466580b6 0x2a3e2dc8adc8703 0x28fa001c2c90005))) (q (q (w 0xb245454a3f83ea 0x2b663c586aa9517 0x334c01f803d05e9 0x152461380150026) (w 0x16c4354add80b6 0x7ca58cc27f10d7 0x11841fb4b5b82fa 0x1f6a5c7c41d083e)) (q (w 0x16c00a80170026 0x306e32e86dc9827 0x151c63bc65b0db5 0x33061d98c1a990f) (w 0x134258dcb1b16ed 0x11942954ce381d6 0x2b9c27f84f7029e 0x120c22c80da99cf))))) (q (q (q (q (w 0x53c231852a8907 0x343e24184ff09ee 0xdfe497837f1255 0x20d268bc55d0af9) (w 0x1b6a690c05b0026 0x2d6e02d86df16b6 0x2542691c0b5025d 0x18c2954d258bea)) (q (w 0x13dc0a7812e9a4f 0x6ec4884d2989fe 0x24dc44f82089a57 0x2544488894d11a2) (w 0x2c2658486aa9a5b 0x248a697c45d088d 0x298a698c9250552 0x11ec5764a638abe))) (q (q (w 0x1b3436484e504da 0x1c9a699ca330ea2 0x30404783590aaa 0x1bfc4f9842f022e) (w 0x267c3b9878110ca 0x8d424c825b136a 0x19c433983e90326 0x157c67b8b050afe)) (q (w 0x20e402e883d0bd6 0x27dc41987511026 0x2bd441d87fd13f6 0x108c4fb45558a22) (w 0x21965ab8af48e4f 0x26d63ad88450da1 0x2c1607781290175 0x24ba69ac0a90231)))) (q (q (q (w 0x144924d3785aa 0x34ee42289a89a73 0x1f269ec17d0175 0xe9446c4d3f81de) (w 0x194436d48d9874e 0x350e24c86709a83 0x133a6a2c6311259 0x5dc6914d478806)) (q (w 0x352633086e29a47 0x8b26a5c0f105e9 0x11126a6c01d087e 0x26426a7c48907ba) (w 0x8aa6a8c05b0de6 0x17742ba822b84f2 0x2d2c5de4d538bb2 0x2a22367c6cf1aab))) (q (q (w 0x5a411e81410e52 0x7e416782d308fe 0x163417182e71966 0x26cc389878d177a) (w 0x16043f387ef1416 0x5a60eb855d0376 0x3d2544c1811809 0x53c6914c05815e)) (q (w 0x13fc51784f71aaf 0x28826adc48d1ab3 0x176a510c05b002e 0x105a6aec05b0c16) (w 0x144457a4d5f8b52 0xdb602d836c9ac3 0x358e36e8b1905e9 0x151c00a8c270fad)))))) (q (q (q (q (q (w 0x4a6b2c05b0a92 0x16c6b285490a8e 0x150c2a288549acb 0x5c3a3485580b6) (w 0x94c16d474780b6 0x16c00686bd1acf 0x33f62af8cfc9ad3 0x16c28e851900d1)) (q (w 0x54020859e9ad7 0x16c4358013002e 0x1016202859e90d7 0x6f45048245059d) (w 0xd140bc8cba9adb 0x9146084cbb8696 0x272e02d89ca9adf 0x271a305c05b0c15))) (q (q (w 0x16c03449c780b6 0x7ce02d81f280d3 0x27aa024c05b0091 0x16c4fc49eb80b6) (w 0x273602d89cc93f3 0x28ea56bc05b15ad 0x16c5254a3b80b6 0x2a0602d8a809497)) (q (w 0x1f42559c05b1565 0x16c60147d180b6 0x2d6602d8b589807 0x5a613c05b184d) (w 0x16c009401780b6 0x5602d80148027 0x185260ac05b1829 0x16c60b461580b6)))) (q (q (q (w 0x2b4e02d8ad2982f 0x32824c8c05b1321 0x16c5c84ca180b6 0x312602d8c489723) (w 0x20d2430c05b10c1 0x16c006483580b6 0x2b6e02d8ada801b 0x337a66ec05b19b9)) (q (w 0x33c262405b80b6 0x191c324801299bf 0x8ae1a0822a9ae3 0x13426b9c21d0689) (w 0x337c06a8d2315c6 0x299c5764d75898a 0x109c4e24aed8d96 0xdcc1b880689aef))) (q (q (w 0xd9c1b280689af3 0x89611280149af7 0x17ea6bec5f517bd 0x14ec394899f0a1a) (w 0x29241ab86cd14ce 0x208c519838b104a 0x1bf439485fa8a1b 0x1dda1abc38d06ae)) (q (w 0xe2c28683570c5a 0x20944118a491466 0x1d3c19085be86af 0xc8642388450e3e) (w 0x31221c6c60f0019 0x2d9c587450d8de6 0x148c00645fb8c62 0x2acc1c686bd0d76))))) (q (q (q (q (w 0x183e1b88a06871b 0x13dc092843b00d1 0x119c03446fd89f2 0x1dde26284c102aa) (w 0xdd61bb837500d1 0x1a1e343868304ad 0x8b25b3c63918b1 0x9bc161829d0c0a)) (q (w 0x1a40a78ccb068e 0xd2262cc469049e 0xc5c034824d101a 0x1bcc62c83c502a6) (w 0x9c414e4c5988d2 0x35fe1d686e284e3 0x34826c0cc2709ad 0x2f7a6c1c65f0cc2))) (q (q (w 0x15bc01e4d859492 0x164426b4d878ae2 0x301a2c8c86b119e 0x7ac2b880150cbe) (w 0x103c009804083d7 0x1d7c3904d89881a 0x19343278d208ebf 0x196432b8d209b17)) (q (w 0x363e6c385a09b1b 0x1f526c8c0f109ad 0x228a6c9c013002e 0x361a6cac9a7090a) (w 0xd1a6cbca1301e2 0x10342d04d99872e 0x367658c859c9b37 0xf2654c3b51951)))) (q (q (q (w 0x352c6c18d871b36 0x360a6cfcca905ea 0x10340204d8381e6 0x101632f84049b43) (w 0x360600b84091b01 0xaa6d1c5ad0809 0x5a6d2c4c71122 0x2fba6d3c3b3076a)) (q (w 0x7cc26a4da986aa 0x1b7c36d83b51b06 0x164641a85909b57 0x15bc6c082f30b41) (w 0x7ac6c485910102 0xbce1d983b50daa 0x360c4ff8da109ad 0x352a179c2f30dc6))) (q (q (w 0x364416086e30b2e 0xecc1da8d888b23 0x164600c8d910b22 0xbce2c882f31b55) (w 0x198461381eb181d 0x233a2c8c2f30a92 0xecc0f5883507be 0x151c2a485910dba)) (q (w 0xecc6b141eb85e6 0x7ac07882c10026 0x7ae17985470a92 0xb0400981ed1a95) (w 0x367c26689a087bf 0x16822c8c1ed05ea 0x164434d82bf1b42 0x15242a383df03da)))))))) (q (q (q (q (q (q (q (w 0x2b7434d88ce87bf 0x7ac36b86d307be 0x7ae17985490a8e 0xb0616082bf181d) (w 0x3482179c5a5185d 0x269c50985490a8e 0x16460898c5287bf 0x1b8a2cbc0eb1a41)) (q (w 0x1fac27e46d58caa 0xadc648483595fa 0xf1417f818c93ff 0x2c6e2b28b1a95bb) (w 0x267a613c0151b25 0x1a82617c385070e 0x314e5de8a319462 0x32460be81770699))) (q (q (w 0x352e034843b1829 0x1f126c0c4690bb1 0xa8450247c589ba 0x360e57384f6940b) (w 0x257a6c8c5bb1225 0x364e4b2895d0aa2 0x261c4c785511301 0x36b629e84f69b57)) (q (w 0x1a726d7c3690d85 0xa5c12b4db18ae2 0x36d62af8b4e9b67 0x25f448d8985125e) (w 0x122427a84ce9b6f 0x1a726dccafd1b5a 0x17ec4bc4dbb8586 0x6b26dec98f1302)))) (q (q (q (w 0x17ec4be41ef83de 0x251a6dfc98912ea 0x24844bd89350412 0x5a245ec8f1117a) (w 0x251449981698542 0x22e44768979123e 0x370e0eb85fa9b83 0x24845b18b4f1269)) (q (w 0x25fa6e2c98f131a 0x2aa454745f18be2 0x25fc4bb898b194a 0x260465289789b8f) (w 0x372e2f58b4e9b93 0xeee1de83bb0d19 0x262a6e6c5711b75 0x24626e7c97f14c6))) (q (q (w 0x1604547892d0376 0x133a6e9c8511ba3 0x28ec3614dd58822 0x25742b2895a9baf) (w 0x376e2b2858a9bb3 0x6962d081a50d39 0x2ab26eecaff1301 0x2a0c6e94aad8546)) (q (w 0x377e45d857c9ba7 0x377c6eecddd130d 0x4bc0a584c49bbf 0x378e00289529bc3) (w 0x4ba6f2c00512a9 0xb544a84de78296 0x144ab894d1bd3 0x372c4a74deb9bca))))) (q (q (q (q (w 0x37b600189551222 0x13ee0c0817909f5 0x1b346f7c6a11319 0x1f9c4ea8a331056) (w 0x371e6e3898c9be3 0x1f9c51986cd0141 0x1b326f9c52d0b02 0x6444c4aa5954a)) (q (w 0xfdc57384fb00ca 0x9e42ed4899803a 0x282c43f4df58502 0x251c56f81d70fce) (w 0x263c4bd89831312 0x157c6f94df79242 0x13f26f9c983131a 0x5219ac6c3066a))) (q (q (w 0x37ee0c08df98732 0x22ec4c085e5130d 0x211c02e8dde9bfb 0x377e4288df70d9a) (w 0x36e45738dfb09ed 0xec400a48999132 0x88c0d64dfb875e 0x646f088349bff)) (q (w 0x37d244cc0831132 0x242a44cc8990aea 0x277c4c44de189ba 0xe7c6fb4e019306) (w 0x6040bc84f89bef 0x380c44c80149c07 0x70c12b48999b72 0x36e47018df89c0b)))) (q (q (q (w 0x2b7c4c748999132 0x381e26c89629b73 0x23ea704c2d51309 0x14705c94909b6) (w 0x383e45d86ac9c1b 0x273e4c089cf130d 0xeee14084130775 0x363a708c3db0d39)) (q (w 0x371a6c7c4d3016a 0x379a6c7cd8f09b2 0x38044c64e138162 0xf946c78d929c2b) (w 0x9f414084110706 0x16d46ef4d8f8a5a 0xe7c6c78e178b52 0xe0c1f283bb0a7e))) (q (q (w 0x2b9c27e84f70a5a 0x348c0a686c28777 0x13f41dd841109a6 0x331436143bb95ce) (w 0x25fc6b0898a9b1f 0x144a44e1992c2 0x4c42183f69c37 0x13644a44843802e)) (q (w 0x387e57384fc9c3b 0x13ec70f8dad1085 0x373a1ddc3bb15ce 0x1b344238a750d42) (w 0x25926d6cdf11b72 0x384403f4dcf98ae 0x226427e812d067e 0x21fa6f8c3bb15ce)))))) (q (q (q (q (q (w 0x34845174e1f83ae 0x2b9c27d8411135a 0x360c2968dac9c43 0x388e710838307ca) (w 0x22a712cdf10b5e 0xaf470885a90aee 0xf9470b4e119c46 0x16ac62e4e178a5a)) (q (w 0x360c7088e168b57 0xe0c7108e231c4a 0x31766f883bb1132 0x13f46c1c12d181d) (w 0x38460e482569be3 0x317270bc53d002d 0xcd657383bb066a 0x5e41ddce130989))) (q (q (w 0x25e219ac335106a 0x303a62ec9810c62 0x14f4710c0170026 0x35166a2892a9c47) (w 0x262c4c28da91261 0x2492712c95312fe 0xf640404e279a56 0xf6c6074e298fd6)) (q (w 0x18c43684e2b8d3a 0x4b419f8e2a9c5b 0xcd619a8899106a 0x38ae4a785e712a1) (w 0x24d2717c37505b5 0x36a64c189891b52 0x38c64aa8a3f123d 0x2442719c669119d)))) (q (q (q (w 0x263a672c94d19ca 0x247a6d4c9571b52 0x26044a2897918de 0x2db615d8b6c9c6b) (w 0x38de26280af09a5 0x38e6009848b19dd 0x38ee4ec8e2909ed 0x38f61408c2b1aa5)) (q (w 0x210e573884309f9 0x124c67880671aa5 0x38f442184f7141a 0x25da506cae709f6) (w 0x38264c6898b1c12 0x266403f84111c6d 0x226419a8a0d0502 0xeee1dd84f89c6f))) (q (q (w 0x38dc44c8e031c45 0xcd45068e030776 0x302c0094a0d9132 0xa044cc807e9817) (w 0x17741a084fc9c6f 0x16bc2d4866a9c7f 0x390426c87469c83 0x124c00b88090102)) (q (w 0x13dc71b8e3f0db2 0x226457384fb19de 0x330a27dca0d066a 0x390e68086d993b2) (w 0x391650683351132 0x134a723c8bd1311 0x104466f84c5180a 0xcd444c83a91c6e))))) (q (q (q (q (w 0xcd627d8e03141a 0x303a602c017181d 0xcd444c83f11c72 0x13ec7018a0d1c8a) (w 0x13ee1b682da866b 0x22660a78179025d 0x2a0c52486ab139d 0x226429f84fe941b)) (q (w 0x226427f4cdf8036 0x2b9c19a802f0036 0x2bc64288af09c6f 0xe0c6d64e459bfa) (w 0x2aec4bc4e498a5a 0x21447228987139e 0x16bc2da85a91bee 0x14b428083831c92))) (q (q (w 0x337c71b81811c2e 0xcd40178ae707ca 0x1af40068ba49577 0x6c36b85431b4e) (w 0x2a946f946d7803a 0xe0c51d8257035e 0x1684428827304f2 0x2734296828104fa)) (q (w 0x9ce36b81811c2e 0x1a7417783170945 0x13fc0c0827309a6 0x33c400d88991576) (w 0xf945738411005e 0x2612139c33508ca 0x13fa177c98b19ee 0x1b5e04281790fd6)))) (q (q (q (w 0x375244ccdfd1419 0x2bbc4aa4a0d8a7e 0x36b2552c005129e 0x2834296838307ca) (w 0x375419a82730a36 0x16a41868aa49577 0x146c28083e50b6a 0x2aec19a8a0d04e6)) (q (w 0x38f469084d284e7 0x37540c084ef0a7a 0x9ce13983350822 0x24744bb81151285) (w 0x2d3453a86a112a6 0x29d605d807c822b 0x3022552c8af00f9 0x2aee10f80150aea))) (q (q (w 0x2bbe4bb855d05dd 0xeda5d2c493002d 0x6b403f43b78576 0x55c0ac82da835b) (w 0x24bc5c2892c9813 0x14f400a4cdf94d6 0x337c71586aa9b4f 0x5c14085a099bf)) (q (w 0x37ce0c0853d118e 0x1f26fbc00512ad 0x38ae34e88af0576 0xcc619e833104ad) (w 0x176c2ef84410cd5 0xcd271bcdf50442 0xadc27d4e3d805e 0x391629f84ce89f7))))))) (q (q (q (q (q (q (w 0x1a826e9cdd31049 0x392e6fe89d793ae 0x14fc72281f30db5 0x388e00a8e229c9b) (w 0xeac727c4cf0a7a 0x5f40c084d49ca3 0x1a6c2ba8a749ca7 0x395616181c894eb)) (q (w 0xd2c27888cb09a9 0xadc27d830b0492 0x1a8272bcd6b06ca 0x39666e38dd39ba6) (w 0x39641108abb1c21 0xa6472b831b1b82 0xe641cd839706ca 0xe0c1f284110b4a))) (q (q (w 0x35ac25f827308ca 0xcd471e851b141a 0xb141618c0e9577 0x1b5a72cc69d1caf) (w 0x14f469046d78302 0x2aec2db89a71426 0x2aee139839b0732 0x133a728c3a91ca1)) (q (w 0x2e1c4c74e5b89de 0x21146e44b879312 0x214470a889915e2 0x33fc6074dc99bfa) (w 0x88471b85750d36 0x146c28083831b92 0xf942d68d6b06ca 0x283455d85b304e6)))) (q (q (q (w 0x125255dc3351c7a 0xec400b85430ca2 0x191c00b4dc9875e 0x6047248df51332) (w 0x104c6e483db07ca 0x9cc55d83d907ae 0x177a6e4cad719ce 0xfc46e44e158442)) (q (w 0x157c1774dc99576 0x37cc26742ef92fe 0x5c29e84949be7 0x37cc72286630732) (w 0xf5c1ec82730dae 0x104c6e48abb07b6 0x13fc0c08ba4892b 0x177c6fa89990682))) (q (q (w 0x1254331c3db07b2 0x395224ac2731576 0x2bc46e04abb856e 0x2bc66fe831b1ca2) (w 0xadc27d81c3163d 0x37264288ad0974b 0x16d42d48ba515e1 0xfdc25f851b1ad6)) (q (w 0x9cc28083e50822 0xcd423284950b5e 0x124c53e808095e3 0x396c2ee82811c82) (w 0x8841ce8e370aea 0x10441fb8d6b0b52 0x119424a85af04e6 0xcc219acaf1066a))))) (q (q (q (q (w 0xe6472743319576 0xcd433186d707ae 0x18c44be427384e6 0x18844b9433592ea) (w 0x257219ac3350c4e 0x2143f5449589b2 0x29f627b83bb0cc7 0x1a32578c013025d)) (q (w 0x146c0174ba5852a 0x38de0dd89329be7 0x254c4a183891b8d 0x24fc61088be9b8f) (w 0x298e531894e9c7b 0x26044a286311351 0x2bd2724c95512f2 0x260c4c78db91336))) (q (q (w 0x38f41c48a629b73 0x25541c4894494c7 0x392453186cc9c7b 0x20944118a831466) (w 0x395626d89609ca3 0x39443504e5b920e 0x37844c64dc79b8e 0x33ac0504e519b8e)) (q (w 0x134a72ec98d1b8a 0x13f40328e5f9a46 0xbc730c3f715ce 0x399617b8dc49cc7) (w 0x28cc36482f71a89 0x21446f686a11046 0x254c17b80049bdb 0x21442968e651bda)))) (q (q (q (w 0x36e42808e5c9bdb 0x21446f68e511b8e 0x28341f285a50b66 0x298a6e3cdd50a5a) (w 0x1a8471e88251506 0x2aa445f4dad9b5a 0x262c4a185eb116e 0x2b9a6f6c95312fe)) (q (w 0xbd272ec4f714fa 0x384a2c9c69d0b26 0x20d452e8e6582f6 0x1942088e5e9ccf) (w 0x399c1fb8ae709fa 0x371e6e38df31cba 0x24e272ec1bb121d 0x238c6984e5f8712))) (q (q (w 0x399e70982da9a63 0x1b72734c7f700f9 0x399427e4e6b8dde 0x15d401e4e6d89ee) (w 0x39be269869d01e2 0x1a2515ca2b0d41 0x47c0948e699cd2 0x39ce73684c49ce3)) (q (w 0x39d62ba821f0bbd 0x39de2ba82250bb5 0x134c057c0af181d 0x39b42208e771cf3) (w 0x371c2088e61098a 0xeec2968a849cc3 0x5461387d71086 0x18743248d710c8e)))))) (q (q (q (q (q (w 0xeee5068dc71cc2 0x2532421c3550659 0x144a98e271456 0x3640698e689457) (w 0x28341f284c51456 0x169421d85b315ce 0x35c66e383bb01fa 0xdd40348e0500f9)) (q (w 0x28ac26280d901a6 0x16946b8867f0baa 0x3f421d8ae70b66 0x28346e383e50776) (w 0x213c46f8e2e8777 0x37522eacc2b0bba 0x12fc3fb85d509de 0x1756232802f1ad6))) (q (q (w 0x35c61e2830b1979 0x371c13985d50cfa 0xdd40178d6b0532 0x3bc05d45d588ca) (w 0x39c43fb807d0576 0x29d47154e619456 0x19f41e2817302e2 0x28ac1ba85d51cc2)) (q (w 0x35ac2d982990b4a 0xeec232802f097e 0x371c13983e5141a 0x45608a884682e3) (w 0x164c6e78dad1bd9 0x3f42968d231752 0x2b9c03284f709fa 0x16dc1f2802f07ee)))) (q (q (q (w 0x92e12582da8777 0x13122c9c48d0fd5 0x175653e88351cca 0x36b253ac2b91b61) (w 0x134c607852d01e2 0x36e42db8a75099e 0x157c67b4a7d85de 0x146f2894f12a2)) (q (w 0xeec2ea850114fa 0x9cc1f28411141a 0x2b8457143bb82e2 0x1942d684f709fa) (w 0x298a53ec3f715ce 0xb544a04a639552 0x17562ea8a7c9553 0xcd444c88451799))) (q (q (w 0x36e420885ad10a2 0xeec50685d50a02 0x13da1ddc17107ca 0x1c322eac6e30b26) (w 0x86c42e48999336 0x34846c685db0b42 0x20542678a130a82 0x5c42db84110ada)) (q (w 0x1ccc4954a7d8776 0x95a5e6c94d12ea 0xa5c0d481c10782 0x2544535892e8353) (w 0x36b626e890894d7 0x235c00a866d003d 0xf12336c0131826 0x371e03f8e7704ea))))) (q (q (q (q (w 0x341e6e380151a0d 0x341a6e3c5751cf1 0x1a40aa80d102a2 0x329c61341519b8e) (w 0x304e60988d7002a 0x2a1404fc09f170d 0x187435088251506 0x329e296821b0bb6)) (q (w 0x329a609c0131825 0x14f460981511b8e 0x20945418b8682a3 0x18742ad86a1150a) (w 0x13bc10d8c2b0bbe 0xf940a884c51ad6 0x398c1fa852d04e6 0x16b429e8c130822))) (q (q (w 0x253445b893c82a3 0x250445b89508437 0x5425c3c21b0c4e 0x37545068e090df2) (w 0x5c41dd8a7d0b5a 0x177a0a8cdd50a82 0x375a0b8c5d904f6 0x37cc2088e6307ea)) (q (w 0x1cf4350415182a2 0x233c4d088368777 0x268615489428e7b 0x20323afc75f037d) (w 0x32fa53ec3c50626 0x99410a4c2b82aa 0x46a194c32d0652 0x6b43354ca782ca)))) (q (q (q (w 0x8940d6c5db1632 0xa3e1478256844b 0x131264ec4411939 0x81c1e24cbf81aa) (w 0x341e5988950840f 0x25225c3cb870d91 0xf26e3c9550a22 0xc49640b5816a)) (q (w 0xc4974ded929e 0x341c4a74e2b92a2 0x179c3394b3b9676 0x398626c895a9a0f) (w 0x3922731c10305e9 0x1a7271ace351696 0x30745664e498582 0xc4406e4e6985fe))) (q (q (w 0x14444c3431185b6 0x17462e8869c9cf7 0x384a696cd2d1249 0x20d43f58e7d810a) (w 0x15745b94e7f9cda 0x263c4bd898912ca 0x20403e8c1296e7 0xc340a84c1380fe)) (q (w 0x28340a885b51bd6 0x5442d481510b5e 0x37cc37986ba9d03 0x19aa0a8c1511d02) (w 0x526f9c5d902e2 0x34544e24dff9bfe 0xf45178c129d03 0x32e665c87d69d07))))))))) (q (q (q (q (q (q (q (q (w 0x2fc258bcb17151d 0x3f429e80150446 0x33bc15b8cb909ee 0x32e60a8827315ce) (w 0xc42742c51112b9 0xd8c15b83450342 0x32e42d785a91d06 0x1ec1fb841100ca)) (q (w 0x5441398ae719de 0x87461f4cb9805e 0xadc1b68069068a 0x131406c80d307ea) (w 0x54465c827319d6 0x8741108576987f 0xdb403483450d3a 0x9cc06c82b707ea))) (q (q (w 0x16a465c84c502a2 0x2f7427d4c3f987e 0x119425f8d6b06da 0x9cc15b8cb9187e) (w 0x8a41a64bdd82a2 0x32e638f85be987f 0x263a675ce7b12bd 0x38ca73dc9870c42)) (q (w 0x3a1e03f808100fa 0x247c4998db51301 0x38de71b891e9b6b 0x1f52744c33516ad) (w 0x3a2e00f87cf0aa2 0x15c46ff81e90029 0x1752746c2c303d3 0x14b47454e8f8a7e)))) (q (q (q (w 0x1682745c3e51c76 0x296a748c48f0926 0x3a2a52dcb310c42 0x20d40968e8f1b9a) (w 0x3a2e2d2815104e6 0x3a3e13986551789 0x1b0a749c2c50d39 0x54437e8e9586e2)) (q (w 0x5447498c0e9d2f 0xd3274cce8b0ada 0xb0c11480150256 0x3a2c40a8caf1d32) (w 0x1a240ac15104e6 0x13dc27c845b024a 0x54429f8e3a9d17 0x3a6463a87d49d33))) (q (q (w 0x33bc3eb87c10f9e 0x54471d852d1946 0x1bbc5d24c75902a 0xf947254ba58ca6) (w 0xd141b88e0910a2 0x392e1618e8b043a 0x2b7c74cc3350d91 0x20e4419805d1466)) (q (w 0xd141118da69d37 0x3a6c707834f1d3b 0x14b416183e51b56 0x392c65180fd1b5e) (w 0x9cc40a8c75141a 0xd941a24dab82a2 0xb0c1398e8b043a 0x3862725c15118ea))))) (q (q (q (q (w 0x1b244228a49150a 0x5414a82830c3a 0x14b434e81a70a7a 0xb0c1b2806907ea) (w 0x21446e2812501fa 0xa0e65184fd0676 0x7140d5853d1bfd 0x9cc141834517c2)) (q (w 0x36ac40a8c750586 0x5447258ca301fa 0x263a0d5ca0d17ba 0x6aa0e2c983162e) (w 0x5420d5cdab0b66 0x95a0d5c1ab1b5e 0xd1453f8abb0cfe 0x205413985b706ca))) (q (q (w 0x6ac0a886fd0442 0x2836564866c8507 0x39140d685751825 0x4ac4ec89e504a2) (w 0x1fc50641ad8442 0x6b41a282c30fae 0x88420882830b66 0x1bf474b84410256)) (q (w 0xf944ec84f709f2 0x6ac40a815104e6 0x4b46338e38835b 0x2ea141c545058a) (w 0xb0c61f4a0d82fe 0x13f419d85de9593 0x1f5456085da962f 0x2f8616283370fae)))) (q (q (q (w 0x17643eb8ac10fa9 0x1fc6824ac199de 0x2a1261fc2c5066e 0x7c3ea8c758c4e) (w 0x38e2682c7d70f82 0x1a40aa8d05141a 0x30fc1a68221044e 0x13d45648c9d0a5a)) (q (w 0x39e42624a0d962e 0x2b062968ac115ce 0x9cc56086451cd5 0x10440d681ab02a2) (w 0x1a6c6c183469583 0x2b060a882731582 0x2b045ebc2c317ad 0x2b060d5815104e6))) (q (q (w 0x3416110836700d1 0x13d42968be1069a 0x34142ed4be1962e 0x2c5c22d8be10c8a) (w 0x1a6c27a8bae97c3 0x6ec5c087e4975f 0xfc01e87ad05ea 0x2ebc67787d70f9a)) (q (w 0x2f861a78be10d36 0x341647984f51591 0x6b46828bdd17c1 0x2b0413981510356) (w 0xb147414ac18b66 0x341427a86c3068e 0x10441398151035a 0x2f860d588151582)))))) (q (q (q (q (q (w 0x176436986c11d05 0x32745f08cef1be6 0x5440d581ad1a0a 0x2054560841104e6) (w 0x1b0c6778e828d83 0x6b468286c1175e 0x104413981510356 0x3a0a360c8151582)) (q (w 0x35e46828a0d0506 0x19b2506cb1708b6 0x19ac54186d30d76 0xcec35085dd104a) (w 0x3f43eb807f0102 0x28345d78cef09fa 0x341456084110d82 0x54413983e5035a))) (q (q (w 0x16bc0d5c1ab102a 0x16a41628c12835b 0x177a336c4f5068e 0x304c2b686c19a1a) (w 0x6ac3368cef09fa 0x6b4139815117ae 0x338410487ac8cdb 0x13d41a38a970b6a)) (q (w 0xc601d80310636 0x30a201dc3430bbd 0x1b0434d83450ba6 0x1f343ed803109fa) (w 0x3a3c14187c1003e 0x2f5c0d58bdd0cda 0x1b640d6827302a2 0x5441398bd70d86)))) (q (q (q (w 0x16a461f869c8063 0x34140d5848b175e 0x304a336c27302a2 0x33bc58b86c18ada) (w 0x9cc0a88d050cda 0x17d43a0857c8cdb 0x1f0400f87db0aba 0xf943368e8f0506)) (q (w 0x34140d68031069e 0x37c2141c27302a2 0xdcc1b8806908b6 0x5441398d050506) (w 0x1b042ed42838062 0x16bc220807f1c82 0x15d40f4822486e7 0x16bc220815106e6))) (q (q (w 0x7a42e886e283d3 0x2794095833b04a2 0x13dc27c86fd1d2e 0x9cc018828313b2) (w 0x1f92018c1ab02a2 0x1f043d6808b1b86 0x33bc2bb87cf0faa 0x24620f4c5a30b62)) (q (w 0xb0c74e422597b2 0x3f429681e90507 0x16a460943739946 0xa0c2d8cca319de) (w 0x14fc65180fd06e6 0x3a2c1618d728507 0x9cc36182831c76 0xa0e01881ab02a2))))) (q (q (q (q (w 0x328c29681e90b61 0x22c0f741e98a7e 0x292470789ce83df 0x1b24423884500ba) (w 0x6b442881c5066a 0x7a46d8852d07ca 0x328c27e8339069e 0x5440d582830062)) (q (w 0x7163758af6835b 0xc046e08ad11c1d 0xd3c18d83e50b6a 0x5442881c51bfa) (w 0x7a46d881ad0a86 0xce407e81ab17ba 0xa0c0188ca309fa 0x6ac0a88a0302a2))) (q (q (w 0x37046e48e0e835b 0x7bc66681a71cc6 0x2b9c6fe85b5098a 0xdc412885af010e) (w 0x27943f5833b1b62 0x13dc27c8e3b1d16 0xa0c1a781ad13b2 0x2f7413983e50062)) (q (w 0xc60d581510636 0x3f464e8171002d 0x1214249868c8357 0x7a62498c84835b) (w 0x5c10c829104ad 0x35ec00e81c903d2 0x104c1f785b300d2 0xf6427e80fd024a)))) (q (q (q (w 0x6b400b41e98062 0xdb41a28219048e 0x7a415b83ef00d2 0x13f407e812504e6) (w 0x3a420d6c03107b2 0x86470b41e98396 0xfbc034868703df 0x2dd2141c01d0392)) (q (w 0x16cc14143738a22 0x7be0f780688507 0x7ba209c4d917c9 0xa0c15b834507de) (w 0xfbc6bd41ef84e6 0x13f40d6812503de 0x6b601883d901fa 0x29f20f7c219051d))) (q (q (w 0x22fa141c2970df2 0xa3e4bf89850a9a 0x8640f78abb0689 0xfbc03442838506) (w 0x14f400b82730506 0xce434e4283824a 0x6b41ed828307df 0xc41ec84fd01fa)) (q (w 0x179414741ad8a7e 0x244a141c97f130a 0x1b0a147c9270376 0x13f40d683db07de) (w 0x16820d6c03107b2 0x8b41f7c27704f6 0xbdc1858e508a9b 0x14b42d285b31456))))))) (q (q (q (q (q (q (w 0xf6c0d583e50b63 0x6ae01881ad07b2 0x1682103c6f9040d 0x1be41e28bed04e2) (w 0xf6c1eb82070b6e 0x2b8c0a48063198a 0x3f413981ab0036 0xc41ec84fd035a)) (q (w 0x3f46c741498a7e 0x6c0d6814909fa 0xf6427b803107b2 0x331473341498062) (w 0x6b62af89808357 0xf5c00d8b5d09a5 0x52401883d901fa 0x35ec0f780688063))) (q (q (w 0x7be24986688293 0x81e29e8541002d 0x377c71a8a631d31 0xd32138cb730602) (w 0x303a10ec2c3043a 0x35ac10e8aa1058a 0x54423283f709e2 0x81a0a8c03104e6)) (q (w 0xf6c01884ef02e2 0x35ec1a4421d82a2 0x17461f8815087ef 0x25fc4bb863110c9) (w 0xd1c15e8dc11ba6 0x16c4280831b16fa 0x14fc6dc85a50b66 0x14b4280827307ca)))) (q (q (q (w 0x14ac0ac821d09e2 0x16c601884650ba2 0x14fc6c984d905dd 0x14b428083e50b62) (w 0x16c62e8821d0062 0x134a336c37113c5 0x28ec1e28c1d020a 0x14841eb84650dea)) (q (w 0x27340a882070522 0x41613980310b62 0xa5c51d8ba70789 0x1364141898c82a3) (w 0x17441f2852d1b26 0x41610e853f020a 0x1a8c1e2421d8b5e 0xa463798ad28507))) (q (q (w 0x25d44a081d71b7d 0x9bc14145b19236 0x14ac0a981591996 0x1a1c33689cc8d0f) (w 0x19b414882708cdb 0x134c6788d211be6 0x174420885b50b52 0x87429f853d0a82)) (q (w 0x14b4232827307ca 0x41401884f109de 0xa646bd82568063 0x8845eb81c9020b) (w 0xc46ea41c99af6 0x244c0eb89388063 0x247459f8930843b 0x4ac27f427192ee))))) (q (q (q (q (w 0x27f44bf4273802e 0x28143d644ef92ee 0x1f343f287c10fae 0xd2c13c822c8ba3) (w 0x19c693466d96fa 0xa940e887308d0f 0x1dec14541b18362 0x2a846b5468d8e52)) (q (w 0x110432385d88d47 0x1b4e3248b968d83 0x2fba36cc0130e8d 0x117429547319492) (w 0xd1c27f8d6b02b2 0x1d0609689d91542 0x261a3a3c42309ed 0xf8a3d6c98116ee))) (q (q (w 0x35ac26447c187fe 0x1f6e55c86ca8f9b 0x523f2c2c519fd 0x150c6a048158256) (w 0x278e6b584f8939f 0xd12502c2bd1b31 0x1b2a506c365049a 0xb0c2e84a2b866a)) (q (w 0xfdc1a587e50706 0x35ec27e85cf0886 0x298e6bd8a048ba3 0x29f61aa82a3064d) (w 0x27f23e6c0d90f99 0x11cc23e88111692 0x2a5e3fe884888e7 0x10255cc0d30991)))) (q (q (q (w 0xc843984ac187fe 0x1c9c27b4321908a 0x1c7c5248af50a02 0x18c4542852d0e4f) (w 0x33f2398c6a1104a 0x245c4958ad38376 0x1a844128a830e62 0x2b8e1fc8bca8e63)) (q (w 0x1fcc4228bcf13f9 0x245c6e5892a95ef 0x279e31d89e6962f 0x2aba398c7310929) (w 0x329423e816d1516 0x2cfe1658cc89517 0x30c257bc63115ed 0x1ed43df805900de))) (q (q (w 0x9040a288eb0f5e 0x2bd458189f708a6 0x1c7c6e88cfd1546 0x18c457b8a831492) (w 0x2c5c258885109c2 0x2b8c2c44af790a2 0x80426e804495c7 0x1c843bf871b0516)) (q (w 0x23843378bfd0e4a 0x2d3c2ff860110ea 0x295c65988251492 0x6ec350882b13b6) (w 0x2d763da83ec962f 0x25cc4968b171231 0x1cc6428873115ee 0x276c5198a8b13f9)))))) (q (q (q (q (q (w 0x20ac41181d503ae 0x24cc3508a8518a6 0x25e44c0891f18ba 0x1cc639888b911da) (w 0x1a0c45cc0310981 0x1cc656b87309517 0xc8c51b83cf13d9 0xf441fe49ed8562)) (q (w 0x1d6a57bc47d146f 0x1eec1c98af713da 0xdc03a872d0f52 0x11f438f81d703aa) (w 0xbdc46649ed82da 0x314c0eb8a8513da 0x20945418aa30c62 0x329441589db13fa))) (q (q (w 0x214435088231466 0x1fcc59689fc93db 0x14b4318891f0e4e 0x31ac6184b1795ae) (w 0x114c120814508ee 0x33f45478b0313ee 0x2924423805d10ca 0x2cb636488450e3e)) (q (w 0x27f45968ad7123d 0x2c5c36488471692 0x18c44f6885b118a 0x30c24f6c73109c2) (w 0x14dc5b34b1788f2 0x1c743e38b1713ee 0x904229814500b2 0x33f45478af51606)))) (q (q (q (w 0x23745418a490e3e 0xe325b9c8711152 0x25e4730851b1516 0x1384350882516e6) (w 0x18dc62f835e871b 0x1c243d186c90d9a 0x6e4229814514e2 0x33f45478af51606)) (q (w 0x23741648a831492 0x25e21afc8711152 0xe3455f835f15ae 0xd7e39889ed122e) (w 0xe361f585ff0af9 0x240e883fd0b19 0x25e124809693db 0x2a2e1f28b610061))) (q (q (w 0x240a5b0c51319f5 0x2a2c4c98b7389ba 0x125435088251506 0xd7e428873106be) (w 0x232224ac9cd0df9 0xdc2c64731833a 0x2ac468b4b7d8072 0x2ac65248a830bfe)) (q (w 0x2ef25cbc22100d1 0x23520eac1d50c7a 0x31f410e4ba789b2 0x137402288fd03fe) (w 0x1ca438b877b0516 0x14b426c85350a6e 0x7542ae8b7d14ae 0x2a0c40f882b13b6))))) (q (q (q (q (w 0x19bc7038ba7104a 0x7e210ec4490d42 0x984365825f04d2 0x2b5c10e8e6084bf) (w 0xd140928b96843b 0xdb415b8261868e 0x1f263e4849c8ef7 0x23f25cbc23918bd)) (q (w 0xe4426e893905fe 0x1dec4938bfd13ce 0x1b345cb89490706 0x2a0c40f88231466) (w 0x1a844128a491562 0x22844348a850c76 0x1abc0968c828723 0x1a6c2b985011012))) (q (q (w 0x12846a5846b11e6 0x19403386070876 0xe0c5cb89490722 0x28cc545881f0d9a) (w 0x18ec5418a491562 0x2a1441288230c3a 0x21a4450855d0d42 0x2aac62f86cc8723)) (q (w 0x2ac4519881f0472 0x20944118a831492 0x13641c889629013 0x11245d3821d06be) (w 0xe4600686c2843b 0x1622224c4f30695 0x4c510447188e2 0x398456b821c9143)))) (q (q (q (w 0x88422485dc843b 0xadc26084499ad6 0x1b1c57148fd86da 0x13247388de68d8f) (w 0x279e27c8d011572 0x11240e482990661 0x38420e4cd7b1ad6 0x1bf414c82210fee)) (q (w 0x35ec29688fd0392 0xaf45c68ce08663 0x1b2c5a8838304c2 0x14b46bd83310c3a) (w 0x23f626e88fa8893 0x131c5e580d31581 0x2ae626e88c09443 0x279c6b587f71441))) (q (q (w 0x279e365861d0a5a 0x249440f8bfd18c5 0x279c0028de50e62 0x2a8c52b8a490d96) (w 0x276c5be88251506 0x1124363855d1056 0xd7c10e882b13b6 0x29c435080310aba)) (q (w 0x2bdc16f88168893 0x2ef436585890726 0x157418d83310c3a 0x8c403442df9466) (w 0x244411c89c31122 0x1cb43d487bb05be 0x28cc68a899f00ea 0x208c5248ab113b6)))))))) (q (q (q (q (q (q (q (w 0x224c42d88251056 0x247c29b8535118a 0xd7c10e84490d42 0x199426242df8062) (w 0xb7c3048d6b13c6 0xb7e1af821d0a5a 0x12841fa851908d5 0x1342224c6070876)) (q (w 0x191c32488d702e6 0xcc46bd867d0cfe 0x5ce018852d0892 0x9ac17b8c2d1279) (w 0x17fc5118c5f0d96 0x1a428082310d56 0x1411c88910982 0x23740188173129a))) (q (q (w 0x14d44bc88711152 0x28cc4128a490a6e 0xb7c35088231366 0x5ce1af821d0892) (w 0x278c3328dd50985 0x14b40b986091ad6 0x5ce1af821d0892 0xb7e3bf871b06f9)) (q (w 0x2ae4198c80911f9 0x28cc36683830ef6 0x2a8c5be8dad1046 0x20944158a8313b6) (w 0x229c607437d8aba 0x264c1be86a088d7 0x724260437d8062 0xb7c39041c98892)))) (q (q (q (w 0xcc45fe80f70e4a 0x295c5248ab1103e 0x2df44128a831546 0x20ac4ed81d50aba) (w 0x72471389251bca 0x28cc39886c90c3a 0x19bc415882314ae 0xc41be86a1000a)) (q (w 0xd7c10e844902e6 0x264c26e88f485bf 0x1b2430e81c88663 0x24441beca710393) (w 0xc416f8331000a 0xb7e1af821d02e6 0x264c198c4dd1201 0xdf44a644c38062))) (q (q (w 0xc416f84c3000a 0x5ce0b9835f043a 0xb7e6b580d90989 0x4941b38a050ba1) (w 0x24945a7891086fb 0x35ac2f1855d06fa 0x2532261c2df000a 0xb7c00284c306fa)) (q (w 0x5cc3048c031ad6 0x5ce1af821d0892 0x5cc28d86051171 0x1f020b9c35f043a) (w 0x381210ec5730886 0x35ac37e435f843e 0x17464cd8b0c8987 0x1f5a1c6c5ff071a))))) (q (q (q (q (w 0x200233ec8f3025a 0x19fe323849f0806 0x1b1e1cc839b0db1 0x1774343822b14a5) (w 0x110432388f31c7e 0x1b0400b422b8d8e 0x19f409582270ae6 0x1dec4d583450876)) (q (w 0x19f615b83630456 0x43c4f682150655 0x20cc27c8b490f32 0x8e41ac852b1072) (w 0x1dcc2dc89c30266 0x207c30085d08657 0x1cb43dd832a8ba3 0x29ec0ea432b933e))) (q (q (w 0xcae2ae832b0c7a 0xe2437ec2f71285 0x13fc69184d08e37 0x1c6c19580650876) (w 0x21f429685350a6e 0x254c1c688e9116a 0x25842ae85d10cfa 0x5cc4bb891d1316)) (q (w 0x1d3c21489a08e37 0x22d443e89ed189e 0x2d4437e47319692 0x22dc21489428ee7) (w 0x1c743de87308853 0x2114524823900b2 0x23a443e8429108e 0x10a62e8855d071a)))) (q (q (q (w 0x2aac4238b490ee5 0x10a62ae84290c76 0x12f237ec8b70df9 0x313c1f484db0196) (w 0x32e2ae89ed0e06 0x32c31d80ff00ed 0x1c8438e87bd0e72 0x292411c80590e12)) (q (w 0x211c42283071692 0x39dc3eb809d0dfa 0x150429e86d90c92 0x23a445a887d043a) (w 0x15741c685110592 0x254c38d84290ba2 0x25dc48e89610cfa 0x1de0b9898b0062))) (q (q (w 0x1f5a065c8af1985 0x35ac069829906be 0xdd410e84c1098e 0x5cc01880770892) (w 0xc1e162874080ef 0x23cc5eb843b1af5 0x12740b0855886bf 0xb0c30a4161933e)) (q (w 0x89c00943758aea 0x1d04529834d0a82 0x1f5c214c12d058a 0x8ac1af84bd843a) (w 0x1dc018800512a6 0x2f5c25e422b82e6 0x254c33f8d7b0d8e 0x1124018852d000a)))))) (q (q (q (q (q (w 0x9841cb894286bf 0xf343a7829f0542 0x2d9402c87b507da 0x2924138881f17fa) (w 0x724423884500ba 0x1574474887d1af6 0x12c44c5803112ee 0x24c4115835f0892)) (q (w 0x378c0b98077123a 0x13ba03bc17300ee 0x1c9c26787f307f2 0x14b44bb897f0c62) (w 0x2d2c27741c99316 0x23a443e8b2d0d92 0x7244bb897f0c62 0x13844c580770393))) (q (q (w 0x146c260407782e6 0x9c626d89068457 0x267a03bcad700ed 0x20e44e18b4903aa) (w 0x14dc586838d0ba2 0x14b44f189610a6a 0x157447488b510fa 0xd7e09281330bc6)) (q (w 0x58225ec15f0ab1 0x1f8c3e581d51556 0x20f44e18b491466 0xe342e888391066) (w 0x21f44b08b0d0a22 0x178c2ae88e9116a 0x24744c5835f0266 0xb7c1be416192ee)))) (q (q (q (w 0x300c30381611ad6 0x5cc03b866f0c12 0x5cc4c584e10392 0x174462f832a82c3) (w 0x258429a8537071a 0x157447488b510fa 0xcae29689531316 0x247419582df0009)) (q (w 0x22da195c13312a6 0xf144a18383022a 0x4564a9837705ee 0x1f2c2ac8aab0939) (w 0x20f44e18a330fc6 0x14441c685d11066 0x25821afc55d161a 0x4540c1835f05be))) (q (q (w 0x181c099832b000a 0x21f433786091806 0x178c48e897711d2 0x262c03b86850d06) (w 0x7240b9816112a6 0x2b5c0b984e11316 0x1b04369827280ef 0x4a08ac5730886)) (q (w 0x58616287411a7a 0x23ca0b9cbfd1d01 0x110c41041838876 0x87c12b41c98ae6) (w 0x2ccc60a42df8382 0xcae2b9844307c6 0x1b0400a86491ced 0x204223435f8aea))))) (q (q (q (q (w 0xe044cd82e886ef 0x1de2d9807686fb 0xca21c6cb69172d 0x35ec13044ef836a) (w 0x13f2130c2bd072e 0x110c19581250a3a 0x160422a86028657 0xe2417e89428c2b)) (q (w 0x19fe5a18e928cfb 0x1d6a341c01901b9 0x12de5418a87096e 0x1322360c7fb0fcd) (w 0x2a043e8814d106a 0x146c5598d0b0d76 0x1b4e10c83448d8f 0xd1a37ec2a3102d))) (q (q (w 0x12dc3f9471b84f2 0x15740dd8c6f0e63 0x6040ba47418542 0x1dce161834a82eb) (w 0x309c3ea82270fc9 0x300c1af477b86be 0x2f5c1a58179024a 0x34043ea82290586)) (q (w 0x39d43ea435f93b2 0x373a3e0c4f3025a 0xc2c6f047cb80ee 0x1dc400c98d0fa3) (w 0x22e603b8c569013 0x1f540e08abb0695 0x4543f281050f82 0x4161b286090442)))) (q (q (q (w 0x41408ac5b31b89 0x22e44b28d6b0a32 0x202403b897b0aba 0x1f543038182820b) (w 0x27641af8d011af6 0x15744048105022a 0x12082c07712f6 0x4564ab80771002)) (q (w 0x4162d98077020a 0x4140c1ca4b0141 0x1dea082c077131a 0x276c195853d0a82) (w 0x178c6bd882b0062 0x37145a784490d42 0x26343e587d1126a 0x2484082897b0aba))) (q (q (w 0x41603b811500ee 0x412066c0a30199 0x60c4c641058b66 0x258a03bc10500ee) (w 0x3342082c95f05aa 0x10a460941159792 0x1374482418386ea 0xcc416a8dac8383)) (q (w 0xd7e18581c10657 0x276c51982e902e5 0x20ac4118a491562 0x14d429b86a1104a) (w 0x5ce458887911ca 0x8741c1818312a1 0x1b345558c5f0c3a 0xba45fe86c91d32))))))) (q (q (q (q (q (q (w 0x29245588a331516 0x239441288231506 0x15744c388b110f2 0x261c0b986a112ea) (w 0x1d6a0b9c92f12ea 0x1dc5b7418395ee 0xd7c0b9832b0893 0x38220b9c0771c12)) (q (w 0x2cfc356432b8fa2 0x2084261435f9492 0x29840de835e8ef7 0x23c44128a83013e) (w 0xcac49a85f5110a 0x26244c7897b0aba 0x5cc6f7817300ee 0x5ce06d8418813f))) (q (q (w 0x16da195c747141d 0x39523a3c0770612 0x13644af47c18a36 0x189c54580788f97) (w 0x204c33884970aba 0x211c424805d1692 0x1f565a48b0e80f3 0x1762404c12d0101)) (q (w 0x22e624180db090e 0x146c46ec4d91785 0x27b6224809f13cf 0xc44f684c111b9) (w 0x11240e049ed8892 0x1ef41fe4a2180ee 0x6f424c80590792 0x10943388061153e)))) (q (q (q (w 0x276c5518a091a2e 0x20944158a831026 0x307c51086a10c4e 0x27b42f1860b0266) (w 0x27b604f87470892 0x131426087851069 0x11244f389ed11ba 0xcc24f3c09f0e8e)) (q (w 0x396c4f3c9e70892 0x10ec73649ed8892 0x146c2648daf1bae 0x27c01889ed1443) (w 0x29ee4e586be93db 0x1e1403c8bd309f1 0x189c26084c5082a 0x148403cc4db12c2))) (q (q (w 0x27c4f685e30c16 0x261422489070e8e 0x10564f3897700ee 0x30c44f6c79b0efd) (w 0x17943e080789517 0x2614483841512fe 0x1d1c22489e712ee 0x373c03cc09f00ee)) (q (w 0x105604f80311442 0x18ac5de825d0ce5 0x378212ec9db1026 0x148426c8965197e) (w 0x263404f84150c16 0xf94700441580f2 0x315c4b2851b0982 0x1e44c6809f082a))))) (q (q (q (q (w 0x3a401e407780ee 0x1e603187cc807b 0x132204fc0b1098d 0xdd403f44159c26) (w 0x14fc4dd4449875e 0x1f0664c8e4d0e8f 0x391429f8b5b09a1 0x2bc400b8b208f9b)) (q (w 0x279e74289809377 0x1f02351c4f10d45 0x1f0603b86ef0a7e 0x1b62510c65319a9) (w 0x194c36e4a9f939e 0xaa41aa88049547 0xe9c1d28a9e9567 0x1dee220877a953f))) (q (q (w 0x13e255cccf51071 0x117427f4415882a 0xec4183807c9577 0x194c1d286e09583) (w 0x2b8e23484f68ca7 0x348257bc0471671 0x1a72596c3a50e8e 0x278c2ba85c90352)) (q (w 0x3bc0bb8cc309fe 0x2cb45e2865d1a42 0x351c2688dd5043a 0x6a603b87c10b6e) (w 0x1b8a599c1790dc5 0x14644dd8b39874a 0x351c03b84150a3a 0x1f040d486130062)))) (q (q (q (w 0x2cfc1d386e2967f 0xffc5904b3f80ee 0x14642688e451a46 0x199c04184150a3a) (w 0xc46a38077167e 0x6a63e081a90c26 0xe9c590cd2109a1 0x2cfe03b86e3074a)) (q (w 0x2cfa5b7c43b1b01 0x165c2684b979a8e 0x5dc268459791ba 0x19742cb4ba789f2) (w 0x351c0d48077172e 0x162457b88dc8b2f 0xcac4f34b979692 0x20e4355850119d6))) (q (q (w 0x37f46878b970ffe 0x16dc59f8e610c3a 0xc442881a91a8e 0xcae3e085970c26) (w 0x381a2cbc9ed0511 0x34820d4c1a90656 0x1d1c26881f31ab6 0x1b7c36d832b8502)) (q (w 0x20c20d4c0770352 0xfe472248318882 0xcac36f49e78b12 0x27b61d186e28657) (w 0x134259fc4411041 0x2c1a596cbc5165a 0x100c7224b078aca 0x2f0e2488d5a972f)))))) (q (q (q (w 0x2f2604280830ccd 0x23e25e7c55d1255 0x3bc6904bd389b6 0x1f3637487cc97bb) (w 0x13fa0d4c1a900ee 0x21400d843d025e 0x1d1e3a38bc497c3 0x11bc1078a8b0511)) (q (w 0x2fb624684469517 0x29f438187750e21 0x1b8c3eb8383013a 0x22d443e85750ae6) (w 0x20c45964c138b72 0x1d3c1e68c1316de 0x20ec2ae807704ba 0x6d415188330f32))) (q (w 0x20e402e8a611262 0x26142fa85010d56 0xc244c589770f82 0x254c2db850115de) (w 0x418c1a90f82 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,92367500042293),(2,139650057699387),(5,15089733908562725355524),(6,139101912670389),(7,307032101584110996091390001156),(8,7748737179928536990979777603788882),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,1080970574069645424),(20,106663500726409),(21,810733705035423890),(22,98967590600869),(23,121510263562434),(24,129758010237125),(25,162731278016519),(29,71335294344902343807885467),(30,106663500783767),(31,106663836401810),(32,109414427410578),(34,17716936713),(36,11275534473),(44,15089778950057228369924),(45,130306960498860),(46,3449189),(47,11363577187812560371741),(48,1657386792661917765),(52,13691617436),(58,14942214005766452543494),(59,1144050660432199899),(60,986405429537317021),(61,1139540462862295221),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,139100771770522),(69,15168135351),(71,12765570287405265018909),(74,1607818056279957540),(75,11476992165),(76,17114800360),(77,140754603065531),(79,117111142965395),(80,139652204839033),(86,127242468005662085500534803),(87,106663500767381),(90,106663500800151),(91,1932095923363119136),(99,1932132757136965712),(101,1058467971243352210),(102,10182981076687983411221),(109,131955422773452),(110,954848893111279762),(113,91889283267630803605291016),(115,1252017190694215698),(122,819742003801809042),(125,99740549559793661095010370),(126,120960977551519),(127,1612349146650714147),(130,9298239993616939147348),(134,4612194985665668808784),(138,14899650739),(156,3858156880637391879129872562009310750438457350),(163,124522753891449939326877716),(164,8707782039930974535836),(168,633901772900372021707311227036),(176,5111716931693953180404876351537299),(177,1270064574820999191),(180,2515273827054778924394453972156422),(181,14094708658021262049311),(183,129660762420795607546544150),(184,1062978719843958959),(185,8855365009067298291848),(186,1153044112771252383),(193,15386052784834734514226),(197,1369155862660481064),(198,88521290514584),(199,1720444884228071486),(200,195720317820963),(206,162731278016529),(207,126034132481866612198375459),(210,1071983720075411619),(212,74961998034795332267098233),(213,56221729135165843711418514),(214,138554169589859),(216,124825391345871549815398435),(223,10773132750418941878306),(224,131951596871792),(226,1148554810351902895),(227,94569275629730),(228,1071985918628880557),(229,819750800968704162),(234,1612358492499599401),(238,10846928735012546469922),(239,10847144907794660253730),(240,10847144912193109418018),(241,8781695141208057520291),(244,571996610686834115616328450210),(245,140203236188214),(247,9372026984762365960366),(248,1035923583082487970),(249,131404995747998),(259,122610244935854),(260,2535581006037317224051904484605958),(269,115460902113240587350884446),(270,129207314710723),(274,115461049606098145554186280),(277,139102919499972),(284,208915598368797),(287,1711436581904424997),(293,6678523090535762395284),(302,1914091971288031279),(303,14094645607625941917732),(304,1058466322647048375),(307,1720444884227596335),(312,136349643374677),(313,67103463590368790980288686),(321,9187527991886756577440),(322,500914421684394344904658361086213282119684),(324,1369121227842879528),(325,1369155862660497452),(326,1085496718316355754),(327,954862088324022309),(328,139104932954331),(329,8781690615065019236521),(334,1080961229026328744),(345,1338782651207984607975840436764676),(352,13020618931),(362,69827377897575),(367,71335294173751263377039523),(368,990909028090732696),(372,208915598319661),(373,1711436585461260333),(374,1153061708111864030),(375,76171477301774759427276868),(377,132507124949145),(381,215509514117186),(387,9298158932676165722259),(391,75262569062031781549850772),(392,616558219569349973360910762130),(399,139654687866965),(400,7768472397364624291697602515845179),(404,6369414459848786694579663816376346),(405,9445881515050809385146),(408,126454038732902),(409,3121273),(410,1080992568865448047),(427,7646782895129759473395760938139652),(431,69288544848913866048026031360422576132),(438,112162871140533),(441,4686036005156035477589),(442,1071985916682657955),(443,8633995072433504403602),(445,1873567268135690290),(446,68726657818669),(447,8855491124149307170868),(448,195720250826797),(453,1720444884227678255),(454,63140905975311754404091089074960515076),(456,1139540462862434485),(475,860287045637144723),(477,544968543817842708),(490,1715904446934171668),(495,17114652846),(496,116560447348790),(502,1459212463857246274),(503,1040455772025512107),(507,918838790138970266),(509,1044962122310475815),(510,179225630400578),(514,1148545463832141990),(521,14228463737),(522,67103500542409780936261790),(530,202317723713553),(532,9298217479471321538707),(548,77077802709064273244840082),(551,7343049350197241128486661276581930),(565,129204562968722),(568,13208364209366475874383),(569,38387564223372725196677199),(570,210015244394575),(577,16107839691),(586,9335110969269954240684),(590,1513271052884099148),(593,819753549076562071),(599,14757800629119163580434),(602,4169446090902021226537),(603,15385025956970049716260),(604,1085496718383702214),(605,421968579602586680676597562990033339809798),(606,12986931216839401267231),(609,8670969634171584471212),(631,52178243255081260602010120081843200026),(637,918837140468826260),(646,139104932946133),(678,70730683861140239514165410),(680,572019282264440900),(682,2535581008154745324392071835992068),(683,138555176222744),(693,1333099027826548774),(701,1387155418434150429),(712,15121510078609214046209153087049875460),(713,131407344656581),(715,1490718417781882920),(725,5050909321196418182810300444950690),(728,628946084140262211876436181086),(733,1603343596931948585),(738,1396149973036736534),(744,563006583974764585),(746,77077655076579184211435710),(760,9150639029325103300719),(761,517250301749835605489713145393023891324932),(765,572015983461122086),(766,1896077572711030825),(773,139104127639708),(775,9335110951675620638893),(777,138554573168874),(778,7383678546518012194749183076696100),(809,1153061708514443439),(817,128656485163167),(818,112161730027669),(822,579412764798977389192006615194),(827,14056842373115293614154),(829,1148557009912447198),(830,9150346238724005158971),(831,128658297020563),(833,954852741670437013),(835,138553297895597),(838,277322144661395775843974905862),(839,140203907702971),(840,9335137998565172445353),(844,237501088940082),(849,67405768890801585246396594),(859,140204444467387),(864,2974053),(867,1153060609002791125),(871,4685968447312394436646),(873,7010609527555859275949),(874,1148547113099706558),(875,1053962722549948575),(876,1117005968963780728),(893,14351864145614343290884),(894,1860040527677186101),(895,14499438098204019703812),(896,128654940856372),(897,14647012050793696116740),(898,8781713157805590405283),(899,14942159955973048942596),(900,14794631044877875544068),(901,15089787958356128956422),(902,1711436585125765173),(903,210015244574799),(904,1342130966160039973),(905,3547433),(906,70730351788226115544768659),(909,6936818042713390014618),(910,14315015698961427202052),(911,3416427),(912,14610163604140780027908),(913,14794640053176776130566),(914,14942204997467551956996),(915,15385584476995955048555),(916,14351918195407746891782),(917,3449141),(918,14610172612439680614406),(919,130869614444426742494085140),(920,13245203644419741728804),(921,1711436585461309493),(922,130869835760325128897200163),(923,3252501),(926,589329282504779927391449628818),(927,136355146301539),(928,38387342839913744695730217),(929,3186971),(930,3219739),(931,140203706245279),(933,12765570287955625025562),(934,233103042428978),(935,231453774987314),(936,3383643),(937,1387141124380270633),(938,15772041379),(939,3416379),(940,3416411),(941,229254751731762),(942,3219749),(943,1541591888941272553707278082113540),(945,3252519),(949,3449129),(950,2433145),(951,140754468700341),(952,3186987),(953,846779545692692634),(955,1067474072261599404),(957,589330491430671611160809824443),(960,3219787),(962,98966449619093),(963,70125372275003645008076965),(965,119860995530845),(966,3547445),(967,3187055),(969,140203706269883),(970,68727597662268),(971,1603402427918024802),(972,3383611),(973,3318091),(974,15772082339),(979,4612172439626294116372),(981,981897980142665818),(982,108208159095515022501929030),(984,3219781),(985,3252549),(987,2679109),(989,3252551),(991,3187019),(992,1117025214377279707),(994,927837191354384505),(996,1747458233507364940),(997,131955623403632),(998,17114833115),(999,1053948976305422442),(1000,139650124464249),(1002,1896085269292834854),(1003,1116999371088609400),(1005,4686036005156035461182),(1008,495455339551440964),(1009,3514721),(1010,986391685037899923),(1012,68727597793372),(1013,128656686538949),(1014,1071985917487964323),(1016,486442641329258546),(1018,15532653962653879164969),(1019,1071986469458256035),(1021,3383659),(1022,3481963),(1024,139654621208702),(1026,3984960623671788322857),(1028,8080606256072827879579),(1030,10805797016),(1033,3481969),(1034,8080601748624037404827),(1035,227055728476210),(1036,188181697009966716149051817988),(1037,8892375605648234561704),(1038,8892389116999288766630),(1039,1603350193733214249),(1040,1071985919098699949),(1043,16712081639),(1044,1892375),(1047,810737553594581141),(1048,41875712494137047299697119956716708026),(1050,1053963273782206618),(1051,8781690634857503539346),(1056,140204444598494),(1057,94905288791508336031121434),(1063,71939757146614470708412578),(1064,15705358435),(1065,486442641329111076),(1066,9408956492909703970936),(1067,14295400541),(1068,1769969080590188548),(1070,102266125508775),(1072,1153060608599883932),(1074,4686036005155968368732),(1077,8781695141206715383966),(1079,778263),(1081,139654688571518),(1083,4612172440176049930260),(1085,563012079788138537),(1087,1612350796187099174),(1089,76171182144862936817508547),(1091,132507124949218),(1092,140754602614943),(1093,15168086163),(1094,140754468700347),(1096,14295793821),(1098,1135026967160651972),(1100,1607853793696243765),(1102,1071984270166769859),(1104,927837192025522216),(1105,959381083128357000),(1106,1396146124410445846),(1107,15772180658),(1109,15168086179),(1111,15772065955),(1113,108208232837426736717086790),(1115,1720444882952609847),(1116,8855500134100428792012),(1117,131957099831405),(1118,5152301546758361939615233331830842),(1119,195720318378052),(1121,1396185707433091110),(1123,113262516822174),(1125,100065961246871),(1127,8781690634858308944030),(1129,8781695141208057561246),(1131,1035941175671111782),(1132,1148531167496405044),(1133,2515296122368746694291070814126084),(1134,14228324473),(1135,102266259726501),(1137,102266795630643),(1139,1148521271623344298),(1141,178126521458757),(1143,1148547113099509926),(1145,1062978718233223331),(1147,14295793757),(1150,102264782921786),(1224,140754468823259),(1225,117111143178393),(1226,117111143178387),(1227,13289054361),(1228,1071986469458452675),(1229,3121509),(1230,68727597834332),(1231,14462598659850004201478),(1232,1116992771199557683),(1233,1582191371073917402547305542893572),(1234,2089281327771555914135819929124868),(1235,1892574),(1236,1720444884026351671),(1237,104466155479194),(1238,1148538865957069002),(1239,1148547112361484495),(1240,2761035),(1241,3383607),(1242,38387453497865138430525490),(1243,544969643463688230),(1244,1724175665335251888982071854546948),(1245,4746633558828223189341617905713308),(1246,1062978719374139562),(1247,1765437995051483176),(1248,1711436585461702747),(1249,14499483139698522718212),(1250,1582216129875072045039775274549252),(1251,8781708649255677542556),(1252,140754602934431),(1253,1139541013624758459),(1254,139103053766828),(1255,1153061708514418895),(1256,15772475570),(1257,11437445230550093021225),(1258,3481957),(1259,66527702040644),(1260,999920078253678739),(1261,3481959),(1262,179225630400581),(1263,66528037658692),(1264,1148557009375445199),(1265,999919528095088794),(1266,8191345281054270775475),(1267,13209017295084924493922),(1268,1067474072664383642),(1269,130305752391836),(1270,140203706269879),(1271,17181958303),(1272,1148554810352320734),(1273,1342104578082299938),(1274,3121515),(1275,1630371791967707210),(1276,1148549312122773662),(1277,1630365194897940522),(1278,1612358492768493638),(1279,1139513522209980564),(1280,2711877),(1281,139104932954299),(1282,103366643867802),(1283,8670825501939333480621),(1284,195720318345252),(1285,3383655),(1286,1067457577842262189),(1287,1630365194897940554),(1288,1387177408666705956),(1289,1892502),(1290,140754468831413),(1291,140204713017525),(1292,136905304703000),(1293,195718640336932),(1294,66527366266918),(1295,1228871),(1296,140754603090095),(1297,569483248557709473859642834972),(1298,140204713017564),(1299,1387163115082653732),(1300,195719982514212),(1301,14094393464882962882622),(1302,208915598630972),(1303,140202431004822),(1304,2941049),(1305,3383679),(1306,14647124667723489001476),(1307,179225966002247),(1308,544964695325704212),(1309,16980213949),(1310,1058467972921188506),(1311,98964569808937),(1312,210015244476478),(1313,34156102471260893316792361),(1314,13171470721219056558121),(1315,140200283381914),(1316,3416445),(1317,16980517077),(1318,1896074820777844772),(1319,8080529691030267969683),(1320,1058467972921286810),(1321,129207314800794),(1322,169881123831858),(1323,3481897),(1324,4464607518428148195369),(1325,4685981960860928294960),(1326,139102919499924),(1327,945882304302586260768028016670),(1328,1603350194404778020),(1329,112162736890010),(1330,586854307718535750471763902618),(1331,210015244378174),(1332,1387138925356941332),(1333,114856808138313647308800092),(1334,13577366650333440614441),(1335,23892639749),(1336,3137657),(1337,69827109306430),(1338,15503630499),(1339,14765695181),(1340,17181909233),(1341,9445872506752915439803),(1342,11585118262331840045098),(1343,71939794188723605458084010),(1344,139104396091548),(1345,3416421),(1346,69827109437534),(1347,3416373),(1348,1004406083547447455),(1349,145655808500177610117556216147524916174888),(1350,1342104577746755623),(1351,1603407919570575428),(1352,130857454854370),(1353,1153061707843354831),(1354,140754603008207),(1355,3137899),(1356,1612358493171146790),(1357,196819494158374),(1358,196819964190790),(1359,77380661411839072489955448),(1360,855786745484386458),(1361,1153061708514181295),(1362,1058452577207967890),(1363,4612100382582012002340),(1364,8855256880340144021558),(1365,1720444883556876367),(1366,11585118262331840045082),(1367,193137688850243785514731831302),(1368,229256563843149),(1369,37782916823580283876319273),(1370,230905831325788),(1371,1387141124380139545),(1372,1715931938080702534),(1373,999920628009640090),(1374,130857656189159),(1375,3407993),(1376,631425590553520425547173478559),(1377,128651249950725),(1378,1085495069049110735),(1379,8744603470484557111450),(1380,1058450378587398298),(1381,1071984270166999247),(1382,140754602934455),(1383,9445881516150992003248),(1384,209464213651524),(1385,1603350194001715241),(1386,140754468700317),(1387,16980517083),(1388,1711487719396319340),(1389,140204712902855),(1390,77378263064861623882858652),(1391,13135225823437870047300),(1392,128658296758419),(1393,1067475172176011466),(1394,17114800369),(1395,14228742341),(1396,1801489334609272867),(1397,470968576149796767899684002923542193684484),(1398,63473212942080005790860637184259653638),(1400,7600896323567142273179),(1401,11363577188362316300313),(1402,208915598762076),(1403,936856485975236679),(1404,202317723713613),(1405,1071983720075411625),(1406,120960977592474),(1407,195720653922372),(1408,4685968424769788723238),(1409,208915598762044),(1410,986386185600532627),(1411,13355951675504417628234),(1412,4612172461069388365874),(1413,230905831325756),(1414,208915598770261),(1415,1612358492768493606),(1416,1711436583582261301),(1417,1751954682080706564),(1418,1396149973305188374),(1419,12175278980096028401733),(1420,131405465313438),(1421,4169446102448839639090),(1422,210563725279268),(1423,1053968769662468258),(1424,122059616534686),(1425,195720318378020),(1426,66527702040612),(1427,12987016786332638355488),(1428,1044962120432017571),(1429,8781690634857772146851),(1430,1148548761763143886),(1431,210019539738718),(1432,1720444884228071518),(1433,1148548761762652315),(1434,1603340847884443689),(1435,11946778787),(1436,140203706269871),(1437,115461271264297046370148446),(1438,2924855),(1439,8781708649257691111597),(1440,1004406083547381919),(1441,128658297348243),(1442,1612349146650828835),(1443,1878054926790860850),(1444,3449191),(1445,3137895),(1446,3449143),(1447,544994935116832809),(1448,13208364209366475661353),(1449,1612410719772139618),(1450,2040049),(1451,209465488818270),(1452,139103053717676),(1453,1153061707239186583),(1454,1837514832556367938),(1455,16980582641),(1456,25502392397),(1457,1144042956669296749),(1458,14021128846211247677481),(1459,117572721930475793989894150),(1460,208915598368813),(1461,72241988714110318246510746),(1462,959370086870974611),(1464,15385543878074022903844),(1465,128653061988458),(1466,4686036005156035477596),(1467,1612350796187099206),(1468,210564866080828),(1469,878300893853974677),(1470,196819494387719),(1471,38387564232380472663433271),(1472,544968543952085028),(1473,14295793685),(1474,1711436585461702748),(1475,115461271246282647860666462),(1476,1564831),(1477,140204712902839),(1478,71335294326897291684176051),(1479,1044951675071643784),(1480,1153060607727730907),(1481,4685896367175750795286),(1482,572008833682432022),(1483,17114554575),(1484,3547447),(1485,14094708658021262049327),(1486,131957302050973),(1487,4685981958111276711986),(1488,119860995498074),(1489,140204713033950),(1490,1148550411970019503),(1491,122060556427423),(1492,837767947586076827),(1493,210015244656719),(1494,210015244214303),(1495,71032767728592055201939643),(1496,11585127268431583174682),(1497,1657393389933281360),(1498,140203907727582),(1499,103912238424156),(1500,107606351922296704683245572),(1501,4612194985665668710460),(1502,196819964190758),(1503,1080980467190964308),(1504,8670987641972017627331),(1505,9408915959963302092986),(1506,140203706245310),(1507,68727597834331),(1508,1080995317913796767),(1509,1622111),(1510,114856808336475333139079270),(1511,126455917600820),(1512,1139515171880214698),(1513,100065759371318),(1514,1597590),(1515,1058450378654703779),(1516,1720444883825385566),(1517,1720444883825385563),(1518,113261375840403),(1519,208915598770267),(1520,8191340770857976283292),(1521,140754468831419),(1522,14228463700),(1523,207996898736464508075831853060),(1524,13208364209366475890755),(1525,1458275),(1526,1076488967493869762),(1527,1711436585461702716),(1528,855786745685754026),(1529,1139510223473770644),(1530,210015244181535),(1531,1396176911071592495),(1532,1153060609002922172),(1533,1711436584051974173),(1534,208915598319645),(1535,1139515171880190122),(1536,8781713157805590569165),(1537,132507057873052),(1538,927837191622869138),(1539,1071983720075485350),(1540,995395035397914781),(1541,71032583247640517277892755),(1542,1148557005751206058),(1543,13020446866),(1544,188185324230183448801647394820),(1546,8892402629447102578844),(1547,72846562340430663319314588),(1548,140203706269887),(1549,1153061708111528111),(1551,98966248038452),(1552,1053942376752324662),(1553,17114710238),(1554,127558315794568),(1557,1153025970023932053),(1559,118477608298068373619736582),(1560,12175256455500821782597),(1561,229255087276082),(1562,126458065084500),(1563,4058747612061388652585),(1564,188180185373013794954013704196),(1565,38387010757986372278476850),(1566,1459212464327065669),(1568,37726237701609613682603340368872850858710633857028),(1569,1950092727203282982),(1570,107606351877260708879630372),(1571,1396185707433091094),(1572,140754468823253),(1573,17181909223),(1574,90069069184355891866329122),(1575,14351949740946371952644),(1576,1703910586891928834940339568640004),(1577,66527836299302),(1578,12175328514744127152194),(1580,626472924255425520687281299624),(1581,9445872512798752178282),(1582,9298212981914779746415),(1583,21103076649220553042591711637287256068),(1584,1630372891680661546),(1586,1603340845535633449),(1587,9408897926320587399322),(1588,14647174186978827886626),(1590,13208364209366475989071),(1591,13208440772759499759657),(1592,14093884491596361588791),(1593,1144041864204927194),(1594,572023680713678942),(1595,1153061708111790287),(1596,1878054926790713394),(1597,1878059874593038386),(1599,122060421251162),(1600,8670825501388973662362),(1603,140754603040975),(1604,15503646873),(1605,138555176222774),(1606,1711436583985127484),(1607,15385543880822801973289),(1608,842270998262964375),(1609,140203907727543),(1610,1607814207385141268),(1611,14093884491596093153335),(1613,1148547112294277310),(1615,1153061708312830135),(1616,1153060607526346938),(1617,128657827389637),(1618,1720444883825385534),(1619,10404369016175146000402),(1620,1148518522240155807),(1621,119859049087000),(1622,1153061708111863998),(1623,1062978720179380399),(1624,169328347734036),(1625,108209781791925588034134052),(1626,10847144907794861588519),(1627,1071985919434211494),(1628,15385080012813586153514),(1629,66801195160903945496641682),(1630,121506840690840),(1631,120960574529689),(1632,1153061708111470767),(1633,122058811130002),(1635,1067481768373346498),(1637,995399983804268701),(1639,23891640325),(1640,13020602547),(1641,927841590474686518),(1643,140754603008175),(1644,140204712976559),(1645,8781695141208057569449),(1646,1153060609002799291),(1647,114856808354489731648561244),(1649,14899470489),(1650,886441843551989962457528729658),(1651,1135029166586626245),(1652,13135468926553383272468),(1654,229255422951492),(1657,1711436585461702741),(1659,563012082405703748),(1660,1765472632016846924),(1662,195721459228708),(1664,1058467972988494019),(1665,1720444884227645487),(1667,13577366650333441122352),(1668,15168135349),(1671,9298239999120672194769),(1672,208915598762075),(1673,210015244632155),(1674,1720571878760570927),(1675,195720318345284),(1676,1396146124611698710),(1677,16175161575),(1678,14765695171),(1679,140204712886453),(1680,113261375897751),(1681,102265051635863),(1682,1080966173539803194),(1684,8191340768108593004690),(1685,837761893560393765),(1686,594280738954618922648581677114),(1687,1053963822665654466),(1688,102266796671027),(1689,4605276765550311644441555680910001317462802438),(1690,10404224894390134603803),(1691,8855247873140889280564),(1692,1144016572014460980),(1693,1873567271356948535),(1695,106663500832919),(1696,1153061708514443471),(1697,1657386792662171727),(1698,8634112153374935605300),(1699,1818831),(1700,1148544913472209071),(1702,7637866384454172639403),(1703,119860459299015),(1704,139104932946139),(1705,71939794188730202729169068),(1706,210563859537958),(1707,121508518387863),(1708,9408839397119228428474),(1710,9335124487216131555484),(1711,1121523314768527556),(1712,208915598762069),(1713,633902376736029476273035395222),(1714,1148554259388022904),(1715,8744603467186022228116),(1716,77380587426671405947003028),(1717,121510733455532),(1718,13135468945794836873261),(1719,269893900405549592242462785540),(1720,77379406772004142244561054),(1722,990909028493385881),(1723,145655974592827369775372087065332959723524),(1724,139101912670395),(1725,13691756731),(1726,208915598811227),(1727,1148548761762881719),(1729,986394983572717723),(1730,229256563884123),(1731,127008827957394),(1732,1040440927007817886),(1733,1085498917339250839),(1734,1076489519061254295),(1736,107602220121856116385284149),(1738,8523355142587185389704),(1739,15504007351),(1741,1071983720075387046),(1742,72241878051680066983215262),(1743,77077544251979210161438882),(1744,127006948999314),(1745,1148544912465404070),(1746,959374484850278546),(1747,1004423125105139870),(1748,940911205944674543591455359102),(1750,138548666663033),(1751,139104060407995),(1753,8707709974640019710116),(1754,76170960522688434302558316),(1755,74962256307203669542961260),(1757,15168135331),(1758,76776087758510867172016166),(1760,623991299749885082857206480954),(1763,1135023666812919866),(1766,15503679651),(1772,1053968770869780564),(1773,1612349146919657510),(1774,13135216819544397938756),(1776,139648178307193),(1777,9372062984418702459000),(1778,9372080998817211940988),(1780,8855274894738653503546),(1781,76776087785532469097693352),(1782,8633913994994082898026),(1783,206725233705086),(1784,8117553791814291906722),(1786,1062978719843868847),(1787,1144016572014461054),(1788,927846539149467806),(1789,1148531167496462499),(1790,138554573144173),(1792,9372026982006338297924),(1793,120960977461407),(1796,9372081032906099441784),(1797,116560716038202),(1798,9371900854832117121176),(1799,1711499815500619836),(1802,8707921672961711890605),(1805,9371900854832117121108),(1806,116560715784250),(1807,13208377722364716572713),(1808,113261375930526),(1809,1004423127252713630),(1810,940910601334190783687191593080),(1811,837768498012176421),(1812,1053953926456688786),(1813,8855274923878597517424),(1814,14093884488297558556734),(1815,918833841732616340),(1816,9297996781647626756220),(1817,628946084140266739667870007454),(1819,1135006073419169829),(1821,70730351792736861527957666),(1822,9297996782744386895935),(1825,8670969634721742938274),(1826,17114554566),(1827,5152326320066331323638861588832314),(1828,15168192695),(1831,120409812222110),(1833,13289119903),(1835,13020651699),(1836,15168192699),(1837,136353670168696),(1838,819747494782476325),(1839,7822239212209657339963),(1840,126458065264742),(1842,122608030015637),(1844,1153061704621629596),(1847,1058454777103835314),(1848,589330793994154389098380648603),(1849,990912328840593594),(1851,8781713157804248031390),(1852,108864671596693),(1853,9372081028500267327595),(1854,113811936993429),(1855,8634067138823836876949),(1856,4259929638372363518329334689455885696635027460),(1859,628946084140266739667064602770),(1860,14057499976735543779422),(1862,8523323606392395554974),(1864,1040455773703495846),(1865,15168135315),(1866,1139540462862295213),(1868,14094393464882962882654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475392 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc41889af1659 0xe941d386d89063 0x1dc5d1883095df 0x27ec11d8a8a9063) (w 0x1743fe8a61160e 0x2e1422888391076 0x19cc338898b05de 0x26144bf861f0bca)) (q (w 0x20ec1848e2485df 0x13dc21189f70ffa 0x1c9c40782ef0a02 0x187c4a981f509c2) (w 0xbbe4c5898512fe 0x1dc41887cd12ee 0x1f360d487c10b6e 0x2d242ae89e700ed))) (q (q (w 0x17d428086ab1072 0x18744bb87c1130a 0x2e9c0d4898b0f9a 0x1f3432d865d0db2) (w 0x1b7a418c0770352 0xe9c41889e78dd2 0x1dc32d865d0db2 0xcaa418c7cd0352)) (q (w 0xbbc3e680770dd2 0x25dc3e085b71062 0x355c27f40778352 0x278436c41a989ee) (w 0xcae28d8b9085df 0x18c64ae863112c9 0x25223e6cd451269 0x16bc03b48319cbe)))) (q (q (q (w 0x2a2e3768acc93c3 0x1da566cde912ad 0x1bb45ad4b2d861a 0x260a5b7c4d1099e) (w 0x5ca5c8c3350c3e 0x37aa0b9c0410102 0x186a4f0cb2d13c2 0x189c4c74b2d88d2)) (q (w 0x38ac4c44ba7930e 0x1dc2da89e09827 0x25324f0c07716de 0x26446634b6f800a) (w 0xf7424482910de6 0x278426881a9099e 0x2fb427f407780ee 0x264657082918036))) (q (q (w 0x1a924f0c5e51259 0x52c06e4ae180ee 0xc5c70640dd8162 0x37aa0a5c30d062a) (w 0x244a60ec30d062a 0x309e493895f10f6 0x52e03b80990295 0x185a082c10512c9)) (q (w 0x76c6ed4c2988be 0x95402d46358c6a 0x30b62258c3080b7 0x2c5a618c0871a99) (w 0x1bbc3294b178896 0x305e2ba8c168ca7 0x1dda595c5711655 0xa8c421477784aa))))) (q (q (q (q (w 0x6c62b481b09087 0x11222b4c5871721 0x147465f44498cba 0x1e9e15187a69723) (w 0x365261fc53f1ab1 0x12fc73f4c578806 0x28fe1648a3e98c7 0x35a2532c2b714c9)) (q (w 0x1ae462c4c6b80ce 0x6962b881a48d73 0x19b21e1c3c31cd1 0x244346466d856e) (w 0x5ce01481728d1b 0x5825dccccf1771 0x10941424161825a 0x1dde02d8776850b))) (q (q (w 0x280a2b4c66f0ad1 0x179c19046b98d72 0x17ce31c85f28643 0x28221afc02506bd) (w 0x1d3231cc5f9037a 0x187c4ae4c598ffa 0xe943758aa298fb 0x306e1d28c1a9907)) (q (w 0x1b7a642cacd12a9 0x2a8a54fc6ef153e 0x2a7c4e7885515de 0xaa461d48558dde) (w 0x2a8e5548944953f 0x1b241c1861d06e9 0x2a0435e4aa98d9a 0x337428f85211af2)))) (q (q (q (w 0x1a1c59646f18de2 0x2cb41a085dc9877 0x196c4d684ff0d0e 0x32662a18c9b0882) (w 0x15cc64ec4430bc1 0x112632e82270892 0x2b04662c44304e5 0x4ac56480830a8a)) (q (w 0xb140968c669583 0xec456044498892 0x331e1d886de98cf 0x6dc1004cc98a8a) (w 0x6de38b871d008a 0xd2238bcaa10459 0x2cb44f44ccd89e6 0x4144ad49e98c36))) (q (q (w 0x546fd8ac0820b 0xab43814ac18892 0x160e0d78582965b 0x1ae266ac44109f9) (w 0xf543574cdd862a 0x33366668e1487ab 0xb24f4c25513d1 0x232c27f402d84a2)) (q (w 0x94626784d107ba 0x338649f85e51281 0x33ae29e85411c45 0x2e3e20e83db171d) (w 0x13fc27c80851a5d 0x134412888cb01ea 0x13fc69784f899df 0x36a67ac8cb19e3)))))) (q (q (q (q (q (w 0x107620f841d08c2 0x1344128840319e9 0xb0c3aa4251899e 0x303c07a8bd488c3) (w 0x33d62f5892c8eab 0x223238dc71b0695 0xfda35cc6f30d72 0x1f4139822d08ba)) (q (w 0x9ce04280830256 0xe643aa8da719dd 0x1ae418b867f0736 0x1d5618a83011aa2) (w 0x14f421483990025 0xe640b04cef8a82 0x118466180af0852 0x133c268840307fe))) (q (q (w 0x37041b98e4699f7 0xf9408285e30c3a 0x89c0b882b70bc2 0x229c2b98443043a) (w 0xc6c2308c0f040e 0x33ec677852d0602 0x5c65aa8755062a 0x21d445688e11389)) (q (w 0xdce318895a840f 0x5c4180831704a1 0x21d61e0871a8c63 0x247c4a281d71b79) (w 0x3a2435548ad92f2 0x20e42b487f4938b 0x1aac4bd8921128e 0x16c44568511138a)))) (q (q (q (w 0x2d5408288511bfa 0x5c43aa83150602 0x186a0b8c6310a5a 0x24ca2d8c06500c6) (w 0x18c649589351a6e 0x5c46a88b551839 0x24443a089368eab 0x146f68b6f124a)) (q (w 0xc0418a8e1b1bee 0x5c60b88755061a 0x5c429f86b70295 0x20c0428cc48297) (w 0xc1c564807c82e3 0x24f23aac1710256 0x24123fac9471546 0x2bca456c90105aa))) (q (q (w 0x32144a649058542 0x75c3138b00938b 0x293e1628a4e95e7 0x1c6c3f282c300fd) (w 0x30762b285be96df 0x105a456c8ad1211 0x2c642cc4c858912 0x182c5c64b198b3a)) (q (w 0x279430686c2971b 0x33324f2c69d092a 0x2734290860b0442 0x106a4e6c51f1af2) (w 0x38ec02080290906 0x16aa662c9d909ee 0x120c6af45ab8cd2 0x276427b8e3b0082))))) (q (q (q (q (w 0x52c2b685710ade 0x33be0208d5e999b 0x19a267dcd9d0e79 0x9fe2ce859904fe) (w 0x5c00a804119f5 0x33ee1838755195e 0x15c46738d0f19dd 0x36842674cef8ade)) (q (w 0x330a67fc69d0586 0x33fc682c56f0ae2 0x103c2674d0b93b2 0x273438a8cfe9a1b) (w 0x1c546824cff8a3e 0x343428f8cff0ada 0x330a67fc14b1a16 0x32bc687c017002a))) (q (q (w 0x332a3aac3070eaa 0xf8c22e852b0a9a 0x36ec3438e871b42 0x339c6858c3b0eaa) (w 0x52c67f83071a0a 0x22322a6c14b1a1a 0xc5435c47558de6 0x33be677814a99cf)) (q (w 0x300c41b81251479 0x20de1838cfb0c86 0x4ac58c83dd0081 0x167251ec4f709f2) (w 0x2c6201fc03f0082 0x28f434382730802 0x52c2d18837007e 0x2b146e686f1060e)))) (q (q (q (w 0x168c37883071a0a 0x9fa139c14b0a9a 0x148427f8b8d07ba 0xfc34e8a3d067e) (w 0xa0413e85a084ff 0x354474383dd0b56 0x1a74045833f09fe 0x1b2a13fce9304fe)) (q (w 0x157c183c5bd152e 0x19a22a6c6210bca 0x36ec13f459d8502 0x106a13fc2730296) (w 0x36c38a80290082 0x15bc666851f005e 0x52c13f856d0ae2 0x166a13fc14b0b52))) (q (q (w 0x7ce58c88c703e6 0x37d40ab81611985 0x11742218c3b0a56 0x9fc13984ff09f2) (w 0x340461d89bc82c3 0x58409683411986 0xe64719827f04e6 0x586139814b0736)) (q (w 0x9cc0b0839b1bf1 0x16ae55d871482c3 0x15b46778ccd025a 0x5860a5827f02c2) (w 0x52a13fc40b07c5 0x1f920b0c1611a1a 0x19a6295822d02b2 0xe6c0f947158d0e))))))) (q (q (q (q (q (q (w 0x584139814b0b46 0x52c0b085a3158a 0x4b42d589d884e7 0x21c21986688b57) (w 0x27642d584ff0d0e 0x15c42b68d05025a 0x52c0b086f104e6 0x88430485da82c3)) (q (w 0x9dc13d859a84e7 0x1bc638b834c8cd3 0x2dba38bcda11631 0x178427a844313d2) (w 0x13d66578659044e 0x1f9624784930b31 0x38cc3348a4f0e2d 0x52c0b087e503e6))) (q (q (w 0xd1418a802c8e2f 0x342438b82c31d1a 0x1f940f98e330cd2 0x52c2d4814b02c2) (w 0x303c27a8014805b 0x7cc58c840d0852 0xb46a885a90fca 0x5842a0814b02c2)) (q (w 0x10a65bc86c8805b 0x20c03e82c50de1 0x52c413802c89eb 0x9ec527807e805b) (w 0x9dc52741ef83de 0x7bc435859f00fe 0x231c2ce859e83df 0x21d435241ef83de)))) (q (q (q (w 0x7bc0208d89025a 0x15bc34d81610a7a 0x52c016856d0ae2 0x1220f7c14b0b52) (w 0x101c5c784d3020e 0x52c41381ee820f 0x4ac0c084f483df 0x15bc2b8856d03de)) (q (w 0xb60a58161005a 0x58632f840b0b31 0x5840f98d49002d 0x118c06d403f807e) (w 0x204662802f0836 0x15bc2b680410052 0xbe016814b007e 0x15c4016865f1595))) (q (q (w 0xbe01780150296 0x1c5201fc3af1a91 0x197c22084330cf6 0x4b44ec801309fe) (w 0x52c016803f0032 0xbc2d4814a82c3 0xb40a5803f02c2 0x21aa017c02d0a7e)) (q (w 0x1bac0e289cf0c96 0xb40a5802f0b46 0xbc2a286b6805f 0x53c5f0402f805a) (w 0x17820b0c4ff09ee 0x196466d41ef8cb2 0x1bb42a289c88817 0x5c00a85768837))))) (q (q (q (q (w 0x13d60208e4e8867 0x151600a80170026 0x106c37689cf1906 0x1fe41c18c428aef) (w 0x1f3c70f86dd03ae 0x235c3338cd3003e 0x1b7a00fc8a1002e 0x7c2cec3a50a7e)) (q (w 0xa7c2bb841b0dda 0x2a2a00fc3150d3a 0x306c60245a38a7e 0x106c37685a3003e) (w 0x10f435b8d28803f 0x106c00f85430102 0x4c2a18a50803f 0x184c018443d9836))) (q (q (w 0x15dc2d1c6a5098e 0x10f41628ca10166 0x106c00f869d0172 0x150c63b401f8dda) (w 0xaa05ccc1b002a 0x1b7413a85a31856 0x642bb8317074a 0x1a741618ca10572)) (q (w 0x1bb420d801f0172 0x1b6c2468d288057 0xac00a85430173 0x1a7400f80190586) (w 0x13d200fc41b0dda 0x1bb42ba85731836 0x10ca015c01f0836 0x7c20d86ed0b3a)))) (q (q (q (w 0x1adc05c402b8056 0x106c376802b0a86 0x4c60d8b428057 0xac00f841b0dda) (w 0x150c35b8ae0803f 0x151200fc6ed003e 0x1bb400f8cd70836 0xac2a18a928057)) (q (w 0x229a00fc6ed003e 0xae00d801d058e 0xb8205ccb8310ed 0x2eea162c9e31ad6) (w 0x5c01442c78c3e 0x15cc40444338026 0x196c220877b09fe 0x174530443d8a86))) (q (q (w 0xdac124834a89eb 0x167a124c2b709f6 0x194691454383ca 0x15160d4844719e2) (w 0x105a2bbc8350981 0x14640b980db0802 0x10420e459d8982 0x16ac2ce83f10052)) (q (w 0x25fc2f5898a8053 0x168e37386c68b3b 0x1f2363c3a51a91 0x233a38ac56f0ae2) (w 0x35ac59f86c7074e 0x1c5e32a86d50ada 0x247a3bdc54509a1 0xd123e7c933169e)))))) (q (q (q (q (q (w 0xb0c00a82231bf6 0xcae374832a8587 0x1b0a404c3c111cd 0x1b7a19dc33b13d6) (w 0x21ae1ce88378dde 0x2cca161c34f0585 0xe9c41b48759792 0x91c3454415882a)) (q (w 0x329c19648378bba 0x21de3748c48865b 0x228632e83a51789 0x231e28d860d1d29) (w 0x196c22087ed0879 0x47c6018e70887b 0x340427b84f90876 0x34c46f824a919f))) (q (q (w 0x58404085dd109e 0x2063fb80870882 0x16da0b0cc670db1 0x11e20b8419008e) (w 0x25e2125c40107c5 0x346b345b7979a 0x26746da400d8722 0x30b2427cdfd1b6e)) (q (w 0x3246bc8eb1402 0xe445ce86171752 0x13042c98792801b 0x10621c8c53f09ee) (w 0xfc4fc80150866 0xf7408588a28867 0x10cc09584ff19e2 0x14643c9865f01b6)))) (q (q (q (w 0x25e457b87ac8867 0x1eb64288dfd0f9e 0x1eb20a4c1af0291 0x5242bf47ad9462) (w 0x1eb455a814980ba 0x36c4288dfd0c26 0x147428c851b010e 0xe4421983910a02)) (q (w 0x199c3c947ad8a7e 0x121c02348df8a7e 0x14fc46f87930922 0x131c21987ad003e) (w 0x269a023c3910a7e 0x19fc6d244338a7e 0xa2023c0470866 0x164c32f84ff102a))) (q (q (w 0x261a014c03f0f26 0x1aca243c98113be 0x16ac41c807f0586 0x52604380830292) (w 0x121c0a48d4711bd 0xfc4018802910a2 0x140429f804707ca 0x37f430985190a3a)) (q (w 0x2a82014c3910a36 0x1faa023c3b10256 0x8ac0a4c4f71a8e 0x27d44fb42c38a36) (w 0x14042118b850723 0x1b6409584f909fe 0xfc3c9861d0cbe 0x19fe00f898b130a))))) (q (q (q (q (w 0x20ec3fe88d713ed 0x1eb62af8b8519ee 0x27dc3ff805d0f2d 0x1eb428084f70846) (w 0x1c9c40786710932 0x262c33f89770c3e 0x26142af85e50586 0x12c4270802912fe)) (q (w 0x5ca014c53f003e 0xebc3694173802e 0x264c6a387c48587 0xdac16180470a7e) (w 0xa415b84c11ad6 0x111c2468792808f 0xb0e1fa83f109ee 0x13ec09681c31985))) (q (q (w 0xb0c6b584bf0492 0x14fc02383f107ea 0x23dc3d640478052 0x1c9c40786710932) (w 0x262c33f89770c3e 0x14fc25884e10456 0x11c4bf89850bca 0x146c0a441c3803e)) (q (w 0xb0c2808cf689f7 0x70c1f284fb1316 0x7c5f58047130a 0xa601482b70a7e) (w 0x19421b807d025d 0x213c1898da4808f 0x130428d8501003e 0x42c6d2409f813e)))) (q (q (q (w 0xddc20084c71146 0x13fc24184c10a32 0x692085c53f013e 0x742238bed0912) (w 0x16b43c38256834b 0x213c1df83b91b46 0x111c36d86e30912 0x8bc085801b0522)) (q (w 0x14646b58501034a 0x146c36380290c26 0x13fc241801f0982 0x134204fc53f013e) (w 0x42e014853f0352 0x6a624483dd19e1 0x42c24184f3082e 0xa429f809f00ee))) (q (q (w 0x11bc3d6409f8982 0x25dc30f8b07058e 0xd5441d87fd0866 0x24c44c589531c4a) (w 0x37f404f897f130a 0x138426085010a36 0x27e014801f0962 0xa4085cc6314b9)) (q (w 0x14fc0a441c3813e 0x2b4466f4149813e 0x10cc4288dfd090e 0xa40e181490a02) (w 0x38920a4c09f07ca 0x157c2f281c315a2 0xf940a4897f130a 0x27e014801f013e)))))))) (q (q (q (q (q (q (q (w 0x34a409781a9099d 0x14fc6118bc91322 0x1464014809f00f2 0x2bc203cc4330982) (w 0x33c42a282f502f2 0x1b1c32f856f0b2a 0x198c006414993da 0x318c28d84f909ee)) (q (w 0x17542c98c18801b 0xc240e541c389ee 0x34a45788019080a 0x22ac03e422f89fe) (w 0x13fc11781290e2a 0xedc10181ca8253 0x1b8c2028e29083e 0x164c3f581a50352))) (q (q (w 0x1474094848309e6 0xc463183f10386 0xfd400686c70c26 0x13dc28e8148801b) (w 0x27b415a85930d3a 0x2644694400d801a 0xfd461185931792 0xa429f8079001a)) (q (w 0x404268400d813e 0xa603b84c70842 0x34018c65d1671 0x2b04633817280ef) (w 0x16da03cc00d087a 0x20ac52489db153a 0x1104694409f904a 0x36c0144129810a)))) (q (q (q (w 0x146c28c80790252 0x130403b800d0e2e 0x4a014cda50a7e 0x134203cc43d18ce) (w 0x1dc0148d4717ba 0x2a744bc40298a7e 0x157455c86aa80ef 0x5ce4bb81498bea)) (q (w 0x14fc006821d0195 0xa601489950052 0x262c4bb88991a2d 0x1cf2065c93112a6) (w 0x26bc70181f30822 0x1c5c36a856d0caa 0x4ba0d2c3f1001a 0xb12097c069118e))) (q (q (w 0x3409780631722 0x146c27c802907ea 0x35d427c412f8a7e 0x4bc09582e10a36) (w 0x4be29f851b09f2 0x3466180310029 0x70e29f802907e2 0x26144c585f50195)) (q (w 0x187404f86a08197 0x32c267874707f2 0x3409781c318ce 0xa429f81a507ca) (w 0x10f4094409f803e 0x3429f809f0197 0x1e62248078813f 0x134407780310025))))) (q (q (q (q (w 0x14fc04f800d1a8e 0x9541298b6c813f 0xb6c25f84f8825f 0x186c12a82530356) (w 0x197403f8e770572 0xcac06580830892 0x1fe00683f107ea 0x348400a8041145d)) (q (w 0x341f880cb0083 0xa404f853f00fe 0x27c1f8800d154a 0x4bc30d407f8052) (w 0x4be450800c8197 0x302c32d80811ad5 0x32c0978b050026 0xaec069887700f2))) (q (q (w 0xfd404f853f00fe 0x2312006c00d0052 0xbd2014c8c9033a 0x1e61d981e7057e) (w 0x194a03fc5a50f81 0x3212040c00d0a7e 0xec4371409f893e 0x2046a38d0e8197)) (q (w 0x27c27f412f8a7e 0x105a04fc5ab025a 0x13fc36f81a90d02 0x4bc09583b10196) (w 0x7c006807f013e 0x6a427f409f8a7e 0x6965da800c825f 0x26ea0d4c4150019)))) (q (q (q (w 0x6a428e85191392 0x27c37781a50ca2 0x27e29f800d0102 0x18620d2c86b0019) (w 0x127c56786890532 0x6a637785930fd6 0x2b3c57886d70dbd 0x13fc28e8d6b0532)) (q (w 0x1bbc0d281a909ee 0x168c04f83f50ca6 0x14fc00f800d00fe 0x302c6808040813f) (w 0x14fc0068645119e 0x10604f89af0102 0x69624f8441106d 0x1fdc0e480131985))) (q (q (w 0x35ac28e8c03034a 0x14fc04080410c8a 0x27c00f800d00fe 0x1f407784d0803f) (w 0x1fdc0e4853f003e 0x27c322851d1806 0x360208d6b001a 0x34a200fc5ad0a85)) (q (w 0x6c2b785a107ba 0x3401f8e608083 0x2964489407f8a7e 0x13646ec893917ca) (w 0x1fc5e2861d007e 0x14fc1d7800d0892 0x2f1436f827b1012 0x151201fc3af0a7e)))))) (q (q (q (q (q (w 0x14fc72284d107fe 0x14fc018803f010e 0x14fc1d289e68063 0x159430e8b52807f) (w 0x258467988391692 0x25fc6a48977001a 0x26141d286e30cba 0xc401f898b10aa)) (q (w 0x21c3bd40318a7e 0xbc6a4827d0082 0x340a580830cc2 0x348a01fc0310a7e) (w 0x186c26884f900c6 0x37d42f08c3b08be 0x27c433d803f0ada 0xbc6a4866104f2))) (q (q (w 0x14fc00680310296 0x17a414386728063 0x1060ed8bbc807f 0x1fe33380cb0db1) (w 0x2ed2040ccc905dd 0x8842ee409f8c96 0x11044d684950d6a 0x6964e689e481df)) (q (w 0x69403e85d3149d 0x1b6a03ec12b1592 0x32a077c65b01de 0x1b640b883b100fa) (w 0x68c0e5407d81de 0x10631580408197 0x5f40bc812f145d 0x5f616e81ea81df)))) (q (q (q (w 0x2c840068ce311b9 0x6965cb853f0062 0x26f20d4c491099d 0x4ac67841ab9806) (w 0x103c20686d90387 0x724201807e8393 0x20203ec4cf00fa 0xc429f807d0dce)) (q (w 0x6a436c407d834a 0x27dc21184ff0256 0xc429f87930c3a 0x262c6b0883b0ffa) (w 0x340d2896100fa 0x1f5a03fc1a512fe 0x49409683410356 0x294c64d8c990fda))) (q (q (w 0x1fc0b0865b0882 0x1f40d28031001a 0x2584671827080fb 0x14fc01886d9001a) (w 0x2f0c5d1407f834a 0x1fe03e853f00fe 0x101c040c8550ccd 0xc436c80ef178a)) (q (w 0x33ca096c1a50a7e 0x262c04f89850722 0x30fc040842312fe 0x258403f807d025a) (w 0x3bc5e2861d001a 0x14fc01881a50db2 0x20629f84cf0806 0x1d1c30e81731309))))) (q (q (q (q (w 0x258403f898b0a22 0x101c1fc81a5001a 0xc40d286d910aa 0x14ac5718d52813f) (w 0x26bc09481230d0e 0x326c32d844114a6 0x27c26740ef801a 0x1fc040807d01de)) (q (w 0x11c223407d8a7e 0x4c6788d290026 0x14fc5498017002a 0x34017814b0062) (w 0x4e03e86ed00fa 0x4a00bcc090621 0x2522009c07d0836 0x19544204031984e))) (q (q (w 0x14fc006814b0026 0x82c60e400d80fa 0x93c12a83c48027 0x57c0ae82e4808f) (w 0x1fe3108a0e80fb 0x24c2040c10109a9 0x24a204fc9530f4e 0x133a077c94b0e1a)) (q (w 0x2fc169410196b6 0x151c2674123854e 0x25dc43f897e8253 0x100c094412d930a) (w 0x1af423485268253 0x57634d83e28297 0x1e2c4b7850312c5 0x8ec0fb875e82bf)))) (q (q (q (w 0x58650486730322 0x34640fe80f905a5 0x1fbc4d987130f1a 0x29320b9c2a10fce) (w 0x25a20d2c1bb0bea 0x263a0d5c96f0bd6 0x30844a241c996c6 0x263c298896e83cf)) (q (w 0x7ce2b68d0883d7 0x269a101c0630a51 0x2934585421d8a5a 0x251c3138d12845f) (w 0x15042674257927a 0x10ac31985bc84e3 0x221c0758d8a84f3 0x5fc58c427d9426))) (q (q (w 0x14444c74287899a 0x1194262429192ca 0x1bd45fc4299898e 0x5600a8e208573) (w 0x163a15dc60b0d85 0xafe555863b08fa 0xb3c0a08245001d 0x27bc00a400f85a6)) (q (w 0x1bb4122cc1b190e 0x28cc3a880108587 0xb16612841c8023 0xb1e20385a9134e) (w 0x5c0ab81a1061d 0x32ec1268b5900d2 0x1af435f8469056e 0x55c187401786de))))))) (q (q (q (q (q (q (w 0x2c4635415780c6 0x55c430806914ca 0x1afc23482b70032 0xb20abc36f0d7a) (w 0x55c00b800d0a36 0x199200bc36f0d7e 0x55e26084c508ce 0x257a00bc6f3002d)) (q (w 0xed400a41a198fa 0x1b2413686cc85df 0xdc68c889a861f 0x151c00a4035806a) (w 0x3ac50943118a92 0xd063a888328657 0x31421b7c85d0bc1 0x1c65882cf0282))) (q (q (w 0x12945844377836a 0x22dc4378c468723 0xa721d7ca331366 0x7c00a4247848e) (w 0x7e2a38549080e 0x20721dac56d1829 0x75c50e43b78ada 0x3ba1dcc923121a)) (q (w 0x3be6fe8cdf0a0e 0xefe327864d0029 0xed208fc11f09f9 0x194303868b08b2) (w 0x1aac4c740658c86 0xf8e2e48598876b 0x100e23384690981 0x52202c6211309)))) (q (q (q (w 0x196400a44158736 0xe6c1a244178cae 0x117c6a783e28837 0xdbc47743e38ada) (w 0x2c621b7c56d0caa 0x94c0e3441d8fca 0x7a60f4801484a7 0x133a20fc8dd1cb5)) (q (w 0x52210c4d3050e 0x31e2219c3a7074a 0x19dc5ef44378ace 0x8a43b9443d8a0e) (w 0x11266bd8346888f 0x2dd2068c0d1181d 0x2cbc1a3447d8a62 0x18e42fc8160890f))) (q (q (w 0x12461d48c8082c3 0xa6224ac465098d 0x111216cc36d05b2 0xdb62ed85e108be) (w 0x177a24fc657180d 0xd2a25fc5db091a 0x2cf44e944cd856e 0x270a26ac2a1166a)) (q (w 0x19c227dc6ff07ce 0x52238c62908e2 0x2cc2293c6470c92 0xb14267452b8a62) (w 0x14fe5a58b50858b 0x321c66088890029 0x52e0a586be8a87 0x522a2c0490589))))) (q (q (q (q (w 0x2c5a1d3c6df074e 0x1de43cd80750a76 0x26a29dc4790426 0x124c21045678dda) (w 0x10862d48407134e 0x303a2c7c3891c59 0x20c44b240bb8176 0x166629889588b27)) (q (w 0x522d1c42b1aed 0x35022d5c65b0cba 0x22b448545478a8e 0xd061a084e68b6f) (w 0x17264868a431259 0x1b94446839d19b9 0xec61d880148ba7 0x8ac085851b0ea9))) (q (q (w 0x8ae206889c8217 0xc54006802d1c19 0xb618683170216 0x167a085c4211521) (w 0xfd43324421877e 0x35ac26084c5106a 0x14cc256808e8b3f 0x1ca437d805913e6)) (q (w 0x23e3d787b50ee2 0x361a083c1070215 0x6ec42940e981d2 0x1cc31f410b8542) (w 0x287c54d45d580e2 0x75415f868c8bd3 0x1fcc42281f902d6 0xafe0eb87690f22)))) (q (q (q (w 0x11f22fcc2a1191d 0xd3c15d447d8a0e 0x186606f8d188c27 0xdbe2b6882106dd) (w 0x102c00a865711a5 0x7f407c82e68817 0x11aa07ccb4d0ed6 0x331c00a446b9116)) (q (w 0x2bcc4b3461b8622 0x6407a462b922a 0x6600c813081eb 0x303a00dc01b0261) (w 0x2c4607409d813a 0x2ce0598c0e8163 0x303a067c0cf181d 0x49c60740f181e2))) (q (q (w 0x4860908c0e824f 0xb2069c0d3181d 0xaf424841319aa2 0x9e62b282788923) (w 0x19f21b7c65506dd 0x5ec43a463396be 0xb061608e6e8c8b 0x582238c55d08e1)) (q (w 0x1b9436e416180ae 0x19260bf8d8c8c8f 0x193e2b78571015d 0x15fc2be81b509f5) (w 0x30c16944fb90b2 0x35f44a84651854e 0x198e5588e808cbf 0x1b7a163c049058d)))))) (q (q (q (q (q (w 0xc5c70546658866 0xc545aa8d2c8cef 0x339233ec30d0602 0x31244238b49062a) (w 0x14c436486f30602 0x255c4a886270cee 0x19fe4a68acd12aa 0x19fc340c1311295)) (q (w 0x2d544a68acd12aa 0x24dc0eb81728cff 0x21dc4a783010b76 0xc344aa89251c4e) (w 0x23ec57289510cfa 0x244433f8677062e 0x1a720b9c315129a 0x1a046e3467799a2))) (q (q (w 0x319233ec4b10a06 0x24946988e27192a 0xc3469280bd07ca 0x140426284c10602) (w 0x2444337867d1292 0x1bcc625467d862a 0x5cc33e89550cff 0x1a061ec84c08cfb)) (q (w 0x19f633e8b5512a1 0x166a343c8af01a5 0x1144086861d0b52 0x3e458981cd0e3a) (w 0x15fc169855b017e 0xd7402e872b0b0a 0x1aac553883906b6 0x5cc43388d1113e)))) (q (q (q (w 0x24944aa85f50cfa 0x34c418b88fb061a 0x24447138301126e 0x254207cc315061a) (w 0x19fc0b980f9104e 0xc5402440f982e6 0x254a0b9c407058a 0x1ab22c2c0f91c3a)) (q (w 0x29243ad8a610596 0x5aa2cdc55d1506 0x6d42c0467d8542 0x2aac31d8c6c8d1b) (w 0x2d40bb801a8d8f 0x1b4c0bb80188da7 0x1bbc325809a82ef 0x1b4e2f589028c97))) (q (q (w 0xe7e1cf83a10029 0x1804470866312e5 0x3a420e43a18bd6 0x3a626984cf01d6) (w 0x1b5e1df822b01e1 0x22ea36cc00501f1 0x17ac4b946db96aa 0x284c07986d68dcf)) (q (w 0x1b5e2d284071652 0x1b4a38ac1bb04bd 0xefc45d84dd05e6 0xcac36942f39176) (w 0x1672179c2f309ba 0x1a9c45d82f3104e 0xa8452a890485e7 0xefe17986e68657))))) (q (q (q (q (w 0xc42287c50f17f5 0x1b9e45d85e3174a 0xd3c41680c70789 0xc4414a87950d42) (w 0x1b9c24b84850866 0x141c45d86ef0a5a 0x31e353800d0356 0x350445d86ef0cc9)) (q (w 0x31e45d86ef018e 0xe845fa82ff03cd 0x1b4c1858cf517fa 0x29241798ac309ba) (w 0x31c0e483bf0e1e 0x276c5198b7d0d4e 0x2144412882b1046 0x31e35083bf05e6))) (q (q (w 0x1a9c06386db0b39 0x7142a3861a818f 0x9ac2c441ab8dd6 0x15b404541c58b1a) (w 0x79e00d8e568393 0x2602135c56d1cb1 0x286214ac98718c2 0x137447c42f389b6)) (q (w 0x18b429c8a848743 0xd6c11f8a26877f 0x547018bae847f 0x360c24884fd15fa) (w 0x1636045879d1c86 0x163230dcba712f1 0x9822c6c2bd114e 0x25ea130c58d0a32)))) (q (q (q (w 0x16364c485690b52 0x25e44c3861f1301 0x2b4c186837e8ccb 0x259c6be883900ba) (w 0x187c4bd8917001a 0x16a433283350b6a 0x2cd4186892c8da7 0x25a46be883900ba)) (q (w 0x25cc2da8919001a 0xcd436989830b52 0x1b4e6fe85a90cca 0x3e4559830d125d) (w 0x25d418089410ace 0x37f436989891236 0x16a42da83350cca 0x15a44bd46d38c3a))) (q (q (w 0x1b6e66c83108ad3 0x191c33d83a50621 0x16362c686d30c3a 0x191e4b5862112d1) (w 0x16362c685a90669 0x19ee19a8315058d 0x1b4e2b7857101a5 0x262233dc3170cf5)) (q (w 0x1b9e2c6867b0132 0x26238bc01f134d 0x19ec37385690b1a 0x5ce18b81728ad3) (w 0x1fca2b4c5690b1a 0x251c70f858d8bf2 0x24d44bd89650602 0x260c18a8921061a))))))))) (q (q (q (q (q (q (q (q (w 0x36a22fcc67f1312 0x244f9831b061a 0x12643bc87c7085e 0x341c338872500b2) (w 0x203c4fb89fb14da 0x22fc3f38a830ff6 0xc5449084c107ca 0x2bd428085150a26)) (q (w 0x23c444285691afa 0x17e44c785e712ca 0xc7e4c18989063e 0x262418f85fd1071) (w 0xc7e18689351306 0xc7e18f83151241 0xd141d583a90029 0x177c24684448753))) (q (q (w 0x34c16d43ab8bb6 0xb6615b857505b2 0x20e20bcc1790031 0x118c20c444589ea) (w 0x1bdc18b8544891b 0x13d62d48c4b080e 0x22f2222c4451af9 0x20ec38680f904c2)) (q (w 0x298422289d512e2 0x25ec49081bb0bea 0x2d5418f898909ea 0x986186893510e6) (w 0xc7c130850d131d 0x25aa130c87316aa 0xb544b3431f8a62 0x7ae18f853103d6)))) (q (q (q (w 0xeaa18fc4db0b6d 0x252a1d5c01d0aea 0x13d648a8929147e 0x55408f84430175) (w 0x29ec35d411f82b2 0x17e63db83ec8a8b 0x34c03483ff0919 0x130426388910092)) (q (w 0xc0c490448d9326 0x1374189890a8ce3 0x1454359467b931a 0x2d945f3467f86ba) (w 0x31945a78561047e 0x24d433f867b1242 0x17d44c688f1110a 0x2a1c5248a83131e))) (q (q (w 0x12c44c48def104a 0xa441da423f9002 0x37bc4128a49047e 0x8fe4c4898f0bea) (w 0x269c509817f01e9 0xa461a9832881eb 0x131a1dac8a701a5 0x9822b0c3f116f6)) (q (w 0x14043f44261862a 0x1ace5248b108cf7 0x29241aa88570d5d 0xb42359c6b311aa) (w 0xd5415186b3017a 0x21f44d146b3950e 0x1c4453e46e7916a 0x1cf65438a108e4f))))) (q (q (q (q (w 0x23fa05ac0b509ad 0x59439344d789ba 0xca4055811b00e2 0x1d243ab82a31606) (w 0x9439287790e12 0xd5435784570d66 0x1cf4524870d0486 0x2ab40c984e30157)) (q (w 0x1abc39e875714fa 0x8e208dca4906aa 0x64c19643299492 0x1d6c08d80ab000e) (w 0x115c38485790e92 0x28b438686af0486 0x1d5c52483550546 0xca439e80250d66))) (q (q (w 0x34e06984c48157 0x46e4c78c5d00ed 0x134a121c2670511 0x10342d084cf0c92) (w 0xfc426342898ada 0x27441448cd08653 0x23401481ff039a 0x20ac52b81f50122)) (q (w 0x16a4474432d8d42 0x1db40ce432d865a 0x28ec15c44e391d2 0x18142ec868908b2) (w 0xeda15cc56d0c86 0x1bd415c4459839a 0xfec0ff4579865a 0x20ac4098a57084a)))) (q (q (q (w 0x15b4048808d0d42 0xfee2bc88e5065a 0xc5c46a84db1181 0xfee1fd88e90a1a) (w 0x7ea212c32d076d 0x7ee0dd8091011a 0x176c601812507c5 0x1acc468834b051a)) (q (w 0x10940e681fb0ed2 0x23241fd88ed0ada 0x1da21f1c32d0c86 0x395c0fd88d10156) (w 0xedc14683dd039a 0xcb41fd88ed0972 0x23441b389c6884b 0x7ea1b3c7690d66))) (q (q (w 0x10941f1836708b2 0xfec476832d0ada 0x23421b3c6431192 0x7ec3b486b30392) (w 0x23b419683b7039a 0x19a40d181cb07f6 0xcb42b681f5076e 0x6720d1c3671192)) (q (w 0x19e446488110ed6 0x24c0d188e50bea 0x6761fd88ed0122 0x23a426e830b1181) (w 0x6760ce81a3861a 0x24404985e50ce9 0x1ac103866f0ad2 0x1bc027806d0096)))))) (q (q (q (q (q (w 0x17f440841fb809a 0x23942b48675065b 0x1ac10380910126 0x1bc027806d0096) (w 0x17ac413819d009a 0x1b4025806b040e 0x2324026806f009e 0x7ea049c19d0346)) (q (w 0x12c0358207065a 0x134037804f00da 0x23940ce81a31192 0x138c04988ed16be) (w 0x17a2049c1a31192 0x282c4d982e701be 0x24404681ff0ece 0x23340eb88c90542))) (q (q (w 0x13c0498a230602 0x1b4026806f0096 0x3a620cec30d00d6 0xbdc01441a38a62) (w 0x7fc0eb88cd03ea 0x23a4350882b14ae 0x288c048808d033a 0x1bc025804f0126)) (q (w 0xa6035806d009a 0x2302025c12100d1 0xa446284dd0626 0xa418a88c4809b) (w 0x25b2014c04d11d2 0xae2026c96b16be 0x157c4bb897f0b4a 0x13e37a8b5f0aba)))) (q (q (q (w 0xd3c40b8783059d 0x12941b489530546 0x25843378ad7009a 0x13c5af86f51892) (w 0x16cc348404f8376 0x2d7c250804f123a 0x24c435e8a3b0c0a 0x18145af86f5142a)) (q (w 0x47421c8068809f 0x1ae1148221024e 0x1b649785c91255 0x224a037c2ab1659) (w 0xd444b40338066 0x24637b88b0811b 0x22d401b80391439 0xe644b830d006f))) (q (q (w 0x2e6401b83050069 0xcc01c8b7d0ff2 0x2df43fc87130072 0x16a40b940338aba) (w 0x19bc01988a9006b 0xcc4548c4b0122 0x16b420380e8806f 0x2f4404b89fe8073)) (q (w 0x24e32980148123 0x3a601b86a11169 0x223c1858c890119 0x3a441189b309ba) (w 0xdc45a80331152 0x334406b83288067 0xcbc09b8162806f 0x9bc123408d864e))))) (q (q (q (q (w 0xcbc11b8c4c81af 0x2943bc875b1762 0x120425d8075014e 0xe246238b9b02d6) (w 0x1d5c15489a9116e 0xf2052c0290066 0x101c40d84d30ae2 0x5dc26940e984fa)) (q (w 0x1bbc2a38092823b 0x15bc2b88d3e8127 0x16b42b6840a82c7 0x20c00e81ca82e7) (w 0x1784245854b06da 0x741f780ca803b 0x75c1c486ce803b 0x24744c689430c4e))) (q (q (w 0x25ea0cec98512ee 0x26844a941fb8436 0x81e01982b283ff 0x55a10dc3630835) (w 0xa44d242478c1a 0xcc0148aea84df 0xa401985f284fb 0xae6014871c8567)) (q (w 0x1c82182c0291385 0xa402c43298052 0xcb6014872480b3 0x1d2197c0290e11) (w 0x1c8a03ac0330052 0x1c2a1b3c0330052 0x1ca21b6c0330052 0x1cb21dbc0290066)))) (q (q (q (w 0x267a1f1c0330052 0x1bea1f7c0330052 0xcc38143fb8066 0x106e01986fe8817) (w 0x1c1a005c0330015 0xa425d44258066 0xcc62f44598066 0xcc14244818052)) (q (w 0x12860198c4e850b 0x82601980290411 0x310225cc0331469 0x4e225dc0330052) (w 0x34ca09cc0330052 0x35ba271c0330052 0xcc0b445478052 0xcc2aa41698052))) (q (q (w 0xcc1ab45558052 0xa45b343578052 0xcc58945798066 0xcc01485908b67) (w 0xa40198c2e8b23 0xa40198aec8b93 0xd7e014835e8bd3 0xe322f9c0291821)) (q (w 0x6da1c6c0290066 0xa446d41b78052 0x181601488188bfb 0x26e2007c029001d) (w 0xdda324c0330052 0xa40b043778052 0xcc014853a82c3 0xa401986628a77))))))) (q (q (q (q (q (q (w 0xcc0148aae8ca7 0xafe01982be8cc7 0x13ee014803309f5 0x168e01480330b45) (w 0x23e0198029011d 0x1b9a334c0291871 0xcc03740298052 0xca405f840a8067)) (q (w 0x19d61db82b880df 0xca2344c3fb0571 0x13b427484b90a12 0x197432d83b089db) (w 0x2b2408f80688763 0x4ac1a38aa10876 0x196e1508e5c823f 0x25fa32ecb031315))) (q (q (w 0x4ac2bb4405880a 0x2140e181810d46 0x47c07e41c39cae 0x395c0c0817f0d46) (w 0x2e24550411f8386 0x4ac08f89e31cae 0x2634629897a823f 0x15de06386aa8387)) (q (w 0x2d02348c103098d 0x35ac1108e1504aa 0x5c4221857301fa 0x4bc13840fd823e) (w 0x3f4095808319d6 0x47e2b4840481fb 0x1c7c2c48477160d 0x1b2442388451692)))) (q (q (q (w 0x4be2b2862708e6 0x28ea0b8c17f0945 0x95651286bd0a46 0xfba138c3b305dd) (w 0x15bc12542ef8f02 0x1ad465f860a8497 0x80e03382028767 0x152a080c10109a1)) (q (w 0x1eec1f144059682 0x83c10685a288e7 0x169432682868d47 0xa1e44389a71426) (w 0x772326ca3b1b65 0x107a359c3e30ec6 0x1b3e3748c490616 0x2bbc245848f06dd))) (q (q (w 0xbb61768cad073a 0xc4c48346e78dd2 0x250c08584db123a 0xa72085c9770aba) (w 0xf140858cc105fa 0x42e006896d094a 0x25840858c870865 0x54c36789310dce)) (q (w 0x178c62488610c1a 0x42e37486bf0d7a 0xfdc1a2864503cd 0x5d437041e7801a) (w 0x291459a41759792 0x5d40c68313123a 0x93c02383c31286 0x15942f18b9d0c2e))))) (q (q (q (q (w 0x25fc4c289770c3e 0x35c2023c6e908d2 0x1b7c5e4831104ea 0x1ba402389310dba) (w 0x359456d84ce808f 0x1afc35e8047074a 0x1b7a023c10b0dd2 0x336454a8d6515de)) (q (w 0x2fc2023c6e9008e 0x57472b410b856e 0xc54625862a82bb 0x24ec150896d009a) (w 0x9846738383072e 0x25b400b85d31252 0x5d66aa86ca809b 0x1320c6c4b7057d))) (q (q (w 0x12026c69f0de6 0x13407c830d062a 0xa7631683ee809b 0xb544b3866f0069) (w 0x136130804d12de 0x1360268b5512d5 0x20145438601057d 0xf0e0dd82a1059e)) (q (w 0xc5c28082e10691 0x15dc105839d069e 0x27ec0778bef15b2 0x1f9c4ea87fb1076) (w 0xc5448a82c90b76 0x25ac2fa804d0d4e 0x3be5aa856912d2 0x3be077830d1251)))) (q (q (q (w 0x3be07782c30099 0x52e35e8b9d0295 0x259c66b83110201 0x282c180893b1c3e) (w 0x25ac4b485bb0fce 0x25bc18689290dca 0x24540268b5501de 0x13602682c3062a)) (q (w 0x2be4339808f11d5 0x3be30f8b07183a 0x28e2170c47307f9 0x87c1d544738376) (w 0x87e2918b590a36 0xa9c2c0800b16b9 0x10721d5c695054a 0x10764d384070a82))) (q (q (w 0x39cc15d843b1475 0x12306c51b1722 0x29dc51d462b90ee 0xc4c31546458576) (w 0xae4cb802a8c57 0x2532204c4091781 0x87c01e8a1318ea 0x254c62483b3098a)) (q (w 0x18344a585310a1a 0x191201ec87712ae 0xf406a80cf043e 0xaa01ecc490766) (w 0x18ac4a8803d07fe 0x101404084188057 0x15cc20484c71172 0xd1201ec3f107fe)))))) (q (q (q (q (q (w 0x88401e8e57077a 0xda45ac85230a36 0xecc43b802b1b5e 0xef4048402b9892) (w 0x312430580d90612 0x2d641de860e807b 0x312415b803d1b5e 0x2060ce8952807b)) (q (w 0x1a22048c5010aed 0x5da061c0c30192 0xc3449940cf829a 0x387c3f98a830b76) (w 0x261c18089451302 0x16a44bc85b5123e 0x32a0cec5af0586 0x67404c40cb84ee))) (q (q (w 0x87e20d82fa833b 0x203c54e8b4508e2 0x14a426242fb8fe6 0x15742c68b508767) (w 0xc344998c8b0813 0x6744bc861b123e 0xfb42c0419d862a 0x67418b82c68b03)) (q (w 0xedc3e4419d862a 0x2d540ce42c788ea 0x18bc0e98b00833b 0x1636093834683a7) (w 0x6744b184db0aad 0x3fc13c821e833b 0x12b450587fb153a 0x16ec25a87e70956)))) (q (q (q (w 0x834344421f8bca 0x16fc157842d084e 0xabe3fd88170b7a 0x16a418a84b1020d) (w 0xc5c353831e820f 0x1562083c10716aa 0x2d5c2bb431f858e 0x59433145578ad2)) (q (w 0x1b34187870f09ce 0x18362988a330ea2 0xb12103c591040d 0x16a462584070dd6) (w 0xc5408383170092 0x14cc218843c858b 0xbec3e383ef0c3e 0xfac005841b08e2))) (q (q (w 0x204c12e82ad07d2 0x2c2467b81951692 0x111441c883b1492 0x12942888d7d0bea) (w 0x654572892e832b 0x248c495885f179e 0xc04083800d009a 0xb0c06342ad858a)) (q (w 0x6ac07c83550d62 0x1294288874f1072 0x186e083800d009a 0x238a315c2c310a1) (w 0x41c315861b0356 0x6ae15682c50602 0xa842fa862b1611 0x1294288893d12ea))))) (q (q (q (q (w 0xc04083800d009a 0xb1615681ab058a 0x17d4222865b1611 0x129428882f30aba) (w 0xc04083800d009a 0xc5416282ad0356 0x6562ae8194820f 0x41a0bcc1790695)) (q (w 0x102c3e14107861a 0x89611289168357 0x2292156c6f51429 0x9410042c58542) (w 0x10b407740218042 0x2f4a100cb0704f2 0xd2179c939062e 0x1b4c34e4035904e))) (q (q (w 0x1a9c5aa8aa28c37 0x2512315c035127a 0x248a098c62b0262 0x1434186893f0b76) (w 0x1741798315121e 0x4c449d8257108e 0x25145af89410d8a 0x1afa098c0350c56)) (q (w 0x9d41a783c5197a 0x248c69886dd100a 0xc342e9843319c2 0xc54487831710ee) (w 0xc442a4812916be 0x24f437282f30202 0x95e0988947006a 0x6ec2228ae51281)))) (q (q (q (w 0xc54487830d1246 0x3449d8035127a 0x95c4a28131128e 0x2a6c0e286b28263) (w 0x334423541c58aba 0xbce524857684af 0xabe3ad82b1055d 0x13141fa80d100d1)) (q (w 0x190c34540d18982 0x11ae0678344888b 0x18633980610c09 0xd6c350835f1049) (w 0x2c94026896d0aba 0x174e2ae804d12da 0x25b426e830b11fd 0x174c4948605809a))) (q (q (w 0x170c0c982128ba7 0xae43b887bf185a 0x22fc2af862508a6 0x114e2fa8b8519fa) (w 0x6460c882ab05c5 0x194a155cc6907c5 0x25b22e1c55d0d8e 0xc12315c04d0d42)) (q (w 0xe6420a46458bfe 0x10d4618804a882b 0x89c110806b002a 0x2ac412862a8097) (w 0x10d61508b9a80d7 0x60432dc4930029 0x165c616468b8502 0x16f4339847104ba)))))))) (q (q (q (q (q (q (q (w 0x1c7c2dd85e513be 0x18e441589db1026 0x165e35088251506 0x1a7e0268a7312d9) (w 0xaf41d480cf0699 0x34e68e80d2819f 0x32a2068cd1d01a1 0x31c45f46b1839a)) (q (w 0x53400c46bf92d2 0x345c2e986ac8033 0x15e436445d38bea 0x89c188457992d2) (w 0x57a362c8e71afe 0x24a0afc5010982 0xc42049c6ef1392 0x24e37780931442))) (q (q (w 0x122c24480b50999 0x2d62ba85730bae 0xadc16d8309038d 0x2a0c2e9448986c6) (w 0x25b435088251492 0x24c4b545d3809a 0x137465545d38ba6 0x2fd449d804d12da)) (q (w 0x1c3c17486530baf 0x29244ed8a3317fa 0x18ac412882b1046 0x24a443685d312e2) (w 0x187c2cb45d38c0a 0x1ba412245978aba 0x149412681e68d9f 0x223435e8b590a46)))) (q (q (q (w 0xda443b86e9073a 0x165c4b441e79496 0x174c4b78a4b12d6 0x1344b686051252) (w 0x181401584d68b2f 0x165c525804d12da 0x25b45d085d312de 0x7344db4597809a)) (q (w 0x15b41c18415093e 0x49c11387aa893f 0x2f5c72b8347068a 0x336454983a6824f) (w 0x32d404643a78dd2 0x165c10e89668ba7 0x1b962cb8c7e8dc3 0x10342d082050455))) (q (q (w 0x25c43708a84840b 0x1b9436d804d12da 0x259a2d0c59712ce 0x49a0b9c59702e6) (w 0x127c0b98085040a 0x28cc45b894b06d2 0x24ec15086a11046 0x1874323856d05fa)) (q (w 0x25b430289290b42 0x1b6c4b886e1009a 0x19bc2cb89670dca 0x1b940bf8a1282e7) (w 0x72102c59712ce 0x103c2498e910116 0x25a42b682050a96 0x1a844128a830b76))))) (q (q (q (q (w 0x24a40b9891509ea 0x25c4026896d0c0a 0x165c4b386e50db6 0x165c68d8966803b) (w 0x2f8a0b9c01d12d6 0x145a7894b0bc6 0x25b43028929122a 0x259c37286db009a)) (q (w 0xc4c26b42058b2e 0x1bd4026896d040a 0x25ac0b989690abe 0x117c1fb401d803a) (w 0x39640f785b10036 0x5ce2b68227195e 0xdf4030862308a5 0x5cc4b486bf15a6))) (q (q (w 0x292438f88130cfe 0x17d4412882b1506 0x252c325896b0d42 0x25b4302892910da) (w 0x964026801d12de 0x165c4b38311074a 0x25bc302892900d6 0x175c1f7406b803a)) (q (w 0xba45b08bfd060a 0x208c1368a491466 0x18ac34f8a85104a 0x25b4302892910da) (w 0x5ce026801d12de 0x1ac4b8854b08da 0x35ec093406b8a5a 0xa6c2d380650456)))) (q (q (q (w 0x1874316857912d6 0x2ff436481730572 0x259c4368b6105d2 0x56c042852d0b2e) (w 0x28cc524806b0302 0x2094055894b1046 0x24a400e896f0c56 0x15244b842058c0a)) (q (w 0x8160358915040a 0x49a207c54900d5 0x2e040e6834f1b36 0x1ea4145839303f2) (w 0xcb430e862d0efe 0xba45fe86c902e6 0x25c45b0869f04be 0x6ec4b4856d081e))) (q (q (w 0x28cc4a5820515a6 0x2a0c52480ab14ae 0x18ac412882b1046 0x1814494896d10da) (w 0x744b7859712ce 0x56c042852d009a 0x1b2200ec06b0302 0x208c5248a330566)) (q (w 0xe7436a404d904a 0x14dc2ea86c880d7 0x13429a83ee810b 0x259c00e89a6809b) (w 0xa9c205401d8b2e 0x29fc1108b58824f 0x85404641738d86 0x2940038458811b)))))) (q (q (q (q (q (w 0x113a003ca670552 0x2960ee81970012 0x350a0c0c5750e09 0xc1467c41978c52) (w 0x85657c82b8840b 0x242a159cb5901a1 0x1a22207c4dd0072 0x2632229c42d084e)) (q (w 0x3e44a9445984c2 0x5e60bc834488bf 0xd2a24fc3111afd 0x135e2b985cd0242) (w 0x155a27acc0100d1 0x155e13085070a62 0x2cfa2bccd851089 0x884345834b0d36))) (q (q (w 0x14646b584ff1af6 0x165e20a8cd50882 0x2bc268848f1cf1 0x7ac1508b92891f) (w 0x2ec06f8b550c62 0x395c72c856d091e 0x143420a830d0706 0x4c41ce82610b2e)) (q (w 0x178c23e40bb8602 0xcf42f085df0c3a 0x744538573087e 0x14340ce84150b2e) (w 0x2ee05d839d04c2 0x2ea0f5c45b0981 0xa6429440bb88c2 0x484058850d098a)))) (q (q (q (w 0xcfc23088a71b06 0x183c1d940bb8176 0xcfe05d80690d36 0x35741398883098d) (w 0x332c034833f1cb2 0x177219fc0bb098a 0xcfc1d9c46908ba 0x35ec53f433f898a)) (q (w 0x116c305852888b7 0xece05d8ccb0766 0x1a6c72b86810bc1 0x2c41a643b38766) (w 0xcfc1d9845b914e 0xd3219fc0bb06ea 0x395a1d9c8a71b06 0xcfc1d9869b193a))) (q (q (w 0x229a19fc0bb06ea 0x122c57e8df10686 0x3f42618d6b002a 0x13121a1c2270442) (w 0x2ec1ba88a70162 0x4840588069092a 0x2ec1ba88a70442 0xa841ea448b867e)) (q (w 0x1a1c2b38b550c62 0x229c1808131017a 0x14041a7869d0ada 0x2d640ce848b068e) (w 0x131c19f80bb0442 0x8840ac806908ca 0x2ec2458347067e 0xdd419f822101a2))))) (q (q (q (q (w 0x1a1435240d18176 0x266403486f71856 0x56628683f31106 0x2254234845d0bb1) (w 0x1a1414144698982 0x1bdc26281530d4a 0x220c4cc815900d2 0xcdc286846907e6)) (q (w 0xd0c068869b1cae 0x2ec1ba833f0442 0x18c665815681a3 0x1e1408184d282a7) (w 0x40e26084c507ae 0xf5c26784f10405 0x13c434884d082b3 0x56426387850406))) (q (q (w 0x54c034860b0206 0x1ddc6848e590692 0x2ec2e384030b96 0xf7408e410381a2) (w 0x1a6c72b8e15137a 0x47611083450692 0x118419c83b30a51 0x4741b8822100ce)) (q (w 0x14a20a9c0bb0206 0x54c5508e57137a 0x4741b8822100ce 0x385208ec0bb0206) (w 0x116c34d8e5707b2 0x88408e84c1098a 0x47608184610176 0x229c2b984390075)))) (q (q (q (w 0xffc0ae403b8162 0x1a445383f30872 0x2dac72c40b1823a 0xec05881539cae) (w 0x2ec08e80690532 0xee081846101a2 0x54a058c3f11121 0x118401d80b10242)) (q (w 0x135a01dc0d10176 0x124c0d440b18d36 0x178419e8ce68177 0x272c30580b1087e) (w 0x133a068ce5708c2 0x394c67341038a96 0xec01780d10206 0x1bcc04d8e5707fe))) (q (q (w 0x19ac20289a68137 0x2ec2e5803b005e 0x172c1a482810762 0x53c4e58b5f0136) (w 0x1a7430586f30a8a 0x11844e5860b0162 0x21c0f4409b9406 0x39642068103099e)) (q (w 0x2f9401783010586 0x26c0ce81070076 0x2efc23e40b18ada 0x366c05dc61d0c86) (w 0x7416182611cb2 0x26c0ce8107005e 0x20c0e5856d0076 0x256c1808be50162))))))) (q (q (q (q (w 0xec04d819d020e 0x34632a85668163 0x60455485e30af1 0x166400e80bb0162) (w 0x41c4ad80d104c2 0xec017809b033a 0x2d8402c8b5c8163 0x2a0c52484371452)) (q (w 0xf0c1ae835b057e 0x8244af868f04c2 0xc34493828f0542 0x21a45f289130162) (w 0xc6c04d819d020e 0xbc00e83010262 0x31c6c2402f8076 0xbc2ab819c8077))) (q (q (w 0x1e1414c8d7a8137 0xe74186834d068a 0x1adc188827b062e 0x128c5ea40b18ace) (w 0x152405880bb9cae 0x2c618086b7062e 0xd1205dc3010175 0x33ac1b28219082a)) (q (w 0x2ec128859f0a7a 0xc5c07e802f0602 0x26e058809b003a 0x244c1868209124d) (w 0x41c04d895f12b6 0xc04098831b033a 0x2c7a04dc315006a 0x93405d856102f2)))) (q (q (q (w 0x52c5ac8b89173a 0x1bcc3aa86b91406 0xb400b831706d2 0xc5401a802f0136) (w 0x5c37b8a79002f 0x16f2016c6d9002f 0x134a017c5bf0d46 0x26e267803582e2)) (q (w 0x2c6276850509d1 0xd205dc2d70769 0xd6668811507fe 0x72068cc3711e9) (w 0xbc426940fd801a 0x2744724840d0512 0x84403741038ada 0xb4c55b842d084e))) (q (q (w 0x1e3450789fb0ea6 0x16ec3f387ef0ff6 0x24ac48b89730376 0x3e443889751202) (w 0x2c7a037c569002e 0x45641780b38166 0xffc2088891098e 0x2e6417380df09a6)) (q (w 0x1a945a881d70ff2 0xb0c03788510ad2 0x34c437683151896 0x7418b830d002e) (w 0xc040988b55001a 0x131c2b08114823b 0xc5c62582c31122 0x8ac6ed061a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,92367500042293),(2,139650057699387),(3,69293757928318546660377865760559841304),(5,1842008533760098308),(6,2089179),(7,6247289200000490015719696042852356),(8,1022595298863129988764095176786),(9,13356212885382383886439),(10,13825851550),(11,2039995),(12,981888633555632283),(13,981891931754954907),(14,1785946),(15,1148548762367156393),(16,162730942472197),(20,614054530138126393590352691218),(21,9335133494414513963161),(22,139654688309416),(23,60149798141751235799932432834730622980),(24,72543371434133501344981076),(25,1787965339641208836),(26,100067706298520),(27,117110136529049),(28,15503532185),(29,229263878889563),(30,1139539912636719285),(31,13577312605488443400233),(32,1612350795918270511),(34,17716936713),(35,9408979024653145571448),(36,11275534473),(37,8670884048183659610267),(38,7951638009809082923611800402640900),(39,139104396075128),(44,1842014031989407748),(45,15906611389),(46,3449189),(47,11363577187812560371741),(48,61146779990770794978104158224533127172),(50,8892389116999288594608),(52,13691617436),(53,1148547113099706555),(54,4868357730334662672073527149363250),(55,41377089726535841206803106764436496434),(58,222656339492894),(59,13209003790334295916614),(60,1148518522038804630),(61,1139540462862295221),(62,1396146124410331167),(63,1630372891680661578),(64,5152346130131045353220206192689246),(66,115465919361877774017806367),(68,139100771770522),(69,15168135351),(70,3501622659608114601553775306775470912531873815),(71,3858471301544345691677519588121253200085139460),(72,208922914562173),(73,2089201),(74,1607818056279957540),(75,11476992165),(76,17114800360),(77,108863866429592),(78,13020446739),(79,74960263815619089242357780),(80,139652204839033),(82,4036884102509738602490587085209888001314062375),(85,229256563482677),(86,127242468005662085500534803),(87,106663500767381),(88,856682920299884805994901094404),(89,1053968769662337173),(90,71032767656525664064331957),(91,1932095923363119136),(92,64382531581165228773515314),(93,8670929080880995778709),(97,210472778704296257388619669508),(99,15704498285),(101,100067035119783),(102,10182981076687983411221),(103,65894058083342404176658583),(104,415993796439780740336133226520),(105,120960574726306),(107,131953275003048),(109,131955422773452),(110,116558635663509),(113,91889283267630803605291016),(115,1252017190694215698),(116,8892375605647362031769),(119,18482006821439823091943128905249836893707718684069031437418500),(120,106664910143639),(122,127005808156824),(124,16711630906),(125,99740549559793661095010370),(126,2089050),(127,1612349146650714147),(128,17181958366),(129,15772475575),(130,9372081028507381694548),(131,16711131221),(133,104466155479210),(134,4612194985665668808784),(138,140204444393668),(141,108208232936534519982293062),(142,140204444393513),(143,1080992561953177711),(144,873801142919995547),(145,1387137824704372755),(147,14647012061241271402500),(148,2089167),(150,108208011521562439939194918),(151,4685981960860928368719),(152,16711598134),(156,57491017589530227767376192838092308498),(163,124522753891449939326877716),(164,4612194985665333264454),(165,77380587588830132275151036),(168,633901772900372021707311227036),(171,1067474072261460123),(174,909835989534859443),(175,138553096437853),(176,7464808181607999058473310184767492),(177,127008828022935),(180,37480500743609352773345321),(181,14094708658021262049311),(183,129660762420795607546544150),(185,626469599672591155348932886715),(186,572017632728301606),(187,119857237680279),(190,17114652855),(192,1071986469458370723),(193,15386052784834734514226),(197,1369155862660481064),(198,172882053677108579377139989451878294691876),(199,1720444884228071486),(200,13135477955743474704419),(202,37783101291038615171162116),(203,1657386792527913039),(206,16913473660),(207,126034132481866612198375459),(208,8855491114249071943764),(209,14094393464882962882651),(210,15532721522143297708073),(213,1490727762825199620),(214,138554169589859),(216,15237474504785585840163),(219,7870307809691651213359365293801476),(223,10773132750418941878306),(224,131951596871792),(225,9372063008604333916198),(226,886396200846194710691126198302),(227,94569275629730),(228,129208119943351),(233,38387564016178551478149161),(234,1612358492499599401),(238,10846928735012546469922),(239,10847144907794660253730),(240,10847144912193109418018),(241,8781695141208057520291),(243,1148557008637173947),(244,571996610686721521227194974366),(245,120960574922955),(247,8671010170415783207082),(248,1035923583082487970),(249,129208119943349),(253,115461787755116711727906910),(255,1116994974384062515),(256,275403362832066760837184323448685361310642763087495172),(258,33852911673072113168908292),(259,123875410563954304484631433385218742042628),(266,117279381815224514161901572),(269,842272648067367071),(270,1892447),(271,2292184664363847655393738298302468),(274,115461049885343864050139176),(277,130857454854339),(279,563009331076177956),(284,208915598368797),(287,1144052860462170238),(289,115463631965613179963539496),(290,17181958379),(291,9335119983616101884059),(292,7527113854721228750996),(293,127007150604483),(297,130303403532450),(298,1153061709319864533),(299,1058470170266607778),(302,1914091971288031279),(303,14094645607625941917732),(307,1720444884227596335),(309,129208120000699),(311,255039224581488759049782706180),(312,140201558532279),(313,8892402629447102455981),(316,13355929156956256428111),(318,7017978670445036409790575547867140),(319,8523413689382609649859),(322,7464206541842137946257864849063940),(323,16175128802),(325,1369155862660497452),(326,1085496718316355754),(327,954862088324022309),(328,52178243255080958149180773441946755098),(329,8781690615065019236521),(330,109417084915129651878133802),(334,14462819373070820950046),(341,30830486299436118354182174),(342,139104396083381),(343,567659611650740237131398539411679724404740),(345,139102516510882),(348,1747438439814627332),(349,1139539913106489500),(352,129205905408183),(353,17114800363),(354,1396146124611772438),(355,115457101750639501997621278),(362,69827377897575),(364,71032767683542313959071908),(367,71335294173751263377039523),(368,351319808027246622),(372,208915598319661),(373,1711436585461260333),(374,9445881519999484223608),(375,181974409265182),(377,229263878889564),(381,8437762202817418392333456498638852),(386,1769956437951479812),(387,38387453542908282603651134),(391,210015244501039),(392,17114587310),(399,63477776521380841688984074809751371806),(400,948299853193923863182257569851),(404,1783467236833591300),(405,29621818896379103888711705),(406,1823999633479925764),(407,1805985234970443780),(408,126454038732902),(409,3121273),(410,1080992568865448047),(413,76472675572351267673178267),(416,14056842373115293614106),(427,113945944534685603877838852),(431,1032479775680808217049032917029),(435,220457316237342),(438,224855362748446),(439,9408897950511454011578),(441,9371999958215322099796),(443,6247190154822860587215876954193924),(445,1873567268135690290),(446,68726657818669),(447,8855491124149307170868),(448,195720250826797),(453,1720444884227678255),(454,940872817863699114383624331268),(456,37782916801080430097506354),(463,13825990839),(464,100065759666230),(467,140204712976606),(468,7600905337914900496554),(469,881438698217605028860584558596),(471,227057674444855),(475,213860246470686),(476,55012766377003427652223028),(477,544968543817842708),(479,572023680713580623),(490,4612100382582012002324),(495,17114652846),(496,116560447348790),(497,217708537167902),(502,1459212463857246274),(503,215509513912350),(507,918838790138970266),(509,1751936541212688388),(510,179225630400578),(513,15906545869),(516,7858808427987819995177),(517,1787965338231652356),(519,1144041310287544441),(521,14228463737),(522,13825990843),(523,131407411994782),(525,1769950939722170372),(526,127558852821211),(527,16644735128),(528,8892375605648435757214),(530,1823994135250616324),(532,4686036005155095937084),(537,17114448063),(538,14094708658021262073903),(539,1878057675569782834),(542,4612172458870298001482),(546,72846488553457669969150128),(547,1058449279075770522),(548,918838790139035802),(551,7343049350197241128486661276581930),(553,264946674236677399775751061508),(556,17046683768),(559,12483231802),(565,65893467774016297914032279),(568,13578415989046484197455),(569,544964695325745172),(570,210015244394575),(574,572025879535648859),(576,314460346836157933512206548996),(577,16107839691),(579,115459352591239798164807774),(580,842272647664648340),(582,7859195780444580020386),(584,1058448729051619482),(590,1513271052884099148),(591,1148548759414038702),(592,1751946989861617668),(599,14757800629119163580434),(602,4169446090902021226537),(603,15385025956970049716260),(604,1787979085415464964),(605,562164749229097570219685738814962668101636),(606,12986931216839401267231),(607,1062978719843999914),(614,846779546430947482),(618,3984960624771434192937),(625,68623971425746554798507030023783464990),(631,52178243255081260602010120081843200026),(634,71939794188743397942329500),(637,973128469260990032959909281796),(647,1711436583984865309),(659,132507192090782),(661,1720444884228071515),(669,2576101250941131395784070798860322),(671,14130701413051953242153),(673,140754603040951),(675,32946032764349315459284996),(678,572019282264277054),(680,572019282264440900),(682,37783101322572608655572996),(688,959373935094497432),(692,136905305702511),(693,1333099027826548774),(699,208922913775708),(701,1387155418434150429),(704,107606351877260708409786404),(705,1603372184301748292),(706,14228602938),(710,58639912860837070832418975),(711,115457101728133599696740407),(712,225328059175747842285173432324),(713,9371900854832250650687),(717,126035128889809657284673589),(718,1135043461243666541),(721,264946674236686412472698241028),(725,140203773485214),(729,213861655527428),(731,9372081028507381202968),(733,1603343596931948585),(737,69293758047160790948467845551450456068),(738,1396149973036736534),(740,1765453939111059511),(744,563006583974764585),(745,3501617215090162736899945286100056214966951959),(746,13503521126143666995231),(756,945824577541351404649922805790),(760,9150639029325103300719),(761,22971841336692315527544836),(764,1472723262739357762),(765,572015983461122086),(766,307042983687591149205452980228),(773,139104127639708),(774,1022576859644940531926141714486),(775,9335110951675620638893),(777,1139539913106227261),(778,7383678546518012194749183076696100),(780,1396198901304172582),(781,1040448624059105429),(792,9372081028507381432372),(793,76473450182446987371601979),(794,1612347497383387183),(796,1603343596663513133),(802,14499703851815465615364),(804,25692219515670119061798916),(806,76473265872657529357803684),(807,127008827957397),(808,1387155418031357971),(809,567654465922341199449848743887566182514692),(813,131406606221470),(814,14020660539472852377660),(815,14020606462192798883898),(817,2877975834164675854366),(818,9298240005718479437935),(820,22971214034791723016847364),(822,70729097265500169176367258),(824,1144014920934735912),(826,23576857594774246886965252),(827,15168192693),(829,121504424468588),(830,14094708658021262073887),(833,954852741670437013),(835,1058463023441027221),(838,1603335347977494563),(844,237501088940082),(856,1148518522240098343),(857,23576045938032805247467550),(864,2974053),(866,9408911463508419764407),(867,14094924830806597451855),(871,17114833131),(873,1040456322788008085),(874,1148547113099706558),(875,16175128759),(877,140204712976607),(888,70729171052474814881349786),(894,1860040527677186101),(896,128654940856372),(903,210015244574799),(904,1342130966160039973),(906,14094645607626344620073),(907,140203706343593),(909,846779546229661850),(911,3416427),(917,3449141),(919,130869614444426742494085140),(920,13245203644419741728804),(921,1711436585461309493),(922,130869835760325128897200163),(923,3252501),(927,136355146301539),(928,38387342839913744695730217),(929,3186971),(930,3219739),(933,12765570287955625025562),(934,233103042428978),(935,231453774987314),(936,3383643),(939,3416379),(940,3416411),(941,229254751731762),(942,3219749),(945,3252519),(949,3449129),(951,140754468700341),(962,98966449619093),(966,3547445),(967,3187055),(970,68727597662268),(972,3383611),(984,3219781),(985,3252549),(989,3252551),(997,131955623403632),(998,9371999958213174616116),(999,76168968220261088685293666),(1000,139650124464249),(1002,1896085269292834854),(1005,4686036005156035461182),(1008,495455339551440964),(1009,3514721),(1012,68727597793372),(1013,128656686538949),(1016,486442641329258546),(1018,9372081028507381448758),(1021,3383659),(1022,3481963),(1026,3984960623671788322857),(1030,10805797016),(1033,3481969),(1035,227055728476210),(1039,1603350193733214249),(1044,1892375),(1047,810737553594581141),(1057,11585118260682169860122),(1064,15705358435),(1067,14295400541),(1074,4686036005155968368732),(1083,140204713009365),(1085,563012079788138537),(1087,1612350796187099174),(1107,15772180658),(1111,15772065955),(1113,108208232837426736717086790),(1115,1720444882952609847),(1119,195720318378052),(1121,1396185707433091110),(1125,100065961246871),(1131,405370151186817093),(1132,1148531167496405044),(1141,178126521458757),(1145,1062978718233223331),(1150,102264782921786),(1154,11363577188362450542617),(1225,117111143178393),(1227,13289054361),(1229,3121509),(1230,68727597834332),(1235,1892574),(1236,1720444884026351671),(1237,104466155479194),(1240,2761035),(1241,3383607),(1242,38387453497865138430525490),(1247,1765437995051483176),(1248,1711436585461702747),(1250,9372081028507381481530),(1256,15772475570),(1257,11437445230550093021225),(1258,3481957),(1259,66527702040644),(1261,3481959),(1262,179225630400581),(1263,66528037658692),(1264,1053941276435390516),(1269,130305752391836),(1275,1630371791967707210),(1277,1630365194897940522),(1278,1612358492768493638),(1282,103366643867802),(1283,8670825501939333480621),(1284,195720318345252),(1285,3383655),(1286,1067457577842262189),(1287,1630365194897940554),(1289,1892502),(1291,140204713017525),(1293,195718640336932),(1294,66527366266918),(1297,569483248557709473859642834972),(1300,195719982514212),(1301,14094393464882962882622),(1302,208915598630972),(1305,3383679),(1307,179225966002247),(1309,16980213949),(1312,210015244476478),(1315,140200283381914),(1316,3416445),(1317,16980517077),(1318,1896074820777844772),(1323,3481897),(1324,4464607518428148195369),(1325,4685981960860928294960),(1327,945882304302586260768028016670),(1328,1603350194404778020),(1329,112162736890010),(1330,71637488735172821102379162),(1331,210015244378174),(1332,1387138925356941332),(1333,114856808138313647308800092),(1335,23892639749),(1336,3137657),(1338,15503630499),(1339,14765695181),(1344,139104396091548),(1345,3416421),(1346,69827109437534),(1347,3416373),(1348,1004406083547447455),(1350,1342104577746755623),(1351,1603407919570575428),(1356,1612358493171146790),(1359,4685914399168258334775),(1363,4612100382582012002340),(1364,14094370921041806483550),(1368,229256563843149),(1371,1387141124380139545),(1374,130857656189159),(1375,3407993),(1379,8744603470484557111450),(1385,1603350194001715241),(1386,140754468700317),(1390,77378263064861623882858652),(1391,13135225823437870047300),(1395,14228742341),(1396,1801489334609272867),(1399,1148554258247311480),(1402,208915598762076),(1404,202317723713613),(1405,1071983720075411625),(1407,195720653922372),(1408,4685968424769788723238),(1411,13355951675504417628234),(1412,4612172461069388365874),(1414,208915598770261),(1415,1612358492768493606),(1418,1396149973305188374),(1419,1486240109874995269),(1421,4169446102448839639090),(1422,210563725279268),(1423,1053968769662468258),(1425,195720318378020),(1426,66527702040612),(1427,12987016786332638355488),(1429,1071983718196240547),(1432,1720444884228071518),(1434,1603340847884443689),(1435,11946778787),(1437,115461271264297046370148446),(1442,1612349146650828835),(1443,1878054926790860850),(1444,3449191),(1446,3449143),(1447,544994935116832809),(1448,13208364209366475661353),(1450,2040049),(1452,139103053717676),(1456,25502392397),(1458,14021128846211247677481),(1460,208915598368813),(1464,15385543878074022903844),(1465,128653061988458),(1467,1612350796187099206),(1469,878300893853974677),(1471,38387564232380472663433271),(1472,544968543952085028),(1473,14295793685),(1475,115461271246282647860666462),(1477,140204712902839),(1482,572008833682432022),(1485,14094708658021262049327),(1486,131957302050973),(1487,4685981958111276711986),(1491,9372081028500267327591),(1493,210015244656719),(1494,210015244214303),(1497,1657393389933281360),(1499,103912238424156),(1500,13135541006139734458404),(1502,196819964190758),(1507,68727597834331),(1508,1080995317913796767),(1509,1622111),(1511,126455917600820),(1515,1058450378654703779),(1516,1720444883825385566),(1517,1720444883825385563),(1519,208915598770267),(1521,140754468831419),(1522,14228463700),(1524,13208364209366475890755),(1529,1139510223473770644),(1530,210015244181535),(1531,1396176911071592495),(1534,208915598319645),(1535,1139515171880190122),(1537,132507057873052),(1542,1148557005751206058),(1545,9372026955621683495024),(1547,8892402629444485013660),(1550,13355938164705535516714),(1551,98966248038452),(1556,1080994218401947820),(1558,1486237360290619461),(1561,229255087276082),(1562,126458065084500),(1566,1459212464327065669),(1570,107606351877260708879630372),(1571,1396185707433091094),(1572,140754468823253),(1573,17181909223),(1578,12175328514744127152194),(1579,1040448625804075144),(1580,199567937781810),(1581,9445872512798752178282),(1582,9298212981914779746415),(1586,1603340845535633449),(1591,13208440772759499759657),(1592,14093884491596361588791),(1593,1144041864204927194),(1597,1878059874593038386),(1604,15503646873),(1606,1711436583985127484),(1608,842270998262964375),(1609,140203907727543),(1611,14093884491596093153335),(1615,1153061708312830135),(1617,128657827389637),(1618,1720444883825385534),(1622,1153061708111863998),(1623,1062978720179380399),(1624,169328347734036),(1625,108209781791925588034134052),(1627,1071985919434211494),(1628,15385080012813586153514),(1639,23891640325),(1640,13020602547),(1652,13135468926553383272468),(1654,229255422951492),(1659,563012082405703748),(1662,195721459228708),(1665,1720444884227645487),(1667,13577366650333441122352),(1672,208915598762075),(1674,1720571878760570927),(1675,195720318345284),(1677,16175161575),(1679,140204712886453),(1685,837761893560393765),(1688,102266796671027),(1690,10404224894390134603803),(1692,1144016572014460980),(1693,1873567271356948535),(1713,633902376736029476273035395222),(1718,13135468945794836873261),(1720,77379406772004142244561054),(1724,139101912670395),(1725,13691756731),(1726,208915598811227),(1729,986394983572717723),(1730,229256563884123),(1736,107602220121856116385284149),(1739,15504007351),(1741,1071983720075387046),(1743,77077544251979210161438882),(1750,138548666663033),(1751,139104060407995),(1755,74962256307203669542961260),(1772,1053968770869780564),(1773,1612349146919657510),(1774,13135216819544397938756),(1776,139648178307193),(1777,9372062984418702459000),(1778,9372080998817211940988),(1783,206725233705086),(1787,1144016572014461054),(1790,138554573144173),(1792,9372026982006338297924),(1796,9372081032906099441784),(1799,1711499815500619836),(1802,8707921672961711890605),(1815,918833841732616340),(1816,9297996781647626756220),(1819,1135006073419169829),(1822,9297996782744386895935),(1835,13020651699),(1836,15168192699),(1842,122608030015637),(1853,9372081028500267327595),(1854,113811936993429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475392 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x376c13c838704dd 0x282c3fd89b305ca 0x1f9c25684ab01be 0x104468b87f109a6) (w 0x24642f2811507ca 0x1a9407c811d10b6 0xb0c03788510ad2 0x34c437683151896)) (q (w 0x7418b830d002e 0xc040988b55001a 0x246c204892e822b 0xb0c2b4806f022a) (w 0xc5c006801d16aa 0x5c1808d310262 0x1bb46258315061a 0xc3418a802c822b))) (q (q (w 0xc208ac115005b 0xc600b819d020e 0x249c4af821f12b9 0x342083c8691226) (w 0x41c252806d0656 0x1bc018814b069e 0x3e4154800d003a 0x1bb418685b5002e)) (q (w 0xb0c2b485a910a2 0x45401680990b5e 0xc040984017862e 0x1b6c1d34017802e) (w 0xeec3098e00805b 0x130405e80d507ca 0xfb2018c459098a 0x1e843d7836100aa)))) (q (q (q (w 0x1d6c25684b907f6 0x131c0da80bd0776 0x157c63d83e5164a 0x260c70088250bca) (w 0x74118802b0d42 0xa84018851b16b2 0x263c18d88850962 0x24d422c866f1216)) (q (w 0x242c17f89470616 0xc452589888063 0x8642664031931e 0x44c229406d86d6) (w 0x21f44a9897f022e 0x109c103406f802e 0x176204cc0a9085a 0x1632054c5db0096))) (q (q (w 0xf9467640d19cae 0xd1400c834c81ab 0x18c0bb40199922 0x2b4a07cc6f1045a) (w 0x247449889c11336 0x41e00b898b12fe 0x69c0f88595093d 0xaf41d682f50d3a)) (q (w 0x3e4235411385fa 0x2cdc00c40f98de2 0x341d6811301f2 0x9ec0674019857a) (w 0xaf40068c9f1ac6 0x3e60418087075a 0x16fc30f8c931309 0x25dc5ef883b0ffa))))) (q (q (q (q (w 0x744c5897f0b3a 0x367c428827b0416 0x33c1118277057a 0x640068087075a) (w 0x15dc6d64113802e 0x57c35088251492 0x3b404583db0226 0x34067822301e2)) (q (w 0x22e00c8087075a 0xd3458f814d0035 0x1e413b81ed068a 0x64041808b05ea) (w 0x361d682bd001a 0x160a00cc11909d1 0x19ec262401b80ba 0x20e00b841e80f3))) (q (q (w 0x24ca045c33317bd 0x59c69a40cf8a0e 0x25da076c4e509d6 0x5c4834113802e) (w 0x45e00b8930822b 0x262a08cc01712c1 0x5c37c411d802e 0x52e00b89848263)) (q (w 0xc620a6c0171285 0x5c4bf414f802e 0x56600b887c82a7 0x316a0afc0171239) (w 0x5c6f14167802e 0x5de00b8e0882e3 0x2bba0bcc0171bdd 0x5c2ce419d802e)))) (q (q (q (w 0x6a600b8db6834f 0x4b204fc017013d 0x5c39f412d802e 0xa600b80288397) (w 0x8fa0f6c01703fd 0x5c04041f1802e 0x7fe00b82ec8103 0x11a101c0170cb9)) (q (w 0x5c0e14047802e 0x5e00b85f08387 0x45a103c4ff0039 0x148c53b4209983e) (w 0x12e114804a8433 0x7ba10fcdad0239 0xaf41d441ef8ada 0x86e15b821a8447))) (q (q (w 0x922116c56f1b35 0x9c324423f80ce 0x30e01180c28493 0x358a126c0670c99) (w 0x1f3c08e425184e2 0x9be1dc811684c3 0x31ca074c03901d1 0xdc01a4271883a)) (q (w 0xde5b0838c806b 0x74a13bcccf09f5 0x41bb41d3871e 0x8601081b68003) (w 0x23a028c05102c1 0x10ec00e408f8466 0x6de221801c82c3 0x72119c53d0039)))))) (q (q (q (q (q (w 0x150400e42818882 0xa2628f801c8507 0x7214cc51b0039 0x49400e412b8256) (w 0xafe279801c824b 0x72161c5210039 0x146400e42d38a3a 0xb966c1801c85af)) (q (w 0x72176c4f90039 0x13f400e42f189ee 0xbd6270854a803b 0x952180c4e10a51) (w 0x60405442558dd2 0x3a664480e88153 0x3b216cc57305b1 0xa9400040ed8d2e))) (q (q (w 0x14602980508003 0x23a029c2430315 0x794210408f84b6 0x3a62d280e88317) (w 0x2d1a0f2c12911b1 0x31246568927179e 0x802121c6e901fa 0x18d443f8b4500a2)) (q (w 0x1294016892b06fe 0x278438088bf0eb6 0x248c0f28243125a 0x1d64541885f01fa) (w 0x276c40988250e3e 0x23aa186c66f1056 0x12b4108800b0f6a 0x1d6c2df8a0f094a)))) (q (q (q (w 0x1c0430e88bf18f6 0x90c36e892d13c2 0x2a0c42f830d0746 0x3f437488250e3e) (w 0x56c06f82508017 0x102c09f83e302de 0xac41578323041e 0x26460684e7124a)) (q (w 0x66c11a842b085a 0x16fc507857f0416 0x208c42f80fd0bca 0x1c7c3ac8a83105a) (w 0x1a5c34a829f104a 0x124c30e852d05ba 0x2e2c37483a30dba 0x2642a1892c8133))) (q (q (w 0x5ec32d40998dd2 0xd1c36e86df04f6 0x7946988bff06d2 0x266374829f0132) (w 0x5ec00a413f861a 0x124c09f808901f2 0x24941ce86dd0dbe 0x2e37480990016)) (q (w 0x2c5248d7d1265 0x24c49780fd104a 0x2c35081168017 0x23ac0c9808e8017) (w 0x9e457c8673085a 0x20442bf85bd13f6 0x2d2454187590e3e 0x23e5bb87e10fe6))))) (q (q (q (q (w 0x52a04cc0cf0fd1 0x52a07cc1530bce 0x2a09fc1530bca 0x24c09f415b85ee) (w 0x5ee525811882df 0xbb20cdc2990989 0x79665187eb1cfa 0x83e1788e650039)) (q (w 0x66c10781e50981 0x2b72107c29903cb 0x5ec0d34235873e 0x12c4041417b827e) (w 0x45c18d81ed05f2 0x136c08a42438546 0x1af213cc2f904a3 0x21143ab8327069e))) (q (q (w 0x84437a86330da2 0x3fc39a87f884f7 0x6d413d815f03a2 0x28a20e8c55f0422) (w 0x17c3c489d50966 0x1cac2bd427b8376 0x57c31986d1108e 0x74425082b904f6)) (q (w 0x5642f785ed0bc6 0x926328824884f7 0x57c0dd8a2900be 0x1e343f381d10c66) (w 0x9ec34c86fd136a 0x5c0898279022e 0x5ec2f1813f0486 0x157c2f7816f08b2)))) (q (q (q (w 0x1cd202fc1a702a6 0x157c10881b503b2 0x2414189811483a3 0x74425082b906a6) (w 0x56408b874102be 0x26d442685ef0bda 0x163c423872b0712 0x17c156814d0abe)) (q (w 0x90c22c8113002e 0x69c09f816f02f6 0x20a02fc5e302a6 0x74625880e981d2) (w 0x1af435d82891475 0x5213cc6f50487 0x17a13dc2830466 0x17e09f817b03a2))) (q (q (w 0x178c02f853104f1 0x5bc22c813f034e 0x193c13d84d080bf 0x1a4172823f00da) (w 0x1a7416182890ade 0x1b603d82b714ea 0x178c22f86f517c5 0x17e0d3805f027e)) (q (w 0xbc203dc28900d1 0xb0c03d413f8846 0x5be105810a80f7 0x36a0bdc52d05d9) (w 0x12420c8463090a 0x13044c98407134e 0x69e092801c81b7 0x14ea13cc2810bb1))))))) (q (q (q (q (q (q (w 0x1fc1338283836a 0x26a42bf83810b7e 0x1f9c3fe86731662 0x1d343f8880f108a) (w 0x99e150875b102e 0x1fc0da81ab1859 0x2a0c38f8d170afe 0xe4089812f05f6)) (q (w 0x6ae0ac84a9094e 0xab610c8a3b008d 0x9e2157c2990d85 0x1b2213cc56d0cae) (w 0xac66818bf5053a 0x112214ec62f0539 0x35ec06842f99cae 0x6dc0b08415002a))) (q (q (w 0x15b40c085d90502 0xafc1fb42fb995e 0xafe1108e15082a 0xbc2a98353028d) (w 0x9f403780c30a66 0x56422f8211041a 0x10b402f85bf094a 0x15cc172834a80df)) (q (w 0x12fc15f40c38d36 0x12945cf41478186 0x8460558d3a841b 0x5d20f1c57103c5) (w 0x5d61c7863d03b6 0x9f60db85730bb1 0x49413e8c1705c9 0xc3605489aa84fb)))) (q (q (q (w 0xb9218ac50b0721 0xf3c170427f84fe 0x16f460e853704c6 0x15946ed89fd0d8e) (w 0x1164089801717b2 0xbc2131c05f02a6 0x269c51542e18502 0xa6436182ed048e)) (q (w 0xd22123ca410a5a 0x92a172c01d13d6 0x91c366424b87e2 0x14b40f582f0848f) (w 0xa641238a3b0d9a 0x91e53881eb9482 0xc5e34b832509cd 0x2d6426281550d85))) (q (q (w 0x198400f431980d2 0x275a00fc9a707be 0x187c047432387ca 0x5640a9805f0226) (w 0x185c18c408f90a2 0xc9629983ee8633 0xb6a193c5311509 0xa1a16dc8a70d0e)) (q (w 0x18c159432b8da6 0xaca199c2bb088e 0xccc0aa8371105e 0xace26281558f0a) (w 0x395c18c8ac70d85 0xfd40aa87851af2 0x149a0aac4c107e2 0x7413ec27d0256))))) (q (q (q (q (w 0x21c17a431982c2 0xb3e0a082ce8667 0x1b241c1861d02e5 0x6dc12541738d9a) (w 0x3c40248c568497 0x3cc5958afb05ea 0x269c2038c891b2e 0x6d410040499426)) (q (w 0x1dd4148832881e3 0x80615184b90b22 0xbe0388625005d 0x2992038c2a5024d) (w 0x34206ec68301ba 0x6640ee40d18452 0x6662038cb6824f 0xa4629c847709c9))) (q (q (w 0x24b2152cb9b0bd1 0x30b403f42f58a56 0xcde38f8a8315fe 0x217a19cc0390105) (w 0x9c011802519d2 0x17bc0dc857e8047 0xdcc19340258abe 0x6e64d8849c804f)) (q (w 0x244c6ec81a114b1 0x8fc33641a192b6 0xc92057c8cb015e 0x85c0cf423f8a5e) (w 0x73430c432583b2 0xfbc07382c4867b 0x16fa162c41b0e76 0x193c262433f98b2)))) (q (q (q (w 0xbc45068c288687 0x2cc40c7852d0706 0x1fc296813e869b 0x164c0c7413f9662) (w 0x2f946c8436b92ba 0x30ca1b8c95d124e 0x250449789750542 0xdae538836a86e7)) (q (w 0x24fc48c8b5112e5 0x1ad4298817286eb 0x5ce62483690566 0x121a159c1550989) (w 0x284c4d388cb0a5a 0x16b42b6827086ef 0xdfe2988b3a84e3 0x13145c3878502f5))) (q (q (w 0x14c45c3417b84e2 0xacc0bd438d82e6 0x208c519838d0532 0x5ee18482710d42) (w 0x158472b83770345 0x86451d82b30a4a 0xacc0f2437786fe 0x28cc1bb81e58532)) (q (w 0xc240bd86a11046 0x1a74206809a82f7 0x2ffa159c56d04d6 0xa042e78e57082a) (w 0x1b0c15d81a7036e 0xb7c0a3437786d2 0x182c0348221052e 0xddc1b482c30512)))))) (q (q (q (q (q (w 0xa5e2d68abc828f 0xb84176812b0029 0xb861b5895e85bf 0x311c15483890ba5) (w 0x20a176cc971186 0x28cc0b9417b82f6 0x5ce01e86a11046 0x5cc1b5c29906ed)) (q (w 0x5ec0a741738106 0x2eac29888d686ff 0x2464598807f13be 0x208c51988250e3e) (w 0x21441ba438d8d42 0x2cc45b94335866a 0xbc21bac8231466 0x14b429882990676))) (q (q (w 0x25c5f980d906ea 0x7ac1c189ab0216 0x28cc1bf82b702e6 0xcee0bd86a11046) (w 0x18841c1816f13f5 0x140c0084375831e 0x94c5f9438f894a 0x1b45ce8a7501ba)) (q (w 0xcd41c782b706d2 0x28cc19d837512ba 0x20ac411871f13b6 0xda40bd86a1104a) (w 0x7041bf82b702e6 0x7ac1c488fc80db 0x1a844118a3300da 0xb7a036c3a10106)))) (q (q (q (w 0xf401540dd84f6 0x5ce03684d917ca 0xd8411e80570041 0xedc5c081410f3e) (w 0xa8433e81bb08e6 0x26cc4158a570d4e 0x1a844118a331a06 0x15e48989270043)) (q (w 0x3dc1df84d90056 0xafc034417b8636 0x15b46d782790512 0x136402b423d8c16) (w 0x1a844118a331756 0xc6c07b817b06d6 0xf8202bc06d02e6 0x1b418580570056))) (q (q (w 0x28cc01c81a280af 0x28320b9c6a11046 0x13040ab83f11cae 0x1b0c1c18b9d05ca) (w 0x104c1b4829903d6 0x1a844118a3302e6 0x24fa0abc05700da 0xbd41df85bb0042)) (q (w 0x24b45d5802082e7 0x5cc14c813f127e 0x1c7c18d84b1071a 0x209454188231466) (w 0x13641b840218d42 0x2094541802102e7 0x3dc0ab830b0d42 0x1f2a010c05700da))))) (q (q (q (q (w 0xc2c010806d0056 0x6d45b8405780da 0x26cc2568bf5058a 0x18dc63d875b1466) (w 0x1a8454288251046 0xa842af887901ee 0x178c15741578a62 0x25f418981a902ae)) (q (w 0xda403687cb125e 0xc2c01080571282 0xac036402180da 0x290426c859280af) (w 0x16120abc8231466 0xf8c3a2876305da 0x2eac681816b07de 0x208c4d98a330eae))) (q (q (w 0x55c0fa86a1104a 0x843508d3100ae 0x55c002858482af 0x15c1f080570042) (w 0x83c26c82e080af 0x28cc02b8b3b0a62 0xc2c01086a11046 0xe24123405780da)) (q (w 0x15c010894112a2 0x482010c0570f96 0x2d6415d84c907e2 0xe5c1b48bd70c1e) (w 0x240a02bc2bd0112 0xe3410484dd0b76 0x1a844128a8305fa 0x2243c280570962)))) (q (q (q (w 0xbf4010406d8042 0x48400288fc8243 0x1e1402b406d80da 0x1b404140578112) (w 0x2ffa036c02105fe 0xa6415d4089872e 0x1b2090c37901b2 0xbfc0e0802105ee)) (q (w 0xb0c11e40218042 0x68449c406d86ee 0x5ee57486b282af 0x2820d0c0211bc1) (w 0x68e01081a10056 0x25ec017819701dd 0xe41688c7b06a6 0xc405e829912ae))) (q (q (w 0x1a9c25884c70982 0x1d6454382a1110a 0xf941c0855f0e3e 0x2c8c0da85bb1242) (w 0x3dc4c18a830bca 0x68c70081a10142 0x5e4412882b1026 0x844c48935128e)) (q (w 0xc601581a0805f 0x157c2f28b4f0ce1 0x262449a80311306 0x2840d0802f0042) (w 0x8601087d10042 0x54430b402f805a 0x4a410c84330202 0x21dc12a8b9d0dd2)))))))) (q (q (q (q (q (q (q (w 0x1b3c0b940318042 0x8435088251506 0x8207bc03101df 0xc43e541518d9e) (w 0x1ba42a1403181ee 0x42419184c681ef 0x93c1d283c5029e 0x40451d86170622)) (q (w 0x214401886e90806 0x3bc12a85e302a2 0x1702077c021005e 0x1b742d187fb0c3a) (w 0xe141c3831d0fce 0x2cd41a983510706 0x178c4a8880509aa 0x1ba407e825503ce))) (q (q (w 0x257c150897510f2 0x250448d897d09b2 0xc4017815101de 0x3dc018c0210016) (w 0x2dec05940ef8042 0x16c23384cb105e 0x9545ce82351476 0xbfc249866704ea)) (q (w 0xe8c36e8bc91716 0xbfc041805b8dd2 0x3bc010802f0062 0x15241d28d70805f) (w 0xde437481010622 0x285c68f8b59049e 0x8601780210063 0x84059c30b0105)))) (q (q (q (w 0x28cc64b4021805e 0x178c68b845f0fce 0x131436183e502aa 0x28ec010814b0982) (w 0x88422f40ef8432 0x6bc57c824d0402 0x1d5c5b88813168a 0x211442484ab1692)) (q (w 0x8c43648b9f108e 0xa6435a8b590a62 0x44c313855d01de 0xbf40a682a104e2) (w 0x52c0ac81670056 0x16e40108459022e 0x832080c33901ef 0x128410a41098a62))) (q (q (w 0x1d3c40986390af6 0x21240ec805d0e56 0xe2464b8b01108e 0x1574084814708be) (w 0x44c31382a102b2 0x404010814b08b2 0x3dc08c8117029a 0x102207bc2fd0042)) (q (w 0xac15981130c4e 0x5340af81170296 0x1dac0fe41018042 0x139420c87d90086) (w 0x1784211848315ce 0x15b40cc81cd0196 0x3ac2694043880e 0x9442038043082e))))) (q (q (q (q (w 0x1b429884a50a06 0x46408b815f0376 0x116407b81710202 0x1cc454c40438042) (w 0x10c08981d70aba 0x5c415081010232 0x6ec22c814b029a 0x8408b80f702be)) (q (w 0xac02b81708087 0xae02180f70042 0x46401082ff04a1 0xae01080430056) (w 0x232c5ca834b08bd 0x101c04d8a3b01be 0x27ec10582191426 0x14c459888450e3e))) (q (q (w 0x840a684590296 0x116408f815303ca 0x10e01c80210056 0x17ec3dc81d90835) (w 0x14c425684ab07fa 0x44c0978159011e 0x3ba02bc05f02a6 0x99c02b82990626)) (q (w 0x52c0a680430226 0x54c08f805f022e 0x8401581cb08b2 0x942021c2fd0962) (w 0x44c08482670356 0x45c0a682a10672 0x10c08c81cb00be 0x1164015811f02a6)))) (q (q (q (w 0x20a02bc0210296 0x10e02180570606 0x15e02180210559 0x1bc211815d1819) (w 0xfe41f283eb160e 0x1fc410587d90ffe 0xcfc3a788171636 0x15c08c84a50a06)) (q (w 0xbf40a682a100be 0x187c07e8565022e 0x44c374824502a6 0x840a58043005a) (w 0x15e18980828087 0x2b52021c3090085 0x90c3088a8100f6 0x1be128811880db))) (q (q (w 0x10e0218a4b00ad 0x15e0108379008d 0x157402880610af9 0x1b637a806c80a3) (w 0x54c2dd86c113f5 0x224105802b023e 0x52c08b8171057a 0x8422c804302be)) (q (w 0xbfc037407b85ee 0x16c037408990ee 0x15c044802d05fe 0x15fa016c02100f6) (w 0x292c04140578ac6 0x9a016c02d05fe 0x17f2013c0a109b2 0x115452b856b0282)))))) (q (q (q (q (q (w 0x5a4239882b1702 0x1a845a7828f03ae 0x30d44ad82a1000a 0xf8443489271226) (w 0x1a9c01385b909b2 0x24c337802d0086 0x1b401780e9005e 0x9e0178a4b005e)) (q (w 0xfc65880c90509 0x203c29a80290f1a 0x1b2425484a70fde 0x16ec58e84b717ea) (w 0x52c08f81d3096a 0x57c0dd82a102b2 0x11640a981cb00be 0xda40498046805f))) (q (q (w 0x1d040e88112807f 0xb40a68153005e 0x46408b804302be 0xaa017c02708b2) (w 0x9c017802b809e 0x52c25a8152805f 0x1ba40498245094a 0x10c0af802f01fa)) (q (w 0x45c016814d0542 0x98a017c0270232 0x282c3fd852d134e 0x16ec58e87e71662) (w 0x54c0e58a4b0296 0x6ec22c802f00be 0x9c08b804302be 0x252015c0270056)))) (q (q (q (w 0x117c0dd85bb069e 0xfc0b3814b008e 0xbc01586e91496 0x10c013815f022e) (w 0x82015c0b3004f 0xaa017c02b1496 0xf9406d403f9496 0x2d240fb812d0aa2)) (q (w 0x2cc452d8847163a 0x1164298803f0296 0x10c0af802b004e 0xbc0a981cb00be) (w 0xef40b785be805f 0xadc1a688450e3e 0x72c22c820f0c42 0x1dbc361805f02a6))) (q (q (w 0x1b414c80210296 0xac0188379005e 0x20a4623402f804e 0x211c5a680430102) (w 0x117c016814d116e 0x292c0108459007a 0x9c0158031005e 0x14c4090819a805b)) (q (w 0x292c0108459005a 0x9c0158031005e 0x10d438a890e8043 0xae601827c804f) (w 0x50c1dd402d824a 0xf52017c35d0f2a 0xc61ae85170192 0xf615082ff0299))))) (q (q (q (q (w 0x24e201fc64305f5 0x1c3c329867d05fe 0x28cc4d982e917fa 0x20ac4118a4913b6) (w 0x3a44ad86a1104a 0x84041896310d2 0x10c04989648087 0x20a021c4d9124e)) (q (w 0x6ec0c6404785fe 0x57a027c55d0ba2 0x11c0a6804f0626 0x19bc22c81d10226) (w 0x464041803d023a 0x24c0108043022e 0x10e17f8114807b 0xfba023c1d10231))) (q (q (w 0x72449c802717ea 0x2eac182837117ca 0x26cc4b282e90b0a 0x29240558a571466) (w 0x20ac41180fd1506 0x144c2838515104a 0x257c434899d0d42 0x13644b18927007a)) (q (w 0x2f1c07e404f8042 0x13644b1895f020a 0x13e010803d009e 0xfbc14e84751765) (w 0xd6c0de8a4c80b7 0x6ec1248c6480db 0x1ee17e815e80df 0x47408b835d034a)))) (q (q (q (w 0x15c03740818042 0x15e395805d0376 0x20e4036808100f6 0x17d408c85110d56) (w 0x47408b803d0296 0x57a037c021009e 0x20e403680570072 0x4542fa85110d56)) (q (w 0x4740a682a10062 0x45c26d806f0042 0x13c08c803d0296 0x53415083148063) (w 0x57c17e8021023a 0x1aac41c805d166a 0x44c2ae85f5022e 0x47408c80fd0a16))) (q (q (w 0xc40bb814b0042 0xc6010803d009e 0x2a40678bb71409 0x31c2b6864305f6) (w 0xf601089330bc6 0x94092802b1259 0x14541a785f3068e 0xf43f486ad17be)) (q (w 0x34e45b082bd072e 0x217c499890d000a 0x20945248a83125e 0xae17e80210d42) (w 0x2f5c025846704fd 0x1a411a856d05f6 0x35c118892d082e 0x17cc09f812b024a))))))) (q (q (q (q (q (q (w 0xaf41cb8a05068a 0x4c40028d390a26 0x28cc38f85010cde 0x1ab40a2834f1046) (w 0x17d435088251492 0x24d40158bc7133a 0xbf4010893310be 0xf601080ce8057)) (q (w 0x2fd409e830f063d 0x1e5400285470a62 0x217c49985ff007a 0x28cc0158923126a) (w 0x1a8441687e31046 0x8449980990042 0xe240b582a4807b 0x190c17d89251a62))) (q (q (w 0x161c2f180c70bd6 0x26cc51989231266 0xd22025c021125e 0x300c09281a70b9e) (w 0x17a4321838305f6 0x904012825f125a 0x24942898bf50be6 0x14041a78145000a)) (q (w 0x161c02587e90d5a 0x248c49a885f1266 0x20945248a830056 0x208c519882b14ae) (w 0xf4497890d0d42 0x9045dc40258042 0x141f185f30f66 0x2a0c2898bab17ea)))) (q (q (q (w 0x24d44118a331a06 0x17d4356814510be 0x267435088251492 0x12c401280211266) (w 0x9601589230062 0x22dc2ac813d0a8d 0x208c4168a330fc6 0x33c29886a10f2a)) (q (w 0x31c2ff8445092e 0x24d442f89330bc6 0xa6c2d3802b1246 0x77a01ec021004a) (w 0xe244618b9b0322 0xc142f987610552 0x26cc51988251506 0x24ca027c6a11046))) (q (q (w 0x24bc01e80210132 0xe0c2e783f6807b 0x1a42f48125034e 0x190c0328b9b05f6) (w 0x15fc492892d0d2a 0x8c41208b6919fa 0x5142898bf5009e 0x12c35586ad0a02)) (q (w 0x2a0c5248a331366 0x161c35088251046 0x24bc491885f1266 0x8dc2f9404b8042) (w 0x12a02bc9a90b7e 0x24bc2d381f50536 0x940158935007a 0x9043d88bb8807b))))) (q (q (q (q (w 0x144c5fa804f00b6 0x340c41588131506 0x1ab40a288231466 0x17d435088251492) (w 0x940fa803d133a 0x217c49a802b1246 0x161c01884b11266 0xbfc10f40258042)) (q (w 0x160201ec0210057 0x7e40f080090ac6 0x260dd825f0516 0x14c4520808514bd) (w 0x2ac19687a91016 0x143c2f586010bfe 0x2a1c5198023007a 0x20944118a831492))) (q (q (w 0xb7401285870d42 0x115c50d84e2807b 0x3c29885ed08aa 0x2514150867d000a) (w 0x26cc51985871c6e 0x2a0c54380231046 0x12e01086a1104a 0xfbc25c853909c5)) (q (w 0x2e0433e81cf0d52 0x2a0c0dd800903f2 0x26cc519882b14ae 0x1d9418285eb1046) (w 0x1dfc14583290f66 0x292428785ff065a 0x13e30086a1104a 0x141c2ac84dd0cd1)))) (q (q (q (w 0x19f41f784750a72 0x9c182804f121e 0x12c30085ff0a1e 0x28cc4d987e30046) (w 0x2a0c5248a8714ae 0x20944158823105a 0xc425886a1007a 0x6b2011c0250b0e)) (q (w 0x8c4c382611a36 0x8e011808b0042 0x2b4c4c18d1b1311 0x248435088251506) (w 0x940118021131e 0xa1c1a18a128047 0x84189821e804f 0x215a025c023007b))) (q (q (w 0xa1c50985770c9e 0x9c4063404f9a36 0x2094524802317be 0x2512011c6a10096) (w 0x3c150802b8056 0x178c01f89810bda 0x209454389551102 0x1322025c0210d42)) (q (w 0xfc05e8c0305a6 0x1a540d683e508e6 0x2a0c025826118ca 0x38dc4aa86a1104a) (w 0xc40118025123e 0x13a025c021000a 0x12c35088251492 0x178c5dc404b8062)))))) (q (q (q (q (q (w 0x14d4364861d05f6 0x1e3c3d98085076e 0x97c4be82b90652 0x2b4c1748b6117fa) (w 0x2a0c5248a571466 0x6ec412882b1046 0x21e4609891b0d42 0xc4258804b130e)) (q (w 0x8401180250b0e 0x178c01f80c68097 0x58c0c5827a807f 0xa1c4d384071426) (w 0x644155405b8b4e 0x1961c488c314ce 0x2a1201ec03d0095 0xbec1db861d0a6a))) (q (q (w 0xae44a88bf5086a 0xbc0558a331366 0x1a8415088251046 0x18042ff82fd1282) (w 0xbe43c85e3018e 0x37432c82270525 0x1342f4897d0706 0xbf44a08bf5086a)) (q (w 0x1aac4a883050a02 0x26cc1748b6117fa 0x208c52480ab1466 0x1a8443c8587104a) (w 0x9401e805b005e 0x2ee2017c04b0046 0x2d9419487b3007e 0x2a0c52482e917fa)))) (q (q (q (w 0x37dc0dd86a1104a 0x9401884b11242 0x22144c4898f0046 0xbc2078021005e) (w 0xbe10e8b308047 0x7a201ec2fd127d 0x284c024817f0666 0x14c47188aa9134e)) (q (w 0x260414b80210ada 0x208c30e8e7b1466 0x19bc01886a1064e 0x8c5e380210046) (w 0x2c5c0b682ee807f 0x2cc40c7826508f2 0x26046ee829500fe 0x9aa025c0210cde))) (q (q (w 0x28cc02580310496 0x2094541871f1046 0x8c718803f0d42 0x28cc02582710042) (w 0x20944118a830e3e 0x12e01f80230d42 0x2a0c1c681bb1771 0xca43d986a1104a)) (q (w 0x15dc6678bfd0a26 0x19bc01884b11bfa 0x209452482eb1506 0x94011804b0d42) (w 0x9ac695406f8042 0xc4258824b1772 0x20945418a4916c2 0xd7419487b30d42))))) (q (q (q (q (w 0x17d45b08ccf0d5a 0xbac5418003007e 0x12c35088251492 0xe03780250046) (w 0x19e42a782b10079 0x1dfc3e38053066e 0x2eac1968059060a 0x204c5198ccf05d6)) (q (w 0x208c28a8a831492 0x1a8428988251056 0x19bc6fe81f5133a 0x12c00182710042) (w 0xe0128023007e 0xc010866f03e1 0x24c4c340038046 0x1aa011c0030042))) (q (q (w 0x15dc2f18caf0622 0x24c4a8850717be 0x1a844128a490156 0x8c001800b01fa) (w 0x5f406581988047 0x19542b685e30bb6 0x2c48f85bb1302 0x662012c0211506)) (q (w 0x11ca01eca13067a 0x319434a83e51706 0xc448f802504c2 0x209454180030016) (w 0x9601080230d42 0x8426e80391211 0x20945248d7d004a 0xc07e80230d42)))) (q (q (q (w 0xa841678a688007 0x46c1e483aa8047 0x17b4514888113b6 0x844c08979166a) (w 0x6d430a8a08804b 0x1c43ad8d6d0972 0x22041b683e31006 0x845438a830aba)) (q (w 0x1ab4120857e8073 0x17d42cd403f8c02 0xf2c1d5404b86e6 0x1a5c2988a410272) (w 0x220422a800f054e 0xb5c18c40538042 0x94029802d14c6 0x115400782a1128a))) (q (q (w 0x146f28a290bc6 0x12c448f8e3704c2 0x2a0c49988810062 0x1b1c4128759150e) (w 0x208c5198d150aba 0x25e4350882b13b6 0x16010898f0006 0x1d6c15082fd1289)) (q (w 0x25e435088250aba 0x294587400f8042 0x1f1c4c08c5d17b6 0x1b1c1f1876306da) (w 0xe2012c02112f2 0x265c10f40398956 0xe457481c507f2 0x12c416e80250b72))))))))) (q (q (q (q (q (q (q (q (w 0x3c0fa871f0cde 0x34545d68367104a 0x157441589db0d8e 0x25e435088231466) (w 0x76404640258042 0x230c6238ca51482 0x1de401289451c7a 0x2eb41b380750e92)) (q (w 0x1b1c4d9875712aa 0x208c5198d150aba 0x1a5c6b6882b13b6 0x20945418a87001e) (w 0x9601089790d42 0x2f6c01c8bf50055 0x28cc68a855d0d8e 0x209441589db1046))) (q (q (w 0x113a015c0210d42 0x260462e811b07a2 0x33201cc021131e 0xd84168805389ba) (w 0x2a1c6b6860300aa 0x1e8c39c88251506 0x5ac1b6880306ce 0x1b1c68a89b30d2e)) (q (w 0x28cc2ae882b13b6 0x81a037c6a11046 0x27411381b704f6 0xd3c1c184470692) (w 0x28c05383bb0b8a 0x1bc68b83cd095e 0x84c01c85b9005a 0x1d457487c70ef2)))) (q (q (q (w 0x25140b5836706da 0x9418d802b05fa 0x1400786971ada 0x28cc4d986c71a2a) (w 0x2a0c543871f13b6 0x1a84412882b1046 0x24cc4bc898f0aba 0x19bc00180310962)) (q (w 0x2fc02240058042 0x29a4150875b0b66 0x2a0c0dd800901c6 0x28cc4158a57150e) (w 0x1d8438c82b91046 0xca43d983050efa 0x29245b082e917fa 0x138a004c6a1104a))) (q (q (w 0x14c46888507010a 0xbf449e40259466 0x89c13d402b8542 0x2740db85e1040e) (w 0xe65428aa90c3a 0x58421a8a631279 0x14b429a82071446 0x16cc01680850072)) (q (w 0x1d6c2ad88510abe 0x2448b80250056 0x253418282b9100e 0x26cc5b08bfd05d2) (w 0x208c52480ab1466 0x21c433786a1104a 0xc425880031256 0x1a5c02984728013))))) (q (q (q (q (w 0x11ec2ea8018804b 0x12b4283830f0c7e 0x28cc29883271a22 0x39a00cc6a11046) (w 0xe4c17380a709ba 0x1cec34b804d0bd2 0x208c4d98a330f4a 0x1cdc01281df0d42)) (q (w 0x6457487610652 0xc1440382b90e86 0x2ff419787590156 0x2924174887116c2) (w 0x2a3c1af8cfc8033 0x1a4c00c80850bd6 0x1a844118a331506 0x2d845fe8305100e))) (q (q (w 0x6652482e910e2 0x10d449e82ff0661 0x208c51989b30032 0xc495866f0d42) (w 0x2afc00480310962 0x26002800312f6 0x33c06e802d0921 0x2fd43ca89230a02)) (q (w 0x8455885c30be6 0x2eb454289250f9a 0x20ac4ed85c30a6e 0x292401f88231466) (w 0x157435088251506 0xa041034019926a 0x1c6c20a827b004b 0x44015c02d068e)))) (q (q (q (w 0x24942bb86af069e 0xa7c00c82390a2a 0x29242ae80050eb6 0x20945418a6f1046) (w 0x24d400480030d42 0x15640dc84308023 0x145429884ab09d2 0xf4405384ae8073)) (q (w 0x243413781d705ce 0x3112022c9230d2e 0x1ec457481f5037e 0xfbc1b380450eba) (w 0xb4502892302d6 0xd3c09b813d0072 0x249457a85770d5e 0x1a5c00c82390a2a))) (q (q (w 0x2ac43638d150022 0x19bc01884b1126a 0x28cc41589db0eb2 0x20b43f188231366) (w 0x292401f800314de 0x157435088251506 0xfea008c0050012 0x6c45148123079a)) (q (w 0xbfc47e40198376 0x141c30640399a62 0x31c5a78224808b 0xb5c3038318809b) (w 0x1be016844900a7 0x1b341c18039009a 0x34c201cc29f0062 0x345c063806f0582)))))) (q (q (q (q (q (w 0x49c50e83f913ba 0xf1c022803903ea 0x1d8c3ad829f00e2 0x1b341c183290f76) (w 0x2ff42e1853717ea 0x20ac4ed86c71a2a 0x2ac55888231466 0x29bc2ae8a49007e)) (q (w 0x1a8400188251506 0x6406640398062 0x13a200cc69708e6 0x13625585070862) (w 0x2ba40ee8a371439 0x59401c8019009a 0x1f1c3668bd9042e 0x1cdc3b187bb0ef2))) (q (q (w 0xcbc15c853717ea 0x170c194832d00b2 0x2ac43638d1517fa 0x1d6454380310962) (w 0x208c519882b13b6 0x292401f800314de 0x2094055855d1506 0x144c3f440398d42)) (q (w 0xbfc485406f8bfe 0x1c6150894709ba 0x1cc3208a370b11 0x16e43dd855d0cde) (w 0x14c1e382f880f7 0x29c25c840b005a 0xe5417185c503b2 0x2fa4205407b80f6)))) (q (q (q (w 0x11b40ec80a70c82 0xe0c20a82e30b8a 0x248417e894700f6 0x12c42dc82170032) (w 0x276c5438a830cde 0x255c41189b31056 0x1a84412875b0e6e 0x30f456f40198aba)) (q (w 0xae405584b10032 0x1ea43bc83290f66 0x2ff4037832d1016 0x1d6c5418a49007e) (w 0x662ae86a1104a 0x1ee2ae81bb1965 0x1fe5fb81db0385 0x248403f82fd128d))) (q (q (w 0x295c038801900f6 0x208c4d9882b13b6 0x1a844128a8314de 0x1400480110072) (w 0x702002c0030062 0x170c33e87f505fe 0x29241748bfd05aa 0x20945418a6f1366)) (q (w 0x208c519882b13b6 0x2601081f10d42 0x7d4007838902f5 0x162c3658de5138a) (w 0x2a1429b8367064e 0x12c43188009174e 0x15743638d150062 0x276c4118a3303e2))))) (q (q (q (q (w 0xc00286a11056 0xa840c1400f8042 0x1ef4007831b0cc6 0x1b2c03b853706da) (w 0x18c40048ba7150a 0x34542ae86c7104a 0x208c519882b13b6 0x140f880030d42)) (q (w 0x19f449e40098042 0x9641138a230446 0x4fc4b980dd010e 0x27143568501069e) (w 0x17d44ce8d7d1756 0x1bc05582e917fa 0x26cc004897912ea 0x208c524871f1466))) (q (q (w 0x7c431886a1104a 0x160108003000a 0x1ac45de40098126 0xaf4362861d0b56) (w 0x67c1368216801f 0x6d40ec8b4505c6 0x12c4a086970972 0xcb41a78779001e)) (q (w 0x35f453586af0652 0x20ac4ed850700de 0xfc05588231366 0x2924287855d1506) (w 0x2c07e86a1104a 0x1407e803b0b72 0x1a844128a8314de 0x3a008c0030012)))) (q (q (q (w 0xc92007c2450782 0xcb425c8779036a 0x66150855d0652 0x2d3c13b89bf0cf1) (w 0x6424d85f70073 0xa84020875b095a 0x3f42dc800f128a 0x255454186390aba)) (q (w 0x1442c540198042 0x37f4332825d169e 0x29bc4ed88130aba 0x160201dc021130e) (w 0xca410087b3036a 0x1d6c54186390eae 0x209415184370aba 0x97401c403f8d42))) (q (q (w 0x12b401f849b0bee 0x16e400c82a30eb6 0x157407e84b10076 0x29bc41589db1026) (w 0x209454189870c72 0x2c200cc0210d42 0x4ec09a855901f6 0x156201cc50900aa)) (q (w 0x4dc09e80b118aa 0x1f0c11f80390776 0x6d425684b90836 0x104011875b086e) (w 0x16e400789450542 0x276c3ac8a870aba 0x18e441687e31056 0x15435088251506))))))) (q (q (q (q (q (q (w 0x3e01080fd0a12 0x260412e80f11649 0x1d642ae8dfd1bba 0x29bc41588130e3e) (w 0x209454189870c72 0x802011c0210d42 0x2adc3ad84370002 0x15400789550546)) (q (w 0x1d5c543855d0032 0x2a0c4c3863914de 0x8c2dc86a1104a 0xc401084b101fa) (w 0x4400180050016 0x24c4ba40018012 0x44bc8507133a 0x84001800501fa))) (q (q (w 0x6dc169801c8003 0xd1c1108e5700d2 0x14c0168d7b07ee 0x145406283d48007) (w 0x1912002c3550546 0x17413b40098c02 0x8bc41c80bf037a 0x1400486ad013e)) (q (w 0x45c22f835502b2 0x13ba002c021023a 0xf545538799026a 0x245fe85151066) (w 0x2e1aa82a30c02 0x1e6442181350199 0x20e441987110e9e 0x2c356809f045e)))) (q (q (q (w 0xfbc39b8779000a 0x34545d683e300ea 0xd543f988450d8e 0x56422f82a30156) (w 0x842ae8117023a 0x10541198024800b 0x33a2001c003005a 0x3b416682cb11d6)) (q (w 0x2e3ac8a871506 0x1d6c1f6868d0971 0x1574541800b086e 0x12f41f7400b8f66) (w 0x1b1c68a86cd040a 0x2c3ef87f3108a 0x1d2419485310aba 0x2ff43578009065e))) (q (q (w 0xc6c22c866f02b2 0x4742ff86010a0e 0x134306400b8042 0x1f1c1f78bf502ca) (w 0x180428380590012 0x28cc36687510bfe 0x314021400f8a62 0x4445fa872f029a)) (q (w 0x4741ae8507030a 0x62426f40118042 0x47428382c70ab2 0xedc3e980210a62) (w 0x345400780118022 0x2d2451987e30d8e 0x20e4419883d107e 0x4740ac85ff0016))))) (q (q (q (q (w 0xc6c2dc855d0cde 0x112005c02108b2 0xc1425c83ef17ea 0x8408e81590652) (w 0x12b40b28028801f 0x112c1f3843d0162 0x2f7c419875102b2 0x3a00cc021023a)) (q (w 0x15f40da80190022 0x1b3402e806d0afe 0x20cc41f863b0c7a 0x11f43ef88451072) (w 0x14c40058d8517be 0x16e4002831b0006 0x19bc08b811d0962 0xe01084590aba))) (q (q (w 0x34545d681b50d65 0x211411786c7161e 0xd5410888050fe6 0x162ae82a30156) (w 0x17ec4228a8d1971 0x1f543ff400b97b2 0x108c18389f704d2 0x14d429b82f107de)) (q (w 0xc143bc800b0a5a 0x2bd45fe8501065a 0x11f41be855d16c2 0x345414186c88017) (w 0x2a3c2bf89f7183a 0x1745a487fd1466 0x2c41c883b1066 0x54c00b837d000a)))) (q (q (q (w 0x161c2ae800300be 0x116408b811d02b2 0x844aa40038042 0x2e010898e800b) (w 0x2512007c0210239 0x8409840118042 0x760108e3c8033 0x16da011c02102ed)) (q (w 0x840f840258042 0xe60108202805b 0x3201dc021020d 0x8410f400d8042) (w 0x860108300807f 0xc40018d1b0225 0x140401340418002 0x4007803115ea))) (q (q (w 0xc3c31b8028808b 0x16c298847d095a 0xa840b58817079a 0x57c0da82fd029a) (w 0x28cc5698cfd117e 0x20e4419805d169a 0x408b800f008a 0x10402f81530396)) (q (w 0x116401880030226 0x8142ac40038002 0x192020c073030e 0x17d40a68bad0716) (w 0xbf422c800f05aa 0x1e44422815f00ba 0x1ccc055887b1072 0x372022c00f0296)))))) (q (q (q (q (q (w 0x12e3558bdf0a02 0x2c7402e835f117d 0xdf42fa8847108a 0x9c40a981cb005e) (w 0x8c007814b08b2 0x7bc0db8e58805f 0x15b45ef804b044e 0x203406b83c48097)) (q (w 0xaf417f8a05068a 0x187401e404d872e 0x1340a68bf5050a 0x20cc5a688131466) (w 0x56402588391076 0xd3c022845f0032 0x6ec117835d06b6 0x11640a585f502be))) (q (q (w 0x2fd4142404b801e 0x2a0c026880f029a 0x72c08f85bb163a 0xd6c1ae804b02a6) (w 0x57c0dd822f069e 0x564022845f005e 0x640118459022e 0x3c001814b0bea)) (q (w 0x6604980038002 0xbf40a682a10171 0x1f4593402f801e 0x53401483290a5a) (w 0x12b425584b90dc6 0x184584861d05fa 0x674017835d0596 0x1f8c5a681590252)))) (q (q (q (w 0xf940da806d107a 0x2cd45a4847102be 0x157412e8a611a2e 0x20e402e883b1026) (w 0x3c28385f51afa 0xf40a6402981fa 0x35f441c8b4d02fa 0x1954007814b01fa)) (q (w 0x640a580290226 0x401881170006 0x3c00f803a801f 0x3f401880290226) (w 0x45c00c814b0006 0x9cc27a40018002 0x8e45d685c28007 0xd04355400f9492))) (q (q (w 0xd9450340198a16 0xa61648000803f 0x2017c2f70001 0x137400340318612) (w 0x28cc4d986cb175a 0x7435088251046 0x16002800b0022 0x1e000830b11f9)) (q (w 0x2e5248b69001d 0xaa45cd85350ce9 0x7ec0378239175a 0x29245b4800b127a) (w 0x26cc519882b13b6 0x20945418a6f1046 0x11fc2e4400b8d42 0x207c5a889d3060a))))) (q (q (q (q (w 0x1574154806f0472 0x25ec4a389211166 0x276c52480070016 0x29bc41189b31056) (w 0xc435088251506 0xfba002c02f000a 0x34c00040078012 0x218c1ab89408013)) (q (w 0x3e18580008017 0x82008c02902b5 0x131c0e383f500c6 0x22bc06980bb0612) (w 0x407e803505b6 0x141c5168577069e 0x2094524801101fa 0x3c04180050d42))) (q (q (w 0x38ba002c00f007e 0x119441c83e50036 0xd42ad80c7098e 0x346c1958027009e) (w 0x1436b8001050e 0x20a00dc0010166 0x105c024401d9912 0x19da013ca1301e6)) (q (w 0x4002856d0496 0x2a01dc00f0106 0x208c016865f075e 0x6c35088251492) (w 0x1a72005c03b005e 0x6e00082b51b2e 0x401a861b00f1 0x2c00280c70036)))) (q (q (q (w 0x95a005c00f0106 0x195457d81e30802 0x6e00085ad0ada 0x3d406989d10121) (w 0x20945248001006a 0x2c0be830b0d42 0xc2c0418001000a 0x32c14640058002)) (q (w 0x8b411581b70b4e 0x15b408188af04ae 0xfa005c0010c86 0x1600080050616) (w 0x92016c0350001 0x3c041402589ba 0xd8c15b802a806b 0xd8c000402b8002))) (q (q (w 0xf615b80008077 0x151a022c0d90001 0xa42f940498052 0x13666880008097) (w 0x2027ca470001 0x86c000405185b2 0x156246800080a7 0x202dc10b0001)) (q (w 0x7cc000406194ea 0x196244800080c7 0x2034c6870001 0xc34000406d816a) (w 0x1c616d800080df 0x15a039c0db0001 0x2bc00040298052 0x15e2ba80c28003)))))))) (q (q (q (q (q (w 0x130203bc03d0d39 0x1a84280882501aa 0x89c02d40798fd2 0x14c293405b8732) (w 0x1140048c170452 0x15203dc005098a 0x19c22e846511e6 0x122010c0050042)) (q (w 0x178c01085ff0266 0x1ec28087e90f2a 0x20945418a6f0636 0x1401580310d42) (w 0x14c1cd80d08043 0x8401a40498076 0x8400780248043 0x1c404b80568043))) (q (q (w 0x9601e803b00ee 0x8442880c700f1 0x14e0498021806a 0x2f5c00f81c700e1) (w 0x1401e803b073a 0x1a742ad8078803f 0x8202ac005007a 0x7e01a8031003e)) (q (w 0x1fa4285805502ad 0x3402980fd018e 0xc400f80050042 0x1940228002803f) (w 0x9cc0378181082a 0xf44e8801e8007 0x31c02a4005800a 0x160078083000a)))) (q (q (q (w 0x1400fc00f007d 0x6cc25c8816800b 0xd600281588043 0x2d8411c8bad0ce9) (w 0x2a0c5248847103e 0x2c043c88b4d0c76 0x5d40eb838913a6 0x57c01fc01f006a)) (q (w 0x117c22c81130062 0x1401781ed029a 0xe428a802880a7 0x54c02f80170aee) (w 0x2d843ff81130aba 0x1401a801f1072 0x54c6378b49108e 0x534018815f004a))) (q (q (w 0x14c22c8113005e 0x4c1a24025800a 0x329441d83830ffa 0x54c02f80170aee) (w 0x1400f803d0226 0x15da009c03b0056 0x4c4228a490056 0x14c01281190a22)) (q (w 0x4e002801f08b2 0x11640a9801710c9 0x2da00bc005003e 0xdc240883d0312) (w 0x18045d686cd058e 0x9600f80350bfe 0x1f8c11c8041000d 0x94422884b1492))))) (q (q (w 0x7c01a86010bfe 0xc5c01083e2800f 0x1d445d686cd1412 0x20e4419884500ba) (w 0x141c2ae8bdf1b0a 0xd431e863b0a62 0x18ec31e8007003e 0x7c22f85310a0e)) (w 0x21800a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,579414578224627323079304085655),(1,72846562344939213366665403),(2,121),(3,2576143351179259055781431354966041),(4,14765695138),(5,132506923622490),(6,140203437547703),(7,153),(8,2089143),(9,139654151848026),(10,13825851550),(11,1144042963648364636),(12,37782916783065481429532698),(13,140203505017001),(14,15503884471),(15,124),(16,460552082141504855439304892441),(17,139654084739192),(19,9372004462364772982875),(22,14295679155),(23,183),(24,169),(25,1787965339641208836),(26,5),(29,1548475),(30,1532083),(31,4685936897923129688105),(33,12281905176),(34,14295474325),(35,132506655031416),(36,129205636915359),(37,2804179850669911670788),(38,1589427),(39,17114292378),(40,1058470721297539236),(44,1842014031989407748),(45,15772115119),(46,3449189),(48,1892515),(49,15772475579),(50,102815881248916),(52,129206912041109),(53,1148547113099706555),(54,8670992145571980476603),(57,1080990918457721000),(58,222656339492894),(59,1851579),(65,1736856),(73,2089201),(75,11476992165),(86,127242468005662085500534803),(122,127005808156824),(124,1080992561818959981),(126,2089050),(127,1612349146650714147),(134,4612194985665668808784),(137,15436021862),(138,10201530392),(140,14228062292),(143,1080992561953177711),(164,4612194985665333264454),(165,16107110512),(166,12214796342),(169,15704457322),(175,11275272232),(186,69825901027375),(202,37783101291038615171162116),(229,15704457315),(234,1612358492499599401),(244,571996610686721521227194974366),(246,102266796179507),(255,1153061708111863928),(284,208915598368797),(293,1058472920320860250),(312,139653749203113),(328,104576769284041344838918215),(348,1747438439814627332),(355,115457101750639501997621278),(377,229263878889564),(394,4612172461069321281586),(400,948299853193923863182257569851),(404,1783467236833591300),(406,1823999633479925764),(439,9408897950511454011578),(445,1873567268135690290),(455,124828527693253172456546389),(495,17114652846),(530,1823994135250616324),(532,4686036005155095937084),(542,4612172458870298001482),(556,17046683768),(559,12483231802),(574,572025879535648859),(604,1787979085415464964),(605,562164749229097570219685738814962668101636),(671,14130701413051953242153),(678,572019282264277054),(682,37783101322572608655572996),(699,208922913775708),(729,213861655527428),(764,1472723262739357762),(874,1148547113099706558),(875,16175128759),(907,140203706343593),(933,12765570287955625025562),(940,3416411),(1005,4686036005156035461182),(1022,3481963),(1033,3481969),(1107,15772180658),(1115,1720444882952609847),(1256,15772475570),(1262,179225630400581),(1277,1630365194897940522),(1287,1630365194897940554),(1289,1892502),(1305,3383679),(1316,3416445),(1348,1004406083547447455),(1359,4685914399168258334775),(1364,14094370921041806483550),(1414,208915598770261),(1418,1396149973305188374),(1444,3449191),(1446,3449143),(1456,25502392397),(1460,208915598368813),(1471,38387564232380472663433271),(1509,1622111),(1515,1058450378654703779),(1530,210015244181535),(1537,132507057873052),(1592,14093884491596361588791),(1606,1711436583985127484),(1659,563012082405703748),(1662,195721459228708),(1667,13577366650333441122352),(1730,229256563884123),(1799,1711499815500619836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475392 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x162425c8291000d 0x1d6419481d501fe 0x211c42283591692 0x1b2421486010bfe) (w 0x141c2ae802108fa 0x7c01a845f0a62 0x11640898043000a 0xfa003c00502be)) (q (w 0x57c003814d03da 0x4c089866f0062 0x1e002845f08b2 0x25c00a806d0bb9) (w 0xc2b980510092 0xe018803b00b6 0x1144228aa900c9 0x178c60186091b0a))) (q (q (w 0x1b2200ac01f0a62 0x5400140218a7e 0xc40af80210c3a 0x14c42ae802f029a) (w 0x2fd41634003800a 0x1d640a68175108a 0x20c2ac874b05fe 0x1804025813d026e)) (q (w 0x1f745868b61191a 0xc08c838f1066 0x1c18d803d0076 0x19bc2838531002e) (w 0x1400984590226 0xe049801f006a 0x241bd850105e5 0x1400f814d01ea)))) (q (q (q (w 0xe240f680030016 0x14007814d08be 0x12e42d98a9e800f 0x73c07082b90652) (w 0x2c545b08b690472 0x21145a68a4905c6 0xe2429888b7108e 0x7b4003801f006a)) (q (w 0x3c08a802f029a 0xc40af845f08b2 0x1b5c0014007800a 0x284c2b780008013) (w 0x6031807700c2 0x3c00380090076 0xc02380930006 0x140a54003800a))) (q (q (w 0x1401140078006 0x229c03440098006 0x4641f2802d098e 0x3f4283819519ee) (w 0x1c002855d029a 0xbc0048035003e 0x17e2005c0050226 0x126424d89dd0792)) (q (w 0x654086814919ee 0xd400f80070a0e 0x2407e802f029a 0x54c30f856501f2) (w 0x1c00281130016 0x7a004c003003e 0x22005c0070bea 0x4e004801b04e2))))) (q (q (q (q (w 0x24125804d13a1 0x5e0138008802b 0x15b400dc02d0d39 0x5600a80170012) (w 0xbc0a68bcb116d 0x101c58688331466 0x2400281190bea 0x117c22c8007003e)) (q (w 0x240318005002a 0x15b4008801a802b 0x1b5200bc009002a 0x108c21e852d077a) (w 0x464252840706de 0x17d407e81ff002e 0x7c0048005002a 0x2f5c0f44017800e))) (q (q (w 0x16c1ce806b1512 0x54009856d0076 0x440048017007a 0x140a94011802a) (w 0x11bc5bf40138022 0xd6402c87c7085e 0xf4c2268e0f16d2 0xc843ed854d1492)) (q (w 0x47c6388389108a 0x72c017814d08b2 0x1c00280130006 0x4400f80350016) (w 0xbc0078000802b 0x1400a845f0076 0x116408f847d0012 0x14001801f0016)))) (q (q (q (w 0x3e07e80018022 0x24001871700e5 0x141c67b40038002 0x3c0e5800307ca) (w 0x440028007003e 0x7b200ac61d0007 0x5e0028009003a 0x43c371852d0031)) (q (w 0x7c252804f073a 0x5c000800f0016 0x4640e583150c3a 0x44002800b002a) (w 0xa00ac00f003e 0x400483df0cc2 0x3c29985548007 0x4c00f8035000e))) (q (q (w 0x20cc252845f0976 0x142c2bb80150396 0xd400280030232 0x7c007800b0026) (w 0x30405640098022 0xcb421280e50222 0x1de43ba803300ea 0xc6c0068213029a)) (q (w 0x8ec00481930856 0x341c4fd8a0f04b6 0x17440987fd19fa 0x20e441d845107d2) (w 0x142c2bb810d19ee 0x72c0018119094a 0x1401a800f002a 0x1c00980110002)))))) (w 0xb003e 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h92 h96 h100 h105 h107 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u28 := (R u92 Z1375 92)
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475392 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z977 u28 28) u52 52),(R u100 Z1775 100),(R u50 Z2771 50)⟩,⟨⟨(R u71 Z310 71),Z3935,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1156 71),(R u7 Z1978 7),Z2893⟩,⟨⟨Z555,Z4026,Z555,Z555⟩,(R u96 (R u92 Z1408 92) 96),Z2329,Z3320⟩,⟨⟨(R u71 Z732 71),Z4160,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1526,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3559⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3854,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1039,(R (R u100 Z1851 100) u108 108),Z2808⟩,⟨⟨(R u1 Z373 1),Z3957,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1220 57),(R u100 Z2049 100),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z612,Z4047,Z612,Z612⟩,Z1433,Z2365,Z3375⟩,⟨(R u65 Z824 65),(R u96 Z1566 96),(R Z2646 u123 123),Z3601⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1074 6),Z1892,Z2830⟩,⟨⟨Z428,Z3979,Z428,Z428⟩,(R u121 Z1258 121),(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z3208 u125 125)⟩,⟨⟨(R u6 Z650 6),Z4073,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1468,(R u107 Z2421 107),Z3437⟩,⟨Z872,(R u96 (R u92 Z1626 92) 96),(R Z2724 u61 61),Z3663⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3908,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1120 7),(R u70 Z1944 70),Z2850⟩,⟨⟨Z477,Z4005,Z477,Z477⟩,Z1339,Z2276,(R Z3262 u123 123)⟩,⟨⟨(R u7 Z695 7),Z4120,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1505 u32 32),(R u57 (R u50 Z2496 50) 57),Z3500⟩,⟨Z924,(R u65 Z1685 65),(R Z2752 u125 125),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1000,(R u107 Z1783 107),Z2783⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3940,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1184 u32 32),(R u71 Z1997 71),Z2906⟩,⟨⟨(R u92 Z565 92),Z4030,(R u92 Z565 92),(R u92 Z565 92)⟩,(R u96 (R u92 Z1412 92) 96),(R u48 Z2333 48),Z3327⟩,⟨⟨(R u48 Z752 48),Z4164,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1547,(R (R Z2615 u52 52) u59 59),Z3568⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3861,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1048,Z1864,Z2812⟩,⟨⟨(R u1 Z385 1),Z3967,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1229 57),(R u57 Z2074 57),Z3178⟩,⟨⟨Z619,Z4054,Z619,Z619⟩,(R Z1451 u61 61),(R Z2379 u112 112),Z3382⟩,⟨(R u65 Z835 65),Z1571,(R u100 Z2681 100),Z3611⟩⟩,⟨⟨⟨Z188,Z3884,Z188,Z188⟩,(R u70 Z1089 70),(R u6 Z1909 6),Z2836⟩,⟨⟨Z440,Z3983,Z440,Z440⟩,Z1269,(R (R Z2168 u105 105) u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4079,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1478 u125 125),(R u107 Z2427 107),Z3446⟩,⟨(R Z895 u114 114),(R u1 Z1644 1),Z2729,Z3689⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3917,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1127 7),(R u70 Z1951 70),Z2856⟩,⟨⟨(R u107 Z504 107),Z4009,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1347 u28 28) u59 59),(R Z2300 u61 61),(R u96 Z3294 96)⟩,⟨⟨(R u7 Z703 7),Z4135,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1511 96),(R u57 Z2503 57),Z3509⟩,⟨Z937,(R u50 Z1701 50),Z2757,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,(R u100 Z1828 100),Z2794⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3944,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1193,(R u71 Z2003 71),Z2911⟩,⟨⟨Z584,Z4034,Z584,Z584⟩,(R u92 Z1417 92),(R u48 Z2341 48),Z3335⟩,⟨(R u1 Z795 1),Z1553,Z2623,Z3574⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,Z1057,(R Z1875 u5 5),Z2817⟩,⟨⟨(R u65 Z399 65),Z3971,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1235 57),Z2117,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z628 u69 69),Z4060,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1455,(R u48 Z2385 48),Z3388⟩,⟨Z847,Z1576,Z2691,Z3633⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3900,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1100 70),(R u6 Z1918 6),Z2840⟩,⟨⟨Z454,Z3987,Z454,Z454⟩,(R (R Z1292 u28 28) u58 58),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u70 Z670 70),Z4086,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,(R u48 (R u44 Z2440 44) 48),Z3465⟩,⟨Z902,(R u1 Z1655 1),Z2738,Z3710⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3927,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1142 71),(R u7 Z1965 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u107 Z516 107),Z4013,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1362,Z2306,Z3301⟩,⟨⟨(R u71 Z714 71),Z4139,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1516,(R u121 Z2529 121),Z3517⟩,⟨Z947,(R u100 Z1721 100),Z2761,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R (R u100 Z1847 100) u108 108),(R Z2804 u114 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3948,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1204 96),(R u48 Z2019 48),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z601 u5 5),Z4043,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u92 Z1425 92),Z2360,Z3352⟩,⟨(R u1 Z806 1),(R u96 Z1562 96),(R Z2641 u123 123),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1067 6),Z1884,Z2821⟩,⟨⟨(R u65 Z411 65),Z3975,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1251 121),(R u44 Z2128 44),Z3204⟩,⟨⟨(R u6 Z642 6),Z4066,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1460,Z2396,Z3417⟩,⟨(R u50 Z858 50),(R u96 Z1617 96),Z2700,Z3644⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3904,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1110,(R u70 Z1935 70),Z2845⟩,⟨⟨Z466,Z3997,Z466,Z466⟩,(R u92 Z1307 92),(R u48 (R u44 Z2235 44) 48),Z3257⟩,⟨⟨(R u70 Z679 70),Z4114,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1491,(R (R u48 Z2459 48) u64 64),Z3479⟩,⟨Z913,(R u65 Z1673 65),(R Z2747 u125 125),Z3737⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3931,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1150 71),(R u7 Z1973 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z529,Z4017,Z529,Z529⟩,(R u92 Z1404 92),(R (R Z2325 u105 105) u125 125),(R Z3311 u112 112)⟩,⟨⟨(R u71 Z726 71),Z4156,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1520 96),(R u50 Z2548 50),Z3524⟩,⟨(R (R Z973 u28 28) u52 52),Z1746,(R u50 Z2766 50),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,Z980,(R u107 (R u100 Z1777 100) 107),Z2777⟩,⟨⟨(R u71 Z311 71),Z3936,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,(R u71 Z1988 71),Z2896⟩,⟨⟨(R u92 Z556 92),Z4027,(R u92 Z556 92),(R u92 Z556 92)⟩,(R u92 Z1409 92),(R u48 Z2330 48),Z3321⟩,⟨⟨Z739,Z4161,Z739,Z739⟩,Z1534,(R (R u50 Z2566 50) u58 58),Z3563⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3858,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1041,Z1852,Z2809⟩,⟨⟨(R u1 Z377 1),Z3958,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1223 57),(R Z2061 u112 112),(R u92 Z3096 92)⟩,⟨⟨Z613,Z4048,Z613,Z613⟩,Z1439,Z2372,Z3376⟩,⟨(R u65 Z830 65),(R u96 Z1567 96),Z2678,Z3602⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,(R u6 Z1076 6),Z1895,Z2833⟩,⟨⟨Z431,Z3980,Z431,Z431⟩,(R u121 Z1260 121),(R (R Z2165 u105 105) u108 108),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z651 6),Z4074,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1471,Z2422,Z3441⟩,⟨Z876,(R u96 (R u92 Z1632 92) 96),(R Z2725 u61 61),Z3665⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3909,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),(R u70 Z1946 70),Z2853⟩,⟨⟨Z480,Z4006,Z480,Z480⟩,(R (R Z1344 u28 28) u59 59),Z2283,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4121,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1508 96),(R u57 (R u50 Z2497 50) 57),Z3501⟩,⟨Z928,(R Z1687 u105 105),Z2753,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1004,Z1784,Z2787⟩,⟨⟨Z315,Z3941,Z315,Z315⟩,(R Z1187 u32 32),(R u71 Z1999 71),Z2908⟩,⟨⟨(R u92 Z567 92),Z4031,(R u92 Z567 92),(R u92 Z567 92)⟩,(R u96 (R u92 Z1413 92) 96),Z2335,Z3328⟩,⟨⟨(R Z760 u32 32),Z4165,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1549,(R (R Z2616 u52 52) u59 59),Z3569⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3862,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1051 u69 69),Z1866,Z2813⟩,⟨⟨(R u1 Z386 1),Z3968,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1231 57),(R u57 Z2081 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z622,Z4057,Z622,Z622⟩,(R Z1452 u61 61),(R Z2381 u112 112),Z3384⟩,⟨(R u65 Z837 65),Z1572,Z2682,Z3613⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3885,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),(R u6 Z1912 6),Z2837⟩,⟨⟨Z442,Z3984,Z442,Z442⟩,Z1274,(R (R Z2169 u108 108) u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4081,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1479 u125 125),(R Z2432 u112 112),Z3451⟩,⟨(R Z897 u114 114),(R u1 Z1647 1),Z2730,Z3690⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3918,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1129 7),Z1952,Z2857⟩,⟨⟨(R u107 Z507 107),Z4010,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1348 u59 59),(R Z2301 u61 61),Z3295⟩,⟨⟨(R u7 Z704 7),Z4136,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1512,(R u57 Z2505 57),Z3510⟩,⟨Z939,(R u50 Z1710 50),(R u50 Z2758 50),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1025 u5 5),(R u100 Z1837 100),(R Z2800 u114 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3945,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1194 96),(R u71 Z2004 71),(R u57 Z2926 57)⟩,⟨⟨Z590,Z4037,Z590,Z590⟩,(R u96 (R u92 Z1418 92) 96),(R u48 Z2343 48),Z3339⟩,⟨(R u1 Z798 1),(R Z1555 u32 32),Z2624,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1060 6),Z1880,Z2818⟩,⟨⟨(R u65 Z402 65),Z3972,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1237,(R u44 Z2119 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z633,Z4061,Z633,Z633⟩,Z1456,(R u48 Z2386 48),Z3390⟩,⟨(R u50 Z849 50),Z1578,(R u100 Z2692 100),Z3635⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3901,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),(R u6 Z1923 6),Z2841⟩,⟨⟨Z457,Z3988,Z457,Z457⟩,(R (R Z1293 u28 28) u58 58),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3245⟩,⟨⟨(R u70 Z674 70),Z4087,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1487,(R u48 (R u44 Z2442 44) 48),Z3470⟩,⟨Z903,(R u1 Z1658 1),Z2739,Z3725⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3928,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1144 71),(R u7 Z1967 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u107 Z519 107),Z4014,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1365,Z2311,(R u96 Z3303 96)⟩,⟨⟨(R u71 Z717 71),Z4153,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1517,(R u121 Z2531 121),Z3519⟩,⟨Z949,Z1724,Z2762,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,(R u100 Z1848 100),(R Z2805 u114 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3949,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1207 96),(R u48 Z2025 48),(R u121 Z2943 121)⟩,⟨⟨(R Z602 u5 5),Z4044,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1428,Z2361,Z3353⟩,⟨(R u1 Z809 1),(R u96 Z1563 96),(R Z2642 u123 123),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3877,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1069 6),Z1886,Z2823⟩,⟨⟨(R Z417 u105 105),Z3976,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u121 Z1252 121),(R u44 Z2132 44),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u6 Z644 6),Z4068,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1462,Z2398,Z3424⟩,⟨(R u50 Z860 50),(R u96 (R u92 Z1618 92) 96),Z2713,Z3645⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3905,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1113 7),(R u70 Z1938 70),Z2846⟩,⟨⟨Z468,Z3998,Z468,Z468⟩,(R Z1320 u122 122),(R u48 (R u44 Z2236 44) 48),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z686,Z4117,Z686,Z686⟩,Z1499,Z2488,Z3486⟩,⟨Z916,(R u65 Z1676 65),(R Z2748 u125 125),Z3756⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3932,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1152 71),(R u7 Z1974 7),Z2886⟩,⟨⟨(R u44 Z540 44),Z4018,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u92 Z1405 92),(R Z2326 u125 125),Z3317⟩,⟨⟨(R u71 Z727 71),Z4157,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1522 96),(R u50 Z2551 50),Z3545⟩,⟨(R Z974 u52 52),Z1758,Z2767,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3818,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u92 Z986 92),(R u100 Z1778 100),Z2781⟩,⟨⟨(R u71 Z312 71),Z3937,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1170,(R u71 Z1993 71),Z2898⟩,⟨⟨(R u92 Z559 92),Z4028,(R u92 Z559 92),(R u92 Z559 92)⟩,(R u92 Z1410 92),(R u48 Z2331 48),Z3323⟩,⟨⟨(R u48 Z743 48),Z4162,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1545,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3564⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3859,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1043,Z1858,Z2810⟩,⟨⟨(R u1 Z379 1),Z3961,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1225 57),(R u57 Z2070 57),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z616,Z4049,Z616,Z616⟩,Z1440,Z2374,Z3378⟩,⟨(R u65 Z832 65),(R u96 Z1569 96),(R u100 Z2679 100),Z3608⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3882,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u6 Z1077 6),(R Z1900 u69 69),Z2834⟩,⟨⟨Z433,Z3981,Z433,Z433⟩,(R u121 Z1261 121),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3211⟩,⟨⟨(R u6 Z653 6),Z4075,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1476 u125 125),Z2424,Z3443⟩,⟨Z892,(R u96 Z1637 96),(R Z2726 u61 61),Z3668⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3910,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),(R u70 Z1949 70),Z2854⟩,⟨⟨Z486,Z4007,Z486,Z486⟩,(R (R Z1345 u28 28) u59 59),(R Z2297 u61 61),Z3291⟩,⟨⟨(R u7 Z700 7),Z4122,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1509 96),(R u57 Z2499 57),Z3505⟩,⟨Z931,Z1693,(R u50 Z2754 50),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1013,(R u107 Z1786 107),Z2788⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3942,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1189 u32 32),(R u71 Z2000 71),Z2909⟩,⟨⟨(R Z575 u108 108),Z4032,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u96 (R u92 Z1414 92) 96),Z2337,Z3331⟩,⟨⟨(R Z787 u112 112),Z4166,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1550,(R (R Z2618 u52 52) u59 59),Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3863,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1053 u69 69),Z1869,Z2814⟩,⟨⟨Z391,Z3969,Z391,Z391⟩,(R u57 Z1232 57),(R u57 Z2083 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z625,Z4058,Z625,Z625⟩,(R Z1453 u61 61),Z2382,Z3385⟩,⟨Z840,Z1573,(R u100 Z2683 100),Z3620⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3886,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),(R u6 Z1914 6),Z2838⟩,⟨⟨Z443,Z3985,Z443,Z443⟩,Z1275,(R u107 Z2214 107),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4084,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1480 u125 125),(R u48 (R u44 Z2436 44) 48),Z3456⟩,⟨Z898,(R u1 Z1649 1),Z2733,Z3701⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3921,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1130 7),Z1958,Z2858⟩,⟨⟨(R u107 Z510 107),Z4011,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u92 Z1351 92),(R Z2302 u61 61),(R u96 Z3297 96)⟩,⟨⟨(R u7 Z706 7),Z4137,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1513,(R u121 Z2525 121),Z3512⟩,⟨Z942,(R Z1715 u36 36),(R u50 Z2759 50),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1027 u5 5),(R u100 Z1841 100),(R Z2801 u114 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3946,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u96 Z1198 96),Z2005,(R u57 Z2927 57)⟩,⟨⟨Z596,Z4039,Z596,Z596⟩,(R u96 (R u92 Z1419 92) 96),(R u48 Z2345 48),Z3341⟩,⟨(R u1 Z800 1),(R Z1558 u32 32),Z2633,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1063 6),Z1881,Z2819⟩,⟨⟨(R u65 Z405 65),Z3973,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1246 121),(R u44 Z2121 44),Z3198⟩,⟨⟨(R u6 Z638 6),Z4062,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1457,(R u48 Z2390 48),Z3405⟩,⟨(R u50 Z854 50),Z1579,(R u100 Z2693 100),Z3641⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3902,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1103 70),(R u6 Z1924 6),Z2843⟩,⟨⟨Z460,Z3993,Z460,Z460⟩,(R Z1294 u58 58),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3246⟩,⟨⟨(R u70 Z676 70),Z4088,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1488,(R u48 Z2444 48),Z3472⟩,⟨Z905,(R u1 Z1659 1),Z2742,Z3733⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3929,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1146 71),(R u7 Z1968 7),(R Z2883 u64 64)⟩,⟨⟨Z521,Z4015,Z521,Z521⟩,(R Z1374 u123 123),Z2317,(R u96 Z3305 96)⟩,⟨⟨(R u71 Z721 71),Z4154,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1518 96),(R u121 Z2532 121),Z3521⟩,⟨Z951,(R u100 Z1730 100),(R u50 Z2764 50),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1035,(R (R u100 Z1849 100) u108 108),Z2806⟩,⟨⟨Z368,Z3950,Z368,Z368⟩,Z1212,(R Z2034 u36 36),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z609,Z4045,Z609,Z609⟩,Z1430,Z2362,Z3372⟩,⟨(R u1 Z811 1),(R u96 Z1564 96),(R Z2644 u123 123),Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3878,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1071 6),Z1889,Z2824⟩,⟨⟨Z421,Z3977,Z421,Z421⟩,(R u121 Z1255 121),(R Z2142 u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4071,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1465,(R u107 Z2419 107),Z3425⟩,⟨(R u50 Z863 50),(R u96 (R u92 Z1620 92) 96),(R Z2721 u61 61),Z3651⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3906,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1116 7),(R u70 Z1940 70),Z2847⟩,⟨⟨Z469,Z4003,Z469,Z469⟩,Z1322,(R u48 (R u44 Z2242 44) 48),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4118,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1500,(R u57 (R u50 Z2490 50) 57),Z3489⟩,⟨Z919,(R u65 Z1679 65),(R Z2750 u125 125),Z3758⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3933,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1153 71),(R u7 Z1976 7),Z2890⟩,⟨⟨(R u44 Z542 44),Z4021,(R u44 Z542 44),(R u44 Z542 44)⟩,(R u96 (R u92 Z1406 92) 96),(R (R Z2327 u105 105) u125 125),Z3318⟩,⟨⟨(R u71 Z729 71),Z4158,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1523 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3546⟩,⟨(R (R Z975 u28 28) u52 52),(R (R Z1768 u36 36) u43 43),Z2768,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u92 Z995 92),(R u107 (R u100 Z1780 100) 107),Z2782⟩,⟨⟨(R u71 Z313 71),Z3938,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1176,(R u71 Z1994 71),Z2903⟩,⟨⟨(R u92 Z561 92),Z4029,(R u92 Z561 92),(R u92 Z561 92)⟩,(R u92 Z1411 92),(R u48 Z2332 48),Z3325⟩,⟨⟨(R u48 Z746 48),Z4163,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1546,Z2594,Z3566⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3860,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1045,Z1860,Z2811⟩,⟨⟨(R u1 Z383 1),Z3962,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1226 57),(R u57 Z2072 57),Z3158⟩,⟨⟨Z618,Z4052,Z618,Z618⟩,(R Z1450 u61 61),(R Z2377 u112 112),Z3380⟩,⟨(R u65 Z834 65),(R u96 Z1570 96),Z2680,Z3610⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3883,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1086 70),(R Z1901 u69 69),Z2835⟩,⟨⟨Z437,Z3982,Z437,Z437⟩,Z1263,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3231⟩,⟨⟨Z656,Z4076,Z656,Z656⟩,(R Z1477 u125 125),(R u107 Z2425 107),Z3445⟩,⟨(R Z894 u114 114),Z1640,Z2727,Z3670⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3911,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),(R u70 Z1950 70),Z2855⟩,⟨⟨(R Z496 u43 43),Z4008,(R Z496 u43 43),(R Z496 u43 43)⟩,(R (R Z1346 u28 28) u59 59),(R Z2299 u61 61),Z3292⟩,⟨⟨(R u7 Z701 7),Z4134,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1510 96),(R u57 Z2502 57),Z3508⟩,⟨Z935,(R u50 Z1699 50),Z2755,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,(R u107 Z1789 107),Z2793⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3943,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1191 96),(R u71 Z2002 71),Z2910⟩,⟨⟨Z580,Z4033,Z580,Z580⟩,(R u92 Z1416 92),Z2339,Z3333⟩,⟨⟨Z792,Z4167,Z792,Z792⟩,Z1552,(R (R Z2619 u52 52) u59 59),Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3866,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1056 u69 69),(R Z1874 u5 5),Z2815⟩,⟨⟨(R u65 Z396 65),Z3970,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1234 57),(R Z2086 u43 43),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4059,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1454 u61 61),(R u48 Z2384 48),Z3386⟩,⟨Z845,Z1575,(R u100 Z2690 100),Z3632⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3897,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1099 70),(R u6 Z1915 6),Z2839⟩,⟨⟨Z451,Z3986,Z451,Z451⟩,(R (R Z1291 u28 28) u58 58),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4085,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,(R u48 Z2437 48),Z3458⟩,⟨Z900,(R u1 Z1653 1),Z2736,Z3703⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3922,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1139 71),(R u7 Z1962 7),Z2859⟩,⟨⟨(R u107 Z513 107),Z4012,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1360,Z2304,(R u96 Z3299 96)⟩,⟨⟨Z709,Z4138,Z709,Z709⟩,Z1514,(R u121 Z2528 121),Z3515⟩,⟨Z945,(R u100 Z1720 100),(R u50 Z2760 50),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1028 u5 5),(R (R u100 Z1846 100) u108 108),(R Z2802 u114 114)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3947,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1200 96),Z2011,(R u57 Z2928 57)⟩,⟨⟨Z599,Z4042,Z599,Z599⟩,(R u96 (R u92 Z1420 92) 96),Z2348,Z3351⟩,⟨(R u1 Z804 1),(R u96 Z1561 96),Z2639,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1065 6),Z1883,Z2820⟩,⟨⟨(R u65 Z408 65),Z3974,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1249 121),Z2126,Z3200⟩,⟨⟨(R u6 Z641 6),Z4063,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1459,(R u48 Z2392 48),Z3415⟩,⟨Z856,(R u96 (R u92 Z1614 92) 96),(R Z2695 u114 114),Z3642⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3903,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1105,(R u6 Z1925 6),Z2844⟩,⟨⟨Z463,Z3994,Z463,Z463⟩,Z1303,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3247⟩,⟨⟨(R u70 Z677 70),Z4089,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1490,(R u48 (R u44 Z2448 44) 48),Z3477⟩,⟨Z907,(R u65 Z1670 65),Z2745,Z3735⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3930,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1148 71),(R u7 Z1971 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z527,Z4016,Z527,Z527⟩,(R u96 (R u92 Z1402 92) 96),(R (R Z2323 u105 105) u125 125),(R u96 Z3308 96)⟩,⟨⟨(R u71 Z723 71),Z4155,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1519 96),(R Z2537 u114 114),Z3522⟩,⟨Z952,(R Z1744 u114 114),(R u50 Z2765 50),Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3841,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1037,(R (R u100 Z1850 100) u108 108),Z2807⟩,⟨⟨(R u1 Z370 1),Z3951,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1216,(R u100 Z2043 100),Z3052⟩,⟨⟨Z610,Z4046,Z610,Z610⟩,Z1431,Z2363,Z3373⟩,⟨Z814,(R u96 Z1565 96),(R Z2645 u123 123),Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1073 6),Z1890,Z2829⟩,⟨⟨Z424,Z3978,Z424,Z424⟩,(R u121 Z1257 121),Z2161,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u6 Z648 6),Z4072,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1466,(R u107 Z2420 107),Z3427⟩,⟨Z866,(R u96 Z1622 96),(R Z2722 u61 61),Z3661⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3907,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1118 7),(R u70 Z1941 70),Z2849⟩,⟨⟨Z474,Z4004,Z474,Z474⟩,Z1333,(R u44 (R (R Z2247 u36 36) u43 43) 44),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4119,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1502 u32 32),(R u57 (R u50 Z2493 50) 57),Z3491⟩,⟨Z921,(R u65 Z1682 65),(R Z2751 u125 125),Z3759⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3934,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1155 71),(R u7 Z1977 7),Z2892⟩,⟨⟨(R Z548 u28 28),Z4023,(R Z548 u28 28),(R Z548 u28 28)⟩,(R u96 (R u92 Z1407 92) 96),(R (R Z2328 u105 105) u125 125),Z3319⟩,⟨⟨(R u71 Z730 71),Z4159,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1525,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3550⟩,⟨(R (R Z976 u28 28) u52 52),(R u107 (R u100 Z1774 100) 107),(R u50 Z2770 50),Z3805⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
