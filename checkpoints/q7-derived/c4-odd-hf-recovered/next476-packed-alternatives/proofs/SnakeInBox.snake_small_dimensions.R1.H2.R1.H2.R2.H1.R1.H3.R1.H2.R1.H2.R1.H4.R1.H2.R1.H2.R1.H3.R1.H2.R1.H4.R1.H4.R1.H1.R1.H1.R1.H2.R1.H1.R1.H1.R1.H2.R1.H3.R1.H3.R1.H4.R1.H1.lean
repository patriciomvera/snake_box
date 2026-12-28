import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s2454559 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 11274977320) (lf 548869) (lf 548869)) (lf 15906218155) (lf 0x6f835c18e097) (lf 3383707)) (node (lf 1187857) (lf 0x5c82dc152099) (lf 0xb001780a0020) (lf 3506497)) (node (lf 0x6d8274136093) (lf 0x14001f00f0070030) (lf 0x7e83c41da0eb) (lf 3424627)) (node (lf 56628003266595) (lf 0xea06703301960c2) (lf 0x2000f107703b01d00b0) (lf 11274616839))) (node (node (node (lf 73733) (lf 16644489336) (lf 73733) (lf 73733)) (lf 11879702699) (lf 14899962058) (lf 3424531)) (node (lf 10403111059) (lf 0x27403e01e00ec05401a) (lf 0xb3019c08c026) (lf 3293515)) (node (lf 10805813397) (lf 1613893) (lf 69826572574823) (lf 3441021)) (node (lf 26940786663461) (lf 1695823) (lf 0x7c83a41b20b9) (lf 16107044871))) (node (node (node (lf 1630343) (lf 16107044948) (lf 1630343) (lf 1630343)) (lf 0x4c00e003101700b0050010) (lf 1024077) (lf 3178789)) (node (lf 0x22c05600f005c024006) (lf 12685107357) (lf 16175145129) (lf 3211615)) (node (lf 14966579351) (lf 15503909063) (lf 0x7f83c41de0e7) (lf 10200743941)) (node (lf 0x1d00b805802a414c0a4) (lf 14966972615) (lf 0xbf01fc0bc03e) (lf 688145))) (node (node (node (lf 0xcc0560270120084) (lf 0x7f03680fc05a) (lf 0xcc0560270120084) (lf 0xcc0560270120084)) (lf 0x5f82e416e0a7) (lf 69825364451359) (lf 3457325)) (node (lf 0x230038010006402c008) (lf 0x5f82ec16e0af) (lf 0xee07603ac1940aa) (lf 3391851)) (node (lf 11476967587) (lf 0xe806c034018c088) (lf 1974385) (lf 15704342533)) (node (lf 0x7582ec1560a3) (lf 6107619411) (lf 0x8083f81f80f0) (lf 17046683665)))) (node (node (node (node (lf 0x204042011004800c004) (lf 0x7502a00d4028) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 15906218149) (lf 0xde06c035c18c096) (lf 3178765)) (node (lf 663569) (lf 16711622825) (lf 1925315) (lf 3178821)) (node (lf 0x6d82ec13e09b) (lf 0x14001e00e0060020) (lf 0x7e83b41d60ad) (lf 3375481)) (node (lf 0x5b82a414e0a3) (lf 7315497035) (lf 0x2000f107603a01a00b0) (lf 12482723847))) (node (node (node (lf 1122437) (lf 0x6b02e80ac03a) (lf 1122437) (lf 1122437)) (lf 12819226795) (lf 0x6f036c19409a) (lf 3162391)) (node (lf 46731190542357) (lf 0x5f02f01760aa) (lf 16040911047) (lf 3342673)) (node (lf 2214846487) (lf 13758931139) (lf 69826572574767) (lf 3383707)) (node (lf 26940786647049) (lf 7449747535) (lf 0x7c83a01b00b8) (lf 16912449543))) (node (node (node (lf 0x150098048022410c084) (lf 0x6d03580b4056) (lf 0x150098048022410c084) (lf 0x150098048022410c084)) (lf 0xf005882b8150090) (lf 1826911) (lf 3326245)) (node (lf 0x6b827c132097) (lf 16980091053) (lf 61030211084363) (lf 3440993)) (node (lf 270365) (lf 15637995717) (lf 0x7f83c41de0af) (lf 1490949)) (node (lf 0x1d00b805802a4148088) (lf 1712209) (lf 0x8083fc1de0bf) (lf 14630469649))) (node (node (node (lf 647215) (lf 0x7e03980f8066) (lf 647215) (lf 647215)) (lf 0x5f02e016e096) (lf 0x6f836c1ae0cf) (lf 3227955)) (node (lf 0x5c826412e089) (lf 0x7f82fc17609f) (lf 62129722712109) (lf 3342701)) (node (lf 1400995) (lf 58829979639883) (lf 0x17003881b80d8050) (lf 16643981317)) (node (lf 1417261) (lf 6107586579) (lf 3187075) (lf 0x5d0260074018)))) (node (node (node (node (lf 1204359) (lf 0x7f02a00fc028) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 0x7c83641ae099) (lf 3293453)) (node (lf 1712273) (lf 1531963) (lf 23891640388) (lf 3162439)) (node (lf 0xda05d027813809b) (lf 5033746499) (lf 0xfc07803b41d40ac) (lf 3473785)) (node (lf 0x5b82bc14e0a3) (lf 893005) (lf 3080313) (lf 14362001415))) (node (node (node (lf 1105927) (lf 0x7802e80e003a) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 745501) (lf 3375385)) (node (lf 10537312403) (lf 1548349) (lf 0x7c83c41d20e7) (lf 3473749)) (node (lf 4228112407) (lf 56630151012419) (lf 69826438324303) (lf 3506559)) (node (lf 0x25003801800a404c008) (lf 6375989319) (lf 17181941996) (lf 10200743953))) (node (node (node (lf 630829) (lf 0x7c03580f0056) (lf 630829) (lf 630829)) (lf 0x13201d00cc044012) (lf 6376087583) (lf 3309863)) (node (lf 0x6b82dc12e093) (lf 4228341807) (lf 0x16a03601ac09402a) (lf 3391845)) (node (lf 1335331) (lf 14564253833) (lf 0x7f83bc1ce0cf) (lf 688133)) (node (lf 58827831894059) (lf 14027448525) (lf 0x8003fc1dc0be) (lf 15704342545))) (node (node (node (lf 1695889) (lf 0x7e03a80f806a) (lf 1695889) (lf 1695889)) (lf 1515577) (lf 0x7f837c1b609f) (lf 3277117)) (node (lf 0x1b00a004c8258128088) (lf 0xfe05f82e816c0ae) (lf 68726792478797) (lf 3375473)) (node (lf 3020234789) (lf 0x29406a02d013809804b) (lf 0x17003881b00a0030) (lf 17046683653)) (node (lf 3288703013) (lf 1761367) (lf 3260675) (lf 0x7302600cc018)))) (node (node (node (node (lf 1597587) (lf 14631223386) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 6376087627) (lf 3244303)) (node (lf 3422740499) (lf 33539064487963) (lf 0xb201b0088024) (lf 3342663)) (node (lf 237589) (lf 1614019) (lf 62129856929895) (lf 3219847)) (node (lf 0x1cc0ae054029c144086) (lf 14027432133) (lf 25233924152) (lf 15435874311))) (node (node (node (lf 581639) (lf 14362001492) (lf 581639) (lf 581639)) (lf 7583703087) (lf 8389353549) (lf 3490073)) (node (lf 47830433718291) (lf 8389107757) (lf 0x7c83a41ce0a9) (lf 3473751)) (node (lf 10671579287) (lf 0x28c066027011c084006) (lf 0x5b80e006f035019809c02e) (lf 1106053)) (node (lf 0x5c82a414e089) (lf 14966989007) (lf 2089087) (lf 1490961))) (node (node (node (lf 1679505) (lf 0x7503680d405a) (lf 1679505) (lf 1679505)) (lf 12617973908) (lf 8523604047) (lf 3162411)) (node (lf 1253401) (lf 8523341855) (lf 15906726059) (lf 3408231)) (node (lf 2886000675) (lf 0xe806c034018c0c4) (lf 0x1e00ef075039819c0ae) (lf 14630469637)) (node (lf 0x7582bc15a0ab) (lf 5839167571) (lf 0x8083fc1fa0f1) (lf 16643981329))) (node (node (node (lf 1433759) (lf 0x7f03c00fc070) (lf 1433759) (lf 1433759)) (lf 66524279021593) (lf 0xfe06f835819c09e) (lf 3375425)) (node (lf 50031738724379) (lf 4228358193) (lf 7584194605) (lf 3482023)) (node (lf 0xac0540294144084) (lf 0x6d833c1960c3) (lf 0x8083c41da0e9) (lf 1105937)) (node (lf 7315365933) (lf 0x15602b814808c016) (lf 3449251) (lf 0x7e02600f8018))))) (node (node (node (node (node (lf 286739) (lf 0x6b02a00ac028) (lf 286739) (lf 286739)) (lf 11879686309) (lf 0x6f03601ae0c6) (lf 3211529)) (node (lf 139273) (lf 0x7c82e416e0a9) (lf 1925351) (lf 3522881)) (node (lf 0x6d82ec13a09b) (lf 0x14001f00f0070020) (lf 0x7883b41d60cd) (lf 3473779)) (node (lf 0x24c02e014009c044006) (lf 1679437) (lf 0x1e20ee07603a01a00b0) (lf 11275395112))) (node (node (node (lf 172037) (lf 16912924796) (lf 172037) (lf 172037)) (lf 11879702695) (lf 14899962010) (lf 3178773)) (node (lf 84672462880915) (lf 0x27403c01d80c805401a) (lf 0x166037019c08c026) (lf 3342667)) (node (lf 12684894365) (lf 5704818755) (lf 62129856897103) (lf 3473789)) (node (lf 31338833174565) (lf 5436465227) (lf 0x8003e41d00d8) (lf 16107233392))) (node (node (node (lf 0x210018008002400c004) (lf 16643981396) (lf 0x210018008002400c004) (lf 0x210018008002400c004)) (lf 0x7882c415e0a9) (lf 1024029) (lf 3195173)) (node (lf 0x5b826412e093) (lf 16980091067) (lf 16712016041) (lf 3277151)) (node (lf 14966841503) (lf 0x73835c18e0c3) (lf 0x7883bc1ce0cf) (lf 10201636888)) (node (lf 0x1d00b00548298148088) (lf 16040714439) (lf 0x17e03f81b80bc03e) (lf 1187924))) (node (node (node (lf 253969) (lf 0x7503980d4066) (lf 253969) (lf 253969)) (lf 0x5f82e416e097) (lf 69825364418639) (lf 3178801)) (node (lf 0x2300380100064028008) (lf 0x5f82ec16e09f) (lf 1941613) (lf 3441003)) (node (lf 1351843) (lf 0xe806c0340188088) (lf 62129856946225) (lf 15704563818)) (node (lf 0xba05702b01560a2) (lf 5839151171) (lf 0x8083f81f00f0) (lf 17046839422)))) (node (node (node (node (lf 1204357) (lf 0x7802a00e0028) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 0x6f035c18c096) (lf 3195149)) (node (lf 1187977) (lf 16711622809) (lf 1925283) (lf 3195205)) (node (lf 0x6d82ec136093) (lf 1597507) (lf 0x7e83c41da0cd) (lf 3408249)) (node (lf 0x5b82bc1520a7) (lf 5436448837) (lf 679987) (lf 12483354682))) (node (node (node (lf 1220741) (lf 0x6d02e80b403a) (lf 1220741) (lf 1220741)) (lf 16040452267) (lf 745557) (lf 3211543)) (node (lf 0x22801c00c0054024004) (lf 0x5f02f017609a) (lf 15503777959) (lf 3375445)) (node (lf 4228128799) (lf 0x660314184084) (lf 69826438324327) (lf 3408255)) (node (lf 0x25003801800a404c024) (lf 5302214727) (lf 2072701) (lf 16912539772))) (node (node (node (lf 237585) (lf 0x7303580cc056) (lf 237585) (lf 237585)) (lf 0xf005882b0150090) (lf 6376087639) (lf 3162407)) (node (lf 0x6b82dc132097) (lf 16980091037) (lf 0x16a03701b00d604a) (lf 3490145)) (node (lf 270361) (lf 14564335815) (lf 0x7f83bc1d60e7) (lf 1491077)) (node (lf 1400875) (lf 7583965263) (lf 0x8083fc1be0bf) (lf 14630920282))) (node (node (node (lf 0x21c04e0170078020006) (lf 0x7f03980fc066) (lf 0x21c04e0170078020006) (lf 0x21c04e0170078020006)) (lf 0x5c02dc14c096) (lf 0x7f837c1b60d7) (lf 3277107)) (node (lf 0x5c826412a089) (lf 0x7f82fc16e0af) (lf 8389501035) (lf 3285391)) (node (lf 1351717) (lf 58829979607107) (lf 0x17003881b80d8030) (lf 16644087928)) (node (lf 3288703019) (lf 5704933445) (lf 3195139) (lf 10201235480)))) (node (node (node (node (lf 1335431) (lf 12483739706) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 16711884953) (lf 3326221)) (node (lf 1204243) (lf 34638710399027) (lf 23891640356) (lf 3211591)) (node (lf 1286173) (lf 5570617411) (lf 0xf007683a81980ac) (lf 3506553)) (node (lf 0x7382dc14e0a3) (lf 14027432139) (lf 25233924152) (lf 14362402902))) (node (node (node (lf 73735) (lf 0x7c02e80f003a) (lf 73735) (lf 73735)) (lf 0x1dc0be05802bc1540a6) (lf 6107603021) (lf 3408153)) (node (lf 10537345173) (lf 4094124077) (lf 16175145191) (lf 3359063)) (node (lf 6375596055) (lf 56630687883331) (lf 69826438324271) (lf 3539327)) (node (lf 0x25003801800a4048008) (lf 7449731143) (lf 0x8003f41d80bc) (lf 10201735192))) (node (node (node (lf 0x21804c0160070020004) (lf 0x7e03580f8056) (lf 0x21804c0160070020004) (lf 0x21804c0160070020004)) (lf 12685090965) (lf 6376054863) (lf 3408169)) (node (lf 0x6b82dc13e097) (lf 4228341791) (lf 0x16a03701ac09402a) (lf 3424613)) (node (lf 2617548835) (lf 15638077637) (lf 0x7f83bc1ce0af) (lf 1089620)) (node (lf 58827831861283) (lf 16174948559) (lf 0x8003fc1bc0be) (lf 15704662122))) (node (node (node (lf 1302663) (lf 0x7f03a80fc06a) (lf 1302663) (lf 1302663)) (lf 3825541145) (lf 0x7f837c1ae0cf) (lf 3309885)) (node (lf 0x1b00b804c8258128088) (lf 0xfe05f82e816c09e) (lf 68726792478765) (lf 3408241)) (node (lf 0x24802c0140094044004) (lf 0x6d833c19a0cb) (lf 0x8083c41de0e9) (lf 17046741118)) (node (lf 4094042157) (lf 52232641470535) (lf 3326211) (lf 0x7502600d4018)))) (node (node (node (node (lf 1597603) (lf 15436529766) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 6107586635) (lf 3260687)) (node (lf 0x4480a403200d0058028013) (lf 34638576115755) (lf 1892455) (lf 3162443)) (node (lf 499741) (lf 13624729795) (lf 69826572574827) (lf 3375485)) (node (lf 0x1cc0b6054029c144086) (lf 15906513101) (lf 0x8083e41d20d9) (lf 15436144742))) (node (node (node (lf 1122439) (lf 14630469716) (lf 1122439) (lf 1122439)) (lf 3288703017) (lf 696397) (lf 3162395)) (node (lf 47830836387863) (lf 8389107741) (lf 15638257833) (lf 3490135)) (node (lf 12819095707) (lf 14430036163) (lf 0x7f83c41de0eb) (lf 1187845)) (node (lf 0x7482e41520a7) (lf 13893198023) (lf 69826438225983) (lf 1491089))) (node (node (node (lf 1417373) (lf 0x7803680e005a) (lf 1417373) (lf 1417373)) (lf 12349374612) (lf 8523603999) (lf 3195179)) (node (lf 0x23002000c8058028008) (lf 69823216705583) (lf 0x7683ac1960ab) (lf 3424615)) (node (lf 3422871587) (lf 0xd80680318188088) (lf 0x1fc0f007783a819c0ae) (lf 14630821978)) (node (lf 0x7582ec15a0ab) (lf 6107603027) (lf 0x8083fc1f20f1) (lf 16644186232))) (node (node (node (lf 1695903) (lf 0x7e03e00f8078) (lf 1695903) (lf 1695903)) (lf 12416639145) (lf 778321) (lf 3408193)) (node (lf 32437673615379) (lf 4228325425) (lf 8389501005) (lf 3539313)) (node (lf 1368103) (lf 0x75836c19e0cb) (lf 0x7883b41d20d1) (lf 1187975)) (node (lf 0x4b00d803c01800b4054024) (lf 0x15602f015c08c016) (lf 3482023) (lf 0x7f02600fc018))))) (node (node (node (node (node (lf 548883) (lf 0x6d02a00b4028) (lf 548883) (lf 548883)) (lf 12685025453) (lf 0x6f03601ae096) (lf 3227913)) (node (lf 270353) (lf 0x7c82e416e099) (lf 1892547) (lf 3391811)) (node (lf 0x5d827c136093) (lf 0x14001f00f0060020) (lf 0x7883b41d60ad) (lf 3506547)) (node (lf 0x24c066017009c044006) (lf 5167996997) (lf 0x2000f107703b01a00b0) (lf 1490951))) (node (node (node (lf 303109) (lf 17047142526) (lf 303109) (lf 303109)) (lf 12819243183) (lf 0x6f036c19409a) (lf 3227925)) (node (lf 1220629) (lf 0x5f82f417609b) (lf 15638257863) (lf 3178833)) (node (lf 12684861589) (lf 5704884293) (lf 62129856897071) (lf 3539325)) (node (lf 31339370061863) (lf 5436465223) (lf 0x8003e41d00b8) (lf 16643981319))) (node (node (node (lf 0x210028008002400c004) (lf 16912449620) (lf 0x210028008002400c004) (lf 0x210028008002400c004)) (lf 0xb105702b0150090) (lf 8389304397) (lf 3227941)) (node (lf 0x6b826412e093) (lf 0x7e82f41760ad) (lf 0xf807803a41cc0a8) (lf 3318163)) (node (lf 2214846489) (lf 0x73835c19e0c7) (lf 0x7883bc1ce0af) (lf 11274616837)) (node (lf 0x1d00b80548298148088) (lf 16040845519) (lf 0x17e03f81b80bc03e) (lf 14362001425))) (node (node (node (lf 385041) (lf 0x7803980e0066) (lf 385041) (lf 385041)) (lf 0x5f82dc14e097) (lf 69825364418591) (lf 3309873)) (node (lf 84122774184073) (lf 0x7f82fc1760b7) (lf 7584194667) (lf 3457387)) (node (lf 11476983971) (lf 1663051) (lf 62129856716849) (lf 16107044869)) (node (lf 0xea05702b01560a2) (lf 5839151123) (lf 0x8083f01f00f0) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 0x7c02a00f0028) (lf 1335429) (lf 1335429)) (lf 0x1d80bc05802b41540a4) (lf 16711885015) (lf 3244301)) (node (lf 1319057) (lf 0x7c82e4152099) (lf 0x7503981840a2) (lf 3260741)) (node (lf 0xba04f0270136092) (lf 4765294659) (lf 0x7e83c41da0ad) (lf 3424633)) (node (lf 0x7382bc1520a7) (lf 663629) (lf 24830951474) (lf 688135))) (node (node (node (lf 1351813) (lf 0x7302e80cc03a) (lf 1351813) (lf 1351813)) (lf 12819226791) (lf 745549) (lf 3227927)) (node (lf 0x22805400e0054024004) (lf 0x5e02ec15409a) (lf 0x77839c18e0a7) (lf 3391829)) (node (lf 6375612447) (lf 1630279) (lf 61030076833871) (lf 3441023)) (node (lf 0x2500300148098048008) (lf 6375989323) (lf 0xbe01f40d803c) (lf 17046683655))) (node (node (node (lf 368657) (lf 0x7503580d4056) (lf 368657) (lf 368657)) (lf 3959840803) (lf 6376087631) (lf 3211559)) (node (lf 0x5b827c12e093) (lf 0xfc05e82e815809c) (lf 0x16a03701b00d602a) (lf 3514795)) (node (lf 88521290514576) (lf 14027382921) (lf 0x7f83bc1d60cf) (lf 12482723845)) (node (lf 32438747504683) (lf 7583965261) (lf 0x7f83bc1be0bf) (lf 15435874321))) (node (node (node (lf 1302673) (lf 0x7803a80e006a) (lf 1302673) (lf 1302673)) (lf 0xbe05c02dc14c096) (lf 0x6f836c1ae09f) (lf 3391803)) (node (lf 0x6c82e4132095) (lf 0x7f82fc16e09f) (lf 7315742797) (lf 3309935)) (node (lf 2751766563) (lf 0x29405a0270130096042) (lf 0x2e007103701b00a0030) (lf 16912449541)) (node (lf 3020251173) (lf 5704818709) (lf 3219847) (lf 0x6b02600ac018)))) (node (node (node (node (lf 1597575) (lf 1491028) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 0x7c03641ac098) (lf 3162383)) (node (lf 1543675923) (lf 34638710399019) (lf 23891312676) (lf 3227975)) (node (lf 4093911069) (lf 0x2840520250118088043) (lf 0xfc07683a81980ac) (lf 3539321)) (node (lf 0x7382dc15e0a7) (lf 13758980293) (lf 25233924152) (lf 14630469639))) (node (node (node (lf 188423) (lf 0x7e02e80f803a) (lf 188423) (lf 188423)) (lf 1450033) (lf 8389353557) (lf 3424537)) (node (lf 0x9c04c0254124084) (lf 4094124061) (lf 0x7883a41ce0a9) (lf 3408215)) (node (lf 6375858207) (lf 56630687948871) (lf 69826438291535) (lf 1105925)) (node (lf 97318121824421) (lf 7449862223) (lf 17181941948) (lf 11274616849))) (node (node (node (lf 1286289) (lf 0x7f03580fc056) (lf 1286289) (lf 1286289)) (lf 12684927125) (lf 8523604055) (lf 3424553)) (node (lf 0x16c09e04c025c124086) (lf 8523341883) (lf 16040960235) (lf 3457381)) (node (lf 2885984291) (lf 15638143173) (lf 0x1fc0f007783a81cc0ce) (lf 14362001413)) (node (lf 0x25403a01700b0056022) (lf 16174948557) (lf 0x7f83b81bc0be) (lf 16107044881))) (node (node (node (lf 1433735) (lf 0x7c03c00f0070) (lf 1433735) (lf 1433735)) (lf 8120639529) (lf 0x7f837c1ae09f) (lf 3309887)) (node (lf 0x1b00b8050026412c088) (lf 0xfe05f82e815c09e) (lf 8389533805) (lf 3441009)) (node (lf 11342749859) (lf 0x6d83341960c3) (lf 0x7883bc1d20d1) (lf 139271)) (node (lf 7315267629) (lf 0x15602f015c0a4046) (lf 3350935) (lf 0x7802600e0018)))) (node (node (node (node (lf 0xc2051024810c084) (lf 15704965226) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 7449468967) (lf 0x2b405e02d814809401a) (lf 3293455)) (node (lf 10134659219) (lf 0x27403e01e00ec06402a) (lf 0xb301b80ce046) (lf 3195211)) (node (lf 10537361557) (lf 1630403) (lf 62129856929871) (lf 3391869)) (node (lf 0x1cc0b6057029c144086) (lf 15906480325) (lf 0x8083e41d20b9) (lf 15704342535))) (node (node (node (lf 1237127) (lf 15435874388) (lf 1237127) (lf 1237127)) (lf 7583703085) (lf 1024085) (lf 3195163)) (node (lf 47830836371475) (lf 0x27807c01e80e805801c) (lf 16712081641) (lf 3539287)) (node (lf 14966579355) (lf 14430101703) (lf 0x7883bc1d60cf) (lf 1089553)) (node (lf 97318121808009) (lf 14966972619) (lf 0xbf01fc0dc05e) (lf 12482723857))) (node (node (node (lf 1679517) (lf 0x7c03680f005a) (lf 1679517) (lf 1679517)) (lf 12617810068) (lf 69825364451415) (lf 3309867)) (node (lf 0x230038010006402c014) (lf 69823216705567) (lf 16040943819) (lf 3457383)) (node (lf 3422904355) (lf 0xe80680318188088) (lf 0x1fc0f0077839819c0ae) (lf 15435874309)) (node (lf 0x5d82bc1560a3) (lf 5704933443) (lf 0x8083f41f20f1) (lf 16912449553))) (node (node (node (lf 1695919) (lf 0x7f03e00fc078) (lf 1695919) (lf 1695919)) (lf 12416639129) (lf 778273) (lf 3440961)) (node (lf 50031738707987) (lf 4094042145) (lf 8389500973) (lf 3359091)) (node (lf 56627600613411) (lf 0x75836c1960c3) (lf 0x8083c41d20d1) (lf 10200743943)) (node (lf 11611234469) (lf 0x6f83641ae0c7) (lf 3514795) (lf 12215189544))))) (node (node (node (node (node (lf 548899) (lf 0x7302a00cc028) (lf 548899) (lf 548899)) (lf 12684992677) (lf 0x6c035c18c096) (lf 3326217)) (node (lf 401425) (lf 12416524441) (lf 1892515) (lf 3490115)) (node (lf 0x6d827c136093) (lf 0x14001f00e0060020) (lf 0x7e83b41d60cd) (lf 3252619)) (node (lf 96218610196643) (lf 630859) (lf 0x2000f107703a01a00b0) (lf 1491079))) (node (node (node (lf 565253) (lf 12482936890) (lf 565253) (lf 565253)) (lf 11745452199) (lf 14698496154) (lf 3277077)) (node (lf 46730922074131) (lf 0x5f82ec15609b) (lf 15638257831) (lf 3211601)) (node (lf 1302559) (lf 0x2880540260114084004) (lf 69826572574799) (lf 3359103)) (node (lf 26940786663433) (lf 6376005711) (lf 0x8003e41b00b8) (lf 16644104312))) (node (node (node (lf 11342651529) (lf 17046683732) (lf 11342651529) (lf 11342651529)) (lf 0xf005882b8158090) (lf 8389304349) (lf 3309861)) (node (lf 0x5b827c132097) (lf 0x7e82f417609d) (lf 1925227) (lf 3375457)) (node (lf 270367) (lf 0x1cc0d6067031c184086) (lf 0x7f83c41de0cf) (lf 11275378728)) (node (lf 0x1d00b805802a414c088) (lf 0x1dc0de068033c1940c6) (lf 0x17e03f81b80bc03e) (lf 14362484822))) (node (node (node (lf 647185) (lf 0x7c03980f0066) (lf 647185) (lf 647185)) (lf 0x5f02e016e0a6) (lf 0x5780fc05f02d015809c01e) (lf 3195187)) (node (lf 0x6c826412e095) (lf 0x7f82fc1760af) (lf 68727060930667) (lf 3195245)) (node (lf 1368227) (lf 58829979623499) (lf 62129722499121) (lf 16107217008)) (node (lf 0xea05d02b01560a2) (lf 6107586627) (lf 3162371) (lf 12215058456)))) (node (node (node (node (lf 1597573) (lf 0x7e02a00f8028) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 14564384921) (lf 3260685)) (node (lf 1450129) (lf 0xf805c82d8150098) (lf 7315431461) (lf 3342661)) (node (lf 0xda04f0270136092) (lf 5033730115) (lf 0xfc07803b41d40cc) (lf 3449251)) (node (lf 0x7382dc1520a7) (lf 630853) (lf 2039929) (lf 1106004))) (node (node (node (lf 1613957) (lf 0x7502e80d403a) (lf 1613957) (lf 1613957)) (lf 16040452263) (lf 1024091) (lf 3277079)) (node (lf 10268876947) (lf 0x5f02ec15409a) (lf 0xee074039c18c0a6) (lf 3424597)) (node (lf 2080595991) (lf 47834057990211) (lf 61030076833839) (lf 3473791)) (node (lf 0x2500380148098048008) (lf 7449731147) (lf 0x8083f41da0bd) (lf 17046757502))) (node (node (node (lf 630801) (lf 0x7803580e0056) (lf 630801) (lf 630801)) (lf 3959840787) (lf 8523604059) (lf 3227943)) (node (lf 0x6b827c12e093) (lf 1564735) (lf 0x2d406e03601ac09402a) (lf 3375461)) (node (lf 88521290481808) (lf 15638143175) (lf 0x7f83bc1d60af) (lf 12483338298)) (node (lf 58827831877675) (lf 0x2a00700288138098010) (lf 0x8003fc1dc0de) (lf 15436226662))) (node (node (node (lf 1433745) (lf 0x7c03a80f006a) (lf 1433745) (lf 1433745)) (lf 0x5f02dc14c096) (lf 0x7f837c1b60cf) (lf 3178813)) (node (lf 0x1700a004c8258128088) (lf 0xbf05d02d815c09e) (lf 7315742765) (lf 3342703)) (node (lf 3020202019) (lf 0x29406a0270130096042) (lf 0x17003881b80a0030) (lf 16912523388)) (node (lf 4094009387) (lf 0x15402a8148088014) (lf 3227907) (lf 0x6d02600b4018)))) (node (node (node (node (lf 1335443) (lf 14362787926) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 1794139) (lf 3211535)) (node (lf 1812127763) (lf 33539064487979) (lf 0xb201b0088024) (lf 3260743)) (node (lf 270365) (lf 13624713411) (lf 1957999) (lf 3187075)) (node (lf 0x16c0ae054029c144086) (lf 15906480331) (lf 25233924152) (lf 14630838362))) (node (node (node (lf 319495) (lf 0x7f02e80fc03a) (lf 319495) (lf 319495)) (lf 3288719401) (lf 6107602973) (lf 3473689)) (node (lf 1237015) (lf 8389107771) (lf 16712016103) (lf 3424599)) (node (lf 14966595743) (lf 0x28c056027011c084006) (lf 69826438291503) (lf 1089543)) (node (lf 0x7482a414e0a5) (lf 14027448523) (lf 16980476092) (lf 11275477032))) (node (node (node (lf 1417361) (lf 0x7303680cc05a) (lf 1417361) (lf 1417361)) (lf 12617973924) (lf 6376054815) (lf 3457321)) (node (lf 0x1ac09e04c025c124086) (lf 8523341871) (lf 15906726091) (lf 3359079)) (node (lf 3422855203) (lf 15637979273) (lf 0x1fc0f007783a81cc0ae) (lf 14362386518)) (node (lf 0x5d82bc15a0ab) (lf 0xf00688338198090) (lf 0x8083fc1fa0f9) (lf 16107315312))) (node (node (node (lf 1695879) (lf 0x7e03c00f8070) (lf 1695879) (lf 1695879)) (lf 8120639513) (lf 0xdf06d035819c09e) (lf 3350935)) (node (lf 1269787) (lf 0xfe05f82d815c09e) (lf 7584194637) (lf 3457393)) (node (lf 11611218085) (lf 0x75836c19a0cb) (lf 0x8083c41de0d1) (lf 1187847)) (node (lf 4094009381) (lf 0x15602f015c0a4016) (lf 3416479) (lf 0x7c02600f0018)))) (node (node (node (node (lf 1089541) (lf 16107618416) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 0x6f836c19609b) (lf 3326223)) (node (lf 10403094675) (lf 0x27403e01e00ec06401a) (lf 0xb301b80ce026) (lf 3244363)) (node (lf 12684861595) (lf 1663171) (lf 62129856929839) (lf 3416479)) (node (lf 1384489) (lf 0xec06803341940c4) (lf 0x8083e41b20b9) (lf 15704580202))) (node (node (node (lf 1368199) (lf 15704342612) (lf 1368199) (lf 1368199)) (lf 7583703081) (lf 696349) (lf 3244315)) (node (lf 0x22c01e00c005c024006) (lf 12685107373) (lf 0x7c83c41d20a9) (lf 3391835)) (node (lf 12819095703) (lf 15503843527) (lf 0x7883bc1d60af) (lf 1187973)) (node (lf 0x1700b00548298148088) (lf 16040714443) (lf 0xbf01fc0dc03e) (lf 12483436602))) (node (node (node (lf 1679533) (lf 0x7e03680f805a) (lf 1679533) (lf 1679533)) (lf 0x5e02e0148094) (lf 69825364451407) (lf 3391789)) (node (lf 0x23003800c8058028008) (lf 0x27c07e01f80e805c01e) (lf 15772246187) (lf 3359083)) (node (lf 11208532131) (lf 0xe806c0318188088) (lf 0x1fc0ef075039819c0ae) (lf 15436128358)) (node (lf 0x7582ec15e0ab) (lf 5704933395) (lf 0x8083f81f80f8) (lf 16912621692))) (node (node (node (lf 0xce0570278120086) (lf 0x7f03f00fc07c) (lf 0xce0570278120086) (lf 0xce0570278120086)) (lf 16711622839) (lf 663585) (lf 3473729)) (node (lf 0x23405a00f0070036012) (lf 0x28003e01e00e0060020) (lf 0x5b00f807003681a809802c) (lf 3391859)) (node (lf 56628003282983) (lf 0xda06703301960c2) (lf 0x8083c41d20b1) (lf 10201653272)) (node (lf 12684992683) (lf 0x6f83641ae097) (lf 3547567) (lf 0x5d02a0074028))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff2440c27104ad 0xcb4250488384ea 0x1bf43948708910b 0x1c82443c58d0b26) (w 0x185c03548898bf2 0x17ac38c86169117 0x1082446c00900d6 0x22461bd888f88de)) (q (w 0x224e284850700c1 0x225630087090b21 0x14c2f387170c11 0x179c00448978012) (w 0x226e28c849e9133 0x17b602985ed0c15 0x17ec36a460b8c2e 0x227608584228c2f))) (q (q (w 0x227e17484750ba9 0x1c2a450c6f90db9 0x173a451c6d10e3e 0x229e2a388a58bb2) (w 0x72454c3970b61 0x176c2e748ab890e 0x22be118807e915b 0x1c6c36fc7290dbd)) (q (w 0x22ce27584ca9163 0x133245ac16b04b9 0xf0c03f48b789ca 0xf0c45748b98aa6) (w 0x22ee39486d6915f 0x161a45ec27f04d5 0xcd41fa48bf8a82 0x1a5638386949183)))) (q (q (q (w 0x1adc461c70f0e59 0xfd41da849c918b 0x150425748c7866a 0x1c242cc48c98966) (w 0x193a466c6011197 0x1be4388464f8e0e 0x2346235840a919f 0x234e386870f0de9)) (q (w 0x127445dc8bb0e11 0x235e394872691ab 0xa242d448d98e12 0x237638f86ac91b7) (w 0xfbc36a86f90d61 0x1b5613d826a8d63 0x165246fc8d90b29 0x11b420548e18e16))) (q (q (w 0x233e467865691c7 0x1702472c44f0b81 0x1c7c38e48e78892 0x102a475c70b11d3) (w 0x15042e848ed8686 0x6be0d7874491df 0x9a2478c5fb0cad 0xf641f748f384fe)) (q (w 0x15aa47ac0270046 0x23de39386010de2 0x16f247cc2c30555 0x170247dc3f50766) (w 0x124a47ec59511b2 0x1c6431e48ff89ea 0x17041da85be8c7b 0x240e0a182f69203))))) (q (q (q (q (w 0x164a482c4c311b5 0x241e33e85f90e1a 0x2426386870f0cf9 0x1c3231dc7170c75) (w 0x14ac251490b8bf2 0x243e3668638921b 0x24462ca80e30e26 0x1b42286c50d00c1)) (q (w 0x237c2de49138e3e 0x17f43898594922b 0x6ba48cc639122f 0x6be01280210986) (w 0x12041d4c3a90b79 0x9fc2d3491b88b2 0x247e196849c923b 0x1b22490c4b10b45))) (q (q (w 0x8b403f49238bf2 0x1b1e46b86c6924b 0x2442493c18f0da9 0x1c9a488c0230042) (w 0x24a62df8895912a 0x24460a582771221 0x194a495c5510b9d 0x11542e0492d9226)) (q (w 0x24c617282aa925f 0x9fc0bd81af0b49 0x148424f4933917a 0x24de21e8750926b) (w 0x1d1449cc4c30b49 0x127249dc27104e6 0x142c286493d8a42 0x9c01284948a1b)))) (q (q (q (w 0x1c2c2fb86d1127f 0x8b417a49418b22 0x1b3a4a2c1431287 0x1c3c32a494791ae) (w 0x252629a85bc8cab 0x232c30086d70941 0x253608582ae9297 0x1012496c92d127d)) (q (w 0x18c4300872711ce 0x8c010814b01c6 0x254613f85a8929f 0x253e3aa80b7129d) (w 0xc1c11f89050e89 0x38c31a85f90cfa 0x1dc42ed87650296 0x10340118021129e))) (q (q (w 0x23cc3a4494f8eaa 0x253c16780b712a7 0xac42da876c929f 0x17e433e8303087a) (w 0x840a580e30c6a 0x254a4aac7510046 0x253c4aa8953859e 0x50c03f494f816e)) (q (w 0x62c20384050782 0x1d243a288f3117a 0x103439d873504e6 0x255e13885a692ab) (w 0x1d5405b8955129d 0x25560858428929f 0xb943b682b70e99 0xc0c49787710bae)))))) (q (q (q (q (q (w 0x180439388f3059e 0x18d42fc867d0c62 0x52c010802301c6 0x195c49949598e92) (w 0x8407186370bf6 0x2dc4ac814b0046 0x1d422fdc94f0e92 0x1c9c30086ab11ea)) (q (w 0x175c3b88637925e 0x23cc16789370eda 0x1d2405b85fb1276 0x17d430f45fb929e) (w 0xe9c1d445f580d6 0x17ec48887688753 0xadc27a85ac8bf7 0x6be49681ae8c3f))) (q (q (w 0x6ba32bc47d060d 0x2dc3a488bd02f6 0x1d0414584110b52 0x18da0d7c7550bf6) (w 0x1db231bc0b712a6 0x18dc3b885d7126e 0x169a0d7c1af0c6f 0xa2c0d786ab8826)) (q (w 0x1aca0d7c5fb0e82 0x1c3c35b49118e52 0x24ce46283f48d6f 0x15b20d7c1af0ed1) (w 0x14ec456493789c6 0x104431b8754915b 0x18de2fd87410b52 0x6b611f892d0359)))) (q (q (q (w 0x1d12496c59b1209 0x12f43b2892d035a 0x843a488bd02f6 0x9c431b80b7004a) (w 0x1c6a0d6c1af0ed2 0x104c4ab463791ae 0x9aa38dc5fb0e82 0x23d43aa492d82f6)) (q (w 0x6bc0d6871a9277 0xa2c2d341ad8ed2 0x1c6e3888590835f 0x17024a7c90b0b21) (w 0x1c2c2c84953912a 0x1ab44acc5f712af 0x25040d6495b87de 0x25760c4826a9283))) (q (q (w 0x16420c3c1870389 0xd04203495f9146 0x10141a5840a92c3 0x25962a2858692c7) (w 0xcaa4b3c18f038d 0x1a6a4b4c317072a 0xb542e1469b8e2e 0x187436286ec8b87)) (q (w 0x1c72376c06b0a72 0x16243eb496b92b2 0x22662f488988b13 0x1f2a358c6b10921) (w 0x257c248496d8842 0x1124227896c92df 0x25c6304805292db 0x24404785d9117d))))) (q (q (q (q (w 0x25ce0a580dc917f 0x145c4bac17b093d 0x67400d834692ef 0x25ee16185b492f3) (w 0x7224bec27b0f75 0x25f4047808b0982 0x13341c4836c92ff 0x5ac4bf498189a6)) (q (w 0xd74141897892ff 0x103426181c30392 0x22c038806f0ef6 0xc8424d8091011e) (w 0x5ec4be81be92f3 0x1c2430086d7093e 0x12444bc87db0b22 0x1b440b5808f0116))) (q (q (w 0x25fc3eb84e50a32 0x7c418449798fa6 0x14542c1497d83ee 0x15c2a088bf12ff) (w 0x22fe048808f00b2 0x260e0fb81f10601 0xd72305c60b00d5 0x24404584bb0682)) (q (w 0x17ae38c85ea930b 0x6fa4c3c2cf04dd 0x22c3dd818f04f6 0x25e43e7816b011e) (w 0x2626272849092f3 0x95a4c5c5d70b61 0x17742d8498d8562 0x264613f87ba931f)))) (q (q (q (w 0x2404980b504b6 0x14c30485e90bce 0x1f0c1928323087e 0x20402a873f0826) (w 0x5c40b587770e76 0x264e4bc87b702da 0x16224cac4eb0b59 0x24404784e309ca)) (q (w 0x265e052825a8b13 0x1f5a4ccc3d907de 0x13943ef898f931e 0x266e24884e309d6) (w 0x267625885dd0b49 0x1b443e989931335 0xc240d480e29327 0x17e42fe867d0c72))) (q (q (w 0x52c2cc870d0e26 0xc94248499b84f2 0xac44cd499f89da 0x5ac12b89971337) (w 0x25e43db89930fb6 0x268420787b29343 0x268e21e87c29343 0x3024d2c2710b31)) (q (w 0x6a42f480e10c52 0xc0c184860905a6 0x2a43df814b00a6 0xac44cd82c3014e) (w 0x17f433e863904ba 0x269438687130bf2 0x9c43bb873b0102 0x26843e1899f0f66))))))) (q (q (q (q (q (q (w 0x1edc0b581710f8e 0x1b444c987db12f2 0x138c2db45fd8fa6 0x14a4cdc4910c73) (w 0x179c2f48609087e 0x266c19189a58012 0x267c3bb873b0102 0x17f412980b50126)) (q (w 0x1f0c3e980550e7e 0x5c40b687c71342 0x17f636889790f6e 0x17f44cdc43d0fbd) (w 0x17f63e3840f0f86 0x16324d0c27d0f75 0xb0c00487bf049e 0x26844cc82570646))) (q (q (w 0x14c30485e90bce 0x20421e843f0fbe 0x10541ec87770e76 0x267c3e183f102d6) (w 0x1b4435687d30f86 0x1edc0b681710dfe 0x179e4c985fd12f2 0x22622fec11b0579)) (q (w 0x14ac24f497987c6 0x25664ac85e69327 0x1b4a4ccc27f04ad 0x226c3e748899112) (w 0x5ec25f84b90fae 0x23c04581bf0392 0x26860d0856a897f 0x1f1a4d3c8891329)))) (q (q (q (w 0x26443ed49a9881a 0x5ac12d49ab92b2 0x26be13980e2935b 0x9cc07181a905fd) (w 0xac413482cf0296 0x25cc05b82570f76 0x26b4052816b04e6 0x104c3d942ff8f6e)) (q (w 0x26ac0b584bf05fe 0x19ec36c89590fb6 0x1f4c2f385f70c66 0x12fe22a85bc85ff) (w 0x1c842fc86d30925 0x1f4c3ef84eb132a 0x146c25f45e785fe 0x175c3eb87e30c67))) (q (q (w 0x14ac24e49738bba 0x26b612985a49357 0x6644d8c26b0f75 0x12dc05a8017013a) (w 0x1dec02a873f0986 0x16c202ac5a100de 0x1544d649b38a26 0x1804367849280ab)) (q (w 0x1544b989ad8e4e 0x179c06c82ff0fa6 0x17fc34140558562 0x5c00c848c8bff) (w 0x138c272898e8d07 0xac43e985e700aa 0x9dc2cb40559352 0x1b442fb870b0bcf))))) (q (q (q (q (w 0x1543ed82ff0926 0x263e2ec85b092e7 0xb544d4c14b0605 0x1f8a4dbc277136b) (w 0x17e433e89b7131e 0xb0c3df85e70e1a 0x13ac27287df0fae 0x1543ed897309c6)) (q (w 0x16ca02ac7d30562 0xb5447249738bb2 0x13ac2db87de936f 0x26e602a87d309c6) (w 0x26e44ddc2ff0925 0x144c2db49b992be 0x15c4dc87db0bba 0x124a4dcc05500b2))) (q (q (w 0x165438585f70da2 0x146c4d685bc937b 0x1544dc85b4937f 0x26e62eb85b480ab) (w 0x124a443c3d9110d 0x1a6c30449c192be 0x12024e1c05306da 0x268c3ef4145828a)) (q (w 0x271e22a87e2938b 0x27124e4c2890b49 0xac42db405580aa 0x14c429583389397) (w 0x1a4422a85bd07ea 0x18244c785e90fc6 0x13bc27280530fae 0x267c21f832309c6)))) (q (q (q (w 0x1ab436883ef0926 0x18042fb86b30e4e 0x2042c887090e16 0x1f0c1ec87770e76) (w 0xbfc05289a30fbe 0x1f1a2f4c7db0fa6 0x1543d985e9081e 0x15602a87b30826)) (q (w 0x13ac2c485dd0fbd 0x17a627289be8b13 0x16f22fbc32d06b9 0x1644d946098a36) (w 0x271425e859b00ae 0x145428b85828d5b 0x16402b85dd0b7a 0x12fa359c091011e))) (q (q (w 0x1c9c35985870a2e 0x162424986cf0c02 0x23c22a85e90fae 0x1f4c35682ff0122) (w 0x8fc2b544bf8fc6 0x13942c487d68bd3 0x1ab648b86ba8b13 0x244438446b387ee)) (q (w 0x245e11f81b08da3 0x22aa386c9230e19 0x22ae3bd873f090a 0x1cfc1a3832b06b9) (w 0x22c038877b00b2 0x1bf42c649238122 0x32c07a46018c02 0x26ce38786da8dfb)))))) (q (q (q (q (q (w 0x1c342c849bf8e5a 0x17e439685bc8e1b 0x12c42c345f98db6 0x161e048808f0bba) (w 0x127236dc8950b79 0x177c2c249cd8a32 0x1ca639486f0939f 0x13d424847278e4e)) (q (w 0x22c645884cc93a3 0x1b2a4e9c4e50925 0x14ac36d46cb8d9a 0x1be436e849c93ab) (w 0x164236ec3f50d72 0x186403548d591aa 0x13944ac84928c33 0xb542df49598fa6))) (q (q (w 0x1bde37c86f693af 0x276649e89bf0b81 0x16342de88c30e01 0x276e37b867e9187) (w 0x1ae2466c8cd0dad 0x15042e749dd9142 0xb3c2df49df8bb2 0x278e49e87ce93c3)) (q (w 0x1f4a2b2c565060d 0x148428d87cf0906 0x279e26f82ae93cb 0x18d24f4c4df0851) (w 0x1cc42de46358e1e 0x1b4a4f5c6bb0d9a 0x1c3c35746d38e1e 0x27b611f85708d5f)))) (q (q (q (w 0x9ba4f7c5d70b9d 0xb3c2ea49f185ca 0x186c375862e93e7 0x1f5a4fac06b017e) (w 0x173a4fbc7e313be 0xc5c1c049f98bca 0x185638b8614862f 0x1fa4fdc13f0815)) (q (w 0x11d42e949fd8f4e 0xb9c2e849ff85da 0xfc4924a018a92 0x280e09d8422924b) (w 0x1632502c2cb0b69 0x49405a46ff8dfe 0x168a503c25b04ae 0x50c17a4a098bb6))) (q (q (w 0x12041d283f49417 0x1e41784a0d88a6 0x22a403042f185e6 0x108c210820b023e) (w 0x17402d851285e7 0x28460c9826e941f 0x1a42509c18f04cd 0x17c28846918e2e)) (q (w 0x23a4379450f8a1e 0x20ea288c56b0b5a 0x1ca436b4a1587c2 0x1ca627a85108daf) (w 0x285e19683c906b5 0x20fa50cc46b0ba9 0x7841544a1b89ce 0x287e22786da943b))))) (q (q (q (q (w 0x1752510c52b0b79 0x152c2ea4a238a2e 0x1c7c38e85ac944b 0x11c20980f48e3b) (w 0x28a602380ee944f 0x1a2a515c4e5107d 0x17ac004468b8e32 0x28b6217883a8bd7)) (q (w 0x1842517c4e70b59 0x1702308c0530d8a 0xf242404a3188b6 0x28d610081e49467) (w 0xaa230ac61500d5 0x14140304a3783b6 0x1c743854a398a06 0x1b8638f86e08e3b))) (q (q (w 0x165226dc4db084d 0x1be4372471d8e3a 0x1b1e36384808dcb 0x16fa51dc37b078d) (w 0xdec2104a3d8e4e 0x25a60178968947f 0x5e218bc395062d 0xbc1954179805a)) (q (w 0x66601f81988657 0x66a0cec03f0339 0x2340a6419b807e 0x91e0478246829b) (w 0x35a0cbc03f032d 0xf406a40d7807a 0xe5602088ae81ab 0x53a024c03b0091)))) (q (q (q (w 0x23c125414f811a 0x92604782488497 0x2d2122c08f0489 0x2441eb40b58056) (w 0xd1e020834687af 0x112055c0230155 0x2241e740458042 0x10e0108042879f)) (q (w 0xce2193c027064d 0xe419b43398072 0x61601b8184866f 0x2fa0c1c0370305) (w 0xd406040bf806a 0x5ce01281728183 0x902056c0230159 0x10445c4241810e))) (q (q (w 0xa361468a26915f 0x222f7c5ef0011 0x17cc00445f18be2 0x17ce30780528013) (w 0x14a306c60d00a5 0x186c03540538c26 0x1ae30e806a8c1f 0x7ea04dc6210135)) (q (w 0x19840fd46138cbe 0x186e334825083f7 0x94230ec66704a1 0x1a1c18a42518cd6) (w 0xc5634283148c43 0x163232fc7030b19 0x1c142c646618e02 0x7ee37c81fa8b1b)))))))) (q (q (q (q (q (q (q (w 0x1882333c6cd0d75 0x1c7c33646218d9a 0x19ae38f86be8cd3 0xc52309c71f0c25) (w 0x1c7c37f43158e3e 0x26e387809a8cdb 0x18a2330c70f0cc1 0x1c5c32546298e2e)) (q (w 0x196638b86588c97 0x196a321c7190c85 0x1c6434e465b8e32 0x1a1e38c86e68d0b) (w 0x181230ec7190c39 0x1c1c31246058e0e 0x18b6383862c8c4b 0x17ba322c7070c89))) (q (q (w 0x1c1c30d45ef8e0e 0x1a36375868c8c37 0x17c234bc6eb0d2d 0x1bac2f945f18dd6) (w 0x183e375860e8be7 0x1aa34ec6c50d41 0x19dc303406b8d8a 0x192633b86488c0f)) (q (w 0x14a004c6770011 0xf400e40538cee 0x1de03b801c807b 0x7233bc7350039) (w 0xec00e40318062 0xfe01f801c8077 0x72020c0410039 0x1d400e407380e6)))) (q (q (q (w 0x1a863bc801c80eb 0x7235dc77b0039 0x1e2c00e46bf8f2e 0x1b363c1801c8d8b) (w 0x72373c79b0039 0x1e7c00e46eb8efe 0x1bfe3d7801c8df3 0x72380c7a70039)) (q (w 0x1e1c00e47038f56 0x1c1e3c7801c8e0b 0x72387c7930039 0x4403f401d8f46) (w 0x4e009807e8023 0x1fa00ac01500fd 0xcc022407f8e72 0x10e0198042808b))) (q (q (w 0x10a022c0830089 0xa402440438106 0x19de00f86768093 0xea018c7370061) (w 0x1cf4350403b8052 0x1aee39f86ba8d43 0x1afa03fc73f00fd 0x1d3c36246bf8eb6)) (q (w 0x1b363a386cc8d8b 0x1baa373c75f0dcd 0x1d8c37c46eb8e86 0x1bfe3b986fe8df3) (w 0x1c0a380c76b0e01 0x1d2c38247038ede 0x1c1e3a987068e0b 0x72387c7570e1d))))) (q (q (q (q (w 0x5c4249401d8ece 0x52c13983088e2f 0x1c7e25b85a88e33 0x96c12c820702f1) (w 0x1ce602e810c8e6b 0x95a39fc10d084d 0x50406b474782c6 0x1dc03984788ea7)) (q (w 0xb4015825a8eb7 0x1dae03c84788ec7 0x21b23b7c3c50aba 0x26523bcc4f509d6) (w 0x13ac248477b856e 0x1e0e09e810c8eff 0x21ac3c3c5190995 0x20723c5c87310f2))) (q (q (w 0x21ca3c7c81f0c12 0x17023c9c49109d6 0x1e6e409879785aa 0xd1a3cfc42f10b1) (w 0xf420347a38782 0x13ac40e47a78082 0xf341e5860a8f57 0x1e9c18e84068f5f)) (q (w 0xee41e083609173 0x7660ec84e0944f 0x290642a844b10c1 0x290422784551091) (w 0x246c21d860a9483 0xce400486989487 0x16c2522c0390756 0x1cac3cb4a47873a)))) (q (q (q (w 0x292e27787169493 0x1afa0fdc4ef03f5 0x1f2c00a80110026 0x1aae14286aa8f97) (w 0x293604480850901 0x2922527c4b70b45 0x3f444b4a498cda 0x8ec0e781fa81fb)) (q (w 0x16920fdc1710566 0x13b42f64a518962 0x230a529c4931116 0x8dc30548c38a56) (w 0x295e2ff873294ab 0x1c6252cc23f0add 0x1a443444a5b847e 0x6c40a9818494bb))) (q (q (w 0x32c13441858366 0x297e11f83008363 0x2232530c6150d11 0x1012531c17f02fa) (w 0x14642f44a658196 0x1f343cc860a94cf 0x13fc02986e894d3 0x29b613a88fc94d7)) (q (w 0xfa42f74a6f85aa 0xf741ef889887d3 0x10fc21d85ec94e3 0x29d629985be94e7) (w 0xbce2da82f30b61 0x1332529c53314a5 0xf342b44a7789da 0x4401f43cd89ee)))))) (q (q (q (q (q (w 0xf643304a79802a 0x29f60a3830294f7 0x198253fc3d907ed 0x10341b14a8187ba) (w 0x293e2068a4e9507 0x6aa542ca731115 0x6ca543c215043a 0x29e2544c083010e)) (q (w 0x2582545c193068a 0x11a453c4961881e 0x2a3654581930816 0x2152547c0cb12c1) (w 0xf7c2f54a9187b2 0x115453f4a9387ba 0x2a5e342888a952b 0x252254cc1711509))) (q (q (w 0xfd2499c4631266 0x118c47d4a9b8766 0x23ee2088a6488c7 0x8c01085fb01bd) (w 0x8e29588668043 0x1c0206fc669053d 0x4c36645fb8026 0x4bc04b80fe953b)) (q (w 0x14c3ba8008812f 0x28b2097c36f0d46 0xadc4d4436f887a 0xa8412780fe8eeb) (w 0xb543ba4a2d853a 0x2a8627e8716953f 0x1202551c19104cd 0x4f4213438d871a)))) (q (q (q (w 0x2a9e1a18700954b 0x15aa552caa50841 0x104c38f4aa989f2 0x2aae1ec83f48e3f) (w 0xfd23d7c0890f5d 0xb4c4464aad87c6 0x5f424f4aaf85a2 0x2ace2078a649563)) (q (w 0x2ad6139814b060d 0x24d427a89a10925 0x2a7e1398a9e9343 0xfe255bc51b0b7d) (w 0x16fa55cc039006a 0x21c2b74abb8a52 0x1bdc2b44abd8112 0x26244a38608957f))) (q (q (w 0x1ace1ec86b29583 0xf222fc45f0b79 0x222a561c013002a 0x352562c3b1026a) (w 0x1b5c2b54ac78272 0x13d410d8213126a 0x17b456246d78a42 0x184432381729593)) (q (w 0x54c1c7811b1597 0x26842d68abd03ee 0x124c248893f126a 0x1b4c4d988e90dee) (w 0x13d4396872b0e5e 0x11ec2b449a18a42 0x14844d085bd09ea 0x2b2601c8ac8959b))))) (q (q (q (q (w 0x1ee4567c27f04cd 0x7dc56485910fb2 0x16b40bd838f0236 0x124c248893f126a) (w 0x1b4c4d9890b11d2 0x13d456686f50de6 0x16fc36b82cf0b7a 0x15aa36bc5211342)) (q (w 0x23a437a85ad05f2 0x1b5c24e86d91366 0x13d429089a10b7e 0x170c39385e885f3) (w 0x1c9e48986f28daf 0xaac15682291469 0x85c0ac81d49343 0xaac0ff82ae959b))) (q (q (w 0xb24165806083ff 0xccc19a888c95a3 0xfe44ee84a095a7 0x2b56158825c93bb) (w 0x2b5e02e805b0a29 0x225a56cc3bd084d 0x1c0a56dc3250646 0x130c2d44add887a)) (q (w 0x29c4320817295bf 0x15242a3807e95c3 0x19f448585e680ff 0x1c1a571c14b0606) (w 0x340058ae5887a 0x1012573c703001e 0x25ac2d64ae9881e 0x2bb615b85ac95d7)))) (q (q (q (w 0x34005842b0e0d 0x5bc2f74aef801e 0x149c22c85bc82df 0x2bc608b83028a4f) (w 0x4541804af38236 0xb745184115860e 0x28c6300870885bb 0xdb257ac4710ba5)) (q (w 0xebe1d78af7861e 0x19c257cc4eb0e39 0x1b441fc46718be6 0x2bee29886148da3) (w 0x1a0257ec51b116d 0x24241814681921e 0xb9c1574aff8b2a 0xec424e4b0183be))) (q (q (w 0x77e0ef82ae9607 0x12ba582c53b0bc9 0x9c43b14b07831a 0x2c2e161825c9613) (w 0x2b9c586c02b005a 0x2c4615889a8961f 0x2b522b3c5670611 0x99a56ac02b005a)) (q (w 0x8441804b1384f6 0x6641374b158436 0xac416789a8962f 0x2c6e11681989633) (w 0x174a58ec2e50ba9 0x91a58fc5d50ae6 0x4b42e04b21844a 0x11bc2ea4b238256))))))) (q (q (q (q (q (q (w 0xf641fc4b258a9a 0x2ca622583f6964f 0x17642e94b2b87c2 0x2cbe16c860a965b) (w 0xd72598c2390f5d 0x11741fb4b33896e 0x24b605b892c966b 0x2cd259bc52b0b7d)) (q (w 0x1adc54a4b3587c2 0x2cee11785d09673 0x2c5a59ec0d304dd 0x1d2c006807901a6) (w 0x2c57786be962f 0x175235fc00f001a 0xb3c3b38b1700fe 0x52c38c8303047e))) (q (q (w 0x3c006800b0d9a 0x1c542ff849b08d6 0x1c0413e86eb0b22 0x1d8c3a586bf04fe) (w 0x2b54007800d0016 0x2b544da407f9612 0x1afc03f87728d7f 0x1bac2c887150bfe)) (q (w 0x1d3c13f827d0e02 0x3400587631612 0x2c3a03fc74b001e 0x1fc007800d0016) (w 0xe24264837080ff 0xc8c31086850922 0x2e40bf8a631116 0xfe44a5849d0176)))) (q (q (q (w 0x2c2439e8737003e 0x231c38589130e26 0x1c4445087091222 0x3400586cd0b22) (w 0x1fc3ab83d9001e 0x8ec0b881aa803f 0x1d8c13e874a8477 0x3c006870686e3)) (q (w 0x9fc3a543898016 0x15d42e743f98ec6 0xd6c1af84c50afa 0x112c3b9801f065a) (w 0xbc014844908aa 0xdc437584150936 0x1d5c1c483f90e02 0x3c005800d00fe))) (q (q (w 0xfd450b8480803f 0x1bac20a814b003e 0x1c4c48886cb06e2 0xfe438085910e12) (w 0xbc014838907b2 0x1d5c007800d0016 0x2dc137401f80fe 0x112c1fa402982f6)) (q (w 0x9ec00f402f87c2 0x35a00fc7630e96 0xae42d6407f8272 0x2c573437189fa) (w 0x17421c4c00f001a 0x150458c83f98bb2 0x1c542ff801f0ebe 0x1d2c13f87010b32))))) (q (q (q (q (w 0x3c006800b0ec6 0xac016825d1612 0x8fc3b987670712 0x17fc181830905aa) (w 0x9ec36685990e2a 0x34005827f0e02 0x1d3c56a8b09001e 0x1d8c3a58389161a)) (q (w 0x9f43a1400b8296 0x2e3a587630016 0x225a006c0d304d1 0x7e0b8800f82da) (w 0x2ec1fb812d01b9 0x5fc543849e8057 0x6ac0fa85ec805b 0x3a1c4ca631116))) (q (q (w 0xe22007c4930e2e 0xb600f800f005a 0xe2623282d90b89 0xf401f88bd0e09) (w 0xa240bc45758016 0x1baa310c25904ba 0x9c413b82590166 0x8fc55a86ea8d7f)) (q (w 0x9ac36682cf04fa 0xfc01e86d504de 0x140400e87050016 0x1afc2cc87150bfe) (w 0x1c0435d88930596 0x4322bac00b0aea 0x9dc57146bf823e 0x1cf610282468e6f)))) (q (q (q (w 0x16f23a1ca310b21 0x2afc388474b88ba 0x1ab635683f48e9f 0x1823abc00b1125) (w 0x2c28640618016 0x1d7e0058a068a1b 0x22e23b1c00b1471 0x2c02047678016)) (q (w 0x1dce00587a68083 0x1da01fc00b007d 0x2c01e40778016 0x1ce0058072807b) (w 0x1d23adc00b0eb5 0x2c54640758016 0x224e0058a788f4f 0xbca45cc00b1515))) (q (q (w 0x2c56142f38016 0x2e0058ad09297 0x281e2db82b10611 0x182a50bc30d1559) (w 0x272c1814a31847a 0x52c2cc87150bfe 0x443754a3984ee 0x1bae3d98013002a)) (q (w 0x2622531cad90845 0x184253cc5931146 0x1262543c7410f62 0x222a24cc027004a) (w 0x16fc4808b23042a 0x2a3623e8afe9517 0x4c00880150e09 0x28143ab4aad8f76)))))) (q (q (q (q (q (w 0x16c4163850c940b 0x9343364abf8b6a 0xf9e1f383e89587 0x8fc2c988d30ad5) (w 0x234e1098aba87d3 0x18255dc20b00c1 0x2aea568c2bf0582 0x2aee12d8257024a)) (q (w 0x2b561358b1b04d1 0xaa256cc4e50995 0xa0c2d24ae38586 0x10ac21087ca95cf) (w 0x2c261e7848095df 0x17b4354888b1646 0x138c2c14b0d80a6 0x9462f88250961f))) (q (q (w 0x109a2d3c9910b4d 0x28435d49918216 0x1f2c1c084230916 0x1014227896d063a) (w 0x112422a87c70806 0x1bc036807100b2 0x2c664f285bc962f 0xd6c252832d13c5)) (q (w 0x278e048808b06c6 0x2c6259fc3190655 0x2c5c4f188a10e5e 0x2d060b5898c93c7) (w 0x278c3f185d71335 0x278e02c8b3f0b4e 0x278c3eb85dd1335 0x274a2d3c7c30b4e)))) (q (q (q (w 0x1f7a4cdc7d305fe 0x10342d349d39316 0x1c8c4ca89d293c7 0xac425f899b0c2e) (w 0x1f4c28980550c42 0x15c02c8483090e 0x278c3e385610b4e 0xcb459f835c897f)) (q (w 0x2c6439689b3127a 0x166c2eb87e308aa 0x169c048808b00b2 0x278c3e384bf0f9e) (w 0x130c14481c69337 0x24d42f4817b0f6e 0x1cb439789b30dee 0x23c04589e513ae))) (q (q (w 0x16c427184bf0f9e 0x266c2da82c30f7e 0x2842618ad493a7 0x9fc23b85a5084e) (w 0x1f8c4f785d105de 0x122c244857513a6 0x144c26b84d50586 0x1644cd85b10b6a)) (q (w 0x1bc036805700e2 0x12fe25f89e30ac2 0x1356491831d06b9 0x25fa25fc4bf1389) (w 0x23c02b80590b0e 0x25b42de40578122 0x145c24986cf11ae 0x15c1c085890fc6))))) (q (q (q (q (w 0x12c43e982ff117e 0x1c402c8483090a 0x15e25f87d70b4e 0x2cfc20684bd09a9) (w 0x169c048808b00b2 0x15e02b84bf0fae 0xf3a25fc42f0f95 0x13ac24944d58d4e)) (q (w 0x162608582ac8b0f 0x169e2c888a30929 0x158c2db82b10601 0x28c418048bf89c6) (w 0x95c3d982b10056 0x2941f7838f015e 0xf643bb80810e76 0x1aec12d87c315e6))) (q (q (w 0x256429282cf0912 0x6dc0dd87d704d2 0x127c0cc819d0982 0x126c037817b02ce) (w 0x243c38588dd1226 0x231c38a85ff0e26 0x22841ec87091222 0x1f6c3e185910e22)) (q (w 0xa1c20a402b80ae 0x23c04581bf00ae 0x1edc579801e836f 0x20439d82cf036e) (w 0x1f0c19183250eee 0x122435d809302d6 0x1eea0dbc2ff0916 0x124c0db81bb84de)))) (q (q (q (w 0x17fc38589130922 0x15c3ed85910e2a 0x248e0fa8300836f 0x17ba4bfc0af01dd) (w 0x20439d860d1586 0x164438583d90eee 0x1efc02b87db0f8e 0x1f7c27185b70586)) (q (w 0x1f0c19183251346 0x6ee16781ba9337 0xf644cd824f0cd9 0xc040fa870b15e6) (w 0x17fc16187bf0376 0x1f0c3e385910e2a 0x16dc15880570fb6 0x6dc4d187df09c6))) (q (q (w 0x127c0a981728f7f 0x1ba427f88bf047e 0x183402984c70c8a 0x1efc2d3839105fe) (w 0x6ec579830103ea 0x6dc27185b70562 0x1f7c040873b0056 0x17fc38888a11346)) (q (w 0x1f6c3e385910e2a 0x25fc3d9402b80ae 0x256424486bb04ee 0x59c58d84c10fae) (w 0x9c43dd826b04d2 0x126c046808b0056 0x1f6c2c8870b1226 0xc741a3402b80ae))))))))) (q (q (q (q (q (q (q (q (w 0x175449a87e2836f 0x145c26082650fae 0x59c24f8199033a 0x1ba624d806f02f6) (w 0x26ea3dfc5d9138d 0x1efc2d884e30a02 0x1c2c48989a30fbe 0x1efe02b87db0b22)) (q (w 0x22fe3e183d91651 0x1f2c4bfc0a10845 0x122c45f84890d76 0x11243df87d712b2) (w 0xd6c01580b707ee 0x22c037806d06ba 0xf6402c8b3f0122 0x1c24488870b1226))) (q (q (w 0x1f6c3e187c70b22 0x1c424d81b700ae 0x70c54c87b68057 0x22c040873b02d6) (w 0x5ec3e18777011e 0x256424586ba8387 0x160c06087d70126 0x18b40e189c109c6)) (q (w 0x145c1da821d0c32 0xc741a7849d0942 0x4cc202840b065a 0x2440478081016e) (w 0x112401583f10eee 0x1c44450870b1226 0x4ce02b87db0b22 0x20439d84f914e5)))) (q (q (q (w 0x9dc4d441c38f86 0x1f5c4c787e30b76 0x1f6c20787b30386 0x138c2db82b100ae) (w 0x119a0e1c9a30fbe 0x70c58b84678856 0x204445860f0d86 0xed41f887c30eee)) (q (w 0x1f5c2b183048c1f 0x138c2db82b1131e 0x1f8a2b1c9a30fbe 0x4d4096856308b6) (w 0xc0a2b1c21d0c1e 0x1f6c09a812d04ee 0x1f7c2db82b100ae 0x52c06d412d9346))) (q (q (w 0x5fc0048045014e 0x1ecc09686190302 0x1a6434a840f0c0e 0xcb41d883370806) (w 0x20439d8563093a 0x112401583f10eee 0x1c4c48787111142 0x4cc2c887150bfe)) (q (w 0x138c3e185a70646 0x36e02b87db1382 0xcdc20181c30d25 0x128424f832d0762) (w 0x169c4e0832301b6 0x2284224802b07e2 0x164438a85ff0e22 0x36e02b87db0f86))))) (q (q (q (q (w 0x4b4445853708cd 0x103c0e187b30d82 0x158c250832d0806 0xac1f887770102) (w 0x17fc38888a10892 0x1f6c3e185910e2a 0x4ce1da84e300ae 0x1aec0e1c0d10f75)) (q (w 0x100c17f848b0912 0x4cc24e832d0816 0x1c4445084490056 0x36c02b87db0b22) (w 0x122404986ba8267 0x1a4c17f85eb0916 0xec419b81530806 0x1cec24e849f065a))) (q (q (w 0x112401583f10eee 0x158e26b842088cf 0x1864228812d0f96 0x1a4c19b84a1043a) (w 0x1aec04985eb0bde 0xbfc3d9848b0912 0x1b439d8071081e 0xfc43bb808100de)) (q (w 0x1c542ff84490056 0x1c444508467076a 0x6fc13187ba825b 0x173c2ea85d9098a) (w 0x2c5c20287e30dd2 0x244047808b06c6 0x16459f89a30fbe 0x112401580570936)))) (q (q (q (w 0x70c205408f8a2e 0x54c35d84a1065a 0xbfc096848b0912 0x12441918467011e) (w 0xac06d816b0266 0x228438589130892 0x1f6c3e185910e22 0x10ac3e5408f80ae)) (q (w 0x1c4050842301b7 0x4b63e1806f00da 0x1aec245838115dd 0x1bc036807100b2) (w 0x101418e812d0f86 0x60a096c02b0806 0x13142f5819f0c9a 0x123435d85010126))) (q (q (w 0x268c3ef87770e76 0x1244191821d0936 0x244c271849302a6 0x1f6c3e185910e16) (w 0x11ac06d413380ae 0x122c3e9852b0fc6 0x1bc03680710266 0xc741b187c30056)) (q (w 0xcb4250849d025a 0x2cfc048808b06b6 0x164438888a100b2 0x3c2036c0570fb6) (w 0x23404580f504a6 0x52c0dd830280df 0x26c43d982b104e2 0x5ec03685b700de)))))) (q (q (q (q (q (w 0xd6c19684010942 0x268c3ef80910116 0x4b40158059167e 0x1c542ff87111142) (w 0x1b602b87db0b22 0x1be12d809d0ebd 0xb5c16c81f51485 0x16dc15883030612)) (q (w 0x1ddc040873b09c6 0x9dc0a587150bfe 0x1b2c21f840f0f66 0x164438488d70e26) (w 0xac4d187df0f86 0x36e02b87db00da 0x1814049800f0089 0x122c244860d0d76))) (q (q (w 0xfb417f897d01c6 0x36c24884930646 0x1ecc0a582770876 0x20439d843f081e) (w 0x1c2c489802b0eee 0x1c542ff8713121e 0x1f6c3e1806d0b22 0x181402240db80ae)) (q (w 0x25f41f6860d01c6 0x10fc0a58277001e 0x12243d986bb0126 0xc8c17f840f0916) (w 0x1cec2488493064a 0x244c01587770102 0x17fc389890f0e16 0x1f0c03685910e2a)))) (q (q (q (w 0x1202022c0570fb6 0x103c01540818ace 0x9dc040402b80da 0x1f5c01587b30296) (w 0x138c2db898f0562 0x17fc06d87e3008a 0x164438987150d96 0x1f7c02b87db011e)) (q (w 0x228c4ac402b9346 0x12cc13c87d70b32 0xd044c2835d0f6e 0x24404580d9082a) (w 0x16459f80570fb6 0x11601587cf0906 0x1f6c036c4e51381 0x120c17f87d300ae))) (q (q (w 0x1eea047c02b0f9e 0x22c13880ef0186 0xac3e788ab011a 0x31435987c6811b) (w 0x1f0c02b87db016e 0x36e01587cf1156 0xf6425985f707e9 0x1f0c048808b0f8e)) (q (w 0x1c244888059167e 0x23c3eb808d0b2a 0x120c02a80450f66 0x15c3ed802b0f9e) (w 0x15404680db12c2 0x1ecc01587cf0906 0x23c4fb4045808a 0x1f7c022844912da))))) (q (q (q (q (w 0x120c24283811346 0x164038802b0f9e 0xd8c252835a808b 0x16459f80910116) (w 0xae022802b0f9e 0x25c416b82d915f5 0x18e2022c5c10b7a 0x8fc18440558586)) (q (w 0x1661be842080af 0x15a2038c51b13ad 0x16fa045c3a7076a 0x118a046c2d70a6e) (w 0x2a6a047c91111ae 0x11941fb4091876a 0x22f417b40db8176 0x3d611c8a3081df))) (q (q (w 0x432096c13107ed 0x103446d4133802e 0x104448241bb8986 0x9e628085b08387) (w 0xbfe28d8a3d0bd1 0xd8e39686b714fd 0x164a1d3c4f912e1 0x57c0bc446384ea)) (q (w 0x119e0b5825688cb 0x13ac4ca8b410925 0x159e16c85c0894b 0x116c30c45f788b6) (w 0x9f413446078bde 0x18b60f982408c1f 0x1aee0fa81f90611 0x1712360c2d9125d)))) (q (q (q (w 0x5ac4e046c3937e 0x127a39dc4e50dd3 0x1dde29b85bf0436 0x5ca3d9c1530925) (w 0xa2449c47b78c86 0x1efe2ff8ab48f77 0xc0c18482130481 0x1f1e0c482668f87)) (q (w 0x16da338c6710579 0x5840bc47cb8586 0x1f4e22c89488f9f 0x1d7c037801715a9) (w 0x32c13e826a8faf 0x1f7e462892e8fb7 0x214a3f1c2e504cd 0x22ae422887f152a))) (q (q (w 0x2492449c0131125 0x28403f48bf8056 0x4400a86e680ff 0x2b1a373c02b0026) (w 0xe456249258142 0x25661888a449273 0x2b4a4b0c75d14d1 0x9400f496d8072)) (q (w 0x155403e8556803f 0xac08e80608aab 0x224e01588928aaf 0x4fc1ca4985845e) (w 0x266e11281c6872b 0xd7c1b083990655 0x5400887029347 0x15624d4c02b0026))))))) (q (q (q (q (q (q (w 0x153c2e849b18462 0x11cc2a685ce9377 0x26ee17589ba938b 0x53c090804701e5) (w 0x62c13340f3829a 0x271e4b48420829f 0xe4e1db839307ad 0x8d40e049d38842)) (q (w 0x444a549e382f6 0xe542e749e58056 0x4321cac02b0ba6 0x18dc3cb49f78142) (w 0xd94459463795da 0x19b439585c69463 0x28f60a387ae8b8f 0x290e0838a1100e5))) (q (q (w 0x1052522c5470b9d 0xd641ae8a69808e 0x187e474861e9533 0x5cc0c1864b0c81) (w 0x2b0e08182ac9537 0x27da562c1431405 0x154c2ea49f78272 0x2b4e068826e958f)) (q (w 0x28160158a050b61 0x1384245822903c5 0x4400a86c495df 0x2aa2362c02b0026) (w 0x542ba4aa9847a 0x24d22bac02b0022 0x127a361c5210d86 0x35258bc5c5137e)))) (q (q (q (w 0xefc2104b19813a 0xac00a8a9c9637 0x1841bb8424953b 0xac16382c5054a) (w 0x102c20780d49653 0x104c0244b418806 0xac25b835d06b2 0x82c104825e9687)) (q (w 0x2b460158ad0968b 0x2d1e2e8898504dd 0xac237847113f9 0xac00a85fa93fb) (w 0x2d26104825c8bf7 0x2d2e24384850e01 0x1bf25a6c50109c1 0x10425746fd8502))) (q (q (w 0x224c00880150026 0xcfc2574b4f8056 0x2d4e259854316a3 0x1823abc02b0ead) (w 0xac02440618056 0x22be01588ae8093 0x1d8a286c02b0a19 0xac00a47638056)) (q (w 0x460158010802b 0x1e9a009c02b0025 0xac45c47a78056 0xbce01582f29173) (w 0x2a4a5c02b1295 0xac55f400b8056 0xae0158aba957f 0x275a55dc27104b5))))) (q (q (q (q (w 0x7e44914b5591b2 0x16fc48086ec9247 0x2d5e13a88028ddb 0x2d6655f85790f95) (w 0x182a5adc5d9157d 0xb140304b5d86ce 0x4ec0874b5f858e 0x154c2e84b61855a)) (q (w 0x2d96285800a96c7 0x2ad25b3c5b50b62 0x13944264b69847e 0x14ac2fc899296d7) (w 0x2db613b87f28bf3 0x28da5b7c2770fcd 0x104c0d74a37858a 0x40c1bb8060835f))) (q (q (w 0x8325b8c4230842 0x8325b9c57f0af2 0xdec5b982490a1e 0x1f403d8061021e) (w 0x9260c7826a841b 0x1f2c12c80b30a19 0x151c4f2450f8586 0x16425b9ca010ba2)) (q (w 0x2bea368c3d90da2 0x5a40f14afb8a66 0xbac1334b7589c2 0x12ba5bcc19516ef) (w 0x16c0bc4b7b8976 0x2dfe3af8b7d816a 0x2e0624384850079 0x91a5c1c27b029d)))) (q (q (q (w 0x91e0e381c50406 0x174a483c90716d1 0xad43d74b858bca 0x2e2604a80c0970f) (w 0x22e60ca88b90815 0x5400880130e1d 0xd1400880408e1f 0x8fc2884b8b8686)) (q (w 0x2e3613d8a128a23 0x11d406984ad0815 0x2e3e068840a895b 0x2e4600880150dfd) (w 0x18325c9c0d11701 0xbb459e4b958d2a 0x9bc5698b80967b 0x2e3c2398010972f))) (q (q (w 0x2d462a88b509733 0x33617680cd04dd 0x2e665c784751731 0x2d4251ac1691469) (w 0xbb400a4b9b8976 0x62c1374b9d85d6 0x1f0e33287c2973f 0x2b4a5d0c54907f1)) (q (w 0x2e5a5d1c011032a 0x11cc4494b97832a 0x2e9e2ec8b66974b 0x2e925d4cb8111a1) (w 0x25a41ae4ba588ea 0x2dee1a08b7a9757 0x3f252fc27514bd 0x28f418340f981f2)))))) (q (q (q (q (q (w 0xb7e33a82de81fb 0x108a33ac24f0c01 0x4c5c84bad8212 0x2ebe297849e9723) (w 0x233424f4bb182fe 0x4fc09c82ae919b 0x2b0e5688ac29767 0x173a163c2c700c1)) (q (w 0x17942378421077e 0x109415285b6976b 0xdcc5af85b6976f 0x130c1064bb7976e) (w 0xdcc1df81630b9e 0xa9c15281030842 0x2edc5da801714c6 0x2624426420d88de))) (q (q (w 0xa1c05a4bb5909e 0x58c00b825704ba 0x109c1528487098a 0x2ee62f185b0976f) (w 0xcac4b4805d176d 0x251c2484bb78036 0x11544284bbb8b82 0x122c2aa83c6977b)) (q (w 0x2f0621e8842977f 0x18ca5e1c43d108d 0x2f0a5e2c59111b2 0x11243bc82cf1776) (w 0x12444a386329777 0x21fc429887109ca 0x11a45dd87cb10ee 0x122c1a484b7177e)))) (q (q (q (w 0xc8419589690732 0x8365db820d0036 0x21e443285f910d9 0x2eee52b8b68976f) (w 0x2efe43c8455109d 0x214a5e3c4551095 0x95a5e4c87f08aa 0x9144e74bcb8512)) (q (w 0xf1403e87cb139f 0xe64260888f138e 0x6c195896900be 0x83610684bd041a) (w 0x1e4a011c02310dd 0x21fc2c887939146 0x251c3bf48a390fa 0x21bc433887b166e))) (q (q (w 0xbd42378424928f 0xcac4b4805d021a 0x1f403d801b002e 0xf64413420d841a) (w 0xf644274bcd9052 0x26244384bcf9082 0x2f4e3bc849097a3 0x2f4c5e8cbd110ed)) (q (w 0x169a5eac91317a7 0x4740864bd782d6 0x2f6e17c883097b3 0x2f7603d807d05e9) (w 0x2f7e17682eb0025 0x109239fc0170e7d 0x1cfc5f0c1430276 0x2044231887c8e7f))))) (q (q (q (q (w 0x185c46b87110b82 0x2f8e22484950d9e 0x1cfa4a3c94710f9 0x6c195896900ba) (w 0x2efc2908bc68037 0x204239fc5c10b7e 0x1e4e43f879308c6 0x1cb448588810b25)) (q (w 0x109c15287930b82 0x251c2248be302d6 0x6fa5f1c2cf0916 0x242c2c9827117ae) (w 0x2f8c41285c10e5a 0x122c22482cf128e 0x16dc1528426928f 0x2f8e5b7859297af))) (q (q (w 0xb9c45f87cb128d 0x50c00982e1044a 0x21c42728876928f 0x1b4c5e94be58ef2) (w 0x112441285c10e5a 0x121c4a384bd0f96 0x50c00982e705c2 0x25a424583570842)) (q (w 0x6c10682cf0642 0xb9c17480128037 0x251e52b8a9e841b 0xb3254fc59d0e8d) (w 0x21d25e9c05d00be 0x10f443f4be785f2 0x11e25f5c84717d3 0x1de42d64bed880e)))) (q (q (q (w 0x12f42e585de8ef3 0x89411883530b0a 0x2fc65e0887a97df 0x2fc42c88bd50e15) (w 0x1d25f9c32117ab 0x12dc3418bf58632 0x27c5ec4bf397e6 0x10845f78bf297b3)) (q (w 0x16c25f7c9690036 0x47c2db4bf38b96 0x2fde23c840713ee 0x2fe6439898910f1) (w 0xd5403e834917ed 0x109c5f7842117e6 0x21ea5f7c07912d2 0x16445f84bf3887a))) (q (q (w 0x1704396890b17ef 0xcaa451c4491146 0x1ce600a80110e72 0x25a44478bfb884e) (w 0x2fbc4b48be105ea 0x109c0858bf497df 0x2ff65f789690036 0x2f84172888f1559)) (q (w 0x228c2104bff92d2 0x2ffc4b482cf0642 0xc6425b848c9147 0x4400e48a39146) (w 0x2fbc00d88a297ff 0x2fbc4b48bd717fa 0x2f5e14382589147 0x20bc4198a791061)))))))) (q (q (q (q (q (q (q (w 0x21c4295886897df 0x300605080d697fb 0x1dca4a3c9470f2d 0x300e23480150022) (w 0x1d02602c07d05dd 0x148441840218042 0xef44c84741905a 0x254c37f4c078022)) (q (w 0x26fc59b46ff8e02 0x8c40ec8aee9813 0x2fee4b48bfa83b3 0xf1459f805f15dd) (w 0x2f840ec8bfb0842 0x2f9c4334aef92d2 0x228a5f3c87d10f6 0xa9c2134aef95de))) (q (q (w 0x12dc2ae42a789c2 0x112403b86ff097a 0xa9c2e683c5002a 0x2f844c8842117ea) (w 0x228c00d82cf12d2 0x2b4412e401b95de 0x1736341810c8abb 0x97237fc5e11239)) (q (w 0x1ca101c203040a 0x9f412d48a38916 0x241e13b890695df 0x2d25f0c27b04b5) (w 0x2fd612e825704fa 0x302e42283d910a5 0x100a606c13f13c9 0x153451d4c0f88d6)))) (q (q (q (w 0x4c6014a3b88de 0xb9c23780149807 0x25564aa80769823 0x304e432852b10d9) (w 0x304c290851b10c5 0x79c25382329827 0x305621e883e83cf 0x1736213805d0b99)) (q (w 0x15242e8857f0465 0x12340b4801302ce 0x305e16a882e8aff 0x124260cc2d51069) (w 0xf144e747ab8f56 0x9ba60dc47900fa 0x252e008894b1126 0x1eaa60ec19504dd))) (q (q (w 0x164c411870b1226 0x1e4e3c9887c8f57 0x1e0a253c4a704dd 0x30862138c1f8d06) (w 0x1a0a611c13d17b1 0x109c02e87830966 0x30964e3832b12d2 0x1ec03c855f139d)) (q (w 0x213460b892e8abf 0x30a64fb826e984f 0x2fec2708427044e 0x2f6412e4c2b92d2) (w 0x17c5e9842702f2 0x30b6245832b12d2 0x309458f84710982 0x6c58f4c2f8036))))) (q (q (q (q (w 0x108461184269863 0x30b66168c249847 0x1e4195805f139d 0x30be6168353185e) (w 0x30b461784dd1549 0xfe2616c4c1184a 0x1f45f643f98a76 0x2a945ba87830142)) (q (w 0x17402f8421084e 0x9e42b9832b12d2 0xd5400d8c2d07f2 0x174213ccc250692) (w 0x2aec3d543f98bca 0x5c25381791042 0x109c611878313ee 0x25a402e805f0842))) (q (q (w 0x6c26283210656 0x308421044a784f2 0xcac4b4805d0976 0x2aee0bb82568f57) (w 0x3002253c7ab094d 0x62c133826f0502 0x120c26247ab9296 0x1ca4a5c4a704f2)) (q (w 0x274400e4bed820e 0x257c00889a90026 0xfe62a783f892bf 0x11c41fc895f13f9) (w 0xd2400d83211476 0x271c13c84a706a6 0x138403e81e287f3 0x5c203876f08f2)))) (q (q (q (w 0x109c55289f70f06 0xcac4b4805d00be 0x206c290881e83c7 0x271c1fc81e28edf) (w 0x252c25d83550692 0x79a1fcc4a704f2 0x12ec2a9824b090e 0x109c195873900be)) (q (w 0x9e400d846f062e 0x9e45dc41e7938e 0x17320f3c1e707f2 0x79e0f3832b12d2) (w 0x79a253c28f0e69 0x52c04045cd8906 0x2dbc40f87e70922 0x17fc365870b1226))) (q (q (w 0x20842c887130e2a 0x16dc158814d01e2 0x11bc5fd854f1856 0x308c4fb844903c6) (w 0x25a402e8421084e 0xf2078c3210656 0xd240784739813a 0x6c2e6835506ae)) (q (w 0x3c60f383f904f2 0xddc0f3c00b0b6d 0x2a9403d831704f3 0x256a078c3f901e2) (w 0x10f441c43578232 0x17362388c3087f3 0x95a3c1c057100d 0x1154414494b84f6)))))) (q (q (q (q (q (w 0x1dbe3b785bc93a3 0x109251dca91108d 0x2ef443e44258272 0x10960a084249523) (w 0x209a5dcc2d51059 0xf25dec835087a 0x27dc2114bfb8142 0x3096273856a9803)) (q (w 0x9b2615c52b1771 0x305a136c89313ca 0x21c2615c5c11856 0x4c44454c2d982a) (w 0x30c629089d6985f 0x97412b828b0169 0x30d621e88689867 0x214a61bc43d10ed))) (q (q (w 0x30d441e4c3987f2 0x9740b186209877 0x25a45e9805f1846 0x1cd261ec0f10656) (w 0x30fe13f825b02c6 0x30f661e898b01e1 0x108421381e3183d 0x1741a48969187a)) (q (w 0x12dc25e83550656 0x1f43b540f181e2 0xd2654a884a83c7 0x182a1aac2751229) (w 0x118c404476b8eee 0x1cc4af4c1f90de 0x1c06380807500ee 0xc84380848b17a9)))) (q (q (q (w 0x3c43e589691322 0x257e56e87068e03 0x122c44785cd0afd 0x1f2c4c8870112be) (w 0x15fe00d80f112d2 0x1f2c2af8c1b0841 0xcac4af805f0916 0xd522afc7cb1322)) (q (w 0x21ec40788690a56 0x17364d3877e86ab 0xac43c98c2d06aa 0x11a400981dd0552) (w 0x157c2108aa50892 0x13044af848b0afe 0x25a44c883210e02 0x3c43e583530036))) (q (q (w 0xd56243895e86a7 0x25a44c887cb06a6 0x23a43bc435381e2 0xaa40b08c328abf) (w 0x21dc53388708aff 0x1bcc3bc880f10d2 0x124430b89130e46 0x122c2bf82b117ca)) (q (w 0x12f426184b712be 0xc84195805d06a6 0x6c4b489910f96 0x784157401b81e2) (w 0x21b402b880881e3 0xd4e37084cc80af 0x28ba2bfcc371081 0x23da380c4e71162))))) (q (q (q (q (w 0x21ea3c9c6090a36 0x16f22e6c86f0b9a 0xf6446148b19826 0x201c295880891ef) (w 0x107e20f89e6934f 0x1e4a4f3c5db1401 0xf142c24a0189ca 0x30ac2de4a2f8772)) (q (w 0x16f4295881c95bb 0x306e21e881497ab 0x203a615c3c50ab5 0xc6400d4c3d8bd2) (w 0x10401e84088037 0x31065688c328813 0x10a2621c2d51049 0x311e00a8c458212))) (q (q (w 0x312643389ab10dd 0x792625c8d9166d 0x313615582ad0452 0x1da627c3790029) (w 0x442fd4c5186f2 0x40c1ba80608bf7 0x4a629c4230842 0x315615782330212)) (q (w 0x315e17182e10025 0x223a522c46f1489 0x301c44e488f98a2 0xafc0858bf4980f) (w 0x226a628c05b03fe 0x304c2df4c599142 0x102c1a7840498b7 0x1bd44d989aa869f)))) (q (q (q (w 0xf262ec08b0762 0xadc2884c5f8186 0x3186372872e8a23 0x1f92631c9d7104d) (w 0x21b2632c27504ee 0x1082633c8651326 0x2b32518c6e11462 0xdb426584d309de)) (q (w 0x1a1432d861d000a 0xa4c4ca8c18800b 0xc4c19b461d8522 0x29da189c3b107e6) (w 0x16002805103aa 0x1a54189866d0c3a 0xdc49c86190cb6 0x4d41d886e111d2))) (q (q (w 0xfcc51887dc87e7 0x5fc48a8449082e 0x1c2c29588cd02fa 0x2cdc38888a11356) (w 0xfce2c9870911ae 0x275c18980050cd9 0x24e430c865b0d2a 0x5f40bf80370a56)) (q (w 0x2cdc09a83b10dc2 0x9f40718a86800b 0x2c2c12b8673014a 0x5ac15882bd0f7a) (w 0x1ee4544830913ae 0x2140278083010e 0x16ac002804d0096 0x243c2ff89ab07e6))))))) (q (q (q (q (q (q (w 0x1c5447888a111ae 0x1c2c38887090e26 0x105c2c988cd122a 0x23a425240058a56) (w 0x9d400242bd9226 0xc4c0ad866c800b 0x186432886950306 0xec416b813500d6)) (q (w 0x228446b89ab166e 0x233438587110e12 0x200a189c52b0b26 0x264c0bd87db08aa) (w 0x1f942c887111142 0x1e0418982770ffa 0x14ac00286db0f6a 0xc4e1d68af6800b))) (q (q (w 0x134429982b703a9 0x197435183131166 0xe3c08d861100a6 0x1dfc4ca81f702da) (w 0x244c47486e10b0e 0xfce275875d0f9a 0x23e4081850d0f95 0x2a12252c2cf1772)) (q (w 0x1f34277861d88b6 0x14cc480875d0f32 0xc8c30346738b7e 0x1d743cc87cd0922) (w 0x40c21146079202 0x93c41682c317ea 0x181c0b583df0cda 0x112433986830926)))) (q (q (q (w 0x206c2df85331226 0x1c2446b84a5107a 0x29ca303c5910e16 0x222c0b6849309de) (w 0x14cc41e845b0c0e 0x21a425285bf1202 0x1c2448983f311ae 0x1f3420b85910e16)) (q (w 0x1121f9c75d0f32 0x5c41c7811b112a 0x23a42c3877f132a 0x1d743cc87cd1226) (w 0x21a42528a6c808b 0x201c1f98957008a 0x13ec2484005800a 0x1c640214045864a))) (q (q (w 0x7d40fc86050366 0x187430c871702e2 0x9d422d845905ae 0xfce491871683eb) (w 0x7d42df8537150a 0x129613a845b08b2 0x235c30b85ff107e 0x1c44384871511e2)) (q (w 0x1d843ce87d10b22 0x181e002880910c6 0x1f3a339c447165d 0x29f4445469583fa) (w 0x17b236dc5ed0ce2 0x110458648b38886 0x244c3658aa10886 0x1e743e8870b0e26))))) (q (q (q (q (w 0x16f429b89490ec2 0x1c2446b887110c6 0x1e5c3e5882e92af 0x235c4ab8b670af2) (w 0x20243038c1f0e12 0xe7a002c561000a 0xdc250460786ee 0xe3c24849578072)) (q (w 0x2bc2536c91309f6 0x29de38a85ff0576 0x124253ec1db00c1 0x211419283918722) (w 0x1c2c48983f2950f 0x9721f9c7150bfe 0xaac0ed81790aae 0x306456882a9143a))) (q (q (w 0x14dc24f4a1d859e 0x22cc4454af182fe 0x2c3622c845b1167 0x22845788957127e) (w 0x244c5508a6d0e22 0x10f43e04b2f8e16 0x12944224b2f965e 0x235c4788b2f0fba)) (q (w 0x24fc38a85ff0e12 0x22844ab870b1226 0x116430e44a58e22 0x1c2c489893f0c3b) (w 0x1c444508af112ae 0x12962528590965f 0x307e400843d101d 0x248a252cc3b094a)))) (q (q (q (w 0x1c542ff88f103ea 0x1c444508957127e 0x2cbc38589130e2e 0x2140438a0683eb) (w 0x1c542ff850103ea 0x16ec0d0830683eb 0xc9c186849d0942 0x17b424884930292)) (q (w 0x24fc38a85ff09fe 0x1a1c345870b1226 0x2bc44ab84591116 0x13fe22d87111142) (w 0x2dc2343c38303cd 0xb54413868b946e 0x1a1c27f4a07859e 0x131c2b08a0707e6))) (q (q (w 0x1f0428085ab0892 0x7d613a859303ea 0xb3c16a868b0ffd 0x162424586cc87e7) (w 0x2dc40ed82c50912 0x260c4918492858b 0x17fc38589130c3a 0x1f9227fc5910e2a)) (q (w 0x13fc13b87fd1566 0x1ffc1f989d70a6e 0x200c38488d7058a 0x1ed440084550b22) (w 0x11240fa87450f02 0x1bb411b865683eb 0x1a2c5dc42c588b6 0x112426382c5059e)))))) (q (q (q (q (q (w 0x235c2ff87990f9a 0x164413a87090e2a 0x158425281f5100e 0x29b433941f5800a) (w 0x25242e08a1d058b 0x244c49f870911ae 0x228457889570e16 0x40c53e43f38e22)) (q (w 0x2b44252c2ab0552 0xfcc5508a1c89ff 0x244c38488d70b82 0x88427043f38e16) (w 0xddc1ea89cf0b0a 0xfcc28b805f0a06 0x177c2318275122a 0x170416c88b287e7))) (q (q (w 0x21141b88a6d1292 0x255c5788a4d07e6 0x228446b86cb127e 0x1c24389891311d2) (w 0x14231870b0e22 0x1a941e743f383ea 0xfce1f98c1e8b0b 0xb1e2528a37058d)) (q (w 0x12961bb83d5073d 0x12722efc50103ce 0x6c2ef43a5874a 0x2a7230ec5010bbf) (w 0x18741f946578022 0xb3c27f43f3800a 0x1c2441688d70b82 0xe7a343c46314de)))) (q (q (q (w 0x140c1bb83d50036 0x7d41f988070d0e 0x21c1834005800a 0x1ddc58641f5810a) (w 0x29b445088d706e2 0x1c2c388870911d2 0x6ce02181b287e7 0xdc2343c50103cd)) (q (w 0x2fc2345caa11112 0xf3c0a246a5800a 0x14c2f686a91116 0x19ce16b8672828b) (w 0x1a922efc5df0d49 0xad44da46ed8f96 0x222c3fb85ed04e6 0x5ec548845b0fb6))) (q (q (w 0x31244c98bb10762 0x26cc0fd85ff133e 0x1cb439787330da6 0x1e943b489d71042) (w 0x219c437852b0fb2 0xec6419880d1086 0xcc41f781450155 0x230c12785ef0646)) (q (w 0x17cc3068a710c4e 0x15840fd843f12e2 0x1cbc3ec87a50ed2 0x1cc4365872d0d5e) (w 0x267c421852b0b7a 0x5f40bf88331086 0x3124369880d0bf2 0x14ac2de872d1366))))) (q (q (q (q (w 0x1bb41d8886f10ce 0x16d2002c0050bbe 0x15e4352850b0016 0x2b0c0304005800a) (w 0x177e03b83808763 0x1f0a352c8950f2d 0x7dc2d64117822e 0x1642376c4fd1382)) (q (w 0x130400247459896 0x1f0e1ec8814800b 0xaaa0ebc1d70551 0xb4c07f42298452) (w 0x554151c29d0546 0x2faa001c003049a 0xddc5684889800a 0x273e2bc85b69167))) (q (q (w 0x16d2503cb591111 0x287644489cf939e 0x19b4127824d1131 0x222a537c32307d6) (w 0x52c198830305a6 0x93c00f80ab062a 0x5b453883ef0cda 0x18343128a6f0b4e)) (q (w 0x2ec421f8a7312e2 0x1304408827503f6 0x23743d687710fc2 0x17fc38888a10e16) (w 0x21f442385910e2a 0x187443988370562 0x15f41cf83650706 0x281c285801b0b62)))) (q (q (q (w 0x2224005800510d6 0x19d444c4005943a 0xcc64b8831594e2 0x211230eca61064d) (w 0x96233ac84105f2 0xb12090c1210246 0x14dc3ea88770dda 0x23a42de85c10a42)) (q (w 0x235c4a48913127e 0x1644385870907e6 0xbe43ea87650f42 0xb3c58988228247) (w 0x5ec43b85210b7e 0x1c2445088d7126a 0x48c43b85910e22 0x13145f38c3b0cea))) (q (q (w 0x1d7a091cbeb000a 0x1a0c18e848d02c6 0x22fa162c27b0806 0x1f6c0d8846908da) (w 0x22a461043f394ca 0x16d450782c30016 0x178c50282f30b62 0x1d5a002c123000a)) (q (w 0x16dc5eb81238166 0x40c26d83b08ddb 0x2bdc34e864689b7 0x275c409469d82e6) (w 0x22260ed85888ebf 0x15aa4a7c94f0dc5 0x1bdc292849f0422 0x3141a74a079142)))))))))) (w 0x1026235840f0812 0x1c1a50ec41506b5 0xba410680150022 0x14c3))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,0x9d04680b403c01d809404601c),(2,0xfe07c03a41cc0db),(4,0x332042011004800c004),(5,16980213949),(6,0xd705f02e016e09f),(7,0x2c806c026010805201c009004000c004),(8,0x6702b813c093),(9,0x6702b814609e),(10,0x67030c15c09e),(13,0x7603a41b60c5),(14,0xf00610288124070),(15,0x26010805202500e0048020006),(16,0x8c0260070005),(17,0x1f00ea07301fc0f006f),(20,0x5f02dc04e017),(21,0x7683301700a4),(22,0x5982c8128033813809804201c00a403c01c009004000c004),(23,0xab016c0ae046),(24,0x610288124007),(29,0x610288124089),(30,0x61028812e092),(31,0x61029c144092),(32,0x638308144092),(33,17716936713),(34,0xb201f40aa04d),(36,11275534473),(41,0x33204c0160070020004),(42,16980074605),(43,0xa003c01d40a803500f0070020),(44,0x7583781b60c3),(48,13691617436),(53,0x32a04e0170078020006),(54,66528037658660),(55,0x5c0290130097),(56,0x17e03f81c40d603b),(57,0x61028813e092),(58,0x6102bc144092),(59,0x678308144092),(63,0x6b026c130097),(64,0xb005000e206d02f00f0070020),(69,0x17003881b00be04f),(70,0xbf01fc0ce02f),(71,0x19d03f815c0a404f),(72,0x156037815c0a404f),(75,0x11a02d0070036017),(77,0x6940a403200d0058028013),(85,0x11400e006002a012),(86,0x11402a007002a012),(90,85772108734610),(95,0x11600f006002e012),(96,0x11602b007802e012),(102,0xff05b829813e093),(106,0xb604f026012e092),(107,0xd604f026012e092),(109,0x2ac07f02b814803e019),(111,0x34203e01e00ec06401a),(119,0x3f81f20bf057029813c096),(120,0xeb05f02ec14609a),(121,0x1b00b8054828413c096),(122,0x71027013006201e00e004000c004),(124,0xb604c02100ec05802200d804000c004),(126,0x5000e205101f00e006002e016007000c004),(138,0x14001f00e006001d),(139,0xca05000e003c01c00b005001d),(144,12349350045),(145,0xfd07683ac132095),(150,0x2ac05e02b814807e01f),(151,0xd404e026012c08402c0110070024004),(153,0xba051827813809b),(162,0xb001c00bc04e02600b805801c00c804000c004),(166,10805821596),(167,0xbe05c02dc15e0a9),(183,0x63408402d012804800c004),(185,0x12401600a004a022),(188,94569275629730),(193,0x12601700a004e022),(194,0x9404980cc03801800b8052008),(195,0x3a01700af0548290146088),(203,0xb605702a014e0a2),(204,0xe605702a014e0a2),(205,0xe605b02a014e0a2),(206,0xe605b02b814e0a2),(214,8053252101),(215,17181909145),(216,0xd705f02e016e099),(217,0x4a021003801800a4048018),(219,0x73035819c0c7),(221,16711868585),(225,0x7c835c152099),(235,0xbe05e02ec15e0ad),(236,0x1d80eb06502fc1740af),(239,0xeb05f02ec15e09a),(241,0x7f037c1ac0af),(243,16980476108),(250,0xa000f8070011),(253,0x1a903580ec05a029),(255,0x5f02ec15a09a),(257,11879686292),(262,0xff06702fc1760a3),(276,0xbc05d82bc15609a),(285,0x12801c00b4052026),(288,0x26007001880b8058028),(290,97318457409704),(291,0x3c01d00b805702a414c088),(292,0xe705c02dc152096),(293,0x7802c41580a8),(296,0x108074033011004800c004),(310,0x19c0be05c02dc15c09e),(316,0xfd07603ac1b60cb),(326,0xf90548280132096),(337,0x13a08d016807803b01900a8038012),(339,0x3b81d80eb06d832817e0bb),(350,0xd082e00fa06b),(354,0x7503981bc0d806b82dc152098),(355,0x1fa0eb06d833017c0bb),(366,0xbf01fc07601f),(367,0x32807e01f80e805c01e),(376,0x7f02fc1740b6),(377,0x8003f41bc0db),(380,69827377897575),(383,0xfe07103601ac07c029),(393,0x29405f02d0130096045),(394,0xce86140aa04201d808800c004),(395,0x7503381960c5),(403,0x14402a013008a042),(405,13691822274),(408,0x6740aa04c02100ec05802200e004000c004),(411,0x14602b013808e042),(412,0x146033013808e042),(419,0xe606b033818e0c2),(420,0x5581cc0d603f81980aa016),(423,0x7483781ae096),(425,0x1a103701b00d602a),(426,0x7e039c184092),(427,0x7902a814808801d),(433,0x17f02f015c0aa016),(439,1785981),(440,25502392365),(452,0x17e03f81b80ae01f),(454,0xb0017809a020),(456,23891386436),(457,16107839691),(458,0x10007f837818e097),(466,0x166037019c0a204f),(467,0x6100e206d0260070020004),(468,0xbf01fc0a204f),(471,0x29406f02d0130096045),(472,0xdb06602ec1580aa),(486,0xb801c40dc04d),(487,0x150038014409c04c),(491,0x78034419c0cc),(499,0x31a05b029808800c004),(500,0xf207103701b0070029),(505,0x1b60d806b82e016e099),(508,14362320982),(516,0x3fc1d20db06b8308144099),(527,0x1d60df06d832c17c0bb),(530,0x6d832813e097),(559,0x17e03f81b80b604f),(561,25233924137),(562,94569275646117),(563,12617973797),(588,23891640325),(594,0x1e20ec075836c19a0c4),(595,0x1f00b60540288130094),(598,0x3fc1de0e706b82dc14e09f),(607,0xda06702b813c07d),(618,0x188038014409c04c),(621,0x3b41d60db06602ec15809d),(639,0xeb06d833017c0bb),(646,0x7e83c41da09c),(647,0xfd07882ec170099),(648,0xfa07103701b0076029),(659,0xbf01fc0e204f),(682,0xfe07803bc1d40e6),(683,0x6602b0136095),(686,0x6602ec148094),(687,0x1a107803a80fa03c),(689,0x7683ac1bc0db),(690,0x5000e206f02880f8070020),(691,0xbf01fc0bc01f),(698,0x3f41da0eb06702b814409e),(703,16913399920),(706,0x184038014409c04c),(707,0xb201f40d6024),(708,0xdb05e02ec154093),(710,28723265586),(723,8120729636),(737,0x17e03f81b80bc03b),(739,0xfe06e02f014807c032),(742,0x1f80f807501e008803c),(751,0x1d40cc0658308144092),(755,25233924121),(756,0x17003881b80d8029),(757,0x312042011004800c004),(758,0x31204c0160070020004),(759,0x31a042011004800c004),(760,0x322042011004800c004),(761,0x32204c0160070020004),(762,0x33204e0170078020006),(763,25636626463),(764,0x7f035819c0bc026),(765,0xf806702b813c078),(766,0x13c03e00f407402c),(767,3547457),(768,27716632626),(770,3252489),(771,0x1d80eb06d834019a0c4),(772,0x17e03f81c40d605e),(773,0x4e02600b805801e00e004000c004),(774,0x31804c0160070020004),(775,0x5f02dc132096),(776,0x32a04c0160070020004),(777,0x6840d803c01800b4054024),(778,0x30a04e0170078020006),(779,3481957),(780,0x31804e0170078020006),(781,0x18d01d00cc044012),(782,0x54027013008a0420170078020006),(783,0xd081f40e203b),(784,0xf905e02b0144094),(786,3252501),(788,3186967),(790,0x26007001e80c405c028),(793,0x17e03f81c40d6057),(794,3449113),(795,0x7f03e81b00bc03b),(796,16980082797),(797,3186971),(798,3219739),(801,3219749),(802,3252517),(804,3350821),(805,3186983),(807,3252519),(810,3449129),(811,0xce05702a013c028),(812,3186987),(813,3219755),(815,28454830130),(816,28253503538),(819,3514711),(820,3416379),(821,3416411),(822,27985068082),(824,0x3e013007a03a0160070020004),(825,0xfe07d02a813809803f016004000c004),(826,0xfc07801fc0ce054),(827,0x610288124005),(832,2629913),(833,15705358483),(834,3219787),(835,0x7e83c41d60cc),(837,8388976681),(838,3285317),(840,3187015),(842,11476992165),(843,3285319),(845,3187019),(846,0x5a027013009604501600a004a022),(848,0x610288124011),(850,69827109306427),(853,0x8003e416e099),(854,0xf205e02b814808c038),(855,3449173),(856,0x6c02a8148088014),(857,0xf205e02b8154070016),(859,3449175),(861,0x14003680e005a020),(863,0xbd05d0278136092),(864,0xbf01fc0ae01f),(865,0xfe071033817807c026),(866,0xce05d02b813c03a),(867,0xbf81780a0020),(869,3514721),(870,0xc20540288124028),(872,0x7902b815408c016),(873,3449189),(874,0x5b82a414c096),(875,0x1fc0e206e0360178076029),(877,0x14003e013809803e01d00e005c02c00e004000c004),(878,0xdc06702f015c0a4046),(879,3383659),(880,3416427),(882,3481963),(883,0xe606702b813c066),(884,11073953900),(885,0xce0570278130018),(886,0xfd07582f0152099),(891,3481969),(892,0xea061028812406a),(894,0x3601ae0b70548280132088),(895,0x1fc0fc07c83c01b00b7),(896,0xfa07103701ac07802a),(897,0xfc061028812407c),(898,0x6102d8144092),(899,0x610288124054),(902,2891897),(903,0xd606702b813c056),(907,0xb201b005a029),(908,0x14001e00c0052019),(909,3473529),(910,0x7d03c81b0078038),(911,0x7c839c170099),(915,3023205),(916,0x7d03881b8078030),(922,0x5c02a0144094),(923,66524614721561),(924,0x61028812e095),(925,90717830389867),(926,0x7802f41620ae),(927,0x5f81fc0f007303580fe03e),(928,0x1e00e605d01fc0de03a),(929,8120844338),(930,0x7f03c81ac0ce03e),(931,12617973923),(933,0x17e03f81b80b6057),(935,0x17903881b80d8050),(937,0xdf06b026012e092),(939,0x7e83b41d609c),(941,0x1fc0df06b0308144092),(943,0x17e05d02d80fe06e),(945,0x7883b41d609c),(947,0xd806b828812c092),(949,0xbf05980fe067027013005801e00e004000c004),(951,0x2fc0f007302d80fe05e),(953,0xd806b8308144092),(954,0x28007d01f00ec070019),(955,0x17e0b301fc0ce02f),(956,0x17c07803a80fa03c),(957,0xbe01f40d603b),(959,0xb201f40d6044),(961,0xa0039815007103300f0070020),(963,0x2d407103601ac0ce04a),(965,0xb503f81e00ea07301f80d804a),(967,0x2fc0f007502d80fe05e),(969,0xfe07103601ac0bc030),(971,0xbf01fc0bc03b),(973,0x17e05d02d80fe05e),(975,0x7503680fa06a),(977,0xe606f835818e0c2),(979,0x73836c1ae0b7057029c13c096),(981,0x35819c0be05b82a413c09b),(983,0x38814405c02c00f007000c004),(985,0xb201b004e023),(987,0x18901600a004a022),(989,17181909161),(991,0x1b101f00c0052019),(993,12214526035),(995,0xbe05c02dc1520a3),(997,16980476091),(999,94569476980901),(1001,0xbf01fc0ce04f),(1003,0x1cc0b805b82a0148098),(1005,0x6b82dc14c099),(1007,0xab81fc0ae03e),(1009,0xff05d82e016e0a6),(1088,12617809977),(1089,0x5b02a00f2039),(1090,0xb3031c0ce026),(1091,0x7902b8154070032),(1092,0x1d60db05e02ec15a093),(1093,0x31004e0170078020006),(1094,0x4e02100b804401e009004000c004),(1095,0xff06d833c144092),(1096,0x7f83ac1b60cf),(1097,0x6702b814e09e),(1098,3137657),(1099,0x4c02100b004401c009004000c004),(1100,0x30a042011004800c004),(1101,0x16603881ac0ce026),(1102,0x6f036c176093),(1103,0xff077035c17609f),(1104,3481959),(1105,0x75830813e092),(1106,0xff07e83c41dc0de),(1107,0xff07e83c41bc0cf),(1108,0x8003f419a0cb),(1109,0x2ac0fe07e03580f8016),(1110,0xff07c83c41d60de),(1111,0xff077839c18e09e),(1112,0x2fc0f007503980fe05e),(1113,0xeb06d832c17a0bb),(1114,12617678885),(1115,0x16a03881b80d602a),(1116,0x39c1bc0d705b829c13c096),(1117,3088743),(1118,0x7c82dc14c096),(1119,0x6702fc14e09e),(1120,0x2ac06702f015c0a404f),(1121,0xfe06b03381780a4032),(1122,3137879),(1123,0x2cc156033815c0a404f),(1124,0xff078839c18c0a6),(1125,27649843256),(1126,0x79037019c070026),(1127,3088681),(1128,0xff06d835c18c096),(1129,0x17e03f81c406202f),(1130,66527836299334),(1131,3383679),(1132,3137913),(1133,0x7c83a01b00a9),(1134,3416405),(1135,25703686200),(1136,27918278712),(1137,0xdb06b831813e096),(1138,0xbf01fc0b603e),(1139,0xbf037c0fe03e),(1140,3416445),(1141,3121529),(1142,0xe706f035c186096),(1143,0x10007f83c41ce0be),(1144,3481897),(1145,0x7c82f816e096),(1146,0xaa015c0aa005),(1147,0x1fc0d606702f015c0aa032),(1148,0x7e82f817609a),(1149,0xf906f035c16e099),(1150,0x7f03c817807c038),(1151,0xb201f40e2024),(1152,0xbf01fc09e03e),(1153,0xfe06f82fc16c0ae),(1154,16711876777),(1155,0x7903880f8052019),(1156,3088705),(1157,3449209),(1158,0x2cc07f035819c08c026),(1159,3514649),(1160,3383639),(1161,3416421),(1162,0x7f03c81b80bc038),(1163,0x25007101c00a404c008),(1164,18858582072),(1165,0x17e0b001fc09e020),(1166,0x8003e41b00b7),(1167,0xb3031c0dc067),(1168,0x10007c83c41ce0d8),(1169,0x14003680f807002d),(1170,0x5b026c130097),(1171,0x7382dc152096),(1172,69827109437502),(1173,0x10007f839c1bc0cf),(1174,0x5c02dc04e017),(1175,0xbf01fc0ae03e),(1176,0xff05e02ec16e09a),(1177,0xfe06702b814809e046),(1178,0x16603f81c40ce026),(1179,0x2e00ed03881b80a0030),(1180,0x31005f02380fc05c010),(1181,0xaa03580aa005),(1182,0x16603f81c40ce046),(1183,2916357),(1184,188421),(1185,0xfe05f82e814e09e),(1186,0xfe06f82fc1740a7),(1187,0xfe07d02f00ec052019),(1188,0x17e03f819c0bc04f),(1189,0x5e02dc1520a4),(1190,0xdb05f02ec154093),(1191,2973817),(1192,0x7c83a01b00b7),(1193,69827109306430),(1194,0x3781b60cf06503081760a2),(1195,24025817095),(1196,0xcc04b0238088024004),(1197,0x7902a8148088014),(1198,0xb805b82a4146096),(1199,0x7e0308144092),(1200,0x73019809c04c01700b003c01c),(1201,0x6f035c1a2096),(1202,0x4001e20e807383401600af),(1203,0x3a01ce0b805b82c0152088),(1204,1663173),(1205,3121273),(1206,0x6702b811c05c02200f0048020004),(1207,8121057348),(1208,0x30804c0160070020004),(1209,0xff07e83c41d80bc),(1210,0xb3029c0dc067),(1211,0xb303bc14e067),(1212,0x6140ae053011004800c004),(1213,17181941947),(1214,0x14001c00b404a020),(1215,0x6f036c12e093),(1216,0xb505280dc06b02d013808402a),(1217,0x14001f00e005a025),(1218,0x77833814e09e),(1219,0x5b829812c03f),(1220,0xb201c40d6044),(1221,0x7f83f41f20ec),(1222,12349374525),(1223,0x7f83f41e20ec),(1224,0x6d8328176093),(1225,0x16603f81ac0ce026),(1226,0xbe01f40d603c),(1227,12349374485),(1228,0x7c82f016e0a4),(1229,0x3a017e0b805782a414c088),(1230,0xfd07c83c41ce0b8),(1231,0xb201ac0aa04d),(1232,0x1da0ea05e02ec14409a),(1233,0xe806c0318184088),(1234,0x550260108058022009004000c004),(1235,0x1d40e605401fc0de028),(1236,0xfc06702b813c07c),(1237,0x16603f81ac0ce046),(1238,25703579684),(1239,0x2300290100064028008),(1240,0x1e00ef075039819c0bf),(1241,3449191),(1242,0x28007f01e00ec070019),(1243,0xbf01fc0b603b),(1244,0x7f83f41f20bc),(1245,0x10007f83ac16e0af),(1246,66527701696548),(1247,3137895),(1248,8121057316),(1249,0x5a02701300960420160070020004),(1250,0x10007f83ac1ae0cf),(1251,14899962053),(1252,0x8003e41d00a9),(1253,16980475965),(1254,0x16603881ac0ce046),(1255,0x7e83c41d20bc),(1256,0xd605d01fc0be03a),(1257,0x7803781b60d1),(1258,0x7f03c81ac0ce05e),(1259,0xbf01fc0dc03b),(1260,0xfe071033817808c03e),(1261,3023169),(1262,0xce057029011804c016),(1263,0xff07e83c41ce0de),(1264,0xbf02fc0fe06e),(1265,0x1d00b80548290062027),(1266,0x6702b813c097),(1267,0xff07c83c41760af),(1268,0xeb06f036c15609a),(1269,0xab81fc0dc05e),(1270,0x17003881b00a0029),(1271,0xff07e83e41dc0de),(1272,0xff05d82dc14c096),(1273,0x7f83b81bc03f),(1274,0x2700b803c01800b8048020006),(1275,0x5d0270136097),(1276,0x1fe0fc07c03c01dc0de),(1277,0xde06b831817e09f),(1278,0x1fe0f806f836c15c078),(1279,0x10007f835c16e09f),(1280,0x7f03881ac0bc030),(1281,0x6f036c17e09f),(1282,17181941995),(1283,0x1a903881b00ce02f),(1284,0xff07c83c41d00d8),(1285,0xfe06f82fc1740ae),(1286,0x2c015602b814809e020),(1287,0x7803b41d409d),(1288,0xe705f02dc146096),(1289,0xe705f02e016e0a9),(1290,0x6d015c0a8053),(1291,0x15602f015c08a043),(1292,0xff077036c1ae0be),(1293,0xea03e81c40da054),(1294,0x3e01ac0d00630310130088),(1295,69827109437531),(1296,0x17e03f81ac0ce05e),(1297,0x7f837817c06f),(1298,0xff075839c1bc0be),(1299,0xe806f836019e088),(1300,0x1700a9050026412c094),(1301,0x7501c40da054),(1302,0x13a08d016807c03c01d80a803c01c),(1303,0x2000f1076037c19e0b0),(1304,0x3420de06d81f40dc06b),(1305,0xb003440bc020),(1306,0x7683a815c0ab),(1307,0xfd07582f81760ad),(1308,0xfd07601e407c019),(1309,0x7f03580fc053),(1310,0x38814405c02c010807000c004),(1311,0x7583781b60cf),(1312,0x7f03681ac05f),(1313,0x73836c1840be05b827c136096),(1314,0x10007f83c41b60cf),(1315,0x8003f419a0c5),(1316,0x7f02f0148076032),(1317,0xb201ac05a029),(1318,23623090193),(1319,0x8003e41ce0d7),(1320,0x10007c83c41ce0b8),(1321,0xb201fc0de06b02700b004801e00e004000c004),(1322,0x9c04c01880b005201e00e004000c004),(1323,3137857),(1324,0x17003881b80a0029),(1325,0x14003880f0052019),(1326,2679109),(1327,0x28007903880f8078029),(1328,0x1fe0ce05f82ec15c054),(1329,14698537114),(1330,0xde06c035c16e099),(1331,0x2e007103601ac0ce029),(1332,0xf806c8358152089),(1333,0x7c03801b40d404c0160070020004),(1334,27985420365),(1336,0x30a055029808800c004),(1337,0x18902a80b0020004),(1338,0x17e03f81ac07c02f),(1339,0x17903e80f807001d),(1340,0x7903881ac088038),(1341,0xd2815c0aa032),(1343,0x15602f015c0aa016),(1344,0xd28154086032),(1345,0x1f20e806b8340188088),(1346,0x2a813805c02c00f004000c004),(1347,0xb203f00f804d),(1348,0x12801c00a4048011),(1349,0xc405f80fe03e0188084020006),(1350,0x7902f80f8078038),(1351,0x73835c16e099),(1352,0xfe07c03580f005f),(1353,0x312055029808800c004),(1354,0x15603f815c0aa016),(1355,0x29604e0170078020006),(1356,0x3e01d00d606803181880a9),(1357,0x5c02c014009c04a022),(1359,0x10107c83a41780a3),(1361,0xbe05c02dc15e0a3),(1362,14698496159),(1363,0x3e01ce0d70638288124078),(1364,0xb801c40dc02d),(1365,0x15602f015c0aa046),(1366,0x6702d815c09e),(1367,0x4e02100fc076022009004000c004),(1368,0x166037019c052023),(1369,0x6f035c16e099),(1370,0x14001f00c0052019),(1371,0x17e03f81c40d603e),(1372,0xab015c0a4007),(1373,0x5e02e015a0a9),(1374,0xb801c40dc011),(1375,0x8003f41e20bb),(1376,0x7f03881ac0bc044),(1378,14698406047),(1379,0xff073837817c0af),(1380,0x5f026011c07e02e0160070020004),(1381,0x2600b00500250110070020004),(1382,0x12a01d00b0056027),(1383,0x7c82f816e0a6),(1384,13691756731),(1385,0xd705f02dc14c093),(1386,0x1cc0b805b82a0144096),(1387,0x7e03b41d409d),(1388,0x16a03881b80d604a),(1389,0x5502280b004401c009004000c004),(1390,0x2fc0ea07302e80fe05e),(1391,0x7c83601700a9),(1392,0x2a814c058028012808800c004),(1393,0x7e82f81760aa),(1394,0x61028812407d),(1395,0x10007c83a016e0a9),(1396,0x6f035c132096),(1397,68727597793340),(1398,0xbe01f40d803b),(1399,0x5b8290132094),(1400,0x16603f819c05e029),(1401,0xa000f807001d),(1402,0x10007f836c17c09f),(1403,0x29405a0270130096045),(1404,0x7d03c81ac078038),(1405,0x6140fe06f0358078020006),(1406,0x16a03f81c40d602a),(1407,0x7901f00f0070020),(1408,0xff07582ec15e09a),(1409,0x166037019c0be04f),(1410,0x2020ff07e03e01de0eb),(1411,0x1dc0e8073831815e0a9),(1412,0x5802a007002f0138098020),(1413,0x7e82ec148094),(1415,0x1e20ee074034016006d),(1416,0x14005e80f8070019),(1418,0x14001e00e005e027),(1419,0xfe06e033817807c026),(1420,0xb604f026012e095),(1421,0x7783781b60cf),(1422,0xff07703781760b7),(1423,0xff07883a41bc0be),(1424,0x7802fc1620ac),(1425,0xbf01fc04201f),(1426,0xff075836c19e0be),(1427,0x15602b815408c016),(1428,0x3f41d60de06d82fc17a0bb),(1429,0xab016c0ae016),(1430,0xff07e83c41bc0be),(1432,0x38814406202c00f007000c004),(1433,0x1f20e70680318188088),(1434,0x15603f816c0ae016),(1435,0x17e03f81ac0ce03e),(1436,0x1a503f815c0aa016),(1437,0x10007f82f815e0a7),(1438,0xff06b82dc14c09f),(1439,1671365),(1440,0x1bc0d706302d813c092),(1441,0x1f20e706803181880a8),(1442,0x7682e015a094),(1443,0x4001fe0ce05f02dc13c096),(1444,0x7682f015a094),(1445,0x7c039c124078),(1446,0x1fa0f107703ac1940aa),(1447,0x1dc0e8073833815c09e),(1448,0xff074039c19e0a6),(1449,0x78839c19e0a6),(1450,0xbc81fc0dc03b),(1451,0xd605401e40ac039),(1452,0x7e83c41d20bb),(1453,0x7f83f41e20bb),(1454,0x1ac0b604e02580b805801e00e004000c004),(1455,0x7e833017a0bb),(1456,0x36817e0bc05d82a8138092),(1457,0x10007f839c17c0af),(1458,0x7e83c41da0bd),(1459,17181942001),(1460,0x14003880f8052019),(1461,0xea06b01c40da056),(1462,0xea04c01e40d4039),(1463,0x5b02600f2039),(1464,0xeb06f036c1760ac),(1465,0x4001fe0f105f02ec13c097),(1466,0x3b81d80eb06502e815c0ac),(1467,0xff05c02dc15e0a6),(1468,0xff07382e016e0af),(1469,0xee073835c1520a6),(1470,0x1500a5051026012a092),(1471,0x1700a8051026012a092),(1472,15503384722),(1473,0x5f02dc15e0a9),(1474,0x1fe0fc07c03c01bc0be),(1475,0x7102880f407602e016007800c004),(1476,0x11602b007802e015),(1477,0x1ce0d706382b814409e),(1478,0x7382f816e0a9),(1479,0xde06b831816e093),(1480,0xfe06702b813c07e),(1481,0x73835c16e097),(1482,0x28e04c0160070020004),(1483,0xe706b82f816e0af),(1484,0x1fe0d706302dc15c093),(1485,0xff073833c1520a6),(1486,0xff067030c17e0b7),(1487,0xbe05b82bc152096),(1488,0xff07e83c417c0af),(1489,0x39c1ae0ce05f02dc13c093),(1490,0xff06f835c15c0a7),(1491,17114833137),(1492,0x1fe0e706d835c18c092),(1493,0xe8068032c18c088),(1494,0x6f036c17609f),(1495,0x166035819c05e026),(1496,0x166035819c05e029),(1497,0x5d82a813e097),(1498,0x2c80f007503580ac044),(1499,0x3f81e00ea07301c00bc026),(1500,0xe605d01fc0cc03f),(1501,0x17f03880f8052019),(1502,16912957498),(1503,0xfe07803580e005f),(1504,16644022392),(1505,17046683773),(1506,0x7f03c81c40d6057),(1507,0xe606b01fc0cc05f),(1508,0xfe07e03580f805f),(1509,0x7c82f01520a4),(1510,0x6b02e80a603a),(1511,0x7803580e0053),(1512,0x2c80fc07803a80f8044),(1513,0x7e033417a0ba),(1514,0x2fc0ea05b01fc0ce05e),(1515,0x5e02a4132094),(1516,0x5d0278136095),(1517,0x1e00ba03f81f40ce03a),(1518,0x7f033c17e0ba),(1519,0xff06702fc16e0a3),(1520,0x5b82a4148094),(1521,0xbc02d8130079),(1522,0x7e03c01d406d),(1524,0x7f03f00fc055),(1525,17047715966),(1526,0xdb061028813e09b),(1527,0x3e01e00ea05d0110074038),(1528,16913465464),(1529,0x7e03e00f0055),(1530,0xbc05b8290138092),(1531,25234997496),(1532,0x2c80fe07803a80fc044),(1533,0x610288136097),(1534,0x1f80ea07301fc0f806f),(1535,0x3c019c0c2057028813c070),(1536,0xde06d82e8138097),(1537,0x37c1b60d806b833815c09e),(1538,0xcf05f82e816c09e),(1539,0xdb05d82b813c093),(1540,0x16703f81ac0ce03e),(1541,0x7e03580f8053),(1542,0x6702fc15c097),(1543,0xff06d83601ae0c6),(1544,0x3fc1be0db06182fc17609e),(1545,0xf007503980fe06f),(1546,15704498282),(1547,0xea05d01fc0d403f),(1548,0xfc05d01fc0f803f),(1549,1491069),(1550,0xe705f02dc15e096),(1553,0x6d8328174095),(1554,0x2e007d03881b80d6030),(1555,0x2fc0ea06b02e80fe06a),(1556,0x17c0ba05b829813809b),(1557,0x1fc0f007783a81be0ae),(1558,16913350762),(1559,0x62009c03f017005c020006),(1560,0x17e03f81c40ce03b),(1561,0xf905e0290138092),(1562,0x7e03980cc055),(1563,0x7e03c00e0055),(1564,16913186902),(1565,16913317990),(1566,0x5c01f80a803e01c40dc06c),(1567,0x7c82dc150094),(1568,0x1f20cc05d8290138092),(1569,0x7f02d807e03b),(1570,0xde06d832817609f),(1571,0x3781b60ce065030c1760ae),(1574,0x1d40bc05d82b014409a),(1575,0xdb065830c15c09e),(1576,0x1b60be05d82dc15a0a4),(1577,0xde06d830c1760ac),(1578,0xee06d833817c0bb05802a814c0a3),(1579,0xce05f82ec16e0a3),(1580,0x1a903881ac0ce026),(1581,0x2fc0f007503980fe03e),(1582,0x1fc0e206c035819c0be04f),(1583,0xc205b8288132097),(1584,3137899),(1585,0x17e05d01fc0dc054),(1586,92369178271801),(1587,0x5981e00ea07301fc0e0026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2454559,get4 s2454559 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2454559 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257a537c5d91409 0xafc4448a7d8912 0x1840028a6f0916 0x257a15fc01b094a) (w 0xa9c0f08c0706fa 0x13fc1d88b0105d2 0xafc02e805b0206 0x7860028a6f0a76)) (q (w 0x9f4153c43d1045 0x12244af80af0e6a 0xafe245800514de 0x2b5406184890e0d) (w 0x122c15f881504fa 0x96c057895e857f 0x122c0bb82870912 0x308c5eb44a594de))) (q (q (w 0x129403082cd06ee 0x7840028a6f057e 0xafe2388a0283c3 0x28643d1857d1439) (w 0x12960028b1f0ba2 0xbac2bec2a71029 0x129415f895f0022 0x29bc00d84891122)) (q (w 0x124002853b0916 0x20520f0c1e10982 0x2dc488881714fe 0x108c05187090892) (w 0x2bbc4af811f0b22 0x14059840904ba 0x129a204c05b02f2 0x257c00880b105d6)))) (q (q (q (w 0x102402484a5057e 0x122c44884c1000a 0x6c0028a6f0a76 0xa3a00dc1e10912) (w 0x1f3c015825d0166 0xb0408183b11262 0xae28185050ec6 0x208c1fb8aed1799)) (q (w 0x31406184491872 0x4040518423016e 0x1c24474891112be 0x173a080c0b30e16) (w 0x122408041e188d6 0xd6c44883468203 0x12420a84890656 0x4060f085910202))) (q (q (w 0x40215fcaed1779 0x15ec271802b0916 0x6c2bc85030ec6 0x13040028a6f0a76) (w 0x42c4f485888037 0x40629d85ce8057 0x3052160c48b00e9 0x12521d8cbbd0ef6)) (q (w 0x52c0b580dd07da 0x98c13a87f904be 0x1304411880f0196 0x2dc0508bd90d7e) (w 0x108c58f834f0276 0x244c4228713121e 0x164438588e90762 0x102600d80050bb2))))) (q (q (q (q (w 0x115c0a386a71611 0x7ec5798a850bda 0x130440782751762 0xf644638b1f059e) (w 0x21144cf84091872 0x1f74434883510e2 0x17fc1d8876d0f52 0x23a445089110d96)) (q (w 0x1c2438987151226 0x15842c8870b0e22 0x102600d80050bb2 0x203c2f781fb0c19) (w 0x1304126824f0666 0x2a1c21f860107ea 0x20d4438884507b2 0x29343b687a910d2))) (q (q (w 0x244436583b11872 0x1c24389891311d2 0x11ac2c8870b0e22 0x142ec84090892) (w 0x4fc1a744098036 0xbb44d444a588d6 0x152425289a8894f 0x11ac0f08b1f148a)) (q (w 0x129617585d083c3 0x49c4d485038a92 0x2ec40fd8a45150a 0x13044638823101e) (w 0x21140f08c3907b2 0x1f74434883510e2 0x24441d8876d0f52 0x1c4438488e91142)))) (q (q (q (w 0x102400285910e16 0x2d944e741e18036 0x140f08409931e 0x15cc58e8c1a83c3) (w 0x2c742ec8823000a 0x14160f080050ae6 0x1a6c26683af09a1 0x7dc15489710396)) (q (w 0x9c1c782b10236 0x1dfc4ca84eb0b0e 0x17b461786da875f 0x9d45d888c71496) (w 0x203c21f83d914fe 0x21a44228853150e 0x30b41d7876d0f52 0x1b2c2ff8a4d0982))) (q (q (w 0x23a437088a11222 0x1c2438987151226 0x172c2c8870b0e22 0x1764282844908d6) (w 0xa4400d8005082e 0xb9458f450583c2 0xb945b98b468ae7 0x6c5ad8c2c8af3)) (q (w 0x306a00dc00503c2 0x142b988230ae6 0x15ce00281e116b6 0x30441068c0715c9) (w 0x11bc20b83af05ce 0x1124526882308e2 0x15cc23784710af2 0x23a437086cb0036)))))) (q (q (q (q (q (w 0x164438587131226 0x140f0850516b2 0x78612683308037 0x17ea282c2eb0bf5) (w 0x15ce17682eb148a 0x2fc22bcc5490ba1 0x1764080401b8036 0x14204801a8203)) (q (w 0x10261b984208037 0x244c47486e1075d 0x15ee1738ba0875f 0x20f2166c11f0599) (w 0x227403946a7887a 0x1dee00d85e48ec7 0x2b923bfc5590ba9 0xec23d1c0110026))) (q (q (w 0xbb43d147cf91d2 0x1f3c2a68c1b173a 0x173c11885910e16 0x1e8e3bd80050ba6) (w 0x1f3e3bd85cf0009 0x129e2e98231094d 0x143e78b1b1046 0x15623bdc7a30ef6)) (q (w 0xe023d1c07b00f2 0x9f406b47cf97a6 0x21b452c880892bf 0xddc26b81e6939f) (w 0xc8c0f049e98842 0x27a64f4877a83c3 0xd3a1c8c38f0721 0x279250ec489007a)))) (q (q (q (w 0x33e1a78a1d019e 0x18250ec3770841 0x2a761038a87823e 0x1752550c51915b1) (w 0xbac2ea4ac385da 0x2c3603d8c049613 0x1afc0868a0f0b6d 0x20f2589cac30d06)) (q (w 0x14644274b1f9542 0x2a8440d4b2f9096 0x1c2c370881d103e 0x2c4c550c3650b22) (w 0x1dec00284230842 0x20c23bdc01b13d2 0x2e0c2ac4b5980da 0x131421083bf1362))) (q (q (w 0xefe00d89e90ef6 0x27a41df8aa10841 0x52c3f943bf8036 0x20c42f487fe8ef7) (w 0x29ee53d885093d3 0x208456185050ba9 0x1444883bf000a 0x192632481728a0b)) (q (w 0x1e1c1c583a30d39 0x1b940e988ff0ad2 0x1c0411e86d30dee 0x1ca439087230b9a) (w 0x146443d8aed056e 0xe2e43784e510ce 0x15ac2e6c6df0de1 0x108c58988208d3b))))) (q (q (q (q (w 0x13140cf85050716 0xefc419841710ea 0x108a1c5c0050036 0x122c282c05917da) (w 0x153c2a685fb0e03 0x161df838b000a 0x124c0b58be11041 0xd943c386e30da6)) (q (w 0x219c211842117b2 0x21bc272838b0f46 0x6c0028875098a 0x2c6c4d84005877e) (w 0xefe45385fa8717 0x211a371c01115c9 0x2132394c83f0a56 0x1f5a550c8550a56))) (q (q (w 0x122439c4b1391f6 0x9fc2458c3f15aa 0x251e22a894696b7 0x265a5b2c4bd0009) (w 0x2d6c002499782d6 0x1ff421f800e96e7 0xf64330824f0f72 0x124419189b312ae)) (q (w 0x24fc02288170da6 0x13d457687210da6 0x2d945b98815103e 0x11600284c3177a) (w 0x14425b9c43d1081 0x2e8641f88010a32 0x1145f28b73087a 0x2ef400284c316ca)))) (q (q (q (w 0x145ad8822808b 0xa6c08a4b73808a 0x133419181a3001e 0x267c249849f049e) (w 0x198437085ff17a2 0x1bcc37d86d31366 0x1db411f85e90dea 0x14645f287dd0f52)) (q (w 0x203c5b9887710e2 0x211442983d90986 0x2d940028045106a 0x68e5ed8836808b) (w 0x92a288c5111001 0x137c17882330406 0x33c0cd873909ba 0xd3c5ad848b0842))) (q (q (w 0x1034201833b067a 0xbe45f540cf800a 0x1cd20cdcb650afe 0x1f3c54f42038e72) (w 0xe542ce82030916 0x100c210833d0676 0x130c002840d069e 0x1140cd8233800a)) (q (w 0xbc613f8b128337 0x244c249816b1046 0x100c196849d0db2 0x14067840d17ca) (w 0x114119887f0a42 0x130c0cd8b6510ee 0x302444d4045800a 0x22f4479817b059e))))))) (q (q (q (q (q (q (w 0x8ce0098bfe8337 0x21ca3e7c03f1179 0x26c254fcc130a32 0x26c62e985cf161a) (w 0x2c4e43b852110fd 0x30ea288ca1b0a21 0x2bbc3eb4045808a 0x17745b34a1b84fe)) (q (w 0x2d9e5ad881e95df 0x198454a80991349 0x1cb40be83330d6e 0x11541ec8b170dba) (w 0x1e1429082d513ae 0x209440a87490f72 0x269640b84f909ee 0x205c29084550dad))) (q (q (w 0x204c3fe89a5104a 0x33c5b38b5b134b 0x33e002804515de 0x2d9e05b8a95109d) (w 0x22f45b3840d0805 0x319c4d5817b065a 0x275c39686b71366 0x21e4420886d1826)) (q (w 0x1140678aef1062 0x1c9c2494b67800a 0x1c9e43984e50bd2 0x280217fc4e505fd) (w 0x1ffc4178455047e 0x2132500c829106e 0x17a25b9c83f152a 0x2a544014bdb89ca)))) (q (q (q (w 0x2dc5b98bdb1002 0x1bdc24f817b117a 0x1cb439786b71366 0xc8c0074be793ae) (w 0x1ac41c1824f087e 0x29400586d30cc2 0x17a450d82570dea 0x21cc39384e502d6)) (q (w 0x1f844088a3b108e 0x28045f387710f5a 0x1ac65778a9f04fe 0x10840b1831f0405) (w 0x1413f82f1069e 0xbc43588b6685e3 0x1ac60678005008a 0x3002393c20904ad))) (q (q (w 0xeec500c38100ba 0x103421084030636 0x1ac440f89a5069e 0x140228aef019e) (w 0xd3e30381e6819f 0x33a303ca1d0015 0x1b5a358c0050986 0x2f1c4318c1309ca)) (q (w 0x20b440382f116b6 0x140228aef10ca 0x1426186b110d6 0xbc4067881a85e3) (w 0x2b52067c0050986 0x28141c542f181a2 0x175c2e989ef15de 0x160678045000a))))) (q (q (q (q (w 0x200441c89470fd5 0x2d2022c845108e 0xb32067c09f023a 0x96c12c8c3f02ee) (w 0x90208ec423019e 0x120418283cf00d2 0x1143f5819f0296 0x1cc436582d50826)) (q (w 0x11543cb87330bfe 0x184433288471872 0x1d443e080530d52 0x1a620685a8808b) (w 0x96412d8bd31539 0x13f40224241819e 0x115422184410c6e 0x1164138839056e))) (q (q (w 0x208a166c27f1835 0x2494202438b84fe 0x104c2d44637881a 0x251e176870e8d63) (w 0x20524d2c7750fcd 0x1ac250dc43d023a 0x286e1668a1b000a 0x16a4209811d1045)) (q (w 0x286c1c58a1b000a 0xe2e13f85a4823b 0x175250dc675108d 0xf944bc4a1d961a) (w 0x3fe31d80fe92f3 0x26c254ecaef0239 0x169454e8a0504fe 0x26c608e80050bae)))) (q (q (q (w 0x144a5b3c1770389 0x281c4454be7872e 0x20742f580db09ca 0x1984126824f0fce) (w 0x1adc1ec83350666 0x24f401c86d3127e 0x206c37b8abd1366 0x1cbc40f8815102e)) (q (w 0x209460989d70e5a 0x26c64098a9d1362 0xc7c246816304b5 0x9fc2118421019e) (w 0xc7c24649b19362 0x9fc61f825b02ea 0x108c21080cf0c6e 0xa2c35846379362))) (q (q (w 0xd3a31bc0050c6e 0x10841c9896909ae 0x47608e8637153a 0x281c30681f90609) (w 0x9344b685ef0472 0x52c06d80b90cc2 0xfd40d683330fce 0x2a5421d843f149a)) (q (w 0x1adc1ec8ab908aa 0x1cc4365872d0e5e 0x14844eb87330bfe 0x36e6218815102e) (w 0x6b62ec85731659 0x1a9226bc4551441 0x14dc2e2457388aa 0x60424f463785ae)))))) (q (q (q (q (q (w 0xbac12341818a4a 0xc22352c7c70312 0x2bfa358c085010e 0x18624d8c2d3028e) (w 0x22620b7ca8502de 0x17b44b8888b0302 0x2a761c28af68303 0x2a7a189c3850625)) (q (w 0x9f41f943858936 0x1e9e0ca87a687e7 0x15d254fc46b0841 0x9457045758026) (w 0x24ce19a893295c3 0x182545c0871515 0x126400744db89b6 0x294e2988a52801f))) (q (q (w 0x1b6a0a2ca4d0289 0x15841c246db83ea 0x2bde1758b96870b 0xfa2178c01705e1) (w 0x16e439f43e984ea 0x2bfe1cd83d68e7f 0x282625e84131411 0x20fa573c4c315cd)) (q (w 0x4c3834bed8a32 0x50409b828c9803 0x11c2618a2708f2 0x176c2bc428d8826) (w 0x4400a8c008af3 0x68e0d188349803 0x301656c899f06d9 0x15e4604c2eb1029)))) (q (q (q (w 0xa2426189e29823 0x2e8428c8c25093e 0x104c48249e3907e 0xbac5c18b5a9743) (w 0x23fc0b589e3102a 0x1c8c36989b30dee 0x300427a85ad0e42 0xadc08e847108de)) (q (w 0x11bc6008c111082 0x2b3a27ac11d08e2 0x175c40a82eb1676 0x11c460084f5108a) (w 0x16a227ac11d08de 0x211c02282cd097a 0x211c33a8561108a 0x20540bd8ace808b))) (q (q (w 0x211c16a84490d86 0x2bbc0f18a0b1082 0x11608e84f5008a 0x17fc2bc82cf1349) (w 0x208c1d88725155a 0x1c942ff89a4859b 0x1604271882315da 0x174416782ef044a)) (q (w 0x169413882cd0a76 0xb362ed8a09097a 0x22f227ac2eb0af1 0x13d429dc9e51126) (w 0x474238846f059a 0x6d458742cd95de 0x57c474819915da 0x104c1fb806f0d6a))))) (q (q (q (q (w 0xf6405b84bd0b52 0x23cc567827f07f2 0x30643ef88aa836b 0xf140da885310fe) (w 0x2dc0a089e50772 0x282c22482a711e6 0x4741668aef03c6 0x226c5ad8870836b)) (q (w 0x2dc1fb86b91142 0x2e0c56788f302f6 0x26a443b83d905d6 0x1124153843d10a6) (w 0x474238846f036a 0x93c21f801e859b 0x1b4c330899f0926 0x1b742f483330dea))) (q (q (w 0x104e272851907b2 0x1ee43c2881d0ffa 0x205c50287bb103e 0x16062eb8ae689eb) (w 0x16d434181250169 0x160450281af187e 0xb3422485d709ea 0x2092092c1b5023a)) (q (w 0x207c14680db81b6 0x47402281b5024a 0x209417f881c859b 0x1cd4057875a89eb) (w 0x36c145848b0912 0x310c40f87fd09ea 0x47402281b5024a 0x2ce439640db859a)))) (q (q (q (w 0x109a166c0b7036b 0x27941de828d00fe 0x282c479814103c6 0x13d6092811d03c6) (w 0x13d456781670331 0x47409281e31416 0x2ef2022c04501b6 0x175c5de40db95de)) (q (w 0xbac567822f0ba2 0x47423784710d8a 0x1ae44508934824b 0x23cc0bd80b7152a) (w 0x78c41b8a0b159e 0x204c06d8831024a 0x4740228829104e 0x17442eb8c34808b))) (q (q (w 0x206c1758acf045e 0x47423784710dce 0x23cc40d40db907a 0x1cb435b8a95016e) (w 0x78c4358a0b0f2e 0x20f4425882d01b6 0x11608e8449008a 0x2f0206dc5d71409)) (q (w 0x24b444d4125808a 0x197c33388a114fe 0x2b6227ac3d90b1a 0x25c41b6823d0d3a) (w 0x17bc34f843f0876 0x13d4127824d1132 0x203419a833304f6 0x146420984e50dba)))))))) (q (q (q (q (q (q (q (w 0x21d441083d910de 0x21443b487d90f4a 0x181c12c44f59086 0x141417687c68b03) (w 0x14145ec84228a0b 0x122c0bc45058b02 0x181c2db82570a12 0x142641085058a0a)) (q (w 0xf0c35e89f30f7d 0x268c196834707ea 0x124406823f00b2 0x9f413d87f7082a) (w 0x13d41ec80050a12 0x2e9c42888751042 0x20cc421812510f6 0xf0e20b804510ce))) (q (q (w 0x9a455184890405 0x6dc4d145099706 0x9f420a80490912 0x6de5c184c50a12) (w 0xf0c2e5846f13fa 0x105c41084f5140a 0x49443d8ba710ce 0x5ba1e1c0451066)) (q (w 0x93c45b8323042e 0x1b8424884931136 0x1bcc36989b314f6 0x1da423d85690dea) (w 0x115c22987a50fb2 0x1394433851910a2 0x5be43a884310de 0x112441088330a0a)))) (q (q (q (w 0x108210bc045174e 0x268c1a384f58776 0x1240b78059000a 0x85c13e827b082a) (w 0x2e9c1e184491042 0x114419812510f6 0x714111819c824b 0x51c4b6416f8392)) (q (w 0xa840f581cd060a 0x25c431f82b3012e 0x93c12688990bde 0x1f643b4843b0cda) (w 0x19a442183d90f4a 0x1ccc2ff84170666 0x1adc1fa8a95087e 0xb543cb872b0e5a))) (q (q (w 0x2a44433884307b2 0x20cc092885110fa 0x10f46004045808a 0x2afa092c9a9012f) (w 0x2aa44b8419d8bba 0x10ec31b83890c2a 0x1b7419a86f50e5a 0xccc19341cd87b2)) (q (w 0x298210bc49d079a 0x1224160422385ce 0xb061be8c468543 0xe2603c84710ec6) (w 0x2c021e1c10901e2 0xf0a150c2a10216 0x224415089a905d2 0x142611c856a8a0b))))) (q (q (q (q (w 0x7363648a4d0399 0x30022c0c1470901 0x176c522822315ea 0xba42e9422393ce) (w 0x25d43f1458d88e2 0xccc24e46078506 0x16dc15880808c7f 0x138c364867d08fe)) (q (w 0x7fe0ff81e48103 0x224c4f289f11559 0x11fc49b85b68cbf 0x199e18083070562) (w 0x1a8c33aca9d0995 0x1a7622984570bea 0xd7235ec23f0f25 0x40c62646c987aa))) (q (q (w 0x136a3b1cad100c2 0x20f226dc7cb0a0e 0xf407747bf9436 0x28dc01f807500e6) (w 0x3be16184db1112 0x1a540bc82070b11 0x1eec5ad82a6840f 0x122c07785e10f7e)) (q (w 0x163c02284db8912 0x4c10683c28b13 0xe2437147df8542 0x36c28288910fbe) (w 0x1142c482a10912 0x52c3fd40db8b1e 0xac45984288713 0x107c4c8402b8216)))) (q (q (q (w 0x29f4603802b0286 0x36c2c7804515de 0x11453e802b03c6 0xae06d8aef0b1e) (w 0x44282cae51351 0x22b42448a4508e2 0x122c01582a10bb6 0x163c02280db15de)) (q (w 0x16c34a8c408057 0x36e62682ad00be 0x33a2c4cc130b89 0x5dc6268c53051a) (w 0xb0c1448bcb04b2 0xac246858f008a 0x171646b8c5a851b 0x1f2a2c4c4550b11))) (q (q (w 0x30cc371c1790412 0x1a0c14680db0206 0xac2c780450586 0xa362f087ba81b7) (w 0x1fc34a82550559 0x2b5439a81af00de 0x1efc14682a704fe 0x163c02280db0bc2)) (q (w 0xb0c13f874680ff 0x36e03f858f008a 0x2b8c16789ad0b11 0x283c619816b02c2) (w 0xac00b87cb09c6 0x1fc2c780450586 0x21da03fc0db104a 0x1bdc21e80db987a)))))) (q (q (q (q (q (w 0x304c22a85bd0e5e 0x1efc1468be917ca 0x26e203fc02b00fe 0x223c3d542558586) (w 0x23cc1578bb30d06 0xa362c7804505ca 0xa340f281fd18a1 0x163c02282e51706)) (q (w 0x1fc12a82a6851b 0xa342c4c58f008a 0x2052146c02b00fe 0x146415e86d90c0e) (w 0x20f4420883f108a 0x163c022807f04aa 0x1f1a303c2890056 0x181c146858905ca))) (q (q (w 0x1fc2c780450512 0x1ae462c8c2c851b 0x15fc61a83d907ee 0x6641178b1d0892) (w 0x5ec146802b04aa 0x23cc05b827f0fc6 0x163c022807f05ca 0x1fc13f87e302ce)) (q (w 0x16262c4858f008a 0x205437982e5075d 0x211440085190bd2 0x20f43e08841107e) (w 0x9545f2828d0b12 0x163c022841700fe 0x5744c0407f8056 0x18344b8861b0d36)))) (q (q (q (w 0xfd421f80990666 0x1cac35b86e1152a 0x230c27784ed0e5a 0x21c45fe89330b7a) (w 0x1db443f8bc90fba 0x942146c43d07b2 0x133404c833302ba 0x1adc3708a9507ea)) (q (w 0x230c26b872d0e56 0x2f243d4887117fa 0x10f41ec876d10fe 0xc4c4604251851a) (w 0x105c128428d86da 0x163c02282911876 0x94603f8aef0056 0x29142c6843d1351))) (q (q (w 0x11412889e70bb6 0x94603f8aef0b1e 0x135c13f82bd0e55 0x21141118847102a) (w 0x2bbc128883d107e 0x163c022802b00fe 0x122c24480ee8057 0xac2c780451872)) (q (w 0xb3c0e58ae280ff 0x1b3c36f85c5116e 0x9fc12b816b0926 0x213c40b84e50586) (w 0x21542c7804515de 0x212c03f884d1542 0x1fe0158c390056 0xac03f82551871))))) (q (q (q (q (w 0x2882015c58f008a 0xb3c58b407f86c6 0xf401f826a81df 0x88e45f826a807f) (w 0x9465af83771321 0x1ff21b1c0cb12b9 0x162640e881f0d7a 0x207a2e2cbd51035)) (q (w 0xaa303c81d09ca 0xb0c3a3461b8386 0x21945ed88068d7b 0x1af437182568e8f) (w 0x186e30d828b0586 0x300a0a7c2e1029d 0xb1435ec46908da 0x186c26d8283029e))) (q (q (w 0x81412542c58056 0xcf462b8c550552 0xc743b9816702d2 0x89c57141698806) (w 0x268a102c2e104ce 0x9ba125c35f0632 0x2cfa371c76702ce 0x16c457f835b073a)) (q (w 0x124102824b0b3a 0x100401586bd08d2 0x5a435e82e10dc6 0x136c2aa802b058a) (w 0x249421141698c36 0x218a162c405040b 0x1bdc24e85558e8e 0x1714396872f1366)))) (q (q (q (w 0xcb448288251826 0x112423680d5080e 0xac30d8169058a 0xac341840d09b6) (w 0xb1637f816989b6 0x5a416282a70f7d 0x2b7a0b4c02b081a 0xac20682c58506)) (q (w 0xfce20683f289b7 0xbc461f816316f9 0x136c1f9827f0fae 0x122401e42f18056) (w 0xfce1968407018a 0x12542718321069d 0x6ec015434f8926 0x122c1f9893c8377))) (q (q (w 0x2074272858887e7 0x1cb44d9881b07e6 0x474224881f0ede 0x10440dd82f102d2) (w 0xfce17888250056 0x2ee44038b690fe1 0xd7c1cc83d68823 0x1674502436186c2)) (q (w 0x2c6400b87350d06 0x1034203836101aa 0xbe44ec8823065a 0x207c208881305aa) (w 0x11243b787330bfe 0x5a408e846d08d2 0xbc41f980490056 0x5a617888250376))))))) (q (q (q (q (q (q (w 0x6ee2d684eb1859 0x2542178c8d70b89 0xac2068169097a 0x8a611482ac8733) (w 0x5a457783990af9 0x90c0c581c682d3 0xa1411181b08487 0x103456f42238196)) (q (w 0x10401e840a8733 0x1e743e8860a807b 0x1ca441e43d78ec2 0xba41e187a287e7) (w 0x2a0a1e1c07b113e 0xb143f180490b3a 0x30b2111c40d0446 0x127436c88231462))) (q (q (w 0x17a451886f2858b 0x2194403886910c6 0x88c06a81c3058a 0x145c4c289c717ca) (w 0xb9c1508a19113a 0x176c4e983c313ca 0xcb419e83950bae 0x4742068c0f080a)) (q (w 0xae015816908d6 0x47603c807b0581 0x42444e80f100e5 0x1fd20e1c11d02d3) (w 0x205a111c7f105f2 0x68c41642c18f86 0x72639e81c88347 0x53a111c2230ff1)))) (q (q (q (w 0xd440e342c58506 0x146c41f41c78b52 0x10401d8b32872b 0x121424389c713a6) (w 0x10821e1c02b113a 0x101603e807b189e 0x104600a80130079 0xd5225ec33f1685)) (q (w 0x22740158355890a 0x16fa26dc3c3033a 0x156a2c4c4cb18c2 0x146c2c4455b8462) (w 0xe561ca88408b13 0xfd20ffc1ff055d 0x7fa157c8170582 0x253403a42c180f2))) (q (q (w 0x25322cecc2b0456 0x12bc03a85c5844e 0x12ba2cec59d169e 0x156e2ce88bf0ab6) (w 0x156c03e8c0700ed 0x120c243848509b6 0x94c2d4455b8056 0xff4114859d8146)) (q (w 0x2d3c23c810b0802 0x156c25483c10082 0xac243848509b6 0x182e17b81fe8ab7) (w 0x156e01584b70ab5 0x101c2d480e90091 0x3a61a0840d0496 0xff620083fd0b39))))) (q (q (q (q (w 0xff425788bf0b89 0x1f42a281e30452 0x136c1aa810b0c16 0xac2588483090e) (w 0x1d6a0cec55b033a 0x1f3a1aac1e3180e 0xff624384851702 0xff400882e11745)) (q (w 0x121426d835508d2 0x6760ce802b090e 0x67408481430581 0xac26d84870906) (w 0xd56243802a833b 0x5321fec2e7158d 0x121403a41218242 0x53412a8124829b))) (q (q (w 0x6741e1846f0056 0x71e14481c684ab 0x1b9426883651321 0x30b441189950e46) (w 0xa2c38f44db97ca 0x175c0e584da8ab7 0xa845b182b1129a 0x42c008822905ce)) (q (w 0x11bc015848704aa 0x2de21e1c19d0786 0x11bc32f84db84fe 0xf0c2438255113a) (w 0x2d3a12ac19d0056 0x176c4f38a450a82 0x67401582550962 0x42417482c084ab)))) (q (q (q (w 0x11c41748a25090e 0x956015819d04aa 0x24aa1e1cb7f0e69 0x22fc4cd459d88de) (w 0x722d4cb0d05de 0xea2e2c011002a 0x5201dc011002a 0x177a305c46f08e2)) (q (w 0x177e2108c4f090e 0x1da30dc2eb1839 0x176c52846bd890a 0x1b962a88a1c8dc7) (w 0x108237fca030ba9 0x13ac43d47299402 0x2eb432f474790de 0x13943a785908eb7))) (q (q (w 0x174c2a085e48e9f 0x1b945c785de8ecf 0x177e235807d068a 0x4c0ee820d0551) (w 0x16441d7870a83bb 0x41e08384288edf 0x1dce242848700e9 0x13143d5c04906b9)) (q (w 0x79c0058b488f77 0x1f1e13788208f87 0x75a3e7cbad0bf5 0x1cc08641d785ce) (w 0x2e7a1bac05d06ea 0x153c4fc47df85d6 0xa0402382428fc7 0xbac0c8826e913f)))))) (q (q (q (q (q (w 0x22ce52683ae915b 0x1752460c4b30035 0x63c5a848ff85d2 0x24b6191801e924b) (w 0x208a49bc4bb160d 0x1f1a49ec5e5168e 0x29fc44d80b702f6 0x1dca3e3c6b50db2)) (q (w 0x17442f288f90216 0x20524aec55305ce 0x133a4cac0b7183a 0xce40e9851d0756) (w 0x1b841fb83fb12f2 0x1a4438489110e16 0x266c60489949337 0xe3c50b83270d12))) (q (q (w 0x244c24d84e51312 0x164438489110e16 0x20e4413878d0ea2 0x1eba4cac44908d6) (w 0x7c4f68171017a 0x267c19189370ffe 0x83c5ac84e51312 0x7c30d87fc9337)) (q (w 0x267c3368323049e 0x1c2c489806d1312 0x10fc4cd89370b22 0x1c4437b89130aa6) (w 0x2ae438588dd11ea 0x2dc555832d07b2 0x1644384891114fe 0x1c4c3658a4d1337)))) (q (q (q (w 0x25744ca85910892 0x1dcc049801e9347 0x205c1758b8d1006 0x2ed4036899f0646) (w 0x1e442c8870b1226 0x29344ca89a3087e 0x11242c887130d96 0x207a4aec95d08d6)) (q (w 0x213c53f80b70c36 0x2444224895d1082 0x257623585910e12 0x29fc05b861b1039) (w 0x24444ae883f109a 0x11ac22485910e12 0x124421f892c92bb 0x244c496c99f0926))) (q (q (w 0x203404983f70d6a 0x186c5c18773016e 0x1e94224882105d6 0x210c42883d90fb2) (w 0x11ac437887509ca 0x8f4324461b92ba 0x17a42b587b30d1e 0x262428c889b042e)) (q (w 0x210441e84e500da 0x1bdc3858913107e 0x85e2c887111142 0x3b40758aff06b5) (w 0x95c2db8103016a 0xb0c47c8b0b0d06 0x24f2075c2e708de 0xb9c1d780eb016e))))) (q (q (q (q (w 0x186c238846f082e 0x1a8c146878681db 0x93c12680091036 0x2ae437088130cda) (w 0x1054024835e851b 0x9a43ef827d098a 0xc8c076828d05d6 0x1b44c4816b0642)) (q (w 0x244c20b899f09ca 0xf6438986cb149a 0xcb438588dd11ea 0x85c53f80b71556) (w 0x164438489110892 0x3aa076c61b08d6 0x270419480eb82d6 0x42c2718763003a))) (q (q (w 0x23e43e581dd03ae 0x11c423782e70586 0x9f405d87f483af 0x934175826912da) (w 0x20c4336881f049e 0x219421e887703ae 0x1c4c3658a4d01da 0x237447a83d9041e)) (q (w 0x2dc555832d0e16 0x2444224821714fe 0x3b630d85910e12 0x131420a804906c1) (w 0xbac1348b8304fa 0xcb405b80ed103a 0x11bc10b8aab14fe 0x11ac2c887091222)))) (q (q (q (w 0x2e52076c4490c36 0xf2c2b58337047a 0x1d3c1e684e50646 0x2cbc5da843f139a) (w 0x1d5441c884d109e 0x1b2c52680ed1096 0x1c4c48986f71142 0x11242c8870b0e22)) (q (w 0x2582076c46b0c36 0x10ec506878303ee 0x52c05d823f0356 0x226c3f88807087e) (w 0x1f7c138827d02f6 0x83c175826904de 0x1b2c38888a111e2 0x2dc38a85ff0e26))) (q (q (w 0x1644384891107ee 0xc8407541d787b2 0x10f4248849310f6 0xb9c3e3891309ca) (w 0x146436e832d008a 0x210c1ec887510de 0x1124433846b10a2 0x2052075c61b01da)) (q (w 0x3b6075802b09b6 0x1c8c4098aed1045 0x5ac5f284930c2e 0x24dc1a881c50bae) (w 0x241414489c9031a 0x136c25b855304aa 0x19c20c6c0eb0056 0x1b4c49641c583ee))))))))) (q (q (q (q (q (q (q (q (w 0x2da43b9867d0126 0xa9a0eec4e5059e 0x1f9c0ee8b630bae 0x6343dc87850ffa) (w 0xac07684db0ab6 0x136c40e40ed81d6 0x3b6075802b01da 0xac07684db103d)) (q (w 0x2be442240eb81d6 0xec2076c843107e 0xe5c4c8418d91d6 0x88456883d50b06) (w 0xb9c085894d0556 0x2de440a41dd8a92 0x211415b80ed04e2 0xec441140ed904e))) (q (q (w 0x25ac1d8422191d2 0x30e21a8c8230653 0xd6e38489111556 0x2324138832d0b2a) (w 0x2fcc1a8819516f2 0x121c0a681dd01da 0x3ac2248ba71182 0x1dbc42240ed88d6)) (q (w 0x22620a6c7c1107e 0x5143fc41dd8666 0x9c413e817b0476 0x1f7c134826f101e) (w 0x10fc19a899f1046 0x2dc107887110d2 0xd7c4598c2c86bf 0x23d45558a7f1572)))) (q (q (q (w 0x237447889110d96 0x1c4438487131226 0xb9c0a683d90e16 0x158422484170b22) (w 0x536075857b01da 0x1f14426876f10a5 0xb9c2358417029a 0x15ec5f880eb0af6)) (q (w 0x2e9c075414d81d6 0x25e40e982a286bf 0xa8e31d858b07ca 0xfd4127824d03b9) (w 0x13c44b882a30cda 0x24442218aed09e6 0x1c2c38488e90cd2 0x227c3f541dd856e))) (q (q (w 0x9d413b88151002 0x209c42281dd0b2a 0x1f043c6883f107a 0x9f43fc41dd8ea2) (w 0xbac4b682690176 0x83c41a8823049a 0x19b421e8099016e 0x293446e88f507b2)) (q (w 0x24443658c3b14fe 0x1c2c384871306b6 0x105c1af81dd0b22 0x114075801b0892) (w 0x6e076846b029a 0x11ac00d8ba71871 0xd2c4b2401b81d6 0x8b41128921095e))))) (q (q (q (q (w 0xac2bc85db0962 0x6e07585490036 0xa425040eb8906 0xbac0db402987f6) (w 0x11ac075846f102a 0x244415740ed8036 0xa8402285910e12 0x536224846b0036)) (q (w 0x776049848900e9 0x29cc07a82b30611 0x222c4fa814b0876 0x8fc37687fc8547) (w 0x2ec18382b10fce 0xa8c0a382d31362 0x1ff40578a288547 0x9c413a8b6f0242))) (q (q (w 0x206c19a881f0546 0x23d453f80b7087e 0x2934409809308e2 0x83c00d82a1008a) (w 0x205c01c844908d6 0x17fc38588dd029a 0x244438986cb0e2a 0xa8402285910e12)) (q (w 0x92a090c46b0036 0x11bc0db414d8092 0x122403a812105d6 0x11ac07580ed0916) (w 0x3b600d8a6f0036 0x4862f289bb0af9 0x1c2445089110051 0xbac22485910e22)))) (q (q (q (w 0xb2014c46b1072 0x2e0c40082751362 0x122424587070126 0x23c445084430882) (w 0x1c4419a83331226 0xadc2c880290e16 0x20e441e8845104e 0xbac3a887c10f1a)) (q (w 0x6c15080450afa 0x29ac007402988d6 0x9d40bd843b0476 0x131c5c1880f04de) (w 0x77421f843d016e 0x22b452688f505d6 0xe41998a7f016e 0x237447889110d96))) (q (q (w 0x1c24389835b1226 0x30ec2b0870b0e22 0x3b4090857d0052 0x6c15080eb008a) (w 0x1142c8844908d6 0x11ac075801b0542 0xa623580ed1872 0x6c01484830055)) (q (w 0xa601a89f48037 0x3ae238846f1559 0x93421f8983112d 0xc9419185ff049e) (w 0x1b453c8715110e 0x9ac2c882cf04e2 0x19dc01889e504de 0x3004235870f0d42)))))) (q (q (q (q (q (w 0x120c37c865f0d8a 0x11bc00880131126 0x72076c60b08e2 0x4c0768121974e) (w 0x182c238846f0022 0x4428289fd01d6 0x11bc23880130c16 0x1b5432b40ed8036)) (q (w 0x27944498413036f 0x28142e5826e83bb 0x1c3c22481dd0df2 0xc44f2889308d6) (w 0x4c30580110d42 0x3004075865f0d8a 0x11c4373846f08e2 0x48400d80ed08de))) (q (q (w 0x11c4009860b0022 0x44282801b08de 0x11bc00d80130c16 0x6c07540ed88e2) (w 0x6c44989e5117a 0x6e076846f08e2 0x3ae00d8c09158d 0x1ee4241899b1039)) (q (w 0x277c1fe8821103e 0x3ac00d8ac705d6 0x17b4159830081db 0x2bcc090c1f501ea) (w 0x96c39d881c83bb 0x9c45b780af0906 0x1c542ff843b03ba 0x1d243dc888b0b22)))) (q (q (q (w 0x1dcc40f88130f0a 0x115c17582cf041e 0x5ac0d9423b88a6 0x3b411d88208543) (w 0xff407582eb13be 0x210a075c01b158e 0xe4c5d540ed842e 0xa8e58488148477)) (q (w 0x3ac00d80ed0a9e 0xabe2a488a481db 0x1752076c01b01da 0xd6e173834b8036) (w 0xb9c1ad822b15c5 0x75c28b869c86b7 0x2624272881b1612 0x244c10787cd10c6))) (q (q (w 0x244455c870b0dc2 0xd7e1ec85910e12 0x181c248899f0519 0x244448983d903ae) (w 0x1c2c46e88f50e12 0x1c4445089cd0666 0xfa40c141d78b22 0x1ac32884e50f66)) (q (w 0x226c55e81d708ae 0x1bdc489820f0a32 0xd7c4638ab90e16 0x1c2448884170036) (w 0x1142c887111142 0xf641f880eb06b6 0x257c137428d81da 0x2614175835f84ce))))) (q (q (q (q (w 0x20741cbcb090d06 0x1e403e801b051a 0x207a146c0eb07e2 0x1f400d828d072e) (w 0xa361f880eb00f2 0x77647a81dd1115 0xa1c023818702dd 0xd3c0b5801f0ffa)) (q (w 0x2f424087e70792 0x2a620b7c1470176 0x15c419087fd0792 0x17b427c84910e2e) (w 0x10ec0b7888b01ea 0x10fc1968333066a 0x244c00283f707ea 0x1c4c36587110dee))) (q (q (w 0x2ae438588dd11ea 0xf642c887091222 0x11400d854f1612 0x83c1f880eb01da) (w 0x1ff402385a882df 0x774138827516de 0x204c21d85d5059e 0x1e40b7845708a6)) (q (w 0x1c2c46e87150bfe 0x164438489111572 0x153c584881b07b2 0x6c0028045051a) (w 0xfc407580ed06b6 0x153c58487b9041e 0x2c2440f801b051a 0x3ae00d828d0a9e)))) (q (q (q (w 0x3b61af897f04dd 0x3ae00d82af01d5 0x120c5fb82210e15 0x6c56383fd05d6) (w 0xe8c4e1416f81d6 0x18fc220844303e6 0x1de43c3856b0ad2 0x23a437086f71142)) (q (w 0x139c28c870b0e22 0x1f043a888410b22 0x2e120c3c83f107a 0x3ac110c01b05ce) (w 0x7e40fb89c0851b 0x237447a811b12e2 0x17520fcc5910e16 0xb9c00d834f8a92))) (q (q (w 0x1f8c0c3428d851a 0x3ac422801b082e 0x1524151418782de 0x75a0c3c01b030e) (w 0x1f745e885190d3a 0x244c107887110ee 0x1c244888ab90dc2 0xf642c8870b17ca)) (q (w 0x146414b88b683af 0x1de461b8c2d177a 0x1b841ec866d03ae 0x164438588e91876) (w 0x153c58482a683af 0xa34075841703ae 0x5be0c3816f0036 0x5bc2a48b090af9))))))) (q (q (q (q (q (q (w 0x3ac5f8801b01d6 0xd3c1ad822081d7 0x205a0b7c01b05ce 0x3b20c3cac705d6) (w 0x226c0bd881705d6 0x212c2c887111142 0x6c426884f030e 0x2342076c0eb00f2)) (q (w 0x6c24287290682 0x61e076816f00fa 0x75e210836515b1 0x88638586e10a2e) (w 0x6c40d851903ad 0x16440c3870b0dc2 0x2c220ebc81f103a 0x88600d81d70442))) (q (q (w 0x23440658b830f75 0x145c175849d065a 0x2284431828d9612 0x61c2c887110442) (w 0x75c21083170726 0x88603e801b01da 0x1c44450828d10c9 0xe4c18b82210b22)) (q (w 0x3b40c381d70842 0x1d2076c07d0036 0x29a41ac418780b2 0x75e4b483930476) (w 0x3ac2a78b09102d 0x88600d82af01da 0x28642b1827903b1 0xabc076854f0442)))) (q (q (q (w 0x1d2110c01b02de 0x9e603e8729115a 0x3b42a48b0906a1 0x3b6110816f0036) (w 0x3b42a7822113f1 0x2c24411428d8036 0x25fc4b142a38a9e 0x138c2458583030e)) (q (w 0x8945de82a315da 0x30e450c8483000a 0x3b42a7828d01d6 0x23a400d816f0442) (w 0x2084076c5910e16 0xd745c1804882df 0xc5c18d88d10196 0x2b4c21082790726))) (q (q (w 0x153c2a98985000a 0x1f40b78b0905d6 0xabc075885100f2 0x2fc4076835b0036) (w 0x9c439a40eb81da 0x1f9c2ff8775038e 0x156c41183b10e4a 0x12bc2438813096e)) (q (w 0xb3c2118bd9096e 0x9544f7822505d6 0x6c563822d00f2 0x120c075802b0aa6) (w 0x23e2075c0eb0056 0x154432f40ed8212 0x3ac0c3c0ed02df 0x1da110c01b0baa))))) (q (q (q (q (w 0x255213cc405090e 0x121419f848703ae 0x3ac00d84bb169e 0x10ec0e2806c851b) (w 0x2bcc35086f914be 0x5432b88830cee 0xb3c148820d0022 0x121c35e41c585d2)) (q (w 0x2c2c12b828f015e 0x2074161806d02d6 0x1c542ff85ab038a 0xa3407588150b22) (w 0x6c4ef822105d2 0x95c057828e838b 0x2d2c24382071616 0xba414681c50586))) (q (q (w 0x71600d89df0442 0x81e174820d0b89 0x1b6c33882370601 0xa3e4c189c0841b) (w 0x267c579820d09de 0x1c2c38a89130bfe 0x81c44184630742 0x1d9443a886d1016)) (q (w 0xa340e287d50f42 0xba440a82910b56 0x6c4ef8221059e 0xba4075816f01d6) (w 0xb940c3416f8442 0x6c075816f163a 0x61e28e874e82df 0xe401a86d10f21)))) (q (q (q (w 0x1d3c598856a838b 0x244445420789ca 0x2bcc10385ed0a3e 0x244438886f707b2) (w 0x12644cf81f50e12 0x260c385891309ca 0x165438a85ff00da 0x1b9437f8aac8123)) (q (w 0x133a103c0eb0036 0x1a8c0b98a9d02aa 0x8e430c85f50c8a 0x15ac2f483cb03e2) (w 0x29e43a78abd038a 0x1c2c37084e500da 0x145c2ca87110dee 0x2ab40938417040e))) (q (q (w 0x81e075801b0dca 0x95c02384bb0391 0x2dbc441806d02d6 0x2074075820704e2) (w 0x5bc00d89df102a 0x81e2298aaa8393 0x277c40f81c91041 0x45419841c98036)) (q (w 0x5b419182cf041b 0xd7c21d823f03f6 0x1be4366806d14f2 0x23d455c86d50d42) (w 0x5400986c507b2 0x1c3c449801113ca 0x1c2c46e87111802 0x1c542ff87091222)))))) (q (q (q (q (q (w 0xce455542218b2a 0x260c02984570d32 0x10ec57980910646 0x20a44178bef16b2) (w 0x2444413874d0f12 0x1c542ff81f50e12 0x1cf40df40918b2a 0x252c13d806f01ca)) (q (w 0x396493818f17c2 0xc1c08a851f1479 0x200411f83e913da 0x1b40b5898301ca) (w 0x1d443c6883f09ca 0x1c542ff87110dee 0x63c5cd41bf8b2a 0x5d44bf80768473))) (q (q (w 0x277c49380e5080a 0x221c4c181e081cb 0x1c240368a79133e 0x2bcc47a81f51226) (w 0x1c2c46e87150bfe 0x5b410641e18b2a 0x267c191823f03f6 0x1d545da880300da)) (q (w 0x244c384871103c2 0x1c542ff81f50e16 0x95a0f0c1c50b2a 0x183413e86050542) (w 0x10ec15882b30fe6 0x8fc52f890715e6 0x3940f088090ec2 0xb3c0fa8091037e)))) (q (q (q (w 0x3ac1d085510baa 0x5bc00d89df0936 0x17fc38888f10392 0x27a2048c5950e2a) (w 0x78641784e5171a 0xf3418783cb0c39 0x29e41688ad90e9e 0x1f043c6883f037e)) (q (w 0x1c4437b870b0dc2 0xa6c44341bf8b2a 0x165438586e1116e 0xd45938790841b) (w 0x2f6c401428d8072 0x1c4437b8b8d041a 0x8362ca85d50a2e 0x1ebc0a4811b00ad))) (q (q (w 0x20244e783e909f2 0xb441068761171a 0x1c542ff87110dee 0xbb42ea8517024e) (w 0x16543848911051a 0x2a740e88a9680af 0x1d3c56c88b70796 0x49c38586e114f2)) (q (w 0x7d43848911051a 0x8362ca87150bfe 0x1fcc150c0c70c1d 0x8345c68809120e) (w 0x145c0f081bf00ae 0x88409382ed0baa 0x165438886f70122 0x6c4ef80eb082e))))) (q (q (q (q (w 0x1f9202bc1c902de 0x9b45c68269018e 0x24613885d50aa2 0x39649380e513c9) (w 0xc841b983d1073d 0x95c4c4800b0b5e 0x1b4385816b1226 0x39432b85910b3a)) (q (w 0x39440441bf84e2 0x9d404882ed037e 0x3ac00d805704ee 0x4a424040578392) (w 0x1c24488845714fe 0x392048c7130d96 0x26a072cb8d05da 0x7c12780fb017a))) (q (q (w 0x124c21f832307da 0x19f4369899f0922 0x26e1ec8147060e 0x1fdc5b482950e31) (w 0x1b842ff88b70542 0x145c2f486f30df6 0x8fc27282ed0baa 0x4a608a812081f7)) (q (w 0x4a433f81fb14e5 0x8fc04d843b1116 0x173445b409b89ca 0x139428f81d10bd2) (w 0x9640578b4a8253 0x6fc204800a837f 0x26c13882730fee 0xe842a889f30252)))) (q (q (q (w 0x39440680fb0bf6 0x1e943b4801b01d6 0x21bc42188330fb2 0x7240b7805710a2) (w 0x2f7c5ce8bfe80af 0x224c1af409b85da 0x2a741ab40fb8022 0x222c26986850bda)) (q (w 0x2ad2094c2d10536 0x28340948af314aa 0x49c15087f50296 0x26c2ea851701f6) (w 0x221c3b287a10faa 0x1b8421d884f04ea 0x244438881fb0e16 0x17fc38986cb0e12))) (q (q (w 0x1cda07dc4630e2a 0x28e405541298562 0xc8c248895b09c6 0x25c42f988990c4e) (w 0x15442ea82cf15e6 0x244c0fd85ff01f6 0x1c5421d824f049a 0x118c443870b0e22)) (q (w 0x2f3c072880b04ea 0x213c43a883110da 0x21043ea87a10eca 0x105c0b781c900ae) (w 0x15e00d89df01d6 0x15ac3d9823d1535 0x181c4de8a070bd2 0x158440d85191136)))))))) (q (q (q (q (q (w 0x1c4445086f71226 0x1ba2072c5910e16 0xb0c07288810c0e 0x15aa072c0570ac2) (w 0x301207dc23d09d2 0x93c12685ef0d3e 0x18fc46388130cda 0x244447a881b0a32)) (q (w 0x244c46e86e11142 0x71438587110e12 0x205c40a83d90b22 0x39602b841701ca) (w 0x20720b7c335040d 0x2e9c43240e581ca 0x3945d3881e837f 0x156447f85fa81cb))) (q (q (w 0x39607288208393 0x7862ec858d077d 0x792040c47b0101 0xd7c5fa816503fa) (w 0x2b8c47c81030216 0xb943d181658586 0x3ac00d8b1d040f 0x8362b080e500ae)) (q (w 0x8862ac8ac30dcd 0x2aac28f84570c31 0x1a4c3518339180a 0xc8c2f580090bde) (w 0x19b44c4824f049a 0xf643cc87cd0eba 0x9b6370891310c6 0x17fc0a385650121)))) (q (q (q (w 0x1c2c46e81dd0e2a 0x9b20eec7150bfe 0x164438587091222 0xe8441e882d082e) (w 0x6c2b080eb0442 0xfc13e84148443 0x4401d804106c2 0x17541768bdf173a)) (q (w 0x60a01fc5610ab2 0x26040e8829714be 0x17ac004864d0d46 0x85a020c24f049a) (w 0x10210bc0570ac2 0x1804127824d155e 0xb2c07380b48083 0x252c5f086d506b2))) (q (q (w 0x5ac4f483210792 0x1a0c27289890e9e 0x5ec020856116b2 0x226c55e863f065a) (w 0x6c0028519139a 0x244c38481c507b2 0x1c4445086f70dc2 0x237447a87150bfe)) (q (w 0x105c1d085910e16 0x17544bb835e84db 0x11c352888e8537 0x9c413a8b6d1012) (w 0xe842b0852503ba 0x22620eec7d10b22 0x7e404080bd0f66 0x115c4d8809114fe))))) (q (q (q (w 0x1c2448889131216 0x1c2c46e843b11ea 0x20407a86668103 0x1c542ff86f715e6) (w 0x237421d87d111ea 0x1c44450863f0e16 0x11c12340818b22 0x9d45b68809048f)) (q (w 0x127c0bd808104e2 0x10ec14d82cf03ba 0x71403d85610d06 0x20bc2c887111142) (w 0xfc1d0821704da 0x834002822101d6 0xfe072801b00ae 0x2062ac8ac30e1d))) (q (q (w 0x17a43d98ae10081 0x2ed4272806d0646 0x1e443e287550ac2 0x3f20eec84d01f6) (w 0xe840ee40fd822a 0x22842ff889b0102 0x1c5448986e10dee 0x164438587110e12)) (q (w 0x2134597884b1052 0x1584106803f1072 0x15c075801b082e 0xbb4600403f81ca) (w 0x2064208b2d114e 0x2c741728b2d0ab1 0x22b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,0x9d04680b403c01d809404601c),(2,0xe907303781b60ba),(4,0x332042011004800c004),(5,16980213949),(6,0xd705f02e016e09f),(7,0x164036013008402900e0048020006),(8,0x6702b813c093),(9,0x6702b814609e),(10,0x67030c15c09e),(13,17114587355),(14,0xf00610288124070),(15,0x26010805202500e0048020006),(16,0x8c0260070005),(17,0x1f00ea07301fc0f006f),(20,0x13805c01e00c005c024010),(21,16711991515),(22,0x5982c8128033813809804201c00a403c01c009004000c004),(23,0xab016c0ae046),(24,0x610288124007),(29,0xce057028813c089),(30,0xde06b8308144092),(31,0x7f83f41f00ea06d83580f2071),(32,0xce85a828007903881b80d605a029013808403b013804000c004),(33,17716936713),(34,0xe606d8358174078),(36,11275534473),(41,0x33204c0160070020004),(42,16980074605),(43,0x3fc1fa0f8075039c1b60d6),(44,0x7583781b60c3),(48,13691617436),(52,0x7c83a01ae0b8),(53,0x32a04e0170078020006),(54,66528037658660),(55,0x5c0290130097),(56,0x17e03f81c40d603b),(57,0x61028813e092),(58,0x6102bc144092),(59,0x678308144092),(63,0x1fc0d606702f015c0aa016),(64,0x3fc1fa0de05b82b80e0054),(69,0x17003881b00be04f),(70,0xbf01fc0ce02f),(71,0x19d03f815c0a404f),(72,0x17902b81540a001f),(75,0x6702b813c07d),(77,0x3fc1e00ce05f82dc15c070),(85,0x11400e006002a012),(86,0x11402a007002a012),(90,85772108734610),(95,0x11600f006002e012),(96,0x11602b007802e012),(102,0xff05b829813e093),(103,10403119253),(106,0xb604f026012e092),(107,0xd604f026012e092),(109,0x5c01f80f005401f00dc06c),(111,0x34203e01e00ec06401a),(114,0x3fc1fa0f8075036c1ac0b6),(116,0xf9074039c1ae0a8),(117,17114554543),(118,0xfd06d82f817609f),(119,0x17e07f037019c0bc026),(120,0xeb05f02ec14609a),(121,0x1b00b8054828413c096),(122,0x71027013006201e00e004000c004),(124,0xb604c02100ec05802200d804000c004),(125,0x17003881b80d602d),(126,0x28007102880f807003001700b000c004),(127,0x30a05a00f0070036012),(128,0xff07e83c41d60de),(131,0xde06d832813e093),(138,0xff07e83a81cc0de06702ec16e0ae),(139,0xca05000e003c01c00b005001d),(142,0x1d60de06d830c17609f),(144,0xc485000e204e02600f807603800f007000c004),(145,0xfd07683ac132095),(146,0x7e033815c09e),(148,0x5e81e407c019),(150,0x2ac05e02b814807e01f),(151,0xd404e026012c08402c0110070024004),(153,0xba051827813809b),(162,0x5800e005e027013005c02c00e006400c004),(166,0xe806c0318150098),(167,0xbb05c02dc15e0a9),(178,0xfd075036c1ac0be05d82dc15c09e),(180,0x3ac1bc0db06102f817609f),(183,0x156033815c0aa04f),(185,0x12401600a004a022),(188,94569275629730),(192,0x166038819c09c04c02100b003c01c009004000c004),(193,0x12601700a004e022),(194,0x9404980cc03801800b8052008),(195,0x7903881ac0a004f),(198,0x17907e03a817407d),(203,0xb605702a014e0a2),(204,0xe605702a014e0a2),(205,0x3e416e09603f81c40d6067),(206,0x7f03e41b60bb),(209,0x1fc0fc078039817403a),(214,0x7f83f41f00f106f036c16e078),(215,17181909145),(216,0xd705f02e016e099),(217,0x4a021003801800a4048018),(218,0x17f03f815c0aa016),(219,0x33816e0ae053027812c028),(221,0x17c07e03a80fa03c),(223,0xff07e83980e0066),(225,0x1d60de06d82f817609f),(226,0x6b01e40aa007),(227,0x1f20e806382c01520a6),(228,0x1fe0f807803a81cc0de06702ec15c078),(230,0x6900fe071037019c0bc05702a807000c004),(235,0x3e01e00e806b032c18c0a9),(236,0x1d80eb06502fc1740af),(239,0xeb05f02ec15e09a),(240,0xff07e83e01e20de06d82ec15c078),(241,0x7f037c1ac0af),(243,16980476108),(250,0xa000f8070011),(252,0x6100f205702a813007a010),(253,0x1a903580ec05a029),(255,0x1d40be05d82b814409a),(257,0xc205c02a0144097),(258,0xde06d82d8130097),(259,0x3fc1fa0f007783a81cc0db06b02ec16e0ae),(273,0x1f80f007302600fe018),(276,0x5e02ec15e09a),(281,0x1e00ce06102b813c070),(284,0xff073833c16e0a9),(285,0xf0074032c18c088),(288,0xfc05d02e0136098),(289,0x3c41d00b805b82bc152088),(290,97318457409704),(291,0x3c01d00b805702a414c099),(292,0xe705c02dc152096),(293,0x74036018c088),(296,0x1fa0eb06d82f4176093),(298,16711901371),(316,0xe706f036c19e092),(326,0xab03580aa007),(327,0x28007903600f807002d),(333,0x16607f83781ac0be05b8278124067),(336,0x5f02dc13e099),(350,0xd082e00fa06b),(351,0x17c07e02e80fa06c),(352,0x1d40be05d828813e09a),(354,0xf905d82dc15e0a9),(355,0x1fa0eb06d833017c0bb),(358,0x17f04b81fc0ae055),(366,0xbf01fc07601f),(367,0x32807e01f80e805c01e),(376,0x33a0ea07302d80fe05e),(377,0x8003f41bc0db),(380,69827377897575),(383,0x7f03881ac07c029),(393,0x14a02f8168096045),(394,0xce86140aa04201d808800c004),(395,0x7503381960c5),(403,0x14402a013008a042),(404,0xfc07502e80fa079),(405,13691822274),(411,0x14602b013808e042),(412,0x146033013808e042),(419,0xe606b033818e0c2),(420,0x5581cc0d603f81980aa016),(421,0x7f83b81b60be),(425,0x1a103701b00d602a),(426,16711901347),(427,0x7902a814808801d),(432,0x1e00e806c033818c088),(433,0x1ae0b805b82a4146099),(439,1785981),(440,25502392365),(442,0x36c19a0cb05d0288136092),(450,0xfe07501c40de067),(452,0x7f02600fc021),(453,0x8003e41d00b7),(454,0xb0017809a020),(456,2916429),(457,16107839691),(458,0xf007501fc0de054),(460,0x7c835c1700a9),(466,0x166037019c0a204f),(467,0x6100e206d0260070020004),(468,0xbf01fc0a204f),(472,0x17c07e03a817407d),(481,0xb80540288130092),(486,0xb801c40dc04d),(487,0x150038014409c04c),(491,0x7501a809c04c01700b003c01c),(499,0x31a05b029808800c004),(500,0x7903881b80d8029),(505,0xfe07503980de054),(508,14362320982),(510,0xff07383781760af),(516,0x6f036c19e0cd),(520,0x1bc0d706702b813c092),(527,0x1d60df06d832c17c0bb),(530,0x6d832813e097),(559,0x17e03f81b80b604f),(561,25233924137),(562,94569275646117),(563,12617973797),(588,23891640325),(594,0x10007f83b816e0af),(595,0x8003fc1f80ef06f033816e07c),(598,0x3fc1de0e706b82dc14e09f),(606,0x1f20e7068033c1880a8),(607,0xda06702b813c07d),(618,0x188038014409c04c),(619,0x17e03f81ac0ce057),(634,0x6f036c19e0c7),(639,0xeb06d833017c0bb),(641,0x10007f83c416e0af),(644,0x17003881b80d802f),(646,0x7e83c41da09c),(647,0xfd07882ec170099),(648,0x3a815007d03881b80a803b),(659,0xbf01fc0e204f),(669,0xf906702dc15c09e),(682,0x5c01e00ea07302a00dc066),(683,0x6602b0136095),(685,16711999641),(686,0x6602ec148094),(687,0x1a107803a80fa03c),(691,0xbf01fc0bc01f),(697,69827109249083),(698,0x1fa0ed075833815c09e),(702,2064566),(703,16913399920),(704,0xb001780a001f),(706,0x184038014409c04c),(707,0xb201f40d6024),(708,0xfe07103601ac09403e),(723,8120729636),(737,0x17e03f81b80bc03b),(739,0xfe06e02f014807c032),(751,0xff075039c1b60d7067833017409e),(755,25233924121),(756,0x17003881b80d8029),(757,0x312042011004800c004),(758,0x31204c0160070020004),(759,0x31a042011004800c004),(760,0x322042011004800c004),(762,0x33204e0170078020006),(763,25636626463),(764,0x7f035819c0bc026),(765,0xf806702b813c078),(766,0x13c03e00f407402c),(767,3547457),(768,27716632626),(770,3252489),(771,0x7803a816c06d),(772,0x17e03f81c40d605e),(774,0x31804c0160070020004),(776,0x32a04c0160070020004),(777,0x6840d803c01800b4054024),(778,0x30a04e0170078020006),(780,0x31804e0170078020006),(783,0xd081f40e203b),(784,0xf905e02b0144094),(786,3252501),(788,3186967),(790,0x26007001e80c405c028),(793,0x17e03f81c40d6057),(794,3449113),(795,0x17e03f819c0bc02f),(796,16980082797),(797,3186971),(798,3219739),(799,0x166037019c0ae043),(801,3219749),(805,3186983),(807,3252519),(810,3449129),(811,0xce05702a013c028),(812,3186987),(813,3219755),(815,0xff06702ec15c09e),(816,28253503538),(819,0xb805001fa07103700f8070030),(820,3416379),(821,3416411),(822,27985068082),(824,0x3e013007a03a0160070020004),(825,0xfe07d02a813809803f016004000c004),(826,0xb505280dc06c035816809c045),(827,0x610288124005),(832,2629913),(833,15705358483),(834,3219787),(835,0x7e83c41d60cc),(837,8388976681),(838,3285317),(840,3187015),(842,11476992165),(843,3285319),(845,3187019),(851,15436062822),(853,0x8003e416e099),(854,0xf205e02b814808c038),(855,3449173),(856,0xa000f0070011),(857,0xf205e02b8154070016),(859,3449175),(861,0x14003680e005a020),(863,0xbd05d0278136092),(864,0xbf01fc0ae01f),(865,0xfe071033817807c026),(867,0xbf81780a0020),(868,0x1e20e80668318188088),(869,3514721),(873,3449189),(874,0x5b82a414c096),(875,0x1fc0e206e0360178076029),(879,3383659),(880,3416427),(881,0xff07c83c41ce0b8),(882,0x1fe0e706f033c1740b6),(883,0xe606702b813c066),(884,11073953900),(885,0xce0570278130018),(886,0xfd07582f0152099),(891,3481969),(892,0xea061028812406a),(894,0x3601ae0b70548280132088),(895,0xff07703781b609f),(896,0x7583781b609f),(897,0xfc061028812407c),(898,0x6102d8144092),(902,2891897),(903,0xd606702b813c056),(907,0xb201b005a029),(908,0x14001e00c0052019),(909,3473529),(910,0x7d03c81b0078038),(911,0x7c839c170099),(915,0x7682f01700ad),(916,0x3a81bc0db0670308174097),(922,0x5c02a0144094),(923,66524614721561),(924,0x61028812e095),(926,0x7802f41620ae),(927,0x2fc0f007303580fe03e),(928,0x1e00e605d01fc0de03a),(929,8120844338),(930,0x7f03c81ac0ce03e),(931,0xfc07c03a80f006d),(933,0x17e03f81b80b6057),(937,0xdf06b026012e092),(939,0x7e83b41d609c),(941,0x1fe0de06d83381760ae),(943,0x17e05d02d80fe06e),(947,0x3fc1f80f8077839c1bc0be),(949,0xbf05980fe067027013005801e00e004000c004),(955,0x17e0b301fc0ce02f),(957,0x7502600d4021),(959,0x7f83c01d40e606f033817c0ae),(963,0x2d407103601ac0ce04a),(965,0xb503f81e00ea07301f80d804a),(967,0x2fc0f007502d80fe05e),(969,0xfe07103601ac0bc030),(971,0xbf01fc0bc03b),(973,0x17e05d02d80fe05e),(975,0x7503680fa06a),(979,0x39c1b60d705b829c13c096),(981,0x1d00d00630310150098),(983,0x38814405c02c00f007000c004),(985,0xb201b004e023),(987,0x18901600a004a022),(989,0x7c03c01cc0d00630310150098),(991,0xfe07e03c01cc054),(993,0x7e833015a094),(997,16980476091),(999,0x3e01bc0db06702ec15c078),(1001,0xbf01fc0ce04f),(1003,0x1cc0b805b82a0148098),(1005,0x6b82dc14c099),(1089,0x5b02a00f2039),(1090,0xb3031c0ce026),(1091,0x7902b8154070032),(1092,0x1d60db05e02ec15a093),(1093,0x31004e0170078020006),(1094,0x4e02100b804401e009004000c004),(1095,0xff06d833c144092),(1096,0x7f83ac1b60cf),(1097,0x6702b814e09e),(1098,3137657),(1100,0x30a042011004800c004),(1101,0x16603881ac0ce026),(1102,0x6f036c176093),(1104,3481959),(1105,0x75830813e092),(1107,0xff07e83c41bc0cf),(1108,0x8003f419a0cb),(1109,0x2ac0fe07e03580f8016),(1111,0xff077839c18e09e),(1112,0x2fc0f007503980fe05e),(1114,12617678885),(1115,0x16a03881b80d602a),(1116,0x39c1bc0d705b829c13c096),(1117,3088743),(1118,0x7c82dc14c096),(1119,0x6702fc14e09e),(1121,0xfe06b03381780a4032),(1122,3137879),(1123,0x2cc156033815c0a404f),(1125,27649843256),(1126,0x79037019c070026),(1127,3088681),(1128,0xff06d835c18c096),(1129,0x17e03f81c406202f),(1130,66527836299334),(1131,3383679),(1132,3137913),(1133,0x7c83a01b00a9),(1134,3416405),(1135,25703686200),(1136,27918278712),(1137,0xdb06b831813e096),(1138,0xbf01fc0b603e),(1139,0xbf037c0fe03e),(1140,3416445),(1142,0xe706f035c186096),(1143,0x10007f83c41ce0be),(1144,3481897),(1145,0x7c82f816e096),(1146,0xaa015c0aa005),(1147,0x1fc0d606702f015c0aa032),(1148,0x7e82f817609a),(1149,0xf906f035c16e099),(1150,0x7f03c817807c038),(1151,0xff077037817609f),(1152,0xbf01fc09e03e),(1153,0xfe06f82fc16c0ae),(1154,16711876777),(1155,0x7903880f8052019),(1156,3088705),(1157,3449209),(1158,0x2cc07f035819c08c026),(1159,3514649),(1160,3383639),(1161,3416421),(1162,0x7f03c81b80bc038),(1163,0x25007101c00a404c008),(1164,18858582072),(1165,0x17e0b001fc09e020),(1166,0x8003e41b00b7),(1167,0xb3031c0dc067),(1169,0x14003680f807002d),(1170,0x1fe0e8073833c16e0a9),(1171,0x7382dc152096),(1172,69827109437502),(1173,0x10007f839c1bc0cf),(1175,0xbf01fc0ae03e),(1176,0xff05e02ec16e09a),(1177,0x7f033815c0a404f),(1178,0x16603f81c40ce026),(1179,0xee073831815e0a9),(1180,0x31005f02380fc05c010),(1181,0xaa03580aa005),(1183,2916357),(1184,188421),(1185,0xfe05f82e814e09e),(1186,0xfe06f82fc1740a7),(1187,0x3fc1ac0ce05f82dc15c056),(1188,0x17e03f819c0bc04f),(1189,0x5e02dc1520a4),(1191,2973817),(1192,0x7c83a01b00b7),(1193,69827109306430),(1195,24025817095),(1196,0xcc04b0238088024004),(1200,0x73019809c04c01700b003c01c),(1203,0x3a01ce0b805b82c0152088),(1204,1663173),(1206,0x6702b811c05c02200f0048020004),(1207,8121057348),(1208,0x30804c0160070020004),(1209,0xff07e83c41d80bc),(1210,0xb3029c0dc067),(1212,0x30a057029808800c004),(1213,17181941947),(1214,0x14001c00b404a020),(1216,0xb505280dc06b02d013808402a),(1217,0x14001f00e005a025),(1219,0x5b829812c03f),(1220,0xb201c40d6044),(1221,0x7f83f41f20ec),(1222,12349374525),(1223,0x7f83f41e20ec),(1225,0x16603f81ac0ce026),(1227,12348334101),(1228,0x7c82f016e0a4),(1230,0xfd07c83c41ce0b8),(1231,0xb201ac0aa04d),(1232,0x1da0ea05e02ec14409a),(1235,0x1d40e605401fc0de028),(1236,0xfc06702b813c07c),(1237,0x16603f81ac0ce046),(1239,0x2300290100064028008),(1240,0x7901e00ec07001f),(1241,3449191),(1242,0x28007f01e00ec070019),(1243,0xbf01fc0b603b),(1245,0x10007f83ac16e0af),(1246,66527701696548),(1247,3137895),(1248,8121057316),(1250,0x10007f83ac1ae0cf),(1251,14899962053),(1252,0x8003e41d00a9),(1253,16980475965),(1254,0x16603881ac0ce046),(1256,0xd605d01fc0be03a),(1257,0x7803781b60d1),(1258,0x7f03c81ac0ce05e),(1259,0xbf01fc0dc03b),(1261,3023169),(1262,0xce057029011804c016),(1263,0xff07e83c41ce0de),(1264,0xbf02fc0fe06e),(1266,0x6702b813c097),(1269,0xab81fc0dc05e),(1270,0x17003881b00a0029),(1271,0xff07e83e41dc0de),(1275,0x5d0270136097),(1276,0x1fe0fc07c03c01dc0de),(1277,0xde06b831817e09f),(1279,0x10007f835c16e09f),(1281,0x6f036c17e09f),(1282,17181941995),(1283,0x1a903881b00ce02f),(1285,0xfe06f82fc1740ae),(1286,0x2c015602b814809e020),(1287,0x7803b41d409d),(1288,0xe705f02dc146096),(1289,0xe705f02e016e0a9),(1290,0x6d015c0a8053),(1291,0x15602f015c08a043),(1292,0xff077036c1ae0be),(1295,69827109437531),(1296,0x17e03f81ac0ce05e),(1297,0x7f837817c06f),(1298,0xff075839c1bc0be),(1299,0xe806f836019e088),(1301,0x7501c40da054),(1302,0x13a08d016807c03c01d80a803c01c),(1303,0x2000f1076037c19e0b0),(1304,0x3420de06d81f40dc06b),(1305,0xb003440bc020),(1306,0x7683a815c0ab),(1309,0x7f03580fc053),(1311,0x7583781b60cf),(1312,0x7f03681ac05f),(1313,0x73836c1840be05b827c136096),(1315,0x8003f419a0c5),(1316,0x7f02f0148076032),(1317,0xb201ac05a029),(1318,23623090193),(1319,0x8003e41ce0d7),(1321,0x5900fe06f03580b004801e00e004000c004),(1323,3137857),(1324,0x17003881b80a0029),(1325,0x14003880f0052019),(1326,2679109),(1327,0x28007903880f8078029),(1329,14698537114),(1330,0xde06c035c16e099),(1331,0x2e007103601ac0ce029),(1333,0x7c03801b40d404c0160070020004),(1334,27985420365),(1335,0x7f83f41e20eb),(1336,0x30a055029808800c004),(1337,0x18902a80b0020004),(1338,0x17e03f81ac07c02f),(1339,0x17903e80f807001d),(1340,0x7903881ac088038),(1341,0x34a0f806b01e00aa032),(1343,0x15602f015c0aa016),(1344,0xd28154086032),(1346,0x2a813805c02c00f004000c004),(1347,0x6602f415809b),(1348,0x12801c00a4048011),(1349,0x6202fc07f01f00c4042006),(1350,0x7902f80f8078038),(1351,0x73835c16e099),(1352,0xfe07c03580f005f),(1353,0x312055029808800c004),(1354,0x15603f815c0aa016),(1358,0x14a02d0138096045),(1359,0x7f836c1ae0ca),(1362,14698496159),(1363,0x3e01ce0d70638288124078),(1365,0x15602f015c0aa046),(1366,0x6702d815c09e),(1368,0x166037019c052023),(1369,0x6f035c16e099),(1370,0x14001f00c0052019),(1371,0x17e03f81c40d603e),(1373,0x5e02e015a0a9),(1374,0xb801c40dc011),(1376,0x7f03881ac0bc044),(1378,14698406047),(1380,0x5f026011c07e02e0160070020004),(1381,0x2600b00500250110070020004),(1382,0x12a01d00b0056027),(1383,0x7c82f816e0a6),(1384,13691756731),(1386,0x1cc0b805b82a0144096),(1387,0x7e03b41d409d),(1388,0x16a03881b80d604a),(1389,0x5502280b004401c009004000c004),(1390,0x2fc0ea07302e80fe05e),(1392,0x1540a602c0140094044006),(1393,0x7e82f81760aa),(1395,0x8003e416e0a9),(1396,0x6f035c132096),(1397,68727597793340),(1398,0xbe01f40d803b),(1399,16980582641),(1400,0x16603f819c05e029),(1401,0xa000f807001d),(1403,0xff073835c16e0af),(1405,0x6140fe06f0358078020006),(1406,0x16a03f81c40d602a),(1409,0x166037019c0be04f),(1410,0x2020ff07e03e01de0eb),(1413,0x7e82ec148094),(1414,0x6782fc1740b6),(1416,0x14005e80f8070019),(1417,0x1fc0fc07801f00de067),(1418,0x14001e00e005e027),(1421,0x7783781b60cf),(1422,0xff07703781760b7),(1423,0x2d40e603881ac0a804a),(1424,0x7802fc1620ac),(1425,0xbf01fc04201f),(1426,0xff075836c19e0be),(1428,0x3f41d60de06d82fc17a0bb),(1429,0xab016c0ae016),(1430,0xff07e83c41bc0be),(1434,0x15603f816c0ae016),(1435,0x17e03f81ac0ce03e),(1438,0xff06b82dc14c09f),(1440,0x1bc0d706302d813c092),(1442,0x7682e015a094),(1446,0x1fa0f107703ac1940aa),(1447,0x1dc0e8073833815c09e),(1448,0xff074039c19e0a6),(1449,0x78839c19e0a6),(1450,0xbc81fc0dc03b),(1451,0xd605401e40ac039),(1453,0xf9075839816e0a8),(1454,0x1ac0b604e02580b805801e00e004000c004),(1455,0x7e833017a0bb),(1456,0x36817e0bc05d82a8138092),(1458,0x1e20e907303781b60ba),(1459,0x1d00b805682a414c088),(1460,0x14003880f8052019),(1461,0xea06b01c40da056),(1462,0xea04c01e40d4039),(1463,0x5b02600f2039),(1464,0xeb06f036c1760ac),(1465,0x2ac0ea06b01fc0d4016),(1466,0x3b81d80eb06502e815c0ac),(1467,0xff05c02dc15e0a6),(1469,0xee073835c1520a6),(1472,15503384722),(1473,0x5f02dc15e0a9),(1475,0x7102880f407602e016007800c004),(1476,0x11602b007802e015),(1477,0x1ce0d706382b814409e),(1478,0x7382f816e0a9),(1480,0xfe06702b813c07e),(1481,0x73835c16e097),(1483,0xe706b82f816e0af),(1484,0x1fe0d706302dc15c093),(1486,0xff067030c17e0b7),(1488,16711491737),(1490,0xff06f835c15c0a7),(1491,17114833137),(1492,0x1fe0e706d835c18c092),(1494,0x6f036c17609f),(1495,0x166035819c05e026),(1496,0x166035819c05e029),(1499,0x3f81e00ea07301c00bc026),(1501,0x17f03880f8052019),(1502,16912957498),(1503,0xfe07803580e005f),(1505,17046683773),(1506,0x7f03c81c40d6057),(1507,0xe606b01fc0cc05f),(1508,0xfe07e03580f805f),(1510,0x6b02e80a603a),(1512,0x2c80fc07803a80f8044),(1513,0x7e033417a0ba),(1515,0x5e02a4132094),(1516,0x5d0278136095),(1517,0x17003881b80d6029),(1518,0x7f033c17e0ba),(1519,0xff06702fc16e0a3),(1520,0x5b82a4148094),(1521,0xbc02d8130079),(1522,0x7e03c01d406d),(1523,0xf007683a81960ac),(1525,17047715966),(1526,0xea03881bc0ce054),(1527,0x3e01e00ea05d0110074038),(1528,16913465464),(1529,0x7e03e00f0055),(1532,0x2c80fe07803a80fc044),(1533,0x610288136097),(1538,0x2d41640a501c40dc06b02d015409c042),(1541,0x7e03580f8053),(1542,0x6702fc15c097),(1545,0xf007503980fe06f),(1547,0xea05d01fc0d403f),(1548,0xfc05d01fc0f803f),(1549,1491069),(1553,0x6d8328174095),(1554,0x2e007d03881b80d6030),(1555,0x2fc0ea06b02e80fe06a),(1556,0x17c0ba05b829813809b),(1557,0x1fc0f007783a81be0ae),(1558,16913350762),(1560,0x17e03f81c40ce03b),(1561,0xf905e0290138092),(1565,16913317990),(1567,0x7c82dc150094),(1569,0x7f02d807e03b),(1570,0xde06d832817609f),(1574,0x1d40bc05d82b014409a),(1581,0x2fc0f007503980fe03e),(1582,0x1fc0e206c035819c0be04f),(1583,0xc205b8288132097),(1584,3137899),(1585,0x17e05d01fc0dc054),(1586,92369178271801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2454559 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac5d3809b0efd 0xb940b2409b8036 0x15c04d807b01d6 0xa6a0b2c03f01ca) (w 0x164438888a10d06 0x6c072807b00ae 0x252c39e81c083bb 0x9ec44781750312)) (q (w 0x7061e780908313 0x1aa40e08bb11509 0x9d40fd8af300a6 0x1c542ff87111142) (w 0x16443858913133e 0x8340c4880a841b 0x1e843ea83a10d06 0x229c41880050eca))) (q (q (w 0x5940ee82cf0102 0x6fc00d80eb0136 0x20602b80e5007e 0x2f7c5ce80110df1) (w 0x21b459688a705da 0x2cb445389468137 0xfc04d8081109e 0xfe07280eb0036)) (q (w 0x6c58e81ad040d 0x3ac0728057008a 0x15e2be803f807e 0x174c2f285470eb5) (w 0x3ac00d8b1d05ca 0x2112040c057007e 0x26e01f80810652 0x17944fc892b094d)))) (q (q (q (w 0x5962438c5e81cb 0x9d43fc880f124e 0xf2404841ad84ee 0x8d411b85831116) (w 0xfbc27180ab156a 0xc5431283230922 0x7ec53989710c1a 0x10ec21f8239101e)) (q (w 0xf64443824f049a 0x20d43d4876d0fba 0x1c441d082cf10e2 0x1c2c46e89130e12) (w 0x6b42ca87150bfe 0x175417689a9090a 0x12cc075801b0a82 0x20402b801b01ca))) (q (q (w 0x1cd2048c09b007e 0xca404840e5890e 0x214a048c03f0102 0x20401f80910652) (w 0x127c31f80408123 0x1c5437088a10bfe 0xe8438587110e12 0x27e42ac85910a32)) (q (w 0x1ea43b687dd10ee 0x106438886907b2 0x6b6434891f06b1 0xc5c212897504dd) (w 0x22841508415035a 0x145c43480050e22 0xbb42e985d50aee 0x20441a80411352))))) (q (q (q (q (w 0x15c04d809110a6 0x105c00d80eb007e 0x179c15087f8835b 0x3ac4d482ed035a) (w 0x134a02bc03f00ae 0x222c54e81d10a5e 0xc8c00485eb0d46 0x2435481c0835b)) (q (w 0x1c2c3708323035a 0x169c2778aca835b 0x1f7410681ad0922 0x93c48987a90eda) (w 0xf64385866d049a 0x21c4434843b087e 0x175416783a10ac2 0x20d402080570a8e))) (q (q (w 0x26c04888530102 0x6c20b80eb007e 0xfc0c640418b22 0x1062c880410102) (w 0x2fc202bc7670ba9 0x16da01fc03f0082 0x6c59480eb0aea 0x23fc01f85d51122)) (q (w 0x94444440418036 0x424078807316e2 0x6c0758aad023a 0x2041748aac8103) (w 0xfc020854d01d6 0x197c1bb8c448083 0x1041728b25058e 0x10601f80eb0036)))) (q (q (q (w 0x70c0758b250249 0x206020801b007e 0xba402080eb0249 0x10601f88910102) (w 0x17ec08e82e902d1 0x2b1417740819122 0x2461a5804101d6 0xc2427c81490bd9)) (q (w 0x1ca04dc23f07d2 0x60c0eb8151020e 0x9d404d40f18ffa 0x185432781f901e2) (w 0x1c542ff888b0c32 0x207c3dc88f5038a 0x1c2c46e843b024e 0x6c01f80590b22))) (q (q (w 0x1c4437b86668137 0x2dba078c7150bfe 0x1ff40788271048e 0x26c168821102fe) (w 0x127c0bd849d065a 0x207c4098aad02de 0x228400285171036 0x164438489110e22)) (q (w 0x152c0758041102a 0xfc00d81010122 0x108401d823a8123 0x2f7c17683470137) (w 0x1408085d500b2 0x3c600d80eb0906 0x3ac24187010dcd 0x8ec21041098036)))))) (q (q (q (q (q (w 0x6c009809a823b 0x334451409b81d6 0x26c28b849f02f6 0x140848059068e) (w 0x1c44450804101e2 0x40404884830b22 0x205c048c03f0036 0xe4c4b483588137)) (q (w 0x9bc0638421082a 0x127c24e817b065a 0x175428b8041000a 0x1c44450870f05da) (w 0x26c241884b0b22 0xfc00d810101d6 0x24601f88910122 0x2c142e9409b8afa))) (q (q (w 0xbb409240c78baa 0xfc04d8091018e 0x6c51f801b01d6 0x120c0224091807e) (w 0xfe01f80410122 0x6c44e8bad0821 0x1042020c03f01d6 0x4e421140458022)) (q (w 0x1141a1809191c6 0x286400d8b2d0ab2 0x234204dc0eb007e 0x10404d87290952) (w 0x286400d8b2d0ab2 0x15c04dc0eb007e 0xfc07580451406 0x235461d40578036)))) (q (q (q (w 0x286402b8517065a 0x3ac0228a030136 0x114048801b007e 0x15e01f801b01d6) (w 0xf2048c0c915d1 0x26e24584dd020e 0xdf404d40c78676 0x28640758045153e)) (q (w 0x2b1402b801b007e 0xfc00d80eb008a 0x23440628278808b 0x227406a4057868a) (w 0x1ec372805780ae 0x6c022834511a2 0x2e645d440c9807e 0xfc07583450192))) (q (q (w 0x1a0c5a040c9808a 0xfc00d833d01ab 0x3c6064804500f6 0x3c40228b1b1639) (w 0x6243dd41018036 0x25a44688b990196 0x1421083bb076e 0x3240788101020f)) (q (w 0xfc00d88a701d6 0x3260228891008a 0x40658d8b0d1431 0x42603d84090bbd) (w 0x3c6022889101e1 0x174c092c5470bc9 0x6c07882e5163a 0x2a7a093c0c9008a))))) (q (q (q (q (w 0x5a603d85df06e6 0x2b5c2c181bd04bd 0x1245ec86bf021a 0x98c1db835d0846) (w 0x234454f8b990196 0x1ec07589c709ea 0x27e451f8169000a 0x2c6c50c80f10192)) (q (w 0x49c00d803f008a 0x1161a287ce800b 0x204022833d0391 0x32617480ec808b) (w 0x32406a80570bf5 0x784040804511a2 0x1401f80eb0036 0x116002884317e6))) (q (q (w 0x45402bc4ad1679 0x20458d8b1d0bf6 0x4940204081963a 0xb9458e85d30102) (w 0xfc075801b008a 0x8144684041800a 0x2cb42ac80910682 0x3ac2fd8a031432)) (q (w 0x116002801b007e 0x234450880cd154d 0x156402280d3095a 0x17ec5018a19165a) (w 0x1401f80eb0036 0x4040848106808b 0x3ac00d8045114e 0x2862020c041007e)))) (q (q (q (w 0x17ec06385fb158a 0xdf404d8a18808b 0x1144688a9f027e 0xfc075801b0bf6) (w 0x1044488041000a 0x16002884317e6 0x4c01d84b70239 0x142eb82f28077)) (q (w 0x22bc01d403f8036 0x174c2ea85db0aa2 0x1401580eb0036 0x441ba83808077) (w 0x12f2020c4230842 0x2d3c49289c713a6 0x176c2e482ef096e 0x95401580eb0036))) (q (q (w 0x10201dc03b000a 0x6c49580150026 0x1412a802b01d6 0x6c37f403b8076) (w 0x144442240418076 0x1ca45218422808b 0x6c2be807b090a 0x1401d82550056)) (q (w 0xfe02085c9007e 0x174a020c4b91391 0xec00d803f1406 0x16002802b0906) (w 0x6e15881d30539 0xee2c9855f0e15 0x5400880130df1 0x1ee17285d2807f))))))) (q (q (q (q (q (q (w 0x20637b83c913d9 0x2464f28893036d 0x210204dc0150465 0x178c4bd4045808a) (w 0x164446c878e818f 0x32400288248193 0x2b62064c8210892 0x10ac43040cd8a36)) (q (w 0x8dc1688ab481ab 0x3b6215885e81d7 0x3c61ed83d91091 0x40623b800508f1) (w 0x41e2c888bb0941 0x402076c0ed1089 0x265c1f741098282 0x4562158840821b))) (q (q (w 0x211208ec42f10ed 0xdbc07641258856 0x7c40d08aca81db 0x49e249856b0f66) (w 0xe9a0a0c30d066d 0x2aec030416989ee 0x6260788a1482ff 0x63642f84eb10b1)) (q (w 0x20e20d0cc431025 0x14078c18901e2 0x231455541899476 0x20620d6c455125e) (w 0x10ac41541b78856 0x2bbc2be41bd904e 0x70612a80ec837f 0x109c1ff83bd0211)))) (q (q (q (w 0x1d4a0e1c2490846 0x23cc0c982030032 0x9fc0f18a0b159e 0x1cd404e83c2838b) (w 0x95412084228393 0x6fc13f899d01da 0x11b43d3826a83af 0x70c0eb81c507fe)) (q (w 0x1b8c25889510482 0x9fc4ce80ed04aa 0x282c21141c5837e 0x9fc13588f3032a) (w 0xbd20ebc0ed04aa 0x75c0ca81dd8276 0x30fc073826b11e6 0x3b412a827f12a2))) (q (q (w 0x70c0508b8081cf 0x3b40e280e70492 0x267437184b112a2 0x2062073c1bf04fe) (w 0x11542258825000a 0x1f2400287e0837f 0x8a426c8a34838b 0x2b442ae8557055a)) (q (w 0x786450888483af 0x112401ec03d0e1d 0x4c00885c1125e 0x14ec55641e3802a) (w 0x2cd422e89ea83f3 0x7e42c885fa840b 0x8363ab85b6840f 0xf622484550079))))) (q (q (q (q (w 0x224c2e089870e09 0x54009801113ca 0x4401e870911ae 0xf610380150026) (w 0x2460cf80911559 0x1baa103c005097d 0x2b54167827d120e 0x2794009889304de)) (q (w 0x24432b81f90bf6 0x26c5888972842f 0x17ec32b8275042e 0x224c13782cf03f2) (w 0x279456a827d0dd6 0x126c55680130122 0x17ec23187150bfe 0x85e048865703f2))) (q (q (w 0xfc5338ba70135 0x1bdc10b84e30aea 0x24432b84630e22 0x26a204dc1f90bf6) (w 0x17ea04dc09b040e 0x24432b81f904ea 0x1c2446b81e2840f 0x9d404d8b910b32)) (q (w 0x7e42fd80910cae 0x27944498705130e 0x26e00a80130022 0x4404b8ba70e05) (w 0xf45c88013002a 0xb3c1378aac807b 0x147c07e889313ca 0xc411f85e913da)))) (q (q (q (w 0x17fc38886f70cee 0x244c24981710e2a 0x17ec10385970e16 0xf400e84e503f2) (w 0x26c3738483007e 0x195c00980150022 0xb242d940118122 0x5651383608027)) (q (w 0x43a00ecb6115c5 0xb0c57182ad05c6 0xb1437681e48063 0xc40fe81610d2a) (w 0x2cc12b8255015e 0xc6161828b04b2 0x1f2a01ec0d5108d 0x10ac423403f8eae))) (q (q (w 0x76161801c8123 0x43c11482f70555 0x1e401f81e4812f 0x7f42eb8031012e) (w 0x2bc00e825702c2 0xa2c12c80b304aa 0x7616185b50586 0x824018c16302f1)) (q (w 0x17402d81d6812f 0xb0c14480971866 0x1364156405b8f96 0x96405a80cf141e) (w 0x7416187cb00b6 0x6aa02dc97b0bba 0x20e204bc23f04e6 0xbfc401409b8856)))))) (q (q (q (q (q (w 0x1f0a07ec84d016b 0x5c161862100be 0x8043e5416180b6 0x58c01f8c4c82c7) (w 0x58406780b1055a 0x16c00b801d0586 0x17441e285d2803b 0x2fb4420403f961a)) (q (w 0x586176801080b7 0x58e2de821f0b81 0x32c37e813701e5 0x42079c04714ca) (w 0x4de17582ed124a 0x420ebc27d0361 0x420f1c5450a86 0x1ce039807700ea))) (q (q (w 0x1d642c806d10b5 0x27ea03bc51b10e9 0xd0420541e58286 0x14dc16d85be83f3) (w 0x16444e807283fb 0x80623a801080b3 0x4a103c5210e95 0x13e409342098e4e)) (q (w 0x8c40e384ae824f 0x4fc0bb82f51642 0x249c5c6818f00de 0x1be073855b0986) (w 0x3520bbc01d104a 0xa240bb81c78056 0xb840ef4177908e 0x85e0bd891683bf)))) (q (q (q (w 0x88629183a50ad1 0x6c43ed894511f5 0x71c4234233850a 0x14f429f8010838f) (w 0x38c04a80ac846b 0x4a412c40ad81c2 0x2e04061809d0ff6 0x2e3407382cf10fa)) (q (w 0x1ca04ec27b124e 0x9f412c40b18162 0x5420140c38166 0x6d60da86328253) (w 0x27144dd89ff0021 0x66e05b819a8473 0xb544db8a571569 0xb4c1598b868483))) (q (q (w 0x1c4404424785a2 0x962128c80b0ffe 0x50c2e742638512 0x28c039426d8ba2) (w 0x9e616a882a8147 0xa6e42585f91099 0x42151c36916b9 0x1fea153c54d0a9e)) (q (w 0x121403942238446 0x11e2157c02b06aa 0xe741cd8a4f097a 0x2f9c2898041154a) (w 0xbcc577802b000a 0x1062d885b50416 0x250a162c5891039 0x1447988bd158a))))) (q (q (q (q (w 0x12e40e188da858f 0x9fc16381c90142 0x28600b8005033a 0x209440e81ad0169) (w 0x2d61968815103e 0xac25b80e90496 0x140ce81a115de 0x2d411d41c38092)) (q (w 0x308c02481a101d2 0x70c2cd859f0e6a 0x140508017033a 0x2bbc01582af0082) (w 0x2d655b8c268083 0x68416284e51039 0x20540d6881681d3 0x9344ac85888387))) (q (q (w 0xa7c3038749103a 0x1cac33481c31026 0xd9407440b5816a 0x1040bb881f084e) (w 0x2bbc01582af0142 0x98a074c005033a 0x3dc04f80b50562 0x5dc1cc881f01d2)) (q (w 0x2840d080410512 0x140ce82af0126 0x106577802b0936 0x106020855b0055) (w 0x82204fc14b0fe9 0x28616485a10b36 0x12e405ac5e11391 0x6fc40b40e981ce)))) (q (q (q (w 0x67607380b482ef 0x216a062c0c51701 0x20c20dfc005085e 0x1442d41c38f2e) (w 0xac08a885a8393 0x59c56a42098ab6 0x7245df424b84d6 0x12420e4c3f10896)) (q (w 0x324201426387d6 0x3261a0840f151e 0x1ab2157c3d9011d 0x2c4c49442c587b2) (w 0x8fc12042c790fe 0xb260a587f88483 0xb462de87970e81 0x11216dc2ed117d))) (q (q (w 0x11641e882700b6 0x43a06bc01701ad 0x640874017802e 0x24e04980728033) (w 0x1ca085c10b00e5 0x34403940af815e 0xb04082807281a3 0x4162d583b080e7)) (q (w 0x49a087c5ab057d 0x255c0c0405180a2 0x6062eb85d0824f 0xafe24284870e71) (w 0x3ce140840f01e5 0x14a4160c2d70b7d 0xba6536876a85cf 0x25c43398afb0b7d)))))))) (q (q (q (q (q (q (q (w 0x4a2177c447088a 0x241402484b70682 0x85430a4129881a 0x63c13742f3876a) (w 0x6f601581bc85ef 0x6f4187c4830081 0xc5e22d8580837b 0x10ac5de81bd1055)) (q (w 0xa1438f41bd904e 0xc6e2308566850b 0xca64a485351605 0x665fd81390031) (w 0x5e00c8139002d 0x20fa00cc02b01d9 0x314203433189d6 0x11b42348010818b))) (q (q (w 0x24dc1a68582866b 0x440f182250486 0x12cc5098249027e 0xcc2112c18f16a6) (w 0x63c2574243887a 0x11cc1004331896a 0x128410e849c8403 0xcee2178818843b)) (q (w 0x21c2118c2311819 0x42a1a1c87715fa 0x122c1bb84270912 0x26fc49a434789fe) (w 0x2bec22f4207840e 0x259a1a5c31b0c2a 0x17841c5434d8976 0x92e065824a869f)))) (q (q (q (w 0x298c0088ac5083d 0x16408581df084e 0x239c02c43518916 0xd561a3848b059e) (w 0xd421accb1310d1 0x12dc43543518912 0x21c21adc879070a 0xd7e43488770a32)) (q (w 0x141b0c42f10ad 0xd7c609851910d6 0x143cf4369896e 0xd7c609836910e6) (w 0x6fc1af4369896e 0xda425b8c1310f2 0xd8428c879e837f 0xda61c2886a86c3))) (q (q (w 0x22f21b9c42f1009 0x1f5c0bc846501ae 0x12dc13f891d0142 0x175c252820104da) (w 0x2b9c0df851713de 0x20f2050c1bf0bae 0x28206bc8570856 0xd6c0df85d70d56)) (q (w 0x16e02d883c8143 0x5e640f85191039 0x16c0bc842b10ad 0x12dc0df80a10082) (w 0x16c25b8c1280b7 0x2374086849480b7 0x146c42c40a19226 0x10ac1ca410d90b6))))) (q (q (q (q (w 0x2072086c041021a 0x16e402d85e10716 0x207a0bcc51b021a 0x16c2f081bf8716) (w 0xd6e2dc85ab02f2 0x5e41ad810d10ed 0x4742eb81be821b 0x21e4002885b00b6)) (q (w 0x141b0411d821a 0x5e608e810d06d2 0x9fc01f840d0201 0x27bc2d2826d003a) (w 0xd7c2eb85a30a2e 0x4741b4817900b6 0xa2c094803f821a 0x5e402d806882f3))) (q (q (w 0x9841e084ae80d3 0xbac0a185a50022 0x5e64f781810bae 0x20920dfc00501d9) (w 0x291c195426d821a 0x121c0cb81b906ba 0xf045a884850772 0x50c2d2810100fa)) (q (w 0x9b44f781810bae 0x16c01f80691046 0x10443f40698a2e 0x43401e8041800a) (w 0x50e09b8b8c807b 0x1a401e817901d9 0x43402d85170082 0x167c00a403d807e)))) (q (q (q (w 0x1a613782690956 0x175403482bf187d 0x16c14280490ba2 0xf1a034c03f0a2e) (w 0x8ec2e587230102 0x2f9413085a5020a 0xbb4008833f16a2 0x12403482e505d6)) (q (w 0xfc02d8517050a 0xd3c01e811d0b56 0xfe01e85ab00b6 0x9b4002833b0079) (w 0x141b9403f807e 0xf4086803f1022 0x4dc1418a12807f 0x141b7803c80d3))) (q (q (w 0xf42d5803f016a 0x10f4020403d80b6 0x4201fc84701aa 0x10615482e305c2) (w 0x16e0a5827301c1 0xfe0e38483007d 0x6f43af861f0e55 0x20601f882304aa)) (q (w 0x207c04084830219 0xfc01584b7069e 0x2a4c300408181da 0x134428e8a9c816b) (w 0x1a8c56d81ed01f6 0x9341278009087e 0x1c2c37084e51382 0xc8c2c887110dee)))))) (q (q (q (q (q (w 0x5cc1698906821b 0x3240e7888b0ff6 0x30143c584d10a3e 0x105c3f087ad153a) (w 0x21cc43c84e510fa 0xf2c0c340c98646 0x190435180c8823b 0x1eb405a8a710012)) (q (w 0x2d61ef83230ee2 0xd0449b83350841 0x2044435851706ca 0x5b444d88b709a2) (w 0x47405a815302aa 0x2fe408687430312 0x1c2448986e11142 0x16444e0870b0e22))) (q (q (w 0x2814439884709ca 0x1f843b887ad082e 0x20dc2f1887d10f2 0x93430040b5818e) (w 0x2d605a80d4818f 0x32619c8a5d064d 0x2d65f580b5108d 0x2e621880b9024d)) (q (w 0x223206ac0050f29 0xcda086c7a50ed2 0x2ac40be84a10766 0x164c48486b0824f) (w 0x5f612e82b102f3 0x61e2c988cf1511 0x5f20cbc0e30f61 0xac4358417d84ea)))) (q (q (q (w 0x95c13e87b88373 0x17fc07187b10372 0x16443898715121e 0x5f40528083010a) (w 0x156c3ec417d84ea 0x13942b641b982fa 0x8ee0438089038f 0x21437a8635135d)) (q (w 0x6e43d880a50106 0x158401e823a8373 0x194025806307ae 0x8ee0268067009e) (w 0x8ee11d80e70fa9 0x5f43ec84830372 0x19fc37b823a8373 0x97413882b10d62))) (q (q (w 0x5f43ec81b904b6 0x9cc3d8417d8906 0x71a0dcc2710e3e 0x1f7457787d5007a) (w 0x195448986f50b0e 0x21c0448a890ca6 0x194025806307ae 0x6e40268067009e)) (q (w 0x6e6241817d02d6 0x5f40b58275030d 0x1f220bec1b90fb2 0x5f43e0802b086a) (w 0x6e621781c4830f 0x5ec3dc89e1159d 0x235c37a89b3126a 0x1f542908abd0de2))))) (q (q (q (q (w 0x25840c387dd15de 0x19c025804f02fa 0x5f60318065009a 0x61e0e2842b0f81) (w 0x10ac3e4417d82fa 0x65a0e3c7c10056 0x97412b80a504fa 0x5e438982b1121e)) (q (w 0x9d404180850b26 0x2a240b5817d0fb2 0x5e60be87d904ea 0x1f64478871108c5) (w 0x5e43dc417d82fa 0x1c34240417982fa 0x1f320cbc45502fb 0x146c29087d10906))) (q (q (w 0x61c38886f7157a 0x77421141878b22 0x12043e4844900b2 0x1c4c46b86cb11ca) (w 0x264c3e885910e12 0x214044871b1142 0x5ec0eb82cf0b72 0x258413883630316)) (q (w 0x9dc3d887db031e 0x13c0bc87b50f72 0x19402680670096 0x65c3e2405980c6) (w 0x166042808900b2 0x214044844b02f9 0x3b20bec059038a 0xbac16d8ba5114e)))) (q (q (q (w 0x5f43e281d70fb6 0x61c3ea82770f62 0x1ee402c87e1000a 0x7d434080e080b3) (w 0x62c16786d5016e 0x20c04280111706 0x5f602c81790f6a 0x16520c3c91901c1)) (q (w 0x5cc24a419780b2 0x128419b8007061a 0x18bc0bd86430d2e 0xfc406086d50c56) (w 0x1ed405b892712c2 0x19c025804f02f2 0x3060318065009a 0x112c0e2c4550389))) (q (q (w 0x3043e28a4d03bb 0x1b2c07180e1014e 0x1c4c48988a1121e 0x2140cb870b0e22) (w 0x29e3d880590106 0x1c19981830941 0x1a340b58495064e 0x188c313825b0c96)) (q (w 0x243c07180ad014a 0x1c4438989131142 0x21402585990e16 0x5e40418065009e) (w 0x1b43ea40ad80b2 0x5f41eb816b16a6 0x4fc24182bf04b6 0x1340c78b8d124e))))))) (q (q (q (q (q (q (w 0x194031804f0096 0x5e43da827b00ce 0x254060406d8f62 0x228448780e301c2) (w 0x1c4438987c51226 0x25842cc80ad0e16 0x12c02680a700da 0x194031804f010a)) (q (w 0x9ec02c808300ce 0x12e3d881790f6a 0x1f043e2842b0389 0x120418382cf03ae) (w 0x1c4c38a86cb0bfe 0x65c04380850112 0x12e3dc804b00b2 0x1f640bc82890f69))) (q (q (w 0x175c4e4404d8096 0x1f840dc87dd009f 0x1ed402587d90972 0x1b1c497405982f2) (w 0x18e042808903ba 0xb5403183990f89 0x1f64026801d0f7a 0x1640bc87b50096)) (q (w 0x12c3ec84b9033a 0x1642dc81790f6a 0x12c0e387d8809b 0x2bbc42e404b809a) (w 0xafc12c404d90b6 0x277202cc27b124e 0xf8401b80350072 0xe41fd40638f2a)))) (q (q (q (w 0x143d68455006a 0x1e5c1a881bc80cb 0x1cb4486879d0f0a 0x19435c86b71142) (w 0x1eb401b803908aa 0xe40834065800a 0x194033c7a5006e 0x10bc3d4406380c6)) (q (w 0x19600285d70f2a 0x7439789d70f11 0x148449a87a91142 0x1943d6803705f2) (w 0x28c41a3879c80db 0xb3c224844f0f2a 0x275c2df85bd037a 0x128c36c88a10e5e))) (q (q (w 0x2bbc3d480370072 0xb3c06888f28107 0x1e5422785c10f0a 0x1e44245848906aa) (w 0x2d944a8408580c6 0x11243ca840d0f0a 0x2143c48797136e 0x1e4424d88a10e5e)) (q (w 0x1e7425087ad00c6 0x1b43d080830a56 0x1943d680370072 0x1962c887a4806f) (w 0xd8a01bc03700cd 0x52c0c3406d8502 0x802041c033006a 0x103448e40858a06))))) (q (q (q (q (w 0xdc03187910f0a 0x10bc3ca403780ce 0x1ea42b085e1000a 0x18c07387a080c7) (w 0x1e62031c0370f32 0x1e6409480370ab6 0x293c0318aef006e 0x1eb2031c0370f32)) (q (w 0x74037406781aa 0x16c3c0806901d2 0xd42ad827f0efa 0xdc3cc84b70066) (w 0x115403340338c62 0xd401c83fb1656 0xce0198784806b 0x244403180350f21))) (q (q (w 0x103c06240338066 0xcc03240358682 0x244401a828c8073 0x1e3401b87990e12) (w 0x9dc04140378072 0xcc3d280370efa 0xde34a8b0a8067 0x17b201cc04b12e1)) (q (w 0x12c30640638096 0x14e025805280cb 0x1aa033c04b0c21 0x17d2034c0330096) (w 0x1852035c0330096 0x1862041c04b0066 0x222a043c0330096 0x2262044c0330096)))) (q (q (q (w 0xcc2f740958066 0x2b601985ea814f 0x22060c0330be1 0xcc3d740098066) (w 0x12c0198a52818b 0x3a60258a7281ab 0x2b22083c03314e1 0x12c4b641798096)) (q (w 0x61e025893882fb 0x3e0258033001d 0xb602580330059 0x7e019804b003d) (w 0xf9a0cbc0331515 0x12c338419d8066 0xcc0258afa8373 0xcc02580f8838b))) (q (q (w 0xcc025867281f3 0x5160198144838f 0xc520eec03315c1 0x12c07a41f58066) (w 0xcc0e640f58066 0x8ee0258a6a839b 0xa212ac03312f1 0x12c54240298096)) (q (w 0xcc090425b8066 0x9b60258aca8243 0xa2e019804b15b5 0x91a0b4c04b02d1) (w 0x12c02842478066 0xcc02582ee80a3 0x12c01982e8851b 0x12c01982f28553)))))) (q (q (q (q (q (w 0x12c01982a285b7 0xcc025834a8547 0x2e602580b88067 0xe2025c04b0219) (w 0x25401c410d8106 0x51c07f803885d3 0x10c403240ff8292 0x1bca176c41d033a)) (q (w 0x1442e42ef86a6 0xbce4288a910896 0x3ba17cc5250a11 0x3be135826902f6) (w 0x21aa03bc07710dd 0x7fa18ac87d119a 0xa94099432b85c6 0x1d8208fc13b023e))) (q (q (w 0x4ce3b8875d0a56 0x1da09dc32b0021 0x8444c94077807a 0x148437b88a10ad6) (w 0x8641778c248423 0x8443978ab711a6 0x148449442118a42 0x18c000836c854b)) (q (w 0x46c0f783870832 0x6940c140018b5a 0x264c2c9856b02b2 0x1c8c4d9890b0dee) (w 0x1e1c26680010e42 0x1ac35180890a42 0xa9409a80870c9e 0x2254304894f0422)))) (q (q (q (w 0x12741d587868003 0x1cb439589b30dc2 0x6962908c5d0b7a 0x2b8c41540018002) (w 0x20c05e809483df 0x8461238308817b 0xa9618381f30371 0x2220b0c2eb02c1)) (q (w 0x72442742ef8d0a 0xcae0ba8be08393 0x2b5219ac69b0071 0x2e24071433781a2) (w 0x16e0a5827300b6 0x38e043864f0305 0x40603e80790201 0x1bdc05080510515))) (q (q (w 0x1cac397824d049e 0x29044eb86c30b8e 0xe640de827901e2 0x10fc3ac8289003a) (w 0x13401f85211076 0x6f2028c58f01da 0x1b3c46b89d7003a 0x13401f852100a2)) (q (w 0x3b402780ed0b1e 0x13a028c4c310ae 0x13e07680510972 0x216442480b70369) (w 0xa0c24183990492 0x144027803f1032 0x163c41d80ed009a 0x14607385e0809f))))) (q (q (q (q (w 0x6f413c8bbb0f2d 0x13400e804f100a 0x29042c785a500a2 0xa143f784b7007e) (w 0xb34077405184fe 0x2bbc00e827f05a2 0x215c2c7804d0a42 0x9e421e885e84f3)) (q (w 0x2904424803f00a2 0x4a4618885680a3 0xb545b4867911ae 0x1343f7804f100a) (w 0x740de8aef0b1e 0x14401f801d0466 0x13641d881901da 0x116c22084430219))) (q (q (w 0x10f441d405188b2 0x9e6577812990be 0x1341b7898b10bd 0xa0c283800a8507) (w 0x175c2da836f10be 0xa0e026836f10be 0xac438c81af0fdd 0x15ac37d85ff0b6a)) (q (w 0xa0c42c803d09ca 0xdbc42f85d7047e 0x2014026827910b6 0x164442e404f809e) (w 0x1aec38e4279809e 0x19c33242838572 0xa2662f826a850b 0x2f434442cd8502)))) (q (q (q (w 0x25bc503838f064e 0x22205ec5910e22 0x57c0cc43278cb6 0xea4041858482bf) (w 0xac092804c8673 0x6fc040404d837e 0xcec073804c8677 0xd9c0e782e8809b)) (q (w 0x132c266824d06d6 0x102a19dc6df0c02 0x58419fc3451726 0x154c02b8010868b) (w 0xd142ea40578aa2 0x2bdc100405780ae 0x121405780e4868b 0x29c34f40e5890e))) (q (q (w 0xa3e491828e868f 0x4ae180812b0611 0x23bc19883c102c1 0x229a198c9df0a82) (w 0xac0db434b945e 0xc3c0db434f902a 0xd3c40a843d1046 0x140db8814869f)) (q (w 0xd460628480836f 0x38e250821d01c5 0xcee336824f0675 0x2aa16fc06905bd) (w 0x582055c3ef06ae 0xd421a9cb2d114e 0xaa208cc7590232 0x164c42e42a98652))))))))) (q (q (q (q (q (q (q (q (w 0xb0c02c4351809e 0xd6e069840a86ab 0xd76098813514fd 0x166438886f717b5) (w 0x7fc09c826904e2 0x145c0c78193100a 0x216c1728a2510b2 0xff42a880110a82)) (q (w 0x7fe027885d163a 0x4e449882c30bc9 0x150400881ff04de 0xb9403d8b1d0aa2) (w 0x296a03dc04f07fa 0x1fbc52c8907048e 0x445c682a1100a 0x145c2a8855302c2))) (q (q (w 0x1bdc027885d0eb2 0x4e638a85ff0e22 0xac44a5816b00e9 0x52c5b48303100a) (w 0x7fe027885d0ac2 0x1fbc13e816504d5 0x4e42ea82cf03fe 0x1ec41587150bfe)) (q (w 0x5961a884850906 0x1fbc24284870599 0x9d413b88050543 0x596027885d02ca) (w 0x59442d89df0251 0x2bb4241818c8253 0x1ec41588e910be 0x596027885d11c2)))) (q (q (q (w 0x9840b5898d14bd 0x17fc2ea81ab059e 0x1c4438a813911e2 0x277c42d823f06a2) (w 0x20ac027885d02ca 0x63c402817b00f6 0x63c40282750252 0x1ee027885d0252)) (q (w 0x4a6027827510b9 0x20140c782770541 0x4a6027885d0252 0x6aa09cc4850511) (w 0x297c11f82b108ce 0x4e40bd818f100a 0x17fc0ff87ef04fa 0xd44388871511e2))) (q (q (w 0x2e9c241885b090e 0x13c42e8129059e 0x2dc359883a82cb 0xd14424844904d2) (w 0x13c42e812900f6 0x1764477418d82ca 0x25f408d81b88357 0x17fc04b838d0612)) (q (w 0x1c4c38a88f10d96 0x216c1a8823f0e22 0x1ec22487590356 0x5ec0b281290b56) (w 0x1fbc0a5818f100a 0x120204bc18d04fa 0x1c5436585ff0422 0xd4411f89070e26))))) (q (q (q (q (w 0x52c04b8ba710b6 0x20140c6827d0fde 0x1ec2248759031e 0x25e027885d0252) (w 0x29e41c883e30191 0x1acc1fb83fb0742 0x42442c89131222 0x120c3858709016e)) (q (w 0x2e9c42d835104de 0xd1442484490936 0x13c42e812900f6 0x1ee076809702ca) (w 0x296a04bc34706d9 0xc2084c9070526 0x20ac0f48b0b17ae 0x4a619181f48063))) (q (q (w 0x1c2c48987590922 0x13c42e85950e12 0x59413180c682cb 0x1c243ac81b90072) (w 0x10fc2ca870b1226 0x16dc271883b0876 0x13c42e885f0562 0xc4091807482cb)) (q (w 0x17640b282b303ee 0x217443085b70b6a 0xdbc42f82b1009e 0x5ac31c89c08063) (w 0x9d440c88051296 0xac41b7885f0062 0x4a2018c04f10ba 0x1252091c0a1018e)))) (q (q (q (w 0x48c1f581070006 0x20ac42d81690c76 0x1d6421f87cb131e 0x19a4489870909c6) (w 0x9c441d85910e16 0x13c42e836f10be 0x2214205412990c2 0x5ec0c58ba502cb)) (q (w 0x62e07887db0196 0xc0a094c0310251 0x23320c6c14706ba 0xe40418b15042a) (w 0x7a6180892315e6 0x29fc46684491445 0x9a413380b702f6 0x231c0c681e9059e))) (q (q (w 0x13c42e843b0eb2 0x4320f4c07b10ae 0xe840a38149042a 0x233418183011246) (w 0x75c0bd82cf02c2 0x215c0f488490fb6 0x10ec3ac807b04fa 0x2aa0f4c04f10ba)) (q (w 0x2ae032828b0c4a 0xc443081e91031 0x1c2448887111142 0x20ec2c887150bfe) (w 0x7a6094804f10ba 0x7fe16781d71031 0x20ac40c82e503ad 0xc0c49180ff053e)))))) (q (q (q (q (q (w 0x162c334875903fe 0x4a40f480f107be 0x164438587150bfe 0x20ec018804f10ba) (w 0x2c4b940f190c2 0x13ec27b885f10b6 0x218407884e30706 0x21240c5824a81e3)) (q (w 0x228438588870cda 0x13c42e85910e22 0x1ec42b827d1076 0x8f409540ff90c2) (w 0x2b421f80390112 0x162c126824f0246 0x2284110827d01fe 0x1bdc5d3885b05f2))) (q (q (w 0x124419183250e22 0x217c430807b10ae 0x1c542ff8819087a 0x164438589130e12) (w 0x217441d803101e2 0xc1207fc759009e 0x15c4044847f06ba 0x9b4127823d015a)) (q (w 0x2124063866d087e 0x9d440280f30316 0xbe4192832301fe 0x216c24889c10442) (w 0x206403d8ba710ae 0x1c2c48988610eb2 0x244438888a10dee 0x164438a85ff0e12)))) (q (q (q (w 0x2174078843d10be 0x2b6018883b009e 0x217413886e904ad 0x5c13440ff809e) (w 0x9f417280c31262 0x17641068074802f 0x95c059816b0b6a 0x1d6027885d04b2)) (q (w 0x3140e581710c25 0x87c167814903de 0x27b452f83090256 0x21743ac823f0bd2) (w 0x2e9c42d40b3809e 0x1d414388050166 0x2b441582c301fe 0x1c5442f86f70bfe))) (q (q (w 0x164421e870b0e22 0x20ec430803101e2 0x2172018c04f10ba 0x9b203ac04f1382) (w 0x55c04c843f003e 0xc9419183eb0cda 0x97405280dd0922 0x1d6403a816b12fa)) (q (w 0x1c2c489814b04ee 0x1c542ff8713121e 0x217401887ef0bce 0x1d631c883b009e) (w 0x128408c80a902f1 0x99c05b817b01ba 0x8f4402827b04d2 0x215c5d3885b14b6))))) (q (q (q (q (w 0xb3c169881900f6 0xc0c41583830426 0xac4161800b0612 0x9dc430875900ea) (w 0x243c38888a10296 0x1c542ff87130d96 0x217401887ef0bce 0xc6076883b009e)) (q (w 0xb5446f8a8d0f2d 0xb6c1c8803880eb 0x235c2ff89d7060e 0x1c2c38487151226) (w 0x1d6422d847d0b2a 0x1d415a82b305aa 0xb5447e804f10ba 0x1d6027885d0062))) (q (q (w 0x64c39a88ed015d 0x18c0f58a2c80f7 0xb540cb82fd0c7a 0x2c061817e8153) (w 0xcb42508856815b 0x1f6c205892702f6 0x1e5c2248a410196 0x1c4438488a111ae)) (q (w 0x20143f782790b72 0x1d413a82771032 0x1d6018804f10ba 0xb0c2da850f0bc5) (w 0x20ac01885b9009e 0x2064076827d00ea 0x7cc33785fc815f 0x17fc183830305b6)))) (q (q (q (w 0x9dc2d585950e2a 0x2ce0a5804f10ba 0x17fc183821500a1 0x165454687150572) (w 0x217413b80310eb2 0x217a062c14b009e 0x17042df80c50166 0x17dc05787ef00ea)) (q (w 0x33c12c40b38062 0x9ec0678036818b 0xb0c40c80af018a 0x1d441588f903de) (w 0xde46b80b3059e 0x144221838d0071 0x17fc48d82830106 0x165438987150d96))) (q (q (w 0x2cc16b803710be 0xc43ac88d70bee 0x52c027885d04ee 0x9dc46580af0fde) (w 0x13c42e80af0fde 0x34445c826e8063 0x120c243848500e6 0x5640038980806f)) (q (w 0x18c26a404f8306 0x196216806480a3 0x114422683910219 0x1ce053836b083a) (w 0x6743008299049e 0x3ac18182b500ca 0x19ac48987090296 0x7ec38a85ff0e16))))))) (q (q (q (q (q (q (w 0x1cc03240758e22 0x196385866b1226 0xba2039c47d0839 0x192057c36b06ce) (w 0x2bc0398307046e 0x19ac15a82930532 0x7ec38a85ff0e16 0x21f2032c24f0e22)) (q (w 0x6f44194073807e 0x2ce190839e815f 0x3160a382d90605 0x20f200ec01d0381) (w 0x1bdc2aa40dd8692 0x2edc14d872f040e 0x2bbc01f803d1162 0x141b740f1809a))) (q (q (w 0x43619381d481ff 0x1340af822f0301 0xadc56780731332 0x1c6416782d50562) (w 0x740de858f16d2 0x39c0404119847e 0xc2040c005061e 0x2002073c0810856)) (q (w 0x175c01f806f0482 0x1fac1a7827f0716 0x740de84b701ce 0x4542ad80810062) (w 0x3b457780810062 0x10b4176406f8102 0x9fc1cc8b5a8103 0x2cd404d40e780de)))) (q (q (q (w 0x210204dc72d0d6e 0xc4215883d126a 0x26c05b86d502f6 0x2904168872d1366) (w 0x2d6c57385d7007e 0xc40768aef01ce 0xd3c00e806f0056 0x8140cd88408137)) (q (w 0x20e4577803f07e6 0xe6441f80ed0bae 0x105c04d806f15ce 0x462073c34f04fe) (w 0x210427285e913b6 0x20040768aef007a 0x26c037883f0fd6 0x39e20b834f01ce))) (q (q (w 0x39a08ac06f0055 0x39e08a80310856 0x1bc073802b01ad 0x39e002803081af) (w 0x175c01f844f0dad 0x6f40228a2b1002 0x26c01e8209003a 0xc406b8ba1035e)) (q (w 0x3f201ec06f0056 0x1adc05b82cf152a 0x5ec39688bd159e 0xd3c11980f11162) (w 0x1342eb803f089e 0xac018803d087a 0x6bc04d8209003a 0x7606b806f1742))))) (q (q (q (q (w 0x1bc00e8aef0031 0x7607c80808033 0x2d2015c34500ad 0x1ac377403d8032) (w 0x11600c85e4807f 0x13600c8b6f1041 0x2fc19980c10c5d 0x1be50b801e80af)) (q (w 0x2060028a6f01d9 0x26e2fb81630105 0x219a05ac0190989 0x643fb40bf8032) (w 0x35e00c88428183 0x21ea076c01910a1 0x6443a40f18032 0x3f600c882081f3))) (q (q (w 0x105208ac01910dd 0x642f141198032 0x4a600c87688247 0x2fba095c0191019) (w 0x6453d415f8032 0x5e600c874682e3 0xbca025c0190095 0x6418a417f8032)) (q (w 0x6600c80228303 0x22da011c0d104dd 0x2fc08a8a2118c2 0x284a0c5cc1301f2) (w 0x63c1a68b671642 0x65e21480308327 0x64a0cdc4210061 0x9220c9c0470976)))) (q (q (q (w 0x2db408a419d8196 0x676140819c835f 0x50a09bc4bb026d 0x9f405641438976) (w 0x6f62c880f0815b 0xa2a012c02504d9 0xc340644027804e 0x1600280168193)) (q (w 0x6ea00bc5d90695 0xb1c07841bb8b56 0x49e00381268383 0xc20e6c5210399) (w 0x11a401841e986ee 0x7be1bd803083d7 0xc20f9c46d0061 0xde401841038206))) (q (q (w 0x42e085803083ff 0xc2102c4230061 0x105c0884031884e 0x81e20b837e8223) (w 0xcc2000c4e70001 0x11540e642098bb2 0x1f6c11681d6839b 0x14541658058841b)) (q (w 0x120c1128b4500c2 0x142c5e9405984f6 0x964170822500b2 0x121415f80110406) (w 0x9ac1338b53027e 0xcec3844059890e 0x2c545d7413f8e16 0x176404283528407)))))) (q (q (q (q (q (w 0x84611b8028810b 0x9f462f824901c9 0x2102072c487090a 0x10ac07342139456) (w 0x6ac109c213042b 0x120450680508357 0x13bc276814b0862 0x213c0e487f507c2)) (q (w 0x6aa028c02110da 0x3e20d5c1bf0906 0x912110c11509ca 0x8242ec80170026) (w 0x58417582210027 0xd1419f401789c6 0x85c09c420982c2 0x241c3f9804304fa))) (q (q (w 0x249c243880904ea 0x2cac03180b70c06 0x1c2447889110862 0x13dc5b585910e22) (w 0x82416780e709f2 0x6fc2728761002e 0xc02031c1ab0906 0x1d44d88b2b0422)) (q (w 0x93403289110bfe 0x9d43848715049e 0x4dc40585910e86 0x1d94427883107c2) (w 0x5c104806310da 0xbac17283a10026 0x6fc0d582cf02c2 0x4e24184e301ce)))) (q (q (q (w 0x90c07380850249 0xcf420540178102 0x584245848901a2 0x662031c2010baa) (w 0x34c134827b0916 0x18c15385c9167a 0x241c40440638472 0x27a032c4e50fe6)) (q (w 0x1fd203ac77b09ca 0x2160d7827709ca 0x8e2069c0630425 0x34a022cbe5008a) (w 0x28a069c0170026 0x17408885b704a6 0x89c57184e1040e 0x1224068833704de))) (q (q (w 0x1f4073854f0916 0x1e61758b8300f2 0x2c1cf80751465 0x1c4c36585b709c6) (w 0x88463284e30b32 0x644246831f0632 0x52005c449041a 0x2c13783ff0802)) (q (w 0x2e0c02480b50baa 0x11403c820d05d6 0x91c2b7400b89c6 0x8fc37b85ff0612) (w 0x202441787110e2a 0x139403285930ec2 0x134a00ac22100ea 0xb4c14a82b50546))))) (q (q (q (q (w 0x3840d383070612 0x1c54370890f0bfe 0x2334277870b0e26 0x20c4405814b0b32) (w 0x21b43b287f510ca 0x2b8c13880b7002a 0x8bc1158b7704de 0x1e4110800b0a2e)) (q (w 0xbac1068b83008a 0x138c07380d3041e 0x142005c013002e 0x1c4c488890f0d96) (w 0x88413b85e70e12 0x31c00e40158fea 0xb9424f88310992 0x2dc135826902f6))) (q (q (w 0x24440178b2b0666 0x1c2413e866b1142 0x164400a870b0e22 0x21941f084ed09de) (w 0x21b43b2884f0392 0x884005801301ce 0x10c4097801c802b 0x20bc04c8333018e)) (q (w 0x13e427b866d10c6 0x19ac22583e109ca 0xe84488802f1656 0x2504134816105ca) (w 0x1c244888b2b016e 0x164400bc0e70e16 0x166200ec22104fa 0x2e2022c221010a)))) (q (q (q (w 0x1fcc0988a0d0666 0x13dc032807510c6 0xbc01084e509f2 0x1b2c138827b1656) (w 0x5c4508911121e 0x11438887090e26 0x545b583e1003a 0x4c00580e70442)) (q (w 0x8845d38178802b 0x7602a80ae802f 0x12140f5810b0275 0x11601b8487172e) (w 0x3b2024c2730255 0x3440fc4051952a 0x12c185848700ab 0x2404224817f0a66))) (q (q (w 0xb543cb89d70bee 0x121c242805480cb 0x1d6224817f00ab 0xac44da82710141) (w 0x30421f80270b6e 0x1cc126824f0b16 0x1cac39985ff01ca 0x3f4127807300ca)) (q (w 0x32c0284065849a 0x1cc13e80ef016e 0x1234195804880a3 0xac418580a5136a) (w 0x9c2db809507de 0x144060843f0072 0x1cc00c80bf0252 0x4ac195848c8093)))))))) (q (q (q (q (q (q (w 0xfbc578830b014a 0xe4013825b012a 0x116421f80bf0252 0x26cc2ff804908b6) (w 0x1cb439986af0d6e 0x3f4127858b13ae 0x1260398019049a 0x252028c11500ca)) (q (w 0x10fc01c85b70036 0xf74395866905aa 0x4a44618a2107be 0x13b402880bf00e6) (w 0x13bc00b80d709c6 0x292200dc179022a 0x19603980ed07b2 0x1f6c0658a0b00f5))) (q (q (w 0x1ee13e81d7041a 0x6541328a0b03f1 0x7cc0f5801080fb 0x19ec07b80de810b) (w 0xac412989b50146 0x2140ca826b0b6e 0x121c24280d103f2 0x1ec06082730856)) (q (w 0xb5414884e30256 0x2e4c493407b80e6 0x6c07e806500f6 0x5e400b80d700a2) (w 0x138c08a84ed09de 0x19603a80fc8037 0xa744c082b50669 0x7440e9804a80f7)))) (q (q (q (w 0x19a437083df00f6 0x1cb439586611502 0x19405f8019166e 0x14408a812905aa) (w 0x1cc22c845b089e 0x13bc27684e30036 0x35c08a801702f2 0x17dc0e285be802f)) (q (w 0x5e400b801c8037 0x260418889aa802f 0x76044868509a6 0x96412e827b0d29) (w 0xb0c57188f9019e 0x1461b2819a8097 0x1ee46b808f0135 0x43204dc1c7166d))) (q (q (w 0x5fc47b40a38432 0x31c0fa40a581da 0x26e396809a816b 0xc205cc3db0335) (w 0x2540b440d38206 0x37e0f4819a812b 0x3be244848b0215 0x1344266853106d9)) (q (w 0x8144548a8681ef 0x16c42da820b0336 0x4d4096410d91ce 0x49628681228223) (w 0x1ffa096c2751021 0x4be13a88030ae6 0xb0c3e581250b69 0x18e03c8062824b))))) (q (q (q (q (w 0x2812038c0711051 0x2b8c0d040798246 0x15c43fa4131859e 0x7c44be847f0296) (w 0x20c209bc431004a 0x1fa209cc87905aa 0x2c8c0a581490152 0x8418083030712)) (q (w 0x19a446b890f0bfe 0x1c2c38487130e2a 0x2a60ab80248043 0x64a051c0a3116d) (w 0x3bc018413b8502 0x2e2c205416183d2 0x121417082e301a2 0x60201bc487006e))) (q (q (w 0x4d405141798436 0x182455b851b0116 0x28e0eb804a8117 0x14e20c0c89518c5) (w 0x10dc090403f807e 0x164c38a85ff0866 0x3d40b4856a8243 0x6465b5884e81eb)) (q (w 0x20720c9c31d0919 0x3f20cac2cf0146 0x1fa20ccc2cf0146 0x6863af89d70276) (w 0x60a0d3cb550b21 0x18b4181415b82b6 0x44c01341ab860e 0x44e271850d0922)))) (q (q (q (w 0x44416f821f02f1 0x21045e288388223 0xe20bcc03d107e 0x1ee22a84ef00f6) (w 0x4920e3c2c30b65 0x49609181c7141e 0x1c20e1c1c90385 0xf461381c30c66)) (q (w 0xe540c04071912a 0xacc0d480d48303 0xc1c0d580e1056a 0x1fd404f8277136a) (w 0x100c205840f016e 0x244c48785ff0682 0x1d9438587130e2a 0x6c22486630a66))) (q (q (w 0x235c2fb85c10b7e 0x4e441885910e12 0x6e01e807110da 0x57c04fca9d0199) (w 0x146c30489d7089e 0x17dc17380890d0a 0x20bc090810c81ab 0x22406a8761182e)) (q (w 0x1b8429385f705ce 0x146c0d040e18e16 0x20740ce81ae821b 0x9dc13a8251021a) (w 0x1c4091859101c2 0x49400d803d0302 0x75c3f4401b912a 0x275c3af82cf04ee)))))) (q (q (q (q (q (w 0x149c28d8ab701aa 0x207c16780a281ab 0x219426b85bf109e 0x235c4eb886d1062) (w 0x22a070cc130e12 0x2f1c0c8849f0f66 0x244c48a80fb0c66 0x228437b870b0dc2)) (q (w 0x1c2446b89d70e22 0x10fc0e6408b9826 0x15aa086c84d10c6 0x18cc045819105f6) (w 0x304c0bc810d0b7e 0x235c38886f71216 0x1c2c489893f0e12 0x22e01e801b01c2))) (q (q (w 0x1b84489809f1311 0xb9c29380890d0a 0x1c2446b870b0bee 0x27c0ca8c5a813f) (w 0x22c38488d7143e 0xf400d8c1301c2 0x27c06a882e813f 0x304c4eb80e10116)) (q (w 0x1c2c370803d0036 0x6e2c8870911ae 0x34461582e105ed 0x63c24284af006e) (w 0x22e1a084bb090e 0x22c095819905fd 0x45431980ed01fa 0x22e00d80f9007a)))) (q (q (q (w 0x22c05780750b85 0x6c01e807701fa 0x19b404c802680eb 0x3b41ec81b5087e) (w 0x10fc013408b81ae 0x55424284870126 0x35c248849301f6 0x1b4c37b86e1099a)) (q (w 0x1d4396872b0e5e 0x45403b801701f2 0x22a03ac03d0036 0x2b043958159047a) (w 0x135c2fc818b0f26 0x5c07c80ed02fe 0x2ba045c115017e 0x316c4eb80938332))) (q (q (w 0x6c03a808b00ee 0x1edc349409f807a 0x2f6c07d81550282 0x124424989cd099a) (w 0x1b4c4d986e10dee 0x27c396872b0e5e 0x3e40d2808b07e2 0x2fc01e8077002e)) (q (w 0x1e400d811500ea 0x143408189a08037 0x1d624387cb0586 0x3a427789830925) (w 0x1c5448985ff00ef 0x20e403cc5950e16 0x2242dd84550eaa 0x22e22c845b0a66))))) (q (w 0x27e0bb835516ad 0x5dc06ac0e50095 0x1c2446b85bf059e 0x115404f85950116) (w 0x11543aa80788117 0x1164299808905aa 0x9f88b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,0xfe07d03c81c40d6067),(1,0x9d04680b403c01d809404601c),(2,0xff05e02ec16e099),(4,0x1990210088024004),(5,0x7f835c16e06d),(6,0xd705f02e016e09f),(7,0x5900d804c02100a4038012),(8,13825851550),(9,0x7f839c16e06d),(10,0xff07803a816e06d),(11,15704457325),(12,0xea07301fc0f006f),(13,17047724272),(14,0x5a82cc07f03701ac0ce05a02700b805401e),(15,0x980420148094038012),(16,0x17907f02e813005a02600f8078038),(17,0x1ae0c205f02dc14c0a2),(18,0x9802c014009404401c),(19,0xaa0450160088038012),(20,0x9c02e00f006002e012),(21,0x7f839c1ae0b7),(22,0x1660b204a00ce04e026010807002900f0070024004),(23,0xab016c0ae046),(24,13557252186),(25,0x30a17e03f81ac0b602e),(26,15503909017),(27,0xe706f035c1760b7),(28,0x18402600b0038004),(29,0x1e00ea03e81e4078038),(30,17047617662),(31,0x1c00de06a033013805c01e),(32,0xce05e02ec16e0aa),(33,17716936713),(34,0x3a81ce0d705f02ec16e05a),(36,0x3f81fa0ec07503980f005502600ec06602c),(37,0xfd05f02ec16e098),(38,12215058489),(39,0x2d414a09301b80d605a02700b8050027),(40,14898905163),(41,0x19902600b0038004),(42,0x7383781ae0b7),(43,0x6702b811c04401e00c005c024004),(44,0xf107382e016e0a6),(45,0x46022c0560148078032008),(48,13691617436),(49,0x3fc1fa0ec07583981ae0b7),(50,15503130719),(51,0x19502600b0038004),(52,0xca813805c01e),(53,0xcc813805c01e),(54,0xd705b82a4146099),(55,0x15602f015c0980450148094038012),(56,0x1fc0f00750358174079),(57,17046683768),(58,0x1fa0f1075039c17605a),(59,0xc4859028006b02a80f8070004),(60,0x6240f206b02a80f8070004),(61,0x19d03f81b40d60570290130038004),(62,0x3f81ce0d705f82e816e0a7),(63,0x1fc0d606702f015c0aa016),(64,17114734827),(65,0xc2813805c01e),(66,0x6f835c15c05a),(67,0xc6013805c01e),(68,0xc4013805c01e),(69,0x7e839c1ac0bb03f81e40d605f),(70,0xbf01fc0ce02f),(71,0x19d03f815c0a404f),(72,17046683739),(73,0xfd06b81e007e03a),(74,0x1c40da0420110070024004),(75,0x2d013809804b0210088024004),(77,0x34807f03e81ac0ce0550270130058004),(78,0x1fc0f107382dc15207e),(79,0xd603f81e40de06b02f8154076038),(80,0x1a105c01540a4044),(81,0xfd06b82f81760b7),(82,0x3580fe078035819c0aa032),(83,0x18d0210088024004),(84,0x9803301600a004a01c),(85,0x5500f2055029013005802200e0060024004),(86,0xfd06602dc152099),(87,12483231802),(88,0x61028813a095),(89,0xec0680334194045),(90,0x67430a0550290108076004),(92,0x6f03280aa053),(94,0x1e40e206c033815c0a804e021008802e004),(95,15436021862),(96,10201530392),(97,0x5e02dc13a099),(98,0x14003f80f007001f),(99,0xce8148076023),(100,0xcc054027013008e045),(102,0x16a03f81c40d604a),(103,10403119253),(104,0xd706102dc144097),(105,0x6502ec13a05a),(106,0xfd07382f81760b7),(107,983124),(109,0x5c01f80f005401f00dc06c),(110,0x2ac0e606b01fc0cc016),(111,0x75837819a05a),(113,0x5980ce04e02300a004401e),(114,15503646873),(115,2089050),(116,0xc48154058004),(117,0x14001d80bc052019),(118,14362280022),(119,0x7582ec13605a),(120,16912449656),(121,0x6b82dc152099),(122,0x1840b801c40dc04e0260078038004),(123,0x16a0a501fc0d806b02d013008402a),(126,1491064),(127,2089085),(128,14967029935),(130,0xbe03a817407d),(131,0x18502a814c044004),(132,0x5000f207101d80cc052019),(133,0xc205d828813605a),(135,0xbe02e80fa06c),(136,0x2ac0fe07301f80ae05202700fc074038),(137,0xb203f41e20ed02a80b0044012),(138,15704457322),(139,0xca05000e003c01c00b005001d),(140,14564376728),(142,66528037658703),(143,0x5f82f414609b),(147,0x2cc1460338158052023),(148,983045),(149,11275272232),(150,0xfe05401f80f2039),(151,0x1ac0ba05401fc0f2039),(152,0xfe07e82d815403f),(153,0xfe07503980de005),(155,0x5c02800f004c01b00b604c01c00a004a022),(157,0xf007382dc152099),(159,0x17903701b00d605b02900ec038004),(161,0x7f839c16e0a9),(162,0x2c007002f013809802e0160070032004),(166,0xe806c0318150098),(167,0xbb05c02dc15e0a9),(173,0x12601980b8050027),(176,0x75833417605a),(177,0xbf01fc0bc02f),(178,0x2cc0de06b82580ce026),(180,0x18403881b4038004),(183,0x156033815c0aa04f),(184,0x1a506b01e00aa032),(185,0x12401600a004a022),(187,14362787935),(190,0x33815c08e02e0110078024004),(191,14362280031),(193,0x12601700a004e022),(194,0x9404980cc03801800b8052008),(195,0x18802f811c07e02e),(196,14362329171),(198,0x55828005702a80f007001f),(201,0x75039818e0a2),(202,0x1fa0ea06b82ec0d403f),(203,0x6f032813405a),(205,14899822682),(206,0xe706b82dc152099),(209,0x1fc0fc078039817403a),(211,69827109437499),(213,0xa004c00e003e01c00b8050020),(214,0x7f02b815408c03e),(215,0x7502600d4039),(216,0xd705f02e016e099),(217,0x4a021003801800a4048018),(219,2089142),(220,0x1f009803d01d00b0038004),(221,0xbe03a80fa03c),(222,25234997372),(223,2089212),(224,0x1fc0fc07801f00ce03e),(226,0x18503f81bc0d601e),(235,0x6b82f816e099),(236,0x1d80eb06502fc1740af),(238,0xaa05301600a004a022),(239,0xeb05d82dc15e09a),(240,0xd4831c0ce026),(241,0x7883bc1ce09e),(242,0x6b831817e09f),(243,16980476108),(244,0x75833419605a),(245,0x6f835c19e05a),(247,0x75833c19605a),(249,0x6f835c13e05a),(250,0x67430a05502100ec044004),(253,0x1a903580ec05a029),(254,0x17e03f819c07602f),(255,0x67832c18605a),(257,0x59828006b03380f007002f),(258,14899429466),(262,0x6b82dc15e099),(266,2089045),(270,0xb3019c08c02f),(273,0x1fc0fc0780398130018),(276,0x5e02ec15e09a),(280,0x77833817e097),(282,0x7883bc1d609e),(285,0x3e01c00da06a02600b0038004),(289,15704498285),(293,0x1cc0d705c02dc150099),(298,0x18502b814c044004),(301,0xaa04e01700b003c004),(305,0xb201b00aa053),(322,0x13102600b0038004),(326,0x17e03f81f40d605502700b003c004),(327,0x14003c80f807002d),(338,0x28007c02600f807a03a01c0080038004),(340,0x34217e0b301fc0fa0670160078038004),(343,0x19d03f815c0aa04f),(350,0xd082e00fa06b),(352,0xbf01fc0dc02f),(354,0xf205e02b815408c038),(356,0x7e02600f8021),(366,0xbf01fc07601f),(371,0xbf01fc0e202f),(375,0xa5813805c01e),(376,0x33a0ea07302d80fe05e),(393,0x14a02f8168096045),(395,0xb001fc0a001f),(397,0xbf01fc0b601f),(404,0x17e0b301fc0ce04f),(412,0x5f80fe070028813005c01e),(417,0x5a81f80f007501fc0f802a),(427,0x7902a814808801d),(428,0x1fc0fc07803980f806f),(429,0xde06b831816e09f),(440,25502392365),(454,0xb0017809a020),(456,2916429),(486,0xb801c40dc04d),(487,0x150038014409c04c),(508,14362320982),(561,25233924137),(588,23891640325),(619,0x17e03f81ac0ce057),(647,0xfd07882ec170099),(659,0xbf01fc0e204f),(702,2064566),(703,16913399920),(707,0xb201f40d6024),(723,8120729636),(755,25233924121),(763,25636626463),(767,3547457),(768,27716632626),(770,3252489),(772,0x17e03f81c40d605e),(788,3186967),(795,0x17e03f819c0bc02f),(797,3186971),(807,3252519),(812,3186987),(813,3219755),(816,28253503538),(820,3416379),(822,27985068082),(826,0xb505280dc06c035816809c045),(834,3219787),(835,0x7e83c41d60cc),(837,8388976681),(840,3187015),(845,3187019),(851,15436062822),(857,0xf205e02b8154070016),(859,3449175),(861,0x14003680e005a020),(864,0xbf01fc0ae01f),(868,0x1e20e80668318188088),(869,3514721),(873,3449189),(874,0x5b82a414c096),(880,3416427),(891,3481969),(907,0xb201b005a029),(923,66524614721561),(927,0x2fc0f007303580fe03e),(929,8120844338),(930,0x7f03c81ac0ce03e),(939,0x7e83b41d609c),(943,0x17e05d02d80fe06e),(955,0x17e0b301fc0ce02f),(971,0xbf01fc0bc03b),(973,0x17e05d02d80fe05e),(981,0x1d00d00630310150098),(991,0xfe07e03c01cc054),(997,16980476091),(1001,0xbf01fc0ce04f),(1005,0x6b82dc14c099),(1089,0x5b02a00f2039),(1098,3137657),(1104,3481959),(1109,0x2ac0fe07e03580f8016),(1114,12617678885),(1119,0x6702fc14e09e),(1123,0x2cc156033815c0a404f),(1126,0x79037019c070026),(1130,66527836299334),(1131,3383679),(1134,3416405),(1140,3416445),(1144,3481897),(1153,0xfe06f82fc16c0ae),(1157,3449209),(1159,3514649),(1160,3383639),(1161,3416421),(1162,0x7f03c81b80bc038),(1165,0x17e0b001fc09e020),(1171,0x7382dc152096),(1172,69827109437502),(1175,0xbf01fc0ae03e),(1177,0x7f033815c0a404f),(1181,0xaa03580aa005),(1183,2916357),(1193,69827109306430),(1214,0x14001c00b404a020),(1216,0xb505280dc06b02d013808402a),(1220,0xb201c40d6044),(1231,0xb201ac0aa04d),(1235,0x1d40e605401fc0de028),(1242,0x28007f01e00ec070019),(1243,0xbf01fc0b603b),(1246,66527701696548),(1248,8121057316),(1253,16980475965),(1256,0xd605d01fc0be03a),(1258,0x7f03c81ac0ce05e),(1259,0xbf01fc0dc03b),(1275,0x5d0270136097),(1282,17181941995),(1285,0xfe06f82fc1740ae),(1296,0x17e03f81ac0ce05e),(1317,0xb201ac05a029),(1334,27985420365),(1338,0x17e03f81ac07c02f),(1339,0x17903e80f807001d),(1351,0x73835c16e099),(1354,0x15603f815c0aa016),(1365,0x15602f015c0aa046),(1369,0x6f035c16e099),(1371,0x17e03f81c40d603e),(1382,0x12a01d00b0056027),(1384,13691756731),(1390,0x2fc0ea07302e80fe05e),(1397,68727597793340),(1401,0xa000f807001d),(1417,0x1fc0fc07801f00de067),(1423,0x2d40e603881ac0a804a),(1425,0xbf01fc04201f),(1429,0xab016c0ae016),(1435,0x17e03f81ac0ce03e),(1446,0x1fa0f107703ac1940aa),(1455,0x7e833017a0bb),(1465,0x2ac0ea06b01fc0d4016),(1466,0x3b81d80eb06502e815c0ac),(1469,0xee073835c1520a6),(1478,0x7382f816e0a9),(1483,0xe706b82f816e0af),(1491,17114833137),(1496,0x166035819c05e029),(1502,16912957498),(1505,17046683773),(1507,0xe606b01fc0cc05f),(1508,0xfe07e03580f805f),(1510,0x6b02e80a603a),(1512,0x2c80fc07803a80f8044),(1518,0x7f033c17e0ba),(1521,0xbc02d8130079),(1525,17047715966),(1541,0x7e03580f8053),(1548,0xfc05d01fc0f803f),(1549,1491069),(1556,0x17c0ba05b829813809b),(1558,16913350762),(1565,16913317990),(1586,92369178271801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2454559 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9dc0bb80e50fd9 0x27440d38455013e 0x22e22a88390116 0x19445668a4b009d) (w 0x1a400e865b0d0a 0x2cdc04689d7030e 0x1b8445088d7093e 0x1c2c38887091226)) (q (w 0x2f1c295859111aa 0x116422a884d0116 0x1d2403b408b88b6 0x1c2c38a89130bfe) (w 0x22402a88150b2a 0xd402640778a66 0x15440e805500ee 0x116c22c84490b76))) (q (q (w 0x22543af40778116 0x1dc00d807500aa 0x209a03bc08b0892 0x1d1416782d50146) (w 0x27e41f883d102a 0x3a2070c52b1035 0x38440e40f9851e 0x1b40c9840a81c3)) (q (w 0x9d43f889a70196 0x14cc044807904ee 0x5ec0b2406d8a56 0x3e203cc7db0196) (w 0x22842ff8079035e 0x164404487110e2a 0x38403688630a6e 0x116422481330b76)))) (q (q (q (w 0x228400e406d88b6 0x72c38587110dc2 0xb5c40d81310b22 0x2b32065c929103a) (w 0x2284027801d1496 0x1c4446689130dc2 0x1a8c2c882770e16 0x20bc3f486510cba)) (q (w 0x75c034806b105a 0xb3c16a82d70146 0x27c03680cb1252 0x116422d80770116) (w 0xb3c06a401d889e 0x1e5c4978827009f 0x20e440a870911ae 0xb3c022406b8b22))) (q (q (w 0x1b63cb85c1104e 0x118c3f5819d1001 0x1b4396890b0bce 0x1ae00e881500d6) (w 0xa40a583390901 0x19b421d80298132 0x6c03a879a80db 0x1de2c8870911ae)) (q (w 0x10ec03d87170071 0x3543ff8829179a 0xb3c0e2893b171a 0x244c2e085bd0bee) (w 0x10fc38488d70f2e 0xfa03dc70b11ba 0x16f40b185f7055e 0x158403d884d11ae))))) (q (q (q (q (w 0x74384849b0036 0x1545cb8084807f 0x742e082cf00f7 0x1dc38488d7007e) (w 0xfe2c8801d00d6 0x1ae41f89d51079 0x1de2c882f10e11 0x212c06e83d900d9)) (q (w 0x28842fb81631222 0x28c46b85bd0a62 0x235c38585c1059e 0x1b638986cb0e12) (w 0xa62fb80290cd9 0xa2045c1b90319 0xf640b780298876 0x2444385884d16e6))) (q (q (w 0x218c31b87130d96 0x1ac03b8add00da 0x7401f801b0ac2 0x170204fc70911ae) (w 0x1dc56e806d032a 0xfc00d856100d6 0x27c38488d7003a 0xa3c0dc8302807f)) (q (w 0xfe01f859080d7 0x20f441380d51029 0x28843cb85c1059e 0x1b6215870911ae) (w 0x74036842b107d 0x1cda00ec591007e 0x143a01fc14b054a 0x74412406d850e)))) (q (q (q (w 0xb3c579803e80ef 0x17fc2d5829101aa 0x3ac12d403f8e2a 0x1dc401f883703f6) (w 0x1c542ff8711108e 0x32e07287fa813f 0x2744cf8811013e 0x115c3858913108e)) (q (w 0x4b402a885508a6 0x21cc00d8077013a 0x32a03bc449003a 0x211c21d8771007e) (w 0xe41018082807f 0x4441478af30372 0x244438888a10ee2 0x267c38a85ff0e12))) (q (q (w 0x27e385891310d6 0x744297869f1301 0x29e199817d014e 0x38c0448a4b01d1) (w 0x93c12680a7043a 0x1c4445086e11226 0x24440b7870b0cda 0x1b43fd40a78e12)) (q (w 0x16ac04f812d04ee 0x2444435816f0036 0x27e41b88470e12 0x62442a8457014e) (w 0x32e423886b0ee2 0x356277897d0925 0xa4405182cf00d5 0x73c268406b8b56)))))) (q (q (q (q (q (w 0x66c013836509de 0x93412786e10142 0x59c08f8c288147 0x8142db848d0596) (w 0xe408980b50616 0x28c13d88111496 0x1ac41b824f049a 0x1e43fd814b087e)) (q (w 0x1c243b8866d104a 0x1c542ff87111142 0x21cc435899f0892 0x28e3858913108e) (w 0x17fc385891301a9 0x1e441240b58e2a 0xc7c05c40dd8ff6 0xe40838151091a))) (q (q (w 0x267c2248771087e 0x28c3858913108e 0x52c05a80cb0036 0x37400e887300ee) (w 0x21ac22487111142 0x7443980770196 0x28c13b80dc8147 0x21ac22487111142)) (q (w 0x7443980770196 0xfe01f882480ef 0x2ec075832f0105 0x292c01c80ab03ea) (w 0x934412809d1022 0xb1404c803f106e 0x62442a866d0d66 0x17fc46e87090ee2)))) (q (q (q (w 0x21cc4cf843f0e2a 0xfe3858913108e 0x292c01081131395 0x27403d8811059e) (w 0x19b4063824f104a 0x211c439899f0e12 0x1d441b870b1226 0x18ec15880028043)) (q (w 0x138c01c81dd0b6e 0x169c248897d003e 0x841ee83df07d6 0x19a43b880d90296) (w 0x267c21f87150bfe 0x1c2c489884710e6 0x7e01f8075106e 0x1fea001c9cb0005))) (q (q (w 0x7401f801f006a 0x27a00fc01b00ee 0x22c01640218176 0x1fec03688111496) (w 0x6c2d582910042 0x1c4445088f10ee2 0x267c21f87150bfe 0x24440b7870b1226)) (q (w 0xccc35980990e12 0x864358847058a 0x51c05d80b50155 0x8441b80a7018e) (w 0x215433686b30132 0x237438487710312 0x211c435899f087e 0x2092010c70b1226))))) (q (q (q (q (w 0x1c542ff877100d6 0x244c423899f087e 0xeac269402d8e16 0x14b409388d503aa) (w 0xe404186590d22 0x1b44088a4b1762 0xb40a3814b0ff6 0x1c4445086e10ee2)) (q (w 0x244c423899f087e 0xb614883f10e16 0xc0c0d482d300b5 0x169c0b982b10612) (w 0x9c31486470b6e 0x2d401c80670226 0x1c542ff890f0296 0x244c4cf8713087e))) (q (q (w 0x83404240278e16 0x1fec02dc079007f 0x31c1278825004e 0x1c2438587710cda) (w 0x9e1f887111142 0x18ec08384e30005 0xfac01c84910b4e 0x10fc334814b016a)) (q (w 0xe3858913133e 0xc3fd805b1049 0x840168837004e 0x1dc400d801f10d6) (w 0x1dc38888a110e6 0x1b22001c01d108e 0xc8419684c1008e 0x62442a80a11556)))) (q (q (q (w 0x274056886b00b6 0x4b413b87fb104a 0x1c2c423801b04e2 0x1c2448887111142) (w 0x1dc00e8003003f 0x164400e88470856 0x170402780ae8007 0x19200ec0fd0f2e)) (q (w 0x4640a640218006 0x3f449384b301ca 0x2a5455580b7065a 0x6c00e872d0d6e) (w 0x9e076807301ae 0xa5c0a285310999 0x9c409589b503f6 0x344107826b0daa))) (q (q (w 0x1214042807d0182 0x10fc02a807b006a 0x1b2c2ff843b01fa 0x1ccc05786610dc2) (w 0x1cb4395872f0e62 0x158400e8075090e 0x9c03980d70252 0x6c00b81150042)) (q (w 0xd04257401d8006 0x7cc45f81e30966 0x3f402a807b03d6 0x741ec80ed0036) (w 0x25a00ec00301ae 0x1334265833302ba 0x1adc370843b1556 0x24cc04c872d0e56))))))) (q (q (q (q (q (q (w 0x5fc052807f09ae 0x16fa010c12901da 0x9e03989d70126 0x122016c2c30081) (w 0x2bc12781cf0226 0x3f40cd81eb005a 0x5740e5843b0da6 0xd943968661099a)) (q (w 0x9c39586e10996 0x6406b80bf0042 0x45400d8017003a 0x2e2010c00300e6) (w 0x7b40ee402d8892 0x3c1f5849702aa 0x52c016843f071a 0x1b4c1ef83dd0182))) (q (q (w 0x133439886cb0e5a 0x1cac37084cb06ca 0x842c580a5004e 0x7400c80bf01ae) (w 0xc0398115002e 0x8340428ab2801f 0x35c2c580a5001e 0x2fc039802101fa)) (q (w 0x3e0018115003a 0x3a00bc42b01ad 0xe00180d70856 0x79a007c5010f95) (w 0x76224801981be 0x6c00180218a02 0x164438488d70f36 0x3e00d8003001e)))) (q (q (q (w 0x9e0a482b50605 0x34a007c00f1049 0x76c008806103de 0x2d7c15582ad05c6) (w 0xb6077816103be 0xc280801d12a5 0x140400c40358036 0x9bc24480d08083)) (q (w 0x2744466817b0916 0x8a023c2cf0b76 0x2d342458101044e 0x6402f81e916ea) (w 0x245428b848903ce 0x40200cc02d0a02 0x12245ba848b0046 0x8e0f381e900be))) (q (q (w 0x20b416780470031 0x6616a802d0906 0x284023c3d50165 0x2b402d81e9179a) (w 0x9d413b87ff0fd2 0x1c44450801904e2 0x120c41685910e16 0xb416a88270a02)) (q (w 0x6c001800f006a 0x8ec02384908033 0x16ac0f3838303d2 0x1dc428084c70ac2) (w 0xb441b8027051e 0x1c542ff870b1226 0x8400f40278b22 0x6400d80030b22))))) (q (q (q (q (w 0x2dd41138b4c803f 0x7a402f802d0046 0xc2011c50103ce 0x7a40118235027a) (w 0xb3c28081e70082 0x6c007801f004e 0x3f4007c0190006 0x6c34380028033)) (q (w 0x93c1268056803f 0x5c41ec81ad07ee 0x2fc06b812901da 0x8e2e0872d0d6e) (w 0x3140608041007e 0x17fc2db82b1136a 0x140401085c10e66 0x1cc01680af05aa))) (q (q (w 0x6c00180190906 0x52c0114021801e 0x1aa41e783170902 0x93c12683330012) (w 0x5c41ec81ad1266 0x2fc06b812901da 0x170439886cb0e5a 0x764134400985aa)) (q (w 0x37c018808513ee 0x1741c181e90012 0x84138801d003e 0x1cc28085610906) (w 0xc00c802d015e 0x209a004c00f0036 0x1c2446b89b70f96 0x6c21585010b22)))) (q (q (q (w 0x2404880090006 0x6dc001c009002e 0xb94002804a8013 0xba002c0030586) (w 0x20f401588390192 0x10c4216813f0a32 0x1c24488875101ce 0x244c4c4811d0b22)) (q (w 0x2c7a007c5910e16 0x3c0c4802b0836 0x209c2c8870b0dc2 0x39c2dc883f1082) (w 0xc5d38215002a 0x252007c009000a 0xccc33680bd049e 0x2cac241883d118e))) (q (q (w 0x21043a88839005e 0x244438888a10e16 0x164438480e7018e 0x209c001800f0102) (w 0x4da00ac009000a 0x30c13887eb0212 0x1d5c336816b04ae 0x2c03189c10b5e)) (q (w 0x281406380150906 0x209c21684311082 0x1c2c0738009000a 0x17fc38886f70e12) (w 0x3c04085910e2a 0x2c445a40058006 0x12244e085af0eae 0x120c245800b00c6)))))) (q (q (q (q (q (w 0xc2dc80050312 0x10ac0078a050012 0x39c00b800301ce 0x112402840038006) (w 0x2452002c609019a 0xa32004c4590a62 0xb04019400b855e 0x29d2007c31b038a)) (q (w 0x4d4177401585ae 0x2adc10c83ad0626 0x2f441a180cd0c12 0x5e001856110e2) (w 0x13f42d681f70925 0x1a415d81168033 0x6e19487770552 0xb6453b82850355))) (q (q (w 0x1c542ff801b1646 0x29b448988e90032 0x1c4445087770e16 0x6e2c9870911ae) (w 0x21400ec1ef032d 0x8622182a8803f 0x203a011c0031069 0xc42940278006)) (q (w 0xbe001887e805b 0x21da018c00310d1 0xc42240338006 0xfe00187f8806b) (w 0x208a020c00301e1 0xc43840478006 0x12e001876c8093 0x3062027c0031155)))) (q (q (q (w 0xc5de40518006 0x17600181bc80af 0x2f2202fc0030afd 0xc61d40618006) (w 0x1960018c2c80c7 0x2c4a033c0030f7d 0xc06d40698006 0x1b6001857c80d7)) (q (w 0xb22039c0031815 0xc0e040758006 0x1ee001822280ef 0xd6203ec00317d5) (w 0xc0df407f8006 0xe00181a28103 0x1840398029009d 0xb8c00640298fa6))) (q (q (w 0x110c16e82a8801b 0x235c38888a100ae 0x43c027c4fd0e12 0x1a9c03e870b11d2) (w 0x164c3858913127e 0x22402880f880af 0x17fc0fe82dd0fa6 0x1644384871511ae)) (q (w 0xc4011802f006a 0x1d4202bc0570096 0x10ac01a40899276 0x22c07f80568117) (w 0x1faa02bc05701ce 0x23a40824091887a 0x15c24185950e16 0x63c13d80588127))))) (q (q (q (q (w 0x2e1b8800a80b3 0x2561a08a8f0f55 0x11a04bc06112a5 0x1e5c224806100aa) (w 0x15c2ca870911ae 0x156049802f0046 0x2661a081f306b5 0x112c218838f00dd)) (q (w 0x12443368493049e 0x244c0a180270026 0xac073802d07c2 0x164c38587091222) (w 0x8c02b8055008e 0x9dc04840138126 0x13a011c01301e6 0x23a408788dd0112))) (q (q (w 0x1a9c5e185910e16 0x78438840238046 0x5ec17a859103ca 0xc410687db03ae) (w 0x8c0098277007e 0x8c0178051012e 0x75c5058ab28047 0xae0098c65041a)) (q (w 0x2002027c12f0025 0xac0274051887a 0x4c011802b825a 0x13e13a80268047) (w 0x142011c02300d9 0x8c02c804f04ea 0x18a011c06d0026 0x235c224873f00f2)))) (q (q (q (w 0x1c4438489531142 0xc01e859105aa 0x1b4011813b0046 0x14613b807a8007) (w 0x63c2418b7b00e1 0x2e344938bdd0462 0xc026802300a2 0xac44140038026)) (q (w 0x3fc001c0130006 0xe00180e70116 0xac456881610375 0x164438588e90006) (w 0x44224801c8027 0xaac16782e312a6 0x77c009800301de 0x19200ec00301de))) (q (q (w 0x742c8870b057a 0xae1438bc30047 0xaac48184df032d 0x3bc00982ad0452) (w 0xac60d40138006 0x244436580288057 0x1c2438982d711ae 0x1842c889530e16)) (q (w 0x158407280f30062 0x1360238035005e 0xae026842f0056 0x20f42fb868b0041) (w 0x235c38888a11002 0x1c2c489893f0e12 0x9f401140218b22 0x8621e80208047)))))))) (q (q (q (q (q (q (w 0x1f421780231835 0x212c194809a8047 0x234014404d909a 0x394018808b00b6) (w 0x2284385802f0ac2 0x1c2448888d70e22 0x13c2c987130d96 0x11c01180350056)) (q (w 0x21401b40238046 0x2c431402b841a 0x2e46b884b107a 0x19a011c0810045) (w 0x39c0118037887a 0x15660d80e5085e 0x20f44238001107d 0xc416780768003))) (q (q (w 0x8c001802b0362 0x15e073827d00aa 0x1fc018815b093d 0x21c327813b0c02) (w 0x235c15786c105ce 0x17438887091142 0x67c02b802d00e6 0xbc01180350066)) (q (w 0x92a02cc05501ce 0xae13e80030056 0x5a41ab848f0365 0x1b0404380830c0a) (w 0xac0168073055e 0x1c2447888d705ce 0x9c2c9823f0e22 0x39c0178059009e)))) (q (q (q (w 0xd4019804b01b2 0x22a015c0550046 0xae015805980aa 0x127c4e081530305) (w 0x154011807f0062 0x16e0cf84830056 0x8fc03480430309 0x16c027802700d6)) (q (w 0x1b0404386050c9e 0x228446b801705ce 0x244c37086f711e2 0x1c2c3888709011e) (w 0x15c016807300ba 0xcc06c80e7005e 0x16402a802b0046 0x6a00bc055008e))) (q (q (w 0x7c008402384ee 0x7e13d800d03be 0x1fac42380231079 0x7403e4023802e) (w 0x8c21a80138026 0x244c49f819f0ac2 0x7601b85910e16 0x33c085817504bd)) (q (w 0x2140cd820503fe 0x244c49f8023086a 0x1644575870b0562 0x9ec006814f0022) (w 0x90c0cf80170006 0x2a43a1400d803a 0x111400c80119382 0x16b4011811b04c6))))) (q (q (q (q (w 0x1c2c48988e9127e 0x90c0cf801717c6 0x1b040054019803a 0x2284485804d0036) (w 0x111438488d70e22 0x24fc01182b911d2 0x67c2c8870b1226 0x90c00c800d15d6)) (q (w 0x624008400b803a 0x3dc0aa80248023 0x124419189c1035e 0x14c35180110016) (w 0x46c21a84450572 0x244c370893f0046 0x342c88aeb0e16 0x90c0cf80170032))) (q (q (w 0x98c300400b803a 0x1114012891302ae 0xaec15c870b0e12 0x1442c9803b137a) (w 0x90c00585610002 0x3fc0cf8017003a 0x607f807d0042 0x3da005c42f0025)) (q (w 0x9434d800702aa 0x161c0fb83910072 0x90c24c806500fa 0x1b840cf80078236) (w 0x2bac2c8870b1226 0x22fa006c00b0486 0x78c257804507a6 0x12cc04c8341012a)))) (q (q (q (w 0x4660d83210006 0x9540e2808f0ce9 0x1a6c00883f90d82 0x292c0b683910072) (w 0x1f400385870922 0x1c2446b86e100ca 0x1c2c08d89130932 0x90c0008aeb0b22)) (q (w 0xe2003c00d0016 0xae4423883f001e 0x46c0038439086a 0x1c2448988d70932) (w 0x90c2c88aeb0e16 0x120c00040078016 0x194002805e8003 0x1c2446b86e1007a))) (q (q (w 0x16443858001000e 0x11a000c0ff085e 0x1aec38b4005803e 0x9c21f843b0072) (w 0x1ddc0148083000a 0x244c13b804b0006 0x244438888a10e16 0x17dc21587150bfe)) (q (w 0x1c2446b80751236 0xfc2f387130d96 0x40178035002e 0x142418030800b) (w 0x401a842b01de 0x3d2001c5610006 0x12c03f83cd087e 0x149c04184830066)))))) (q (q (w 0xb9c38886f70bee 0x1c2446b80030066 0xd400b803f0bce 0x96a001c001005e) (w 0x1d42fb800901aa 0x1c542ff82770096 0x12400a870b1226 0x179c38488d70006)) (w 0xbc01a8017007e 0x401a82150002 0x35a001c0410003 0x18001087a))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2474264 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 0x7e03e00f8078) (lf 286739) (lf 286739)) (lf 3288719403) (lf 16711884953) (lf 3522841)) (node (lf 401425) (lf 34638710399003) (lf 15638257831) (lf 3514795)) (node (lf 0xda04f0270136092) (lf 13624713411) (lf 69826572574767) (lf 14630821978)) (node (lf 96218610196643) (lf 15906513101) (lf 16980476092) (lf 17046839422))) (node (node (lf 1122437) (lf 1450033) (lf 6376087639) (lf 3244331)) (node (lf 0x11400e0054024004) (lf 4094124077) (lf 1925227) (lf 3285391)) (node (lf 2080595991) (lf 14430036163) (lf 0x7f83bc1d60cf) (lf 1187975)) (node (lf 0x2500300148098048008) (lf 13893198023) (lf 0x8083fc1fa0f9) (lf 0x7302a00cc028))) (node (node (lf 0x150098048022410c084) (lf 0x13201d00cc044012) (lf 0x6f836c1ae0cf) (lf 3473729)) (node (lf 0x6b82dc132097) (lf 4228341807) (lf 62129722712109) (lf 3539321)) (node (lf 270367) (lf 0xe80680318188088) (lf 0x8083c41de0ed) (lf 15704580202)) (node (lf 0x25403a01700b0056022) (lf 6107619411) (lf 3416479) (lf 0x6d02e80b403a))) (node (node (lf 647185) (lf 8120639529) (lf 1925351) (lf 3342667)) (node (lf 0x1b00a004c8258128088) (lf 4228358193) (lf 0x7e83c41da0cd) (lf 1105925)) (node (lf 1368227) (lf 0x75836c1960c3) (lf 25233924152) (lf 12483436602)) (node (lf 4094009381) (lf 0x15602b814808c016) (lf 3162383) (lf 0x7803680e005a)))) (node (node (node (lf 1204359) (lf 3154468903) (lf 0x6f836c19609b) (lf 3490079)) (node (lf 1450129) (lf 0x27403e01e00ec06402a) (lf 0xee074039c18c0a6) (lf 3457381)) (node (lf 4093911069) (lf 1663171) (lf 69826438324303) (lf 15704563818)) (node (lf 0x7382dc1520a7) (lf 5436465227) (lf 0xbf01fc0dc03e) (lf 0x6b02600ac018))) (node (node (lf 1105927) (lf 62125695672361) (lf 6376054863) (lf 3309873)) (node (lf 1220755) (lf 8389107757) (lf 0x16a03701b00d604a) (lf 3457393)) (node (lf 0x4780bc03e010007c034016) (lf 0x73835c19e0c7) (lf 0x1e00ef075039819c0ae) (lf 11275395112)) (node (lf 0x5c82a414e0a5) (lf 16040714439) (lf 0x8083f81f80f8) (lf 0x7e02a00f8028))) (node (node (lf 368645) (lf 12349374612) (lf 0x7f837c1b609f) (lf 3490115)) (node (lf 0x16c09e04c025c124086) (lf 8523341855) (lf 8389533805) (lf 3391869)) (node (lf 88521290481808) (lf 1663051) (lf 0x8083c41d20d1) (lf 16644104312)) (node (lf 0x5d82b41560a3) (lf 6107586579) (lf 3547567) (lf 0x7c02e80f003a))) (node (node (lf 1433745) (lf 12416639129) (lf 1925283) (lf 3359063)) (node (lf 50031738724379) (lf 0x14001f00f0070020) (lf 0xf007683a81980ac) (lf 1187973)) (node (lf 3020234789) (lf 0xea06d03381960c2) (lf 0x8083e41d20b9) (lf 14630920282)) (node (lf 11879686315) (lf 0x6f03601ae0c6) (lf 3293455) (lf 0x7503980d4066)))) (node (node (node (lf 1597587) (lf 12819243183) (lf 0x6f036c19409a) (lf 3162407)) (node (lf 1812127763) (lf 0x5f82f417609b) (lf 16712016103) (lf 3424615)) (node (lf 12684861595) (lf 13758931139) (lf 0x7f83c41de0eb) (lf 16644087928)) (node (lf 0x1cc0ae054029c144086) (lf 6375989323) (lf 0x8083fc1de0df) (lf 0x7802600e0018))) (node (node (lf 581639) (lf 97318524526761) (lf 8523603999) (lf 3391803)) (node (lf 1237015) (lf 12685107357) (lf 15906726091) (lf 3391859)) (node (lf 10671579287) (lf 14027382921) (lf 62129856946257) (lf 12483354682)) (node (lf 0x1700b00548298148088) (lf 7583965263) (lf 3162371) (lf 14631223386))) (node (node (lf 1417361) (lf 0x5c82dc14e097) (lf 0xdf06d035819c09e) (lf 3260741)) (node (lf 31338296188951) (lf 0x7f82fc1760b7) (lf 8389501005) (lf 3539325)) (node (lf 2885984291) (lf 0x29405a0270130096042) (lf 0x1e20ee07603a01a00b0) (lf 17046757502)) (node (lf 0x7582ec1560a3) (lf 14497120404) (lf 3293449) (lf 0x7303580cc056))) (node (node (lf 1695879) (lf 0x7c82e416e099) (lf 23891312676) (lf 3539287)) (node (lf 0x23405a00f0070036012) (lf 1597507) (lf 62129856929895) (lf 11275378728)) (node (lf 11611185315) (lf 5436448837) (lf 0x8003e41b00b8) (lf 15704662122)) (node (lf 11879686309) (lf 0x6f035c18c096) (lf 3277077) (lf 0x7f03980fc066)))) (node (node (node (lf 73733) (lf 12819226791) (lf 1024077) (lf 3424553)) (node (lf 10403094675) (lf 0x5f02f017609a) (lf 0x7c83c41d20a9) (lf 3441003)) (node (lf 0xbc0500274134094) (lf 56630687883331) (lf 0x7883bc1ce0af) (lf 17046741118)) (node (lf 31338833174565) (lf 7449862223) (lf 0x8003fc1dc0de) (lf 12215189544))) (node (node (lf 1630343) (lf 0xb105702b0150090) (lf 69825364451407) (lf 3350935)) (node (lf 0x22c01e00c005c024006) (lf 16980091053) (lf 0xee07603ac1940aa) (lf 3424633)) (node (lf 14966579351) (lf 15638077637) (lf 0x17003881b80d8030) (lf 14630838362)) (node (lf 1400875) (lf 16174948559) (lf 3227907) (lf 16644489336))) (node (node (lf 1679533) (lf 0xbe05c02dc14c096) (lf 778321) (lf 3260743)) (node (lf 0x23003800c8058028008) (lf 0x7f82fc16e09f) (lf 0x7883b41d60cd) (lf 3441023)) (node (lf 11208532131) (lf 0x6d83341960c3) (lf 24830951474) (lf 11275477032)) (node (lf 3288703019) (lf 52232641470535) (lf 3244301) (lf 0x7e03580f8056))) (node (node (lf 0xce0570278120086) (lf 0xf805c82d8150098) (lf 0xb301b80ce026) (lf 3375457)) (node (lf 0x6d827c136093) (lf 5033746499) (lf 69826572574823) (lf 12483338298)) (node (lf 56627600613411) (lf 14027432139) (lf 0xbe01f40d803c) (lf 16644186232)) (node (lf 15906218149) (lf 16711885015) (lf 3408153) (lf 0x7f03a80fc06a))))) (node (node (node (node (node (lf 548883) (lf 0x7f03e00fc078) (lf 548883) (lf 548883)) (lf 3288719399) (lf 1794139) (lf 3162395)) (node (lf 663569) (lf 33539064487979) (lf 16040911015) (lf 3375461)) (node (lf 0xda05d027813809b) (lf 1614019) (lf 69826438324327) (lf 15435874309)) (node (lf 0x5b82a414e0a3) (lf 15906480325) (lf 2089087) (lf 92369177608216))) (node (node (lf 1220741) (lf 3288719401) (lf 6376087631) (lf 3309867)) (node (lf 10268876947) (lf 4094124061) (lf 61030211084363) (lf 3375473)) (node (lf 4228112411) (lf 14430101703) (lf 0x7f83bc1d60af) (lf 10200743943)) (node (lf 0x2500380148098048008) (lf 14966972619) (lf 0x8083fc1fa0f1) (lf 0x7502a00d4028))) (node (node (lf 237585) (lf 12685090965) (lf 0x7f837c1b60d7) (lf 3506497)) (node (lf 0x5b827c12e093) (lf 4228341791) (lf 8389501035) (lf 3187075)) (node (lf 270365) (lf 0xe806c0318188088) (lf 0x8083c41de0e9) (lf 16107044871)) (node (lf 96218878664867) (lf 5839151171) (lf 3449251) (lf 0x7302e80cc03a))) (node (node (lf 647215) (lf 8120639513) (lf 1892547) (lf 3178833)) (node (lf 0x1b00b8050026412c088) (lf 4228259873) (lf 0x7e83c41da0ad) (lf 1089543)) (node (lf 1400995) (lf 0xda06703301960c2) (lf 25233924152) (lf 14362001425)) (node (lf 7315234853) (lf 0x15602f015c08c016) (lf 3211535) (lf 0x7c03680f005a)))) (node (node (node (lf 1335431) (lf 4228243495) (lf 14899962058) (lf 3195173)) (node (lf 1712273) (lf 0x27403e01e00ec05401a) (lf 0x7c83c41d20e7) (lf 3539301)) (node (lf 270365) (lf 1613893) (lf 69826438324271) (lf 16107044869)) (node (lf 0x5b82bc14e0a3) (lf 5436465223) (lf 0xbf01fc0bc03e) (lf 0x6d02600b4018))) (node (node (lf 73735) (lf 7583703085) (lf 8523604055) (lf 3162419)) (node (lf 10537345173) (lf 8389107741) (lf 0x16a03701b00d602a) (lf 3482023)) (node (lf 10805829787) (lf 0x1cc0d6067031c184086) (lf 0x1fc0f0077839819c0ae) (lf 1490951)) (node (lf 92919941079177) (lf 16040845519) (lf 0x8083f81f80f0) (lf 0x7f02a00fc028))) (node (node (lf 368669) (lf 12617810068) (lf 0x7f837c1ae0cf) (lf 3178821)) (node (lf 0x1ac09e04c025c124086) (lf 69823216705567) (lf 7584194637) (lf 3416479)) (node (lf 88521156264080) (lf 58829979623499) (lf 0x8083c41d20b1) (lf 16912449543)) (node (lf 0x7582ec15a0ab) (lf 14564237461) (lf 3383707) (lf 0x7e02e80f803a))) (node (node (lf 1695889) (lf 16711622839) (lf 0x7503981840a2) (lf 3424599)) (node (lf 50031738740763) (lf 0x14001f00f0060020) (lf 0xfc07683a81980ac) (lf 10200743941)) (node (lf 0x24802c0140094044004) (lf 1679437) (lf 0x8083e41b20b9) (lf 15435874321)) (node (lf 11611234469) (lf 0x6f03601ae096) (lf 3326223) (lf 0x7803980e0066)))) (node (node (node (lf 1597603) (lf 11745452199) (lf 745549) (lf 3227943)) (node (lf 3422740499) (lf 0x5e82ec15609b) (lf 0x7c83a41ce0a9) (lf 3457383)) (node (lf 10805813397) (lf 1679557) (lf 0x7883bc1d60af) (lf 16912449541)) (node (lf 0x1cc0b6057029c144086) (lf 7449731147) (lf 0x8083fc1de0bf) (lf 0x7c02600f0018))) (node (node (lf 1122439) (lf 0x7882c415e0ad) (lf 52232909938767) (lf 3178813)) (node (lf 47830433718291) (lf 16980091067) (lf 0x7683ac1960ab) (lf 3252619)) (node (lf 12819095707) (lf 15638143175) (lf 62129856946225) (lf 14362001415)) (node (lf 0x1d00b00548298148088) (lf 7583965261) (lf 3187075) (lf 15436529766))) (node (node (lf 1679505) (lf 0x5f02e016e0a6) (lf 0xfe06f83681ac09e) (lf 3342661)) (node (lf 0x46007002000c8058028008) (lf 0x7f82fc1760af) (lf 8389500973) (lf 3359103)) (node (lf 3422855203) (lf 0x29406a0270130096042) (lf 0x2000f107703b01a00b0) (lf 10200743953)) (node (lf 0xba05702b01560a2) (lf 1605780) (lf 3326217) (lf 0x7503580d4056))) (node (node (lf 1433759) (lf 12416524441) (lf 0xb201b0088024) (lf 3391835)) (node (lf 0x6d8274136093) (lf 4765294659) (lf 69826572574827) (lf 1490949)) (node (lf 11611218085) (lf 663629) (lf 0x7c83a01b00b8) (lf 16107044881)) (node (lf 12685025453) (lf 1777879) (lf 3211543) (lf 0x7803a80e006a)))) (node (node (node (lf 172037) (lf 16040452263) (lf 1024029) (lf 3457321)) (node (lf 10403111059) (lf 0x5e02ec15409a) (lf 16175145129) (lf 3457387)) (node (lf 1302559) (lf 56630687948871) (lf 0x7f83c41de0cf) (lf 139271)) (node (lf 26940786663433) (lf 14027448523) (lf 0x8003fc1dc0be) (lf 0x5d02a0074028))) (node (node (lf 0x210018008002400c004) (lf 0xf005882b8150090) (lf 69825364451359) (lf 3375425)) (node (lf 0x22c05600f005c024006) (lf 16980091037) (lf 1941613) (lf 3449251)) (node (lf 14966841503) (lf 15638143173) (lf 0x2e007103701b00a0030) (lf 15435874311)) (node (lf 58827831877675) (lf 16174948557) (lf 3285391) (lf 16912924796))) (node (node (lf 0xcc0560270120084) (lf 0x5f02dc14c096) (lf 778273) (lf 3162443)) (node (lf 0x230038010006402c008) (lf 0xbf05d02d815c09e) (lf 0x7883b41d60ad) (lf 3473791)) (node (lf 11476967587) (lf 0x75836c19a0cb) (lf 2039929) (lf 1490961)) (node (lf 3288703013) (lf 52232641372183) (lf 3260685) (lf 0x7f03580fc056))) (node (node (lf 1187857) (lf 1531963) (lf 0xb3019c08c026) (lf 3440993)) (node (lf 0x6d82ec13e09b) (lf 5570617411) (lf 62129856897103) (lf 14362001413)) (node (lf 56628003282983) (lf 13758980293) (lf 17181941996) (lf 16912449553)) (node (lf 15906349229) (lf 2040025) (lf 3424537) (lf 0x7c03c00f0070))))) (node (node (node (node (node (lf 548899) (lf 0x7f03f00fc07c) (lf 548899) (lf 548899)) (lf 4228259887) (lf 6107521051) (lf 3195163)) (node (lf 1187977) (lf 33539064487963) (lf 15503777959) (lf 3391845)) (node (lf 1286173) (lf 13624729795) (lf 61030076833871) (lf 15436128358)) (node (lf 0x5b82bc1520a7) (lf 0xec06803341940c4) (lf 69826438225983) (lf 12215058456))) (node (node (lf 1351813) (lf 7583703087) (lf 8523604059) (lf 3457325)) (node (lf 10268876947) (lf 8389107771) (lf 61030211084331) (lf 3408241)) (node (lf 4228112407) (lf 15503843527) (lf 0x7f83bc1ce0cf) (lf 10201653272)) (node (lf 0x25003801800a404c008) (lf 16040714443) (lf 0x8083fc1f20f1) (lf 0x7802a00e0028))) (node (node (lf 368657) (lf 12617973924) (lf 0x6f836c1ae09f) (lf 3522881)) (node (lf 0x6b82dc12e093) (lf 8523341883) (lf 7315742797) (lf 3219847)) (node (lf 270361) (lf 0xe806c034018c088) (lf 0x8083c41da0e9) (lf 16107233392)) (node (lf 0x5d82bc15a0ab) (lf 5839151123) (lf 3482023) (lf 0x7502e80d403a))) (node (node (lf 0x21c04e0170078020006) (lf 66524279021593) (lf 1892515) (lf 3211601)) (node (lf 0x1b00b80500264128088) (lf 0x28003e01e00e0060020) (lf 0xfc07803b41d40cc) (lf 1187845)) (node (lf 1351717) (lf 0xea06703301960c2) (lf 25233924152) (lf 14362484822)) (node (lf 7315365933) (lf 0x6f83641ae097) (lf 3244303) (lf 0x7e03680f805a)))) (node (node (node (lf 1597575) (lf 7449468967) (lf 14899962010) (lf 3227941)) (node (lf 1204243) (lf 0x27403c01d80c805401a) (lf 16175145191) (lf 3359079)) (node (lf 499741) (lf 0x1440260114084004) (lf 69826438291535) (lf 16107217008)) (node (lf 0x7382dc14e0a3) (lf 7449747535) (lf 0x17e03f81b80bc03e) (lf 0x7302600cc018))) (node (node (lf 188423) (lf 7583703081) (lf 6376054815) (lf 3195187)) (node (lf 1253525) (lf 0x27807c01e80e805801c) (lf 0x16a03601ac09402a) (lf 3539313)) (node (lf 12819112095) (lf 14564253893) (lf 0x1fc0ef075039819c0ae) (lf 1491079)) (node (lf 0x7482e41620a9) (lf 0x1dc0de068033c1940c6) (lf 0x8083f81f00f0) (lf 12483739706))) (node (node (lf 630829) (lf 0x5e02e0148094) (lf 0x7f837c1ae09f) (lf 3195205)) (node (lf 0x1ac0b604f026012e086) (lf 0x5f82ec16e0af) (lf 7584194605) (lf 3441021)) (node (lf 1335331) (lf 58829979639883) (lf 0x2000f107703b01d00d0) (lf 16912539772)) (node (lf 0x5d82bc1560a3) (lf 1769668) (lf 3211529) (lf 0x7f02e80fc03a))) (node (node (lf 1302663) (lf 0x5c82dc152099) (lf 23891640388) (lf 3473751)) (node (lf 50031738707987) (lf 0x14001f00e0060020) (lf 0xfc07803b41980ac) (lf 10201636888)) (node (lf 95119098552483) (lf 5167996997) (lf 0x8003e41d00d8) (lf 15436226662)) (node (lf 12684992683) (lf 0x6c035c18c096) (lf 3178773) (lf 0x7c03980f0066)))) (node (node (node (lf 0xc2051024810c084) (lf 12819226795) (lf 1024091) (lf 3309863)) (node (lf 5570224147) (lf 0x5f82ec15609b) (lf 15638257833) (lf 3359083)) (node (lf 12684894365) (lf 1630279) (lf 0x7f83c41de0e7) (lf 16912523388)) (node (lf 1384489) (lf 6375989319) (lf 0x8083fc1be0bf) (lf 0x7e02600f8018))) (node (node (lf 1237127) (lf 0x7882c415e0a9) (lf 69825364451415) (lf 3277117)) (node (lf 47830836387863) (lf 0x7e82f41760ad) (lf 16040943819) (lf 3375481)) (node (lf 14966579355) (lf 15637995657) (lf 62129856716849) (lf 14362402902)) (node (lf 0x1d00b805802a414c088) (lf 0x2a00700288138098010) (lf 3195139) (lf 15704965226))) (node (node (lf 1417373) (lf 0x5f02e016e096) (lf 0xfe06f836819c09e) (lf 3162439)) (node (lf 0x23002000c8058028008) (lf 0x7f82fc17609f) (lf 0x5b00f807003681a809802c) (lf 3383707)) (node (lf 2886000675) (lf 0x29406a02d013809804b) (lf 0x2000f107703a01a00b0) (lf 10201735192)) (node (lf 0xea05702b01560a2) (lf 14497120404) (lf 3178765) (lf 0x7803580e0056))) (node (node (lf 1695903) (lf 16711622825) (lf 1892455) (lf 3277149)) (node (lf 0x6d82ec13a09b) (lf 5033730115) (lf 62129856929871) (lf 1491077)) (node (lf 0xac0540294144084) (lf 630853) (lf 2072701) (lf 16107315312)) (node (lf 15906250925) (lf 16711885015) (lf 3277079) (lf 0x7c03a80f006a)))) (node (node (node (lf 303109) (lf 16040583343) (lf 0x15c03e016809801c) (lf 3162411)) (node (lf 84672462880915) (lf 0x5f02ec15409a) (lf 16712016041) (lf 3506539)) (node (lf 4228128799) (lf 0x28c056027011c084006) (lf 0x7f83c41de0af) (lf 1187847)) (node (lf 26940786647049) (lf 14966989007) (lf 0x8003fc1bc0be) (lf 0x6b02a00ac028))) (node (node (lf 0x210028008002400c004) (lf 3959840803) (lf 69825364418639) (lf 3408193)) (node (lf 0x5b826412e093) (lf 0xfc05e82e815809c) (lf 7584194667) (lf 3473785)) (node (lf 2214846489) (lf 0xe806c034018c0c4) (lf 0x17003881b80a0030) (lf 15436144742)) (node (lf 58827831894059) (lf 0xf00688338198090) (lf 3326211) (lf 17047142526))) (node (node (lf 253969) (lf 1515577) (lf 663585) (lf 3195211)) (node (lf 0x2300380100064028008) (lf 0xfe05f82e815c09e) (lf 0x7e83b41d60cd) (lf 3506559)) (node (lf 1351843) (lf 0x6d833c1960c3) (lf 3080313) (lf 1491089)) (node (lf 4094042157) (lf 0x15602f015c0a4046) (lf 3293453) (lf 0x7303680cc05a))) (node (node (lf 139273) (lf 34638710399027) (lf 0x166037019c08c026) (lf 3473761)) (node (lf 0x6d82ec136093) (lf 0x2840520250118088043) (lf 62129856897071) (lf 14362386518)) (node (lf 56628003266595) (lf 15906480331) (lf 0x8003f41d80bc) (lf 16912621692)) (node (lf 0x1d80bc05802b41540a4) (lf 1777817) (lf 3473689) (lf 0x7e03c00f8070))))) (node (node (node (node (lf 0x204042011004800c004) (lf 7449485359) (lf 0x2b405e02d814809401a) (lf 3359007)) (node (lf 1319057) (lf 34638576115739) (lf 0x77839c18e0a7) (lf 3424613)) (node (lf 237595) (lf 1630403) (lf 61030076833839) (lf 15704342533)) (node (lf 0x7382bc1520a7) (lf 1695823) (lf 0xbf01fc0dc05e) (lf 0x5d0260074018))) (node (node (lf 1613957) (lf 3288703017) (lf 6376087583) (lf 3211569)) (node (lf 10537312403) (lf 68723570860077) (lf 59930564976683) (lf 3441009)) (node (lf 6375858207) (lf 15503909063) (lf 0x7f83bc1ce0af) (lf 11274616839)) (node (lf 0x25003801800a4048008) (lf 14966972615) (lf 0x8083f41f20f1) (lf 0x7c02a00f0028))) (node (node (lf 630801) (lf 12617973908) (lf 0x7f837c1b60cf) (lf 3547567)) (node (lf 0x6b82dc13e097) (lf 8523341871) (lf 7315742765) (lf 3375485)) (node (lf 88521290514576) (lf 0xe806c0340188088) (lf 0x8083c41da0d1) (lf 16643981319)) (node (lf 0x7582bc15a0ab) (lf 6107586627) (lf 3514795) (lf 0x7802e80e003a))) (node (node (lf 1302673) (lf 12416639145) (lf 1925315) (lf 3342673)) (node (lf 1269787) (lf 0x14001f00f0070030) (lf 0xfc07803b41d40ac) (lf 1089553)) (node (lf 2751766563) (lf 0xea06d03301960c2) (lf 0x8083e41d20d9) (lf 14630469649)) (node (lf 0x4b00d803c01800b4054024) (lf 0x6f835c18e097) (lf 3260687) (lf 0x7f03680fc05a)))) (node (node (node (lf 1335443) (lf 7449600047) (lf 14698496154) (lf 3309861)) (node (lf 1543675923) (lf 0x27403e01d80c805401a) (lf 0x7883a41ce0a9) (lf 3408231)) (node (lf 10537361557) (lf 1614019) (lf 69826438291503) (lf 16643981317)) (node (lf 0x7382dc15e0a7) (lf 5302214727) (lf 0x17e03f81b80bc03e) (lf 0x7502600d4018))) (node (node (lf 319495) (lf 0x4c00e003101700b0050010) (lf 8523604047) (lf 3309875)) (node (lf 1286293) (lf 12685107373) (lf 0x16a03701ac09402a) (lf 3359091)) (node (lf 14966595743) (lf 15637995717) (lf 1974385) (lf 12482723847)) (node (lf 0x7482e4152089) (lf 1712209) (lf 0x8083f01f00f0) (lf 14362787926))) (node (node (lf 0x21804c0160070020004) (lf 0x5f82e416e0a7) (lf 0xfe06f83681ac0ce) (lf 3227973)) (node (lf 18143619768329) (lf 0x5f82ec16e09f) (lf 68727060930605) (lf 3473789)) (node (lf 2617548835) (lf 58829979607107) (lf 0x2000f107703b01d00b0) (lf 17046683655)) (node (lf 0x7582ec15e0ab) (lf 1769620) (lf 3227913) (lf 0x6d03580b4056))) (node (node (lf 1433735) (lf 0x7c82e416e0a9) (lf 23891640356) (lf 3490135)) (node (lf 0x23403a00f0070036012) (lf 0x14001e00e0060020) (lf 1957999) (lf 11274616837)) (node (lf 11342749859) (lf 7315497035) (lf 0x8003e41d00b8) (lf 15704342545)) (node (lf 15906218155) (lf 0xde06c035c18c096) (lf 3195157) (lf 0x7e03980f8066)))) (node (node (node (lf 1089541) (lf 16040452267) (lf 745501) (lf 3408169)) (node (lf 10134659219) (lf 0x5f02f01760aa) (lf 16712081641) (lf 3391851)) (node (lf 12684861589) (lf 47834057990211) (lf 0x7883bc1ce0cf) (lf 17046683653)) (node (lf 26940786663461) (lf 7449731143) (lf 0x7f83bc1be0bf) (lf 0x7f02600fc018))) (node (node (lf 1368199) (lf 0x7882c415a0a9) (lf 52232909938719) (lf 3309885)) (node (lf 47830836371475) (lf 0x7e82f417609d) (lf 15772246187) (lf 3408249)) (node (lf 12819095703) (lf 14564335813) (lf 0x17003881b80d8050) (lf 14630469639)) (node (lf 0x1d00b805802a4148088) (lf 14027448525) (lf 3219847) (lf 16107618416))) (node (node (lf 1679517) (lf 0x5c02dc14c096) (lf 0xfe06f835819c09e) (lf 3227975)) (node (lf 0x230038010006402c014) (lf 0x7f82fc16e0af) (lf 0x7e83c41da0eb) (lf 3408255)) (node (lf 3422871587) (lf 0x6d833c19a0cb) (lf 679987) (lf 11274616849)) (node (lf 1417261) (lf 1761367) (lf 3195149) (lf 0x7c03580f0056))) (node (node (lf 1695919) (lf 16711622809) (lf 0xb301b80ce046) (lf 3318163)) (node (lf 0x5d827c136093) (lf 5570601027) (lf 62129856929839) (lf 12482723845)) (node (lf 1368103) (lf 893005) (lf 8389500989) (lf 16643981329)) (node (lf 12684992677) (lf 14564384921) (lf 3375385) (lf 0x7e03a80f806a)))) (node (node (node (lf 565253) (lf 0x1dc0be05802bc1540a6) (lf 1826911) (lf 3195179)) (node (lf 1220629) (lf 1548349) (lf 0xf807803a41cc0a8) (lf 3342701)) (node (lf 6375612447) (lf 0x28c066027011c084006) (lf 0x7f83bc1d60e7) (lf 1105937)) (node (lf 0x25003801800a404c024) (lf 16040730831) (lf 0x7f83b81bc0be) (lf 0x6d02a00b4028))) (node (node (lf 11342651529) (lf 3959840787) (lf 69825364418591) (lf 3440961)) (node (lf 0x5b827c132097) (lf 1564735) (lf 68727060930667) (lf 3506553)) (node (lf 2214846489) (lf 0xd80680318188088) (lf 0x17003881b00a0030) (lf 15704342535)) (node (lf 58827831861283) (lf 50033618214979) (lf 3350935) (lf 0x6b02e80ac03a))) (node (node (lf 385041) (lf 3825541145) (lf 0xb001780a0020) (lf 3293515)) (node (lf 0x1700a004c8258128088) (lf 0xfe05f82d815c09e) (lf 0x7e83b41d60ad) (lf 3539327)) (node (lf 11476983971) (lf 0x75836c19e0cb) (lf 25233924152) (lf 12482723857)) (node (lf 7315267629) (lf 0x15602f015c0a4016) (lf 3326221) (lf 0x7503680d405a))) (node (node (lf 270353) (lf 34638710399019) (lf 16040927463) (lf 3490145)) (node (lf 0xba04f0270136092) (lf 13356277955) (lf 69826572574799) (lf 14630469637)) (node (lf 0x24c02e014009c044006) (lf 14027432133) (lf 17181941948) (lf 17046683665)) (node (lf 1433647) (lf 16711884953) (lf 3490073) (lf 0x7f03c00fc070))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x43c07f806700b5 0x912403c0230132 0x9843cc480984ba 0x203618a847a9017) (w 0x157c35786d50d69 0x170c366480f8ab2 0x204e2f180649023 0x1942da86c50bc5)) (q (w 0xc9c1f44815800e 0x2066223840a902f 0x137402d481b86be 0x1ad42ae481d89be) (w 0x1b0c2ea481f8b96 0x2086003804f0b62 0x11e2411c5b1000d 0x16dc2eb482589e2))) (q (q (w 0x175e2f185b7809e 0x1a222f1c2b71039 0x1af423686898b8a 0x20a618a83ac904f) (w 0x1a4a415c0fd0819 0x1b2c35b46938d56 0x168c2cc482d8d0a 0xdf42bd482f8a36)) (q (w 0xdf40f7805a9063 0x20d623280149067 0x1a5241bc21d00f1 0x20e636386958daa) (w 0x12aa41dc4c30951 0xea441b483d897a 0x196c361864a906f 0x80610081c0907f)))) (q (q (q (w 0xf3a420c3f507d5 0x1b5434648438152 0x211e1358256908b 0xfb2424c5150aa9) (w 0xc6c1ee484b87e6 0x195a219c3c10866 0x1aec36c46578d66 0x11da427c66b109b)) (q (w 0x214618d83dd0732 0x212a429c68508e1 0x14542444855864e 0x1ad42b24857891a) (w 0x184a42dc5cb10b3 0x1aac35e46138d66 0x217e22183f090bb 0x1b4a430c8450d69))) (q (q (w 0x219635a88638daa 0x219e27c85650b12 0x214a434c2750ae5 0x99c12b48538b82) (w 0x21b6432856090d7 0x186a437c6b70ac1 0x10942c5485d90ba 0x21ce20f858a90e3)) (q (w 0x1b22429c8530c2d 0x14542cd48758d96 0x21e60d186ee90ef 0x186a43dc3110799) (w 0x9ac12a487d8b8a 0x2206159829890ff 0x21962b088650b15 0x1812441c4c908dd))))) (q (q (q (q (w 0x127443446058d8a 0x170c35c855e90d3 0x1aec31f48858c7e 0x1b0c30148878d72) (w 0x22262e186b88c07 0x1622445c50308f9 0x1a042ff484d909a 0x158406e86bf111b)) (q (w 0x2246271805a911f 0x161a449c6cb0d09 0x1afc2b0489590da 0x21e244bc5ff0b8e) (w 0x21e600e8019093a 0x10bc22f838d0b0d 0x226e13585709133 0x1e244ec5c30cf5))) (q (q (w 0x218c33c489f8432 0x22860c4886a8cf3 0x223e00d8019111d 0x162440fc81f0da5) (w 0x514131888e9147 0x22962928598911f 0x224c30b48a78896 0x8b442981a69153)) (q (w 0x9bc24b86ef0e16 0x7400c85710ada 0x10ac2c54853803e 0x22b616882989157) (w 0x9ac0bb88790add 0x13e423c48af908e 0x22ce24e856e9163 0x224245ac4f908ed)))) (q (q (q (w 0x74238489189c2 0x170434288b7803e 0x1a0a45cc55d0d6e 0x1aec30c48bb90c6) (w 0x22f628685868c33 0x372454c8a9116d 0x21cc1f548bf828a 0x3742fb85cb0da6)) (q (w 0x230600d8019028a 0x2302461c26b0ae5 0x1bba460c6fb0162 0x18fc176822d10d2) (w 0x51406e85fb0b86 0x230438b85a50e16 0x1bec1fc801b0032 0x2c443f86f29183))) (q (q (w 0x1bca460c8c1057e 0x1bec1fa88c110a6 0xe9c09d807890a7 0x211c0c283ed07d6) (w 0x97c37986ef10fe 0x23061fc86e50dc2 0x214a462c25d0ae1 0x1bee37d80b11182)) (q (w 0xb4438982a50ded 0xba445587170b42 0x172c369887f057e 0x17ec2e1863f0bee) (w 0x51400c801b01ba 0x186c45746d38de6 0x6406e85fd0b8a 0x2c436981450036)))))) (q (q (q (q (q (w 0x1bba2e2c6fb0de6 0x17141fd886904be 0xbb429a845e8b8b 0x1942df85ea8a6b) (w 0x1714447870e8b7f 0x17ae05683ce8b8b 0x1a0a2fec8a910f1 0x5dc2fe461b908a)) (q (w 0x15ca2fec6f3108e 0x1714375827707fe 0x17f605885fd0da7 0x19aa334c6d50cd1) (w 0x213c1ee466b8d76 0x17f62fe870e8df7 0x68611688a90341 0x1bba422c56710d1))) (q (q (w 0x125c38588450342 0x64379884702ee 0x1c3c36980b1003a 0x1b1e43186c68343) (w 0x171437584011189 0x68638785fd0342 0x15722fec2770ae1 0x22242ae46d38d7a)) (q (w 0x214e40f858a908b 0x1adc2ae48798856 0x682454c5c1111f 0x60c12b41a19172) (w 0x22e6416855c915f 0x163232dc6c30cb5 0x22a4364458d858a 0x208e2d988229183)))) (q (q (q (w 0x11b2462c40b0ed1 0x6243ae48c79172 0x6cc3ac48c9836a 0x107c21288c49197) (w 0x23362ea804e918b 0x22c04485a31091 0x233e0a280d69093 0x64e0c980130655)) (q (w 0x1d72468c2b30afd 0x126c0db48d384ce 0x23564698089010a 0x12bc255836f06a1) (w 0x23560b288d486df 0x6dc1a0826f0325 0x1c841fc849d0366 0x224042806b00d2))) (q (q (w 0x64e18584750116 0x11e40bb88d30361 0x157435a85cb0d1a 0x21423681930ef2) (w 0x13c434281650112 0x1dc446a8775097a 0x7840ed82ee8327 0x175e2eb80648367)) (q (w 0x16d2469c14505dd 0xafc12d45b58d8a 0x62413381b091ab 0x59404480850eba) (w 0x11b20c9c1930eda 0x16842bd48d7897a 0x236e14f824491b3 0x15e246ec26b0eb9))))) (q (q (q (q (w 0x27c12448df8986 0xbbc0ce80dc91c3 0x170c2e3863f0bfe 0x5142b286b90d7e) (w 0x238414f88e384ca 0x239618583d291c3 0x1602473c3f30ec9 0x9a43ae48e98976)) (q (w 0x23b6056824891d7 0x1d541fd88e10ef1 0x5940c9875911da 0x233a470c165048a) (w 0xdd402748ed84ba 0x23be26182ab08da 0x23bc478c10d0559 0x18ac2d985d50c66))) (q (q (w 0x1b9403d827d0482 0x168c274462b8ee2 0x10ac3c0859d0b02 0x23ce0298051083e) (w 0xefc140834f080d 0x19d400382ad083a 0x16cc2dd85b10c6a 0xdcc02785d50bb6)) (q (w 0x15d4479845f021a 0x1dc438e86e500f6 0xf0c4114281857e 0x23bc2ac85d5077f) (w 0xbb431582810efa 0x1ec0ce80cf11c6 0x1a14339871d0dca 0x18fc0b381690d62)))) (q (q (q (w 0x2cc35c85c30cf6 0x171c2ff809f11da 0x1de412e85630d7e 0x2384473877107f6) (w 0x27c45f81930eb2 0x158c35f85c70bfe 0xfec3bc88e104ba 0x1d52067c1650496)) (q (w 0x1db2067c0cf07fa 0x166c277851508f2 0x65c3c087750b46 0xbbc15f82c5045a) (w 0xacc3b0814505d2 0x172c34688df0efa 0x1ae42e1863f0d6a 0x1d5414f825d0ac6))) (q (q (w 0x1de447080cf11d6 0x1b240c9875907f6 0x13bc23c40cf8ee2 0xa0613285648327) (w 0x33a20ec50308f1 0x9ac12245b19152 0x16ee40886868b67 0x124c3ba88250ed9)) (q (w 0x6c40db81770932 0x14e20dbc089010a 0x16ec46f4499832e 0x16c446e87788b8f) (w 0x17fe0b282488bab 0xb92315c25f01b9 0x51412f80dd033a 0x1d7414f8255057e))))))) (q (q (q (q (q (q (w 0x97c46780b1048a 0x1d642ff809f02ca 0xb94200875485cb 0x1de42ea8165036e) (w 0x17e431e868f0b62 0x33e3b880cf0b82 0x1e040dbc42b0b0d 0x16c627981b685cb)) (q (w 0x19122eac50308ed 0x1b7c17485c98b92 0x3c008846a8bf3 0x191613185628bff) (w 0x11bc34285c10d6e 0x17061fd8779019e 0xba233ac5a30af5 0x20461628685828a))) (q (q (w 0x19d43c048a984c6 0x1ae42e1863f1152 0x1dd415987610c8a 0x12ec26184bd0efa) (w 0xa7c1fd87790b82 0x168c2be45c18ee2 0x22a616288708ec3 0x12ec26185810ef9)) (q (w 0x11ba2e0c5c10ee2 0x97446448e19172 0x117a464c089010a 0x9d42b7413f827e) (w 0x23841fd877891c7 0x1d522e0c0cf0b82 0x17062e088e7815a 0x14e2475c4f30b0d)))) (q (q (q (w 0x135c2a948ed845a 0x23be04580890a22 0x692479c6690d69 0x227435c48f5845a) (w 0x1ba423188348d73 0x1abc2ac48358e42 0x1aec34845cb8b96 0x157244ec6d90d5f)) (q (w 0x12ec23646b98d72 0x170c36c858691ef 0x207c2c345c38d22 0x23ee056827891f3) (w 0x23f63aa80ad01c9 0x1d5406083f701c5 0x21412e82630eba 0x2a412548ff810e))) (q (q (w 0x23fe47f855e9203 0x11b2481c6d50d45 0x20e425549058992 0x19fe340867e920f) (w 0x232613288c90eb1 0x16222f2c5e500c9 0x1aac3544909858a 0x242e15f82528d53)) (q (w 0xd12486c4ef0b11 0x1902487c759093a 0x216c34649118d52 0xd1c187832a90b7) (w 0x214390806b068a 0x1a4c33649138116 0x168c28a8598922b 0x246615f8588922f))))) (q (q (q (q (w 0x246e41a88b50ed9 0x1db448ec4610ee1 0xa7248fc4f909e6 0xfcc40b4921896e) (w 0x12de25b8410902f 0x161a2fdc6bb0bf5 0x248e33786810dba 0x14fa343c6bb0d0d)) (q (w 0x16842cc46bb845a 0x249e0b2846e924b 0x17d2494c2d104b5 0x19405c85e70d42) (w 0x179e2d785988173 0x9e011802707a5 0x8e01181171121 0x186e23b861b08d9))) (q (q (w 0xd92495c3fb0fc5 0x1b0c2f0492d8602 0x24be09b83f08bc3 0x1672498c74900f1) (w 0xf3a499c2d9089a 0x14742aa493587ea 0xb4c2cd4937846a 0xdc44f49398a3a)) (q (w 0x24ee099840c913f 0x156249ec2bb0afd 0xa943e245598d62 0x24fe2d2856c8d63) (w 0xfaa4a0c13b05b9 0x4be0898147025e 0x4bc071833507d9 0xf72071c2710182)))) (q (q (q (w 0x4be214845f0716 0x210219ac84d0d21 0x20c402d46918276 0x103420581fb0222) (w 0x13a24a1c57f109b 0x94a4a2c05700aa 0x1b0c32a49478312 0x139402c84e68cab)) (q (w 0x15e443a86a489cb 0x240c34644e78a72 0x240e26484e68d1b 0x23e24a4c1d1052d) (w 0x140c2c3494b884a 0x167a4a7c425129b 0x1b242bc451f8a3e 0x57c14b46c98d96))) (q (q (w 0x1936362864c92a3 0x1a327c6b30c9d 0x12fc2bc45b58b6a 0x10d41e083dc92a7) (w 0x13c33b85dc92ab 0x255e218858a8bbb 0x7524acc3af08bd 0x1784032495b83de)) (q (w 0x25760e582968bc3 0x257e26c84db00b5 0x1ada4b0c1350531 0x1b2c34b46c98d92) (w 0x12ce259840e8d2f 0x158201fc03f01c9 0x1aac34d40e58d92 0x1b261af83ac8d37)))))) (q (q (q (q (q (w 0x24b24b1c35f0815 0x940ba492d86f6 0x5d601b8190804b 0x3320a3c087028d) (w 0xd406540cd806a 0x32601a80c88197 0x8020c8c039106d 0x21c0a541d983b2)) (q (w 0x10601980408297 0x8ea0a4c0870291 0x22411c42018112 0x8ee04583bc8473) (w 0x23ba195c0390655 0x6401e43bd8b46 0xed604183b4807b 0xc3201dc0190075))) (q (q (w 0xc418f430d803e 0xc76018831c863f 0x2ea0bfc02f02fd 0x740b540bb805a) (w 0x28600d80a082d7 0x1a117c081045d 0x16f400345b98b72 0x16f62ed804e800f)) (q (w 0x13a2ecc5d9009d 0x17a4032404f8bbe 0x176e303812880cb 0x79a094c6090251) (w 0x18bc12041e78c4a 0x90631682408bbf 0x79a17ec64905f9 0x1a0433741e78d56)))) (q (q (q (w 0x4a634081288bd3 0x180217ec68105f9 0x1b542ed46018c8e 0x181e36586308bb7) (w 0x1562304c6cb0ce5 0x1b0c30845598d96 0x1876361861c8c23 0x182a2f7c6c50bdd)) (q (w 0x1b1430f460b8d8a 0x1896362865c8c3f 0x173a120c6c50481 0x1acc30645cf8d66) (w 0x16e635985b88c1b 0x1962316c6a10ca1 0x1a842de462f8d42 0x174633b85d08b7b))) (q (q (w 0x192318c6770cbd 0x18e42e940658cee 0x1e31c80068ba7 0x52027c639009d) (w 0x1c400a4035806a 0x18e6370801480e3 0x52014c0290029 0xdc00a40338066)) (q (w 0xe601c8014806f 0x52036c06d0029 0x1c7c00a406f80de 0x192639080148c8f) (w 0x52328c7390029 0x1ca400a46598e62 0x197e39e80148cbb 0x52337c7250029))))) (q (q (q (q (w 0x1d4400a46738e82 0x1a063a480148cef 0x52350c74d0029 0x1cd400a46ab8e5a) (w 0x563a280148d67 0x1e2004c00900f1 0x3403c400b8016 0xf6015803c801b)) (q (w 0xf201dc02b0075 0x1f401d403d80fa 0x10601080408077 0xa200bc0170c71) (w 0x8401940298dc6 0xce37386468043 0x194203cc6e90c91 0x1be432c46398e02))) (q (q (w 0x1926378865c8c8f 0x19ba328c7050cbd 0x1c2433946598dda 0x197e38c86768cbb) (w 0x1a82337c7110d01 0x1bd435546738e2a 0x1a0637e86b28cef 0x11ba00ac70d0029)) (q (w 0x97c17746a182d2 0x12442b946ab828a 0x92361c3fb0d67 0x7de124824703ee) (w 0x2bc49680ff081d 0x912362c3cf079a 0xc3c19f46cb82ba 0x1b5609c80ca867f)))) (q (q (q (w 0x1b86038806d08ad 0x113e2298075089d 0xeac295807308ad 0x132426187f288a7) (w 0x1b9e15288de8dc7 0x3fa374c4c308d9 0x13c425446ed826a 0x1fe43ff87f10de3)) (q (w 0x1be626187f88deb 0xb142c546fd88da 0x1f7a382c7ad0e03 0xe9c1954709882a) (w 0x33609c80cc8e1b 0x1c4601c803507d9 0x1e1238ac4c30f69 0x154238cc79904ca))) (q (q (w 0x175a38fc3370676 0xd12390c3b30762 0x1f8a392c39d074e 0x71c25c4729882a) (w 0x1f6c21087e6838f 0x109421587ce8e5b 0xf041ef472d8e5a 0x181630288128e63)) (q (w 0x79a39ac4c70d41 0x181407741e7898e 0x24005863881df 0x117a302c769001a) (w 0x15b231cc08300fe 0x1cf61fd87398922 0x20823a0c22d0ffd 0x6ec0f340ed81da)))))))) (q (q (q (q (q (q (q (w 0x79e0b482a1044e 0x2332113c5c90dbd 0x8b429e47458cb6 0x1d3611686aa8e93) (w 0x9523a8c6550c95 0x8b417347698182 0x23be2f0864a906f 0x25960bd81791029)) (q (w 0x259e1fb80c107d5 0x175a4b4c4f111d9 0x162a4b5c76b0e76 0x13c34f496d8596) (w 0x98443244d589aa 0x16e24b7c2c50d3f 0xfec1e743c98792 0x103c04c86ec92e3))) (q (q (w 0x25c408b805b1062 0x15ec0fd80271286 0xe8c49649438afe 0x15fc426857a92e7) (w 0x25d626284aa909b 0xece26583b30a6d 0x25de0068009006d 0x67a39cc3f90e71)) (q (w 0x69a106c207041a 0xa320d3c07d0102 0x171406c497982aa 0x1fb200dc01b0032) (w 0x2c33740d98a06 0x25ee00586488b8b 0x25f609384291025 0x246090809101e1)))) (q (q (q (w 0x1984027871b000d 0xa94342400786a6 0xa9c26985788243 0x29e0538118854f) (w 0x1a8238dc2c50241 0x62c129497f89a6 0xdce1b9845e9303 0x1aca4c1c10b08bd)) (q (w 0x20c39046b38802 0x8a426785388e43 0x133e1e183dc8453 0xf324c2c37b081d) (w 0x173c2ec498787e6 0x262e0a282ec9313 0x1264237498d84be 0xb9a24cc8b10992))) (q (q (w 0x97c38d41998332 0x26462798588931f 0x264e04180810a79 0xf324cac6a90a6d) (w 0x10e445e49978616 0x2c00680348873 0x266e18989869333 0x26761ca81271025)) (q (w 0x167a4cfc1310191 0x14e24d0c44b0a4a 0x82c10288b10d1a 0x2672346c4f90992) (w 0xfd41f449a38b6e 0x1774307816a934b 0x53c1ba810d134f 0x12642bc899303c2))))) (q (q (q (q (w 0x11bc23688b71162 0x1a1c35788750d52 0x132436c86d70db6 0x116429b449989f2) (w 0x13e424c85870992 0x268e01889a29353 0x1d6c4d5c26b04a5 0x7844d1855d0eee)) (q (w 0x15e40bb8375021a 0x11bc23688b71162 0x1a1c357888910ea 0x13244d486a70d4a) (w 0x162434682bf0b0e 0x14e2346c4f90932 0x21d4353857905c2 0x1a3423b868f0d5e))) (q (q (w 0x132427c84990b12 0x16240bb890a8933 0x242e16c80ca8d1b 0xa5a4d1c36d0619) (w 0x265c23649a985a2 0x8240aa81c0935b 0xa640f6829c8413 0xbfe17f832a935f)) (q (w 0x26c615c82bb00b5 0x205618c831b1029 0x24561f0891508f5 0x9dc4d9c0ad048d) (w 0x26de1d1840e936b 0x19124dcc4c90029 0x514174863f1112 0x230646085789377)))) (q (q (q (w 0x161a4dec2a50af1 0xba24dfc4ff085e 0x42417349c18216 0xb2c4ab410985da) (w 0x6c612e81b08597 0xd424abc5cb0d69 0xe4e1c989c385ea 0xf822dec5bd0c69)) (q (w 0x17821f0c56111e6 0x13cc41e46358a12 0x2716446864291e7 0x271e2b0888705d1) (w 0x27260e782d30539 0xa724e5c39508ed 0x14442d749cd839e 0x61e0c38488939f))) (q (q (w 0x92a4e8c2d3052d 0xa7c34249d38566 0x82c10182e693ab 0x18f643a863c93af) (w 0x167a4ecc21902e9 0x150c2ce49db85a2 0x47c2c549dd8b3e 0x111c2cf411d823a)) (q (w 0x10841ef411f8a42 0x168c2ce49df8782 0x278e15f825493c3 0x278a4f2c4350b15) (w 0x10d41ef49e38162 0xebc110855093cf 0x27ae281858893d3 0x524f3c3c113cd)))))) (q (q (q (q (q (w 0x10f445e49ed8932 0x27c6063825a93df 0x27ce1e0842107b9 0x32a4fac43511d5) (w 0xaa42bc49f78262 0x59c41049f989a6 0x11e24fdc1691043 0x16da106c17b041a)) (q (w 0x2594409819f03be 0x11bc350882092cb 0x1a8410689648d43 0x211c33b420d93f6) (w 0x20860138035006e 0x91c12582750049 0x91c055865892cb 0x1962055c25d04c6))) (q (q (w 0x27fe11689fd931a 0x95c32482bf04d2 0xdc01a886b04b6 0x135c00a8677004e) (w 0x2ac2b286c10b92 0x19bc03c881d0576 0x74a055c0271042 0x44407f482183d6)) (q (w 0x26ee13189ba9403 0x280e01383f50e21 0x161a4abc9570ab9 0x2bc1e74a05886a) (w 0x26564ca86bc940f 0x20722f1c0270bc5 0x9c02d481d804e 0x20ce013883280b7)))) (q (q (q (w 0x257a448c0271121 0x9c01c495f804e 0x1c4601387108073 0x1c201bc027006d) (w 0x9c01a4071804e 0x1b6013806c806b 0x1ba370c0270dc1 0x9c4bb406f804e)) (q (w 0x2136013884c92ef 0x26c24ccc0271331 0xa7c1774027804e 0x14ce25d85330b02) (w 0x133a4d8c30b130d 0x8ac2eb44cf85e6 0x3400486589413 0x1032505c7550016))) (q (q (w 0x2bc08049b7936e 0x20b446b4a0d8152 0x1d4c2ee4a0f8abe 0x742394a118dd6) (w 0x116c4e34a13803e 0x240068676942b 0x207250bc75d0016 0xadc448493d927a)) (q (w 0x3ba50cc57f0af6 0x3be2038123020e 0xf32083c3c70791 0x3e4206412387ea) (w 0xabc158805a878f 0x9521e4c2450563 0x12a250dc25713b2 0xacc14b4a1d897a))))) (q (q (q (q (w 0xd1417f8346943f 0x2cc0a988149443 0x15641ee820f016a 0xf044f289e71296) (w 0x1adc38e807b0dca 0x157435a866910c6 0x103415988069447 0x201e02880530b02)) (q (w 0x474512c3b508bd 0x13c2db86671026 0x13444f7850f144f 0x1df40db84990836) (w 0x78c5118605100e 0x1ac23684710976 0x1ec03480670dca 0x218c35b88930e3a))) (q (q (w 0x157435f867f0d6a 0x1ac22b83cf132e 0x201e2c183d700ce 0x10ac40385eb0ea9) (w 0x97446488fc900f 0x204a043c087010a 0x15442da877509fe 0x11b423884bb02ce)) (q (w 0x1d7412d81890eb2 0x13bc15f820f024a 0xf0c05885870b16 0x19a41ee83e3078a) (w 0x1adc35a889310c6 0xc5418580870ac2 0x1ec3728345068e 0x1c740458089010a)))) (q (q (q (w 0x1ee403842b0eda 0x10ac3b688eb1239 0x218c3b6848d0eea 0x201c03d855d0d6a) (w 0x13fe46e857080f7 0x1e22dac0fd081d 0xd9420684690136 0x109446283070c0a)) (q (w 0x10ac3b283e907d6 0x19c0358053083e 0x247c2c346e580d2 0x1d760b288da8e3b) (w 0x11a4275852d0aa1 0x14403580a900f2 0xf3c045808900d2 0x125c27f85a50b4e))) (q (q (w 0x14602983cd0606 0x144029c0a91069 0xc544874051879e 0x1abc354891b11da) (w 0x1b9447586d90db6 0x13c425e808b010a 0x1d62372c0510eea 0x224c35288ed10d2)) (q (w 0x1e042d0877d0dd2 0x17fc25e84f10dca 0xf3418584ff0ee2 0x14602887750eda) (w 0x13fe23480a900f1 0xf3418183cf00a2 0x102a028c3cf00a6 0x119c03c4053896a))))))) (q (q (q (q (q (q (w 0xf4c2e080a908d2 0x1461fd8050896b 0x11b426184ff0ee1 0x1b9605483d28b83) (w 0xed2403c4150c09 0x12d41e648c58cca 0x33c26188e0896b 0x232602887790ee2)) (q (w 0x1544277851105c9 0x12ec26487650eea 0xc2c236833b07e6 0x22c04480a907a6) (w 0x224c233846900f2 0x157435a88630d6e 0xb9602887791192 0xf3a464c4c308dd))) (q (q (w 0xc0c18585c105ca 0x1de445c82e5079a 0x3f414d42e580a2 0x237609e82e88b83) (w 0x11e411681771195 0x98c0a2853305de 0x22404283bd0eea 0x1a4c1fe87550676)) (q (w 0x59436085c90d7a 0x12ec2c0829f08e2 0x157435b889308da 0x11843b684b50616) (w 0xb943be80510ef2 0x18140298550877b 0x10ac38e8a230eea 0x12ec1de878108ae)))) (q (q (q (w 0x224c431846d08e2 0x1db42ae86b70d6a 0x1a4033806b08c2 0xcec185808b0112) (w 0xfcc3b283fd0eaa 0x14e0288779096a 0x1a62ae882d08e1 0x1443bc8053019e)) (q (w 0x1dd2029c4b50616 0x244c4248087141e 0x12d418582e50efa 0x14c03d878107ae) (w 0x235a043c0510ef2 0x123435b87751126 0x1de425a830b0aba 0x283a067c08700a2))) (q (q (w 0x2143ba849f0362 0x6c602887790112 0x6c433a84bb118d 0x33c235815d02c2) (w 0x1df403d8781010e 0xc2c028877905ca 0x1dc402984b50606 0x115415986c480f7)) (q (w 0x11b425d85810cea 0xb943be806700d6 0x19e02984b50616 0x1af42af826511cd) (w 0x126c3ac80670d12 0x1e40ae81610362 0x212c1f48097106a 0xc2c0288779065e))))) (q (q (q (q (w 0x14c1e784b50606 0x19e03d87650ee2 0x1e0427785a30aa9 0x22c04485d508ee) (w 0x23fa035c2e50efa 0xc5403586930d7a 0x2141a283270eda 0x1443bc80530116)) (q (w 0x13c425e861a80a3 0xc9c3b680510eea 0x1d940338345062a 0xc2c045808500f6) (w 0x13fc3b88053096a 0x12d41818053079e 0x14e0ef82e680a3 0x2382033c3070655))) (q (q (w 0xb2431a406b897a 0x162c2c388cd058e 0x1ee15988e880f3 0x102a042c22d05dd) (w 0x13cc484408786c2 0xb1c28785888113 0x33e42382de8117 0xf7a0d8c2251411)) (q (w 0xfec43442e5824a 0xef626b857a8657 0x157a25ac4cd1199 0x59412244ff84c2) (w 0x237c3ae846e8a67 0x10942c345558986 0x186e164858a8c0b 0x9a412a46c58862)))) (q (q (q (w 0x1d560ee822e8e3b 0x77e0ef81e505dd 0x23823acc2c91155 0x82c23c476582ca) (w 0x11ba105c50f0b12 0x9d4459414f829e 0x1dc624b893e8edb 0xba41778205045d)) (q (w 0xff4056803e8eeb 0x60c129403f84e6 0x1df6056824a8ef3 0xf3a3c0c0ad07a5) (w 0x16f4156483587fa 0x212615985808b7b 0x1aea425c15b0049 0x9cc12448b38d52))) (q (q (w 0x10bc45e4273815a 0x30413482569197 0x23ae168825291cf 0x227a47ec00b12ed) (w 0x26c4fb489f80a2 0x24006865091ff 0x267a487c0510016 0x56c41049138136)) (q (w 0xbd617a89a282b7 0x25aa410c0311339 0xc440a491b8e06 0x247600e89fa902b) (w 0x247e028810f00b5 0xfaa47ec05111f9 0x86c47e493f818e 0x25de09b819092d7)))))) (q (q (q (q (q (w 0x2c00680090ce5 0x874294499780a2 0x267e291859a933b 0x268e22585210b31) (w 0x94a4cfc2d7133d 0xde411d49ef830a 0x27de20583798736 0x266602880091331)) (q (w 0x1442ce89770b31 0x27ee04d80fe92ef 0x28264de86c70e01 0x288e466861d0381) (w 0x26f2514c3491075 0x28ae48486c78d8e 0x1662516c1410e41 0xc8c1f44a2f8a36))) (q (q (w 0x28ce07a829a9463 0x27ea51ac13b1275 0x149c2cf49fb8262 0x28e600880ca946f) (w 0x15ea51dc0c504b5 0x191a49ec051127a 0x1440058009001a 0x2400680aa947b)) (q (w 0x227423c4a3f80a2 0x4ec4b0458f8b1e 0xfac04b80c892c3 0x144006897a8193) (w 0x1c6c31e89bc92f7 0x7ec0fc824c8e37 0xac602882b0849b 0x332520c86d13c9)))) (q (q (q (w 0xe0c1e94a4387ce 0x166c4b5825a948b 0x111c2248930948f 0x342e2493180a2) (w 0x7e412545c580a2 0x1194231866e9493 0x2c01c84889497 0x14447e8009001a)) (q (w 0xc961928488949b 0x178a527c48d0a2e 0x14440e45e380a2 0x16e028805a903b) (w 0x1020c8c0510321 0x144419404180a2 0x224602888909067 0x257a011c0510045))) (q (q (w 0x144071495f80a2 0x36028800c81c7 0x2a004c0510011 0x1444a1400b80a2) (w 0x2136028884c9287 0x2862013c051004d 0x1441e44a1980a2 0x296052883480a3)) (q (w 0x1e32029c1e500a5 0x92a01fc7a1007e 0x151442441e5941a 0x23ec12543c99432) (w 0xd2c2eb4835848a 0xadc15a805a94a3 0xa6c099810094a7 0x295e293859a94ab))))) (q (q (q (q (w 0x15ec52cc4e1004d 0x5bc1224a5b8afe 0x297e116898c94bb 0x1072530c4bd0fa5) (w 0x1dc22e1c5030b86 0x98c3c7477187f6 0x2996131878494c7 0x12741fd826f0ae5)) (q (w 0x257615a895c84df 0x16a2fec4010bf9 0x103420580f506b6 0x45c1c1805a94cf) (w 0x7f2091c9350246 0x95a49ac54b0a8a 0x146c4cc4a698312 0x18d2535c9390b36))) (q (q (w 0x8d42a846358a16 0xb5c12945138a26 0x29be24a848894db 0x29c623284630069) (w 0x167a539c26713dd 0x25ae4cc82d712d6 0x1672442c88514bd 0xa8c3904a758b5e)) (q (w 0x24005868094ef 0x8b42734a79801a 0x29f6133894694f7 0x1134063848707e1) (w 0x24006865e890f 0x2a060628a7094ff 0xb644f84a8390aa 0x96c51d8a7093e3)))) (q (q (q (w 0xc9629283249477 0x28c2538c6290ee9 0xdc12d4a3187e6 0x2a1e16b8a46950b) (w 0x23f251dc18f1475 0x168c52d4a898896 0x2a262268a889517 0x20da537c32714dd)) (q (w 0x3a4076483784c2 0x3b651682ec81d3 0x1032516c3f70bd5 0x24b42074a8d81f6) (w 0x13244704a8f936e 0x29fe0058a7e9523 0x5ec549c50708f1 0x216e42d8478952b))) (q (q (w 0x2a5e09b81310539 0x16a519c2b11465 0x6b40fe4a99856e 0xa5407a805100b6) (w 0x6b60b789b70626 0x111c20583a50b31 0x2a7621587d69537 0xa4423281ad093d)) (q (w 0x89c52f41ad936e 0x1dc10081fc953f 0x1ffc21587d48403 0x2a8e21587d09543) (w 0x2a96402842b0fb1 0xc4c02d815d0401 0xa4407a8295093a 0x1420d6c1ad136e))))))))) (q (q (q (q (q (q (q (q (w 0x16c1e788fb02e2 0xd5c19d849b05a2 0x8064db80f51032 0x1bf206cc0d90fe9) (w 0x200c402855d105a 0x1bf64c5878e852b 0x1bf44f58aa30b15 0x1ad436088630b92)) (q (w 0x27ac45d86e88dfb 0x22ee3fa87ed1002 0x14412e86fd0ac9 0x7c414a88bb015a) (w 0xf3c2d485530442 0xc2c5188581057e 0xe6c19d848d00b6 0x102c1ab835f074a))) (q (q (w 0x26dc148820101ea 0x1ba440041f1835a 0x11a41cdc55d0fea 0x1a1c44485810616) (w 0x107c15f858b0db2 0xc2c0d68201052a 0xa442c081f108d2 0x6b60d68497136e)) (q (w 0x7c619d832f07d1 0x11b2100c8d70fed 0x8043fe46fd8dc6 0x1bf644986fd0403) (w 0x43c45dc33b079d 0x3c4db898b81fe 0x3fa0d6c1ad00ea 0x12643e34aa7821e)))) (q (q (q (w 0x1d403b82dc9553 0xb6416b800a9557 0x13c41528902955b 0x13fc3d54aaf845a) (w 0x2ace532855e9563 0x1b8c3fb84bd0ff9 0xb4c16a800a956b 0x3c4c58a8e956f)) (q (w 0x263a4c5c46900e6 0x2abc3cc498f844e 0x2a557c7ad0f6a 0x262e0d68a351316) (w 0x1b2a55cc33b0bd5 0x5c40fe4abb8ad2 0x84410a831300b6 0x2c547829101ea))) (q (q (w 0x11a44c581ad146a 0x15c02c82bc835b 0x2af624c87fa9317 0x1ada55fc6e30af1) (w 0x1ba37ec55d0dfa 0x2645534ac18606 0x1fe446b87fe9587 0x2b1e0048014958b)) (q (w 0x22ea564c7110dc1 0x2a3c0998acb9586 0x1fdc28187ee959b 0x263e4c78700959f) (w 0x32a568c0a900dd 0xf3c42385eb0152 0x1a1c444839a95a7 0xa5614a858b0db2))))) (q (q (q (q (w 0xc06496830100e1 0x107c15f830b0529 0xc0c50186e0852b 0x25ea14ac2d1052a) (w 0x124c505801514be 0x157449889b50916 0x1a242e486bd08d6 0x1974261846d0d16)) (q (w 0xb4c40c800d132e 0xb7a1cdc40b057e 0xc2c14a839b1582 0x102c1488581146a) (w 0x6b454780fd0602 0x1dc16d4295959a 0x6e00d86ea8737 0x1f1a245c8611049))) (q (q (w 0x16d2375c7c309f2 0x102a444c0090746 0x1fb2501c82b0602 0x2af64018801157a) (w 0xc0c037833b1085 0x2b2c2064ac1835a 0x19242f589fc9597 0x542a9849b0442)) (q (w 0x224c2e4846d0992 0x242ae86b70d82 0x2b4c16d49fd801a 0xce419d89fd0cde) (w 0xc2c56585970b2a 0xe44cc885f057e 0x206c0068009113e 0x6b414a8a351582)))) (q (q (q (w 0xa5451a881b132e 0x214c2e24acd9582 0x28d456682dc95a7 0x165416e4acd9582) (w 0x2b04566857b1596 0x258c0044acd946a 0x125c248852a95ab 0x59449a80148a57)) (q (w 0x2b5e4d684710992 0x1c451a82d1142d 0x2b34415808700de 0x171256cc1ad052a) (w 0xafc277852b1146 0x14ae32f806f00e2 0x1af455c82810cb1 0x19244fe8ad70d12))) (q (q (w 0x5424b849b0b8a 0x14ac230890f0932 0xce44cb8ad90cbe 0x72c14885810676) (w 0x299c206806f00e2 0xafc18580871056 0x28d45668295035a 0x265c15f89fc8503)) (q (w 0x17ac2e489fe852b 0x1924264846d0d16 0x19bc24b849d002a 0x15ec15f8997052a) (w 0x111c18183390676 0x6b418585950b2e 0x2b341408ac11112 0x107c5694295946a)))))) (q (q (q (q (q (w 0x243a295c65f00e2 0x125c24880150932 0x1c432f86730a56 0x22240d682bf061e) (w 0x28d456682811582 0x261402d41ad852a 0x160415a82b70522 0x10420d6cacd035a)) (q (w 0xa0603a8133125a 0x2432e84c3118d 0x24c414ac00d0016 0x16ac44d42b5932e) (w 0x14ae234806c856f 0x2212344c2690491 0x8742cc488584c6 0x228e13382489113))) (q (q (w 0x26620dbc1b70f7d 0x110c1f44985826e 0x209e413855e93fb 0x1b2622385210d91) (w 0x110c4fe81910b31 0x27fe4f58aa28323 0x7f2140c13b0501 0x140c3f94a6782e6)) (q (w 0x13cc3f44ab98fd6 0x87a55ccab909f2 0x58428e859b0a96 0x152e23581630016) (w 0x102c56580751259 0x111c22482b49583 0x2b4e16287c4959b 0x1bb256bc2c50f95)))) (q (q (q (w 0x2b0a56cc40f0bfe 0x2a3c1e78adb826a 0x2b7e560833b15bb 0x2b863e98ad31155) (w 0x17ac05486d51509 0xcbc4fe8469079e 0x6b456f89dd0676 0x2a16561824a93fb)) (q (w 0x11a41e780a90ced 0x27f656f89fd0676 0x103456580990a55 0x102c56d840e95c7) (w 0x191c4b7866e95cb 0x2a4234865f0c92 0x2252323cae3083e 0x191c1e746498856))) (q (q (w 0x191e56f833b13fa 0x191a4fec0f90a55 0x25c38846478936 0xc4c013471187da) (w 0x166a574c58115cf 0xe944964aeb8b5e 0x2b7656e8ac095db 0x912577c4990f6d)) (q (w 0x2bb42054af182e6 0x118424f4af38b3e 0x1b257acadf0c8e 0x2b8c1e740f981f2) (w 0x2bde56f833b15c7 0x265c00589050029 0x2be645c89058012 0x24c257dc52315d5))))) (q (q (q (q (w 0x112457d8af995f2 0xcbc0d6830b0d92 0x2bdc3238adf0672 0x1c46234871095f7) (w 0x243c00589ed14fd 0xf3a4f6c009132e 0x2b7c19d832f0e22 0x7b4572824a95fb)) (q (w 0x12e4234815b03a6 0x114c22b807706be 0x125457b8afb15fa 0x56e3238adf15ea) (w 0x111423488430dc1 0xcec57b8afb02b6 0x2b9445d415b95be 0x74e5608447125a))) (q (q (w 0xd20f6c27903ed 0x2ba40ad4097812e 0x114e35a8ab282b7 0x1f52323c0270b01) (w 0x912560c79d010a 0x10ac3df4adf84ce 0x6da57ac2c515d3 0x2a7440141b79212)) (q (w 0x2bee16287c295ef 0x14e204dc09b0069 0x140c57d4afd897e 0x242257fc58b15a6) (w 0x21fc50b4b0189f2 0x2a404b806f00da 0x2b741e786c908d2 0xce619c832f0676)))) (q (q (q (w 0x924364c15d03ed 0xce40ad4b0384d6 0x1d4561415b835a 0x2b94547892d0673) (w 0x1c4423486e0960b 0x2a4197815b15c6 0xf3c582833b079e 0x1b44f6415b8676)) (q (w 0xf3a197c06f00e2 0x82c2eb46e195ca 0x1fd427f87a28e23 0x171e2e386e893db) (w 0x19bc33980710529 0x7240e581c501f6 0xac402d82970532 0x2bc054830b0626))) (q (q (w 0x56c42481ad079e 0x72c23542958676 0xac402d82970392 0x56c0d680af0626) (w 0xcec14a8491079e 0x1fcc04287a282b7 0x6b634b84aa810b 0xa563fe84f31009)) (q (w 0xcee25f890712a5 0x10341bd80f500b5 0x171c40049078816 0x87a571c7f512a7) (w 0x102449041818302 0xe741d585529243 0x7141588296960f 0x2bfe57f85869613))))))) (q (q (q (q (q (q (w 0x1ed2542ca011509 0x26aa585c5870a06 0x23b43d44b0d82ea 0x2c461ff85ea961f) (w 0xfba0adc30302b5 0x1ef21f7c039006a 0x3ec2084b13858a 0x17543fa4b15801a)) (q (w 0xd740064b178fda 0xd761ae80709633 0x16a2e2c0090b89 0x103420580f506b2) (w 0x28be2238a2e9637 0xf4a1aec35d1031 0xccc1f54819815e 0x2f401a433387e2))) (q (q (w 0x29ee1528a7a817b 0x2c7613082630f05 0x2c7e06283210071 0x102a346c68d08f1) (w 0xfa2514c6971452 0x161c18a841f07e6 0x140c34786d70baa 0x2c8e329830c9643)) (q (w 0x131c1044b25899e 0xc1a884a9095e 0x906312861f0482 0x9ec13e88df15ad) (w 0xf6417d831c964f 0x7044ba42fb872a 0x2c9c120c241009a 0x187c32b82fb0ab2)))) (q (q (q (w 0x21d401788210bca 0xf6609383950d2e 0x100c1ec8a290ef5 0x5e40bd8895083e) (w 0x175435b850310b6 0x218c4f586bd0d26 0x15621ecc55f0d6a 0x195c48482fb0482)) (q (w 0x140c41085e50c3e 0x1a5c0bc817b005e 0x5e64f58127072a 0x27c13480dd1421) (w 0x1d7c4e982450c6e 0x24240b2829f055a 0x2043ad81a705de 0x10c03f804700fa))) (q (q (w 0xf642ba8179008a 0x218c44685c90baa 0x1afc360887d0d26 0x225435b86bd0d6a) (w 0x140c201855f10b6 0x224c43a855482f3 0x5e613081788483 0x5fc17d81570ab1)) (q (w 0x1942f286150cae 0x27ac1ca82c7024e 0x1ad434988630baa 0x157c42d86b70d7a) (w 0x10ac3ce42ad8a06 0x1a4c20e817711ce 0x1e643c1855d0d7a 0x1d5c39382ad04c6))))) (q (q (q (q (w 0xe3c3a289c285f7 0x20ec1ba81e1021a 0x1a1c46486e911be 0x1b5c34b88750db2) (w 0xbec47c438f8b0e 0x270a0bcc50302f2 0xa940e042fb8722 0xbec41d84ad0a16)) (q (w 0x177402786230cc2 0x7840b38375021a 0x1a5c46486e911be 0x1c0c3b5889310ea) (w 0x224442442fb8986 0xafc57d888101ea 0x56c4c38aa28723 0xbec3f78a5b0a8a))) (q (q (w 0xbee201855d0d6e 0xdd4086881f00f1 0x232437488df02d2 0x1cec3b5889310ea) (w 0xe4434f40798e06 0xbec44780790fde 0xf3203cc1790f42 0x10ac3e983f303e2)) (q (w 0x212a0bcc079083e 0x106c2db41eb83d6 0xc2c47b815a83e3 0x106c20c8a2685f7) (w 0x1afc449867f12fe 0x1c1c39f876f0d6e 0x1fa42c3850f117a 0xe4635a88630fee)))) (q (q (q (w 0x151438088490f89 0x1ad4431839114b6 0x1e43d1817913da 0xbc23d40798a5e) (w 0xdd423641798062 0x27021c8c89309a2 0xe5636085c90556 0xf6623484670ced)) (q (w 0x18de23484670d01 0x11b232bc1cb00b5 0x247c125468186ee 0x252414c81cb004a) (w 0xafc56b82b1052e 0x5ec28784788d3f 0x10c40f888128e8b 0x3d432b41f1885e))) (q (q (w 0xac432bc299052e 0x223e33183b49097 0x195e32b895d1531 0x191c1ad83bb0709) (w 0xe2c23b48f789ae 0x23de0ad88f68717 0x18da47cc00912f5 0x107c41589870856)) (q (w 0x25d60ad80790c6f 0x1b941e989fd154d 0xbb24bdc40d010e 0x25ea4e0c07f0102) (w 0x56c03c8975083e 0x27e410581f092eb 0x21d41c8869310c6 0x27b635b86bd0d6a)))))) (q (q (q (q (q (w 0x247c45c82fb07a5 0x107c4ba84db081a 0xc4c1c2497580f2 0x13641ad83bb8776) (w 0x25d603c897509b3 0x143428789f9144d 0x106443a88630cfe 0x1ad435f88950836)) (q (w 0x27f62ae82630d6e 0x212c4b7875f0f0e 0x5e42c582bf0d3e 0x224c3498863116e) (w 0x157435b86bd0d6a 0x1e043c1469f8f02 0x1c9c3ab87a913fa 0x25d40ad869f0dde))) (q (q (w 0x1a7e297807909b2 0x162c15f884b15f5 0x9942af86b510c6 0x1e840ad87810f1a) (w 0x25d403c84d90d3e 0x206405788ba84cb 0x994377c95f0d3f 0x135c323426580f2)) (q (w 0x1e603c84d904ca 0x9964bf85bb13f1 0x15dc0278b2508d9 0xaac4c387d706e6) (w 0x1c3c12f814505d2 0x25fc3c087930eee 0x1a1c335867f0b92 0x162c36c86dd0dbe)))) (q (q (q (w 0x136442582bf0c6e 0x2a423483ee89af 0x2bdc1f9846707a2 0xed409f43ef883e) (w 0x13c2db86671026 0x1f241f7898e827f 0x1e9c3c0879309ae 0xfbe03c880102b6)) (q (w 0xe3c2c3889d162d 0x1fd428187770e1e 0x2c8454e438f8fda 0x1fd43f685031452) (w 0xe3e201838f083e 0xe3a26bc98715ed 0xfbe03c880107de 0x21241f745bb91ee))) (q (q (w 0x1e4c12f88108c6f 0x16041e6829f07fa 0x135c2c386df0b92 0x1fd428186370f92) (w 0x1fb40ad83ef0b76 0x1bbc1f7c0790f4e 0x1e603c8801071e 0x1e427080270afd)) (q (w 0x299a03cc3ef0a8a 0xe3e15782370396 0xd921f7ca3300b5 0xabc57844d780e2) (w 0xe3e26d838e8b77 0x29c226dc81f0e01 0xb2448d410b8216 0x1e624d80788c6f))))) (q (q (q (q (w 0x8c0888a8f07a5 0x15fc1de857b1122 0x85610a8298877b 0x1e0e03c88451005) (w 0x20ac04384690cbd 0x141c0a88a228cbf 0x20ec25688e10832 0x1c5c3bf840b0692)) (q (w 0x9ec34c87f11006 0x15e408682a90ff2 0x1e0c36688050df2 0x197e03c865f00f2) (w 0xa2414682c301e1 0x6000823d02a2 0x12ec37c815b12f5 0x201432f87cd137a))) (q (q (w 0x3c63c186cd00f2 0x216a0a8c35b0561 0x5c449a428982ee 0x15142c0428d8392) (w 0xf261e480f08cbf 0x3c432fc65f0afd 0x28d412a87bc913b 0xf4c4fd8ac30486)) (q (w 0xaec270815b081a 0x3c444e83c9004e 0xff42f540f180f2 0xed41c6838a8793) (w 0x106c22f85b70cca 0x1e5a1c5c1450832 0xbec4bf838b0f02 0x1adc35e88930d26)))) (q (q (q (w 0x14bc3c18ab10cf6 0x1fc440187170efe 0x1eac40280f1083e 0xc322f5c49b00f2) (w 0x11e4267838d11de 0x8140ce819b08e2 0x117c06e80d7024a 0x5144dd86ab06e6)) (q (w 0xa7c3ed83fd0f2e 0x197c4c383cd013e 0x19fc2e482fb07a6 0x224c3498669111a) (w 0x1af435a86bf0d82 0x1dfc130855f0d6e 0x1eac20f87f10e9e 0x1e440180f10bd6))) (q (q (w 0x2c043e540798936 0x5340bf40f18ffa 0x20ac30a8467065e 0xab416380650fee) (w 0x161c43389bf0862 0x13e442d877b0e96 0x6762c3841f0ffa 0x27f417d87810f21)) (q (w 0x1dcc35b89ed1126 0x157424c87430e16 0x1ff427c819c855b 0x3c43c0879504c6) (w 0x1ad4449886305f6 0x157415681950d6e 0x14dc28081f081e3 0x1aa44fc84590832)))))))) (q (q (q (q (q (q (q (w 0x132435b86bd10ea 0x1c0c39d876b0aba 0x140431b419d8fde 0x26fc2c584190836) (w 0x21d443189f90b0e 0x6742ae86b70d6a 0x127c07887eb0fde 0x5aa078c079157a)) (q (w 0xbec3c0419d8c1a 0x2af42ae86b71126 0x2b7c3de42ad80f2 0x59426480e5053e) (w 0xab43cb82631522 0x1ffc4028abd093e 0x2b62078c0f100f2 0x251415980271062))) (q (q (w 0x24f4426857b0afe 0x1e607880790b5a 0x3c607a84b307dd 0x5ac4e186310c1d) (w 0xcbe0e585c0855b 0x27aa1c6c5e30afd 0x2b941e943ef8bf2 0xacc013838306fa)) (q (w 0x1a62259c57f0af6 0x80c29c45e3908a 0x1a4c35484fd08f2 0x17e62d1893c8bd7) (w 0xac419782d107b1 0xe2c32843d99096 0x18e432c8673002e 0x25ec572841f06c2)))) (q (q (q (w 0x17e429783d30dca 0x75c23483d90f02 0x19fc35e869309b2 0x1e40ad855d0d7e) (w 0x183634f805a87b3 0xf6637784d907b2 0x1702318c92113b9 0x166225bc0fd096e)) (q (w 0x2b0c1e945c18a22 0x1966234806e8c6f 0xf4c561813313b9 0x15140ad869f881a) (w 0x25fc1c546ef80f2 0x1f0c3cd87870717 0xe2c3c747038dee 0xe2e3f487070f46))) (q (q (w 0x1c0e31c87030dce 0xf4c2a5830915c9 0xf642a2815b0ed7 0x1bbc2ca8449088e) (w 0x4dc19946ef80f2 0xfcc0c847838886 0x64622189dd0f06 0x1e41ec81d30d3d)) (q (w 0x19fc1e4870283a7 0x1afc44988750d26 0xf6429786b70d7a 0x157424d81d3083e) (w 0x147416c899683a7 0x265a34fc59913ba 0x1a7c22486d5150e 0x1eec51787810bfe))))) (q (q (q (q (w 0x157435b889305f6 0xf6403c819103a6 0xb5c2cd41d38dde 0x296432f469f8a3a) (w 0x1e40e986ef8cea 0x15562aa87ba83a7 0x9e444988750f6a 0x168c2ae87810d6e)) (q (w 0x150c4ed854502b6 0x1e40e983d90936 0xe14584860c8a87 0x15242a58309001a) (w 0x1124223854502b6 0x12b22a4c0790b2a 0x6e432d84ab0726 0x4340f08297119a))) (q (q (w 0x232400f8375053e 0x7e37488df0986 0x74c1ec85490a85 0xe4e16889dc8373) (w 0x35c0bd83db08f5 0xf4c2db809f1026 0x10a40a284190836 0x298c3c7897f085a)) (q (w 0x126c3c087a30716 0x1a4c446867f05f6 0x1adc35e86bf1126 0x1c1c3e987f70aba) (w 0x14bc3f4876f0e7e 0x6e41de819107b2 0x9e42aa417b80f2 0x224c43a82fb0f02)))) (q (q (q (w 0xe4c0c8c55d0d6e 0x6e41de81d30936 0x291a17dc17b00f2 0x6441c5c2d114d6) (w 0xbec22384490936 0x6e41de81d302f6 0x1b94337417b80f2 0x15140ad846708d2)) (q (w 0x6e616b85c48323 0x1fd20e9c6e500dd 0x1ee20c8c17b0322 0x5ec03c893105ae) (w 0x14440c885c10b36 0x6460bd80790fea 0x1e043c9825f0241 0xc2c15f849b0f4e))) (q (q (w 0x237c36885c90b8e 0x5ec40087c9054a 0x11243b542fb8322 0x1e417d89dd088e) (w 0xa942e3830b0942 0x6440bd88010f92 0x16a0c8c0790dde 0x3d41488357051a)) (q (w 0x20ac206840b06ba 0x64416982d50b8a 0x1714517807902f6 0x1e40c882d305aa) (w 0x1a5c00f428d82f6 0x1ee200fc89310ea 0xa344ee429182f6 0x18c425c428d80f2)))))) (q (q (q (q (q (w 0xbee0e7851d05a6 0xbee17d85451271 0x111c2a4838b0521 0xa3449882fb0892) (w 0x5ee0bd80790322 0x2b0a0c8c6370819 0xa3620683d30266 0x16ba148c82b00d9)) (q (w 0x2b2c0c842fb82f6 0xe4e099859e8717 0x26f4004800b1371 0x24ec1c543d9947a) (w 0xbee03c82fb0b3a 0xe2e03a80730a51 0x2b7a1edc98b06c9 0x12c4323442d82e6))) (q (q (w 0x150e17d840b06b6 0x16a2a2c3750d01 0x13c450e45498222 0x155616c859e8a97) (w 0x16021cdc0750735 0x280407f85c1928a 0x1f522e3c5550bfe 0x1f5450e87d109e2)) (q (w 0x18c64dd87908c1b 0x1ed43db854b0f65 0xd242ae86b70d2e 0x103420585c70a97) (w 0x5ec2a182fb00f2 0x10b615c842c85f7 0xe944ce8a730a51 0x150c17d849f0816)))) (q (q (q (w 0x152c20542fb82f6 0xbee0bd854305f6 0xd922a5c1450f1d 0x23b43cd4365874a) (w 0x6e42cf46378f8e 0xbec03c87b90aaa 0xab20dcc0791036 0x14dc37883710712)) (q (w 0x1aa434d81bf1106 0x2b8c19d822b0d0e 0xa9448186cd0d9e 0x1fb42788801137a) (w 0x1a8a156c7f5097a 0x171c3dc433b8d2a 0x6540dc82ad081a 0x1f2420187fb093e))) (q (q (w 0x1e603c817b05f6 0x3e604380f90819 0x228c3dc41b988d2 0x1a64343846f02ca) (w 0x102c56183490de2 0x1e41c587ed081a 0x1fec24f87f5097a 0x1e617d817b0a86)) (q (w 0x2c0c50d8467012d 0x1e2156c26b08d2 0x2aa43e642fb892e 0x150e2818a2a86e3) (w 0x2aea2aac09703ed 0x15a42aa846907b6 0x102c191832112ee 0x1e41fc833307d2))))) (q (q (q (q (w 0x2b1a199c079093a 0xfec15b43db8016 0x171e24e82ac856f 0x32a340c3090815) (w 0x26ac12482d9015a 0x11ac0b0815d108e 0xccc2e385ff0d02 0x1e413582fb056e)) (q (w 0x2ae427887f88667 0x1ba657787ba8da3 0x19da377c3fb0799 0x13b40fd81f91202) (w 0x1bbc0ad8313061e 0x56c1e644ed88d2 0xfec27684e50e07 0xcce199807905f6))) (q (q (w 0x13b63fe84f91009 0x23b23b5c5a714b5 0x20745824783897a 0x10341e6810f02b6) (w 0xccc4a18567079e 0x18c117407980f2 0x18e22f82eb076a 0x5220adc26b0add)) (q (w 0x167a096c119025a 0xd1c17f83a90736 0x89c455422f868a 0xcce1e283be844f) (w 0xfe41f58b1f07d1 0xf161be84e8877f 0x136a2b3c42b1299 0x10a41aa44db8856)))) (q (q (q (w 0xbf62f482fd07ba 0x11e21aac4fb1025 0xbba0bec4fd02fa 0x271a214c07f0102) (w 0x208a2f4c2c30282 0x16dc466881302fa 0xdb61b689c282fb 0x1b42091c1fb0245)) (q (w 0x2c51f46d188ea 0x38e20080e28fa3 0x2412078c0f100b5 0x2b741e64845801a) (w 0x1a8650986a0909b 0x1b4209fc639027d 0xb5c51d46d18a5e 0x2276063896a9107))) (q (q (w 0x1f2a45dc5ff1401 0x13243ff48ef86e2 0x466079811891ef 0x26aa481c4970ae5) (w 0x23f4423490582ee 0x11a401249359332 0x260423385549273 0x240a49dca7304aa)) (q (w 0x119c32c44018802 0xa441b08b149207 0x2722148c0730892 0x4fa481c90301fa) (w 0xbba4a1c14506e6 0x16724b5c5391222 0x11da4b7c44905aa 0x26bc0ea49758632))))))) (q (q (q (q (q (q (w 0x26644948a1692ef 0x1374078492991fa 0xd406740f19092 0x257401b806f00da) (w 0x33e15980f1065e 0x1042078c1450f2d 0x54607e84b702a2 0x1972197cb0f0ff9)) (q (w 0x212208c82b1636 0x18f435540858a96 0x163e15f858e896f 0x22ba1c6c38d0af5) (w 0x2c2c3d9463d8182 0x117c33c894c92bb 0x1ed425e87b68cf3 0x1fac3c187a092f7))) (q (q (w 0x26be16689ee9303 0x10324dcc16104b5 0x26043f449bf9226 0x1b6c35786a908ee) (w 0x1ef455c895d0db2 0x270e164872092bb 0xd141a1837f0475 0xd1624b88c28687)) (q (w 0x90c10ac2150535 0x11145218009013a 0x11a401c80fd02a2 0x8d40c281b486ff) (w 0xe401a83f0836b 0x1cfc3b785d6846b 0x12643c845d78e0e 0x23bc3e149c78f1a)))) (q (q (q (w 0x71458d806e91df 0xa5a4e4c82b039a 0x7a611c81e903e6 0x1e524eec3590709) (w 0xb4c49449c7938e 0xde41a049ed85aa 0x102c50180390042 0x2c6420549ef9056)) (q (w 0xa724fec07700ea 0x2846039897792ee 0x28da511c18f0911 0x118c0374a2785a6) (w 0x9de13b86b2945f 0xd0a519c00b08d5 0x10427283fb0e06 0x1674221876d00ce))) (q (q (w 0x19e2fe821d0966 0xb4c1fd884d0ad9 0x19e3b880670b36 0x266444f884705b5) (w 0x16642cd844913da 0x19e03387710a52 0x19a2ddc2750b75 0x119c0e940679536)) (q (w 0xf3c1818ad083a7 0x112416d8703879a 0x11a41fd856d00f2 0x148c50b484d80ce) (w 0x16742cd811f0892 0x24a2426c067109a 0x14844f6489f888e 0x28ec44f85989477))))) (q (q (q (q (w 0x24a244fc90312de 0x240c4b7889f023e 0x19c1568067109a 0x2abc3d940678eda) (w 0x169419587bb0f6e 0x1eda08fc0670b42 0x1a1c4d6476d8992 0x1b361fd89bd0d9a)) (q (w 0x28f41fd84690e05 0x47c3dd876d0d9a 0x112422385a50b42 0x27dc117411f80ce) (w 0x1e403385a50082 0x1e619583fb023e 0x47c03c89bf1081 0x54403840799622))) (q (q (w 0x1d4148411f888e 0x51c08983ce82a3 0x2400680208227 0x8be44989ac8043) (w 0x13c411786a511d9 0x1ecc1fd87990f6a 0xa4655a832b0f6e 0x240c233811f1251)) (q (w 0xa4408fc46902a2 0x19c2d080790b4a 0x211c485825280cf 0x1b542cf407984d6) (w 0x5d410d89d91436 0x111c224800c82a3 0x5440c286810523 0x17fc03c8161006e)))) (q (q (q (w 0x1e6588806704d6 0xd0a0a8c8ff04b5 0xab403c42ff85fe 0x26aa03cc06704de) (w 0x28c41df8aad113a 0x19c03c84431082 0x1e616b8a5680cf 0xf321dfc46100cd)) (q (w 0x293451780fd151e 0x15b422384490b22 0x19c23283fb0922 0x118c4f74681877e) (w 0x1dc423283bf0d02 0xf3a1dfc0670922 0xefc1fd86ef160a 0x2002033c06708c2))) (q (q (w 0xd721dfc7f50986 0x178c41d435d88ca 0xd722f1c5c5132e 0x26542ae435d9056) (w 0x168c1de4681897a 0x1b36146859e877b 0x1c0e3fe8a1d0fed 0x1c0c55f883b0d61)) (q (w 0x1f12381c8750d2e 0x1194036476d91be 0x7ec480484d88c6 0xa44519489d83f2) (w 0x1bb244fc449088e 0x17062ff8a010b82 0x2c0e68ab7052d 0xa4c41985808ddb)))))) (q (q (q (q (q (w 0x240607d89289067 0x3d441982d1143d 0xe4a419c40b081a 0xa4c2c043938716) (w 0x248426e84b9081e 0xa4e2c885950cae 0x195e01e88bf0f09 0x11b418686530ba6)) (q (w 0x1afc44686b71126 0x20d245fca650aca 0x238445f8165032a 0xdac1788a45013e) (w 0x3f402d825b00de 0x23fc0e281cd0426 0xf2450f82b31102 0x19c25d84e5128a))) (q (q (w 0x242e42482d30886 0x19c48582d315d5 0x118c232806e9217 0x1eec00f87b4928b) (w 0x157435b85af148e 0x111c485892892df 0x1041a0490b8892 0xb5c5754995893e)) (q (w 0x133c1ba88be935b 0x19a435b889308da 0x22fe53285650d6a 0x2654182c3050e19) (w 0x18344bd88bf032a 0x1adc34b87b5128a 0xd2404f841f0aca 0x22fe1e48a6506f2)))) (q (q (q (w 0x96c0c58309006d 0x1b541e98ae5117e 0x16541e4890b0886 0x170201bc0670966) (w 0xc3c547806f08ca 0xde4858449006e 0x1edc3d986f10f69 0x25142ae86b70d2e)) (q (w 0x242c1e98ae50692 0x92a2e0c037156a 0x2a3c50087658eca 0x2ad422485c1160a) (w 0x291a2e0c90b006e 0xdc2e082d70b5e 0x111c22180670daa 0x292201bc3c90892))) (q (q (w 0x1bf42e0c647004e 0xc4c54780f300b6 0xdc37280a90616 0xccc18f83dc806f) (w 0x12a437881bf09ea 0xf4c5728349095a 0xdd4186864b0caa 0x19a4236830b099e)) (q (w 0x1adc35a88930d2e 0x5c01484bd0aba 0x29e451e80150cba 0xdc14880090016) (w 0x111c221841f1216 0xd2438140378892 0x1b9436a896f15ca 0x13bc223840307a6))))) (q (q (q (q (w 0x1adc22487810b2e 0x157435f867f0c72 0x107c01b85910966 0x1bb22cbc44300ce) (w 0x57454286558562 0x103c37ec5ff00de 0x165c187831312e6 0xdc22484470a4e)) (q (w 0xbd441f836c8b2f 0x1a042f18acd0762 0x2400580150cba 0x164425985970522) (w 0x19c201803709de 0x254a01bc449088e 0x19bc376829f14a6 0xdb622484470b6a))) (q (q (w 0x287c109825b0f71 0x165e033893105a6 0x73402d89dd0cdd 0xe1415841c5838a) (w 0x71414e82970812 0x7c3528537075e 0xb4c2cb880109ca 0x12f449887770806)) (q (w 0x1e0437286d51032 0x1fec3f684f10886 0x1ee20e2c0670fea 0x24c4259859514e6) (w 0x26f4400459780ce 0x265434d86cf0b2e 0xd241bc83050de2 0x1fb40e287c915ca)))) (q (q (q (w 0x12f437283d31496 0x19c22187f50ff6 0x13a20e2c781006e 0x1ee2182c6470b82) (w 0xc1437e8527135a 0x111c547836d160a 0xdc3fa89310892 0xc4c187830b00ce)) (q (w 0x2afa01bc1c512e6 0x17120e2c4a91072 0x289c2f38525151a 0xdf426b436d80ce) (w 0xde6424840b0dca 0xde42f3847f13dd 0x11fe033846508c6 0x5ac30785d10cad))) (q (q (w 0x2c641bc88e1029a 0x1afc1698195111a 0x15940eb8297106a 0xf140f781f9013e) (w 0x102c07d8a650976 0xacc42483d31066 0x19c01b8781081a 0x1944378801486f3)) (q (w 0x29d2208cb1b0822 0x247c1ab8411156e 0xf4c3728ab500ce 0x1046206840b0692) (w 0x179a26bc9c913a1 0x135c58c836586ca 0x1a5c2088059055e 0x103407d855d0d6e)))))))))) (q (q (q (w 0x19c01b847f0816 0x202441342af86f2 0x212448384bb03f2 0xc4c158830b006e) (w 0xd942054379855e 0xd96189830f00ce 0xabe01b82af06f2 0xde603388330f71)) (q (w 0x16e405b82e10251 0x1a1c2ec8721029e 0x1a6434e81dd0406 0x1bc40e28975104a) (w 0x261c1a480e70fae 0x116422e840b081a 0x14e429b83b30836 0x13c4514868f0d4a))) (w 0xde4400836d0fda 0x1ddc3a3870f006e 0xabc3fa87fb097a 0xe780ce)))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(0,0x9d04680b403c01d809404601c),(3,0xd404e026012c08402c0110070024004),(4,0x6702b813c093),(5,0x6702b814609e),(6,0x67030c15c09e),(10,0xf00610288124070),(11,0x610288124005),(13,0x8c0260070005),(15,0x68417c0bb03e81ac0b4010),(16,0xce057028813c089),(17,0xfd07883b417a095),(18,94569275629730),(19,16980213949),(20,0x610288124007),(25,0x610288124011),(26,0x61028812e092),(27,0xff07803a81be0db),(28,0x638308144092),(29,17716936713),(30,17717067785),(31,0xe60500198050018),(32,11275534473),(39,0x33204c0160070020004),(40,0x6602ec1700a4),(41,0x14003680f807002d),(45,13691617436),(49,0xb00540280130038017809803e01e00b0050020),(50,0x32a04e0170078020006),(51,17114800347),(52,8120729636),(53,66528037658660),(54,0x61028813e092),(55,0x6102bc144092),(56,0x678308144092),(60,0x10007f839c16e0af),(61,16980074605),(66,0xa003c01d40a804c01a8078038),(67,0x7583781b60c3),(68,0x17e03f81c40d603b),(69,0xbf01fc0ce02f),(72,0x11a02d0070036017),(75,0x61028812e095),(77,0x610288136097),(80,0x8a007002a012),(82,1253523),(83,0xbc0500274134093),(85,0x1fa0ed0758308144092),(92,0x2700b803c01800b8048020006),(93,0x11602b007802e012),(94,0xc205b8288132097),(100,0x3781b00d705b0278130095),(101,0xd604f026012e092),(102,0xdf06b02d8130097),(103,0x7f03f41f20eb06d83081760a2),(108,0x1f00ea07301fc0f006f),(113,0x1f20e906b82dc132095),(114,0x7d03c81b0078038),(115,0x1fe0f0075036c1880bb),(116,0xb604c02100ec05802200d804000c004),(118,0x5000e205101f00e006002e016007000c004),(119,0xad01780b6052027012807e03a0170048020006),(120,0x7f02600fc021),(124,0xeb06f036c14409f),(131,0x31a05b029808800c004),(132,0x14001f00e006001d),(133,0xca05000e003c01c00b005001d),(137,14496833694),(140,0x1b60bc0500274128093),(142,0xbf01fc04201f),(143,0x7f83ac1b60bb),(144,0x28007d01f00ec070019),(145,0x7c83b41ae0bd),(150,0x17e0bc04e8268130094),(151,0x2c015602b814809e020),(159,0x5800e005e027013005c02c00e006400c004),(163,10805821596),(164,10805821592),(165,10805805208),(167,0xb201b004e023),(168,0x1ac0be05b8298136098),(173,0x8003e41d00b7),(181,0x12401600a004a022),(186,0xe605702a014e0a2),(188,24025817095),(189,0xf807883a41cc0db),(190,0x166038819c09c04c02100b003c01c009004000c004),(191,0x12601700a004e022),(192,0x3b817c0b005782a81520a3),(195,0x1dc0e8073831815e0a9),(200,0xde06d831017409e),(201,0xb303bc0ce026),(204,0x50007c03c01800a404e025),(206,0x18d01600a004a022),(208,188421),(211,0x12801c00a4048011),(214,0x1a103701b00d602a),(216,0x71027013006201e00e004000c004),(217,0x14001c00b404a020),(218,0x3c41d00b805b82bc152088),(219,0x17e06b02e80fe06e),(220,0x7583781b609f),(227,0x1dc0ec075832815e0ad),(233,0x75831015e0a2),(236,0x12a01d00c4056022),(239,0x14003680e005a020),(242,0xda05e029013c09b),(243,0x1a903580ec05a029),(244,0xbe05d82c415c0a8),(245,11476992165),(246,0x1f00b60540288130094),(248,0x7f03e817c09802e016004000c004),(251,0x5c02a0144094),(256,0x2c80fc07803a80f8044),(260,0x12a01d00b0056027),(261,0x17e0b301fc0ce02f),(262,0x5982c8128033813809804201c00a403c01c009004000c004),(266,0x5e02ec15e09a),(275,0xa081fc0ae03e),(276,0x2e007d03881b805a029),(279,27986165868),(282,0xde06b8308144092),(284,97318457409704),(285,0x78034419c0cc),(288,0xd082e00fa06b),(294,0x7682e015a094),(306,8388976681),(311,16711606441),(313,11342741657),(315,16711999641),(320,0xea06d831417e09f),(324,0xa703c81b80ce038),(326,0xde06d831017e0ba),(328,0xff06f836c1860ae),(329,0x4041fe0fd075837c1b60bb),(330,0x1fc0fc07801f00de06b),(339,0xbe01f407602d),(342,0xf9075839816e0a8),(343,0x1fe0f0075036c176079),(344,13691756731),(346,0x1fe0fc07c03a81be0db06702b813c044),(347,0xfe07e03e41e00b7),(357,0xbf01fc07601f),(370,0x2ac05e02b814807e01f),(378,21743886405),(381,0x1e20e907303781b60ba),(382,0x35a14a03501680ae0520260118088043),(383,0x7803a01cc0d806b033818a088),(384,0xea0658314144092),(386,0xfd07803a8198094),(390,0xa2013008a042),(398,0x14602b013808e042),(399,0x146033013808e042),(402,0xff074039c19e0a6),(405,2039977),(407,0x5c01f80f005401f00dc06c),(409,0x30a057029808800c004),(410,0xb381fc0dc03e),(412,0x6782e8136095),(413,3023211),(415,0xd80680318186088),(417,0x1e00e806c033818c088),(418,0x7c83c41b00b7),(426,0xc401c40de0670170078020006),(430,0x1fe0e706f036c19e0bb),(434,0x3fc1f80f007503781b60c5),(439,0xb505280dc06b02d013808402a),(440,0x1fc0f005d01f40ce03a),(441,0xb0017809a020),(444,0x1fe0fd06f036c176078),(447,0x1d60db06b833818e0c205d82e416c098),(453,0xf007783a81cc09f),(454,0x8003f41d60bb),(455,0xf107582ec15a0a9),(456,27985420365),(457,0x3fc1e00ea073037813e09b),(458,0x17903e80f807001d),(461,0x6782fc1740b6),(473,0xb801c40dc04d),(474,0x150038014409c04c),(477,0x7883b019a0ca),(478,0x7f83f41e20db),(479,0xfc07c03a80f006d),(482,0xf007683a81960ac),(483,0x6f036c13e093),(484,153),(492,0xbe03c019c0c205d02b813c07d),(493,0x1e00ce06102b813c070),(496,0xf20570290118070016),(503,0x1fc0d606701f00f0070020),(512,0x7c83c4170099),(526,0x16603f81ac0ce026),(532,0xa000f0070011),(534,0x7e82dc15a0a9),(537,0x156033816c0ae04f),(540,0x17e03f819c0b604f),(551,0x7f037c1b40d6),(553,0xce02d8130079),(579,0x3fc1de0e706b82dc14e09f),(581,0x17903881ac0ce026),(588,69827377897575),(601,17181941979),(602,0x6100e206d0260070020004),(603,0x17d01e00c0052019),(615,0x15602f015c08a043),(618,0x7c03801b40d404c0160070020004),(620,0x7883ac1b60cd),(621,69827109249083),(626,0x7e03c01da0ea),(627,0xfa07103701b0078030),(630,0x1fc0fc07801f00de067),(639,25233924137),(649,0x3c41d80eb074034015e0a9),(655,0xff075839c1bc0be),(661,0x75830813e092),(665,12617973797),(666,0xb005000e206f02f00f8070020),(673,0xfe07d03601ac0ce03b),(674,2916429),(676,0x6602f415809b),(677,0x7502600d4021),(682,0xc205c02a0144097),(684,27985068082),(691,0x17e03f81ac0ce057),(710,0x17e03f81b80bc03b),(711,0x17e07f037019c0bc026),(728,0x17e03f81c40d6057),(729,0x7c82f016e0a4),(730,0x6d8328176093),(731,0x31204c0160070020004),(732,0x31a042011004800c004),(733,0x7c82ec15a0a9),(734,0x3e013007a03a0160070020004),(735,0x33204e0170078020006),(736,0x7e833015a094),(737,0x7f035819c0bc026),(738,0xf806702b813c078),(739,0xf907583a41cc0b7),(740,3547457),(741,27716632626),(743,3252489),(745,3350793),(746,0x16603f81ac0ce046),(747,0x7501a809c04c01700b003c01c),(748,0x31804c0160070020004),(749,0x6740bc03e010007c034016),(750,0x32a04c0160070020004),(751,0x19401d00cc044012),(752,0x30a04e0170078020006),(754,0x31804e0170078020006),(755,0x1fe0fc07c03c01dc0de),(756,0x7901e00ec07001f),(757,0x1a903881b00ce02f),(759,3219733),(764,0x7f83f41e20eb),(765,3449113),(766,17181909145),(767,15705358483),(768,3547417),(769,3186971),(770,0xbf01fc0dc05b),(771,3416379),(772,3416411),(773,3219749),(774,0x5a81e00e606b01ac0ac04a),(776,3186983),(777,3252519),(780,3449129),(781,0xbf01fc0bc01f),(782,3186987),(783,3219755),(786,3219787),(789,0x2300290100064028008),(790,3285317),(791,3285319),(792,0x1e009803c81c007c03c),(794,0x6140fe06f0358078020006),(795,0x5c01e00ba05401b80d803a),(796,23623090193),(798,0x1ae0b805b82a4146099),(802,25233924121),(803,16980476108),(804,0x7f03c81b80ae038),(806,3219781),(807,3252549),(810,0x1fe0ce06602ec14609e),(812,0x75830815e092),(813,3187019),(814,0xea061028812406a),(815,0x7e83c41d20bc),(820,3383639),(821,3449175),(825,0xfc061028812407c),(826,0x7f83f41e20ec),(827,0x6102d8144092),(828,0xfe06b03381780a0020),(831,3514721),(832,0x7903881b80d6050),(834,0x14001f00f0070019),(835,3449189),(836,0x5b8290132094),(838,0x5f82cc0b805b81fc0dc067),(840,0xf906b82fc13e096),(841,3481959),(842,3383659),(843,3416427),(847,0x10007f83c416e0af),(848,0x164036013008402900e0048020006),(852,3481969),(853,0x14001e00c0052019),(855,3449191),(856,0xea05d01f40d403d),(857,0x7c839c170099),(860,2891897),(861,0x17003881b00a0029),(865,16711999672),(866,25636626463),(867,0xbf81f40d803b),(868,0x5c02a014a094),(869,12617973923),(870,0x1fe0ee06f036c1880ba),(872,0xfe07501c40de067),(873,3473529),(874,0xdf06b026012e092),(880,0x6d83601940ba),(881,0x7803a80fa06d),(882,1605779),(883,0xbe01f40d603b),(884,0xfc07802d80fe067),(885,0x1e00e605d01fc0de03a),(886,0x1fe0ce05e02ec14609e),(887,2040004),(888,0x2d407103601ac0ce04a),(890,0xb503f81e00ea07301f80d804a),(892,0xfe07501f80fa06d),(893,0x17f02f015c0a4046),(896,0xbf01fc0bc03b),(898,0x17e05d02d80fe05e),(900,0x7503680fa06a),(902,0xe606f835818e0c2),(904,0xbf05980fe067027013005801e00e004000c004),(906,0x7502d80fa06d),(908,0xb605402600f2039),(909,0xfe07d03600ec070019),(910,0x5f02dc132096),(911,0x1e20ee076036418a0b0),(912,0x38814405c02c00f007000c004),(914,0xe806f836019e088),(916,0x7c03680fa078),(918,0x7f03681ac05f),(920,0x15602f016c0ae016),(922,0xb201ac05a029),(924,0x8003e41ce0d7),(926,17181909223),(928,0xfe07801f8062029),(930,0x16603f819c05e029),(932,0x17003881b80a0029),(934,0x14003880f0052019),(936,2679109),(938,0x26007001e80c405c028),(940,0xbf01fc0ae01f),(942,12348530725),(944,0xff07e83c41d80bc),(946,0x5e02500f206c),(948,0xd705f02e016e099),(949,16980582641),(950,0x2f80ea05d01f407803a),(952,17114800369),(954,0xa004c00e003c01c00b0050020),(956,0xbe05c02dc1520a3),(958,12617810073),(960,1605785),(961,0x17003881b80d6029),(1000,0x1fa0ed075833815c09e),(1027,0xda06702b813c07d),(1029,0x5b02a00f2039),(1030,0xb3031c0ce026),(1031,66525956866098),(1032,0x28007f01e00ec070019),(1033,0x31004e0170078020006),(1034,0x6702b811c05c02200f0048020004),(1035,15503966423),(1036,1605789),(1037,0x7f83ac1b60cf),(1038,0x7e83b41d609c),(1039,3137657),(1040,0x31005f02380fc05c010),(1041,0x30a042011004800c004),(1042,0x16603881ac0ce026),(1043,66527701794872),(1044,0x1dc0de068033c194047),(1045,0x6f036c176093),(1046,3088741),(1047,0xff07e83c41bc0cf),(1048,0x8003f419a0cb),(1050,0xf805e02d81500a4),(1051,0x28007903880f8078029),(1053,0x16a03e81b80d604a),(1054,0x16a03881b80d602a),(1056,0x7c83781ae096),(1057,1769619),(1058,0x5901f80f006702b813c044),(1059,0x7c82dc14c096),(1060,16980476091),(1061,0xeb06d833017c0bb),(1062,15503450258),(1063,3137879),(1064,0x2cc156033815c0a404f),(1065,69827109306430),(1066,15503909014),(1067,0xff078839c18c0a6),(1068,27649843256),(1069,0x79037019c070026),(1070,3088681),(1071,0xff06d835c18c096),(1072,3088743),(1073,3383679),(1074,0x7f03c817807c038),(1075,0xfe079038819c07c038),(1076,16711876777),(1077,0x5b82a414c096),(1078,25703686200),(1079,27918278712),(1080,0xbf01fc0b603e),(1081,0xbf037c0fe03e),(1082,3416445),(1083,0x10007f83c41ce0be),(1084,69827109249086),(1085,14497194179),(1086,3481897),(1087,0x7c82f816e096),(1088,0x7e82f817609a),(1089,0xff073835c16e0af),(1090,0x7903880f8052019),(1091,3088705),(1092,0x10007f837817e0af),(1093,0x2cc07f035819c08c026),(1094,3514649),(1095,0x184038014409c04c),(1096,0x7e83c41da09c),(1097,3416421),(1098,0x7f03c81b80bc038),(1099,18858582072),(1100,0x17e0b001fc09e020),(1101,0x8003e41b00b7),(1102,15906218131),(1103,0x1fe0ea073037c1b60ae),(1104,0x7382dc152096),(1105,0x5b82a4148094),(1106,0x10007f839c1bc0cf),(1107,0x10007f839c1ae0cf),(1108,0xbf01fc0b603b),(1109,0xbf01fc0ae03e),(1110,0xff05e02ec16e09a),(1111,0xb805b82a4146096),(1112,0x16603f81c40ce026),(1113,0x1a903881b00a0029),(1114,0x16603f81c40ce046),(1115,2916357),(1116,2924665),(1117,0x1d40e605e82e813c09b),(1118,0x17e03f819c0bc04f),(1120,68727597793340),(1121,0x7c83a01b00b7),(1122,0x188038014409c04c),(1123,8121057348),(1124,0xb201f40d6024),(1125,0xbf01fc0ce04f),(1126,0x30804c0160070020004),(1127,0x11801c006402c014),(1128,17181941947),(1129,0x14001e00e0060019),(1130,0x5b829812c03f),(1131,0xb201c40d6044),(1132,0x7f83f41f20ec),(1133,12349374525),(1134,0x28003e01e00e003e019),(1135,0xbe01f40d603c),(1136,8121057316),(1137,0x8003e41d00a9),(1138,1212485),(1139,0x6b82dc14c099),(1140,16980082797),(1141,0xff05d82e016e0a6),(1142,0x17003881b80d8029),(1143,0x1fc0fc078039817403a),(1144,0x13c03e00f407402c),(1145,0x16a03f81c40d602a),(1146,0x25007101c00a404c008),(1147,0xfe07801f80fa06d),(1148,0xce05702a013c028),(1149,0xf805c82d8150095),(1150,0x6702b814e09e),(1151,0x6b026c130097),(1152,0x1fe0db06702ec15c09b),(1153,0xff075836c1760af),(1154,0x7c82f816e027),(1155,0xde06d83141760ac),(1156,0xbf01fc0dc03b),(1158,0xbf03bc0fe03e),(1159,0xe606702b813c066),(1160,3023169),(1161,0x5b026c130097),(1162,0xce057029011804c016),(1163,0xff07e83c41ce0de),(1164,0xbf02fc0fe06e),(1165,0x73019809c04c01700b003c01c),(1166,0x26010805202500e0048020006),(1168,0x1d60df06d832c17c0bb),(1169,0xab81fc0dc05e),(1170,0xff07e83e41dc0de),(1171,23892107372),(1172,0xff06702ec15c09e),(1173,0x6d03640f005a),(1174,0x7503381960c5),(1175,0xde06b831817e09f),(1176,0x1fe0f806f836c15c078),(1177,0x10007f835c16e09f),(1178,0xf906702dc15c09e),(1179,0x4001fe0f1074034015e0a9),(1180,0x7582b01500a5),(1181,0xeb05f02e016e0af),(1182,17181941995),(1183,0xde06c035c16e09f),(1184,0xfe06f82fc1740ae),(1185,0x2c007002f013805c02c00e006400c004),(1186,15503581330),(1187,0xe705f02e016e0a9),(1188,0xeb05f02f01760a3),(1189,69827109437531),(1190,0x17e03f81ac0ce05e),(1191,0x17e03f81ac0ce05b),(1192,0xbe05e02ec14e0a3),(1194,0x15603f816c0ae046),(1195,8120844338),(1196,0xb003440bc020),(1197,0xed07502b81560a2),(1198,0x7f03c01d40e605b02a00bc046),(1199,0x7883b41d609c),(1200,0x6f82f017609f),(1201,0x7583781b60cf),(1202,0xf905e02b0144094),(1203,0x6f035c16e099),(1204,0x2e007103601ac0ce029),(1205,0x1c40dc06c01e00e0060020),(1206,0x17e03f817807601f),(1208,2039956),(1209,0x75037c1960c5),(1211,0x1d40be05d82b814409a),(1212,0x4e807803b019009c04601a),(1213,0x7803a816c06d),(1214,0x6200be05701f80b8020006),(1215,0xb201f405a029),(1216,0x5c01e00e605401b80d6066),(1217,0xb001780a001d),(1218,0x6702fc15c097),(1219,1761476),(1220,0x21204c0160070020004),(1221,0x7e033417a0ba),(1222,0x14001f00c0052019),(1223,0xfe07d02f00ec052019),(1224,0x17e03f81c40d603e),(1225,0xb801c40dc011),(1227,0xfc06702b813c07c),(1228,0x6702b813c097),(1229,1761485),(1230,0x1e00ef075039819c0bf),(1231,0x10007f83ac16e0af),(1232,0xff073835c19e0be),(1233,0x10007f83ac1ae0cf),(1234,0x7c83781ae0c6),(1235,0x2600b00500250110070020004),(1236,0xff05e02ec16e0aa),(1237,0x7c82f816e0a6),(1238,0x3fc1f80f807803b816e0af),(1239,0xbb05c02dc15e0a9),(1240,1761349),(1241,12617973913),(1242,16711647385),(1243,14698537114),(1244,0x5f02dc146096),(1245,66524614721561),(1246,0xbe01f40d803b),(1248,0xa000f8070011),(1249,0x7f038814407e02e016007000c004),(1250,2629913),(1251,0x1f80f007302600fe018),(1253,0x166037019c0be04f),(1254,0xeb05f02ec15e09a),(1255,0x2020ff07e03e01de0eb),(1257,0x7e82ec148094),(1258,0x14005e80f8070019),(1259,0x14001e00e005e027),(1261,0xff07703781760b7),(1263,0xab016c0ae016),(1264,0xff07e83c41bc0be),(1265,0x5c02dc07e017),(1266,0x17e03f816c0ae03e),(1267,0x15603f816c0ae016),(1268,0x1e20ee07603a00a2031),(1269,0x17e03f81ac0ce03e),(1270,0x7f833817e0bb),(1272,0xff06b82dc14c09f),(1273,0xab016c0ae046),(1274,0x2fc07f03881ac0b6057),(1276,25502392365),(1277,0x5d0270136097),(1278,0x6f036c19e0c3),(1279,0x5f81cc0d603f81ac0be03e),(1280,0xbd05d0278136092),(1281,0x1d40de06d83141760a2),(1282,0x17e03f81b80b6057),(1283,1769629),(1284,0x7f03e81b00bc03b),(1285,0xce0570278130018),(1286,0x6d0278136095),(1287,0x7903881ac088038),(1288,0x1d40be05d828813e09a),(1289,23891640325),(1290,0x7902f80f8078038),(1291,0x6702d815c09e),(1292,0x8003f41e20bb),(1293,0x1cc0b805b82a0144096),(1295,0x7e82f81760aa),(1296,0x3a01cc0d806b034019c088),(1297,0x1dc0e8073831816e0af),(1298,0x5802a007002f0138098020),(1299,0xff07383781760af),(1300,0x3420de06d81f40dc06b),(1301,0x7f03e81b80d803b),(1302,1761433),(1304,14899929295),(1306,14698406047),(1307,0xff073837817c0af),(1308,0xd60618278130097),(1310,0xce05d02b813c03a),(1312,0xfe07902d815c07c038),(1314,15906480276),(1318,0x1dc0e8073833815c09e),(1319,0x78839c19e0a6),(1320,0x1ac0b604e02580b805801e00e004000c004),(1322,0x36817e0bc05d82a8138092),(1326,0x5e02e01520a3),(1327,0x14003880f8052019),(1328,0xea06b01c40da056),(1329,0xea04c01e40d4039),(1330,0x5b02600f2039),(1332,0xe705c02dc152096),(1334,0xff05c02dc15e0a6),(1335,0xee073835c1520a6),(1337,0x5f02dc15e0a9),(1339,0x7102880f407602e016007800c004),(1340,0xd606702b813c056),(1341,0xfa07103701b0076029),(1342,0x7382f816e0a9),(1343,0xfe06702b813c07e),(1344,0x73835c16e097),(1345,15503909047),(1346,0xba0520278136092),(1348,0xff06f835c15c0a7),(1349,17114833137),(1351,0x75036c18a09a),(1353,0x166035819c05e026),(1354,0x166035819c05e029),(1355,0x5d82a813e097),(1359,0x17f03880f8052019),(1360,0xfe07803580e005f),(1362,0xfe07e03580f805f),(1365,0x7f033c17e0ba),(1369,0xbc02d8130079),(1370,0x7e03c01d406d),(1372,0xf007503980fe06f),(1374,0x1fc0fc07c03c01cc078),(1376,0xa003c01ac0a802b00f0070020),(1377,0x5d0278136095),(1378,0x2c80fe07803a80fc044),(1380,0x1fc0df06c0308144092),(1383,0x1f80ea07301fc0f806f),(1385,0xea05d01fc0d403f),(1386,0x1d60de06d82b813c093),(1387,0xfc05d01fc0f803f),(1389,0x6f82e8136095),(1391,0x5e02dc1520a4),(1392,0x2fc0ea06b02e80fe06a),(1394,0x6d8328174095),(1395,16980156605),(1396,0xd605d01fc0be03a),(1397,0x1fe0fc07c03c01dc0be),(1398,0x7783a81960c5),(1400,0x5e02e015a0a9),(1401,0x1fe0ea06f036c18a0be),(1402,0xd605d01fc0be03f),(1403,0xfe07c03580f005f),(1404,0x3fc1f80f8078037c1b60ce06102b813c044),(1406,0x2e007d03881b80d6030),(1407,0x2fc0ea07302e80fe05e),(1409,0x7c82dc150094),(1410,0xea06d8314174095),(1411,0x2000f1076037c19e0b0),(1414,0x3e41cc0be05b82b81500a2),(1416,2039961),(1417,0x7f02d807e03b),(1422,92369178271801),(1425,0xcc013008a042)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2474264,get4 yy_s2474264 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2474264 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc073837906c9 0x21340c840e7806e 0x10340c883930dca 0xc12094c0e7006e) (w 0xa0416d41c5960a 0x7141b2420395e6 0x4a401b80e70626 0x39e149838c806f)) (q (w 0xd6c40c881d0c8d 0xdc1e980e715ca 0xdc481892881cf 0xf62094c449088e) (w 0x265c2ae86b710ea 0xdc03386591262 0x2b941b08449088e 0x39c01b86e507a6))) (q (q (w 0x240c07f40e78252 0x14ac0c840ff80e6 0x206437280ff1202 0xdc40d8087081a) (w 0x148c2f340e781ce 0x11dc3f740ff80ce 0x716469878c8253 0x2aa140c8d30f0d)) (q (w 0x1962055c64708d2 0xdc0738293861e 0xdc03380ab15f2 0x39c189830f0616) (w 0x2072157c449088e 0x9c05281490232 0x71a08cc0a90c8e 0x1024079805b113a)))) (q (q (q (w 0x26b405280cd013a 0x2a400485230232 0x110c2238449055e 0x39c189803700ce) (w 0x91c0b78278814b 0xa4e1498036855f 0x14ac2e288b91089 0x2ac4b1830b00ce)) (q (w 0xa4c01b830f0626 0x462055c0e7014a 0x29407f800f01f2 0x39c18980ab006e) (w 0x39c1e38ad481cf 0xde01b80a50156 0x29616b818b04b5 0x1ed43dd8639003d))) (q (q (w 0x2acc35b86bf0cfe 0x84c14b401f8f72 0x7c12a825b0486 0x1b9c3d6401f85a6) (w 0x1adc43a87b50f76 0x1ba055c7b91566 0x2b9405580a50612 0xdc1de8403003e)) (q (w 0x110c36a8067083e 0x227a00fc3d30f02 0x23f4005803910ae 0x111c01b801f0522) (w 0xabc542401f8892 0xf2436a80a51402 0x2c142218067151e 0xc4c187806f0caa))))) (q (q (q (q (w 0xad400f84470892 0xef4033801f0616 0x7e2248447006e 0x12340bd40e78dca) (w 0x8cc44e871e81f3 0x16d437080f300b6 0x14744b98313151e 0x111c224800901ce)) (q (w 0xc9200fc037003e 0xfcc49f40e78312 0x167c1698a1681ff 0x4664ed840d01f6) (w 0x704464819d0c41 0x1ecc51484ad0a0e 0x224c34b87bb0f6a 0x12ec3dc85610d6e))) (q (q (w 0x7f40ca825d02f7 0x1040eb8af1046e 0xac40a681710392 0xe84038834100b6) (w 0xee44fe835706ba 0xdc07c83bd0232 0xf24205834900ce 0x276c13d88190dca)) (q (w 0x46600f86cd003e 0x96c184816108d5 0x146c480828d0156 0x23fc08c85150a3a) (w 0x19c01b83bd130e 0xf2400f840d0816 0x8dc0bd85508157 0x91441a825d032a)))) (q (q (q (w 0xd740a6817103ae 0x280c48389db0562 0xc4c1a480f904f6 0xdc1dc83bd15da) (w 0x7c20580ab125a 0x93c0fb411980ce 0x1194450832515e6 0x28c447f80770406)) (q (w 0x10341e4840b125a 0x574125417b960a 0x5ec2ff83011402 0x24b403a8119160a) (w 0x3e4205840d0156 0x7e00f8067006e 0xbf2053c0f3014d 0x8cc2a740ab8632))) (q (q (w 0x74a08cc95f00b6 0x8cc38f417b88d2 0x1ea20cec95f00b6 0x2aa0e0c7950d56) (w 0x5142dc87890786 0x223400d82ef0002 0x23342ec86030cb6 0x6c03481e309a2)) (q (w 0x5e423681c1111a 0x172431c8281038a 0x224c30386930cfe 0x1adc35e86bf0d82) (w 0xc6c4a140018ac2 0x19ac33f897f07c6 0x1aac31f86430d0e 0x1f5c3c987ed0f4e)))))) (q (q (q (q (q (w 0x438787471002 0x1c7c49d822104ba 0x12c405880cd0a26 0x3cc14f840f013a) (w 0xcdc0ce8105014e 0x2340548461079e 0x5ec185830f00de 0x14bc201859508d2)) (q (w 0x136428884a1077a 0x7fc20f803701f2 0x19c221801f1206 0x622483c90292) (w 0xa7c3dc871901c9 0x12ec13c82470f76 0xf3c19b854d126e 0x267c08c80af1032))) (q (q (w 0x14441de83c90002 0x19c01b80f909b2 0x8841774001803e 0x11b425d85770e3e) (w 0xebc1a08a210616 0x224c33f85c908be 0x158435b86bf0d82 0x845268263028a)) (q (w 0x44c07040a78016 0x29c50580ad07fa 0x265c00580210e1a 0x24c41488a4d1332) (w 0x7c28883bd0002 0x107c033803701f2 0x622484470886 0xf3c0ce80f30cb1)))) (q (q (q (w 0x21c2068ac30322 0x1444481807309b2 0x860008037003e 0x25f2055c11f003d) (w 0x10640ef85b70582 0x28f44de841b0242 0x1b0443a85c90156 0x29c0a285610d6e)) (q (w 0xa400b80f904c6 0x29e41de89970066 0x17144cc803910be 0x2b54005808700ce) (w 0x8440d83c91416 0x401b85110372 0x4dc2cf4001803e 0x8624a8186803f))) (q (q (w 0x23e2019c02d0171 0xa842db403790d6 0x13d43404039821a 0x29e05f871c80cf) (w 0x6f4476833b1079 0x14e2055c4bd09ee 0x3b205cc22b0982 0x119405e40bf8212)) (q (w 0x38623281f6819b 0x3b62cf89cf0b39 0x238a079c48713e1 0x2c32e40f98926) (w 0x1672084c00d0012 0x23f401b411385a2 0x341ed40379332 0x15fc2a085808233))))) (q (q (q (q (w 0x2bc0fc805a823f 0x2632028c24700a2 0x1fd20a4c2230582 0x5ee3fd87ed104a) (w 0x61e228800108ad 0x6462ae886108f5 0xf520cec139030d 0x2b40dcc0270626)) (q (w 0x65c4d341c1936a 0x11bc29c814f03b6 0x71626584b4829f 0x51a0e4c4250f61) (w 0x1f7a08ac1150256 0x2012095c7e50986 0x1c543dd41478df2 0x76e3b687ca83a7))) (q (q (w 0x102a0f1cb130f59 0x118423283011592 0xf3c1e680a9061e 0x1eec20a87b107f6) (w 0xb720fec7710ed6 0x9ac36142038266 0x1f3a0fec1fd0467 0x1ec211bc7d9082a)) (q (w 0x10ac21087bd0002 0x1d9c000877e8503 0x158c41688c8851b 0xd3428284a88523) (w 0xabe15f89048527 0xad609c88430195 0x29e216dc6931019 0x22ac20f8235846a)))) (q (q (q (w 0x3400580090b16 0xbf649a8a1685c3 0xc064f384351245 0xc1617e855d0b89) (w 0x8d219bc81d0b01 0x19da11ac41f0856 0x266447e858b11aa 0x218c006800b0012)) (q (w 0x2c00482350d6a 0x122211ac305001a 0xbe41a94305921a 0xf0421a80ef07ba) (w 0x65401b8a1681df 0xcee0008806806f 0x282a1a9c23514fe 0x286c15f8269110a))) (q (q (w 0x266400588fd04b6 0xdc47c82fd0b8a 0x4644ea876086bb 0x171447c826106ba) (w 0x23f412d82bf05fa 0x266450d82691416 0x11d450b800b006e 0x171427f86c10b92)) (q (w 0xd7601b88f905fa 0x4244b48a8b0231 0x1aa41ae84bb0fa2 0xdc47c84ff0d7a) (w 0x265a08cc2fd0b8a 0x171208cc1190676 0xdc47c82fd04c2 0x1ad443182e08677))))))) (q (q (q (q (q (q (w 0x98408c8a7f0aca 0xbf42e2803711f2 0x266447e867711aa 0x466006800b0012) (w 0x241a98a8b0ce5 0x8d453f800b001a 0xafc12d8a16846b 0x13dc05f88fd1332)) (q (w 0xa411688ed0d76 0x172435e86a9002e 0x224c23781690d82 0x171419d85630d6e) (w 0x8d400a84bd05fa 0x46448784610212 0x23e4005800d0012 0xae42be4009806e))) (q (q (w 0x3639283428017 0x561598a55143d 0x257200bc2b31369 0xd0c4208315083e) (w 0xb7c03b894505fe 0x15ac07d8913079a 0x54020826b0ad2 0x16ec0288a1f0536)) (q (w 0x16402a84df03de 0x169c2d080170566 0x207200ac84911a2 0xe0c1e64017940e) (w 0x21242d3801709d2 0x5600a83fb11a2 0xa60fc815d0049 0xde116825f033d)))) (q (q (q (w 0x2a4123856b079d 0x1b9406789728213 0x23442d0882b0b6a 0x33e00a8011001e) (w 0x234400a82b30211 0x42602c85c0802b 0x167208cc30f0799 0x8d61cd859b0756)) (q (w 0x162a15cc2d90011 0x22107c587041e 0x39e16b82d901ce 0xb8621a86fb13c9) (w 0xbf64f2884f13cd 0x2217fc2690ed1 0x112c22683270042 0x146428b80088677))) (q (q (w 0x1c403780088687 0x1ac3f0406d80da 0xf04170406f8fbe 0xb8627987fa80e3) (w 0xfc21a9c13b125d 0x7e4012435d864e 0xcf6187833c83f3 0x286c03981371619)) (q (w 0x20ac036436184d6 0x11340044087810e 0xa5c09982de86cb 0x13340a7436d8536) (w 0xde616689cc829f 0x23d21c1c243079d 0xab4064438d82ee 0x43c08083f50882))))) (q (q (q (q (w 0x15ac1f543a18132 0x241dec44b1346 0xa6c1b681331226 0xef416f436d852e) (w 0x1a44004407580ea 0x25c04c829900ea 0x744125846700da 0x1d6135836d03d6)) (q (w 0xa6c09983a10011 0x91412381eb052e 0x11a4564407580ea 0x2641fa84671082) (w 0xa5c166891305a6 0x71a0e8c215039e 0x119c1bf805906c6 0x11a41f6802503f2))) (q (q (w 0x92c12383f500ee 0xb3410e891303a2 0x1660e78215052e 0x16602c846100e9) (w 0x28203ac5ab0add 0x28606d80dd011e 0x15cc2b884970b55 0x73e2128678838f)) (q (w 0x166c1c583ab030d 0xfa20e8c5a10b3a 0x24cc00441f9801a 0x29da16fc9a3133e) (w 0xdb616082c30542 0x1e8a1bfc4350e01 0x30c01a43a18986 0x166c09d8598806b)))) (q (q (q (w 0x27604e806c8187 0x1ec21d5c2c50f81 0x29421dec7af0782 0x148c004434d869a) (w 0x271c3cb43c78a42 0x33c582897087b3 0x5143c840cf8dde 0xa0614087ae87b7)) (q (w 0xfb620f83151349 0x9d4067800100e9 0x25341f685d480eb 0x1d624e807487db) (w 0x13a0e3c3fb038d 0x15b21fac653082e 0x10543f044098b42 0x1c043e344118002))) (q (q (w 0x111e05686888887 0x2892224c0010fc1 0x1124550444d86e6 0x1e52224c3d70842) (w 0x1c043754451828a 0x10843ec44578b0e 0x3c065447f8fca 0x3e00781008197)) (q (w 0x1b2008c0110201 0x264036408d811a 0x3f607e806c8133 0x1b2051c0a300d9) (w 0x3dc03640c5818a 0x1b6054806c81ef 0xe4a054c0f71421 0x1dac0e84101826a)))))) (q (q (q (q (q (w 0x136026814e83a3 0x166a0a7c17902f9 0x1b41e941798b42 0x118c232809682fb) (w 0x140416385888727 0x124e1c88710890f 0x105c52f84cd1385 0x17243a286370a7a)) (q (w 0x1b6c36f86af0d52 0x1bdc39785870db2 0x1f1c27c879b045a 0x12c615680ce895b) (w 0x104248832703f1 0x17820fcc3f910d2 0x1f2a193c399040e 0x9ac3d64399882a))) (q (q (w 0x12b413787ac896b 0x10943e183c90f0e 0x9bc25844ad8f9a 0x1f2c25687c10f5a) (w 0x71a1b8c7c306e2 0x1eb41b8876b04d6 0xfec25a857086e3 0x12b42d08398895b)) (q (w 0xdc61b880010f82 0x1b0a1ccc461019d 0x1b21b8c371096a 0x4dc06544ad88d2) (w 0x1194231806c8963 0x9c613886b2896b 0x272a21dc43b0c35 0x42260c8bd0a1a)))) (q (q (q (w 0x3a04dc09b0262 0x153204dc09b0262 0x1e3a1dcc48d0772 0x97c3ca44d78986) (w 0x97c26b44d98f52 0xefa26bc4d90742 0x135c26cc2611622 0x13643d444f58742)) (q (w 0x1f4a26cc4d709ea 0xc2c03444f58986 0x175a280c3d309ef 0x1fa2286c4c309a6) (w 0xcc42a844c38986 0xd0c10881b50042 0x251c53481370012 0x860c48a4f091a))) (q (q (w 0x6d625d86e304ce 0x382108c4150255 0xd0c244839304a2 0x946371848d036a) (w 0x119412884630069 0x42158146806b 0xf04334812b07c6 0x15d42b283e10d6a)) (q (w 0x7f41df42518162 0x1b8c01a831504a2 0x13d42ba81b509b2 0x7f437140359506) (w 0x13c591806884a3 0xf0c26984d1123a 0xf7431c802d012a 0x51c215841b07c6))))) (q (q (q (q (w 0x27cc00d812b0002 0x1afc334888d0cfe 0x9441df85650d6a 0x15d40da84d90742) (w 0x25618a8a8309ea 0x51c45582bf0e39 0x19a44f9812b0002 0xefc2b086b510c6)) (q (w 0x6d426c82710aea 0xd454184f50aea 0x4aa04ac315012a 0x4cc0a38a41081a) (w 0x95415f813b05b2 0x2a0c27a81b509b2 0x1b8c0fe83bf006a 0xc140a340358aea))) (q (q (w 0x4ee15f82d9049e 0xe5417382230a19 0x76c38082c5087a 0x172435a88630aea) (w 0x21d41bb85770d82 0x410841db8d6e 0xe840ed8147828e 0x13d42ba81b509b2)) (q (w 0x4ec054811b1506 0xd42b286b510c6 0x6d426c81fd077e 0x1b8c24684650aea) (w 0xd0c5118008806b 0x1b8c2468095006a 0x160c2d4403588c6 0x9442ba81470aea)))) (q (q (q (w 0x12ec01a85170772 0x62424440358dc6 0xd40e94095891e 0xd9201ac4c30aea) (w 0x9a44d9411b8896 0x6d620d850c8277 0x6d20edc3210679 0x22c26888cb0d8a)) (q (w 0xd42ae86b510c6 0xf7a01ac575028e 0x22e1e08437016a 0xfec24b88c303a5) (w 0x15d401a83bf0dc6 0x51e1fd88c2806b 0x1a3c1f685670f5d 0x10543d841b58dae))) (q (q (w 0x6d2108c00103a7 0x1dc41fd87bd045e 0x1ed401a81fd0f66 0x107415789ea836b) (w 0x8be120868f0dae 0xd5210ec21d1309 0x23cc3fb425189fa 0xb4c08d42af8ffa)) (q (w 0x3f2169c5990b36 0x11a41ad840f08ce 0x16ac0ad43059096 0x2451a892082b7) (w 0x3f41bc840f136e 0x21a198c469010e 0xc1423482bf10e6 0xd0e27687ee867b)))))))) (q (q (q (q (q (q (q (w 0x8ba198c4670661 0x12d4581422f84d6 0x1b4424887f086ab 0x13c43fb43658ffe) (w 0x1f721bcc7ef0ffa 0x1fc400083a1882a 0x12441bc8ab909e2 0x1fe400087088773)) (q (w 0x12441bc8ab90772 0x1ffc20883788773 0xee61dc84911572 0xe861d084f10e11) (w 0x226a1f0c6d10fe1 0xee42d083ed87f6 0x48c2bf441186ca 0xee42d081238af6))) (q (q (w 0x541cd443786ca 0x10dc0c3841102f2 0xee42d080c3124a 0x2ae21b2c36509de) (w 0x1ed21b2c3650922 0xe6e1b284f3028e 0x1edc0a3c365028d 0xe821cdc39b0773)) (q (w 0xee41cd83e10002 0x8d41fc81868743 0x15bc061801504d6 0x16842b684ef124a) (w 0xf841d0836506f2 0x3821d0c39b0772 0xee6232846300da 0x19f2208c06d048d)))) (q (q (q (w 0xe6c3de44379166 0xe6c1fd84088737 0x51e0a383650f76 0x32204c0e714f9) (w 0x96c12a84850ad6 0x10f41c98b02887b 0x9c4020859b0b3e 0x9c61d084ef06ca)) (q (w 0x24192824f0d85 0xd9413882d705b2 0x15d41b2815b0742 0x74c0a3415b828e) (w 0x51e0ad839b0002 0x51c13a86c30741 0x1a1c49385b2828f 0x14e44b586a7053e))) (q (q (w 0x1ef412f8145097a 0x1ffc3d587f9028e 0x1e5c19587ab0e82 0x56c1ff81c082b7) (w 0x76413d86e082b7 0x188c3308351000a 0xd242ee804f0762 0x20f41148afd0a6e)) (q (w 0x224c34a86a51076 0xf34185846d0d06 0x106403a87ab07f6 0x51c20a87e70836) (w 0x201425f877f0e2e 0x1d63fc87ff02b6 0xa5c16782cd0011 0xe0c036824a82b7))))) (q (q (q (q (w 0x97c06d41c188d2 0xab403a41d3828a 0x1ef413581c70ed6 0x11840fe807483b3) (w 0x7f40fc407583b2 0x143c163833483b3 0xec403342298e8a 0x9c62d684b280cf)) (q (w 0xbd213ac23d0b95 0x1bd41d980b907ea 0x12f43bf871707c2 0xb3e35487f90ffe) (w 0xc7e18f87510619 0x1cb44f98375099e 0xb3c23a89870fb6 0x1af435a86970cd2))) (q (q (w 0x1f9c2ae80670d6e 0xc2c3fc88030ffe 0x200c49e88b9158a 0x2012138c2710b5a) (w 0x200a167c27111ee 0x11642674325918e 0x193c01e830d0d76 0x27e406e85d90b9e)) (q (w 0x98c0a287db013e 0x1e043cb898707a6 0x106c185877f0e2e 0x1adc43a88050832) (w 0x1ad433486bd0d52 0xc942ae86bf111a 0x1ffc13882cf1006 0x105c059814e84e3)))) (q (q (q (w 0x924233806c829f 0xbdc2ac42cf82e6 0xc96000873685ef 0xf5219ac4990efd) (w 0x9bc3de43518616 0x2b3c094407580ea 0x221c2144129900a 0x92c14f83658abe)) (q (w 0x157c42e81a68707 0xe8606e87528737 0x10a21c1c2610705 0x9a43ad43b1853e) (w 0x3743a983b1048a 0x1afc360888d0b92 0x27c03e807f0aba 0x1dda1c1c2610706))) (q (q (w 0x14ea1d8c38304ee 0x20404183e1897a 0x1a9c2fd862a87ff 0x1d4c04f807d00fe) (w 0x51c1ff43b18762 0x10c02e85d70a5e 0x114030804700be 0xffc0fe877287ff)) (q (w 0x1ddc23083b107ff 0x1aa41ff43b18706 0x97414f84290c82 0x1ddc1d882490496) (w 0x1d4a1c1c4610706 0xec612e86b304be 0x1dac3b9814707c1 0x224c35388c90ef6)))))) (q (q (q (q (q (w 0x20c0d386170c32 0x10c02e85d70102 0x114030804700be 0x11841c181650762) (w 0x594130839a8763 0xe0e1d887770706 0x27c06984010ea5 0x9ac42382490162)) (q (w 0x6940b281770eb6 0x20403e807f034e 0x20631f86190bf6 0x5d403b821302b5) (w 0x1d6c2d989ab02b2 0xa7c15282bf0ebe 0x65404084291382 0x2c443a940818706))) (q (q (w 0xa32040c08104be 0x246c19a8583082a 0x18402180470706 0x1dcc02e805f008a) (w 0x24644d540818102 0x1abc45881770eb6 0x264c35188630d4e 0x1dec3b5877309f2)) (q (w 0x11c1c1891b0102 0x17c02280610086 0xfb43ad40d380ba 0x1dec069877f0b42) (w 0x9a41d040818102 0x22341258245013e 0x157c1b286bf053e 0x1ddc130807d00fe)))) (q (q (q (w 0x9840d381650102 0x13fa069c0810eee 0x2043bb887d0d7a 0x204069875a8103) (w 0x34e35c845e8103 0x80c20641a58856 0x117c3b3841f010e 0x1afc431867f10e2)) (q (w 0x10743b7855d0d6a 0x1fc04186d30d26 0x5dc17f82bf0b06 0x246c12e863d030a) (w 0x98c3a988e70312 0x11c04087570eb6 0x17c02280610086 0x6943b1408780ba))) (q (q (w 0x21e03f8083010e 0x1fc041842101a5 0x259a041c087051a 0xbfc47382d71512) (w 0x98c3a980830ec6 0x20e3ad80870efe 0x2c44e089c501b5 0x29cc0c282bf10d6)) (q (w 0x1d5c03e807f0012 0x36a043c0830102 0x20c2b040d3912e 0xbcc0b58470830b) (w 0x18bc23d831d000a 0x17cc2fa81770c16 0x246c1eb80bb10d6 0x2043ab80b11142))))) (q (q (q (q (w 0x1140308043008e 0x11ea05dc05d00be 0xc34002831902fe 0x1844316816508e2) (w 0x27c2f685f10492 0x1a4c44680dd0142 0x1adc35e86bf1126 0x11c03f80430aca)) (q (w 0x20c040807d00be 0x293c035877282d7 0x92404385d702ca 0x228409b84610726) (w 0x10c022818914fa 0x18402f805d008e 0x1d4c040875704ce 0x36c04780ba810f))) (q (q (w 0x224c349888d01ba 0x1adc35e86bf0ec6 0x21c48d856502d6 0x11c03f8043008a) (w 0x1f4030805f00ba 0x2043ab82670106 0xa7c09d40438ea6 0x61436085c90852)) (q (w 0x10e3ad80430106 0x2043ab826f0eb5 0xf2021c0430eee 0x6602180191312) (w 0x1163f0876b0fc5 0xa644a4846701ed 0xe4c123404785aa 0x245202ec2671142)))) (q (q (q (w 0xf04017802d0062 0xc41f1405f8e6e 0x43a7842b005a 0x1c04198837080c3) (w 0x1b64445873f0e56 0x184336866b0d26 0x1d3c01780310856 0xc40c840618002)) (q (w 0x18403ec747005e 0x10543a5405f80be 0x18600085a10e6e 0x5436d89090e5d) (w 0x13e4458874b0d26 0x1843a7802f0932 0x28a4182873e80ff 0xafc20f84250e6e))) (q (q (w 0x24242c4858706e2 0x11f434786930db6 0x1dac3a5802f0062 0xafc062887e8103) (w 0x1cdc212858b0e56 0x1ccc2348467067a 0xbec461408380be 0x107c39b83f90e56)) (q (w 0x20c39787011152 0x1ccc23a86930db6 0x1cfc23d874f00be 0x1fc3a180810a06) (w 0x1843a7802f0062 0x514069406180fa 0x46a03fc02b005a 0xfe444d40818d3e))))))) (q (q (q (q (q (q (w 0x18402f87330e56 0x105439b405f80fa 0x1d2c29785ab0002 0x1840fe874280c3) (w 0x1cea030c05f0e76 0x1cec0fc805f04ee 0x1ce4030876b00be 0x1d3a030c05f0e76)) (q (w 0x9bc393407d864a 0xb413b872303a6 0x17dc02f873b0056 0x277c215807c8107) (w 0xb6016803107c6 0x1cca018c0830e55 0xc43348061005a 0x1c8c131807e8063))) (q (q (w 0x1f603f872280c3 0x157435a86690059 0xc43a380c10e66 0x2284018874700c2) (w 0x111a016c05f0e76 0x1af443e81a302ca 0x1d1c017802b0abe 0xb439382610062)) (q (w 0x98403e80310e8e 0xc43a3802d0e4e 0x7ac4e9402b8e56 0x95c2588252805b) (w 0x5e00b8646805f 0x16da018c0431199 0x10c2ec405f8086 0x13e021804e80c3)))) (q (q (q (w 0x19203ec0430bb9 0x16fa032c02b0086 0x178203fc02b0086 0x1792041c0430056) (w 0x204a043c02b0086 0x208a047c02b0086 0xac2dc40bb8056 0xac021897c81a7)) (q (w 0x5ae015872081ef 0x20820c2c0431029 0xac35041918086 0xac10641a38086) (w 0x10c48e41a58086 0xac08341a78056 0x74e02185bc820f 0x80e01580430c69))) (q (q (w 0x3a6015804301d1 0x7c6021802b03e1 0x6c209fc02b027d 0x13520d8c02b0086) (w 0xac199420d8086 0xce021803284df 0x269a05fc02b017d 0xac077428d8086)) (q (w 0x10c0e240ef8086 0xb56015836c838b 0x13201cc0430071 0xac249404d8086) (w 0xac19342fb8086 0xac1a643058086 0x10c1fa431d8086 0xac0218250864b))))) (q (q (q (q (w 0x10e021814e8057 0xc20a7c0830061 0x105c03042518176 0x1f8a193c407020e) (w 0x1f5c57b84210002 0x9540bb858e8667 0xbc4036433584ae 0x51c17087f4867b)) (q (w 0xd3650f87c085c3 0x2ea1b2c3fd07a9 0xbba05bc083016e 0x2c742b2436d85aa) (w 0xae616b82b88707 0x107c212840b0fc5 0xe8627083ba8737 0x61c00488890b39))) (q (q (w 0xeee22487d48763 0x22b21eac06d079d 0x228a0a8c2d102a2 0x112c51843e182de) (w 0xec44ce80c287eb 0x30e0e885a10ed6 0xae42c985950759 0x1b41b08a3883a3)) (q (w 0xeb60628a1a86c3 0x6ee0de81bb0639 0x61e03b8073030d 0x2fa1d8cb110f15) (w 0x1724476853d099a 0x242436d86df0d52 0x8cc3ee84f90452 0xcac3cf822d0dfe)))) (q (q (q (w 0x1d41d583710f62 0x1e7c12f83b0817f 0x5405f42338656 0x16ac39e40bf8466) (w 0x1f9424c87dd0467 0x2fe03a852f017e 0x7f419582ad0f61 0x1ec2156c0bf0fc2)) (q (w 0xab43ef422f845e 0x1f840fe87dd045e 0x156c05f80450fca 0x106c0a7404580ea) (w 0x2fe21784310832 0x16942ad892b0ad9 0x1ec2117c497008a 0x23b4352824104d6))) (q (q (w 0xcac3cf87df028e 0xab611787e10992 0x252404c81cb12c9 0x263415f8299052e) (w 0x1ab414f85c908ce 0x29ec47684e706e2 0x7041224099845a 0x119c14f846f02ca)) (q (w 0x72e25b85788383 0x167c15a887f0f61 0x1a2c2e4898d057e 0xa941b880590382) (w 0x13bc49581cb053e 0x13242ad878b0132 0x1f841168045055a 0x2c44195879f045e)))))) (q (q (q (q (q (w 0x16446c87e480b3 0x13740134099808a 0x15fc02c87e50132 0x11402c87e50b42) (w 0x1aac2fe878a8133 0x1ab42e4857f053e 0x1f7c0a384bd0a72 0x1f942d0822d0132)) (q (w 0x11411787e100b2 0x1f8a022c32b0f3e 0x39202cc0450aba 0xbd204cc2a903be) (w 0x13c437883b3064a 0x8be03e86288383 0x5942af882d08e5 0xad605e8256855b))) (q (q (w 0x2dc325426d84da 0x231c2f58375061a 0x26a05bc55d0d7a 0x12442e343258222) (w 0x1d3407187948757 0x5942d98249053e 0x1ab434385c908de 0x1fdc55a89690d4e)) (q (w 0x1fbc3fe849d0f52 0xfb42b484970922 0x5640ba40e38756 0xdc4141819882b3) (w 0x23ac2e5846f057e 0x209425581771356 0x1a1c35786970b92 0x1a9c35286a30d5a)))) (q (q (q (w 0x1fdc0a38ab512d2 0x38c3ec83c10756 0x11411683ed0ad2 0x1ff424e87a90002) (w 0x1eec24887ef092e 0xfec46187ba81c7 0x2e40e040e381c6 0x38c15b87ba8333)) (q (w 0x706041888e81c7 0x1eec1fd834501c5 0xca454083f081c7 0x22141c2b90493) (w 0x149429380f381e6 0xadc141859e856f 0xade441811a8507 0x119423180a301c1))) (q (q (w 0x10ec21c80828147 0x4f416483ee81c3 0xca60328628827b 0xae21a2c5230235) (w 0x145443b8095074e 0x2c1c41743ab922e 0xece20a87ba8763 0x8ca1f6c1fd0f6d)) (q (w 0x14bc108c5750422 0x2a7c382423387da 0x1e1400a83ef83c6 0xa0419587991622) (w 0x8cc3dd87bd07da 0x2c441f787848467 0x543de832b0f32 0xfe62d0873c87df))))) (q (q (q (q (w 0x14bc11982110f76 0x7f458881f907da 0x84605f898e83f3 0xfec23384ad079d) (w 0x15d437481b50467 0x5a0dac1f90f66 0x33c1fd83cd0626 0xfba00bc1b50f76)) (q (w 0x1edc2c180170392 0x5e0da87bb0ed6 0x5449e82350185 0x5c3de81f90b42) (w 0x5c3de85a10246 0x1ef400087b10766 0x2a2c1d94017802e 0xc7a061c0010f62))) (q (q (w 0x235c1798375016e 0x15740a986b71126 0x172c4bd806b00ce 0x27cc4ef87b50de6) (w 0x1ee400087b10cd2 0xef43d787b7002e 0x1f72035c0c30002 0x1e2a05bc7f10002)) (q (w 0x20bc15c40c3828a 0xc9414b412393c2 0x6d626082fa82a7 0x2b413981650a01) (w 0x1f8c131878b0393 0x9843cf41f9808a 0x1143f181f983f2 0xbee43d83d4846b)))) (q (q (q (w 0xece022855f0fc5 0xa721dec4d100bd 0xf52192c15b064a 0x137403743ed8232) (w 0x99c56f805102ca 0x14615980450fc6 0x159435e86a90f05 0x25dc098825504ba)) (q (w 0x13bc0c4818d0f3e 0x1f84168851f0fbe 0x289c29280090a2a 0xfbe02287e313b6) (w 0x4c445682b30b5d 0x145400483ef04b6 0xb4408989db0a4a 0x1d321f7c045144e))) (q (q (w 0x1e2c3a4888505aa 0x2453e80a70f3e 0x13bc29285270572 0x1aa402287e30dfe) (w 0x29e36085c90d7a 0xa7c56f816500dd 0x51452f82e90f3e 0xffe02287e30a5e)) (q (w 0x1e2c13480cd04ad 0x29c2cf82bf07fe 0xfbc3e086c10b92 0x3361d9846308c2) (w 0x1e2c231846504d9 0x984131879f0803 0x33602287e3019a 0x237c214c4610fbd))))))))) (q (q (q (q (q (q (q (q (w 0xa941d986b710ea 0x245c215c7e5046a 0xfbc3e080cd0fc2 0x26f4230812a819b) (w 0xfbc3e088750fca 0x10e602287e310de 0x93c0b288db106d 0x17242cf819f057e)) (q (w 0x1af436080a710fa 0x245c3f0822d0766 0x1f0402287e30872 0x6243cf817707de) (w 0x6243cf8261019a 0x29e02287e3019a 0x33602282610fc5 0x1e7c0c482630801))) (q (q (w 0x33602287e3019a 0x67a127c4630569 0x20dc116829f0a66 0x93c0bb81890f3e) (w 0x17241ff878b04d2 0xecc35e86c110fa 0x2a2c23087e108ca 0x1143f180cd057e)) (q (w 0xad60c483b8833f 0x74a1f7c5a310ed 0xdcc17781b3021a 0x21f433f85c9006e) (w 0x8b435e86bf0d82 0x1bfc1f787e10766 0x3342ba80a7083e 0x6243cf8177033e)))) (q (q (q (w 0xad4134878b028a 0x17241b6845e806f 0x221435f86c10cfe 0x2a2c3f083b3045a) (w 0x9a43c58145006e 0x1bfc0c4879f056a 0x1f8c06680a7083e 0xf0c18f4037808a)) (q (w 0xf8c1c38a0f0a8a 0x1f7c449866907be 0x1adc35a80b1033a 0x1f841d9825b08c2) (w 0x1f3c20f84751516 0x1f8c06680a7056e 0xde01b819f008a 0x79445640cd8856))) (q (q (w 0xa4414f816512c2 0x158435b887511be 0x29c01b87e5046a 0x3343e080450fc6) (w 0x44400740378852 0x29e1ba830c801f 0x27c05688cf0f15 0x1460288848819b)) (q (w 0x274c50680470201 0x26a4456805103d6 0xde01b8a8b0566 0xa7c16a88e90a7d) (w 0x11e11688850e9a 0x111c05682690d91 0x1bfc3cf80470f16 0x11c2028c0450fc6))))) (q (q (q (q (w 0x111c056816511ca 0x5f6233817c8203 0x574238806f0616 0x1be02287e302ca) (w 0xa7c06689e305d1 0x51403782451146 0x14413381010f16 0x17243d880370f82)) (q (w 0x1b0444986a9111a 0x157c35b86bd0d7e 0x1f8c3f38a8b0fc2 0x1143f181f9008a) (w 0x9e416889b8806f 0x2b406681950162 0x7843e083d3051a 0x23244de85790616))) (q (q (w 0x21d4120888d08da 0x1adc35f841b1126 0x1f9c37f80590832 0x5343f28235008a) (w 0xdc234812b0fbe 0x1dd413980c280a3 0x11b4238857702ca 0x1adc4498195046a)) (q (w 0x189c02c86c10b92 0x1bfc20d841900be 0x224c23684c909a6 0x62037c0590d6e) (w 0x1e2c0a280dd0132 0xc2c1e9809f015a 0x8d420d841900de 0x172435f888d032a)))) (q (q (q (w 0x1143f180590d82 0xc32037c0370fca 0x193c0b2824b067a 0x15dc03088e108da) (w 0x1bfc14f82ab0832 0x26435b889300a2 0x157c36085c9028a 0x1f9402287e3046a)) (q (w 0x1c7c0be40c3806e 0x1f84110851107da 0x1d3435584bb0256 0x1f9c3c580c301ca) (w 0x157c36085c900a2 0x1f9411a806f0f3e 0xf2402287e3006e 0x21b450a8700806f))) (q (q (w 0x15140184051858a 0x2424176830500df 0x1b0444988630b92 0x116c2b086b70d6a) (w 0xa8416286ff0862 0x1143f180510546 0x1f8c01b82c510ca 0x11ec3ee40c3808a)) (q (w 0xfc44508177062a 0x107c39680c111ce 0x1ad434988630e02 0x1e2c02c85830d7a) (w 0x98413187b10f3e 0xdc02287e30186 0x77431988f080b3 0x172417682e9060a)))))) (q (q (q (q (q (w 0x98c2ba85610d82 0x30e0a280450fc6 0x17241768207017d 0x158450a86c10552) (w 0x1f8c13180370dfe 0x1f92066c145008a 0x162c2c480cd0186 0x1b141e4878b00b2)) (q (w 0x4c450640c3806e 0x2832066c24704aa 0xacc506896101fe 0x1ec40668267005a) (w 0x1f04440834d0566 0x37606182bf00b2 0x84c0ba84b50059 0x33412d826712a2))) (q (q (w 0x22041a682b30f62 0x23fc15f80590f82 0x1643e0888101ba 0x218c06182bf0792) (w 0x106c1b98030805b 0x26404180bf00b3 0x1b0433f85c91132 0xb43f285610d7e)) (q (w 0x218c36280c3058e 0x1f8c13180370dfe 0xf243c58145008a 0xf243c5826310b2) (w 0xdba016c0450fc6 0xde0bf8155000a 0x1ba022c05f1189 0x104c030406f9306)))) (q (q (q (w 0x108c2a2814e8133 0x34c1a78407084e 0x172c142823f017f 0xba41518099020e) (w 0x224c35a81450292 0x1b042e486b70c12 0x262061c6bd03ce 0x1adc3048893017e)) (q (w 0x2fe22d84068133 0x3361a7834b04a1 0x2fc17682230131 0xa8c13e8285019a) (w 0x1b042e486b70c12 0x26611f86bd03ce 0x1f2205fc0751005 0x5407140d386e2))) (q (q (w 0x37620a802c802b 0x40e34015802a 0xcc41358015019e 0x38a00ac017002a) (w 0x406e40e5882a 0x56410d817881bb 0x26ac05f85b301c6 0xafc162829f054a)) (q (w 0xdc42ad8a5f0d56 0x286a07fc22d002a 0x5a080c1f706c2 0x1684072410786aa) (w 0x51c50280bf01cb 0x1b6408380f903fa 0xb42ad89df0cd6 0x5c450835481f3))))) (q (q (q (q (w 0x3e623080f90162 0x51c07186c7036d 0x541b880cf156a 0xf5c230800100ea) (w 0x16aa07cc1fd01f2 0x38c39e81fd01ba 0x16342308146820f 0x297c396863b10c6)) (q (w 0xb1413b87890732 0x1f5400a83710b06 0xcac3ce81070ed6 0x6ec25440f981f2) (w 0xfe405f412b8956 0x764083855b01f2 0x104c19340f984ee 0x4c625683d2820f))) (q (q (w 0x40207fc91101fd 0x4dc22a89a50196 0xc5442389ab1556 0x1abc23c847702ee) (w 0x1d421284570db2 0x9ac20180f9002a 0x125c0728233028e 0xcac1fd889b1186)) (q (w 0x9ac00b4075802e 0x8cc00080cf038e 0x32c03a802c8197 0x1fac07f898080eb) (w 0x8cc3f4876b028e 0x1faa065c0f90f42 0x72c11681c70ee2 0x32c0718035054a)))) (q (q (q (w 0x8cc00a83710f42 0x1e34195826b01f2 0x5600b80f900ea 0x5200bc0010059) (w 0x3a408340159622 0x32e15b828280eb 0x252067c01504e1 0xf405040958a2a)) (q (w 0x199433385ef0ba6 0x19fc097845f076a 0x105c2098669111a 0x11fc2b086b50d7e) (w 0x401683c108a2 0x14bc3ca82630fb2 0xf600a8801032a 0x2baa050c4510899))) (q (q (w 0x97414440e3802a 0x13bc400825504b6 0x3c14e40e5802a 0x3a654b800f852e) (w 0x25dc0ea80550135 0x38c0f4855080ab 0x2a44ed8a4d073a 0x5d424084630906)) (q (w 0x26e168825b02c2 0xa5c1218a450561 0x26c168825512b6 0x276c2a081128153) (w 0x57c007829d026a 0x404d84e50152 0x1fba007c2d104b6 0x99c12a409b81ca))))))) (q (q (q (q (q (q (w 0x54a007c00f05a2 0x3a202ac97700aa 0x3c000805502c6 0x61c4ed400f85a2) (w 0x1dc1688325042e 0x200202ac00f0002 0xf9408c40a98e52 0x7344ed8055018a)) (q (w 0xb440008325042e 0x4202ac00f00ee 0xa5c14e846b0222 0x96c0528213031e) (w 0x4007807300aa 0x542d7400f85a2 0x46c39887d88023 0x156000802d083e))) (q (q (w 0x29600a8a650f71 0x2a2072c3f3079d 0x133c0d340e9802a 0x119c1f983d481f3) (w 0x10543f740ff88d2 0x494029820c8203 0x255c04981a50346 0x27cc4ef82610632)) (q (w 0x224c3d484170826 0x1af4349887d0d6e 0x10cc1e086c10b92 0x10542ae86b50cd2) (w 0x1adc44988b7046e 0xb408084a10aba 0x5400080a90002 0x14c20a803c80a7)))) (q (q (q (w 0x17e407f84610a5e 0x3a40e48001005a 0x118407f852f00a6 0x127a000c0010bf2) (w 0x543f64053802a 0x3a600a87928153 0x200207fc0150fad 0x543fd4101802a)) (q (w 0x46600a87b88227 0x16b20a3c0150fe9 0x543874149802a 0x55600a87a682a7) (w 0x23ea0aec01504f1 0x5441a415f802a 0x5e600a8abc82c7 0x3b20bec015077d))) (q (q (w 0x540bd40ed802a 0x5fe00a81ec82f7 0xcca0c7c0150735 0x5406c419f802a) (w 0x117c4f482ee802b 0xb206cc14504c6 0x298c0a341a38816 0x39e24a80e68377)) (q (w 0x10220e3c3f303b5 0x157408041c9892a 0x7600e828c8397 0x1320e6c5a30761) (w 0xd6c01640498092 0x7561ab802c809b 0xb20ecc4410059 0x111401641db86be))))) (q (q (q (q (w 0x7961ac802c83bb 0xb207dc0fb0059 0x3f401640f581ea 0x7a6206802c81fb) (w 0x113a016c40f0059 0x100c08141ed8806 0x7e620183688207 0xd9a0fec40306c5)) (q (w 0x168c1d542078806 0x2160dd8084841b 0x122119c267059d 0x86417f40498096) (w 0xaec02e404b91ce 0x84126805b09d6 0x262a02ec26708c2 0xb34010805d09c2))) (q (q (w 0xe4c0048555048e 0x94c527813708c6 0x6c2010c46504ae 0x275c549405d882e) (w 0x168c0408122826f 0x1334298806e8103 0x20c32680a708da 0xae27e84fb0056)) (q (w 0x172019c2230065 0x28dc079405d8826 0x1be15b89a10b3e 0x199c12a82690141) (w 0x1d402780b1062e 0x105c02a83dd019a 0x19a413a867f030e 0x167c1e084210c12)))) (q (q (q (w 0x131435b86b50d7e 0x1f2c3ec8713098e 0x157c29785150fee 0x2ad401a84d9011a) (w 0x1bc231846502fa 0x1184007801714fa 0x2f453480a280ab 0x236232846304d2)) (q (w 0x191406182750d69 0xf0401e84d70f52 0x2ad40be80170fb2 0x1c4c00787cb0fee) (w 0x924051c0350f2a 0x165415c82bf011a 0x33620b8030814f 0x15623080a700a9))) (q (q (w 0x8e405181f30275 0x12ec55a8553012a 0x22941d3839d0a4a 0x1e415f82b9114e) (w 0x1e443b8ab480f3 0x11202ac46100aa 0x51420b845f025e 0x1e441e084c7098a)) (q (w 0x6c3f987d50776 0x11c20b81d280f3 0x1e3c042837303be 0x108425e854b0f46) (w 0x19fc35e86a90aea 0x223400d86c10b92 0x1e453085650d7e 0x1afc334888d0cfe)))))) (q (q (q (q (q (w 0xee412e85650d6a 0x29f41f78017011a 0x1be02a846100de 0x2560a384bd0225) (w 0x15423083ef00de 0x734005823880df 0x254005c20d0b46 0x28e25d82b905ae)) (q (w 0x29e15c82b70491 0xec134838d049d 0x1e8c13088850f1e 0x2c42e688a108ca) (w 0x19a420b89df00be 0x157435e86b510fa 0x5c26684cb14c2 0x1c1c05180a7057e))) (q (q (w 0x1bc2308055097a 0x277c01982e68077 0x19a42e480c30bd2 0x1b0411f823d0132) (w 0x15744ab82610d6a 0x1f1c1e080e70f4a 0xec3f9870b0faa 0xe1c00580a3014e)) (q (w 0xafc15c82d705a2 0x12ec00b805500de 0x27c072400b88c2 0xb5c12d80b101ae) (w 0xce473879504c6 0x242cf80c70135 0x4fa01dc11b0572 0xcc0bb885b0a0a)))) (q (q (q (w 0x1afc446867f082e 0x167c26c855d083e 0x1474539879508a2 0x5c0ff82d70096) (w 0x131c3f787130a5e 0x2040be87f7098a 0xce0058001006a 0xcc08d8a310075)) (q (w 0x2c0008081006a 0x31419183f08067 0x167c15c846908ce 0x11a40ba403b8236) (w 0x27c4063825504ce 0xb7c01d83c70b26 0x1e3c44287a28077 0x12f41ed4055897a))) (q (q (w 0x12f43c8406f8a96 0xae2040c1bb04c6 0x26608d859f1462 0x26e1d480c107e1) (w 0x1e9423c819705dd 0x12f44c0806900de 0x1aa434985c9010a 0x2c741c186bd0d82)) (q (w 0xc441e5846b07c2 0x16041c2829f0616 0xe9404d83e90c8e 0x13bc29483a9073e) (w 0x12ec01d80950132 0x4416f403b8236 0x2c01d8085956a 0x90c04e403b8066))))) (q (q (q (q (w 0x7f402b81030b02 0x96c1098a1f0972 0x11a423380c5075a 0x1cc03b80170a46) (w 0x2562039c2d714e6 0x12ec013838500de 0x159435f867f0b02 0xc0c04a8b1d0976)) (q (w 0x12c0c5846b0612 0xf9c0064077883e 0x167c03b825b07ca 0xb5c539804100a6) (w 0x12ec04280730096 0xbbc16a853c801b 0x1b0411686a90b92 0x1c1c3d187c50d7a))) (q (q (w 0x1bc25e80550abe 0xc742574077812a 0xbbc161827f0546 0x172406d819b05da) (w 0x1afc3608697111a 0x159442d84c70d6e 0x1fac3e387a5028a 0x1dc3f9870b0f22)) (q (w 0x96c50f825d0162 0x13bc10d821714da 0x2140398095001a 0x7fc16b804b14e6) (w 0xcc25d80170076 0x19fc03c400d8016 0x1ad435f8669111a 0x1e4404a82630c8a)))) (q (q (q (w 0x128c13a80748067 0x5dc16884790f8e 0xc64058825704aa 0x1a4c33489f313be) (w 0x1af435a82690c12 0x131c2ae80330d6e 0xeec3f583c1098a 0x5c3f9870b0faa)) (q (w 0xce04a800d0016 0x9d420b800700e9 0x1fa43e280930632 0x12f426684cb0ab2) (w 0x277c30484210782 0xb441c3866913e6 0x2c40d082550572 0x1adc35a866913be))) (q (q (w 0x9a42ae8007802e 0x2042b2403b812a 0xc640214073812a 0x1fa43c78125025e) (w 0x1334265805500de 0x277c4f9801b097a 0x223433f825d04ce 0x1afc00386930cd2)) (q (w 0xec03986bd0d6a 0x2540198a610782 0x1e005800d002e 0x11e2019c6750fed) (w 0x4fc28380bb02ae 0xf0418d83190ab2 0xee21084170062 0x131c01d86750fdd)))))))) (q (q (q (q (q (q (w 0x27cc0598033098a 0x14bc25d801713be 0x19a435e86930d6e 0x157435f867f0d6a) (w 0xcc33a87948067 0x1adc44988b70976 0xd42019c0350aba 0x2b40b2806907fa)) (q (w 0x1f62019c033088e 0xce01a80331516 0xee04a8a8b02f9 0xa3a021c6d71151) (w 0x23c07584070aae 0x1294251841700be 0x181c21285090a16 0x7e41d040558c12))) (q (q (w 0x3ac0478387004e 0x41c2c0805f05e2 0x6f40df841700ea 0x5f404a84bb095e) (w 0x131c02a86970c12 0x10940a98147098a 0x15601d80bf058a 0x10142c0829f0515)) (q (w 0x12ec3038055094e 0x2fc162817d028e 0xec05f80430076 0x10c03d80d28087) (w 0x80c066404382fa 0x50c0a0814e80ab 0x1be159813a80d3 0x2042039c37b0c8d)))) (q (q (q (w 0x2341dc80e904ba 0x46436f85c91142 0x63c06982c50b16 0x1cc016811113f6) (w 0x2fc2c0829f07a6 0x24b419c81e880eb 0x2b6c016407792e6 0x12d403a40798346)) (q (w 0x464121825480eb 0x45c56189fb0266 0x55424d855080f7 0x19e412f8221075e) (w 0x3a40a2881105d6 0x17240c3852d07fa 0x51c05489eb0dbe 0x20620f80bf058a))) (q (q (w 0x204412e83350149 0x2041fb83e501d2 0x1ec0f4841f0746 0xa7c03c8077079a) (w 0x27ac36f85c9002a 0x34c16281470152 0x4d445d4077817e 0xf4c03981a3005a)) (q (w 0x1604424807500ee 0xec04a84bb0086 0x3141ae403b82fa 0x22021c46508c6) (w 0x1752039c1dd03b2 0x1894257836f05f2 0xd240d14075811e 0x119c23480fc80ef))))) (q (q (q (q (w 0x11a4233841080f7 0x21652e806c8103 0x1522046c1db0345 0x7ec0d181e91062) (w 0x107c0a4857b0afe 0x45c2c040958b06 0x11aa04cc05b079e 0x16542c881810676)) (q (w 0x70c235409b8236 0x46c118833b0136 0xc2c413409b8b22 0x9741a3800d0147) (w 0x5c4365804102c6 0xfd411d80ad004e 0xfa419080971336 0x168c02983f307d6))) (q (q (w 0x9fc06940a7902e 0x3a43768a5f0d56 0x2b401380c7107a 0x1ab408c86970b92) (w 0x13c4476822d0d4a 0x51c01d80a902aa 0x266c1fa80a70226 0xc8404b85a3102e)) (q (w 0x29e1f983eb07d2 0x2b7c064838b003d 0x29c0b683c9004e 0xfac1f48321012e) (w 0x266c2d183f3102e 0xcfc0d78244803f 0x9c0b981c70642 0x25e4cd83f30136)))) (q (q (q (w 0x71c03680270d95 0x8ec04b805302be 0x26204bc3f51336 0x25c00f409989d2) (w 0x26401381730496 0x23a04bc3f31336 0x109444a4099884e 0x29e09382e48137)) (q (w 0x3060f1828110a5 0x52061c3c90149 0x43c0f588a1066e 0x287c123824511fe) (w 0x34c159806f0532 0xc0417e82bf058a 0x22440a4406f87ae 0x15fc2c080af018f))) (q (q (w 0xbe0c1802e8193 0x3361238ae707a5 0x640a384f10171 0xdcc03680d508ce) (w 0x1aa4300867b082e 0x51433686710cd6 0x3fc017819f13be 0x5c1e480e9032a)) (q (w 0x7240548a8b0226 0x16c4cd80cd013e 0x6621680cd015e 0xe8403c814911a1) (w 0xbc036806f03ca 0x2bc02d899b01fe 0x2fc21683c9019a 0x1be12e80c30032)))))) (q (q (q (q (w 0x2b409d83fd0371 0x55412f80e90173 0xae2037c0c300de 0xebc0e780bf076e) (w 0xc240a38079070a 0x95c0c1806d08ce 0x228405480d104aa 0x974159806f0162)) (q (w 0x30c074825f02aa 0x1a3c34b812a81a3 0x3fc05a817b082e 0x54c12b81771336) (w 0x44c27880e90162 0x1e406ac1470152 0x12ec011837d103a 0x55403780b11142))) (q (q (w 0x97406180e904be 0x8e15980d300ae 0x3441e588af05f5 0x1bc058825d0046) (w 0x30c074825f02aa 0x3460a4857e8047 0x15fc12a830703a1 0xdf4448838101a2)) (q (w 0x2142c080db80ae 0x55403780b10046 0x97406180e904be 0x91a011c25d019a) (w 0x8c013805b015e 0x3a412f8155085a 0x8e1e480c304ba 0x2bc02d81731639)))) (q (q (w 0x9c09d8247048a 0x1be01180c304ba 0x111c056825d0d91 0xc4c1b240e78186) (w 0x40e13087aa81e7 0x9843ce84db0f35 0x37c0d5826c820f 0xc4405e809d022a)) (q (w 0x4ec073816f07a6 0x30c12e8447015a 0xb1417e40bd80de 0x98c3c387890f2e) (w 0x1bf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(0,17114734827),(3,0xff07803a816e06d),(4,13825851550),(5,0x7f839c16e06d),(6,0x7f835c16e06d),(7,0xff07e03a81760b7),(8,17249042672),(10,0xea07301fc0f006f),(11,2089050),(12,0x3fc1fa0b805b82a40f0016),(13,0x8c0260070005),(14,0x9802c014009404401c),(15,0x8083fc1fa0ea06f035c15a095),(16,0xf107382e016e0a6),(17,16979525689),(18,94569275629730),(19,16980213949),(20,15906177189),(21,0x1640b001c40de06702f010803c004),(22,13557252186),(23,0x1ac0b805b82a4146098),(24,0x18402600b0038004),(25,0x7f83c41d40e606b02dc0f206d),(26,15704498285),(27,0x2d414a09301b80d605a02700b8050027),(28,0x18902600f4076004),(29,15704457325),(30,0x3fc1f80f106b02a413007c),(31,0xe60500198050018),(32,11275534473),(33,0x7383781ae0b7),(34,0x1c00a204e02600b0038004),(35,0x1700a003f40f207101d80a4032004),(36,0x2e016403881b805a027),(37,0x6b82dc15e099),(38,0x75833419605a),(39,0x19902600b0038004),(40,0x7f03c80f0076038),(41,0x7803a41cc0a8),(42,0x3f81bc0d605b02600b003c004),(44,0x6102c007d02f00b0040004),(45,13691617436),(46,0xe205b02700c403c004),(47,0x18902600b0038004),(48,0x18c02600b0038004),(49,0xb00540280130038017809803e01e00b0050020),(50,0xca813805c01e),(51,66528037658703),(52,0x9c04c01700b0042004),(53,0x19d07f83a81ac0b6),(54,13020446869),(55,16980213817),(56,0x7f02d815c08c03e),(57,0x6f835c15c05a),(58,0x5a82cc07f03701ac0ce05a02700b805401e),(59,14898905163),(60,0x6502e812a05a),(61,0x7582ec13605a),(62,0x19502600b0038004),(63,0xcc813805c01e),(64,15772123320),(65,0xc2813805c01e),(66,0xc205e02e0152095),(67,0xc6013805c01e),(68,0x17e03f81c40d603b),(69,0x15602d815c03e019),(70,0x75837819e05a),(71,0xc4013805c01e),(72,0x11a02d0070036017),(74,0xfd07801fc0be05a),(75,0x10107f83f41e00ea073035c16c0a9),(76,0x18802f816c09c02e),(77,0x7f03c81b80b6038),(78,0xc2051026812c094),(80,0xb005401f809803e01c00bc04e),(81,0x6281e40d8038),(82,12215058489),(83,0x15602b814807e01f),(84,15436021862),(85,0x7103580ec05e029),(91,0x7301f80cc05a),(92,16980041881),(93,0x1850210088024004),(94,16979796025),(95,17046683768),(96,0x1fc0d605d02d80fe079),(97,1491001),(98,0xd706102dc144097),(99,0x10107f03f41da09c),(100,0x7f03f4178095),(101,0x7f839c1ae0b7),(102,16980050068),(103,17047617662),(104,0x7f03f41e00bc),(105,12483231802),(106,0x7803a81cc0cd05c02dc130078036016c076017),(108,0x2c014007883b81d80e803c8178078019),(109,0x7e83b419a0c305e02e016e096),(110,2089085),(111,0x7f035817409803c816c072016),(112,0x30a17e03f819c0b602e),(113,0xff07e03c01dc0be),(114,1761428),(116,10201530392),(118,0xff07e03ac1bc0be),(119,0x15a0ab05280fe06a02d815c09c04c01f80e805c012),(120,0x7f02600fc021),(121,13758570644),(122,0x5d827413605a),(123,0x18802f815c07e02e),(124,0x15602f015c0980450148094038012),(125,0x5d827c13605a),(126,0xc205d828813605a),(127,14362280022),(128,16912449656),(129,0xfe05401f80f2039),(131,0x1ac0ba05401fc0f2039),(132,16979959956),(133,0xca05000e003c01c00b005001d),(137,16107110512),(140,1491064),(141,0x7f837c1ae0ae),(142,0xbf01fc04201f),(143,0x7e83c41de0bc),(144,0x28007d01f00ec070019),(148,0x5981fc0fc07503980f8046),(150,0x17e0bc04e8268130094),(151,0x2c015602b814809e020),(152,15772188866),(155,0x59828006b03380f007002f),(158,0x1fc0d606701e00e003e019),(159,0x2c007002f013809802e0160070032004),(163,15704457322),(164,17249059056),(165,10805805208),(168,0x3fc1ac0bc05d82dc14c098),(169,983045),(170,11275272232),(172,0xe605702a014e0a5),(173,0xce05e02ec16e0aa),(174,0x5c82d8150098),(181,0x1c40a202e0160078038004),(188,0xfe07e03c01cc078),(191,0xb60540288130094),(194,0x33815c08e02e0110078024004),(200,0x18802f811c07e02e),(201,0xb303bc0ce026),(204,0x2e016a03881b80d806b033816c08a004),(206,0x6f835819c097),(207,14362280031),(210,0x1660b204a00ce04e026010807002900f0070024004),(211,0x980420148094038012),(214,0x1a103701b00d602a),(216,0x1c409c04c0188078038004),(217,0x14001c00b404a020),(218,0x34217e0b301fc0fa0670160078038004),(219,0x17e06b02e80fe06e),(221,0x7502600d4039),(224,0xe0051027013005c01e),(226,0x18403881b4038004),(228,0x7f839c16e0a9),(229,25234997372),(232,0x4041fe0d0065031817e0b7),(234,0x67833419605a),(241,0x7f02e816c03f),(242,0x66832c18605a),(243,0x1a903580ec05a029),(244,14899429466),(245,11476992165),(246,0x7f037c1ac05b),(248,0x1fc0fa05f02600b8058004),(251,0x5c02a0144094),(256,0x2c80fc07803a80f8044),(257,0x18503f81bc0d601e),(259,0xea066032c18405b),(260,0x12a01d00b0056027),(261,0x17e0b301fc0ce02f),(263,0xbf01fc0bc02f),(264,0x3f81f407602e01600a4032004),(266,0x5e02ec15e09a),(270,0x77833817e097),(275,0xa081fc0ae03e),(276,69825900961833),(279,0x13102600b0038004),(281,0xeb05b82b41520a2),(306,8388976681),(311,0x18502b814c044004),(314,0xce8148076023),(329,0x2d406c035819c0b604f),(330,0x1fc0fc07801f00de06b),(339,0xbe01f407602d),(342,0xa503c81b0088038),(343,0x5a81f80f007501fc0f802a),(344,13691756731),(348,0x7f833817e0b7),(357,0xbf01fc07601f),(361,0x10007f83b81ae0bb),(362,0xe205101f80f4076004),(365,0xd4831c0ce026),(368,0xf007501fc0f006f),(378,21743886405),(379,0xd08114086032),(383,0x6b82f816e099),(390,0xa2013008a042),(404,0x98813805c01e),(407,0x5c01f80f005401f00dc06c),(411,0x7e83ac17809c),(417,0x1fc0fc07803980f806f),(418,0xff07783ac1be0d7),(425,0x6b831817e09f),(441,0xb0017809a020),(444,0x1f80f007503980f806f),(447,0x17e03f816c0ae03b),(453,0xf007783a81cc09f),(455,0xf107582ec15a0a9),(456,27985420365),(457,15503384725),(458,0x17903e80f807001d),(464,0x7e83c419a0ca),(477,0x7803580e005f),(478,0x31207d03680b0038004),(482,0xf007683a81960ac),(484,153),(492,0x1fc0fc0780398130018),(502,1769634),(506,17114521807),(526,0x16603f81ac0ce026),(534,0x7e82dc15a0a9),(537,0x156033816c0ae04f),(539,0x16103881b00a0029),(541,0xbf01fc0b601f),(545,0x2fc0f005d01fc0e005e),(547,12282265753),(552,0x7e02600f8021),(553,0xce02d8130079),(579,0xbf01fc0e202f),(581,0x17903881ac0ce026),(598,15772172437),(602,1892501),(608,0x17e0b301fc0ce04f),(615,0x15602f015c08a043),(621,69827109249083),(635,13221437476),(666,0xb005000e206f02f00f8070020),(673,0xfe07d03601ac0ce03b),(674,2916429),(677,0x7502600d4021),(684,27985068082),(691,0x17e03f81ac0ce057),(710,0x17e03f81b80bc03b),(728,0x17e03f81c40d6057),(737,0x7f035819c0bc026),(740,3547457),(741,27716632626),(749,0x6740bc03e010007c034016),(751,0x19401d00cc044012),(756,0x7901e00ec07001f),(765,3449113),(769,3186971),(770,0xbf01fc0dc05b),(771,3416379),(772,3416411),(774,0x5a81e00e606b01ac0ac04a),(777,3252519),(782,3186987),(783,3219755),(786,3219787),(792,0x1e009803c81c007c03c),(804,0x7f03c81b80ae038),(807,3252549),(815,0x7e83c41d20bc),(820,3383639),(821,3449175),(828,0xfe06b03381780a0020),(831,3514721),(834,0x14001f00f0070019),(838,0x5f82cc0b805b81fc0dc067),(841,3481959),(843,3416427),(852,3481969),(856,0xea05d01f40d403d),(866,25636626463),(869,12617973923),(896,0xbf01fc0bc03b),(898,0x17e05d02d80fe05e),(909,0xfe07d03600ec070019),(922,0xb201ac05a029),(934,0x14003880f0052019),(938,0x26007001e80c405c028),(940,0xbf01fc0ae01f),(942,12348530725),(946,0x5e02500f206c),(954,0xa004c00e003c01c00b0050020),(956,0xbe05c02dc1520a3),(958,12617810073),(1029,0x5b02a00f2039),(1031,66525956866098),(1032,0x28007f01e00ec070019),(1039,3137657),(1044,0x1dc0de068033c194047),(1060,16980476091),(1064,0x2cc156033815c0a404f),(1065,69827109306430),(1066,15503909014),(1069,0x79037019c070026),(1073,3383679),(1075,0xfe079038819c07c038),(1080,0xbf01fc0b603e),(1082,3416445),(1084,69827109249086),(1086,3481897),(1094,3514649),(1096,0x7e83c41da09c),(1097,3416421),(1098,0x7f03c81b80bc038),(1104,0x7382dc152096),(1109,0xbf01fc0ae03e),(1112,0x16603f81c40ce026),(1114,0x16603f81c40ce046),(1115,2916357),(1120,68727597793340),(1123,8121057348),(1125,0xbf01fc0ce04f),(1134,0x28003e01e00e003e019),(1136,8121057316),(1139,0x6b82dc14c099),(1141,0xff05d82e016e0a6),(1143,0x1fc0fc078039817403a),(1147,0xfe07801f80fa06d),(1180,0x7582b01500a5),(1182,17181941995),(1184,0xfe06f82fc1740ae),(1189,69827109437531),(1190,0x17e03f81ac0ce05e),(1191,0x17e03f81ac0ce05b),(1192,0xbe05e02ec14e0a3),(1194,0x15603f816c0ae046),(1195,8120844338),(1197,0xed07502b81560a2),(1203,0x6f035c16e099),(1206,0x17e03f817807601f),(1209,0x75037c1960c5),(1212,0x4e807803b019009c04601a),(1219,1761476),(1224,0x17e03f81c40d603e),(1229,1761485),(1233,0x10007f83ac1ae0cf),(1236,0xff05e02ec16e0aa),(1239,0xbb05c02dc15e0a9),(1240,1761349),(1245,66524614721561),(1246,0xbe01f40d803b),(1263,0xab016c0ae016),(1266,0x17e03f816c0ae03e),(1267,0x15603f816c0ae016),(1269,0x17e03f81ac0ce03e),(1270,0x7f833817e0bb),(1273,0xab016c0ae046),(1274,0x2fc07f03881ac0b6057),(1276,25502392365),(1277,0x5d0270136097),(1279,0x5f81cc0d603f81ac0be03e),(1284,0x7f03e81b00bc03b),(1289,23891640325),(1292,0x8003f41e20bb),(1295,0x7e82f81760aa),(1301,0x7f03e81b80d803b),(1302,1761433),(1308,0xd60618278130097),(1327,0x14003880f8052019),(1335,0xee073835c1520a6),(1342,0x7382f816e0a9),(1345,15503909047),(1349,17114833137),(1354,0x166035819c05e029),(1362,0xfe07e03580f805f),(1365,0x7f033c17e0ba),(1369,0xbc02d8130079),(1370,0x7e03c01d406d),(1376,0xa003c01ac0a802b00f0070020),(1383,0x1f80ea07301fc0f806f),(1385,0xea05d01fc0d403f),(1387,0xfc05d01fc0f803f),(1392,0x2fc0ea06b02e80fe06a),(1396,0xd605d01fc0be03a),(1402,0xd605d01fc0be03f),(1407,0x2fc0ea07302e80fe05e),(1422,92369178271801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2474264 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x98c3cb88790f11 0x7540ce81e881cf 0x2c44fd80df00f2 0x39c15f825500ae) (w 0x8c05e806f019a 0x15fa06fc25d0186 0x15c1598849018e 0x266c06f40c780de)) (q (w 0x1ba063c06f018e 0x4e42cf40df9336 0x39e12a8a390716 0x1e4401f848b0ab9) (w 0x28e412b817704c6 0x119c0dd80e705b2 0x33401784b500da 0x6540638a8b01be))) (q (q (w 0x15c05e8b1d0296 0x974061802300de 0xfb423280968047 0x1b2a017ca8b07e6) (w 0xfcc1f6802f02ba 0xc4c1e9402f8afe 0x119c256824a807f 0x7b4414807080af)) (q (w 0x287c07a82bf040e 0x4ba037c15b0536 0x117c018804504de 0x19ac0f3867f06e6) (w 0x1c0436c86db0dba 0x47c2a3806e80e3 0x67c03880d31432 0x4c0a680e501fe)))) (q (q (q (w 0x99c0aa802503d6 0x414057824b048e 0x1604271889109c2 0x5140a3811902a6) (w 0x2a2c05f852f01d2 0x204411380fe8027 0x9c069899b058a 0x2fc009829f0566)) (q (w 0x4e07480231516 0x218c2c684250129 0xa7c17088110c76 0x87c08d402581a6) (w 0x7d400f81610b22 0xae41e783ed03de 0x266c1fa83f309d2 0x2544109895a803f))) (q (q (w 0x1be0a889a905a2 0x21427480b101b5 0x99c21682470032 0x46400980d10b02) (w 0x42401f84e880e3 0x10dc22f403f8b02 0x1d340f38640812b 0x25e16182d502d6)) (q (w 0x79c06b80b502d5 0x297c31f86410bf6 0xfc04f8095012e 0x105c03881550156) (w 0x3fc0cf806f01a6 0x5c2bf8581003e 0x4640a9802301a2 0x3a40a2803b028e))))) (q (q (q (q (w 0x6201fc0130226 0xec13381c901aa 0x46400b802701a6 0xfc1598025017e) (w 0x6601180e90026 0x5ac07580b50bb5 0x190431d809703ce 0x554055874d012a)) (q (w 0x67c00b84170032 0x944cd80bf01fe 0xa7c159802701a6 0x5140098113007e) (w 0x51c0a9802301d2 0x4e08c80b90076 0x92c12382671271 0x160419b84df015e))) (q (q (w 0x3ca00cc1190026 0x119c0984025815a 0x640138313007f 0x27d43e340138026) (w 0x10d44f2870115a6 0x1c604487be8033 0x6600c87d30faa 0x22621084250fb5)) (q (w 0x5c4125817302fd 0x1c3b240958496 0x2bfc57a8870812f 0xb44b981e88157) (w 0x6a4244846a816b 0x92c123815d02de 0xf3c1e9830f065a 0x91c13380288173)))) (q (q (q (w 0x47c32f80b90496 0xf2406480d10b02 0x51429f87908053 0x1ac22940b988ba) (w 0x742035c0290026 0xf1418380e70702 0x99c216808509d2 0x160425a857f1516)) (q (w 0x183417989f2810b 0x13c32982f5061a 0x1a5c00b8413082e 0x13e449846d1426) (w 0x1fcc3d180470f89 0x75c02740478f1e 0x159435a86690d6e 0x1e740b4804e817b))) (q (q (w 0xe041a0831513e6 0x5c02380bd09d2 0x1b042e486b50cd2 0x1aa402980411426) (w 0x11b418588e10d7a 0x8c2b286b71126 0x1ac03784b51516 0x21425d80130052)) (q (w 0x106014858100d6 0x1604020801f005d 0x7e0148a8b0afe 0xf4c189809509d1) (w 0x7c0148a8b0b02 0x2a2c009801f012e 0x13dc1e8401f8052 0x2b41fe877d02ca)))))) (q (q (q (q (q (w 0x92a00fc013003e 0x8c1e9830b055a 0x2bc2c084bb0026 0x1e5a00fc01f066e) (w 0x1a143c440299376 0x218c2e480291156 0x266c2b086b50d82 0x9c14f80130046)) (q (w 0xa600f82b303c6 0x8942a5806700d1 0x6c17382e90456 0x1afc360888d0b92) (w 0x22c097805c805f 0x6c17787af0782 0x19a4446867f0b92 0x51435a86bf0d82))) (q (q (w 0x266c3c287b71566 0x8c01480171516 0x7c013829f0026 0x279c05980ee8053) (w 0xb1404787bf0c4a 0x1e5a020c2c9058e 0x11e3c4878706fe 0x1b0443185c90d0a)) (q (w 0x25543df404f8d6a 0x18141628041072e 0x3c44ff8afe8083 0x218c2e482e90a96) (w 0x2bfa029c6b50d82 0x11ea033c2c515d2 0x2cc12c818502ee 0x17a40a280d70162)))) (q (q (q (w 0x1f343ed80b70582 0xafc00d80670f2e 0x14c3498863111a 0x158435e86b50d7e) (w 0x794036814d08ca 0x27c1218079009a 0xa7c009802307a6 0x266c18980290566)) (q (w 0x362029c01f004e 0x13bc2c2848d09c2 0x6630280ab0032 0x172c1a48287080d) (w 0x33c1e083a10112 0x266c00c87cd0fb6 0x70422f401990c6 0xf040448145025e))) (q (q (w 0x1f6c29782c10bd2 0x24f402081490f9a 0x172402380190942 0x182443186690cfe) (w 0x1ad435f86c1009e 0x4c01185610d6e 0x266c1b582b3053e 0x66029801f004e)) (q (w 0xdac011803f005d 0x6454586310626 0x4c00f829f004e 0x117c02e81c0805f) (w 0xf040538421025e 0x39c2354041840a 0x2b0413381c90ef2 0xdac14f82ef0082))))) (q (q (q (q (w 0x172433f86b50cd2 0x223400d82bf0d82 0xa42b2802f0d7e 0x9c00c80171516) (w 0x1060118013003e 0x1c02082e30171 0x159435e86a9005e 0x8c01480191516)) (q (w 0x9c189803f0026 0x7c013899b003e 0x1e00f8027004a 0xb2009c0b507a5) (w 0x117a00cc04d00f6 0x5142098417008a 0x14d200fc6bf0cfe 0x224c01580a70282))) (q (q (w 0x172435f867f0d6e 0x19a41ee83190d82 0x262011c5610d6a 0x1a422f841700be) (w 0x9e30e8030804b 0xa60d881c50a71 0xae176875505d1 0x1c2016c3bb0885)) (q (w 0x33c570802d0b62 0xda017c81f005b 0x189430a82090e6a 0x64403280750c3e) (w 0x131c0d9846e807f 0x1b042e486b71126 0x96c23380c48083 0x3ec004404788d2)))) (q (q (q (w 0x26039808d03d2 0x136025815911cd 0xfcc42a8393079d 0x14e2308034809f) (w 0x134c2bc81e108dd 0x194155810a80bb 0x196260820b036a 0xb241ca822f0055)) (q (w 0x1b042e48065023a 0xe44449887500ba 0x1af4349820b0d6e 0xae2af86b510c6) (w 0x2b3c4a780370839 0x184c03f86610fee 0x1c3f784c1010e 0x19620d81b4806f))) (q (q (w 0x6b2033c4d30779 0x25342e186d70412 0x1ae00387ca80d3 0xaf2036c0070f51) (w 0x1c3ec406f800e 0x1d6003880480e3 0x1ff203cc0070fdd 0x1c3ca407f800e)) (q (w 0x460038010810b 0x1eea043c0070201 0x1c3fb4089800e 0x2560038712811b) (w 0x2ad204bc00715ad 0x1c1004099800e 0x29e0038178813f 0x2b3a055c0070395))))))) (q (q (q (q (q (q (w 0x1c55240b1800e 0x2de003832e816b 0x114205cc00701d9 0x1c1ec40bd800e) (w 0x31e00383788187 0xa52064c0070685 0x1c15740cd800e 0x3460038128819f)) (q (w 0x38a050c0070141 0x1c00740d5800e 0xf6003803c801f 0x2e2003c00711dd) (w 0x268c16989ed068a 0x1a5c03b84a88173 0x106c16581b480ef 0x36621f896c81af))) (q (q (w 0xaa008c0110171 0x1f0c37b87cd0a5e 0x12b401a4007800e 0xf3c4c389bd061e) (w 0xfcc2af86b710ea 0x274088806e8173 0x12b404080c50466 0x1be133846708d2)) (q (w 0x21d400389bd006a 0x1e0ca855f0d6e 0x162026c04d088d 0x1b140a281f10106) (w 0x82c1c889f91196 0x21d43e187cd0f0e 0x13405c8893116e 0x1ad443186bf0cfe)))) (q (q (q (w 0x157c35b86bd0d26 0x1bc01b4007800e 0x1a4c35b8697032a 0x1ad443182cb0d7a) (w 0xde03a806b0abe 0x21440885450071 0xb2c0478037009a 0x218c2e484c10416)) (q (w 0x1ad436088930d26 0x1d42af86b70d7a 0x1c04a807900d6 0x21d415380d6800f) (w 0x218c35e86930f66 0x1adc44988b70d6a 0x2243d687bd0abe 0x1d640324007800e))) (q (q (w 0x17445b80070f7e 0x1a4c35b889310ea 0x157c35a88630d7a 0x21d402e88b701ae) (w 0x1af434986b71126 0xde2af86b510c6 0xdc3e182a500a1 0x9bc0488978806f)) (q (w 0x214423d83e30aae 0xb0407b808f0636 0xf243cb40398c06 0x19c01880390242) (w 0x1c5c20a841b0bd2 0x1a4c30382a50fb6 0x172435a86690d7a 0x1744de85450d82))))) (q (q (q (q (w 0x157c35b889310ea 0xdc3e680070fe2 0x218c05a8700806f 0x1ac03a855f0d6a) (w 0x2372003c007006e 0x37400340378586 0x4dc19487748073 0x594122829f006e)) (q (w 0x34133846f0526 0x1a5c34985c90112 0x1af436080411126 0x5c01e85610d6e) (w 0x23403580790a5e 0x2140ca80070002 0xde01c83c9017a 0x133c1ba8093034d))) (q (q (w 0x105c46388e1101e 0xcc1e0842113be 0x1b4000801700e2 0xce2af86b50cd2) (w 0xe40038089009a 0x116400f403d806e 0x104c0068293004a 0x14bc00b80330e6a)) (q (w 0x1adc34b8893012a 0x1a4c54a86bf0cfe 0x1e4000808d0d7a 0x214055808900da) (w 0xe40038037007a 0x344d8846c803f 0x8c05d8028801b 0xc6404582750166)))) (q (q (q (w 0x10844f984170866 0x3403883c113be 0x1aa435b8893012a 0x104c35a86690d7a) (w 0x1e403f8565002e 0x7c03583c9010a 0xe40448039000e 0xc4101878e800f)) (q (w 0x106420d84610c92 0x1e1c3c480d9054e 0x218c35b88750f2e 0x1afc446801b0d6a) (w 0x360038a830ac2 0x10641078509027d 0x1f3457489f9036e 0x15e4358810d137a))) (q (q (w 0x3400d8461006a 0x218c446867f0792 0x1adc35a86bf10ea 0x1c2978a830ac2) (w 0x6e0278006801b 0x7e3e68ae90e09 0x21d400380531379 0x1ad4431801f0d6e)) (q (w 0x374006801b0ac2 0x6241338020801b 0xb405189868037 0x1ad44318461006a) (w 0x37400680070abe 0x7e05a8852801b 0x107c05a80430111 0x158435a88630e02)))))) (q (q (q (q (q (w 0x3403a806b000e 0x105c1ba80f88047 0x1564237823f0842 0x724036800b08da) (w 0x5c03883c11126 0x1adc35a86690196 0x1c01180890abe 0x1e1a003c00d00d6)) (q (w 0x98c3c687970a86 0x1bc01a8a2d0376 0x136c3c4400b800e 0xf2413187970f0e) (w 0x1af2005c0070016 0xb742ae835305b6 0x12c47382ff02ee 0x1c131808500f2))) (q (q (w 0x1d404b801f0016 0x25044b3400b8016 0x1c58e804b05fe 0x340838006801b) (w 0x1c005800d8206 0x1c51680a48017 0x7c06087bc803f 0x82005c00b003f)) (q (w 0x2c7405681f7031a 0x1c12e800b0036 0x98c061400b803e 0x1184537802e803f) (w 0x2284555821d0312 0x294005801f14fa 0x202a005c0070792 0x2e003800b001a)))) (q (q (q (w 0x36460875d11c1 0x212005c0dd0015 0x2c1e4800704c6 0x2e1c48044800f) (w 0x1ec15882150011 0x2bc09640098032 0x1ec158805b0532 0x1c1e4838f0032)) (q (w 0x7c385802a8043 0xf2401087eb11ee 0x7e20a8035032a 0x7a008c0010021) (w 0x64c06a401f81ba 0x99c47582d102ee 0x7a011c52f000e 0x99c006401f8992))) (q (q (w 0x961338080801b 0x7432780050619 0x174236846f00c2 0x1064002c579021a) (w 0x1adc44988b710ea 0x65400683c91566 0x7ac02b400d803e 0x6403d82b10536)) (q (w 0x1c0068415003b 0xc2ef82f6803f 0x193c0028167061a 0x11bc2a2806100fa) (w 0x21d445b82a908da 0x230435b810d1126 0xf2413d8b1d0ac6 0x1c00f8035001a))))) (q (q (q (q (w 0x1c010801c8007 0x118c07e8012800b 0xa006c465096a 0x34003401388c2) (w 0x10540018013003f 0x198c21280a08007 0x19fc10584c101c2 0x1ad435f869310c6)) (q (w 0x1e4131855f0d7a 0x1d429783c9010a 0x118400280030002 0x27ac093803e8003) (w 0x218c10580d10982 0x1ad444986970d26 0x225442d86b70d7a 0x1d405882630abe))) (q (q (w 0x214003827b002e 0x1e4000808d0792 0x2c404d40058006 0xc042826300ea) (w 0x3c04440138792 0x1c0028013001f 0x7a002c0030002 0x222009c0050002)) (q (w 0x21c400fc2bf14fa 0xdcc02a402180ea 0x25405e894b084a 0x218c21d86bf0cfe) (w 0x214131855f0d6a 0x1b439a80030792 0x1435a88630042 0x98c2af86b71126)))) (q (q (q (w 0x4c03a83c9010a 0x3c0018001011a 0x600180070002 0x82406780470169) (w 0x6440bb80490c3e 0x22c42c382bf0112 0x3242438867116a 0x224c003827b00ea)) (q (w 0x1a4c35486b70d2e 0x157c35a88630d7a 0x1fc1e4808504c6 0x8c044400580f2) (w 0x31c0cc809e8027 0x224c04a808d0132 0x1af435486b70d2e 0xf2404282630abe))) (q (q (w 0x1400b807900fe 0x692010c0030002 0x10cc18c89570126 0x27cc20b89df0116) (w 0x4c038806d0782 0x1c20980210022 0x21f435b8893012a 0x1ad433486bd0d26)) (q (w 0xf2404282630abe 0x1400b807900fe 0x1184002c0030002 0x264400f80b68023) (w 0x440468099019a 0x218c35e86a900ea 0x214131855f0d6a 0xc000807f0792)))))))) (q (q (q (q (q (w 0x11840074001800a 0xc00380050002 0x54a001c0870003 0x408c40058002) (w 0x189c3328062800f 0x134c02f867f0b92 0x106c36e86df06ee 0x3fc0cf88ab1412)) (q (w 0x3a40a2800700de 0xb14152852f0792 0xc0ca80d3017e 0x28aa003c001000a) (w 0xc05f803b002a 0x844074400f8002 0x55413282290792 0x3c05f80a9000e))) (q (q (w 0x4002800301a6 0x1a3c36b868c800f 0x51c01d801500ee 0x1c05480bf0012) (w 0x99c4d780730002 0x10540008119000e 0x10bc034400f8006 0x1f402f8623011e)) (q (w 0xc002841b0832 0x5401d81470152 0x9a008c001017e 0x10c408680690832) (w 0xec00a8011027a 0x1405480bf028e 0x24008c0010006 0x8a4132800704f6)))) (q (q (q (w 0x55412f80bf0152 0x451680e9001e 0x2600184150006 0x3e00c82b10049) (w 0x1a5c4fc800b0951 0x159c33c86d710ea 0x3c0a3803b002a 0x3fc054852f0832)) (q (w 0x4640008003000a 0x3a40cf81450836 0x2fc00380090792 0x42002c0030002) (w 0x74132822904be 0xf24074800502aa 0x1c13d80a9017e 0xa002c0030002))) (q (q (w 0x3740028007882a 0x46400d80058006 0x14c38d40098002 0x14004815504be) (w 0x34c05f83c901d2 0x32004c0010006 0x1420a800b88c2 0x5a002c0030012)) (q (w 0x44a002c005000e 0x29a004c0050002 0x14001800101ba 0x242648002801b) (w 0x3e230800c8013 0x34c05f82e11455 0xc0028001001e 0x1c006800b0012))))) (q (w 0x18415002e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready2 : (runProg 6 (evenMask 217) (yy_bank1,get4 yy_bank1 0) yy_prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  intro h27 h32 h44 h46 h48 h50 h52 h58 h59 h61 h64 h89 h90 h100 h105 h114 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h106 : occ 106
  · have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
    have u42 := (R u106 Z2117 106)
    have good : Claims4 f yy_s2474264 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4165,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1113 7),(R u100 Z2269 100),Z3439⟩,⟨(R u7 (R u6 Z318 6) 7),Z1431,(R u113 Z2624 113),Z3763⟩,⟨(R Z628 u69 69),(R u65 Z1673 65),Z2815,Z3922⟩,⟨Z925,(R u70 Z1947 70),(R (R (R Z3209 u110 110) u122 122) u125 125),Z4014⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1163,(R u48 Z2383 48),Z3521⟩,⟨(R (R Z446 u26 26) u42 42),(R u32 Z1483 32),Z2700,Z3823⟩,⟨(R u7 Z697 7),(R u100 Z1774 100),Z2846,Z3942⟩,⟨(R Z974 u52 52),(R u71 Z1997 71),Z3291,Z4042⟩⟩,⟨⟨Z188,(R (R Z1237 u26 26) u27 27),Z2419,Z3617⟩,⟨Z510,(R u32 Z1536 32),Z2757,Z3864⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1848 100),Z2887,Z3970⟩,⟨(R Z1025 u5 5),(R u57 Z2076 57),Z3331,Z4081⟩⟩,⟨⟨(R u7 Z287 7),(R u32 Z1393 32),(R u121 (R u113 Z2525 113) 121),Z3670⟩,⟨Z575,(R u32 Z1589 32),Z2793,Z3896⟩,⟨(R u113 (R u65 Z834 65) 113),Z1895,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3988⟩,⟨(R u6 Z1074 6),(R (R Z2194 u44 44) u59 59),Z3382,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1122 7),Z2317,Z3465⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1450 u61 61),(R Z2645 u123 123),Z3780⟩,⟨(R u6 Z647 6),(R u113 (R u65 Z1685 65) 113),Z2820,Z3930⟩,⟨Z933,(R u7 Z1962 7),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4022⟩⟩,⟨⟨Z88,Z1176,(R u48 Z2387 48),Z3550⟩,⟨(R u106 (R u90 Z457 90) 106),(R u32 Z1496 32),(R (R Z2721 u49 49) u61 61),Z3829⟩,⟨Z709,Z1789,Z2855,Z3946⟩,⟨Z979,(R u71 Z2003 71),(R (R Z3313 u96 96) u112 112),Z4046⟩⟩,⟨⟨(R u6 Z259 6),(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2424,Z3629⟩,⟨Z521,(R u32 Z1544 32),(R u50 Z2764 50),Z3874⟩,⟨(R (R Z790 u96 96) u112 112),Z1852,Z2902,Z3974⟩,⟨Z1035,(R u57 Z2083 57),Z3339,Z4087⟩⟩,⟨⟨(R u71 Z302 71),(R u90 Z1404 90),(R u121 (R u113 Z2532 113) 121),Z3716⟩,⟨Z590,(R (R u32 Z1610 32) u64 64),(R Z2802 u114 114),Z3902⟩,⟨(R u50 Z858 50),(R Z1904 u69 69),Z3096,Z3998⟩,⟨(R u70 Z1086 70),(R (R Z2217 u105 105) u123 123),Z3388,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1144 71),(R (R Z2328 u105 105) u125 125),Z3498⟩,⟨(R u1 Z379 1),Z1457,(R u100 Z2681 100),Z3787⟩,⟨(R u70 Z667 70),(R u106 Z1724 106),Z2834,Z3934⟩,⟨Z947,(R u7 Z1973 7),Z3245,Z4028⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1190,(R u48 Z2392 48),Z3591⟩,⟨Z474,(R u90 Z1513 90),(R u113 Z2732 113),Z3835⟩,⟨(R u71 Z723 71),(R u100 Z1832 100),Z2862,Z3952⟩,⟨Z998,(R u48 Z2019 48),Z3317,(R Z4068 u27 27)⟩⟩,⟨⟨(R u70 Z272 70),Z1356,(R Z2430 u112 112),Z3637⟩,⟨Z533,Z1573,(R u50 Z2770 50),Z3879⟩,⟨(R u1 Z798 1),(R Z1874 u5 5),Z2908,Z3978⟩,⟨Z1048,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3357,Z4126⟩⟩,⟨⟨(R u71 Z310 71),Z1411,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3724⟩,⟨(R Z602 u5 5),Z1640,Z2807,Z3906⟩,⟨(R u90 Z876 90),(R u6 Z1918 6),(R (R Z3101 u122 122) u123 123),Z4006⟩,⟨(R u70 Z1095 70),(R (R Z2222 u105 105) u123 123),Z3417,Z4157⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1153 71),(R u48 (R u46 Z2343 46) 48),Z3510⟩,⟨(R u65 Z399 65),(R (R Z1477 u89 89) u125 125),Z2691,Z3805⟩,⟨(R Z682 u110 110),Z1760,Z2839,Z3938⟩,⟨Z953,(R u7 Z1978 7),(R (R Z3258 u123 123) u125 125),(R Z4033 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1210 u96 96),Z2396,Z3613⟩,⟨(R Z495 u27 27),(R u90 Z1525 90),(R Z2750 u125 125),Z3860⟩,⟨(R u71 Z730 71),(R u100 Z1837 100),(R (R Z2881 u52 52) u64 64),Z3962⟩,⟨Z1004,(R u100 Z2043 100),Z3321,(R Z4074 u27 27)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1373 u123 123),(R u48 (R u46 Z2437 46) 48),Z3647⟩,⟨(R Z551 u44 44),Z1579,Z2782,Z3883⟩,⟨(R u65 Z821 65),Z1883,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3982⟩,⟨(R u6 Z1060 6),Z2181,Z3375,Z4130⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1426 u96 96),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3758⟩,⟨Z619,(R u1 Z1653 1),Z2811,Z3912⟩,⟨Z902,(R u70 Z1935 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4010⟩,⟨(R u70 Z1102 70),(R u100 Z2257 100),Z3433,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4166,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1116 7),Z2276,Z3441⟩,⟨(R u7 (R u6 Z319 6) 7),Z1433,(R u113 Z2633 113),Z3775⟩,⟨(R Z630 u69 69),(R u113 (R u65 Z1676 65) 113),Z2817,Z3927⟩,⟨Z926,(R u70 Z1950 70),Z3211,Z4015⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u32 Z1168 32),(R u48 Z2384 48),Z3524⟩,⟨(R u90 Z450 90),(R u32 Z1484 32),Z2703,Z3826⟩,⟨(R u7 Z700 7),(R u100 Z1777 100),Z2847,Z3943⟩,⟨(R Z975 u52 52),(R u71 Z1999 71),Z3292,Z4043⟩⟩,⟨⟨(R u6 Z255 6),(R u90 Z1307 90),Z2420,Z3618⟩,⟨Z512,(R u32 Z1537 32),(R u50 Z2758 50),Z3866⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1849 100),Z2890,Z3971⟩,⟨Z1031,(R u57 Z2078 57),Z3333,Z4084⟩⟩,⟨⟨(R u7 Z297 7),(R u32 Z1394 32),(R u121 (R u113 Z2528 113) 121),Z3689⟩,⟨Z578,(R u32 Z1595 32),Z2794,Z3897⟩,⟨(R u113 (R u65 Z837 65) 113),(R Z1900 u69 69),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3995⟩,⟨(R u6 Z1076 6),(R (R Z2195 u44 44) u59 59),Z3384,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1127 7),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3489⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1452 u61 61),Z2678,Z3783⟩,⟨(R u46 (R u6 Z648 6) 46),Z1693,Z2821,Z3931⟩,⟨Z935,(R u7 Z1965 7),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4023⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u32 Z1178 32),(R u48 Z2388 48),Z3553⟩,⟨(R u90 Z459 90),(R u32 Z1497 32),(R (R Z2722 u49 49) u61 61),Z3830⟩,⟨(R u71 Z714 71),Z1798,Z2857,(R Z3949 u27 27)⟩,⟨Z980,(R u71 Z2004 71),(R (R Z3314 u96 96) u112 112),Z4047⟩⟩,⟨⟨(R u6 Z261 6),(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2425,Z3632⟩,⟨Z522,Z1550,(R u50 Z2765 50),Z3875⟩,⟨(R (R Z791 u96 96) u112 112),Z1860,Z2903,Z3975⟩,⟨Z1039,(R u106 Z2158 106),Z3341,Z4088⟩⟩,⟨⟨(R u71 Z303 71),(R u90 Z1405 90),(R (R u113 Z2537 113) u114 114),Z3719⟩,⟨Z596,(R (R u32 Z1611 32) u64 64),(R Z2804 u114 114),Z3903⟩,⟨(R Z866 u26 26),Z1905,Z3097,Z4003⟩,⟨(R u70 Z1089 70),(R (R Z2219 u105 105) u123 123),Z3390,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1148 71),(R u48 (R u46 Z2331 46) 48),Z3501⟩,⟨(R u1 Z382 1),Z1462,Z2682,Z3789⟩,⟨(R u70 Z670 70),(R u106 (R u100 Z1730 100) 106),Z2836,Z3935⟩,⟨Z950,(R u7 Z1974 7),Z3246,Z4029⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1193,Z2393,Z3598⟩,⟨Z478,(R u90 Z1514 90),Z2736,Z3854⟩,⟨(R u71 Z726 71),(R u100 Z1833 100),Z2863,Z3959⟩,⟨Z1000,(R u48 Z2025 48),Z3318,(R Z4071 u27 27)⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1370 u89 89) u123 123),(R Z2431 u112 112),Z3641⟩,⟨Z548,Z1575,(R u50 Z2771 50),Z3880⟩,⟨(R u1 Z800 1),(R Z1875 u5 5),Z2909,Z3979⟩,⟨(R Z1051 u69 69),(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122),Z3359,Z4127⟩⟩,⟨⟨(R u71 Z311 71),(R u90 Z1415 90),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3735⟩,⟨Z613,(R u1 Z1644 1),Z2808,(R Z3909 u27 27)⟩,⟨(R u90 Z882 90),(R u46 (R u6 Z1920 6) 46),(R (R Z3102 u122 122) u123 123),Z4007⟩,⟨(R u70 Z1097 70),(R u106 (R u100 Z2251 100) 106),Z3424,Z4158⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1155 71),(R u48 (R u46 Z2345 46) 48),Z3512⟩,⟨(R u65 Z405 65),(R (R Z1479 u89 89) u125 125),(R u100 Z2692 100),Z3806⟩,⟨Z686,Z1763,Z2840,Z3939⟩,⟨Z957,(R u71 Z1988 71),(R (R Z3259 u123 123) u125 125),Z4034⟩⟩,⟨⟨(R Z163 u36 36),(R Z1214 u96 96),Z2398,Z3614⟩,⟨(R Z500 u27 27),(R u90 Z1526 90),Z2753,Z3861⟩,⟨(R u71 Z732 71),(R u100 Z1839 100),(R Z2883 u64 64),Z3967⟩,⟨Z1013,(R u100 Z2049 100),Z3324,(R Z4075 u27 27)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z1374 u89 89) u123 123),(R u48 (R u46 Z2439 46) 48),Z3661⟩,⟨(R Z552 u44 44),(R Z1581 u96 96),Z2783,Z3884⟩,⟨(R u65 Z824 65),Z1886,Z3052,(R Z3985 u27 27)⟩,⟨(R u6 Z1069 6),Z2188,Z3376,Z4131⟩⟩,⟨⟨Z315,Z1428,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3760⟩,⟨Z622,(R u1 Z1655 1),Z2812,Z3919⟩,⟨Z905,(R u70 Z1938 70),(R (R (R Z3205 u110 110) u122 122) u125 125),Z4011⟩,⟨(R u70 Z1103 70),(R u106 (R u100 Z2263 100) 106),Z3434,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4167,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1118 7),(R u46 Z2285 46),Z3443⟩,⟨(R u71 (R u70 Z342 70) 71),Z1434,(R u113 Z2636 113),Z3776⟩,⟨Z633,(R u65 Z1679 65),Z2818,Z3928⟩,⟨Z929,(R Z1952 u110 110),Z3231,(R Z4017 u27 27)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u32 Z1172 32),(R u48 Z2385 48),Z3531⟩,⟨(R u106 Z451 106),(R u32 Z1485 32),Z2704,Z3827⟩,⟨(R u7 Z703 7),(R u100 Z1778 100),Z2849,Z3944⟩,⟨(R Z976 u52 52),(R u71 Z2000 71),Z3295,Z4044⟩⟩,⟨⟨(R u6 Z256 6),(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2421,Z3619⟩,⟨Z516,(R u32 Z1538 32),(R u50 Z2759 50),Z3868⟩,⟨(R u48 (R u32 Z758 32) 48),(R u100 Z1850 100),Z2896,Z3972⟩,⟨Z1032,(R u57 Z2080 57),Z3335,Z4085⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1395,(R u121 (R u113 Z2529 113) 121),Z3690⟩,⟨Z579,(R u32 Z1608 32),(R Z2800 u114 114),Z3900⟩,⟨Z845,(R Z1901 u69 69),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3996⟩,⟨(R u6 Z1077 6),Z2203,Z3385,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u7 Z1129 7),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3491⟩,⟨Z368,(R Z1453 u61 61),(R u100 Z2679 100),Z3784⟩,⟨(R u46 (R u6 Z653 6) 46),(R (R Z1715 u36 36) u42 42),Z2823,Z3932⟩,⟨Z939,(R u7 Z1968 7),(R (R Z3235 u61 61) u64 64),Z4026⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 Z1181 32),(R u48 Z2389 48),Z3555⟩,⟨(R u106 (R u90 Z463 90) 106),(R Z1506 u26 26),(R (R Z2725 u49 49) u61 61),Z3832⟩,⟨(R u71 Z720 71),(R u100 Z1827 100),Z2858,(R Z3950 u27 27)⟩,⟨Z995,Z2005,(R (R Z3315 u96 96) u112 112),(R Z4063 u27 27)⟩⟩,⟨⟨(R u6 Z263 6),(R (R u90 Z1321 90) u122 122),Z2427,Z3633⟩,⟨Z525,Z1571,(R u50 Z2766 50),Z3876⟩,⟨Z792,Z1866,Z2906,Z3976⟩,⟨Z1041,(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122),Z3352,Z4089⟩⟩,⟨⟨(R u71 Z308 71),Z1409,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3721⟩,⟨Z599,(R (R u32 Z1612 32) u64 64),(R Z2805 u114 114),Z3904⟩,⟨Z872,(R u6 Z1912 6),(R (R Z3099 u122 122) u123 123),Z4004⟩,⟨(R u70 Z1091 70),(R (R Z2220 u105 105) u123 123),Z3412,Z4155⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1150 71),(R u48 (R u46 Z2332 46) 48),Z3505⟩,⟨(R u1 Z383 1),Z1468,(R u100 Z2683 100),Z3801⟩,⟨(R u70 Z673 70),Z1746,Z2837,Z3936⟩,⟨Z951,(R u7 Z1976 7),Z3247,Z4030⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1196,Z2394,Z3602⟩,⟨Z481,Z1516,(R u113 Z2738 113),Z3858⟩,⟨(R u71 Z727 71),(R u100 Z1835 100),Z2869,Z3960⟩,⟨Z1002,(R Z2034 u36 36),Z3319,(R Z4072 u27 27)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1371 u89 89) u123 123),(R Z2432 u112 112),Z3642⟩,⟨(R Z549 u44 44),Z1576,Z2777,Z3881⟩,⟨(R u1 Z804 1),(R Z1876 u5 5),Z2910,Z3980⟩,⟨(R Z1053 u69 69),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3372,Z4128⟩⟩,⟨⟨(R u71 Z312 71),(R u90 Z1416 90),Z2594,Z3746⟩,⟨Z616,(R u1 Z1647 1),Z2809,(R Z3910 u27 27)⟩,⟨(R Z894 u114 114),(R u46 (R u6 Z1923 6) 46),Z3158,Z4008⟩,⟨(R u70 Z1099 70),(R u106 Z2252 106),Z3427,Z4159⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1156 71),(R u46 (R Z2354 u42 42) 46),Z3517⟩,⟨(R (R Z417 u89 89) u105 105),(R (R Z1480 u89 89) u125 125),(R u100 Z2693 100),Z3808⟩,⟨(R u7 Z694 7),(R Z1768 u36 36),Z2841,Z3940⟩,⟨Z963,(R u71 Z1993 71),(R (R Z3260 u123 123) u125 125),Z4038⟩⟩,⟨⟨(R Z164 u36 36),(R u57 Z1234 57),Z2399,Z3615⟩,⟨Z503,(R Z1531 u96 96),(R u50 Z2754 50),Z3862⟩,⟨(R u32 Z745 32),(R u100 Z1846 100),(R (R Z2884 u52 52) u64 64),Z3968⟩,⟨Z1019,(R Z2061 u112 112),Z3327,(R Z4076 u27 27)⟩⟩,⟨⟨(R u7 Z285 7),Z1375,(R u48 (R u46 Z2450 46) 48),Z3663⟩,⟨(R Z553 u44 44),(R Z1584 u96 96),Z2787,Z3885⟩,⟨(R u113 (R u65 Z828 65) 113),Z1889,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3986 u27 27)⟩,⟨(R u6 Z1071 6),(R (R Z2191 u44 44) u59 59),Z3378,Z4134⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1429,(R (R Z2620 u49 49) u59 59),Z3761⟩,⟨Z625,(R Z1661 u49 49),Z2813,Z3920⟩,⟨Z911,(R u70 Z1941 70),(R (R Z3206 u122 122) u125 125),Z4012⟩,⟨Z1105,(R u106 (R u100 Z2264 100) 106),Z3436,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1120 7),(R Z2302 u61 61),Z3460⟩,⟨(R u71 (R u70 Z343 70) 71),Z1440,Z2639,Z3778⟩,⟨(R u46 (R u6 Z642 6) 46),(R u113 (R u65 Z1682 65) 113),Z2819,Z3929⟩,⟨Z931,Z1958,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4018⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u32 Z1174 32),(R u48 Z2386 48),Z3546⟩,⟨(R u106 Z454 106),Z1490,Z2710,Z3828⟩,⟨(R u7 Z706 7),(R u100 Z1780 100),Z2850,Z3945⟩,⟨(R Z977 u52 52),(R u71 Z2002 71),Z3301,Z4045⟩⟩,⟨⟨(R u6 Z257 6),(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2422,Z3620⟩,⟨Z519,(R u32 Z1543 32),(R u50 Z2760 50),Z3873⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1851 100),Z2899,Z3973⟩,⟨Z1034,(R u57 Z2081 57),Z3337,Z4086⟩⟩,⟨⟨(R u71 Z301 71),(R u90 Z1403 90),(R u121 (R u113 Z2531 113) 121),Z3696⟩,⟨Z580,(R (R u32 Z1609 32) u64 64),(R Z2801 u114 114),Z3901⟩,⟨(R u50 Z849 50),(R Z1903 u69 69),Z3095,Z3997⟩,⟨Z1079,Z2214,Z3386,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1130 7),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3495⟩,⟨(R u1 Z370 1),(R Z1454 u61 61),Z2680,Z3786⟩,⟨(R u70 Z664 70),(R u106 (R u100 Z1721 100) 106),Z2824,Z3933⟩,⟨Z942,(R u7 Z1971 7),(R (R Z3236 u59 59) u64 64),Z4027⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1186,(R u48 Z2390 48),Z3560⟩,⟨(R u106 (R u90 Z466 90) 106),(R u90 Z1512 90),(R (R Z2726 u49 49) u61 61),Z3833⟩,⟨(R u71 Z721 71),(R u100 Z1828 100),Z2859,Z3951⟩,⟨Z997,Z2011,(R (R Z3316 u96 96) u112 112),(R Z4067 u27 27)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1353,(R Z2429 u112 112),Z3635⟩,⟨Z532,Z1572,Z2768,Z3877⟩,⟨(R u1 Z795 1),Z1869,Z2907,Z3977⟩,⟨Z1045,(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122),Z3353,Z4123⟩⟩,⟨⟨(R u71 Z309 71),Z1410,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3722⟩,⟨(R Z601 u5 5),(R (R u32 Z1613 32) u64 64),Z2806,Z3905⟩,⟨(R u90 Z873 90),(R u6 Z1915 6),(R (R Z3100 u122 122) u123 123),Z4005⟩,⟨(R u70 Z1093 70),(R Z2221 u123 123),Z3413,Z4156⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1152 71),(R u48 (R u46 Z2333 46) 48),Z3509⟩,⟨(R u65 Z396 65),(R (R Z1476 u89 89) u125 125),(R u100 Z2690 100),Z3803⟩,⟨(R u70 Z676 70),Z1757,Z2838,Z3937⟩,⟨Z952,(R u7 Z1977 7),Z3257,Z4031⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1202,Z2395,Z3603⟩,⟨Z487,Z1517,(R u113 Z2745 113),Z3859⟩,⟨(R u71 Z729 71),(R u100 Z1836 100),(R (R Z2880 u52 52) u64 64),Z3961⟩,⟨Z1003,(R u100 Z2038 100),Z3320,(R Z4073 u27 27)⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1372 u89 89) u123 123),(R Z2433 u112 112),Z3645⟩,⟨(R Z550 u44 44),Z1578,Z2781,Z3882⟩,⟨(R u1 Z806 1),Z1880,(R u57 Z2928 57),Z3981⟩,⟨Z1057,Z2170,Z3373,Z4129⟩⟩,⟨⟨(R u71 Z313 71),(R u90 Z1417 90),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3756⟩,⟨Z618,(R u1 Z1649 1),Z2810,Z3911⟩,⟨Z898,(R u46 (R u6 Z1925 6) 46),(R u46 Z3178 46),Z4009⟩,⟨(R u70 Z1100 70),(R u106 Z2253 106),Z3432,Z4160⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1158,Z2382,Z3519⟩,⟨Z421,Z1481,(R Z2695 u114 114),Z3817⟩,⟨(R u7 Z695 7),(R Z1769 u36 36),Z2843,Z3941⟩,⟨(R Z973 u52 52),(R u71 Z1994 71),(R (R Z3263 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R u100 Z187 100),(R u57 Z1235 57),Z2401,Z3616⟩,⟨Z506,Z1534,Z2755,Z3863⟩,⟨(R u48 Z746 48),(R u100 Z1847 100),(R (R Z2885 u52 52) u64 64),Z3969⟩,⟨Z1022,Z2075,Z3328,Z4080⟩⟩,⟨⟨(R u7 Z286 7),(R u32 Z1392 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3668⟩,⟨Z574,(R Z1585 u96 96),Z2788,Z3886⟩,⟨(R u65 Z830 65),Z1892,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3987⟩,⟨(R u6 Z1073 6),(R (R Z2193 u44 44) u59 59),Z3380,Z4135⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1430,(R u113 Z2621 113),Z3762⟩,⟨(R Z627 u69 69),(R u65 Z1670 65),Z2814,Z3921⟩,⟨(R Z919 u27 27),(R u70 Z1944 70),(R (R (R Z3207 u110 110) u122 122) u125 125),Z4013⟩,⟨Z1110,(R u106 Z2265 106),Z3437,Z4164⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    exact refute (finish_target 6 217 checked1 yy_prog2 yy_ready2)
  · have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
    have good : Claims4 f s2454559 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4037 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u70 Z1093 70),Z2214,Z3341⟩,⟨Z315,Z1409,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3618⟩,⟨Z613,(R (R u32 Z1609 32) u64 64),Z2781,Z3837⟩,⟨Z911,(R Z1901 u69 69),Z2907,Z3945⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4074 u27 27),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1139 71),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3405⟩,⟨(R u65 Z405 65),(R Z1452 u61 61),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3668⟩,⟨(R u70 Z670 70),Z1693,Z2811,Z3876⟩,⟨Z952,Z1958,Z3098,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4119 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1186,(R u48 (R u46 Z2343 46) 48),Z3488⟩,⟨(R Z500 u27 27),(R u90 Z1513 90),(R u100 Z2692 100),Z3752⟩,⟨(R u71 Z730 71),(R u100 Z1780 100),Z2837,Z3903⟩,⟨Z999,(R u71 Z2002 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z3993 u106 106)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4139,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1353,Z2398,Z3531⟩,⟨(R Z552 u44 44),Z1571,(R Z2750 u125 125),Z3803⟩,⟨(R u65 Z824 65),(R u100 Z1850 100),Z2859,Z3929⟩,⟨Z1048,(R u57 Z2076 57),(R (R Z3314 u96 96) u112 112),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1102 70),(R Z2221 u123 123),Z3372⟩,⟨(R u7 (R u6 Z319 6) 7),(R u90 Z1416 90),(R u121 (R u113 Z2531 113) 121),Z3632⟩,⟨Z622,(R (R u32 Z1613 32) u64 64),Z2788,Z3858⟩,⟨Z926,(R u6 Z1915 6),Z2911,Z3951⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4080,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1150 71),(R (R Z2328 u105 105) u125 125),Z3422⟩,⟨Z434,(R (R Z1476 u89 89) u125 125),(R u113 Z2632 113),Z3696⟩,⟨(R u7 Z691 7),(R u100 Z1720 100),Z2815,Z3881⟩,⟨Z963,(R u7 Z1968 7),(R (R Z3102 u122 122) u123 123),Z3975⟩⟩,⟨⟨⟨Z188,Z4123,Z188,Z188⟩,(R Z1214 u96 96),Z2382,Z3496⟩,⟨Z507,(R u90 Z1525 90),Z2703,Z3760⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1828 100),Z2841,(R Z3909 u27 27)⟩,⟨Z1003,Z2011,Z3246,Z3997⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4156,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R Z1371 u89 89) u123 123),Z2419,Z3557⟩,⟨Z561,Z1576,Z2757,Z3817⟩,⟨(R u113 (R u65 Z837 65) 113),Z1866,(R (R Z2880 u52 52) u64 64),Z3933⟩,⟨Z1057,(R u57 Z2083 57),Z3318,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1116 7),Z2259,Z3378⟩,⟨(R u71 (R u70 Z345 70) 71),Z1428,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3642⟩,⟨(R Z630 u69 69),(R u1 Z1653 1),(R Z2801 u114 114),Z3862⟩,⟨Z935,(R u46 (R u6 Z1925 6) 46),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3959⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,(R u71 Z1156 71),(R u48 (R u46 Z2333 46) 48),Z3432⟩,⟨(R u90 Z453 90),Z1481,Z2678,Z3712⟩,⟨(R u7 Z703 7),Z1758,Z2820,Z3885⟩,⟨(R Z976 u52 52),(R u7 Z1976 7),(R (R (R Z3205 u110 110) u122 122) u125 125),Z3979⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4129,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1237 u26 26) u27 27),(R u48 Z2386 48),Z3505⟩,⟨Z516,(R u32 Z1536 32),(R (R Z2725 u49 49) u61 61),Z3776⟩,⟨Z792,(R u100 Z1834 100),Z2849,(R Z3917 u106 106)⟩,⟨Z1019,(R u100 Z2038 100),(R (R Z3259 u123 123) u125 125),Z4005⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4160,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1375,Z2424,Z3602⟩,⟨Z575,(R Z1582 u96 96),Z2761,Z3826⟩,⟨(R u50 Z858 50),(R Z1876 u5 5),(R (R Z2885 u52 52) u64 64),Z3937⟩,⟨(R u6 Z1069 6),Z2170,Z3323,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4068 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1124 7),(R u46 Z2278 46),Z3385⟩,⟨(R u1 Z382 1),Z1434,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3651⟩,⟨(R u46 (R u6 Z651 6) 46),(R u113 (R u65 Z1676 65) 113),Z2807,Z3868⟩,⟨Z947,(R u70 Z1944 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4113 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 Z1172 32),(R u46 Z2337 46),Z3437⟩,⟨Z478,(R u32 Z1496 32),Z2682,Z3721⟩,⟨(R u71 Z723 71),(R Z1769 u36 36),Z2829,Z3898⟩,⟨Z985,(R u71 Z1993 71),Z3211,(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4135,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u48 Z2390 48),Z3517⟩,⟨Z527,(R u32 Z1544 32),(R u113 Z2733 113),Z3786⟩,⟨(R u1 Z804 1),(R u100 Z1846 100),Z2855,Z3921⟩,⟨Z1034,(R u57 Z2067 57),Z3292,Z4009⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4164,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1395,(R Z2433 u112 112),Z3614⟩,⟨Z590,(R u32 Z1589 32),(R u50 Z2766 50),Z3830⟩,⟨(R Z894 u114 114),Z1889,Z2896,Z3941⟩,⟨(R u6 Z1077 6),(R (R Z2194 u44 44) u59 59),Z3333,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4038,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1095 70),(R (R Z2217 u105 105) u123 123),Z3352⟩,⟨(R u7 (R u6 Z316 6) 7),Z1410,(R u121 (R u113 Z2525 113) 121),Z3619⟩,⟨Z616,(R (R u32 Z1610 32) u64 64),Z2782,Z3839⟩,⟨(R Z919 u27 27),Z1905,Z2908,Z3946⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4075 u27 27),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1142 71),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3412⟩,⟨(R (R Z417 u89 89) u105 105),(R Z1453 u61 61),(R (R Z2620 u49 49) u59 59),Z3670⟩,⟨(R u70 Z673 70),(R u50 Z1701 50),Z2812,Z3877⟩,⟨Z953,(R u7 Z1962 7),(R (R Z3099 u122 122) u123 123),Z3972⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4120 u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1196,(R u48 (R u46 Z2345 46) 48),Z3489⟩,⟨Z503,(R u90 Z1514 90),(R u100 Z2693 100),Z3754⟩,⟨(R u71 Z732 71),Z1786,Z2838,Z3904⟩,⟨Z1000,(R u71 Z2003 71),(R (R Z3235 u61 61) u64 64),(R Z3994 u106 106)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4153,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1354,Z2399,Z3545⟩,⟨(R Z553 u44 44),Z1572,Z2753,Z3805⟩,⟨(R u113 (R u65 Z828 65) 113),(R u100 Z1851 100),Z2863,Z3930⟩,⟨(R Z1051 u69 69),(R u57 Z2078 57),(R (R Z3315 u96 96) u112 112),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1103 70),(R (R Z2222 u105 105) u123 123),Z3373⟩,⟨(R u71 (R u70 Z342 70) 71),(R u90 Z1417 90),(R u121 (R u113 Z2532 113) 121),Z3633⟩,⟨Z625,Z1640,Z2793,Z3859⟩,⟨Z929,(R u6 Z1918 6),(R u57 Z2928 57),Z3952⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4081,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1152 71),(R u48 (R u46 Z2330 46) 48),Z3424⟩,⟨(R Z442 u26 26),(R (R Z1477 u89 89) u125 125),(R u113 Z2636 113),Z3707⟩,⟨(R u7 Z694 7),(R (R Z1744 u106 106) u114 114),Z2817,Z3882⟩,⟨(R Z973 u52 52),(R u7 Z1971 7),Z3158,Z3976⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4126,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1215 u96 96),(R u48 Z2383 48),Z3498⟩,⟨Z510,(R u90 Z1526 90),(R (R Z2721 u49 49) u61 61),Z3762⟩,⟨(R u48 (R u32 Z758 32) 48),(R u100 Z1830 100),Z2843,(R Z3910 u27 27)⟩,⟨Z1004,(R u48 Z2019 48),Z3247,Z3998⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4157,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1372 u89 89) u123 123),Z2420,Z3559⟩,⟨Z567,Z1578,(R u50 Z2758 50),Z3823⟩,⟨Z845,Z1869,(R (R Z2881 u52 52) u64 64),Z3934⟩,⟨(R u6 Z1060 6),(R u46 Z2122 46),Z3319,(R Z4021 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4063 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1118 7),(R u100 Z2269 100),Z3380⟩,⟨Z368,Z1429,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3644⟩,⟨Z633,(R u1 Z1655 1),(R Z2802 u114 114),Z3863⟩,⟨Z939,(R u70 Z1935 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4087,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1158,(R u46 Z2334 46),Z3433⟩,⟨(R u90 Z459 90),(R u32 Z1483 32),(R u100 Z2679 100),Z3716⟩,⟨(R u7 Z704 7),Z1760,Z2821,Z3886⟩,⟨(R Z977 u52 52),(R u7 Z1977 7),(R (R Z3206 u122 122) u125 125),Z3980⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4130,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u90 Z1307 90),(R u48 Z2387 48),Z3509⟩,⟨Z519,(R u32 Z1537 32),(R (R Z2726 u49 49) u61 61),Z3778⟩,⟨(R u1 Z795 1),(R u100 Z1837 100),Z2850,(R Z3918 u106 106)⟩,⟨Z1022,(R u100 Z2043 100),(R (R Z3260 u123 123) u125 125),Z4006⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4161,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1392 32),Z2425,Z3603⟩,⟨Z577,(R Z1583 u96 96),Z2762,Z3827⟩,⟨(R Z866 u26 26),Z1880,Z2890,Z3938⟩,⟨(R u6 Z1071 6),Z2181,Z3327,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4071 u27 27),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1127 7),(R u46 Z2281 46),Z3386⟩,⟨Z391,Z1439,Z2594,Z3661⟩,⟨(R u46 (R u6 Z653 6) 46),(R u65 Z1679 65),Z2808,Z3873⟩,⟨Z948,(R u70 Z1947 70),Z3095,Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4114 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u32 Z1174 32),(R u48 (R u46 Z2340 46) 48),Z3441⟩,⟨Z481,(R u32 Z1497 32),(R u100 Z2683 100),Z3722⟩,⟨(R u71 Z726 71),(R u100 Z1774 100),Z2834,Z3900⟩,⟨Z986,(R u71 Z1997 71),Z3231,(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4136,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u48 Z2392 48),Z3519⟩,⟨(R Z549 u44 44),Z1549,Z2736,Z3787⟩,⟨(R u1 Z806 1),(R u100 Z1847 100),Z2856,Z3922⟩,⟨Z1039,(R u57 Z2070 57),Z3295,Z4010⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4165,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u90 Z1403 90),(R u48 (R u46 Z2437 46) 48),Z3615⟩,⟨Z592,(R u32 Z1592 32),(R u50 Z2770 50),Z3832⟩,⟨Z898,Z1892,Z2897,Z3942⟩,⟨Z1079,(R (R Z2195 u44 44) u59 59),Z3335,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4039,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1097 70),(R (R Z2219 u105 105) u123 123),Z3353⟩,⟨(R u7 (R u6 Z317 6) 7),Z1411,(R u121 (R u113 Z2528 113) 121),Z3623⟩,⟨Z618,(R (R u32 Z1611 32) u64 64),Z2783,Z3840⟩,⟨(R Z924 u27 27),(R u6 Z1912 6),Z2909,(R Z3949 u27 27)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4076 u27 27),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1144 71),(R (R Z2326 u110 110) u125 125),Z3415⟩,⟨Z421,Z1457,(R u113 Z2623 113),Z3689⟩,⟨(R u70 Z676 70),(R u50 Z1710 50),Z2813,Z3879⟩,⟨Z956,(R u7 Z1965 7),(R (R Z3100 u122 122) u123 123),Z3973⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4121 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1210 u96 96),(R u46 Z2346 46),Z3491⟩,⟨Z504,Z1516,(R Z2695 u114 114),Z3756⟩,⟨(R u48 Z746 48),Z1789,Z2839,Z3905⟩,⟨Z1001,(R u71 Z2004 71),(R (R Z3236 u59 59) u64 64),Z3995⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4154,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1365,Z2401,Z3550⟩,⟨Z555,Z1573,(R u50 Z2754 50),Z3806⟩,⟨(R u65 Z830 65),Z1852,Z2869,Z3931⟩,⟨(R Z1053 u69 69),(R u57 Z2080 57),(R (R Z3316 u96 96) u112 112),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4045,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1105,(R u100 Z2257 100),Z3375⟩,⟨(R u71 (R u70 Z343 70) 71),Z1421,(R (R u113 Z2537 113) u114 114),Z3637⟩,⟨(R Z627 u69 69),(R u1 Z1644 1),Z2794,Z3860⟩,⟨Z931,(R u46 (R u6 Z1920 6) 46),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),(R Z3957 u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4084,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1153 71),(R u48 (R u46 Z2331 46) 48),Z3425⟩,⟨(R Z446 u26 26),(R (R Z1479 u89 89) u125 125),Z2639,Z3708⟩,⟨(R u7 Z695 7),Z1746,Z2818,Z3883⟩,⟨(R Z974 u52 52),(R u7 Z1973 7),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3977⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4127,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1234 57),(R u48 Z2384 48),Z3500⟩,⟨Z512,(R Z1531 u96 96),(R (R Z2722 u49 49) u61 61),Z3763⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1832 100),Z2846,Z3911⟩,⟨Z1006,(R u48 Z2025 48),Z3257,Z4003⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4158,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1373 u123 123),Z2421,Z3591⟩,⟨Z569,Z1579,(R u50 Z2759 50),Z3824⟩,⟨(R u50 Z849 50),(R Z1874 u5 5),(R Z2883 u64 64),Z3935⟩,⟨(R u6 Z1063 6),(R u46 Z2135 46),Z3320,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4066 u27 27) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1120 7),(R (R Z2272 u106 106) u112 112),Z3382⟩,⟨(R u1 Z370 1),Z1430,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3645⟩,⟨(R u6 Z647 6),(R Z1661 u49 49),(R Z2804 u114 114),Z3864⟩,⟨Z942,(R u70 Z1938 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1163,(R u46 Z2335 46),Z3434⟩,⟨(R Z469 u106 106),(R u32 Z1484 32),Z2680,Z3718⟩,⟨(R u7 Z706 7),Z1763,Z2823,Z3896⟩,⟨Z978,(R u7 Z1978 7),(R (R (R Z3207 u110 110) u122 122) u125 125),Z3981⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4131,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u90 Z1312 90),(R u48 Z2388 48),Z3510⟩,⟨Z521,(R u32 Z1538 32),(R u113 Z2727 113),Z3780⟩,⟨(R u1 Z798 1),(R u100 Z1839 100),Z2853,Z3919⟩,⟨(R Z1025 u5 5),(R u100 Z2049 100),(R (R Z3263 u123 123) u125 125),Z4007⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4162,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1393 32),Z2427,Z3611⟩,⟨Z578,(R Z1584 u96 96),(R u50 Z2764 50),Z3828⟩,⟨(R u90 Z873 90),Z1883,Z2891,Z3939⟩,⟨(R u6 Z1073 6),(R (R Z2191 u44 44) u59 59),Z3328,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4072 u27 27),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1129 7),(R Z2302 u61 61),Z3388⟩,⟨(R u65 Z396 65),(R Z1450 u61 61),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3663⟩,⟨(R u70 Z664 70),(R u113 (R u65 Z1682 65) 113),Z2809,Z3874⟩,⟨Z950,(R u70 Z1950 70),Z3096,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4117 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u32 Z1178 32),(R u48 (R u46 Z2341 46) 48),Z3443⟩,⟨Z487,(R Z1506 u26 26),(R u100 Z2690 100),Z3724⟩,⟨(R u71 Z727 71),(R u100 Z1777 100),Z2835,Z3901⟩,⟨Z989,(R u71 Z1999 71),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3987⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4137,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2394,Z3524⟩,⟨(R Z550 u44 44),Z1550,(R u113 Z2738 113),Z3789⟩,⟨(R u1 Z809 1),(R u100 Z1848 100),Z2857,Z3927⟩,⟨Z1041,(R u57 Z2072 57),Z3301,Z4011⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4166,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u90 Z1404 90),(R u48 (R u46 Z2439 46) 48),Z3616⟩,⟨Z599,(R u32 Z1601 32),(R u50 Z2771 50),Z3833⟩,⟨Z902,Z1895,Z2902,Z3943⟩,⟨(R u70 Z1089 70),Z2201,Z3337,(R Z4033 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4042,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1100 70),(R (R Z2220 u105 105) u123 123),Z3359⟩,⟨(R u7 (R u6 Z318 6) 7),(R u90 Z1415 90),(R u121 (R u113 Z2529 113) 121),Z3629⟩,⟨Z619,(R (R u32 Z1612 32) u64 64),Z2787,Z3854⟩,⟨Z925,(R u46 (R u6 Z1914 6) 46),Z2910,(R Z3950 u27 27)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4079 u106 106),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1148 71),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3417⟩,⟨Z425,Z1468,(R u113 Z2624 113),Z3690⟩,⟨Z686,(R Z1715 u36 36),Z2814,Z3880⟩,⟨Z957,(R u7 Z1967 7),(R (R Z3101 u122 122) u123 123),Z3974⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4122 u106 106),(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1213 u96 96),(R u46 Z2348 46),Z3495⟩,⟨Z506,Z1517,Z2700,Z3758⟩,⟨(R u48 (R u32 Z749 32) 48),Z1798,Z2840,Z3906⟩,⟨Z1002,Z2005,(R (R Z3237 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4155,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1370 u89 89) u123 123),Z2408,Z3555⟩,⟨Z557,Z1575,Z2755,Z3811⟩,⟨(R u113 (R u65 Z834 65) 113),Z1860,Z2875,Z3932⟩,⟨(R Z1055 u69 69),(R u57 Z2081 57),Z3317,(R Z4017 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4046,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1110,(R u100 Z2258 100),Z3376⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1426 u96 96),(R u50 Z2560 50),Z3641⟩,⟨(R Z628 u69 69),(R u1 Z1647 1),(R Z2800 u114 114),Z3861⟩,⟨Z933,(R u46 (R u6 Z1923 6) 46),Z3052,(R Z3958 u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4085,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1155 71),(R u48 (R u46 Z2332 46) 48),Z3427⟩,⟨(R u90 Z450 90),(R (R Z1480 u89 89) u125 125),(R Z2645 u123 123),Z3710⟩,⟨(R u7 Z697 7),Z1757,Z2819,Z3884⟩,⟨(R Z975 u52 52),(R u7 Z1974 7),Z3199,Z3978⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4128,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1235 57),(R u48 Z2385 48),Z3501⟩,⟨Z513,Z1534,(R Z2724 u61 61),Z3775⟩,⟨(R (R Z790 u96 96) u112 112),(R u100 Z1833 100),Z2847,Z3912⟩,⟨Z1013,(R Z2034 u36 36),(R (R Z3258 u123 123) u125 125),Z4004⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4159,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1374 u89 89) u123 123),Z2422,Z3598⟩,⟨Z574,(R Z1581 u96 96),(R u50 Z2760 50),Z3825⟩,⟨(R u50 Z852 50),(R Z1875 u5 5),(R (R Z2884 u52 52) u64 64),Z3936⟩,⟨(R u6 Z1065 6),(R (R Z2141 u44 44) u58 58),Z3321,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4067 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1122 7),Z2276,Z3384⟩,⟨(R u1 Z379 1),Z1433,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3647⟩,⟨(R u46 (R u6 Z648 6) 46),(R u65 Z1673 65),Z2806,Z3866⟩,⟨Z945,(R u70 Z1941 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4089,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 Z1168 32),(R u46 Z2336 46),Z3436⟩,⟨Z474,(R u32 Z1485 32),(R u100 Z2681 100),Z3719⟩,⟨(R u71 Z721 71),(R Z1768 u36 36),Z2824,Z3897⟩,⟨Z981,(R u71 Z1988 71),(R (R (R Z3209 u110 110) u122 122) u125 125),Z3982⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4134,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u48 Z2389 48),Z3512⟩,⟨Z522,(R u32 Z1543 32),(R u113 Z2732 113),Z3784⟩,⟨(R u1 Z800 1),(R u100 Z1841 100),Z2854,Z3920⟩,⟨Z1032,(R Z2061 u112 112),Z3291,Z4008⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4163,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1394 32),(R Z2430 u112 112),Z3613⟩,⟨Z580,(R Z1585 u96 96),(R u50 Z2765 50),Z3829⟩,⟨(R u90 Z882 90),Z1886,Z2893,Z3940⟩,⟨(R u6 Z1074 6),(R (R Z2193 u44 44) u59 59),Z3331,Z4029⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4073 u27 27),Z35,Z35⟩,(R u7 Z1130 7),Z2317,Z3390⟩,⟨(R u65 Z399 65),(R Z1451 u61 61),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3665⟩,⟨(R u70 Z667 70),(R u113 (R u65 Z1685 65) 113),Z2810,Z3875⟩,⟨Z951,(R Z1952 u110 110),Z3097,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4118 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u32 Z1181 32),(R u48 (R u46 Z2342 46) 48),Z3445⟩,⟨(R Z495 u27 27),(R u90 Z1512 90),Z2691,Z3735⟩,⟨(R u71 Z729 71),(R u100 Z1778 100),Z2836,Z3902⟩,⟨Z998,(R u71 Z2000 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3988⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4138,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R u90 Z1321 90) u122 122),Z2396,Z3528⟩,⟨(R Z551 u44 44),(R Z1560 u27 27),(R u113 Z2745 113),Z3801⟩,⟨(R u65 Z821 65),(R u100 Z1849 100),Z2858,Z3928⟩,⟨Z1045,(R u57 Z2074 57),(R (R Z3313 u96 96) u112 112),Z4012⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4167,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u90 Z1405 90),(R u48 (R u46 Z2450 46) 48),Z3617⟩,⟨(R Z602 u5 5),(R u32 Z1608 32),Z2777,Z3835⟩,⟨Z905,(R Z1900 u69 69),Z2903,Z3944⟩,⟨(R u70 Z1091 70),Z2203,Z3339,Z4034⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
    have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
    exact refute (finish_target 6 217 checked2 prog3 ready3)
