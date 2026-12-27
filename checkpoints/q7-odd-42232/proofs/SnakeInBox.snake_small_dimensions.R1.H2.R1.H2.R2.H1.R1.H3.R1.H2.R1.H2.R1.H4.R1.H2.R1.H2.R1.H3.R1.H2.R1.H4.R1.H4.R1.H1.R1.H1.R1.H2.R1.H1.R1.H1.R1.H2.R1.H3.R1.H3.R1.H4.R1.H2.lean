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
private def s2472533 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 136904835915945) (lf 17314365458) (lf 17314365458)) (node (lf 4228243495) (lf 3080313) (lf 4228243495) (lf 4228243495)) (node (lf 15503909063) (lf 3342673) (lf 15503909063) (lf 15503909063)) (node (lf 16711885015) (lf 1917034) (lf 16711885015) (lf 16711885015))) (node (node (lf 116558702772373) (lf 7315742797) (lf 116558702772373) (lf 116558702772373)) (node (lf 97318457409704) (lf 2089087) (lf 97318457409704) (lf 97318457409704)) (node (lf 630853) (lf 3391851) (lf 630853) (lf 630853)) (node (lf 8389353549) (lf 138552827412566) (lf 8389353549) (lf 8389353549))) (node (node (lf 4228112407) (lf 1957999) (lf 4228112407) (lf 4228112407)) (node (lf 16980091053) (lf 141304291852528) (lf 16980091053) (lf 16980091053)) (node (lf 16040714439) (lf 3506553) (lf 16040714439) (lf 16040714439)) (node (lf 52232909938719) (lf 138555109113976) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 26940786663461) (lf 132507192058063) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441184869865881632) (lf 3211535) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 14497259668) (lf 1245208) (lf 14497259668) (lf 14497259668)) (lf 7181492323))) (node (node (node (lf 1679517) (lf 16712016041) (lf 1679517) (lf 1679517)) (node (lf 12819226795) (lf 25233924152) (lf 12819226795) (lf 12819226795)) (node (lf 15638143173) (lf 3318163) (lf 15638143173) (lf 15638143173)) (node (lf 14564368537) (lf 2080894) (lf 14564368537) (lf 14564368537))) (node (node (lf 118208171548823) (lf 68727060930605) (lf 118208171548823) (lf 118208171548823)) (node (lf 1351829) (lf 210015244501054) (lf 1351829) (lf 1351829)) (node (lf 15906480325) (lf 3457393) (lf 15906480325) (lf 15906480325)) (node (lf 696349) (lf 128658296356966) (lf 696349) (lf 696349))) (node (node (lf 14966579355) (lf 62129856929839) (lf 14966579355) (lf 14966579355)) (node (lf 1040447) (lf 3195139) (lf 1040447) (lf 1040447)) (node (lf 1513271052884099148) (lf 3391869) (lf 1513271052884099148) (lf 1513271052884099148)) (lf 122610245099727)) (node (node (lf 7181000739) (lf 140203773485231) (lf 7181000739) (lf 7181000739)) (node (lf 13557612740) (lf 3309861) (lf 13557612740) (lf 13557612740)) (node (lf 1761367) (lf 131951596797976) (lf 1761367) (lf 1761367)) (lf 1892455))) (node (node (node (lf 1433759) (lf 13355929156955920744490) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 140754200363192) (lf 16040583343) (lf 16040583343)) (node (lf 1663051) (lf 3375461) (lf 1663051) (lf 1663051)) (node (lf 14899962058) (lf 128657088397396) (lf 14899962058) (lf 14899962058))) (node (node (lf 10330428900450345582600) (lf 132507057873069) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8120639513) (lf 140754603065534) (lf 8120639513) (lf 8120639513)) (node (lf 6375989319) (lf 3424627) (lf 6375989319) (lf 6375989319)) (node (lf 1826911) (lf 139653412798566) (lf 1826911) (lf 1826911))) (node (node (lf 2617548835) (lf 69826438324327) (lf 2617548835) (lf 2617548835)) (node (lf 8523341855) (lf 3482023) (lf 8523341855) (lf 8523341855)) (node (lf 6107603027) (lf 3539325) (lf 6107603027) (lf 6107603027)) (lf 140202699612319)) (node (node (lf 4094042157) (lf 1974385) (lf 4094042157) (lf 4094042157)) (node (lf 1745093) (lf 3440961) (lf 1745093) (lf 1745093)) (node (lf 122609976533143) (lf 126455112319016) (lf 122609976533143) (lf 122609976533143)) (lf 130857454854310))) (node (node (node (lf 5570224147) (lf 1941613) (lf 5570224147) (lf 5570224147)) (node (lf 3288703017) (lf 208915598770236) (lf 3288703017) (lf 3288703017)) (node (lf 129207314800843) (lf 3359079) (lf 129207314800843) (lf 129207314800843)) (node (lf 745557) (lf 139652204838996) (lf 745557) (lf 745557))) (node (node (lf 12684861595) (lf 139104396091565) (lf 12684861595) (lf 12684861595)) (node (lf 499757) (lf 141304359002353) (lf 499757) (lf 499757)) (node (lf 13893198023) (lf 3408249) (lf 13893198023) (lf 13893198023)) (node (lf 8523604055) (lf 139653681234026) (lf 8523604055) (lf 8523604055))) (node (node (lf 1315075283132653602) (lf 69826438291503) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1441185969646010416) (lf 3195149) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 12470404365078758055954) (lf 3441023) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 193520355377184)) (node (node (lf 15906218149) (lf 141303419347177) (lf 15906218149) (lf 15906218149)) (node (lf 179227241070663) (lf 3162439) (lf 179227241070663) (lf 179227241070663)) (node (lf 122060220711062) (lf 1736788) (lf 122060220711062) (lf 122060220711062)) (lf 136905372803303)))) (node (node (node (node (lf 11275534473) (lf 15638257833) (lf 11275534473) (lf 11275534473)) (node (lf 11879702695) (lf 25233924152) (lf 11879702695) (lf 11879702695)) (node (lf 15637995717) (lf 3162451) (lf 15637995717) (lf 15637995717)) (node (lf 14564384921) (lf 1966192) (lf 14564384921) (lf 14564384921))) (node (node (lf 1237015) (lf 7315742765) (lf 1237015) (lf 1237015)) (node (lf 131953275011240) (lf 69826438225983) (lf 131953275011240) (lf 131953275011240)) (node (lf 14027432139) (lf 3375473) (lf 14027432139) (lf 14027432139)) (node (lf 8389353501) (lf 139652339056726) (lf 8389353501) (lf 8389353501))) (node (node (lf 6375858207) (lf 62129856929895) (lf 6375858207) (lf 6375858207)) (node (lf 16980091037) (lf 141304157634800) (lf 16980091037) (lf 16980091037)) (node (lf 16040845519) (lf 3539321) (lf 16040845519) (lf 16040845519)) (node (lf 69825364451407) (lf 139654620758136) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 26940786663433) (lf 132507192058031) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630405) (lf 3244303) (lf 1630405) (lf 1630405)) (node (lf 118761551593620) (lf 117657945423896) (lf 118761551593620) (lf 118761551593620)) (lf 195720318304324))) (node (node (node (lf 1679533) (lf 1925227) (lf 1679533) (lf 1679533)) (node (lf 16040452267) (lf 141303956185305) (lf 16040452267) (lf 16040452267)) (node (lf 1044953874094915720) (lf 3440993) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 136903762026649) (lf 117661971955796) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 10604445847) (lf 8389501005) (lf 10604445847) (lf 10604445847)) (node (lf 103366442385556) (lf 141304358887647) (lf 103366442385556) (lf 103366442385556)) (node (lf 1062963875027697860) (lf 3482023) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1024077) (lf 131956831289446) (lf 1024077) (lf 1024077))) (node (node (lf 14966579351) (lf 69826572574823) (lf 14966579351) (lf 14966579351)) (node (lf 8523341871) (lf 3219847) (lf 8523341871) (lf 8523341871)) (node (lf 16174948557) (lf 3416479) (lf 16174948557) (lf 16174948557)) (lf 140202699612375)) (node (node (lf 11678351531) (lf 140203773452463) (lf 11678351531) (lf 11678351531)) (node (lf 1613893) (lf 3457325) (lf 1613893) (lf 1613893)) (node (lf 52232641470535) (lf 138548666662936) (lf 52232641470535) (lf 52232641470535)) (lf 1612349146651181126))) (node (node (node (lf 1695903) (lf 130857723322570) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 140754200232120) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1486237360290627659) (lf 3391845) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 14899962010) (lf 131955623329876) (lf 14899962010) (lf 14899962010))) (node (node (lf 10604478619) (lf 139104127639757) (lf 10604478619) (lf 10604478619)) (node (lf 16711622825) (lf 140754602934462) (lf 16711622825) (lf 16711622825)) (node (lf 7449862223) (lf 3473779) (lf 7449862223) (lf 7449862223)) (node (lf 6376087639) (lf 131957099724906) (lf 6376087639) (lf 6376087639))) (node (node (lf 2885984291) (lf 69826438324303) (lf 2885984291) (lf 2885984291)) (node (lf 12819218590) (lf 3547567) (lf 12819218590) (lf 12819218590)) (node (lf 5704933395) (lf 3359103) (lf 5704933395) (lf 5704933395)) (lf 1004422578034032798)) (node (node (lf 4094009381) (lf 1657386792662171728) (lf 4094009381) (lf 4094009381)) (node (lf 14295867589) (lf 3522881) (lf 14295867589) (lf 14295867589)) (node (lf 122060287959238) (lf 128654135607336) (lf 122060287959238) (lf 122060287959238)) (lf 127558852591782))) (node (node (node (lf 1220629) (lf 7584194667) (lf 1220629) (lf 1220629)) (node (lf 7583703085) (lf 17181941996) (lf 7583703085) (lf 7583703085)) (node (lf 15772377291) (lf 3408231) (lf 15772377291) (lf 15772377291)) (node (lf 745549) (lf 119861129461846) (lf 745549) (lf 745549))) (node (node (lf 12684861589) (lf 1135039063399416012) (lf 12684861589) (lf 12684861589)) (node (lf 499741) (lf 141304224751857) (lf 499741) (lf 499741)) (node (lf 14966972619) (lf 3424633) (lf 14966972619) (lf 14966972619)) (node (lf 8523604047) (lf 136355548954736) (lf 8523604047) (lf 8523604047))) (node (node (lf 56628003282983) (lf 132507192090855) (lf 56628003282983) (lf 56628003282983)) (node (lf 1441185969646010400) (lf 3293453) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1744981) (lf 3473791) (lf 1744981) (lf 1744981)) (lf 843875)) (node (node (lf 15906349229) (lf 9445818464107210014896) (lf 15906349229) (lf 15906349229)) (node (lf 1761479) (lf 3227975) (lf 1761479) (lf 1761479)) (node (lf 14564384981) (lf 1753174) (lf 14564384981) (lf 14564384981)) (lf 16175145191)))) (node (node (node (node (lf 147339658756124) (lf 16712081641) (lf 147339658756124) (lf 147339658756124)) (node (lf 12819243183) (lf 25233924152) (lf 12819243183) (lf 12819243183)) (node (lf 15638143175) (lf 3359063) (lf 15638143175) (lf 15638143175)) (node (lf 136903762043033) (lf 2031736) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 47830433718291) (lf 8389533805) (lf 47830433718291) (lf 47830433718291)) (node (lf 1515669) (lf 210015244632158) (lf 1515669) (lf 1515669)) (node (lf 15906480331) (lf 3408241) (lf 15906480331) (lf 15906480331)) (node (lf 696397) (lf 131956025983066) (lf 696397) (lf 696397))) (node (node (lf 10671579287) (lf 69826572574827) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 3162371) (lf 1564735) (lf 1564735)) (node (lf 7583965263) (lf 3187075) (lf 7583965263) (lf 7583965263)) (node (lf 69825364451359) (lf 139654889193596) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 26940786647049) (lf 140203907735727) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663173) (lf 3490073) (lf 1663173) (lf 1663173)) (node (lf 14295793812) (lf 126454038577176) (lf 14295793812) (lf 14295793812)) (lf 195720318304292))) (node (node (node (lf 13691617436) (lf 13355938164705535475786) (lf 13691617436) (lf 13691617436)) (node (lf 12819226791) (lf 141303956185273) (lf 12819226791) (lf 12819226791)) (node (lf 1044953874766020744) (lf 3490145) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16711884953) (lf 119860995244116) (lf 16711884953) (lf 16711884953))) (node (node (lf 10330428900450345598996) (lf 8389500973) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825541145) (lf 141304358756543) (lf 3825541145) (lf 3825541145)) (node (lf 5436465223) (lf 3359091) (lf 5436465223) (lf 5436465223)) (node (lf 1024029) (lf 136354877866086) (lf 1024029) (lf 1024029))) (node (node (lf 14966841503) (lf 69826572574799) (lf 14966841503) (lf 14966841503)) (node (lf 8523341855) (lf 3326211) (lf 8523341855) (lf 8523341855)) (node (lf 131955422773452) (lf 3441021) (lf 131955422773452) (lf 131955422773452)) (lf 122610245099679)) (node (node (lf 15704883371) (lf 8855513644349823500462) (lf 15704883371) (lf 15704883371)) (node (lf 5704884293) (lf 3178801) (lf 5704884293) (lf 5704884293)) (node (lf 1540282755446358086) (lf 139648178307096) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 1612349146651181094))) (node (node (node (lf 1695919) (lf 129758144315562) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 136904768684216) (lf 1450033) (lf 1450033)) (node (lf 14698520779) (lf 3424613) (lf 14698520779) (lf 14698520779)) (node (lf 122060489179290) (lf 136353669906516) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 499741) (lf 139104127639725) (lf 499741) (lf 499741)) (node (lf 16711622809) (lf 140203706269886) (lf 16711622809) (lf 16711622809)) (node (lf 14027448523) (lf 3252619) (lf 14027448523) (lf 14027448523)) (node (lf 8523604059) (lf 136355146301546) (lf 8523604059) (lf 8523604059))) (node (node (lf 2751766563) (lf 69826438324271) (lf 2751766563) (lf 2751766563)) (node (lf 139650795946142) (lf 3383707) (lf 139650795946142) (lf 139650795946142)) (node (lf 6107619411) (lf 3383707) (lf 6107619411) (lf 6107619411)) (lf 1144036915261587614)) (node (node (lf 90673421238059478307651620) (lf 1657386792662171696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630279) (lf 3178821) (lf 1630279) (lf 1630279)) (node (lf 122060287959190) (lf 138549740404776) (lf 122060287959190) (lf 122060287959190)) (lf 1071984270166769830))) (node (node (node (lf 14295441557) (lf 62129722712109) (lf 14295441557) (lf 14295441557)) (node (lf 7583703081) (lf 17181941948) (lf 7583703081) (lf 7583703081)) (node (lf 5167996997) (lf 3424615) (lf 5167996997) (lf 5167996997)) (node (lf 1024091) (lf 128657222615126) (lf 1024091) (lf 1024091))) (node (node (lf 4228128799) (lf 1135039063399415980) (lf 4228128799) (lf 4228128799)) (node (lf 1024061) (lf 141304291885304) (lf 1024061) (lf 1024061)) (node (lf 16040714443) (lf 3449251) (lf 16040714443) (lf 16040714443)) (node (lf 8523603999) (lf 138554572243056) (lf 8523603999) (lf 8523603999))) (node (node (lf 127005338443943) (lf 140203907735787) (lf 127005338443943) (lf 127005338443943)) (node (lf 1441185969645944864) (lf 3326221) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 5704933445) (lf 3506559) (lf 5704933445) (lf 5704933445)) (lf 876643)) (node (node (lf 8707709976289488486564) (lf 9445818464107209818288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1892551) (lf 3342667) (lf 1892551) (lf 1892551)) (node (lf 136903762043093) (lf 1785946) (lf 136903762043093) (lf 136903762043093)) (lf 132506789404841)))) (node (node (node (node (lf 1417373) (lf 16175145129) (lf 1417373) (lf 1417373)) (node (lf 11745452199) (lf 25233924152) (lf 11745452199) (lf 11745452199)) (node (lf 15638077637) (lf 3424599) (lf 15638077637) (lf 15638077637)) (node (lf 16711885013) (lf 2064508) (lf 16711885013) (lf 16711885013))) (node (node (lf 47830836387863) (lf 7584194637) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548437) (lf 210015244632126) (lf 1548437) (lf 1548437)) (node (lf 14027432133) (lf 3441009) (lf 14027432133) (lf 14027432133)) (node (lf 1024085) (lf 139652607492186) (lf 1024085) (lf 1024085))) (node (node (lf 12819095707) (lf 62129856929871) (lf 12819095707) (lf 12819095707)) (node (lf 516127) (lf 3187075) (lf 516127) (lf 516127)) (node (lf 7583965261) (lf 3219847) (lf 7583965261) (lf 7583965261)) (lf 69825364418591)) (node (node (lf 7181017131) (lf 140203773485287) (lf 7181017131) (lf 7181017131)) (node (lf 1663175) (lf 3178789) (lf 1663175) (lf 1663175)) (node (lf 118761551593620) (lf 128653061865496) (lf 118761551593620) (lf 118761551593620)) (lf 195719646969892))) (node (node (node (lf 148439304618014) (lf 13355938164705535475754) (lf 148439304618014) (lf 148439304618014)) (node (lf 16040452263) (lf 140754200363224) (lf 16040452263) (lf 16040452263)) (node (lf 1044953874766004360) (lf 3514795) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1794139) (lf 126458065109076) (lf 1794139) (lf 1794139))) (node (node (lf 10330428900450345598984) (lf 139104396091627) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120639529) (lf 140754603065566) (lf 8120639529) (lf 8120639529)) (node (lf 7449747535) (lf 3391859) (lf 7449747535) (lf 7449747535)) (node (lf 8389304349) (lf 138553901154406) (lf 8389304349) (lf 8389304349))) (node (node (lf 270361) (lf 69826572574767) (lf 270361) (lf 270361)) (node (lf 8523341871) (lf 3449251) (lf 8523341871) (lf 8523341871)) (node (lf 5839167571) (lf 3473789) (lf 5839167571) (lf 5839167571)) (lf 140202699612367)) (node (node (lf 3288703013) (lf 9372026984762365821102) (lf 3288703013) (lf 3288703013)) (node (lf 178126521466949) (lf 3350935) (lf 178126521466949) (lf 178126521466949)) (node (lf 1540282755446358038) (lf 1376296) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 130857454854342))) (node (node (node (lf 13825851550) (lf 130857655943338) (lf 13825851550) (lf 13825851550)) (node (lf 7583703087) (lf 2072701) (lf 7583703087) (lf 7583703087)) (node (lf 129207314784459) (lf 3457381) (lf 129207314784459) (lf 129207314784459)) (node (lf 14698496154) (lf 138552693194836) (lf 14698496154) (lf 14698496154))) (node (node (lf 10537361557) (lf 139104396091597) (lf 10537361557) (lf 10537361557)) (node (lf 1548349) (lf 141304359002361) (lf 1548349) (lf 1548349)) (node (lf 14966989007) (lf 3375481) (lf 14966989007) (lf 14966989007)) (node (lf 6376054863) (lf 138554169589866) (lf 6376054863) (lf 6376054863))) (node (node (lf 3020234789) (lf 69826438291535) (lf 3020234789) (lf 3020234789)) (node (lf 4228358193) (lf 3178765) (lf 4228358193) (lf 4228358193)) (node (lf 5839151123) (lf 3408255) (lf 5839151123) (lf 5839151123)) (lf 778321)) (node (node (lf 15906218155) (lf 141303419363561) (lf 15906218155) (lf 15906218155)) (node (lf 179226167328839) (lf 3342661) (lf 179226167328839) (lf 179226167328839)) (node (lf 118761685827734) (lf 139649252048936) (lf 118761685827734) (lf 118761685827734)) (lf 130857387475110))) (node (node (node (lf 14295474325) (lf 8389501035) (lf 14295474325) (lf 14295474325)) (node (lf 11216124826914795126824) (lf 16980476092) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 663629) (lf 3457383) (lf 663629) (lf 663629)) (node (lf 745501) (lf 131955757547606) (lf 745501) (lf 745501))) (node (node (lf 6375612447) (lf 1080994218401956012) (lf 6375612447) (lf 6375612447)) (node (lf 8389107757) (lf 141304291885296) (lf 8389107757) (lf 8389107757)) (node (lf 14966972615) (lf 3473785) (lf 14966972615) (lf 14966972615)) (node (lf 69825364451415) (lf 139654083887216) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 15436415143) (lf 140203907735783) (lf 15436415143) (lf 15436415143)) (node (lf 1441185969377509408) (lf 3162383) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 14497259716) (lf 3539327) (lf 14497259716) (lf 14497259716)) (lf 811043)) (node (node (lf 4228259887) (lf 24831082578) (lf 4228259887) (lf 4228259887)) (node (lf 15503909063) (lf 3211601) (lf 15503909063) (lf 15503909063)) (node (lf 119311441764505) (lf 1884262) (lf 119311441764505) (lf 119311441764505)) (lf 16712016103)))))
set_option maxRecDepth 65536 in
private def p2472533 : Prog := (q (q (q (q (q (q (q (q (w 0xa0c1968355066d 0xb3c1a643c784fe 0xf2e170800e8793 0x6421e6c0ff02e5) (w 0x8cc00643cf839e 0xcdc1404233846a 0xb14000423585aa 0xf4612181ec858b)) (q (w 0xb2e00282cb05b1 0xb4418b42d985c2 0xb86195831e85a3 0xc5e189834b0671) (w 0xa6a18fc2b9055d 0x24400b43d3824a 0x77410d820e87ab 0x5060a083d4841f))) (q (q (w 0xc621eac1db03c9 0x5ec0bb43d786aa 0xbee19a82fa87b3 0xc1c19ac33d06b1) (w 0xf7607f83d887b7 0xf7e16a83370511 0xcda1f0c1cb02f1 0xd4a1ebc1eb07ae)) (q (w 0xf9619b83e386aa 0xa121f3c0b30529 0x7340bc43e987ca 0xfb60da82a887d7) (w 0x9d21a4c34b0691 0xfbe1a982d50646 0x4ce1548133054d 0xa0a1f8c20907cd)))) (q (q (q (w 0xfce17882cf0676 0xa9a167c2cf0675 0xc3c1724335866a 0x8e611c800c85cb) (w 0xa92189c34b0625 0x23400b433b87d2 0x8d611a835287d3 0x3fc0f74353854e)) (q (w 0xfde0dc82a887eb 0xfe60ed824b03d9 0x7aa1fdc2090521 0x8e21fec24b03b6) (w 0xf8c1884239846e 0xffe12b82a48623 0xc12200c01d02c1 0xcf4183430586aa))) (q (q (w 0x100e1678280860f 0xa02202c2350551 0x3fc0bb4407862e 0xb1616382c48813) (w 0xb2163c2d70009 0x1bc06c42d7809e 0xb64007406f80e6 0xb261a382c885b3)) (q (w 0xd1e0ee821b03c5 0x78a205c21f0531 0x3b60ee822101da 0x9d21e4c3c90629) (w 0xf24205406180c2 0x103e12881ea881b 0xa1a169c2d305e5 0xae414d42878162))))) (q (q (q (q (w 0x104602780da85e7 0x3241f644138192 0xf1e0a783c687db 0xa4220ac40703c9) (w 0x91415242918166 0x106604e8274882f 0xb5616a832d04fd 0xd64196c33d0639)) (q (w 0x107610c81e28837 0xc32191c3550645 0xf5c140430d861e 0xb8e171800e861f) (w 0xca21aac0c9054d 0x106c15443298656 0xf7c18c43d787fa 0xf360bd83cc87bf))) (q (q (w 0xaba18ac33d0629 0xec11c441b856e 0xb7e1a282de883f 0x10860ed81dd0751) (w 0x64a211c17d02c1 0x30c14e4425808e 0xcbe197827e884f 0x6dc0ec812d02d9)) (q (w 0xc7619a831c836f 0x1ec01c83d30019 0xa7419ac1930322 0x24003823e8853) (w 0xbe61a282f88857 0x2e11d800b0479 0x9d414c83490649 0x8f60ed81ec8477)))) (q (q (q (w 0xc621c6c1550719 0x72c15a43198646 0x10b607d81728647 0xb6a164c2c90001) (w 0xaa216dc0050612 0xb7c0074309837a 0xb7e1a58320801f 0x12000c2cd0001)) (q (w 0xbac03a400585ba 0x566181815880eb 0x9fa166c33304fd 0xcac03a427f8662) (w 0xb761a5832e80eb 0x56213fc33d04fd 0xbbc0004159868a 0x1617780048003))) (q (q (w 0x382175c05707a9 0x85a177c04f015a 0x3a203bc21300ee 0x7fc14a43038236) (w 0x7c408281f68643 0x89410f83b2820b 0xcbe0ee81e28657 0x78a198c0bd0815)) (q (w 0xca199c421043e 0x90c106433d8092 0xee41df83b1068b 0xe0c20b83808697) (w 0x10be10f83b88817 0x1aa218c0c90551 0x5409d821700ee 0x4ee10f838080ef)))))) (q (q (q (q (q (w 0x43206cc0bd01b1 0x1d209fc137027e 0x7fc14740758446 0x19c03a4433830e) (w 0x15e02b80b90132 0x1d606880cf05b1 0x7941e582210595 0x886169835e8133)) (q (w 0xbd217cc2f905e9 0x54c1624435801e 0x6a40d282ca886f 0x10e60c38160834b) (w 0xf4e1e9833d032d 0x10a421c803b001a 0x10a614e829b00f6 0xcd614e83350535))) (q (q (w 0x2660ee82550131 0x51e113814704e5 0x1022113c14f02dd 0x53c1d144098306) (w 0x89e0dc82268873 0x10421fac1fb07e9 0x8b414c443b817a 0x32421d443d817e)) (q (w 0xbae11682ea8877 0x65a08fc11f03b1 0xc8221fc1910092 0x53c0b6418d831a) (w 0x11060bd815e8643 0x110e056804f01bd 0xfe4112806107a9 0x2fc114829880c3)))) (q (q (q (w 0x2b6056843a817f 0xa9a0fcc1f90529 0x9ca067c0cf049e 0xb4416642298652) (w 0xd1c1888416859b 0x6840d180748877 0x70e0e182a480eb 0xf42222c0f30881)) (q (w 0x10c1e543d183c2 0x11401544478262 0xfe418c82748893 0x92c112808100fe) (w 0x111e16584468633 0xd416d82e900b1 0xa6403980510242 0xf540f183f900c2))) (q (q (w 0xc5419683490652 0x8941ac835706b6 0x9ca030c24b03b6 0x184152822503ae) (w 0x1cc22342db8496 0x78c14c8121006a 0xc9418a834907aa 0x76c11282db064e)) (q (w 0x1841538319054a 0x35c13a40358496 0xcb41a483270532 0xa9c01a81eb0636) (w 0x8940ed824b00c2 0x18616681e2806b 0x3206bc11d01dd 0x10c2166c0c10186))))) (q (q (q (q (w 0x99c15842db8372 0x77e0ef82c485d3 0x36c17882cf050d 0x60c0ba4287809e) (w 0xb3e05e829882eb 0xbc612681bb0549 0xcda068c0d10611 0x94c007430985aa)) (q (w 0xc6609881ea801f 0xaca02ec05d03e9 0xaa20fac2b504ee 0x84a01ec03d007e) (w 0xaca01fc1910286 0x6fc15442778572 0xc6e06682d8837f 0x5b21abc251054d))) (q (q (w 0x7da1adc1550366 0xe4019426784ce 0xa1e058828687ab 0xc260ee83090501) (w 0xcfa1fcc01f02c1 0x26c16c42298452 0x109e2138232888f 0xa0bec17d02bd)) (q (w 0x832225c0b3016a 0x5240ec444d8436 0xb2c18083cb007a 0xc5c0f3403d800a) (w 0x46c0c843018502 0x113e1228354862f 0x71e01381c702dd 0xb2a04bc097088d)))) (q (q (q (w 0xfc20d0c1a30342 0x6041f341a3830e 0x2bc14143e78412 0x1c6038809e888f) (w 0x8f204fc0cd07ed 0x20612c82a70102 0x592059c0b307f5 0x78420740cd803a)) (q (w 0x1de0a1807687f7 0xcca207c1dd0899 0x23c00b420b8416 0xcce048826c811f) (w 0x532226c0e50321 0x78a091c1350246 0x114019413583b6 0x114e13582b488a3))) (q (q (w 0x1aa213c4270535 0x4f40c8406b8112 0x3408a81908113 0x1ec03c80aa88ab) (w 0x73c0e8801680f3 0x115e13582b08157 0x4cc0e281a10795 0xce41a480bf0552)) (q (w 0x33e19b83e3019e 0x70a03ac0bf00e9 0xf8c0678075049a 0x1d619c83370692) (w 0xa6c05fc2370599 0x27422140cf853a 0x68605883608267 0x5f401d81290019))))))) (q (q (q (q (q (q (w 0x954007403b8846 0x5f61f98132801f 0x8ea0e1c2c30565 0x98c00b41c5813a) (w 0xae4067423784c2 0x5fe0bf84008477 0x8f2126c0e5032d 0x77403043df87be)) (q (w 0xe4421d839280c3 0x10ec1db43f38732 0xe52211c3bd078a 0x69c1cc443b834e) (w 0x116611081328887 0x116e1df81b9073d 0xf041ab83110415 0xe7a1dac3b5075a))) (q (q (w 0xeda22ec393029e 0xcac0f1445f868e 0x117e22f83bc88c3 0x582230c31308c2) (w 0xdc01944638212 0x1340238194806f 0xed61da83c2832b 0xa0a223c44706ed)) (q (w 0x86c1de44658342 0x2b2233c32b076e 0xafc14940ad8442 0xa4e01a83ba8443) (w 0xeee1cc81a70789 0xaf2234c32b0531 0x41c13e8205055a 0x7da042c0850122)))) (q (q (q (w 0x10ec1e0446b8206 0xa0423083388877 0x3ac23584210876 0xb441a782ce88c3) (w 0xcac1a7c1e305a3 0x7fc1c3842101d6 0x214046809108c2 0xa6a042c0e50322)) (q (w 0xe414f42ad855a 0xcae0ea817708a2 0xd1e1dc8347077d 0x42400a81030655) (w 0x65c0428191055a 0xa7a042c01101ca 0x69c1e0410387aa 0x3941e78016855b))) (q (q (w 0x214072819501aa 0x11c01b8462810b 0x10c2042c085049a 0x5406940ad815a) (w 0x356048821281a7 0x35400b80770321 0xeb203bc0e5032a 0x3561e183c10526)) (q (w 0x5f203bc0770109 0x24415740858162 0xeac12883b28123 0x92c12283a882fb) (w 0xb44105417d82fa 0x69c1c84195843e 0xa4e06483b4843f 0xb461c0813b065d))))) (q (q (q (q (w 0xa0419b83e30861 0xda149c2930657 0xb6c1ce40498092 0x64402481968723) (w 0x5840e880368093 0xb421cec44d049a 0xcbc10f42d18622 0xa0419c831308be)) (q (w 0xc4623380eb0876 0xcbe1bf824b0705 0x22e109808b0429 0xa7a10ac33708c9) (w 0xed608b83ad859a 0xa9201fc119007d 0x10e41cc4119865e 0xf3e10f83b6865f))) (q (q (w 0xca1eac24b06a9 0xeba019c197087e 0x1221c7c38f034e 0x20416c443981ca) (w 0x82e206820a85b3 0x91620b824507dd 0xf121f7c17d0549 0x5a105c3b90416)) (q (w 0xfe21f803f0116 0x22e09b814304f9 0x4de13e808303ed 0x22e00b80a10115) (w 0xa4c1e280bd0415 0x4da050c1b101d6 0xaf40458263020e 0x1c07180a103fa)))) (q (q (q (w 0x10fc01f8197067a 0x69c1f9408b81ca 0x3ac045842301e2 0x22e072803f0362) (w 0xf1a050c195079d 0xe5c1ba83a1015e 0x81c21080a10782 0xfc07580f103f6)) (q (w 0x22e04580e50396 0xfc04580f10621 0x10fc081408b81ca 0x39404580a1832e) (w 0x814045c0e50322 0xecc22e806081c7 0xe1c16883ee80c3 0x3ac07881ff0776))) (q (q (w 0x6c4072803f0116 0x10641ba410381c6 0x24c1208061069e 0x78c189832500be) (w 0x7fc051842108ce 0x1c03680f10412 0x7440e5833d002e 0x3ac081824d039e)) (q (w 0x39401f808b00ee 0x62c200400781c6 0x2840038190807f 0x3241c4400781ca) (w 0x18600f816480bf 0x3da036c0bd0389 0xbec16e813102d6 0xcec021813105c6)))))) (q (q (q (q (q (w 0xce412883df00b6 0xd5c19f82e107f6 0x2bc141833707c6 0xe041bf836f0842) (w 0x1de0d7831a8087 0x1a045c1ad0595 0x4d2049c0eb083a 0x286189822b0242)) (q (w 0x16e02d82590479 0x6f4045c08b0795 0x28403b40a38376 0x45c0a5812a80ef) (w 0x7aa071c22f075a 0x1c07140f7825a 0x6c418b4007845e 0x20405140438086))) (q (q (w 0x28417083e3087a 0xce419f83370692 0x96421e803c8103 0xd241f1830d04ae) (w 0xd0419d81ad0356 0xa040588339066e 0x10e021832a807b 0x186030801f08c5)) (q (w 0x38e17583c90879 0xa62021c0430709 0x1ce116841500e6 0x10a081c3b50425) (w 0x53c1bc4043840e 0xe41268164820f 0xa7414d8239083e 0x10c20183c28073)))) (q (q (q (w 0xb3c18b842e8257 0x4ac1a68043078a 0xa7413c829e825b 0xb7209ac12d0263) (w 0x10dc16e413782ba 0xb1c09b830100aa 0x81c1bb80570352 0xa0419f833903b6)) (q (w 0x30c22a40578732 0x30609681350182 0x3da061c1890801 0xb2c17f8149025e) (w 0x13c0d581ad03b2 0x3dc066836c81ef 0xb8404982eb0886 0xc2c19c833f0626))) (q (q (w 0xf0c138812b088e 0x3040d883b103b6 0x81c0218377078a 0xee407680568257) (w 0xce41898399000e 0xddc057812b0506 0x1e02183b10786 0x7b4097843501dd)) (q (w 0x1fc032806303ce 0x764018802d0082 0x13c14382ef023e 0x6c05b818906da) (w 0x56c0b2813102be 0xc341698093000e 0xd0c18982e105ca 0xa0c19c833f0682))))) (q (q (q (q (w 0x6c41d881db015e 0xf0c060812b06ee 0xe5a003c2070086 0xef2016c393006a) (w 0x1cc03b403187aa 0xaa41258259077a 0xffc1a481db054a 0xce419b808107c6)) (q (w 0xf8c01840418502 0x1041408031866e 0x1c06a838f005a 0x24c0668368805b) (w 0xce40408313007a 0xc4140803503b6 0x93c05140318502 0x10f40eb81ab04e6))) (q (q (w 0xce419f83490652 0xd61d78281044a 0x6ac0d6824f0635 0x10f415282f10552) (w 0xce419b834907c6 0xeac1d780350502 0x1c06a802d0062 0xf4c166402d8712)) (q (w 0xcd414d829d0856 0xb400382c1084e 0x4940248164800f 0xa7414d82cd0252) (w 0xc615c8426805b 0x84a01ac1a7070d 0xf6003825d0236 0xac2020c03506f1)))) (q (q (q (w 0x8c408d821700d6 0x1c12e803d04f2 0x59408d8048807b 0x36030800c8087) (w 0x59401b804703e9 0xcc410f40578326 0xce41a4838700c3 0x3da035c28100c7)) (q (w 0xea41b9836705d6 0x4241ce40738662 0x1ca02bc00700ae 0xd24170830d0186) (w 0xce419f83410626 0x6c401e842104e2 0xe1c140820700ae 0x4c201ec03d00d6))) (q (q (w 0x1c01e82f3017e 0x11c01b4007870a 0xd1201bc19302ca 0x44136403d83c2) (w 0x90c20740478026 0x4e00980d280af 0xe041c1805706fd 0x444140833905be)) (q (w 0xe1400383170322 0x15e0448332800f 0x9fa035c205000d 0xdec039c1db029e) (w 0xe0c11282cf069a 0x1de1c3806b06f2 0x1fe20c827f064d 0x20600381810859)))))))) (q (q (q (q (q (q (q (w 0x294110407780ee 0x1ac003818702c6 0x90c1dc40a381e2 0x61c0af40af82fa) (w 0x4c19940bf81e2 0x1a060c2b3055e 0xe3c03bc077017e 0xd92051c0a3017f)) (q (w 0xb4c06281330186 0xb3c1208351056a 0xeac112837100da 0x1c03b83af0412) (w 0x1ae03580bf0146 0xd62036c2bb019d 0xd540a7807784fe 0x76c1c483790496))) (q (q (w 0x204051c38306f6 0x206003806b00da 0xdfa010c02100f1 0x109c02b40798102) (w 0xadc159841b00da 0x15e03c806b000e 0x1e60b0843902bd 0x1ac02b84290516)) (q (w 0x55c1624007800e 0x1ae036804080af 0xadc03584270181 0x2fe1c480818082) (w 0x116c0ed80770861 0xd6203bc3ab08ba 0xdec125835500e6 0x1ac03b837f06f2)))) (q (q (q (w 0x43a039c0bf0102 0x644225812301ca 0x1ac0398181052a 0x4740894007800e) (w 0xee03d803a80e7 0x64203bc1e9015d 0x94c04c40818396 0x1de13880768133)) (q (w 0x44a057c225077d 0xd205fc40f01da 0x53c03f40c180da 0xe041b7821b0486) (w 0xdec21380b30706 0x28c0608035056e 0x76c1bf83790182 0x28e1c2807f86fe))) (q (q (w 0xa3a04ec09d0489 0x2741b740b38412 0x64a04ec3810706 0x24c18140c18892) (w 0xf9c03f409381ea 0xff40ed8092818b 0xe0410d809c8127 0xcb418a837f0126)) (q (w 0xa541c1811906b2 0x31400381b1016a 0x24e1c4807f030a 0x3241b8813306c9) (w 0x42c093814c813b 0xac0bb40cf821a 0x3241eb80f50302 0xd7c1698383013a))))) (q (q (q (q (w 0x1c0e681b10232 0xe24062809300fe 0x72c003409380d6 0xdea003c07f0126) (w 0x4e40f7407f820e 0x23c0f74093827a 0x5040f8408f83e6 0x5b204ec08f07d2)) (q (w 0x7ba062c37b00fe 0x632069c26b01fa 0x39c04740b5816a 0x61c05940938126) (w 0x1e60c380788167 0xa0206ac0e703dd 0xe2072c21b0452 0x77410640398572))) (q (q (w 0xef420783b681db 0x2f605e846881ef 0x3de1a482df01ee 0x41e159825f0585) (w 0xd8a074c0fd01d1 0xb740ab801905ae 0xbd402b81588033 0x56c16e812101de)) (q (w 0x8640f1821100d2 0xb7c18980a7053e 0xe040ee801903ba 0xa2419c834105ca) (w 0x30c0d081110036 0x72c0c781650092 0x454006401981e2 0x20c04380d300fa)))) (q (q (q (w 0x3608280a70152 0xe0c1bf803d0701 0x34140833905be 0x57c0b280490222) (w 0x3c400c84670016 0x44407b400b8156 0xce412081650092 0x2c155802d0502)) (q (w 0x1e41c2400b81e2 0xe02005c00b001b 0xa1419c82df01da 0x29c0d0829f0432) (w 0xdc06682b50482 0x2c0c8811102ca 0x1e401b81c28033 0x3407880190016))) (q (q (w 0xe1a005c0f10086 0xce41a483810662 0x2c01c838508ca 0x2e07880cd00f2) (w 0x2e00580f10085 0xde2006c20300b9 0x53c18440198016 0x72c00dc37b0032)) (q (w 0xd201bc3850702 0x7fc04e8457056e 0x1c0e781d10032 0x85a01bc0370016) (w 0x3d413380870236 0xc1413481b10642 0x72c1bd8037066e 0xe61c282810032)))))) (q (q (q (q (q (w 0xa0419b83050189 0x2c0d881cb0146 0x78c0758302807b 0xdfc08181db0432) (w 0xa0419c831304d2 0x2c0e580370146 0x10401c803d01ea 0x7fc04e40398016)) (q (w 0x1c0e881cf007b 0xadc1c340438016 0x2c003804305d2 0x6201bc0370072) (w 0xde0558037034e 0xe60fb80e70321 0xe2021c265063d 0xdc229826b011a))) (q (q (w 0x644088840e8073 0xb7c01b837f0486 0xe0414080390672 0xdc02183170706) (w 0xa0400580628073 0xe1401b83170072 0x114c008803c8073 0x2c01c8007006e)) (q (w 0x91c0724015802a 0xe1400d83808073 0x26c10e82748037 0x6601a8018807b) (w 0x6a01ac1070569 0x64a00dc037062e 0x404021c3eb008a 0xdc13b826d002e)))) (q (q (q (w 0x11600a801b0646 0x5400b8425006a 0x10841874035806e 0xd412080f5071e) (w 0x5c21280450646 0x2c01b801b002a 0xdc00a80170086 0xa40ba40358036)) (q (w 0x6c08d80808087 0xc8a01ac035008b 0xd4024c0890026 0xf8201ac0370036) (w 0x9b402180ff0182 0x5c212832304ee 0x12401b801b002a 0xab4022801b006e))) (q (q (w 0x2e01a800b072a 0xdc00582b70669 0x804148400b8032 0xa041f2840a802b) (w 0x6400583888033 0xe9a00cc3850362 0x53c1cd401b8332 0x2c0ea403582a2)) (q (w 0x6d41be403783a6 0x11601a838c8087 0xd602280350715 0xd2022c1dd0701) (w 0xdf201ac32f0016 0x61c03540498332 0x7e4052816080af 0xdf202bc06b00ae))))) (q (q (q (q (w 0x6cc1c4805d8016 0xa411b40638372 0x23a014c40907ea 0xa7a034c1710096) (w 0x4fc067406b8466 0x2060cc839880fb 0xaca041c3f90465 0x4e00982b10286)) (q (w 0xac40238143006d 0x5ca023c2b70566 0x134157407d80fa 0x5541be404d8562) (w 0x44049408786f6 0x4606a813d04de 0x1ec14e828d0041 0x494008823f0856))) (q (q (w 0x1b403c80070016 0x4408a83ac8023 0x10ac1d640118066 0x2603680110012) (w 0x2403c80b5000d 0x4602783688013 0x12010c06306f5 0xe92002c2f7033e)) (q (w 0x5a40d9845b0016 0x60c00c81728067 0x1b4023401981fe 0x18e05082d8808f) (w 0xc0ff80ff00f9 0xc62001c18107e2 0x5a03cc3ff04ae 0x5ba03dc1cd0392)))) (q (q (q (w 0x9e0aa81c1004e 0x1f6005819d06f9 0xa7203bc0770761 0x71a01dc29b0076) (w 0xc72044c09f07b6 0x16e02d82590196 0xdb402c80c70109 0x92400c80670796)) (q (w 0x1cc05f834b0422 0xefc10d83c3031e 0xe200cc3b903ba 0xbf400c4039828a) (w 0xb2421b800105ce 0x1ec0c8400182a6 0x90408880ff001a 0x83c10883770762))) (q (q (w 0x144029805507a2 0xc2401a80390002 0xc4c16f82e1068e 0xa0420a8339067e) (w 0xee41cc821b03ba 0xf0c1df8427005a 0x3600d80018582 0x51c01e800501ad)) (q (w 0xefc10d80770696 0x1619483b903ba 0x48407c82f901dd 0x7a422083a306b6) (w 0xcdc16f8305000a 0xa0401c8339067e 0xe641e183bf074e 0x101c1a380eb0772))))))) (q (q (q (q (q (q (w 0xb041e1800d084e 0x2bc1e240018002 0xd2416740058002 0xf141e182810672) (w 0xeb2000c001000a 0x6240b340058106 0x66025802a801b 0xdc00b80910565)) (q (w 0x6e019839e802f 0x1b400b83330099 0x1a200bc047056e 0xf341ee81fb04c2) (w 0xafc219402b87ea 0x6f40d5808a805b 0x77c13f40338376 0x122012c2c7004a))) (q (q (w 0xd61bc8007800e 0xfc1bc80b5000d 0xe60ce8386806f 0xafa01ac1a30069) (w 0xde414b80b300fa 0x9201ec271034e 0x6dc04b80dd0172 0xb4c113811f0352)) (q (w 0xd741af8307061a 0xe2416d808906b2 0x1fc00a82b700be 0xf9c1bd802106f2) (w 0xd401e8387009e 0x560d1803706c2 0x54012c0570705 0x1f40164015806a)))) (q (q (q (w 0xb60d38379052e 0xd8402f84590861 0xd600a836f006e 0xf61c480250042) (w 0xde201ac0350711 0xe1c15b80490866 0x9c401e800b005a 0x15c01b8003004a)) (q (w 0x1e1bc80070007 0x38c02d80330159 0x541b7803706c2 0x1200ac00306fe) (w 0x240c3815f01e6 0x1600a8387000e 0xa8400280430069 0x541c3806d0706))) (q (q (w 0x109c0098016800b 0x141c48003056e 0xe2400382b70076 0x2c1be8039000a) (w 0xdf2001c0050712 0xb52002c00b0072 0x1e0058087008a 0x260ed807900c5)) (q (w 0xf62005c13b059d 0x4e21680fb0032 0xe12000c0030001 0x1200ac0030342) (w 0xc1ca40058062 0x6600182bc802f 0xb02012c0030709 0x6441be40038006))))) (q (q (q (q (w 0x160028388805b 0xdf2009c0c30025 0x46c1be4031822e 0x4e0bd80128067) (w 0xd60cd819f012d 0x3e068800f054d 0x3a2016c0310059 0x84202403181e2)) (q (w 0x30c00a403780be 0x7c11c80028073 0x3201dc29d053e 0x109a006c01d01e6) (w 0x3c40b240038006 0x85201dc03b003b 0x4c01d8025000e 0x7c00e40078186))) (q (q (w 0xdb2003c00700d6 0x10441b1401d850e 0xf8c169801d07ee 0x111414283370686) (w 0xb3405b80250072 0xd200ec00700be 0xdec0aa8027036e 0xc1418682d301c2)) (q (w 0x13c19b83410686 0x11141b0838308ca 0xe400e805d0476 0x1c16680b7004a) (w 0xefc0df839e803b 0x9e06483be803f 0x1c166800d0039 0x360198030800f)))) (q (q (q (w 0x36a00ec23506a9 0x10c2018c0df00e2 0x41c8844f0036 0x19404c401b846a) (w 0xc401780bb0172 0x44058841301be 0x5e40c1802306d2 0xb9416980ff02e6)) (q (w 0xce41a083430626 0x3c0d882ed04aa 0xf8c06882a9054e 0xecc0138281066e) (w 0xe02007c0010036 0x8d40078001089e 0x3c0be8354801f 0xa0419b83e30002))) (q (q (w 0x792000c003004a 0xb4c0d2822300de 0xa1419c83430626 0xf2c0ee800706f2) (w 0xa400a400384aa 0xa8c1c080010006 0x7401081bd0376 0xe04128837e8007)) (q (w 0x3c02f8352801f 0x1c1bc40038006 0xe24001832a801f 0x66400b4003804a) (w 0x6c401683ac8023 0x10c40008003045e 0xe24140833707c6 0xf8c1f64001804a)))))) (q (q (q (q (w 0x2040008281066e 0x1c0088001000e 0x66400740018002 0xe5c000c00100ba) (w 0x1e000836a8007 0x62007c001070d 0x402040118002 0x6b406880088003)) (q (w 0xb841bf8349087a 0xce419b83e3067e 0x2600783890506 0x22001c1990005) (w 0x30c001400980fa 0x26004800e8007 0xfdc1bd40178056 0xcdc1f1805f000a))) (q (q (w 0xd240058017050a 0x362002c2850672 0x18412d827b012a 0xb4c02f80110012) (w 0xd2416782190686 0x7ec00282850672 0x22002c07d0012 0x1d41c44009801a)) (q (w 0x119419b83e3003e 0x4c061805f000a 0x2f2004c0010012 0x2414183390692) (w 0x16007807d000a 0x4002817f0029 0x401b83888003 0xc004c07d0003)))) (w 0x1a000c00100ba 0x2400080050162 0x4a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2472533 : (runProg 5 (evenMask 217) (s2472533,get4 s2472533 0) p2472533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u29 := (R (R (R Z4063 u27 27) u91 91) u93 93)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2472533 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z2682,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,⟨(R u7 Z1127 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨(R u97 Z1786 97),Z3696,(R u97 Z1786 97),(R u97 Z1786 97)⟩,⟨(R u100 Z2257 100),(R (R Z4072 u27 27) u91 91),(R u100 Z2257 100),(R u100 Z2257 100)⟩⟩,⟨⟨(R (R Z469 u66 66) u73 73),(R u50 Z2759 50),(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨(R (R Z1210 u72 72) u96 96),Z3211,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,⟨(R u46 (R u6 Z1923 6) 46),Z3803,(R u46 (R u6 Z1923 6) 46),(R u46 (R u6 Z1923 6) 46)⟩,⟨(R u46 Z2337 46),Z4130,(R u46 Z2337 46),(R u46 Z2337 46)⟩⟩,⟨⟨(R u7 Z703 7),Z2806,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u90 Z1525 90),(R (R Z3315 u96 96) u112 112),(R u90 Z1525 90),(R u90 Z1525 90)⟩,⟨(R u71 Z2003 71),Z3863,(R u71 Z2003 71),(R u71 Z2003 71)⟩,⟨Z2395,Z4165,Z2395,Z2395⟩⟩,⟨⟨Z952,Z2838,Z952,Z952⟩,⟨(R (R u32 Z1613 32) u64 64),Z3384,(R (R u32 Z1613 32) u64 64),(R (R u32 Z1613 32) u64 64)⟩,⟨(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R Z4017 u27 27) u91 91),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,(R u57 Z2499 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u100 Z2693 100),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1150 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R u100 Z1839 100),Z3756,(R u100 Z1839 100),(R u100 Z1839 100)⟩,⟨(R u100 Z2264 100),(R (R Z4076 u27 27) u91 91),(R u100 Z2264 100),(R u100 Z2264 100)⟩⟩,⟨⟨Z507,Z2768,Z507,Z507⟩,⟨(R u90 (R u89 Z1303 89) 90),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u90 (R u89 Z1303 89) 90),(R u90 (R u89 Z1303 89) 90)⟩,⟨(R u70 Z1950 70),Z3829,(R u70 Z1950 70),(R u70 Z1950 70)⟩,⟨(R u48 (R u46 Z2342 46) 48),Z4153,(R u48 (R u46 Z2342 46) 48),(R u48 (R u46 Z2342 46) 48)⟩⟩,⟨⟨(R u71 Z727 71),Z2810,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u32 (R u29 Z1538 29) 32),Z3319,(R u32 (R u29 Z1538 29) 32),(R u32 (R u29 Z1538 29) 32)⟩,⟨(R (R Z2034 u8 8) u36 36),Z3874,(R (R Z2034 u8 8) u36 36),(R (R Z2034 u8 8) u36 36)⟩,Z2419⟩,⟨⟨(R u29 Z1022 29),Z2847,(R u29 Z1022 29),(R u29 Z1022 29)⟩,⟨(R (R (R u97 Z1687 97) u105 105) u113 113),Z3495,(R (R (R u97 Z1687 97) u105 105) u113 113),(R (R (R u97 Z1687 97) u105 105) u113 113)⟩,⟨Z2170,Z4028,Z2170,Z2170⟩,Z2594⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z2725 u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1156 71),(R (R Z3100 u122 122) u123 123),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1852,Z3775,Z1852,Z1852⟩,⟨(R (R (R Z2323 u105 105) u110 110) u125 125),Z4118,(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩⟩,⟨⟨(R Z553 u44 44),Z2783,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u32 Z1394 32),(R (R Z3259 u123 123) u125 125),(R u32 Z1394 32),(R u32 Z1394 32)⟩,⟨(R u7 Z1976 7),Z3837,(R u7 Z1976 7),(R u7 Z1976 7)⟩,⟨Z2382,Z4157,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z795 1),Z2817,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u29 Z1550 29),Z3335,(R u29 Z1550 29),(R u29 Z1550 29)⟩,⟨(R u57 Z2070 57),Z3879,(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2424⟩,⟨⟨(R u6 Z1071 6),Z2859,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨(R u100 (R u97 Z1721 97) 100),Z3616,(R u100 (R u97 Z1721 97) 100),(R u100 (R u97 Z1721 97) 100)⟩,⟨Z2214,Z4042,Z2214,Z2214⟩,(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2753,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u32 Z1174 32),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u32 Z1174 32),(R u32 Z1174 32)⟩,⟨Z1892,Z3784,Z1892,Z1892⟩,⟨(R u48 (R u46 Z2330 46) 48),Z4122,(R u48 (R u46 Z2330 46) 48),(R u48 (R u46 Z2330 46) 48)⟩⟩,⟨⟨(R u70 Z667 70),Z2794,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u32 (R u29 Z1483 29) 32),Z3292,(R u32 (R u29 Z1483 29) 32),(R u32 (R u29 Z1483 29) 32)⟩,⟨(R u71 Z1997 71),Z3859,(R u71 Z1997 71),(R u71 Z1997 71)⟩,⟨(R u48 Z2388 48),Z4161,(R u48 Z2388 48),(R u48 Z2388 48)⟩⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z2824,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,⟨(R (R u32 Z1609 32) u64 64),Z3373,(R (R u32 Z1609 32) u64 64),(R (R u32 Z1609 32) u64 64)⟩,⟨(R Z2086 u33 33),Z3883,(R Z2086 u33 33),(R Z2086 u33 33)⟩,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u70 Z1102 70),Z2896,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R (R (R Z1769 u3 3) u33 33) u36 36),Z3642,(R (R (R Z1769 u3 3) u33 33) u36 36),(R (R (R Z1769 u3 3) u33 33) u36 36)⟩,⟨(R (R Z2222 u105 105) u123 123),(R (R Z4066 u27 27) u91 91),(R (R Z2222 u105 105) u123 123),(R (R Z2222 u105 105) u123 123)⟩,Z2678⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u100 Z2683 100),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z1142 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R u100 Z1828 100),Z3697,(R u100 Z1828 100),(R u100 Z1828 100)⟩,⟨(R u100 Z2258 100),(R (R Z4073 u27 27) u91 91),(R u100 Z2258 100),(R u100 Z2258 100)⟩⟩,⟨⟨Z474,(R u50 Z2760 50),Z474,Z474⟩,⟨(R (R Z1215 u72 72) u96 96),Z3231,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,⟨(R u70 Z1935 70),Z3826,(R u70 Z1935 70),(R u70 Z1935 70)⟩,⟨(R u46 Z2339 46),Z4131,(R u46 Z2339 46),(R u46 Z2339 46)⟩⟩,⟨⟨(R u7 Z706 7),Z2807,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u90 Z1526 90),(R (R Z3316 u96 96) u112 112),(R u90 Z1526 90),(R u90 Z1526 90)⟩,⟨(R u71 Z2004 71),Z3864,(R u71 Z2004 71),(R u71 Z2004 71)⟩,⟨Z2396,Z4166,Z2396,Z2396⟩⟩,⟨⟨Z957,Z2839,Z957,Z957⟩,⟨(R u97 (R u65 Z1670 65) 97),Z3385,(R u97 (R u65 Z1670 65) 97),(R u97 (R u65 Z1670 65) 97)⟩,⟨(R (R Z2167 u105 105) u122 122),Z4022,(R (R Z2167 u105 105) u122 122),(R (R Z2167 u105 105) u122 122)⟩,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2700,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1152 71),Z3095,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R u100 Z1849 100),Z3760,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2265,Z4113,Z2265,Z2265⟩⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),(R u50 Z2770 50),(R (R (R Z521 u67 67) u73 73) u91 91),(R (R (R Z521 u67 67) u73 73) u91 91)⟩,⟨(R (R u90 Z1321 90) u122 122),Z3245,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,⟨(R Z1952 u110 110),Z3830,(R Z1952 u110 110),(R Z1952 u110 110)⟩,⟨(R u48 (R u46 Z2343 46) 48),Z4154,(R u48 (R u46 Z2343 46) 48),(R u48 (R u46 Z2343 46) 48)⟩⟩,⟨⟨(R u71 Z730 71),Z2811,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u32 Z1543 32),Z3320,(R u32 Z1543 32),(R u32 Z1543 32)⟩,⟨(R u100 Z2049 100),Z3875,(R u100 Z2049 100),(R u100 Z2049 100)⟩,Z2420⟩,⟨⟨(R (R (R Z1051 u69 69) u81 81) u93 93),Z2850,(R (R (R Z1051 u69 69) u81 81) u93 93),(R (R (R Z1051 u69 69) u81 81) u93 93)⟩,⟨Z1693,Z3531,Z1693,Z1693⟩,⟨Z2181,Z4030,Z2181,Z2181⟩,(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z2747 u113 113) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1158,(R (R Z3101 u122 122) u123 123),Z1158,Z1158⟩,⟨(R (R Z1874 u5 5) u33 33),Z3776,(R (R Z1874 u5 5) u33 33),(R (R Z1874 u5 5) u33 33)⟩,⟨(R (R (R Z2325 u105 105) u110 110) u125 125),Z4119,(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩⟩,⟨⟨(R (R (R Z627 u69 69) u73 73) u93 93),Z2787,(R (R (R Z627 u69 69) u73 73) u93 93),(R (R (R Z627 u69 69) u73 73) u93 93)⟩,⟨(R u90 Z1416 90),(R (R Z3260 u123 123) u125 125),(R u90 Z1416 90),(R u90 Z1416 90)⟩,⟨(R u7 Z1978 7),Z3839,(R u7 Z1978 7),(R u7 Z1978 7)⟩,⟨(R u48 Z2383 48),Z4158,(R u48 Z2383 48),(R u48 Z2383 48)⟩⟩,⟨⟨(R u1 Z798 1),Z2820,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R (R Z1581 u91 91) u93 93) u96 96),Z3339,(R (R (R Z1581 u91 91) u93 93) u96 96),(R (R (R Z1581 u91 91) u93 93) u96 96)⟩,⟨(R u57 Z2074 57),Z3880,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R Z2430 u112 112)⟩,⟨⟨(R u6 Z1074 6),(R (R Z2880 u52 52) u64 64),(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨(R u100 Z1730 100),Z3619,(R u100 Z1730 100),(R u100 Z1730 100)⟩,⟨(R (R Z2217 u105 105) u123 123),Z4043,(R (R Z2217 u105 105) u123 123),(R (R Z2217 u105 105) u123 123)⟩,(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨Z421,(R u50 Z2754 50),Z421,Z421⟩,⟨(R u32 Z1178 32),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u32 Z1178 32),(R u32 Z1178 32)⟩,⟨(R u97 Z1895 97),Z3786,(R u97 Z1895 97),(R u97 Z1895 97)⟩,⟨(R u48 (R u46 Z2331 46) 48),Z4123,(R u48 (R u46 Z2331 46) 48),(R u48 (R u46 Z2331 46) 48)⟩⟩,⟨⟨(R u70 Z676 70),(R Z2800 u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 (R u29 Z1484 29) 32),Z3301,(R u32 (R u29 Z1484 29) 32),(R u32 (R u29 Z1484 29) 32)⟩,⟨(R u71 Z1999 71),Z3860,(R u71 Z1999 71),(R u71 Z1999 71)⟩,⟨(R u48 Z2390 48),Z4162,(R u48 Z2390 48),(R u48 Z2390 48)⟩⟩,⟨⟨Z905,Z2833,Z905,Z905⟩,⟨(R (R u32 Z1610 32) u64 64),Z3378,(R (R u32 Z1610 32) u64 64),(R (R u32 Z1610 32) u64 64)⟩,⟨Z2117,Z3884,Z2117,Z2117⟩,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u70 Z1103 70),Z2907,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R u100 (R u97 Z1774 97) 100),Z3645,(R u100 (R u97 Z1774 97) 100),(R u100 (R u97 Z1774 97) 100)⟩,⟨(R u100 Z2251 100),(R (R Z4067 u27 27) u91 91),(R u100 Z2251 100),(R u100 Z2251 100)⟩,(R u100 Z2679 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u100 Z2690 100),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u71 Z1144 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R u100 Z1833 100),Z3716,(R u100 Z1833 100),(R u100 Z1833 100)⟩,⟨Z2259,(R (R Z4074 u27 27) u91 91),Z2259,Z2259⟩⟩,⟨⟨Z478,(R u50 Z2764 50),Z478,Z478⟩,⟨(R u90 (R u89 Z1298 89) 90),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u90 (R u89 Z1298 89) 90),(R u90 (R u89 Z1298 89) 90)⟩,⟨(R u70 Z1941 70),Z3827,(R u70 Z1941 70),(R u70 Z1941 70)⟩,⟨(R u48 (R u46 Z2340 46) 48),Z4136,(R u48 (R u46 Z2340 46) 48),(R u48 (R u46 Z2340 46) 48)⟩⟩,⟨⟨(R u71 Z723 71),Z2808,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1534,Z3317,Z1534,Z1534⟩,⟨(R u48 Z2019 48),Z3866,(R u48 Z2019 48),(R u48 Z2019 48)⟩,⟨Z2398,Z4167,Z2398,Z2398⟩⟩,⟨⟨Z963,Z2841,Z963,Z963⟩,⟨(R u97 (R u65 Z1673 65) 97),Z3437,(R u97 (R u65 Z1673 65) 97),(R u97 (R u65 Z1673 65) 97)⟩,⟨(R (R (R Z2168 u105 105) u110 110) u122 122),Z4026,(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z2721 u61 61),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u71 Z1153 71),Z3096,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R u100 Z1850 100),Z3762,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2269 100),Z4114,(R u100 Z2269 100),(R u100 Z2269 100)⟩⟩,⟨⟨(R Z550 u44 44),(R u50 Z2771 50),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u32 Z1392 32),Z3247,(R u32 Z1392 32),(R u32 Z1392 32)⟩,⟨(R u7 Z1965 7),Z3833,(R u7 Z1965 7),(R u7 Z1965 7)⟩,⟨(R u48 (R u46 Z2345 46) 48),Z4155,(R u48 (R u46 Z2345 46) 48),(R u48 (R u46 Z2345 46) 48)⟩⟩,⟨⟨(R u71 Z732 71),Z2814,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u32 Z1544 32),Z3327,(R u32 Z1544 32),(R u32 Z1544 32)⟩,⟨(R (R Z2061 u72 72) u112 112),Z3876,(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,Z2421⟩,⟨⟨(R (R (R Z1055 u69 69) u81 81) u93 93),Z2855,(R (R (R Z1055 u69 69) u81 81) u93 93),(R (R (R Z1055 u69 69) u81 81) u93 93)⟩,⟨(R u50 Z1710 50),Z3545,(R u50 Z1710 50),(R u50 Z1710 50)⟩,⟨(R (R Z2191 u44 44) u59 59),Z4031,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z2751 u113 113) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1163,(R (R Z3102 u122 122) u123 123),Z1163,Z1163⟩,⟨(R u97 Z1883 97),Z3778,(R u97 Z1883 97),(R u97 Z1883 97)⟩,⟨(R (R Z2326 u110 110) u125 125),Z4120,(R (R Z2326 u110 110) u125 125),(R (R Z2326 u110 110) u125 125)⟩⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z2788,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,⟨(R u90 Z1417 90),(R (R Z3263 u123 123) u125 125),(R u90 Z1417 90),(R u90 Z1417 90)⟩,⟨(R u71 Z1988 71),Z3854,(R u71 Z1988 71),(R u71 Z1988 71)⟩,⟨(R u48 Z2385 48),Z4159,(R u48 Z2385 48),(R u48 Z2385 48)⟩⟩,⟨⟨(R u50 Z849 50),Z2821,(R u50 Z849 50),(R u50 Z849 50)⟩,⟨(R (R Z1584 u93 93) u96 96),Z3341,(R (R Z1584 u93 93) u96 96),(R (R Z1584 u93 93) u96 96)⟩,⟨(R u57 Z2076 57),Z3881,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R Z2433 u112 112)⟩,⟨⟨Z1079,(R (R Z2881 u52 52) u64 64),Z1079,Z1079⟩,⟨Z1746,Z3632,Z1746,Z1746⟩,⟨(R (R Z2219 u105 105) u123 123),Z4046,(R (R Z2219 u105 105) u123 123),(R (R Z2219 u105 105) u123 123)⟩,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u90 Z463 90),Z2757,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R u32 Z1181 32),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u32 Z1181 32),(R u32 Z1181 32)⟩,⟨(R u6 Z1912 6),Z3787,(R u6 Z1912 6),(R u6 Z1912 6)⟩,⟨(R u48 (R u46 Z2332 46) 48),Z4127,(R u48 (R u46 Z2332 46) 48),(R u48 (R u46 Z2332 46) 48)⟩⟩,⟨⟨(R u7 Z694 7),(R Z2801 u114 114),(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u32 (R u29 Z1485 29) 32),(R (R Z3313 u96 96) u112 112),(R u32 (R u29 Z1485 29) 32),(R u32 (R u29 Z1485 29) 32)⟩,⟨(R u71 Z2000 71),Z3861,(R u71 Z2000 71),(R u71 Z2000 71)⟩,⟨(R u48 Z2392 48),Z4163,(R u48 Z2392 48),(R u48 Z2392 48)⟩⟩,⟨⟨Z931,Z2834,Z931,Z931⟩,⟨(R (R u32 Z1611 32) u64 64),Z3380,(R (R u32 Z1611 32) u64 64),(R (R u32 Z1611 32) u64 64)⟩,⟨(R u46 Z2122 46),Z3885,(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z1105,Z2909,Z1105,Z1105⟩,⟨(R u100 (R u97 Z1775 97) 100),Z3670,(R u100 (R u97 Z1775 97) 100),(R u100 (R u97 Z1775 97) 100)⟩,⟨Z2252,(R (R Z4068 u27 27) u91 91),Z2252,Z2252⟩,Z2680⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R u100 Z2692 100),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1148 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R u100 Z1837 100),Z3719,(R u100 Z1837 100),(R u100 Z1837 100)⟩,⟨(R u100 Z2263 100),(R (R Z4075 u27 27) u91 91),(R u100 Z2263 100),(R u100 Z2263 100)⟩⟩,⟨⟨Z481,(R u50 Z2765 50),Z481,Z481⟩,⟨(R u90 (R u89 Z1301 89) 90),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u90 (R u89 Z1301 89) 90),(R u90 (R u89 Z1301 89) 90)⟩,⟨(R u70 Z1944 70),Z3828,(R u70 Z1944 70),(R u70 Z1944 70)⟩,⟨(R u48 (R u46 Z2341 46) 48),Z4139,(R u48 (R u46 Z2341 46) 48),(R u48 (R u46 Z2341 46) 48)⟩⟩,⟨⟨(R u71 Z726 71),Z2809,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u32 (R u29 Z1537 29) 32),Z3318,(R u32 (R u29 Z1537 29) 32),(R u32 (R u29 Z1537 29) 32)⟩,⟨(R u48 Z2025 48),Z3868,(R u48 Z2025 48),(R u48 Z2025 48)⟩,Z2401⟩,⟨⟨(R u29 Z1013 29),Z2843,(R u29 Z1013 29),(R u29 Z1013 29)⟩,⟨(R u97 (R u65 Z1679 65) 97),Z3488,(R u97 (R u65 Z1679 65) 97),(R u97 (R u65 Z1679 65) 97)⟩,⟨(R (R Z2169 u110 110) u122 122),Z4027,(R (R Z2169 u110 110) u122 122),(R (R Z2169 u110 110) u122 122)⟩,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z2722 u61 61),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z1155 71),(R (R Z3099 u122 122) u123 123),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R u100 Z1851 100),Z3763,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2276,Z4117,Z2276,Z2276⟩⟩,⟨⟨(R Z552 u44 44),Z2781,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u32 Z1393 32),(R (R Z3258 u123 123) u125 125),(R u32 Z1393 32),(R u32 Z1393 32)⟩,⟨(R u7 Z1968 7),Z3835,(R u7 Z1968 7),(R u7 Z1968 7)⟩,⟨(R u46 Z2348 46),Z4156,(R u46 Z2348 46),(R u46 Z2348 46)⟩⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z2815,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,⟨(R u29 Z1549 29),Z3333,(R u29 Z1549 29),(R u29 Z1549 29)⟩,⟨(R u57 Z2067 57),Z3877,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2422⟩,⟨⟨(R u6 Z1069 6),Z2856,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R (R (R Z1715 u2 2) u33 33) u36 36),Z3613,(R (R (R Z1715 u2 2) u33 33) u36 36),(R (R (R Z1715 u2 2) u33 33) u36 36)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z4033 u27 27) u91 91),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z2752 u113 113) u125 125),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u32 Z1172 32),Z3158,(R u32 Z1172 32),(R u32 Z1172 32)⟩,⟨Z1886,Z3780,Z1886,Z1886⟩,⟨(R (R (R Z2327 u105 105) u110 110) u125 125),Z4121,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩⟩,⟨⟨(R u70 Z664 70),Z2793,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1481,Z3291,Z1481,Z1481⟩,⟨(R u71 Z1993 71),Z3858,(R u71 Z1993 71),(R u71 Z1993 71)⟩,⟨(R u48 Z2387 48),Z4160,(R u48 Z2387 48),(R u48 Z2387 48)⟩⟩,⟨⟨(R u50 Z858 50),Z2823,(R u50 Z858 50),(R u50 Z858 50)⟩,⟨(R u32 Z1589 32),Z3372,(R u32 Z1589 32),(R u32 Z1589 32)⟩,⟨(R u57 Z2080 57),Z3882,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨(R u70 Z1093 70),Z2890,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R (R (R Z1768 u3 3) u33 33) u36 36),Z3641,(R (R (R Z1768 u3 3) u33 33) u36 36),(R (R (R Z1768 u3 3) u33 33) u36 36)⟩,⟨(R (R Z2220 u105 105) u123 123),Z4047,(R (R Z2220 u105 105) u123 123),(R (R Z2220 u105 105) u123 123)⟩,(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u90 Z466 90),(R u50 Z2758 50),(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R Z1186 u8 8),(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z1186 u8 8),(R Z1186 u8 8)⟩,⟨(R u46 (R u6 Z1920 6) 46),Z3789,(R u46 (R u6 Z1920 6) 46),(R u46 (R u6 Z1920 6) 46)⟩,⟨(R u48 (R u46 Z2333 46) 48),Z4128,(R u48 (R u46 Z2333 46) 48),(R u48 (R u46 Z2333 46) 48)⟩⟩,⟨⟨(R u7 Z695 7),(R Z2802 u114 114),(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u29 Z1490 29),(R (R Z3314 u96 96) u112 112),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u71 Z2002 71),Z3862,(R u71 Z2002 71),(R u71 Z2002 71)⟩,⟨Z2394,Z4164,Z2394,Z2394⟩⟩,⟨⟨(R (R (R Z948 u67 67) u81 81) u91 91),Z2837,(R (R (R Z948 u67 67) u81 81) u91 91),(R (R (R Z948 u67 67) u81 81) u91 91)⟩,⟨(R (R u32 Z1612 32) u64 64),Z3382,(R (R u32 Z1612 32) u64 64),(R (R u32 Z1612 32) u64 64)⟩,⟨(R (R (R Z2164 u105 105) u110 110) u122 122),Z3886,(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u7 Z1118 7),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨(R u100 Z1780 100),Z3690,(R u100 Z1780 100),(R u100 Z1780 100)⟩,⟨Z2253,(R (R Z4071 u27 27) u91 91),Z2253,Z2253⟩,(R u100 Z2681 100)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2472533 ok2472533)
