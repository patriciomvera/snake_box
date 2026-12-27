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
private def s2454559 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 16107044869) (lf 548869) (lf 548869)) (lf 3288703019) (lf 14966972619) (lf 9445818464107210014896)) (node (node (lf 1433759) (lf 126454038577176) (lf 1433759) (lf 1433759)) (lf 12685090995) (lf 696349) (lf 3318163)) (node (lf 32437673631771) (lf 139100906021037) (lf 128108608643271) (lf 3473719)) (node (lf 12013854883) (lf 14430101703) (lf 139104127639725) (lf 3457387))) (node (node (node (lf 73733) (lf 12483354682) (lf 73733) (lf 73733)) (lf 12685025453) (lf 5704933395) (lf 25233924152)) (node (node (lf 82814444134824463330082835) (lf 12482936890) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1396149973103820822) (lf 69825364451359) (lf 3260685)) (node (lf 4093878299) (lf 8523341883) (lf 136904835915945) (lf 3178821)) (node (lf 3154452519) (lf 1044953874766020804) (lf 69826572574799) (lf 3473779))) (node (node (node (lf 1630343) (lf 16912539772) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 1540282755446259734) (lf 17181941948)) (node (node (lf 1237015) (lf 17046683732) (lf 1237015) (lf 1237015)) (lf 16711622825) (lf 663585) (lf 3424537)) (node (lf 6375596059) (lf 1441185969646010400) (lf 130307900334283) (lf 3342673)) (node (lf 26940786663461) (lf 981897982156300482) (lf 132507192058063) (lf 3441021))) (node (node (node (lf 1417373) (lf 15436226662) (lf 1417373) (lf 1417373)) (lf 132503030849705) (lf 122610245001371) (lf 1153061708313116862)) (node (node (lf 963857191810515078) (lf 136354877866086) (lf 963857191810515078) (lf 963857191810515078)) (lf 102816351084699) (lf 15772442787) (lf 3375401)) (node (lf 2214846489) (lf 1613893) (lf 8389501035) (lf 3440993)) (node (lf 58827831894059) (lf 1062963875027697860) (lf 9372022478413690945710) (lf 10200743941)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449541) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 16040845519) (lf 9445818463007429755056)) (node (node (lf 1187857) (lf 138548666662936) (lf 1187857) (lf 1187857)) (lf 12684927125) (lf 8389304349) (lf 3449251)) (node (lf 10404368998033204142098) (lf 1135011022429847708) (lf 131407143526599) (lf 3440955)) (node (lf 8338730055520019054755) (lf 127008023044291) (lf 1135039063399415980) (lf 3285391))) (node (node (node (lf 1122437) (lf 14362402902) (lf 1122437) (lf 1122437)) (lf 8707709976289488486564) (lf 6107586627) (lf 141303956054201)) (node (node (lf 12013723795) (lf 128655343566906) (lf 12013723795) (lf 12013723795)) (lf 1515577) (lf 122610245099727) (lf 3211535)) (node (lf 237589) (lf 8523341855) (lf 16175145129) (lf 3342661)) (node (lf 56628003266595) (lf 1044953874766020744) (lf 61030076833839) (lf 3375481))) (node (node (node (lf 11342651529) (lf 10201735192) (lf 11342651529) (lf 11342651529)) (lf 16040452267) (lf 122060287959238) (lf 210015244632158)) (node (node (lf 47830836387863) (lf 131955757547606) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 876643) (lf 3244315)) (node (lf 10805829787) (lf 1597507) (lf 131407411765419) (lf 3473749)) (node (lf 10920724715757726105608) (lf 630859) (lf 140203773485287) (lf 3383707))) (node (node (node (lf 253969) (lf 16107315312) (lf 253969) (lf 253969)) (lf 1080961228892078224) (lf 14698496154) (lf 141304358969585)) (node (node (lf 10330428896601853558792) (lf 136355146301546) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 855786745484361882) (lf 195720318304324) (lf 3522857)) (node (lf 88521290514576) (lf 13758931139) (lf 68726792478765) (lf 3391845)) (node (lf 102816082665643) (lf 6376005711) (lf 1657386792662171728) (lf 12482723845)))) (node (node (node (node (lf 1204359) (lf 1187847) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 7583965261) (lf 203416228479026)) (node (node (lf 663569) (lf 117659019165736) (lf 663569) (lf 663569)) (lf 103366039732372) (lf 6376087583) (lf 3383707)) (node (lf 102815008776339) (lf 4228341791) (lf 8781695141208057757862) (lf 3375425)) (node (lf 3020234789) (lf 14564335815) (lf 1957999) (lf 3408241))) (node (node (node (lf 1105927) (lf 15436144742) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 1531270608053633044) (lf 140754200232120)) (node (node (lf 46730922074131) (lf 139650460008506) (lf 46730922074131) (lf 46730922074131)) (lf 3825541145) (lf 140202699612319) (lf 3326223)) (node (lf 12684861589) (lf 139650796044462) (lf 61030211084331) (lf 3293511)) (node (lf 96218610196643) (lf 12175256455500821782594) (lf 69826438291503) (lf 3473785))) (node (node (node (lf 630801) (lf 12483436602) (lf 630801) (lf 630801)) (lf 8781505959783715651750) (lf 16711885015) (lf 1720444884026638398)) (node (node (lf 5838725143) (lf 126458467762266) (lf 5838725143) (lf 5838725143)) (lf 11584834534455803985946) (lf 6913024067) (lf 3178789)) (node (lf 12819095707) (lf 6644359235) (lf 1071986469458493610) (lf 3473751)) (node (lf 6789194545579406164104) (lf 630853) (lf 140203773485231) (lf 3506559))) (node (node (node (lf 647215) (lf 16912621692) (lf 647215) (lf 647215)) (lf 417811) (lf 1024091) (lf 141304291852528)) (node (node (lf 101715094446217) (lf 138554572243056) (lf 101715094446217) (lf 101715094446217)) (lf 8389107771) (lf 195720318058532) (lf 3391789)) (node (lf 2885984291) (lf 56630151012419) (lf 68727060930605) (lf 3359079)) (node (lf 102816082649251) (lf 7449731147) (lf 1657386792527724592) (lf 14362001413)))) (node (node (node (node (lf 1597587) (lf 10201653272) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 1080978823360118928) (lf 3080313)) (node (node (lf 1712273) (lf 131952670539816) (lf 1712273) (lf 1712273)) (lf 4228276247) (lf 8523604047) (lf 3326217)) (node (lf 837756402579759250) (lf 1040447) (lf 136905372803303) (lf 3522881)) (node (lf 774711505958748292) (lf 15637995657) (lf 62129856929839) (lf 3539313))) (node (node (node (lf 581639) (lf 16107233392) (lf 581639) (lf 581639)) (lf 4228243495) (lf 47834326425623) (lf 208915598770236)) (node (node (lf 10268876947) (lf 15704342612) (lf 10268876947) (lf 10268876947)) (lf 8120639529) (lf 1144036915261587614) (lf 3211543)) (node (lf 4228128799) (lf 4228358193) (lf 13355938164705535279146) (lf 3244363)) (node (lf 783718705347707014) (lf 129207314784459) (lf 140203907735787) (lf 3219847))) (node (node (node (lf 1679505) (lf 14362484822) (lf 1679505) (lf 1679505)) (lf 3288703017) (lf 136354006220952) (lf 140203773386943)) (node (node (lf 118208171532435) (lf 138553095848026) (lf 118208171532435) (lf 118208171532435)) (lf 103916399648939) (lf 15772475619) (lf 3326245)) (node (lf 14966841503) (lf 15235326147) (lf 7584194667) (lf 3211615)) (node (lf 8560118009301034107016) (lf 15906480331) (lf 9372026984762366017710) (lf 1106053))) (node (node (node (lf 1695889) (lf 102264782405656) (lf 1695889) (lf 1695889)) (lf 1466531) (lf 6107602973) (lf 3195139)) (node (node (lf 7969822186296669536392) (lf 139654889193596) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11658900734477227884572) (lf 1612349146651181094) (lf 3309873)) (node (lf 11208532131) (lf 12027736546106338197510) (lf 139104396091627) (lf 3539303)) (node (lf 837765199746654370) (lf 14027448523) (lf 141303419347177) (lf 15435874309))))) (node (node (node (node (node (lf 286739) (lf 16107217008) (lf 286739) (lf 286739)) (lf 3020251173) (lf 16040714443) (lf 8892402629997261095088)) (node (node (lf 1695903) (lf 128653061865496) (lf 1695903) (lf 1695903)) (lf 12685041813) (lf 1024077) (lf 3326211)) (node (lf 32437539397651) (lf 139100906021021) (lf 128108608643239) (lf 3506487)) (node (lf 15235080355) (lf 15503843527) (lf 139104396091597) (lf 3539307))) (node (node (node (lf 172037) (lf 688135) (lf 172037) (lf 172037)) (lf 12684992677) (lf 6107619411) (lf 25233924152)) (node (node (lf 10134659219) (lf 117660227125306) (lf 10134659219) (lf 10134659219)) (lf 1396146674166186006) (lf 69825364418639) (lf 3293453)) (node (lf 237595) (lf 69823216705583) (lf 15638257833) (lf 3195205)) (node (lf 56628003282983) (lf 972891882010476680) (lf 69826572574767) (lf 3506547))) (node (node (node (lf 1122313) (lf 17046683655) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 122610110881991) (lf 16980476092)) (node (node (lf 1677910035) (lf 119861129461846) (lf 1677910035) (lf 1677910035)) (lf 16711622809) (lf 193520355377184) (lf 3490073)) (node (lf 4228112407) (lf 1441185969645944864) (lf 130307900334251) (lf 3375445)) (node (lf 22542605918217) (lf 1053955576194228418) (lf 132507192058031) (lf 3473789))) (node (node (node (lf 1679517) (lf 15704342545) (lf 1679517) (lf 1679517)) (lf 797232803100295312) (lf 14899962058) (lf 140203706269886)) (node (node (lf 1253401) (lf 138553901154406) (lf 1253401) (lf 1253401)) (lf 855787295844221098) (lf 1053968771877191842) (lf 3408169)) (node (lf 270367) (lf 5704818755) (lf 7315742797) (lf 3490145)) (node (lf 58827831861283) (lf 1695823) (lf 1974385) (lf 10201636888)))) (node (node (node (node (lf 1204357) (lf 16912523388) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 8781650092566125297862) (lf 811091)) (node (node (lf 139273) (lf 139648178307096) (lf 139273) (lf 139273)) (lf 103366442500260) (lf 1826911) (lf 3482023)) (node (lf 120407194837147) (lf 1564735) (lf 131407143297191) (lf 3522875)) (node (lf 1351717) (lf 127008023109831) (lf 1080994218401956012) (lf 3309935))) (node (node (node (lf 1220741) (lf 14630469639) (lf 1220741) (lf 1220741)) (lf 1433647) (lf 6107586579) (lf 136904835801273)) (node (node (lf 12013756563) (lf 131953878499386) (lf 12013756563) (lf 12013756563)) (lf 466985) (lf 140202699612375) (lf 3244303)) (node (lf 499741) (lf 140200551866543) (lf 16712016041) (lf 3162439)) (node (lf 6912532515) (lf 1044953874766004360) (lf 69826438324303) (lf 3408249))) (node (node (node (lf 6198790635083801870468) (lf 11274616849) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 122060287959190) (lf 210015244632126)) (node (node (lf 5838675991) (lf 136353804124246) (lf 5838675991) (lf 5838675991)) (lf 94902964506261946789871642) (lf 811075) (lf 3277083)) (node (lf 12819112095) (lf 4765294659) (lf 129207851638955) (lf 3359063)) (node (lf 10920724719606218145800) (lf 7315497035) (lf 131407411994831) (lf 3408255))) (node (node (node (lf 385041) (lf 16643981329) (lf 385041) (lf 385041)) (lf 1466419) (lf 122060489179290) (lf 141304224751857)) (node (node (lf 10330428900450345598984) (lf 138554169589866) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1548349) (lf 195720318304292) (lf 3162411)) (node (lf 88521156264080) (lf 112163408068740) (lf 8389533805) (lf 3424613)) (node (lf 129204361732267) (lf 7449747535) (lf 1657386792662171696) (lf 12483338298)))) (node (node (node (node (lf 1335431) (lf 1105937) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 12396716465226540220432) (lf 1859763)) (node (node (lf 1187977) (lf 119858042454056) (lf 1187977) (lf 1187977)) (lf 103366442385556) (lf 6376054863) (lf 3178761)) (node (lf 120407194820755) (lf 8523341883) (lf 1044962122311188646) (lf 3408193)) (node (lf 10773096719422698307588) (lf 15638077639) (lf 62129856929895) (lf 3441009))) (node (node (node (lf 73735) (lf 15704342535) (lf 73735) (lf 73735)) (lf 7449485359) (lf 1761367) (lf 136904768684216)) (node (node (lf 46731190509587) (lf 14362001492) (lf 46731190509587) (lf 46731190509587)) (lf 8120639529) (lf 140202699579599) (lf 3522835)) (node (lf 1302559) (lf 139650796044446) (lf 13355938164705535475786) (lf 3342663)) (node (lf 127004935774371) (lf 12175328519692063703115) (lf 110620845065368920025317422) (lf 3506553))) (node (node (node (lf 9887797121271134814212) (lf 688145) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1450033) (lf 14564384921) (lf 1720444884026638398)) (node (node (lf 84023517438318590189256710) (lf 128657491050586) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11584825526706189451290) (lf 6913024035) (lf 3195173)) (node (lf 14966579355) (lf 97322144410151951708749891) (lf 1062978719843958954) (lf 3490135)) (node (lf 8560081976655523119240) (lf 893005) (lf 140203773452495) (lf 3539327))) (node (node (node (lf 9961593105864873607174) (lf 17046683665) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840803) (lf 745501) (lf 141304157634800)) (node (node (lf 119309428007061) (lf 139654083887216) (lf 119309428007061) (lf 119309428007061)) (lf 68723570860077) (lf 1892455) (lf 3457325)) (node (lf 3422855203) (lf 56630687883331) (lf 8389501005) (lf 3408231)) (node (lf 129204361715875) (lf 6375989319) (lf 141303419363565) (lf 14362386518)))) (node (node (node (node (lf 1597603) (lf 11274616839) (lf 1597603) (lf 1597603)) (lf 12684992683) (lf 5839167571) (lf 25233924152)) (node (node (lf 1204243) (lf 136350717116456) (lf 1204243) (lf 1204243)) (lf 3422871575) (lf 8523603999) (lf 3178765)) (node (lf 981871590655615122) (lf 8523341871) (lf 16175145191) (lf 3547567)) (node (lf 1368103) (lf 15638077637) (lf 69826572574823) (lf 3359091))) (node (node (node (lf 1122439) (lf 16643981319) (lf 1122439) (lf 1122439)) (lf 7449468967) (lf 1540282755446358086) (lf 141304224653501)) (node (node (lf 10537312403) (lf 16107044948) (lf 10537312403) (lf 10537312403)) (lf 8120639513) (lf 778321) (lf 3227927)) (node (lf 6375612447) (lf 4094107697) (lf 13355929156955920744490) (lf 3293515)) (node (lf 1035920284480454790) (lf 120410416439491) (lf 132507192090831) (lf 3375485))) (node (node (node (lf 1286277) (lf 14630469649) (lf 1286277) (lf 1286277)) (lf 7583703085) (lf 1794139) (lf 140754603065566)) (node (node (lf 711652314142883974) (lf 139652607492186) (lf 711652314142883974) (lf 711652314142883974)) (lf 103916399648923) (lf 15504007363) (lf 3211559)) (node (lf 8191210140627843104918) (lf 13624729795) (lf 68727060930667) (lf 3277151)) (node (lf 1400875) (lf 14027432133) (lf 8855513644349823500462) (lf 1187845))) (node (node (node (lf 1302663) (lf 10201235480) (lf 1302663) (lf 1302663)) (lf 1466515) (lf 8389353549) (lf 3219847)) (node (lf 7969822190145161576584) (lf 12685107373) (lf 13208364209366475784230) (lf 3359031)) (node (lf 11476967587) (lf 13893165251) (lf 132507057873101) (lf 3359083)) (node (lf 1053937981860438178) (lf 14027448519) (lf 132507057856721) (lf 15436128358))))) (node (node (node (node (node (lf 548883) (lf 16643981317) (lf 548883) (lf 548883)) (lf 4094009387) (lf 14966972615) (lf 9445818464107209818288)) (node (node (lf 1695919) (lf 131951596797976) (lf 1695919) (lf 1695919)) (lf 12013838485) (lf 1024029) (lf 3350935)) (node (lf 50031738707987) (lf 16980091053) (lf 131407277777095) (lf 3522871)) (node (lf 12013887651) (lf 15503909063) (lf 139104396091565) (lf 3195245))) (node (node (node (lf 303109) (lf 1106004) (lf 303109) (lf 303109)) (lf 15906218149) (lf 5839151171) (lf 141303956185305)) (node (node (lf 10403094675) (lf 119859250413626) (lf 10403094675) (lf 10403094675)) (lf 1396149973103722518) (lf 69825364418591) (lf 3326221)) (node (lf 4093911069) (lf 69823216705567) (lf 16712081641) (lf 3227973)) (node (lf 6912548903) (lf 1044949476048404616) (lf 69826438324327) (lf 3539315))) (node (node (node (lf 9739988966106397196292) (lf 17046757502) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11745452199) (lf 122610110881943) (lf 2089087)) (node (node (lf 47830433718291) (lf 126458199326806) (lf 47830433718291) (lf 47830433718291)) (lf 136901614182553) (lf 1859683) (lf 3162395)) (node (lf 6375596055) (lf 1441185969377509408) (lf 130307900137643) (lf 3391829)) (node (lf 26940786647049) (lf 1679437) (lf 140203907735759) (lf 3539325))) (node (node (node (lf 1679533) (lf 15704662122) (lf 1679533) (lf 1679533)) (lf 1080961229026328720) (lf 14899962010) (lf 141304359002361)) (node (node (lf 10330320810210796666888) (lf 139653412798566) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 855787295844221082) (lf 6644342821) (lf 3424553)) (node (lf 270365) (lf 5704884293) (lf 7315742765) (lf 3514795)) (node (lf 10994520702001000833058) (lf 5436465227) (lf 62129856946225) (lf 11274616837)))) (node (node (node (node (lf 1335429) (lf 17046683653) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 1712209) (lf 811059)) (node (node (lf 270353) (lf 102265856147496) (lf 270353) (lf 270353)) (lf 103366442500244) (lf 6376087639) (lf 3514795)) (node (lf 120407060603027) (lf 516155) (lf 1071984270166999238) (lf 3277117)) (node (lf 2751766563) (lf 8486466157489704943750) (lf 1135037413930401964) (lf 3342703))) (node (node (node (lf 1351813) (lf 14630838362) (lf 1351813) (lf 1351813)) (lf 3288719403) (lf 5704933445) (lf 140754200363224)) (node (node (lf 801725406134829203) (lf 136351925076026) (lf 801725406134829203) (lf 801725406134829203)) (lf 466969) (lf 122610245099679) (lf 3260687)) (node (lf 10537361557) (lf 140200551866527) (lf 1117024664621465768) (lf 3211591)) (node (lf 6912598055) (lf 1663051) (lf 69826438324271) (lf 3424633))) (node (node (node (lf 237585) (lf 11275477032) (lf 237585) (lf 237585)) (lf 16040452263) (lf 118761685827734) (lf 210015244501054)) (node (node (lf 47830836371475) (lf 138552827412566) (lf 47830836371475) (lf 47830836371475)) (lf 11584834534455804051498) (lf 811043) (lf 3391779)) (node (lf 14966595743) (lf 5033730115) (lf 1071986469458690250) (lf 3408215)) (node (lf 10920724719606218129416) (lf 5436448837) (lf 131407411994799) (lf 3441023))) (node (node (node (lf 647185) (lf 16644186232) (lf 647185) (lf 647185)) (lf 483379) (lf 745557) (lf 141304291885304)) (node (node (lf 10330428900450345582600) (lf 139653681234026) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4094124077) (lf 195719646969892) (lf 3260715)) (node (lf 1335331) (lf 1630279) (lf 7584194637) (lf 3457381)) (node (lf 129204227498147) (lf 5302214727) (lf 13577312605488510795824) (lf 688133)))) (node (node (node (node (lf 1597575) (lf 1187975) (lf 1597575) (lf 1597575)) (lf 90673421238059478307651620) (lf 16174948559) (lf 1851570)) (node (node (lf 1319057) (lf 126455112319016) (lf 1319057) (lf 1319057)) (lf 4228325415) (lf 8523604055) (lf 3211529)) (node (lf 120409073901723) (lf 516143) (lf 1071984270166769830) (lf 3440961)) (node (lf 11342749859) (lf 15638143175) (lf 69826572574827) (lf 3457393))) (node (node (node (lf 188423) (lf 15704580202) (lf 188423) (lf 188423)) (lf 4228243499) (lf 52232641470535) (lf 1153058409375531192)) (node (node (lf 46731190542357) (lf 14630469716) (lf 46731190542357) (lf 46731190542357)) (lf 8120639513) (lf 140202699579551) (lf 3195157)) (node (lf 2214846491) (lf 1144019321196232862) (lf 13355938164705535475754) (lf 3162443)) (node (lf 127005338443943) (lf 120410416455883) (lf 110621361574202983892762670) (lf 3539321))) (node (node (node (lf 1286289) (lf 1187924) (lf 1286289) (lf 1286289)) (lf 3288719401) (lf 136903762043033) (lf 141304358887647)) (node (node (lf 118207768879251) (lf 131956025983066) (lf 118207768879251) (lf 118207768879251)) (lf 11584834533905444192282) (lf 7181459523) (lf 3227941)) (node (lf 12819095703) (lf 13356277955) (lf 1071985919098699946) (lf 3539287)) (node (lf 8560118005452542083208) (lf 14027432139) (lf 140203773452463) (lf 1105925))) (node (node (node (lf 1302673) (lf 17046839422) (lf 1302673) (lf 1302673)) (lf 3959840787) (lf 6107603021) (lf 3162371)) (node (node (lf 6789122479188201341064) (lf 138555109113976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8389107757) (lf 61029808136231) (lf 3178801)) (node (lf 2886000675) (lf 56630687948871) (lf 8389500973) (lf 3424615)) (node (lf 129205167055019) (lf 7449731143) (lf 141303419363561) (lf 14630469637)))) (node (node (node (node (lf 873787397950718084) (lf 11275395112) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218155) (lf 6107603027) (lf 25233924152)) (node (node (lf 1812127763) (lf 138549740404776) (lf 1812127763) (lf 1812127763)) (lf 4228177943) (lf 69825364451415) (lf 3195149)) (node (lf 1286173) (lf 8523341855) (lf 132506789404841) (lf 3391811)) (node (lf 2751782947) (lf 15638143173) (lf 62129856897103) (lf 3391859))) (node (node (node (lf 1237127) (lf 16644104312) (lf 1237127) (lf 1237127)) (lf 7449600047) (lf 1540282755446358038) (lf 17181941996)) (node (node (lf 10537345173) (lf 16643981396) (lf 10537345173) (lf 10537345173)) (lf 66524279021593) (lf 778273) (lf 3375385)) (node (lf 2080595991) (lf 11806195463340117327904) (lf 13355938164155175485482) (lf 3342667)) (node (lf 1035923583015338118) (lf 129207314800843) (lf 132507192090799) (lf 3391869))) (node (node (node (lf 1417349) (lf 14630920282) (lf 1417349) (lf 1417349)) (lf 7583703081) (lf 6376087627) (lf 140754603065534)) (node (node (lf 963853893275631750) (lf 128658296356966) (lf 963853893275631750) (lf 963853893275631750)) (lf 105015911276699) (lf 15504007331) (lf 3227943)) (node (lf 1318945) (lf 15235342531) (lf 62129722712141) (lf 3318163)) (node (lf 32438747504683) (lf 15906513101) (lf 9372026984762365821102) (lf 1089553))) (node (node (node (lf 1433735) (lf 117657945423896) (lf 1433735) (lf 1433735)) (lf 12550824099) (lf 696397) (lf 3227907)) (node (lf 7969822190145161560200) (lf 12685107357) (lf 1612345298024710182) (lf 3408183)) (node (lf 15235063971) (lf 14430036163) (lf 132507057873069) (lf 3391851)) (node (lf 1053944578930204834) (lf 14966989007) (lf 141303419314385) (lf 15704342533))))) (node (node (node (node (node (lf 548899) (lf 16644087928) (lf 548899) (lf 548899)) (lf 7315234859) (lf 16040714439) (lf 9445818464106941382832)) (node (node (lf 927837191354318982) (lf 136349643374616) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685090965) (lf 8389304397) (lf 3416479)) (node (lf 10404224882845128286226) (lf 16980091037) (lf 131407277777063) (lf 3391803)) (node (lf 15235113123) (lf 127007486173379) (lf 1135039063399416012) (lf 3342701))) (node (node (node (lf 565253) (lf 14362001415) (lf 565253) (lf 565253)) (lf 15906349229) (lf 5839151123) (lf 141303956185273)) (node (node (lf 10403111059) (lf 126456320278586) (lf 10403111059) (lf 10403111059)) (lf 1396149972701069334) (lf 105785658223678075989245982) (lf 3162383)) (node (lf 270365) (lf 8523341871) (lf 136905372803241) (lf 3293509)) (node (lf 3154436131) (lf 1044953874094915720) (lf 61030076833871) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 10200743953) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226795) (lf 122609976533143) (lf 69826438225983)) (node (node (lf 2080579607) (lf 128657222615126) (lf 2080579607) (lf 2080579607)) (lf 136351858360472) (lf 843875) (lf 3195163)) (node (lf 6375858207) (lf 1441184869865881632) (lf 131407411962059) (lf 3424597)) (node (lf 10920724719606218145828) (lf 5167996997) (lf 140203907735727) (lf 3359103))) (node (node (node (lf 918828892453732484) (lf 16107044881) (lf 918828892453732484) (lf 918828892453732484)) (lf 1080961229026295952) (lf 122060489179290) (lf 141304359002353)) (node (node (lf 10330428900450345598996) (lf 131957099724906) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 846779546229620890) (lf 7315431461) (lf 3457321)) (node (lf 270361) (lf 11953868503918561476612) (lf 68726792478797) (lf 3375461)) (node (lf 10994736874783114616866) (lf 5436465223) (lf 62129722499121) (lf 11275378728)))) (node (node (node (node (lf 1597573) (lf 17046741118) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 7583965263) (lf 679987)) (node (node (lf 401425) (lf 11274977320) (lf 401425) (lf 401425)) (lf 101167016476820) (lf 8523604059) (lf 3547567)) (node (lf 120409073885339) (lf 4228341807) (lf 1071984270166999206) (lf 3350935)) (node (lf 3020202019) (lf 15637995717) (lf 1135039063399170220) (lf 3375473))) (node (node (node (lf 1613957) (lf 15435874311) (lf 1613957) (lf 1613957)) (lf 3288719399) (lf 5704818709) (lf 140754200363192)) (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (lf 991289) (lf 140202699612367) (lf 3293455)) (node (lf 12684861595) (lf 105015844126878) (lf 1925227) (lf 3227975)) (node (lf 88859811084653856798556166) (lf 58829979607107) (lf 69826438291535) (lf 3449251))) (node (node (node (lf 368657) (lf 12482723857) (lf 368657) (lf 368657)) (lf 16040583343) (lf 122060220711062) (lf 1720444884026638398)) (node (node (lf 5838659603) (lf 139652339056726) (lf 5838659603) (lf 5838659603)) (lf 11584834534455804051482) (lf 7181492323) (lf 3457315)) (node (lf 10671579287) (lf 5570601027) (lf 1071986469458690218) (lf 3424599)) (node (lf 101716168335497) (lf 663629) (lf 140203773485263) (lf 3473791))) (node (node (node (lf 385055) (lf 16912449553) (lf 385055) (lf 385055)) (lf 417827) (lf 745549) (lf 141304291885296)) (node (node (lf 101715094462601) (lf 136355548954736) (lf 101715094462601) (lf 101715094462601)) (lf 4094124061) (lf 1603340847549022244) (lf 3309867)) (node (lf 2617548835) (lf 47834057990211) (lf 7584194605) (lf 3539301)) (node (lf 129205167038635) (lf 6375989323) (lf 1657386792661942320) (lf 1089620)))) (node (node (node (node (lf 1335443) (lf 10200743943) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 16174948557) (lf 2039929)) (node (node (lf 1450129) (lf 128654135607336) (lf 1450129) (lf 1450129)) (lf 4228276263) (lf 6376054815) (lf 3227913)) (node (lf 120409073868947) (lf 516127) (lf 1071983720075411622) (lf 3473729)) (node (lf 11611218085) (lf 14564253833) (lf 62129856929871) (lf 3482023))) (node (node (node (lf 319495) (lf 16107044871) (lf 319495) (lf 319495)) (lf 7449468971) (lf 52232641470487) (lf 2072701)) (node (node (lf 10182728842672787832836) (lf 15435874388) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3825541145) (lf 1004422578034032798) (lf 3227925)) (node (lf 2214846487) (lf 139650795946142) (lf 109411845445267746617638954) (lf 3195211)) (node (lf 127005338427555) (lf 120410282221763) (lf 132507192090855) (lf 3187075))) (node (node (node (lf 1417361) (lf 14362001425) (lf 1417361) (lf 1417361)) (lf 7583703087) (lf 16711884953) (lf 141304358756543)) (node (node (lf 118208171548823) (lf 136354072559706) (lf 118208171548823) (lf 118208171548823)) (lf 105016045559963) (lf 7181459491) (lf 3309861)) (node (lf 14966579351) (lf 13624713411) (lf 1941613) (lf 3391835)) (node (lf 8560118009301034123400) (lf 13758980293) (lf 9372026984762366017742) (lf 1089543))) (node (node (node (lf 1433745) (lf 92369177608216) (lf 1433745) (lf 1433745)) (lf 1532083) (lf 8389353557) (lf 3187075)) (node (node (lf 7969714099905612644488) (lf 139654620758136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8389107741) (lf 1612349146651181126) (lf 3211569)) (node (lf 87650737709102135901454371) (lf 12027664488512300269574) (lf 110016824881924623630434348) (lf 3457383)) (node (lf 129205167022243) (lf 7449862223) (lf 141303419363505) (lf 14630821978)))) (node (node (node (node (lf 1089541) (lf 12482723847) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 5704933443) (lf 25233924152)) (node (node (lf 3422740499) (lf 139649252048936) (lf 3422740499) (lf 3422740499)) (lf 1396149973103820838) (lf 69825364451407) (lf 3244301)) (node (lf 2214830107) (lf 4228341791) (lf 16712016103) (lf 3490115)) (node (lf 56627600613411) (lf 15637979273) (lf 62129856897071) (lf 3424627))) (node (node (node (lf 1368199) (lf 16912449543) (lf 1368199) (lf 1368199)) (lf 11879702699) (lf 1540278906820018198) (lf 140754468831420)) (node (node (lf 702645114753925252) (lf 16912449620) (lf 702645114753925252) (lf 702645114753925252)) (lf 12416524441) (lf 6376005665) (lf 3408153)) (node (lf 4228112411) (lf 1441185969646010416) (lf 131407546245347) (lf 3211601)) (node (lf 1384489) (lf 129207314768067) (lf 140203907735783) (lf 3416479))) (node (node (node (lf 1679493) (lf 15435874321) (lf 1679493) (lf 1679493)) (lf 91882494582086001678942224) (lf 12765570287405265141786) (lf 140754602934462)) (node (node (lf 963857191877664902) (lf 131956831289446) (lf 963857191877664902) (lf 963857191877664902)) (lf 105015911211163) (lf 15772442819) (lf 3309863)) (node (lf 2214846489) (lf 1017924579749298371) (lf 62129722712109) (lf 3375457)) (node (lf 58827831877675) (lf 15906480325) (lf 9372026984762097385646) (lf 1187973))) (node (node (node (lf 1695879) (lf 119856968712216) (lf 1695879) (lf 1695879)) (lf 12550824083) (lf 1024085) (lf 3260675)) (node (lf 1269787) (lf 16980091067) (lf 13208364209366475784230) (lf 3424567)) (node (lf 11476983971) (lf 15503777987) (lf 139104127639757) (lf 3441003)) (node (lf 1417261) (lf 13893198023) (lf 141303419314353) (lf 15704563818))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188247dc2a90515 0xd5c2a64621855e 0x1f243d448fd86b2 0x23fe308861b0f36) (w 0x1ca480c6890f81 0x1ee435449038d52 0x241600480730cf2 0xd7a483c1ab035a)) (q (w 0x11221bdc37b0776 0xc843254909870a 0x243625784629217 0x15fc033490f877a) (w 0x1ea430c49118b02 0x62c27549138d22 0x1f2437d49158aae 0xa7c48cc7a9122f))) (q (q (w 0x1edc34d491b8c3e 0x247600480530cea 0x247e26f83bf0aa5 0x13e2490c6750011) (w 0x19ec34e49238b26 0x1aa6354869d80a6 0x155411383d900cd 0x1a443a149258a9e)) (q (w 0x249e26c86148e87 0xa7a494c5430c29 0x32c150492b834a 0x24be345876c925b) (w 0x198a498c11708c9 0x1dda499c32d096a 0x24de38089358f2e 0x241a49cc29f09f2)))) (q (q (q (w 0x1eaa49dc0d1019e 0x196a49ec7690f7e 0x25062e2893f8cce 0x11a24a1c3d90c79) (w 0x132429e494587b2 0x252626e801c928f 0x21a4a5c6690cb5 0x1f243bd494d849e)) (q (w 0x1584299477b8f76 0x156429a494f8992 0x7dc2aa49518992 0x1754203808692a7) (w 0x2536203894c92ab 0x19ec33c84cb0011 0x256626384ea92af 0x1bb24adc7c90ee1))) (q (q (w 0x1132376c6cb0f12 0x181a4aec38508a2 0x1074218495f8b7e 0x1cbe3d3872e92c3) (w 0x1f324b1c3850a25 0x259e3a789658f5e 0xdd421d83f709ed 0x1a443d4862292d3)) (q (w 0x25b6135861092d7 0x1ec236ec7a70db9 0x131c276496f8f2e 0x25ce255844e92e3) (w 0x25d63d687af0f25 0x13dc4bbc95b0f51 0x25ee3e487c692f3 0x188c325897d8f52))))) (q (q (q (q (w 0xb04319497f8b36 0x260e3df87449303 0x197a4c2c97d0c39 0x1f1c32549878956) (w 0x262e2c8850e9313 0x1b9a4c6c4ad089d 0x123c326496f92de 0x26463438772931f)) (q (w 0x19324c9c76909f2 0x8c4b049958916 0x1efc3de4961804e 0x19724ccc7ab132f) (w 0xef4235499b8b7e 0x1a2c373499d8952 0x8c20d84308dcf 0x1e3c2f5499f804e))) (q (q (w 0xb924d0c7c70d22 0xfd432449a385fe 0x25f432649a58876 0x15ac4ac49a78c3a) (w 0x1b1e3dc86c69353 0x192a4d5c27705c9 0xcda4d6c64d07ee 0x14ac4c049af82b2)) (q (w 0x1a243d6861a9363 0x6943f249b38e2a 0x26d628c85270ff2 0x26de3d687af0e29) (w 0x1eb2362c7b70d89 0x1f2438849b98d12 0x13fa4dec6fb1377 0x149431649bf8b4a)))) (q (q (q (w 0x270e4b2864a9383 0x1ecc4e2c7650d85 0x19a4e3c61d01da 0x1efc3b445858b0a) (w 0x272e4c286489393 0x273634687b30c39 0xfac32449cf8d86 0x18b24e8c4990986)) (q (w 0x1d0c3e349d38a32 0x275612580868e87 0x271a3afc97b0ebd 0x1f1a4e3c0230042) (w 0x275e32589139226 0x14324e3c2bb138d 0x59c4e349d9870a 0x276e2e9865a938f))) (q (q (w 0x272437149dd8966 0x278624a864c93bf 0x278e263859b09f1 0x13f24f2c52b0c5d) (w 0x131c27b49e7898e 0x18524f5c59b13d3 0x160c2c249ed898a 0x9c01289708b0b)) (q (w 0x27be24c865092e3 0x1b924f8c97b0ecd 0x16bc32449f38f5e 0x1ba634786e893eb) (w 0x25c24fbc11705d1 0x59c07649df93be 0x1f1c4ca844a93f3 0x59c07686bd0d22)))))) (q (q (q (q (q (w 0x1fc406080230042 0x27f64d887e493f7 0x1a2438a834504ba 0x20040b380ed0d82) (w 0x844fd880d0cd2 0xc643f884510046 0x202423f87ec93f7 0x27ec4ffc80d0cca)) (q (w 0xbac320880893f7 0x1a2438a834108fe 0x840b380ed0d82 0x1fd2500c7ed0046) (w 0xc64406846d130e 0x27ec3f68a010616 0xaa431849878fe2 0x28064b887f893f7))) (q (q (w 0x11aa4c3c2ad130d 0x1db44b84a03822e 0x261e0658986940b 0x1a1603986850d61) (w 0x1ac64c389c71009 0xbc44c3c56b0c71 0x1914293866e938f 0x7244ef87f8940f)) (q (w 0x9401089b50a32 0x191450387e50cde 0x192c34587ce936b 0x25c42cd876d8eda) (w 0x25c24efc5210ff2 0xa74263859b1326 0xa7629089df0ff2 0x19344c9c4bd0689)))) (q (q (q (w 0x1a4434487c70e2a 0x9740e686e10dca 0x19ac400829d0fca 0x9401089b50632) (w 0xb0c22a86310c66 0x27fc3f886b10fc2 0x1f8416184550c62 0x278214ec7f10d62)) (q (w 0xc643f6899f0e86 0xa7614e86e593fe 0xb0c14e84570c61 0x1d2a14ec6b10fc2) (w 0x1a2c50247438f92 0x1d3a345c99f0e92 0x259c21d47498f5e 0x26d618c864c8e9f))) (q (q (w 0x26d214ec29d1009 0x155c2f649df892a 0x28164da880c93ff 0x1fc2503c5b91295) (w 0x1f8431984550dca 0xaac4fe46e58d62 0x201415486e50c4a 0x115431946e5853a)) (q (w 0x28264bd87ba93fb 0x1ac43f0845713f5 0xa76402829d0dca 0x18ba372c4d90a19) (w 0xb0c31849fb8586 0x13140cd850e9417 0x283e18c864a941b 0x112c255848b1409))))) (q (q (q (q (w 0x1fc43f689610fea 0x267c3f649618182 0x1f1c3a28961140b 0x1ea43d586910d0e) (w 0xd124b0c29d0c3a 0x114c3f84a118466 0x2782358c6b10fc2 0x1d145024a138642)) (q (w 0x1ac430e87ab0d0e 0x145a358c961053a 0x66c28b496186da 0x186250ac4c5140b) (w 0x244c3264a179372 0x286e3d586189433 0x10c43a28a1d8d0e 0xa7415786b0943f))) (q (q (w 0x288649e86188d63 0x143a511c48b1369 0xe142264a258a36 0x28a61c1850c944f) (w 0x28ae2258391089d 0x6e2516c5c30c0d 0xe2428685130b86 0x6dc2874a2f8036)) (q (w 0x2a406d4a318b86 0xd5c1eb836a8153 0x1cd63db87349467 0x1e2a327c3130c9d) (w 0x1cc2d986af0eba 0x28d650e87bc8f17 0x248251bc60910d1 0x118c42e49218cee)))) (q (q (q (w 0x28ee30c886c9473 0x28e6245848f1471 0x257a51ec69b00a5 0x257e04c80970cce) (w 0xe3251fc16701cd 0x1144520c1bd0036 0x1a443d4861f10da 0xdb415484fb0ee2)) (q (w 0xe940ec85910336 0x2054294860703a6 0x25c049807900ee 0x762521c4f30132) (w 0x31c4834a458582 0x20443ed80890186 0x2926060844e948f 0x290a525c2ff0c81))) (q (q (w 0x219426484e906c2 0x21c2521c7690316 0x290c2ab85610c7a 0x14a40ec4a4390ca) (w 0xd12526c0970126 0x283a527c163062e 0x164427d4a518b4a 0x74c301836d0336)) (q (w 0x13a41b08529074a 0x199c438858d0ac2 0x16402b8a5110ea 0x132404c80970126) (w 0x1a443e387710ed2 0x18a443686190f52 0xec227dc865149a 0xf2e29e85350796))))))) (q (q (q (q (q (q (w 0x13ee0c584fb1485 0x14ac0e98a410749 0x1e403b881508a2 0x13cc04c80970126) (w 0x2c4074453d86c2 0x1c9c004804706ce 0x1a0452386750d2a 0x1b5c42486770cf6)) (q (w 0x64c15f86d10da6 0xf9c10481d10552 0x66c0b7834b079a 0x13e427b85e90bd6) (w 0x1a343b887930d86 0x1eb43d986910d12 0x14f443686190f52 0x25c049808909d2))) (q (q (w 0x1da40c588110fb6 0x21a42ac8593037e 0x3a643284c909f6 0xd1a27dc0cb0545) (w 0x180a29ec20f0412 0x16fc4af867b8b1a 0x26404b805900ae 0x1a36065843e8d03)) (q (w 0x183c361c36d087d 0xad41518523074a 0x1c9e42c80990126 0x290630782af0545) (w 0x1854185826b054d 0x76428385030cc6 0xafc04b809303a2 0x10f4245849510ea)))) (q (q (q (w 0x216439388491482 0x83c104833e8e4f 0x24c29181d89483 0x1aa40394a43812e) (w 0x212415f8a428d53 0x1bec3a587270196 0xd8430c87a90d22 0x74a393c8590316)) (q (w 0x1c9c0cd8a438a46 0x21840c580970126 0x148c1c283a48e4f 0x19e2526c0990126) (w 0x293439346798f72 0x1c9e074836110c2 0x1474274855910d1 0x15642744a538992))) (q (q (w 0xc641524a558992 0x163431d82e294af 0x164442886030c0e 0xa7c325826b04da) (w 0x1bec3e383370632 0x15c30e87a90d22 0x25c03b807500b2 0x1a0443a82a90132)) (q (w 0x1da45298a5510d2 0x6cc0fd81d910ca 0x1c9c52981d30336 0x25c049807700ae) (w 0x21843b4818b10ca 0x270c37f472781d2 0x14845224a53853e 0x3a4430872710da))))) (q (q (q (q (w 0x3a60c580970126 0xa2a393c6650c79 0x9b43084a4585d6 0x296e17f885114b3) (w 0x247252ec66b0c79 0x1f6c04480b1016a 0x1b0c1d240b59022 0x106c04c80930c56)) (q (w 0x9c43084a5f90aa 0x1a6c33b86750012 0xd8c20d848100a6 0x114442c885506ca) (w 0x132440887db0112 0x6340c8879d10ca 0x18e2530c0e9109a 0x156451b4a638ac2))) (q (q (w 0x28de04c80970aae 0x25b421880af051d 0x21a2532c4c90836 0x15644388a5d94ba) (w 0x299e27485570ac2 0x29a628c866b0c5d 0x21942648a6114cd 0xd942744a618ed2)) (q (w 0x72533c4c90ac6 0x2622535c27904f6 0x1a4443085a50632 0x199c3d4850f10ea) (w 0x162c31185f30bf2 0x9e432081b90c86 0x16402b828b0c26 0x17ce4328077102a)))) (q (q (q (w 0x1a2418687150681 0x21440b386230f5a 0xaf42f982eb05fe 0x2134530886d0316) (w 0x246415045f381d2 0x108448e49898c3e 0x114c4244a6d883e 0x11fc42a45f38be6)) (q (w 0x17cc538c87114df 0x29ce0d284fc8be7 0x3a442c82c70be5 0x155c32145f394c2) (w 0x29de23f887094eb 0x17ce42c84530be5 0x296e0798a5b0521 0x2442882750c21))) (q (q (w 0x2994145836305fe 0x1a6c33b867514b6 0x11fc240887100a6 0x25b440887db0112) (w 0x62c22c84c90836 0x215453388550866 0x1e743b4874510ca 0x3a4426818d0322)) (q (w 0xa82074ca610be6 0x118a2f9c0cb061a 0x109449046758916 0x29862d284f894b7) (w 0x1daa50eca1d01d1 0x248c43049019202 0x66c293852110d2 0x25c04981d103b2)))))) (q (q (q (q (q (w 0x29e60e085ea94cb 0x21b253dc26d0541 0x298a53eca1d08a2 0x21c42748a7f9202) (w 0x28dc26482eb05fe 0xd8452f4a8190ca 0x28fc05782911502 0x9dc53e88590196)) (q (w 0xaa43a686bf0316 0xb0c424862b0c52 0x287443680e90d0e 0x29f6228885894bf) (w 0xc3413682a10196 0xb0c4248a5f10a2 0x3a434386fd0552 0x212252fca1d10da))) (q (q (w 0x70407a833d02ce 0xc34150829f0182 0xa4c13582eb0556 0x62c04a8093051e) (w 0x2a0615b80ec867b 0x216415b80cb147d 0x214419e80af08a2 0x115c424433d909a)) (q (w 0x13240c58a65067a 0xa2c17f8a70867b 0x21b452f833d04ee 0x1bf43898773143a) (w 0x62c07486870d7e 0x125432440e990ca 0x1a243b584ea867b 0x21c42b08a630f82)))) (q (q (q (w 0x28fe07488650992 0x21d452fc5950679 0x2996335866510d2 0x18ba541c5a509ed) (w 0x69427c4a85850e 0x21a44308593150f 0x14ac292851f109a 0x2a2e2c5863c9513)) (q (w 0x1d9c34887711511 0x21942648a8509d6 0x1d9c2754a8581d2 0x2994544c7c70d22) (w 0x3a443284c9150a 0x1c62532c2eb147e 0x138c30a468f8d1e 0x297238cc0170032))) (q (q (w 0x28fc53285570ab2 0x28fe53e82eb10ca 0x1eac52ec2bb0c3d 0x132427587690d0e) (w 0x28fc43680e910ca 0x29f6333863c94cb 0xc4c542c1670681 0x21d2547c2bb151b)) (q (w 0x1a2438a8a8f14fa 0xbfc4288a5d0f5a 0x15842ac887110d2 0x28fc4368a650aae) (w 0x18fa3d6c86505d6 0xc4c4c74a3f8cce 0x15843218870931f 0x29963d688650aae))))) (q (q (q (q (w 0x2194547c4c909d5 0x29965108a6501d2 0x21b4335858b0c85 0x1eb402c805714ca) (w 0x1a1c3b484ea94cb 0x1922548c61d0f56 0x13aa549c5951512 0x2994320476d8eda)) (q (w 0x199432047ad8f5a 0x23fe20d88fe94cb 0x1a6a54aca2109d5 0x2a5e02983b10e6a) (w 0x29c254cc2c10c5d 0xbac32147ad8f5a 0x16ac2d283789537 0x1cac24a86490876))) (q (q (w 0x1a6c53e867710ea 0x15942ac805310d2 0x299c24083630aae 0x1d143b4843109d6) (w 0x1a44343874b0f8e 0x22430c87a90f56 0x106c26488110fb6 0x2bc537887110aa)) (q (w 0x19de436886501d2 0x212433b845310b1 0x1eb442484570f5a 0x28dc33588708cef) (w 0x156454946878ac2 0xdb41d2469b8992 0x1da62ca86488e8b 0x2a2a3d6c17d0c29)))) (q (q (q (w 0x1494312805700b2 0x2a2e2928868946f 0x180a51bca3714e1 0x19ac324858d0b22) (w 0x26404b805900ae 0x181c2c8833c9527 0x1d9c34887c71526 0x1a6c434868709d6)) (q (w 0x132404c8097092a 0x21d44328a3701d2 0x2a4e12e85ea8d37 0x1a1e2ac868710d1) (w 0x106c1ac896d0c29 0xdb41d2885506d6 0x181c430859109ee 0x1643ef86690d02))) (q (q (w 0x1a6c04c80970126 0x1d9c348879b0ee2 0x3a451b868709d6 0x18124b6c8650992) (w 0x26404b85b90af2 0x27364e68752946f 0x32c21e4a9d887a 0x2a863a187a8953f)) (q (w 0x2522551c25d0395 0x252640a87df09b6 0x1f7c1c6836b0749 0x24c03c881500b2) (w 0x1efc3ce4aa58132 0x642714aa78e9a 0x1e6c3084aa9802e 0x1d943814aab8d22)))))))) (q (q (q (q (q (q (q (w 0x6ac27c4aad8ea6 0x1f1c4da4aaf898e 0x13642a646918d22 0x166c2ca886110ca) (w 0x2ace3d787749563 0x1ebc37f4ab58f9a 0x1e7255bc7cd0dff 0x69430884f91322)) (q (w 0x21342638a869323 0x11441d44ab98a56 0x26404983850a3e 0x2af634887a89577) (w 0x155c2744abf8c32 0x1a243e686489583 0x166c32446898eea 0x19ac28c86069587))) (q (q (w 0x282a562c099012e 0xd841d14ac788aa 0x17ac2c8865c9593 0x13844a94acb8616) (w 0x164c26784f692a7 0x2b3e4938860959b 0x1e3a568c66d0c09 0x1f1e3e38ad38f92)) (q (w 0x183427c4ad58bd2 0x29ce2638a7295af 0x2b6643285b90c09 0x13a256dc0c10879) (w 0x1dec29a4add8ad6 0x2b7e2ac84ea8ef7 0x1852570c27705c5 0x1d943b14ae384ee)))) (q (q (q (w 0x1e5c3bb84f68ec7 0x18623bbc43b0ea2 0x1aac039497992f2 0xa8449d829e8d57) (w 0x156450e8a8e95cb 0x2ab41504a1d90ca 0xab454f8319151f 0x9ec30a4ae78196)) (q (w 0x1e563cb879495d3 0x1932558c5911561 0x1e7a575c9eb156a 0x2596308864912ca) (w 0xcba576c7950e2d 0x15e44324aef85fe 0x25c2c885a50c0a 0x25ac3b84af18132))) (q (q (w 0x2bce49a875092d7 0x2bd633385bf0cb5 0x196a57bc2790c29 0x2ac08c4af98b92) (w 0x2bf603a805515f7 0x219257fc31910e9 0x166c2ca886109b2 0x2c0e2a582e89603)) (q (w 0x1c12582c31913ad 0x152c23547058e36 0xd044de82a0960f 0x1b063d786c09613) (w 0x1d4c3b287d10c91 0x1dae3d7876a9617 0x29aa3a3c7af0e8d 0x2b72535c7df102a))))) (q (q (q (q (w 0x9742f84b0d898e 0x196a588c557161f 0x24dc14f4b138cca 0x2c5e1858662962b) (w 0x2c6643a8af510d1 0x10ea58dc6730cb5 0xf0a58ec611154e 0x1edc3534b1f86ae)) (q (w 0x29645538a9e8d4f 0x131c26488dc954f 0x2c8e41e80869643 0x1972592c4511381) (w 0x2752593c5c70656 0x54423249d5807e 0x69458a84f69653 0x1f243cd8a58962b))) (q (q (w 0x29662938a988f37 0x190249cc4cf1271 0x1e743084b2b860e 0x2cb63348b248f3b) (w 0xa7a597c26b0c29 0x2cce1368b31861a 0xbc44544b358556 0xa2c09880be966f)) (q (w 0x19a43164b39851e 0x3ec1cc844c9677 0x2cf61f3843a8733 0x1dd259fc4930986) (w 0x2b5448549c39386 0x26ee4dd874a95ab 0xab40b38a9f0682 0xccc04083309683)))) (q (q (q (w 0x4bc4a180668663 0xcce2328463044e 0x2d0e03180610b15 0x2d161368321059d) (w 0x1dd63d7877509f1 0x13ac27884cb06cd 0x1cae3db872a968f 0x161e2c380650b11)) (q (w 0x1a4a2c4c5570a9d 0x24925a4c0730d4e 0x249617482e3025e 0x17ac31c89970f21) (w 0x2d3626384f89697 0x1dc25a7c4231169 0x15ac5a5477195a6 0x2d46255866295a7))) (q (q (w 0x22e25a9c37d0891 0x7dc1714b558ab6 0x2d662d2864896af 0x2d6e29584510c69) (w 0x18e25aec5c90cc5 0x18e25afc7bf0f7a 0x259c54f4b619412 0x2d96065887a96c7)) (q (w 0x2d9e024845701f5 0x18d25b4c04901e9 0x22e231ac52b08ae 0x1ee43914b6b8ab2) (w 0x2db63078a9e8e47 0xa7a5b7c1f505c5 0x1b925b8c231045e 0x1e9c39246e5870a)))))) (q (q (q (q (q (w 0x19e633c80088e4b 0x7625b9c9970e99 0x11c445a4b7584a6 0x2de62ad863896ef) (w 0x1ef63df87bd130d 0x1a8e029875d0d45 0x19324c3c4d90a2d 0x2df61948b7b8936)) (q (w 0x2dfe11e823b053d 0x1ca5c0c21d03f5 0x7bc17146a78d4e 0x15ec2be80669707) (w 0x2d7e5af87aa970b 0x11a23bec7bf0ef9 0x2d7c30e4b878a8a 0x1e063cb878096bf))) (q (q (w 0x102a3afc75f0985 0x172c2a64b89877a 0x192a5c5c3bd09b2 0x123c4d34b8d8f8e) (w 0x9bc0c984ea971f 0x65c0fd4b918c1a 0x1b0c28a4b93832a 0xa94150819b0c1e)) (q (w 0x1f2437d874b0d87 0x1bee065861d0f52 0x2c7a3a5c02f1465 0xb40cc43d787ae) (w 0xdae017836a8333 0x6ea0dec03f0379 0x2540b441bb807e 0x99604b826482d3)))) (q (q (q (w 0x6e2070c03d01c1 0xf406e41b9807e 0x37e01e80de81bb 0x253206dc03d01b5) (w 0x2540b547c98082 0x12e01d804a82d7 0x99a134c09704d1 0x25c1314267812e)) (q (w 0x2fe01580be84c7 0xe3220cc0990831 0xf4054438d8082 0x25363338a368153) (w 0x11a011c023016d 0x24420940478042 0x860108044816f 0xde2022c02706cd))) (q (q (w 0xe41bb43678072 0x6be01b81ae86ef 0x97a0c9c0250325 0xd4069425f811e) (w 0xde6020895481a7 0x268a209c4dd1461 0xb145b3495584ee 0x18d616286349347)) (q (w 0x1c624dfc4cf137d 0xdc48340ab8156 0x241e01a893a8e33 0x1bea49dc015145d) (w 0x19f400446fb856a 0x19fe33f80088cfb 0x14a004c6830011 0x1a7c02946838d42))))) (q (q (q (q (w 0x14e35280528d3f 0x1ca350c6ad00e5 0x1acc05040738d5e 0x1a9636681768143) (w 0x8520bbc6cf02ed 0x1bcc10a46ad8de2 0x1abe38f8352842b 0x18421a9c71d06a5)) (q (w 0x1e7c30846b38f42 0x1b3e3d186108d9b 0x5da308c7a50c21 0x1e5c10a41778f2e) (w 0x1bc63b28752842b 0x1c2a357c7650d5d 0x1c6c05046f38e36 0x1c1e3df87068143))) (q (q (w 0x1a92385c7bf0ead 0x1efc35646a58f7e 0xd4e3df83528d5b 0x1b3238dc7bf0f39) (w 0x1edc37546cd8f5e 0x1ad63dc86b48dd7 0x1cda369c7b90da5 0x1ee43c2471d8f72)) (q (w 0x1a5e3d386968e3f 0x1aea35bc7a70d6d 0x1e9c36a46bb8f4e 0x19f63d3867c8dab) (w 0x1a0a33fc7890cfd 0x1e2435046838f12 0x1cc63ae87308d43 0x1ca39bc75d0e75)))) (q (q (q (w 0x1c3c34c40738eba 0x1b6638786d88d33 0x14a004c70f0011 0xf400e40538e1e) (w 0x1fe03f801c807b 0x72387c7d50039 0xec00e40318062 0xfe01f801c8077)) (q (w 0x72020c0410039 0x1f400e407b80f6 0x1cee409801c80fb 0x723a9c8150039) (w 0x208400e4757905a 0x1d9640e801c8ebb 0x723c2c8310039 0x20d400e47899032))) (q (q (w 0x1e76422801c8f2f 0x723cfc83d0039 0x209400e47a19082 0x1e96414801c8f47) (w 0x21a00ec8390039 0x4c04340118022 0x5600a80868027 0x11a043c7d9010d)) (q (w 0xcc01040478066 0x11e04580468043 0x12a010c08b0041 0x7c387404b8052) (w 0xc63eb80308e1f 0x1cea01dc0290075 0x1f7c3a9473b8fba 0x21e3ef80868ea7))))))) (q (q (q (q (q (q (w 0x1d723abc7f70ead 0x1f9c3b2475d8fd6 0x1e163fd87848ecb 0x1e5a3c4c7e30f11) (w 0x203c3ce47978ffe 0x1e7e403879e8f3b 0x1e8a3d0c80b0f41 0x1fcc3d247a38fde)) (q (w 0x76401801c8f4b 0x25623d3c4db1275 0x2a7c01047af8322 0x1ede15581a50396) (w 0xa7c3dcc9bd067d 0x9b418682ab034a 0x59c15b83468f7f 0x153410e85548fab))) (q (q (w 0x1f7e1df835e8fb3 0x1fde18682ab067d 0x662405c51f0c65 0x204e147828d0446) (w 0x1c6c27e84390545 0x145a40ac4c7034a 0xa4a40cc041007e 0x46240ec02d0056)) (q (w 0x11c43ab482180c6 0x85e10b854e904b 0x21da414c11908d1 0x1c02416c2ab055a) (w 0x6340f182a302ee 0x5de13684c9033a 0xa3414982790331 0x18540be828a9063)))) (q (q (q (w 0x136c286483584f2 0x20f60ab80e09073 0x1532420c4df0c29 0x12e2422c5f50bf2) (w 0x2bda49dc07f00f6 0xac1474a2f89c2 0x20425c4a31805a 0x28de20485df1467)) (q (w 0x29ce44f8a7311c9 0x239a58fc3210c99 0x13a25b3c56b0ac2 0x2e5e3cb8b958992) (w 0x13a25ccc2f114c5 0x2e765908b9b8ac2 0x4625cfcb9511d9 0x164c2994ba182a6))) (q (q (w 0x23b447988e51747 0x2e9e2b088ec974b 0x11c44694b9f973e 0x29862678a609753) (w 0x113206fc15701bd 0x14325d5c041007a 0x1f640fc4bad8a36 0x2142008baf8aaa)) (q (w 0x2ece5c2854c9763 0x2ed60fb8b850a9d 0x21da5dbc1b70a2d 0x11025dcc2b50566) (w 0x26645314bbb8196 0x26663cf87970c42 0x2ef6208840f0d51 0xcfa492c1f71249))))) (q (q (q (q (w 0x10141d44bbf85e2 0x7ac2a84bc187fa 0x2f16136829e9787 0x2f1e467848d11b5) (w 0x2f2624784951185 0x11f43544bc7978e 0x1b1c4814bcb93a2 0x22d424688b2979b)) (q (w 0x2f4626388b6979f 0x1f2a5e9c3df0c79 0x15943d74bd58e36 0x8562b2821497af) (w 0x234a083cbcd020d 0x131c26488d10b92 0x22dc2e488b8979b 0x1efa5ecc4c70992))) (q (q (w 0x4c3ab4bdb84ba 0x217642e80150022 0x2f76048808d0985 0x28f25efc51f0c59) (w 0x77c10a4be187a6 0x8560c882ed04b2 0x1a725eac26d17a9 0x2f8e27589030ac6)) (q (w 0x259626785a512c9 0xa7a5f2c3210541 0x1f4a5f3c26d0556 0x1cd451e4be98d1e) (w 0x2fb612e85ee97d7 0x1c825f7c1a514c1 0x97419f4bf18e56 0x68c0cf890497e7)))) (q (q (q (w 0x2fde214871a97eb 0x164c5494bf989aa 0x217c41786a897f7 0x15dc029878697fb) (w 0x300615c89a697ff 0x300e20f84211241 0x3016240847d0d39 0x242a603c6f30fa5)) (q (w 0x16dc2864c098b2a 0x30362d6864a9817 0xcce32083330c79 0x2f8e26485ad17c5) (w 0x303e2b684110bd1 0x304600a8011007d 0xd02609c41b0d99 0x106c21e4c1582c6))) (q (q (w 0x13840f6854e982f 0x107c26a86cc83db 0x306e22883aa9833 0x231a60ec45717bd) (w 0x1bb40f34c1f8992 0x11445ef46ed8212 0x308e26c854e9843 0x71a612cc051205)) (q (w 0x23a2613c2330476 0x23c0e64c298992 0x114c5134c2b8116 0x30b620d88ce944f) (w 0x30be20f84210cf1 0x255a618c495182d 0x6446124957899a 0x30d628d89d89867)))))) (q (q (q (q (q (w 0x1d3e251874f13e9 0x269261bc3f50875 0x1b1451e44a38946 0x109c04e843c934b) (w 0x30ee2d288e09873 0x1d9261ec0130f3d 0x124c4814c3f8026 0x2740844c41828e)) (q (w 0x11fc5bb413d827a 0x31161788a849887 0x311248dc1a51235 0x9b45f24c478626) (w 0x31262ba87ae97cb 0xb32625c13d1689 0x81e1798639040e 0x2f12626c1db0a9d))) (q (q (w 0x24660d2861b1232 0x11a2627c3cf0985 0x66c4b04c5182a6 0x314e270861492c3) (w 0x118a62ac6eb03cd 0xfec20c4c5198a2 0x2426228890887f7 0xdda405c4571015)) (q (w 0x106c21d4c578e5a 0x316e211871a98b3 0x10ea62ec0911779 0x255c2754c5f884a) (w 0x318e26388e498c3 0x1a7a26ac4d51555 0x67c27c4c658d2e 0x6945e24c6789a6)))) (q (q (q (w 0x31ae0b3834498d3 0x15b42f84c6d856e 0x31be4818c5d0d3a 0x278c2b58a7912b1) (w 0xbcc2b8863898e3 0x31ce15b8c4685e7 0x31d627b860b0875 0x10fa63bc5950c95)) (q (w 0x2aaa63cc039006a 0x168c3254c7b8992 0x24404785ee98fb 0x32063ca85e898ff) (w 0x1da2641c92f0d65 0x2aaa642ca5513e2 0x223a643c90312ae 0x1bcc3e24c898836))) (q (q (w 0x32362b585f09917 0x2a72647c2371205 0x127c3244a9d8836 0x32462db850e893f) (w 0x324e00980150079 0x248a5d7c613175d 0x8e41514923899e 0x51c4814c958542)) (q (w 0x53c06d4c9787e6 0x30c06387189933 0x2aac150829f09a2 0x1a7464b4c9b922e) (w 0x1a8c36b8192993b 0x5bc1e8812b193f 0x31c431c8c7f041e 0x2564274897113c6))))) (q (q (q (q (w 0x1dac55989970f2a 0x15ac3e687cb0f9e 0x17a2638c59b098e 0x31c4324856b0976) (w 0xe464e4ca18b36 0x328e14b86cc993b 0x1c8c33c80450842 0x328a652c3d102de)) (q (w 0x32943968377086a 0x13a44b889e30696 0x1e4c3b58ab312b2 0x15ac01c83f31942) (w 0x31c43258649098e 0xce42f54ca18b36 0x2acc4cb87930c72 0x192c65084f70ee6))) (q (q (w 0x15ac263859b18e2 0x302e26c8c0a8673 0x112638cc8309d1 0x1f1c5494c83878e) (w 0xc5c353464f8c9e 0x1e423e3c2a1192a 0x16542748a931392 0x91c5c04ca18992)) (q (w 0x186a651c9ab05ce 0x2f6a652c5e912ea 0x86c1744ca785e2 0x1c6c37e421b85ca) (w 0xc1418380669953 0xdcc1ba8904860b 0x10fc57984fc9957 0x32b6175829095e7)))) (q (q (q (w 0xcbc0aa814b01e9 0x32be589865f049e 0x3d4658c14d02d1 0x32bc22a883d1967) (w 0x18c401580290016 0x32c5844caf8cca 0x1e92584c167055a 0x2c5848cb588a2)) (q (w 0x18c4135800f001a 0x1fac18682eb0cca 0x11b43f74b09903a 0x1bc460b87a2996f) (w 0x2c06582a10e06 0x1d5a65cc00f001a 0x3400584ab196e 0x9dc3ae4cbb801e))) (q (q (w 0xa8465fc30d197b 0x330e0a8832e9983 0xa046578b090f11 0x16c007800d0016) (w 0x2c26332864104ee 0x2eba657c40108d1 0x32c42324cc58b96 0x1d5a0a4c1690292)) (q (w 0x30407a814908da 0x26d43e68749182e 0x3c006800b0586 0x1f8c02d802b0052) (w 0x106c24a826b15ce 0x2c2440787f30fde 0x331e2b5801c9613 0x33261b283631239))))))))) (q (q (q (q (q (q (q (q (w 0x2c24665c47f0f41 0x1fbc005800d001e 0x333629586329613 0xeaa667c5c90cb9) (w 0xa402f83a707f6 0x15e42a6402f805e 0x1fde12e87f687f7 0x7540ec824104c9)) (q (w 0x334602e8029005a 0x334e26584cd1241 0x3f407c80d702d1 0x335602d802b0052) (w 0x2c017866b1995 0x1fbc316800f001a 0x1ef63de8712805f 0x203c2c88cbb0cb5))) (q (q (w 0x24d426389e309f2 0x9ac0d2829f0e02 0x1fac18682a91612 0x1d94017862704ee) (w 0x3c006800b0582 0x32ec28f87fa9977 0x2c944014cbb805e 0x2c2401786271976)) (q (w 0x2572017cb0908a2 0x1bfc1508cbb8182 0xcfc3df87150ff6 0x2c2413582ab04ba) (w 0x9dc3f5830d05d6 0x64a3dfc02f103a 0x33666018cd78da2 0x1efc3f3852b19a1)))) (q (q (q (w 0x3c006800b003a 0x2c9458447bf805e 0x19ac1844b098f7e 0x1efc584805d00b6) (w 0xbe13b802f103a 0x3d42118aa70f11 0x55c26787f30eae 0x1ffc25a84b1029a)) (q (w 0x16e42458785010e 0x197c2df85c70b8a 0xc2c190880f0cba 0x34005802b0052) (w 0x1efe13b87eb001e 0x9ac06582b51311 0x34005802f0f3e 0x17140434989801e))) (q (q (w 0x32cc3f14b098b8e 0xa4005883d1312 0x1fcc3df805b0056 0x7840828caa907b) (w 0xb34167843f03c6 0x1bf438187070de2 0x1e2421180cb0542 0x11ac07a8757055e)) (q (w 0x4cc0a5815502a2 0x1e1404387ff0786 0x16fc2e385c50b72 0x1fcc41e865f0cb6) (w 0xac014801f00be 0x1fac13587dd0fae 0x1e7c40e82eb04ee 0x3c006800b005e))))) (q (q (q (q (w 0x2c543b241058f7e 0xabc1b6839503aa 0x554267844b089e 0x1e140de80870ffe) (w 0x16fc2e385c50b72 0xb432f865b0b22 0xbc3cf826b0052 0x1efc007800d0016)) (q (w 0x26e452e414b820a 0x20f60b383410e2a 0x34005802f0f3e 0x111466a4989801e) (w 0xabc4c487e301ea 0xa4082814b1962 0x2074175805b0056 0x34005802f0f3e))) (q (q (w 0x1e7a082c7bf001e 0x34005802f157e 0x11d409e414b801e 0x804481869d0d8e) (w 0xcfc0a08237023e 0x192c4d682a10682 0x245c3478b45059a 0x1ea43da870712f6)) (q (w 0x1f5c00f861d0f56 0x1e7c157826b0fba 0x3c006800b005e 0x414407814b0fde) (w 0x20743f582eb0f7e 0x18643cf410584ee 0x3c006800b005e 0x50630e879e823f)))) (q (q (q (w 0x3c006800b005e 0x1efe2db8c34888b 0x12c43f98c5b0ead 0x3c006800b096a) (w 0x1fcc0678caa962b 0x113c55781ad0542 0x2c5432f830b02aa 0x245c27c84f706da)) (q (w 0x1eac3d887a9126a 0x1ffc26781330c36 0x17142dc8785010e 0x1f5c00f85bf0b8e) (w 0xbc3cf826b0fba 0xaa4007800d0016 0x283a3ffc591020a 0x164458ac7a912f6))) (q (q (w 0x1e7c30d87ff101e 0x3c006800b005e 0x11123ffc1050552 0xa7a592c1050552) (w 0x9ac0cd8c5b8632 0x59c3c44cb38552 0x3c006800b19a3 0x74c1298345057e)) (q (w 0xc6414f81a50fce 0xaa41358029005a 0x143c3c287b50d1e 0x2c943d489171966) (w 0x343ff8613020a 0x326a659c00f0016 0x1e143c481ab185e 0x7c005851d057e)))))) (q (q (q (q (q (w 0x1f743eb800f001a 0x30bc63d4c9b8552 0x1d940d2819d0b66 0x3400f800b1936) (w 0xa7c2f187d7001e 0x1e8c154891716fe 0x2dfc48186850f1a 0x26d448589ad028a)) (q (w 0xc6415082770fd6 0x9ac3ee87d71966 0x2c943d4891712f6 0xaa4007800d0016) (w 0x106c3d145b3820a 0x3c006800b164b 0x414140864098f7 0x3c41287a09937))) (q (q (w 0x2662412c00b001a 0x1fac1788b5f0b12 0x12bc0438b27048e 0xbc3cf8613104a) (w 0x197432d81590552 0x326c3d081050ffe 0x203c005800d001e 0x11fc3d141058b66)) (q (w 0x3c006800b0b13 0x199c3ffc7a10b67 0x414005800d001e 0xc9c5bf864a904b) (w 0xbc157879e864f 0x2666007800d0016 0x192c4d68b7f1205 0x1f5c00f867916fa)))) (q (q (q (w 0x245c4bd826b0fba 0x1e7c4cc861d0f52 0x340078319005e 0x326e412880f0016) (w 0x9ac20f84cb1555 0x1e7c4cc861d0f52 0x3c006800b005e 0x17dc2874cb38fde)) (q (w 0x1f9c3fd851d03a6 0xa4016819d0356 0x9ac14f819b0c26 0x1e7c30e87a9122e) (w 0x3c18c8999005e 0x203c082800b001a 0x52407b4105904a 0x1f8c236875708a6))) (q (q (w 0x326c06780c30f4a 0xa840608cb3020a 0x1ea448b87ef0632 0x209440789990c3a) (w 0x9ac02d802b0052 0x34005802f0f3e 0xbc3384105801e 0x331a412c645020a)) (q (w 0x3c006800b020a 0x1ea448b8cc09937 0x3c006800b088a 0xc343f54cb384d6) (w 0x114c2254cc184ee 0x11b43ab84ab198f 0x1e940608825101e 0x32cc06187e3019e))))) (q (q (q (q (w 0x2096007800d0016 0x19040a4828101e9 0x11b423f87570f42 0x2c02d802b0052) (w 0x304412800f001a 0x1e8c65980c30fc6 0x526007800d0016 0x522412ca350c71)) (q (w 0x2c017879f055e 0x20720a4c00f001a 0x1eac4cb863905d6 0x47e64d82a9023e) (w 0x326c40ec2f10c71 0x1f044dc84449937 0x1e8465e811f1936 0x47e005800f001a))) (q (q (w 0xfd44818c050fdd 0x10ec0688bbd194a 0x21c3f9822b087a 0x7c25884af0956) (w 0x41400e87dd0fae 0x11143d487430916 0x34005802f0f3e 0x11b43d14087801e)) (q (w 0x95c5bf85ea9937 0x21c20d87f29967 0x32dc3ab87ef0956 0x21e007800d0016) (w 0x3400582ed1979 0x32fc19f4757801e 0x1a3c043825b0eae 0x41400e84450f6a)))) (q (q (q (w 0x21e007800d0016 0x2c04384810f45 0x47a043c00f001a 0x3d43f14cb78c86) (w 0xc3414080e11312 0xf043f584b10956 0x153c2a682d90802 0xa402f86551962)) (q (w 0x2c309805b0056 0x32dc1758999001e 0x155c2ac87970c7a 0x2c082801d010e) (w 0x266408f800f001a 0x203c245814a80b7 0x1264324405b80b6 0x1d5c19f405f8b42))) (q (q (w 0x1a3c082801d04b6 0x2c4cc84450f6a 0x21e660800f001a 0xfdc1758a751949) (w 0x51425e89030682 0x47c082801d0fae 0x330415087b50d1e 0x301413587a9122e)) (q (w 0x1fbc3ee801f010e 0xbc3cf8999088a 0xbe007800d0016 0x10ec1ba85230ff5) (w 0x59c48180d318f6 0x74c01784c302c6 0x94c5b8825d0fce 0x743eb8029005a))))))) (q (q (q (q (q (q (w 0xa843a18149020a 0x9ac660829f0336 0x301435c87a9122e 0x1fbc3ee801f010e) (w 0x266422287b30ec6 0xbe005800f001a 0x17c419f85571535 0x47c082801d005e)) (q (w 0x1ed434787b10f2a 0x340058999088a 0x1fea017ccc1001e 0x6b413287e71486) (w 0xa4016822b0342 0x32f208fc19b00ba 0x1a3c0b2834105de 0x2c4cc84450f6a))) (q (q (w 0x526660800f001a 0x31c3d28cc70fc5 0x47c0a48c5d01a2 0x743eb801f005e) (w 0x30414f805b020a 0x1ea448b8cc10542 0x340058999088a 0xbe043826b001e)) (q (w 0x4ac02dc1270681 0xd14092833e810f 0x47e2d089ee820b 0x2642092c32516f5) (w 0x1ea20a4c593099e 0x12c432f414b9556 0xb66068843c8503 0xfc4192c34d0761)))) (q (q (q (w 0x11162b08b5e87e3 0xc8413684951971 0x1a0c38646558fd6 0x1fae550843e8eaf) (w 0xca619480c70541 0x25424c4c5ab0d4d 0x26dc1a049918b2a 0xcac17449998c3a)) (q (w 0x93c19b49ef83ea 0x2a861f984f69487 0x277a5bdc1b50a29 0x3dc6684c7b8f9a) (w 0xa44175834102ba 0x3c006800b005a 0x304017802b0052 0x2a143c44cb18542))) (q (q (w 0xa3c14882c305d6 0x19ac4e94807900e 0x1fec4ae87a4996f 0x1d943c481a50196) (w 0xb414782c10586 0xac007800d0016 0xa7c15080c1005e 0x32c438a89b90282)) (q (w 0x506007800d0016 0x1c543da861b100d 0xb40a086ff0e0a 0xac007800d0016) (w 0xaa45184141805e 0x5060a08807805e 0x1d7414882ff0ffd 0x2c0168141061a))))) (q (q (q (q (w 0xbc015800f001a 0x1e2406582a48283 0x28c617f829092bb 0x32c6017802b005a) (w 0x9b43ffc75d0ffe 0x2c006800f0282 0x266e185899a8283 0x1b0e37f87490d85)) (q (w 0x1c5414882eb1509 0x18a44cd86c31973 0x3416187890196 0x2cb43f9800f0016) (w 0xb4147862b0b7e 0x201c0a0802f0056 0xa9437f8cb88c57 0x201c16187890196))) (q (q (w 0xa3c1608765034a 0x1e14017802b005a 0x3c005800d0c56 0x18ac59687a48c57) (w 0x18ae007800b001a 0x16e40fd815305d1 0x1974593865f1612 0x18ac185830d0eba)) (q (w 0x174007800d0016 0xac016828f0c52 0x305a02ec141005e 0x11440a0462b8196) (w 0x266c32a87f29337 0x203c2d987a105fe 0x1e24148880700ba 0xac016828f0586)))) (q (q (q (w 0x3c005800d005e 0x1e843de833e80bb 0x201c136875d1962 0x7412e829105d6) (w 0xa3c160876500ba 0x2c017802b005a 0xa822d9c00f001a 0x201c06585b30f72)) (q (w 0xb0c3c4829105d6 0x1d9402e801d04ba 0xac016828f0582 0x3c006800b005e) (w 0x340058141196a 0xc343ff405d801e 0x34005805d0b67 0x179c1a3405d801e))) (q (q (w 0x3c00685b28bcf 0xb414845b38016 0xa9232ac02f0056 0x3d40e880c10336) (w 0x59c3f387e3057e 0xd04129825d02ba 0x1a3c32a82eb067e 0x18843d487b5122e)) (q (w 0x201c0158029005a 0x2c02e879f0b66 0x32b232ac00f001a 0xae017802b005a) (w 0x1d745af8cb10f41 0x1ea448b85b3178a 0x1743cf88070c3a 0xbe007800d0016)))))) (q (q (q (q (q (w 0xa4016852903a5 0xe442bc86028f73 0x16dc5af85110f42 0x1314264851b0f2e) (w 0x7040d284eb0ff6 0xbc0cd87b90eca 0x1eac4e486551006 0x1a3c015833f04a6)) (q (w 0x1e7c0a0861d0f6a 0x3440385b300ba 0x1c6a017c00f0016 0x1e92288c2710842) (w 0x30c06787e308a6 0x50440382710542 0x16cc007800d0016 0x2c2298cd08f7b))) (q (q (w 0x5060a0800f001a 0x10fc1f986a717c1 0x7c065815f153e 0x57e20d87dd0fae) (w 0xd8c0e4819d0cf9 0x84011843109ce 0x1f5c00f86970d6e 0x57c20d87b10dce)) (q (w 0x1d9412a87ef02ca 0x8343de81410fe6 0xac1a0802f067e 0x1d0c2d987b50d1e) (w 0x1eac4c187a9122e 0x1743cf88070c3a 0x57e007800d0016 0x5940af83d30d3d)))) (q (q (q (w 0xbc10687dd003e 0x1a3c0158341067e 0x1743cf861d0f6a 0x16cc007800d0016) (w 0xafc4ae401f900e 0x14a43dc81d90336 0x94c0a087f3003e 0x1a3c015833f0682)) (q (w 0x18743d487b5122e 0x16cc4038029005a 0x1743cf86551006 0x2e007800d0016) (w 0x3611c822f067d 0x197a007c9970e25 0x193200fc6630bea 0x198a014c1390276))) (q (q (w 0x1532015c5cf095e 0x10fa016c4630812 0x16ec2a6402f8836 0x123421e405d877a) (w 0x199c32f41418846 0x72624e864c82bf 0x3172273c31d0d51 0x147c1d245b384ae)) (q (w 0x1ee624e843c8cab 0x1ee23dec5a50c95 0x1d2461847b98846 0x1f7619c801c8faf) (w 0x1f8e12c8191038d 0x1f9e211848d0875 0x1fbe2ba82f50c71 0x39a3f9c6670cb9))))) (q (q (q (q (w 0x63448e47fb8196 0x13e2401c1910fff 0x1a72403c1a3184e 0x2fd448181c7041a) (w 0x25643d787fe901f 0x10fc1f9843c8fff 0x1ffc403880e92bb 0x75a403c4c71006)) (q (w 0xec418880f8a56 0x31824cdc00b007e 0x26b406189030386 0x3b46598329053e) (w 0x1bfc3ca897b01ce 0x1c5c388876b0d82 0x1d9412e8c6d0e2a 0x1e240e88167055a))) (q (q (w 0x266c05780bd050a 0xec018873b0e1e 0x1d4c48883070aae 0x742c0807d04ca) (w 0x9ac01f83190af2 0x2b9a061c00b0f3a 0x1e943d184950836 0x190400586291756)) (q (w 0x9ac06182c30f12 0x1d4c488879d060e 0x10641d140c38016 0x1fc1b586410c52) (w 0x2c18380410076 0xa2c40781989337 0xec13280c31336 0x15e42bf858100fa)))) (q (q (q (w 0xfc3a98911060e 0xb040cc40c38016 0x30a407c28d0522 0x1d4c488830714ca) (w 0x114c07c40c38016 0x1e243d282bf017a 0x1d9462e80c701a2 0x32942f58a9304b6)) (q (w 0xf401d80310e1e 0x186c3d88795023a 0x2b9207cc00b055e 0x1e94274843b069e) (w 0x12ac263859d09ea 0x198c1e087850916 0x3e42c88baf1032 0x1d0c659829f0542))) (q (q (w 0x1ea44e48795122e 0xabc30d87ab0f62 0x1cec387832f061a 0x1ec03e807f0062) (w 0x9dc3ae826b0c26 0x20643c2434f8016 0x25ec32585910b36 0xc84157861b0f52)) (q (w 0x9dc3ae834f0f3a 0x742bf85570c26 0x1e7c3a989110af2 0x30921a7c00b0186) (w 0x14f42cf80e7018e 0x2f43c487a302ce 0x16740c58291015e 0x1c3c4c3878512b2)))))))) (q (q (q (q (q (q (q (w 0xfc02080310e76 0x1eac4e48591060e 0x1ed434787b3138a 0x155c00582af0c36) (w 0x15e400e87531222 0x2c1a780c30f3e 0xa3405e87889337 0x1f1a584c2a90576)) (q (w 0x1a8c07c86d71722 0x103c12b825b147a 0x32942f58a93181e 0xc439d870f1336) (w 0x1d4c488811d0aae 0x15e400e80c30f3e 0x1ec43ca87ab1392 0x188c00587a9122e))) (q (q (w 0x13642e4851681f3 0xc1c58480f88f8f 0x30c3cf87531222 0x462061c00b069e) (w 0xaec41e40f9825e 0xd3e0a58618860f 0x288452a483d8992 0x2c2664087b09337)) (q (w 0x21824e6c9cd0875 0x16442994be18a46 0x24460058910984f 0x1612033c00b00cd) (w 0x2c59c45858016 0x2e160058b849673 0x10240cc00b1031 0x2c5d540418016)))) (q (q (q (w 0xfe005803e9757 0xf203fc00b00fd 0x2c03d403d8016 0x2ece0058bb280f7) (w 0x1f249dc00b1275 0x2c492407d8016 0x2ed60058bb4924b 0xcca608c00b1821)) (q (w 0x2c64943338016 0x2e005830498c3 0xc1632182eb068d 0x1aa262fc34b18bd) (w 0x2a6c1a04c8184b6 0x59c31187b50d1e 0x31a44514c938576 0x443c44c69918a))) (q (q (w 0x1e264248013002a 0x2812657ccaf08c9 0xc84485829f0b22 0x186c49e8a54940b) (w 0x1444137867c9963 0x9c01284f0996b 0x6e428e858e89e3 0xf641ad850d0a2e)) (q (w 0x9e440c8277175e 0x22ba65cc27b09b2 0x12f44cc4cbd9662 0x32fe0da850e9333) (w 0x2cac4884cc18a3a 0x18f418185849657 0x48c0834cd18c82 0x1c6a083c45f027e))))) (q (q (q (q (w 0x25d42f5413f84e6 0x12a22fc25d0c36 0x31d24bac2c10586 0x31f263ac95b0e86) (w 0x17443314c7d8462 0x1e36342878c99ab 0x19a66dc22700cd 0x336a66ec2fb05fa)) (q (w 0x4c6147828b0262 0x14ca66dc1f70aa5 0xbfc5704cdf8ab2 0x338e231885c99c3) (w 0x2dc2614ce588da 0x1a743a089030052 0x28c0704ce780a6 0x144a674c0fd01f6))) (q (q (w 0x1d46744ceb8336 0x24b2674c0950126 0x2162676c71b0dfa 0x19724b6cb2d12da) (w 0x18f42c5853f15de 0x1d402b80590c82 0x2ae2596c5e300ee 0xb044268a930ee2)) (q (w 0x2cb45384ab990c2 0x155c2b08ad8965b 0x2a2a56cc099012e 0x2182545c62d165a) (w 0x2704434833917be 0x2ae2596ca8b10ea 0x18f42ab858b09b2 0x21a45808b2d10e2)))) (q (q (q (w 0x18b402b80591382 0x270654588750c62 0x1d4a545c11708d1 0xf0c23284e1014e) (w 0x123c51c835d10ba 0x125442c84490896 0x1d403c80590916 0x2c043244ab980ee)) (q (w 0xdb44f58860965b 0x24c1d583a30a02 0xd641b54bdf8132 0x24d43e78b2c99df) (w 0x29125efcab917be 0x199453b4a458316 0x27045ef887519e3 0x29da5efc05919de))) (q (q (w 0x27045ef88690cd6 0x29de00783409383 0x2b7a4e0c9c110a9 0x21c256fc86501d2) (w 0x11444e04bdf8e4e 0x1f0c5318bde99e7 0xbac34d8adf125e 0x21942c58677101e)) (q (w 0x15c02c84d909ba 0x178c4e08613098a 0xe9234dccf310b2 0x2acc4f5836d19de) (w 0x21d424a8b2d0f9a 0x24c02c86250cca 0x1a6c43089c10132 0x75a596ccf310b2)))))) (q (q (q (q (q (w 0x66c426852b0582 0x2acc3ca89e31526 0x2c0448587cd0f9e 0x1a6c43080970126) (w 0xbfc428863d0aae 0x197234dcb2d0c82 0xbfc34d8875065e 0x18f4320858b0a7e)) (q (w 0x1d402b8059165a 0xe9229fc5e300ee 0x29c234dcaa506ba 0x2b1433d453f8a7e) (w 0x26404b805700b2 0x25ec51c86488cf7 0x21d42c884eb0ece 0x1a0433d83c30d0e))) (q (q (w 0x136c28c886501d2 0x131403c805909b2 0x19ee29f88691382 0x33bc22885250d35) (w 0x270404c809300b2 0x14fe33d853f10d2 0x19ee245848d19c5 0xe8a340c73f016d)) (q (w 0xd8404c809306ba 0x1a6e2b084ea8d0f 0x13b239fc11705cd 0xcfa4e0c619127a) (w 0x155c2f2864305d6 0x1dc0c181bc954b 0xafc22c4b0189e6 0x25c04981d10a7e)))) (q (q (q (w 0x253457f8086965b 0x2cb4426852d1006 0x21c440880890fb6 0x1ed434784f314de) (w 0x62c29f886d0c32 0x138426f87530136 0x25641b2836301d2 0x1eac4e484c509d2)) (q (w 0x14fc43688550c32 0x2cb6106833e95ff 0x1f6c34f813f0cf9 0x106c26288110112) (w 0x21b442c86190f56 0x190c17f88510a7e 0xd9453788710aae 0x1c6a09fc85506c6))) (q (q (w 0x131420d813f04ea 0xcfc10687ab010e 0x1a3c17f8851061a 0x215442c86190f6a) (w 0x190c175853f10da 0x2bfc53788710aae 0x13e40b78192827f 0x1e1c2bb8aa504ba)) (q (w 0x1a7c029852f0daa 0x4fc4e083d301d2 0xc34043833f041a 0x190c17582ff10a2) (w 0x1f6c5808aff0aae 0x29bc43884c50112 0x1ed434787b1126a 0x4fe29f886d0c32))))) (q (q (q (q (w 0x1e1e29f82af10d9 0xd741c6413f827e 0x2f7e053846495ff 0x24c1d2813f0745) (w 0x2bfc02c8cef0132 0x213209fc07909e6 0x1f6c0c581d31866 0x204404b80930112)) (q (w 0x291a57fc19b10aa 0x212457f89c106c6 0x13f422983f70476 0x113c1b6839509ee) (w 0x131406081450896 0x1ec449a848b027e 0x14fc43688550c32 0x1f6c2b78c04948f))) (q (q (w 0x2a1257fc8550112 0x29f443a86470576 0x114c4248aff10d2 0x190c175853f10da) (w 0x2a1653788710aae 0x2ae4253c46d094d 0x240c350875b150a 0x10cc42a88110112)) (q (w 0x17941a1475b87ee 0x190c1758a7d10d2 0x2bfe53788710aae 0x4ec57f849b10e9) (w 0x1d6e11d875b028e 0x51c09d82bb0681 0x190c175853f10da 0x39209dca6f10e2)))) (q (q (q (w 0x2402380b102ce 0x4ec35581a90346 0x1cbc22986991092 0xfcc1bb84490e66) (w 0x1f6c3ad84f706da 0x4fc21988110112 0x27143d889350916 0x18643da868f0f66)) (q (w 0x21544e08363148e 0x14fc4368a950aae 0x2a1439640e5898a 0xdb41f983770892) (w 0xd8c07284fd09f2 0x10cc26289c1152a 0x1ec449a848b027e 0x215430c87b50d1e))) (q (q (w 0x129a072c53f10da 0x1d6409d89030b62 0x11242298a851092 0x2243ad84fd06da) (w 0x4fc21984c51022 0x1a3c3d889350916 0x21b442a86190f6a 0x129e1fb85570a7e)) (q (w 0x212409d81ad1849 0xdb41f9844908a6 0x84425384f709f2 0x204404487db0aae) (w 0x24d4245813f098a 0x18643da868f0f62 0x39429f886d10aa 0x137c04d8752894f))))))) (q (q (q (q (q (w 0x1cb4074867909c2 0xfcc1bb816f0892 0x1f6c27b84f906da 0x4fc21984c51022) (w 0x150423146998916 0x124409d885d0e67 0xddc27e823b0d56 0x26c33c867d0e5a)) (q (w 0x212427084df0ea6 0x1f6c03c845301d2 0x2044044807700ea 0x122c09f8433098a) (w 0x1a641fb87b50d1e 0x1c6209dc7b1126a 0x24c404d885d0922 0x2194270832f0ea6))) (q (q (w 0x198c33388690b26 0xdb443a84fd0cb6 0x1e41d18ab90d0e 0x22403b80750fb6) (w 0x21c426280990126 0x122c02c8cef14de 0xfdc2c8885506c6 0x74415482a28923)) (q (w 0x5bc0b9884d1602 0x1a64248813b031a 0x62c25384e906c6 0x131404b809301ca) (w 0x1ec449a87ab1392 0x215430c87a9122e 0x396523853f10da 0x119409dc46d10b9)))) (q (q (q (w 0x1dc03a8079014e 0xf0c672449190aa 0x1e402c875309c2 0x124442a807700ea) (w 0x4fc224844b06ba 0x31c0b080ea8923 0x1a5448182a9008e 0x19e42ce81bf03a2)) (q (w 0x15e404d88690a5a 0x2243ed84e30ea6 0x21c440880970126 0x1ecc4e284f314de) (w 0x13a41b1823b0336 0x25640b7818b098a 0x18643d589c90aae 0x58629f886d10aa))) (q (q (w 0x169443a84ab0275 0x1e40b084e110ca 0x215409f807700ea 0xa1c2fc864082c3) (w 0x15c02c84e10b16 0x1d4a253ca6f10e2 0x3ec07b84a70172 0xeac04a81611092)) (q (w 0x124409f844706ba 0xe8c1b684fd09ee 0x16467780990126 0x21b430c87b1126a) (w 0x3da0b0c4c50a7e 0x25404980fb050e 0xc3417f885086bb 0xaa4253c1670682))))) (q (q (q (q (w 0x21241758a6f10e2 0x2144186833e8d0f 0xbac537887105fe 0x62c4348a950bca) (w 0x69442681d10a52 0xd744248687056a 0x13f40cd81610c86 0xe8c1b6844709ee)) (q (w 0x26404b80930756 0x33bc5378871098a 0x24d4248813f00b2 0x18643da868f0f62) (w 0x2f2a0b0c53f10da 0xd1c18d831d041a 0x155c32182eb0682 0x1a3c40880890fb6))) (q (q (w 0x212415d81670f6a 0x1ecc3b1848108a6 0x215430c87a912f6 0x58409f8a6f10e2) (w 0x11a1aec53f10da 0x1d4c34b809b0ffe 0x3b427084df0d3e 0xd8c21780e90a7a)) (q (w 0x11f41ae84e912b2 0x114c42481670576 0x204404487db0902 0x1eac4e4813f098a) (w 0x1ed434787b3138a 0x21b442a81610c32 0x1a5c023435d8a7e 0x10bc34f80ed0923)))) (q (q (q (w 0x59c15d87ff0a7a 0x21243a9809b0902 0x3a422984e109be 0x13a44ac836506c6) (w 0x131440880890fb6 0x27143d589c9027e 0x18643da868f0f66 0x14fc436885502c2)) (q (w 0x10be2f384c281db 0x4fe0b08453027d 0x21240b382bb085d 0x29f41758869027e) (w 0x21d407685570c86 0x1ed43b1868f06ba 0x21b407286190f66 0x39653788710a7e))) (q (q (w 0x21a4311893d1439 0xe94426851b057a 0x38c22c8385149a 0x14fc43680990126) (w 0x218426c805919de 0x156454a40ed81ca 0x14fc43684c5027f 0x218426c80e910ca)) (w 0x2a7442c416181ca 0x14fc43680c101aa 0x394430894910aa 0x6bb))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,139101912670352),(6,1441184869865873447),(7,3121473),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,1080970574069645424),(15,1148550411768807614),(16,17716936713),(17,1243008891927830546),(20,210015244001311),(21,1148547112294277310),(22,8707921672962852905162),(23,1540278907021344790),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(34,1459212463857246274),(35,17717067785),(37,92369178460297),(41,15089778950057228369924),(45,1441185969646010397),(46,8892393622247847977167),(47,210015244656719),(51,112161730035856),(57,14942214005766452543494),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,175926021652509),(80,130869245464505973024653331),(84,98416895131799),(85,128658296758419),(90,359028303870629451561504546837),(91,1513271052884099148),(95,85772108734610),(97,9335119983614356635794),(105,10256777031044749778962),(109,86871620378770),(110,117657945956498),(111,122609909039255),(112,117658348609682),(114,15234900071),(116,128657424261157),(118,124809133563929),(124,851282594758877330),(130,1441185969377509405),(131,3858156880637391879129872562009310750438457350),(143,1720444884227842110),(146,210015244214303),(152,8744675526429327523984),(157,981897980142665813),(158,1270064574820999191),(159,544997684500250660),(160,188022595969046),(164,4169446102448839475241),(165,207264519176242),(175,1148557009375445182),(176,124809133564017),(180,10805821596),(181,10805805208),(187,3947868974940936232982),(201,1315075283132653602),(204,94569275629730),(215,10847144907794660253730),(220,95668787273890),(221,126455112851618),(222,126455515504802),(228,1720444882751512638),(246,1071986469458256035),(259,114859537981652103437107245),(266,1914088669464338473),(267,8781713157805590323373),(269,855786745484386458),(303,11216124826914795126824),(305,97318457409704),(306,131953275027628),(307,131953275027624),(308,131953275011240),(320,1153061707037786271),(334,8053252101),(364,1540282755446358047),(377,1711436585461309485),(386,11807055747625968336928),(387,66524614721561),(402,12175256455500821782597),(403,14094708658021329158191),(404,11437553313642279329817),(408,17047216314),(409,1153060607727722640),(412,69827377897575),(414,210015244632151),(423,66527030820914),(425,126034132625999394608021571),(430,8375510943229983572024),(435,1468229558850871362),(437,13691822274),(443,1468220762757849154),(444,9408915964909761839248),(445,1017933926202114243),(454,1035945575865442498),(460,70427898954367077646016662),(485,7343049350197241128486661276581930),(491,128656686538949),(504,12175351037690066329669),(509,9335137999664885547210),(521,1085495069048692899),(524,131955422773452),(535,871606505891931988561775493152),(546,563016481055932472),(559,4464621033075992100905),(584,26642546697),(591,1720444884026613839),(593,14094852773211485651023),(595,96723400472931679202639897),(618,1860045475479576626),(627,21103076649220552562976365720838914052),(632,23891640325),(637,11437373169657184567321),(648,229254751756307),(670,1441182670104338464),(671,16711966865),(706,1139543212781961360),(707,138554573168874),(708,106663500726397),(729,279798931434322232469683748868),(761,11437373171306854760473),(776,237501088940082),(784,3080313),(789,1540282755446382617),(794,140754199847065),(807,38387564232380473602957353),(810,9187518994583777738888),(826,14698496095),(827,128657424294033),(828,14499438098204019703812),(829,7600968381161179701335),(830,14647012050793696116740),(831,14794586003383372529668),(832,1765472632016846924),(833,14794631044877875544068),(834,15089787958356128956422),(836,197370860912734),(837,56630687997957),(838,1540278906820018201),(839,3547457),(840,27717001310),(843,3252489),(845,1603350194002083876),(846,14499483139698522718212),(847,14610163604140780027908),(848,14794640053176776130566),(849,14942204997467551956996),(850,126034132481866612198375459),(851,14351918195407746891782),(852,1582216129875072045039775274549252),(853,14610172612439680614406),(854,126034501461787381667807268),(855,129660910084843282132140099),(856,188421),(857,233103042428978),(858,3219733),(859,3252501),(861,3252503),(864,3449113),(865,1042417452724886891449029165078),(866,3186971),(867,3219739),(870,231453774987314),(871,235302065684530),(873,3219749),(874,3252517),(876,3350821),(878,3252519),(882,1071985919501590743),(883,3481897),(884,3547433),(885,3186987),(886,17614096474918247351157474233877225490),(888,3514711),(889,3547451),(893,71939646596718677342011417),(895,3449143),(898,3547447),(899,3416379),(901,3416411),(903,106663500726277),(908,255039224581416696507137130500),(909,229254751731762),(910,3219787),(911,3219821),(913,3219781),(914,3252549),(915,140204713124076),(917,3187015),(919,3252551),(920,3318087),(921,1067482319538602203),(922,3187019),(923,3318091),(925,106663500726289),(927,8080520683831013228691),(929,3383639),(930,1044949475913695303),(931,3449173),(932,3449175),(933,1663173),(935,4685936913318104653894),(937,106663500726417),(939,11695578040494670872580),(942,873800593164091450),(943,210562785607712),(945,3514721),(946,873790697559441448),(948,1720444884228071518),(949,3449189),(950,4685968450061441941540),(952,3023207),(954,1896075923175522342),(955,33249260510085932840009798),(957,14056914439506498437162),(958,3416427),(960,3481963),(962,1035934577795940454),(963,15234900025),(964,927837191354384408),(965,2271904730338006148787891343589382),(966,13540261456164526620678),(970,3481969),(971,1053948976305422442),(973,227055728476219),(974,1144020968852832382),(975,1116999371088609400),(976,1135013769598091388),(977,106663500726356),(978,963876983758012502),(979,8892375605649576845480),(982,11946729635),(983,1603340847884378153),(987,6937317024745032777343609151553577),(988,1540300897656692758),(990,1720444883825385534),(991,1085496718316552407),(995,1148547113099509926),(996,1076469725167599760),(1002,1441184869328953369),(1003,1896085267950510102),(1004,1071985919098699949),(1006,72542707243241762295095399),(1007,8670987648569087393987),(1009,1333096279047479334),(1011,188022595969094),(1013,1697904893777985558),(1015,25502392365),(1017,1148557009375576254),(1019,1441214007192543273),(1021,10330568525233403404308),(1025,1541626550355567458638367574507524),(1027,2194800032385321308686015562851482927395126465505192361988),(1029,136904701313177),(1031,9187325323305381281940),(1033,828760199246659732),(1034,1032550203062307902871061282857),(1036,8781690634857503539346),(1038,208915598770235),(1040,923340188796805266),(1042,68727597793340),(1044,8080583733674698309778),(1046,11275534393),(1048,846777896559509652),(1050,12617973923),(1052,1071984270166769859),(1054,66527634800690),(1056,15772180658),(1058,9482711950605160300746),(1070,981897980142665818),(1149,103366039732281),(1150,1071986469458452675),(1151,4464553466435654320178),(1152,3121509),(1153,14462598659850004201478),(1154,1582191371073917402547305542893572),(1155,255041945107354289329886330884),(1156,136904701624535),(1157,210015244632123),(1158,140202431078602),(1159,140203504918735),(1160,1139541013624488080),(1161,3137657),(1162,195728975896674),(1163,3383607),(1164,4464575970688150994985),(1165,4464575970687949619241),(1166,1541626551262151142884897198227460),(1167,1062978719374139562),(1168,14351864145614343290884),(1169,1612350796187099174),(1170,589330491430527478378198753424),(1171,15772475570),(1172,130307899932843),(1173,11437445230550160130089),(1174,11437373172956122202137),(1175,3481957),(1176,122060489056403),(1177,1148548761293119647),(1178,3481959),(1179,2941239),(1180,33249408106538926386593830),(1181,9371950409822120460434),(1182,3088741),(1183,1148557009375576286),(1184,1148557009375445199),(1185,140754468577483),(1186,130306826412186),(1187,1630363545428901930),(1189,1148554810352320734),(1190,1148557009375551633),(1191,1630371791967707210),(1192,1630365194897940522),(1193,1071985917487964323),(1194,139100973129882),(1195,1769969080590188548),(1196,195720318345252),(1197,3383655),(1198,1540278906820091926),(1199,9408979020804318355601),(1200,1071983720074371111),(1201,1044962122311327910),(1202,4685954936513512489010),(1203,3137879),(1204,108211478892380371997573199),(1205,24093073464),(1206,9408961006405942976657),(1207,3088681),(1208,23891599365),(1209,1148538315932745878),(1210,136901613977737),(1211,3088743),(1212,544996034964373574),(1213,3383679),(1214,3137913),(1215,4686017992406457630776),(1216,136904768684201),(1217,3416405),(1218,25703686200),(1219,1071985919434211494),(1220,963155738054457713162245505030),(1221,1044962122310926447),(1222,986406529182982294),(1223,210015244476475),(1224,1630372891680661546),(1225,1441204111722086448),(1226,210021687222334),(1227,3416445),(1228,544987785875390520),(1229,66528037658692),(1230,1058466323385409690),(1231,186922815889413),(1232,1724940787072729136),(1233,1121489226686472342),(1234,10441199443482421362692),(1235,572023679438274616),(1236,1603350194404778020),(1237,104466222637210),(1238,210015244378174),(1239,139652943569070),(1240,16711876777),(1241,21542936632),(1242,25636626526),(1243,3088705),(1244,3449209),(1245,2810177),(1246,2629943),(1247,13208440772759499882534),(1248,66527030706212),(1249,197370860912702),(1250,3514649),(1251,208915598811195),(1252,3416421),(1253,572023680512278584),(1254,4464535452036943626296),(1255,18858582072),(1256,1720568580225490976),(1257,1153058409979633880),(1258,927846537807249552),(1259,69827109437502),(1260,1071984270166999255),(1261,1153061707843354831),(1262,1153061707843297487),(1263,25636626519),(1264,210015244443710),(1265,1612358493171146790),(1266,140754199969961),(1267,196819494158374),(1268,196819964190790),(1269,1612358493171146822),(1270,1458275),(1271,9408897926320587399322),(1272,3137893),(1273,3449129),(1274,1720444883556876367),(1275,8080529691030267969683),(1276,1261038683667202056),(1277,140754200363161),(1278,1121523864993988761),(1279,13577871053491706396720),(1280,23892639749),(1281,999919527357014163),(1282,7748648061243099940566988172492850),(1283,1148554810352296158),(1284,3137917),(1285,140754200232089),(1286,1071984270165958695),(1287,25636626542),(1288,11806416140821370101792),(1289,210015244443707),(1290,1071983718195552295),(1291,3448953),(1292,69827109306430),(1293,3407993),(1294,13135135742100748836977),(1295,544982289659494420),(1296,2924665),(1297,25637412991),(1298,1085498367583994022),(1299,127008022667414),(1300,1071984270166999247),(1301,122060220801174),(1302,77380144830941916288123055),(1303,1925283),(1304,1139513522008653972),(1305,1144036915261587631),(1306,3121273),(1307,9372026984762097524950),(1308,111060406231135),(1309,25234964625),(1310,14315015698961427202052),(1311,1148557009375559868),(1312,1441185969377484837),(1313,139654017310878),(1314,101167015632933),(1316,122060220710935),(1317,17181941947),(1319,175925618933791),(1320,210015244607591),(1321,4685968424769855832102),(1322,195720653922372),(1323,1396185707231625238),(1324,140754200436905),(1325,117571246064808974679588868),(1326,25233924121),(1327,1720444884228071511),(1328,1612358492768493606),(1329,208915598762044),(1330,140204713124028),(1331,195720251088973),(1332,1139547611097522360),(1333,13020586129),(1334,1724210337328127398455371941068804),(1335,1187965),(1336,2064529),(1337,13209012797536503578694),(1338,16980082797),(1339,1715905546915610656),(1340,111225344864161877822070821),(1341,1396149973305196566),(1342,140204713058540),(1343,196271215042620),(1344,10330361346455935025160),(1345,13208440772759500111942),(1347,1612349146651181097),(1348,210563725279268),(1349,120410080764051),(1350,11806488197316097802265),(1351,1544768760807047190),(1352,544994935116857380),(1353,1657386792662171689),(1354,66527702040612),(1355,1825610005947136739028914172723204),(1356,140754200363177),(1357,16980475965),(1358,4464535452037144838166),(1359,1540282755446358041),(1360,13208364209366475989071),(1361,10920981429183024775176),(1362,96723400130639419113193528),(1363,3615985224646304161817),(1364,128658297348243),(1365,227055728476210),(1366,2810167),(1367,196819964190755),(1368,8707773009638753968239),(1369,3449191),(1370,3137895),(1371,3137847),(1373,136904701567121),(1374,25301082206),(1375,8523817054),(1376,195728975347780),(1377,1720444884228038750),(1378,9335174030111373320337),(1379,140754200223897),(1380,972891882009985093),(1381,111230621285991657998114864),(1382,1612350796187099206),(1383,129204562829414),(1384,628949711434279460214618587312),(1385,563012083210747952),(1386,4685981961960506916923),(1387,1612349146650796070),(1388,9445881516145152860269),(1389,1540314091997552722),(1390,1603350194404737092),(1391,13135135742100748771426),(1392,104466222637226),(1393,1851579),(1394,421967250557172199599835668073178181189636),(1395,4685896380921458081817),(1396,1851539),(1397,4685981958111276613694),(1398,3023169),(1399,1139515721770188958),(1400,77380587593284797527351399),(1401,31133455808773400576704534),(1402,1148557009375518942),(1403,1851555),(1404,1153061708111864030),(1405,837767947586076827),(1406,102266595139729),(1409,71032767638504118662086810),(1410,8523817070),(1411,8670992153819391287450),(1412,1697919189308506192),(1413,188574767890526),(1414,1603350194404778052),(1415,1657386792527724585),(1416,1657454962584191017),(1417,1148557009912447198),(1418,25301082222),(1419,140203706269759),(1420,9335092954866478202992),(1421,9408974521053518610654),(1422,3615985224646304251954),(1423,210015244501051),(1424,15705358435),(1425,9150512897751291920504),(1426,873787397950333011),(1427,1153061708514156719),(1428,122060489089183),(1429,1153060608734486672),(1430,11806407133622383869997),(1431,1851443),(1432,1396148323836379174),(1433,170428262187046),(1434,170428262064166),(1435,1053944575775555645),(1436,828760198978142354),(1437,1148554810352271576),(1438,12617996332616565530703),(1439,12988048106798344429600),(1440,3468379744109114916889),(1441,131957302050973),(1442,1414200106009714714),(1443,107606351922296704683245572),(1444,9777125665127778091014),(1445,4612194985665668546608),(1446,196819964190758),(1447,119852606586963),(1448,1148548761561784510),(1449,122060287959235),(1450,1053911039865626708),(1451,8670825501939333480611),(1452,1720444883825385566),(1453,1153058408234418345),(1454,1148547113099706558),(1455,563016481123041336),(1456,210564866211900),(1457,1724930340168548377),(1458,83568722870295),(1459,131957099831405),(1460,6789163015433339715732),(1461,128650444644436),(1462,1540282755446104089),(1463,8670825501939333480623),(1464,1396146674166276143),(1465,3121495),(1466,8560118005452407636017),(1467,14630756436),(1468,1711436585461702716),(1469,8781695141206178521257),(1470,25636626463),(1471,1396176911138701359),(1472,1067481766225600674),(1473,8670825501939333480621),(1474,1085497818096042128),(1475,1067482319001313434),(1476,71939757236704607144108230),(1477,1062978720179642575),(1478,202868419051582),(1479,572023679236948024),(1480,107605171330657843182632964),(1481,1053937981793312933),(1482,195720318378052),(1483,107603031895715890569510980),(1484,208915598762043),(1485,1603350194002083908),(1486,13135135749246232125508),(1487,13135225823437870047300),(1488,1004404981955256466),(1489,109411956125732189210689610),(1490,7342861222606044955649991049494602),(1491,1144042956669296749),(1492,128657491206250),(1493,972895730032459922),(1494,1085498367583994054),(1495,71939757146614470708412578),(1496,71939757254721204609564834),(1497,72846562340430664325890192),(1498,596759038692807993911825105040),(1499,8781690634857772081315),(1500,92369178271801),(1501,1540282755446259737),(1502,2292112845403273363680678060802052),(1503,11806479191216354689072),(1504,1044957723593662600),(1505,8781713157803979694253),(1506,1396149973305196582),(1507,139652608213087),(1508,119861129764959),(1510,1148549311249539162),(1511,119861129502804),(1512,15435849812),(1513,140754468577477),(1514,210563054059579),(1515,1603340298128564265),(1516,140203772371028),(1517,508963386768711721),(1518,23623090193),(1519,122060488761491),(1520,128104447221862),(1521,3969705527226055608408041352943449498923876356),(1522,1396185707433099286),(1523,1396149973305073702),(1524,3137857),(1525,12212086874558538317828),(1526,1657386792661942313),(1527,1612358492768493609),(1528,2679109),(1529,11806425148020893351977),(1530,17115392637100354808231985657279463428),(1531,1878054926790713394),(1532,1878059874593038386),(1533,13577312604388932247593),(1534,4665206772184756009858194104090628),(1535,2515296122368746694291070814126084),(1536,572023679438274601),(1537,14351949740946371952644),(1538,1769961385753706500),(1539,3137851),(1540,1720444884228071483),(1541,1085496718383702214),(1542,1720444883825049647),(1543,202317723713613),(1544,7600842276523591581840),(1545,1896069325031907378),(1546,1441185969646010399),(1547,1540282755446382614),(1548,1896074272699867186),(1549,9187523502032366895240),(1550,140754200354969),(1551,128657222557782),(1552,140754200355031),(1553,1071986469458731178),(1554,210473382429295761660389146628),(1555,13356519129057466269770),(1556,136355146301539),(1557,1333096278779002897),(1558,1144031961552691283),(1559,14499523693536048365572),(1560,1540300897388240918),(1562,1085498367583994071),(1563,12618072897658857078863),(1564,1540282755445907475),(1565,9150620958301275152491),(1566,614080526323379183558149144696),(1567,510089935508051612032952303656),(1568,118478235595455469220659206),(1569,1785981),(1570,11806479191216354689049),(1571,11806488233050225704985),(1572,1603350193733214249),(1573,777511578627379995671464738839),(1574,1071986469458690091),(1575,193520355352608),(1576,14698496159),(1577,15772041379),(1578,14352044296198253010978),(1579,1765458338164301890),(1580,1540282755446382662),(1581,1396185707231723558),(1582,279798931323641768027426439172),(1583,1540282755446251587),(1584,7600842271575050961040),(1585,139653412798563),(1586,9777116656828877504516),(1587,1612349146650714147),(1588,767592345487607791976542830633),(1589,1441185969377509401),(1590,1441185968840581145),(1591,500914421035208685387664252158670190723076),(1592,486442641329258546),(1593,11806488233050225582105),(1594,15237506057474258165830),(1595,1720444884228071486),(1596,188022327492615),(1597,28186763351),(1598,1720444884227596335),(1599,202317723713553),(1600,18776927656592718544963001768453652484),(1601,1459212463790137410),(1602,572019282264440900),(1603,68623058633117540774133881577303752708),(1604,92364815884328),(1605,3121467),(1606,1657393389933035568),(1607,118478825850722435089956870),(1608,8892389116999288766630),(1609,1139540456217493529),(1610,1396146674166259734),(1611,118478235523397875182731270),(1612,85222352937106),(1613,106663500726363),(1614,1927017100693637863179502787624964),(1615,188180185631299740482142339076),(1616,4685981960860928081961),(1617,71637488735172820901052570),(1618,4464621033075992297528),(1619,563012082740977705),(1620,170980635459634),(1621,17115575191167699038926681480905146372),(1622,97867541938237),(1623,14698537114),(1624,544997684500004920),(1625,111232612894837719274242095),(1626,1032561982267548581914164117508),(1627,1139547611097522392),(1628,623993719630913892841420079276),(1629,136904701566999),(1630,93701049016884614824083494),(1631,8781695141208057569449),(1632,8892402627248079102121),(1633,105015844126875),(1634,581901641568073349944506171554),(1635,122060220342422),(1636,1724175665335251888982071854546948),(1637,1135013769598091349),(1638,136903694680233),(1639,1153061708111863998),(1640,1153060609002528912),(1641,1751954682080706564),(1642,1148547112495464623),(1643,1747420847360221218),(1644,210474893512765293103008497668),(1645,8707921672961711890595),(1646,112162871140496),(1647,13355951676603929215050),(1648,139100973129898),(1651,34897276695312302056303258289805607560531941572612),(1652,972895179605483665),(1653,1044962122311188519),(1654,29621892683356498305630233),(1655,15235383493),(1656,1157565308678053973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2454559,get4 s2454559 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2454559 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106c28d87450875 0x215404c809310b2 0x1ea43a1805919de 0x58443487870c3a) (w 0x14fc43680e510c2 0x21843c3835d144e 0x3b6076884901ca 0x122c51c81611631)) (q (w 0xf0c537887101da 0x39443084d909b6 0xe8a076c05900f2 0x26404983ab0a02) (w 0x394430805919de 0xc744c440e581da 0x19343248a3d0636 0x58617f8a7481db))) (q (q (w 0x118a1aecacb067d 0xc64496453f877e 0x179e53586148bcb 0xfa61f483f70bd1) (w 0x119430a827715f9 0x16c4325468781ca 0x25ec25146998636 0xfdc61b44a38e86)) (q (w 0x324252843c87ef 0xbd42b88b5e8e8b 0x1d6612b8c808ae3 0x3ea3adc2af0549) (w 0x25404982c315b6 0x10f207dc8590836 0x18523c3c64d0286 0x6f40e847ff81ca)))) (q (q (q (w 0x115c67449498a42 0x1d2463d4a39858a 0x28e44248a9f148f 0x215442c84950836) (w 0x293622889809473 0x28e651c8a6f8a56 0x2762542c4551361 0x16442cd88610a46)) (q (w 0x192c4ef885901ca 0x186c3d4897b0632 0x28e651c886d055e 0xb04605867701e9) (w 0x21241b680c11302 0x106c54f843b087a 0x1d2429380950126 0x2ae6343885c8cef))) (q (q (w 0x1d403c848b091e 0x19dc42a4acb80ee 0x6540de8abb10b2 0x2b2c16081d903ae) (w 0x25c04980770f9a 0x19de51c88690a4e 0x192a565c5790c79 0x283a33bc3190cee)) (q (w 0x2c144364adb930a 0x2cbc62d46778cee 0x39428e850f0336 0x180c2bc866c95fb) (w 0x2bfe04c80970c0e 0x7e2580c48f1369 0x1dc02b8753022e 0x5c0fb81188ea7))))) (q (q (q (q (w 0x1d4e03a80550ea6 0x2bfa511ca2308c9 0x21842d288650a52 0x245c30b864515fa) (w 0x1644157861b0f52 0x2bf651c88690cee 0x24c0ec817903ad 0x32e430a4aff812e)) (q (w 0xb040eb8aff037a 0x181c301866b0b1a 0x164457e886d0a4e 0x16451c88690cee) (w 0x25c049807700ae 0x179a0dec0e50132 0xb8430a460781ca 0x118c2aa84691742))) (q (q (w 0x39402a8019077e 0x6943ba40558c0e 0x21843e682e1898e 0x181e2c885b70c96) (w 0x19de4da848b0d0d 0x1e4238805510b9 0xc64303807500ee 0x163c2c681bd109a)) (q (w 0x156438805700b2 0x181c2a683bf0bcd 0x213402a831901ca 0x21c4238885d037a) (w 0x163603a807700f2 0xd12343cb8d1525 0x1a3c58787758982 0x9743e787d30f2a)))) (q (q (q (w 0x153c1df87531446 0x21a434385911562 0xaac18c80e50b1a 0x217402a81bd109a) (w 0x1dc03c887108e2 0x1654343458d80ea 0x218428c866c8ea7 0x16442d286030c0a)) (q (w 0x288e3228099012e 0xbc40ed8ae110a1 0x1df431c853505d6 0x288c32587cb132e) (w 0x2194264875310d2 0x191403a83370b1a 0x6f4426831900ee 0x19b22c6c05510e2))) (q (q (w 0x181c30186050a4a 0x15ac2b0886910ca 0x25c43880550b1a 0x213418c86450132) (w 0x19dc42e4055837a 0x1d403b80791602 0x1c8407d8b468b1b 0x1a9c1078abb08ae)) (q (w 0x58c20884bf18ba 0xd1419f8b0f1092 0x168c5528c6d020a 0x2b14434825d0b42) (w 0xc6440880890fb6 0x1e543a4876b0b22 0x21b43e9868f0f9e 0x16343e689b90c36)))))) (q (q (q (q (q (w 0x1540de884d0556 0x21a43358af081f7 0x3ec43045a18b36 0x26e430d886d0b42) (w 0x2134155858d0f9a 0x1a1a07dc055037a 0xcfc17586430aae 0x3ec02a82ab0632)) (q (w 0x16360de884d04ba 0x194424a8abb10b1 0xc642c6871112f6 0x13243b6458d81f6) (w 0x182407488650aae 0x14643358cb70b6e 0x168604c8097158a 0xc642d0858d10d1))) (q (q (w 0x13e202ac0fb00aa 0xc6426381a51386 0x16862b78a3c8b1b 0x218402a8adb10d9) (w 0x213415580fb0b1a 0xae430d4055837a 0x6f60bc819881f7 0x13245318a4509d5)) (q (w 0xc7432646078ac2 0x19f424d86aa8c13 0x1a1e105825e8cef 0x1db61068213068d) (w 0x2d324e1cab50ca1 0x8e62d8864b0472 0x4fa511c5bf1449 0x2eec42c413f8992)))) (q (q (q (w 0x145c245836d070a 0x4fc43285c90cc6 0x21a431187a90e86 0x39402a88751446) (w 0x132438d874c944b 0x17241b68865087e 0x216428785130836 0x15443a8abb0a3e)) (q (w 0x6ba51cc85501ca 0x1aac61286dd0322 0x106c60b895d092e 0x5bc40880890fb6) (w 0x7042ac85ea8dbb 0x16442e4884d10ca 0xe1428985170a46 0x1e543a186dd10b2))) (q (q (w 0x289431187b10f52 0xc2c42a8a3910da 0x21a42798c950542 0x15443a819b1446) (w 0xd841d546dd81ca 0x272456f84e9144b 0x219421f85590e9a 0x143c28985c906da)) (q (w 0x24c55d851f10b2 0x21d451188690132 0x2162522c0e500aa 0x2ac61b68385087e) (w 0x219450e8ac91961 0x1d0c55885170b92 0x188c3d587a91392 0x18343078a4510da))))) (q (q (q (q (w 0x21a404c80930dba 0xab4072819b1446 0x29e236ec05510ea 0x1ec42ac813f0f2a) (w 0x1724311884d10ca 0x145c43685230b22 0x21641c28abb0a26 0x66c51188690196)) (q (w 0x15443a82ad01ca 0x2eec1e18674948b 0x17241b6837f10ba 0x216428785130282) (w 0x18744368abb0a3e 0x1c0c38286f10f6a 0x1641568a450dba 0x66c03b807500f2))) (q (q (w 0x19d6072805510ea 0x219450e8ac914a9 0x26404985170b92 0x15443a8a2310d2) (w 0x1e342da46dd81ca 0x1e3640880890b6b 0x2916266816f09d5 0x249a53cc6d30325)) (q (w 0xdac1d54ac584ee 0x14344ec837f08b2 0x39404c809300b2 0xb04678862e9593) (w 0x15443a88550a3e 0x197418582a495b7 0x2ce43aa86290e0a 0x32c00b81791562)))) (q (q (q (w 0x106c07180770372 0x143c42a8abb10b2 0x394286837f14d6 0xeac56d82ad0a3e) (w 0x164286837f06d6 0x21d407280990126 0x2b7e28f867500aa 0x6e41d2801b06d5)) (q (w 0x1640658a390a16 0x147c04c809300ee 0x2b6c56f8abb10b2 0x142c13587fe8a17) (w 0x28745128a548a17 0x219430e87ab1392 0x2b242df85c910d2 0x38c04c8093056a))) (q (q (w 0x142c436805510ea 0x141c28286dc944b 0x6040bc8b388a0b 0x1dc16381b9002e) (w 0x2162283c0e50a2e 0x245c33a838509f6 0x213415e861d0f52 0x142c4368a250a46)) (q (w 0x183c0658ab089f7 0x141c1c284fb10b2 0x1ea44e487430a0a 0x213415e861d0f56) (w 0x142c4368a250a46 0xd6c33d42bd81c6 0x1e442c838d0876 0x13ee1b6807700ea))))))) (q (q (q (q (q (q (w 0x1416072837d0bcd 0x141442c841b09f5 0xaf430c87a90e86 0xc3464944fb90aa) (w 0x155c32182ff10a2 0x2ebc1df813a8a0b 0x28bc30a8a6b04ee 0x13a41b083a3143a)) (q (w 0x1d403c84fb0a0a 0x39404c809300ee 0x215415e8861098e 0x1cac219837689f7) (w 0x64c1d186d108b2 0xd8c20782090382 0x17a42f58a4506c2 0x264049895909d2))) (q (q (w 0x21543ca861701c6 0x131c27b836d169a 0x218430c87b1126a 0x120464e4505857a) (w 0x59c217800d1926 0x155c2b7864305d6 0x1d8c04487db0a0a 0x21543da868f0f66)) (q (w 0x24d426384f7169a 0x1e5427d8591181e 0xaf443086190f62 0xb045ad442f8576) (w 0x2a4c42c884d09f7 0x1c5c37f8795125a 0x19741a085910e2a 0x2144577826d061a)))) (q (q (q (w 0x155c03b807505fe 0x18f432082ad05d6 0x59c02a88750cca 0x2792217c42f10da) (w 0x10bc53845058582 0x25b42928b3a885f 0x141e02a8875129a 0x15443a855714f9)) (q (w 0x70c05a89f88a17 0x213427e87af031a 0xeac1d1852906da 0x13a4074836106c6) (w 0x264049850b12b2 0x24d44a6886514ce 0x187c3d989c50f62 0x131c283886d0576))) (q (q (w 0x21d453882bd10c2 0x2154217886900aa 0xd1c118825e816b 0x29dc31c41c38682) (w 0x214417882ad061a 0x39430a816704ee 0x19a4434856b01cb 0x21d4438861910da)) (q (w 0x2d449787b100aa 0x8c43328a3a8463 0x24bc3d8805510ea 0xab42534231816a) (w 0x1dbc347864105d6 0x21a205ac231016a 0x15443a856b15b2 0x2d443880e5057b))))) (q (q (q (q (w 0x69442640b58462 0xeac1b6852909fa 0x13ac1b080e90746 0x24d431e855709d2) (w 0x18643d587b11392 0x219426480990126 0x26602a8875129a 0x15443a851b12bd)) (q (w 0xd7204cc09910c2 0x1ec43da87950d1e 0x21d415c861904ba 0xc3453d40e580aa) (w 0x5042458ab881d3 0x3042298859182e 0x1d403c8b6901fa 0x215415f809300ee))) (q (q (w 0x1e604a80b51092 0xa240e8819b1665 0x1ea448b874300f2 0x214404b80930c46) (w 0xabc05a8849057e 0xbac17f80e5109a 0x21a431e86410aae 0x25ca03cc86d0132)) (q (w 0x1e453840998182 0x3960cc829080f3 0x1f8c118c75705f1 0xc540d0833f020a) (w 0x1b9c31b80890fb6 0x9743da868f0f62 0x1e4538866710d2 0x72a1aec05510ea)))) (q (q (q (w 0x1a9c0d286930042 0x1044527835d0f1a 0x17c42f5852f07d6 0x190c12e85570b16) (w 0x16415f82ff109a 0x2124408808900ae 0x1e543338869016a 0x1ed434787b10dce)) (q (w 0x21d403c8a710c32 0xb24154886d00aa 0x190c5de8b1080b3 0xbac17682ef149e) (w 0x1f6c3fb825d0342 0x1ec43ca88110112 0x22615487b50d1e 0xa7c04482bf1099))) (q (q (w 0x164428826d061a 0x21a405a88490552 0x18643d489170cce 0x15443a807914e2) (w 0x25645f0405990da 0xa24044c6430aae 0x75c0e880f50316 0xa7c150819b0182)) (q (w 0x254049830d04da 0x272405a8849012e 0x18643d489170f56 0x29c443682af00b2) (w 0x272417f808886bb 0x29c443686190f56 0x62c0eb835d10a2 0x24c04b805903a2)))))) (q (q (q (q (q (w 0x10be17f86428113 0x29c4306816109d5 0x155c4ac8ace894f 0x654670864303f6) (w 0x1dc02b82ff04ee 0x29c430c87ab1392 0x9dc145818b10da 0x164538830b05fe)) (q (w 0xa2a283c35d10a2 0x9ac253818b05fe 0x2240cd8507053e 0x1eac4e4835d10a2) (w 0x16430c87a9122e 0x226538886d055e 0x190c2ab84c1161d 0xbac1a287b10f2a))) (q (q (w 0x224426825d067e 0x1ed4347866710d2 0x29c443682af0c32 0x1e602a887500f2) (w 0xa2c1aec17b0331 0x214417f8ce104ee 0x22403c830b061a 0x15e02c8a7100ae)) (q (w 0x1dc162894903b1 0x2d442480970126 0x1154070405980ae 0x24c03a80f501fa) (w 0x15c161827b012a 0x15a03ac0b51092 0x1de05a884908ae 0xbc440e800f0fed)))) (q (q (q (w 0x1994334887110d2 0x2d442480771416 0x214402a887500ae 0xa1402c884d04ee) (w 0x21a202cc27900ea 0x21c42b582bd0cd2 0xa0c02c85570c86 0x15c02a887500ea)) (q (w 0x66c4c540558ffe 0x1660c081b880af 0x1d6107820b038d 0x278203bc49913e9) (w 0x2f1203cc44112ce 0x4c60840898642 0x25602a89d48127 0x4400a80131031))) (q (q (w 0x2d6514809780aa 0x4c00880150f09 0x29c64c40f580aa 0x7661a68c8281fb) (w 0x2eda141c4e119b5 0xe464b428589ba 0xb162e18cc0857b 0x2ec21a6c4cf1505)) (q (w 0x132466f44a78812 0x142e3fc8bfc8a0f 0x32aa2f3c03717e9 0x9440146758072) (w 0x1b763068cb48cf7 0x175e2eb80850bb1 0x176602a812d00cd 0x17923abc52f1739))))) (q (q (q (q (w 0x156465045e5855a 0x1e161368a048edf 0x934049c0550125 0x1f6e0aa87c88f1b) (w 0xdaa3ffc24303ad 0x200e1d383a907b6 0x4c00a80110f41 0x241c21e47a180aa)) (q (w 0x227431a88889023 0x212612785da8c6b 0xdd41b9870515c9 0x213620d8b1d0c22) (w 0x1062428c74b08c5 0x118c1eac3f907aa 0x215626384e887f3 0x216602a801118c1))) (q (q (w 0x2186156830d1889 0x15432f87db0cb5 0x219605381188fb7 0x21a60b382ad01d5) (w 0x2e6a436c56b1155 0x147c28748718992 0x25262d2858c90eb 0x253640e8a09163d)) (q (w 0x194a4afc3ad129d 0x3172329c71b0f96 0x9b4153496d82c6 0x9b454742a78642) (w 0x9b40a5498b8642 0x279630f89d58836 0x11624fcc5c50cb5 0x5d462a4a058092)))) (q (q (q (w 0x48c2ad8a3d001a 0x2f1416782cd07a6 0xbc4136881d05e6 0x245c3d58707132e) (w 0x363da868f0f52 0x1a9c36a8b911965 0x64a091ca3d0d3e 0x271a179c1a50356)) (q (w 0x13240a54a09932e 0xabc17884448297 0x289608782e6943b 0x2192514c1591651) (w 0x17543314865829e 0x258e29189629473 0x19e405981030141 0xd6c1e040a18d3a))) (q (q (w 0x2cac31e40b387fe 0x91c0fc410380aa 0x2b92535c4e11477 0x29de1868a71855e) (w 0x29ae2a68a6b0aa1 0x4c00880150eb9 0x9240fc475d80aa 0x30a53dc5530a9a)) (q (w 0x2a0e02a8011002a 0x278a547c3190ca1 0x31ba4e1c59b1386 0x13f427c83f50b3e) (w 0xbb43808795126a 0x293c19f8105178a 0x1b7434f4ab1898e 0x15b42b7834b1573)))))))) (q (q (q (q (q (q (q (w 0x256427684fd053e 0x1b844e4895b122e 0x22fc0c581c70dc6 0x2ac445782770516) (w 0x20fc40484c7034a 0xcfc175810510de 0x97463688890586 0x20e412681b88dc3)) (q (w 0x198a126c6130a26 0x2ac619582e30492 0x118a55dc0a301b5 0x5461f4ac98806) (w 0xee42334acf80aa 0xc0c18082d700ce 0x114c06d4ad980aa 0x153a56dc449089e))) (q (q (w 0x3256fc0551222 0x115c0254ae1861a 0x15428f83a50742 0x311c007881c95df) (w 0x89c1128292801f 0x2bc602a8cdc8527 0x36157800d0c35 0x2c8a06fc44701bd)) (q (w 0x2bf602a84af0962 0x2bfe02a80151879 0x1e7a58cc2250521 0x1a6a591c4dd09b6) (w 0x404355469b8992 0xe0c04a41018d3e 0x2cae2df8a230a1a 0x5400980410a29)))) (q (q (q (w 0x2cbe02a80930022 0x1704599c3830a29 0x108438c4b398a36 0x1544884b47883e) (w 0x19e02a80669223 0x12a3e4c0550f91 0x1541bc404b80aa 0x161602a858486f3)) (q (w 0x525adc0551709 0x154008401580aa 0x4e02a80128023 0x24925c2c0551765) (w 0x1545da492580aa 0xcce02a8332971b 0x3342005c0550015 0x1540984b9180aa))) (q (q (w 0x15602a89748263 0x25d62dd85bd0021 0x28ea5cdc2a9051d 0x1c1c5a24b9d85be) (w 0x9bc0ce8c5a975f 0x84c5964bb18556 0x192c4d6878a965b 0x2e442fc842e8f17)) (q (w 0x2ed63338b909767 0xc0e181830100cd 0x2ede17381510235 0x4a5dec5d50cb9) (w 0xc3416641f383e6 0x2f862c1800a9797 0xa2a5fac6410c7a 0x9746364bfd832a))))) (q (q (q (q (w 0x16943448a609823 0x30ce5278c5c8d13 0x282a5c1c3011705 0xee40334a0b88ae) (w 0x30de2328463021e 0x30f62ff85f90451 0x30f413385870451 0x20c033811b077a)) (q (w 0x2f42c24229810a 0x99e17f842f051a 0x161e20d87eb0c31 0x7e23f5c5ad1311) (w 0x26262a8854d030e 0x30f613d82790f39 0x9862de82610c05 0x30fe26e84db0079))) (q (q (w 0x75c0ea821f04c9 0x311e4d98c1084cb 0x1e9262ac6730cbd 0x1e9600a80110026) (w 0x21625a5c25d1695 0x73262dc5c10b86 0x1e7212cca4104b2 0x145a630c011002a)) (q (w 0x1cbc34f4c6f8712 0x2cce2e98b3298f7 0x70a5c0c1871701 0x171c3f941c38df2) (w 0x320e64582ce9903 0xe92645c66717e9 0xae45f94c938e96 0x25b64b6834497e7)))) (q (q (q (w 0x325e26c85c913b1 0x119264cc2751555 0x30f41484c9d822a 0x28c613b8a30987b) (w 0x13e2630c01318c1 0x240a650c1a30b52 0x25ac5a6431f863e 0x32ae2648c7092d7)) (q (w 0x3860a780a701c1 0x289265ac24b066d 0x15ec5ad8a2595e2 0xa7a65bc2770a9e) (w 0x100c32d4cb98e32 0x330633984af08c6 0x190a668c4dd0c29 0x190a66dc46705ae))) (q (q (w 0x336e66d83b50606 0x5f432d852b0451 0x118c30a83b50806 0x32bc16f82d7021e) (w 0x336c660827d002e 0x29544634229895e 0x321445d43b59192 0x23aa657c8c11172)) (q (w 0x330647888f9190a 0x137413e8cb50311 0x336e26489c0996b 0x137465a81790a2d) (w 0xa4415f80be82f3 0x9f400b8cb58516 0x5e4296827d0f5a 0x11a420482df05ae)))))) (q (q (q (q (q (w 0x23aa0bcc08308c6 0x19c431e47ad827e 0x18c1c7817899bb 0x8a400d836b0e96) (w 0x19344f884e882f3 0x338e24a88ca99bf 0x102e14185d70815 0x23022ebc47f1179)) (q (w 0x2d9c1858cdf08fe 0x297a66fcb210916 0x23ac2ac84e913e2 0x10bc47888f9119a) (w 0x102c2548b2119be 0xf6c141838f0a3e 0x6c1b0836b0e96 0x23220bcc1790452))) (q (q (w 0x2312114c8f3092a 0x1254466440b892a 0xb041454cdf91f2 0x2ff61608bfc99cb) (w 0x10bc568c26315a1 0x24344288409010a 0x1d2c03283db0a52 0x14940bc801b06d6)) (q (w 0x30ec474417982f2 0x24f649e8b9e9877 0x33a647b88f90c32 0x23d43de89f10ead) (w 0x23d2678c8e911c2 0x119a679c8e910e2 0x18c08c8335095e 0x6c00b836b0e96)))) (q (q (q (w 0x5e60bc80850106 0x33d61ce838f0891 0x33de451841b1141 0x33e645c84cf116d) (w 0x33ee45d841b1191 0x185267ec4cf09f1 0x23aa0c0c5170302 0x2d9c2744cff94aa)) (q (w 0x33fe67f88f09a03 0x340e4e48d019a02 0x622682c18b1381 0x4b408c4d07832a) (w 0x342e19c88aa9a13 0x119a414c0171051 0x20a4233c15902a2 0x193430d88f69053))) (q (q (w 0x1d9c497897b0f62 0x227c07d88f69a1b 0x24bc4bd87b10c9a 0x2c8424584ed0ece) (w 0x33c667888f689db 0xdac3a580631051 0x91c2a748298036 0x166c2054d0f849e)) (q (w 0x3446326864b0452 0x248a689c0fb113d 0x2e7c0d2876712b6 0x23e447288ed11e6) (w 0x2ad45f74d15913e 0x23b466d88f69a2f 0x226c3b788e89a33 0x1f344dc861911de))))) (q (q (q (q (w 0x6240c58d190c9a 0x146c28f84dd0a46 0x1dbe0f8848b04fa 0x24f647c893d1a25) (w 0x1f344dc88fb0c35 0x11a416b893d0c9a 0x122c13e84ed0316 0x13b6185828319e2)) (q (w 0x23ee476899b11e5 0x186c1548d0503a1 0x23ec32687cd1372 0xc2c67884ed0a52) (w 0x7461418b210916 0xb5e32182d708d1 0xcac04a842f03a1 0x7460ac80130486))) (q (q (w 0x2d9c475855911e1 0x1f343b58d0089db 0x266e5908d150c9a 0x14ac292842f0916) (w 0x254195876f03a2 0xe7c23181590026 0xc2c1b0874b0506 0x4a0bcc82902f2)) (q (w 0x31ca0e8c32b065a 0x9f4668476f97d2 0x340631388349053 0xc2603180650611) (w 0x23ba5cfcb9f11f1 0x11fc47c4d058672 0x12e268ac8c11a27 0x2d9c31c4d19889a)))) (q (q (q (w 0x149432b866c9a37 0x90c127839b0c0a 0xc2405280e49a3b 0x136c677807d00ca) (w 0xe3c28b85230c26 0x347e2eb88f481cb 0x347c30c8d030f55 0xd840728d039642)) (q (w 0x34863e1881c81cb 0x13a4638892f19ee 0x349630a826b1a47 0x2ac692835900f9) (w 0x3496590836116ce 0x2334136841b0291 0x22fc47188f1113a 0x14ac69288af11d6))) (q (q (w 0x93c25580e50a3e 0xd6430a40e58496 0x118c07283308293 0x3422072c74b08d2) (w 0x14ac4cd4d09814a 0x34740724d258a3e 0x3963a5817908c6 0x190a68ec6570c79)) (q (w 0x12e42268865025e 0x23b452a88f29a4f 0x2141c78d269a53 0x3942318d1d073a) (w 0x396040874b08d2 0x23d268ec0f90c85 0x186468f4d2788fe 0x19343e689b91a57))))))) (q (q (q (q (q (q (w 0xdaa696c48b19d2 0x208600a80111042 0x1d2c4868d2f88d2 0x3943a58467066a) (w 0x26e430d8cf281cb 0x34345cf864d0f9a 0xb740a4807c866b 0x1d2c0bc8469022e)) (q (w 0x694491414981ca 0x7456780f505bb 0x2bfc292851f0a56 0x24bc4ad87b10c32) (w 0x1e5c2b08b970ece 0x243400a80110f42 0x2e5e3a5846706c2 0xc2c1b08d2d08c5))) (q (q (w 0x14945cfcb970e96 0x3492679c1790292 0x33cc428848b06c2 0x5e41858b97173e) (w 0x3943a582d70292 0x52615f828c81cb 0x22a44568cb11155 0x23ac2d288e285af)) (q (w 0x1dbe3b78b1e972f 0x2e7e1eb835700fd 0x23fa679c085065d 0x2a7c43c4d0d899e) (w 0x2242692ccf71146 0x177404b4c6998d2 0x238c5f7889c9a5b 0x10045454bef91d6)))) (q (q (q (w 0x2e7c23144018022 0x28643ce4b9f9262 0x2f0c535479d8f3e 0x1d2c6974a19849e) (w 0x33bc0328a6a9787 0x2f0c23184a70812 0x129e3a584671432 0x23dc47a8d0511c1)) (q (w 0x5e425380e494d7 0x93c47e807c894f 0x154416f846891fb 0x149428f85de85bf) (w 0x54245807f0f3a 0x23f416f86590812 0x1d2c2338a8b08c6 0x129c07281790616))) (q (q (w 0x5e6578829081cb 0x2c8208cc0ab0231 0x2e52233c4c50a2e 0x443cb85611442) (w 0x1e8457e80150026 0x87c1108290894f 0x23d448c889c843f 0x1ea110c8af11c6)) (q (w 0x151c32ccae9145e 0x23f615d8c468f3b 0x246613c827b1755 0x311e45f841b1199) (w 0x2fa48dc2b31235 0x26f46084cef84f6 0x34be0aa88589a0b 0x153c2a983bd0bbd))))) (q (q (q (q (w 0x5e22efcd0f03de 0x12ac224417984ee 0x12bc2e78b889a63 0x23cc56e88f89713) (w 0xcac257801495bb 0x280e501807e9a67 0x239a69ac35915c5 0x237269bc8df0b4a)) (q (w 0x34de69b859b0b2a 0x7f412885030c29 0x348430c88ac8a07 0x15843ab892f0f62) (w 0x34e623f88b89a43 0x46623480630231 0x171c32e85ff04a1 0x138c0c380130306))) (q (q (w 0xacc18682208307 0x61e45788f5113a 0x88625784b1094d 0x33c2159c3131151) (w 0x22ba253c8ad0626 0x21c445445ff8626 0x23ac2d2890a90e3 0x1c6a678c8af11c6)) (q (w 0xc844384d3b886e 0x16943ab88e290e3 0x25ec32686490566 0x18643d587a91392) (w 0x102456844a7894e 0x21c269ec4b9010a 0x186c2ff87ab1392 0x27c45ca4335866a)))) (q (q (q (w 0x23a447a8561163e 0x24f447b4d3f915a 0x35060558ba0927b 0x54c6844d4388d2) (w 0x2e8428d80aa82a7 0xdac3a5846900c6 0x17845684d4590a2 0x27822f0c0830102)) (q (w 0xa426a3c8c70566 0xc2423481991a12 0x13841b5874b00ca 0x12c429486151a93) (w 0x352e0728d45003e 0x352c309874b1089 0x3946a285b90cba 0x352e0f6807a908b))) (q (q (w 0x11a26a6c0e5003d 0x35220a9c46302a6 0x18c234854d15f6 0x35266a2836b0e96) (w 0x2bfc15c81a512d5 0x25d42dd8acf01ea 0x146c6a485910b7a 0x194568496b9a8a)) (q (w 0xe6c422808106d6 0x1e74628484592d6 0x1e766a2896b108a 0x42c0898d4b00cd) (w 0x1e76294879c908b 0x25ae27081f30a9d 0x25d622680a31755 0x1fca6a4cc070599)))))) (q (q (q (q (q (w 0x21468c47f38b72 0x31444c48ba1014e 0x18c032846308d2 0x2b2c2fa836b0e96) (w 0xe74072879d0fe6 0xb423cecd45071e 0x1fce1898b1f180e 0x17544c4c6730cb9)) (q (w 0xd843a584630442 0x8863ce80e50a5a 0x33a469f8b9b0669 0x2e8457d80170332) (w 0x11a40a98c510916 0x1d2c031806508c6 0x334219ac36106d6 0x88419a4acb84f2))) (q (q (w 0x148c6a184628443 0xcd61b5874b00c6 0x882438c9f110e1 0x2e5469c4221866a) (w 0x18643d589c919fe 0xcd627683611a3e 0x27c62ea81b50a2d 0x154c62881f314f5)) (q (w 0x2e2c1b5874b00ca 0x1e742968a7b89b2 0x44c03d4b8b8442 0x17440f5854e9737) (w 0x4c586801c83d7 0x288400887a101ea 0x2c362e889889443 0x12c45868a2115f9)))) (q (q (q (w 0xe3c07283611712 0x8845c585230736 0x7e2110c8510f3a 0x28dc25c8551010a) (w 0x21945d08017089a 0x18c032846918a2 0x31820fcc36b0e96 0x1e8407a80130fba)) (q (w 0x2b766318adc8fbb 0x2b723eec0110fb9 0x1ea44e4897b0c92 0x2c7c4534b0d8f56) (w 0x301e58f88aa9713 0x2b745c4cb890b36 0x1ea458689c912f6 0x122c1b086190f56))) (q (q (w 0x148c428822114d6 0x154a110c79d1716 0x140a56ec54d0492 0x175457d8269050a) (w 0x208403180650a46 0xf5c234838f06d6 0x21443ce80e5095e 0x8843ce8cdc8a07)) (q (w 0x1d2c08c45038a06 0x29ec08cc50306d6 0x9b418682ca8a07 0x1d0c3d587071a4a) (w 0x2d02410c6190f52 0x22f4443841b061a 0x3dc41088ad1196 0x190c0ed82eb02d2))))) (q (q (q (q (w 0x12ac5e185d10aa2 0x122c0fc80ff095e 0x118c234815310ca 0x3de1b5874b00c6) (w 0x3da051c0a30079 0x140c1ce839f071e 0x3de08c82210f3a 0x46620d826d15cd)) (q (w 0xee41cfc00b0c85 0x314404183d70a07 0x206207bc22101ee 0x1c6a110c097050a) (w 0x4a450f479d84da 0x13a42b78c9e8253 0x11fc45948199382 0x228c1868c689043))) (q (q (w 0x4340f5806694f7 0x12c46a641eb8022 0x231c54f888295cf 0x231454f8880961b) (w 0x11a425783d69683 0x125445143d788ca 0xb61de802c9717 0x19225e1c7691155)) (q (w 0x30b44604b899712 0x318e67188f6985b 0x228266ec313114d 0x22c2671c8af08fe) (w 0x29c01e4ce9861a 0x34fe43284649a33 0x2f0e58f8bc31151 0x23aa6a2c55b0bd5)))) (q (q (q (w 0x50c4814d4b9a72 0x2fbc55a8cf09a9b 0x2cd60d28b34956b 0x2fbe2348c5115f5) (w 0xa4414582c3017d 0x353e23f88e299e3 0x23326a8c47f11e1 0x353c45b48219042)) (q (w 0xa440be880e9aa7 0x2fbc032861502a6 0xdac3a5830900c6 0x1c543704d5581ee) (w 0x2cd418682ab0dfe 0x355439380f69aaf 0x23cc653889e9aab 0x225a6acc8b111ca))) (q (q (w 0x227a6adc8dd17b6 0x22c447288f317b6 0x11a40fc8d409abb 0xe3c3a58d5508c6) (w 0x14941ce836b00c6 0x23e207bc0f70a3e 0x166c2c641f99ab2 0x238c478889d071f)) (q (w 0x1fc03d87dc873b 0x21451947dd80fa 0x350615c89ca9467 0x22dc44789491171) (w 0x22444a488c69aab 0x8e43544d59918a 0x23a407d88969abf 0x1fc03d8a209ac3))))))))) (q (q (q (q (q (q (q (q (w 0x340a510c79f00fa 0x2a2c1b08a210506 0x288607b842f0e96 0x347a665cccb0f45) (w 0x60c5714d039382 0x332c141890d15ce 0x1d2c2178a8b1442 0x118a0c1c0e501ee)) (q (w 0xa0c21785e11a7a 0x2a2c1b58ccb00ca 0x16946a045e1885e 0x2b9e47a889d11c6) (w 0x2b9c53fca7f0ead 0xb8c175893d1a96 0x122c254801303e2 0x60c2f0846318a2))) (q (q (w 0x28842948ccb0506 0x1d2c545827706c2 0x3dc217839b01ca 0x60c4148cca8307) (w 0x3dc3a58a8b085e 0x17864cb8d1a8307 0x9dc171817b19e1 0x23c45fd88ea927b)) (q (w 0x1e4468d889d11c6 0x13a449789c90f86 0x24f41758b2109da 0x14ac28f8ccb0506) (w 0xdac03181830a4a 0x1d2c545842f06c2 0xa2a07bc0f701ca 0xba20c1c29101e6)))) (q (q (q (w 0x1df429a493d83ee 0x2b9e6a888ba9443 0x1f403f807b1a59 0x156c3bd8b7897f7) (w 0x1da42ca89a08ef7 0x2de613f86149343 0x23d2696c11505d1 0x192269ec8e914fe)) (q (w 0x29fc47c4d419a6e 0x9f449e4d6391da 0x2d5e13e8b56927b 0x2c0e30984611605) (w 0x52593c669164d 0xb6628802d15ba 0x2b761fe84090c09 0x90630282410a2d))) (q (q (w 0x2b7600a826315b9 0x2a5a69acd3501ed 0xbc46b14a978902 0xd8425388b111f2) (w 0xe6c12044a78916 0x14743368add0b86 0x2e840308355094e 0xd6401684690032)) (q (w 0x3dc69a835718a2 0x330423f8cae8483 0xb424583610482 0x90607b835706b2) (w 0x23fa1aacd211a95 0x11f451e892104ea 0x23340c8818d0572 0x21bc47a88bf113a))))) (q (q (q (q (w 0x941aa88af107e 0x146c2948b211a06 0x2e8408e834906c2 0xb469a801908d2) (w 0x3dc1ab84ab06b2 0xd5c01683350482 0x3472120c0f706b2 0x34d4120846918a2)) (q (w 0x90607b83570032 0x23aa19ac5611151 0x90423143558992 0x1494120c0f706ae) (w 0x239c67d8caa8737 0x2b7620485dc894f 0x266c55a88711a81 0xd84295851f1a2a))) (q (q (w 0xd5c1ac802d0482 0x34d41cd848b01ee 0x266e549889c90e3 0xa4413584a71a46) (w 0x1e440dd82510b22 0x2c8427684e91392 0x14ac28f819904d2 0x3e400a806103fa)) (q (w 0x12c425581531742 0x34d443883d7095e 0x6c00c80e506c2 0xd5c1ac802d0482) (w 0x3e2072c39b01ee 0x11a4628861505b6 0x39423141fd8c86 0x641ab835903fa)))) (q (q (q (w 0x24dc59a40e581ee 0x227c47688b105ba 0xc3445740f791ca 0x9060d2888e83fb) (w 0xb6e578827719e1 0x11aa1abc31319d1 0x7ea1cdc015022a 0xf5e4d582e7048e)) (q (w 0x1fa253c3bb0029 0x343c5b743bb8776 0x24de0088afe90e3 0x19a1bdc37b00fd) (w 0x1194231810f076e 0x2bfe1be835e956b 0x27e239fc27f0e7d 0xeec4864ba1895e))) (q (q (w 0x100620089308777 0x1192486c31911ed 0xe542254cab821a 0x2acc1a64395889e) (w 0xd361f483f30f26 0x2d2a657c4d109ed 0x1e043e74b4b85e2 0x340e48588aa9983)) (q (w 0x118a68ec90b1141 0x1124afc77d12be 0x265c3034d218e52 0x25ec52846079392) (w 0x2946157861b0f52 0x792691c3ef0649 0x253c29d85ad05e2 0x14c377873d1a46)))))) (q (q (q (q (q (w 0x6341e8812b0d46 0x1a6c3ab8a63041e 0x217c4e489970efa 0x10ba69ac5610ff2) (w 0x33744aa810f0b0a 0x126c6124d638616 0x20bc42f85651acb 0x192c2d689ad0ff2)) (q (w 0x2e541b186769acf 0x26b43fc882f10be 0x16b44e485111ace 0x358c45b8bb10c96) (w 0x1eac3d4897b122e 0x34d44718b210c32 0x2c8422d86190f56 0x4ac48980ec8cef))) (q (q (w 0x1d5c531819107a2 0x217c4e489970d36 0x3002076c7f9105e 0x286c07688e31ac6) (w 0x3b652888950cee 0x1a5c0e687d50041 0x1ebc0c8820d0426 0x126418d8d650d56)) (q (w 0x1eba106c2b90936 0x16c46128677965a 0x126c24c820d0c96 0x1a3c45c8a1b8572) (w 0x1ed4373897b125e 0x218c30c87b10f52 0x225c46e87fd1066 0x12242734a5181da)))) (q (q (q (w 0x139e10c835c8913 0x1a741188c151205 0x3056242869c9803 0x2b061b08ac101c9) (w 0x3124242848319cd 0x1eac3d989c90ec6 0x27d43fe883310c6 0x23ac46e86490b62)) (q (w 0x22a2673c7a912f6 0x2fd42fc8b1f085e 0x35843d4897b19ce 0x178c076889714a2) (w 0x29461dc83e081db 0x339e01c803709f9 0x27242b983d110a9 0x1a3c17b805a9a6b))) (q (q (w 0x7bc033405b8f6a 0xf4e1e984e89ac3 0x19da6b1c8bf06ca 0x1ed434787ab1392) (w 0x6642ec82908cef 0xb8c5ab82e503de 0xc2c2ff827715e2 0x68c2d88b4c9acf)) (q (w 0x305660a89028347 0x25c46b4c4990936 0x24d40d184c719ce 0x27246248d350f62) (w 0x11fc4294d6b8f56 0x286c45f4d6b9ad6 0x25ec3738d6b10de 0x25c43da868f0f52))))) (q (q (q (q (w 0x131c67387ab1392 0x359250dc7b1126a 0x27244b88d658932 0x68c2638ce70f56) (w 0x1f7a6b5c7b1126a 0x286c30c47df89be 0x223c23f889c9437 0x286e6a98a1b1adb)) (q (w 0x1a3c373820d1659 0x24d467389710f6a 0x27243d784c70f62 0xc12106cd6b0f56) (w 0x15e4106808d011e 0xd12106c7b50d1e 0x13dc27e86470382 0x25640b280450696))) (q (q (w 0x1a3c2bb869d10aa 0x1eac4e489710f6a 0x1264481871f0e46 0x24d40d184c719ce) (w 0xe7a0e0c49b0f62 0xc6433b81c1078a 0x15e431b852f0bc6 0xae430d820d10a6)) (q (w 0xb9c08a8ace8383 0x138413e805d10e2 0xc0448f873f0eca 0x8362bc8c3703de) (w 0x35945208b2d09d5 0x1a3c3d589c9098e 0x16c415786190f6a 0x83444683191216)))) (q (q (q (w 0x223c30c87a912f6 0x7043f2881b1096 0x9544c941c18916 0x14bc18c849b0f16) (w 0x25ec347882f10be 0x186415c87a90f6a 0x178c50d81c1112a 0x34d424441c181da)) (q (w 0x27d43268d67041b 0x27244b887a912f6 0x68c2638ce70f56 0x3582180c7b1126a) (w 0x9dc17282e3021e 0x31246b3430595e2 0x1ea44bd864d0602 0x1542180c7ab1392))) (q (q (w 0x105c5688605047e 0x1644032857b0772 0x3ec15c89cb0602 0xc7460a43018cda) (w 0x1fbc69a89f50c9a 0x68c5ee8301117e 0x25ec3b1897119ce 0x1ecc4e48997126a)) (q (w 0x3ec3d587b10f52 0x35b426381c101da 0xee420b83e08347 0x12262bc839f0603) (w 0x12221f3c3e709ed 0x15de2bc848981ca 0x68a302c011159d 0x3ea076c0ed0aee))))))) (q (q (q (q (q (q (w 0x7040768895157a 0x234047834481db 0x70613a86748347 0x25ec3f782391ad1) (w 0x1ea44cb8d35126a 0x73233bc7ab0f62 0x15e41cf471f8042 0x137c1df8afe8e47)) (q (w 0x312448087ee8ecb 0x24060768d1e90e3 0x2496270827d1249 0xba425681f50021) (w 0x45c13f8931133a 0x122624489009327 0x226c470894911d1 0x286e15b8a8c9293))) (q (q (w 0x3b607684891291 0x12262c1800b0c81 0x3b607685f91202 0x240613b8a2500cd) (w 0x252648083b90aa5 0x25aa141c3b90505 0x138402e80130b7a 0x49e09381c280bb)) (q (w 0x15d454a820f0c71 0x2b3e281854c944b 0x3b2568caa916f1 0x5c05f40ed8a52) (w 0x7a60f482e295ff 0xb9a5bcc24705c9 0xc440844c1584fa 0x5c4169c2cd05a6)))) (q (q (q (w 0x3452001c00304e6 0xee45784c4981da 0x35962fc86429ac3 0x19026b3cbb31891) (w 0x35a66248d659aca 0x1c6c13a82731241 0xd026b5c363085a 0xd4c0b38371063e)) (q (w 0x1c6c13a867b0046 0x27040c68c030862 0x28f434f86b71ad6 0x8546508481180a) (w 0x21cc294889f0572 0x260c2638843101a 0x1a3c3d889350f56 0x23dc46086190f6a))) (q (q (w 0x15dc47688b105d6 0x17f41f083ad078a 0x359c2c180e50c7a 0x312400580ed11ca) (w 0x5ec4a440ed9ad2 0xa0a18fc19902fa 0x326449042838af6 0xce445f43719806)) (q (w 0x43c65a43e19176 0x160e5a989188aef 0x219c4788a250419 0x1924326859b0b62) (w 0x27244b88997098e 0x1ea433b897b13ea 0x200441b86190f56 0x283a106c33910ce))))) (q (q (q (q (w 0x1ea44bd88f10b36 0x354c1f0820d0c32 0x1c62106c0ed14d6 0x83468a45fd8a22) (w 0x19de3ec8c36841b 0x350a48cc30b19c1 0x2d0c17f800b1286 0x40c199863d0c82)) (q (w 0x3b610680ed0ce2 0x524106c0bd1221 0x2e1c48049498c86 0x1cdc36b4a25821e) (w 0x2a5239bc193064a 0x45c03f4a6b898e 0x2e1e0f7873e96a7 0x11941ca80a701f1))) (q (q (w 0x285e50b877e81f3 0x167c5a6822f0bd5 0x11aa624c9350f2a 0xf25cec657173a) (w 0x443d14c9981aa 0x350e19681d1002a 0x332a6b3c6670205 0x7bc17d8b87123e)) (q (w 0x3b46b385b903da 0x7b6072830100ce 0x7dc20083bf1995 0x24044f7832d05be) (w 0x18c030810f060a 0x359c2dc827703da 0x11fc0c341ed81da 0xb7e0f680ed1ace)))) (q (q (q (w 0x3ec3d489171669 0xb7c45b88a1111e 0xb1a0f6c52903da 0xd740988291017a) (w 0x2d6c13b82fd1202 0x33da098c57b0afa 0x20840c3843d103a 0x119406080d50916)) (q (w 0x332c13d810d015a 0x1eac3d489970e86 0x12ac32d42df817a 0x155451d865c8603) (w 0xb7c1aec4df077e 0xe8c487838c85bf 0x12c22c835d06d6 0xb7e180861905be))) (q (q (w 0xb7a1aec81d19c5 0x17ec2ab8131145e 0x17e42bd857d16b6 0x3b46b385b903da) (w 0x2c1c39f41318a52 0xefc01641ed822e 0x16e432d402d89be 0xcac492807c85bf)) (q (w 0x338c5cc8d388bf7 0x240429481869203 0x247e30c87ab132e 0x249625581550729) (w 0x359248fc131123d 0x34ba51dca7d17c2 0xe545d0801f0b8e 0x28ec48f4b078602)))))) (q (q (q (q (q (w 0xa6c555491f81da 0x24c456d4b9989fa 0xe5419588590702 0x1a8a5f0c93316a2) (w 0x7c377830b0346 0x14ec0b8823703ca 0xb244af8463075a 0x83c09585610efa)) (q (w 0x265c53189c90d36 0x1d5c01383d1055e 0x8de4e480ed003f 0x23fc36e84810d3d) (w 0x69427e87e306e6 0x23346b1889d055e 0x20fc43788e3117e 0x14a433382371012))) (q (q (w 0x24d437387ab1392 0x3b43da868f0f62 0x2c8430c8be11a96 0x199c2fa891f0262) (w 0xfc429d423781da 0x28f40ed87350a6a 0xbac095820f05c6 0x158434d802707a2)) (q (w 0x30021f8c75714c6 0x25a45eb869d1a9a 0x106c60b82b91942 0x23346b1889d0902) (w 0x202441f88e3117e 0x2f742948d4b07e2 0x24d43a187630d1e 0x1ed44e489970efa)))) (q (q (q (w 0x1eac3d887a90f66 0x12ac32b82770c32 0x116c33382370916 0xb240988b2101da) (w 0x12ac5834237923e 0x4c45da8d4a8beb 0x7a3abc0ed123e 0x21c600401f9392)) (q (w 0x25a42c886610616 0xae46508bd7150e 0x22fc44e8d630836 0x202441f886f11c6) (w 0x24d43d589c91042 0x1a3c3d487430f62 0xb2400f86190f6a 0x1ed434787ab0bea))) (q (q (w 0x2c845da80ed0c32 0x3b411b891f0262 0x162200fc7570a52 0xcac69981d10802) (w 0x12c4257845b07e2 0x25a406886a88fc7 0x305c2408ca117ae 0x22fc44e8d630836)) (q (w 0x2084404883f11c6 0x122c5ee87e317ba 0x1d8c2948757003e 0x265c3be89350e86) (w 0x1ec43d487b31392 0x4c459086190f56 0x8dc5d982770bea 0x2ae200fc0ed123e))))) (q (q (q (q (w 0x2754454413186e6 0x8de45c88c70c32 0x207416685571899 0x14a617889970e0e) (w 0x347a2fac5c70cb9 0x125c38c401f803e 0xb7e33382de8eaf 0x7e0768a3b003d)) (q (w 0xfc233bc3bd0ced 0xfc64e489970efa 0x2f123f1c32b1901 0x22da48fc8a10482) (w 0x24c403d49d588fe 0x2ae659a88e09477 0x1e6a3d6c7ad11e1 0x22bc45f88cd0836))) (q (q (w 0x2c1e00f86728f37 0x341a5d9ccfb0f39 0x8242f54be184f2 0x3136050856f152a) (w 0x216253bc26d14ed 0x93c49283951592 0x341e1b989069903 0x2b9c67188530019)) (q (w 0x354c4e4897108fe 0x197c18586190f56 0x36583801f01da 0x25c6583865b01d9) (w 0x34be1ba837314ed 0x240a640cc810cbd 0x241c60b8497189a 0x233420d837506e6)))) (q (q (q (w 0x9b455781ad1902 0x16446078b4d09ee 0x1e5449a87431636 0x18643d887a90f6a) (w 0x238c45784c7117e 0x23c4404883f10de 0x2c1c00f80ed001a 0x2c1e3cd87a8801b)) (q (w 0x2e8a3ecc3bd0fb1 0x7ac03e4ba3899e 0x2042ed41eb92d6 0xc241e14c4d8106) (w 0x239c5f688968613 0x4c0d88be09903 0x1514085810d0186 0xee41cf89110a82))) (q (q (w 0x119429f890f08c6 0x228c26388fe8187 0x32085c8a71142 0xf4a061c0ed0186) (w 0xf41ca41b187a2 0x4d437643d38eca 0x4d619f8341045a 0xe541e980d910b1)) (q (w 0x8b64d2813c81b3 0x19a1e9c3b908c5 0x30c296412f825e 0x164c28340c3803e) (w 0x24964928b508ddb 0x33ca11bcb21046d 0x2d0c32149a58106 0xe54492886501f2)))))))) (q (q (q (q (q (q (q (w 0x125c21e492588ca 0x248c4b48c25120e 0x33dc2ac83631892 0x213c45088a91146) (w 0x2c8440f88a71156 0x1d0c3d88935004e 0x22da5f0c6190f52 0x164c46446ed8dda)) (q (w 0x23242838cf3918a 0x2f8410185369a67 0x156452a813f0b26 0x2c8445388ab1152) (w 0x18643d5877d1392 0x34cc4f286ec8a6f 0x1df459082371766 0xabc29b86190f56))) (q (q (w 0x118c49283ad046f 0x7c061800d01da 0x14de09f88aa801b 0x18c56d837d0785) (w 0x29e1ca8865014e 0x118c1d68403046e 0x30c0068c4d08ca 0x59c441400d803e)) (q (w 0x231c49688828187 0x237459a8896846f 0x237c59a88988ddb 0x2f8620183c290cb) (w 0x320a609cc131195 0x9b4178881d061a 0x304c38482ce9907 0x2ca432182eb01f2)))) (q (q (q (w 0x238426385410cc6 0xc3413680ff117a 0x3445680ed12e2 0x21140f5893681f3) (w 0x9e40ca829083d7 0x18ec086879f025a 0xccc07c81eb1222 0x14fc00f852d001a)) (q (w 0xee44b88465121e 0x64a07cc0ed08c6 0xf9439b41eb8db2 0x26a42f48ba3079a) (w 0x1dac3ca878103c6 0x1f0c69e877b04b6 0x20741788ad30f82 0x23842c984c711ea))) (q (q (w 0x2b922a0c8e90ab2 0x9b41b982cf0676 0x103c49288cb159a 0x1bcc3c885e90bd6) (w 0x1e0c3be86ff1566 0x3fc1d68ba30efe 0x20ec402846508c6 0x1564470859310d6)) (q (w 0x3e42a08b1711d2 0x116c477852d037e 0x3b400f800d115a 0x14fc5cd846481f3) (w 0x17442e78937145e 0x3b600680f901da 0x1dfc053826d1825 0xeb420188bd1746))))) (q (q (q (q (w 0x2384263846508c6 0x23a42ac80f9189a 0x7c07688ef115a 0x2b24424400d801a) (w 0x3b64a08936814f 0x6b448380a11205 0x13dc27c8aaf06ea 0x31c449a836506c6)) (q (w 0x131c20d86b30c22 0x442c440a184da 0x22e42d288c081f3 0x14b619088a08677) (w 0x1dba2a0cc891121 0x26f459a463b892a 0x1bce292800c8db3 0x223a384c47f07c1))) (q (q (w 0x2cd239bc8bb194e 0x1dbe44c8bb30dfa 0x106c3bdc26d0d99 0xaac4484783898e) (w 0x1f0437f878314f6 0x1cdc3b7856b103a 0x14ac67186f3098e 0x355c44e4783801a)) (q (w 0x1bcc47888af001a 0x342958783108b 0x249668588b08f07 0x2a1a4b8cb4b111d) (w 0x9a23b8ca930ee2 0x152c1988251043e 0x3640dd80a30a8e 0x33d4517861508c6)))) (q (q (q (w 0xdf41c08583072a 0x36600684510892 0x1bcc57383391a29 0x28e05188128377) (w 0x28c27083091a01 0xdf43ed86150c4e 0x11242c184630702 0x14ac0068451072a)) (q (w 0x21143c181bb001a 0x340a051c00d0a56 0x6ee47388991a2e 0x23b210fc7371141) (w 0x2122128cd370b26 0x9a632f865b134a 0xc26478859b11f1 0x25c2198c0ff175d))) (q (q (w 0x28c6a9458396aa 0x1bce3358bf48147 0x1e0e45584c70edd 0x21162ab8a9b17b5) (w 0x166c48584c717a9 0x193a424c89f0a82 0x2c3a4b8c59b092a 0x1e5462487151866)) (q (w 0xbb417787010dfe 0x210c6ae8b350556 0xe3c4d4c25d101a 0x2232422c849108a) (w 0xe3e42288b1071e 0x28c37980d90f06 0x15643a94783801a 0x21162ac8a928ea7)))))) (q (q (q (q (q (w 0x6ee4798d370375 0x8941498cef0515 0xf0c0318d3e8527 0x11241ad83ff15a7) (w 0xe3c1ca845108c6 0x28c37987830376 0x29441cf41bb801a 0xe561e9800a871f)) (q (w 0x1bcc46f852b0375 0x7321e9c00d0146 0xaac24080210cf6 0x33c33c869504ba) (w 0x30c454f84cb099a 0x27cc3a486cd08fa 0x102c688841b0f9a 0x217c41787f9118a))) (q (q (w 0x1d4c46e41cd91ca 0x9b419081cd01b2 0x229c45b88e5112a 0x3405186f30376) (w 0x366006852b07a6 0x2c4c3798103014d 0x28c00686650cbe 0x18ec43d400d81b2)) (q (w 0x22fc460888f1166 0x29e08c88888147 0x21ec48f89bd18e5 0x22fc460830d111e) (w 0x29409680be81b3 0x2dc038825e8233 0x6fc0b384c30686 0xc4c22b80a310f6)))) (q (q (q (w 0x1f4c34787d10ec6 0x23044108495163e 0x14c3a086a30df2 0x18cc051c7ed10a6) (w 0x1254178894d0aea 0x11fc24284831182 0x178c0068ce31042 0x6ee5ea8b1e816f)) (q (w 0x233466f84c70836 0x73645788bf11f2 0x114431940b7816e 0x2dc31dc00d07a7) (w 0x15d405140b79aa6 0x12542428483129a 0x28e45088b305e2 0x9b438d86fd0bc9))) (q (q (w 0x36623f80d88d2b 0xaa416082c319c6 0x73605b8d53039a 0x119422880fd0895) (w 0x2de0e680b70586 0x18ba0e6c4570c65 0x1d0605b866f001a 0xaa416082c301b1)) (q (w 0xe723c1c92501b3 0x354c3c188f90582 0x22e205bc0b70e82 0x2a1c4464741929e) (w 0x247c20d8aab04da 0x1eec37f8ab314f6 0x354c59089010f82 0xc2c2c88a070582))))) (q (q (q (q (w 0x2cec228862f0552 0x19a432f894b001a 0x2cd431a4783816e 0x9b43088705125a) (w 0x238c45f88cd0836 0x281c5908783115e 0x114431782a90616 0x19a432f800d1676)) (q (w 0x1a3c43040b7816e 0xbc42b586390f8a 0x2dc45088bb10f6 0x340e6463588fe) (w 0x87c45b46358c6a 0x2dc31a82c108fe 0x11c1768c64843f 0x1b841a080870c6b))) (q (q (w 0x271438a847d01d6 0x24b406587030dfe 0x23c44378809119a 0xc3413688e302ce) (w 0x222431d86e1855a 0x2dc006863308ae 0x18ee10f88bf115e 0xc3436cc6d91821)) (q (w 0xb04161889d1112 0x22bc47188f10c76 0x17ca05bc0b7043e 0x230210fc26d055a) (w 0x26f410f45f387c2 0x22cc43d8c450c77 0x1e0e186887b055a 0x1bb23e2c9a50cc5)))) (q (q (q (w 0x249637f86cd099e 0xd0a528c42714b5 0x2d944594a5b96ea 0x2c5e362810895cb) (w 0x9a25a5c6f3016d 0x2dc3328b4b0206 0x22046838b4c816f 0x2d561ec858a84d3)) (q (w 0x2d96459821f10f5 0x2dd643e82ad1519 0x7325cdcbb30f95 0x2c8438d41cd8586) (w 0x27f616189fc975f 0x21c1a08c110c69 0x271438a847d01d6 0xab406587030dfe))) (q (q (w 0x20344588ce9043e 0x233c31ac16710e6 0x222c5a588f31182 0x2f5600681cd016e) (w 0x2cfc1b986790d01 0x10ec13982750986 0x1d24366876308fa 0x59c58f87cd0fa2)) (q (w 0x23244428229098e 0x20dc46f88bb19f6 0xd0a59fc8ab1002 0x95c624869f0426) (w 0x1b3413986750cfa 0x59c3a280c5098e 0xa741ba837304d2 0x11f42408bdd0876))))))) (q (q (w 0x2acc2cd84951862 0x1f3c3a4841b18f2 0x1a3c3e887630f9a 0x3162cd890b0fa6) (w 0xbb41778a6d0d99 0x9b45578c0f098e 0x1fc442b882716ea 0x1e543478b65018a)) (w 0x1f3c3e986ff1566 0x166c48583570f9a 0x18b 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,777511577262185825676904652828),(4,15089733908562725355524),(5,16980213949),(6,1049465171914481850),(7,4686036004053235204121),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,1117025214377279707),(16,17716936713),(17,1243008891927830546),(20,210015244001311),(21,1148547112294277310),(22,129758144454851),(23,1540278907021344790),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(34,1459212463857246274),(35,17717067785),(37,11275534473),(41,15089778950057228369924),(42,16711622793),(43,1044962122310475815),(44,98417969004711),(45,1697925783156621341),(46,8892393622247377756318),(47,210015244656719),(51,13691617436),(57,14942214005766452543494),(58,10920747242002669969446),(59,210015244574799),(60,4685896380920652873750),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,175926021652509),(68,1396185707433099302),(73,113261375971486),(74,113262516822174),(75,8781690634858308944030),(76,1148538315932745751),(80,149742188112459636722977319286136169873412),(81,42208100649950930871520382309473583188),(83,623967723667008507216703168571),(84,98416895131799),(85,128658296758419),(89,119860459299015),(90,8781695141208057561246),(91,9408961000357823733946),(95,85772108734610),(97,128653061865505),(98,42207654350274476322030441483807285307),(105,10256777031044749778962),(108,628949711470925221238024233019),(109,86871620378770),(110,117657945956498),(111,122608902406295),(112,14362566807),(114,129758010237125),(116,170428262187030),(118,631425893744305115621456330872),(122,1035941175671111782),(123,76775423657685628815917169),(124,7600932352364429688957),(125,25233924137),(126,10403119255),(128,65798368007487139863547262943834980356),(129,17181941995),(130,1441185969377509405),(131,3858156880637391879129872562009310750438457350),(133,69521130672040780270862386),(140,10403119253),(143,1720444884227842110),(145,2256099855298882340245098690817085990111178602591660589060),(146,210015244214303),(147,1000352269940497351730329354269),(148,544982289659494429),(151,112162871017627),(152,4649845584685884998822760966442413308141158404),(154,3568263526443546791099684667418792828747341842),(157,981897980142665813),(158,1270064574820999191),(159,66528037658660),(160,188022595969046),(164,846774597823176852),(165,207265123156018),(169,120410080755861),(175,1148557009375445182),(176,16980074605),(180,10805821596),(181,10805805208),(187,3947868974940936232982),(188,112162736734356),(192,1071983720075411619),(193,977384485179130009),(195,9298276032313522716796),(201,1315075283132653602),(204,94569275629730),(209,175926021652497),(215,10847144907794660253730),(216,23891558477),(220,95668787273890),(221,572011035054719035),(222,94569275646117),(224,17115575191171628675101793922918252548),(225,1000352269940497351730329354272),(228,1720444882751512638),(230,16712007833),(232,1148531167496462499),(236,178126521458757),(244,7010609527555859275949),(245,1841996439535001634),(246,71032767724088454567911571),(249,1058459173606678686),(252,76776087785532469097595006),(254,138550948364351),(259,114859537981652103437107245),(262,1139541013624463509),(266,1914088669464338473),(267,8781713157805590323373),(269,855786745484386458),(271,170430141259801),(272,589329282504779927391449628818),(276,1144046261109653599),(278,222852178285380721557119303684),(280,307032101584110996091390001156),(283,767593554413274295213503217714),(284,1720571878760570927),(288,92365889634343),(294,70126220825230486562734242),(296,76775645036653097404719207),(300,96724986320915936273833992),(303,11216124826914795126824),(304,72846488553457668425375913),(305,97318457409704),(306,72544109294885952004866184),(307,9335137971623916093593),(320,1153061707037786271),(321,8892389109850718036131),(322,1071983718196175011),(329,8744603468834953986200),(339,1396185707432951830),(345,1053944575909773375),(350,14462675234789779685392),(354,1085494518957334697),(361,6369374840931826283952350211309586),(363,74962256307206961366515768),(364,1540282755446358047),(365,9187397385846684614802),(366,1612350796187099177),(367,1148557009375551710),(368,231454580465705),(377,1315107718994124837),(384,1153061708313092311),(385,139101912670395),(386,1058466322647072955),(387,66524614721561),(388,9372081028500267327591),(399,71335294313368899072360613),(402,12175256455500821782597),(403,14094708658021329158191),(404,11437553313642279329817),(408,1878086265287966779),(409,140754468716763),(410,1053944575775580218),(412,69827377897575),(413,1144042955662483540),(414,210015244632151),(422,38387564223372725196677199),(423,66527030820914),(425,126034132625999394608021571),(426,138554169589859),(427,139650459492411),(430,1711506409349161068),(435,1468229558850871362),(437,13691822274),(440,8377598313280522735265044985069572),(443,1468220762757849154),(444,1148549312122773662),(445,8338914723447719608466),(454,1035945575865442498),(455,9335115480016407363780),(458,1139539913240961213),(460,70427898954367077646016662),(461,67103463590368790980288686),(462,9298240003515295457404),(463,16980476108),(474,13135162773048992120900),(477,1148538315395580050),(485,7343049350197241128486661276581930),(489,136904768676024),(490,16107839691),(491,70729097265498519908925594),(496,1135039056016367700),(499,13208364209366475874383),(500,1657386792527847503),(504,69290674704971318537423838284964642832),(507,1540292101295194191),(508,131956295295185),(509,9335137999664885547210),(512,986391134409572499),(517,1035945570563047519),(521,1085495069048692899),(524,131955422773452),(535,16980476091),(546,563016481055932472),(559,4464621033075992100905),(563,1071985367463542883),(580,140754468872429),(584,26642546697),(591,1720444884026613839),(593,1860056470931521615),(595,986399931912011934),(618,1860045475479576626),(627,11476992165),(630,138554573144173),(632,23891640325),(637,140754200223913),(641,1139540463869190347),(642,17181909161),(643,1630365194897940554),(645,569483248557709473859642834972),(648,229254751756307),(660,1032513932521261816584677580850),(662,102263104897087),(667,8855274891438910292004),(670,1441182670104338464),(671,129207516225731),(672,117659019141160),(696,563016481458552877),(699,542274563620402465197811523730),(705,70728359116476656340598843),(706,139104396091548),(707,544983389372465174),(708,106663500726397),(710,69826371182633),(720,117269973957713831009583108),(729,279798931434322232469683748868),(730,2555858464789129534723152861593606),(747,16644022392),(748,112161730027669),(751,42207857228854686786719678552132247725),(752,1878133001713328188),(754,1396185709312098329),(755,2089281327771039405301756061679620),(761,1144052859924176980),(762,1153061708514181295),(765,77077802709064273244840082),(766,69288098611139856248755288850772918276),(767,1135009369202589759),(770,927837192025522216),(771,1878102211629654123),(772,210015244501023),(776,237501088940082),(784,3080313),(789,1540282755446382617),(794,76773652301840053841862681),(797,176477455212569),(807,38387564232380473602957353),(809,38387453497865138430525490),(810,9187518994583777738888),(812,129207784456351),(826,2089303612203088261587729672962052),(827,71939757254720655659229371),(828,14499438098204019703812),(829,188186834760201105790816354310),(830,14647012050793696116740),(831,14794586003383372529668),(832,1765472632016846924),(833,14794631044877875544068),(834,15089787958356128956422),(835,11216124833512066236456),(836,572015983461122086),(837,56630687997957),(838,1540278906820018201),(839,3547457),(840,27717001310),(842,4685914395319967637529),(843,3252489),(844,210015244574767),(845,195721459228708),(846,14499483139698522718212),(847,14610163604140780027908),(848,14794640053176776130566),(849,14942204997467551956996),(850,126034132481866612198375459),(851,14351918195407746891782),(852,1582216129875072045039775274549252),(853,14610172612439680614406),(854,126034501461787381667807268),(855,129660910084843282132140099),(856,188421),(857,233103042428978),(858,3219733),(859,3252501),(861,3252503),(864,3449113),(865,1042417452724886891449029165078),(866,3186971),(867,3219739),(870,231453774987314),(871,235302065684530),(873,3219749),(874,3252517),(876,4169428065508798046233),(878,126045163792461872479911940),(880,5111783786803820709201759646998553),(882,1071985919501590743),(883,3481897),(884,3547433),(885,3186987),(886,11438035294467839049787),(888,3514711),(889,16980582641),(893,71939646596718677342011417),(895,3449143),(898,3547447),(899,3416379),(900,1135039056016547943),(901,3416411),(903,106663500726277),(908,255039224581416696507137130500),(909,229254751731762),(910,3219787),(911,89470250784581447735083032),(913,139104396075212),(914,3252549),(915,140204713124076),(917,3187015),(919,3252551),(920,3318087),(921,1067482319538602203),(922,3187019),(923,8855193828844372656187),(925,106663500726289),(927,986391685037899923),(928,13356496620405379465290),(929,3383639),(931,3449173),(932,3449175),(933,1663173),(935,4685936913318104653894),(937,572019282264178729),(939,2089323424080600841871498047258628),(940,2292105426830165765949484571869188),(941,1396182409099395094),(942,927843789497942074),(943,210562785607712),(945,3514721),(946,1058466323385319619),(948,1720444884228071518),(949,3449189),(950,1441211807900737568),(951,72543445140007615132876859),(952,4169459615997910335529),(954,1441196415140692016),(955,33249260510085932840009798),(957,231453774987323),(958,3416427),(960,3481963),(961,963853891530293307),(962,945879890288464348213743673400),(963,115465033918152339079446559),(964,927837191354384408),(965,63473212942080005790860637184259653638),(966,131405465313438),(970,3481969),(971,1053948976305422442),(973,15238145629650414436450),(974,229254751731771),(975,1116999371088609400),(976,1135020367473262716),(977,106663500726356),(978,963883581633183830),(979,8892375605649576845480),(982,9298240005711365873700),(983,1603340847884378153),(987,6937317024745032777343609151553577),(988,1540300897656692758),(990,1720444883825385534),(991,1085496718316552407),(994,1148548761763045562),(995,1148547113099509926),(996,131404995747998),(1002,1441184869328953369),(1003,1896085267950510102),(1004,8781708649257691111597),(1005,1153061707239186583),(1006,76776087785532469634416786),(1007,1058466322244468931),(1009,1148557009375158447),(1011,188022595969094),(1013,117572721930475793989894150),(1015,25502392365),(1017,4685896366076507537434),(1019,1441214007192543273),(1021,10330568525233403404308),(1023,70124745022643199228035208),(1025,1044953874094899336),(1027,2194800032385321308686015562851482927395126465505192361988),(1029,136904701313177),(1031,9187325323305381281940),(1032,56826586140753354236536873405254860804),(1033,828760199246659732),(1034,1032550203062307902871061282857),(1036,484582197361007563256861313539201787101188),(1038,208915598770235),(1040,16913186902),(1042,68727597793340),(1044,15503679651),(1046,11275534393),(1048,846777896559509652),(1050,12617973923),(1052,1071984270166769859),(1054,66527634800690),(1056,15772180658),(1058,1657386792662163497),(1060,76774685508659366999842856),(1062,140212620121136942168407401222328949981188),(1064,14899962053),(1066,195720318345284),(1068,113261375897751),(1070,981897980142665818),(1072,175930249535513),(1074,11438062316065603321915),(1076,153933305790472),(1078,1080966173539803194),(1080,68726389317673),(1082,1121527164602957990),(1149,9372026982006338297924),(1150,544997681479884825),(1151,4464553466435654320178),(1152,1711506412570886269),(1153,14462598659850004201478),(1154,1582191371073917402547305542893572),(1155,255041945107354289329886330884),(1156,136904701624535),(1157,210015244632123),(1158,139654620708927),(1159,140203504918735),(1160,139104127639708),(1161,3137657),(1162,195728975896674),(1163,3383607),(1164,139100771663935),(1165,544992183921819689),(1166,1541626551262151142884897198227460),(1167,93698613965590548877656120),(1168,14351864145614343290884),(1169,1612350796187099174),(1170,1042416243724996582545927135282),(1171,15772475570),(1172,130307899932843),(1173,11437445230550160130089),(1174,11437373172956122202137),(1175,3481957),(1176,122060489056403),(1177,1148548761293119647),(1178,3481959),(1179,1117005968963780728),(1180,33249408106538926386593830),(1181,9371950409822120460434),(1182,1058450378587398298),(1183,1148557009375576286),(1184,1148557009375445199),(1185,140754468577483),(1186,130306826412186),(1187,1630363545428901930),(1188,9335110950575504957593),(1189,1148554810352320734),(1190,572025879401316411),(1191,1630371791967707210),(1192,1630365194897940522),(1193,1071985917487964323),(1194,139100973129882),(1195,1769969080590188548),(1196,195720318345252),(1197,3383655),(1198,1540278906820091926),(1199,15385584476995955048555),(1200,1071983720074371111),(1201,1040455773166313638),(1202,4685954936513512489010),(1203,3137879),(1204,108211478892380371997573199),(1205,8781713157804248031390),(1206,435580206647270394557213524506863172894724),(1207,3088681),(1208,38387564223370525099384873),(1209,1148538315932745878),(1210,7969961822627082551445),(1211,3088743),(1212,544996034964373574),(1213,3383679),(1214,3137913),(1215,4686017992406457630776),(1216,136904768684201),(1217,3416405),(1218,25703686200),(1219,1071985919434211494),(1220,9408974521053518610622),(1221,1544804495136325654),(1222,986406529182982294),(1223,210015244476475),(1224,1630372891680661546),(1225,8670956121172135600275),(1226,210021687222334),(1227,3416445),(1228,544987785875390520),(1229,111230473320231948390350956),(1230,1058466323385409690),(1231,186922815889413),(1232,4685981960860928294960),(1233,1121489226686472342),(1234,13893099706),(1235,572023679438274616),(1236,345766766296961799669007586619753761300521),(1237,104466222637210),(1238,210015244378174),(1239,139652943569070),(1240,16711876777),(1241,21542936632),(1242,25636626526),(1243,3088705),(1244,3449209),(1245,2810177),(1246,2629943),(1247,13208440772759499882534),(1248,66527030706212),(1249,4685981958111276548134),(1250,3514649),(1251,208915598811195),(1252,3416421),(1253,572023680512278584),(1254,4464535452036943626296),(1255,18858582072),(1256,1720568580225490976),(1257,1153058409979633880),(1258,15436062822),(1259,69827109437502),(1260,1071984270166999255),(1261,1153061707843354831),(1262,1153061707843297487),(1263,25636626519),(1264,210015244443710),(1265,1612358493171146790),(1266,4464553466435654344760),(1267,196819494158374),(1268,196819964190790),(1269,1612358493171146822),(1270,1458275),(1271,9408897926320587399322),(1272,9408879933363896836265),(1273,3449129),(1274,1720444883556876367),(1275,8080529691030267969683),(1276,1153061708514443471),(1277,140754200363161),(1278,136904768675993),(1279,13577871053491706396720),(1280,23892639749),(1281,67103463594872390540550306),(1282,1117012018962178185),(1283,1148554810352296158),(1284,229256563925051),(1285,17181909145),(1286,1071984270165958695),(1287,25636626542),(1288,11806416140821370101792),(1289,210015244443707),(1290,1071983718195552295),(1291,2973817),(1292,8707921659766834151599),(1293,11806488197316097679385),(1294,68727597785147),(1295,544982289659494420),(1296,15385080012813586153514),(1297,1148550411634622630),(1298,71637525768281903221538973),(1299,127008022667414),(1300,14698406047),(1301,122060220801174),(1302,77380144830941916288123055),(1303,1925283),(1304,139100771614868),(1305,139652943757487),(1306,3121273),(1307,9372026984762097524950),(1308,1148544913472209071),(1309,8191340763710613635231),(1310,14315015698961427202052),(1311,1148557009375559868),(1312,1441185969377484837),(1313,139654017310878),(1314,195720317820963),(1315,23019380823),(1316,122060220710935),(1317,17181941947),(1318,136904768676009),(1319,175925618933791),(1320,14351958748145626693636),(1321,4685968424769855832102),(1322,195720653922372),(1323,1396185707231625238),(1324,140754200436905),(1325,6490945532963586392545639310786592),(1326,25233924121),(1327,1720444884228071511),(1328,1612358492768493606),(1329,208915598762044),(1330,140204713124028),(1331,195720251088973),(1332,1139547611097522360),(1333,66527702081572),(1335,16711868585),(1336,421970241644703555866608625085242981531652),(1337,13209012797536503578694),(1338,16980082797),(1339,51510039263269477034498121527801724932),(1340,1769938845497073698),(1341,93700237486280253547135032),(1342,140204713058540),(1343,1035896640953155644),(1344,10330361346455935025160),(1345,76473302905775407435628702),(1346,136903627448473),(1347,1612349146651181097),(1348,210563725279268),(1349,120410080764051),(1350,11806488197316097802265),(1351,210015244632158),(1352,544994935116857380),(1353,1657386792662171689),(1354,66527702040612),(1355,1825627337712186578192717114900484),(1356,140754200363177),(1357,16980475965),(1358,4464535452037144838166),(1359,1540282755446358041),(1360,13208364209366475989071),(1361,10920981429183024775176),(1362,96723400130639419113193528),(1363,3615985224646304161817),(1364,128658297348243),(1365,227055728476210),(1366,2810167),(1367,196819964190755),(1368,9408839380075791401135),(1369,3449191),(1370,999919526887252140),(1371,3137847),(1372,11438098344859400626217),(1373,86871620378773),(1374,25301082206),(1375,8523817054),(1376,1603409575146987618),(1377,1720444884228038750),(1378,15772475579),(1379,140754200223897),(1380,131406539481295),(1381,1892515),(1382,1612350796187099206),(1383,9335124487766491807963),(1384,128658297020563),(1385,579423041849148337993459122327),(1386,4685981961960506916923),(1387,1612349146650796070),(1388,76473229060259465408258235),(1389,999917328065085586),(1390,9372026984762365960366),(1391,9335124487216131555484),(1392,113945870693636424348073988),(1393,1851579),(1394,117657945407511),(1395,16913399920),(1396,1851539),(1397,4685981958111276613694),(1398,3023169),(1399,9187518994583777738920),(1400,13691756731),(1401,31133455808773400576704534),(1402,1148557009375518942),(1403,1851555),(1404,1153061708111864030),(1405,837767947586076827),(1406,9408956492909703970936),(1407,89620667891861),(1408,25636626523),(1409,71032767728592055201939643),(1410,8523817070),(1411,13909980056343326720098),(1412,1697919189308506192),(1413,188574767890526),(1414,103371791617131180762841170),(1415,1657386792527724585),(1416,1657454962584191017),(1417,1148557009912447198),(1418,25301082222),(1419,14351972229807048187922),(1420,1067456477726613652),(1421,9408974521053518610654),(1422,3615985224646304251954),(1423,210015244501051),(1424,15705358435),(1425,1117019716415799416),(1426,873787397950333011),(1427,1148554810351902895),(1428,122060489089183),(1429,77077913376038260202528926),(1430,1441211808303480877),(1431,8781695141206715383966),(1432,1396148323836379174),(1433,1148545463832141990),(1434,170431215001641),(1435,1053944575775555645),(1436,132506654990502),(1437,1148554810352271576),(1438,12617996332616565530703),(1439,628946083992616203890671476848),(1440,103371644043178590817992786),(1441,131957302050973),(1442,1414200106009714714),(1443,255041340828965965948392701956),(1444,9777125665127778091014),(1445,9187564042676290150586),(1446,196819964190758),(1447,119852606586963),(1448,1148548761561784510),(1449,8080606256072827879579),(1450,1080994218401947820),(1451,1058450378654703779),(1452,1720444883825385566),(1453,132507057873052),(1454,1148547113099706558),(1455,563016481123041336),(1456,210564866211900),(1457,1724930340168548377),(1458,1396233542430261307),(1459,131957099831405),(1460,6789163015433339715732),(1461,128650444644436),(1462,1540282755446104089),(1463,8670825501939333480623),(1464,1396146674166276143),(1465,3121495),(1467,14630756436),(1468,6936818042713390014618),(1469,8781695141206178521257),(1470,25636626463),(1471,1396176911138701359),(1472,1067481769782395051),(1473,9335110951675620638893),(1474,8892402629447102578844),(1475,8670956106328527184019),(1476,14094393462680986837086),(1477,963872583362273338),(1478,72846562340430663319314588),(1479,572023679236948024),(1480,140754468872379),(1481,1053937981793312933),(1482,195720318378052),(1483,9298212981914779746415),(1484,124834799207891881519792151),(1485,14131286942027346624571),(1486,636378257294269630332454396066),(1487,8634076146023091626146),(1488,1153061708514418895),(1489,13355951675504417628234),(1490,7342861222606044955649991049494602),(1491,1144042956669296749),(1492,128657491206250),(1493,972895730032459922),(1494,1085498367583994054),(1495,1878129702909657138),(1496,170432825466915),(1497,15385665539039596134459),(1498,140204713058491),(1499,539799590273130441112164728978),(1500,92369178271801),(1501,1540282755446259737),(1502,1153061707843092655),(1503,11806479191216354689072),(1504,1044957723593662600),(1505,14094393464880010092638),(1506,1396149973305196582),(1507,139652608213087),(1508,119861129764959),(1509,1414163272303001642),(1510,1148549311249539162),(1511,119861129502804),(1512,15435849812),(1513,140754468577477),(1514,75264118773204100681515134),(1515,1603340298128564265),(1516,140203772371028),(1518,23623090193),(1519,122060488761491),(1520,1076488967493869762),(1521,3969705527226055608408041352943449498923876356),(1522,1396185707433099286),(1523,1396149973305073702),(1524,3137857),(1525,12212086874558538317828),(1526,1657386792661942313),(1527,986399381552259228),(1528,2679109),(1529,11806461204855593074729),(1531,1878054926790713394),(1532,1878059874593038386),(1533,628946084140266739667064602770),(1534,1121499673255026851),(1535,2515296122368746694291070814126084),(1536,29231415499001094665654242567843471907301810552836),(1537,14351949740946371952644),(1538,1769961385753706500),(1539,14094393438487771480158),(1540,1720444884228071483),(1541,1085496718383702214),(1542,1720444883825049647),(1543,202317723713613),(1544,1441214007326613529),(1546,846779545692692634),(1547,1540282755446382614),(1548,1896074272699867186),(1549,9187523502032366895240),(1550,140754200354969),(1551,128657222557782),(1552,140754200355031),(1553,1071986469458731178),(1554,210473382429295761660389146628),(1555,13356519129057466269770),(1556,136355146301539),(1557,1333096278779002897),(1558,139652339056723),(1559,14499523693536048365572),(1560,1540300897388240918),(1562,1085498367583994071),(1563,1058467972921122988),(1564,1540282755445907475),(1565,9150639029325103300719),(1566,9371819791137262174334),(1567,127008827957394),(1568,118478235595455469220659206),(1569,1785981),(1570,11806479191216354689049),(1571,138552827412563),(1573,777511578627379995671464738839),(1574,1080995317913796767),(1575,193520355352608),(1576,14698496159),(1577,15772041379),(1578,9408974521053518479550),(1579,1765458338164301890),(1580,1540282755446382662),(1581,1085498917339250839),(1582,279798931323641768027426439172),(1583,1540282755446251587),(1584,1144027566728003710),(1585,1144050659156230239),(1587,1612349146650714147),(1588,767592345487607837058130231352),(1589,1441185969377509401),(1590,1441185968840581145),(1591,8781690634858913095846),(1592,486442641329258546),(1594,15237506057474258165830),(1595,1720444884228071486),(1596,188022327492615),(1597,12064512921968861904900),(1598,1720444884227596335),(1599,202317723713553),(1600,111230030895635943822016592),(1601,68726724976666),(1602,572019282264440900),(1603,68623058633117540774133881577303752708),(1605,17114833137),(1606,1657393389933035568),(1607,118478825850722435089956870),(1608,8892389116999288766630),(1609,1044949476383965320),(1610,1396146674166259734),(1611,1148547113166889175),(1612,968380583385440407),(1613,106663500726363),(1614,122060489056415),(1615,188180185631299740482142339076),(1616,13208350698567593484329),(1617,71637488735172820901052570),(1618,4464621033075992297528),(1620,170980635459634),(1621,122060488810643),(1622,97867541938237),(1623,1612349146650951747),(1624,544997684500004920),(1625,111232612894837719274242095),(1626,6936777505368203034770),(1627,72846562340430665466994858),(1628,421967250374600801396880577554948905107460),(1629,136904701566999),(1630,93701049016884614824083494),(1631,8781695141208057569449),(1632,3137899),(1633,105015844126875),(1634,581901641568073349944506171554),(1635,122060220342422),(1636,1724175665335251888982071854546948),(1637,138551485546642),(1638,136903694680233),(1639,1153061708111863998),(1640,15503605923),(1641,1751954682080706564),(1642,1148547112495464623),(1643,1747420847360221218),(1644,210474893512765293103008497668),(1645,66527634685988),(1646,1035930177400258623),(1647,1144052858179518559),(1648,139100973129898),(1649,16912957498),(1650,1121499673255026852),(1651,196819494387719),(1652,139650460008511),(1653,1044962122311188519),(1654,29621892683356498305630233),(1656,9187325323304844361874),(1657,8855473100950074122326),(1659,117660227100730),(1660,128658296299604),(1661,131955757547603),(1662,1612349146919657510),(1663,13135216819544397938756),(1666,1400681610680279065),(1668,102265185853589),(1670,36573954110492902458589234),(1671,1062978719843868847),(1672,115461787800176899405111358),(1673,139654889193557),(1674,17047715966),(1676,106663500800151),(1677,1711499815500619836),(1678,1720477320760639572),(1679,16913465464),(1680,1837514832556367938),(1681,12175278980096028401733),(1682,12618536819002373292090),(1683,138555109081173),(1684,13135225826743652696132),(1685,25234997496),(1686,8080529691030267969695),(1687,6287846589754574801783710407507972),(1688,1148538315999994054),(1689,109416642148224890116423754),(1690,229256563843149),(1691,1080992568865448047),(1692,15704498282),(1693,15385025962469889556503),(1696,14094393464882962882654),(1697,9408767324131020882004),(1698,13577366650333441122352),(1699,14094366432287129591914),(1700,14130485216627722174506),(1701,16913350762),(1703,138553900974165),(1704,138554572144725),(1705,16913317990),(1706,1053968767917219924),(1708,8634112172069384872022),(1709,70730646706396580033298491),(1710,76775645018614513330536508),(1711,4259929638372363518329334689455885696635027460),(1712,1058466322579955899),(1715,140204713058539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2454559 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3420d87491681 0x344445b88c50816 0x2a3a134c357018a 0x21e42cd849516c6) (w 0x9a445388a319ee 0x2dc5a58617167e 0x2de00681cd17aa 0x1541ea874b0755)) (q (w 0x2dc228863308c6 0x2d6205bc00d1696 0x6b467e41cd892a 0x124c1d9429d8b52) (w 0xeae37886af0876 0x6a62cf81a909f1 0x102e046808f068d 0x84429e84bf0be1))) (q (q (w 0x12fc1a245a98412 0x240c0d48920897f 0xc920d4c69d147a 0xf1c6914325878e) (w 0xd5e1648356878f 0x2ff2357c4e11719 0x13cc128474584f2 0x17ee2e885fa84a3)) (q (w 0x118a536c51b1655 0x4c5414a8f8956 0x93600d824c9507 0x328a595c4cf1941) (w 0x9dc1334b3f84ee 0x60626e818084cf 0x33621ebc27707ad 0xdd43a74b4b804a)))) (q (q (q (w 0x289651280668e9f 0x30025bac5ab17c5 0x13c40914b8d8346 0x3440678cb88247) (w 0xf640594bd58542 0x25c12385551a1e 0x196c25a80950a2e 0xc0426c8ccf13ba)) (q (w 0x178c12840b38b92 0xc0615c845e84a3 0x117e21283731639 0x2cea4eec3dd0831) (w 0x22e259dc52508ae 0x4c3d14bdb8b26 0x55c0a689a297c7 0x1242958bc10972))) (q (q (w 0x19a42fa414d88ae 0x4400a8be28beb 0x2fd6186884c97c7 0x2ff62838a670761) (w 0x26c259dcb3b0f05 0x1e0c39b8c0188ae 0x1c5460847379676 0x2d9416086ff111e)) (q (w 0xc344fd862f10f6 0x1dc4295888e93f7 0x22e42c9855913f6 0x1bcc33288bb0206) (w 0x18ca39bc737117e 0x230405180d90a4a 0x23041f085e3117e 0x9a40a682408147))))) (q (q (q (q (w 0xc4c45d848b1386 0x1cdc05186f31182 0x9b449240a3816e 0x1f0437f8a7b0836) (w 0x9b45fa40d99202 0x2334404886f107e 0x1dec3e040d981b2 0x1bfc20d8a7a87c3)) (q (w 0xf8640e87c107c2 0x21bc41f826d1099 0x155c1f088cd1012 0xc2c19782430c02) (w 0xaa406c85b90cba 0x296433485250c5e 0x19a405b84b10916 0x29c47c40d98de6))) (q (q (w 0x2cd2053c47f119a 0x23e444e8b1f156e 0x122c053814d08fe 0x36605b80d90de6) (w 0x26c422b86e11111 0x1edc5278b4887c3 0x24d4378871512d2 0x1c0438186ff0dce)) (q (w 0x16e612e8b350556 0x8ac2dc83e11139 0x20fc3d088f10836 0x122c23f88cd10de) (w 0x2dc25884af01b2 0x2a7c556821e87c3 0x1cde48389228dc3 0x21dc3c4822b0b71)))) (q (q (q (w 0x1dbc3708847102e 0x16e62828a0b0836 0x15643b885051121 0x232408188c70b26) (w 0x12bc25886650b72 0x36405b83e10916 0x7e4384839c87c3 0x2dc24580a7029a)) (q (w 0x26d2053c0d907c2 0x222a0fcc8f31736 0x534062c0c50c6a 0x3641f0848b03f2) (w 0x16322dcc0b70146 0x26a231ac0f704a2 0x2e449d470992e2 0x184c27084df1026))) (q (q (w 0xb0c3848557159e 0x7e44248635018a 0xf840538a370916 0x16e405b80a301b2) (w 0x22440a68268814f 0x26d43e686ff166a 0x122c05388cf1192 0x28c06c83e1016e)) (q (w 0x29e3eb87cc8147 0x22ba062c6f319c5 0x2284282866508fe 0x7e62ac877081b3) (w 0x199408188a90b26 0x22ac06c888d19c6 0x241c27c40d9818a 0x10ec1ba837304d3)))))) (q (q (q (q (q (w 0x1f343a48ab31862 0x22c42cd83190ca2 0x122c06288ab01b2 0x213c3f48cf7016e) (w 0x28e05188a31142 0x220447186651415 0x231420d86e108fe 0x22dc45380b70916)) (q (w 0x3140dd88e4818b 0x22dc46288a70836 0x28e05b848b0146 0x2c82062c6e11105) (w 0x40a06cc6650206 0x131c05143e18cca 0x36606c8d4e89f3 0x28f436482ed1895))) (q (q (w 0x16e62668cd30cfa 0x11f42408351019e 0x1d243838c310876 0x239458f87cd0f96) (w 0x217c46288a701b2 0x13e441788b70ff2 0x122c22d80a30c16 0x3662eb80a3816e)) (q (w 0x19d21a8c48914f9 0x15bc2cf8959031e 0x33c48381a9169a 0x11f460b848101a2) (w 0x1bc4497893506ea 0x1b3c359845f163a 0xa3222fc41b04da 0x117c4654395872a)))) (q (q (q (w 0x238441d886b100a 0x36447a8c8b11de 0x117e05188bd115a 0x15644a881df0141) (w 0x14fc3cf40a18b26 0xe561ca827b04f2 0xbac144804914b5 0x2f448884bd0c86)) (q (w 0xafc05088e9072a 0x2ae410f889b110e 0x1acc382868f0f02 0x2014136830d0c22) (w 0x22b4470883b10d6 0x3424b848b0836 0x23bc465845f0916 0x22f406c88f51916))) (q (q (w 0x28c47084c70146 0xd0c0b186748143 0x4f4168820103ba 0x19f451e86c905da) (w 0x1c6c13a82731242 0x20ec435880508fa 0xdcc38388bd0836 0x12043e9868f08b6)) (q (w 0x1f343a4843b1862 0x106c1898b1f0f96 0x23dc63188e1117a 0x238405084c71196) (w 0x2f8a050c0a3115a 0x1fa051c7a108fe 0xef42dd884112a6 0x7763358b9081b3))))) (q (q (q (q (w 0x13dc60783730089 0xcac6a14289898e 0x137c1df855485a3 0xd0e2e881f50bf6) (w 0x28ec1cac3bf0735 0x24f41cdc0810962 0x45c4f7445f822a 0x117a1a1c34304fe)) (q (w 0xd0c3d08489865a 0xdc57944f9921e 0x17aa2ebc039006a 0x2c43ab45fb84ae) (w 0x2a7c4ae8b4d06c6 0x1d2455984e90ff6 0x32c20d876b0d82 0x184618b8c5c8163))) (q (q (w 0x2f8a31ac04301d5 0x19a45d082d10502 0x2bb41a34281964e 0xcb432f46c98bd6) (w 0x32ba3abc4b10e13 0x95c1a2476f86e6 0x86c0fd477b862a 0x1ede5ce85548437)) (q (w 0xbac26089ff0c85 0xf5a260c33f068a 0x1f5e5788067021e 0x2126217857f1449) (w 0x2822c7c9450b1d 0xc7a426c61715c6 0x43c4888cf10bbe 0xbfc670874505ce)))) (q (q (q (w 0xc7e0fb801704ee 0x22da1cec39d11f1 0x1ec19b45df8be6 0x21245c38b8300fa) (w 0x1cfa2f9c27705fe 0x88e27381990446 0x177c282847f0739 0x13842f988498cde)) (q (w 0x185c050884d09be 0x4c0e8845e924b 0xe6c07c493b8686 0xf8427c890f1276) (w 0x9dc49283431082 0x28a07cc6170142 0x210406c807d00f6 0x16f40fa8cb681b3))) (q (q (w 0x23e42c6889c8737 0x358423544f991c6 0x2a2a0f6c11703da 0x10040f681591606) (w 0x9dc379884d01b2 0x28cc07c86170142 0x9dc42680d903da 0x3e437986170142)) (q (w 0xb9c1418af081b3 0x32dc2dd8013022a 0x9dc27081f70736 0xe6e2c487a08507) (w 0x21045d084b10022 0x3641a18669140e 0x9dc07c86f30506 0xb6a06cc6170142))))))) (q (q (q (q (q (q (w 0xb9c032806109ce 0x194207cc27707ae 0x53408c42db9a6e 0xa340cb83d7156a) (w 0xbfc13b82c119ca 0x213427186170142 0x1d4c447414d81b2 0x162645d88c11172)) (q (w 0x10ba16dc49505b5 0x33c4328c199044a 0x2aa40a680f9021e 0x28413b82ff109a) (w 0x141207cc0d90c2e 0x3e4424414d8cde 0xc2c54482da81f3 0x33c40c5817b19c2))) (q (q (w 0x9dc21785571686 0xbfc06c80171642 0xb6e07c86170142 0x23cc44f82510ee1) (w 0x10bc16d855711ca 0x185c05082ff0e8a 0x3e607c80d91642 0x11fc16dc99b11e1)) (q (w 0x125432487cf0f2a 0x53468984ed1a6e 0x3e606c80f90bbe 0x17a20a6c2ff14c9) (w 0x1c543c983410c22 0x1b24058825704b6 0x21bc44482ad02ce 0x1a2c2eb847f0902)))) (q (q (q (w 0x352c2c989b108ae 0xbac20d8d4f1aa2 0x2c8407c814d09da 0x175e30b80a101b2) (w 0x38408c81691345 0x1f5c1eb8063022a 0x175c672828d032e 0x36430b80a104ee)) (q (w 0xab431a40e18582 0x66c12981d715ca 0x21ec49185eb02ce 0x115c35f87730f22) (w 0x164c29589b10c0e 0x22dc45d88b9117e 0x3e40a684ed04ee 0xb0406c86170142))) (q (q (w 0x3842eb8744832f 0x1dc444e40e1832e 0x352c23f81978b26 0x5342768b211a9e) (w 0x36430b80a101f2 0x65c47545d781c2 0x5342eb8ae6832f 0x175e30b80a101f2)) (q (w 0x22e444785930ee1 0x3842eb88b71176 0x28407c814d09da 0x38606c8b210c2e) (w 0x1d2421d84810261 0x15942b187cd0f96 0x20fc47589df12ca 0x202447c8cdf10de))))) (q (q (q (q (w 0x1ce207cc47f0836 0x14cc1b983b10dba 0x1d243be847d0876 0x1d3c4b287cd0f96) (w 0x20fc47589df172e 0x106c40488f919be 0x116c59080f908fe 0x354c07086f301b2)) (q (w 0x296207cc0e10de6 0x76427741318cd2 0x1a7c67287250316 0x18e43f7874105d6) (w 0x12143b589970efa 0x15843e687cb0906 0xcec45c88bf067a 0x22dc3f688531182))) (q (q (w 0x28413b813101f2 0x1bcc06c8b210c2e 0x2e5c27c433d81c2 0x11fc3d044ef91f2) (w 0x2c9c3348ba10eae 0x1bcc30b80a101f2 0x355446040f981c2 0x38419e80f90502)) (q (w 0x36630b80a101b2 0x38637984e1063d 0x38457184df0be5 0x3e656b829e81c3) (w 0x185c05080e11041 0x62c54440e181b2 0x356418c8ce50f7a 0x1bcc17f88c90ab2)))) (q (q (q (w 0x233c30b80a104ee 0x231407088c7099e 0x38606c882101b2 0x364070814d1041) (w 0x139a06cc6170142 0xee454540e19726 0x14ac31642818606 0xee42c785508607)) (q (w 0x7d439f8af105f6 0x267425680111486 0x1f744c9811703da 0x28bc30a88410be6) (w 0x3620fac0d904ee 0xbfc41a42fb950a 0x237c4228894863f 0xc7c328828a867b))) (q (q (w 0xc7e161827705fe 0x227c476825103f1 0xc7a0fcc8e511e6 0xd6440142fb85f6) (w 0x3f4232431f874e 0x237227cc44b06b3 0x2acc3ca89e9067a 0x34dc6a087cd0f9e)) (q (w 0x11341b689b103f2 0x13e424584ad01b6 0x7d459080d905f6 0x7d406c8ad108a2) (w 0x7e4337830283f3 0xbec23f84ee85f7 0x11440fc81f50bbe 0x2b043ef41f581b2)))))) (q (q (q (q (q (w 0xdb422680d5007a 0x396072838e83f3 0x25640ef8b4b0e35 0xbee3be855912a2) (w 0x362181c2ad10f5 0x1634446433d94de 0x27ac26381f8871f 0x3040ae839883f3)) (q (w 0xaac12e8be5068a 0x57666e8895114e 0x90629682411385 0x6ea0fcca2f03f1) (w 0x256452281df1696 0x1bb42ac89510ea6 0x270c263803903f2 0xe3c120831313d6))) (q (q (w 0x1bfc3b5815d0b36 0x1f2c3be87cd1566 0x5765c487d30d1e 0x5740fcc8651155) (w 0x1f3437f82c30c66 0x7d405b848b1712 0x57606c8455067a 0xdb40c589751879)) (q (w 0x2b0427e81c70eca 0x131c4e486e7126a 0x28bc31986fd0e02 0xaac12e81a505d6) (w 0x357407b82c3166a 0x22c447288f3113e 0x7d406c845502ba 0x304444040f7867a)))) (q (q (q (w 0x10620aeccdd112a 0x71e1d483a707b6 0x204c55486270205 0x2aec05480170c2a) (w 0x114422681c701b6 0xce4575839d06da 0x5742cd838f0626 0x1f4c37f868f03f2)) (q (w 0x12a42458b890f9a 0x3640fa80b7095a 0x2a619e80f70096 0x23cc44f86d91115) (w 0x2a44588ce911ca 0x2a60fa833d01ee 0x352a07bc27d18a5 0x1eea0aec6390ac2))) (q (q (w 0x29320fac15d0d22 0x7e606c80a90a4e 0xa1c19ecb7905cd 0x12b406f8011015a) (w 0x3dc020811703da 0xcf206fc2770c2a 0x3de13b8cf1021e 0xd840fa8a7f11d9)) (q (w 0xbac57884171836 0x12b4009817d01ee 0x2b4427784e30916 0xe041be80df09f2) (w 0x1541618615063e 0x7e40ee863304ee 0x2a429280d908a2 0x22bc59a889c80ab))))) (q (q (q (q (w 0x223c155891e81bf 0x1bfc06f847f0a5a 0x34546a989b50f9a 0x122c05486f303f2) (w 0x333202ac055016e 0xf422740a988a2 0x218c354403d8082 0x22da06fc7fd1066)) (q (w 0x117c62640f78676 0x7b60418933065a 0x352a0cbc19711e1 0x27a43b9819712be) (w 0x2a4c4af8790832f 0x237c44a88e311ba 0x2c8406d8a85032e 0x2d44498859109da))) (q (q (w 0x7b442c832b0686 0xe043ed86650cd2 0x1144698844b06da 0x36402a84ab016e) (w 0x2040418394816f 0x24c449e807a81b3 0x7b606c8197822a 0x7d644083391109)) (q (w 0x27da0fccb610c99 0x133c29a433b84fe 0x7d60fa8888871f 0xe5628784070a25) (w 0xe6620183ff0a19 0xe76289878d0a19 0xe9e319839703ad 0x10401d83d50749)))) (q (q (q (w 0xea64988463173e 0x6dc0bf8d2d165d 0x165445c41b78a1e 0x9361bf824c87b7) (w 0xfe4020803b0ca9 0x2b8c26d84dd10a2 0x118a1fcc0b71262 0x101e0428083094e)) (q (w 0x106600a80130079 0x144a22ac38315dd 0x56a22fc03f0082 0x332a06ec0dd02d6) (w 0x10ea0adc4db09ba 0x5ae66f88cd148e 0x2b8a253c9df1165 0x77449880b702b6))) (q (q (w 0x330432543f987f2 0x93c2ee44e38a66 0x2543e4850e849f 0x172c4a944ef873a) (w 0x13242ca84e289f3 0x13e61de84f889c7 0x7be0f7857d0a9d 0x143a1edc3db1175)) (q (w 0xba2289c2450492 0x33ec21d421b8436 0x102428645279192 0x9fc10d458f880a) (w 0x1f22ebc08100f6 0x17ce56e82490676 0x1f4303c2450675 0x17ce2f98b2f0a2a)))))))) (q (q (q (q (q (q (q (w 0x17cc04a824f0a29 0x214200807e849f 0x137426d83f9049e 0x93e05b8ae309b2) (w 0xa1e05682870c65 0x45c2238443067a 0x10140208b2f0972 0x184c1fc824f0a12)) (q (w 0x2dc57184dd09b6 0x100619b821a849f 0x93e05b851f049d 0x12a2f9c51f016d) (w 0xc7c226863301de 0xa1a077c38508a2 0x181a143c4470886 0xcf41438515012a))) (q (q (w 0x100404285c31466 0x184c1fc815b022e 0x146457184d909ba 0x56e12781dd016e) (w 0x56c08a81590bad 0x2b8c26d84dd09b2 0x14320adc0b707f2 0x52127c5d3070e)) (q (w 0x117c12784ef1472 0x136c26c83a8850f 0xa1e0ad80b7050e 0xa1e1438829016d) (w 0xa1a1c3c32b1471 0x20e2143c9310be6 0xea62ea807d06fe 0x2dc1d4814d0145)))) (q (q (q (w 0x5360ad8287095e 0x4c0e885d5036d 0xe9a0dbc4dd04fa 0xeb454543a78582) (w 0x298c3e187810a76 0x1f544dd8bba87f3 0x233444e888904ba 0x13b45738d4b07f2)) (q (w 0x1006161880a87f3 0x13141b683a707f2 0x8fc12285130a2a 0xbac19d866503b6) (w 0x17541958343177a 0x9fc08b8011067a 0x122c05b81b7029a 0x56c14384af0956))) (q (q (w 0x2cba0a6c0b70a3e 0x19a45938ba10b7e 0x56c05b814d0a32 0x20413b821a829b) (w 0x20a40dbc115065a 0x534258832d16ba 0x22aa0a6c0b702b6 0x13642ee421b978a)) (q (w 0xfc03e845f0a2a 0xd6c1ce403f8082 0x173465f427f8732 0x24b44de8c44850f) (w 0x22ac31d886087f3 0x1ffa22fc8851192 0x2564d2832f012a 0x144e00880150039))))) (q (q (q (q (w 0x173600880150075 0x19dc23584df16a5 0x175e25785cf077a 0x181e25784b10029) (w 0x1852308c4db00fd 0x117c478463589b6 0x19462e987c488bf 0x198a31dc63b1821)) (q (w 0xd6c41c46559652 0x1a2e56984628cef 0x2274457863b1111 0x158447a463b919a) (w 0x136c127469191d2 0x15645848618849f 0x23c428388ea8d53 0x346c4a78b368d7f))) (q (q (w 0x1afe4cb877d0d7e 0x1ea364c5d51635 0x19ca36cc4db09ba 0x102376c65f0b7e) (w 0xb8a392c38915ee 0x9f400981f103a2 0x18641f887aa83e3 0x1d0618b87188e7f)) (q (w 0x173c1de89530bad 0x1d1636a82f28baf 0x24da3b2c11308d5 0xbca244c5d70912) (w 0x164c49185eb0412 0x136c26e807c85e7 0x143a3c6c6150baf 0x148c0da83a909ba)))) (q (q (q (w 0xe7c0058b188f77 0x2d0c2c58afb0f8b 0xab43fd47c9873e 0x327449b47db82ce) (w 0x7a619581e88fbb 0x1f23efc0490371 0x2f741f847ef945e 0x1ffe28d801e8ff7)) (q (w 0x198a414c04903a5 0x13642774835865a 0x2126040808516ba 0x2dea426c3630cf5) (w 0x1cdc60b48518a46 0x21ac402874d0ee6 0x133c3bb837306ea 0x1e3242cc5930836))) (q (q (w 0x19743398955022e 0x1e362ea832b04ee 0x33c14f8a450011 0x2196157826d061a) (w 0x78c2cb83ed0a71 0x10f42208a5106ce 0x1ea43a187ab0efa 0x1c8439488650e56)) (q (w 0x29541e88c5f008a 0x1eac4e484f30ab2 0x18643d48743122e 0x22cc45088230fda) (w 0x3172390c48b0956 0x19ec5878191019a 0x299c1b18851111a 0x8ac29b855914aa)))))) (q (q (q (q (q (w 0x1eac264879c819b 0x119a496c619124b 0x24b4066493b8336 0x1e544e485d50902) (w 0x1eac4c1899f0f62 0x31641b6841b18f2 0x18643d48743182e 0x122c3d9876317ba)) (q (w 0x24b63c687210c32 0x290433d8a451695 0xc34288871b053e 0x25164e482af04da) (w 0x156409f8a6706c6 0x1eac4e48c1f076a 0x1ed434787a9122e 0x228c24088270c32))) (q (q (w 0x1d8c5ee8721125a 0x12ac24586190f66 0x285414f47218f1a 0xc345d982af04da) (w 0x23244558c5906da 0x175424587211176 0x1ea43a189170f56 0x1c86255878d0c32)) (q (w 0x225c0cc8cad0fed 0x2b43e4806510a2 0x145c30985d70172 0x2c34475829f0336) (w 0xabc570826d061a 0x305c1b680c1050a 0x231c454841b18b2 0x2f7445c87fd11ce)))) (q (q (q (w 0x1d0c3b1868f0e42 0x1ea43d987b5122e 0x12ac258848b0c32 0x226a142c78d0baa) (w 0x13ac42880cf0cf6 0xf441b18c170902 0x31c4378876706da 0x9b43678aab163a)) (q (w 0x1b3e20d886b1076 0x13ac27484811099 0x122c367472194ce 0x132445e88cb0baa) (w 0x22b447488ef0ab2 0xa1614284ab0f1a 0x2914394825b03d5 0x248c1448a930bd6))) (q (q (w 0x156409f8a550b26 0x272445c88bb116e 0x1ec449a87950f56 0x27741d141eb8c32) (w 0x43c05f80f301e2 0x28c4568828b0c86 0x9dc25782ff12aa 0x25a439b40f38656)) (q (w 0xfc407988e30513 0x2c8422d832b04ee 0xa2445343f1850a 0xd841b183f10f3a) (w 0x2c8409f8a550316 0x2f743d889351392 0x267c20d87b30ec6 0x31641b687ab1306))))) (q (q (q (q (w 0x1d0c24581eb182e 0xa2614286190f52 0xda4079c18b01e5 0x155c3eb801d152a) (w 0x10bc0f881e9022e 0xcac13b82ff12aa 0x7a659084b1095e 0x7a40f8cbb31155)) (q (w 0x2c84144847f11e2 0x7ac62c836d0f56 0x18643d487430916 0x2a520f4c2850956) (w 0x19d42b7818f831e 0xdcc06880cf0352 0x12044b4847d0353 0x31e40f488e711ba))) (q (q (w 0x106c4cf8c59182e 0x260c590822b03d6 0x1d0c3d889350f56 0x1ecc3b18bdd0f52) (w 0x7a624582850c32 0x17ac1bb825b18f5 0x303c2ac8363081e 0xed42408acd0d52)) (q (w 0x22cc46388c919e6 0x2f740f488c50fe2 0x27243ca89350ec6 0x18643d587b10f66) (w 0x7a625582850916 0x183c157874117a9 0x317c50f4289884e 0x1ad4397802306ce)))) (q (q (q (w 0x31e462c89030d56 0x10f406780d1153e 0x106c30c87a90e86 0x23d41b080f286d3) (w 0x156423f885509d6 0xdb405088591392 0x23a42c984cf0eee 0x232c45e841b11de)) (q (w 0x7a424588e10956 0x141444740f3850a 0x22fc38a86651822 0x2b9418187830d86) (w 0xc3428f840110f6 0x12ac45088b30baa 0x7a6079814d016e 0x2582142cc5d161d))) (q (q (w 0x1b3414f8c59098a 0xfc620d86ff0e92 0x1f0c692881d0f35 0x13ac3b3892f0e86) (w 0x9ec0c584ed13da 0x21441cb81d50cca 0xb0454c87bb036a 0x17540a6848b1362)) (q (w 0x3cc05b84010a3e 0x83c11841b58956 0x313c24084eb03ab 0x27243478761068e) (w 0x1d543a4816708fe 0x13242ac825d0e9a 0x22346928879105a 0xa12282c7e9109e))))))) (q (q (q (q (q (q (w 0x85412e8a4f020a 0x1f8440b87150f26 0x1b841f886b310ee 0x132420d830d04da) (w 0x1dac39042158ab2 0x30442eb87150136 0x1564264830b09de 0x17541158214850b)) (q (w 0x19944104215905a 0x224443e8285177a 0x141410a8857104e 0x122c28f8401036a) (w 0x12bc258814d03d2 0x6d607980b70956 0x22a420d84010189 0x12ac24581b5118e))) (q (q (w 0x7a4079814d016e 0x10045538884818b 0x232447388ab0992 0x12ac24580c519f6) (w 0x316079814d016e 0x22fa079c4c911fd 0x6d645e88b9088a 0x105c30183d91515)) (q (w 0xcec4d5823f15e2 0x7a62e3832b022e 0x22fc17882af0369 0x188210ac8bd1142) (w 0xa1662c86f10f66 0x231c4518a1d1199 0x2c1c30c4285850a 0xfc651a89008677)))) (q (q (q (w 0xdb45d684c50676 0x31644104285850a 0xa1219dc7a90e86 0x7a410a8d270b8e) (w 0x322c3ff84130752 0x7a625580c50916 0x8564508783117d 0x22e467c873f117d)) (q (w 0xdcc490428590a6 0x1a742b2818e8753 0x33c06889030cea 0x238c2408a6706ea) (w 0x63e590822b11d6 0x2f740c787fb1a95 0x267c62c8c1718f2 0x27244c187430ec6))) (q (q (w 0x2c843d587a90f66 0xcac13b82850836 0x7a4245845b0c32 0x1cfa0c7c0c50fc6) (w 0x231c46684cf04ee 0x116c0c788c510ae 0x1f8c19581e90956 0x3143f18d1f018a)) (q (w 0x104e64580c4831f 0x109c52881e305a5 0xea2169c6c50c1e 0x1c6c21d827504e6) (w 0x15a42b38a3d05a6 0x1c1c3a18485103a 0xbc43d587a9132e 0x22dc45088bf0c42))))) (q (q (q (q (w 0x214c41188b919f2 0x11fc3cd42d38fda 0x11fc47543a9899e 0x18643d48d530752) (w 0x122c22d841305a6 0x7a4255818f0142 0x63c6458820831f 0x28b20c7c0c50956)) (q (w 0x90c4e985150722 0x17d433485190496 0x3142e3818f016e 0x21941e88d20818b) (w 0x245c3d589c909d2 0x10ec212860b0882 0x2b3a0c7c7a90e86 0x1364245818f0aae))) (q (q (w 0x12ac45988230fda 0x3142e883431142 0xb4e1578bc483d3 0x1f1c0cd83a9861a) (w 0x104c1b681e88827 0x228430c87a9122e 0x8820f4c0c50686 0x15541df861504f6)) (q (w 0x31641b687c7048a 0x174425884af0916 0x3143d4874309b2 0x104e1768c5c8443) (w 0x2fcc2ab85f1149e 0xe4c44880e504ba 0x66c3e3850f0a46 0x1364157830d178a)))) (q (q (q (w 0x1ea448b87b10f2a 0x209c3f887b50d1e 0x88445184810956 0x12ac2e883430456) (w 0xabc10d40e5818a 0xdb43e3819b061a 0x1d0c07288ab0a4e 0xd0c24587a9122e)) (q (w 0x18640f480c50956 0x66c5f3889a81cb 0xc341b687c713e2 0x245c46584d90876) (w 0x317458841e98e86 0xaac52782ed159e 0x20ec402825d0fee 0x136429182868443))) (q (q (w 0x174411582208727 0x226a20bc343115a 0x1c4424084170726 0x136424581e90f1e) (w 0x232c20d8343115a 0x23bc06288bd0956 0x207445040e581ca 0x1eac19d8997117e)) (q (w 0xbc45b9863883d3 0x22b447a841b0876 0x7a430c88cb117a 0x343c3e3855706da) (w 0x3943398ccf0496 0x136425583430916 0x91451140e5818a 0xae45af85570a9e)))))) (q (q (q (q (q (w 0x22fc450888f05e2 0x136416285d10686 0x17445d641e99ace 0xcec30c424589b2) (w 0x12ac24581e9058b 0x314122836d1ace 0x3140728d671a3e 0x16742128a7681cb)) (q (w 0x34433a8c750876 0x2f1415081ab019e 0x188c3d489170e86 0x1fb418682af04da) (w 0x22840f4c82310a6 0x122c45988bb116e 0x12ac07280a10456 0x23fa122c0c50686))) (q (q (w 0x34433a84d304de 0x10ec21e82af019e 0x33dc3f488a71146 0x29041e88c9e8677) (w 0x2a941e8c95910aa 0x6ac26384f7082f 0xc3459a8bc50902 0x316446287f1055e)) (q (w 0x24d43d589c90a4e 0x1ed434789170f62 0x1ecc3b18bdd0676 0x28430c87a90e86) (w 0x12ac11580c50686 0xfd465244258916 0x2b3c2ab8369081e 0x12042e8822b055e)))) (q (q (q (w 0x260c4cf8d2f0916 0x2f7419d89170f56 0x1ea43a187b30ec6 0x3141a180a10c32) (w 0xe424584ab0456 0x2b3c2ab83d086d3 0xc3459a8bc50356 0x23143f88481055e)) (q (w 0x1eac4e485d106d2 0xcec3da868f122e 0x1d0c3d9876317ba 0xd0c05086190f52) (w 0x122c255822b018a 0xabc1368bd486d3 0x237c186837506e6 0x245c1b488011192))) (q (q (w 0x1ecc3b18bdd0676 0x28430c87a90e86 0x12ac11580c50686 0x39412284250916) (w 0x12040d5841686d3 0x9b459a8b3109ee 0x23143f882af061a 0x1eac4e4852718b2)) (q (w 0x1a3c48b87b1126a 0x1d8c5ee833b0f6a 0x18643d487430f66 0x8ac06283430142) (w 0xb2a20bc48b0956 0x190c2a882eb03b6 0x3fc230810d1222 0xc3413680b9015a))))) (q (q (q (q (w 0x304697848b1682 0x174420d899f182e 0xd0c0508bdd0676 0x122c255822b018a) (w 0x15bc48e44258072 0x303c40c83d10696 0x2cd459881ab09ea 0x1204157830d04da)) (q (w 0x109446287f11192 0x272404d84170072 0x1e543d587071306 0x1ed434789170f62) (w 0x1ecc3b18bdd0676 0x28430c87a90e86 0x12ac11580c50686 0x138426f807d0916))) (q (q (w 0x9141b484c50c26 0x3146b380c501ca 0x5d461c8134848b 0x81c16682cf178a) (w 0x1c1c48b87430d1e 0x1eac3d487b5132e 0xabc310826d00b6 0x22fc45082f1061a)) (q (w 0x2f7453b42079166 0x260c48b8763133e 0x18643d587a90f66 0xb1401c837506e6) (w 0x81c4108ce31aa6 0x91422d82c58a5e 0x3141a180e50142 0x305a072c48b0956)))) (q (q (q (w 0x1ec449a89690352 0x1ea43a18c590836 0x147c27742458c32 0x2dc26c84b1095e) (w 0x1364290828686d3 0x1fdc294871287a3 0x13642e8830d04da 0x228433288bf05e2)) (q (w 0x22ec1e8888f0686 0x3141b48ccf0bea 0x18ea20bc0e5016e 0x23c4457830d0802) (w 0x19942fa83430956 0x2dc1e88369199e 0x105a062c0c501ca 0x1812062c0c508fe))) (q (q (w 0x295462f85230cf6 0x33c597813f14ce 0x96c09140e5982e 0x1aa454985eb081e) (w 0x3942c8855914ce 0x1f1c3cb873b0062 0x4400980930082 0x1e543d589c90c0e)) (q (w 0x34424089170f62 0x18743d48743182e 0x1e945f1848b055e 0x24e25884af0956) (w 0x72072c5230749 0x4c57e8c8b0126 0x12c425786070022 0x3ce15780f28127))))))))) (q (q (q (q (q (q (q (q (w 0xe6a091cc8b0039 0x4c30380110126 0x24e06284af0962 0x6a41b4c59f1699) (w 0x1ec449a84c708fa 0xdcc06887190c32 0xc424080cf06ea 0x1ea43a18c1718b2)) (q (w 0x1c3c25587a50916 0x4c5f186190e76 0x181c25884af0022 0x4c30380110246) (w 0x12c407a84af0962 0x31457e8093095e 0x4c30380110736 0xc625884af018a))) (q (q (w 0x122c3708c1d0f11 0x2f8c25587a50836 0x12bc05b814d0eba 0xc433280c50962) (w 0x181c00880130736 0xc625784b1018a 0x118c1ad8af70f45 0x28e412585d70a2e)) (q (w 0x308c45c40938baa 0x1c6a062c5570ab2 0xdb421c87c708ce 0x245c15080c5031e) (w 0x1fb430d87ab0f52 0x316157826d1046 0x240c15089571a75 0x1ea424b8493122e)))) (q (q (q (w 0x26c30e80c50f56 0x22ec13682af0126 0x1fb442988231142 0x17541c3822b117a) (w 0x91c125830b15ea 0x118a049c0311472 0x32ac56f40c586b6 0x22a20d4c4d90247)) (q (w 0x1eac4e489e5019a 0x106c63c87b10f2a 0x31641b68c170902 0xabc30e87a90e86) (w 0xdb43e3846703e2 0x1d8c4cf8c5917ba 0x1ea43d989830e86 0x10cc157861d0f56))) (q (q (w 0x132458e40cd8baa 0xe4c110889a86b7 0x12041ad88e909b2 0x1d443aa87950d1e) (w 0x23bc20d822b0876 0x22b413685d515ea 0x15643674221870e 0xdb43e388e908ce)) (q (w 0x33445688ef0442 0x92c57a85d5070e 0x33604980311472 0x88626d80c50a2d) (w 0x223423e82590d39 0x964602435b8346 0x841ad8bc5035e 0x240c35586df0d2e))))) (q (q (q (q (w 0x32c04381a300e6 0x1ec43738035055e 0x1ed434787a9122e 0xbb434e40218c32) (w 0x1ac401042598256 0x5b41b687bb0b0e 0x8ac2eb807d0a2e 0x1754125830b09e6)) (q (w 0x16a42b78a948043 0x22ac23e89570d3a 0x1ed434787b10f2a 0xbb419f435b8c3a) (w 0xe4e0d187590d3a 0xbb419f82010595 0xb2c23e8a3c8597 0x1b2c084835b04da))) (q (q (w 0x68c35089030d4e 0x1a3c4cf8c79010e 0x1ed44c187070e86 0xabc30e87ab0f52) (w 0xd6e24984970836 0xd6a1cdc0870725 0x8ac22d80210136 0x8624984970616)) (q (w 0x1ed4347847d0735 0x87c0c5871e882f 0x9e44f986ff0312 0x201423e839b0e2a) (w 0x226c155825d1076 0xc2c2eb807d0f76 0x240c2ea824b048e 0x20ec43586ab0d2e)))) (q (q (q (w 0x62624984970456 0xaac4438b691135 0x11f41cd821f0552 0x1c6c0b487110dfa) (w 0x1194684810d1556 0x62404d895717be 0x22b4477890304da 0x84402883b10d6)) (q (w 0x8ac06684970926 0x24c20d830b15ea 0x92c04083870442 0x862ea80311472) (w 0x24e2e386670cc1 0x2042066c1eb1179 0x4361b983750512 0xcac04983430199))) (q (q (w 0x324a049c0210062 0xafc04a416987aa 0xabc48f80490cc6 0x174448b8b65061a) (w 0x20430c80cd0f52 0xc400688b70866 0x22f401080931142 0x1c6c0f181c08127)) (q (w 0x2b343b784350796 0x1eac3d8877d126a 0x29da04ac5930c32 0x1ea449a89170ede) (w 0x62615786230f62 0x24c0e0c5c7127d 0xc433140938062 0x64a1a1c32b0513)))))) (q (q (q (q (q (w 0x1ec43ca813f0b52 0x109630c87b50d1e 0xcac1a1824919c1 0x229c1368bae8493) (w 0xd0e20d86190f56 0x1ea43a189170219 0x248c3d58983133e 0x164c63f8935159a)) (q (w 0x10d630c87b10f2a 0x25429b855905e5 0x1cc34286d70e7a 0x164c63f8435092e) (w 0x260c4cf87950456 0xd0c4b48c790f56 0x2c843d4874308b6 0x28430c87b1126a))) (q (q (w 0x106c21980210492 0x120412240958126 0x1eac4c1899f0456 0x106c3d4874318f2) (w 0xc3420b424590c6 0x1eac4c1899f055e 0x11f412284971206 0x25a404a88631152)) (q (w 0x1ec449a822b0686 0x18643d4874318f2 0x24c20d82490142 0x7c40108b210866) (w 0x28430c87ab1642 0x25621980210492 0x9164cf839b1205 0x94c02482bf03ad)))) (q (q (q (w 0xfd45f685ef112a 0xd6c21d8245081e 0x22040cd80d1019e 0x9b410f8b310542) (w 0x229c23e82af061a 0x1e543d5898310be 0x1ed434789170f62 0x18643d4874318f2)) (q (w 0x34bc19d41d78836 0x260c4cf89170876 0x1ea43a18c790f56 0x24c050841b0c32) (w 0xcee11584330042 0x1b7433a83630755 0x42c288839b84de 0x10cc263847d055e))) (q (q (w 0x42e4c1899f0836 0xc3453b800506b5 0x1cf408580058926 0x125c24986850d56) (w 0x267c48b87b30676 0x1d0c63c87ab1306 0x75c20d86190f52 0x3405080950a5e)) (q (w 0x8404982490062 0x25622d822b0866 0x17c4157830d1549 0x2440478c7f109e) (w 0x1a3c3d88795012a 0x92405086190f6a 0x10ea04ac4330042 0x9b45988005021a))))) (q (q (q (q (w 0x219c46f88ab055e 0x1d0c4cf8c79012a 0x1eac3d48983122e 0x106c115845b0c32) (w 0x8421982490142 0x8601881c10126 0x265c48083550f35 0x288a049c7ab0f52)) (q (w 0x25651c824b09b2 0xe1c04a80931a55 0x8421980310d92 0xa1613b8284812b) (w 0x13f216cc49705b1 0xcac62a429b8536 0xd6e010833b8062 0x28f4109820f1529))) (q (q (w 0x1eac4c1899f0256 0x171c33142138c32 0xd6c1958031070f 0xeae157899886b7) (w 0x240418682f1058a 0x228430c87ab132e 0x10cc010845b117e 0x1e6a162c09506b6)) (q (w 0x18643d48d53098e 0xd6c010847f0866 0x186204ac2c5012a 0x4f416540938126) (w 0x8404a8d1e858b 0x2561be8ada8043 0xcac1c382490675 0xbbc51e433b8062)))) (q (q (q (w 0x291407f8371059e 0xd941b18bc508ca 0x1c1c48b868f1482 0x156409f8cb11392) (w 0x307c3d587a90f6a 0xc2c157826d0c3a 0x209c42b87f11472 0xd6e45188c71166)) (q (w 0x34cc35483e517f9 0x19f439c88c919e6 0x2abc288871b083e 0x209c3f8845b04da) (w 0x1df44e484cf19e6 0x18643d889350f56 0xd6c46288c71166 0x8401888c91146))) (q (q (w 0xe144b9435b8676 0x92c110c2210d16 0xc41c3ca390baa 0x105e1ad833b010a) (w 0x2b34150836d0131 0x1ec43d48935122e 0xc3413682af0c46 0x2b6a04cc8b71142)) (q (w 0x2b341b6897317be 0x1ec449a8081114e 0x32c4216871a886b 0x10d43d5826d055e) (w 0x105c01880991642 0x26630c833b06b6 0x74c0ca80ab00f9 0xe5c061834504a6))))))) (q (q (q (q (q (q (w 0x112c062846508a6 0xa840cd80c112e6 0x225c48b868f053e 0xc3448d87a90f6a) (w 0x2374157826d0c32 0x105c00680991152 0x26619d835b0062 0xb2c442825f18d5)) (q (w 0x1bd423280ff08a6 0x6ac0608c030896 0x245c347821b0542 0x1ea43da87070e36) (w 0xabc30c891b0f56 0x239c18684cf04da 0x20dc40088df1156 0x105c11580991176))) (q (q (w 0x266018833b06b6 0x91c29f81a90fdd 0x70404c85d11472 0x3141c640ab8062) (w 0x1d1434f40c3810a 0x215454a83651482 0x25ac56f8557023a 0x20404284e103e6)) (q (w 0x131c15788570fe2 0x14fc03e40c5861a 0x198c12381228353 0x28141d041238ba2) (w 0x7ce3a583d502d2 0x335409187331432 0x6a4061891b1122 0x1ea448b829f018a)))) (q (q (q (w 0x1a3c157830d04da 0x18643d589c90f6a 0x3445988a3118a 0x26401085d10156) (w 0x2ae018833b0382 0x48c39985031431 0x2ac5a88a2f0352 0xcec0e080990ba2)) (q (w 0x21411040ab8062 0x2642e38b510496 0x8419d80ab1042 0x8b415040c38062) (w 0x245c2b38569059e 0x1ea402d8b5f0e0e 0x188413682af0f56 0x22fc45088b905e2))) (q (q (w 0x22ba062c7ed10a6 0x31c5a3421b87e2 0x114c27b88890b4e 0x3044b9844b06da) (w 0xabc38d8cbd0542 0x21bc40488eb04da 0x265c49a89171202 0x354c3d587b10f52)) (q (w 0x86c590845b018a 0xc2c06186190062 0x208404c85c716a2 0x266055833b0042) (w 0x2642e880ab1635 0x17e468740c38062 0x982062c4d91092 0xe5c1c881d3122a))))) (q (q (q (q (w 0xa8406089730896 0x61c13684c7055e 0x34121824b0616 0x17445a8865b018a) (w 0x1ea448b87ab1392 0x6a45ef8a2a830f 0x20742ab805d0c06 0x90c0408ce3030e)) (q (w 0x196c0628d53001a 0x30c010882116a2 0xcec05580990ba2 0x18643d589970062) (w 0x266042838680bb 0xbea04ac0190129 0x2724382829f0356 0x221c3b98779055a))) (q (q (w 0x112c1b68453159a 0x1dc404a868b12e6 0x156404c88e10b26 0x20ec04080850992) (w 0xc3413688ef117a 0x8446588ad11d2 0x17412480310382 0x1ccc2818550812b)) (q (w 0x91c517879f0246 0x2542e88b510a7e 0xc402e80211196 0x21e2010c05d1a3e) (w 0x1f0420087490d1a 0x33dc45188af1202 0x320c1d3863a80bb 0x23c204ac51f0802)))) (q (q (q (w 0xdb402e80951906 0x119407f851f0a2a 0x252c27682430616 0x28e4125814d1626) (w 0x8405b85d50062 0x17428f884880bb 0x1760188021016e 0xc402e8909016d)) (q (w 0x4544aa40218042 0x181420680e480bb 0x32c41808ca506c2 0xabc3cb801d0ab2) (w 0xde400a80130b9a 0x2562e98591126e 0x24c457a802100ba 0x1fa04cc0310cc6))) (q (q (w 0x21ea055c40719a2 0xa2c05782bf0fb6 0x1ecc0c589c51462 0x22e445d8619027e) (w 0xbfc13b88bd1166 0x13740d983948187 0x9f4203807e818b 0x414208823081cb)) (q (w 0x223c12e8bf3161e 0x1e543478a410186 0x4fc30d87b10f6a 0x22e445d82af0ab2) (w 0x18dc45e87ed10a6 0x7cc50140c38592 0x2cbc1278383018a 0x31601080310a46)))))) (q (q (q (q (q (w 0x4fa091c61106f5 0x1e5c5f9847d03aa 0xabc38780870e76 0x74400880150c0a) (w 0x61e196830b0592 0x48a0d4c1e50a75 0xa2c16380b90302 0x29540c583611462)) (q (w 0x18643d589c9027e 0x48e1c182ff04ee 0x290403a893b09d5 0x2fcc23e82310ade) (w 0x218c44b82af010e 0x61c1c181230ffa 0x1eac4e482c90c6e 0x1ed434787b10dce))) (q (q (w 0x8418580c30c32 0x2bd404c832d018a 0x2e416340758062 0x13741118a310516) (w 0x9dc17f8ae31646 0x26419680c500ea 0x144a03ac03115ea 0xcfa091c32d03a2)) (q (w 0x61e5c6823104aa 0x61c2b28a411529 0x27243478a67010e 0x3ec1f187ab0f6a) (w 0x226409182af0992 0x20dc40088ef11ce 0x18dc062807510ce 0xc2c19680c30592)))) (q (q (q (w 0x840188af50132 0x256008809480eb 0x2bd401080750ba6 0x1d604c832d0062) (w 0x209a04cc5970d51 0x30e01c80350b0e 0x156435485b30bd5 0x10dc21c818e818b)) (q (w 0x1ea455589170542 0xabc30d84c90ab2 0x228445c830d04da 0x48e3f688231166) (w 0x187420d814b0f2d 0x4c3ae826d055e 0x52e3d28011002a 0x1a742cc83f71205))) (q (q (w 0x1e5420d8087018a 0x68c3d487430f62 0x27242ac84f114ce 0x1a3c09f8a410f56) (w 0x52a062c61d0f6a 0x8401886510caa 0xc940b88538831f 0x1a1436a873d0326)) (q (w 0x103c10482570d56 0x31fc06185eb1526 0x156409f8cb10d52 0x1ec43ca87ab0efa) (w 0x116c0c785910c3a 0xc4328814b0266 0x9120c7c2af0042 0xc3420d8b7f07ee))))) (q (q (q (q (w 0x68420941c184da 0x1ff444b8c8117e6 0x9920d0c30d1066 0x6840248523057e) (w 0x8dc043819b0382 0x1d0c347847d053e 0x1ed44c18795122e 0x18743d587b10f52)) (q (w 0x22a4157830d04da 0x63c4198863118e 0x84091814b0266 0x1d4018865115ea) (w 0x48e2498c588093 0x164429983ad18a1 0x1564366877f0caa 0x22b420d826d0992))) (q (q (w 0x24dc45e88cb11d2 0xc432880210092 0x9b4079404980ea 0x232447788ab11ce) (w 0xc457a80491176 0x33c4ae404980ea 0x209a03ac6a71242 0xbe01c8035005e)) (q (w 0x332079c1ad1699 0x1bc5c640cd8bc6 0x4fc53380c51482 0x1eac04389c90592) (w 0x31630e87b50d1e 0x17ac2f483cf0eb1 0x3d2099cc7f133e 0x10920a5c5db106a)))) (q (q (q (w 0x314620818f8da6 0xabc5438aaf035a 0x248c4b48c7f021a 0xc40a58593159a) (w 0x178c59086370042 0x1ec449a87950836 0x267c3d48743122e 0x52e30c87ab1306)) (q (w 0x32d460281911129 0x2554481812d022e 0x62c18583151462 0x217c16c813f018a) (w 0x106c17f82770c6e 0x260c4cf87a90e86 0x240a062c6190f56 0x2abc0d6810d031e))) (q (q (w 0x2b3420d82d905ba 0x3142c98c7f1246 0x245c3d889350f2a 0x260c4cf87a90e86) (w 0xf8c15786190f56 0x30c2f181eb0296 0x3162f1804903d6 0x313c1a2825b1719)) (q (w 0x96c2af85ea821b 0x176c41a87a4825b 0xddc39886d68297 0x156409f836305e6) (w 0xf8c56685e3076a 0x27243ca89350296 0x231430c87ab0f62 0x8401880c51166)))))))) (q (q (q (q (w 0x7a2062c5e30092 0x164c0c480710926 0x214c41188b71142 0xbcc09f414b8fda) (w 0x6b448186d30ab2 0x24d44b4892305b2 0x106c26787a90e86 0x1ec43ca859318fe)) (q (w 0x30c1a1818f8c32 0x2abc17d414b8296 0x1eac3d889c9126a 0xc3430c84cf1236) (w 0x228c67988c504da 0x3140a588271166 0xe6a062c5e30092 0x2c8438d851108fa))) (q (q (w 0x237443188330ffa 0x240c355871d0836 0x20cc22d859f0297 0x1eac3d988dd10c6) (w 0x18743d4874305b2 0x52a0d0c8b90836 0x1ecc3d588631066 0x106c3d4874305b2)) (q (w 0x6b418a80f88297 0x237422d81a10296 0x1ea448b87b1126a 0x48a07cc8b90c3a) (w 0x1d0c07c812386ea 0xabc46e861d0f52 0x12406288b9118e 0x3e664588ba818b)))) (q (q (q (w 0x199c3ab894101e9 0xa6c21f414b91be 0x3434138826f0cea 0x1ec449a84cf10ce) (w 0xb643d58983133e 0x106c30e87a90e86 0x15da0d0c591127e 0xbfc67089551726)) (q (w 0xa8404d830b04ee 0x1aac48387190dba 0x2a1c5da88671132 0x133c0d08cfd0ede) (w 0x267c48b87b1126a 0x106c16c87ab1306 0x18743d487430246 0x18743d88935053a))) (w 0x18743d48743005e 0x124062814b01f2 0x3e615780310042 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,777511577262185825676904652828),(2,231991464475854891965737095799000374275467802933510148),(4,15089733908562725355524),(5,16980213949),(6,1049465171914481850),(7,4686036004053235204121),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,1117025214377279707),(16,17114554543),(17,1243008891927830546),(20,210015244001311),(21,1148547112294277310),(22,129758144454851),(23,188030850342919),(24,17114587355),(29,106663500726409),(30,999917327796682898),(31,628946084066479752377110118546),(32,109414427410578),(34,1459212463857246274),(35,17717067785),(36,77078356169955272872911062),(37,11275534473),(41,15089778950057228369924),(42,139654688719067),(43,1044962122310475815),(44,98417969004711),(45,1697925783156621341),(46,1139531115000193183),(47,210015244656719),(51,13691617436),(57,14942214005766452543494),(58,529536189190572731935688933399196380217348),(59,210015244574799),(60,4685896380920652873750),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,175926021652509),(68,1396185707433099302),(73,1135035763320635513),(74,5172628539735029281237202915147934),(75,8781690634858308944030),(76,544997684500103247),(80,1035948325181276280),(81,138552290951326),(83,1724948482110431254),(84,136903627571369),(85,8523395681581505331346),(88,4694456606478808658165277960184675724087656452),(89,1153061708111864023),(90,8781695141208057561246),(91,16711991515),(95,85772108734610),(97,117655865040903),(98,631425893744273588777481347185),(102,9150639029324163506260),(105,10256777031044749778962),(108,8670969634170376511647),(109,86871620378770),(110,549710061984537130838682435730),(111,579387977797812130688010534940),(112,128654538793125),(114,8191340770857439355026),(116,170428262187030),(118,631425893744305115621456330872),(119,9187523510829735141544),(121,196819964190767),(122,1035941175671111782),(123,1144042963648503892),(124,42374274429362907048059958275196411991),(125,25233924137),(126,10403119255),(128,65798368007487139863547262943834980356),(129,17181941995),(130,1441185969377509405),(131,3858156880637391879129872562009310750438457350),(133,176501306617938473210983708102379183258132689963939571284976992262),(134,263426902501871291147462999892756393748507964691496964),(140,10403119253),(143,1720444884227842110),(145,1540287703248707663),(146,210015244214303),(147,1000352269940497351730329354269),(148,544982289659494429),(150,1657386792662163501),(151,112162871017627),(152,140204444623017),(153,500952138589626941808174621418806397075462),(154,3568263526443546791099684667418792828747341842),(157,981897980142665813),(158,1270064574820999191),(159,66528037658660),(160,188022595969046),(164,846774597823176852),(166,16711901371),(169,120410080755861),(173,139654688628923),(174,1711506412570386492),(175,1148557009375445182),(176,16980074605),(180,1080991467542462600),(181,76776087668382249775677510),(187,3947868974940936232982),(188,112162736734356),(192,130857387475107),(193,977384485179130009),(195,29231415499001094665654242567769671420208090234884),(196,2454443939983544844816829525311492),(199,36574175489444981710168070),(201,1315075283132653602),(203,71032583243123174829154463),(204,94569275629730),(209,175926021652497),(212,60153611234756722313895573175625154594),(215,10847144907794660253730),(216,23891558477),(218,9298276034505699983416),(219,9408893440313749946527),(220,95668787273890),(221,572011035054719035),(222,94569275646117),(224,255945843181524906953628526946258104702107278079295494),(225,1000352269940497351730329354272),(227,8855482109255216578696),(228,1720444882751512638),(230,1720444883825385559),(232,1148531167496462499),(235,326709624521393446593827659429212630720558),(236,178126521458757),(238,139104932995259),(246,8670969634170040967327),(247,8892402629447102455981),(248,15385665539044562305122),(249,74962256298215164335407273),(250,9298240003514221715480),(252,4686036004055584063548),(254,138550948364351),(259,623986464193914830465295663188),(262,1139541013624463509),(265,960678044107452134203253563408),(266,1135024766325030996),(267,8781713157805590323373),(271,170430141259801),(276,1144046261109653599),(280,307032101584110996091390001156),(284,1720571878760570927),(288,56221249290108305029185620),(294,1044962120230658216),(295,1148545463832142019),(296,1144042955796766823),(300,14499483149046451929092),(305,97318457409704),(307,1139543209426747545),(308,59485184131476656981645681071011004420),(319,8560329705973593170078),(320,9335110967618673533075),(321,1085496717510926499),(322,623992510446637175003931164756),(323,8671014676765800259753),(324,140203706245310),(329,8744603468834953986200),(334,196819762864175),(339,1396185707432951830),(345,1053944575909773375),(350,14462675234789779685392),(354,435613607577498147358500571998905897811991),(357,792376528107145132633334587418),(360,1148531167496462420),(361,1396182409099567142),(363,74962256307206961366515768),(364,188022327492639),(365,111230473644515311555035244),(366,1612350796187099177),(367,1148557009375551710),(368,231454580465705),(385,10201235513),(386,1058466322647072955),(387,66524614721561),(388,9372081028500267327591),(399,1044959922616844424),(402,1486237360290619461),(403,14094708658021329158191),(404,11437553313642279329817),(408,1878086265287966779),(409,140754468716763),(410,1053944575775580218),(412,69827377897575),(414,846779546229661850),(422,38387564223372725196677199),(423,66527030820914),(424,140754603188465),(425,126034132625999394608021571),(426,138554169589859),(427,17046167611),(428,122060488769687),(430,1711506409349161068),(435,1468229558850871362),(436,1612350795918204966),(437,13691822274),(440,8377598313280522735265044985069572),(443,1468220762757849154),(444,1148549312122773662),(454,1035945575865442498),(455,13355938164705535516714),(457,4382532011717853905141649793682105619584172036),(458,1044962122311262374),(460,1044962122311262411),(462,8560329705973794521246),(463,16980476108),(468,170432422961190),(469,66526829330492),(477,1148538315395580050),(483,1486240109874995269),(485,7343049350197241128486661276581930),(488,1121525515335098537),(489,136904768676024),(491,8633923006041897058458),(493,1080992561953103956),(496,140204713124075),(499,13208364209366475874383),(500,1657386792527847503),(507,1540292101295194191),(508,37782141875681603420045337),(509,9335137999664885547210),(512,16711999641),(517,175925887434769),(524,8191322755908301471890),(535,16980476091),(554,9187518994584381718696),(559,9298239994720410599536),(580,77078171643959491331211384),(584,26642546697),(591,1720444884026613839),(593,1860056470931521615),(595,210021083242580),(607,11806344093673095364656),(608,911220592314170521191958642736),(618,1860045475479576626),(625,4685981960860928131134),(627,11476992165),(630,138554573144173),(632,23891640325),(636,8671010166567828152483),(637,140754200223913),(643,1630365194897940554),(645,569483248557709473859642834972),(648,229254751756307),(660,1032513932521261816584677580850),(662,102263104897087),(670,1441182670104338464),(671,129207516225731),(672,117659019141160),(696,563016481458552877),(705,70728359116476656340598843),(706,139104396091548),(708,9372026982009156567102),(710,69826371182633),(711,1044962122311393487),(720,117269973957713831009583108),(730,2555858464789129534723152861593606),(732,28683385864705849121587569990635462796985623429124),(742,927837191622869129),(747,127008828154002),(748,112161730027669),(751,1144052859925217364),(752,1878133001713328188),(754,1396185709312098329),(755,2089281327771039405301756061679620),(761,16712016091),(765,1657386792662171695),(766,69288098611139856248755288850772918276),(767,1135009369202589759),(772,210015244501023),(784,3080313),(789,1540282755446382617),(794,15503745202),(807,38387564232380473602957353),(808,1148544913472348346),(809,38387453497865138430525490),(810,1148548761763143839),(812,129207784456351),(826,2089303612203088261587729672962052),(827,1071984270166810819),(828,14499438098204019703812),(829,188186834760201105790816354310),(830,14647012050793696116740),(831,14794586003383372529668),(832,1765472632016846924),(833,14794631044877875544068),(834,15089787958356128956422),(835,11216124833512066236456),(836,572015983461122086),(837,70730351788226114873671831),(839,3547457),(840,1135043461243666541),(842,4685914395319967637529),(844,210015244574767),(845,195721459228708),(846,14499483139698522718212),(847,14610163604140780027908),(849,14942204997467551956996),(850,126034132481866612198375459),(851,14351918195407746891782),(853,14610172612439680614406),(854,126034501461787381667807268),(855,8892402629444485013660),(857,233103042428978),(859,3252501),(861,3252503),(863,126039814934830806989652042),(864,3449113),(866,3186971),(867,3219739),(870,231453774987314),(876,127008828022930),(880,423386199232045081),(882,1071985919501590743),(883,3481897),(884,3547433),(885,3186987),(886,77078319276469874232901822),(889,16980582641),(893,71939646596718677342011417),(895,3449143),(898,3547447),(899,3416379),(900,1153061707239088287),(901,3416411),(903,106663500726277),(908,255039224581416696507137130500),(909,229254751731762),(910,3219787),(913,139104396075212),(914,1040455773166559378),(915,140204713124076),(917,3187015),(922,3187019),(925,106663500726289),(929,3383639),(931,3449173),(932,3449175),(935,572013783364026447),(937,572019282264178729),(939,1153061707037761695),(940,2292105426830165765949484571869188),(941,1396182409099395094),(943,210562785607712),(945,3514721),(946,999919527356784787),(948,1720444884228071518),(949,3449189),(950,1441211807900737568),(951,1612349146651091011),(952,4169459615997910335529),(954,1441196415140692016),(957,1441214006924009504),(958,3416427),(960,3481963),(962,945879890288464348213743673400),(963,115465033918152339079446559),(964,927837191354384408),(965,63473212942080005790860637184259653638),(970,3481969),(976,1135020367473262716),(977,106663500726356),(978,963883581633183830),(979,8892375605649576845480),(982,9298240005711365873700),(983,1603340847884378153),(987,42706621968369845023650999375186198690),(988,1540300897656692758),(990,1720444883825385534),(991,1085496718316552407),(994,1139522867857563796),(995,1148547113099509926),(1002,1441184869328953369),(1004,8781708649257691111597),(1006,74961592156877316515283064),(1007,783718155256275081),(1011,188022595969094),(1013,117572721930475793989894150),(1017,4685896366076507537434),(1019,1441214007192543273),(1023,136355616989403),(1025,1044953874094899336),(1027,2194800032385321308686015562851482927395126465505192361988),(1029,136904701313177),(1031,9187325323305381281940),(1033,828760199246659732),(1034,1032550203062307902871061282857),(1038,208915598770235),(1040,16913186902),(1042,68727597793340),(1044,8560081976655523119257),(1046,11275534393),(1048,846777896559509652),(1050,1148548761762881695),(1052,1071984270166769859),(1054,66527634800690),(1056,15772180658),(1058,1657386792662163497),(1064,1071983718196175017),(1066,195720318345284),(1070,981897980142665818),(1072,175930249535513),(1076,153933305790472),(1078,1080966173539803194),(1080,68726389317673),(1082,1121527164602957990),(1149,9372026982006338297924),(1150,544997681479884825),(1152,1711506412570886269),(1153,14462598659850004201478),(1154,1582191371073917402547305542893572),(1156,136904701624535),(1157,210015244632123),(1158,139654620708927),(1159,140203504918735),(1160,139104127639708),(1161,3137657),(1163,3383607),(1164,139100771663935),(1165,544992183921819689),(1167,93698613965590548877656120),(1168,14351864145614343290884),(1169,1612350796187099174),(1170,207265123156027),(1171,15772475570),(1172,130307899932843),(1173,11437445230550160130089),(1176,122060489056403),(1177,1148548761293119647),(1178,3481959),(1179,1117005968963780728),(1180,33249408106538926386593830),(1182,1058450378587398298),(1185,140754468577483),(1186,312065679066223935090925751085565073285723631648899078),(1187,1630363545428901930),(1188,9335110950575504957593),(1190,572025879401316411),(1191,1630371791967707210),(1192,1630365194897940522),(1196,195720318345252),(1197,3383655),(1199,15385584476995955048555),(1201,1040455773166313638),(1203,3137879),(1206,435580206647270394557213524506863172894724),(1207,3088681),(1209,1148538315932745878),(1211,3088743),(1212,544996034964373574),(1213,3383679),(1214,3137913),(1215,4686017992406457630776),(1216,136904768684201),(1217,3416405),(1218,25703686200),(1219,1071985919434211494),(1220,9408974521053518610622),(1221,1544804495136325654),(1222,986406529182982294),(1223,210015244476475),(1224,1630372891680661546),(1226,210021687222334),(1227,3416445),(1228,544987785875390520),(1231,186922815889413),(1232,4685981960860928294960),(1234,13893099706),(1235,572023679438274616),(1237,104466222637210),(1238,210015244378174),(1239,139652943569070),(1240,16711876777),(1241,21542936632),(1242,25636626526),(1243,3088705),(1244,3449209),(1247,13208440772759499882534),(1248,66527030706212),(1250,3514649),(1251,208915598811195),(1252,3416421),(1253,572023680512278584),(1254,4464535452036943626296),(1255,18858582072),(1256,1720568580225490976),(1258,15436062822),(1259,69827109437502),(1260,1071984270166999255),(1261,1153061707843354831),(1263,25636626519),(1264,210015244443710),(1265,1612358493171146790),(1266,4464553466435654344760),(1267,196819494158374),(1268,196819964190790),(1273,3449129),(1274,1720444883556876367),(1276,1153061708514443471),(1278,136904768675993),(1280,23892639749),(1284,229256563925051),(1285,17181909145),(1286,1071984270165958695),(1287,25636626542),(1288,11806416140821370101792),(1289,210015244443707),(1291,2973817),(1293,11806488197316097679385),(1295,544982289659494420),(1296,15385080012813586153514),(1299,127008022667414),(1300,14698406047),(1303,1925283),(1304,139100771614868),(1310,14315015698961427202052),(1311,1148557009375559868),(1312,1441185969377484837),(1313,139654017310878),(1314,195720317820963),(1315,23019380823),(1316,122060220710935),(1317,17181941947),(1319,175925618933791),(1320,14351958748145626693636),(1321,4685968424769855832102),(1322,195720653922372),(1323,1396185707231625238),(1326,25233924121),(1327,1720444884228071511),(1328,1612358492768493606),(1331,195720251088973),(1332,1139547611097522360),(1333,66527702081572),(1334,9408924972110828789918),(1335,16711868585),(1336,421970241644703555866608625085242981531652),(1337,13209012797536503578694),(1338,16980082797),(1340,1769938845497073698),(1344,10330361346455935025160),(1345,9335119983615162040478),(1347,1612349146651181097),(1350,11806488197316097802265),(1351,140202431144138),(1352,544994935116857380),(1353,1657386792662171689),(1354,66527702040612),(1355,1825627337712186578192717114900484),(1356,140754200363177),(1357,16980475965),(1358,4464535452037144838166),(1359,1540282755446358041),(1360,13208364209366475989071),(1361,10920981429183024775176),(1363,3615985224646304161817),(1365,227055728476210),(1367,196819964190755),(1368,9408839380075791401135),(1369,3449191),(1374,25301082206),(1375,8523817054),(1377,1720444884228038750),(1378,15772475579),(1379,140754200223897),(1380,131406539481295),(1381,1892515),(1382,1612350796187099206),(1384,128658297020563),(1386,4685981961960506916923),(1388,76473229060259465408258235),(1389,999917328065085586),(1391,9335124487216131555484),(1393,1851579),(1395,16913399920),(1396,1851539),(1398,3023169),(1400,13691756731),(1401,31133455808773400576704534),(1404,1153061708111864030),(1407,89620667891861),(1408,25636626523),(1410,8523817070),(1413,188574767890526),(1415,1657386792527724585),(1417,1148557009912447198),(1418,25301082222),(1419,14351972229807048187922),(1423,210015244501051),(1424,15705358435),(1426,873787397950333011),(1427,1148554810351902895),(1428,122060489089183),(1429,1612347497383321641),(1430,1441211808303480877),(1431,8781695141206715383966),(1432,1396148323836379174),(1433,1148545463832141990),(1434,170431215001641),(1436,132506654990502),(1438,12617996332616565530703),(1439,8744810636617775857818),(1441,131957302050973),(1442,1414200106009714714),(1445,25692736024507482068238342),(1446,196819964190758),(1447,119852606586963),(1448,1148548761561784510),(1450,1080994218401947820),(1451,1058450378654703779),(1452,1720444883825385566),(1453,132507057873052),(1454,1148547113099706558),(1455,563016481123041336),(1457,1724930340168548377),(1458,1396233542430261307),(1459,131957099831405),(1461,128650444644436),(1462,1540282755446104089),(1463,8670825501939333480623),(1464,1396146674166276143),(1466,484583194241461855984582593814504256094212),(1467,14630756436),(1470,25636626463),(1471,1396176911138701359),(1472,1067481769782395051),(1474,8892402629447102578844),(1475,8670956106328527184019),(1477,963872583362273338),(1478,3568288024780407063678496407207455066809221124),(1479,572023679236948024),(1481,1053937981793312933),(1482,195720318378052),(1483,9298212981914779746415),(1484,124834799207891881519792151),(1489,13355951675504417628234),(1490,7342861222606044955649991049494602),(1491,1144042956669296749),(1492,128657491206250),(1493,972895730032459922),(1496,170432825466915),(1499,539799590273130441112164728978),(1500,92369178271801),(1503,11806479191216354689072),(1504,1044957723593662600),(1505,14094393464880010092638),(1506,1396149973305196582),(1507,139652608213087),(1508,119861129764959),(1509,1414163272303001642),(1510,1148549311249539162),(1511,119861129502804),(1512,15435849812),(1513,140754468577477),(1514,51509674140279809521464314950339133444),(1515,1603340298128564265),(1516,140203772371028),(1517,1053904442661593172),(1518,23623090193),(1520,1076488967493869762),(1521,113261375897684),(1522,1396185707433099286),(1524,3137857),(1525,12212086874558538317828),(1527,986399381552259228),(1528,2679109),(1529,11806461204855593074729),(1531,1878054926790713394),(1532,1878059874593038386),(1533,628946084140266739667064602770),(1534,60154788164160925385088920266708992066),(1535,2515296122368746694291070814126084),(1536,16711491737),(1537,14351949740946371952644),(1538,1769961385753706500),(1539,14094393438487771480158),(1540,1720444884228071483),(1541,1085496718383702214),(1542,1720444883825049647),(1543,202317723713613),(1544,1441214007326613529),(1546,846779545692692634),(1547,1540282755446382614),(1548,1896074272699867186),(1550,140754200354969),(1551,128657222557782),(1552,140754200355031),(1554,210473382429295761660389146628),(1555,13356519129057466269770),(1556,136355146301539),(1557,1333096278779002897),(1558,139652339056723),(1559,14499523693536048365572),(1560,1540300897388240918),(1562,1085498367583994071),(1563,1058467972921122988),(1565,9150639029325103300719),(1566,9371819791137262174334),(1567,127008827957394),(1569,1785981),(1571,138552827412563),(1575,193520355352608),(1576,14698496159),(1579,1765458338164301890),(1580,1540282755446382662),(1581,1085498917339250839),(1582,279798931323641768027426439172),(1584,1144027566728003710),(1585,1144050659156230239),(1587,1612349146650714147),(1588,767592345487607837058130231352),(1589,1441185969377509401),(1590,1441185968840581145),(1591,8781690634858913095846),(1592,486442641329258546),(1595,1720444884228071486),(1598,1720444884227596335),(1599,202317723713553),(1602,572019282264440900),(1603,68623058633117540774133881577303752708),(1605,17114833137),(1606,1657393389933035568),(1607,118478825850722435089956870),(1608,8892389116999288766630),(1610,1396146674166259734),(1611,1148547113166889175),(1612,968380583385440407),(1613,106663500726363),(1614,122060489056415),(1615,188180185631299740482142339076),(1618,4464621033075992297528),(1620,170980635459634),(1625,111232612894837719274242095),(1626,6936777505368203034770),(1629,136904701566999),(1630,93701049016884614824083494),(1632,3137899),(1633,105015844126875),(1634,581901641568073349944506171554),(1635,122060220342422),(1636,1724175665335251888982071854546948),(1639,1153061708111863998),(1640,15503605923),(1641,1751954682080706564),(1643,1747420847360221218),(1645,66527634685988),(1647,1144052858179518559),(1648,139100973129898),(1649,16912957498),(1651,196819494387719),(1652,139650460008511),(1653,1044962122311188519),(1654,29621892683356498305630233),(1656,9187325323304844361874),(1659,117660227100730),(1660,128658296299604),(1661,131955757547603),(1663,13135216819544397938756),(1666,1400681610680279065),(1673,139654889193557),(1674,17047715966),(1676,106663500800151),(1678,1720477320760639572),(1679,16913465464),(1683,138555109081173),(1684,13135225826743652696132),(1690,229256563843149),(1691,1080992568865448047),(1692,15704498282),(1698,13577366650333441122352),(1699,14094366432287129591914),(1700,14130485216627722174506),(1701,16913350762),(1703,138553900974165),(1705,16913317990),(1709,70730646706396580033298491),(1711,4259929638372363518329334689455885696635027460),(1715,140204713058539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2454559 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c20a5cc8b11bd 0x133c30e87ab1916 0x12407c814b055e 0x322c46440f9818a) (w 0x239a07cc0c501f2 0x31606280f91916 0x3e62ed8835126d 0x59c05887930265)) (q (w 0xa2c15f88870902 0x1dc4275889b0316 0x21ac41d88050ab2 0xbfc13b8593099e) (w 0x238416c80b1917a 0x4320a5c8bd0836 0x125c0b183170902 0x201431b80b1053a))) (q (q (w 0x1d8416488bd1076 0x1d543a489350d1e 0x27244c1814b0ea2 0xf8c05088e11196) (w 0x17a42ae869c8163 0x4b414e8c5d1206 0x2e4c48c410d8b26 0x26c1388cb517aa)) (q (w 0x1dbc0868675023a 0x164c566829d155e 0xb7444d82ff04ee 0x1d343b9879105b2) (w 0x20ec40280b10dfa 0x106c47088e910d6 0x3e41f188cb117a 0x12406280a10bc6)))) (q (q (q (w 0xeea058c0310042 0x52405c828b032a 0x221c44d827705fe 0x2c415482ad0556) (w 0x8401885e301f2 0x2c602480c50142 0x3b6333875701d9 0x31405080b111de)) (q (w 0x12602480210062 0x252058c10512d9 0x196c4ed80210eae 0x25602486730062) (w 0x31602485e30126 0x353c061818f1a95 0x208402480c5019a 0x323c29d40c58092))) (q (q (w 0x294419282d9129e 0x14c51e816d0e7a 0x120c49883bb0d3a 0x15842648b9505ea) (w 0x214c3f6845b036a 0xf8c45c88bf1046 0x27243be8743019b 0x188402d87ab0f52)) (q (w 0xc2c45f82d1055e 0x43601885bf0cc6 0x13741d287df1111 0x2ce41c184150df6) (w 0x16fc1b087ff14da 0x64a0a5c7a10616 0x1a8c36b826f030e 0x2dc417c833e82db))))) (q (q (q (q (w 0x1a0c481870d02da 0x27045ca8211180a 0x299c1f180870296 0xd543d082af05b2) (w 0x272420d830b10de 0x1a3c3d48743122e 0x1eac4c1899f0f6a 0xb24010847f0c32)) (q (w 0xc42df8663065a 0x4340618d4b021a 0x1244108049012a 0x33204ac0490126) (w 0xa140da82d10256 0x1df44e482af08b6 0x18843d487430f56 0x20a444e40cd8062))) (q (q (w 0x197c2c885f7150e 0x3840bf80dd0cc6 0x5c17282e905fa 0x1e840db8115065a) (w 0x9dc59080210062 0x8242b28a9481bb 0xc2c043833f171a 0x84c06e85c50cc6)) (q (w 0xb64533829d0d4e 0xc443788eb0246 0x2c8420d82c915ce 0x1ec449a89c91a9e) (w 0x260c4cf87b50d1e 0x1ea43a1802f0f56 0x33423f82af0c3a 0x1240628ae7003e)))) (q (q (q (w 0x24c0248821012a 0x1bb4331401f8092 0x12400f8d1e8127 0x1d40678c94803f) (w 0x12634f8a3d0cfa 0xef427c87d90f6d 0x1364196865b012e 0x2f8a03acb5d0b92)) (q (w 0xc40108835121e 0xb440f68be2812b 0x8401880950b9e 0x845418642812b) (w 0x198c487803115b2 0x25e0188835003e 0x1ec61b8281170d 0x31606c8115127a))) (q (q (w 0x17f45a640cd81ea 0x48c16c873b098e 0x106c00880150026 0x3763b78983133e) (w 0x8403a80cd018a 0x37407a40c58062 0x24d43a180c5065a 0x18643d587b10f52)) (q (w 0x254018802100ea 0x7c04b85cf0b22 0xac0f687a480eb 0x243c03a87a5065a) (w 0x1d600f80210062 0x7b4010802b0145 0xae03a8031003e 0xcb403a80210145)))))) (q (q (q (q (q (w 0xae00f890f0056 0x24dc06c832d032d 0xac2444075921e 0xb2a015c01f0042) (w 0x19fc02486cb0212 0x12613682a1019e 0xd4c260836f0eb1 0x70402484cb06c6)) (q (w 0x21c383841b08fa 0x237c18682af1306 0x260c4cf885f114e 0x1aac38e810a8093) (w 0x25618683151206 0x6b427a800518b1 0x1ecc04a8bc50312 0x1eac4c1899f122e))) (q (q (w 0x18643d487430246 0x14fc32c4005855e 0x84514832e812f 0x622051c2890056) (w 0x22dc5ec84f706ea 0x1fb442988231142 0x1ec449a85c90b22 0x9c453840c58c32)) (q (w 0x1dbc5a680950e32 0x1eac42788a70246 0x245c3d889350f66 0x18643d4874305b2) (w 0x15bc5f540958836 0x3364cf81330766 0x12206cc1d711bd 0x36403881a7019a)))) (q (q (q (w 0x21c00288df08fa 0xabc1868b310346 0x1a3c48b87b10f2a 0x1ea43a182d90f6a) (w 0x267c04a826d0836 0x116c30c87ab1306 0x30c00685910a5e 0x28c2e4802b018a)) (q (w 0x1600f803105be 0x25a024c16908c5 0x7cc628407189b2 0xc34634853f071a) (w 0x1c400688a3055e 0xb7c30c87a9122e 0x7c01580210f4a 0x7c48780050062))) (q (q (w 0x1ea448b82d2800b 0x143c0cd8ce30c42 0x196c18586730a36 0xc45ae85c909b2) (w 0x36002802b003e 0x228418682f10755 0x3092038c8bf040e 0x6b448186c7058a)) (q (w 0x2cc40d180870542 0x48c16c826d061a 0x1d0c347899f005e 0x1ed44c18707122e) (w 0x106c30e87ab0f52 0x354c0388ce3055e 0x167c07940719042 0x116c0068070812b))))) (q (q (q (q (w 0x14015801f0a5e 0x136404b8936800b 0xc400280a10042 0x7c487801f0056) (w 0x24c464e8418800b 0x3600280210062 0x119200fc0110831 0xe24015c98d029e)) (q (w 0xc40af85db003e 0x1c6010800516a2 0x25cc08985090e49 0x7c038868b08ca) (w 0xc40af85db001a 0x36010800516a2 0x8400f8b290126 0x25e2038c031000a))) (q (q (w 0x16441b68d531642 0x2ca40068b5100e2 0xc40028021003e 0xc4010801f0056) (w 0x35c663400d800a 0x151c3b2803c8057 0xdf4038c659145e 0x2a3c1df80708127)) (q (w 0x145a88021003e 0x7c514800d0062 0x3600280310042 0x25cc06a80e50155) (w 0x24c406d401f8716 0x20c328801f803e 0xc4006838b12e6 0x2b4456d4097800a)))) (q (q (q (w 0x1401883810143 0x25e04b800d0106 0x25c564832f16a1 0x1401880830042) (w 0x36006890f001a 0x25e56489a516a1 0x3e2051c38b0fb9 0x28e03a80a30702)) (q (w 0x24da02ec32d00b9 0x25cc02e80a1003e 0xc407680750146 0x349c00680050042) (w 0x25ca00fc00d117a 0x176c015838506b2 0x24dc5948b5102be 0x3401880050042))) (q (q (w 0x7c0028031012e 0x24dc5148b50803f 0x2d42015c9370126 0x2a3c0aa83bf00e2) (w 0xc449b802b12e6 0x7c00680050042 0x22f4693801f121e 0x147c0244005801a)) (q (w 0xcca006c0130b9a 0x7e01880050cca 0x19a42e983790019 0x84018865f0cc6) (w 0xcba006c005016e 0x34002814d0042 0x340188654801b 0x1262c188be8057))))))) (q (q (q (q (q (q (w 0x85423f821f1111 0x1bf42008ce31042 0x2dc62883ad0d7e 0x14334800d029a) (w 0x7e0158591003e 0x197a015c5211531 0x34018801f1652 0x1405b80311212)) (q (w 0x2d746618464801b 0x8401880b7001a 0x1eaa002c005029a 0xa7a006c61b0bc2) (w 0x180200fc71b141a 0x221a010c57d042e 0x12445d4031855a 0x23ac48987688093))) (q (q (w 0x23ba02ec8f911ea 0x292a038c8f3157e 0x24e00280758ce2 0x25e30c897d1785) (w 0x2512050c8ed11d2 0x1ed448b868f0902 0xd8c09f87ab0f52 0x23ec458861906ca)) (q (w 0x14460884310e6 0x122c04b85590992 0xd8c1f28a96812f 0x138c12d8ad506ca) (w 0x22b42ca8c851342 0x21ac45e88f7121a 0x116c2ac8097100a 0x24c002848b0142)))) (q (q (q (w 0x1c4245800500ba 0xa8202ec48b000a 0x141a038c139026e 0x352458f40938b2a) (w 0x2860ad8ce8812f 0x1dec60884910d55 0x125c4e2871501d6 0x1b8438186ff0926)) (q (w 0x2840ad88b1043e 0x21cc42186f311e6 0x222c15681670196 0x28e23688da8143) (w 0x2ae12a830f18d9 0x310c061c46d11b1 0x107420d88c2818b 0x12dc00284b8819b))) (q (q (w 0x18644bb89e681b3 0x30e06188be81b7 0x162206ec3990785 0x22ea070c8c10a5a) (w 0x11c447840e588da 0x3ce26b871a81db 0x30a07cc46d117d 0xd2c1bb41099886)) (q (w 0x4362b685a08217 0x222444e8a1b115d 0x4ce1ab8bc48227 0x22c209bc0cd169d) (w 0x30b40a5c88b0dc2 0x1584469414f919e 0x2e9c47c416d91b2 0x61e18c8ce882ff))))) (q (q (q (q (w 0x33609b80cd1165 0xb9c17181511485 0x30b400280cc826f 0x27844b38c588313) (w 0x11fc623418f892a 0x2ec409a82ce832b 0x1a3c2b08575090a 0x253404b86ff0e0e)) (q (w 0x12543e687cb0fa6 0x129c17882ab084e 0x62430781951166 0x311c066845b19ee) (w 0x25e0c385410de6 0x344c24a8b6313c1 0x65610a81871042 0x8540ca847f1111))) (q (q (w 0x229204bc0970802 0x25a0cac8a108da 0x77408440978de6 0x21ea04bc097029a) (w 0x30920cbc47f10c2 0x44c5be82ed135a 0x2ac41f880910de 0x22fc47c8889113a)) (q (w 0x61c38a87cd032e 0x302c1aa81ba8157 0xaac65d8be48227 0x68604b889d11f2) (w 0x57426c85b70a51 0x9b438982f1132e 0x2ac37f81a1032e 0x61c04b89fd19c6)))) (q (q (q (w 0x10204bc519029a 0x302c26c8a2f15d2 0x25c08440ab8a32 0x19a41a88108812f) (w 0x1bcc04b4197800a 0x2db42f24097832e 0x19343e686ff0e92 0xb405541978632)) (q (w 0x65e24a81968157 0x24020d0c14d0211 0x7e44cb85570156 0x129c17884950f96) (w 0x61c410847f1182 0x29a4084814d19c6 0x2ae04b81310582 0x5ac66f836d0225))) (q (q (w 0x338c05588f9188e 0x14640988109029a 0x114404b82c114d2 0x25e04b85191302) (w 0x2cba055c4711185 0x137436c85d700fe 0x22c441683f88227 0x61c47c88cf1116)) (q (w 0x5ae0a688da8263 0x4c6458826d0261 0x69e42d800510e5 0x316a0dac14b119d) (w 0x6de5138c3501ae 0xb9c19e85431701 0x184c57881790bb2 0x111c0ab839c82f3)))))) (q (q (q (q (q (w 0x32f413688ae82af 0xf601e87a48383 0x30c20e9c4511005 0x74a0eac0cb148e) (w 0x5400880410076 0x200a0e9c5250026 0x44020803b0a4a 0x4ea01dc013002a)) (q (w 0x754020cc61000a 0x1e8c01d84570f12 0x1e9400980150022 0x545d5403b83a6) (w 0x4ee22880110026 0x1d2421e84c704d1 0x1c3c324874f0f9a 0x4c00880150e76))) (q (q (w 0x4ec3d2876f092a 0x540088b2483a7 0x75e09d87a50026 0x1f340eb8ab303a5) (w 0x1e9463084950c92 0x147c01f413b8276 0xfc09d80f4807f 0x4400980150076)) (q (w 0x318401f80f50b36 0x4400a803b003a 0x4464d401d8026 0x1442e8013002a) (w 0x1274585401d803a 0x186449b403b8f72 0x2444321403f803a 0x122c24a803c81eb)))) (q (q (q (w 0x540098011157a 0x543d18041007e 0x71a008c0130022 0x2edc67040139782) (w 0xf605188c0802b 0x230201fc911085d 0xbfc00a404188da 0xcdc4d5401584ee)) (q (w 0x46e13b811b067a 0x46c040803f03f5 0xa2c0bd82190cca 0x2f40a680b9002a) (w 0x9dc17f82c3051a 0xf0205cc2ff0c82 0x2d0c19b8555010a 0x6c0be815100c6))) (q (q (w 0x33841738137002a 0xbfc11284e70332 0x5e430a401584ee 0x54678806300c2) (w 0x199413b82ff0582 0x292c0a6842f0cd6 0x2d0c49482e6802b 0x5414680bf0232)) (q (w 0x2e413b82ff085e 0x224200aca4b0cd6 0x1943e240618ea6 0x5c13b82ff101e) (w 0x8742174065802a 0x2fc01f83d6817f 0x19408c80bb05ce 0x5400b80b905fe))))) (q (q (q (q (w 0x102432f401584ee 0x22ea01fc9a50cba 0x8f4326406597b6 0x12cc00840b98c92) (w 0xc5c15040bf896a 0xd2c21840c7818e 0x1ee208dc679185e 0xd3a09bc1c912ce)) (q (w 0xebc083413b883a 0x41e13782710cfa 0x2e120a8c26d1145 0x1364648417989b2) (w 0x170c2e0801082f7 0x1fc03e8010838f 0x4fc46a407b80f6 0x1654477407d91a6))) (q (q (w 0x9e413d8bfa80ff 0x9fc66241c98c26 0x113a0e9c4d90022 0x163c1ce41d7870a) (w 0x11340ab844883bb 0x7a62688bf682af 0x7ae2d883230c95 0x1ea0f6c1f71829)) (q (w 0x6d20f8c53f1262 0x6d640580a9002a 0x6d40f9c0b70145 0xb0405488cf0836) (w 0x15440580a0836b 0x233c20d81b5178e 0x15646082c10152 0x6d61368ca91789)))) (q (q (q (w 0x17a20fcc27705cd 0x18ba0fdc59d07ce 0x7cc46042078cde 0x16ec2de801083e7) (w 0x18c4292866e8413 0x2a45b242118c66 0x21ec608888f0582 0x230445083130802)) (q (w 0xe143f388b28427 0x2ee05d807a842b 0x85e13c827b00f5 0x297a009c0130891) (w 0x262c54f40a7814e 0x31b210cc0cb0562 0x86e189898f17d2 0xe14484840902ad))) (q (q (w 0x2a9a0abc4510a3e 0x87645088b319f2 0x196a110c2c10519 0x1ea111c65d02b2) (w 0x107445b40ad815a 0xc340da422591a2 0x56401f80d8845b 0x258a11bcccf15f2)) (q (w 0x174400842438366 0x12cc4fc42458b9e 0x7d60fa888a848f 0x2f8404085d704fd) (w 0x20e2040c4030bba 0x44c06e42498712 0xa4a040c0810cee 0x2d0c11386410c4e)))))))) (q (q (q (q (q (q (q (w 0x141ec80810b16 0x3342040c6f3016e 0xe7c1db807b0392 0x20437980b7000a) (w 0x231c0ea88828103 0x2fbc66880b681bb 0x44e040800502b6 0x2fbc089863500f5)) (q (w 0x20405b800502b6 0x18c5a1839e8103 0x12e2040c6f30102 0x33ec34a411388aa) (w 0x23cc45588c9110a 0xf74610811284ab 0x162c0158c5107be 0x1bcc05b800516aa))) (q (q (w 0x18f432082270666 0x138c06e88b88227 0x3740c7806084af 0x233c0c480a080c3) (w 0xdb4070825500c2 0x2dc28f80ef063e 0x56c0c384c50de6 0x382050c04b000a)) (q (w 0x9540a7836d00c2 0x61c26280ef02d2 0x464232848b0096 0x1894314881302a6) (w 0x2ba400b815b0142 0x44c00280190392 0x5e37980b70102 0x372030cc771a8d)))) (q (q (q (w 0x61c10982570ab2 0x21e40ea88a28143 0x1c1c5a288a101bb 0x282070c0610f96) (w 0x1f3437f8469075a 0x95403087d30d1e 0xb040548ae9098a 0x2040c3801700aa)) (q (w 0x140ad86f3016e 0x384175822080c3 0x95403080ff014a 0x5c16080550152) (w 0x2ba40e484c5030e 0x140ad80810032 0x2da00bc6f3016e 0x221200bc0170802))) (q (q (w 0x19bc54c401982ce 0x1860ab89d880ab 0x81a040c09700a9 0x14ac1608017000a) (w 0x1ca423980528143 0x35606a8c3e814b 0x386002847111a9 0x2352077c00511a9)) (q (w 0x3fe20080b701ca 0x10cc24680ef0451 0x44e21684e881df 0x174224414f8c16) (w 0x2d202ec38508a6 0x128a05ac0110b96 0x106c4e641538836 0x2d614380b482af))))) (q (q (q (q (w 0x22220adc66f1839 0x22bc466889d0432 0x210403d416991f2 0x2ddc45f418f95d2) (w 0x7560b388888393 0x7605f87090039 0x2622103c31911f1 0x122109c3090b22)) (q (w 0x12645b88a100ca 0x1ea04dc09b00f5 0x44403d4117822e 0x4460028bcc80f7) (w 0x1e20bcc5b702f1 0x6c0e94079892a 0x7ee26381fa83a7 0xd7210cc6371201))) (q (q (w 0xd42dc42218c6e 0x956332865c8453 0x2c4353810d161d 0x2c612e8a4f020a) (w 0x168c12bc31b0c95 0x98669a8d5e84bf 0x12c28f83850025 0x652009c4511362)) (q (w 0x85c30a404b816e 0x37428f8060832b 0x22c4025801709b2 0x22940258401000a) (w 0x12e450846d19c6 0x1822030c0b3046d 0x16bc55040dd8942 0x11dc0b6423793ea)))) (q (q (q (w 0x2dc0844265816e 0x9e62b088b884d3 0x1e1a13dc561118d 0x15d406f427d894a) (w 0x3540ee427f8ac2 0x356226844901ae 0x2372079c26f01e5 0x12a400841dd8ac2)) (q (w 0x11c40b64281895a 0xa2604b8690850b 0x5fc142c0050509 0xa1631b82848527) (w 0x1342b088330f15 0x2d9c2f1849b04fe 0xc9c4d6864d0ae6 0x13cc30e87a9122e))) (q (q (w 0xa6e19a826d0642 0x25ec31b89df0525 0x24ca162c6210f52 0x122c64e42c78b7e) (w 0x5fc23889b502da 0x1ea44bd8b67058e 0x18dc162827b0c42 0xabc14d829282db)) (q (w 0x18dc31087a912f6 0x1d6c1c58a488537 0x9fc115823b0022 0x192c4d6827b0916) (w 0x277c5be89b500b6 0x5b4142817f0632 0x1ea44bd89170536 0x18dc15785730c42)))))) (q (q (q (q (q (w 0x5b65b386370512 0x91c00e417f83ba 0x9fa00ec669164e 0x15cc03b8b7d090a) (w 0x18643d4897b0d32 0x5fe31b829302fe 0x5fc348816d04c9 0x8b20b6c2790c6e)) (q (w 0x108c676417f834a 0x14041c4819483bb 0x23c44c888ea832b 0x8ee0a6804a845b) (w 0x196c32e832b017d 0x11a40168116848f 0xc1414183b90af6 0x1a9c3f5849e805b))) (q (q (w 0x2ec056426581ba 0xc2c4ca81f0815b 0x239205dc02d0506 0x7c647982510a3e) (w 0x238c478859311d5 0x9ee23888d084f3 0x164c13fc8e5000a 0xa0e28f82791a6e)) (q (w 0xa0c47680051751 0xa0e28f82791a6e 0x34dc47980e104f1 0x2ea2070c2830a3e) (w 0x239213dc27b0b26 0x19445b425184a2 0xa0e2c98d5a80cb 0x226446a841d02fd)))) (q (q (q (w 0x11b446842838506 0x19432082eb0506 0x12c00b852b105a 0x3842c88665048e) (w 0x2b1c28f8b2103e2 0x1960f880e10cca 0x36412a80151349 0x19941118b1300ca)) (q (w 0x1960f8859101c2 0x196032851f1a6d 0x38646a859511a5 0x5c070846d07b5) (w 0x7c62ca8d4b01c3 0x23c2141c47f07b5 0x3860f8828301c2 0x107446f84cf02fd))) (q (q (w 0x36422188bb0a2a 0xcbc01f88990496 0xaa400a82c10096 0x954111862d0c5e) (w 0x1446a86651626 0x164403288e701da 0x384479800511aa 0x944002827a81db)) (q (w 0x3620bfc0ed01c2 0x88c00a803f08a2 0x199431685911626 0x9440bf806504f2) (w 0x4c01fc0e101da 0x1941e940ed8586 0x1408440ed81da 0x100400a814a82ff))))) (q (q (q (q (w 0x3b401f80e1178e 0xe945e9836a8297 0xff426e81b9039e 0x10142c78b33049e) (w 0x56431780d9010a 0x56658982550cca 0xfc07681090296 0x3840c4859100ca)) (q (w 0x5c47c414b81da 0x3840a581cf800a 0x11c40b581308297 0x194337862d08ae) (w 0x52c31b80ed01c2 0x5ae0028c428263 0x4c609881f18296 0x18dc09881f100a9))) (q (q (w 0x2aa02ac0650296 0x3b407088cf000a 0x56446640ab80aa 0x164402a88cf0156) (w 0x3b401f80e100ca 0x28c23f81ce807f 0x93410b40559182 0x15428f892700cb)) (q (w 0x25c00940ab83e6 0x236410f823a81db 0x32c3e6803b0dfe 0x222410388cd0c96) (w 0x283c50487ca8077 0x2ac01d814d0096 0xec49380e08077 0x10040328c2108be)))) (q (q (q (w 0x2ac05b814d0a3e 0x135201dc1090cde 0xc92032c679185e 0x80c096853b0b2e) (w 0x24240873d1992 0x132454a827304ea 0x1e543d5877d0ab2 0x3861b186190f62)) (q (w 0x222c0c9831111f9 0x166402e81df1206 0xc945fe8ba50a76 0x23dc22d88731086) (w 0x23b426488f30ab2 0x103c04c405d86c6 0x1b4439e805c8133 0x210c0328c030012))) (q (q (w 0x10841b188ed101a 0x2144140846280bb 0x23942c883ad070a 0x248c4a8853b113e) (w 0x1740b78171031a 0x38441e81890132 0x27243be89351a52 0x2a543d587b10f52)) (q (w 0x23042ac84c90c32 0x210c22d810311da 0x23dc4798873101a 0x1d445886370ce2) (w 0x13341398aaa80bb 0x17602e80a280cb 0x1161b38bf10089 0x17668a805d1181))))))) (q (q (q (q (q (q (w 0x1d662880d908c5 0x20aa051c5a7150d 0x201448240d9800a 0x31440e940e19076) (w 0x185410b8131877e 0x148402a84d9050e 0xf405580b7029a 0x15626c87be807b)) (q (w 0x67c4f383f506ed 0x190c43740ab98ce 0x155c28d88670ad6 0x146c58788668297) (w 0x24430f87b10f2a 0x26dc205414b8296 0x52e0a582eb0c36 0xaac0a5851f10d5))) (q (q (w 0x8411f82628297 0x5ea010c54f0c02 0x1ec437381cb0336 0x23c04581598c36) (w 0x1bcc43582b90296 0x31fc02b81ca82df 0x1ec43ca86e700af 0x23c04582b90c36)) (q (w 0x5bc433814b09b2 0x1a3c186834482f7 0x190c2ab85f10f32 0x213c047808d0122) (w 0x1e5402b4193802a 0x22c38a871713e6 0x15e0a584d9011e 0x15c20582eb0325)))) (q (q (q (w 0x5ec435816f10ce 0x25bc61540578556 0x2b8c427416f8c36 0x17c43c88997138e) (w 0x24404b88670ad6 0x15c43784d9011e 0x22c0a5815882f7 0x23c0bd886b0572)) (q (w 0x52c64688668297 0x24407d87b10f2a 0x21ac02b886f011e 0x4ec0d3405782f6) (w 0x214c0d182970632 0x1ed4373868f0396 0x22c26486190f62 0x1a402b80df011e))) (q (q (w 0x1b4028806b009a 0x21aa09dc2b9009e 0x17b20a5c13b0802 0x23c04881598ab2) (w 0x1e4c3608a8082f7 0x211c057808b011a 0xfc0bd414b8296 0x13403480df0bc6)) (q (w 0x13c036805100d6 0x5ec04b886682f7 0x21ac02b814b02f7 0x1e540bd414b8276) (w 0xaa4175840b0e2e 0x21ac0a5828f0522 0x211a0a5c0570276 0x5ee154880b056e))))) (q (q (q (q (w 0x1bcc433803f02b1 0x27243c9869b10de 0x24461586e313e6 0x13403480df011e) (w 0x13c036805100d6 0x15c0a5818b02f6 0x62c15c816e81bf 0x37e06f886b0296)) (q (w 0xc3463f8aed0689 0x219c01f808f011a 0x213c09d886b012e 0xaac06f805704ee) (w 0x37e0d281ca80af 0x214c05b847710b5 0x11c40d3413b80ae 0x31fc17087928297))) (q (q (w 0x1bcc433859b02b3 0x15c285813b10de 0x13c036804d00a2 0x219a0b7c06900d6) (w 0x15c28586f302b2 0x13c036804d00a2 0x4ec437806900d6 0x1bcc1f0803e82b3)) (q (w 0x21bc0b7887302b2 0x11b442d413b8276 0x3ea0acc853016e 0x4ec43586e70f62) (w 0x23c04582b901be 0x13402880570a16 0x1a4035804f00da 0x3aa026c13b10d6)))) (q (q (q (w 0x12540d3404f939e 0x26cc0d14051891a 0x122c5ee4057855e 0x1d8c2f785910cc6) (w 0x1ec43d988730f2a 0x15c30d830b0632 0x219c157808f0122 0x15e18c805680d3)) (q (w 0x11c4245815f10dd 0x1a3c1a2830b17ba 0x2343d987b50ec6 0x21cc03482af011e) (w 0x15e3108057034e 0x21ac02682c11095 0x199454c406980ae 0x21cc0a5886f00d7))) (q (q (w 0x212c02b886b0a42 0x1d7c4f0406d809a 0x146046809100a2 0xc4c02880a910ad) (w 0x21ac0348015109e 0x1b4026884b00ae 0x15c43585210102 0x1b4322804d1096)) (q (w 0x15c0ac886a809b 0x1bcc46b404d809a 0x210403d405191aa 0x15e19682e516ae) (w 0x193405c8299190d 0x305c067897b02a6 0x2bca034c04d0e86 0xdc01a8039098e)))))) (q (q (q (q (q (w 0x1102036c82b0846 0x210c24a80350072 0xb4025407b800a 0x210c01b8035054e) (w 0x20dc4f0830b000a 0x1f344df88331586 0x1d543a489350e0a 0xe424a807b0ea2)) (q (w 0x1ee0028843006e 0x20ec01b803901b5 0x1b6036807b0103 0x19944158471107d) (w 0x242c40f407b800a 0x20fc49a80150f9e 0xdc19c859b13c6 0x20ca045c07b1086))) (q (q (w 0x123c415895f005a 0x1924025830b0916 0x24d43e7890b0c96 0xdc01c84ff0ee6) (w 0xb6379883f098e 0x23605d8b011055 0x1f3c04682a7103d 0xd43bc89350e0a)) (q (w 0x20cc4f38843006e 0x22c41b802d0b4a 0x1ec42180370072 0x1ee30c883a805b) (w 0x13a016c02d0101 0x13e019803502ce 0xc6441b801d1085 0xa94136804b1546)))) (q (q (q (w 0xcc01a82b10546 0x205c38286e9006e 0x1b44138081158e 0x339c3bc881b005a) (w 0x209c040802d09f6 0x20aa00ec4c700da 0x178c337800508e2 0x25c41b402d907e)) (q (w 0xb600e882f005a 0x4c00e8401105d 0xb4379801d105e 0x4e00e882f1842) (w 0x21a2016c0d91085 0xb2019c033006a 0xe42208141092a 0x100440b402d806a))) (q (q (w 0x1af400e882f0066 0x4c01688268067 0x20aa009c0330e86 0xb6411800508da) (w 0x148c1c2845301a9 0x210c01a8a568067 0xdc3d48917005a 0xae4009883b0c36)) (q (w 0x1ea016c0131076 0xcc01740358026 0x7441787a90e86 0xd4016881b1046) (w 0x205c15d804e803b 0x4e009883b003a 0xb3416a81210279 0x113426e8c98803b))))) (q (q (q (q (w 0x114c0db83850f4e 0x148c26c80b4805b 0xd620e883c805f 0x179a01bc26d1159) (w 0x13451e4039809a 0x1b6026869c809f 0x14a03dc04d0d3d 0x1343514053809a)) (q (w 0x4c02680728103 0x4c026868480e7 0x13400986a68117 0x4c02686aa811b) (w 0x4c0268902811f 0x2d600989208123 0x19e205cc0130cf9 0x4c00440bb8026))) (q (q (w 0x3560098c5c8013 0x366026801316e9 0x300a06dc04d1809 0x4c61740df8026) (w 0x486026867481f7 0x201a09dc04d0579 0x19ea09ec04d0026 0x8c20a0c013009a)) (q (w 0x4c080414b809a 0x1343f54101809a 0x4c66941538026 0x134009878a82b3) (w 0x5be0098b4a82bf 0x2ffa0bdc01306e1 0x1341144193809a 0x4c0268c24833f)))) (q (q (q (w 0x69e00983928347 0x33220dbc04d193d 0x16d20e5c013009a 0x4320e7c04d0026) (w 0x13412c410d809a 0x134009810683a7 0x46e009811a820f 0x7c6026801304c1)) (q (w 0x2c602680130161 0x992052c04d0149 0x3820f9c013009a 0x4c034404d809a) (w 0x1a6046804e8027 0x13a070cb99087d 0x80e0b28163162e 0x235a10fca210f21))) (q (q (w 0x232c631848d000a 0x1fe03f88e88447 0x20343fc85a50ff9 0x1fe01f807e8453) (w 0x24d42f5822f14c1 0x3512117c59b0f2a 0x31dc63e8235043e 0x133c2cd822f0f9e)) (q (w 0x8be2cd89d6843f 0x117403680010761 0x18e409582050792 0x298414a861a8003) (w 0x43e08ab31372 0x2442cd8ba3071e 0x8bc0a3808b0e7a 0x244c3b48a17043e))))))))) (q (q (q (q (q (q (q (q (w 0x13dc1f68ba28003 0x1f343e58ab30efa 0x133c2cd834d0c92 0x2292000c0010117) (w 0x82c0a5420599c2 0x1c74048420b868a 0x8be0e98090843f 0x21430a80590729)) (q (w 0x21607788c880b3 0x382077c735009d 0x386307895b0e86 0xb0405481971185) (w 0x1ac01e8c0110fe 0x234a035c52b0212 0x14403588930ea6 0x2fa452741978c2e))) (q (q (w 0x434587423196fa 0x97c08f84bb011a 0x1c443ca897b163e 0x97411883210e2e) (w 0x2f4418411f8556 0xb0c32180f50b02 0x30443fb887f05d6 0x12c1908197023e)) (q (w 0x3140288481002a 0x1ac44986170fea 0x22d2028c8b5007a 0x31637988d908fe) (w 0x144621872711b1 0x47c2bf800a823f 0x19943208c4311b2 0x47e0288c4311b2)))) (q (q (q (w 0xbac3ea8a0b10fd 0x17ac3cc868f0c82 0x47c469803f0ab2 0x310c46c866504ba) (w 0x224c02880c511aa 0x2940ec406b80d6 0x2962c98ba3181e 0x482062c0810df1)) (q (w 0x14035411f853a 0x65e24a848d007a 0x292061c0050185 0x31c43c88781025a) (w 0x296263871b0d66 0x2abc0fd80bb18ad 0x7ee3b9879113d2 0x28415384d919d5))) (q (q (w 0x1f3446c836d0dfe 0x17fc509813700f2 0x148406188f90096 0x2dc07c805080f3) (w 0x32c03c40518186 0x337c0ad888902d2 0x2dc06188cd188e 0xec5378109029a)) (q (w 0x25c028403b8186 0x2904535403b8076 0x26644da4051965a 0x1e61578319130a) (w 0x28619f8139068d 0x245c18b80710681 0x1c63da868f0f52 0x30e0d68315053d))))) (q (q (q (q (w 0xdfc0d98217031d 0x1364291850d0a1e 0x121c03440f98b92 0x1a630e87a90946) (w 0x8e21881290045 0xfdc1f48b3d1949 0x1ea43a187b10f2a 0x32cc06381ce8253)) (q (w 0x2914137829e818f 0x4e63398cce826f 0x7c20a6c3170121 0x235a0adc4c7046e) (w 0x67a0b4c06b055e 0x51c60b418f8996 0x1e5442241438286 0x174c1c18516833f))) (q (q (w 0x1ebc0be81d111a2 0x6f44498199040a 0x7fc518814909ce 0x720a4c8a504ee) (w 0xc340748cb303ce 0x5ea00ec60d0992 0x1fd400e84e906c6 0x1e543d587071392)) (q (w 0x18743d489170f62 0x1bac362806b11ae 0x1942668112803b 0x1fd40a5804f003a) (w 0x18743d589c90f52 0x155c45a847d0902 0x190433388d50c86 0x235c46d88d905d6)))) (q (q (q (w 0x83403e401d80d6 0x74176820f0292 0x190c32085570cce 0x236c30e87ab1392) (w 0x2364175806b11ae 0x1ac46b82af1886 0x58c0a183408227 0x72c35b80228287)) (q (w 0xbfc51f402380f6 0x15d42b788d911aa 0x120401141498aae 0x144413788a50292) (w 0x1fd423e871b04da 0x1eac4c180e311b6 0x1ac46b88b50c32 0x2344019889282f7))) (q (q (w 0x34c15181ab033a 0x52403d86bb0172 0x1fd4038830d114a 0x1c63d4891701c6) (w 0x1ec35d80d30541 0x1c41a08b2d02c6 0x1ea448b80e30fea 0x107c20d84210c1e)) (q (w 0x5a40bd80cd0902 0x235c30c87b50d1e 0x236c45a811300d6 0x23540058a3e80e3) (w 0xf142b9856d11b2 0x76c5e5400b8aae 0x424217854f114a 0x1834264811111a6)))))) (q (q (q (q (q (w 0x1eac3838071098a 0x44c03588d70c32 0x2e46d800b0aae 0x80409a8a670405) (w 0xb3409b8165013a 0x3a41a0833f059e 0x1fd4157826d061a 0x245c3d587071392)) (q (w 0x18643da868f0f52 0x22d403588d70016 0x3d403e40718226 0x2f40c586410cce) (w 0x1ac46b828d0516 0x76c0c886ac80f7 0xc2c0b2820501aa 0x2fcc1a380a1047a))) (q (q (w 0x1fd412e8a93161e 0x2352050c06b11ae 0xafc44980a11916 0x9dc17f816900f6) (w 0x1e543478071114a 0x1eac3d887b511b2 0x44c005861908fe 0x1ac46b88b511b6)) (q (w 0x2c3c1f580c68017 0xc3445240719526 0xbc00f805700f7 0x44403888930a46) (w 0x4fc468860b0c1a 0x236c5358a9500fa 0x1ec43ca87ab0576 0x21fc52e87a9122e)))) (q (q (q (w 0x235403588d70016 0x182c2728a1e803f 0x12040a081b680e3 0x10b438d8173013e) (w 0x1c4274836506c6 0x14f414880af01ce 0x1fd4645801f0316 0x27240b382bb11b6)) (q (w 0x1a3c3d989c50f56 0x2c43f8a5d0f6a 0x29d445a806b11ae 0xbfc03d8340803f) (w 0x59c15d801f05d6 0x21fc52e87b50d1e 0x7e03588d70016 0xc341a082ed0039))) (q (q (w 0x18dc00f8277114a 0x1ed434781670576 0x235c005887f14ba 0x80a005c10900d6) (w 0xd0419f8201013a 0x1a3c07482cd059e 0x1ea43da8707122e 0x76136830d0f56)) (q (w 0xc4c4c28999163d 0x24406d88b4803f 0x1a3c48583450466 0x18743d487b512f6) (w 0x1fd424d8499097a 0x235c00f82ed0626 0x2c18989a700d6 0x235c157806b11ae))))) (q (q (q (q (w 0x82c03c407180d6 0x26d424084bd08fa 0x1ea43da897b0d1e 0x2c3fa88b50c42) (w 0x1ac46b82af00e2 0x2c18c81090c6e 0x1ae03686808017 0x34a038c5990bf5)) (q (w 0x6bc0378b7118d6 0x3a405d86b90db6 0x1a3c211842b053e 0x1ed45fc871b122e) (w 0x1be13687ab0f52 0x22b203dc03d11ed 0x540d0407d8096 0x27643a838c802b))) (q (q (w 0x1bcc050c4710075 0x5409840c78016 0x1bcc228821081ab 0x6ec067818e81c7) (w 0x106c60b847d0902 0x540258b65133e 0x1401e845b032e 0x1d2437f87470866)) (q (w 0x2c7c3e587070f9a 0xf40cb80150096 0x16403a40e7800a 0xf4406a40598866) (w 0x85c1df85f300b2 0x16600b84d90c2a 0x16401d856b0441 0x65c58f87cb132e)))) (q (q (q (w 0x3fc01e80150096 0x166002809701ce 0x16403ac46d0015 0x25c370887a812f) (w 0x3340cb80150096 0x166219840100b2 0x3b401d847f1166 0x11fc0e440978802)) (q (w 0x103c11740d58076 0x130c627877b151a 0x1bfc3b1868f0652 0x26d43e687d10fa6) (w 0x2a32073c2ad02ce 0xab40b3877b045e 0x16441bf809c8223 0x4cc50787850336))) (q (q (w 0x1c5438886ff12f6 0x27601e80150096 0x20c04e847d0221 0x126c00b84d9005e) (w 0xab40738bc90932 0x22cc200887d02a2 0x1fc40158665007a 0x1bcc46480150096)) (q (w 0x21d2015c059012e 0x242c26c819b0b22 0x1bfc4bd80170266 0x86c38a87110016) (w 0xc4c12e86451822 0x232400a804b0556 0x100443e40178de6 0x25c0158891002e))))))) (q (q (q (q (q (q (w 0x67c38b401780b2 0x21f4186802f9822 0xac44888c90096 0x54030803f118e) (w 0x16404b86650de6 0x100430b801700f6 0x564086401781da 0x5e20080168057)) (q (w 0x1662368241116d 0x3fc05b800b091e 0xf4161801701c6 0x2f1c02c4061802a) (w 0x1bcc07f80b70016 0x5400b8061007a 0x166600801704d2 0x16602c83e102fd))) (q (q (w 0x164005846d0605 0x1d2030c017016e 0x247a03ac017016e 0x11444d8888f1a0a) (w 0xc345e881dd1166 0x1d445b887b1176 0x9b406a86f300c2 0x12c02c80b70016)) (q (w 0x2a1a02cc017002a 0x28459086f3007e 0x5c4958701126a 0x54025826d00b2) (w 0x54025830d105a 0x13a40ec850680c3 0x7ec39489c90efa 0x294214842b0012)))) (q (q (q (w 0x156449c81ab03ba 0xc34063803f1132 0x1843f28877112e 0x5c02c8b21105a) (w 0x54025826d08b6 0x3345e7821c8013 0x2416080a910f6 0x116c02c8017002a)) (q (w 0x18600b80b68013 0x184005846d0011 0x89467688c48013 0x9b416080a9016e) (w 0x237a030c0150096 0xbe46e803f005e 0xec0b6800f04fd 0x18444a802f0de6))) (q (q (w 0x24440830d055a 0x5c00a804b1642 0x14005400980b2 0xf4247864e801f) (w 0x1245b5888f0cca 0xfc07f80150096 0x246008a0b00b2 0xbe00b80b70016)) (q (w 0x199401e848f0375 0xbc23f841d0076 0x5402580b70016 0x5c50580591642) (w 0x1bcc13440098012 0x174004c0170012 0x5e0048138802b 0xc2017c0090ce5))))) (q (q (q (q (w 0x2dba018c009055e 0x335a01dc0bf0cae 0x7a4495842b016a 0x359c084403d8e36) (w 0x244704005800a 0x1260048886807f 0x232a025c0091179 0x2447a40598012)) (q (w 0x186004866c80bb 0x23a203ac00911dd 0x2422c40838012 0x2760048670812f) (w 0x226a050c0091009 0x2416b40a58012 0x2de004890c8153 0x84a05fc0090d21))) (q (q (w 0x2461440c78012 0x136004804c819b 0x88a01bc009006d 0x2461d40d58012) (w 0x2d6466089508013 0x34dc03a803f0106 0x39e235800a81c7 0x20a076c4630015)) (q (w 0x137412140ff855e 0x44626d8c6e8213 0x72a012c025036d 0xd2c0224027804e) (w 0x44e3d6805c808b 0x572016c0330059 0x1c05541318c6e 0x2ae3078106800f)))) (q (q (q (w 0x2a058c2ab0161 0xefc00541078772 0x45608a800a826b 0x2a087c10f0015) (w 0x11940054117822e 0x2e234800a8273 0x20a4c45b0781 0x183407040018ab6)) (q (w 0x2ae13680aa81c3 0x2920a8c51b0059 0xf20acc2af0556 0xf614f81ab1482) (w 0xf44ac84730219 0x272414f81ab016a 0x1ed434787a9122e 0x1eac38d842b03d2))) (q (q (w 0x11b4007403d8c36 0x20c2ac8074821b 0x57464580be82bb 0x5860b0807c82d3) (w 0x13a0bdc2c9006d 0x28432980df0902 0x40417787f282fb 0x107c06f80b9009e)) (q (w 0x14c40dd80a10842 0xc840be85ab0b5a 0x1c1c54d82cc8173 0x78c1908b1f0f96) (w 0x158c26485570172 0x12c0bd807b0aca 0x2e604180bf02d2 0x136c5658d190271)))))) (q (q (q (q (q (w 0x5f60eb81018c2a 0x8ac0bb84210099 0x6e40528159036a 0x20e4088851d0336) (w 0x4461c483490992 0x1f3401886ff01d1 0x16440e3864b01ae 0xe2422780c10222)) (q (w 0x122c565817d042e 0x35424784990936 0x3ba06bc07b0626 0x3be16683cb05de) (w 0x3bc0f081e30099 0x3064383877d0842 0x1ef43e687cb0d9a 0xc4c06b803f0012))) (q (q (w 0x5ec04184c90142 0x1ec24c849b091e 0x5742b285630172 0x136025808302d2) (w 0x2e65be81530c95 0x13605f804d02c1 0x16b45be89ad0121 0xd2405a40bf8c96)) (q (w 0x3be1d680ec816b 0x2dc0d2815914a5 0xd7a0aec0a50c8a 0x3b20b0c4db0712) (w 0x41c0334169820e 0x2a033c54d03de 0x137c2a641778662 0x1abc08b417b826a)))) (q (q (q (w 0x154a08bc10f02f6 0x2f4454a417b820e 0x250c097418f8096 0x190411380ed0272) (w 0x532076c9950c7a 0xabc06a412f862a 0x19042c2809c829b 0x228a0c8c2ff085e)) (q (w 0x27408141979812 0xc2c6708186833b 0x131c186803c833f 0x23cc18988aa8343) (w 0x6be0b98024835b 0x45608b81150411 0x522005c1070016 0x2b7c2aa806307fe))) (q (q (w 0x172400781850302 0x2cfa031c92709b2 0x347208bcaff0232 0x11e40d341199226) (w 0x186c3da868f08ea 0x4e20d80128293 0x28c414582bf022d 0xd020c0c2ff04ee)) (q (w 0x261a0c2c3450d0e 0x279445841a7870a 0x13a408e80268367 0x13a08ec5570b0a) (w 0xbfc31f41b581be 0x6dc5a18190836f 0x21460341b7813a 0x21452f8196810b))))) (q (q (q (q (w 0x21648980151a8e 0x36208cc3db0231 0x3ac17782ed038a 0xaec5468345030a) (w 0x114c06088850032 0x1a3c1c28449089e 0x1ecc3da89c9138a 0x1bd42d688010f56)) (q (w 0x193432580b90916 0x18643d4897b16fa 0x21447381ad1156 0xc940494019802a) (w 0x1da4485848f0152 0x97c048871d0b2a 0x524076408596fa 0x2143fe82b31152))) (q (q (w 0x17c5be825f0122 0x283a042c7ab0efa 0x186404280ff0b2a 0x6400a8119013a) (w 0x2c1200cc913036e 0x6600a80191a6e 0x1fc042c0b70c95 0x9a04ec019002a)) (q (w 0x29c240871b013e 0x29e02580590836 0x42404d8481004d 0xd840b880a702c2) (w 0x12c5ca84eb025a 0x1df429983ad0a6a 0x1dac3ca8845014a 0x2743e687cb0f9e)))) (q (q (q (w 0x1fc0268075019a 0x9e00a80190106 0x1f2c0ba825b014d 0x1a2407189a1190a) (w 0x1d402c80d5039a 0x20c01f84cf009a 0x42c53c872c8137 0xe3c422812d02e2)) (q (w 0x1e545ca84eb159a 0x1f3c3b58ab30efa 0x10cc04e87cd0f96 0x13403a808b0136) (w 0xfc267801500fe 0x67400c8083004e 0x16140878b3e8033 0x9e565842f05fe))) (q (q (w 0x1d62b28a4109d5 0x2724347807f81b6 0x22e30e87ab0f6a 0x191c24a87f11166) (w 0x126424d85ad0122 0x307c0a6861d162a 0x75a04dc495118e 0x245c5f2809d8182)) (q (w 0x2a630d80a78f52 0x1fa05cc8a1055e 0x1eac4e484c90fd2 0x29c30e87b50d1e) (w 0x16b404880b90c3a 0xc428e802c80ff 0xb600c807f02b2 0xb445480ff0151)))))))) (q (q (q (q (q (q (w 0x122c3238019004e 0x2c1404d849b0932 0x1fe07b8b04805b 0x16b404882af0115) (w 0x22e323849b0932 0x1a3c04dc05101b5 0x18742d887b50122 0x126404580ff11ba)) (q (w 0x2c8411486470936 0x123c016807f160a 0x52c0a1402d957e 0x52c183802280ff) (w 0x11f44e484c900ea 0x260c3da868f010e 0xafc13340878f56 0x200c05a86928117))) (q (q (w 0x10fc021804706da 0x25c0b380cb01d6 0x20340df808b1116 0x1ecc4e287a90e86) (w 0x30f2021c8cf0312 0x46c2738349015e 0x4bc0cf843f0176 0x146c02180870532)) (q (w 0x124c0d9826d05fe 0x624467871b01e6 0x260c40680190c6e 0x144415787a90e86) (w 0x230447684c90f56 0x9c4584043805a 0x274074404784da 0x245c00c80271162)))) (q (q (q (w 0x10c157848b0f52 0x3cc08f4043805a 0x24d43d480e10a22 0x25e3d5871b0f62) (w 0x125c04b409d8992 0x13244068189119e 0x10ba04bc8c111ca 0x2a64e480a7823a)) (q (w 0x2be2b2853d12b1 0x272426481670152 0x2a63da868f0f56 0x22c44f8bd7014d) (w 0x9b445880a91116 0x2724472851101e6 0x23b426487ab0e36 0x2040e140a79182))) (q (q (w 0x272405740a98296 0x2be3da868f0f56 0x6fc48d813b14e5 0xa7424080a900da) (w 0x1a3c3d88935101a 0x1eac4e48a670f6a 0x18dc4728167015e 0x1a92036c2c91182)) (q (w 0x67c07d81db031a 0xfcc48d81a5025e 0x222c0458a73113e 0x203400c85e300da) (w 0x24d43d584c91182 0x1b630788e50f62 0x740c281d30ded 0x24d44068187053a))))) (q (q (q (q (w 0x22c43da868f0f62 0x230453385e3037e 0x29c03687ab1392 0x10c47281670032) (w 0x37a05ac02d11da 0x24d4027872b000e 0x2d444f84810f62 0x299c4068167015e)) (q (w 0x1eac4e488c111ca 0x25c00c80a70866 0x2d601688ed0086 0x51406981d30d71) (w 0x22c405a80e9003a 0x64053842100da 0x299c3d48917101a 0x10cc3d589c91182))) (q (q (w 0xb44768043012e 0xa64043401d855e 0x203431b82c901e6 0x1eac38d809f1182) (w 0x233c54e81b30992 0x230447684c90312 0x1324023871a8087 0xa023c7ab11da)) (q (w 0x5bc32186c505d6 0x14f40a08557009e 0x10842168cdb172a 0x20340b38047083e) (w 0x12043da868f0e0e 0x272446088ed14ce 0xe01388b10f56 0x10c00181511115)))) (q (q (q (w 0xe00c801d005a 0x1ea43a1862b1181 0x2f5c03f813c8087 0x10c445808b113e) (w 0x203400c86370592 0x1a3c3d889350dce 0x272453384810f6a 0x1ea43a181230f56)) (q (w 0x55c1b98a9d013e 0x8a021c8e51182 0x1940b180c9015e 0x27c02188b1013a) (w 0x624467871b153a 0x260c3d484c9101a 0x23044728a670902 0x1aa011c7ab1392))) (q (q (w 0x130c05780a90146 0x24d4264880d0c6e 0x12043da868f0f62 0x230453387b30ec6) (w 0x10e16487ab1392 0x25e40f283ed128d 0x1bac39585a7000e 0x2f5c595804f011a)) (q (w 0x59c445808b113e 0x20342f1804302c6 0x1ec449a877d0992 0x27244608a670902) (w 0x1e16484330f56 0x4cc02881ab0369 0x1c4588925030e 0xc4728a670046)))))) (q (q (q (q (w 0x2724476880d0032 0x1a3c3d489170f56 0x230400e84810f6a 0x13aa001c2af005a) (w 0xa003c5650a7a 0x186401688c108da 0x9c06b807c8007 0xc041804b0032)) (q (w 0x1f3401b86cc803b 0x7403d89b5004e 0x760018019019a 0x8e28d83850a29) (w 0x39c08883ad184d 0x30408080fd042e 0x164565801903ae 0x122c05b804b0836))) (q (q (w 0x54403d849b0932 0x106c02c80190efa 0x85c0be402d8096 0x2ec4052851d0492) (w 0x21405f859101f6 0x122c01686fd0f96 0x16403d80a10032 0xb605b804b0836)) (q (w 0x1f343b5842d1729 0x9c03e802d136a 0x20c00c804d00f6 0xc025801d019a) (w 0xb9c0878190803b 0xdc1c782ff03b6 0x1f2c366877d04d6 0xfc03d80850f9a)))) (q (q (w 0x134066801d0012 0x9e001807b0106 0x6140d580fb0ded 0xc40b38a530186) (w 0xb630780a10092 0x77c0f1816f12b1 0xe3c016808b00fa 0x1dac37f877d0d1e)) (q (w 0x16343e687cb0fa6 0x178c05b808502ba 0x12c307807b0032 0xfc03d8009004e) (w 0xc0268083003a 0x13 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4686036011203685081191),(1,139654957187193),(2,17114734827),(3,107606204343848210618753056),(4,139654957187162),(5,8892393622246438428762),(6,8855491066420986871864),(7,2089050),(8,13825851550),(9,124826276771591383947657220),(10,17047617662),(11,9408974516655136497854),(12,17047724272),(15,572023677156548664),(16,633898146676459639962121027752),(17,1085498367583903910),(18,2804103279580172009500),(20,210015244001311),(21,4169455107445446819844),(23,17249042672),(25,127008022798489),(26,544994384891519026),(28,255039224581425708654999519236),(29,636378257884660029478548234418),(30,2454451367624186444016547638165508),(32,17046683739),(34,3763514136291501989957),(37,983124),(39,1747438439814627332),(40,11806461199358034903085),(41,1842014031989407748),(42,132506923622615),(43,9408897926870947217567),(45,1697925783156621341),(46,16912449656),(47,210015244656719),(48,17249059068),(49,9408979017505716060323),(51,596759038729742035897977897050),(52,1416267481396493255076211794673124697868304388),(55,513163589810267269478089372444158306041860),(56,1657386792527945775),(57,222656339492894),(58,107606204343848211021496365),(59,210015244574799),(60,8523817020),(61,17046683768),(62,12483231802),(64,1823999633479925764),(68,1396185707433099302),(70,213860246470686),(71,217708537167902),(72,215509513912350),(73,1630372891680661578),(74,196820165517359),(76,66528037658703),(77,973117589408454049737424175108),(85,65969957269496895192309170553487736836),(86,7158138430403957178518),(88,7464719049923989734825765405794308),(89,1153061708111864023),(91,17046634559),(98,1373639670742876164),(99,9298239981522109980775),(109,216059739471876),(110,210015244476447),(114,16107044955),(115,122059347935322),(116,170428262187030),(119,14898905163),(122,139103993036956),(124,140203505017001),(129,17181941995),(130,1441185969377509405),(131,129206375243866),(134,2089045),(135,102814874558554),(137,1135039063197188132),(138,8892393622245230207066),(139,71637488735172819424575637),(140,8855491099956494671956),(144,255041944849009797557095907332),(146,210015244214303),(147,1000352269940497351730329354269),(148,933443363796670667058848587832),(152,208922913775676),(153,1396255526421463078),(154,129206240960602),(155,13135477955743474712611),(156,14899429466),(159,66528037658660),(160,2804202359321729925138),(165,37479504587904174327562244),(167,195720318197843),(168,132506655056025),(169,1751970081485447198),(173,69293758047160790948467845551450456068),(175,945824577541351404649922805790),(180,129207516110938),(181,2089085),(182,15704498285),(187,15385494354423523541051),(188,1085496718316355740),(189,8707921672961913077850),(191,2089212),(192,76473302901261362112266396),(193,977384485179130009),(194,792373507637284014229966618656),(195,17047175231),(196,14362329171),(199,126451085639716),(201,307042983687591149205452980228),(202,128108608544967),(204,94569275629730),(208,299615645461905278989383385092),(209,3136297798593279148036),(211,1071985919434350758),(212,60153611234756722313895573175625154594),(215,2804134806976788209692),(216,23891558477),(224,11438116335068922708006),(231,38085258972482823352860702),(234,138548666662945),(245,1720444883556589615),(246,1058449279075770522),(249,14353287334229856444462),(250,9372081028507381202968),(252,103366643761306),(254,138550948364351),(259,139654889177151),(266,12618613387338770448454),(268,208922914275453),(271,181974409265182),(272,208919692550252),(278,109417084915129651878133802),(283,14094924830806597451855),(284,1720571878760570927),(290,140203773485214),(291,1153061708313059515),(299,210015244632111),(303,210015244656687),(318,14094852773211485650975),(365,111230473644515311555035244),(366,1612350796187099177),(414,846779546229661850),(423,66527030820914),(426,138554169589859),(436,1612350795918204966),(463,16980476108),(468,170432422961190),(483,1486240109874995269),(509,9335137999664885547210),(535,16980476091),(607,11806344093673095364656),(630,138554573144173),(632,23891640325),(696,563016481458552877),(751,1144052859925217364),(767,1135009369202589759),(784,3080313),(839,3547457),(845,195721459228708),(882,1071985919501590743),(901,3416411),(909,229254751731762),(913,139104396075212),(929,3383639),(945,3514721),(948,1720444884228071518),(950,1441211807900737568),(954,1441196415140692016),(958,3416427),(962,945879890288464348213743673400),(970,3481969),(983,1603340847884378153),(995,1148547113099509926),(1011,188022595969094),(1034,1032550203062307902871061282857),(1038,208915598770235),(1042,68727597793340),(1054,66527634800690),(1066,195720318345284),(1078,1080966173539803194),(1080,68726389317673),(1157,210015244632123),(1163,3383607),(1178,3481959),(1188,9335110950575504957593),(1196,195720318345252),(1213,3383679),(1215,4686017992406457630776),(1223,210015244476475),(1227,3416445),(1237,104466222637210),(1239,139652943569070),(1242,25636626526),(1252,3416421),(1253,572023680512278584),(1256,1720568580225490976),(1258,15436062822),(1263,25636626519),(1267,196819494158374),(1280,23892639749),(1288,11806416140821370101792),(1289,210015244443707),(1304,139100771614868),(1322,195720653922372),(1326,25233924121),(1333,66527702081572),(1347,1612349146651181097),(1352,544994935116857380),(1354,66527702040612),(1359,1540282755446358041),(1365,227055728476210),(1368,9408839380075791401135),(1378,15772475579),(1395,16913399920),(1400,13691756731),(1408,25636626523),(1410,8523817070),(1415,1657386792527724585),(1423,210015244501051),(1424,15705358435),(1434,170431215001641),(1441,131957302050973),(1453,132507057873052),(1455,563016481123041336),(1461,128650444644436),(1470,25636626463),(1471,1396176911138701359),(1477,963872583362273338),(1479,572023679236948024),(1482,195720318378052),(1483,9298212981914779746415),(1500,92369178271801),(1503,11806479191216354689072),(1529,11806461204855593074729),(1532,1878059874593038386),(1542,1720444883825049647),(1595,1720444884228071486),(1605,17114833137),(1611,1148547113166889175),(1647,1144052858179518559),(1649,16912957498),(1659,117660227100730),(1663,13135216819544397938756),(1674,17047715966),(1690,229256563843149),(1692,15704498282),(1701,16913350762),(1703,138553900974165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2454559 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2200ec46d0095 0xe001804b08da 0x13641fd8107073d 0x6400185790b6e) (w 0x9e2bc842e8013 0x15e42458169073d 0x25ec4da80190006 0x29aa016c6190f52)) (q (w 0xd02018c0250326 0xc201bc16505de 0x2cd40d5803708fa 0x61c45880510266) (w 0x1a3c00488e5004e 0x18843d487b5122e 0xb440688c1055e 0x14bc00c85e30c6e))) (q (q (w 0x122c0b440098006 0x19340bb87ca805b 0x41c32182eb005a 0x15e4013807d0e46) (w 0x2dc03d80190006 0x10bc45040098012 0x18643d4897b131e 0xc00c846d0af2)) (q (w 0x7400480410012 0x8541d140038012 0x22dc2068411008a 0x60c07882dd161e) (w 0x2d0c0c08117111e 0x2dac45c8003001e 0xbfc1458a3106c2 0x1ba004c42f04ee)))) (q (q (q (w 0xf403a81370162 0x24450830d04da 0x26403882af0316 0x2dac264813f14aa) (w 0x1eac4e487ed1172 0x245c3d889350f2a 0x1ed434787a90e86 0xc00780e50c32)) (q (w 0x322c001800f08da 0x6c03140098006 0x28c40c58199031e 0x2a7c43d8949017a) (w 0x9dc00788b3091a 0x155c17f80f50006 0x9200cc42f0b02 0x63c04a80510162))) (q (q (w 0xf8c09b8ac5116e 0x2ac433180110616 0x9dc02b82450076 0x272415788bb0fda) (w 0x1ec449a87950f56 0x1ed434787a9122e 0x11bc23980050c32 0x240818003001e)) (q (w 0x46217855705fe 0x191400881890031 0x2430c87a90e86 0x43400140118006) (w 0x65445940118022 0x1f1c287836d0fce 0xea42e484d90336 0x68448b8743116e))))) (q (q (q (q (w 0x1864157826d0f52 0x3c3f688bb1142 0x24007846d000a 0x3c00e80110006) (w 0x2dfc0e740038006 0x24c24580ee8013 0x148c37240118ed2 0x4a400485ea8033)) (q (w 0x1ea448b87b10f2a 0x12642d589ca8013 0x25ec13e80688037 0x7630e87a90e86) (w 0x9e0878b5b0229 0x202466f80131199 0xc47c897b16fa 0x54c12b81f28027))) (q (q (w 0x146c010402d81ba 0x155c0b684d90b6e 0xc618d8c0c8043 0xfbc1e38147043d) (w 0x24c3b48c77046a 0x178c4758cff045a 0x83c27540378006 0x49a01dc5750c72)) (q (w 0x8e40ad807305ee 0x61201ec4c7046e 0xa418e805b018a 0xec3da868f007a) (w 0x34d426389c9132e 0x1ec449a82390f56 0xa630d87a912f6 0x56a005c57b0015)))) (q (q (q (w 0xc457403d890a 0x106001889c807f 0x23e2021c0031199 0xc47140458006) (w 0x12600188f0808f 0x2222026c003117d 0xc01740578006 0x166001805c805f)) (q (w 0x23aa02dc00300c1 0xc404405d8006 0x18e00181c080c3 0x353a032c0030bfd) (w 0xc27640698006 0x1b60018ce280d7 0x2e5a037c00319fd 0xc57340718006))) (q (q (w 0x1d60018cde80e7 0x177a03dc0031a95 0xc16d407d8006 0x20e001811280ff) (w 0x81a042c00306a9 0xc0ea40878006 0x24e00180c68117 0x345204ac00303e9)) (q (w 0xc00b40978006 0x266001817e802f 0x56a001c00303f9 0x7204ec485024a) (w 0x274036401d84be 0x1ea44bd87b1126a 0x1eac4cb82210aea 0x272450089d5012e)))))) (q (q (q (q (q (w 0x26a04ec61b0f56 0x49403b809100ca 0x1ed44bd868f03d6 0x11402686190f52) (w 0x2740308047007e 0x7e178801e80cb 0x19203bc46d0099 0x1dc007409b82d6)) (q (w 0xda2032c09b00ca 0xe61b981210072 0x18743d589970431 0x26d202ac06500aa) (w 0x2efa04dc8b11716 0x8642db860104a6 0x1a3c0c3805b00ca 0x1ea44bd809b0f6a))) (q (q (w 0x1eac4cb82210aae 0x19428d80550c3a 0x2074458405582d6 0x15400f88f28137) (w 0x154436856b003f 0x15400f88aa813b 0x33dc2b8801c803f 0x25ec40e88a11146)) (q (w 0x265c31c812b0f52 0x7c04d861b0f56 0x1eac4e4899709e2 0x245c3c2401d8c36) (w 0x1b430d87a912f6 0xe1426c8055002a 0x7604e801d00ca 0x15400a847f0231)))) (q (q (q (w 0xbc059401d803a 0x760b5801c803f 0x18a02ac42b0281 0x164403a80230336) (w 0x25ec48b890b163e 0xfc032861d0f52 0x10a011c01d008a 0x16440cd81a71426)) (q (w 0x19401b890b0112 0x1df44e48045007e 0x1ea448b897b0f56 0x7401180490c36) (w 0x1144c7803e8047 0x7430d87a912f6 0x107402640238046 0xfc13687ab0e36))) (q (q (w 0x186c0078005010a 0x172002c01d0046 0x148c64b804d006a 0xf3402a4035801e) (w 0xbbc2f8883d17f2 0x174035808300de 0x7c0018bf304ba 0x9b400780350082)) (q (w 0x272401f80650046 0x1a3c3d887950f56 0x14024861b0f6a 0xac004401f803a) (w 0x97406880cf05de 0x10400180e917e6 0x1c6c04284c901f2 0x13cc00f80430846))))) (q (q (q (q (w 0x9b4007864500c2 0x1eac01f80650046 0x1ed434787a9122e 0x7400280490c36) (w 0x1615c80408007 0x252001c2af0005 0x2c0984009856a 0x265c00182eb15e2)) (q (w 0xa00ec6190f56 0x2e0018af10016 0x1384578857b02f5 0x19a00fc1f703da) (w 0x152c09a8545015a 0x39c0aa85490047 0xcf44d589af066e 0x9c13b800b03f2))) (q (q (w 0xc013801f0006 0x5542c880228017 0x26bc19b864b01ce 0x7e419e89ab0616) (w 0xc0138277003a 0x7630c87a912f6 0x7400fc027003d 0x6c401240238006)) (q (w 0xc6409b84c90d36 0xbdc17a807b055e 0x1eac3d489c9122e 0x8c0b68619104a) (w 0x4e2011c1bf012e 0xcc2458071004e 0x25ec00989b50c96 0xabc043861d0f52)))) (q (q (q (w 0x8c0228003009a 0x2e3a019c4710057 0x11401582af010e 0x21c401e402b8066) (w 0x24d444788b716fa 0x28043d4897b0f62 0x11fc30c87ab1392 0x4dc2d681a88067)) (q (w 0xc644da8b05078e 0x14c040873d0dde 0x13c45ca81b10076 0x132409580030592) (w 0x25ec48b8d39006b 0x1ea44e489970efa 0x2d7c005861d0f56 0xac15780330042))) (q (q (w 0x2e04b847100b6 0x11f403480510295 0x4c0a8848100f2 0x18400182c9010e) (w 0x1ed434787a9008a 0x13401580050c36 0x1f2002c0990016 0x3c002800b88fe)) (q (w 0x2b1469c401388e2 0x1ea43be897b0022 0x4c157861b0f56 0x1cc00780150006) (w 0x22e2009c471000a 0x645b88c10002 0x11c32585910031 0x11401b808712fe))))))) (q (q (q (q (q (w 0x1ea44bd89c9001e 0x186c3d5877d0092 0x1d40028013055e 0x25ec0078045136a) (w 0x4c157861b0f52 0x8658080448033 0x6600980770031 0xb245f981050295)) (q (w 0x12412e80610006 0x2a1a015c013000a 0x5c02384c70126 0x15bc015830b010e) (w 0x24d4024806b0ada 0x186c3da868f0f62 0x640208005055e 0x12fc4da40178026))) (q (q (w 0xde0078045010e 0x1ebc42a83cd0055 0x8401782468057 0x9741578003006e) (w 0x8600980050092 0xe2017c9df0089 0x279c0c6831704e2 0x6944ac802b102a)) (q (w 0x10c48b893500c2 0x1fc2c883eb0042 0x1243d88795161e 0x1a3c00c8041002e) (w 0x27243d4897b0f6a 0x14157861b0f56 0x2ac555402b8026 0x73c047848b0992)))) (q (q (q (w 0xc2c18a83170cc6 0x1dd400786450b22 0xbc00784230056 0x9742c880210086) (w 0x1fc58783eb12f6 0x1c2c3d88795002e 0x1a3c03087a90f56 0x104157861b0f6a)) (q (w 0x1400980490032 0x3e15d8028800b 0x22da009c01d012d 0x1443d88c1001e) (w 0x4e00f8012801f 0xc2f1800f08ee 0x1eac4e48a01037e 0xd3a005c00b0c32))) (q (q (w 0x121c01d8a95035e 0x18e4007812b029e 0x1eac4e489971402 0x2c840b681bf0c42) (w 0x53c555400f8016 0x121c01289c902e6 0xbdc17a87ab0f52 0x2430d800d1522)) (q (w 0x2c8400785e30002 0x6fc002800b02da 0x5ac04b803302d6 0x11c400980028003) (w 0x1ec01a80968013 0x1ea448b897b0efa 0x18643d589971392 0x2ee4004816d104a))))) (q (q (q (q (w 0x13a005c0050046 0xbd446088b9005a 0x4ac005847b08ee 0x1ea44e4897b09e2) (w 0x5b430c88250f56 0x2b1400140098012 0x4403940018002 0x25ec3be801500f6)) (q (w 0x1eac00080090f52 0x60b584710c32 0x260df80870309 0x11f4027876d0f5d) (w 0x1bd400480410902 0xaec0308239011a 0x1ec449a87ab1392 0x27445be87b50d1e))) (q (q (w 0x1d8c3d4897b0116 0x1402b8a5d0f66 0x260008045009a 0x2e3258a1102bd) (w 0x2bc417e810702f1 0x11c005830b1356 0x11b45be80270012 0x25ec15d80450116)) (q (w 0x29743da868f0f52 0x4026800500ae 0xe2f180030a5e 0x2441a2825b01b5) (w 0x21c12f805f16fa 0x1a3c15d80610116 0x25ec00180490f6a 0x1402b8a5d0f52)))) (q (q (w 0xe0008045009a 0x2df400d80070345 0x1a3c15d80610116 0x1eac4e480850f6a) (w 0x25ec001805d0062 0x1402b8a5d0f52 0x4340008045009a 0x164000c001009a)) (w 0x423f804a8007 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  intro h27 h32 h44 h46 h48 h50 h52 h58 h59 h61 h64 h90 h100 h105 h106 h114 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u91 := (R u27 Z1322 27)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454559 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3931,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u6 Z1060 6),(R u71 Z1999 71),Z2907⟩,⟨⟨(R u71 Z311 71),Z4026,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u90 Z1296 90),(R u48 (R u46 Z2342 46) 48),Z3326⟩,⟨Z583,Z1516,Z2623,Z3577⟩,⟨(R u65 Z832 65),(R u100 Z1777 100),Z2788,Z3806⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3952,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1097 70),(R u57 Z2074 57),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z391,(R Z4079 u106 106),Z391,Z391⟩,(R (R u27 Z1345 27) u59 59),Z2398,Z3376⟩,⟨(R u6 Z641 6),(R u27 Z1547 27),Z2682,Z3632⟩,⟨(R u27 Z903 27),(R u100 Z1846 100),Z2814,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3976,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1142 71),(R (R Z2195 u44 44) u59 59),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z474,(R Z4122 u106 106),Z474,Z474⟩,(R u90 Z1416 90),(R u48 (R u46 Z2450 46) 48),Z3434⟩,⟨(R u7 Z701 7),(R (R u32 Z1610 32) u64 64),Z2732,Z3696⟩,⟨Z952,(R Z1900 u69 69),Z2838,Z3876⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4004,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1196,Z2317,(R Z3261 u125 125)⟩,⟨⟨(R Z526 u91 91),Z4155,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1471,(R u121 Z2532 121),Z3508⟩,⟨(R u48 Z746 48),Z1693,(R u50 Z2758 50),Z3760⟩,⟨Z1019,(R Z1952 u110 110),Z2858,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3935,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1069 6),(R u71 Z2004 71),Z2911⟩,⟨⟨Z315,Z4030,Z315,Z315⟩,(R u90 Z1312 90),(R u46 Z2348 46),Z3333⟩,⟨(R Z602 u5 5),(R Z1531 u96 96),Z2632,Z3593⟩,⟨Z840,Z1786,(R Z2801 u114 114),Z3823⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3960,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1105,(R u57 Z2081 57),Z3097⟩,⟨⟨(R u65 Z408 65),Z4085,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1375,Z2419,Z3384⟩,⟨(R u46 (R u6 Z651 6) 46),(R u27 Z1553 27),(R u100 Z2692 100),Z3641⟩,⟨Z911,(R u100 Z1850 100),Z2819,Z3858⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3980,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u71 Z1152 71),(R (R Z2217 u105 105) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z481,Z4128,Z481,Z481⟩,Z1428,(R u57 (R u50 Z2493 50) 57),Z3445⟩,⟨(R u71 Z714 71),Z1640,Z2742,Z3712⟩,⟨(R Z975 u52 52),(R u46 (R u6 Z1914 6) 46),Z2843,Z3881⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4008,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1215 u96 96),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3295⟩,⟨⟨(R Z551 u44 44),Z4159,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1480 u125 125),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3515⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1720 100),Z2762,Z3776⟩,⟨Z1032,(R u7 Z1967 7),(R (R Z2880 u52 52) u64 64),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3940,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1076 6),(R u48 Z2025 48),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4038,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R u90 Z1320 90) u122 122),(R u48 Z2386 48),Z3341⟩,⟨Z618,(R u32 Z1537 32),Z2643,Z3614⟩,⟨(R u50 Z858 50),(R u100 Z1830 100),Z2806,Z3827⟩⟩,⟨⟨⟨Z88,Z3968,Z88,Z88⟩,(R u7 Z1118 7),(R (R Z2141 u44 44) u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z425,Z4089,Z425,Z425⟩,(R u27 Z1383 27),Z2424,Z3390⟩,⟨(R u70 Z676 70),(R (R Z1582 u91 91) u96 96),Z2704,Z3649⟩,⟨Z925,(R Z1874 u5 5),Z2824,Z3862⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3988,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1158,(R u100 Z2257 100),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u27 Z493 27),Z4134,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1452 u61 61),(R u57 Z2502 57),Z3488⟩,⟨(R u71 Z726 71),(R u1 Z1656 1),(R Z2750 u125 125),Z3721⟩,⟨Z998,(R u46 (R u6 Z1923 6) 46),Z2847,Z3885⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4012,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 (R u27 Z1232 27) 57),(R u48 (R u46 Z2332 46) 48),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z567,Z4163,Z567,Z567⟩,(R u32 Z1485 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3528⟩,⟨(R u1 Z798 1),Z1758,Z2768,Z3784⟩,⟨Z1041,(R u7 Z1974 7),(R (R Z2885 u52 52) u64 64),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3944,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),(R Z2061 u112 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4044,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u27 Z1334 27),(R u48 Z2390 48),Z3359⟩,⟨(R Z627 u69 69),(R u32 (R u27 Z1541 27) 32),Z2678,Z3619⟩,⟨(R Z894 u114 114),(R u100 Z1835 100),Z2810,Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3972,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1127 7),Z2185,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u90 Z450 90),(R Z4118 u106 106),(R u90 Z450 90),(R u90 Z450 90)⟩,(R u32 Z1393 32),(R Z2433 u112 112),Z3424⟩,⟨(R u7 Z694 7),(R u32 Z1589 32),(R Z2724 u61 61),Z3665⟩,⟨(R Z945 u91 91),Z1886,Z2834,Z3868⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3996,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1174 32),(R (R Z2272 u106 106) u112 112),Z3257⟩,⟨⟨Z513,Z4138,Z513,Z513⟩,Z1459,(R u121 Z2525 121),Z3496⟩,⟨(R u71 Z732 71),(R u65 Z1676 65),(R u50 Z2754 50),Z3752⟩,⟨Z1003,(R u70 Z1941 70),Z2854,Z3898⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4018,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 (R u90 Z1251 90) 121),(R u46 Z2336 46),Z3319⟩,⟨⟨Z577,Z4167,Z577,Z577⟩,(R Z1506 u26 26),(R (R Z2616 u52 52) u59 59),Z3550⟩,⟨(R u65 Z821 65),(R Z1769 u36 36),Z2781,Z3792⟩,⟨(R Z1051 u69 69),(R u71 Z1988 71),Z2896,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3932,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1063 6),(R u71 Z2000 71),Z2908⟩,⟨⟨(R u71 Z312 71),Z4027,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u90 Z1301 90),(R u48 (R u46 Z2343 46) 48),Z3327⟩,⟨Z586,Z1517,Z2624,Z3578⟩,⟨(R u65 Z834 65),(R u100 Z1778 100),Z2793,Z3809⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3957 u106 106),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1100 70),(R u57 Z2076 57),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4080,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u27 Z1346 27) u59 59),Z2399,Z3378⟩,⟨(R u46 (R u6 Z642 6) 46),Z1549,(R u100 Z2683 100),Z3633⟩,⟨Z905,(R u100 Z1847 100),Z2815,Z3840⟩⟩,⟨⟨⟨Z141,Z3977,Z141,Z141⟩,(R u71 Z1144 71),Z2201,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u27 Z477 27),Z4123,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u90 Z1417 90),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3437⟩,⟨(R u7 Z703 7),(R (R u32 Z1611 32) u64 64),Z2733,Z3707⟩,⟨Z954,(R Z1901 u69 69),Z2839,Z3877⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4005,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1210 u96 96),(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z527,Z4156,Z527,Z527⟩,(R Z1476 u125 125),(R Z2537 u114 114),Z3509⟩,⟨(R u48 (R u32 Z749 32) 48),(R u50 Z1701 50),(R u50 Z2759 50),Z3762⟩,⟨Z1022,Z1958,Z2859,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3936,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1071 6),Z2005,(R u57 Z2926 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4031,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R u90 Z1317 90) u122 122),Z2382,Z3335⟩,⟨Z610,Z1534,Z2639,Z3596⟩,⟨Z845,Z1789,(R Z2802 u114 114),Z3824⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3961,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1110,(R u57 Z2083 57),Z3098⟩,⟨⟨(R u65 Z411 65),Z4086,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u32 (R u27 Z1380 27) 32),Z2420,Z3385⟩,⟨(R u46 (R u6 Z653 6) 46),Z1575,(R u100 Z2693 100),Z3642⟩,⟨(R u27 Z913 27),(R u100 Z1851 100),Z2820,Z3859⟩⟩,⟨⟨⟨Z188,Z3981,Z188,Z188⟩,(R u71 Z1153 71),(R (R Z2219 u105 105) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u27 Z484 27),Z4129,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1449,(R u57 (R u50 Z2496 50) 57),Z3446⟩,⟨(R u71 Z720 71),(R u1 Z1644 1),Z2745,Z3716⟩,⟨(R Z976 u52 52),(R u6 Z1915 6),Z2844,Z3882⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4009,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1216,(R (R Z2328 u105 105) u125 125),Z3301⟩,⟨⟨(R Z552 u44 44),Z4160,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1481,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3517⟩,⟨(R (R Z791 u96 96) u112 112),(R (R Z1744 u106 106) u114 114),(R u50 Z2764 50),Z3778⟩,⟨Z1034,(R u7 Z1968 7),(R (R Z2881 u52 52) u64 64),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3941,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1077 6),(R Z2034 u36 36),(R u121 Z2943 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4039,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R u90 Z1321 90) u122 122),(R u48 Z2387 48),Z3351⟩,⟨Z619,(R u32 Z1538 32),(R Z2644 u123 123),Z3615⟩,⟨(R Z866 u26 26),(R u100 Z1831 100),Z2807,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3969,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1120 7),Z2170,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z428,(R Z4113 u106 106),Z428,Z428⟩,(R u27 Z1384 27),Z2425,Z3410⟩,⟨Z686,(R (R Z1583 u91 91) u96 96),(R Z2721 u61 61),Z3651⟩,⟨Z928,(R Z1876 u5 5),Z2829,Z3863⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3993 u106 106),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1163,(R u100 Z2258 100),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z496,Z4135,Z496,Z496⟩,(R Z1453 u61 61),(R u57 Z2503 57),Z3489⟩,⟨(R u71 Z727 71),Z1661,(R Z2751 u125 125),Z3722⟩,⟨Z1000,(R u46 (R u6 Z1925 6) 46),Z2849,Z3886⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4013,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1234 57),(R u48 (R u46 Z2333 46) 48),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z569,Z4164,Z569,Z569⟩,Z1490,Z2594,Z3531⟩,⟨(R u1 Z800 1),Z1760,(R u50 Z2770 50),Z3786⟩,⟨Z1043,(R u7 Z1976 7),Z2887,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3945,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1091 70),(R u57 Z2067 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z368,Z4045,Z368,Z368⟩,(R u27 Z1336 27),(R u48 Z2392 48),Z3372⟩,⟨(R Z628 u69 69),(R u32 Z1543 32),(R u100 Z2679 100),Z3620⟩,⟨Z898,(R u100 Z1837 100),Z2811,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3973,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1129 7),(R (R Z2191 u44 44) u59 59),Z3199⟩,⟨⟨(R u90 Z453 90),(R Z4119 u106 106),(R u90 Z453 90),(R u90 Z453 90)⟩,(R u32 Z1394 32),(R u48 (R u46 Z2437 46) 48),Z3425⟩,⟨(R u7 Z695 7),(R u32 Z1598 32),(R Z2725 u61 61),Z3668⟩,⟨(R Z948 u91 91),Z1889,Z2835,Z3873⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3997,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u32 Z1178 32),Z2276,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z521 u91 91),Z4139,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1460,(R u121 Z2528 121),Z3500⟩,⟨Z735,(R u65 Z1679 65),Z2755,Z3754⟩,⟨Z1004,(R u70 Z1944 70),Z2855,Z3900⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4021 u106 106),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 (R u90 Z1252 90) 121),(R u46 Z2337 46),Z3320⟩,⟨Z578,(R u90 Z1512 90),(R Z2617 u52 52),Z3572⟩,⟨(R u65 Z824 65),(R u100 Z1773 100),Z2782,Z3801⟩,⟨(R Z1053 u69 69),(R u71 Z1991 71),Z2897,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3933,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1065 6),(R u71 Z2002 71),Z2909⟩,⟨⟨(R u71 Z313 71),Z4028,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u90 Z1303 90),(R u48 (R u46 Z2345 46) 48),Z3328⟩,⟨Z599,(R u90 Z1525 90),Z2626,Z3579⟩,⟨(R u65 Z835 65),(R u100 Z1780 100),Z2794,Z3811⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3958 u106 106),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1102 70),(R u57 Z2078 57),Z3095⟩,⟨⟨(R u65 Z399 65),Z4081,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u27 Z1347 27) u59 59),Z2401,Z3380⟩,⟨(R u6 Z647 6),Z1550,(R u100 Z2690 100),Z3635⟩,⟨(R u27 Z907 27),(R u100 Z1848 100),Z2817,Z3841⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3978,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u71 Z1148 71),Z2203,Z3211⟩,⟨⟨Z478,Z4126,Z478,Z478⟩,Z1421,Z2488,Z3441⟩,⟨(R u7 Z704 7),(R (R u32 Z1612 32) u64 64),Z2736,Z3708⟩,⟨Z963,Z1905,Z2840,Z3879⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4006,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1213 u96 96),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3291⟩,⟨⟨(R Z549 u44 44),Z4157,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1477 u125 125),(R u50 Z2551 50),Z3510⟩,⟨(R u48 (R u32 Z755 32) 48),(R u50 Z1710 50),(R u50 Z2760 50),Z3763⟩,⟨(R Z1025 u5 5),(R u7 Z1962 7),Z2863,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3937,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1073 6),Z2011,(R u57 Z2927 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4034,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R u90 Z1318 90) u122 122),(R u48 Z2383 48),Z3337⟩,⟨Z613,(R u32 (R u27 Z1535 27) 32),(R Z2641 u123 123),Z3602⟩,⟨(R u50 Z849 50),Z1798,(R Z2804 u114 114),Z3825⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3962,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1113 7),(R u46 Z2122 46),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z417 u105 105),Z4087,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u32 (R u27 Z1381 27) 32),Z2421,Z3386⟩,⟨(R u70 Z664 70),Z1576,(R Z2695 u114 114),Z3644⟩,⟨(R u27 Z916 27),Z1852,Z2821,Z3860⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3982,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1155 71),(R (R Z2220 u105 105) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z487,Z4130,Z487,Z487⟩,(R Z1450 u61 61),(R u57 (R u50 Z2497 50) 57),Z3479⟩,⟨(R u71 Z721 71),(R u1 Z1647 1),(R Z2747 u125 125),Z3718⟩,⟨(R Z977 u52 52),(R u6 Z1918 6),Z2845,Z3883⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4010,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 (R u27 Z1229 27) 57),(R u48 (R u46 Z2330 46) 48),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R Z553 u44 44),Z4161,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1483 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3522⟩,⟨Z792,Z1746,(R u50 Z2765 50),Z3780⟩,⟨Z1037,(R u7 Z1971 7),(R Z2883 u64 64),(R Z3917 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3942,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1079,(R u100 Z2043 100),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4042,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u27 Z1327 27),(R u48 Z2388 48),Z3352⟩,⟨Z622,(R u32 (R u27 Z1539 27) 32),(R Z2645 u123 123),Z3616⟩,⟨(R u90 Z873 90),(R u100 Z1833 100),Z2808,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3970,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1124 7),Z2181,(R Z3103 u123 123)⟩,⟨⟨Z434,(R Z4114 u106 106),Z434,Z434⟩,(R u27 Z1385 27),Z2427,Z3413⟩,⟨(R u7 Z688 7),(R Z1584 u96 96),(R Z2722 u61 61),Z3661⟩,⟨Z931,Z1880,Z2832,Z3864⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3994 u106 106),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1168 32),Z2259,Z3245⟩,⟨⟨Z504,Z4136,Z504,Z504⟩,(R Z1454 u61 61),(R u57 Z2505 57),Z3491⟩,⟨(R u71 Z729 71),(R u65 Z1670 65),(R Z2752 u125 125),Z3724⟩,⟨Z1001,(R u70 Z1935 70),Z2850,Z3896⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4014,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1235 57),(R u46 Z2334 46),Z3317⟩,⟨⟨Z574,Z4165,Z574,Z574⟩,(R u32 Z1496 32),Z2613,Z3545⟩,⟨(R u1 Z804 1),Z1763,(R u50 Z2771 50),Z3787⟩,⟨Z1045,(R u7 Z1977 7),Z2890,Z3921⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3946,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1093 70),(R u57 Z2070 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4046,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u27 Z1339 27),Z2394,Z3373⟩,⟨Z633,(R u32 Z1544 32),Z2680,Z3623⟩,⟨(R u27 Z900 27),(R u100 Z1839 100),Z2812,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3974,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1130 7),(R (R Z2193 u44 44) u59 59),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u90 Z459 90),(R Z4120 u106 106),(R u90 Z459 90),(R u90 Z459 90)⟩,Z1395,(R u48 (R u46 Z2439 46) 48),Z3432⟩,⟨(R u7 Z697 7),(R u32 Z1608 32),(R Z2726 u61 61),Z3670⟩,⟨(R Z950 u91 91),Z1892,Z2836,Z3874⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3998,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u32 Z1181 32),(R u46 Z2278 46),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z524 u91 91),Z4153,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1466,(R u121 Z2529 121),Z3501⟩,⟨Z739,(R u65 Z1682 65),Z2756,Z3756⟩,⟨Z1006,(R u70 Z1947 70),Z2856,Z3901⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4022,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1260 121),(R u48 (R u46 Z2340 46) 48),Z3321⟩,⟨Z579,(R u90 Z1513 90),(R (R Z2618 u52 52) u59 59),Z3574⟩,⟨(R u65 Z828 65),(R u100 Z1774 100),Z2783,Z3803⟩,⟨(R Z1055 u69 69),(R u71 Z1993 71),Z2902,Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3934,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1067 6),(R u71 Z2003 71),Z2910⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4029,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u90 Z1307 90),(R u46 Z2346 46),Z3331⟩,⟨(R Z601 u5 5),(R u90 Z1526 90),Z2627,Z3591⟩,⟨(R u65 Z837 65),Z1784,(R Z2800 u114 114),Z3817⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3959,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1103 70),(R u57 Z2080 57),Z3096⟩,⟨⟨(R u65 Z405 65),Z4084,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u27 Z1348 27) u59 59),Z2408,Z3382⟩,⟨(R u46 (R u6 Z648 6) 46),(R u27 Z1552 27),Z2691,Z3639⟩,⟨(R u27 Z909 27),(R u100 Z1849 100),Z2818,Z3854⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3979,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u71 Z1150 71),Z2214,Z3231⟩,⟨⟨(R u27 Z480 27),Z4127,(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1426 u91 91) u96 96),(R u57 (R u50 Z2490 50) 57),Z3443⟩,⟨(R u7 Z706 7),(R (R u32 Z1613 32) u64 64),Z2738,Z3710⟩,⟨(R Z973 u52 52),(R u6 Z1912 6),Z2841,Z3880⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4007,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1214 u96 96),(R (R Z2326 u110 110) u125 125),Z3292⟩,⟨⟨(R Z550 u44 44),Z4158,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1479 u125 125),(R u50 Z2560 50),Z3512⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1715 u36 36),Z2761,Z3775⟩,⟨(R Z1027 u5 5),(R u7 Z1965 7),Z2875,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3938,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1074 6),(R u48 Z2019 48),(R u57 Z2928 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4037 u106 106),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R u90 Z1319 90) u122 122),(R u48 Z2385 48),Z3339⟩,⟨Z616,(R u32 Z1536 32),(R Z2642 u123 123),Z3613⟩,⟨(R u50 Z852 50),(R u100 Z1828 100),(R Z2805 u114 114),Z3826⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3967,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1116 7),(R u46 Z2135 46),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z421,Z4088,Z421,Z421⟩,(R u32 (R u27 Z1382 27) 32),Z2422,Z3388⟩,⟨(R u70 Z667 70),(R (R Z1581 u91 91) u96 96),Z2700,Z3645⟩,⟨Z921,Z1869,Z2823,Z3861⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3987,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1156 71),(R (R Z2222 u105 105) u123 123),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u27 Z490 27),Z4131,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1451 u61 61),(R u57 Z2499 57),Z3483⟩,⟨(R u71 Z723 71),(R u1 Z1649 1),(R Z2748 u125 125),Z3719⟩,⟨Z985,(R u46 (R u6 Z1920 6) 46),Z2846,Z3884⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4011,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 (R u27 Z1231 27) 57),(R u48 (R u46 Z2331 46) 48),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z561,Z4162,Z561,Z561⟩,(R u32 Z1484 32),(R (R u50 Z2566 50) u58 58),Z3524⟩,⟨(R u1 Z795 1),Z1757,(R u50 Z2766 50),Z3783⟩,⟨Z1039,(R u7 Z1973 7),(R (R Z2884 u52 52) u64 64),(R Z3918 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1086 70),(R u100 Z2049 100),Z3052⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4043,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u27 Z1333 27),(R u48 Z2389 48),Z3353⟩,⟨Z625,(R u32 (R u27 Z1540 27) 32),(R Z2646 u123 123),Z3617⟩,⟨(R u90 Z882 90),(R u100 Z1834 100),Z2809,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3971,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1126 7),Z2183,Z3158⟩,⟨⟨(R Z442 u26 26),(R Z4117 u106 106),(R Z442 u26 26),(R Z442 u26 26)⟩,(R u32 Z1392 32),(R Z2430 u112 112),Z3415⟩,⟨(R u7 Z691 7),(R (R Z1585 u91 91) u96 96),Z2723,Z3663⟩,⟨Z937,Z1883,Z2833,Z3866⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3995,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u32 Z1172 32),(R u100 Z2269 100),Z3247⟩,⟨⟨Z507,Z4137,Z507,Z507⟩,Z1457,(R u57 Z2506 57),Z3495⟩,⟨(R u71 Z730 71),(R u65 Z1673 65),Z2753,Z3735⟩,⟨Z1002,(R u70 Z1938 70),Z2853,Z3897⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4015,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 (R u90 Z1249 90) 121),(R u46 Z2335 46),Z3318⟩,⟨⟨Z575,Z4166,Z575,Z575⟩,(R u32 Z1497 32),(R (R Z2615 u52 52) u59 59),Z3546⟩,⟨Z814,(R Z1768 u36 36),Z2777,Z3789⟩,⟨Z1048,(R u7 Z1978 7),Z2894,Z3922⟩⟩⟩,⟨⟨⟨⟨Z35,Z3951,Z35,Z35⟩,(R u70 Z1095 70),(R u57 Z2072 57),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z382 1),Z4047,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R u27 Z1344 27) u59 59),Z2396,Z3375⟩,⟨(R u6 Z635 6),(R u27 Z1546 27),(R u100 Z2681 100),Z3629⟩,⟨Z902,(R u100 Z1841 100),Z2813,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3975,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1139 71),(R (R Z2194 u44 44) u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z469 u106 106),(R Z4121 u106 106),(R Z469 u106 106),(R Z469 u106 106)⟩,(R u90 Z1415 90),(R u48 Z2444 48),Z3433⟩,⟨(R u7 Z700 7),(R (R u32 Z1609 32) u64 64),Z2727,Z3690⟩,⟨Z951,Z1895,Z2837,Z3875⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4003,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1186,(R Z2302 u61 61),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z525 u91 91),Z4154,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1468,(R u121 Z2531 121),Z3505⟩,⟨(R u32 Z745 32),(R Z1687 u105 105),Z2757,Z3758⟩,⟨Z1013,(R u70 Z1950 70),Z2857,Z3902⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4023,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1261 121),(R u48 (R u46 Z2341 46) 48),Z3323⟩,⟨Z580,(R u90 Z1514 90),(R Z2620 u59 59),Z3575⟩,⟨(R u65 Z830 65),(R u100 Z1775 100),Z2787,Z3805⟩,⟨Z1057,(R u71 Z1997 71),Z2903,Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
