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
private def s2474264 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15704342535) (lf 286739) (lf 286739)) (lf 4094009381) (lf 8781650092566125297862) (lf 3080313)) (node (node (lf 1319057) (lf 138552827412566) (lf 1319057) (lf 1319057)) (lf 103366442500260) (lf 6376087639) (lf 3195149)) (node (lf 120407194820755) (lf 1135011022429847708) (lf 16175145191) (lf 3227973)) (node (lf 10773096719422698307588) (lf 15637995717) (lf 62129856929871) (lf 3375481))) (node (node (node (lf 1220741) (lf 14362001425) (lf 1220741) (lf 1220741)) (lf 7449485359) (lf 14497120404) (lf 208915598770236)) (node (node (lf 1243008891726479364) (lf 139653681234026) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 466969) (lf 122610245099679) (lf 3227927)) (node (lf 12684894365) (lf 8523341871) (lf 13355938164705535475754) (lf 3342675)) (node (lf 127004935774371) (lf 58829979623499) (lf 132507192090855) (lf 3383707))) (node (node (node (lf 237585) (lf 92369177608216) (lf 237585) (lf 237585)) (lf 8781505959783715651750) (lf 122060287959190) (lf 140754603065566)) (node (lf 5838725143) (lf 11584834534455804051482) (lf 811043) (lf 3211559)) (node (lf 14966579355) (lf 5033730115) (lf 1062978719843958954) (lf 3424613)) (node (lf 128105521225897) (lf 5167996997) (lf 8855513644349823500462) (lf 12483338298))) (node (node (node (lf 1302673) (lf 136350717116456) (lf 1302673) (lf 1302673)) (lf 1466419) (lf 6107521051) (lf 3227907)) (node (lf 7969822186296669536392) (lf 1548349) (lf 1892455) (lf 3473719)) (node (lf 3422855203) (lf 1679557) (lf 110016824881924623630434348) (lf 3342701)) (node (lf 129204227498147) (lf 6376005711) (lf 141303419347153) (lf 17046741118)))) (node (node (node (node (lf 1335431) (lf 16643981319) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 12396716465226540220432) (lf 25233924152)) (node (node (lf 1812127763) (lf 131956025983066) (lf 1812127763) (lf 1812127763)) (lf 103366442385556) (lf 6376054815) (lf 3326221)) (node (lf 981871590655615122) (lf 4228341791) (lf 15638257833) (lf 3211591)) (node (lf 11611218085) (lf 15638077637) (lf 62129856897071) (lf 3473785))) (node (node (node (lf 73735) (lf 15435874321) (lf 73735) (lf 73735)) (lf 4228243495) (lf 14497120404) (lf 17181941948)) (node (node (lf 10537345173) (lf 138555109113976) (lf 10537345173) (lf 10537345173)) (lf 8120639513) (lf 140202699579551) (lf 3473689)) (node (lf 4228128799) (lf 105015844126878) (lf 131407546245347) (lf 3473751)) (node (lf 1035923583015338118) (lf 120410416455883) (lf 140203907735783) (lf 3506559))) (node (node (node (lf 1286289) (lf 126454038577176) (lf 1286289) (lf 1286289)) (lf 3288703017) (lf 1777879) (lf 141304359002361)) (node (lf 118208171532435) (lf 105016045559979) (lf 7181459491) (lf 3424553)) (node (lf 2214846489) (lf 5570650179) (lf 68727060930667) (lf 3359079)) (node (lf 8560118009301034123400) (lf 630853) (lf 1974385) (lf 14630821978))) (node (node (node (lf 1433735) (lf 119859250413626) (lf 1433735) (lf 1433735)) (lf 3959840787) (lf 14899962010) (lf 3416479)) (node (lf 50031738724379) (lf 68723570860077) (lf 13208364209366475784230) (lf 3522875)) (node (lf 11476967587) (lf 12027664488512300269574) (lf 139104127639757) (lf 3342703)) (node (lf 129205167055019) (lf 7449731147) (lf 9445818464107210014896) (lf 10200743943)))) (node (node (node (node (lf 1597603) (lf 17046683655) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 6107619411) (lf 141303956054201)) (node (node (lf 10134659219) (lf 128658296356966) (lf 10134659219) (lf 10134659219)) (lf 4228177943) (lf 69825364451415) (lf 3260687)) (node (lf 4093911069) (lf 1040447) (lf 16712016041) (lf 3293515)) (node (lf 56627600613411) (lf 15638143113) (lf 61030076833871) (lf 3219847))) (node (node (node (lf 1122439) (lf 16107044881) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 47834326425623) (lf 210015244632158)) (node (lf 1677910035) (lf 66524279021593) (lf 778321) (lf 3195163)) (node (lf 6375596055) (lf 4094042145) (lf 130307900137643) (lf 3342685)) (node (lf 26940786663433) (lf 120410416439491) (lf 140203907735727) (lf 1187845))) (node (node (node (lf 1679517) (lf 138548666662936) (lf 1679517) (lf 1679517)) (lf 91882494582086001678942224) (lf 14564384921) (lf 141304291885304)) (node (lf 1253401) (lf 103916399583387) (lf 15772442819) (lf 3244331)) (node (lf 270365) (lf 13624729795) (lf 7315742765) (lf 3506535)) (node (lf 58827831894059) (lf 15906480331) (lf 1657386792662171696) (lf 15704563818))) (node (node (node (lf 1695919) (lf 136351925076026) (lf 1695919) (lf 1695919)) (lf 12550824099) (lf 1024091) (lf 3547567)) (node (lf 10404368998033204142098) (lf 11658900734477227884572) (lf 128108608643239) (lf 3375425)) (node (lf 15235080355) (lf 14430101703) (lf 1135039063399416012) (lf 3457393)) (node (lf 1417261) (lf 14027448523) (lf 9445818463007429755056) (lf 12482723847)))) (node (node (node (node (lf 172037) (lf 11274616849) (lf 172037) (lf 172037)) (lf 1433647) (lf 6107586579) (lf 136904768684216)) (node (node (lf 12013723795) (lf 139653412798566) (lf 12013723795) (lf 12013723795)) (lf 1396149973103722518) (lf 69825364418639) (lf 3178773)) (node (lf 10805813403) (lf 4228341791) (lf 61030211084331) (lf 3342673)) (node (lf 6912532515) (lf 1044953874094915720) (lf 69826438291535) (lf 3441021))) (node (node (node (lf 9739988966106397196292) (lf 16912449553) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040452267) (lf 1540278906820018198) (lf 1720444884026638398)) (node (lf 5838675991) (lf 136351858360472) (lf 1859683) (lf 3178789)) (node (lf 10805829783) (lf 1441185969377509408) (lf 129207851638955) (lf 3490145)) (node (lf 10920724719606218145800) (lf 1053955576194228418) (lf 140203773485263) (lf 10201636888))) (node (node (node (lf 385041) (lf 119858042454056) (lf 385041) (lf 385041)) (lf 132503030833321) (lf 16711884953) (lf 3162371)) (node (lf 10330428900450345582600) (lf 855787295844221098) (lf 195720318304292) (lf 3309873)) (node (lf 88521290481808) (lf 1613893) (lf 68727060930637) (lf 3441003)) (node (lf 96218878664867) (lf 1062963875027697860) (lf 141303419363565) (lf 16644087928))) (node (node (node (lf 270353) (lf 126458199326806) (lf 270353) (lf 270353)) (lf 12685041813) (lf 1024077) (lf 3227913)) (node (lf 102814874558611) (lf 139100906021037) (lf 1044962122311188646) (lf 3522881)) (node (lf 1351717) (lf 127008023044291) (lf 1135039063399170220) (lf 3391859)) (node (lf 7315234859) (lf 16040714443) (lf 203416228479026) (lf 14630469639))))) (node (node (node (node (node (lf 548899) (lf 15704580202) (lf 548899) (lf 548899)) (lf 7315365933) (lf 1712209) (lf 25233924152)) (node (node (lf 1450129) (lf 139652339056726) (lf 1450129) (lf 1450129)) (lf 103366442500244) (lf 8523604059) (lf 3244301)) (node (lf 120409073901723) (lf 1564735) (lf 132506789404841) (lf 3293509)) (node (lf 95119098552483) (lf 14564335815) (lf 62129856929839) (lf 3408249))) (node (node (node (lf 1351813) (lf 14362484822) (lf 1351813) (lf 1351813)) (lf 3154468903) (lf 1769620) (lf 141304224653501)) (node (node (lf 10268876947) (lf 136355548954736) (lf 10268876947) (lf 10268876947)) (lf 991289) (lf 140202699612367) (lf 3375385)) (node (lf 12684861589) (lf 8523341855) (lf 13355938164705535279146) (lf 3359063)) (node (lf 127005338443943) (lf 58829979639883) (lf 140203907735787) (lf 3408255))) (node (node (node (lf 368657) (lf 102264782405656) (lf 368657) (lf 368657)) (lf 1450033) (lf 118761685827734) (lf 140754603065534)) (node (lf 84023517438318590189256710) (lf 11584834534455803985946) (lf 7181492323) (lf 3227943)) (node (lf 12819095703) (lf 5570601027) (lf 1071985919098699946) (lf 3457381)) (node (lf 128105521160329) (lf 630859) (lf 9372026984762365821102) (lf 14362001413))) (node (node (node (lf 1433745) (lf 138549740404776) (lf 1433745) (lf 1433745)) (lf 483379) (lf 12765570287405265141786) (lf 3318163)) (node (lf 7969822190145161576584) (lf 4094124077) (lf 61029808136231) (lf 3506487)) (node (lf 2886000675) (lf 1630279) (lf 139104396091627) (lf 3211631)) (node (lf 129205167038635) (lf 7449747535) (lf 141303419314385) (lf 1187847)))) (node (node (node (node (lf 1597575) (lf 16644104312) (lf 1597575) (lf 1597575)) (lf 15906218155) (lf 16174948559) (lf 25233924152)) (node (node (lf 3422740499) (lf 136354072559706) (lf 3422740499) (lf 3422740499)) (lf 4228276263) (lf 8523604047) (lf 3162383)) (node (lf 1286173) (lf 8523341883) (lf 16712081641) (lf 3342663)) (node (lf 774711505958748292) (lf 15638143173) (lf 69826572574799) (lf 3506553))) (node (node (node (lf 188423) (lf 15436226662) (lf 188423) (lf 188423)) (lf 7449468967) (lf 1761367) (lf 16980476092)) (node (node (lf 1253525) (lf 139654620758136) (lf 1253525) (lf 1253525)) (lf 3825541145) (lf 1004422578034032798) (lf 3490073)) (node (lf 6375612447) (lf 139650795946142) (lf 131407546245323) (lf 3490135)) (node (lf 1384489) (lf 120410282221763) (lf 132507192058063) (lf 3539327))) (node (node (node (lf 1417361) (lf 128653061865496) (lf 1417361) (lf 1417361)) (lf 62125695672361) (lf 16711885015) (lf 141304359002353)) (node (lf 711652314142883974) (lf 105016045559963) (lf 15772475619) (lf 3457321)) (node (lf 2214846489) (lf 13356277955) (lf 62129722712109) (lf 3408231)) (node (lf 8560118009301034107016) (lf 893005) (lf 62129856946257) (lf 15435874309))) (node (node (node (lf 1695879) (lf 126456320278586) (lf 1695879) (lf 1695879)) (lf 1532083) (lf 14698496154) (lf 3449251)) (node (lf 50029859659795) (lf 68723570860061) (lf 1612345298024710182) (lf 3178813)) (node (lf 15235063971) (lf 12027736546106338197510) (lf 139104127639725) (lf 3375473)) (node (lf 129205167022243) (lf 6375989319) (lf 8892402629997261095088) (lf 10201653272)))) (node (node (node (node (lf 873787397950718084) (lf 17046757502) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 5839151171) (lf 140754200363224)) (node (node (lf 10403094675) (lf 131956831289446) (lf 10403094675) (lf 10403094675)) (lf 1396149973103820838) (lf 52232909938719) (lf 3293455)) (node (lf 270365) (lf 8523341871) (lf 1117024664621465768) (lf 3342667)) (node (lf 3154452519) (lf 1044953874766020804) (lf 61030076833839) (lf 3375485))) (node (node (node (lf 1237127) (lf 16107315312) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 52232641372183) (lf 210015244632126)) (node (lf 47830433718291) (lf 12416524441) (lf 778273) (lf 3277083)) (node (lf 6375858207) (lf 1441185969646010416) (lf 131407411962059) (lf 3318163)) (node (lf 26940786647049) (lf 129207314800843) (lf 140203773485287) (lf 1089553))) (node (node (node (lf 1679533) (lf 139648178307096) (lf 1679533) (lf 1679533)) (lf 97318524526761) (lf 136903762043033) (lf 141304291885296)) (node (lf 10330428900450345598996) (lf 105015911276699) (lf 15772442787) (lf 3309867)) (node (lf 270361) (lf 15235342531) (lf 8389533805) (lf 3539303)) (node (lf 58827831861283) (lf 14027432133) (lf 13577312605488510795824) (lf 16107044869))) (node (node (node (lf 927837191354318982) (lf 138550948364346) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550824083) (lf 745501) (lf 3383707)) (node (lf 87421711769747) (lf 12685107373) (lf 131407277777063) (lf 3408193)) (node (lf 12013887651) (lf 15503843527) (lf 1135039063399415980) (lf 3482023)) (node (lf 3288703019) (lf 14966989007) (lf 811091) (lf 12483354682)))) (node (node (node (node (lf 303109) (lf 11275477032) (lf 303109) (lf 303109)) (lf 3288719403) (lf 12470404365078690807826) (lf 1153058409375531192)) (node (node (lf 12013756563) (lf 131957099724906) (lf 12013756563) (lf 12013756563)) (lf 1396149972701069334) (lf 69825364418591) (lf 3195157)) (node (lf 10537361557) (lf 8523341883) (lf 59930564976683) (lf 3162451)) (node (lf 6912598055) (lf 1044953874766020744) (lf 69826438291503) (lf 3473789))) (node (node (node (lf 9740061023700435124228) (lf 16912621692) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226791) (lf 1540282755446259734) (lf 141304358887647)) (node (lf 2080563219) (lf 1531963) (lf 843875) (lf 3227941)) (node (lf 12819112095) (lf 1441184869865881632) (lf 1071986469458690250) (lf 3514795)) (node (lf 10920724719606218129416) (lf 1053962173398221003) (lf 140203773485231) (lf 11274616837))) (node (node (node (lf 647185) (lf 126455112319016) (lf 647185) (lf 647185)) (lf 797232803100295312) (lf 16711884953) (lf 3187075)) (node (lf 119309428007061) (lf 855787295844221082) (lf 195719646969892) (lf 3359031)) (node (lf 1335331) (lf 1459208065340948484) (lf 68727060930605) (lf 3457387)) (node (lf 102816082665643) (lf 1695823) (lf 141303419363561) (lf 16912449541))) (node (node (node (lf 401425) (lf 128657222615126) (lf 401425) (lf 401425)) (lf 12013838485) (lf 1024029) (lf 3293449)) (node (lf 120407060603027) (lf 139100906021021) (lf 1071984270166769830) (lf 3547567)) (node (lf 2751766563) (lf 127008023109831) (lf 1957999) (lf 3424627)) (node (lf 3288703013) (lf 14966972615) (lf 1859763) (lf 14630838362))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686315) (lf 7583965263) (lf 25233924152)) (node (node (lf 1712273) (lf 126458467762266) (lf 1712273) (lf 1712273)) (lf 101167016476820) (lf 6376054863) (lf 3260685)) (node (lf 120409073868947) (lf 516155) (lf 16712016103) (lf 3342661)) (node (lf 11342749859) (lf 15638143175) (lf 69826572574823) (lf 3424633))) (node (node (node (lf 1613957) (lf 14630469649) (lf 1613957) (lf 1613957)) (lf 4228243499) (lf 14497120404) (lf 17181941996)) (node (node (lf 1220755) (lf 138554572243056) (lf 1220755) (lf 1220755)) (lf 3825541145) (lf 140202699612319) (lf 3408153)) (node (lf 846764701413228692) (lf 140200551866543) (lf 13355929156955920744490) (lf 3408215)) (node (lf 127005338427555) (lf 58829979607107) (lf 132507192090831) (lf 3441023))) (node (node (node (lf 630801) (lf 117657945423896) (lf 630801) (lf 630801)) (lf 3288719401) (lf 999917878962077846) (lf 140754602934462)) (node (lf 118207768879251) (lf 11584825526706189451290) (lf 6913024067) (lf 3326247)) (node (lf 14966579351) (lf 6644342851) (lf 1941613) (lf 3506533)) (node (lf 6789194545579406164104) (lf 5436448837) (lf 9372026984762097385646) (lf 14362386518))) (node (node (node (lf 1695889) (lf 139649252048936) (lf 1695889) (lf 1695889)) (lf 417827) (lf 122610245001371) (lf 3326211)) (node (lf 7969822190145161560200) (lf 4094124061) (lf 1612349146651181126) (lf 3522871)) (node (lf 87650737709102135901454371) (lf 56630687883331) (lf 132507057873101) (lf 3285391)) (node (lf 102816082649251) (lf 5302214727) (lf 141303419314353) (lf 1105937)))) (node (node (node (node (lf 1335443) (lf 16912449543) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 16174948557) (lf 141303956185305)) (node (node (lf 5570224147) (lf 138553095848026) (lf 5570224147) (lf 5570224147)) (lf 4228276247) (lf 8523603999) (lf 3211535)) (node (lf 4093878299) (lf 516143) (lf 136905372803241) (lf 3162443)) (node (lf 1368103) (lf 15637979273) (lf 69826572574767) (lf 3539321))) (node (node (node (lf 319495) (lf 15704342545) (lf 319495) (lf 319495)) (lf 7449600047) (lf 52232641470535) (lf 2089087)) (node (node (lf 1286293) (lf 139654889193596) (lf 1286293) (lf 1286293)) (lf 8120639529) (lf 1144036915530023070) (lf 3522841)) (node (lf 2080595991) (lf 4228358193) (lf 130307900334283) (lf 3539287)) (node (lf 26940786663461) (lf 129206375243971) (lf 132507192058031) (lf 1105925))) (node (node (node (lf 1679505) (lf 131951596797976) (lf 1679505) (lf 1679505)) (lf 7583703085) (lf 14564384921) (lf 141304358969585)) (node (lf 963857191877664902) (lf 103916399648939) (lf 15504007363) (lf 3522857)) (node (lf 270367) (lf 13624713411) (lf 8389501035) (lf 3424615)) (node (lf 1400875) (lf 14027432139) (lf 62129856946225) (lf 15436128358))) (node (node (node (lf 1433759) (lf 128655343566906) (lf 1433759) (lf 1433759)) (lf 1466531) (lf 122060489179290) (lf 3482023)) (node (lf 50031738740763) (lf 8389107757) (lf 13208364209366475784230) (lf 3277117)) (node (lf 11476983971) (lf 14430036163) (lf 139104396091597) (lf 3408241)) (node (lf 837765199746654370) (lf 7449731143) (lf 9445818464107209818288) (lf 11274616839)))) (node (node (node (node (lf 1089541) (lf 10200743953) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 5839151123) (lf 140754200363192)) (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (lf 1396149973103820822) (lf 69825364451407) (lf 3326223)) (node (lf 237589) (lf 8523341855) (lf 1925227) (lf 3178833)) (node (lf 56628003282983) (lf 972891882010476680) (lf 69826438324303) (lf 3391869))) (node (node (node (lf 1368199) (lf 16643981329) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 1540282755446358086) (lf 210015244501054)) (node (lf 2080579607) (lf 16711622825) (lf 663585) (lf 3490079)) (node (lf 86441664369572614550798358) (lf 1441185969646010400) (lf 131407411962027) (lf 3375457)) (node (lf 10920724719606218145828) (lf 129207314768067) (lf 131407411994831) (lf 1187973))) (node (node (node (lf 918828892453732484) (lf 102265856147496) (lf 918828892453732484) (lf 918828892453732484)) (lf 132503030849709) (lf 2040025) (lf 141304291852528)) (node (lf 10330428896601853558792) (lf 105015911211163) (lf 1053968771877191842) (lf 3211569)) (node (lf 725166411895472272) (lf 15235375299) (lf 7584194637) (lf 3359083)) (node (lf 10994520702001000833058) (lf 15906513101) (lf 1657386792661942320) (lf 16107217008))) (node (node (node (lf 1187857) (lf 139650460008506) (lf 1187857) (lf 1187857)) (lf 12685090995) (lf 8389353549) (lf 3178761)) (node (lf 102815008792731) (lf 12685107357) (lf 1071984270166999238) (lf 3440961)) (node (lf 15235113123) (lf 15503909063) (lf 1080994218401956012) (lf 3539313)) (node (lf 3020251173) (lf 13893198023) (lf 811059) (lf 14362001415)))) (node (node (node (node (lf 565253) (lf 12482723857) (lf 565253) (lf 565253)) (lf 3288719399) (lf 14564237461) (lf 2072701)) (node (node (lf 801725406134829203) (lf 136355146301546) (lf 801725406134829203) (lf 801725406134829203)) (lf 1515577) (lf 122610245099727) (lf 3227925)) (node (lf 12684861595) (lf 69823216705583) (lf 61030076801067) (lf 3195219)) (node (lf 88859811084653856798556166) (lf 1044953874766004360) (lf 110620845065368920025317422) (lf 3539325))) (node (node (node (lf 11342651529) (lf 17046683665) (lf 11342651529) (lf 11342651529)) (lf 16040452263) (lf 122609976533143) (lf 141304358756543)) (node (lf 47830836371475) (lf 33539064487979) (lf 876643) (lf 3309861)) (node (lf 10671579287) (lf 1597507) (lf 1071986469458690218) (lf 3375461)) (node (lf 101716168335525) (lf 1053962173398212802) (lf 140203773452495) (lf 11275378728))) (node (node (node (lf 647175) (lf 128654135607336) (lf 647175) (lf 647175)) (lf 1080961229026328720) (lf 1794139) (lf 3195139)) (node (lf 6789122479188201341064) (lf 846779546229620890) (lf 1603340847549022244) (lf 3408183)) (node (lf 2617548835) (lf 1614019) (lf 8389501005) (lf 3506539)) (node (lf 129204361732267) (lf 5436465227) (lf 132507192074417) (lf 16912523388))) (node (node (node (lf 663569) (lf 131955757547606) (lf 663569) (lf 663569)) (lf 12685090965) (lf 1567320846086275100) (lf 3326217)) (node (lf 120409073885339) (lf 16980091053) (lf 1071983720075411622) (lf 3178821)) (node (lf 3020202019) (lf 8486466157489704943750) (lf 62129856929895) (lf 3473779)) (node (lf 4094042157) (lf 16040714439) (lf 1851570) (lf 15435874311))))) (node (node (node (node (node (lf 1204359) (lf 16107233392) (lf 1204359) (lf 1204359)) (lf 11611234469) (lf 7583965261) (lf 25233924152)) (node (node (lf 1543675923) (lf 128657491050586) (lf 1543675923) (lf 1543675923)) (lf 103366039732372) (lf 8523604055) (lf 3293453)) (node (lf 837756402579759250) (lf 4228341807) (lf 136904835915945) (lf 3162439)) (node (lf 11611185315) (lf 14564335813) (lf 62129856897103) (lf 3449251))) (node (node (node (lf 1105927) (lf 14630920282) (lf 1105927) (lf 1105927)) (lf 7449468971) (lf 1605780) (lf 140754468831420)) (node (node (lf 10537345173) (lf 139654083887216) (lf 10537345173) (lf 10537345173)) (lf 8120639529) (lf 140202699579599) (lf 3424537)) (node (lf 1302559) (lf 140200551866527) (lf 13355938164155175485482) (lf 3424599)) (node (lf 783718705347707014) (lf 12175256455500821782594) (lf 132507192090799) (lf 3473791))) (node (node (node (lf 9887797121271134814212) (lf 119856968712216) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7583703087) (lf 122060220711062) (lf 140203706269886)) (node (lf 118208171548823) (lf 11584834533905444192282) (lf 7181459523) (lf 3408169)) (node (lf 14966841503) (lf 5570617411) (lf 7584194667) (lf 3539301)) (node (lf 8560081976655523119240) (lf 663629) (lf 9372022478413690945710) (lf 14630469637))) (node (node (node (lf 1302663) (lf 117660227125306) (lf 1302663) (lf 1302663)) (lf 417811) (lf 14899962058) (lf 3350935)) (node (lf 1269787) (lf 8389107771) (lf 1612349146651181094) (lf 3391803)) (node (lf 11208532131) (lf 56630687948871) (lf 132507057873069) (lf 3309935)) (node (lf 129204361715875) (lf 6375989323) (lf 9445818464107210014928) (lf 1187975)))) (node (node (node (node (lf 1597587) (lf 16912539772) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 1080978823360118928) (lf 141303956185273)) (node (node (lf 82814444134824463330082835) (lf 139652607492186) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3422871575) (lf 52232909938767) (lf 3244303)) (node (lf 237595) (lf 516127) (lf 16175145129) (lf 3195211)) (node (lf 2751782947) (lf 15638143185) (lf 69826438324327) (lf 3187075))) (node (node (node (lf 581639) (lf 15704662122) (lf 581639) (lf 581639)) (lf 11879702699) (lf 52232641470487) (lf 69826438225983)) (node (lf 1237015) (lf 8120639513) (lf 1144036915261587614) (lf 3162395)) (node (lf 4228112407) (lf 4094107697) (lf 130307900334251) (lf 3391835)) (node (lf 22542605918217) (lf 129207314784459) (lf 140203907735759) (lf 1089543))) (node (node (node (lf 1417373) (lf 136349643374616) (lf 1417373) (lf 1417373)) (lf 7583703081) (lf 16711885015) (lf 141304224751857)) (node (lf 963857191810515078) (lf 103916399648923) (lf 15504007331) (lf 3162411)) (node (lf 2214830105) (lf 15235326147) (lf 7315742797) (lf 3457383)) (node (lf 58827831877675) (lf 13758980293) (lf 1657386792662171728) (lf 15704342533))) (node (node (node (lf 1695903) (lf 131953878499386) (lf 1695903) (lf 1695903)) (lf 1466515) (lf 745549) (lf 3514795)) (node (lf 50031738707987) (lf 8389107741) (lf 131407277777123) (lf 3350935)) (node (lf 12013854883) (lf 15503777987) (lf 139104396091565) (lf 3441009)) (node (lf 1053937981860438178) (lf 7449862223) (lf 9445818464106941382832) (lf 11275395112)))) (node (node (node (node (lf 73733) (lf 10201735192) (lf 73733) (lf 73733)) (lf 8707709976289488486564) (lf 6107586627) (lf 140754200232120)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 1396146674166186006) (lf 69825364451359) (lf 3358995)) (node (lf 499741) (lf 4228341807) (lf 61030211084363) (lf 3211601)) (node (lf 6912548903) (lf 1044949476048404616) (lf 69826438324271) (lf 3416479))) (node (node (node (lf 1630343) (lf 16644186232) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 1540282755446358038) (lf 1720444884026638398)) (node (lf 47830836387863) (lf 16711622809) (lf 193520355377184) (lf 3457315)) (node (lf 10805829787) (lf 1441185969645944864) (lf 131407411765419) (lf 3440993)) (node (lf 10920724715757726105608) (lf 981897982156300482) (lf 131407411994799) (lf 10200743941))) (node (node (node (lf 253969) (lf 117659019165736) (lf 253969) (lf 253969)) (lf 132503030849705) (lf 1777817) (lf 141304157634800)) (node (lf 10330428900450345598984) (lf 102816351084699) (lf 195720318304324) (lf 3244337)) (node (lf 88521290514576) (lf 1017924579749298371) (lf 7584194605) (lf 3391851)) (node (lf 10994736874783114616866) (lf 15906480325) (lf 1657386792527724592) (lf 16643981317))) (node (node (node (lf 139273) (lf 119861129461846) (lf 139273) (lf 139273)) (lf 12416606357) (lf 8389353501) (lf 3211529)) (node (lf 120407194837147) (lf 16980091067) (lf 1071984270166999206) (lf 3473729)) (node (lf 8338730055520019054755) (lf 127007486173379) (lf 1135037413930401964) (lf 3359091)) (node (lf 4094009387) (lf 14966972619) (lf 679987) (lf 14362402902)))) (node (node (node (node (lf 1122437) (lf 12483436602) (lf 1122437) (lf 1122437)) (lf 4228259887) (lf 1769668) (lf 8389500989)) (node (node (lf 1220629) (lf 138554169589866) (lf 1220629) (lf 1220629)) (lf 466985) (lf 140202699612375) (lf 3326229)) (node (lf 10805813397) (lf 69823216705567) (lf 13355938164705535475786) (lf 3277139)) (node (lf 96218610196643) (lf 1663051) (lf 110621361574202983892762670) (lf 3359103))) (node (node (node (lf 6198790635083801870468) (lf 17046839422) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040583343) (lf 122060287959238) (lf 140203773386943)) (node (lf 5838659603) (lf 11584834534455804051498) (lf 811075) (lf 3326245)) (node (lf 12819095707) (lf 4765294659) (lf 1071986469458493610) (lf 3391845)) (node (lf 101716168335497) (lf 1679437) (lf 140203773452463) (lf 12482723845))) (node (node (node (lf 9961593105864873607174) (lf 131952670539816) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1080961229026295952) (lf 6107586635) (lf 3219847)) (node (lf 7969714099905612644488) (lf 855786745484361882) (lf 195720318058532) (lf 3424567)) (node (lf 2885984291) (lf 13758931139) (lf 8389500973) (lf 3539307)) (node (lf 102815948431523) (lf 5436465223) (lf 141303419347177) (lf 17046683653))) (node (node (node (lf 1187977) (lf 136353804124246) (lf 1187977) (lf 1187977)) (lf 12684927125) (lf 1826911) (lf 3178765)) (node (lf 102815008776339) (lf 16980091037) (lf 136905372803303) (lf 3195205)) (node (lf 3020234789) (lf 14564253893) (lf 69826572574827) (lf 3252619)) (node (lf 7315267629) (lf 16040845519) (lf 2039929) (lf 15436144742))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1822457c29d0501 0xd3429d46098546 0x1e843c048b1869e 0x22ce2fc86030eee) (w 0x17a45ac66b0f31 0x1e4434648b78d1a 0x22e6002805f0cba 0x10fa45dc1990336)) (q (w 0xc6c31948bd86ea 0x23062518466917f 0x15a402a48c38766 0x1e0430048c58ad6) (w 0x1b6a464c673118f 0x23363c088cb8f42 0x19fa467c6070526 0x1402386590f1e))) (q (q (w 0x13441da854091a3 0x235632c800491a7 0x1a0246bc57d09cd 0x1a34340c0470cbe) (w 0x8541e880548d1b 0x231246cc53d0a86 0x132c2fe48db85f6 0x237e0cb829291bb)) (q (w 0x1d0a470c0b90529 0x41423448e38cda 0xc9c254864691cb 0x1d3e3b9874e91cf) (w 0xa4c27388e98dc2 0x30405f88ba91d7 0x1cfc3cb878291db 0x23c6167846891df)))) (q (q (q (w 0x4a479c3d10c49 0x193432048f5899e 0x23e611f807291ef 0x1e4c3aac7a10ea9) (w 0x12f42a6851e91f7 0x23fe2d0854291fb 0x240625e85470a41 0x1bf247cc3fd11f1)) (q (w 0x752481c70d0f1e 0x112c22049058436 0x197425f8004920f 0x294211465f8cbe) (w 0x242e25d84d89213 0x110a486c7a10e91 0x17ba487c375089e 0x112422149118b52))) (q (q (w 0x123c1b384349227 0xdd427c49158822 0x24663c387a4922f 0xfbc272491b8e4e) (w 0x244a48ec367086a 0x16a427d491f86ea 0x1e0430549218a02 0x17e2492c6731247)) (q (w 0x1dfc361492784c2 0x24a63b987888d87 0x111a495c4bb09b5 0x1e1c3b7492d893e) (w 0x24343c0492f8f0a 0x24ce3d0879e9263 0x182c31989358f02 0xad430c49378b0a))))) (q (q (q (q (w 0x24ee1b184429273 0x13da49ec9350c09 0x249436d493f8af6 0x24a649486ca9283) (w 0x18d24a1c47f0881 0x11fc31a49458906 0x25262258618928f 0x1eea4a5c7970f29)) (q (w 0x19b436541b7836e 0x253e17b82da929b 0x2546339879f0c69 0x24d630289350c69) (w 0x154c4854953890e 0x1ac63c886b092ab 0x18ca4abc26b05b5 0xcaa4acc63507de))) (q (q (w 0x144449c495b828e 0x19ac3c2860292bb 0x65c3dd495f8dea 0x1bd24b0c7cb0a22) (w 0x1aba4b1c7850f0e 0x19ac3c246af8f1e 0x243e487896092cb 0x258636d87a10de1)) (q (w 0x184a4b3c58f09d9 0x246431949698a16 0x25ae225895c9233 0x1e2c4b6c73b0d55) (w 0x25c630280d912df 0x1cfa2b7c56f00a9 0x243c30949738f2e 0x24f4318490f889e)))) (q (q (q (w 0x19bc3c5860492eb 0x14440db49778d56 0x18c20dbc01b002e 0x25e624584b707c6) (w 0x1ca4bdc4ff0c25 0x24cc39a423b8476 0x6400b897092fb 0x2326464879e92e3)) (q (w 0xabc4b8497f8c66 0x26061ba84f492e3 0x19024b8c15312e1 0x18d24c1c4a70b7a) (w 0x16142734985890e 0x144430a49878976 0x262e25d84ea9313 0x17f24c6c4bb09c9))) (q (q (w 0x15b42b7498f8972 0x7400d892a8adf 0x264e499873c9323 0x18c2364c7870d91) (w 0x19c436649958b32 0x265e0a980d88d9b 0x19cc3cf89470881 0x5c0a980d90d46)) (q (w 0x26663e180af0032 0xce4127895d0f75 0x364353866b0dea 0x1f7c32687d302a6) (w 0x113c00c80171332 0x1f1a4ccc3110f86 0x1f6c483849f08e2 0x2bc4cc87df0c92)))))) (q (q (q (q (q (w 0x243c0db49998f86 0x265a0dbc6130d96 0x5c0db866d0d52 0x2bc3e189990032) (w 0x1f2a0dbc7c30896 0xa840db46a99322 0x199c34a41b78172 0x25c43eb466780be)) (q (w 0x154c31041b7836e 0x1e9a365c2e70d2b 0x19b63a186330cda 0x1cf23a1c0ab0845) (w 0x1e84391490f921a 0x1c9e3c3872692e3 0x18d248dc91b0869 0x266624389978622))) (q (q (w 0x1e4a47bc5a311ed 0xadc30b499b9266 0x267e1888632933b 0x18024d0c31b1309) (w 0x259430049a38f12 0x269e4648634934b 0x19a44d4c7830c01 0x26b647786009357)) (q (w 0xcd24d7c47f132d 0x140427b49b1860a 0x26d61ba84429367 0x13d24dbc44d0885) (w 0xe0c22349b986e6 0x16b40d343838882 0x441bc84f509f2 0x26f60d284f69377)))) (q (q (q (w 0x32a4dfc1a509f1 0x1e3c38640998132 0x18de18586368e1b 0x167434987330ecd) (w 0x26ac3ca476780be 0x235632d88d49383 0x135a4e1c467104d 0x180441b49c5935a)) (q (w 0x27260e3881a938f 0x270e23f84831385 0x244233fc67f008d 0x244604280830c96) (w 0xdf24e5c15301a5 0x113c4e6c1a90022 0x19cc3c08607106e 0xd8c14e84e90e92))) (q (q (w 0xe5c0e5857b031a 0x1f9c28785ef038e 0x20c03f806500c6 0x72a4e7c4e1010a) (w 0x2bc22349d1856a 0x275617b862893a7 0x12f426b8359139d 0x273e39f8179105e)) (q (w 0x15142a686251075 0x72a4e7c82f139e 0x275e041807f0a1e 0x27660a6830f0671) (w 0x13a24edc58f133d 0x17ac1b1818d0af6 0xd642878397038e 0x20ec2bb854d09ae))))) (q (q (q (q (w 0x12c4ed883f0c96 0x214041807f009a 0x1e7c3a4873f097a 0x20dc30087810ce6) (w 0x273c41789d70c22 0x27341cb44e982f2 0x1f9c2278511038e 0x20c03f806500c6)) (q (w 0x27361ac84e1010a 0x1af4331870306b5 0xcfc1e281fb0302 0x13942e785d102ba) (w 0x19ac3a4876f09ce 0x18043c087850ce6 0x1ec426b89cd106e 0x15f40d5873f02f2))) (q (q (w 0x12f427488330a8e 0x1a6405044e9905e 0x196e06b865b029e 0x198e10081fb0675) (w 0x16a448885770bd5 0x214041804d0096 0x27361b184388d33 0xa5c28483970bee)) (q (w 0x208c042807f0552 0x17dc1518296939f 0xc0c130829a93af 0x13cc27886470bfa) (w 0x20c03f81c50396 0x11fc243883f0566 0x273c40b89d7086e 0x7ec19944f19046)))) (q (q (q (w 0x14240e544f38402 0x17a4e7c08300fe 0xacc4e7468d8d1a 0x1c8c27880b9102e) (w 0x18043c086730db6 0x13c6411817906b2 0x13c40c68509038d 0x20ac0bc808300fe)) (q (w 0x14241ba839689e3 0x1972391c08500fe 0x1c8c278465d8f22 0x13c627483591056) (w 0x140c26b85471065 0x151c26b4723897a 0x188c16c49cf897a 0x207c2f585ef0aee))) (q (q (w 0x18cc13082630af6 0x1e7c19583110526 0x18143c086730db6 0x18c030804d0096) (w 0x20fc14e80850106 0x1c8c4e788330d32 0x7bc0e5882f0e7e 0x1c8c0e3818d0342)) (q (w 0x1fc031804b09e2 0x1cfc0bc882f0106 0x1b7a278c4e91056 0x274234cc2931232) (w 0x20ac27888370a0e 0x5e4041807f09d2 0x13c6324862489d3 0x17e2391c2e10501))))))) (q (q (q (q (q (q (w 0xbdc40f89d184c6 0x2776327862493af 0x18824efc3550bf9 0x278e41d89e18a9a) (w 0x1a8a4eec9dd1065 0x4a4f2c6db0f42 0xcd24f3c26d04de 0x1e1433583050dea)) (q (w 0x27ae0a989e98c16 0x109a4f6c19709d5 0x112441149ef86b2 0x27ce2a2862a93e3) (w 0x36e06d89d7050d 0x33a4ebc9e3105d 0x2ac14280dd04de 0x20403f80610fce))) (q (q (w 0x26c60a989b093eb 0xbdc40f82ad13d5 0x115441b879513ae 0x27c421589f5102e) (w 0xb840bc84e91036 0x2e4182829493af 0xa5c0d780d493d7 0xa24130809f0172)) (q (w 0x1b6c35589d70502 0x1e043c586730cde 0x27d440b82b10c0e 0x10ac274881b02f2) (w 0x275e22a883713e2 0x119a4fac29d1395 0x45c17849f788fe 0x27ee20988d493f3)))) (q (q (q (w 0x1aac04f80b913e9 0xa74303878b0cde 0x275c4f88455106e 0x6bc32d865893fb) (w 0x2e414b800513ea 0x9844938413082a 0x1f8c3d889fd050e 0x1de40bc882f097a)) (q (w 0x1e0433986db02f6 0x181c3c5866f0d56 0x13a440d89d7053a 0x196622a883713e2) (w 0x196632c8457102d 0xc1414981ad0665 0x36c17b85f7103e 0x9d4170829d02f2))) (q (q (w 0x19cc36d84bd13c6 0x1e1433586f50f02 0x36e170829d0c0e 0x15ec2d484e71055) (w 0x20fc419864b0c86 0xc0c185824f035a 0x207c0a983350676 0x12f44f0883b05ee)) (q (w 0x1bd43c086730e92 0xa7430387850cd6 0x196406d881705c2 0x206c22a883713ae) (w 0x20bc3bc879509d2 0x9d6158860a81b7 0x36a274c58f09cd 0x22d43a040db9356))))) (q (q (q (q (w 0x6b60d685d08cb3 0x278232dc2630529 0x115441b466f8cb2 0x208a36dc0db0d57) (w 0xaac06c48b5889e 0x26ae05c89ca924f 0x20fc4ebc4870c61 0x19ac3a084d893c7)) (q (w 0x20ec2a689e10f32 0x27d636d882f097a 0x20cc41f857f13ad 0x13924fec64f0c92) (w 0x9f430a49ff8b1e 0x280e0cb84e69403 0x206c419882b0afa 0x1d24288850b0a0a))) (q (q (w 0x280426c873d0ce6 0x280636d882f097a 0x1e7c339873d09b1 0x12f450089fd140b) (w 0xb844fa86db105e 0x19c633886f893fb 0x17f237cc7ab066a 0x340078a0189aa)) (q (w 0x15142a389dc940f 0xb8441789f513fa 0xabc30348b5916a 0x1cfc334878313bb) (w 0x1b6c41784bd09b2 0x18924fac8b5106e 0x54c19a49fd8c96 0xabc505c30b1413)))) (q (q (q (w 0x28344fe883e941b 0x27743c2866b0dea 0x20ec41982f7103e 0x27d42a2854d0a8e) (w 0x20bc17088b5106e 0x22d618589448f0b 0x15142a6862b1075 0x13623c2c785105e)) (q (w 0x1cfc26c49f5897a 0x19a630287830cd2 0x18a2336c66d09b1 0x26b426c473f8c92) (w 0x283e41784bd141b 0x1aaa508c2b50c29 0x1aae36d8785141e 0x205a3c2c2e10c55))) (q (q (w 0x1aae3558a0f8156 0x17f2509c57f0c61 0x142c4194a1582d6 0x286612785d0942f) (w 0x20c2d185630bd9 0x5d42fe4a1b810a 0x287e05c8436943b 0x6e2510c9710f01)) (q (w 0x133447a4a23849e 0x1de247ac7e70f6a 0x1352512c7250f2e 0x17e2513c00d001e) (w 0x1b8a3bbc6730eee 0x139a514c72b0e76 0x265a515c4bb0332 0x14ea339c6730f3e)))))) (q (q (q (q (q (w 0x20ac4178a2d8996 0x1d32517c5850afe 0x28ce3d28a318f0e 0x1e9436fc7870dbd) (w 0x206c25d8a02946b 0x113c1cd4a378a22 0x21403f83750a0a 0x19ce33987809473)) (q (w 0x18c251dc54509ad 0x19ae3a6866b0f4a 0x17ba51ec5850c61 0x20c3278a3f89fe) (w 0x23243184a41810a 0x114e229899c9487 0xe5229ac53505bd 0x2ac15c4a4586b2))) (q (q (w 0x292605580e4948f 0x2941434a4b902e 0x15f426184e4949b 0x29463298612949f) (w 0x1e7c529c7a10ed5 0x27b252ac5cf0f3f 0x168c2f649ed8976 0x25c439a4a57905e)) (q (w 0xadc22c8a4894b3 0x135a524c08100fe 0x23ec2904a5b8aa6 0x297e2a384d894bb) (w 0x17f2530c26b05b1 0x1cec39c4a6384d6 0x1a3e347805e8e73 0x299614a88ed0525)))) (q (q (q (w 0x20bc2a380db13e9 0x27d613785fc81b7 0x13923b8c7730ee1 0x15ec5174a678b0a) (w 0x206c288839a945f 0x29ae3b886f694d3 0x20ba536c2f70651 0x15ec2c785ed0ac6)) (q (w 0x1d22537c0850106 0xd741be4925924a 0x1f9c032839b073a 0x1ca2538c08500fe) (w 0x9b42fe4a738e9e 0x23d4533882a94eb 0x16cc3204a678972 0x29e604d810694ef))) (q (q (w 0x20ba53dc0610092 0x16142bf882b0996 0x29fe29c82de94fb 0x25fa540c5530b9d) (w 0x1bec3724a838622 0x22f622488bc8dcb 0x1a9a542c53908d9 0x1e1c3a046a78f0e)) (q (w 0x1ed43f389e68e83 0x2a1e25d8a5a93cf 0x1902544c24f0bad 0xc0c3234a8b8c92) (w 0x2a3e32b8640951b 0x960108025084d 0x8601081230add 0x243e272890f09ad))))) (q (q (q (q (w 0xee2548c4551115 0x1e3c3454a93869a 0x27445128a1e8d17 0x12ec25e889093a3) (w 0x2a564058072944b 0x190a54bc44b0845 0x8ea54cc5b1064a 0x4fc234423b806a)) (q (w 0x23ae26188ea9537 0x17e254ec2ff0c51 0x9842fe47798ef2 0x2a861828292953f) (w 0x2a9614f8aa384c6 0x184a553c2e710d9 0xf7c21a4aa98c9a 0x2ab624284b71557))) (q (q (w 0x22fa48cc9190e99 0x126c31a4aaf94aa 0x51c483449b8646 0x152559c1431563) (w 0x119c10a811d11e6 0x2ade3148ab588d2 0x2ae6028804f0ae9 0x2aee131831b0581)) (q (w 0x1d363c3874d09cd 0x136426f84bf06b5 0x1c1e3c78706957b 0x15c62b880530ae5) (w 0xb7c16c811d11b1 0x18844a5876c8ae7 0x12ec2734abf8ba2 0x1d2652987489583)))) (q (q (q (w 0x552529c553157d 0x191a08cc1370232 0xdb421f4155893e 0x2b160f582d89587) (w 0x18c2521c4831485 0x113c30d4ac78b1e 0x16cc323461b8a22 0x1e5c3ca86209593)) (q (w 0x2b364cd86209597 0xe6a567c1ef05b1 0x372568c40306c6 0x1e4437f4ad3807a) (w 0x2b562fb8a1e8dff 0x2b5e10f821d0525 0x1c0a380c77f0e01 0x197400247038e66))) (q (q (w 0x2b662a486208cbb 0x1e0c3cb87950d29 0x11c39986868d2b 0x287c2fb82968d0f) (w 0x2b6e26584fc8f2b 0xc8c56ec48d0c69 0x8b4115829295bf 0x2b8e10581ee95c3)) (q (w 0xb62345c68b00bd 0x159c02a4ae583c6 0x50416d4ae78aca 0x2b2e565878295d3) (w 0x11aa3abc7970ead 0xf40724aeb8a62 0x2b2e565860495db 0x12da3adc7730eb5)))))))) (q (q (q (q (q (q (q (w 0xecc2004aef92fa 0x132c2da853a8803 0x1e7c3194af18766 0x2bd61d9846695e7) (w 0x17d4132818109b1 0x17dc4e684fa95ef 0x273614c8295031a 0x462549c3cf1525)) (q (w 0x8c0c541198102 0x62e01a81a88047 0x9720abc08102ad 0xcc06741a98106) (w 0x69e01a81a6819f 0x32a066c0330199 0xdc47c40cb8066 0x23e60f9890484bb))) (q (q (w 0x56201fc031007d 0x20c12f41598102 0x96e041825a84bf 0xdf2207c085081d) (w 0xcc04c437d806e 0x24163258a1a8133 0x102201dc0170075 0x5c01c440980fa)) (q (w 0xd6e00e835a8073 0xda21b5c02f06d5 0xb40ce4369805e 0x60600d8180833b) (w 0x942050c0190141 0x132c47f425180f6 0x30e01580c291ff 0x253a4dfc4cf137d)))) (q (q (q (w 0x130c4b3494f84d6 0x281e04d8a0692cf 0x23b245dc02d1175 0x2c4dd48ed8056) (w 0x243e25d890e9377 0x12330c6610009 0x1a1402340058cca 0x1a0e34180468ccb)) (q (w 0x17a023c689008d 0x1a4c02f46858d22 0x23e34b808e80bf 0x59209ac6b50269) (w 0x1c8420d41658d6e 0x1a4638d841a8d13 0x106a349c71d0835 0x1df42fc441b8e3e))) (q (q (w 0x17e63bd85f88d2f 0x1caa0b2c77302c9 0x1cec09a46b58e76 0x1ab637d86ac826b) (w 0x23a35bc6fb0dd1 0x1e5c373408f8f42 0x1ba63cb872e8dcf 0x17e237dc7970ef1)) (q (w 0x1e3c36745f98f0e 0x1a463c786908d9f 0x1c3a34dc7910d35 0x1e44349470f8f22) (w 0x19e63bf86788d27 0x1a8234ec77f0d39 0x1dfc35d46a18efe 0x19863bf86608d77))))) (q (q (q (q (w 0x1a12332c7650cc9 0x1ccc33d46858eca 0x1c4639987108cf7 0x1a7a02fc73300bd) (w 0x1bbc33e469f8dde 0x1b1637786c48cfb 0x1235fc6ef0d7d 0x1bbc02340058dde)) (q (w 0xce0198012808f 0x4a035c06b0025 0x9c00946ef8f5a 0xc60188012804f) (w 0x4a01ac0350025 0x19c0094037806e 0x1a6034801280cf 0x4a38dc7e50025))) (q (q (w 0x1fec009471d8fce 0x1c863f980128e3f 0x4a395c7ef0025 0x1fac009472f8ffe) (w 0x1cee40180128e67 0x4a3b2c8130025 0x203c00947739016 0x1dee3fb80128ef3)) (q (w 0x1ca009c8070025 0x240394007800e 0x2e00580728013 0xe201dc0290075) (w 0x1dc01d40398052 0xe603b80388077 0x1bba01fc01f007d 0x1ebc0134015802a)))) (q (q (q (w 0x7e00f8030804f 0x1c72018c7b30e35 0x1f2438f40738f6a 0x1c6e3e087208ddf) (w 0x1cba38ec7bd0e55 0x1ee4399471f8f9a 0x1cae3e8873a8e43 0x1dca397c7e10ec9)) (q (w 0x1f743bc47338fb2 0x1d963e2877a8e77 0x26ea009c7d50025 0x5fc4854773899a) (w 0x6e450f80388ef3 0xcca3bdc29f032e 0xa7c0cb829312c2 0xcea3bec263060a))) (q (q (w 0x150a3bfc1530556 0xd5a3c3c53b0416 0xa7c199478f876a 0x141430c4791860a) (w 0x8a3d0c4550f2f 0x1eb614282830422 0x26c442647af814a 0x15e23d9c29d056e)) (q (w 0xa5a3dac53b0f0e 0xd427e44318862 0xe1427e47b9806e 0x9bc3d747bd89ee) (w 0xd7c3da47af801a 0x81429e435f869a 0x134426980128f6b 0x1f1605c88468f83)))))) (q (q (q (q (q (w 0x2b4549810708d5 0x21023e4c423083e 0x1b823e6c29f0542 0x5ec0e9829702ca) (w 0x59613184bd031e 0xa0c144826d0045 0x17f40b582808513 0x133427a47d184da)) (q (w 0x1f661ae83948fab 0x17f23eec3610729 0x19c25747e189a2 0x134c53a47e580d6) (w 0x171403684ae8fcf 0x27b444c47eb87fe 0xc6c31a47ef90ca 0x154c2a6889a8fe7))) (q (q (w 0x1fee25e84d68fef 0xb9c4f047ff8e56 0x201e2a684d69007 0x1fec450480b944a) (w 0x204e0a08106901f 0x22644d8c57d0a3d 0x22824ddc8a1114e 0x203e40789ed8a9a)) (q (w 0x13a250dc471110d 0xfec1be44e98986 0x2be60a280cc94eb 0x2bee01b80330885) (w 0x7b257ec50109e9 0xfdc57fc5430f0e 0x2b9c29e4b0180e2 0x69427e4b0383d6)))) (q (q (q (w 0x2c1e238888e960b 0x2c2615482a71081 0x17aa585c0b90875 0x1a321c3c3870716) (w 0x15ca586c407080a 0xb9c199457383d6 0xfec1cd4b0f860a 0x11c444543f387e6)) (q (w 0x2c4e0ee853e9623 0x223a58ac2630525 0x21da58bc8830902 0x2c5e58b8483090e) (w 0x1bea58cc4bb10f1 0x1a3a58dc7830976 0x16cc44346a18d42 0x2c7625d84bd110a))) (q (q (w 0x1bba58fc24f0ef9 0x209c00580070012 0x1f403c84b6904f 0x2c8e28286129643) (w 0x3bc4684b2588aa 0xc7c18e868c81df 0x2ca618d8294964f 0x19fa595c6710f55)) (q (w 0x65c2744b2d8e1a 0x2cc6127877e965f 0xcca599c7070df9 0x1a2c37e4b35849e) (w 0x6540c888b8966f 0x2ce620b86fa8323 0x15f450c44c7898e 0x20a43fe868c9677))))) (q (q (q (q (w 0x2cfe2258612967b 0x15862b080470ec1 0xc2c3b0c2ad1269 0x2d0e20c86609683) (w 0x2d1623f80af120d 0x13d25a3c57f117d 0x11542114b498b42 0x11ac04988129697)) (q (w 0x2d2c091805511e6 0x189410a8025156e 0xfdc5494ab78c52 0x2d3e4628626969b) (w 0x2ad63148ab50c49 0x173a5a8c35909bd 0xd25a9c555080e 0x21025aac00b000e))) (q (q (w 0x78429e4b578172 0x113c59141e189a6 0x2b8435080c296b3 0x39c16040c3852a) (w 0xd1437d46a185c2 0x88411581b4868b 0x2d76073846896b7 0x6ea5afc4bd1139)) (q (w 0x26d20ddc07700f6 0x2bc4a149b588a2 0x1b743d182950c6a 0x2d860b681ec9287) (w 0x260232fc4c10cbd 0x246c4ca4b638a02 0xfb421a44998932 0x147628e81d69237)))) (q (q (q (w 0x106e00080030835 0x352162c1630589 0x6600c8017036e 0x1cca0dbc58f1129) (w 0x2438e4b658012 0x4cc24288b696cf 0x4b404480f096d3 0x2dae1738a08825b)) (q (w 0x1882467c197119d 0x3c25b6c2e90abe 0x2dbe15f82c304d2 0x2ca25b8c30b16d5) (w 0x157c3bc4b2984c6 0x18840fc82be96e7 0x73429e41f985d2 0x180c4668b1496eb))) (q (q (w 0xf1c25b48cd832e 0x2de60a0846a96ef 0x23825bdc4d30bf9 0x44c25b4b7d8636) (w 0x2e0636781d696ff 0x11aa5bccb7908cd 0x116c3cb4b839026 0x2e1638483688f2f)) (q (w 0x1742586c07d1619 0x10d2125c24b0ab6 0xf3c2354b878826 0x13625c5c0551713) (w 0x12ec44c465f8cbe 0x2e3e224841e971b 0x1a0a5c8c09f084d 0x65c58a4b938cf2))))))) (q (q (q (q (q (q (w 0x2e5e0a98338972b 0x15542eb4b998556 0x2e6e45b8b0d0d02 0x261c2a981ad1215) (w 0xba42ad8620973b 0x11ec23c867e85d3 0xaac5b84b9f85d2 0x2e8e27f86189743)) (q (w 0x10e25d2c57f0c65 0x18ca5d3c02f0056 0x175218ec31d0b1a 0x173a5d4c07d00f6) (w 0x238c34b4bab8ee2 0x11d423b8b26975b 0x2ebe2a985d6964f 0x75e0af81f503ad))) (q (q (w 0x107a0fac4950c61 0x168427b4bb186b2 0x125624a89949767 0x2ed6004800b0065) (w 0x2bfa5dbc361171d 0x130c46b4aff8bf6 0xf601e839891af 0x2ee614a8229052d)) (q (w 0x10fa5ddc13d0195 0x1af40c04bbd8896 0xf2408b8bbf8d0e 0x18845d4820102ba) (w 0x135c4c88987173a 0x28c44a587711216 0x1e943d187a70e82 0x2e762c284bb0aa6)))) (q (q (q (w 0x18c42a984b10b9d 0x17e25e0c585173a 0x1bfc1ad428b8516 0x10b414546ff8792) (w 0xcfc37f870906d2 0x1d0451884d7130e 0x154c1f58bc10ede 0x2e7431986310976)) (q (w 0xcb42e8428b8b0a 0x28c44a5876f0c42 0x18cc14584e50e96 0x154c25d8585173a) (w 0x10b62658b488517 0xd6a37fcbad09ad 0x1e7c50c47098782 0xc3c34546378c6e))) (q (q (w 0xcea5a4c2951772 0x1db20a7c2ef029e 0x9c401b4b9d92e6 0x135a5d6c5fd012a) (w 0x2f0e25c8bc19762 0x255c16e823715c5 0x88c0b181d4978b 0x173c49786028447)) (q (w 0x2f1e1738b1e925f 0x2f2616d820905bd 0x1525e5c34b06f9 0x22e25e6c2fd05fe) (w 0x13aa45cc36506ce 0xa0a539c43914e6 0x2f4615b8bcf8156 0x11aa5e9c26b0e35))))) (q (q (q (q (w 0x154c0094bd587ee 0x2f66288861897af 0x1e425edc5b30c85 0x93c0da4791849e) (w 0x12fc26088d497bb 0x2f8635c818097bf 0xcd437a896513b9 0x24f44cb4be382a6)) (q (w 0x22ce20888b297cb 0x14f25f3c3110525 0x2b843194be983d2 0x27043104beb8642) (w 0x2fb617386209383 0x2fbe1238ae10ba1 0x18c2166c2cd03d9 0xcd25f8c58b0916))) (q (q (w 0x4441994bf38226 0xc7c56e41118672 0x2b7614e81c4863f 0xa5a5fac7770f01) (w 0x30421b4bf79196 0x2fee1a083a697f3 0x199437643e987d2 0xc8c05a82948ddb)) (q (w 0xa54098863497fb 0x165434541318646 0x2ffe2bf89008647 0x1c7a600c481143d) (w 0x4e40674c038976 0x18144b183348273 0x7a419282de980b 0x302611f832a980f)))) (q (q (q (w 0x1392361c6c30339 0x140c27b4c0b87d6 0x303e2d18656981b 0xb62608c1a309f5) (w 0x1e944cc4c13864a 0x25ee327897a982b 0x273260bc2f7050d 0xcca4e6c6df0e4e)) (q (w 0x1bca60cc229043a 0xccc3108c1b9296 0x191c2ed8644983b 0x4a40958634983f) (w 0x16e425186468253 0x119c1ff853a8257 0xecc2d2853a9843 0x104424084369847))) (q (q (w 0x309e3258644984b 0x10da614c4910c69 0x163c3194c2b8922 0x30ae2088c2a985b) (w 0x2512617c28b0025 0x30c630087811266 0x6d2619c3030c89 0x10d2124c24902fe)) (q (w 0x188261ac4110902 0x190a61bc55f05da 0x2e40694c398c96 0x23460bd88d09877) (w 0x2d6c2734c3d82fe 0x7fc3404b5b832a 0x6460c888b7036a 0x6d6485877911a1)))))) (q (q (q (q (q (w 0xfae21c83eb086d 0x30f40da8b5b0321 0x14440e441918976 0xd400f82890ef3) (w 0x6bc32f4289804a 0xa4c4ac80b1116e 0x34c06c8bef17fa 0x1a9c36f87711266)) (q (w 0x1bd437b86f10e82 0xa8438e824f1732 0x9ec39081c502a6 0x54144809f014e) (w 0x151400f80270062 0x6a403988c505fe 0x158c009856b00d2 0x1cbc13080350622))) (q (q (w 0x184421141af804a 0x6bc13b86290513 0x9403988c505fe 0x197e0568286835f) (w 0x234617f82b50046 0x234414087790045 0x1a400f81a9035e 0x231417f85630ad6)) (q (w 0x6be012803500e6 0xa0c14382b50045 0xbfc39f81ae8ef3 0x6be0128073118a) (w 0xacc053845101c1 0x2d406087210eca 0x2864126871d161a 0x9c00a892f0ba2)))) (q (q (q (w 0x1dc40858033003e 0x9415186030f12 0x10d41a18a6491a3 0x161c271876509ae) (w 0x1c7c23f849f0976 0x2bfc3dc8647076e 0xa4c14a88d10af6 0x1dc4465897117de)) (q (w 0x1e0c3c4878112e6 0xca418282a30c06 0x1ac0138031002a 0x9842fd806700d2) (w 0x138e012826b0e36 0x15ec2c287b90e3d 0x1e04499863316b7 0x1cbc18d82a30c06))) (q (q (w 0x17ec135871b09c6 0x158c00985690a8a 0x6bc3998073118a 0x5e432f44e3804a) (w 0xdc56d871f1216 0x25cc2bd82ff006a 0x9415186030f06 0x1ccc03988c50a8a)) (q (w 0x197e01284e3035e 0xabc14180a70e41 0x2e643904c3f853a 0x2d22621c24f1883) (w 0x1a1c46886bd15ee 0x1014123824d0cfe 0x24bc2e88a1916a6 0x9c01880150cbe))))) (q (q (q (q (w 0x1cc462810b0a8a 0x158c00981af0e66 0x1e243b8878312e6 0x182c01287811196) (w 0x132c2d984fc8217 0xbfc61f810a8cbf 0x6bc3998073118a 0x2d6a085c02509c6)) (q (w 0x30c437741af804a 0x41a271c72f0622 0x11a447888d1823a 0x2bde1578be291e3) (w 0x23c425789b70e42 0x1cbc399831109c6 0x18ac4fe864f05c2 0xcc01b806b0c4a))) (q (q (w 0x2bea271c02500ce 0xbec5c549b78896 0xb3e01282f9059e 0x2f3417f83cf1705) (w 0x1cc13c8427059e 0x94033862b11e2 0x83e10781a8859f 0xeda166c2090599)) (q (w 0x273c39542ff879e 0x1e0c4b982ff0a82 0x9e421383590c02 0x4c2fd806b0e66) (w 0x18ac16682cf09c6 0x108a166c02500d2 0x18ac166845504f2 0xb3e01289b6859b)))) (q (q (q (w 0x1802271c45701bd 0x9e421348f197ea 0x26de10a857506c2 0x172416686290216) (w 0x135c27c8c0296b7 0xd401b83590716 0x23c25c1c0250bf6 0x12443184b8b897a)) (q (w 0x1ac2f0840e8923 0x108a5f1c025059a 0x18dc5e94bf5815a 0x1cbc38e81af090e) (w 0x1d942fd86490a22 0x273a0d7c02515f6 0xe6c0d78733135a 0x26dc395862917c6))) (q (q (w 0x2fd42b788c50026 0x1cc20f835907ae 0xb342a28037003e 0x27c61d41af804a) (w 0x26de0a982af0c6f 0x115c1c58721084e 0x1ccc300878b12da 0x244c3b24bd3835e)) (q (w 0x94019803717a6 0x2eae5d5878897a7 0x2f4e0d7845517a5 0x2e0c1cb83d517c5) (w 0x2d6c300878312e6 0x1ccc1668545003e 0xdc5e981af08aa 0x178431443d5804a))))))))) (q (q (q (q (q (q (q (q (w 0x2e0c21383970042 0x4c300878312e6 0x2f4c22a873307aa 0x1cc1668545035e) (w 0x6be0128037003e 0x2312166c02511b5 0x9446c43d5804a 0x15601280548bc3)) (q (w 0x2b9a2b7c0250add 0x943dc48c5804a 0xde01280368f73 0xd246cc02515f5) (w 0x940354035804a 0xce012803280d7 0x1f92033c02500cd 0x9403447e5804a))) (q (q (w 0x15ce012857280d3 0x2d5246dc0251605 0x9455a4ae7804a 0x2bee0128bac956b) (w 0x2ed2581c025169d 0x945e64b4f804a 0x18ac170833a804b 0x2e3a5aac5450b9a)) (q (w 0x5ec01d4b5b86b2 0x1bf438288d50cfa 0x36405983c906b6 0x54c3f187b101a6) (w 0xcfc305878b12da 0x2e1a5c1c3591722 0x25b431b433f867e 0x109c0a986050f16)))) (q (q (q (w 0x1e1419a4b8786b2 0x21e45ca88668f0b 0x65c05c88489723 0x2e565c88293052a) (w 0x2400580070e41 0x2f542344bad902e 0x180c47789ce976b 0x7400d84de979b)) (q (w 0x69c281857897a7 0xf441a884f509fa 0x9b43dc826b15fe 0x21ca57fc26f0996) (w 0x88445b4bd59542 0x2f8e31989590252 0x300e136826f059d 0x13da618c4b31809))) (q (q (w 0x31162818c3f8346 0x15ba54eca9d07a9 0x311e314862505f6 0x2d0a624c26b179d) (w 0x112c20f4b43882e 0x313608084689897 0x313e15a82b7007d 0x152628c6670ed1)) (q (w 0xa04629c2f305ea 0x7ac2a04c5584d6 0x10c62fb843098af 0x298262cc5470a3d) (w 0x2f2c1ce4c5b85ee 0x119c4134c5d8736 0x2cc0b088b898bf 0x1bec21a822d016e))))) (q (q (q (q (w 0x10446148c2b1486 0x12ec3f180750f62 0x1e044b889330f06 0x102425b40b38c02) (w 0x1c6445b81291487 0x292a630c0470d02 0x20403f829d0552 0x292e2438be50103)) (q (w 0x3940718091019d 0x17442a4882e819f 0x2382071c57b0b66 0x190a631c6fb0dba) (w 0x18942ba852914da 0x184025804d0c52 0x108a632c5c900c6 0x31a630b8c6784fa))) (q (q (w 0x206c50c8749146d 0x1de251bc82b056a 0x134c2688073014a 0x20ac51b857d105e) (w 0x17ec02585530a0a 0x319441d86170c26 0x153452b4c6598d2 0x295e04280830a8a)) (q (w 0x285e3098c65142d 0x20cc1458b231055 0x2c8e50b883f12d2 0x15142ba84cb146d) (w 0x29f4591883b0c4a 0x12c02689691066 0x285c41f86170c26 0x285e082846a92d3)))) (q (q (q (w 0x11a4269809700e5 0x270c1a988270772 0x208c21f84410906 0x194026847f090e) (w 0x18c24e1c06300c2 0x5e43914a7d94fa 0x2c8e60d83348e47 0x134c2bb85c70bd5)) (q (w 0x12c03280a500e6 0x108c042808300c6 0x142c4b4864d0c9e 0x3196026841f069e) (w 0x3194634c0a511e9 0xd8c5344c658846 0x28c43b88a671432 0x270c50987a50f4e))) (q (q (w 0x15f42a3808500fe 0x206a4e1cc651066 0x25cc3b68a1912ba 0x20fc324883b1016) (w 0x289c2a3857d1386 0x107c1ac8969105e 0x25a663288331056 0x270e26980a500e5)) (q (w 0x107c1a7842312d2 0x297a4b4c42318d2 0x72a513c82f0db6 0x119a52fc6110c1a) (w 0x13440394a678a66 0x109c35580a509a6 0x25a622a896894d3 0x20ba632c6711661)))))) (q (q (q (q (q (w 0x31a626b854d1386 0x209a635c0a5084d 0x29a420f4c6d88e2 0x1b6c2a68a0c94d3) (w 0x25a441b84b9105e 0x15ec2d189e298df 0x154c41188330bd6 0x135c1c584490a8a)) (q (w 0x20c052842706b2 0x134c03984b9010a 0x24cc3c1897309a2 0x20dc63786010f02) (w 0x153426c49e392d2 0x31c64f1842298df 0xd6463884b918d1 0x26b44f1841f069e))) (q (q (w 0xb724f1c969106e 0x2e3c1be4c69820a 0x93c0c689c898e3 0x54c5aa833b09ce) (w 0x1fc4828833055e 0x115c40b838b0106 0x1e3433887890e9e 0x18ac17084db02f2)) (q (w 0x1e0c4b984d70a8a 0x29a41ac84b90c02 0x25a441b84cb1056 0x17aa4e4c9e31076) (w 0x2cc419882714ce 0x20fc257848714fa 0x135c26d85451392 0x1e0c3c089731266)))) (q (q (q (w 0x194265882b0c02 0x214041806300c2 0x205c1c583590972 0x29a4224882308ae) (w 0x136a059c969106e 0x1b6c4e4c60111de 0x25a441b84b90166 0x20ca059ca6906b2)) (q (w 0x29c44888081179a 0x29a41ac89e31076 0x2cc525883f0856 0x273a040c969106e) (w 0x14043c1883312e6 0x20dc53483590c02 0x2f32488c08112d2 0x1fc419851315ba))) (q (q (w 0x299e4b488370106 0x299c4fe85451389 0x244426a816b02e2 0x12e4525883f0102) (w 0x25a441b89e31076 0x2cc534834f06b2 0xbdc3e44081905e 0x151431589fd095a)) (q (w 0x12e4030806509ae 0x29a41ac89e31076 0xac450744ad8166 0x12b447187890c06) (w 0x5c4533850f1036 0x24447a807302d6 0x20dc1c08913087e 0x29a41a7835912d2))))) (q (q (q (q (w 0x208c41780b30846 0x192c2f744ad8102 0x27fc272883f0af6 0x20ec25c80850106) (w 0x1d3c4d147c993c6 0xdd441583630f92 0x2cc042807f0736 0x243a3e4c969106e)) (q (w 0x1f24419857d0a8e 0xe6c1b183751056 0x1fc0408823095a 0x2cc5348359010a) (w 0x2cc21189c3105e 0xcca040ca69069e 0x15142e6862b05c2 0x12b60ff83328167))) (q (q (w 0x28222e6c35306f9 0xbdc40f47c9855e 0x54c47ac335060a 0x24462a38a0c921f) (w 0x19fc18983150645 0x27ca191c6350c62 0x93c19d496985ee 0x27161da84669387)) (q (w 0x17f24f1c31111c1 0xfbc2e749e793ce 0x9c403943e187c2 0x29ea04dc09b14f6) (w 0x20423485fd04d6 0xc4c2cd863293e7 0x246e1f7891a9497 0x156e176855b1595)))) (q (q (q (w 0x21404185a9147d 0x299e1518298947f 0x29a623b84750d01 0x12da538c45512b9) (w 0x1cd60a989510e6a 0x161441585091301 0x266441180810af6 0x1e0449983110c66)) (q (w 0x29c441b82a30c06 0xa8456a88e09303 0x209a524ca49102e 0x19423f848313e6) (w 0x208a53dc06300c2 0x6140c58a391492 0x29ec15a81cb0392 0x18c3d286df0e4e))) (q (q (w 0x1434188808300fe 0x1892524c9811066 0x29243194a7b8ac6 0x24f44cf4a498622) (w 0x2924541883694fb 0x63454f8be69493 0x2b76040850309ee 0x17bc2f585630ca1)) (q (w 0x265a639c0850106 0x4140f64c758906 0x1ce031804b00e6 0x1cc00681eb020d) (w 0x11a2039c0610092 0x143c63949af935e 0x2b74415858f105e 0x1e0446585ff0c5a))))))) (q (q (q (q (q (q (w 0x29242bd82a30c06 0x72256ec9811066 0x20c03f81cb02ce 0x62c57f85fc82cf) (w 0x15dc15a81c902ce 0x14342f785eb0c9e 0x29242bd8add106e 0x12c02689811066)) (q (w 0x214041807f00c6 0x2044f341678102 0x204c16b85fc8317 0xed4233854308d6) (w 0x62c0408049001e 0x12ec0cb874c8093 0x18cc41587a50317 0x27ca0e4c57b0b42))) (q (q (w 0x209a0e5c99708fe 0x18c03284710092 0x206c18881c900c2 0x1342bc857702ce) (w 0x279a024c83b0096 0x72429d85ef876a 0x206c02483110102 0x20ec238882702ce)) (q (w 0x2606030806300ca 0xce24f3caf31431 0x1dc43388a89096a 0x26bc12787a70f56) (w 0x28bc29e83b500e6 0x260441989e70af6 0x206c14f83110102 0x11c4413804902ce)))) (q (q (q (w 0x18403180651076 0x26062bf89e680e7 0x17b441584ff0ca1 0x20c2bd858f0bd6) (w 0x207a4d7c62d010a 0xb8417381cd14c2 0x252c3ab86210a42 0x20cc4d786330f46)) (q (w 0x1cc41784bd1302 0x18c31680610656 0x20ec0b3881b0622 0x142c32840738092) (w 0x20bc0e485eb0bda 0x1cc2a9854d1066 0x214041883b0092 0x59c40d83110c5a))) (q (q (w 0x31d40e588268093 0x1ce030806300ca 0x2af204dc09b0bf9 0x2c3434582010dfa) (w 0xccc544814d080e 0x163405981110672 0x2904419824f0b16 0xc443f180750f62)) (q (w 0x1e9c3b887410af6 0x180c41b87ab0ce2 0xa7c03987a512ca 0x1d602481671036) (w 0x1614419864f14dd 0x2cc03a882a8167 0x1e944b28603106e 0x59c40d829f00e6))))) (q (q (q (q (w 0x15144f340738092 0xc4419982e10c56 0x93c0398049053e 0x208a03ac1671036) (w 0x24cc31c84871472 0x1cc18880750de2 0x151425e866c80eb 0x16842f886db105e)) (q (w 0x290427f864f12f6 0x20ca059c0850106 0x12418880b300ea 0x2464273404980e6) (w 0x1d618884bb032e 0x20da059c5570cfd 0x1d4415804914fa 0x59c40d829f00e6))) (q (q (w 0x1ce15686028093 0x12f44f0872309b1 0xc5431a41678a9a 0x72e0fe82508393) (w 0x7fe0ff82030675 0x12ec2f8c97309ad 0x1aac21346398f06 0x1aae0bc8a0c8cdb)) (q (w 0x166c31982291581 0x2e448f88228453 0x16a44d947b1815e 0x244625e89108fc7) (w 0xd8c1ba8b0b1045 0x16cc32384fd08fe 0x25c4488882f12f7 0x1f8c419860b0f02)))) (q (q (q (w 0x26be0408049107e 0x1cf44b88c2518bd 0xee42a984bd09ba 0xd742d9883b105e) (w 0x13dc31d864906b2 0x14144118613073a 0x26bc41b8a3908aa 0x18c0308065009a)) (q (w 0x1f8c419808500fe 0x13760408049107e 0x12f426b8b9d01c5 0x20ec417824f0aa6) (w 0x19241ac85b31036 0x184c1ce84f7038e 0x20c03f84550a0a 0x20fc3f18833010a))) (q (q (w 0x2f32071c0810092 0x25cc41780db1762 0x25c44bd860b0f06 0x38c41b860b0f02) (w 0xa5418184dd02f2 0x12441f87e31066 0xe72071c18d0102 0x25cc51384d706b2)) (q (w 0x20bc21c85470e4a 0x13dc27c85b306c6 0x1fc51c85051046 0x20fc3f18833010a) (w 0x208a0e3c0810092 0x13761b183750872 0x20bc06d8a451799 0x25c426e84fd0b66)))))) (q (q (q (q (q (w 0x182c3c1878112e6 0x17d42fb81c7106e 0x20cc042807f01c6 0xa84040818d0fc6) (w 0x6b206dc049107e 0x1e242a389110ee2 0x16cc305881b105e 0x13f441b85090af6)) (q (w 0x208c1ba8a3909f2 0x6343f188330172 0x12441f82a10102 0x2c2c1dc89f681c7) (w 0x16cc1b1836f104e 0x208c27b84f9184a 0x181441b8a390a0a 0x1b8c37286b50f1a))) (q (q (w 0x13415080e301b6 0x634031806100ca 0x36e0408049107e 0x1362071cc510b3d) (w 0x28fa0d6c4c102ba 0x9ac46e41c78c9a 0x19b6336841e89bb 0x11aa4bdc09f0845)) (q (w 0x2a4c23888270136 0x204031806100ca 0x21403f839d06ba 0x115430986491076) (w 0x26e024883f0a0a 0x13dc5b08afb0845 0x15e404d85b30a7a 0xe741cd864906ba)))) (q (q (q (w 0x14140e384550c26 0x1fc031804b009a 0x12441f8081010a 0x232c54f82968137) (w 0xa843d889dd0f02 0x26c41b80db0102 0x36e1ae866c8137 0x71e3a386cd17b9)) (q (w 0x1ec65c18b5b1045 0xd6420f8b8713e1 0x54c5aa84d7135f 0x18043c686710976) (w 0x135a4d9c09b1056 0x20ac25d890b0f62 0xb8447a47b18136 0x13943d885450c56))) (q (q (w 0x1d3c25d81531366 0x18043c686710f12 0x1ec6157809b1056 0x206c30dc2b50c35) (w 0x1dc44708a191046 0x15ec37a86f70dbe 0x98c1828643066a 0x18417b881f14da)) (q (w 0xa84170854500c6 0x20fc32486250c52 0x1ec441b81530092 0x1ec615a898880c3) (w 0x2e62411c4550c2d 0x190c3a983030ce2 0x28dc1b1857b09d6 0x65c22a839d072a))))) (q (q (q (q (w 0x1ec440d824f1046 0x135c1ac808500fe 0x12ec030883b0aa6 0x12441f809b1056) (w 0x135c15789ae9047 0x18441d84bb0aa6 0x26c4158823106e 0x207c173877c9047)) (q (w 0x297a3bec24f04d6 0x206c20f808300fe 0x208c32b85fd0efa 0x25540bc85c90102) (w 0x20ec2a984d706b2 0x26c41584bb00c2 0x20e2858aa880c3 0x1b6c1ac8c710729))) (q (q (w 0x1fc032890b09ae 0x151441584bb010a 0x241406d864b0c4a 0x19b203fc049107e) (w 0x1fa042c4d706b2 0x1fe03088330136 0x26c41584bb0109 0x1fc41d882f0a9a)) (q (w 0xcec10f8250810b 0x2042f7409b866a 0x1f8413581ec81b7 0x14ec06d83b70022) (w 0x19402685450a7a 0x168c04080630096 0x20cc024883f010a 0x2c8c310404b80c2)))) (q (q (q (w 0x207c17382a1060a 0x1362fe815304d6 0x1fc41d80810096 0x136040804c8097) (w 0x20dc32688330aa6 0x12441f883b0c02 0x18602588e30f12 0x20fc0308649138d)) (q (w 0x12c47187890092 0xb84150890e80c3 0x12c3a386710c52 0x295c419404b80c2) (w 0x134024883f0aa6 0x126030804b1076 0xacc22b80ab15d9 0x136182865a8097))) (q (q (w 0x1860e2818d1545 0x14f2031c0ab050d 0x2ac213406583d6 0x2060248a0e80ff) (w 0x204042c4570845 0xbc2024c049102e 0xbdc31540818dda 0x5a60b4802281b7)) (q (w 0x287a178c18d127d 0xacc14243958862 0x122c4ca45ef8156 0x19b617387908cb7) (w 0x2b9a36dc31b1629 0x12411d46ed8012 0x2c00487b88477 0x26e43bec049000e)))))))) (q (q (q (q (q (q (q (w 0x1c005871e902f 0x2eea40dc0490012 0x8d45b0481f812e 0xd061a087089047) (w 0x2c12384c4d318ad 0x16b4622482b899e 0x20ce26189fe905f 0x316241bc3ff1601)) (q (w 0x1f2c59e483b897a 0xd7e1a7835e907f 0x30f245cc02f1171 0x46c02a48f58036) (w 0x145440549058092 0x243e15089e29017 0x8f4376c0490dd9 0x26260a1825c927f))) (q (q (w 0x2400580070e75 0x16e432049af8092 0xf3420749b3894e 0x271e23389b987e2) (w 0x2d3a4eec4bb09ad 0x2daa4f1c049000e 0x19024f3c2a1060a 0x262602486451312)) (q (w 0x35a4f8c097020d 0x21ba4f9c1530542 0x12f440349f78aa6 0x27fe28284f6900f) (w 0x2fb2507c58f00e9 0x266c3f94a279296 0x1b3c0ea4a2f97da 0xe7c47e4a378cfe)))) (q (q (q (w 0x266e4cd8bec9473 0xa6a51fc14d1619 0x19a14dc31b04c6 0x16bc32040c98192) (w 0x30640b18b809483 0xf2c08785490cfe 0xba458a82c1057e 0x252c173826317da)) (q (w 0x1e0446587830dce 0x602087c78d0ce2 0x1802522c1970332 0xdc421f4a499636) (w 0x297e07e82dc94af 0x27c2530c1471535 0x16fc323413d827a 0x245e284891693e3))) (q (q (w 0x29b61fa8351076d 0x29be0248a9d0c49 0x7b6269823703d9 0x29f618282a314c9) (w 0x7b629d81ed0a7d 0x24003800b0e35 0x2c0854a9d8092 0x2b0254fc049000e)) (q (w 0x16245cd4add9466 0x1d3c27584e707da 0x2c5417186e10ee2 0x12ec4ec83330222) (w 0x2b9c624887295cf 0x20e440687db032e 0x214415b833305c2 0x69a573c24f1732))))) (q (q (q (q (w 0x17ec27c87d5047a 0x2ba60a38ae8847b 0x1104576c0910195 0x1240058b6695e7) (w 0x1241ea853c95ff 0x2dc460d8bec9603 0x2c6e0248c52960b 0x180a591c93d1851)) (q (w 0x2be2087c2a3021e 0xf5c2134b3d887a 0x128c2528a94969f 0x2c5b24a958092) (w 0x84c1434b558092 0x133c266873296b7 0x2d9625e8c6e96c3 0x13ea5b3c44d0849))) (q (q (w 0x1c0058009006e 0xb325b8c0490dda 0x1241ea42cd8092 0x178602485e087ab) (w 0x97202ac04900a9 0x12401f425d8092 0x15be024856e807f 0x2312010c0490041)) (q (w 0x12400548c58092 0x1e02480068017 0x15ca004c0490011 0x12446d45738092) (w 0x2ade0248ab691b7 0x2c0a55ac0491569 0x1240124b038092 0x2e060248c46804b)))) (q (q (q (w 0x313a5c1c04918a9 0x28c04240498092 0x16942d38006810b 0x1e8c3738aba970f) (w 0x9940c78be69737 0x80c2564b9d853e 0x216c02588488407 0x18cc4ac87668097)) (q (w 0x2e042ef80da895b 0xa0452382868ecf 0x2eee1d0868c9763 0x2f3617d82f900a9) (w 0xb6416e83270211 0xb7409f81089833 0x31162df8642987b 0x43a0f3c1e70011))) (q (q (w 0x29a445b410f860a 0xba431a8959092e 0x24cc18e87831296 0xba4593431d8f02) (w 0xba42c581f485d3 0x1e044a58933063a 0xaf429041f58f06 0x1e943d187570bf2)) (q (w 0xba62b68024857b 0xa0218ec6290c4a 0x93c5cc458b830a 0x163c33584e894d3) (w 0x19ae4ec8b0c89d3 0x212a041c4550105 0xbe45724b27855e 0x267622d899c95cb)))))) (q (q (q (q (q (w 0x119c07e83af00a9 0xf5c02a4c4788d2 0x313e54b8c4b0246 0x31462f285df042d) (w 0x314e137826d0e5d 0x315626784cd0065 0x19125aecb5d0581 0x243b24c578cae)) (q (w 0xda62cc00b000e 0x317e1bc837b000e 0x278a637c24f157d 0x278a638c5ab0b5a) (w 0x1cba639c5b70b6a 0x17b263bc0070016 0xde427e4c798466 0x30362d48c0c98f7))) (q (q (w 0x295a63ec6d90135 0x16c461c4a578892 0x31fe325831c9873 0x247c25484a713c5) (w 0xab459a4c81917a 0x3a607480ee966b 0x2d9a077ca3f0671 0x11343a14a3f8156)) (q (w 0x320e081846896cf 0x32165da8a9308d5 0xe5639286dd0729 0x31da60bc26b182d) (w 0x164c2734c778012 0xc6445b4c87832a 0x24945604317862e 0x249658d8a5e8633)))) (q (q (q (w 0x9ac29e8565118a 0x322617d805494bf 0x2e0c02a81c1042d 0x2ed41b082d501fa) (w 0xfe432041c1830a 0x17f2645c4a308ce 0x244444f4c8d899e 0x3246243887e991f)) (q (w 0x9c464681c10a25 0x226a0e0cbb50596 0x324e453889309d2 0x97e038825f042d) (w 0x3256453848710f9 0x220264bc48710f1 0x97a64cc8ad090e 0xad4140425f942a))) (q (q (w 0x162e15a858a942b 0x14441b0825f00a9 0x2ed416580fd05aa 0x2e0a0e0c2710382) (w 0x1542118a47030e 0x23041d4838b0a1e 0x227212fcbb501fa 0x23bc40741b7836e)) (q (w 0xb5645588ad0c02 0x18d25cbcb971095 0x19c45cb8c2d192e 0x2e5e3c0878d1266) (w 0x22a461689931015 0x182a4c9c89d112a 0x2ac5c1829d172e 0x90c10682d51326))))) (q (q (q (q (w 0xc0c21186510bda 0x1541ac8a570c56 0xfe41f8838b0a02 0x3f423383a90766) (w 0x7045da82cb04be 0x227440388a8841b 0x18ac1ac87090c02 0x18d43d2874112ca)) (q (w 0x97c16a847f0606 0xfdc38483590382 0x2ed4165862b041a 0x10fa0e0c1c10a16) (w 0x139a106c38b0702 0x5bc2fe425f8986 0x273c44f42d589fa 0x264e3fb84d6900f))) (q (q (w 0x264c403c8071149 0xe2c211499392e6 0x326e083811b172f 0x704037800d176a) (w 0x32760c281768383 0x21ba64fc11b020d 0x180c4554ca18516 0x15f41738a529947)) (q (w 0x21d445088a7049e 0x329643288ad1132 0x329e11f82370a79 0x2cba654c07310c9) (w 0x151c4524b2f9466 0x22655c7f7113e 0x5da656c325064e 0x326c6424caf83ca)))) (q (q (q (w 0x329a64dc06d001a 0x326e64d8cb189a6 0x185a5d0cb2b1741 0x326c0044cb38ca6) (w 0x323264dc1c114c2 0xe2c3a14cb584e2 0x32e630787d0996f 0x15465dc187042d)) (q (w 0x3f4119823706c2 0x29840048c850596 0x246588c9b0382 0xc020e0c1c114c2) (w 0x228a119c05100a6 0x1fdc3104c9b8516 0x18044c987829963 0x32f61a785fc9327))) (q (q (w 0x229a65fc093193d 0x1a24e7c8a1139e 0x65c46b4cbd997a 0x330e00380129983) (w 0x2e5a662c8d90fc9 0x321409f8cc7997e 0x227c2c788969993 0x2e865d087f29997)) (q (w 0x1a2666c57f154d 0xd340354ccf814a 0x29a457f4cd19526 0x13fc2838bad0026) (w 0x13543008a9517a2 0x238c33887890bfa 0x12f42a684d70e8e 0x230400589af0e56))))))) (q (q (q (q (q (q (w 0x334e2338303064a 0xd646698cbd0655 0xb2c31582d314c2 0x704642810519a2) (w 0x1c41944cbd9992 0x22842a488a69993 0x6600c87b699a7 0x29325c8cb9110ad)) (q (w 0xfdc50b4a4d84de 0x33442334cd5800e 0x225266cc8e519af 0x326e45588a91936) (w 0x22c4034838b1211 0x336e0e08cbd047e 0x3102663ccc708d1 0x143c121871d0e86))) (q (q (w 0x135c2a980130bda 0x1e0c3c689730ce2 0x17b600580070c02 0x31065308cdb0651) (w 0x1a4d3c9a716a9 0x14142e24cdd95ea 0x31440094cdf8a16 0x2f0c26d855302f2)) (q (w 0x55c0678c4299c3 0x144430787c10e3a 0x1e24304873311ee 0x33843a388e30ce2) (w 0x12ec2fe85330c82 0xc0c1ac865f1036 0x13c01a801f08ce 0x11141698c4703c6)))) (q (q (q (w 0x26bc01b80330716 0x298423482cb0c56 0x23944e2806900d6 0x33e0e08cbd1882) (w 0x15ec66f897f16a9 0x1cbc034806b0606 0x32dc13a872091ef 0x17b467088e30f12)) (q (w 0x142c2878b550e3a 0x132c40d828b0026 0x1cbc47b853d0972 0xe2c1c489af019e) (w 0x1ac0f182cb0c56 0x2394623846900d2 0x7041818359138a 0x33e5308c41197a))) (q (q (w 0x9d64d783030bd9 0x1d1c3a186711885 0x4c38e855309ae 0x9d4399850b0a22) (w 0x189425d8303135e 0xe2432f838b1036 0x128c45883810476 0x7041ac863d0c7e)) (q (w 0x33c66d8cd5197a 0x269a13aca611882 0x17b6397806b08fe 0x1414009828b1035) (w 0x1cbc39d85ed0a16 0x704181835d00d6 0x31040678cdb19aa 0x152067c27514c2))))) (q (q (q (q (w 0xbe417d82cb1712 0x33e62080cf0c56 0x1fea0e0cb1b050d 0x1c395854d135a) (w 0x2a5413ac00b0012 0x8fc63c42f9935e 0x22a4466886285f7 0x19a2f6c873112e)) (q (w 0x23de4fa88cd8fce 0x2e4421497f8a66 0x9bc46c49a790ce 0x275c4334b8984da) (w 0x31060a189e293af 0x10020e0c26b0381 0x21ea200c4a30b72 0x296c4564c43890e))) (q (q (w 0x78c2a04a5b914e 0x32de0c4821698f3 0x32f6449858f1135 0x32f42c2857f1121) (w 0x190c2f28240997b 0x5d400481710b62 0x1bc549417189aa 0x17962338cc702eb)) (q (w 0x218c15383050bd9 0xbe2153c8731152 0x21ca2f6c4a3094a 0x4e40704cdb8616) (w 0x204a070c0e50f5e 0x32fa072c46b140e 0x321421181398282 0x33865958a0a99bf)))) (q (q (q (w 0x338e2f2838b19bd 0xa1a467c305119d 0xb9c4f44ce5997e 0x1c6c3998153055e) (w 0x108c3a180a50e42 0xe2c15385fd09a6 0x27a6671850f0a02 0x1c6c39982a3119d)) (q (w 0x108c04a871f0e3a 0x17ec130853d02e6 0x338c28085a313d2 0x19a0b9c38b0a1e) (w 0x241404988cf83c2 0x11aa4f4c469198e 0x1cca673c4670272 0x1cbc38e871b1682))) (q (q (w 0x2b4052805503c2 0x33ae4f48ce988fe 0xd842118ce9198d 0x33a667181730716) (w 0x2d5415681970631 0x2e1c2d28aff1036 0x1404674857b0b4e 0x33ac2114b8799c6)) (q (w 0x338c1c5817306c2 0x5cc4bf8b7882e7 0x1520b9cce3170e 0x233e07b8101119e) (w 0x14f20b9c50f02e5 0x23620f3c4d303ce 0x924bfc4430122 0x5cc5c3c62b06c2)))))) (q (q (q (q (q (w 0x33a632b864282e7 0x321421184a5197d 0x2a4a675c38b0bca 0x337c2f24ced87f2) (w 0x33c61368c8c99df 0x119a679c1890501 0x208a67ac64719da 0x31cc29e84fd03ba)) (q (w 0x10fc48f84a113c6 0x2332639c4cb15e2 0xe2c2118cc70126 0x1df267bcce308d2) (w 0x18ec32f853d046a 0x132c5788bdb094a 0x12bc26588f699f3 0x33c67b8cf915e2))) (q (q (w 0x144c1c5838118e6 0x315a47bcce302e6 0x19a578c173019e 0x1b42e241018202) (w 0xecc2118cc713d2 0x60c0bb45c588ce 0xd841c585c48307 0x338c47b850915e2)) (q (w 0x2a1c00949e982e6 0x1c4d7881b0012 0x2bc60cf8176950f 0x33a2639c9ad150d) (w 0x31cc54a4cf78b76 0x10042528cf718e7 0xe241c080cf06b2 0x5cc67188f70a12)))) (q (q (q (w 0x30bc63b438993d2 0x10064d7881b0012 0x100252dcb8d14b5 0x18c452d4401800e) (w 0x1e0c3c089731266 0x30be3f9886a971b 0x30bc2c287f310dd 0x25cc4998a5b19c7)) (q (w 0x18043c18781171a 0xe2464d847f06b2 0x5cc47b850913d2 0x14ec11c854082e7) (w 0x23de15c87ac8713 0x5ca048c0910065 0x943154173970e 0x1df441587b893d3))) (q (q (w 0x219c1828b909057 0x270e4e1885a94b7 0x30825c3c48710cd 0x22fc4eb4b8d8766) (w 0x2e46671863093af 0x21d44568cd317d9 0x334e64888aa9843 0x21d2671c30b10d5)) (q (w 0x15242e84cf7860a 0x2a960cb8aa499f3 0x1c7c5e3cbc70025 0x108c3f380a50e3a) (w 0x33ee288838b19de 0x183c3f387af0e35 0x15ec2be864310da 0x135c4b9876d1432))))) (q (q (q (q (w 0x21ac43789f70976 0x14441ac8cfb10aa 0x1f9c052873a93ef 0x2b9a67dccef0846) (w 0xc1414f86df0dea 0xe2c4fb8cfa99fb 0x27de06781730a16 0x27da67dc4f102e5)) (q (w 0x27de0b98cfb0a0a 0x33ee4488b1f10b9 0x2a4c67fc06f197d 0x2192680cce7190a) (w 0x21d444c88a7163e 0x1f943f581e09a07 0x1f943f3897e8fcb 0x2941c089f70b8a))) (q (q (w 0xe2c21180ad00aa 0xe2c2118d0106c2 0x218c2c280748b8b 0x10023f2c897114a) (w 0x1006034806b00ce 0x17123f5cce70845 0x5cc28281730a16 0x1716657800882e7)) (q (w 0x21e442b8a0f10f5 0x27de114868c92ff 0x32be44e807310b9 0x32c2337c66f1015) (w 0x1ac13a4d059296 0x76c08187330e76 0xb644ab81df03c6 0xd641b08b1b00aa)))) (q (q (q (w 0x108c05680a504d6 0xe2c0b980db019e 0x77c0f184d484eb 0x2c6c02a82d90bfa) (w 0x33c056826b06c2 0x9d4282842302e6 0x7ac16f40cf8716 0x9d63ab852082e7)) (q (w 0x29762a48a5d15b1 0x22683c1df02ed 0x9c426785c5034a 0x171613985fc834b) (w 0x11a41e780fd00a9 0x19bc4544d0988ce 0x32f43184d0b913a 0x9060cf82409a1b))) (q (q (w 0x2b120b9c27102e5 0x119453f4ac584e2 0xb5c2a04a7f8bf6 0x343e3268a988a83) (w 0x2de45c683890015 0x9ac58d82d88713 0x8e427e4b8d83b6 0xd740674239846a)) (q (w 0x34462a6886c819f 0x227a672c8d119c9 0x11643a14d13897a 0x9c40ef82de9a2b) (w 0x224c0cb8c929a2f 0x23a45524c9390be 0x228443a8cc111d3 0x1112660c89910ca)))))))))) (q (q (q (q (w 0x60a68cc0370066 0x168c4584183833e 0x346e18288729163 0x11b268ec30b19ed) (w 0x227268fc00b0206 0x7ba690c8951066 0x348e4ab82dd046e 0x1aa692c3b10015)) (q (w 0x169c5f443b18762 0x2d560038b5497d3 0x15256cc94b15b1 0x11a423380fd0756) (w 0x34a61b683569a4f 0x310a634c27318d1 0x24cc4a88c97185a 0x34ae2518a409887))) (q (q (w 0x23921d8c3b11181 0xc4445548c199aa 0x34b6056842699ab 0xe1622383850881) (w 0x31ba697c4c509c9 0x1d6c3d34c6f85ce 0x34ce45f886e9a63 0xaf63d182bd15b1)) (q (w 0x28e63ab8a3908cd 0x11fc56cc449087d 0x20cc3188d3586c6 0x20ce2c7874b0f46) (w 0x34d64ba8d3509c9 0x34de19f870506b5 0x34e64b9894b02cd 0x180c3c0893313b5)))) (q (q (q (w 0x2cb45fd49db8546 0xf24100811707ca 0x2d9440589e111fa 0x1d5c4a587a50e82) (w 0x2fea1f2c6310f46 0xb9c0ea4b2d87ce 0x2cb447e85250b2e 0x1a1c02386d30e26)) (q (w 0x8040bd83c9022e 0x1d5c5b2880b13c2 0x1f2c41489731296 0x15bc06d4d3b8a9a) (w 0xc0c671894f01fa 0x33c5c78c969a7b 0x34ec44b831d0bbe 0x289422e86010f06))) (w 0x45c46483229a77 0x202c4f0817f0792 0x20a44b9894b16ca 0x191c7cb0ffa))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,113261375897747),(4,113261375938718),(5,113262785314974),(9,1080970574069645424),(10,106663500726277),(12,153941828894725),(15,106663500726409),(16,1139543212782231701),(17,94569275629730),(18,16980213949),(19,106663500726279),(24,106663500726289),(25,106663500767378),(26,106663836401810),(27,109414427410578),(28,17716936713),(29,17717067785),(30,8560262136585549848729),(31,11275534473),(35,15089778950057228369924),(36,16711622793),(37,1035915882070867992),(38,170428262187030),(42,13691617436),(47,14942214005766452543494),(48,767578441438653155831362052152),(49,103366039732377),(50,8781713157805590405283),(51,106663500832914),(52,106664373272722),(53,113812473921682),(57,25233924137),(58,69826371182633),(63,1605785),(64,307032101584110996091390001156),(65,17114800369),(66,1253523),(71,124824616366432827151122451),(72,106663500767381),(76,98416895131799),(77,792373507637275007030577659936),(80,151734483853330),(89,117269973957713831009583108),(97,3456766605433942619774236212266476973188055046),(100,968380583385489559),(101,86871620378770),(102,117658348617879),(103,129758010237125),(109,16980476091),(112,65289890294408223803998344),(113,2555858464789129534723152861593606),(114,70730646954152840098431132),(116,15121510078609214046209153087049875460),(119,435580206647270394557213524506863172894724),(128,986394981894971547),(133,9335119983614356635794),(135,4612231016108666257412),(136,1441185969377509405),(140,10805797016),(148,210015244001311),(149,1148547112294277310),(150,1270064574820999191),(152,14094708658021329158175),(154,129660762420795607546544150),(156,122608030015637),(158,102265051635863),(167,11806479187917081387033),(170,1148548761561784510),(171,10805821596),(172,10805821592),(178,3947868974940936232982),(179,14021128878653619282027),(180,94569476980901),(184,42374031005785040302456246420737867934),(185,1058450378587398298),(186,128656485163167),(192,1315075283132653602),(193,68310876637341842926805155),(197,231454580465705),(200,2194800032385321308686015562851482927395126465505192361988),(206,10847144907794660253730),(210,8523323606392395554974),(211,95668787273890),(212,131953275027628),(214,195720317820963),(215,1139517370366443666),(218,484580037162635844347011856612615077806084),(219,9150639029325103300719),(221,1333096278779002897),(224,112162736734356),(227,13171484206175590072356),(228,210015244501023),(229,11216124833512066236456),(235,1342130966160039973),(240,1071986469458256035),(243,8781713157804248031390),(246,71939794188730202729169068),(250,7646782895129759473395760938139652),(252,114859537981652103437107245),(255,1441211807900737568),(257,1441211808303480877),(262,128108004565189),(263,131954080358574),(273,1342104577746755623),(276,1720571878760570927),(281,138552223965370),(284,1040455772025512107),(285,113262516822174),(286,70126220825230486562734242),(288,71938096822548198619160739),(292,1333096279047479334),(293,13577366650333440614441),(296,11216124826914795126824),(301,97318457409704),(302,131404995747998),(303,1612349146919657510),(314,15385080012813586153514),(324,141303955792020),(325,69827377897575),(333,1396185707432951830),(339,9298276032313522716796),(350,7768472397364624291697602515845179),(354,94902890714777103783714842),(358,1139541013624758459),(359,1121514517735686290),(362,1071983720075411619),(372,139104396091581),(376,1044962122310475815),(380,42374254146953303543986015364676042820),(381,9445818463005819003055),(383,981897982089142466),(395,14462598669197799194630),(396,544996034964029478),(398,17181942001),(399,210015244214303),(401,8458334295528824845489746698027049),(415,1540282755446251587),(416,21743886405),(418,1878046129221296178),(429,178125984538690),(431,9298240007917838835907),(436,1468220762757849154),(437,1468229558850871362),(446,1035945575865442498),(449,122060220801174),(450,128108004565142),(451,8892402629996254372016),(452,8707921672962852864195),(458,125731753619659495567573017),(472,1148538315395580050),(490,139104127639708),(496,1657386792527847503),(498,38217881054354254337539384932663689220),(500,12175351037690066329669),(501,1540278906820091926),(505,1044957723593662600),(512,76776087785532469634416786),(516,1513271052884099148),(519,131955422773452),(525,1801489334743490595),(534,1085496718383702214),(536,11437373184502000975910),(553,140754200223897),(584,1720444884026613847),(586,1720444883556851791),(588,4685936913318104653894),(589,210015244443679),(598,63473212942080005790860637184259653638),(611,1878059874593038386),(622,15772475579),(625,720660063086346376),(628,572015983461122086),(632,140204713124076),(633,1441185969377484837),(654,90069069184355891866329122),(666,72241988714110318246510746),(672,71335294344902343807885467),(685,563016481458552877),(688,2515296122368746694291070814126084),(695,139104396091548),(696,138554573168874),(697,71939757254703061325463715),(709,1121499673255026851),(738,15168135315),(742,1035952723227951303),(752,8781708649255677542556),(754,8634125687269736620218),(758,631425591512818687319546904644),(759,97867877613721),(760,229255422951492),(764,231453774987314),(772,3080313),(781,140754200223913),(795,10330847765454341275673),(796,207265190436932),(812,3121509),(813,210015244574799),(814,14499438098204019703812),(815,1148547113099509926),(816,14647012050793696116740),(817,1441182670104338464),(818,14794631044877875544068),(819,15089787958356128956422),(820,544994935116857380),(821,53171411944245060651711018642824019972),(822,1441220607819079721),(823,1035896640953155644),(824,3547457),(825,25301082206),(828,3252489),(829,3318025),(830,3350793),(831,14315015698961427202052),(832,14499483139698522718212),(833,14610163604140780027908),(834,14794640053176776130566),(835,14942204997467551956996),(836,15052948535398028034066),(837,14351918195407746891782),(838,1582216129875072045039775274549252),(839,14610172612439680614406),(840,14351972260597065072658),(841,14499546213186741485586),(842,207266331369532),(843,233103042428978),(844,4685968424769855832102),(845,3219733),(846,3252501),(847,3350805),(848,11585406543835483824178),(851,3449113),(852,23892639749),(853,90717830348898),(854,3547417),(855,3186971),(856,3219739),(858,3514711),(859,3547451),(861,3252517),(863,3350821),(865,14647174186978827886626),(866,3350823),(868,3449129),(869,208915598811195),(870,3547433),(871,3186987),(877,1396185707433099302),(879,3449143),(882,3547447),(883,3416379),(884,3416411),(886,113261375971486),(887,981891382267494490),(892,1724912746170351648),(893,229254751731762),(895,486442641329258546),(896,3252549),(897,3318085),(899,3187015),(900,1062978718233223331),(902,3187019),(903,3219787),(904,3318091),(909,873800593164091450),(910,873790697559441448),(911,1035934577795940454),(912,873787398353469464),(913,101167015632933),(915,3449175),(917,1053948976305422442),(919,1144020968852832382),(921,1116999371088609400),(922,572008835091775513),(924,3514721),(925,1135013769598091388),(927,140204713124028),(928,3449189),(929,1769625),(932,3023207),(934,1896075923175522342),(935,3481959),(938,3383659),(939,3416427),(941,3481963),(944,572023679438274601),(946,963876983758012502),(947,139104396058811),(952,3481969),(953,8892375605649576845480),(955,227055728476210),(956,9187325323305381281940),(957,6937317024745032777343609151553577),(958,8781690634858308944030),(959,1441184869328953369),(962,11807055747626371055648),(963,1071985919098699949),(967,8670987648569087393987),(968,1441214007192543273),(970,846844682090599971605893554198),(971,136904701313177),(975,3137905),(976,16711999672),(982,828760199246659732),(983,12349407379),(984,17181909161),(985,96723253128684664244371515),(986,8781713157805590323373),(988,8781690634857503539346),(990,1071983720075567270),(992,1080993118420090992),(994,981868287690989591),(996,1441218405373280281),(998,11275534393),(1000,12617973923),(1002,1071984270166769859),(1004,972891882010468488),(1006,972891882480255112),(1008,15772180658),(1009,1148550411634622630),(1010,9298240003515295457404),(1011,1925283),(1013,120411020411066),(1015,13209012797536503578694),(1017,210015244501051),(1019,131957099831405),(1021,195720318378052),(1023,107603031895715890569510980),(1025,208915598762043),(1027,13135216819544397938756),(1029,1603407919570575428),(1031,13135225823437870047300),(1033,1004404981955256466),(1035,8781695141208057561246),(1037,1035941175671111782),(1039,10403119255),(1041,102266125508775),(1043,981897980142665818),(1045,589329282504779927391449628818),(1047,1085494518957334697),(1049,1873615651009814631),(1051,8670987650768714547362),(1053,1630365194897940554),(1055,569483248557709473859642834972),(1111,103366039732281),(1112,9408924974860211888323),(1113,4464553468634811793458),(1114,210015244476475),(1115,14462598659850004201478),(1116,2089303612203088261587729672962052),(1117,255039224581416696507137130500),(1118,15503966423),(1119,210015244632123),(1120,986391134409572499),(1121,140203504918735),(1122,132507057873052),(1123,3375225),(1124,3137657),(1125,3383607),(1126,129205636685970),(1127,589330793994154389098380648603),(1128,851282594758877330),(1129,1062978719374139562),(1130,14351864145614343290884),(1131,1612350796187099174),(1132,972895730032459922),(1133,72846562340430663319314588),(1134,15772475570),(1135,11437445230550160130089),(1136,11437373172956122202137),(1137,3481957),(1138,122060489056403),(1139,1148548761293119647),(1140,197369249882153),(1141,33249408106538926386593830),(1142,255041945107354289329886330884),(1143,3088741),(1144,66527030820914),(1145,140754468577483),(1146,188186834760201105790816354310),(1147,9150386793663459164308),(1148,1342104578082299938),(1149,3121515),(1150,1630371791967707210),(1151,1085496718316355754),(1152,1630365194897940522),(1153,2711877),(1154,112161730027669),(1155,136904097587350),(1156,1769619),(1157,195720318345252),(1158,3383655),(1159,1396185709312098329),(1160,66528037658660),(1161,14430027926),(1162,1540287703517159503),(1163,1040455773166313638),(1164,197370860912702),(1165,1540292101295194191),(1166,108211478892380371997573199),(1167,15503909014),(1168,1148550411634393254),(1169,27649843256),(1170,8080592741425051156637),(1171,10330361346455935025160),(1172,3088681),(1173,195719982514212),(1174,1148538315932745878),(1175,4464621033075992297528),(1176,3088743),(1177,3383679),(1178,572023679438274616),(1179,4686017992406457630776),(1180,136904768684201),(1181,118761685434439),(1182,25703686200),(1183,131405465313438),(1184,20871847992),(1185,125736255201705019729969202),(1186,210015244476478),(1187,210021687222334),(1188,136904768676024),(1189,3416445),(1190,3481897),(1191,139100973129882),(1192,227057674731582),(1193,572023678968512568),(1194,1603350194404778020),(1195,104466222637210),(1196,210015244378174),(1197,139652943569070),(1198,16711876777),(1199,21542936632),(1200,2629943),(1201,3088705),(1202,3449209),(1203,13208440772759499882534),(1204,16980074605),(1205,16711868585),(1206,3514649),(1207,3088665),(1208,3383639),(1209,3416421),(1210,572023680512278584),(1211,18858582072),(1212,1720568580225490976),(1213,1769493),(1214,3137889),(1215,8634112172069384872022),(1216,4685981960860928032809),(1217,1153061707843297487),(1218,210015244443710),(1219,1612358493171146790),(1220,1153061707239186583),(1221,196819494158374),(1222,196819964190790),(1223,1458275),(1224,23891599365),(1225,9298240005711164358724),(1226,1720444883556876367),(1227,25636626526),(1228,25636626519),(1229,210564866211899),(1230,17181909145),(1231,25636626542),(1232,210015244443707),(1233,3473529),(1234,3448953),(1235,963872585039691799),(1236,3407993),(1237,1261055728177848340),(1238,2924665),(1239,1135020367473262716),(1240,109411956125732189210689610),(1241,1153061708111732943),(1242,127008022667414),(1243,1261089817400893465),(1244,16107839691),(1245,7342861222606044955649991049494602),(1246,8781695141208057569443),(1247,1044962120431952035),(1248,68727597793340),(1249,792351144575886188716407324704),(1250,129207516225731),(1251,131956295295185),(1252,66527030706212),(1253,1261038683667218452),(1254,1042417452724886891449029165078),(1255,13135225826743652696132),(1256,3615985224646304161817),(1257,122060220710935),(1258,17181941947),(1259,1720492717882990702),(1260,175925618933791),(1261,69827109412967),(1262,195720318345284),(1263,13624697010),(1264,208915598762044),(1265,113261375897751),(1266,2547993),(1267,175930249535513),(1268,16980476108),(1269,11437373171306854760473),(1270,1144042956669296749),(1271,1212485),(1272,1148544913472209071),(1273,153933305790472),(1274,1851539),(1275,4259929638372363518329334689455885696635027460),(1276,1423205656064114732),(1277,117571246064808974679588868),(1278,140204713058540),(1279,1121527164602957990),(1280,1053968769662468258),(1281,1612349146651181097),(1282,210563725279268),(1283,128658296758419),(1284,1441185969646010393),(1285,11806488197316097802265),(1286,66527702040612),(1287,69826169856041),(1288,140754200363177),(1289,1720444884228071518),(1290,1121499673255026852),(1291,120410080764051),(1292,1657386792662171689),(1293,128657491206250),(1294,11946778787),(1295,1540282755446358041),(1296,3088727),(1297,10920981429183024775176),(1298,15705358435),(1299,229256563884091),(1300,2810167),(1301,196819964190755),(1302,1071986469458731210),(1303,572025879401316411),(1304,3449191),(1305,3137895),(1306,3137847),(1307,1541606744826354489052078899593220),(1308,15385584476995955048555),(1309,195728975347780),(1310,1720444884228038750),(1311,14430011545),(1312,1153061708514443471),(1313,106397868842559740739944480),(1314,1315107718994124837),(1315,136351858360469),(1316,66527366365234),(1317,210015244574767),(1318,12617810067),(1319,1612350796187099206),(1320,9372081033455855272152),(1321,563012083210747952),(1322,1724940787072729168),(1323,14899929295),(1324,2892119),(1325,93700237486280253547135032),(1326,37783101322572609528234026),(1327,72846562340430665466994858),(1328,14698406047),(1329,1851579),(1330,421967250557172199599835668073178181189636),(1331,1396182409099395094),(1332,1441214007326613529),(1333,3023169),(1334,119860459299015),(1335,17181941995),(1336,2039977),(1337,31133455808773400576704534),(1338,1035950524204638402),(1339,1153061708111864030),(1340,837767947586076827),(1341,140754468872427),(1342,421970241644703555866608611574444099420164),(1343,71032767728592055201939643),(1344,1657393389933281360),(1345,8523817070),(1346,8670992153819391287450),(1347,7221161813223830109583615036997700),(1348,1657386792527724585),(1349,1148557009912447198),(1350,140203706269759),(1351,9408974521053518610654),(1352,119861331034202),(1353,128656686538949),(1354,9408956492909703970936),(1355,16711868564),(1356,1153061708514156719),(1357,122060489089183),(1358,927843789497942074),(1359,76473302905775407435628702),(1360,1396148323836379174),(1361,170428262187046),(1362,170431215001641),(1363,1053944575775555645),(1364,1148554810352271576),(1365,12617996332616565530703),(1366,12988048106798344429600),(1367,4685981961960506916923),(1368,1121514517534335126),(1369,136903627628703),(1370,140754468716763),(1371,1153060609539662010),(1372,131957302050973),(1373,1414200106009714714),(1374,13135541006139197259780),(1375,4612194985665668546608),(1376,196819964190758),(1377,122060287959235),(1378,1058450378654703779),(1379,1720444883825385566),(1380,1148547113099706558),(1381,563016481123041336),(1382,210564866211900),(1383,579413369298807706251911594146),(1384,1044953869933224007),(1385,6789163015433339715732),(1386,1540282755446104089),(1387,1396146674166276143),(1388,14899929286),(1389,1071985919434211494),(1390,210563859537958),(1391,25636626463),(1392,1396176911138701359),(1393,1067481766225600674),(1394,9335110951675620638893),(1395,6490995070208541939826002567299113),(1396,1004406083547447455),(1397,1067482319001313434),(1398,86871620378773),(1399,210562785607712),(1400,68310876637340193592213667),(1401,8191327264454657376405),(1402,129207516225743),(1403,66524614721561),(1404,122609909039255),(1405,1017922930213347477),(1406,1085498367583994054),(1407,7600842277073078861864),(1408,9335124487216131555484),(1409,1153060608599883932),(1410,4686036004053235204121),(1411,139652607492221),(1412,92369178271801),(1413,1540282755446259737),(1414,279798931323641768027426439172),(1415,1441220604195176496),(1416,136354072600696),(1417,8781713157803979694253),(1418,1396149973305196582),(1419,139652608213087),(1420,126458199302230),(1421,13691756731),(1422,1148549311249539162),(1423,508963386768711721),(1424,23623090193),(1425,4686017980310755983416),(1426,17181909223),(1427,1053925883809447993),(1428,1396185707433099286),(1429,3137857),(1430,12175278980096028401733),(1431,1724948483452756009),(1432,1441214007192395801),(1433,2679109),(1434,11806461204855593074729),(1435,11990734953972924284934),(1436,1878054926790713394),(1437,13577312604388932247593),(1438,122608902406295),(1439,140754200363223),(1440,572023679438250025),(1441,14647124667723489001476),(1442,136903626842135),(1443,1720444884228071483),(1444,963211045192990292199648395270),(1445,2039956),(1446,128657827389637),(1447,15906480276),(1448,195726291075108),(1449,202317723713613),(1450,1117005968963780728),(1451,756688306120753175),(1452,140754200355031),(1453,1067456477726613652),(1454,94908868180439524536967218),(1455,136355146301539),(1456,1117019716415799416),(1457,1085498367583994071),(1458,195721459228708),(1459,1761433),(1460,118478235595455469220659206),(1461,11806479191216354689049),(1462,208915598368813),(1463,6369374840931900075437192479227932),(1464,8781695141206715383966),(1465,1603350193733214249),(1466,1071986469458690091),(1467,193520355352608),(1468,14698496159),(1469,15772041379),(1470,93696436884974090198597657),(1471,193520355377181),(1472,140754468872379),(1473,112162736898212),(1474,1765458338164301890),(1475,963872583362273338),(1476,118761685794995),(1477,66527634800690),(1478,918838790139011245),(1479,1761476),(1480,14094393462680986837086),(1481,9777116656828877504516),(1482,6288116494234483329109414275072041),(1483,15637979284),(1484,1441185968840581145),(1485,1724948480298278938),(1486,170432825466915),(1487,117279824591127128993562628),(1488,4686035996356653686809),(1489,1121528813870317752),(1490,1720444884228071486),(1491,188022327492615),(1492,202317723713553),(1493,1697919189308506192),(1494,927837191354384408),(1495,1657393389933035568),(1496,1116996073627648164),(1497,8892389116999288766630),(1498,14698537114),(1499,1761485),(1500,1396146674166259734),(1501,145655974592827369775372087065332959723524),(1502,136904097587398),(1503,188180185631299740482142339076),(1504,195727566143586),(1505,195728305225836),(1506,71637488735172820901052570),(1507,594269857736636515620433125417),(1508,855786745484386458),(1509,1035945575865442501),(1510,139101912670395),(1511,103366442500249),(1512,136901815582873),(1513,23891640325),(1514,93701049016884614824083494),(1515,8855310942778535420013),(1516,136903694680233),(1517,1153061708111863998),(1518,10920981429183024775204),(1519,1751954682080706564),(1520,1747420847360221218),(1521,970660447901263577446470516742),(1522,69827109306424),(1523,1396185707231723558),(1524,8892393622247847714991),(1525,14094708658021329158191),(1526,208915598770235),(1527,111232612894837719274242095),(1528,210015244656719),(1529,1441185969646010397),(1530,1769629),(1531,1860017435785347094),(1532,1540282755446358047),(1533,12175256455500821782597),(1534,11437553313642279329817),(1535,1630372891680661546),(1536,1540281106178916377),(1537,136903627653299),(1538,544969643799281696),(1539,9408897926320587399322),(1540,139654017310878),(1541,13208364209366475989071),(1542,9408924972110828609702),(1543,9482775010346799063275),(1544,8781695141206178521257),(1545,9408686257138100986026),(1546,28186763351),(1547,139100771614868),(1548,631415313429530980201629188242),(1549,3121473),(1550,4612172441276031369264),(1551,1148550411768807614),(1552,114857324944418279247003774),(1553,8892393622247847977167),(1554,188022595969046),(1555,1148557009375445182),(1556,1720444882751512638),(1557,1540300897656692758),(1558,1720444883825385534),(1559,14094348402491497693278),(1560,544987785875390520),(1561,140754602934335),(1562,188022595969094),(1563,25502392365),(1564,1148557009375183023),(1565,10330568525233403404308),(1566,539799590273130441112164728978),(1567,8781695141208057569449),(1568,113262516879511),(1569,15238064573655093862462),(1570,1153061707843092655),(1571,1058467972921122988),(1572,103366643875993),(1573,16711868612),(1574,122060488827027),(1575,1121526613773099180),(1576,77682376290325531360313508),(1577,139650997313662),(1578,127008827957394),(1579,9408974521053518479550),(1580,963883581633183830),(1581,139100973129898),(1582,70126184012817579743232136),(1583,8523364145386782736542),(1584,34897276695312302056303258289805607560531941572612),(1585,29621892683356498305630233),(1586,1950120765085261849),(1587,14497063097),(1588,986391685037899923),(1589,1605779),(1590,981897980142665853),(1591,4612194985665668538409),(1592,1085498917339250839),(1593,2843688058649446973674067388606918025784049732),(1594,25636626523),(1595,1144027566728003710),(1596,8707921672961711890605),(1597,8781690634858913095846),(1598,1000352269940497351730329354272),(1599,17114833137),(1600,140203236450478),(1601,122060489056415),(1602,128657558904986),(1603,13208350698567593484329),(1604,1139522868595876012),(1605,140754602909903),(1606,15503605923),(1607,9298212923640260730916),(1608,1117010363855863903),(1609,76775645036653101095714910),(1610,1144046261109653599),(1611,1035945570563047519),(1612,1144052858179518559),(1613,9372081032906099441784),(1614,8338730055520220397731),(1615,837756402512601234),(1616,8855274894738653503546),(1617,1693493114512064568),(1618,628949711139100025436471885950),(1619,1062978719843868847),(1620,1693493109143355513),(1621,138554573144173),(1622,1148531167496462499),(1623,1693489815038001258),(1624,1711499815500619836),(1625,9372081033455855141048),(1626,15503679651),(1627,8707709976289488486569),(1628,1157562009069781155),(1629,8707709976289488486563),(1630,1080992568865448047),(1631,102265185853589),(1632,76775423657685628815917169),(1633,72543150109230114912059504),(1634,9371950410921632088210),(1635,8597182657875672514718),(1636,113812272791710),(1637,9298212981914779746415),(1638,70729023208277106410512445),(1639,106664373272725),(1640,1053953926456688786),(1641,1144050659156230239),(1642,139654620708927),(1643,8634076146023091421330),(1644,8634076146023091626146),(1645,1135009369202589759),(1646,8670969634168966987923),(1647,8634080649623994147002),(1648,14130777950603501305881),(1649,1035930177400258623),(1650,6862990526324183097490),(1651,120410080755861),(1652,9408974521053518610622),(1653,9408893448012479111354),(1654,131407344656581),(1655,8634125685620267851962),(1656,1892515),(1657,846777896962203817),(1658,9408893441965165158590),(1659,139650460008511),(1660,13577366650333441122352),(1661,70730646706396580033298491),(1662,770074875949179309815732068393),(1663,113811936993429),(1664,1053962722549907605),(1665,76775645018614513330536508),(1666,1878133001713328188),(1667,68311208692245968312369315),(1668,999919527021469868),(1669,76171477274750962639601724),(1670,14094393464882962882654),(1671,1148554810351902895),(1672,1053944575775580218),(1673,138554169589859),(1674,2039961),(1675,855786745148760218),(1676,8191327264457073377426),(1677,138550948364351),(1678,139650459492411),(1679,67103463590368790980288686),(1680,108208011494538636239503430),(1681,70729097265498519908925594),(1682,986399931912011934),(1683,999919526887252140),(1684,1017931726843314371),(1685,1153061708514418895),(1686,1605789),(1687,1612349146650951747),(1688,3137899),(1689,14094393438487771480174),(1690,886430052577154553903103885368),(1691,15054083446902440427589),(1692,1878102211629654123),(1693,328071086357032343830260683516956073779241),(1694,76473450457217142646161471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474264,get4 s2474264 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474264 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d824b2c96500e5 0x26a419188971a7a 0xc8e4ed885b1a76 0x21ec224820d083d) (w 0x1d86191847f090e 0x1a020b4c20702d1 0x28ec06749a988f6 0x11e463049db86b2)) (q (w 0x25cc39c8b7308f6 0x200441687830f16 0x18c42cd89950f9e 0x1e04499889f1122) (w 0x1fcc06d886c9477 0x24cc51d831d0bbe 0x21743b08caf0f02 0xf62191c5c90646))) (q (q (w 0xb42754761875e 0xf244ee4a3b805e 0x2fca657c9730aba 0x2fce3c6867105de) (w 0x78c0f088d30ec9 0x34f60f180549a77 0xa1a69fc3cb09ad 0xb6c0f18023120a)) (q (w 0x9ac58d82d9158a 0x2b026a0c30319b6 0x22da6a1c1950b36 0x26a6245848d1352) (w 0x34f23c7c4d10f1d 0x34f616d82d901fa 0x32226a2cb1b04d6 0xf62644cd3d15ca)))) (q (q (q (w 0x158c4f483af081a 0xf7e1ef84e49a8f 0x2bfa6a3c0cf1a8d 0x121c69d4d49800e) (w 0x11fc4728c47171e 0xc8c319857b1a77 0x2b6464c4d4b819e 0x32bc4d44d4d88fe)) (q (w 0x13941b18d4d16e6 0x25cc4c88d4b0c5e 0x350c25d8a3b0f06 0x34f2272c7890e9e) (w 0xce458d826b0606 0xc8c272807900f6 0x1396156878d0ce2 0x31ac21388cf193d))) (q (q (w 0xce264fc469138a 0x327a6a6c07900f6 0x353e319857b08fe 0x353c3178d3513ad) (w 0x12ec19182ad09ca 0x18043c4874f019e 0x8a44d444e59192 0x32bc3a78933186e)) (q (w 0x1e0c3c487811296 0x1fb43dd86010c5f 0x139627288631032 0x26b425d89db084d) (w 0x13942b38469120a 0xf62272c32308fe 0xebc464c40d06c2 0xc446a54d358aca))))) (q (q (q (q (w 0x352e30087811266 0x21ac67182e71861 0x225c42d82ad1a96 0x352e1918d3509ca) (w 0x11a4482820d0841 0x325c2248d4b0ace 0xc8c69a847f09ca 0x166c61b8c60841b)) (q (w 0x252c49987390b32 0x1e2c4ba847b08f2 0x180415787830f02 0x2d0440e88430843) (w 0x18d41818d411a8a 0x1d3c49989911476 0x1e0c3c4878112e6 0x139603f86010976))) (q (q (w 0x218c210807f1081 0x13943dd87ed1032 0xc8c69a820d019e 0x351467144e58b92) (w 0x1e0449986350606 0x1fc42482b10c06 0x34d4272885b019e 0x2e5a106c20d0646)) (q (w 0x2314158cd2d015a 0x836191820d09cb 0x34d4106856313d1 0xed4694420d8646) (w 0x196461b432389a2 0x15ec03a465996e6 0x34dc26b49759a76 0x21fc5bb861f008e)))) (q (q (q (w 0x54c19a82ef171e 0x213c41a87d70556 0x1ce43388b7300fe 0x1ea43d587410e4e) (w 0xc0c4ba86350f4a 0x1ea669a84bb1a8a 0x109405287e71a31 0x11fc66984490646)) (q (w 0x213c3d488711742 0x33c44a886100fe 0x15ca191c20d1152 0x34822b9c4d304e2) (w 0x1f5c1f286311466 0x225444e858f106a 0x28e44198c9087cb 0x11fc44e88950b1e))) (q (q (w 0xc8c1f2c45d07ca 0xc8e6a3820d1152 0x218444a8a0f1139 0x1394191c20d0646) (w 0x83610688a907ca 0x8342b680250c51 0x32da106c3230bbe 0xc8e179825903c6)) (q (w 0xf96135892500a9 0xed46118be91a3d 0xebc38447a989a2 0x13441da87868e13) (w 0x242d381e69067 0xee2492c4d31846 0x9ac140497580d6 0xc8a4c8c2f30312)))))) (q (q (q (q (q (w 0x44c63e43238ace 0x28ce08189248227 0x8325a0c315107d 0x3214213420d8a1e) (w 0x18942b78021023a 0xb62010c62914f6 0x8dc16d411d83b6 0x2e5e13882dc94f7)) (q (w 0x308e10689a51155 0x4fc07e88c51249 0x7ac1388ac505ba 0x318647289c50e5e) (w 0x11e42c9815f146d 0xe7c47e8525141a 0x22ac3ef883d08ce 0xaec3ac88990976))) (q (q (w 0x188408b82ed1142 0x308c3cc88ad13da 0x31861068c61041a 0x31ac4828cbb0e5d) (w 0x327c2ee8537084e 0xebc23489c5019e 0x2fb42a289ed08ce 0x8344568c6110ea)) (q (w 0x2c6a2eecc230f32 0x9c46834c61875e 0x11a4519872e9923 0x311c2b387a911ca) (w 0x22b417089e11142 0xabc0c683188f53 0x9fc397885302ee 0x15ec29b85330156)))) (q (q (q (w 0x314c64f842718d6 0x15144e28467019e 0x22843d482330c42 0x1e642ee82e113c2) (w 0x22ac44c88ad1846 0x61c6284319841a 0x177c315453383be 0x17763b383188a6f)) (q (w 0xc6429bc5370c51 0x19c467b83348e5f 0x180415781530f1a 0x33c21380ab10a6) (w 0xb8445580250ada 0x83418c872f0bba 0x17762b287088633 0x262a384c593146d))) (q (q (w 0x115c3a1472f86c6 0x10241f183de8ecf 0x11ec25b86810e2e 0x214a3d4c15308f2) (w 0x276c5b987a900fe 0x1e0c3c489730e9e 0x17246118ca90e6e 0x12ec45587df107a)) (q (w 0x22b418c847f1132 0x1cde287820d10ca 0xcfc1f18b3706b5 0x6cc0d884db09ce) (w 0x364069812f043e 0x2bdc3bf8b77096e 0x220c22b885302a6 0x2e3c20f809f05c2))))) (q (q (q (q (w 0x19c44ed84270a6e 0x1d3c4b8896d0e72 0x1e043c5878d12e6 0xab430187830f12) (w 0x226425d8811107a 0xc6439b886508fe 0x6ce287820d1156 0x83643e828b1101)) (q (w 0xa0a10fcac31711 0x24da090c11f0242 0x213218cc8a50622 0x25cc21089db00fe) (w 0x20c425d87830c5e 0x180414588050fa6 0x214415783188843 0x1e0c4b989db00fe))) (q (q (w 0xc6630084210976 0x11e42e7858d1351 0x252c3b88c370962 0x18042a987830f12) (w 0x225c3e587fd1052 0x11ec2c68b408843 0x18c45f8863508f2 0x1e044a58933186e)) (q (w 0x225c21086010f06 0x6cc64d83191126 0x5de0f581768633 0x1fa210c6bb0301) (w 0x18043c1897313b6 0x226425d81b31936 0x18dc213462f8632 0x25b44ed8b8f1106)))) (q (q (q (w 0xabc3c1878b12e6 0x18bc42981530c02 0x6cc44c84bb1936 0x1e1c62343198632) (w 0x9447980e48c5f 0x18943148ab905ee 0x6cc32a8a6f156a 0x2bac1f240e58632)) (q (w 0x1c4435e41b381fa 0x283218cc18117f6 0x41403543e58976 0x1c460f18c688c6f) (w 0x11a41c2809711a1 0xb361668628812f 0x109a39bc6f91859 0x941eb83d119ce))) (q (q (w 0x1e1e314862505ee 0x1742479c9a50eb1 0x1dc42c48ac1043a 0x31401949a58e9e) (w 0x28de3258a6e9467 0xa6255ac49f0c81 0x2e40cb87811196 0x2c2438f87650e42)) (q (w 0xec457f8b8f0c12 0xc0c192832711a6 0x351458d81e30e22 0x1ea2469c1e100fe) (w 0x1cec00a871f0976 0x11fc1da8b210e42 0x109c6358c9f19ce 0x34d451b85a30b92))))))) (q (q (q (q (q (q (w 0x7c40f088d300fe 0x1e243a78d350b46 0x33c300878b0e72 0xac402a41e181ca) (w 0x143c69a81e10563 0x29fc60f41e189ca 0x4145428c6889cb 0x13441da838891a7)) (q (w 0x2a162d186408713 0x1a2561ccbf084d 0x307a575c3250ae6 0x11a42138cbf027e) (w 0x2cde4d5884a95ff 0x1ea25a0c50f054d 0x215442187a996e6 0x212a5c4c7bf10d6))) (q (q (w 0x22443e7885d0f52 0x2c845c488030f53 0x127c0a183849713 0x7846758afe97e3) (w 0x1d9c5c44aff81ca 0x25cc4a5874f0e72 0x17243c187890f16 0x2bfc23f81e1144a)) (q (w 0x2bfe5a086010a1e 0xba64fe82e90a6d 0x34ac60f85b11881 0x2bfa4fecab5070a) (w 0x21ea57fc0e505d2 0x26ac4284b37966e 0x32c1c24b419102 0x59c5a040cb91ce)))) (q (q (q (w 0x32c213809f166e 0x25cc4a5896d0f5e 0x1e0c3c582b91612 0x33c325860100fe) (w 0x9ac28785db0bbe 0x32e0728aff03c2 0x2c1ec8b8d0561 0x178c2fe817106aa)) (q (w 0x129425185df019e 0x5c613580e50c7a 0x1c3429083e90a49 0x80416c867f039a) (w 0x741e482e1022e 0x202c4f0854d16ca 0x7840b880ca803b 0x127c4fe40cb95fe))) (q (q (w 0x65421984ea82e3 0x1a0404f88b701a6 0x54c23c847b084e 0x212c5b98489090a) (w 0x1fc42e87a9164e 0x25b439c89db0a1e 0x1e243c589730e9e 0x21ec44f86010f06)) (q (w 0x224441688010f9e 0x5c40f08a250b92 0x65607280cb0042 0x109c0b3809f1681) (w 0x276c03f82b91612 0x1e2c4b9894b12da 0x289428786010f06 0x2bfc135817103c2))))) (q (q (q (q (w 0x65407280cb0042 0x33c2d18c9e8197 0x2494635873282cf 0xe243b08167094a) (w 0x59e2ef80cf0bc6 0x22720b8cc6b00d1 0x59e07280cb02ce 0x151417d838f083d)) (q (w 0x25cc4a589db17da 0x2a5445488950976 0x21820cac0cb01ca 0x1b740f0caa50a1e) (w 0x6560658895032a 0x2fb415f854516e9 0xbee173894b0dce 0x59c54281950c85))) (q (q (w 0x21c4072889d0b46 0x78444a41678196 0xb9c4f087990dbe 0x59c06588a910e2) (w 0x6566958b5482cf 0x59e07282e902cd 0xb2c1d4853300a9 0x11a423383b101fa)) (q (w 0xc941938b5511ca 0x78607280cb02ce 0x34aa165c3b30c5d 0xc941938b5503c2) (w 0x78606580e502ce 0x25cc4a587570039 0x1f3404f89aa803b 0x1fc213850f109e)))) (q (q (q (w 0x78460f42e98196 0x139429f41e181ca 0x7a42d8832517d2 0xd542ef8a9886ab) (w 0x15dc58d811c86ab 0x1a9417480cf07ae 0x20d422e826b003a 0x21fc45488950976)) (q (w 0xd5444e8325093e 0x3940b381e1152a 0xc9c0ca411d8196 0x6563258645064a) (w 0x65454a83251871 0x3940658167023a 0x47656184688197 0x11a4213813f197d))) (q (q (w 0x656472806682cf 0x195a0f0cc8f1149 0x331c08e42e98196 0xe3e09f864686ab) (w 0x2f5a1f4c26d1939 0x2fb4242c0070012 0x82418044e5953a 0x98c53e42098bc2)) (q (w 0x191454d83548603 0x392299c0e505d2 0x26c2174c2e90c82 0x1b42e045778986) (w 0x2a9c67d45db80de 0x8ce11983b88bc7 0x3dc1d783d5119d 0x11a41aa89c508ce)))))) (q (q (q (q (q (w 0x240cf83e88c5f 0x14c407b80fb0216 0xebc4f483d50a5a 0x11a44e288c308ce) (w 0x34fa0cfc0e50a66 0x67c28943e98792 0x2fc40aa419f8196 0x14b60378cc882ab)) (q (w 0x25c3b0cab90c55 0x11a41c28155027a 0x219c4d58842812f 0x21e42be887c82ab) (w 0x224c2c883008f53 0x12a180c831100a 0x1ea418085771356 0xf4428f83b9067a))) (q (q (w 0x20ea180c39f0a8a 0x21323d4c87d0f52 0x83c03047af95ee 0xc04315827f04fa) (w 0xa8c59b801902aa 0x1b409b8391013e 0x107c213876700de 0x17940d58a2506aa)) (q (w 0x232c4b6846708d2 0x1e0c3c0878b0eae 0x14cc07280970c02 0x1860658513033e) (w 0x18409bc5db06a9 0x217a030c0cb033e 0x9fe449820f954a 0xba2180c3f90771)))) (q (q (q (w 0xf7418c42e98c5e 0x25542e78577078a 0x1d043b8875b03a6 0x1e6c6858a5d049a) (w 0x2fb41738a530f32 0x22542be84bb1152 0x299218cc89d0a8e 0x98c1b282c1065e)) (q (w 0x101404b887f149e 0x1adc3b685cf0ba2 0x1d7c3ab86df1462 0x39c1cf85770eb2) (w 0x20243eb846908ce 0x151c44a857d106a 0xba418c8a8d113a 0x117445185130356))) (q (q (w 0x394065806110e2 0x2714080846880c3 0x67c09b8060812f 0x5e45b240618196) (w 0x4061ac8c4a81cb 0x38209bca350531 0x38605582b708b2 0x1820cfc9611549)) (q (w 0x328443a42e98a16 0x28643a48a028633 0xd564748a02865f 0x32e21c8c0910f59) (w 0x183c1c884d30466 0xdc41b689890bfa 0xe1421f821f08ce 0x1842888061089e))))) (q (q (q (q (w 0x217c5978d328467 0x178c43643919136 0x178e0048cc28a67 0x10043f082771965) (w 0x115421280a50fce 0x10022f2c2e900c2 0x8541098a4d0fce 0x33c1b0835d0af2)) (q (w 0x2282200c2e90bca 0xe422f2ccbd0afa 0x329465e87e50516 0x107a317c2e90802) (w 0x2fdc39e46b788aa 0xa9405c8263032e 0x1c8438d84bb09ae 0x38452687650e3a))) (q (q (w 0x15142bc82150426 0x33c1b0835d071a 0xe363f386b706b2 0x15c438ec0cf083d) (w 0x11543178233071a 0x184288806105d2 0x100465e8c6e8467 0x154c44c886b10b6)) (q (w 0x8cc44b82e91126 0x21221c6c0610a22 0x19c41818a690ece 0x2fb42bd879d0c8e) (w 0x224c2a9885b18de 0x8cc43588970a22 0x8ce174838d00c2 0x2602174c64f0639)))) (q (q (q (w 0x151c50c438d8a8e 0xe4665e83908803 0x46c06783d51a01 0x18342118469083e) (w 0x1860308233156e 0x279a119c45b0c31 0x27aa306c79d0ce2 0x1862317c2630542)) (q (w 0x25843174721856e 0x49409d81588e93 0x1e6e29686468ebf 0xe6c1ce8bcb07fa) (w 0x1f9620a89fa87fb 0x33dc432819f16d5 0x1abc078419f90a6 0x229c1c8889281e3))) (q (q (w 0x202e1e885748723 0x97a119c2b70465 0x22da12fc5930336 0x1ec19d48e98b0e) (w 0x534602492580f2 0xd3417f43098612 0x26061e08bfa85ff 0x34721e0c3c11659)) (q (w 0x134c46d49898576 0x26c610a8c4e91b7 0x17922c5c26d0b15 0x16ec57545e589c2) (w 0x27ee0048a9e93d7 0x321a11ec0110479 0x2c24249fd8986 0x294e1358bc4890b)))))))) (q (q (q (q (q (q (q (w 0x107a16ac4cf05a9 0x9ac6914a5d99be 0x12661b3849894cb 0x2f8a53ecbd31579) (w 0x6cc02a4a8580f6 0x2a1e0058a868367 0x6d2546ccef083d 0xf4453641b597a6)) (q (w 0x1df411b8543194e 0x1904254823b09fa 0x2ad42658bdb1306 0x17242f242378b66) (w 0xaf62a482bc8bcb 0x234254dc29f15cd 0xc644394a9f940e 0x2ad62a988a68633))) (q (q (w 0x2572092c0fb0249 0x142c30c4abd88b6 0x287c514862e9587 0x139e47684e69453) (w 0x119a476c64914dd 0x279461d4ae787ea 0x27960a982a10c5e 0x2bae1da81eb00cd)) (q (w 0x2b0a57fca390f45 0xed42a14ac388b6 0x16ec0f489eb09a2 0x2c9e1da8d1e93d7) (w 0x65603684a5032a 0x301a596c10302e6 0x27ae4f58273020a 0x27ac4d783271659)))) (q (q (q (w 0x15f442e4b2f9186 0x19125baca890b9e 0x2e362528b89864e 0xce25e2c3651a5d) (w 0x7ba123c30d048e 0x2cb440d41ef9792 0xa625ebc9eb0256 0x15a40d94be392c2)) (q (w 0x19c19541b381b6 0x6cc3888ae500d2 0x2cb20d9c26b05ee 0x1c464f58009195a) (w 0x297a572c15310a5 0x218a596c5a703d2 0x2fa644b88ad00ea 0x4144698c6108d9))) (q (q (w 0xb742ee8b1a91a7 0x297c2d280090206 0x9ac26981eb165a 0x21942f2832e8bbb) (w 0x1caa596c899114e 0x218a5f8c8e51a4e 0x1dfa5fbc57d065e 0x2fdc44f4bfb9836)) (q (w 0x22b46658be897ef 0x30160b482d897d3 0x306e5e683af142d 0x2b1a166c2cd0c49) (w 0x216a4bec4b712fa 0x11a260fc8930802 0x30e62208c23903e 0x1dc44c68c1f1121))))) (q (q (q (q (w 0x34343d287a71462 0x1d442a4c1f997a 0x9fe13f886e80eb 0xe6c1cc83d3081d) (w 0x2dee1388b7a87a7 0x9f453dca7b05b9 0x128459e8007013a 0x2dec01b810511a6)) (q (w 0x218a59ec26b0bfa 0x21d2620c873154a 0x28d44cb419f833e 0x313e4568c41146b) (w 0x111a5ecc44f17b1 0x1a32628c0370066 0x1a363e78801105a 0x314e028804f0af1))) (q (q (w 0x267a630cbf71149 0xa2c4264c69997a 0x83443c4c879092 0xc6618c886a841b) (w 0x7940ed8d2700d1 0x2b3431a4c8f91ca 0x65c2c28698959b 0x32761d583d88d33)) (q (w 0x2142261c4c30a41 0x154c1974c87990e 0x26bc6a480130976 0x32b400580071036) (w 0x13d264fc327064a 0x13d2650c3f907ea 0xe5a49fc4f9127e 0x336401b801f1372)))) (q (q (q (w 0x8f2652c8e508ce 0x3494233423d86de 0x13e2653c07100de 0x18ca27cc035006e) (w 0x151c25e851f1a62 0x97427b4ca98afe 0xb7a12ec93f0476 0xffc27a41ef83de)) (q (w 0x9cc0f74cb787f6 0x13d265cc06d00ce 0x27c21bbc5bd06ee 0x4840ab49f1864a) (w 0x1a41b787d48243 0xadc3cb4cbb8b7e 0x13ec26585c29987 0xdc01a806909f2))) (q (q (w 0x170e2db854289f3 0xf4a2dbc5b7187d 0xfc2b884550e3a 0x191424f87b10b9a) (w 0x10922e6c23f0f0e 0x185c2b880cf04ee 0x17342fe84550c26 0x184a067c99d0f0e)) (q (w 0x190c1928455151a 0x2daa067c083019e 0x327a2e6c8e112c2 0x1e1c22a86130a22) (w 0x1c00480130afa 0x1cac194881b0016 0x129400580070012 0x20c2e086410c86)))))) (q (q (q (q (q (w 0xad44c840cf819e 0x33e64580ce8e3b 0x333a0b8c78f02e1 0xd7e20f842306be) (w 0x184252863f0652 0x2adc04184550c26 0x2a723c7c0cf0fce 0x1c6a4800b178e)) (q (w 0x12942dd89af1036 0x1e3c32286430256 0x2adc04180cf0fce 0x65c5f183388f1f) (w 0x54c05c8013049e 0x206c0038d490f9a 0x127c2518bad18b2 0x16e464f48e18606))) (q (q (w 0x238432049918af6 0x23864f58b8d1322 0x3524242832f0025 0x2f5c2bd89af000e) (w 0x267447086430256 0x9ac2fe87e10972 0x27ac1668b8d0106 0x1ec4067878f16f6)) (q (w 0x9fc4b089e6819f 0x2fb2095c84d10de 0x2154420827f8c1a 0x19b2306c57d065e) (w 0x216c43c886b0e92 0x4ac299860d1092 0x318444b412b944a 0x4ac299ccab144a)))) (q (q (q (w 0x1d244f3412b9956 0x1836426887d10de 0x193424f8a710255 0x1832095c0cf0c92) (w 0x1d045e0466d8aa6 0x2c7c53888408f1f 0x9fe173827f1092 0x252c39383951615)) (q (w 0x1f9c1af43958f32 0x19b413f8a9d08aa 0x1a7c398427f8c1a 0x2ddc08a847d0142) (w 0x279437184150e72 0x22040a9862f1452 0x117413f887310a2 0x11fc32686490256))) (q (q (w 0x18ec25284a3093e 0xff208acd15019e 0x33c326803f138e 0x18622a811500c2) (w 0x182095c3051539 0x308c483406194e2 0x345408a806104ff 0x128c469806a80c3)) (q (w 0x6560378194822b 0x47e0ab811f0845 0xd7e003800b003d 0xb2c23684d10c6d) (w 0xb2e25185b90766 0x22e21fec9731785 0x13ac133830f04ca 0x1d2c14b829913fa))))) (q (q (q (q (w 0x2e40cb83fd0dba 0x213443e889b10be 0x289444988310fa6 0x1b7223ec7cd1956) (w 0x22e4539463787fa 0x17dc133830f0cdb 0x2e431b82970532 0x1f3c416884b10f6)) (q (w 0x65c19785890afa 0x100c3ee81c08d3f 0x293c5ba809f06c6 0x1a943a5876d01a6) (w 0x21740a980b907fa 0x5ac34f884110ae 0x107a34fc03f02b6 0x115434f84d5069e))) (q (q (w 0x2c321a7c7cd144a 0x27640a785d705da 0x1bcc3b689c3048e 0x216c0a9824f07fa) (w 0xd3c3e587fd1092 0x29c42fe87cd08fa 0x3454655845504d6 0x994133866c869f)) (q (w 0x162414b830f0bee 0x65c19786370532 0x1f0401880150172 0x121462c8bad1a92) (w 0x12e408a881b000e 0x29c42fe87e10f9a 0x27ac22a826b1a2a 0x19341a78b7b032a)))) (q (q (q (w 0x456067864900c2 0x127c2258d151871 0x29c42994115822a 0x18408a8b2f0c9a) (w 0x2a030c0cf0c92 0xf4a067c4a3094a 0x183445241159796 0xc143a48a68832b)) (q (w 0x2204431887310a2 0xbcc10382dc869f 0x2a72103c26b0382 0x11f662c8bad13ca) (w 0xb2c3dc80cf164d 0x132c5bd89eb04e6 0xb2e03088dd0b66 0x32ec0828c85083d))) (q (q (w 0x128c252863b16e2 0x32d422a85050c26 0xf4a242c2cb00c2 0x107c1ae801f006e) (w 0x1f5465244d591ca 0x121426a85bd06e6 0x14140418cb50596 0x108a165c45500c2)) (q (w 0xb2c22a86b71a02 0x5bc4fa80348597 0x237427a84f706de 0x141416584cb0b66) (w 0x1534454406180c2 0x133c1d842cb913a 0x23cc47e43b19942 0xdda242cb55135e))))))) (q (q (q (q (q (q (w 0x23941d84377899a 0x12943be43b188ce 0x2eac30044d58946 0x192c010460d8a8e) (w 0x18de25e851e8043 0x227a336c1670c8d 0x2a9a34fc8a51076 0x1d5c34f8cb111fa)) (q (w 0x133c033469f9296 0x8545264731899a 0x1d8440942158426 0x225a3a4ca0711a2) (w 0x1d863e58829021e 0x240f28cad05b1 0x18e4300477d84e2 0x149408b87088c73))) (q (q (w 0x1c264f0854d11fa 0x18aa1c7c5db071d 0x15a429f846b05a2 0x6bc2fe8c8914fe) (w 0x27ac4608b7b019e 0x1f0631d863d094a 0x1d86449876110d5 0xebc07b88c5119d)) (q (w 0x1f2e4e2846708d2 0x12e02589ab10f1 0x235c2e881fb1489 0x26ac42647cf8afa) (w 0x1afc3e7887d0f9e 0x1fec506835b0e0a 0x1d3c3b8878312e6 0x182c3c5896d0f12)))) (q (q (q (w 0x1e2c4b6804b0546 0x2ec235fc2a30c16 0x1afc3e7c1790356 0x1e2c4b68b37141a) (w 0x13345a7809f0c16 0xefc151833d0972 0x41402a80690bfa 0x253c08c81db03ca)) (q (w 0x1d9c1358c5b05ee 0x1842a285711572 0x1f7606d8325093e 0x1843ee832519d1) (w 0x133426780688fbb 0x2cda414c5fd1027 0x28941518b41003a 0x18043c5896d0f06))) (q (q (w 0x109c4db8bac905b 0x25b43ff83590ece 0x18043c1878b12e6 0x3164009872b0a8e) (w 0x1f7406780070012 0x1f7625284a3093e 0x2306289803f072d 0xd5a467c52510f5)) (q (w 0x272c422435786de 0x9a437d8415011a 0xdac015843a84d3 0x1f9402e87070fca) (w 0xf241ad86fd0d22 0x9b40d786fb067a 0x74c27085fd04c2 0x18ac2a284d70a4a))))) (q (q (q (q (w 0x25cc40985fd04f2 0x1afa02ec4bd0eae 0x25cc26b833f0792 0x12f43c089710f06) (w 0x2132348c2a30c16 0x29d235fc54713ca 0x6ac46088d386a2 0x1743d486bf0d22)) (q (w 0x2cdc0aa84bd04d2 0x1d5c4b8896d0032 0x182c3c187810f16 0x26e41cf809f08fe) (w 0x109c67387670546 0x1f740ac849f08ba 0x1760308767094a 0xdfc03489bf0e91))) (q (q (w 0x1741ae8c850716 0x1763ee84a514ba 0x32ec10b83ab0561 0x9ec1188235006a) (w 0x17f43de826d04f2 0x15dc59b40359026 0x25b40ca82a30ec2 0x18043c1878b0eae)) (q (w 0x27c673839f006a 0x1d9c3ee841f084e 0x1746558571093e 0xa1c4c786aa806b) (w 0x321403488d104da 0x129401a835d1a02 0xd63ee805d1956 0x1764f4802516b5)))) (q (q (q (w 0x321407d80551326 0x2944c7835906c2 0xd601a826f18d6 0x16043f2836b0869) (w 0x149428f857703a6 0x1c1c2138ce7073e 0xcfc1e4835b0dfa 0x1d5c4b884d706b2)) (q (w 0x18043c1878112e6 0x540138547097a 0x316454e80130e56 0xd406780070012) (w 0x128c24f847f0fba 0x204c4de4035894a 0x8c6135882c832b 0x8c4673839f0d3d))) (q (q (w 0x15ec22e8427013e 0x2c843c1807f0c7e 0x16fc300878b0e72 0x11fc01a863b0f0e) (w 0x2c6c3be4231893e 0x17f40b58ce504d3 0x5ae503806904da 0xd741b08b4d08d6)) (q (w 0x129425185bf0462 0x240c4c04231806a 0x12142f684050682 0x24009872b0c1a) (w 0x1e1c11880cf000e 0x117401a857b0c76 0xd625284a300c2 0x84445481a50cdd)))))) (q (q (q (q (q (w 0x1543be82e1179a 0x128c50b80fd0e66 0x279443841a5894a 0x27c5b085fd04d6) (w 0x1a943ab84c28423 0x7340a982a11876 0xc9424f887f18b6 0x1cca118c061152a)) (q (w 0x76c0f28055193a 0x11941ec8b1a83cb 0x100c0f282df05b2 0x15c400e876d0b9e) (w 0xc9413582311152 0x12f454a883508ba 0x31ac4278d2d0a8e 0x15f4213809f00fe))) (q (q (w 0x18444e88a3112a 0x127c4f2887e83cb 0x8440f2806110e2 0x21fc6358427013e) (w 0xd4030884f093e 0x29e402e41e580fe 0x8464f48ab90aea 0x5941ca87e5173d)) (q (w 0x218405c82a513a2 0x16fc27d818d0346 0x228c41a88090fae 0x5ac45484bd10fe) (w 0x1fac1bf838b0422 0x213c0d288711a02 0x127c23f8767190a 0x227454a84a50946)))) (q (q (q (w 0xd741ac8061006a 0xd60f28b4d06c2 0x30ea06ac0b901a9 0xaa40a9860112de) (w 0x30ea0b2cc59175a 0x32c20b5c1530542 0x2f220d2c51f11f6 0x2d520f2c3270206)) (q (w 0x27c454785bd1906 0xf444ba423180c2 0x9ee06d846718d6 0x9ec54784ef1949) (w 0x1842fe84cf099a 0x75429142b184d6 0x21321c5c57d134a 0xec1c5887d01aa))) (q (q (w 0x1ae435e86cf0cf6 0x9ec506815b0302 0x25b4692804b166e 0x1e2c19281ab0eae) (w 0xb645d887830f12 0x27c1cf860b03e2 0x1514405820b0426 0x119c08181190546)) (q (w 0xbdc06d8b8f084e 0x9ac4c782bb08d2 0x18401a82b100fe 0x1c7c2bb801281ab) (w 0x315a13dcd2717e2 0x24141d4827b195a 0x109c6358cab00c2 0x9ee2348467073e))))) (q (q (q (q (w 0x2a3a1c5cc8f1825 0xe2c69283958602 0x1d5c13d805305e6 0x11a408186010f06) (w 0xd4158826b08ce 0x12a06ac0d500c2 0x1e2c4b9896d13ba 0x27c0d5860b0f06)) (q (w 0x2ec44578a5705aa 0xee41fc83f500ba 0x342408c85450426 0x36c233876719b2) (w 0x9ac01a806108d2 0xd8458d835d06b2 0xe54233427b81aa 0xac61b0835d00c2))) (q (q (w 0x35601a80d504f6 0xb543ab85771129 0x5ac39983f50d4a 0xe7c692830116aa) (w 0x40c1e8887f013e 0x109c2338c6b0716 0x11a417b80db171e 0x2274451854704d6)) (q (w 0x9ee030807f109e 0x198405e832d0269 0x1d043418b0d035a 0x1d643ae81fd043a) (w 0x15dc0d28bc511ae 0x2e3c1cf80e710fe 0x12c425a846708d2 0x17442e78b5308f6)))) (q (q (q (w 0x15f451c874b0eda 0x9ec4548231112a 0x1f5c135898f006a 0x228c2a388351012) (w 0x4d603080d5113a 0x21fc0b585f10d49 0x213c02e8a57013e 0x119c3b38d091526)) (q (w 0x228c2a3826b131e 0xd841ac8061113a 0xd406a81350562 0x25b431b8b3681ab) (w 0x18143c1878b0eae 0x9e4151862b0a8a 0x1cc432385fd0af6 0x59c635811d00fe))) (q (q (w 0xe7c213809f171e 0x11a408e838f08ce 0x315a09ac0d5006a 0x35401a806102ce) (w 0xe3c08e4135826a 0x5d4108416788d2 0xac4680846908ce 0xd406a817586c2)) (q (w 0x27c4f24135826a 0x213c45e887f084e 0x354030887100fe 0xd40b38035026a) (w 0xd406a817501aa 0x3563e082cc806b 0x21c443f89e5109d 0x34b41ea89e8826b))))))))) (q (q (q (q (q (q (q (q (w 0x109c06a8ce7075e 0x52c45d40d5806a 0x10541a3843106ce 0x2eb450f8b0b1876) (w 0x107c2138457013e 0x52c1548bac8297 0x1e044b888cb0ece 0x206c300878b12da)) (q (w 0x5432f803513d6 0x1c62c80370062 0x1c4454a80cf0dda 0x11fc01a806113d6) (w 0x59e25284a3093e 0xed4034816f0f79 0x109c46e8ce7012a 0xd42d984cb083e))) (q (q (w 0x132c2d984d502ce 0x9b40c1416f806a 0x5d603481dd09a6 0x18043c1894b09c9) (w 0x23040ba8a95135e 0x1294251803500c2 0xebc4dc88d300aa 0x31ac2138ce7076a)) (q (w 0xd40b787671a5a 0x3560b380d5093e 0x41e03689eb020d 0x40c0b2c16516a9) (w 0x233408e416780c2 0x109c04f810702ce 0x1d9c6968c6b171e 0xd446189c508d2)))) (q (q (q (w 0x16ec54740d581aa 0xe040ca410780c2 0x16cc41584d50f72 0x5be25284a30996) (w 0x8ec12e838109f9 0x132c2d988c314c2 0x42a0bac0351592 0x1a20c1c9e90fce)) (q (w 0x3541ae81958fce 0x5bc0c18c73006a 0xd741ac803500c2 0x129425180d506c2) (w 0x56409283d482df 0x2944f48025010a 0x15410a8b12824b 0x2be404e846501f6))) (q (q (w 0x29400385bb010a 0x128c252816f04de 0x3541b08035093e 0xa0c0c282b8810b) (w 0x2b4136828702b3 0x943b383d50216 0x11a20b7c06113d2 0x9b42bc821319ca)) (q (w 0x27ac2dd806903ce 0xd840b78af500da 0x2a1a0c1c03506ba 0x1844668b55135a) (w 0x5bc57a817506b2 0x60c01a835d06c2 0x4920b7c0d5010a 0x214083800d012e))))) (q (q (q (q (w 0x3541b0816f006a 0x25c6268cdc812f 0xd601a808502de 0x2cdc5a08b210039) (w 0x1e0c3c5896d0e72 0x1a92042c6090546 0x21fc427816b003a 0x21441a889d1152)) (q (w 0xc94135898f1052 0x200c0aa401d813e 0x252c4b68b371682 0x182415187830f16) (w 0x117400e8085826a 0x18423f80350042 0x109c04f807f093e 0x25c44b6814a803b))) (q (q (w 0x1e043c582a91196 0x18454a847f0c02 0x1fc5d6849f18b2 0x248425184a51036) (w 0x2401b80150062 0xd400e80cf0dda 0x339200ec4a50946 0x32143b388d102b2)) (q (w 0x9a4680826d00c2 0x12941b0835d00d2 0xd6417c801d0946 0xd40108061003a) (w 0x31ac00ec4a50946 0x32e28080ca812f 0x15412a8215070d 0x321450b87eb01f6)))) (q (q (q (w 0x25c2d88b4d06c2 0x7425184a5000e 0x115c01e401d806a 0x191c1928164807b) (w 0x27c5c7876700c2 0x25e2348103084e 0x7545b284210da1 0x12c51c85250b26)) (q (w 0x1d5c4b68b41166e 0x18143c1878b12e6 0x1d5c23c87088097 0x22540b586a51296) (w 0x2274454887f109e 0x151402587d7106a 0x96410b81ab053a 0x77c01f81f119e6))) (q (q (w 0x15458d815b030e 0xec41fa806b072e 0x25c2058ca70752 0xd40658021131e) (w 0x464233839f00c2 0x34b463584690ece 0xaec213809f171e 0x74336801d04d6)) (q (w 0x16bc0b38084812f 0x2e3c04f80970b62 0x18401a8021084e 0x2163b3801d08d2) (w 0x213c0b583fd0d49 0x1514648804b10fe 0x9641cd85eb037e 0x27c20e829d0356)))))) (q (q (q (q (q (w 0x7c414382811762 0xec44c7815b030e 0x9ac66c8d091636 0x4641cf80cb0576) (w 0x84676836108d2 0x295c1fa80350816 0x7423380851526 0x33d2025c0610ece)) (q (w 0x1bc038804b0652 0x7423380851526 0x7c01984e2803b 0x61c08281570572) (w 0x81c0f282830312 0x1841358b1b0382 0x339c65d88d28067 0x127c2138c6b02e2))) (q (q (w 0xe1a025c7e713d6 0x216462805504aa 0x21407d8af90139 0x1a413780a50846) (w 0x168c3f3804b06ba 0x7401a80cb1a6a 0x12e3b38061093e 0x187c1c382430675)) (q (w 0x31741ac89dd0a8a 0x19c425b8403072e 0x1e2c3c689730e72 0xabc0a986050f06) (w 0x241af8b711036 0x115c08f80de812f 0x29d404b8bad0156 0x278c4d7800906be)))) (q (q (q (w 0x12c54a80cf16e2 0x32c00e85a30042 0x127c23f8061006a 0x652025c4a50946) (w 0x474211808501f6 0x34d44e28469197e 0x742d189eb00da 0xca042c04b006a)) (q (w 0x311c07e8167013e 0xdc49684691a6a 0x230c00489c513c6 0x168c3e5808519ba) (w 0x1d9c00e804b006a 0x1a041838b688067 0x11ec5b5847903fe 0x19c40198a9d17da))) (q (q (w 0x18143c1878d1296 0x32c157809702a6 0x26bc0188027002a 0xdc4968c590042) (w 0x27140308b5513c6 0x1d9c5d68cdd0012 0x168c3e580851186 0x7600e804b006a)) (q (w 0x3042010c1430c8d 0xbec37940338a12 0x45c1718680806b 0x18626587e28097) (w 0x2d72042c48917f1 0x1604306409785ce 0x235405f83ea8197 0x66c56040cf8d16))))) (q (q (q (q (w 0x9342a585d081ab 0x3be08880ee81bf 0x2ee207dc4cf0f59 0x19fc33080cf017e) (w 0x5b40d340cf8d06 0x4661318a48820f 0x191206ac58901a9 0x303208ec647181e)) (q (w 0x141c508411f8342 0x180c6828782824b 0x1c004872a826b 0x2c2f1414b8016) (w 0x159c3da85e882af 0x596150884e82b3 0x30020b3c57f1075 0x1764315416f8822))) (q (q (w 0x84c02a41718c52 0x9ac1418b83015a 0x10e404288b882eb 0x2162fb826704ca) (w 0x12ba0c1c20d1105 0x262a0cac4ab003a 0x22920d2c6011262 0xd8421441bf88e2)) (q (w 0x7765e880ab004a 0x2ca0efc4c90df5 0xd4c2fe40b38aaa 0x2c6c1b08a3e83cb) (w 0x836286893883e3 0x21d2108c9891629 0x21da10ac8531452 0x153444342178f8a)))) (q (q (q (w 0x27b44564231911a 0x2c544d382988477 0x9761888cf684ab 0xb7416c813f1811) (w 0x1f9c4fa803684d3 0x9e627f842d0996 0x236213dcad5121d 0x300c54b80a5191a)) (q (w 0x115427f82b18ee6 0x33446628466859b 0x9dc1ae8279191a 0x2e8c211841f014a) (w 0x1c9c13d427988aa 0xc4431a87a50dbe 0x223c43b884704f7 0x11c41668279162e))) (q (q (w 0x9e622a8ba3056e 0x35c36f81b10531 0x1bc435187a50672 0x22044a880b9130a) (w 0x22b40a983111932 0x9e442888630562 0x11545d1829d056e 0x29c404182e909fe)) (q (w 0xac6243827a84f3 0x326413d42cd90ce 0x23943b2427b915a 0x220423888771a4e) (w 0xbce238887685ab 0x2c1c45642f99102 0x21d43e685cc85f7 0x974456888310a6))))))) (q (q (q (q (q (q (w 0x9ee13d88508603 0x10b42d08a6d0a75 0x21d413183008653 0x209400e883c8603) (w 0x2d8c0638c70868f 0x51449f4353936a 0x98c439435f887a 0x9ec440438197aa)) (q (w 0x9de13b85fc84f7 0x9dc26684cf0e75 0x242439d4277814a 0x1cba1c3c44b16f6) (w 0x11fc3708bbd0e9e 0x218c0cb8c4f1882 0x9ac3f083868717 0x9ec44b8be90716))) (q (q (w 0x278c04c8a7a870f 0x110c250849d103e 0x834659438b887e 0x194c5ac438f856a) (w 0x2e8c13b8422872b 0x9ec1c78387072a 0xe1e6288c5884ef 0xe3e02781e31601)) (q (w 0xe5636f86f50671 0x31d2070c0e11759 0xe5e61587270f4a 0x121c55e87351759) (w 0x31dc62c84030622 0x115404182cf0736 0x1c01b801f0a16 0x3821d4c0090016)))) (q (q (q (w 0x31d43d2872702de 0x20c63b8c590752 0x2c0048007003e 0x108c6a28cbe81c3) (w 0x3843778cd708d2 0x20c1cc832b06c2 0x7c285819508aa 0x240058007006e)) (q (w 0x2c0048007059e 0x2400588d881c3 0x139a167c44f000e 0x1e9439384370976) (w 0xc400a86310932 0x121c00480070016 0xea61678c59178a 0x11541e989db083d))) (q (q (w 0x7c2f984110dde 0x240058007006e 0xec61678c5901c2 0x1d041d88a310751) (w 0x31dc24386310f4a 0x13e21d4c2cf18b2 0xea440d43b18a0a 0x2400580e10762)) (q (w 0xec440d8585000e 0x2c070801318ee 0x17021d4c009000e 0x1cec3248a8b14de) (w 0xb3c0ca80e118da 0x1c27083a9003a 0xf4a167c00b0012 0xb3c40d850508aa))))) (q (q (q (q (w 0x2c0038037003e 0x2d52070c0e10012 0x18aa167c0e10c02 0x121c1c343a987aa) (w 0x24003867308fe 0x2b3a167c2cf0016 0x7bc084804f05ea 0xe1e004800704d6)) (q (w 0x1c1c3810b01b5 0xc0c00e800b0012 0x42e1678c770256 0x31dc095c01d18d9) (w 0x42c4d78387859e 0xb3c63f8c768217 0xd645c7847c8763 0x15144fd87ff14a6))) (q (q (w 0x27a408485ef013e 0x13c0c482fd00ba 0x25cc0d7801d00a6 0xb3c63b86010f06) (w 0x2d5400480070016 0xb945df42fd81c2 0x13cc58a8335035a 0x7145d6829d02a6)) (q (w 0xefc0bc871b0bde 0x2ae42ba89111832 0x15144fd814b15c6 0x7c00a86ed0c56) (w 0x42c00e81ab0062 0x232c3c18973035e 0x18043c686710f02 0x2c00982cf18ee)))) (q (q (q (w 0x3845aa8009000e 0xc61d882fd0352 0x3845aa810b0f91 0x2ac09080dc8353) (w 0xb840d48bad0566 0x6bc00f89e30062 0x2c300878d0ce2 0x3845aa8009000e)) (q (w 0x7c23889ae803f 0xb3c63b801d104e 0x2a9406d871a803f 0x3524003800b0012) (w 0x1cc3c088cb003e 0x7c6a480e116aa 0x2cec63f81568063 0xc42a289fb0296))) (q (q (w 0x352403987890ee2 0xc60708b55003e 0xc6018812b135d 0x352407082ad16a9) (w 0x112422240dd803e 0x13ac23f843318b2 0xa645f385f5132e 0xdc4f181970622)) (q (w 0x1d3c004800b000e 0x1e0446589330f12 0xab40188c770c16 0x3845aa801f1a92) (w 0xe1c63f873a8063 0x31dc004800b000e 0x42c0774121859e 0x93c50c8a890b06)))))) (q (q (q (q (q (w 0x1e243b88015004e 0x13640bf878d0ce2 0x374303878312e6 0x151c25e80e116aa) (w 0x197c0a581210026 0x206c37682cf18ee 0x2c00380370062 0x1e00f8d490012)) (q (w 0x22f4004c3f307a5 0x112c005c3750a0a 0xbdc61e8c5a8027 0x19c070401584d6) (w 0x312200fc06b00d2 0x2cb2013c2f7056e 0x241c1b1847f183e 0x12e4409811507a6))) (q (q (w 0x107c19585fd00e2 0x183c3088103103e 0x316c16e8015007e 0x15ac105871d02ea) (w 0x9ac17b8053009e 0x27543278649004e 0xf5200ac0db0a8a 0xf5c20f40dd97ea)) (q (w 0x193c06e85750217 0x5422a89d501b6 0x2941448282802b 0x31ac0d98b4c81bb) (w 0x275432488e5142e 0x3e00a800f001a 0x5413582f701b9 0x14c02e401593aa)))) (q (q (q (w 0x330452a899e80bb 0x2c0c2a283910bca 0x1f6430784030c4e 0x5415a80490732) (w 0x107a06ec35d09c2 0x42c315411586ba 0x173c107410b80aa 0x1e9c03a86df0ee2)) (q (w 0x13845c88cbd0f4a 0x4ae66088a68243 0x4ac60f8ad10241 0x183c2a2856b162e) (w 0x1384314862b176a 0x162c01f81870502 0x2f4400a8115003e 0x108c056810b014a))) (q (q (w 0xe6c30786288243 0x61c1be803f0502 0x4ae5e880110b16 0x4ac00f81e501b9) (w 0x2b40858053081e 0x3762708423014a 0x33cc01f81e50fb1 0x103c095801f01ba)) (q (w 0x42c02980a517a2 0x7e2708423015a 0x7c0378cbf0241 0x191200fc0150846) (w 0x376296864307fe 0xc200fc73f003d 0x219a018c4a9094e 0x9ac673410b84c6))))) (q (q (q (q (w 0xdd401980068243 0x2122019c4a70952 0x2eca095c86b0c5e 0xf1c544414b8996) (w 0x1574657859d02af 0x22dc33386810ed2 0x16b42d580068353 0x6ce2658328835f)) (q (w 0x14ea07bc0f708d5 0x9cc57441c5879a 0x29b44118c1b08d2 0xdc028804f01e6) (w 0x2504550404f86a2 0x1541c7887504c6 0x13c0c688ab0546 0x6844178ca1000e))) (q (q (w 0x14f429d814b09ea 0x19442b184cb0b42 0x1714411404f8a06 0xd4401b804f00a6) (w 0x14ec0a584f50342 0x132c32885630a7a 0x208a01bc5030b42 0x132c29e814b1702)) (q (w 0x140c01b85e904b2 0x29c569404f8b42 0xce40a988530566 0x29e18181430276) (w 0x14f41398aeb0365 0x3ce26585a10a76 0x29c07982f505b5 0x3d4304878d0ce2)))) (q (q (q (w 0x132c29d83f1000e 0xa8c12b82430bce 0x17a412c80551156 0x29e2d08503006e) (w 0x9741318035161d 0x714053403590ea 0xa8c02788ad006a 0x22ac2f385e90486)) (q (w 0xdc28185a10996 0x14c452f8b06806b 0x13e0a3846c806f 0x22b426585a1006d) (w 0x13c19540378ac6 0xdc2a181e91a8a 0x132c238888f01fa 0x22b446285650b42))) (q (q (w 0x1e0a01bc0350ac6 0x21d41518ca3144e 0x15142b188ad006e 0x13d201ac8ab006a) (w 0x1a400340378a56 0x228a027c06700d6 0xdd422340678afe 0xf44536803680d3)) (q (w 0x32dc49f40378996 0x29e109802280d7 0x3ce429857f1095 0x2ce207ac35d0725) (w 0x7ac5cb413b898a 0x219455288748367 0x239402741c59132 0x12a400341e5938a)))))))) (q (q (q (q (q (q (w 0x260c3228c450427 0xc9c192800684af 0x95e4c1825704b3 0xcaa144c6b51849) (w 0xace16e82d9027e 0x2bca0e3c1c712a9 0x46c084844b093a 0x1844220411b8126)) (q (w 0x1c167c4a71366 0xb74159813f103e 0xb3c19542fd85b2 0x2ac4003406f80de) (w 0x24404982db00de 0xa1c2fe84d1009e 0x9ac17e816903d6 0x4fc08d800680df))) (q (q (w 0xa0c0b482d905ba 0x1be135806f0502 0x1f844838b7b1989 0x207c19280930896) (w 0x9ac53d81e905b2 0x14c1db8b128237 0x8c05384d1167a 0x9ac5bd85fd0886)) (q (w 0xa1c141844b00e2 0xb6411f881f0236 0x1bc13581e914f6 0x1be13582dc8047) (w 0x29e2c383df0b9d 0x1a08dc6530c29 0x28211fc5a50b4e 0x21e06b80d9010e)))) (q (q (q (w 0x186430b850b0ca5 0x9ce139804e859f 0x65217ec4811451 0x9bc027432987fe) (w 0x96c2f5426f84da 0x26004843e8657 0xc2c45a8b2b1731 0x12e02588b686fb)) (q (w 0x19021c3cc75110d 0x13a1c7c643028e 0x1044447409d813a 0x3740ca43919106) (w 0xe4e5ed8a77028e 0x245a1ccc3a31775 0x16ec00343a38342 0x129c52043b18b72))) (q (q (w 0xee66438852876f 0xf4e25b8a59143d 0x2d2a1eac327000d 0x3e35b800f1a02) (w 0x27a21ebc3790fa9 0x2842028c0511572 0x6bc27d43d98ca6 0xf6613c83d8835f)) (q (w 0xad4007801d0235 0x112c106411b8a22 0xf7e22a82ce841b 0x108c64283611209) (w 0x11cc02343eb883e 0x31462a43f18e0a 0xfce3248612818b 0xfd600e84711111))))) (q (q (q (q (w 0x2a621180a90751 0x330c4498abd041d 0x32543f987a50dbe 0x26744378649114e) (w 0x2f3a013c42b004e 0x22220f8c26b03e2 0x2ddc521420f803a 0x12041078c9487fb)) (q (w 0x16d440b420f8856 0x9c413943ff800e 0x9ce2db83fe84e3 0x13a11cc2390b85) (w 0x21421ffc9f50fc2 0x2e24070441582a6 0xc4445640318062 0x216434c888481c3))) (q (q (w 0x108668a884c883b 0x10c644684811101 0x13a006c00d0211 0x25402740938126) (w 0x416082804e812b 0x13a051c0a3009d 0x3e402740ff81fe 0x13e052804e81f3)) (q (w 0x28b2052c01d1639 0x3fc65c41098b66 0x10d61318b7c8867 0xcba21cc2b1160d) (w 0x12ec053432f8976 0x10f625d8bf6814f 0x242222c6490c85 0x2a2223ec4cd099e)))) (q (q (q (w 0x444077868b0166 0x18ca088c24f13b2 0x27da242c58d0626 0xfc0054489995e) (w 0x19aa005c44f12ba 0x1a2a0a7ca89029e 0x21ca24cc3ef0442 0xcbc42a449f88e2)) (q (w 0x128e436857d0a8e 0x1d9c4b582cd1085 0x21ac2c2886b00ea 0x265a03ac87510de) (w 0x1b943d38299168a 0x265a252c7530e9e 0x110c23f80af026e 0x12944c58363177a))) (q (q (w 0x112c30c829d04ba 0x83442a81970a16 0x1d603a887510d6 0x9744cb829f026d) (w 0x4de435819710ea 0x21d403a8c1510cd 0x2af41588842841b 0x21414b44a590ce)) (q (w 0x2fc45c898a810b 0x350c09b8b9d0182 0x1efc40e86df1462 0x65c4338875090e) (w 0x129442a820d10d6 0x127a03ac07510ea 0x128c00e886914de 0x4de435807510de)))))) (q (q (q (q (q (w 0x4dc106c649093d 0x4de03a801d10d2 0x21a409b82e9093d 0x8343d88075003a) (w 0x1d603a801d10d2 0x4de46f85f51405 0x1d2106c26f0bf9 0x4c166449f9986)) (q (w 0x172403a81ab007e 0x25ac16644a39086 0x127c42184a310aa 0x21cc3248b24859b) (w 0x1d400e886908e2 0x127c1668874893f 0xb3413c886e859b 0x1f9c027407580ea))) (q (q (w 0xe4e11b8392859b 0x302a0e4c4970391 0x212a24bc9950b32 0x153443d449f8a9a) (w 0x12961ac89c88947 0x12a62a6855f0d19 0x10fc06380c500d5 0x9940ef40c58886)) (q (w 0x77e2a68890818f 0xb2a21fc4710461 0x7421f44ab84f2 0x10fa257c23b087f) (w 0xfec573443f8c3a 0x153440084ac87f7 0x172424684a90082 0x256431a855d0fee)))) (q (q (q (w 0x18143c088cb17d6 0x3444131831b09c2 0x18744cc84ae895b 0x130e30487811266) (w 0x320a262c5a911cd 0x11c44cb823108fe 0x24cc3fb84c50476 0x130c25186090f02)) (q (w 0x12b425744c38c3a 0x18243c089330546 0xdec4e944ad8c3a 0x864115800714ce) (w 0x2564251847f0952 0x2b7c4cb8bf30c66 0x10fc11d83111332 0x24cc46584ad0986))) (q (q (w 0xa8c2ae86090f02 0x94419c422b8c3a 0x10fe082809c86f7 0x1fdc30e822b0955) (w 0x129c10941df83be 0x343c1db80308427 0x11ec25440318c9a 0x3d61b680f48457)) (q (w 0x157432d8adf0455 0x18043c089331496 0x77e30e84af03be 0x104424980b7086d) (w 0x8ec15884a2816f 0x77c16587f70106 0x1be44cb422b8c3a 0x20c11d861f0622))))) (w 0x1fdc2858619053a 0x18740ef82cb08aa 0x947 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725355524),(3,13825851550),(4,8855482109255820558472),(5,1121528264114495640),(6,981874339568910491),(7,139104932937947),(9,1121528264114495624),(10,16980582587),(12,153941828894725),(14,2089179),(15,626472924366083480325541216359),(16,1148548761762652311),(17,75264303209102596143120536),(18,16980213949),(19,9335174029555912278103),(24,9408961006404667662439),(25,9408911461311745548457),(26,76775940216086230847529086),(27,8744815164409612288203),(28,17716936713),(29,17717067785),(30,1044943978355826841),(31,11275534473),(35,15089778950057228369924),(36,16711622793),(37,1582216134409097342975539515801604),(38,170428262187030),(39,13020446869),(40,139104328958109),(42,13691617436),(46,139100167708820),(47,14942214005766452543494),(48,1148550411903099046),(49,103366039732377),(50,8781713157805590405283),(51,9150665994297548857451),(52,127008492937366),(53,8560329705974935371934),(55,103366643761306),(57,25233924137),(58,16711630906),(63,1605785),(64,307032101584110996091390001156),(65,17114800369),(66,56830784621824229880076653019179122692),(67,84634990227971903099969544),(71,124824616366432827151122451),(72,106663500767381),(73,106663500800149),(74,106664641708181),(75,94908868180474159287459890),(76,98416895131799),(77,792373507637275007030577659936),(78,7158138430403755819156),(80,151734483853330),(81,106663500783765),(82,140203772371034),(83,13578415989046484197455),(84,1139539912838054041),(89,14315182367881767813124),(91,1540281106178498585),(97,3456766605433942619774236212266476973188055046),(98,8560329700476840362137),(99,229255355711523),(100,968380583385489559),(101,544997684500103247),(102,117658348617879),(103,2096685877392242706142127206148874490653230728318329864196),(106,196820165517359),(109,16980476091),(110,140754602811578),(111,1657386792662163501),(112,139654889177151),(113,2555858464789129534723152861593606),(114,195724143730795),(116,15121510078609214046209153087049875460),(119,53171411944246874335597354065779015684),(120,14351972229807048187922),(121,9371999915327724838936),(122,1044953875235864771),(123,120410080534685),(124,873801142919995547),(125,8523418180336242458772),(127,873801142920011931),(128,16711868485),(130,986394983572717723),(131,95668988608679),(132,1148547663124029642),(133,117660227125299),(135,4612231016108666257412),(136,4103772696736221081208318346884548394353737732),(137,1000352269940497351730329354269),(138,1769667),(140,66527366365243),(141,1121528264315855017),(142,9408974521053182935230),(143,9408924972110828609699),(144,120410080698517),(146,140754200354985),(148,210015244001311),(149,11438017255878999982167),(150,1270064574820999191),(152,14094708658021329158175),(154,8855491066420986871864),(155,108210298332287599078998057),(156,122608030015637),(157,1878057675569782834),(158,102265051635863),(165,1085496718383702182),(167,33618105948002493014935991523377705568886457417732),(170,84632703417240687384920084),(171,1657386792527700009),(172,77380144857965714686623917),(178,136349643374649),(179,1630372891680661578),(180,11476992165),(181,153937466564628),(183,188022595969049),(184,139104396107964),(185,1058450378587398298),(186,1067465274490839224),(187,71032730672951778725888163),(192,1315075283132653602),(193,9372081028507381710934),(197,231454580465705),(200,2194800032385321308686015562851482927395126465505192361988),(202,122609909481630),(206,10847144907794660253730),(207,628929761206375885092770603064),(210,66527366266918),(211,95668787273890),(212,312070061508303385308208140302173352011689680510697476),(214,195720317820963),(215,8892375605648435757214),(217,1058449279075770522),(218,59152836567704570843141095777907113990),(219,9150639029325103300719),(221,1333096278779002897),(223,138554572144731),(224,112162736734356),(226,11438125366461594927230),(227,37783101291019370764746788),(228,210015244476447),(229,11216124833512066236456),(235,1342130966160039973),(238,1139547609419366553),(239,128651250049133),(240,9298240005711365873700),(242,1058467972921122978),(243,8781713157804248031390),(246,71939794188730202729169068),(247,70729171052474814881349786),(248,118210050850969),(250,7646782895129759473395760938139652),(252,114859537981652103437107245),(255,1441211807900737568),(257,1441211808303480877),(259,918837139931873428),(260,76171108344370893684162716),(262,1851586),(263,131948912304215),(264,1396255526421463078),(265,140202699579566),(266,76773652418940791448854610),(267,981902376712224791),(271,122060287959219),(273,1342104577746755623),(276,1720571878760570927),(277,1053959968938369049),(280,1135035763588440154),(281,16712007833),(283,1153061708111864023),(284,8671010170415783395503),(285,1144052859521712237),(286,1044962120230658216),(287,132507192090782),(288,71938096822548198619160739),(291,1441214006924009504),(292,1333096279047479334),(293,13577366650333440614441),(296,11216124826914795126824),(298,93699647064350406463651878),(299,1153061707843297467),(300,140201558532283),(301,97318457409704),(302,17047175231),(303,196819762864175),(308,9372022453122037596330),(311,1589427),(312,13020651699),(313,8671014676765800210590),(314,15385080012813586153514),(315,9372081033454244003964),(316,16712081639),(317,1144052858179747964),(319,1121518367704539288),(324,235851351777302),(325,69827377897575),(333,1396185707432951830),(339,9298276032313522716796),(344,8523538457),(345,9371792768990681874602),(350,948299853193923863182257569851),(354,94902890714777103783714842),(357,1135043461243666541),(358,15772172437),(359,1144052860529082552),(362,76170517953963501185941590),(372,16980582641),(376,1044962122310475815),(377,119861129748566),(380,138553096585302),(381,139654889947262),(382,409875400349933593),(383,119860593516741),(384,76776087668414688322060414),(388,544968544220545055),(395,14462598669197799194630),(396,9372081028507381481530),(398,17181942001),(399,210015244214303),(401,1085496715363328169),(404,131406606549150),(405,596759038729728515202618851496),(407,508967238280994857),(415,1540282755446251587),(416,21743886405),(418,1878046129221296178),(419,8456454161),(423,76170222679947085563789425),(425,1085494518957662361),(426,495452590436737065),(427,1040455772294119619),(429,178125984538690),(431,70126220951346671708127383),(436,1468220762757849154),(437,1468229558850871362),(443,1148545463832142019),(445,6491123774564630644571886808530976),(446,4685882854727131406361),(448,11438116335068922708006),(449,122060220801174),(450,128108004565142),(451,1720503715146752106),(452,129758144454851),(453,66196658585723573995266200),(454,572019282264178729),(455,140754603065503),(456,1144034166481862739),(457,1153061708111863994),(458,1400653572731174944),(459,69825095983126),(460,17780270328602092265278209970992627716),(465,1040455773166313635),(468,139103993036956),(472,140203773485214),(475,1153061708514386127),(476,9372081028507381202968),(480,1486240109874995269),(489,3468379744110322647065),(490,1148531167496462510),(491,1071984270166909123),(492,9372081033455318393001),(495,139654890201272),(496,1657386792527847503),(498,66527702081572),(500,23891558477),(501,128657559060652),(504,11990793517261694042116),(505,1148557009912398040),(506,140203839692912),(509,14698537159),(510,12988021098945280852000),(511,129207784325282),(512,1657386792662163497),(516,1513271052884099148),(519,131955422773452),(522,138548666662945),(525,1801489334743490595),(526,4665494001476583029073111455039538),(528,136905304703000),(534,1085496718383702214),(536,1135026967227105375),(537,8633950029289935356063),(538,11437553330685313744921),(540,1144034160508854297),(542,76170960468621048779997287),(543,66195846802872544347209876),(546,1148557009912447166),(553,140754200223897),(574,127008827957397),(578,210015244656687),(580,38094646352575030115476774174121510233378448785412),(584,1720444884026613847),(586,1720444883556851791),(587,14094924830806597451855),(588,117572131562575955409108998),(589,210015244443679),(591,1053925884077907992),(593,1053911039597068320),(594,108310016311332),(610,9408924972110090559647),(611,1878059874593038386),(622,15772475579),(628,572015983461122086),(632,140204713124076),(633,1441185969377484837),(654,90069069184355891866329122),(662,13893099706),(665,9298240005718479798396),(666,72241988714110318246510746),(667,139104396058812),(672,71335294344902343807885467),(685,563016481458552877),(688,2515296122368746694291070814126084),(695,139104396091548),(697,1071985916682657955),(699,13355951675504417628234),(749,1080995317913796767),(750,1085496717510926499),(752,8781708649255677542556),(754,1144042955796766823),(759,97867877613721),(764,231453774987314),(772,3080313),(781,140754200223913),(791,170430141259801),(796,66527702081604),(812,68726389317673),(814,14499438098204019703812),(815,1148547113099509926),(817,1441182670104338464),(818,14794631044877875544068),(820,544994935116857380),(824,3547457),(828,3252489),(829,3318025),(830,3350793),(831,14315015698961427202052),(832,14499483139698522718212),(833,14610163604140780027908),(834,14794640053176776130566),(835,14942204997467551956996),(836,15052948535398028034066),(837,14351918195407746891782),(838,579387977797812130688010534940),(839,14610172612439680614406),(841,14499546213186741485586),(842,207266331369532),(843,233103042428978),(845,3219733),(846,3252501),(848,11585406543835483824178),(851,3449113),(852,23892639749),(854,3547417),(855,3186971),(856,3219739),(858,3514711),(861,3252517),(865,14647174186978827886626),(866,3350823),(868,3449129),(869,208915598811195),(870,3547433),(871,3186987),(877,1396185707433099302),(879,3449143),(882,3547447),(883,3416379),(884,3416411),(893,229254751731762),(895,486442641329258546),(896,3252549),(897,3318085),(902,3187019),(903,3219787),(912,136904768684185),(913,101167015632933),(915,3449175),(923,38387342839901100647579680),(924,3514721),(928,3449189),(929,1769625),(934,1896075923175522342),(935,3481959),(938,3383659),(939,3416427),(941,3481963),(943,7047502999208993161364),(947,153),(952,3481969),(953,8892375605649576845480),(955,227055728476210),(956,9187325323305381281940),(957,6937317024745032777343609151553577),(959,1441184869328953369),(962,11807055747626371055648),(963,17181941979),(967,231461694046306),(968,1441214007192543273),(970,846844682090599971605893554198),(971,136904701313177),(973,1148548761763045562),(975,3137905),(976,16711999672),(980,109416642148224890116423754),(982,828760199246659732),(983,8855121769051915272252),(984,17181909161),(985,96723253128684664244371515),(998,11275534393),(999,1116996073626607653),(1000,12617973923),(1004,972891882010468488),(1008,15772180658),(1010,14351958748145626693636),(1011,1925283),(1013,120411020411066),(1015,13209012797536503578694),(1017,210015244501051),(1019,131957099831405),(1021,195720318378052),(1027,13135216819544397938756),(1031,13135225823437870047300),(1039,10403119255),(1041,102266125508775),(1049,1071985918628880557),(1051,8670987650768714547362),(1053,1630365194897940554),(1055,569483248557709473859642834972),(1112,9408924974860211888323),(1113,4464553468634811793458),(1114,210015244476475),(1115,14462598659850004201478),(1117,255039224581416696507137130500),(1118,15503966423),(1119,210015244632123),(1122,132507057873052),(1123,3375225),(1124,132506990518474),(1125,3383607),(1127,896339318498755681022972084266),(1130,14351864145614343290884),(1131,1612350796187099174),(1133,8892402629444485013660),(1134,15772475570),(1135,11437445230550160130089),(1137,3481957),(1139,1148548761293119647),(1140,970579147049783329211019296774),(1141,33249408106538926386593830),(1142,140204713124075),(1143,3088741),(1144,66527030820914),(1146,188186834760201105790816354310),(1147,9150386793663459164308),(1148,1342104578082299938),(1150,1630371791967707210),(1151,1085496718316355754),(1152,1630365194897940522),(1154,112161730027669),(1155,136904097587350),(1157,195720318345252),(1158,3383655),(1161,14430027926),(1162,1540287703517159503),(1164,197370860912702),(1165,1540292101295194191),(1166,108211478892380371997573199),(1167,15503909014),(1169,27649843256),(1170,175925887434769),(1171,10330361346455935025160),(1172,3088681),(1173,195719982514212),(1175,4464621033075992297528),(1177,3383679),(1178,572023679438274616),(1179,4686017992406457630776),(1180,136904768684201),(1181,118761685434439),(1182,25703686200),(1185,125736255201705019729969202),(1186,210015244476478),(1187,210021687222334),(1188,136904768676024),(1189,3416445),(1190,3481897),(1193,572023678968512568),(1195,104466222637210),(1196,210015244378174),(1197,139652943569070),(1199,21542936632),(1201,3088705),(1202,28253823017),(1203,13208440772759499882534),(1204,16980074605),(1205,16711868585),(1206,3514649),(1208,3383639),(1209,3416421),(1211,18858582072),(1212,1720568580225490976),(1213,1769493),(1214,4685954936513512472608),(1215,8634112172069384872022),(1216,1486237360290619461),(1218,210015244443710),(1219,1612358493171146790),(1221,196819494158374),(1222,196819964190790),(1223,1458275),(1227,25636626526),(1228,25636626519),(1229,210564866211899),(1230,17181909145),(1231,25636626542),(1232,210015244443707),(1233,3473529),(1236,2576175533388375817046445634142212),(1238,2924665),(1240,136905104220349),(1241,1153061708111732943),(1245,7342861222606044955649991049494602),(1248,68727597793340),(1250,129207516225731),(1252,66527030706212),(1253,1261038683667218452),(1254,1042417452724886891449029165078),(1255,13135225826743652696132),(1259,1720492717882990702),(1260,175925618933791),(1262,195720318345284),(1263,13624697010),(1264,208915598762044),(1267,175930249535513),(1268,16980476108),(1271,1212485),(1272,1148544913472184495),(1273,153933305790472),(1276,1423205656064114732),(1279,1121527164602957990),(1280,1053968769662468258),(1281,1612349146651181097),(1282,210563725279268),(1284,1441185969646010393),(1285,11806488197316097802265),(1286,66527702040612),(1287,69826169856041),(1288,140754200363177),(1289,1720444884228071518),(1290,1121499673255026852),(1292,1657386792662171689),(1293,128657491206250),(1294,11946778787),(1296,3088727),(1297,10920981429183024775176),(1298,15705358435),(1299,229256563884091),(1300,423386199232045081),(1301,196819964190755),(1303,572025879401316411),(1304,3449191),(1305,968380583385440407),(1306,20871897182),(1307,140204713058539),(1308,15385584476995955048555),(1309,196819494387719),(1310,1720444884228038750),(1311,14430011545),(1315,136351858360469),(1317,210015244574767),(1320,9372081033455855272152),(1323,14899929295),(1325,93700237486280253547135032),(1329,1851579),(1330,8633923006041897058458),(1331,1396182409099395094),(1332,1441214007326613529),(1333,3023169),(1334,119860459299015),(1335,17181941995),(1336,2039977),(1337,31133455808773400576704534),(1341,846779546229661850),(1342,1603459595475976228),(1344,1657393389933281360),(1345,8523817070),(1346,118488824206697214043758598),(1348,1657386792527724585),(1349,1148557009912447198),(1352,119861331034202),(1353,128656686538949),(1355,16711868564),(1356,1153061708514156719),(1357,792357796656316154763916329001),(1359,8634112158326697738395),(1361,170428262187046),(1362,170431215001641),(1363,1053944575775555645),(1364,1148554810352271576),(1365,12617996332616565530703),(1366,12988048106798344429600),(1367,4685981961960506916923),(1369,136903627628703),(1370,1144046255204180077),(1373,1414200106009714714),(1374,16711491737),(1375,4612194985665668546608),(1377,136905372401817),(1378,1058450378654703779),(1379,1720444883825385566),(1381,563016481123041336),(1382,4686036004055584063548),(1387,1396146674166276143),(1388,14899929286),(1389,1071985919434211494),(1390,210563859537958),(1391,25636626463),(1392,1396176911138701359),(1394,139648178307105),(1396,1004406083547447455),(1398,86871620378773),(1399,210562785607712),(1400,68310876637340193592213667),(1401,8191327264454657376405),(1403,66524614721561),(1405,1017922930213347477),(1406,1085498367583994054),(1407,14131205879983705538667),(1410,4686036004053235204121),(1412,92369178271801),(1415,1441220604195176496),(1416,136354072600696),(1418,1396149973305196582),(1419,139652608213087),(1420,126458199302230),(1421,13691756731),(1424,23623090193),(1425,4686017980310755983416),(1426,17181909223),(1428,1396185707433099286),(1432,1441214007192395801),(1433,2679109),(1434,11806461204855593074729),(1439,140754200363223),(1441,14647124667723489001476),(1442,136903626842135),(1443,1720444884228071483),(1444,963211045192990292199648395270),(1445,2039956),(1446,128657827389637),(1447,15906480276),(1448,195726291075108),(1449,202317723713613),(1451,756688306120753175),(1452,140754200355031),(1455,136355146301539),(1457,1085498367583994071),(1458,195721459228708),(1459,1761433),(1460,118478235595455469220659206),(1461,11806479191216354689049),(1462,208915598368813),(1463,6369374840931900075437192479227932),(1465,1603350193733214249),(1467,193520355352608),(1468,14698496159),(1469,15772115107),(1471,193520355377181),(1474,1765458338164301890),(1475,963872583362273338),(1477,66527634800690),(1479,1761476),(1481,9777116656828877504516),(1482,6288116494234483329109414275072041),(1484,1441185968840581145),(1485,1724948480298278938),(1488,4686035996356653686809),(1490,1720444884228071486),(1491,188022327492615),(1492,202317723713553),(1495,1657393389933035568),(1496,1116996073627648164),(1498,14698537114),(1499,1761485),(1502,136904097587398),(1503,188180185631299740482142339076),(1508,855786745484386458),(1513,23891640325),(1516,136903627571369),(1517,1153061708111863998),(1518,10920981429183024775204),(1519,1751954682080706564),(1520,1747420847360221218),(1522,69827109306424),(1523,1396185707231723558),(1525,14094708658021329158191),(1526,208915598770235),(1527,111232612894837719274242095),(1529,1697925783156621341),(1533,1715904446598553625),(1534,11437553313642279329817),(1535,1630372891680661546),(1538,7010609527555859218597),(1539,9408897926320587399322),(1540,139654017310878),(1547,139100771614868),(1550,4612172441276031369264),(1552,114857324944418279247003774),(1554,188022595969046),(1555,1148557009375445182),(1556,1720444882751512638),(1557,1540300897656692758),(1558,1720444883825385534),(1559,14094348402491497693278),(1560,544987785875390520),(1561,140754602934335),(1562,188022595969094),(1563,25502392365),(1565,10330568525233403404308),(1569,15238064573655093862462),(1571,1058467972921122988),(1573,16711868612),(1577,138554573168797),(1581,139100973129898),(1582,70126184012817579743232136),(1583,8523364145386782736542),(1585,29621892683356498305630233),(1586,1950120765085261849),(1587,14497063097),(1588,1720507014756221055),(1591,4612194985665668538409),(1594,25636626523),(1596,8707921672961711890605),(1597,8781690634858913095846),(1598,1000352269940497351730329354272),(1599,17114833137),(1600,140203236450478),(1601,122060489056415),(1609,76775645036653101095714910),(1611,1035945570563047519),(1612,1144052858179518559),(1613,9372081032906099441784),(1620,572019282264277054),(1621,138554573144173),(1623,229256563843149),(1624,1711499815500619836),(1626,15503679651),(1630,1080992568865448047),(1632,76775423657685628815917169),(1633,16711999641),(1637,9298212981914779746415),(1638,70729023208277106410512445),(1641,1144050659156230239),(1642,139654620708927),(1645,1135009369202589759),(1648,14130777950603501305881),(1656,1892515),(1660,13577366650333441122352),(1662,770074875949179309815732068393),(1663,113811936993429),(1665,76775645018614513330536508),(1673,138554169589859),(1674,2039961),(1675,855786745148760218),(1677,138550948364351),(1692,1878102211629654123),(1694,71032472495102539003814066),(1697,1612358492499599401),(1698,1058466322647072955),(1702,175926021652497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474264 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120c118847f04fd 0x3440a9822b0946 0xb2c3fb80830476 0x1c82115c61d03be) (w 0x127c22d87f70a16 0x18740ef82cb0456 0x25cc08084d68457 0x8ee1ea86448203)) (q (w 0x318a13fc79f0921 0x12ec1aa43d58822 0x23a21aac89710c6 0x4043d1449f8b12) (w 0x2ffc44f44a398d2 0xc9410944a9914a 0x412255c6410c86 0xebc2b2846b0712))) (q (q (w 0x1a3a1c4cd450bba 0x792247c48f0926 0xe242ee8303128e 0x1794282889883cb) (w 0x15f444f4493914e 0x2212256c897114a 0x130e00e84af88e2 0x32f42be84c99132)) (q (w 0x286a26ac505095a 0x32f426a88a1003a 0x12b226ac505095a 0x141465e88a707ea) (w 0x15f450d43f589aa 0x179444c44af895e 0x138e238885889ab 0x18a2272c0b91855)))) (q (q (q (w 0xfd432486251362 0x5429644e78926 0x2a2c2738195088a 0x15ec1fa8649071e) (w 0x141465e43f58926 0x15fc44343f587ea 0xfd411944459112 0x29a44b5885c8927)) (q (w 0x1eac158867110f6 0x124c07983870622 0xe1e2bf800f0c5a 0x184c158844f10f5) (w 0xe1c31683f50ca6 0x3ce31680f30afe 0xe1e26684cf009d 0x21f2079c49301e5))) (q (q (w 0x108422584e78562 0x18b41fa8a5101e6 0x2ff402544ef8c3a 0x19c423782630f66) (w 0x1e943d580750dbe 0x252414e8997002a 0x108441887d3100a 0x120c44d85950b2e)) (q (w 0x2294007844507ea 0x108427380f309de 0x2cfc0ca404b81e6 0x2a2c1c7801501ba) (w 0x15ec1fa81bf0c92 0x12c453801d1112 0x135400e84ae81e7 0x6520dfc0f30096))))) (q (q (q (q (w 0xe3c00a80dd089e 0x1924309857b1516 0x13540df83f5095a 0x2c06ec04b01e6) (w 0xfd44a441bf856e 0xd8c1c541bf837e 0x133402780fa8717 0x30ea07dc5fb099e)) (q (w 0x2d240a482670142 0x1a0c33f869d0d16 0x2d42050c0b90542 0x2841ce833b0402) (w 0x25cc35686e50ce2 0x1cb4239846f0806 0x5bc1e9824f0e4a 0x124428841510c6))) (q (q (w 0x20343ed8cc314e2 0x1e8414e84551072 0x22341fa80dd1956 0x16042c181bf0862) (w 0x8521c7c0f3113e 0x12c58b8cc3002a 0xfca222c1bf01ba 0xe3c22284af88aa)) (q (w 0xfcc446438f87ea 0xe3c1c8841108aa 0xe3e0df804b07ea 0xe3c00e800f1159) (w 0x194c592438f8096 0xe3c30e80dd07e7 0x2841768b30888b 0x1e7435386df0ce2)))) (q (q (q (w 0x273437a44e78f32 0x19fc345830f13b2 0x85c273862105da 0xd1c3e387f9108e) (w 0x93c238847b08f2 0x15ec50d85830b02 0x12c1fa87cd1956 0x18740df80dd01e6)) (q (w 0x124c222801d071e 0x219400e84e281e7 0xe3c02580f3088b 0xad43d080dc81e7) (w 0xb8459840dd81e6 0x220c00e82f281e7 0xe3e06e81bf0096 0x220c1c784af1101))) (q (q (w 0x6fc02583f501ba 0x5468a82148097 0x4a06ec883162e 0x374009c9490092) (w 0x12400983908093 0x3302009c505001e 0x4c53888a7002a 0x23e415d87ea8027)) (q (w 0x1b4c38983a70006 0xe7c3438047080a 0x24041258cf90b9e 0x25cc3aa876d11fa) (w 0x107c1ac87fb0e7a 0x11e408d886508aa 0x12c238888f08f6 0x22b42a4883d0fbe)))))) (q (q (q (q (q (w 0x4e45088a70026 0x6ca024c27f0ba9 0x9ac1ff81eb0bc2 0x319c027828681bb) (w 0x3208dc26b09a6 0x28c211413f827e 0x25c406a80848147 0x22b2042c90d1196)) (q (w 0xe4421c8215002a 0x6ce4298883162e 0x5400f82e11a05 0x7e22a889905d2) (w 0x1bc40bf8589029d 0x2140e3832f0ed6 0xa7c0cb824f0aa6 0xfec1cd40858172))) (q (q (w 0x53e285845518ba 0xfac0ed8103000d 0x6fe69e82d905b6 0x1b8c4b6897b02d5) (w 0x2c6c0df83030532 0x229c0a7840d0816 0x7c4568301010a 0x214c05c81b308aa)) (q (w 0x20f43ef8811007e 0x219414f8899032e 0xb3a00fc7671106 0x21622782b703ba) (w 0xe2a0a7cc670045 0x1d2c54b84eb04fa 0x53c115810105f6 0x113c00a88ad059e)))) (q (q (q (w 0x21940cb801f010a 0x229a0a7c8990976 0x1bd40d9c2e914d2 0x67c12e86df115a) (w 0x214429814f038a 0x2264432829f003e 0x2b0c51188a6803f 0x19f406882b70072)) (q (w 0xda40a2870b0132 0x10ac227821f0886 0xd8c14f826f067a 0x9c06a81108073) (w 0x116c15b82cf1586 0x6cc1804027853e 0xe4441802710a6 0x9242758a0307da))) (q (q (w 0x1dc44a6874f0dea 0x65c14f86e10dbe 0x7c13581c504ba 0x1f7c40888990976) (w 0x9ba00fc865107a 0x141446e8027847a 0xe413c80128073 0x9e40054013803e)) (q (w 0xe613885fc803f 0x216426862f10f9 0x350c2cd83131231 0x3dc1da809c81a3) (w 0x101406540f78246 0x44632a87868197 0x2d4c06f83f10681 0x20f43ef84d51376))))) (q (q (q (q (w 0x228425e88a70a8e 0x2ccc1ad414f8ee2 0x30d41e4833f06d6 0x13845c78883162e) (w 0x1e043ab8971029e 0x180406587830f12 0x228445588a7111e 0x29bc4d689cf06b2)) (q (w 0x32e08886551156 0x4460658ab51159 0x277413588dd1131 0x2fb443a8973101e) (w 0x22ac30087831296 0x12c419f414f915a 0x1c0401d835b1512 0x30dc06c86830cf2))) (q (q (w 0xabc0a98883013e 0x1fc4298b8f084e 0x11ec1ac883d0fbe 0x1e0c4a588ad08f2) (w 0x1e044b887890ee2 0x53c300878b12da 0x229c06581111156 0x4461a183448197)) (q (w 0x20f20a7c01d0ff1 0x29c4009419f8516 0x5e41708a148027 0x1cf43c984d90c42) (w 0x154c31588388367 0x6fe2a285011062 0x1dc42808a891061 0x6fc03e86070f12)))) (q (q (q (w 0x7161ae8424837f 0xb8430189631249 0x6fa0edc287038f 0x141441a41bf838e) (w 0x96a0dfc29f037e 0x14f42f48159045e 0x6e40c6814a82b3 0x71e3018789129a)) (q (w 0xab40df807b00ee 0x6e20eec2e9106a 0x253410acba905e2 0xab430187890ee2) (w 0x6fc265807b00ee 0xce2117c1dd1062 0x175c3ba8671060a 0x1e403e862b0a8a))) (q (q (w 0x8f600a881d00f6 0x1bdc36487710429 0x132c03d80770dea 0xb8411e4215837e) (w 0x7744188215124a 0x77614f822f106a 0x85630189290375 0x252c3658a631039)) (q (w 0x20c42a985d70eda 0x132c03d807d04f2 0x71a117c1dd1072 0x20d41568077037e) (w 0x20c20dfc07b045e 0x1e243b881bf175e 0x20e403d807d00e6 0x6fe117883503ba))))))) (q (q (q (q (q (q (w 0x20520e3c2ad03b5 0x1e2c4b680d90156 0x27c03b80790c02 0x20d20e3c2ad038e) (w 0x174a0edc1c71986 0x1ec03e81dd8a8e 0x1dbc3538926845f 0x205404f807700f2)) (q (w 0x12c11741db83b6 0x10402b868d0b92 0x10c02d804500b2 0x8bc13c8830845f) (w 0x20d40df81db045f 0x1dc411741db838e 0xa7417089250dee 0x20d40ed8285050e))) (q (q (w 0x20520e3c1bf038e 0x76e14e87970556 0xba4418804b03b9 0x25cc3b78b651072) (w 0x1f40dd86c70d92 0x10402b868d00f6 0x10c02d804500b2 0x6fc0e3817903b6)) (q (w 0x5e415682148377 0x6ee0dd8835038e 0xc1419c89650de9 0x207414f807b00f2) (w 0xce20e3c1bb04d6 0x1e41828ba914d6 0x9e4418804b00f6 0x9ac40e81c7106a)))) (q (q (q (w 0x6ee14f81bb037e 0x1dc0dcc1970371 0x1140dd883f00f6 0x164021805b0082) (w 0x6fe37a86c900ae 0x19143218ae90651 0xc4441e80310c9a 0xb9c181881d04d6)) (q (w 0x6fc4928d4d05c2 0x10402281bb107e 0x15c02c804300b6 0xaac68a8814837f) (w 0x11c41a341bf837e 0x20fc0cf862d038f 0x16c02080450376 0x20c402b80590086))) (q (q (w 0x1f4024419f837e 0x1dba0dfc58500f6 0x16140c5cba90316 0x67c41c82e91062) (w 0x10402281bb107e 0x15c02c804300b6 0xba40c5883083b7 0x10402281bb107e)) (q (w 0x15c02c804300b6 0x12a0c5c19f1072 0x20f40c582e911da 0x62e0cf883903b6) (w 0x20d44a6878900e5 0x1dc15681b90316 0x1140dd883f00f6 0x164021805b0082))))) (q (q (q (q (w 0x1ce0c5883500ae 0xd1a03bc97701ad 0x353206bc481090e 0x2c820c5c2a312be) (w 0x17542bd864708fe 0x1e2c41e87710e72 0x180c18183110f12 0xa8c03d807d0316)) (q (w 0xc440c5419f9062 0x11fc61388388317 0xce41818b2108e2 0x1e2c3c687390ce2) (w 0x67c151807b00f2 0x18240c58347107a 0x1cc15a881880f7 0x28420c5c07b106a))) (q (q (w 0x20f40e388390c92 0x206403d88350a0e 0x2bbc4c2419f80e6 0x1e603c807d01ae) (w 0xc2c03c8bd91041 0x20d40c58015103a 0x67c039881900f6 0x1ec41a850707b2)) (q (w 0x67c31680731032 0x1cc4b5881880f3 0x20fa03ec07b106a 0x1040228079037e) (w 0x15c02c804300b6 0xba4418807d1042 0x1ec2020c07b106a 0x2064020883d0c92)))) (q (q (q (w 0x10603d883500e6 0x208402082b1068d 0x1d9c40a404180fa 0x20e2020c0410087) (w 0x2082020c04108e2 0xd1c021807d0562 0x2e4c01d40418082 0x222a00bc041002e)) (q (w 0x2e9a021c88905d2 0x29ca022c6071442 0xb4015802f0976 0x10ea02bc7f90822) (w 0x2044243802b005e 0xe2403a4059803a 0x2044016802b0536 0x20144c28303003a))) (q (q (w 0x1e944b38801147a 0x1cb4393874f0dca 0xbc24380590e52 0x16600e8811005a) (w 0x2024016802f0349 0x15e02b805900b7 0x1662f081eb0411 0x19243fc84711019)) (q (w 0x22fc3f84073803a 0x20343a780150f4e 0xb41458585130e 0x200203cc0731022) (w 0x120c3fc8a390712 0x18c403a830308fe 0x1d3c3d388bf0c66 0xb401784ed0e96)))))) (q (q (q (q (q (w 0x1ee174880d0976 0x1f60f28c750ff1 0x1e9c03e829b0fe1 0xac3a9874f0dca) (w 0x20044c58811005a 0x1e4402807b0b1e 0x1cc408802d005e 0x54c03b407380b6)) (q (w 0x204203bc0290056 0x288c18888050062 0xa5c14c826300ea 0xb4014802b054a) (w 0x114c3f486e50d9a 0x1cc02b87f500b6 0x186c51d87530fda 0x15c3fa805b00e6))) (q (q (w 0x11c43fc40318976 0x20342e48653003a 0x15c13c880480af 0x1ff202bc0310ffa) (w 0x1ff400580311986 0x2d6402b82e90062 0x204202bc0310ffa 0xac4f9405b829e)) (q (w 0x121c02d40298052 0xac017843b184a 0xa466187e8805f 0xa635180310ffa) (w 0x25c402b802f0fe9 0x114406240298052 0x1fa2017c50906ea 0x114404403180ee)))) (q (q (q (w 0x1822022c4110052 0xc4453386e50f1a 0xa4404802d0056 0x1145b387f48057) (w 0xac408801d0ff2 0xc401488090546 0xa601488090546 0x9bc22b80ab0389)) (q (w 0xb1c086812c8057 0x7dc28e402d857e 0x1b4c37d8abb058e 0x30c02f808d0112) (w 0x2ca45f5813107de 0x98c45f87f30636 0xc602080290dce 0x1dcc22184cf1465))) (q (q (w 0x116228835306ea 0x15e26684cf0191 0x16e28484cb04e5 0x21c2039cc2f1131) (w 0xbf443e407784c6 0xac41dc40798842 0x10445d407b8306 0x226020867e80fb)) (q (w 0x1a0a062c0410d01 0x10402340d78082 0x4360208686808f 0x17a0a7c0410cc9) (w 0x1a1202fc0290082 0x1a2a0c5c0290082 0x1a3a0cfc0410052 0x22da0d2c0290082))))) (q (q (q (q (w 0x23520dcc0290082 0xa432e41bb8052 0x160148004837f 0x716014804116d1) (w 0x30e01480410185 0x6d602080290369 0x64602080290321 0x71e014804111e9)) (q (w 0x2d0a0edc0291509 0x10404041dd8052 0x10401481f48103 0x43e020810e83cb) (w 0x3a20f5c02917bd 0xc5a074c0290082 0x26a20fac0410052 0x15820fbc0410052))) (q (q (w 0xa43f242098082 0x3be01480ee842b 0x33e0148041019d 0x38a117c041177d) (w 0x6a2071c0410052 0x2ca0d4c0290082 0xa424440b38082 0xa424c423d8082)) (q (w 0xa41cc424b8082 0x1041f8425b8082 0xa4020849e84e7 0x10401480a084fb) (w 0xa4020848e8143 0x1e942fa874c8053 0x9fe0cf80888083 0x4da14cc1bb0111)))) (q (q (q (w 0x21e209bc90d1196 0x3c4044412b8256 0x35a078c151029a 0xa6e23181dd08e6) (w 0x334c240801d1115 0x41403742a590fe 0xafe2ee8b1b03c6 0x13a167c10508d5)) (q (w 0x3dc02a42f1867a 0xb6c5e483af02e6 0x19c44e40f78206 0xb7c50e843280cf) (w 0x9c464181470206 0x51407b8b7882e7 0x11a40b98271028e 0xed45bc40f78206))) (q (q (w 0x277c236417381ee 0x5cc13581ef028e 0x1b408180f70022 0x19e02580668023) (w 0x6ea07bc4570851 0x51404c40bd817a 0x51e38781b88133 0x11fc24184671115)) (q (w 0x7be2b688c882e7 0x12217dc4cd06ad 0x13dc171857b01de 0x6340c98791049e) (w 0x9543db88471082 0x83c43e4049886a 0x64e027842281df 0x2ca2107c4a714ad)))))))) (q (q (q (q (q (q (q (w 0x96a17ec7f3168a 0xd7a0e7c1d1039e 0x22f448f85010b56 0x1b40ca425b96c6) (w 0x4dc378430180e2 0x18ca09bc2a114d2 0xc440cb841d0082 0x106442858510b2)) (q (w 0x692189cadd0c65 0x116405443178cf2 0x29a4199884705c2 0x4c1c68887049e) (w 0x1d2054ca7110b2 0xbf45de834b15f6 0x21dc23f8c4b152e 0x1b7c49989990c6a))) (q (q (w 0x132c05486f50de2 0x104188838d110e 0x29c40098859053e 0x2a668a88468083) (w 0x223414583f31109 0x10600985c90082 0x13c1588a9710ed 0x9ac00987e10fce)) (q (w 0x29c4507885885fb 0x221c17e80a88653 0x222413c88850652 0x9fa17ec0130082) (w 0x122c246847908f6 0x2e8432c80d10653 0x1d453888590f8e 0x222413c888505fa)))) (q (q (q (w 0x17fc0208043111a 0x3072020c0a90026 0x184a021c553049e 0x10432685ff1522) (w 0x27c0b540a98a16 0x404423828710ee 0x34e45b282b702f2 0xb8413587410d4e)) (q (w 0x2afc03a876f0eda 0x12f41278c6f1432 0x29c442c88870096 0xbf605488890aa6) (w 0x24c1a1c1e30ef1 0xc0c16d82d9158a 0x9ac33887e11732 0x2afc03a877505c2))) (q (q (w 0xd161278c6f1432 0xb643f0804f0685 0xb84181826b0ae6 0x1b2c3108b9900ea) (w 0x1db43ba894b0ce2 0x2b1216cc24f0aa6 0x2b402780dd027e 0x5e414082870236)) (q (w 0xbbc06b870114fa 0x9ac3f082e105da 0x46e5fd862081bb 0x19c45cc822d0141) (w 0x1d143a388cb12da 0x8c06e88770e7a 0xb9c17682ef00ea 0x1014548811b05c2))))) (q (q (q (q (w 0x15ec16c8a89080e 0x17fc3e38847068a 0x222412782fd0aa6 0x345453888590152) (w 0x166269805881bb 0x10406e84f11119 0x46c2b480248237 0x192431480dd111a)) (q (w 0x46e02080dd111a 0xb843bf899d108d 0x17443ba86710c52 0x46c443804b0a8e) (w 0x3744468649049e 0x216402080a91112 0x7fc565404194e2 0x9cc1a040a985da))) (q (q (w 0x3762be857716a6 0x137a08dc10d0db1 0x4fe0bc860311de 0x7fe00e84710081) (w 0x121c30e85050305 0x60e0ff850b0026 0x1204009801d0081 0x8b643d81ff890e)) (q (w 0x60e0c184550c25 0xafa0ffc1ff10ad 0x311c11f80531066 0x30b2139c01108fe) (w 0x8b423f858f15fe 0x60c30e865304e6 0x8b600e80130622 0x4c1168279192d)))) (q (q (q (w 0x60c30e801d0ca6 0xc2c23f8096845b 0x325c55286dd0dce 0x187432981ff04f2) (w 0x98c00e80130306 0x25e538822d00ea 0x25c020848105e6 0x92406a80a0812f)) (q (w 0x25343a786ad0dca 0xf1c394872d080a 0x10540b783d308e6 0x65c3ed80a190a2) (w 0x10442188863053e 0x10415b80d59102 0x141444b88a5003a 0xe020c1c5110a16))) (q (q (w 0x190c2558303072a 0x4dc1098c3283ff 0x10540ff857b0b76 0x183c0c1899d10a2) (w 0x93c2828897032e 0x218c14f850b114a 0x3cc01141378a22 0xd543a988730ce2)) (q (w 0x218c44b84bb1406 0x24ec27540f390a2 0x1bd43d68a3115da 0xb8417a833b00b2) (w 0x166011826b11ce 0x1d41c083050729 0x1054079857b00b2 0x141444b81970976)))))) (q (q (q (q (q (w 0xa7c28588a5049e 0x113c09b851110c6 0x3ce2688a6280b3 0x65c03a8cfd0701) (w 0x1640f88183853e 0x142c4528505112e 0x16609b851110c6 0x19d41868405033d)) (q (w 0x1dec54d81f18baa 0x1ad436686710ede 0x1d443a98a31024e 0x16ec2dc8a03000e) (w 0x141444b84bb0af6 0x218c28588a5049e 0x220420884310a22 0x49e00e804100b2))) (q (q (w 0x1dec54d89d903e1 0x1ad436686710ede 0x280c3a887531462 0x7c614f824f0976) (w 0x19c43bd89d9062d 0x1d443a986b50d9a 0x2ac3d641ff853e 0x4dc54d83030ae6)) (q (w 0x218c093818304d6 0x225c28588a50a22 0x3ac04741278a0a 0x67c04f80bb04ce) (w 0x19d433b8285037e 0x2f743bd817902f6 0x1bd437886c90e4e 0x7fc2758365024e)))) (q (q (q (w 0x9ac0f885870b12 0x65c25d87db0306 0x22941278505112e 0x1444431829f0a16) (w 0x22042088431026e 0x28400e804100b2 0x16421888810822 0x7402087db053e)) (q (w 0x225c0cb850b114a 0x16628888630a0a 0x225c288843d1149 0x142c02c8cab0a0a) (w 0xb8460281c080b3 0x2cc41b0809f0606 0x19c41ce8c3b14d2 0xf4c39684030d5a))) (q (q (w 0x9c14e834f02de 0x11543d08863007e 0x10c4440841114e2 0x10442884150016) (w 0x19344528059003a 0x8d4083400b964a 0x2e661800a804f 0x14ca047c0590465)) (q (w 0x28600580591552 0x1d6c05dc0df01b9 0x1bec34b86ff0eda 0x6fc5c240dd8976) (w 0x1db44c68a2b014e 0xad405040df8e96 0x28622a80590c32 0x262c1708c650ea5))))) (q (q (q (q (w 0x240c183630046 0x218c01f80d5032e 0x2294050801d0082 0x1640478851112e) (w 0x115402c89390016 0x33c402740098106 0x3454004827a8017 0x112c00482768047)) (q (w 0x8ea004c0231a2a 0x193454c83b70426 0x72424a819e8047 0x52418a8736807f) (w 0x80c27983e480b3 0x2862dd8212811f 0x18840cf82ed0111 0x55a06ac5cb07c6))) (q (q (w 0x2b2c44540eb8ab2 0xa4a083c5530082 0x1a093c19b061a 0x109c41b834b0472) (w 0x4de1da84cb138a 0x4da0abc3870bf9 0x9bc1ff41218242 0x13d427b836f0342)) (q (w 0x4de2d984cb0a12 0x5ee44c801d1109 0x246c1f08aab125d 0x1e044b887890ee2) (w 0x65e0a988468307 0xa4c07581ad0339 0x1da418780c50d8a 0x2fbc2cf80e30ec6)))) (q (q (q (w 0x1f3c11740eb8aa6 0x99426c83e90393 0x25cc2a980eb0bea 0x232c3c487710f06) (w 0xbb417782e10f02 0x3ae15186090d2a 0x2604292815f03a9 0xf2404486cf0e1a)) (q (w 0x2d943fd84bd0b06 0x99414941f18aa6 0x1b0c0d241ff835a 0xa8c14981310352) (w 0x17d41f481f68263 0xc444cb81ff0262 0x9ac0f880eb090a 0x154c34a82ef05da))) (q (q (w 0x1f1c08788690546 0x1dc43c1875712e6 0x1e0446589330f12 0x3ae020888b0c12) (w 0x45c17082ed0391 0x17d431084d907d2 0x25cc2a987c704c2 0x222c30487831296)) (q (w 0xf8c07541318082 0x1dc42a98a191512 0x10444586090f12 0x174406a85d6834b) (w 0x674149832d061e 0x1b040e4890b034a 0x4c45f78973018a 0x1e243b887811196))))))) (q (q (q (q (q (q (w 0xbb417082a3022e 0x252c2a9826b0c42 0x43c43486090f06 0x3563e380411116) (w 0x9ac06a898f07d1 0x18243c1897310d2 0x1f1c020888b021e 0x67632b8bda8263)) (q (w 0x4c40ad826b07fd 0x3ac2c088870996 0x222c3e3810f10d2 0x221a075c8850082) (w 0xcb444789e1033a 0x9940ff8be70606 0x25cc151861d035a 0x1e0446587831296))) (q (q (w 0x43e020888b0c12 0x43c54083c701a9 0x1e243b880eb0ba2 0x222c2a988850c12) (w 0x6e206ac5c90082 0x268c44540eb861e 0xf142eb410f8082 0x41c177832d018a)) (q (w 0x5f4149830f04fa 0x27744858a2b1196 0x1d3c0cc82650f02 0x4c430188e30ee2) (w 0x1f1c2a9810f01aa 0x356020888b0546 0x41e25d84970479 0x43e02082a31115)))) (q (q (q (w 0x4c602086031115 0x1e520bec55d0189 0x69643b8847042e 0x1f2098c10f0261) (w 0x1f65948bfd0162 0x64a058c22b17d9 0x2d406941a9822a 0x1dc420041498292)) (q (w 0x7261b9865e835b 0x222c44381df0ff5 0x254c43b41df8082 0x7c608780411116) (w 0xe1c0dc80a71109 0x34c04685fd0d26 0x211c0a9814902d6 0x9ac60b809f0156))) (q (q (w 0x25b43c4874f0ee2 0x31fc44486030f16 0xd6a053c0411116 0x2340dd86fd0792) (w 0x21a4182804d03fe 0x135c0bc8111014e 0x25cc3e38bef0cd2 0x1e0446587890ee2)) (q (w 0x222430187830df6 0x104445888f18fe 0x6e42028b7e814f 0x30421781bf0166) (w 0x34e0468413042a 0x2720a4c0050d11 0x9bc02782870d42 0x34c0a88246837f))))) (q (q (q (q (w 0xcf40dd81490166 0x1b9c0bc815d037e 0x19c43c587390f06 0x2bc55183050f1a) (w 0x1e04465804d011a 0x58c0dd40d38c06 0x54407880b3058e 0x4443c285550aae)) (q (w 0x13404680d309b6 0x1b9c4b983051546 0x1e3433887811196 0x151430187830df6) (w 0x23406d8868811b 0x15142a388870fce 0x31fc44487c7014e 0x236020888b111e))) (q (q (w 0x36435e867b0075 0x6ac423818102a6 0x305c5d8809f0156 0x25a4334817909e6) (w 0x1e34338878b12da 0xbdc020888b0c06 0x2ac4e58846814f 0x25a433440d3813e)) (q (w 0xa340698c1702f2 0x9941318869014e 0x1e2c4b6808d04c2 0xa8c020888b0c06) (w 0x1fa046c0411116 0x31ec32f82170696 0x232c58a8295031a 0x9bc4348781060a)))) (q (q (q (w 0x17f426e82a30c12 0x12f40528885110e 0x23425c85f50976 0x1fe020888b111e) (w 0x8bc05581ab0571 0x18841ac8201084e 0x252c69c87fb16ca 0x11e43c1847b12e6)) (q (w 0x223402087c70262 0x8c4443826d02b6 0x47a046c07f0fce 0xe1c4f740a5899e) (w 0x9ac26e85fd03be 0x46a053c07f111a 0x7e456b825108f2 0xc14131847b161e))) (q (q (w 0x232c33880a710d2 0x1e344b9894b0dce 0x35430087830f02 0x43c020888b0f8e) (w 0x34e0d5807f111a 0x26c0a98767108d 0x11e42af80c50daa 0x1b2c23d8bed05ce)) (q (w 0x252c0d5810f0f8e 0x4c43c686710f06 0x26c2f7819681ab 0x277426d861f02f2) (w 0x25cc25d81ab021e 0x4c43c686710f06 0x1b5406a886904d6 0x1f1c23d8479018a)))))) (q (q (q (q (q (w 0x25cc4ee85530abe 0x5a04dc1310f06 0x211c0a980d90152 0xd64213809f0156) (w 0x43c23d84790136 0x19c43c5896d0356 0x34c44281310f1a 0x1fc44680411116)) (q (w 0xa1c178835a802f 0xf9426b870102f2 0x12ec23c861f01ae 0x21a413580a7110a) (w 0x1f1c17082e705de 0x2a43c18973011a 0x180c3c6867102a6 0x2234020888b021e))) (q (q (w 0x7140d2409b80fe 0x6c40d4844910ee 0x35c062869d010e 0xcd423d8479048a) (w 0x54c054809b0efe 0x232c04687c7108e 0x1e2c4b6878112e2 0x2164301878d0ce2)) (q (w 0x1fc446810f002e 0x5e3b380411116 0x1fca03fc9ef1255 0x236185893d1862) (w 0xf244ee88bd1109 0xce412580890796 0x25cc4998671117e 0x18143c187810f1a)))) (q (q (q (w 0x11fc58b848d0966 0xb8c185862d0f8e 0x104445808d05ca 0x222c00b830b126a) (w 0x4061409b8082 0x64ac82630062 0x1ac406281f316dd 0xc618581db0662)) (q (w 0x10444582a30135 0xc445b381f08137 0x1bac4fc40a7802e 0xce419a824b03fa) (w 0x1874302878d0ce2 0x54c020888b055e 0xce411083288187 0x30c43c682ed0ce2))) (q (q (w 0xabc00b87c70c0a 0x34e0a980411116 0x18cc06980c31119 0x29c423809b0c6a) (w 0x5a04dc01715be 0x5e499809b0622 0xca423d8b770111 0x5c491409b833e)) (q (w 0x222c0538847055e 0x134c03240178082 0x19623780d68083 0x29e1d283a10531) (w 0x21c2061c0131155 0xc5419a40d380ea 0x5400440d5829a 0x14bc07c82dc81b3))))) (q (q (q (q (w 0x11c400b40f189a2 0x47e58d8174821f 0x109a051c4590145 0x14e40378b1b079e) (w 0x5261d88c088263 0x1bc29f8b4f1635 0x78c164877882b7 0x50c098814902b6)) (q (w 0x2dec53182cd013a 0x109a098c26b0fc2 0x24c5a5414985fe 0x4c416987e116f6) (w 0x1f8404982de8263 0x15cc5a5826b02b7 0xb5c3f0415d8262 0x1c1fb8bb5059e))) (q (q (w 0x7a40f18011188e 0x24c168877882c7 0x4c42b987e103c6 0xe5c16a417582ba) (w 0x3340a286470026 0x1f8405181e3015e 0x15cc0ae8163002e 0x272057c44b0262)) (q (w 0x1f840ba80af059a 0x64c00a81310ae6 0x9ac09885730fc2 0x2742948a62813b) (w 0x9c41a68c78815f 0x107c54b815b0bf6 0x2dec225813103c6 0xeb42a04145815e)))) (q (q (q (w 0x56e04987e109a2 0x57613885350071 0x2a5c0ad816381e6 0x274098814500aa) (w 0x452057c0af16f6 0x3e40ae41158896 0x4c45bd80af022a 0x4c40b140af813a)) (q (w 0x5403d40f9813a 0xe426580af0146 0x3fc1d88013047e 0x2745bd80f901e6) (w 0x2762fd80f08073 0x5bc2fc84bd1095 0x22051c7270822 0x3c600b80af88e2))) (q (q (w 0x43a079c015003a 0x5405740f9803a 0x1334066843e81ff 0x17f465a8b3f070e) (w 0x3fc00b80110a0a 0x9ac07982790ca6 0x2ba008c0151a2a 0x128c00940cd85d2)) (q (w 0xe41158011144a 0x15206cc0d901f2 0xd840d48ab31a2e 0x1d0c0568af3103e) (w 0x11fc4838a971896 0x289408087a3132e 0xba4004844b0456 0x36401180130022))))))))) (q (q (q (q (q (q (q (q (w 0x7417c40238072 0x3ce174802301b3 0xba400480110985 0xac468a88488203) (w 0x8c43c81010026 0x2af442d41018022 0xc44158838d1092 0x2244080889310f2)) (q (w 0x40600880230072 0x4408080ff02f5 0x24145844481ff 0x40607f832f002a) (w 0x7400b82890ea1 0x10846498a030172 0x40443e80ef10be 0x12c07f8a250046))) (q (q (w 0x32aa077c0110072 0x29c401c80ef002a 0x1e9422a878e802b 0x289404180131332) (w 0x2401c822b0022 0x6ca041c01505d2 0x4c1888c4304d6 0x8ac0088a2501e6)) (q (w 0x5417480090072 0x30a077c0830046 0x20c077897f01b2 0xe42ff801505d2) (w 0x5a008c0230022 0x2d5c52d4015819a 0x1d41318b951652 0x1f3402640238022)))) (q (q (q (w 0x1cb4372801100ea 0x2ba01cc017184a 0x12c24880c30c92 0x1e9401c812504f2) (w 0x5c2ff8c250e4e 0x2864051876e8073 0x98c2e485470096 0x29c4420801100ea)) (q (w 0x2e4425827900f2 0x1044215801100ea 0xe668a8039002e 0x29c428287cd0091) (w 0xe42658d150856 0x1e943d586710dbe 0x21400880751342 0x9744d087a50dbe))) (q (q (w 0x3c453786490026 0x4468a842b00ea 0x275a01cc2790072 0x32ac02580091336) (w 0x4c0088075001e 0x2de40904049803a 0x33c42fe826f076a 0x4421580490996)) (q (w 0x194a01cc2790072 0x24592827901f2 0x6342bd89fe8093 0x3c10888bf0996) (w 0x1bc400b86df1266 0x18b4534837d0dea 0x1d414f830b049e 0x1e6174887d0022))))) (q (q (q (q (w 0x215c03c8cc31089 0x1e601c804914e2 0x20e29081cf0a3d 0x28e53481ad0ded) (w 0x21f403a8845060a 0x12c43d8a7110ae 0x192417480110726 0x1e406180390092)) (q (w 0x7e00f8cc30bfe 0x7a01cc1eb0165 0x11bc14d401f9986 0x1f3451a80228093) (w 0x8e009801104ba 0x115403cc7e70351 0xdb404c89128173 0x8a04cc26f043e))) (q (q (w 0x8e00480f9012e 0x2894174804b1405 0x237c370874f015e 0x1d413180b9003e) (w 0x1d418287cd0022 0xd0441d40978022 0x1c144b9875709ae 0x105c20c800501be)) (q (w 0x23ac0cc83d501ba 0x54025885f0a8e 0x1eec420885d060a 0x2e451287cd012e) (w 0x1d4131845d003e 0x250a002ca710022 0x9740118263144e 0x241ef822b053a)))) (q (q (q (w 0x3c0098a7108aa 0x7c0088075003a 0x1400b400f8172 0x28c4494005801e) (w 0x1322007c8910096 0xba4004822b160a 0xa84538885b001e 0x1d40028849060a)) (q (w 0x1605c801f0022 0x12004c01d002d 0x104452d40059a2a 0x460748048801f) (w 0x21a009c0050195 0x1c6434d867d0076 0x2ab425b84090e2e 0x11bc4b8896d0e72))) (q (q (w 0x18143c0878b08e6 0x5c20884150862 0x21441578881003a 0x1445481ab0b92) (w 0x7e20a83fc802b 0x22a2011c0050339 0x1400e803b9622 0x1d600286568097)) (q (w 0x21e00282a302c9 0x25e25f84c1019d 0x17f2051c119112d 0x9ac3f3809d813a) (w 0x2be46285651636 0x237c20c81bb17c1 0x22a205cc6fb0276 0x33600280cb88e2)))))) (q (q (q (q (q (w 0x66413180b907c9 0x225c1c0808f0976 0x19c4238801910e6 0x1e2c3c688cb12da) (w 0x33430487830f02 0x11c468d408f810e 0x23e00e8017011e 0x33e51b8545015e)) (q (w 0x225c31c8359147d 0x32c00e801708e2 0x28dc00e8017019e 0xea065c0050a8a) (w 0x104405140cf800a 0x33c23888731102 0x5c51b80af0196 0x208c47f40a3803a))) (q (q (w 0xe4c2ef80370296 0x742b380af0146 0x10b428181a6806f 0x8d40b6805314da) (w 0x14f400e80611046 0xdc08485a30996 0xdbc13883fe80c3 0x168c02084cb15fa)) (q (w 0x2b62030c03700c2 0xe0c2f540a38426 0xdc29f81ed040a 0x2be2d1864704b2) (w 0x29b402983cd0655 0x50c01b801d015e 0x191c0518371000e 0x50c1c285a30426)))) (q (q (q (w 0x191c0518371000e 0xa9a051c5a30426 0x28dc030800508e2 0x522057c01d002e) (w 0x17ec2688c070126 0x2bc0f4853d0a7e 0x28c038806d03ce 0x1b601b85a3003a)) (q (w 0x1400e8a370075 0x24e238889680e3 0x23c20a820306f5 0x6640ee86d716ce) (w 0xa8c14986fb024e 0x6ac4398d1b04c6 0x1e3433887811196 0x25cc04986a90976))) (q (q (w 0x7400b86010f06 0x18403680710b92 0x6a2036c0f9146e 0x168c01b80410892) (w 0x80c104404180da 0x22c0c881b5025e 0x12ec156836511e2 0x11cc2378c35184a)) (q (w 0x25343c1897310c6 0x1e3433887890e9e 0x1e044b889150822 0xbe4238806d8c02) (w 0x18043c189730d52 0x7400b80930a2a 0xee002801d0076 0x172401d84710029))))) (q (q (q (q (w 0x5c51b804100c2 0x25cc03f4071803a 0x17bc0bc86010f06 0xec06780710156) (w 0x10404985c904de 0x7400b8a3700c2 0x54287803c8077 0x17243ed889700da)) (q (w 0x11c400e82f9002e 0x22c429d83510096 0x5c28a803b09a2 0xdc51b85a3003a) (w 0x2bc200ac0610082 0x14289401d830a 0xee0028894806f 0x21fa01ec005109d))) (q (q (w 0x144544041800a 0x18600286508097 0x2272036c0051145 0x1432a4071800a) (w 0x22e00287d680ff 0xae2047c00510c1 0x145234093800a 0x2be00282a68147)) (q (w 0x3352065c0051935 0x1416540cf800a 0x376002811c81b3 0x2d7a01ac0050069) (w 0x1403b40df800a 0x3a600288f680ef 0xa92077c00502e5 0x140db40f1800a)))) (q (q (q (w 0x3ce2368016800b 0xd207fc467002d 0x133c1d14035802a 0x3d622480f48203) (w 0x8ba029c053040d 0x784025401b8036 0x11601780448213 0x4a04cc02b0131)) (q (w 0x17d404b407b80f6 0x43e1d78016812f 0x5a08ac3b5002d 0xecc00b4119893a) (w 0x4862508016823b 0x5a092c3ab002d 0x3f400b41038206 0x4be232801681fb))) (q (q (w 0x5a082c105002d 0x11ac00b413188d2 0x50e22e83bc802f 0x320a2c45d0775) (w 0x112404c400d88ba 0x52604381548133 0x6ba04bc5f3012d 0x1404022414b8346)) (q (w 0xa8c14f808e808b 0x66427980b882ab 0x11cc05940b98526 0x6640dd80b91216) (w 0x1e0446589730526 0x106409d878d0ce2 0x2ce30187830df6 0xcfc05e40b98522))))))) (q (q (q (q (q (q (w 0x1aec0cf8029086e 0x2112014c4110d72 0x151c03640bd984a 0x31fc06c413b80e2) (w 0x1e8c45a415b8276 0x118c2fb82c682bb 0x11cc06281b901da 0x16542cb85190a2e)) (q (w 0x58e37486e70906 0xf6c012814303dd 0x31419e80ed0372 0x11cc00880490c56) (w 0x151429381d103a6 0x1ba406c813b097a 0x153c2a881630eae 0xc2c241808b00e2))) (q (q (w 0xb0a008c15b0186 0x146c230862b05c2 0x1c42a286e70022 0x56c061830b01b2) (w 0x460ad80c302ba 0x364008896901a5 0x39c5cd86348023 0x27a2024c01701de)) (q (w 0xc2c02440ed879e 0xb8421380ed01a6 0x4c2077c0c30c56 0x50e5a68a9319fe) (w 0x4e607f8139002d 0x57601e80871415 0x1eac33880ab05c2 0x4840b1c041130a)))) (q (q (q (w 0x59606180d30616 0xf44cb808719c1 0xfdc0b28195089a 0x34c17080c308fe) (w 0x111c1bc800a82cb 0x594098813d02c6 0x48c09c8143083e 0x34c185862b01de)) (q (w 0x39c55d400b8186 0x17aa077c0d305c2 0x90c201808f0a1e 0x282c19b897d0556) (w 0x171c22b803d02a6 0x30b43d586710602 0x30c18580710076 0x11340ae413d88fe))) (q (q (w 0x3bc09883f7027a 0xb8409c8143083e 0x1eac33887a30dce 0xc2c038803b185a) (w 0x2a7a077c0c301a6 0x3b407f80170282 0x36c00580ef084e 0x4ec2a280110c56)) (q (w 0x1a005c0d902b6 0x6e2008c1210232 0x3b656f80d992b2 0x6a077c1050261) (w 0x135c26f84c10402 0x166c0cd83128233 0x134429d41398642 0x236c082413b822a))))) (q (q (q (q (w 0x3fa09dc0fd0276 0xd7417d411d823a 0x108c091862a827b 0x254500412380aa) (w 0x18ec1208033012b 0xca0a0c2130c7a 0x50e45e8c810b7e 0xcc0a081d90129)) (q (w 0xce31d821304a6 0x1d9c57985db0041 0x192c22488bd0882 0x1f640e182808043) (w 0x62404c80f506da 0x2edc2248033004a 0x13c01287d08067 0xcc01b80a301ea))) (q (q (w 0xce1078bb7081e 0x8201bc5750245 0x940c482870066 0x11245db8099006e) (w 0xce18680ea8043 0x1fa01bc767010d 0x18a431580ad0ade 0x25603f8628809f)) (q (w 0x1fea051c36101ed 0x15bc056842706b2 0x54c19a82e10c56 0x2c0388b67007a) (w 0x1eac33887a50e82 0xac43b3803c81d7 0xdc07580f58082 0x3de188847f0c6a)))) (q (q (q (w 0x4c401d881f123d 0x1c40758c75185a 0x3dc01b8b670622 0x2ac05189e881d7) (w 0x104158803d01ef 0x5e45a8412381d6 0xac22b80630852 0x2c18e81230c46)) (q (w 0x1d04158803d0156 0x3ac02089990f4a 0x544041804881d7 0xbdc19a80d501a6) (w 0x18a4188808b05c2 0x18b406f803700fe 0x19c4654839f0016 0x2e943d187570f56))) (q (q (w 0x19c03680710622 0x33c4010404981d6 0x8663f84490352 0x6a401080930fa1) (w 0x30c010c6290892 0x2edc01240838092 0xd8421340838106 0x9ac04f805d00aa)) (q (w 0x28a435680d302d6 0x3c40b784110e5a 0x2401e80830082 0x1240618c7f00a2) (w 0x28c02e80548107 0x14404180ab0056 0x12602480c318fe 0x31d4073810f002d)))))) (q (q (q (q (q (w 0x1bc437389330582 0x34c1708a0b0de6 0x36c4f4862b00ee 0x1242b18037007a) (w 0x3dc63f80cf0186 0x272028c0490ac6 0x2b404981c1030a 0x36c1d48569023e)) (q (w 0x28a202ec2f704d6 0xf4020841101e2 0x20c22480788107 0x1fc004805d01a6) (w 0x126028804914de 0x1463f082cd050d 0x28a024c7670091 0x46c128405d8156))) (q (q (w 0x7740ff818f0a9e 0x232c3c1897300ca 0x21ba03cc21d0f02 0x624074407f810a) (w 0x20e1438187050e 0x2802042c0b90099 0x24c0c281bd09f6 0xdfc13782870506)) (q (w 0x14dc211842706ba 0x1d9c027809502e2 0x54c2eb884c809f 0x6c0fd8663096a) (w 0x5ac43d409588e6 0x31c04a409d9096 0xefc04e852508be 0x255c0e6820b120a)))) (q (q (q (w 0x1d542a2809f18b6 0x147c1138028812b 0x1c0c1a087a90a4a 0xf6c27981810d7a) (w 0x254181825903fe 0x27426b88cb0eaa 0x15144b98bd312e2 0xa6004809f144a)) (q (w 0x52446b82630109 0x274014807f0256 0x25b43388bd3141a 0x1e2c3c689730ee2) (w 0x289430587830f12 0x232c48685450012 0x512014c09f118e 0x9bc09e837707a2))) (q (q (w 0x6ac014850902ae 0x12463f8009006e 0xfe43cd4029809e 0x4f41e8814507ee) (w 0x240ab826b04de 0x3c37d4085809e 0x5e4140826104d6 0x1e0c0428a25141a)) (q (w 0x232c01480930c16 0x240248037118e 0x84315804f0a8a 0x9bc041400f809e) (w 0x109c1b0835d0aea 0x3c0278c7f0c56 0x263c2528424801f 0x115c015806302f2))))) (q (q (q (q (w 0x3e024800f0156 0xd74137813f050d 0x12401b842706b2 0xea4056862b0a8a) (w 0xc14059400f801e 0xa604c85fc8043 0x219a010c4bb0041 0x220a027c84302de)) (q (w 0x214a041c8750c5e 0x2824422408595ee 0x24cc3388085130a 0x2edc30287810f1a) (w 0x941708049006e 0x21600782f704ba 0x13a041c08310a5 0xa3c478404f860a))) (q (q (w 0x2f404b82550822 0x54c0a68151108a 0x641998335049a 0x232c4b8896d0ce2) (w 0x18243c0878b0f1a 0x25c402740958f5e 0x2edc04a86090f02 0xdc042800918fe)) (q (w 0xefc17b82e10092 0x21f201bc00f004a 0x210a024c8a71852 0x4a40a981510062) (w 0x64199833515ca 0x1b9c499896d0ce2 0x1e0c3c0878b0f1a 0x9402e80368063)))) (q (q (q (w 0x40c11f400f801e 0x43c00b80258276 0xde08a813c802f 0xcd2027c6cf0111) (w 0x2b6a02ec3390396 0x33c319408586ea 0x154427984d8812b 0x15440bf84d88133)) (q (w 0x198c48540a3897a 0x43463e40ab8aa2 0x25cc05540b38102 0x2ae3c686710f06) (w 0x2e62a8866309b1 0x2f6280837509f5 0x3560a882e50669 0x207c048805314c9))) (q (q (w 0x24657080e280a7 0x4740988103000d 0x32408a80f2800f 0x404034805b103e) (w 0x1e008800680b7 0x14241ba812100d5 0x174202dc4cb00b6 0x1e243b881830122)) (q (w 0x219a034c7811196 0x454077406b89ca 0x2314012409181fe 0x11f4211402581fa) (w 0x32612d8449123e 0x247c02b814b0021 0x140c12d88bd06ea 0x168428081588023)))))))) (q (q (q (q (q (q (w 0x15e2a2822b0996 0xf9c1e08133028d 0x59c5098ba5044a 0x172444f88070952) (w 0x80426c40db801e 0x44a071c55f0c42 0x8a4083805f05de 0x172073c4bb092e)) (q (w 0xc545f980eb8236 0x1e3433880e70252 0x12ec4b9894b01c6 0x1d3c1148783195e) (w 0x180c3c089330f12 0x5e2b2801681cf 0x5f2079c47b020d 0x88c13a40f78abe))) (q (q (w 0x3f656384e90f46 0x218a080c00f10e5 0x3c4404103801e 0x44e00788ac821f) (w 0x229208ac00f112d 0x3c428411b801e 0x1d60078074823b 0x182025c00f0095)) (q (w 0x3c44f4061801e 0x48600787da823f 0x336a091c00f0701 0x3c6104129801e) (w 0x2be00780ae8257 0x201a099c00f1955 0x3c065413b801e 0x4f60078cca8197)))) (q (q (q (w 0x42209fc00f1931 0x3c06e4109801e 0x5060078d1281bb 0x9ea070c00f01c1) (w 0x3c20a4145801e 0x52600783b8828f 0x1ea0a5c00f0959 0x3c629407b801e)) (q (w 0x7e007801e829b 0x346a011c00f0045 0x3c18c4151801e 0x3e00780cc82b3) (w 0x12ac12c80a101b9 0xc7c08340a19366 0x2d413e40cd88f6 0x2d60cc8a2b052e))) (q (q (w 0x39a050c0750141 0x21ac3df88750b92 0xf2c01840dd82b2 0x1e0c4a58b6717da) (w 0x11c4173825d0c06 0x2722018c1ab01ba 0x1acc088802d03ae 0x62c000807d0da6)) (q (w 0xc7c36d8b2900be 0x25143198959185a 0x1e0437389331196 0x98c09c86030f06) (w 0x40408981290976 0x3ca000c121022a 0x21d442a8b7315be 0x24cc3c4874f10d6))))) (q (q (q (q (w 0x1e0c4b986a90f02 0x2db4066402d8c06 0x122c13f405f9296 0x11ec18f826317d6) (w 0x2db402f807308f2 0x24cc3c4874f1296 0x25cc35487811196 0x7d202fc6030f06)) (q (w 0x280c46f80c507da 0x98c23c847b16e6 0x226443287ef0976 0x1e243a7802d00be) (w 0x25cc35487811196 0x401886030f06 0x126c07940018856 0x38c354800110ce))) (q (q (w 0x1d3c3c189731296 0x1e0449984bb0f12 0x38c35480cd0c06 0x1d3c3c189731296) (w 0x1e0449984bb0f12 0xb9c046402d8c06 0xb12016c02d10d6 0x10ec2fb8215025a)) (q (w 0x6e41b3891d1316 0x1abc25d8307038a 0x2dac3b388528063 0xc2407b80890062) (w 0x220c3ef847108f6 0x1e243a786e705ce 0x1e34338878112e2 0x252c0718bed07d2)))) (q (q (q (w 0x180c3c189730976 0xb443a80011132 0x24cc09f87f2805b 0x40408986030f02) (w 0x3e4000c001005a 0x97c06a80ea805b 0x19c4080812102a2 0x1e3423780ab0e9e)) (q (w 0x172400486050f12 0x400a811f022a 0xb43b381470356 0xc401680ae8063) (w 0x2413180208063 0x40408d81150242 0x601680010062 0xc6c5f580c501b1))) (q (q (w 0x2db418f847908f6 0x1e0c4a588830216 0x18143c088cb1266 0xb606480008043) (w 0xc643a8b87132d 0x184000805717d9 0x24cc01887831296 0x8202bc6050f02)) (q (w 0x1d9c01a8019130a 0x25b4000825d00ae 0x1e0449980310f16 0xc4058802d0c0a) (w 0x1e0c3c0894b1266 0x3ea00cc02d0c0a 0x3e400c40218126 0x132c01b820c8033)))))) (q (q (w 0x1ac421402d8002 0xc63c0897103ca 0xa600084cb0051 0x20c59187c30061) (w 0x1e0449988cb0092 0x1d9c12e80190c12 0x16a014c02d0052 0x11fc5f2402d805e)) (q (w 0x640098001117a 0x267c666807e805f 0x24cc465812b1962 0x18243c187811296) (w 0x25cc07280628063 0x4d43c182e1154e 0xbc018802b0c06 0xcc0190052))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,126456320434232),(2,1053968765165699183),(3,1058464122482835546),(4,2089050),(5,15704457325),(6,734173611150237787),(7,983131),(8,1085494518219087962),(9,17047617662),(10,17114734827),(11,1085496716571402330),(12,1144016568323088440),(13,2804103279580172009500),(14,8338730058269066600611),(15,106397869022720220791029838),(16,127008828096664),(17,1148549862147285182),(18,1085496715363180634),(19,11476992167),(22,1058472920454864986),(25,26307313727),(27,129208120008794),(28,4169455107445446819844),(29,15436021862),(30,10201530392),(31,14353287334229588009006),(32,14362280022),(33,4612194959274168221737),(34,132506655056025),(35,1842014031989407748),(37,1015928),(38,170428262187030),(39,1346618072978653188),(40,129205234188452),(41,70729318630935951182069911),(42,13691617436),(44,38387342839900000867311641),(46,792373507637284014229966618656),(50,1783475483170799620),(51,1080992561953177711),(52,34438037441272350565369630187634081141530357530654),(54,16107110512),(55,103366643761306),(56,15704457322),(58,2105584),(59,12483231795),(60,4203842934203673391025083526148533421699465220),(61,1144046262184231064),(64,37479504587904174327562244),(66,1071985919434350758),(67,1245241),(69,983045),(71,11275272232),(72,1058467970773434458),(73,12416516248),(74,1720514704156065902),(75,56830784611920710303708413063713751044),(76,107606204343848211021496365),(77,7139722655037176238041691492433924),(78,10331230641248099188756),(80,1148549862147154107),(81,195720250761257),(82,1148550411634155683),(83,264946674236677399775751061508),(84,11806479223651746291744),(85,13909326973365737857056),(89,435582034964553959455598589734728954511364),(90,7951591023395503586660120975925273),(91,1540281106178498585),(92,107606204343848210618753056),(93,61151830318190350381782599819715977220),(94,1085498367583903910),(97,17046683768),(98,1769956437951479812),(99,229255355711523),(101,139654084739192),(103,17046634559),(104,69825900961833),(105,12483231802),(106,1441185969578901533),(107,1783467236833591300),(109,945895610935841346584558051418),(111,15704457315),(112,17046667327),(113,1711563579859943469),(115,314474553374966072610671362052),(116,801733103521562772),(118,1765621069173473326),(119,999905782454829146),(120,14362280031),(122,14362337400),(124,2089085),(126,49516318981387233615791066179722231852),(127,14899822682),(128,12483264570),(129,11275305000),(130,873801142919979098),(132,131957099823140),(134,1823999633479925764),(135,14362312790),(137,17046683772),(138,15436054630),(140,107598382784732876981469212),(141,16107143280),(142,10201563160),(143,15704490090),(144,1015813),(145,1396218147388194854),(146,112713566543962),(147,1396172513092190255),(151,122609170866266),(152,14899429466),(153,16108044397),(154,8855491066420986871864),(155,140203505017001),(157,1603413424443719748),(158,1053968765165731951),(159,139652339040351),(160,15704490083),(161,140203236450473),(162,139652339269756),(163,10201563169),(164,1144046262183723032),(165,1080992568865423471),(166,16108069021),(167,1805985234970443780),(168,12483264575),(170,1376313),(171,15503605909),(180,11476992165),(183,188022595969049),(187,71032730672951778725888163),(201,14497104034),(211,95668787273890),(220,215509513912350),(227,2804202359321729925138),(228,1148547113099583654),(238,1787979085415464964),(276,1720571878760570927),(277,15704498285),(283,1153061708111864023),(299,1153061707843297467),(300,140201558532283),(301,132506655146199),(308,9372022453122037596330),(344,8523538457),(345,9371792768990681874602),(350,948299853193923863182257569851),(401,1085496715363328169),(429,178125984538690),(457,1153061708111863994),(491,1071984270166909123),(500,23891558477),(525,1801489334743490595),(578,210015244656687),(587,14094924830806597451855),(610,9408924972110090559647),(611,1878059874593038386),(622,15772475579),(685,563016481458552877),(764,231453774987314),(772,3080313),(812,68726389317673),(824,3547457),(852,23892639749),(877,1396185707433099302),(879,3449143),(893,229254751731762),(896,3252549),(913,101167015632933),(923,38387342839901100647579680),(924,3514721),(935,3481959),(939,3416427),(943,7047502999208993161364),(947,153),(952,3481969),(955,227055728476210),(1017,210015244501051),(1021,195720318378052),(1113,4464553468634811793458),(1114,210015244476475),(1119,210015244632123),(1125,3383607),(1127,896339318498755681022972084266),(1134,15772475570),(1152,1630365194897940522),(1167,15503909014),(1177,3383679),(1179,4686017992406457630776),(1189,3416445),(1195,104466222637210),(1197,139652943569070),(1206,3514649),(1208,3383639),(1209,3416421),(1212,1720568580225490976),(1228,25636626519),(1232,210015244443707),(1248,68727597793340),(1267,175930249535513),(1272,1148544913472184495),(1281,1612349146651181097),(1282,210563725279268),(1286,66527702040612),(1298,15705358435),(1303,572025879401316411),(1317,210015244574767),(1329,1851579),(1341,846779546229661850),(1345,8523817070),(1367,4685981961960506916923),(1370,1144046255204180077),(1382,4686036004055584063548),(1391,25636626463),(1403,66524614721561),(1410,4686036004053235204121),(1412,92369178271801),(1420,126458199302230),(1421,13691756731),(1434,11806461204855593074729),(1443,1720444884228071483),(1459,1761433),(1462,208915598368813),(1467,193520355352608),(1477,66527634800690),(1490,1720444884228071486),(1499,1761485),(1513,23891640325),(1558,1720444883825385534),(1563,25502392365),(1583,8523364145386782736542),(1588,1720507014756221055),(1594,25636626523),(1620,572019282264277054),(1624,1711499815500619836),(1656,1892515),(1692,1878102211629654123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474264 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x62014c075046d 0x10640e3401981f2 0x11400880208057 0x634091402184b6) (w 0x1fcc2bd813f017a 0x1e0449988cb117e 0x44c08080010c0a 0x2684087402f8032)) (q (w 0x1b6c2bd818d010a 0x40400080db117e 0x1e0c3ab89730226 0x180c3c088cb1266) (w 0xbe00c802f0236 0x24cc08988b50201 0xbc00c86030f02 0x1e40a38338805f))) (q (q (w 0x54404c844d01aa 0x2941eb81230326 0x16a42e481210a06 0x232c4b9810f023e) (w 0x1bec3c686710f02 0x50408082630f06 0x192018c009002a 0x5440c781dd01aa)) (q (w 0xc408180a30246 0x25cc37d88cb0ce2 0x180c3c187810f1a 0x5408f81411166) (w 0xbc13180090242 0xc600c81010002 0x2e2c26383c50055 0x42409d82e50bae)))) (q (q (q (w 0x2cd4127811f0266 0x50c081802902a2 0x401782630012 0x1dc43c189730202) (w 0x180c3c686710f12 0xa600c80310236 0x2fc172803900d1 0x13459a824f0182)) (q (w 0x12f409b810302a2 0x43c20886fb0282 0x18b409084e10052 0x401782630012) (w 0x1e0446587830202 0x46c301878d0ce2 0x615180190062 0x283200cc2a90291))) (q (q (w 0x44a014c9c10e46 0x29ec003402b98ea 0x9ac00b80251636 0xb6c056875e805f) (w 0x5c0128b1b00aa 0x43b3826b0646 0x643e980e68063 0x1d9c0188893156a)) (q (w 0xd6238822b0356 0xd201cc0150141 0xba01ac55301f2 0x1bea022c00108e2) (w 0x6c0a7841b02c2 0x25cc26c80e307d2 0x1264a58621022e 0x18243c189730d52))))) (q (q (q (q (w 0x289421580350356 0x242022c04508e2 0x9a42a1801d025e 0x12453d81e90972) (w 0x10ac0d5826b000e 0x252c31082e10002 0x1e0c4b986a908e2 0x1d9c02280190c06)) (q (w 0x31a40094007806a 0x6430187811266 0x3e43b38045000e 0x662388030800f) (w 0x1c00c876700f5 0x1c04001835a8033 0x46426c80d70036 0xe310811701c6))) (q (q (w 0x1aa44a58a2508f2 0x64304878312e6 0x21e200cc0350356 0x1044422887d016a) (w 0x6c06281610eee 0x232c3b384d901c6 0x76004847708ea 0x224c05b855b012d)) (q (w 0x7425d8b191092 0x232c3c4874f1296 0x11dc23a878112e2 0x25cc3548009010e) (w 0x543b386090f06 0x6400380350356 0x104422f88ce803b 0x6c0b0815f0eee)))) (q (q (q (w 0x11dc23a84d901c6 0x1e044b9894b0eae 0x7451286090f06 0x2400380350356) (w 0x5a402840078032 0x5c0128b1b00de 0x1c238801784d6 0x121444940198002)) (q (w 0x2a44bc809b1496 0x524009815315be 0x19c43548b090ece 0x1e344b989330e72) (w 0x18043c187810f16 0x663b38019000e 0x1d9c13580930051 0x64512822b000e))) (q (q (w 0x5a003c0f90002 0x11c400bc0010062 0x6e4cc887a8033 0x1fec25e83c90005) (w 0x24cc4a5801b0007 0x1e0c4b98bd30f02 0x228200dc22b0c12 0x252c5e9801b0006)) (q (w 0x44304878312e6 0x6ac00c822b000e 0x55c141400388e2 0x252c31082e10126) (w 0xc58486030f06 0x1c00c822b0ece 0x2001c00104d6 0x66003801189ba)))))) (q (q (q (q (q (w 0x2edc2668b1b00a5 0x1d9c6788a63123e 0x1c00d801d8002 0x6400181ab0026) (w 0x34e404f809c8027 0xb844b680930506 0x180c09a87830f16 0x9ac00e80131612)) (q (w 0xc00387670002 0x6840bb40038032 0x1e265826b030a 0x7a001c0f90005) (w 0x125c01f87150906 0x1d3c49987390452 0x180c3c487810f16 0x47408a84bb055e))) (q (q (w 0x5408985c90ece 0x9ac46e80170006 0x4f454140138002 0xc00980090226) (w 0x2ac23980b2802b 0x48415d814708de 0x1e3433881ab0b92 0x1d9c08e82af0c06)) (q (w 0x4c00a8115023e 0x2bda00bc0030002 0x11cc06280810066 0x11bc09080010576) (w 0x16443b38003023a 0x1e24081874f1406 0x51c30080170156 0x47408a8015055e)))) (q (q (q (w 0x4c0a0811f0ece 0x1d9c0a240158006 0xc009801d0012 0x24cc0154017802a) (w 0x47415786030f02 0x6600180170ece 0x4842398b770165 0xcd417080528037)) (q (w 0x191c62f8303088e 0x2e400d847f13e2 0x33c426680e90356 0x43c2fe84c502ae) (w 0x25c439c867102de 0x1e043c5878d12e6 0x16a40a386090f06 0x5400b82af0032))) (q (q (w 0x1724009811f0282 0x474000826b0576 0x24da009c0030ece 0x474157811301c2) (w 0x5608a811b0ece 0x401c816f021d 0x5e0048767023a 0x4cc0a580bb0275)) (q (w 0x1d5c4b98121023e 0x180c3c487710f06 0x46c3b3811d055e 0x4c00a8009022a) (w 0x1e044b880170006 0x1d9c08e82af0c06 0x560018013002a 0x3845d240118022))))) (q (q (q (q (w 0x24cc0898011023e 0x47415786030f02 0xc009811b0ece 0x5bc12b810e8023) (w 0x54008800900ea 0xabc301878112e2 0x1d9c08e80010026 0x49407f40018006)) (q (w 0x255c4ad81308007 0x12a008c26b14f6 0x404540138002 0x31409380ec802b) (w 0x157c23d86df1266 0x2c1437a86f10796 0xc2c03b808713ce 0x4c00a803d01a6))) (q (q (w 0x406187670002 0x17200bc0010076 0x1b6429083390436 0x11e408687570ce2) (w 0x45c17687a30f56 0x2c0028737185a 0x54061803b00e2 0x33c01780010026)) (q (w 0xec25d85c9010e 0x2d9c01e8153002e 0x4c23880010356 0x6e424580fc8033) (w 0x11e408680c50da6 0x12ec009801508f6 0x1400580710076 0x13a00dc0010186)))) (q (q (q (w 0x123408b80fd08f2 0x2c002801b00b2 0xec25d80c300e2 0xbc0008013002a) (w 0x34432c80170576 0x23c15580c30076 0x45b3803d0032 0x1600984710026)) (q (w 0x31c1338c37014d 0x11dc22f85f91296 0x3d2005c7a50f46 0x1600080c3000a) (w 0x1200bc4710025 0x82002c01301f2 0x14158804108e2 0x4c0618767007a))) (q (q (w 0xc07740058002 0xb8458d8acd08fe 0x41400840038026 0x406780c30006) (w 0x1400b80088007 0x14000806c800b 0x407c80ca8023 0x2200bc0050026)) (q (w 0x154c009400f801e 0x3c451740198022 0x5c016801901a6 0xa00dc0130002) (w 0x640038017006e 0x4061801b002e 0x4007801308e2 0xb9c0aa80428007))))))) (q (q (q (q (w 0x30c001808f0616 0x44009800101a6 0xe4a003c01709ba 0x1c002801700ea) (w 0x5c0118006801f 0x534006401b800a 0x9c0d3853d00de 0xc942d980090996)) (q (w 0x55402182e1064e 0x23c00d8303001e 0x400280070006 0x7240098011002e) (w 0x1c007801b04b2 0x40384003802e 0xf7455740078006 0xbac0238713074e))) (q (q (w 0xd241e18cb116da 0x1e8c15e8ca91296 0x30c0338b470636 0x4003800501be) (w 0x4c00a80190022 0x57c502400d8006 0xacc369821903aa 0xb8417781cd021a)) (q (w 0x1d5c61b8cb11202 0x32a43d183c31296 0x34c13580cf012a 0x30c03380df001a) (w 0x5400380190022 0x400180050026 0x2540058ca8801b 0x30c03380df019e)))) (q (w 0x4c00a8007001a 0x1400180010022 0x984710012 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474264 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3969,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1074 6),Z2005,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4130,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R u90 Z1317 90) u122 122),(R u48 Z2383 48),Z3373⟩,⟨Z619,(R Z1531 u96 96),(R u100 Z2679 100),Z3635⟩,⟨(R Z866 u26 26),(R u100 Z1828 100),Z2809,Z3858⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3995,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1120 7),(R (R u106 (R Z2165 u105 105) 106) u110 110),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z4161,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,(R u32 (R u27 Z1381 27) 32),Z2421,Z3425⟩,⟨(R u70 Z673 70),(R u27 Z1552 27),(R Z2722 u61 61),Z3706⟩,⟨Z928,Z1860,Z2833,Z3881⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4015,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1158,(R (R Z2219 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u27 Z493 27),(R Z1451 u61 61),(R u57 (R u50 Z2497 50) 57),Z3500⟩,⟨(R u71 Z727 71),(R u1 Z1647 1),(R Z2751 u125 125),Z3778⟩,⟨Z995,(R u6 Z1912 6),Z2855,Z3912⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4045,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1216,(R u46 Z2285 46),Z3321⟩,⟨Z577,Z1481,Z2594,Z3577⟩,⟨(R u1 Z800 1),(R u106 (R u100 Z1730 100) 106),Z2777,Z3817⟩,⟨Z1037,(R u7 Z1967 7),Z2899,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1091 70),(R Z2034 u36 36),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4136,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R u90 Z1321 90) u122 122),(R u48 Z2389 48),Z3380⟩,⟨(R Z628 u69 69),(R u32 Z1537 32),(R u100 Z2683 100),Z3644⟩,⟨(R u90 Z882 90),(R u100 Z1837 100),Z2813,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4003,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1127 7),(R (R (R u106 Z2169 106) u110 110) u122 122),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u106 Z460 106),Z4165,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u27 Z1385 27),Z2427,Z3436⟩,⟨(R u7 Z694 7),(R (R Z1581 u91 91) u96 96),Z2727,Z3721⟩,⟨(R Z950 u91 91),Z1880,Z2837,Z3885⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4026,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1174 32),(R u106 (R u100 Z2251 100) 106),Z3291⟩,⟨Z513,Z1456,(R u57 Z2506 57),Z3510⟩,⟨(R u32 Z745 32),(R u1 Z1658 1),Z2755,Z3784⟩,⟨Z1002,(R u46 (R u6 Z1923 6) 46),Z2859,Z3922⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4081,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1235 57),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3331⟩,⟨Z590,Z1490,(R Z2617 u52 52),Z3596⟩,⟨(R u65 Z824 65),(R Z1768 u36 36),Z2787,Z3825⟩,⟨Z1045,(R u7 Z1974 7),Z2907,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3977,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),(R u57 Z2076 57),Z3097⟩,⟨⟨(R u65 Z396 65),Z4153,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u27 Z1339 27),Z2394,Z3386⟩,⟨(R u6 Z647 6),(R u32 (R u27 Z1541 27) 32),(R u100 Z2693 100),Z3668⟩,⟨Z902,(R u100 Z1845 100),Z2818,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4007,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1142 71),Z2185,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u27 Z477 27),Z1395,(R u48 (R u46 Z2437 46) 48),Z3443⟩,⟨(R u7 Z704 7),(R u32 Z1601 32),Z2736,Z3749⟩,⟨Z957,Z1889,Z2841,Z3900⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4030,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1186,(R u100 Z2258 100),(R (R Z3313 u96 96) u112 112)⟩,⟨Z527,Z1462,(R u121 Z2531 121),Z3521⟩,⟨(R u48 (R u32 Z755 32) 48),(R u65 Z1679 65),(R u50 Z2760 50),Z3791⟩,⟨Z1019,(R u70 Z1941 70),(R (R Z2881 u52 52) u64 64),Z3930⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4087,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1260 121),(R u48 (R u46 Z2332 46) 48),Z3339⟩,⟨(R Z602 u5 5),(R Z1506 u26 26),Z2624,Z3614⟩,⟨(R u65 Z834 65),(R u100 Z1777 100),(R Z2800 u114 114),Z3829⟩,⟨Z1057,(R u71 Z1988 71),Z2911,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3981,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1110,(R u57 Z2083 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z408 65),Z4157,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R u27 Z1347 27) u59 59),Z2399,Z3412⟩,⟨(R u70 Z661 70),(R u27 Z1546 27),Z2704,Z3696⟩,⟨(R u27 Z913 27),(R u100 Z1849 100),Z2823,Z3876⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4011,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u71 Z1152 71),(R (R Z2194 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u27 Z484 27),(R (R Z1426 u91 91) u96 96),Z2488,Z3488⟩,⟨(R u71 Z717 71),(R (R u32 Z1612 32) u64 64),Z2745,Z3762⟩,⟨(R Z976 u52 52),(R Z1901 u69 69),Z2846,Z3904⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4039,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1202,(R u106 Z2265 106),Z3317⟩,⟨(R Z553 u44 44),(R Z1476 u125 125),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3550⟩,⟨(R (R Z790 u96 96) u112 112),Z1693,Z2767,Z3805⟩,⟨Z1031,(R Z1952 u110 110),Z2887,Z3934⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4126,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u90 Z1301 90),(R u48 (R u46 Z2343 46) 48),Z3353⟩,⟨Z612,Z1516,(R Z2644 u123 123),Z3619⟩,⟨Z845,Z1786,(R Z2805 u114 114),Z3835⟩,⟨(R u6 Z1067 6),(R u71 Z2000 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3970,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1077 6),Z2011,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4131,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u90 Z1318 90) u122 122),(R u48 Z2385 48),Z3375⟩,⟨Z622,Z1534,Z2680,Z3639⟩,⟨Z872,(R u100 Z1830 100),Z2810,Z3859⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3996,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1122 7),(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122),Z3199⟩,⟨⟨(R u106 Z451 106),Z4162,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u32 (R u27 Z1382 27) 32),Z2422,Z3432⟩,⟨(R u70 Z676 70),(R u27 Z1553 27),(R Z2724 u61 61),Z3716⟩,⟨Z931,Z1866,Z2834,Z3882⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4018,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1163,(R (R Z2220 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨Z496,(R Z1452 u61 61),(R u57 Z2499 57),Z3501⟩,⟨(R u71 Z729 71),(R u1 Z1649 1),(R Z2752 u125 125),Z3780⟩,⟨Z997,(R u46 (R u6 Z1914 6) 46),Z2856,Z3919⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4046,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 (R u27 Z1229 27) 57),(R Z2302 u61 61),Z3326⟩,⟨Z578,(R u32 Z1483 32),Z2613,Z3578⟩,⟨(R u1 Z804 1),Z1746,Z2781,Z3820⟩,⟨Z1039,(R u7 Z1968 7),Z2902,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3974,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1093 70),(R u100 Z2043 100),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z382 1),Z4137,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u27 Z1333 27),(R u48 Z2390 48),Z3382⟩,⟨Z633,(R u32 Z1538 32),(R u100 Z2690 100),Z3651⟩,⟨(R Z894 u114 114),(R u100 Z1839 100),Z2814,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1129 7),Z2170,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z4166,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,(R u32 Z1392 32),(R Z2430 u112 112),Z3437⟩,⟨(R u7 Z695 7),(R (R Z1585 u91 91) u96 96),Z2729,Z3722⟩,⟨Z951,Z1883,Z2838,Z3886⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4027,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1176,(R u106 Z2252 106),Z3292⟩,⟨(R Z521 u91 91),Z1457,(R u121 Z2525 121),Z3512⟩,⟨(R u48 Z746 48),(R u65 Z1670 65),Z2757,Z3786⟩,⟨Z1003,(R u46 (R u6 Z1925 6) 46),Z2862,Z3927⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4084,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 (R u90 Z1249 90) 121),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3333⟩,⟨Z593,Z1491,(R (R Z2618 u52 52) u59 59),Z3598⟩,⟨(R u65 Z828 65),(R Z1769 u36 36),Z2788,Z3826⟩,⟨Z1048,(R u7 Z1976 7),Z2908,Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3978,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1102 70),(R u57 Z2078 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u65 Z399 65),Z4154,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u27 Z1344 27) u59 59),Z2395,Z3388⟩,⟨(R u46 (R u6 Z648 6) 46),(R u32 Z1543 32),(R Z2695 u114 114),Z3670⟩,⟨(R u27 Z903 27),(R u100 Z1846 100),Z2819,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4008,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1144 71),Z2188,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z478,(R u90 Z1415 90),(R u48 (R u46 Z2439 46) 48),Z3446⟩,⟨(R u7 Z706 7),(R (R u32 Z1609 32) u64 64),Z2738,Z3756⟩,⟨Z963,Z1892,Z2843,Z3901⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4031,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1190,Z2259,(R (R Z3314 u96 96) u112 112)⟩,⟨(R Z550 u44 44),Z1466,(R u121 Z2532 121),Z3524⟩,⟨(R u48 (R u32 Z758 32) 48),(R u65 Z1682 65),(R u50 Z2764 50),Z3792⟩,⟨Z1022,(R u70 Z1944 70),(R Z2883 u64 64),Z3931⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4088,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1261 121),(R u48 (R u46 Z2333 46) 48),Z3341⟩,⟨Z607,(R u90 Z1512 90),Z2627,Z3615⟩,⟨(R u65 Z835 65),(R u100 Z1778 100),(R Z2801 u114 114),Z3830⟩,⟨(R u6 Z1060 6),(R u71 Z1993 71),(R u57 Z2926 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3982,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1113 7),(R Z2086 u42 42),(R Z3103 u123 123)⟩,⟨⟨(R u65 Z411 65),Z4158,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R u27 Z1348 27) u59 59),Z2401,Z3413⟩,⟨(R u70 Z664 70),(R u27 Z1547 27),Z2710,Z3697⟩,⟨(R u27 Z916 27),(R u100 Z1850 100),Z2824,Z3877⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4012,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u71 Z1153 71),(R (R Z2195 u44 44) u59 59),Z3245⟩,⟨(R u27 Z486 27),Z1428,(R u57 (R u50 Z2490 50) 57),Z3491⟩,⟨(R u71 Z720 71),(R (R u32 Z1613 32) u64 64),(R Z2747 u125 125),Z3763⟩,⟨(R Z977 u52 52),(R Z1902 u69 69),Z2847,Z3905⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4042,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1210 u96 96),(R u100 Z2269 100),Z3318⟩,⟨Z569,(R Z1477 u125 125),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3572⟩,⟨Z792,(R (R Z1715 u36 36) u42 42),Z2768,Z3806⟩,⟨Z1032,Z1958,Z2890,Z3935⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4127,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u90 Z1303 90),(R u48 (R u46 Z2345 46) 48),Z3357⟩,⟨Z613,Z1517,(R Z2645 u123 123),Z3620⟩,⟨(R u50 Z849 50),Z1789,Z2806,Z3837⟩,⟨(R u6 Z1069 6),(R u71 Z2002 71),(R u121 Z2943 121),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3971,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1086 70),(R u48 Z2019 48),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4134,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u90 Z1319 90) u122 122),(R u48 Z2387 48),Z3376⟩,⟨Z625,(R u32 (R u27 Z1535 27) 32),(R u100 Z2681 100),Z3641⟩,⟨(R u90 Z873 90),(R u100 Z1833 100),Z2811,Z3860⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3997,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1124 7),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z4163,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,(R u27 Z1383 27),Z2424,Z3433⟩,⟨(R Z682 u110 110),Z1575,(R Z2725 u61 61),Z3718⟩,⟨Z937,Z1869,Z2835,Z3883⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4022,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1168 32),(R Z2221 u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨Z504,(R Z1453 u61 61),(R u57 Z2502 57),Z3506⟩,⟨(R u71 Z730 71),(R u1 Z1650 1),Z2753,Z3782⟩,⟨Z998,(R u6 Z1918 6),Z2857,Z3920⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4047,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 (R u27 Z1231 27) 57),Z2317,Z3327⟩,⟨Z579,(R u32 Z1484 32),(R (R Z2615 u52 52) u59 59),Z3579⟩,⟨Z814,Z1760,Z2782,Z3823⟩,⟨Z1041,(R u7 Z1971 7),Z2903,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3975,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),(R u100 Z2049 100),Z3095⟩,⟨⟨(R u1 Z383 1),Z4138,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u27 Z1334 27),(R u48 Z2392 48),Z3384⟩,⟨(R u6 Z641 6),(R u32 (R u27 Z1539 27) 32),Z2691,Z3661⟩,⟨Z898,(R u100 Z1841 100),Z2815,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4005,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1130 7),Z2181,Z3211⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z4167,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,(R u32 Z1393 32),(R Z2432 u112 112),Z3439⟩,⟨(R u7 Z697 7),(R u32 Z1589 32),Z2732,Z3724⟩,⟨Z952,Z1884,Z2839,Z3896⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4028,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1178 32),(R u106 Z2253 106),Z3295⟩,⟨(R Z525 u91 91),Z1459,(R u121 Z2528 121),Z3515⟩,⟨(R u48 (R u32 Z749 32) 48),(R u65 Z1673 65),(R u50 Z2758 50),Z3787⟩,⟨Z1004,(R u70 Z1935 70),Z2863,Z3928⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4085,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u90 Z1251 90) 121),(R (R Z2328 u105 105) u125 125),Z3335⟩,⟨Z596,(R u32 Z1496 32),(R Z2620 u59 59),Z3602⟩,⟨(R u65 Z830 65),(R u100 Z1774 100),Z2793,Z3827⟩,⟨(R Z1051 u69 69),(R u7 Z1977 7),Z2909,Z3945⟩⟩⟩,⟨⟨⟨⟨Z35,Z3979,Z35,Z35⟩,(R u70 Z1103 70),(R u57 Z2080 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z402 65),Z4155,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R u27 Z1345 27) u59 59),Z2396,Z3390⟩,⟨(R u46 (R u6 Z651 6) 46),(R u32 Z1544 32),Z2700,Z3689⟩,⟨Z905,(R u100 Z1847 100),Z2820,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4009,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1148 71),(R (R Z2191 u44 44) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u27 Z480 27),(R u90 Z1416 90),(R u48 (R u46 Z2450 46) 48),Z3465⟩,⟨Z709,(R (R u32 Z1610 32) u64 64),Z2739,Z3758⟩,⟨(R Z973 u52 52),Z1895,Z2844,Z3902⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4034,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1193,(R u106 (R u100 Z2263 100) 106),(R (R Z3315 u96 96) u112 112)⟩,⟨(R Z551 u44 44),Z1468,(R Z2537 u114 114),Z3546⟩,⟨(R Z787 u112 112),(R u65 Z1685 65),(R u50 Z2765 50),Z3801⟩,⟨(R Z1025 u5 5),(R u70 Z1947 70),(R (R Z2884 u52 52) u64 64),Z3932⟩⟩,⟨⟨⟨Z315,Z4089,Z315,Z315⟩,(R u90 Z1296 90),(R u46 Z2337 46),Z3351⟩,⟨Z609,(R u90 Z1513 90),(R Z2641 u123 123),Z3616⟩,⟨(R u65 Z837 65),(R u100 Z1780 100),(R Z2802 u114 114),Z3832⟩,⟨(R u6 Z1063 6),(R u71 Z1997 71),(R u57 Z2927 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3987,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1116 7),(R u106 Z2158 106),Z3158⟩,⟨⟨(R Z417 u105 105),Z4159,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1375,Z2419,Z3415⟩,⟨(R u70 Z667 70),Z1549,Z2713,Z3699⟩,⟨Z921,(R u100 Z1851 100),Z2829,Z3879⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4013,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u71 Z1155 71),Z2214,Z3247⟩,⟨Z487,Z1433,(R u57 (R u50 Z2493 50) 57),Z3495⟩,⟨(R u71 Z723 71),Z1640,(R Z2748 u125 125),Z3775⟩,⟨Z979,(R Z1904 u69 69),Z2849,Z3906⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4043,(R u7 Z294 7),(R u7 Z294 7)⟩,(R Z1213 u96 96),Z2276,Z3319⟩,⟨Z574,(R Z1479 u125 125),(R (R u50 Z2566 50) u58 58),Z3574⟩,⟨(R u1 Z795 1),(R u106 (R u100 Z1721 100) 106),(R u50 Z2770 50),Z3808⟩,⟨Z1034,(R u7 Z1962 7),Z2892,Z3936⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4128,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u90 Z1307 90),(R u46 (R Z2354 u42 42) 46),Z3359⟩,⟨Z616,(R u90 Z1525 90),(R Z2646 u123 123),Z3632⟩,⟨(R u50 Z852 50),Z1798,Z2807,Z3839⟩,⟨(R u6 Z1071 6),(R u71 Z2003 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1089 70),(R u48 Z2025 48),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z370 1),Z4135,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u90 Z1320 90) u122 122),(R u48 Z2388 48),Z3378⟩,⟨(R Z627 u69 69),(R u32 Z1536 32),Z2682,Z3642⟩,⟨(R u90 Z876 90),(R u100 Z1836 100),Z2812,Z3861⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,(R u7 Z1126 7),(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u90 Z459 90),Z4164,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u27 Z1384 27),Z2425,Z3434⟩,⟨Z686,Z1576,(R Z2726 u61 61),Z3719⟩,⟨(R Z945 u91 91),(R Z1874 u5 5),Z2836,Z3884⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4023,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1172 32),(R (R Z2222 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨Z507,(R Z1454 u61 61),(R u57 Z2505 57),Z3509⟩,⟨(R u71 Z732 71),(R u1 Z1655 1),(R u50 Z2754 50),Z3783⟩,⟨Z1000,(R u46 (R u6 Z1920 6) 46),Z2858,Z3921⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4080,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 (R u27 Z1232 27) 57),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3328⟩,⟨Z580,(R u32 Z1485 32),(R (R Z2616 u52 52) u59 59),Z3591⟩,⟨(R u65 Z821 65),Z1763,Z2783,Z3824⟩,⟨Z1043,(R u7 Z1973 7),Z2906,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3976,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1097 70),(R Z2061 u112 112),Z3096⟩,⟨⟨Z391,Z4139,Z391,Z391⟩,(R u27 Z1336 27),Z2393,Z3385⟩,⟨(R u46 (R u6 Z642 6) 46),(R u32 (R u27 Z1540 27) 32),(R u100 Z2692 100),Z3663⟩,⟨(R u27 Z900 27),(R u100 Z1842 100),Z2817,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1139 71),Z2183,Z3231⟩,⟨Z474,(R u32 Z1394 32),(R Z2433 u112 112),Z3441⟩,⟨(R u7 Z703 7),(R u32 Z1598 32),Z2733,Z3735⟩,⟨Z954,Z1886,Z2840,Z3897⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4029,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1181 32),(R u100 Z2257 100),Z3301⟩,⟨(R Z526 u91 91),Z1460,(R u121 Z2529 121),Z3517⟩,⟨(R u32 Z751 32),(R u65 Z1676 65),(R u50 Z2759 50),Z3789⟩,⟨Z1013,(R u70 Z1938 70),(R (R Z2880 u52 52) u64 64),Z3929⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4086,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u90 Z1252 90) 121),(R u48 (R u46 Z2331 46) 48),Z3337⟩,⟨Z599,(R u32 Z1497 32),Z2621,Z3613⟩,⟨(R u65 Z832 65),(R u100 Z1775 100),Z2794,Z3828⟩,⟨(R Z1053 u69 69),(R u7 Z1978 7),Z2910,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3980,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1105,(R u57 Z2081 57),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z405 65),Z4156,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u27 Z1346 27) u59 59),Z2398,Z3401⟩,⟨(R u46 (R u6 Z653 6) 46),(R u27 Z1545 27),Z2703,Z3690⟩,⟨(R u27 Z907 27),(R u100 Z1848 100),Z2821,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4010,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1150 71),(R (R Z2193 u44 44) u59 59),(R (R Z3235 u61 61) u64 64)⟩,⟨Z481,(R u90 Z1417 90),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3483⟩,⟨(R u71 Z714 71),(R (R u32 Z1611 32) u64 64),Z2742,Z3760⟩,⟨(R Z975 u52 52),(R Z1900 u69 69),Z2845,Z3903⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4038,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1196,(R u106 (R u100 Z2264 100) 106),(R (R Z3316 u96 96) u112 112)⟩,⟨(R Z552 u44 44),Z1471,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3547⟩,⟨(R (R Z789 u96 96) u112 112),(R Z1687 u105 105),(R u50 Z2766 50),Z3803⟩,⟨(R Z1027 u5 5),(R u70 Z1950 70),(R (R Z2885 u52 52) u64 64),Z3933⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4123,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u90 Z1298 90),(R u46 Z2339 46),Z3352⟩,⟨Z610,(R u90 Z1514 90),(R Z2642 u123 123),Z3617⟩,⟨Z840,Z1784,(R Z2804 u114 114),Z3833⟩,⟨(R u6 Z1065 6),(R u71 Z1999 71),(R u57 Z2928 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3988,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1118 7),(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122),(R u46 Z3178 46)⟩,⟨⟨Z421,Z4160,Z421,Z421⟩,(R u32 (R u27 Z1380 27) 32),Z2420,Z3420⟩,⟨(R u70 Z670 70),Z1550,(R Z2721 u61 61),Z3703⟩,⟨Z925,Z1852,Z2832,Z3880⟩⟩,⟨⟨⟨Z188,Z4014,Z188,Z188⟩,(R u71 Z1156 71),(R (R Z2217 u105 105) u123 123),Z3257⟩,⟨(R u27 Z490 27),(R Z1450 u61 61),(R u57 (R u50 Z2496 50) 57),Z3496⟩,⟨(R u71 Z726 71),(R u1 Z1644 1),(R Z2750 u125 125),Z3776⟩,⟨Z985,Z1905,Z2850,Z3911⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4044,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1214 u96 96),(R u46 Z2281 46),Z3320⟩,⟨Z575,(R Z1480 u125 125),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3575⟩,⟨(R u1 Z798 1),(R u106 Z1724 106),(R u50 Z2771 50),Z3809⟩,⟨Z1035,(R u7 Z1965 7),Z2896,Z3937⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4129,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u90 Z1312 90),Z2382,Z3372⟩,⟨Z618,(R u90 Z1526 90),Z2678,Z3633⟩,⟨(R u50 Z858 50),(R u100 Z1827 100),Z2808,Z3854⟩,⟨(R u6 Z1073 6),(R u71 Z2004 71),Z3052,Z3968⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
