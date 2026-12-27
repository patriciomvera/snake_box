import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s2443416 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473789) (lf 155653) (lf 155653)) (lf 10920724719606218145828) (lf 1477220814650114056) (lf 110621361574202983892762670)) (node (node (lf 1695879) (lf 15435874311) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 16040730831) (lf 141304359002361)) (node (node (lf 10330428900450345598984) (lf 139649252048936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614297257) (lf 696397) (lf 3309863)) (node (node (lf 14966579351) (lf 138555109113976) (lf 14966579351) (lf 14966579351)) (lf 1144019321196298414) (lf 130857454854342) (lf 3473749))) (node (node (node (lf 172037) (lf 10200743941) (lf 172037) (lf 172037)) (lf 1400875) (lf 8560262138234951729288) (lf 62129722499121)) (node (node (lf 3422724115) (lf 12214255633) (lf 3422724115) (lf 3422724115)) (lf 3959873587) (lf 114912791167120) (lf 3482023)) (node (node (lf 50031738740763) (lf 126456320278586) (lf 50031738740763) (lf 50031738740763)) (lf 11584825526706189451290) (lf 8523603999) (lf 3359031)) (node (lf 3422904355) (lf 4765294659) (lf 13355938164705535475786) (lf 3539297))) (node (node (node (lf 1122313) (lf 15435874309) (lf 1122313) (lf 1122313)) (lf 3288703019) (lf 129207314800843) (lf 141303956185305)) (node (node (lf 10268876947) (lf 917521) (lf 10268876947) (lf 10268876947)) (lf 34638307680295) (lf 14564384919) (lf 3260687)) (node (node (lf 4093878299) (lf 14630469716) (lf 4093878299) (lf 4093878299)) (lf 11658900734477227884572) (lf 1144036915530088606) (lf 3473729)) (node (lf 30239321546787) (lf 5704851525) (lf 62129722712109) (lf 3457387))) (node (node (node (lf 1679505) (lf 10200743943) (lf 1679505) (lf 1679505)) (lf 12684992677) (lf 15906480325) (lf 2089087)) (node (node (lf 84023517546408279781031942) (lf 128653061865496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1515577) (lf 6376087627) (lf 3490073)) (node (node (lf 2214846487) (lf 14630649946) (lf 2214846487) (lf 2214846487)) (lf 8523341879) (lf 6644342821) (lf 3375433)) (node (lf 127005338443943) (lf 118210990497987) (lf 1957999) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (lf 10920724719606218129416) (lf 128106595147973) (lf 140203773485263)) (node (node (lf 927837191354318982) (lf 917511) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 14966972615) (lf 3162371)) (node (node (lf 101715094446217) (lf 117659958689846) (lf 101715094446217) (lf 101715094446217)) (lf 16711622809) (lf 1024029) (lf 3424553)) (node (lf 2214846493) (lf 4228358193) (lf 130857387475110) (lf 3424599))) (node (node (node (lf 1220741) (lf 12214255621) (lf 1220741) (lf 1220741)) (lf 58827831861283) (lf 58829979623499) (lf 13577312605488510795824)) (node (node (lf 10134659219) (lf 13422362641) (lf 10134659219) (lf 10134659219)) (lf 3959840787) (lf 1794243) (lf 3178761)) (node (node (lf 102815008792731) (lf 138550948364346) (lf 102815008792731) (lf 102815008792731)) (lf 105015911211163) (lf 69825364451407) (lf 3506487)) (node (lf 11476983971) (lf 6644359235) (lf 13355938164155175485482) (lf 3457381))) (node (node (node (lf 79791760605864921497911300) (lf 917509) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094042157) (lf 1679437) (lf 140754200363224)) (node (node (lf 1237015) (lf 16912449553) (lf 1237015) (lf 1237015)) (lf 11437260579666835947558) (lf 14430036119) (lf 3522835)) (node (node (lf 4093878293) (lf 16643981396) (lf 4093878293) (lf 4093878293)) (lf 139100906021037) (lf 6376005665) (lf 3391811)) (node (lf 56628540153895) (lf 112163408068740) (lf 8389533805) (lf 3342703))) (node (node (node (lf 918828892453732484) (lf 12214255623) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719403) (lf 5436465223) (lf 210015244501054)) (node (node (lf 118209782145171) (lf 139648178307096) (lf 118209782145171) (lf 118209782145171)) (lf 31339772715033) (lf 14967070875) (lf 3244315)) (node (node (lf 4228112407) (lf 128658296356966) (lf 4228112407) (lf 4228112407)) (lf 69823216705583) (lf 195719646969892) (lf 3490121)) (node (lf 127005875298467) (lf 127007486173379) (lf 62129856929839) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (lf 128105521160357) (lf 119310502125705) (lf 1144045712696983758)) (node (node (lf 401425) (lf 16912449543) (lf 401425) (lf 401425)) (lf 3288719401) (lf 1712209) (lf 3227907)) (node (node (lf 7969822186296669536392) (lf 12214730806) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638710399027) (lf 6376087639) (lf 3162411)) (node (lf 88521290514576) (lf 3825606689) (lf 136904835670185) (lf 3391835))) (node (node (node (lf 73735) (lf 13422362629) (lf 73735) (lf 73735)) (lf 102816082649251) (lf 12175328513094859710530) (lf 24831082546)) (node (node (lf 1237139) (lf 14362001425) (lf 1237139) (lf 1237139)) (lf 12617973924) (lf 186922681532436) (lf 3195149)) (node (node (lf 102815008776339) (lf 119860189937736) (lf 102815008776339) (lf 102815008776339)) (lf 104466155389082) (lf 122610245099727) (lf 3440955)) (node (lf 3020202019) (lf 1614019) (lf 130857723322570) (lf 3408231))) (node (node (node (lf 7379454313395251101828) (lf 16912449541) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315365933) (lf 663629) (lf 1153058409375531192)) (node (node (lf 47830836387863) (lf 92369177608216) (lf 47830836387863) (lf 47830836387863)) (lf 105015777091751) (lf 119311441666201) (lf 3277077)) (node (node (lf 10537361557) (lf 126458199326806) (lf 10537361557) (lf 10537361557)) (lf 1135011022429847708) (lf 876643) (lf 3293509)) (node (lf 56628540203047) (lf 56630151028807) (lf 8389501005) (lf 3457393))) (node (node (node (lf 385055) (lf 13422362631) (lf 385055) (lf 385055)) (lf 3154468903) (lf 6375989323) (lf 141304358887647)) (node (node (lf 7896026202252887867526) (lf 11274977320) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8120639529) (lf 745549) (lf 3178789)) (node (node (lf 10805829787) (lf 139653412798566) (lf 10805829787) (lf 10805829787)) (lf 105015911309487) (lf 61029808136231) (lf 3244363)) (node (lf 8486322024707362447494) (lf 8486430125394151096454) (lf 69826572574799) (lf 3506553)))) (node (node (node (node (lf 1597603) (lf 139269) (lf 1597603) (lf 1597603)) (lf 8560081976655523119240) (lf 128107132035209) (lf 1144045712428351662)) (node (node (lf 1450129) (lf 10200743953) (lf 1450129) (lf 1450129)) (lf 7583703085) (lf 7583965257) (lf 3326211)) (node (node (lf 17044376608787) (lf 109963645616186) (lf 17044376608787) (lf 17044376608787)) (lf 94902964506261946789871642) (lf 6376054863) (lf 3391789)) (node (lf 2885984291) (lf 1441185969645944864) (lf 136355079848104) (lf 3440993))) (node (node (node (lf 1122439) (lf 14362001413) (lf 1122439) (lf 1122439)) (lf 837765199746654370) (lf 120410282221763) (lf 25233924152)) (node (node (lf 46731190509587) (lf 15435874321) (lf 46731190509587) (lf 46731190509587)) (lf 103366442385556) (lf 188022327394326) (lf 3326221)) (node (node (lf 837756402579759250) (lf 136352864600136) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107771) (lf 140202699579599) (lf 3350935)) (node (lf 11611185315) (lf 1613893) (lf 1941613) (lf 3539303))) (node (node (node (lf 630829) (lf 139271) (lf 630829) (lf 630829)) (lf 15906218155) (lf 13758980293) (lf 17181941996)) (node (node (lf 47832447049751) (lf 10201235480) (lf 47832447049751) (lf 47832447049751)) (lf 104465954168982) (lf 119311374549144) (lf 3375385)) (node (node (lf 12684861589) (lf 138552827412566) (lf 12684861589) (lf 12684861589)) (lf 4228341791) (lf 6913024067) (lf 3227975)) (node (lf 96218610196643) (lf 56630687948871) (lf 138554371817676) (lf 3359091))) (node (node (node (lf 1433745) (lf 14362001415) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 7449862223) (lf 140754603065566)) (node (node (lf 13745439023113) (lf 128654135607336) (lf 13745439023113) (lf 13745439023113)) (lf 12416639145) (lf 8389353557) (lf 3326245)) (node (node (lf 10671579287) (lf 139653681234026) (lf 10671579287) (lf 10671579287)) (lf 140200551866527) (lf 131407277777095) (lf 3342673)) (node (lf 31338833174565) (lf 44535120453701) (lf 69826438324303) (lf 3375485))))) (node (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (lf 10920688686960707141640) (lf 1477224663142154248) (lf 140203773485287)) (node (node (lf 1433759) (lf 15436144742) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 13893198023) (lf 17249059068)) (node (node (lf 10330428900450345582600) (lf 102266795671606) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136901614297241) (lf 1024085) (lf 3326247)) (node (node (lf 14966841503) (lf 139654620758136) (lf 14966841503) (lf 14966841503)) (lf 1144019321196298398) (lf 130857454854310) (lf 3490133))) (node (node (node (lf 303109) (lf 10201636888) (lf 303109) (lf 303109)) (lf 32438747504683) (lf 8560262142083443769480) (lf 1657386792662171728)) (node (node (lf 1812127763) (lf 12215001142) (lf 1812127763) (lf 1812127763)) (lf 3691405347) (lf 1794263) (lf 3514795)) (node (node (lf 50031738707987) (lf 128655343566906) (lf 50031738707987) (lf 50031738707987)) (lf 11584834533905444192282) (lf 52232909938767) (lf 3408183)) (node (lf 6644129827) (lf 5033730115) (lf 13355938164705535475754) (lf 3375461))) (node (node (node (lf 40134926082057) (lf 15436128358) (lf 40134926082057) (lf 40134926082057)) (lf 3020251173) (lf 129207314768067) (lf 141303956185273)) (node (node (lf 10537312403) (lf 1187952) (lf 10537312403) (lf 10537312403)) (lf 34638307680279) (lf 122610110881991) (lf 3293455)) (node (node (lf 237595) (lf 15435874388) (lf 237595) (lf 237595)) (lf 12685107373) (lf 1144036915261587614) (lf 3506497)) (node (lf 56627600613411) (lf 5704884293) (lf 8389501035) (lf 3539307))) (node (node (node (lf 1417373) (lf 10201653272) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 1062963875027697860) (lf 69826438225983)) (node (node (lf 100615582834835) (lf 10201464856) (lf 100615582834835) (lf 100615582834835)) (lf 3825655849) (lf 6376087579) (lf 3522841)) (node (node (lf 4228128799) (lf 136354072559706) (lf 4228128799) (lf 4228128799)) (lf 8523341871) (lf 7315431461) (lf 3408201)) (node (lf 127005875314855) (lf 127007083520195) (lf 62129856929895) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (lf 128104447402149) (lf 119311039013063) (lf 140203773485231)) (node (node (lf 1187857) (lf 1106032) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 16040714439) (lf 3187075)) (node (node (lf 119309428007061) (lf 119858981978166) (lf 119309428007061) (lf 119309428007061)) (lf 136901614182553) (lf 8389304349) (lf 3457321)) (node (lf 270367) (lf 4228325425) (lf 136904835915977) (lf 3473751))) (node (node (node (lf 1351813) (lf 12214902838) (lf 1351813) (lf 1351813)) (lf 10994520702001000833058) (lf 58829979639883) (lf 1657386792661942320)) (node (node (lf 10403094675) (lf 13422960712) (lf 10403094675) (lf 10403094675)) (lf 12685090981) (lf 1794195) (lf 3211529)) (node (node (lf 120407194837147) (lf 139650460008506) (lf 120407194837147) (lf 120407194837147)) (lf 104466222637226) (lf 69825364451359) (lf 3522871)) (node (lf 93469629776035) (lf 11880144576919061954627) (lf 131407546245323) (lf 3506533))) (node (node (node (lf 110512261243017) (lf 1089648) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 5167996997) (lf 140754200363192)) (node (node (lf 30238247673875) (lf 16912621692) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835947542) (lf 122609976533143) (lf 3178773)) (node (node (lf 237589) (lf 16912449620) (lf 237589) (lf 237589)) (lf 139100906021021) (lf 663585) (lf 3490115)) (node (lf 30239724199971) (lf 1630279) (lf 7584194637) (lf 3375473))) (node (node (node (lf 253969) (lf 12214919222) (lf 253969) (lf 253969)) (lf 3288719399) (lf 6376005711) (lf 1720444884026638398)) (node (node (lf 118209782210711) (lf 100066832859176) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136297) (lf 14698504347) (lf 3277083)) (node (node (lf 6375596055) (lf 15435956326) (lf 6375596055) (lf 6375596055)) (lf 69823216705567) (lf 195720318058532) (lf 3539273)) (node (lf 127005875364007) (lf 127008023044291) (lf 69826572574823) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 57349) (lf 1597575) (lf 1597575)) (lf 128104447385737) (lf 128106595147913) (lf 1144045712696983726)) (node (node (lf 663569) (lf 16912539772) (lf 663569) (lf 663569)) (lf 62125695688745) (lf 7583965263) (lf 3260675)) (node (node (lf 7969822190145161576584) (lf 136351656640566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638710399019) (lf 6376087631) (lf 3195179)) (node (lf 88521156264080) (lf 11806195463340117327904) (lf 136355080093896) (lf 3277149))) (node (node (node (lf 188423) (lf 13422862408) (lf 188423) (lf 188423)) (lf 129204361715875) (lf 12175328519692063703115) (lf 2039929)) (node (node (lf 1269907) (lf 14362484822) (lf 1269907) (lf 1269907)) (lf 12617973908) (lf 1761367) (lf 3244301)) (node (node (lf 120407194820755) (lf 126457259802696) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 140202699612375) (lf 3522875)) (node (lf 3020234789) (lf 13624729795) (lf 130857723322538) (lf 3424615))) (node (node (node (lf 237585) (lf 16912523388) (lf 237585) (lf 237585)) (lf 90673421238059478307651620) (lf 630853) (lf 2072701)) (node (node (lf 47832447000599) (lf 100065759117336) (lf 47832447000599) (lf 47832447000599)) (lf 101717107859607) (lf 136903762043033) (lf 3162391)) (node (node (lf 12684861595) (lf 128657222615126) (lf 12684861595) (lf 12684861595)) (lf 1564735) (lf 811075) (lf 3342661)) (node (lf 88858040197222780681601030) (lf 56630687899719) (lf 8389500973) (lf 3482023))) (node (node (node (lf 647215) (lf 13422878792) (lf 647215) (lf 647215)) (lf 4228243499) (lf 7449731147) (lf 141304358887615)) (node (node (lf 7896026205551422750854) (lf 117659019165736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8120639513) (lf 1024091) (lf 3195173)) (node (node (lf 10805829783) (lf 15704391786) (lf 10805829783) (lf 10805829783)) (lf 105015911309471) (lf 1612349146651181126) (lf 3293515)) (node (lf 8486322024707295297670) (lf 8486466154191170060422) (lf 69826572574767) (lf 3539321)))) (node (node (node (node (lf 873787397950718084) (lf 1187845) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118005452542083208) (lf 8560262142083443769540) (lf 62129856946257)) (node (node (lf 1712273) (lf 10201735192) (lf 1712273) (lf 1712273)) (lf 7583703081) (lf 101553901283135817486237712) (lf 3350935)) (node (node (lf 32437539397651) (lf 12482936890) (lf 32437539397651) (lf 32437539397651)) (lf 11584834534455804051498) (lf 8523604055) (lf 3457325)) (node (lf 3422855203) (lf 1441185969377509408) (lf 1925227) (lf 3473761))) (node (node (node (lf 1237127) (lf 14362386518) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 129206375243971) (lf 25233924152)) (node (node (lf 46731190542357) (lf 15436226662) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 1540282755446259734) (lf 3162383)) (node (node (lf 981871590655615122) (lf 138551887888456) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860077) (lf 140202699579551) (lf 3375425)) (node (lf 11611218085) (lf 4899512387) (lf 7584194667) (lf 3359083))) (node (node (node (lf 9887797121271134814212) (lf 1187847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686309) (lf 15906480331) (lf 140754468831420)) (node (node (lf 84022336846697872777953286) (lf 117657945423896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101167352037526) (lf 136354006220952) (lf 3408153)) (node (node (lf 846764701413228692) (lf 139652339056726) (lf 846764701413228692) (lf 846764701413228692)) (lf 8523341883) (lf 6913024035) (lf 3260743)) (node (lf 100616656707747) (lf 98530627489893313900199942) (lf 138554371817644) (lf 3391859))) (node (node (node (lf 1695889) (lf 14362402902) (lf 1695889) (lf 1695889)) (lf 91277957943850287122169894) (lf 14027448523) (lf 140754603065534)) (node (node (lf 31337759301653) (lf 11275206696) (lf 31337759301653) (lf 31337759301653)) (lf 12416639129) (lf 6107602973) (lf 3162407)) (node (node (lf 12819095707) (lf 16643981424) (lf 12819095707) (lf 12819095707)) (lf 140200551833775) (lf 131407277777063) (lf 3375445)) (node (lf 22542605918217) (lf 40136939708425) (lf 69826438324271) (lf 3391869))))) (node (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (lf 10920724715757726105608) (lf 1477224663142137864) (lf 131407411994831)) (node (node (lf 1695903) (lf 15704342535) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 14966972619) (lf 17249059064)) (node (node (lf 84122774184073) (lf 109963377180726) (lf 84122774184073) (lf 84122774184073)) (lf 12416524441) (lf 696349) (lf 3375401)) (node (node (lf 8191210140627843104918) (lf 139654889193596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1144019321196232862) (lf 127558852591782) (lf 3359063))) (node (node (node (lf 565253) (lf 11274616837) (lf 565253) (lf 565253)) (lf 58827831877675) (lf 8560262142083443753096) (lf 1657386792662171696)) (node (node (lf 3422740499) (lf 12482723857) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 1761475) (lf 3547567)) (node (node (lf 10404224882845128286226) (lf 12483166266) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105016045559963) (lf 69825364451415) (lf 3424567)) (node (lf 11208532131) (lf 6644342851) (lf 13355938164705535279146) (lf 3391845))) (node (node (node (lf 79790579942186610048679940) (lf 15704342533) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234859) (lf 981897982156300482) (lf 141303956054201)) (node (node (lf 10537345173) (lf 16643981329) (lf 10537345173) (lf 10537345173)) (lf 30239992635415) (lf 14967038151) (lf 3326223)) (node (node (lf 4093911069) (lf 15704342612) (lf 4093911069) (lf 4093911069)) (lf 12685107357) (lf 778321) (lf 3522881)) (node (lf 30239724216359) (lf 97926090784102505085681668) (lf 7315742797) (lf 3211631))) (node (node (node (lf 1679517) (lf 11274616839) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 1695823) (lf 210015244632158)) (node (node (lf 100615985504407) (lf 136349643374616) (lf 100615985504407) (lf 100615985504407)) (lf 3825655833) (lf 1558297154224209946) (lf 3162395)) (node (node (lf 2080595991) (lf 138553095848026) (lf 2080595991) (lf 2080595991)) (lf 8523341855) (lf 195720318304324) (lf 3424585)) (node (lf 100617059360931) (lf 127007486189767) (lf 69826572574827) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (lf 128105521160359) (lf 128107132035271) (lf 140203773452495)) (node (node (lf 139273) (lf 16643981319) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 16040845519) (lf 3195139)) (node (node (lf 6789122479188201341064) (lf 126456051843126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116994424628641944) (lf 12839492371139302883356) (lf 3506473)) (node (lf 270365) (lf 4228259873) (lf 136904835915945) (lf 3490135))) (node (node (node (lf 1613957) (lf 12482723845) (lf 1613957) (lf 1613957)) (lf 10994736874783114616866) (lf 58829979607107) (lf 1657386792527724592)) (node (node (lf 1220755) (lf 688145) (lf 1220755) (lf 1220755)) (lf 12685090965) (lf 119861130313874) (lf 3227913)) (node (node (lf 102814874558611) (lf 13422461000) (lf 102814874558611) (lf 102814874558611)) (lf 104466222637210) (lf 69825364418639) (lf 3178809)) (node (lf 1351717) (lf 13356277955) (lf 131407546245291) (lf 3539301))) (node (node (node (lf 6198790635083801870468) (lf 16643981317) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094009381) (lf 7315497035) (lf 140754200232120)) (node (node (lf 47830433718291) (lf 17046683665) (lf 47830433718291) (lf 47830433718291)) (lf 11437233557518980268054) (lf 999917878962077846) (lf 3195157)) (node (node (lf 499741) (lf 17046683732) (lf 499741) (lf 499741)) (lf 16980091053) (lf 193520355377184) (lf 3178821)) (node (lf 56628003266595) (lf 47833655337027) (lf 7584194605) (lf 3408241))) (node (node (node (lf 385041) (lf 12482723847) (lf 385041) (lf 385041)) (lf 4228259887) (lf 7449747535) (lf 1720444884026638398)) (node (node (lf 6715326495144419672198) (lf 102265856147496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279136281) (lf 122060489179290) (lf 3490079)) (node (node (lf 6375858207) (lf 136354877866086) (lf 6375858207) (lf 6375858207)) (lf 69823216672815) (lf 1892455) (lf 3162443)) (node (lf 6715398561535624495238) (lf 127008023109831) (lf 62129856897103) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 1105925) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 128107668906181) (lf 1076488969238724782)) (node (node (lf 1187977) (lf 17046683655) (lf 1187977) (lf 1187977)) (lf 7583703087) (lf 62127843418185) (lf 3293443)) (node (node (lf 7969822190145161560200) (lf 138550679928886) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064487979) (lf 8523604059) (lf 3260715)) (node (lf 1335331) (lf 1441185969646010416) (lf 136355080093864) (lf 3318163))) (node (node (node (lf 319495) (lf 688133) (lf 319495) (lf 319495)) (lf 129205167055019) (lf 120410416455883) (lf 3080313)) (node (node (lf 1220629) (lf 14630469649) (lf 1220629) (lf 1220629)) (lf 12349374612) (lf 188022797295686) (lf 3260685)) (node (node (lf 120409073901723) (lf 128656283091016) (lf 120409073901723) (lf 120409073901723)) (lf 4094124077) (lf 140202699612367) (lf 3195197)) (node (lf 10773096719422698307588) (lf 1630403) (lf 129758144315562) (lf 3457383))) (node (node (node (lf 368657) (lf 17046683653) (lf 368657) (lf 368657)) (lf 11611234469) (lf 893005) (lf 208915598770236)) (node (node (lf 47830836371475) (lf 102264782405656) (lf 47830836371475) (lf 47830836371475)) (lf 105015642742935) (lf 136903761928345) (lf 3211543)) (node (node (lf 10805813397) (lf 14362214486) (lf 10805813397) (lf 10805813397)) (lf 4228341815) (lf 811043) (lf 3162439)) (node (lf 88859811084653856798556166) (lf 47834057990211) (lf 139104127639757) (lf 3506545))) (node (node (node (lf 9961593105864873607174) (lf 688135) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 6375989319) (lf 141304358756543)) (node (node (lf 1253401) (lf 119858042454056) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 745501) (lf 3227941)) (node (node (lf 12819112095) (lf 136355146301546) (lf 12819112095) (lf 12819112095)) (lf 140200551866551) (lf 1612349146651181094) (lf 3342667)) (node (lf 1384489) (lf 8486466157489704943750) (lf 69826438324327) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 1089553) (lf 1089541) (lf 1089541)) (lf 8560118009301034123400) (lf 7969930299079227113608) (lf 62129856946225)) (node (node (lf 1204243) (lf 11274616849) (lf 1204243) (lf 1204243)) (lf 97318457409680) (lf 114912858317001) (lf 3416479)) (node (node (lf 50031738724379) (lf 117660227125306) (lf 50031738724379) (lf 50031738724379)) (lf 11584834534455804051482) (lf 6376054815) (lf 3522861)) (node (lf 2886000675) (lf 1441184869865881632) (lf 61030211084363) (lf 3490145))) (node (node (node (lf 1368199) (lf 14630469637) (lf 1368199) (lf 1368199)) (lf 1053944579064430763) (lf 129207314784459) (lf 25233924152)) (node (node (lf 10182728842672787832836) (lf 15704342545) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 31339772796951) (lf 14967054551) (lf 3211535)) (node (node (lf 981886983818403986) (lf 139651399532616) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107757) (lf 1144036915530088654) (lf 3408193)) (node (lf 774711505958748292) (lf 5704818755) (lf 68727060930667) (lf 3391851))) (node (node (node (lf 1286289) (lf 1105937) (lf 1286289) (lf 1286289)) (lf 12685025453) (lf 14027432133) (lf 17181941948)) (node (node (lf 84023517438318590189256710) (lf 119856968712216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 855785096552431766) (lf 1117012018962432152) (lf 3424537)) (node (node (lf 1302559) (lf 126458467762266) (lf 1302559) (lf 1302559)) (lf 4228309039) (lf 7181459523) (lf 3293511)) (node (lf 127004935774371) (lf 98531217785703672605851654) (lf 130307833036972) (lf 3424627))) (node (node (node (lf 1302663) (lf 14630469639) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 14027448519) (lf 140754602934462)) (node (node (lf 10330428900450345598996) (lf 136350717116456) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16711622839) (lf 8389353549) (lf 3211559)) (node (node (lf 14966579355) (lf 16912449648) (lf 14966579355) (lf 14966579355)) (lf 140200551833759) (lf 128108608413863) (lf 3391829)) (node (lf 26940786663433) (lf 44535120453641) (lf 69826438291535) (lf 3416479))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920724719606218145800) (lf 119310502125765) (lf 131407411994799)) (node (node (lf 1695919) (lf 15704580202) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 16040714443) (lf 17249042680)) (node (node (lf 119307280507029) (lf 12214501430) (lf 119307280507029) (lf 119307280507029)) (lf 16711622825) (lf 1024077) (lf 3408169)) (node (lf 1318945) (lf 1144019320927797406) (lf 1071984270166769830) (lf 3408215))) (node (node (node (lf 1122437) (lf 11275378728) (lf 1122437) (lf 1122437)) (lf 58827831894059) (lf 1663051) (lf 13577312605488510795824)) (node (node (lf 10109040946669330530323) (lf 12483436602) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3959840803) (lf 1761427) (lf 3383707)) (node (node (lf 10404368998033204142098) (lf 136351925076026) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399583387) (lf 52232909938719) (lf 3473719)) (node (lf 11476967587) (lf 5033746499) (lf 13355929156955920744490) (lf 3424613))) (node (node (node (lf 79791760533807327459983364) (lf 15704563818) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703013) (lf 1053955576194228418) (lf 136904835801273)) (node (node (lf 702645114753925252) (lf 16644186232) (lf 702645114753925252) (lf 702645114753925252)) (lf 34638307581975) (lf 14967038103) (lf 3424531)) (node (node (lf 270365) (lf 917588) (lf 270365) (lf 270365)) (lf 16980091067) (lf 778273) (lf 3547567)) (node (lf 56628003282983) (lf 109964384813188) (lf 7315742765) (lf 3285391))) (node (node (node (lf 1679533) (lf 11275395112) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 5436465227) (lf 210015244632126)) (node (node (lf 118209782161559) (lf 138548666662936) (lf 118209782161559) (lf 118209782161559)) (lf 8120639543) (lf 14967070923) (lf 3195163)) (node (node (lf 4228112411) (lf 139652607492186) (lf 4228112411) (lf 4228112411)) (lf 69823216705591) (lf 195720318304292) (lf 3457353)) (node (lf 127005338427555) (lf 127008023060679) (lf 62129856929871) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 128104447402121) (lf 128107668906183) (lf 140203773452463)) (node (node (lf 270353) (lf 16644104312) (lf 270353) (lf 270353)) (lf 1450033) (lf 8781650092566125297862) (lf 3219847)) (node (node (lf 7969714099905612644488) (lf 128655075131446) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 1826911) (lf 3522857)) (node (lf 270361) (lf 4094107681) (lf 128108608430249) (lf 3539287))) (node (node (node (lf 1105927) (lf 12483338298) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 12175256455500821782594) (lf 811059)) (node (node (lf 10403111059) (lf 1187924) (lf 10403111059) (lf 10403111059)) (lf 12684927125) (lf 5704818709) (lf 3178765)) (node (node (lf 120409073885339) (lf 117661166649416) (lf 120409073885339) (lf 120409073885339)) (lf 103366643761306) (lf 69825364418591) (lf 3391803)) (node (lf 2751766563) (lf 13624713411) (lf 130307900137643) (lf 3359079))) (node (node (node (lf 7379382255801213173892) (lf 16644087928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315234853) (lf 5436448837) (lf 136904768684216)) (node (node (lf 30238650343447) (lf 17046839422) (lf 30238650343447) (lf 30238650343447)) (lf 11437260579666835849238) (lf 136903762043081) (lf 3227925)) (node (node (lf 10805813403) (lf 119861129461846) (lf 10805813403) (lf 10805813403)) (lf 16980091037) (lf 843875) (lf 3260741)) (node (lf 56628540137507) (lf 47834058006599) (lf 68727060930605) (lf 3441009))) (node (node (node (lf 647185) (lf 12483354682) (lf 647185) (lf 647185)) (lf 7449485359) (lf 5302214727) (lf 1720444884026638398)) (node (node (lf 7895918115861830975622) (lf 109962437656616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3825541145) (lf 745557) (lf 3522847)) (node (node (lf 86441664369572614550798358) (lf 138553901154406) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216672799) (lf 61029808365607) (lf 3195211)) (node (lf 8486285992611741450374) (lf 7896134315035445444742) (lf 62129856897071) (lf 3473785)))) (node (node (node (node (lf 1597587) (lf 1089543) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 128106595131529) (lf 1144045712696787118)) (node (node (lf 1319057) (lf 17046757502) (lf 1319057) (lf 1319057)) (lf 3288703017) (lf 7583965261) (lf 3318163)) (node (node (lf 1269787) (lf 139650191573046) (lf 1269787) (lf 1269787)) (lf 34638576115755) (lf 6376087583) (lf 3309867)) (node (lf 2617548835) (lf 1441185969646010400) (lf 128108541313192) (lf 3375457))) (node (node (node (lf 581639) (lf 1089620) (lf 581639) (lf 581639)) (lf 129205167022243) (lf 129206509478091) (lf 25233924152)) (node (node (lf 46730922074131) (lf 14630920282) (lf 46730922074131) (lf 46730922074131)) (lf 12617810068) (lf 188022797295638) (lf 3293453)) (node (node (lf 120409073868947) (lf 13422690376) (lf 120409073868947) (lf 120409073868947)) (lf 4094124061) (lf 140202699612319) (lf 3277117)) (node (lf 11342749859) (lf 1663171) (lf 130857655943338) (lf 3506535))) (node (node (node (lf 630801) (lf 17046741118) (lf 630801) (lf 630801)) (lf 12684992683) (lf 14027432139) (lf 141304224653501)) (node (node (lf 47832446984211) (lf 109961363914776) (lf 47832446984211) (lf 47832446984211)) (lf 104465954168998) (lf 136354006221000) (lf 3277079)) (node (node (lf 12684894365) (lf 136353804124246) (lf 12684894365) (lf 12684894365)) (lf 4228341807) (lf 7181492323) (lf 3211591)) (node (lf 88859811120685952352403462) (lf 56630687883331) (lf 139104127639725) (lf 3539313))) (node (node (node (lf 1302673) (lf 1106004) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 7449731143) (lf 140203773386943)) (node (node (lf 18143619768341) (lf 126455112319016) (lf 18143619768341) (lf 18143619768341)) (lf 11511308765289750265880) (lf 6107603021) (lf 3309861)) (node (node (lf 14966595743) (lf 138554169589866) (lf 14966595743) (lf 14966595743)) (lf 140200551866543) (lf 1612345298024710182) (lf 3211601)) (node (lf 26940786663461) (lf 1646665) (lf 61030076833839) (lf 3219847)))) (node (node (node (node (lf 73733) (lf 1187973) (lf 73733) (lf 73733)) (lf 8560118009301034107016) (lf 8560226109437932765320) (lf 62129856716849)) (node (node (lf 1543675923) (lf 11275477032) (lf 1543675923) (lf 1543675923)) (lf 97318323159184) (lf 114912791199888) (lf 3449251)) (node (node (lf 32437673615379) (lf 119859250413626) (lf 32437673615379) (lf 32437673615379)) (lf 11584834534455803985946) (lf 8523604047) (lf 3457327)) (node (lf 3422871587) (lf 1597507) (lf 59930565173291) (lf 3514795))) (node (node (node (lf 1630343) (lf 14630821978) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 129206509461699) (lf 25233924152)) (node (node (lf 10182981046450943836164) (lf 15704662122) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 31339772698647) (lf 14564384967) (lf 3244303)) (node (node (lf 1286173) (lf 14362001492) (lf 1286173) (lf 1286173)) (lf 8389107741) (lf 1004422578034032798) (lf 3440961)) (node (lf 1368103) (lf 5167980613) (lf 62129722712141) (lf 3441003))) (node (node (node (lf 1417361) (lf 1187975) (lf 1417361) (lf 1417361)) (lf 15906250925) (lf 15906513101) (lf 16980476092)) (node (node (lf 84023517546404981246148614) (lf 126454038577176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 104465886920854) (lf 1794139) (lf 3473689)) (node (node (lf 2214846491) (lf 128657491050586) (lf 2214846491) (lf 2214846491)) (lf 4228309023) (lf 7315677253) (lf 3342663)) (node (lf 100617059377319) (lf 98531217821735768159698950) (lf 138554371571884) (lf 3473779))) (node (node (node (lf 1433735) (lf 14630838362) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 14966989007) (lf 140203706269886)) (node (node (lf 10330428896601853558792) (lf 138549740404776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101717107875993) (lf 8389353501) (lf 3227943)) (node (node (lf 12819095703) (lf 17046683760) (lf 12819095703) (lf 12819095703)) (lf 860289795624386718) (lf 131407143297191) (lf 3424597)) (node (lf 26940786647049) (lf 1477224663142154308) (lf 69826438291503) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23aa4c3c2e10561 0xb9c31e498985e2 0x262e0db82b48c7b 0x6a4c6c1dd0b09) (w 0x16c24c7c4a5094e 0x201c3f34991875e 0x264e31886370fb2 0x1d24cac69f0ffd)) (q (w 0x1fdc35e49978d7a 0x266600380750d1a 0x199a4cdc1cf03a2 0x1754034499d86ce) (w 0x1f9c31a499f8bae 0x268e3c289a18d4e 0x1f9c4d2c8070e41 0x1aba4d3c63b0592))) (q (q (w 0x16c34489a98fea 0x1a2400349ab800e 0x26be2f18574935b 0x1ac602d868f0d61) (w 0x116c03446bd8d7a 0x26c62d985b704ca 0x6a4d9c34b133d 0xb224dac4ab0952)) (q (w 0x34c16549b78392 0x26ee35087a89373 0x1f4c3da49bd8aca 0x15d44e0c727137f) (w 0x35c4cd49c38592 0x1ff43f449c581b2 0x116c32c49c78f4a 0x272e0df81aa9393)))) (q (q (q (w 0x2224e6c5510b51 0x201c3dd49cf8516 0x16824e8c7f90f77 0x16124e9c5510b86) (w 0x168a4eac1dd0b1a 0x16da4ebc5510b76 0x122c04449d9846e 0x122c4e749db8c1e)) (q (w 0x1a342a98006939f 0x153c2b349dd8d1e 0x27861e0856893bf 0x1c524f1c8070f5d) (w 0x161238ac6eb0f8e 0x279e1f389e58b16 0x12d24f4c2fd05b5 0x1f943ac49eb87b2))) (q (q (w 0x27b61f385848eb3 0x1e244f7c7ed1015 0x12d423c857293e3 0x1fbc31f49f387b2) (w 0x1da24fac7670d42 0x27e620089f78d46 0x27ee35387e70c7d 0x1fba37fc7e50dfd)) (q (w 0x27fe3b389fd8fa6 0x1e94500c54f0ad1 0x8c31d87e90d3a 0x1fb43e74a03804a) (w 0x278c3f34a058fd6 0x28264038804940f 0x18fc3338a0b8fce 0x193a507c5eb141b))))) (q (q (q (q (w 0x28243b04a11860e 0x12642f584050cce 0x28563fe877c9427 0x12c43d487d30f01) (w 0x28663ec8630942f 0x15a43d18a1b8d4e 0x1e0a50ec0250046 0xbe416d47838d46)) (q (w 0x28865058638943f 0x1c2a511c5e10b05 0x145433449fd93fa 0x28762a78a1c944b) (w 0x1e942ba869d0f61 0x9401084b0944f 0x28ae3fe87fa9453 0x8144124a2d8fd2))) (q (q (w 0x28c6350870a945f 0x2102519c2fd05b1 0x100441283d303c6 0x1a9c3e58624946b) (w 0xd1c1964a37900a 0x1a9c40286689473 0x28f62f886649477 0x28fe25a84770cc9)) (q (w 0x290631c8a0b0cd1 0x1b9a521c5c913bd 0x12c441a46e78fee 0x1df4522c0250042) (w 0x11e43334a478d3a 0x16445084a498cd2 0x1a7c3f586369497 0x1fb439f4a4d8e7e)))) (q (q (q (w 0x1fd43724a4f8fd6 0x294634f87ea8dcb 0x1c84529c8070e75 0x27be4f7866694ab) (w 0x1fc452bc79f0dc1 0x1e9252cc6390206 0x29763b18a5b8ffa 0x7c20284991091)) (q (w 0x28843324a5f804a 0x1a8c3f8863894c3 0x28ba532c6e114c7 0x28be011801f0b22) (w 0x1932533c46d0cc9 0xa1c0444a6985fa 0x29b6504879694d7 0x2962537c1e3143d))) (q (q (w 0x201252cc021003e 0x29ce3338a719342 0x160252cc2f314b1 0x63c52c4a7587ce) (w 0x29de306867894b3 0x296c3834a798a72 0x29f628d866894f7 0x20c253fc3750659)) (q (w 0x192c5178205146a 0x7c4f482fd037e 0x160a102c0250046 0xf4c25a4a3583c6) (w 0x153c2f585749503 0x2a1628188349507 0xf4c543c54f0aed 0x78c2c888411062)))))) (q (q (q (q (q (w 0x153c2b94a89837e 0x2142546c5eb1517 0x1eda547c681150a 0x27e654483d313f2) (w 0x192c42085911062 0xbbc41289e903c6 0x2a261708025003e 0x280601280231401)) (q (w 0x18d43f4869d0f4a 0x147c3364a919082 0x2a5650b89e09527 0x263e42081e9131d) (w 0x2a5e0c182870709 0x1c2254cca090f45 0x17f433247098fda 0x1c3e352870e9537))) (q (q (w 0x20f253dca7b1401 0x2a7e2778a9d8946 0x20d2550c2fd0c9d 0x101254fc839153e) (w 0x28cc4144aa38932 0x1d8c52f4aa586c2 0x2a961a98aa4954f 0x284e012801f1425)) (q (w 0x1012554c2e10c99 0x28044204a5d94ba 0x214419c882c9557 0x29f442a868106ea) (w 0x20145198353072e 0x1a7c39f86d90d4e 0x7c01081030dba 0x2802556c829031e)))) (q (q (q (w 0x1d9c1024aaf8f52 0x40c36f86a10e16 0x2ab40c78021003e 0x2a7c06988290192) (w 0x1ebc4038760840b 0x20c44fc88408dbf 0x9400f8a4b0b1a 0x1a9c3bd8a448e17)) (q (w 0x21544fcca7d100a 0xd4c54288510d02 0x12642a64a459466 0x8145228a88950b) (w 0x2a7c06988290192 0xe6c30f854c840b 0x1a6c3624a458cda 0x145454e469b80ea))) (q (q (w 0x9400f8aa28d8b 0x299e2358a669513 0x8161028a591099 0x195252cc1e31521) (w 0x2a7619c8a918b92 0x155c54fc3d30ae5 0x1cd63fb87349547 0x210252cca59143d)) (q (w 0x1a844064a7b94f6 0x28042f587a90cce 0x28ba556c58d1082 0x1e8a517c58b14f6) (w 0x289c5004a7b93c6 0x2104163854f0bd6 0x19a2513c58d155a 0x1c1435388050d8a))))) (q (q (q (q (w 0x289c412829b0412 0x8c00f83611092 0x2124509898e8d8b 0xd4c0df8a2f1062) (w 0x1b144148a3313d2 0x193c0648815003a 0x814410830909a6 0xa6c10446c59072)) (q (w 0x284e5478854931f 0xc24269864d0d8a 0x1b1641c82051042 0x284c0648aa513f1) (w 0x1c1a362c6c513f3 0x1a745534a13948e 0x20d44188a290efa 0x1b143268a2789aa))) (q (q (w 0x1b1610288210612 0x2aba517c8070f09 0x2a3e51487810d42 0x12d2552c7ed0f11) (w 0x146c53e8aa793e2 0x19a2557c3d3155b 0x1b144264ab186c2 0x2ace28d8ab08d8b)) (q (w 0x20e255ac5b90c51 0x208432784d313f2 0x287442049f9840a 0xaf417188250b1a) (w 0x28762c58aaa857b 0x1da450e8a5f1061 0x1c3434e86a30f4a 0x212414d82030e0e)))) (q (q (q (w 0x6fc345872d05ee 0x20a406f89e90da6 0x7c0008813057a 0x27e410280c90046) (w 0x642686c505c2 0xf4c5008a7b0aed 0x292c42088310a9e 0xafc17188250b1a)) (q (w 0xaf6320870a81bf 0x209414d8a130405 0x27a40df8849057a 0x8c00f80df1052) (w 0xb844fc86410192 0x6362884d0002 0x1fe206fc4d30c9d 0x1e1425a42039412))) (q (q (w 0x289c55442bd8d4e 0xb6a17bc2051042 0x417b470b837e 0x192a000c84d0d8a) (w 0xc2432642f78612 0x1cb60df85828d8b 0x1fa23b4c3610ccd 0x204e0008639148e)) (q (w 0x16224fcc36714f9 0x7a416d4a138796 0x291e0df8588944f 0x1d9a52fc2f11049) (w 0x29c433447678fa6 0x1a743f486349553 0x12c455cc77d156f 0xb9c52c88289577))))))) (q (q (q (q (q (q (w 0x296600088130192 0xb6a55ccab91451 0x296452f4abd83b6 0x86a409c0011026) (w 0x2ae441a41d983b2 0x297e4e3863494b3 0x161255cc3e50b01 0x78c10e4abf83ce)) (q (w 0x69416982b49583 0xebc22c83c885a7 0x1db63fa876c875f 0x1fea335c35b0cd5) (w 0x1a2c4d64ac3956e 0xf2c1dc841e935b 0x1592562c4b50962 0xf042b24a17942e))) (q (q (w 0x163c17a889e958f 0x8740f188a29593 0x2b36357805a9597 0x2b1a567c58f0b01) (w 0x63c07e4ad18b76 0x17840df857495a7 0x7cc00c83f495ab 0x2b66183821e95af)) (q (w 0x22c06580cf1335 0x197256dc85b1036 0xbe44514add868e 0x26864d087ae95bf) (w 0x22ac570c3c1115d 0x2b9656388ae95c7 0x2b9e0c5835f0735 0x16a42d1844d085d)))) (q (q (q (w 0x107c1808ad6889b 0x133c2c88219043e 0x25403d807910be 0x15b4571809b0132) (w 0x2dc07f4ad78772 0x1d440038049078a 0x1a5c56d86890d56 0x226c451868b0d1e)) (q (w 0xbe437886f30dee 0x85417081b5060a 0x113c1fc8469048e 0x18940df81970742) (w 0x1b842ba85730c46 0x1a7c35187af0f9e 0x1f9c3f587f10d4e 0x159456b88c70c6a))) (q (q (w 0x206c04c80950116 0x7d43d281ad10b6 0x154446185bb0bc6 0x91c1ce43f9917e) (w 0x34c25c468f849a 0x16c4d486fa8d2f 0x26a61e584b88ea3 0x13742c78ad7883e)) (q (w 0x18cc04d809501ea 0x7744da44dd9166 0x25442f881f042a 0x144445b83050132) (w 0x22cc26e889b096e 0x934123839489bb 0x87c2c784d6936b 0x1d256dc099012a))))) (q (q (q (q (w 0xc1456d46bd8d7a 0x1374069889b0c66 0x18d43f386a70f0a 0x22ec45981ad0772) (w 0x2b6e57288aa89bb 0x2542c783e7083d 0x1fdc3464ae58136 0x13745728ada8d1b)) (q (w 0xee445d87a50aa2 0xd4c16f44dd8ac6 0x78c17c821495cb 0x26404a84dd1146) (w 0xfe445d81ad117e 0x2ba62dd88c289bb 0x1592575c5510aca 0x2bbe2a88aed8b76))) (q (q (w 0x2baa578c5e10b01 0x137626e88bf0f4a 0x2bce16489ef0e49 0x2bd61e5841f09b1) (w 0x2b62571c4cf15c5 0x22ec26e88c70b1a 0x6b404c809507f2 0x137632c88ca87f3)) (q (w 0xe1456cc6810cb1 0x2bde03c8077068e 0x18c257cc3330561 0xd1c4538afb8542) (w 0x2543238ad695fb 0xa943184ad78136 0x31c15a82fd1146 0x1a2c3448007013a)))) (q (q (q (w 0xef4282805b0d5e 0x22ac26a88af0786 0x22c02e881f15c2 0x22fc2a8885b1036) (w 0x6bc0d987db035a 0x195257fc3f9113e 0x2d415a4b018b86 0x22fa582c4b11607)) (q (w 0x201c36c4aeb95d6 0x2bfc5754b078e42 0x7fc0814aeb8f4a 0x1a8c39f86e1073a) (w 0x18fc3f587f10d3e 0x159257fc2f5031e 0x2c262a885c50786 0xac41998b0315fd))) (q (q (w 0xccc57f4b0b835a 0x2bac58588c695ff 0x2c12585c3f9113e 0x134445588af0782) (w 0x1df40d68b0b1136 0x2b6e2688ada9617 0x382586c2e10c7d 0x7fc34581010da6)) (q (w 0xe5c1ce86af06b2 0x229c0c782bb00b6 0xd1c18680b70176 0x1b8415b833315fe) (w 0x1fc434f86a30e7e 0x206c0458b0d0fd6 0x2c2444d82e110b6 0x6cc4598b0b115e)))))) (q (q (q (q (q (w 0x231c1fc889f035a 0x1a8e45f87a515d6 0x31a370c5b90cbd 0x17440f86a3015a) (w 0x1fae28188ca8d47 0x2862351c8af0d46 0xd1c4538a198542 0x232c3f386a70cbe)) (q (w 0x228c2dc85c3161a 0x2c2c35182fb15b6 0x1e9445f85511166 0x228a351caeb118e) (w 0x42c17d82b715fa 0x229c154863095b7 0xac41de8347000e 0x1a2c3448adb160a))) (q (q (w 0x1414465805b0d5e 0x216c40d808b0a06 0x12cc0d684db0aa2 0x22fc4578b09115e) (w 0x6cc3ed87a50efa 0x1a8c1fc889f035e 0xd5416543f995d6 0xf34200468981a6)) (q (w 0x17d42ba468b8776 0x2540f182148d47 0xf4c2bb477d8132 0x2ade55b83f895b7) (w 0x188a575c4990c59 0xbf41584afd8932 0x26564ca87a695ff 0x163446189af1175)))) (q (q (q (w 0x25410a821f037e 0x7dc3124b058132 0x2c3615082ca9617 0x10c20284991185) (w 0x1d8c2678ae31156 0xc2444d8307113e 0xfe434e8ab7118e 0x15944ca8b00961f)) (q (w 0x154419983471196 0x22aa588c8bf15d2 0x2b5c589c29b15d6 0xadc58883b91186) (w 0x22cc0698ad3016a 0x1e1c36d81ad161e 0x227c57482e10f9a 0x226c17e88a3060e))) (q (q (w 0x22fc1fc869d0612 0x161256bcab7118e 0x2b8c45584010796 0x72445988bb099e) (w 0xb2406981bf03f6 0x229c1aa82a10596 0x227c451889b15ae 0x191c18382fd0612)) (q (w 0x1a743b1872305c2 0x7ee55b88c707f2 0x40a56bc1ad0569 0x63c0218ae385de) (w 0x133c26988ab1136 0x40c0ff839295d3 0xb641a9818f05de 0x34c15888a30666))))) (q (q (q (q (w 0x6b41778ad30192 0x2b5c05a8ae91166 0x2bdc1a841ff913e 0x228c15885b905b2) (w 0x1f643d48afb0aca 0x1dec3c086a70d42 0x22bc45583c10962 0x7fc44d84d5020e)) (q (w 0x1744538ad7016a 0x15440d68b0500be 0x232c28188ae83ff 0x7fc15883470d43) (w 0x1ec455b88c703f6 0xfe434e86db0e7a 0x19920fdc8bf035a 0x1e9c2b341ff8a36))) (q (q (w 0x17940ff43f98d3e 0x1f662fa85728f53 0x201435387a30acd 0x1a96352874495a7) (w 0xe5a3a2c2f30c75 0x2ba61ad8ad7831e 0x159a57bc35b1449 0x1e942b34b058aa2)) (q (w 0x1a7631c87e90d3a 0x16123d2c18f1509 0x7a42c44a8583d2 0x2c4652f8566961f) (w 0x25417082ed1595 0x1db43574acb8132 0x192a357c05b085e 0xccc32f4b15860e)))) (q (q (q (w 0x15441e08a94962f 0x2c6e18082da9633 0x2c7628785e10cf1 0x228a58fc3530cd1) (w 0x2c644574b2181a6 0x2c6645588bf03f6 0x1a7c3bd87891589 0x254402880b0d4e)) (q (w 0x12ac09c46a78136 0x2b162f286648f13 0x233c28d86a71186 0x1a9e58c88af117e) (w 0x26404a83011581 0x232c2ee86589633 0x18402f8b238a06 0x1a043504b25915e))) (q (q (w 0x1a9e3538b25164f 0x22bc35386411645 0x1892353c06100be 0x298c3c64b238536) (w 0x2c40774a63896e 0x12da592c07710be 0x2cc09d4b2981a6 0x2cb605a82b29657)) (q (w 0x1072597ca2f0fcd 0xa6c1034b318796 0x2cd6089889a9667 0x1f6a596c3331659) (w 0x1ca259bc7870ffa 0x15d259cc78d0f3e 0x1eca59dc54f039e 0x2cfe4058b3d8fda)))))))) (q (q (q (q (q (q (q (w 0x202c392c7ed0e49 0x2d0e0e485749683 0xf9c2c584cf0845 0x19925a2c09b012a) (w 0x1a7e3d9869f1016 0x19925a3c5eb0cc9 0x134c3624b4994e2 0x2d361dc841c9697)) (q (w 0xd4c31285e10cf5 0x178c2ab8572969f 0x2d4e2c6889e96a3 0x39c5aac3030225) (w 0x28ca5abc097012a 0x17ac5a44b598192 0x2d762e488c296b7 0x20145afc8070f95))) (q (q (w 0x15d25b0c623100b 0x32425b4b638c5e 0x27464e885a296cb 0x22aa5b3c5bb0acd) (w 0x1e7c3ce4b69883a 0xbd4565889e8f3b 0x1f4c3da85729597 0xf4c3dac4b50f16)) (q (w 0x1afe35f807496d7 0x2db616589c50591 0x22fc2dd8ab71609 0x5400c84ac956f) (w 0x2dbe59c82ca960b 0x34c1728b2906c2 0x2dce553866496e3 0x2a2a5bac5eb07a6)))) (q (q (q (w 0xd6c3334b7787a6 0xf4c24c83fe96f3 0x1f463e987d096f7 0x1d025bec3cb0969) (w 0xd1c1bf4b7f8fa2 0x27ee4fd87ae9703 0xffa5c1c9bf0f15 0x19e25c2c4990782)) (q (w 0x187c1cd4b878c06 0x2e2e2e486229713 0x28361b082e71419 0x1d92395c7470e55) (w 0x1fb436e47658fda 0x1e7c40786648dbb 0x1fb43d34b8d8f1a 0x1dfe3f6877e8f4f))) (q (q (w 0x2541e583d316d1 0xa6c3164b698136 0x19e25c8c5b9171f 0x6b44ef4b938d02) (w 0x2e5e0d682b0972b 0x19fa5ccc37505bd 0x1f1c36b4b9b86a6 0x2e7603a80db0d82)) (q (w 0x12d25cfc6870cf1 0x15925d0c631166e 0x1f7a53dc57314f6 0x1fd435d49bd937a) (w 0x2bec59b8b288d77 0x153c2a8896895f7 0x13b41db8446966f 0x2e9644780889747))))) (q (q (q (q (w 0x2e9e1be853b0cf9 0xf044dec9bd0c61 0x29ae01e8a6a9753 0x270a50cc8071431) (w 0x1f6c31849c38aae 0x2eae39187db8ffa 0xb225d6c34f0cb9 0x2ec61508baf86aa)) (q (w 0xce44914bb385c6 0xac40ac80c6976b 0x16f43114bb7856a 0xe125dcc4990bc6) (w 0x11a425a4bbb8306 0x2caa5dec5190a9a 0x2cae195832f06e6 0x26724f7c9ef0f65))) (q (q (w 0x14bc3344b6196c2 0x294c3c24bbf86de 0xb940c78b29072e 0xe0c041838094a7) (w 0x19403185dc8703 0x2f060f482de8707 0x2f0e15083670639 0x1ece3f687b30ae9)) (q (w 0x1d525e2c1e305ad 0x19c2ed47558fea 0x1aec35445d98bb2 0x54c4d845db80ea) (w 0x1f324d8c3310656 0x2f1e31286551456 0x251a5e4c54f0ae9 0x2d7c3d74bcb8b92)))) (q (q (q (w 0x2d7e2e48bc68f5f 0x2f3614781bf0429 0x159c3128575035a 0x2f462de8944979f) (w 0x2d225e9c2370655 0x17d43324bd58a2a 0x19425ecc51517af 0x2d22328c591099e)) (q (w 0x178433f4b498a36 0x2f76301867e97b7 0x19525efc2550655 0x19525f0c7fd0ff6) (w 0x27c45944be38406 0x2f9e0df821697cb 0x44a5f4c0d311b1 0x16025f5c04b09aa))) (q (q (w 0xcaa5f6c5e10796 0x12c0864bef8352 0x2fce2dd894497e3 0xb225fac2350655) (w 0x1a5fbc26d04d6 0x28ac3c3468d8d1a 0x2fee147821e97f3 0x2a425fec4f31281)) (q (w 0x12d23fdc7fd0ff6 0x1e5435b4a918a4a 0x148433446b780b6 0x9e413b82c897ff) (w 0x300e12c823a9803 0xcaa35dc6bb00e9 0x2f843f44c05845e 0x1ef63fe87bc97c3)))))) (q (q (q (q (q (w 0x1f025f0cbe10c71 0x29b42a647c18fa6 0x110430285b094db 0x269e0df89a6980f) (w 0x1622604c8050ccd 0x202c53e4c0b87da 0xa8c0da8566981b 0x6ec11d4c0f8c5e)) (q (w 0x26a42c34c11836e 0x1e14609c2cf037e 0x18e43f388070e42 0xb41d7472181a6) (w 0x6f601581bc875f 0x7ba1e4c02d0791 0xf40f941ef807a 0x64604b819083e7))) (q (q (w 0x3ca14ec0990539 0xf40f640f38076 0x7c601e81f083db 0x3ba078c03b01e1) (w 0xec07640ef8076 0x1e1601f89ce81db 0x64a027c039009d 0xe40264193812e)) (q (w 0xa7e04c829e809b 0x127a063c029018d 0xe4028449f8136 0xb601683c680a3) (w 0xfca1e3c03f07e1 0xfc1f743f1807e 0xfce01f83f487df 0x2c621fac09b0941)))) (q (q (q (w 0x134c5ab44a18b1a 0x2f601080bc900f 0x126a024c01f0091 0x7c022449b8126) (w 0x11e00f8046808b 0xf721e2c0250789 0xdc1ef43dd806e 0xf6e01b83da87bf)) (q (w 0x74a0ebc03503ad 0xd40ea41d3806a 0x36e01980da83ab 0x6d2070c03301c1) (w 0x8405f41b58046 0x37601980dc817f 0x2faa4e7c03f13b5 0x178c55149db8616))) (q (q (w 0x266e01a899a9547 0x29ea4e2c0331389 0xbb43904a7b8a9e 0x1a46348800685db) (w 0x1a349c693000d 0x1a6400346958d2a 0x1a6635a805a800f 0x16a359c6b300b5)) (q (w 0x1b0403a405b8d72 0x1d636180748d6b 0x29a35cc6c9014d 0x1bb40b740a78d8e) (w 0x5be377816e8d83 0x94a361c71904a5 0x1c7412946c78e36 0x9ee38f827a84a7))))) (q (q (q (q (w 0xeaa364c74b0755 0x1f7c31843ab8e92 0x1bbe3ee86308ddb 0x18c238cc7e10c61) (w 0x1f4c36346318fc6 0x9ee3e9827a8d8f 0x1b0238dc79f0f19 0x1e7c36446c18f3e)) (q (w 0x1b8e3a386e28d93 0x1ae238ec7470e65 0x1d1c0b746b98e8e 0x94e3a3825282df) (w 0x1e4238fc7fd0e5d 0x1ff436147218ffa 0xeae3fe83aa8d87 0x1bba053c7ed014d))) (q (q (w 0x1fd436946ef8fda 0x1bee3fa86fa8da7 0x1b32388c7f50e21 0x1fdc37946cd8fee) (w 0x1c4e3fb87128de7 0x1ab2397c7f70edd 0x1f9436746ad8fca 0x1bd63f286f48d9f)) (q (w 0x1d3a348c7e50d21 0x1f1c3ad47338f8e 0x1a4e3e386928e8f 0x1ad234cc7c70d31) (w 0x1e543ae46b58f8e 0x1d2e3ca87728e93 0x1d234ac7950d29 0x1ce438140758f2a)))) (q (q (q (w 0x1be639c86f88e07 0x16a003c739000d 0xec00d405b8e72 0x206040801a8077) (w 0x6a39cc8150035 0xe400d402f805e 0xf601e801a8073 0x6a01fc03f0035)) (q (w 0x1fc00d407d80fa 0x1d3e42e801a80ff 0x6a3adc85f0035 0x21bc00d475d90fe) (w 0x1dce433801a8edf 0x6a3c6c8830035 0x21cc00d479190c6 0x1e7e443801a8f2b))) (q (q (w 0x6a3e3c8970035 0x224c00d47d3911e 0x1f7e435801a8fbb 0x6a3f0c8770035) (w 0x222c00d47e390f6 0x3e00780888037 0x222008c0110111 0xc402440138026)) (q (w 0x11601880448093 0x122023c031008d 0x2340224049811a 0x11e0468046808b) (w 0x132027c027009d 0x9c028404d804e 0x7600e873880a3 0xe2017c817005d))))))) (q (q (q (q (q (q (w 0x20743a74039804e 0x1ce640f875a8113 0x1dba3a7c83f0eb9 0x209c3b9475b905e) (w 0x1dbe421878c8ebb 0x1e523b9c8230f21 0x211c3cf478d9066 0x1e5642b87c68f23)) (q (w 0x1f723cfc84f0fa5 0x20ac3ef47c790a6 0x1f7641b87e08fa7 0x6a3efc83b0fc5) (w 0x6cc4ef401b9096 0x81c59480468fc3 0xe523f1c2e30392 0x72416487e594aa))) (q (q (w 0x1fb6150835505c6 0x1fd60c782ef0739 0x9662d882590b6d 0x1fde1aa82e30729) (w 0x6f23fec58b0c9d 0x205615a82b304c2 0x205e2d882590bbd 0x162240ec54f0fb5)) (q (w 0x4e240fc03f007a 0x13cc3a7482f80ca 0xbbc17188d29077 0x23ac17288d0907f) (w 0x254028483f907e 0x211e0c080ee80a3 0x214e040807d0a85 0x14f62a080850a79)))) (q (q (q (w 0x150601580290569 0x186442bc0830a85 0xd9c334485d891a 0x17242e1897290bf) (w 0x219e2a8856490c7 0x2ac4481486b8f22 0x21ce19c8b0090df 0x21de59b85c30ac9)) (q (w 0x168243dc86712f1 0x2b14487487f8bc6 0x25e2441c85f1222 0x19a243dc87b0b86) (w 0x21be437888786b6 0x1a8a445c4f312bd 0x11fc1fa46a38aae 0x16dc12c8238911f))) (q (q (w 0x1622242c087090a 0xa240d5489383ce 0x13cc4b34897850a 0x2d5e06984ba9633) (w 0x2fae49183550639 0x305624b84930d79 0x108a60bc2371361 0xb2260cc47f0912)) (q (w 0x14444b34c1b8542 0x146c4a74c1d92b6 0x307660e8c1f8a2a 0x24fa610c6e7132d) (w 0x250a611c9410a22 0x1c3af4c258a9e 0x309e01b846f07ba 0x2022614c5b90cb1))))) (q (q (q (q (w 0x30b642f8c2b8fb6 0x1b1a617c1bf040d 0x308409246c78b8e 0x2574301895e824b) (w 0x2512610c54f0aa2 0x153c2a889430c06 0x1fb614d87ec9863 0x4c00780110e9d)) (q (w 0x180c49148b7916e 0x30ce2a785511242 0x30d618184d50c99 0x30de049808f0a99) (w 0x245a61cc58b0c91 0x28c2724c3b86aa 0x30fe24c8402987b 0x1b1a620c1231355))) (q (q (w 0x6cc19a8297044a 0x310e1508c2a8d8f 0x2baa149c2930c55 0x2ca44884c458536) (w 0x312624583ee988f 0x2daa625c3670595 0xa4435e4c4d8aae 0xa8417182c8989f)) (q (w 0x314e352881098a3 0x24d262ac76d1599 0x18aa62bc9730932 0x7243514c598536) (w 0x317614d87f498b7 0x75a62fc7550e99 0x75e1048207032e 0xe52630c0e705b1)))) (q (q (q (w 0x70c4cc4c638536 0x178c5914c65838e 0x22e444086bc98cf 0x141428086b098d3) (w 0x17ee2fd866698d7 0x31b62e584970c45 0xf2637c0430809 0xe5a638c013001e)) (q (w 0x135461c4c738316 0x31de2a8895298eb 0x1c5609387150459 0x15aa61cc4cf1871) (w 0x201c4594c798782 0x265a403c8a31136 0xe943ed4c7b98d6 0x9bc13b8200874b))) (q (q (w 0x31fe2a8897498fb 0x320604680910411 0x12da641c3c10961 0x6a411c49a39346) (w 0x2d1e28d8b46990b 0x2772643c51b096d 0x1cbc4cb49dd8aaa 0x322e1e084009913)) (q (w 0x32362968aa71535 0x28fa647c4770969 0x26fc3764a3f8a5a 0x324e05184b69923) (w 0x8400f820501fd 0x3fe04f84b68043 0x1d72102c0110f3d 0x1a643c94c958022)))))) (q (q (q (q (q (w 0x5b428c89968f27 0x5940518126992f 0x16c42c800682cb 0x2ff264cc4310eea) (w 0xce456b4bfd8a06 0x312a64ec35b1937 0x17cc1494c4b8542 0x327e0b28bc28527)) (q (w 0xcec32a82450635 0x328611085b2848b 0xc82651c4031151 0x30fc4384ca58e3e) (w 0x1cf261fc0370062 0x79416b4ca78e3e 0x32ae0f585889953 0x284a656c4510a99))) (q (q (w 0x16fc3114caf837e 0x51c2a64495892a 0x1c441164cb18932 0x32d62e686249967) (w 0x2d5265bc54f0ddd 0x1ff25aac0e709a6 0x162c53a47fd89aa 0x44c0aa81909973)) (q (w 0x1d9c61f4cbb8222 0x1d8225dc4bb0f16 0x24c60a4cbd945e 0x330624c88ee997f) (w 0x12d206ec09f01b9 0x15743484cc3879a 0x331665e83fe8abb 0x331e1ab83591331)))) (q (q (q (w 0xffa664c6ad0d65 0x72460d4ccb87a6 0xbbc0c7839a999b 0x172458589de999f) (w 0x173c32a4cd19506 0xbbc64e433b8676 0x32762f286668b9f 0x334e01b80330971)) (q (w 0x199a66ac3c115dd 0x18aa66bc3690be6 0x188a66cc0930122 0x2a645624cdb8fa2) (w 0x17ac4b44cdd95de 0x286a66fc665158a 0x322a670c99713ba 0xa541ca4ce38086))) (q (q (w 0x1c7638e880299cb 0x2dca673c5c90c59 0x8b25b9c5f1079e 0x22a2674c1990486) (w 0x33ae049808d080a 0x33b600880130075 0xb324d7c557135d 0x265a677c2cb04ea)) (q (w 0x1892678c47502da 0x9d41368a830f5e 0x33c2679c5eb0b92 0x1bdc0da4cf18d62) (w 0x114c0a68cf58d6e 0x195466c824d032e 0x15945008a8319a2 0x2cf451587d113be))))) (q (q (q (q (w 0x202c404880d0f4e 0x33462f5854f0b92 0x33de2e485450c45 0x33e62f58cd10cca) (w 0xb5a678c03719e1 0xb044508cfb85fa 0x33c431a86ef118a 0x6fc229814d049a)) (q (w 0x15945008a830caa 0x2cf45288a2b13be 0x33e43e787cd0f4e 0xd4c332854f0b92) (w 0x17ac668866719e6 0x19541c4862499e7 0x1ec459e8a2b0f9e 0x33443338cf30ae6))) (q (q (w 0xe262e4854f0bd6 0x3ba668c44b0789 0x27a416b80a906e6 0x20145914cf385fa) (w 0xd7c35d4cf98cd6 0x1f3267ec2cb19de 0x15945918cff94b6 0x300a680c5510bca)) (q (w 0x300e196832f0506 0x188c681ca050c6d 0x341e19c87ec9a0b 0x342619682570661) (w 0xf2c1e984211279 0xd341a780689a17 0xf5c1ec89989a1b 0xed423e83f29a1f)))) (q (q (q (w 0x4041c682ce9a23 0x28c4371872b040e 0x10c34b878b0f1e 0x1a5e0e480d307a6) (w 0x15da36fc6df0805 0x344e25c8b839706 0x21ba68ac333056d 0x155c3da4d178a36)) (q (w 0xf0c1de89aa9a33 0x34762c8864e9a37 0x162468fc58b07dd 0x180c33d4d218b06) (w 0x4440b981909a47 0xe243b74173822a 0x1fde14d87f69a4b 0x6a693c7d115d5))) (q (q (w 0x15544d64d259a4a 0x1fec39e4d298aa6 0x34ae4fb87428ff7 0x34b606481870219) (w 0xb22697c6390f3d 0x63c3b94d3186c2 0x34d611a85b29a67 0x34de13b824f0d79)) (q (w 0x195269ccac30ca9 0x14b45b94d3b8672 0xa54600862496e7 0x34fe0d886909a7b) (w 0x35062f8851f0cc9 0x5340a3c147072d 0xe6c0a283949a87 0x2a4e2f88a92828b))))))))) (q (q (q (q (q (q (q (q (w 0x1f9a1b5c36b17fd 0x36425b4bff9436 0x351e1d1842e9a8b 0x140c3ee447388e6) (w 0x3400580091a93 0x1cde34c87369a97 0xffa6a6cb2f0971 0xb2a6a7c3bf08a2)) (q (w 0x19a26a8c36f019e 0x5ae1b782cb02d6 0x275a1b7c1ed0b11 0x162c6924d538bca) (w 0x30a661485649a4b 0x2a026aac58d0c9d 0xf3c25a4d57965e 0x293c1cb4d598a5a))) (q (q (w 0xddc1984d5b8c72 0xa2c1c34d5d846a 0x358614085b29abf 0x161a6b1c4750ae5) (w 0x12643154d6583c2 0x2aca6b4c29b1acf 0x43c6994d6b9016 0xadc1998397030e)) (q (w 0x3400580090056 0xb2c0648029004e 0x2b5c3b94d339056 0xad415b83090666) (w 0x12bc637484f909e 0x63c081801b0932 0x1b74006800b0012 0x20dc021873f0eca)))) (q (q (q (w 0x210c3ef89e71066 0x1d743b981c901a6 0xac15a83070612 0xa4006800b0012) (w 0x20ac16481bf0596 0x1cfc5288d2f1a66 0x3400580091a66 0x1fcc31b884e9087)) (q (w 0x210c392872b0e7e 0x3400580090056 0xb842a048438052 0x1f1a421c843109f) (w 0xadc1a389e79a96 0xac42183550eb6 0xa4006800b0012 0xd1c15b48439056))) (q (q (w 0x34ce014802b1a5f 0xa844f3c75b13ce 0x2c006882b1086 0x2a9460948438012) (w 0x1fec1ca4c138e4a 0xa843ad8d330f8e 0xadc199884f1056 0xc1c3ae801b0536)) (q (w 0x24014802b056a 0xb2a3fdc00d0016 0x20ac06987fb0fca 0x1dcc15b8333109e) (w 0x1d7400d829b0612 0xa401582b5060e 0x1f96006800b0012 0x1d9408184af0809))))) (q (q (q (q (w 0x12641cb873f0dba 0x20dc419818f0086 0x213c3f287df099e 0x1d7415b83331086) (w 0xad41848773060e 0x2400d80290056 0x279a3f2c00d0016 0x243f287fb86aa)) (q (w 0x1f96415800d0016 0x20aa419c6210739 0x24006800b0ff6 0x20de1e9849a8ff7) (w 0x210e014802b056d 0x85406481bf059d 0x209c4118305021a 0xa3c14d8187031e))) (q (q (w 0x210c1998395072e 0x1f9c3f989a50d4a 0xa4013802b0c7a 0x1e7c3fd882b109e) (w 0x3400580090fca 0xa40158d14804f 0xae15287da8053 0xb5a013c0271095)) (q (w 0x9ac1ca47e585f2 0x1d463a881d28ff7 0x2b5a3fdc2750ff5 0xa1c0f7482786a6) (w 0x210e1ba867e9057 0x19fa4f3c27f0539 0x12da56bc6090a6a 0x14943344d158a22)))) (q (q (q (w 0x352e1b286bc9a67 0x32fa6b6c3750cf5 0x62c35e4d6f852a 0x35ce29284b69ae3) (w 0x15a2385c0c90e15 0x199a6bac3bb0aa6 0xa246b04d778bea 0x2a946434d6183de)) (q (w 0x35ee1c4801a9af3 0xb7a6bec2890cf5 0x2ffc31a4d7f81d6 0x338e1e98ce29b03) (w 0x360e14b81b30401 0x486090835902dd 0xf4c0b7c5110969 0x361e0bc80ee9b0b))) (q (q (w 0x36262e9833d0ca9 0x1a941ce829b1095 0xbe43ae863f0fe6 0x2c00482fd0f3e) (w 0x9c014884f001a 0x34d2004c18f0a82 0xbec411400b8c0e 0x2601385410012)) (q (w 0x3f2006c0eb05b1 0x6bc4d5402781a6 0xa22a0c1b30053 0x12da014c9df0fc2) (w 0x19b2411c4b908ea 0x1d02425c52f06ca 0x1074667878d1a4e 0xf2432e8645093e)))))) (q (q (q (q (q (w 0xc1c3b9875d0536 0xfc01c80810612 0x213e004834f0036 0x1e342f5849916c1) (w 0x1d6c2c685910ede 0x5440de8a39043a 0xd8442782b30562 0xe43ca8387053a)) (q (w 0x175c2dc807d00fe 0x267c1a7801b0baa 0xf44f487d30e72 0x6f2427c0090076) (w 0x2d8615982b7060e 0x213c693c6810cb9 0x2439c899f069e 0x3142688110909f))) (q (q (w 0x3643b987df060a 0x1d743c68cbf019e 0x189459184990532 0xe4017801d1a0a) (w 0x1fbc3e8813f0076 0x34d600482e70c6e 0x17842f5881f0edd 0x3f40678c7a9b17)) (q (w 0x1f740c7868f0bde 0xadc05a80c50ee6 0x1dbc4ef85ed035a 0xbc044801d0b12) (w 0x17841a7803d007e 0x1fc452b87e914b6 0xb9c31b87f30d4a 0x1ce44cf85b90012)))) (q (q (q (w 0x24427879f0036 0xacc06287729b1b 0x1dca6c7c2e105e6 0xd4c17d829b199e) (w 0x287c16f82db0eba 0x3646004803d0076 0x34d437b8c0f19f9 0xa5414c8acd0d6e)) (q (w 0x18945918c6d0926 0x36443e98d8d1a0a 0x16e40178089003a 0x1e7c39c899f027e) (w 0x1fa452d801b109e 0x1f9c4d287ef0fa2 0x18fc00487f30d4a 0x34d6301858899fb))) (q (q (w 0x267c1a78d8f19f9 0x24427879f0e72 0x33f60048d8a909f 0x4e26c5c2550471) (w 0x97414e4d8d82a6 0x363e2a88d8084bb 0x1fba6c8c5250cc9 0x26845514cdb99b6)) (q (w 0x364e2c788ba9343 0x267a4d9c0091365 0x24034499f8012 0x2ede0048bb680d3) (w 0x207a4d8c0091361 0x2401f481f8012 0xf6004803c807f 0xea040c0090101))))) (q (q (q (q (w 0x2403e403b8012 0x214e004885280fb 0x305a03fc00900fd 0x246384c178012) (w 0x33b60048cec98e3 0x12d2004c0091a19 0xa6435e4d0d8742 0x365e58b83969b2b)) (q (w 0x63c31f87f30d4a 0x1f3c57e4d9985e6 0x2eda6cdc575167a 0x366a6cec2b5015a) (w 0x366e2dc854f0bc2 0x2b427384bd0959 0x8e415a85b7076e 0x17c1a38b8103b6))) (q (q (w 0x2e4c33d807900ee 0x177c32e820b0c8e 0x190402f80610bba 0x164445588c31b36) (w 0x12b60df858d1176 0x12f64a88ccd1239 0x33362128d110841 0xb5c16d817f01dd)) (q (w 0x4c00787729a23 0x211a3b9c89b0022 0x17845234d9b8162 0x367e1b3899d0592) (w 0x368631b89c715dd 0x368e01582a30d21 0x16041f181e9007d 0x8c2b54da58b06)))) (q (q (q (w 0x2ebc48a4da7804a 0x151c6ad4da99252 0x3c00987d29b57 0x160a6d6c8a30022) (w 0x2eb44cf4daf83c2 0x59c0a18124975b 0x12a43e9412589ca 0x281431241678956)) (q (w 0x107a6d8c29b0c6e 0x1326d9c4d9009a 0x28426dac3070612 0x1a6c3e44db78b1a) (w 0x36e613280688f93 0x36ee1a1834500d1 0x5646dc4dbd8562 0x16d20acc2b50562))) (q (q (w 0x5c0634db9846e 0xb6c41582d89b7f 0x24ac62d89229057 0x9b41004dc19206) (w 0x1d7c346869b035e 0x16826e1c3dd0eae 0xd1c1954dc58b76 0x3726180864a9b8f)) (q (w 0x2da46e5c3b10791 0x1f9c5178061096a 0x1f9a5b4c51b0c6a 0xeb41e44dcd857a) (w 0x1846e7c423084a 0xb7a6e8c09b012a 0x370a58fc57d163e 0x17842f88589037e))))))) (q (q (q (q (q (q (w 0x22c40d86650cd2 0x12d41cf88bb10b6 0x228c58f841d0792 0x18406980d1019a) (w 0x146c1fb809b012a 0x22ec461858f113e 0xbec089439f8192 0x22ba58fc095012e)) (q (w 0x10726e1c0b50962 0x43c6e183b916fa 0x25c04a839f1136 0xe7e064851b0136) (w 0xe7c17082f51669 0x227c04b80950192 0x28c43f48a150b1e 0x1f9c5178a090fde))) (q (q (w 0x2da445d8dd10c6a 0x18d43f38a2f096e 0x28bc25b439f8a36 0x146c4d14b358fce) (w 0x44c05480f29347 0x360c44f4b7d822a 0x265c0df81e30d62 0x19941a9827905be)) (q (w 0x216c045881b0cd2 0x3e4451840508a2 0x226c07d80d301a2 0x12c405a814b021e) (w 0x25c04a83c11ab2 0x1d9c51788af0192 0x268c50a87ef1462 0x146c1cf87e91156)))) (q (q (q (w 0x22ec31a87e71412 0x282451e439f96d2 0x25403b8b7c9347 0x30ac6994a3d812e) (w 0x1f6c39189b896d3 0x188c67f85649ab3 0x2be26e1c4990782 0x7ec5b34dd1835a)) (q (w 0x1ddc24d41fb917e 0x1dde6ab86348937 0x15a25b3c5c30acd 0xb624e3c635138e) (w 0xe526abc2df041a 0x16e430e865f0666 0x375612583949ba7 0x2eda6ebc4ef116d))) (q (q (w 0x15326ecc2b50152 0x16ec58848339066 0xe461c88aea9bb7 0x2e026eec3470dc1) (w 0x377e03c80770942 0xe526f0c29b0739 0x8e42db4b4f969e 0x37962f28b789bc7)) (q (w 0x11ae23584790c45 0x379e25380c7056d 0x263e02182ef131d 0x28fe5178a09147d) (w 0x12da23cc479191d 0x199a297c0d10a5e 0xcc21b6c5f306da 0x16c2647c3870352))))) (q (q (q (q (w 0xa546ca4de98b72 0x216c045881b1b2b 0xc245b281129bd7 0x2d964598097012a) (w 0x16242c081e30b31 0x2b265648aca9bdb 0x37ac35d85f30c55 0x62c02283cf0d52)) (q (w 0x1534280840507fe 0x1f2c39d87611a86 0x146c42d808b0f2e 0x16342c04def8932) (w 0x12d42f088bb0796 0x2824517866d1502 0x31ac3554df18a36 0x10141c880450b9a))) (q (q (w 0x1f2c3b08def0a9a 0x12641e08df10f2e 0xc2c51e84d51156 0xd84045881b01ea) (w 0x22cc28d81f51146 0x2a946b54391915e 0xe4444d8a3d9652 0xe4645188b30a36)) (q (w 0x1acc6a886f5181d 0x124c12486211bd6 0x15341cb839b092e 0x1c943ce86a50a0a) (w 0x202c40788110f4e 0xd84045881b1562 0x1886172818f03ea 0x14546b5c4a3116d)))) (q (q (q (w 0x1e403b807b0c42 0x18861c888af1146 0xabc1a38c850429 0x16ec45f85b30cbe) (w 0x17ac2a78dc30b72 0x163445588bb0c32 0x1b145088a4b0d06 0x226c18584d3022a)) (q (w 0x1ec45783910c42 0x25c04a807900be 0x31aa1c8c6610132 0x154c6ba8ac7049e) (w 0xf7a310c08b1036 0x1aac3aa8621141e 0x10141ff80450d52 0x1fa452d84990782))) (q (q (w 0x282454987ef0ece 0x29121efc6370fce 0x18861b085210316 0x22ec508c58f14e9) (w 0x22ac33385e10bd6 0x28240fa84b307be 0x22ea1efc6370fce 0xf2c2f085eb159e)) (q (w 0xe7c25a866d09ae 0x28241ef88b30a36 0x231c31b87e7145e 0x231c1738361115e) (w 0x29163b488a287bf 0x7544ee81971621 0x303c1658d310196 0x1bfc52285eb0c3a)))))) (q (q (q (q (q (w 0x1aec35f89970de2 0xe5c1cd8249052a 0x2a4c1ef818f0c42 0x28244d2879d0d4a) (w 0x1f9c3f887f314b6 0x231c17386370fd2 0x216c045881b0722 0x32e0fa88a306c2)) (q (w 0x29121c8cd6b1165 0xecc1e343df9442 0x188628a8ab0878f 0x291625584a90e71) (w 0x32c4614acf916e 0x30266048b228197 0x30226b5c54b0735 0x2acc1c84d758bca))) (q (q (w 0x1dc03c807b0c42 0x13545b243919146 0x226c2a488ab168a 0x333c1cd8b8f15d6) (w 0xd84461829b1ba6 0x1a9440687d1154a 0x294431b88c71022 0x227c17183911016)) (q (w 0xe4635088a30196 0x22ea5b2c5eb1185 0x265a1c8cb650722 0x16e460447358e6a) (w 0xd841ca83330cbe 0xe4435088a305c6 0x3026065889f0536 0x146c4558b451165)))) (q (q (q (w 0x2824315866d0932 0x30243a0873b0fa2 0x227c45183610536 0x302646183910196) (w 0x153c0e489ef0ae9 0x173456649ef86c2 0x30241ef88c69bd7 0xb8c1c889ef1176)) (q (w 0x32e45180cb113e 0xa6c6678c87100d 0xaec51988c30192 0x202c40886a5154a) (w 0x198418783850cce 0xe46065807700f2 0x230a1efc2f10c6d 0xd1c32f85b91646))) (q (q (w 0x20343e88391114e 0x202c52883df118e 0x6940de43918cce 0x2c046e88566900f) (w 0x22ca604c5c30aa2 0x2cac06484a3190e 0x6f40d2823705b6 0x2cae02f805d0562)) (q (w 0x231a1c8c3910d41 0xe4444f84a114e6 0x13bc45743918196 0x1dc03d84a3116e) (w 0x3244f44dd180f2 0x6fc45980cb190e 0x202c5528b3d0aea 0x3744459851b0cda))))) (q (q (q (q (w 0x22ec2a78a73118e 0x145433243918722 0x37444594a73916e 0x22cc2518a729ba3) (w 0x1dc03d81ff14e7 0x2d646434def80f2 0x37bc4058aa51ba2 0xe461c880cb06a6)) (q (w 0x1dc03d8b4914e5 0x18d43f38a0900f2 0x37b21c8c391118e 0x29ce1fb84b50796) (w 0x81c35886ab008d 0x227c178829b1b06 0x16042c4858f037e 0x141428084b50796))) (q (q (w 0x28c4045881b115e 0x18d43f38a2f0fde 0x22ac28d83910bc2 0x2d2407a84da9693) (w 0x146c1cf88c314e6 0x18d43f38a2f0966 0x231c06583910bc2 0x29ce0a686b0873f)) (q (w 0x14845a4c3650cd1 0x37b617d82d896b3 0xe721cfc39f1ba1 0xe426f7c24b04a2) (w 0xe7c45d8df196ca 0x20de41b84b4873f 0x35c26f9c36514f9 0x153428285010b9a)))) (q (q (q (w 0x2a943e8879915d6 0x216c045881b0f16 0xa6c2f985f10a36 0x126425088af113e) (w 0x32c6f888bb1186 0x2caa6b8c391073e 0x3245198385068e 0x1ff44558d71096e)) (q (w 0x22fc28d807900ee 0x128418188c30bca 0xe441cf8df11176 0x22bc3f586610196) (w 0x2b3e2778ace9657 0x1ec2c5858303d2 0x22ea6b8c07900ee 0x17846b88b6596ca))) (q (q (w 0x22bc0658391073e 0x2d962508b649ae3 0x824637856315d5 0x1e6c38487650fa2) (w 0xa6c24c854d0f32 0x37c602182ef031e 0xe7c1c88b650195 0x227c6f888c28197)) (q (w 0x226c6b888ab0196 0x32e6e8851b1656 0x29f21c8cb3f0cd9 0x296c2b2439f97c6) (w 0x2c42595c7e90a9e 0x9d45e44b65835a 0x376a13ac5ff0cce 0x2d5c4594d718aa2)))))))) (q (q (q (q (q (q (q (w 0x162428783cb07ce 0x35c445f86030cfe 0x230c31f87e7145e 0x1e1a5abc0cb119e) (w 0x22fc25c85510fb6 0x160c2c286030796 0x233c5a2858b1166 0x6cc0ea4dd18196)) (q (w 0x147435f8c7b0dfe 0x22c40d84b71046 0x18926edc19710b6 0x227c45f81f70b76) (w 0x16242c785e10c06 0x376c45983e70b0a 0x1fbc3f387d1145e 0x37444638b570c7e))) (q (q (w 0x33bc1658353115e 0x233c0df88c30ada 0xee42124b578196 0x296c0fd85651ba3) (w 0x22fc25c85bb0f0e 0x160c2c286030796 0x2545a2858b1166 0x32c46788c30136)) (q (w 0xf9c25c88b283f7 0x2d346d04ddb8796 0x162430188bf156e 0x1f9c52d8a2f1bb6) (w 0x7ec463863f0fd2 0x26c04a8b570c5e 0x233c17281bf1186 0x1f445854b578196)))) (q (q (q (w 0x22fc3f785bb1ae2 0x1784301863f113e 0x16142c488c70b1e 0x34c45983e7168a) (w 0x233c17281bf1186 0x376c2c24b0b8196 0x1fcc31c88c70b16 0x2d5c394872b0e36)) (q (w 0x2c2e0df82e51616 0x1a94667835319f5 0x22fc2dd86250fae 0x160c14d85e10c06) (w 0x230c250858b113e 0x2bba5abc0cb119e 0x180c45f8ab7169a 0x230c04d80950b12))) (q (q (w 0x227a5a6c0cb119e 0x63c1cd829b143e 0x376c06482df06a6 0x296c51786a5169a) (w 0x18e43f487e70fe6 0x2b244618b57118e 0x228c564cb57118e 0xe5a585c1bf1616)) (q (w 0x295c35280fd165a 0x18e40c787f10fe6 0xbe406482d706a6 0x227c17981bf143e) (w 0xe6c14d88c2965b 0x40406482df06a6 0x1fc43f98a570d4a 0xbcc0df818f0c7e))))) (q (q (q (q (w 0x2c2c4558b2d0086 0x232c2e48b8e965b 0x143c3b28b930f9e 0x230c24c8df10806) (w 0x233c0df85890796 0x128444f80430196 0x2c2c4558b2d118e 0x1e9c56888ae96af)) (q (w 0x154431587cf1beb 0x230c45f84990536 0x227c5ab85e10c06 0x233c59688c70942) (w 0x128658588ab0196 0x188c3e785511be9 0x230c45f84990b76 0x2c2c45585e10c06))) (q (q (w 0x231a596c0cb119e 0x100c31c804316a6 0x228c172876514a2 0x16241e585830942) (w 0x22ac24c81bf165a 0x2c4c44f4b539616 0x2c4e0df85830b1a 0x16e45ae8ad91195)) (q (w 0x2cb458980cb119e 0x230c5a987cf1616 0x1f1453983969627 0x11ac33f860106a6) (w 0x63c14c854d0a1e 0x166c2b6808b1036 0x18023e2c62d119e 0x216c04586018f92)))) (q (q (q (w 0x15540cb85668f93 0x1d9c57083fe94e7 0x2c4c46386390fde 0xf2c25088a305ca) (w 0x12640df8b2d0b12 0x128658588ab1186 0x1532570c6f30369 0x1f443ce8623163a)) (q (w 0xbcc31f87ef0fe2 0x232c2e48687031e 0x18cc24c80cb119e 0x1f142ee4b0b9186) (w 0x16241e58d991a9e 0x1d9c02f806103c6 0x2e3c44f87f30d4a 0x19fc1a9862d052a))) (q (q (w 0x1fbc3e886230bc2 0x143c06588cf1616 0x18fc3f8879d0a9a 0x230c24c818f05e6) (w 0xd0406787348f8b 0x1f144518c1b059e 0x19fc1a98397029a 0x11ac2f082950532)) (q (w 0x216c04586230c5a 0x233c58586530942 0x26943f787d10196 0x143c3f986a50fce) (w 0x18fc3f8879d0a9a 0x230c24c818f05e6 0x19fc1a98d968e6b 0x16e42dd88bf0c06)))))) (q (q (q (q (q (w 0x1a942a6850f0e6a 0x18fc3f887f30f3a 0x230c24c818f05e6 0x1cd606588cf1616) (w 0x33c23e2cc850b65 0x5241df825104f2 0x1fd4667862d0c56 0x1f3c0818c6f0806)) (q (w 0x1c2452b89f70e82 0x37c4103870d1462 0x206c17780430536 0xefe0c784990116) (w 0x19642ee8ddf1a45 0x17c03086810cba 0xefc44f80cb119e 0x1cd446384a11186))) (q (q (w 0x1cd62518444877f 0x373a1dfc3bf0d41 0x2d142c588b30d4e 0x1a9e04d809500c2) (w 0xf8c26d83c90849 0x254030858114ea 0x1a043f54b0b8136 0x22ac2c583070c96)) (q (w 0x32c46788af077e 0x19ec1a982ce8fd7 0x2edc3c786450e56 0x34c00a81a51bb6) (w 0x3d403c88a303da 0x16042c18b451166 0x2b440a4b138b16 0x160c0f48da505fa)))) (q (q (q (w 0xb945894b1d8b16 0x10943f58b1d1146 0x1842c083e30792 0x32c467809b012a) (w 0xefc455858b0942 0x7b417e88148943 0x161420f83c90032 0x26c04a807900c2)) (q (w 0x2c840fd4b138b16 0x1fac589857f1592 0x22fc2a88b451166 0x128430186a7016a) (w 0xefc45580cb119e 0x2adc6e88aee83f7 0x22fc31c87e914b6 0x2b2c58586031186))) (q (q (w 0x233c07a809b012a 0x231c1df88ab0196 0x15e45a644a183f6 0x1846e545798af6) (w 0x129c25287388aff 0x6945db46a783d2 0xc340f687eb802a 0x107426d80790d4e)) (q (w 0x15fc04d80950b12 0x228c0698dda8aff 0xf9c2be88b31592 0x296c51785790afe) (w 0xbd431c87e90fce 0x231c250858f113e 0x3d41df88ab03f6 0x1ec1da83f283f7))))) (q (q (q (q (w 0x19fc4ec837e85eb 0x13142228739143e 0xf8425184a70992 0x1e403b807b00c2) (w 0xf2425f8424877f 0x1841df83e10b2a 0x32c467809b012a 0xf1c6f48ac6877f)) (q (w 0x22ec2a7807b1156 0x178c45f82f5077e 0xf2c2bb8573037e 0x1fbc4df86330a9e) (w 0x22bc0fd88bb0c6a 0xd1c642821885eb 0x31bc2d9865f113e 0xf0445f85b9035a))) (q (q (w 0x2b4456389e10932 0x1e402f88ab0b26 0x18cc2a78099012a 0x22ec31a87ef0ece) (w 0x2b7c2ca421983f6 0x69c20f8355176e 0x8e41d78d99002a 0xd1c2d985b1114e)) (q (w 0x16e42dd865f117e 0x26c04a807900be 0xefe31981fb01ea 0xd1c11c80190e69) (w 0x18432f85b30b62 0xf1e03c805f00f6 0xccc32b88270cf5 0x136c55b83c71bce)))) (q (q (q (w 0x15940d683b9083a 0xbd410c83bf13be 0x3d404d809500ba 0x18cc06588cf0a9e) (w 0x22ec31a87f30d4a 0xf6a10cc8af03f6 0x1bc426d87550966 0x91c0fb81b5083a)) (q (w 0x22ac1dc83bd0926 0x1594311862514e6 0x26c04a89df158e 0x22bc3e8863301ea) (w 0x153c2b983cb1792 0x22ec31a87ef137e 0x141467842f583f6 0x63c41987fb1b32))) (q (q (w 0x16e42e6865f0666 0x1e74045881b05ea 0x22bc3f986a50fe2 0x26fc2a785731792) (w 0x1f4410c85e118da 0x7ec45d86350fde 0x1304592421985e6 0x228c25689e905eb)) (q (w 0x193417782e5113e 0x1a0407a82e10c96 0xf1e3f5882a877f 0x192c17a89e9095a) (w 0x7ec07a82fd14d2 0x22aa0fdc0cb119e 0x227c24c83070ca2 0x26e459186231166))))))) (q (q (q (q (q (q (w 0x1cfc3a087250fa2 0xd5433d83970bc2 0x7ec4518b810542 0x1e403b8347114e) (w 0x19741df83330b72 0x32c46786810cb2 0x12b410a41fb831e 0x26404a864b0c9a)) (q (w 0x8640fd88c685eb 0xefe3528cce8433 0x86646182190d41 0x18d446381fb1185) (w 0x1a8410c89bb0fde 0x348c3be8b8083f7 0x31e42a781ad1176 0x197403c8077158e))) (q (q (w 0xc1402f80610bba 0x32c46786590b72 0x22bc52f81fb1136 0x340c5c74219918e) (w 0x16e410c889f05e2 0x231c46184990cb2 0x1f443528b4e8433 0x18d414d87ef0fe6)) (q (w 0xf8606588cf05e2 0x128615a81b71489 0x22da256c3551619 0x13444598d150942) (w 0x1ec5f881150192 0xc1404a807900ee 0x130604b81fb1136 0x1ce40ed8bb11145)))) (q (q (q (w 0x16dc27788b70886 0x321445d8bc90bc2 0x87c10a858f037e 0x28bc26080c1055e) (w 0x1fbc3f389bf134a 0x1dc02f807b0c7e 0x229c04c809500f2 0x7ec44d88af060a)) (q (w 0x8540ed8ace8983 0x1e403b807b055e 0x3452264c099012a 0x291445b8635165e) (w 0x32407381b71166 0x228c2648bf1056a 0xc1445784c105ce 0xccc1a383e1113e))) (q (q (w 0x196432e85b90bba 0x1dc02f807b00c2 0x7ec44d809700f2 0x76c16b43e19186) (w 0x8641f088aa8983 0x16ca10cc6a1118e 0x176c02243e1846e 0xd0639b83408993)) (q (w 0x7141ca81451b06 0x194c045881b06ba 0x1fcc35287ef1462 0x134635088c30536) (w 0x1aa42bcc047040d 0x13443e486bb0392 0x166c236849715ce 0x1774316862515d6))))) (q (q (q (q (w 0x227c32f829b0b72 0x17c0308305068e 0x7ec44d885b0116 0x1fbc51887d11186) (w 0x1a8431a87f30d4a 0xc3c17088c70196 0x134417d88a289a3 0x226a268c1fb1136)) (q (w 0x2e422bec1fb05f6 0xcdc573865f182a 0xa6c0e28333066a 0x216c045881b0fee) (w 0x1fcc35287ef0fa2 0x227a2bfc8a305c2 0xd54164857f060a 0x229c2be88a30542))) (q (q (w 0x7ec44d82e109a2 0x18d43f389a51186 0x22aa268c8c70d42 0x16e464189df1b26) (w 0xabc2bec65f115e 0x85408681ad016a 0xb2c0df80c9043a 0x2541aa82a10592)) (q (w 0x7ec44d8099012e 0x26943f48a1514b6 0xb9c26886350fce 0x15f22bfc6a1118e) (w 0x32408680b5068e 0x7ec44d80970596 0x26943f48a1514b6 0x231c17386350fce)))) (q (q (q (w 0x8742bf88a70d42 0x2642688215035a 0xd1c32f457d812a 0x18bc6ee85668ca3) (w 0x291409d46a78d42 0x6dc51c82b30156 0x1a8403b805d068e 0x15f41a9805d89a2)) (q (w 0x25410a81ad0d4e 0x18d43f48a5b0132 0x15fc45384d1118e 0xd1c02e82b08133) (w 0x229c26886a106a6 0xd1c158405d8afe 0x17416486a7035a 0x15fc4538099037e))) (q (q (w 0x1f9c4d287e914b6 0x231c17384d10c6a 0x152c5c7405d8d42 0x1fbc3e8865f0b72) (w 0xa6c1ca83330736 0x1a94461805d113e 0x231c17386350fe6 0x69c0de40998d42)) (q (w 0xd1c6e382b10afb 0x2641a98355114e 0x1344350805f00ba 0x16240648dda80bb) (w 0x180c52281e905b6 0x13bc45588bb116e 0x6b44578c8313be 0xac405a85b90bba)))))) (q (q (q (q (w 0x1ec03082b30cbe 0x296c03c807700be 0x1f9c51787e9142a 0x228c46384d10c6a) (w 0x1a8406588cf00ba 0x107c5a685948133 0x128426b81a50792 0x22dc1e58a450952)) (q (w 0x39c4598d150972 0xabc08681150192 0x1e403b807b00c2 0x296c04d8097012a) (w 0x18d43f38a2f0fd2 0x7ec44d88c709a2 0x18604c805d1146 0x3240838b310971))) (q (q (w 0x1f1204ac09b012a 0xb6416d8ab70ce6 0x128c4598095163e 0xf0427788ab116e) (w 0x2d445784b10772 0x195c1a38061056a 0x1dc02f807b0132 0x230c0fd889b00f2)) (q (w 0x28bc3f48a1514b6 0x86435086350fce 0x17445184d1118e 0x232a02ec0cb119e) (w 0x32c467868116ba 0x2d7426e405f80ba 0x2e3a02fc5b900be 0xbd43c0889f0fa2)))) (q (q (w 0x17c05a82af0962 0xf0418486590cba 0x13544558499115e 0x226c06588cf0d8a) (w 0x3322030c05d03f6 0x140428280450532 0x1f342028b8f15d6 0x31e43d58a5b13ee)) (q (w 0x126403082b5035a 0x22bc26a88ab0782 0x22c40d83090d8a 0x17402f81fb1136) (w 0x233c59386a11186 0x2ec05d0196 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8053252101),(3,15089733908562725355524),(4,139101912670352),(5,1062978720179380399),(6,968378385838825631),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,106663500726384),(14,106663500726277),(16,153935386189829),(19,84628017358724685541613588),(20,484580037162635844347011856612615077806084),(21,229254751510547),(22,13423386818),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,92369178460297),(39,109961364504713),(40,13423149193),(45,15089778950057228369924),(46,145),(52,112161730035856),(58,14942214005766452543494),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,106663500726289),(83,15532383704339938705427),(94,1243008891927830546),(95,1243039678521843730),(99,85772108734610),(109,10256632915856673923090),(110,10256777031044749778965),(111,1121523864993988761),(112,10256777044239291965458),(118,819742003801809042),(119,963857191877664914),(120,963870386017198226),(121,963870386419851410),(127,1540282755445858323),(144,130869688371029469389119510),(146,470966416093421721140699818178605127696390),(162,1441185969377509405),(163,1441185969646010397),(172,1067465274222215312),(178,1270064574820999191),(179,120408738381878),(181,115463853326510728799469599),(183,188022595969094),(185,7969822187946138304648),(200,10805821596),(201,10805805208),(218,1315075283132653602),(222,94569275629730),(233,10846928735012546469922),(234,10847144907794660253730),(235,6004321182253668927820097734909960),(236,70124486727690471777525896),(246,819750800968704162),(247,1035923583082487970),(248,1035927981531660455),(249,1035927981531652258),(255,210015244632151),(257,3137917),(258,614080526323379183558149144696),(290,114859537981652103437107245),(297,130870204740245898366631972),(300,130857655943341),(302,12685025454),(314,1720571878760570927),(317,128452426897000134244384806),(329,13577375657530682105897),(334,11879694508),(335,11879678120),(350,227055460081734),(361,824250551969702036),(374,589329584920319404785757773849),(379,140754200363161),(413,1711436585461309485),(416,307032101584110996091390001156),(437,210015244214303),(438,1720444884227645487),(439,71939609554645283163668642),(448,139650796044470),(449,15906717853),(452,69827377897575),(456,1616862092597116990),(463,4686036004055114301500),(466,229252805451826),(469,15385025950923876761667),(471,1663173),(479,1950092726733447193),(482,11953868503918762827842),(483,69520023853911404654559382),(484,13691822274),(493,12027664488512367419458),(494,12027736546106405347394),(495,25233924137),(496,1071986469458370723),(503,963883583378350274),(504,1035945575462789314),(505,1035945575865442498),(506,14027440328),(508,231454446207012),(550,7343049350197241128486661276581930),(565,1657386792527847503),(569,12175351037690066329669),(572,188023938146383),(578,8781708647607618191522),(586,13577312605488443662409),(589,14462751801482010001480),(591,14027440332),(598,1396148323836420118),(605,60450460368278315520409607),(606,6288116494234483031871838868660265),(608,855785096552456355),(612,193132550251319538200571092998),(663,1540300897387798553),(670,139652943790294),(672,1541626550355567458638367574507524),(686,119989835645858775448993796),(700,732940295017623062850151170072),(702,94569476980901),(743,11806488233050225582105),(748,16913375466),(749,9777125665127778091014),(765,1720444883825049647),(768,2555858464789129534723152861593606),(784,210015244476471),(792,28991832114),(798,25233924151),(808,16980476091),(821,1720444884026638395),(836,93694961019345754533543961),(837,1477228511432826888),(838,14499438098204019703812),(839,1441182670104338464),(840,14647012050793696116740),(841,14794586003383372529668),(842,14942159955973048942596),(843,31133049917339089525612569),(844,14794631044877875544068),(845,15089787958356128956422),(846,544994935116857380),(847,197370860912734),(849,1612358492768493606),(850,3547457),(854,3252489),(855,1825610005947136739028914172723204),(856,14499483139698522718212),(857,14610163604140780027908),(858,14794640053176776130566),(859,14942204997467551956996),(860,15975105562108967944211),(861,14351918195407746891782),(862,1582216129875072045039775274549252),(863,14610172612439680614406),(864,129660762420795607546544150),(865,126034501461787381667807268),(866,140754200232089),(867,1914088669464338473),(868,15827747808692906000451),(870,3219733),(871,3252501),(873,3186967),(878,3449113),(879,1616836251590639624),(880,16980082797),(881,3547417),(882,3186971),(883,3219739),(886,28454961202),(887,28253634610),(889,3219749),(890,3252517),(892,3350821),(893,3186983),(895,3252519),(897,3350823),(900,3449129),(901,101167350997015),(903,3547433),(904,3186987),(905,3219755),(906,17614096474918247351157474233877225490),(908,28723396658),(909,3514711),(910,3121467),(911,3416379),(912,3416411),(914,3449143),(917,3547447),(918,130857454854183),(919,3219787),(921,3285317),(930,25233924121),(931,3285319),(932,3318087),(933,3318091),(935,981891382267494490),(936,12628761323979081256974991411682344964),(938,3187015),(940,3252551),(941,873800593164091450),(942,873790697559441448),(946,3449161),(947,3481929),(948,210015244632119),(950,3187019),(951,1035934577795940454),(953,927837191354384408),(955,544992186069606473),(959,3449173),(961,3514709),(962,1076469725167599760),(964,986390583580000411),(966,900826588974825544),(968,1053948976305422442),(969,12876169661212082176004),(970,1144020968852832382),(974,3514721),(975,1116999371088609400),(978,1585329197550215193),(979,3449189),(980,1720444884228071511),(983,3023207),(985,1896075923175522342),(986,4058747620860099223622),(989,3383659),(990,3416427),(992,3481963),(995,1135013769598091388),(1000,3481969),(1001,873798394140835894),(1004,13208440772759500111942),(1005,27985199154),(1006,106663500726356),(1007,963876983758012502),(1008,1603340847884378153),(1009,56830501066711308511998840672438583337),(1010,104465886945446),(1013,101166278271128),(1014,4169428064409286533161),(1018,1441184869328953369),(1019,11806425146921314607145),(1021,1441184869865873447),(1022,1121523314298650777),(1026,3137905),(1027,94569275646117),(1033,188421),(1034,101166345371796),(1035,1135037963753324746),(1038,27985240114),(1039,1071983717927633042),(1041,188022327468054),(1045,8486331036854419472534),(1047,923340188796805266),(1049,871606505891931988561775493152),(1051,6937416014008994462409692375793740),(1053,981891382267494525),(1055,100066833662009),(1057,1148548761762881719),(1059,1004420374849577106),(1061,1720444884026581023),(1063,9335119983614356635794),(1065,9371950409822120460434),(1067,1144036915261587631),(1070,1144045712428490966),(1071,1720444882952609847),(1073,15704498285),(1075,195720318378052),(1077,107603031895715890569510980),(1079,1720477324451766366),(1081,208915598762043),(1083,13135135749246232125508),(1085,13135225823437870047300),(1087,109411956125732189210689610),(1089,14094366414690983854139),(1091,210015244501051),(1093,128657491206250),(1095,14966989000),(1097,1071983718196175011),(1099,131403384914083),(1115,981897980142665818),(1219,12617809977),(1220,819747499278802998),(1221,101166412488852),(1222,1044962120431902883),(1223,10920981438528873594905),(1224,1071986469458452675),(1225,66527030607922),(1226,3121509),(1227,14462598659850004201478),(1228,1582191371073917402547305542893572),(1229,2089281327771555914135819929124868),(1230,1720444884026351671),(1231,1139541013624488080),(1232,4464621031426389368905),(1233,1860056472676450383),(1234,3383607),(1235,6161757490262521077810),(1236,188029843726358),(1237,1541626551262151142884897198227460),(1238,14351864145614343290884),(1239,1612350796187099174),(1240,8781708629464334024848),(1241,9335119983614021296272),(1242,1441185969377484837),(1243,93695551328666912121307177),(1244,93694961032856553415655449),(1245,3481957),(1246,59380205125682),(1247,3481959),(1248,2941239),(1249,272379151208766884959312298022),(1250,2089303614319446410256819423412228),(1251,66527030706212),(1252,140754468577483),(1253,93469495549991),(1254,1630363545428901930),(1255,9408915964909761839248),(1256,14056914439506498437162),(1257,1630371791967707210),(1258,1121523314097201315),(1259,1630365194897940522),(1260,1071985917487964323),(1261,9187383865151929393302),(1262,1769969080590188548),(1263,195720318345252),(1264,1603335349118509092),(1265,3383655),(1266,1121523314298765478),(1267,12819243180),(1268,136901479940246),(1269,1540287703718486095),(1270,1044962121573015718),(1271,572017632728244265),(1272,3137879),(1273,13209409044480025878607),(1274,22079807544),(1275,3514697),(1276,1720444882482847799),(1277,24093073464),(1278,3088681),(1279,3088713),(1280,23891599365),(1281,66527366152197),(1282,3088753),(1283,3088743),(1284,3383679),(1285,3137913),(1286,69827109437495),(1287,4686017992406457630776),(1288,1071983719337238697),(1289,130857387212871),(1290,3416405),(1291,486442641530585108),(1292,227055728287799),(1293,27716763698),(1294,1603418372179566597),(1295,100616656699542),(1296,25703686200),(1297,127558852329583),(1298,210015244476478),(1299,1040432681274597526),(1300,22817710085),(1301,3416445),(1302,3121529),(1303,3383639),(1304,3481897),(1305,136901949841558),(1306,1071984270166646953),(1307,1724940787072729136),(1308,139100973129882),(1309,227057674731582),(1310,572008835561480217),(1311,227057674674255),(1312,572023679438274616),(1313,1603350194404778020),(1315,130857387474983),(1316,210015244378174),(1317,136903694819497),(1318,21542936632),(1319,3088705),(1320,3449209),(1321,3468379733113864380441),(1322,2629943),(1323,3514649),(1324,991237),(1325,3416421),(1326,1607829052335882248),(1328,572023680512278584),(1329,544987237797265430),(1330,18858582072),(1331,210015244394575),(1332,140754200232119),(1333,927846537807249552),(1334,210562785607712),(1335,127005875314838),(1336,3137657),(1337,195720317820963),(1338,1071984270166909129),(1339,1153061707843354831),(1340,1153061707843297487),(1341,495455339551440964),(1342,210015244443710),(1343,1148521271623344282),(1344,1540287703718486089),(1345,1612358493171146790),(1346,1044962120432017571),(1347,196819494158374),(1348,180327490854917),(1349,196819964190790),(1350,1612358493171146822),(1351,6912909317),(1352,1540300897656692806),(1353,1720444884227842110),(1354,3615944684552136720404),(1355,1144036913717919911),(1356,3137893),(1357,1720444883556876367),(1358,208915598811195),(1359,13208364209366475923529),(1360,136904768684215),(1361,13208377722364716834889),(1362,3449175),(1363,210562785665094),(1364,69827109306430),(1365,23892639749),(1366,69824827408446),(1367,572013783363952702),(1368,210015244501047),(1369,210015244443703),(1370,13577871053491706396720),(1372,1071984270166843593),(1373,66526158290964),(1374,828762948092846230),(1375,1044962120431952035),(1376,70126220762173494508462216),(1377,3121273),(1378,1720444884228071518),(1379,1603340847549161545),(1382,14315015698961427202052),(1385,210563725279268),(1386,1612420069446180962),(1387,1148547112294277310),(1388,140204713124076),(1389,13208332681419566948390),(1390,17181941947),(1392,1769938845497073698),(1393,10330361346455935025160),(1394,100616455241791),(1395,1441182670775517215),(1396,11806488197316097802265),(1397,1657386792527667248),(1398,1603343596932317252),(1399,195720653922372),(1400,127558852591727),(1401,38387453335714659312222246),(1402,574469770350273861218443788359),(1403,210015244476475),(1404,12349374525),(1405,3615985224644760625177),(1406,1657386792662171721),(1407,136901815623844),(1408,208915598762044),(1409,12349374485),(1410,14631485603),(1411,2547993),(1412,195720251088973),(1415,1071983718196240547),(1416,66527702040612),(1418,140754200363177),(1419,16980475965),(1420,139652607492221),(1421,1121496923871953046),(1425,1657386792662171689),(1428,1540282755446136857),(1429,207265190436932),(1433,10920981429183024775176),(1434,207264250781718),(1435,15705358435),(1436,2810167),(1437,1612349146650828835),(1438,3449191),(1439,3137895),(1440,3137847),(1441,13208364209366475661353),(1443,1720444884228038743),(1444,210015244501023),(1445,140754200223897),(1448,1612350796187099206),(1450,9187446923243293974664),(1452,25636626463),(1453,572023680713678942),(1455,563012083210747952),(1456,1121499672852316308),(1457,1612349146650796070),(1458,90717830348898),(1459,1603350194002083876),(1460,4685914397519326462002),(1461,4058747620860099223625),(1462,3456755716564354659121853792878012350811127812),(1463,12654745688531666354198),(1464,4685896380919646142489),(1465,572019280922140745),(1466,4685981958111276752969),(1467,1612349146651091017),(1468,210015244632123),(1469,12101573075742046625860),(1470,534854781291855223646099546248),(1471,3023169),(1473,1544791303614152742),(1474,1477242805889343558),(1475,1153061708111864030),(1476,96718235033275085355417632),(1477,1657393389933281360),(1478,188574767890526),(1479,1657386792527724585),(1480,1657454962584191017),(1481,1148557009912447198),(1482,195724143591527),(1483,12617973797),(1484,1148520721598955670),(1485,140203706269759),(1486,1582161660512826952449269436645382),(1487,1148556460089524446),(1488,441404446367858738),(1489,8634076146023695745178),(1490,9150512897751291920504),(1491,1153061706769293471),(1492,486442641530626098),(1493,20871659570),(1494,1153060608734486672),(1495,11437247068867953836070),(1496,1396148323836420134),(1497,1396148323769196582),(1498,1053944575775555645),(1499,101166076854418),(1500,13577366650333239763017),(1501,1144036913717919918),(1502,1585455091161882656),(1503,1720444882482815007),(1504,1040435979809480854),(1505,11585127268431583174682),(1506,1040435979876753577),(1507,4612194985665668546608),(1508,196819964190758),(1509,8389501012),(1510,6789163017631221293095),(1511,500955134281426225119985460445264598589538),(1512,1053911039865626708),(1513,1058450378654703779),(1514,69827109437531),(1515,1720444883825385566),(1516,1720444883825385563),(1517,140202632265839),(1518,1148547113099706558),(1519,855787295844180133),(1520,563016481123041336),(1521,210564866211900),(1522,1724930340168327193),(1523,8560118009301034106919),(1524,684594977753718807),(1525,777497073694332478412865028122),(1526,127558851878983),(1527,855787295844130979),(1529,128650444644436),(1530,1058450378654703791),(1531,11437233557518980358191),(1532,3121495),(1533,8560118005452407636017),(1534,1785981),(1535,25300844594),(1536,11437481256048577101871),(1537,8744810636617775857818),(1538,1058450378654703789),(1539,1062978720179642575),(1540,1711563583819587691),(1541,1071983719337287846),(1542,230905965371454),(1543,881501563540767069599198150660),(1544,1053937981793312933),(1545,8539483772722273414750446920589334),(1547,8781708629464333967504),(1548,8560293671679284551816),(1549,11437260581316170539046),(1550,139652608213087),(1551,119861129764959),(1552,1148549311249539162),(1553,119861129502804),(1554,15435849812),(1555,252562438029986288850331385860),(1556,1603422221811597380),(1557,25703497778),(1558,4685914399166714798130),(1559,10921224623563372568584),(1560,140203772371028),(1561,1148549309102055482),(1562,1153058407294886041),(1563,23623090193),(1564,1153058409308414153),(1565,1144014369366466619),(1566,12765570287404727853075),(1567,180333329653767),(1568,123875410563966681466545386598760192196612),(1569,210563053871159),(1570,1657386792527667241),(1571,12618392663128474837017),(1572,1076477972109123778),(1573,11437553315291949621270),(1574,4058765638007387775049),(1575,12961514543364230834515504117107965956),(1576,11437260581316103315494),(1577,3137857),(1578,12212086874558538317828),(1579,128656283091025),(1580,1657386792661942313),(1581,13208440772759499759657),(1582,1441214007192395801),(1583,2679109),(1584,968378385838825625),(1585,11806425148020893351977),(1586,17115392637100354808231985657279463428),(1587,13577312604388932247593),(1588,4665206772184756009858194104090628),(1589,1769961385753706500),(1590,202317723713613),(1591,12101424440460393652249),(1592,7600842276523591581840),(1593,1441185969646010399),(1594,1153058409308299417),(1595,128657222557782),(1596,1603340846676647972),(1597,210473382429295761660389146628),(1598,10920972421984172711972),(1599,136355146301539),(1600,1333096278779002897),(1601,186922681573396),(1602,837765199746654375),(1603,188025011888150),(1604,12212095882857438904326),(1605,1477227411921223688),(1606,572013783364001862),(1607,628930063954438724548272832666),(1608,24092885042),(1609,1540282755445907475),(1610,510089935508051612032952303656),(1611,118478235595455469220659206),(1612,17613853160288775911932482322849480708),(1613,11806479191216354689049),(1614,1720444884228071486),(1615,6369374852115496924540640952549399),(1616,130857723322411),(1617,12101964876264102830088),(1618,15384854805890357084186),(1619,2629947),(1620,855785096552505507),(1621,1071983718196240559),(1622,193520355352608),(1623,130857386434599),(1624,1585329197550215197),(1625,14352044296198253010978),(1626,1657386792661680173),(1627,28253675570),(1628,1121527164602867913),(1629,7969822189045649948808),(1630,2810185),(1631,279798931323641768027426439172),(1632,900812292034797608),(1633,1540282755446284355),(1634,1544778657552711748),(1635,1582191376212774491127563522457604),(1636,9777116656828877504516),(1637,12101528030949210136644),(1638,70126184012817579273388168),(1639,1441185968840581145),(1640,11953868503369007013954),(1641,22951944199),(1642,1603343596932210761),(1643,1720444884227678255),(1644,202317723713553),(1645,1697919189308506192),(1646,572019282264440900),(1647,14094366441079263076446),(1648,8376828300067538385168630506635268),(1649,99135717629538678218235929),(1650,11806425148020893351983),(1651,1657393389933035568),(1652,1342130966160039973),(1653,180333329285137),(1654,7600842271575050961040),(1655,11437233557518980341782),(1656,1927017100693637863179502787624964),(1657,75263528319747960587092117),(1658,188180185631299740482142339076),(1659,1657393389933281375),(1660,38387564232380473602957353),(1661,136901949841574),(1662,7158066364011812626543),(1663,3023205),(1664,4685981960860928081961),(1665,24764162104),(1666,4464621033075992297528),(1667,4612194981814089474089),(1668,104466155413658),(1669,5152306508794978699555850066518087),(1670,1540282755446251587),(1671,17115575191167699038926681480905146372),(1672,7896035226495579521170),(1673,3800470679781103681558),(1674,188022595969046),(1675,1720477324451766359),(1676,4058765638007387775046),(1677,1724175665335251888982071854546948),(1678,1121515067961442473),(1679,75264229494198190269325506),(1680,75264413961638927364800678),(1681,1153061708111863998),(1682,616564566909576834078380908669),(1683,140204713124028),(1684,1751954682080706564),(1685,2695489),(1686,6789090951241090211863),(1687,139100771614868),(1688,11437553313642615029798),(1689,1720444882751512638),(1690,1148547113099509926),(1691,151103483226555375015700246368043690672132),(1692,68727597793340),(1693,208915598770235),(1694,911217564834510596294926811183),(1695,119988322769652000655196164),(1696,210015244656719),(1697,175926021652509),(1698,1540282755446136863),(1699,12175256455500821782597),(1700,106663500726397),(1701,21103076649220552562976365720838914052),(1702,207263780880406),(1704,93696436745360302324047897),(1705,1630372891680661546),(1706,1121523315305283753),(1707,1049443179064270998),(1708,29621892593281207156228121),(1709,544969643799281696),(1710,1148547110146531482),(1711,1144045709810909342),(1712,8707921675158453280930),(1713,13208364209366475989071),(1714,8781695141206178521257),(1715,1657386792661884976),(1716,1657386792661884969),(1717,1441196415140692016),(1718,1153061708312830135),(1719,279798931434322232469683748868),(1720,66528037658660),(1721,1540300897656692758),(1722,4685981960860928032809),(1723,1720444883825385534),(1724,231455721185302),(1725,7158066364011812724839),(1726,1153061705091506343),(1727,968378385771577503),(1728,8120975410),(1729,1333096279047479334),(1730,1540287703517159497),(1731,963855542610223250),(1732,25502392365),(1733,837765199679496354),(1734,851282594758877330),(1735,8121049138),(1736,1720444884026613847),(1738,2292105426830165765949484571869188),(1740,1139540456217493529),(1741,122609909039255),(1742,12349374616),(1743,7748648061242066603105903297617970),(1744,544997684500004920),(1745,1032561982267463007473930125316),(1747,23891640325),(1748,767598993546580010801077567526),(1749,544987785875390520),(1750,927841590474686518),(1751,1071984270166581417),(1752,4464621033075992100905),(1753,4706056358709443480132882172936336),(1754,136901613977737),(1755,136904701575337),(1756,1062978718233223331),(1757,112162871140496),(1758,918837140670152848),(1759,107212853936277),(1760,886441843551791801869598670889),(1761,4169459615997574684745),(1762,13355951676603929215050),(1763,139100973129898),(1764,1153058409375260841),(1766,207264250781766),(1769,96723400130639419113193528),(1770,11806407133622383869997),(1771,981897980142665813),(1772,101166076854423),(1774,16980074605),(1776,11806425146921113165856),(1777,71939757146614470372851874),(1778,1720444884228071483),(1781,117269973957713831009583108),(1782,104465886814358),(1783,1441211807900737568),(1784,508958439838654489),(1785,210015244443679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2443416,get4 s2443416 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2443416 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80202fc1bf1445 0x2a6a030c24d0492 0x5441540778a3e 0x31ea03ccbb71bb2) (w 0xbec16d407b8bde 0xdd416b408b81ce 0x25e1db8444812b 0x12d204cc3671835)) (q (w 0x321c4ac409b8a32 0x4463840cb930a 0x86602e8a6a83f7 0x3c0098011103d) (w 0x2bc6c342f580ba 0x134655c82f48943 0x4400780130edd 0x69c6c544dd80ba))) (q (q (w 0x1a861408c848aff 0x1f621d1c3a319a1 0x123424246a78aae 0xe9e1d38c26890b) (w 0x31a2354c5511b89 0x178c62647359082 0x1ce601a8c648e6f 0x1a5a3bec0371a1d)) (q (w 0x8c2a0469785c6 0x1f163178da28a83 0x184630880870c25 0x184e02e815100d1) (w 0x34023e4c59b10ed 0xa846cf47d98b76 0x7ee02e81fa9037 0x5fc3c248278512)))) (q (q (q (w 0x21de13f821c90b7 0x1084211845d0791 0x4c00787c69137 0x185244fc05d0022) (w 0x331454048a38516 0x229e1e983c10932 0x19e2455c60b0cf5 0x22aa457c5390c12)) (q (w 0x77c16b48ab86f6 0x22ee6488b509167 0x115e23d8457093d 0x33b223dc54f0ac9) (w 0x326a45fc05d001e 0x4e2461c2e506aa 0xb9408048c7815e 0x5fc1bf48cb831e))) (q (q (w 0xf041e98a7a919f 0x291622183ee9447 0x27ba52fcd1f0b05 0x80c4434a6b8bea) (w 0x202433742039a76 0x7ac2c1466f8fb6 0x2ade0ee821a94f7 0x2dba55cc18b197d)) (q (w 0x2ffa564c3670542 0x2b3e31d8acb8542 0x107c568c04b09b5 0x6746594adf8836) (w 0x50c2de8acd0ff6 0x306c18e831b08aa 0xce41508d3b0676 0x26943f4871f1456))))) (q (q (q (q (w 0x50e3f986a50fce 0x1aec37a8c0f1a79 0x6d219dcacd0d66 0x2a72585c1c9039e) (w 0x1bec3784b0d9456 0x2ffa589c1b503a6 0xa846c74b1d8aa2 0x2c86097832e963f)) (q (w 0x19fa463c179118d 0x5c0774b258c1e 0x20c04383ef164f 0x2cbe07482de965b) (w 0x1ae24f6c58f13d9 0x1ac434680b90236 0x46e2c685828173 0x10fe00c843f0475))) (q (q (w 0x1ae624183b30889 0x2d1a598c51b16e9 0x19625a2c9bf101a 0x8e25a3c05d175a) (w 0x1b3436a4b4d8506 0x2d4e1738b6c969f 0x4c3ad4b5786aa 0x2d7602e8011001e)) (q (w 0x8e25b6c2991969 0x8e62da85b1050a 0x1740078013109d 0x2dd61b0866c96df) (w 0xe462f583911505 0x2e063368b3f1791 0x17341d087c50d65 0x15a42bb82c90b96)))) (q (q (q (w 0x296c4f189a513be 0x6b410087070e0a 0x21442a781c90562 0xccc0a288c91122) (w 0x333c4738309072a 0x331425c47058536 0xcac142867e975b 0x216c2c14bf186ee)) (q (w 0x216e02e82db0b0a 0x303e02e80131929 0xc94034843d09d9 0x305602e834b0692) (w 0x309e02e899f0b65 0x107c20d84d50099 0x36ea626c05d0b16 0x129c0764c6580ba))) (q (q (w 0xb9c0a1863681db 0x31a61b0897e8287 0x19ec638c82705bd 0x14d429b8ba4990b) (w 0x4c1024ba580ba 0x98c15b420580ba 0x2d9e2a88b669923 0x4c008803f0b0d)) (q (w 0x325602e81fb001e 0x26ca659c3e50b0d 0x1744cf49b380ba 0x1a602e8068933f) (w 0x13a3c2c05d0f09 0x174026404f80ba 0x273e02e89ce809b 0x4a4d8c05d1361)))))) (q (q (q (q (q (w 0x174007401380ba 0x4602e8010801f 0x33b260bc05d182d 0x1740044cb580ba) (w 0x331602e8db28013 0x562668c05d1b79 0x1746da415980ba 0xa8c0e08d3080bb)) (q (w 0x9446ea4ced85c6 0x343e17888f29a03 0x154458085c313a1 0x99422d85de93a3) (w 0x347e4ec85b31366 0x1af2698c3611211 0xd240344d4f8852 0x5ec09d4d878696))) (q (q (w 0x183c33d4d8b865e 0x6e41a682b69b27 0x23cc62e88da9b2f 0x242416b82f905f6) (w 0x426cfc35306aa 0xd5418d42338466 0x36961aa81429b47 0x16126d9c04d0839)) (q (w 0xac2624c5831892 0xa6c6674db5836e 0x36f62dd89529b77 0x1a7e2fa869f0d45) (w 0x2c926e2cae7197d 0x95c11e4dcb86f6 0x373e0d582b104af 0x374668881db0079)))) (q (q (q (w 0x234a6eac2f311c1 0x5626edc2f305ce 0xd246024ddf85f2 0x1b1426a85968693) (w 0x12ac3b74c0585ee 0x964350476f8952 0x3141594de78b6e 0x35366a686349bd3)) (q (w 0x22fa6fac0510225 0xb5a6fbc60d0c1e 0x37ee0f58df986f6 0x6f26fec47d07dd) (w 0x2edc0638dff80c6 0x380e17c88b29c03 0x87410d825b0539 0x38165268dba853b))) (q (q (w 0x32fa703c6870cf9 0x443ef4e09866e 0x2f1a705c013001e 0xbe45e24bc78536) (w 0x181c30288be9c1b 0x26d414b82089c1f 0x3c00987949c23 0x38561f585889c27)) (q (w 0x161270bc7590d65 0xdf46bf4e19904e 0x37dc70a803a9aff 0x2cbe6bf82df165e) (w 0x32ca70dc0eb1bed 0xdf40094cb38c1a 0x77c16f4e1d86f6 0x1c7638e831c9c3f))))) (q (q (q (q (w 0xb7c59784cb1125 0x281462c44cb83d6 0x2cbe49784990c7e 0x318a710c3af083d) (w 0x4746204e2385e2 0x31066818aea823b 0x3102681cab90735 0x286a620c2f10536)) (q (w 0x6dc55b4e258552 0x25e42dd897e956f 0x389e2dc83af0b62 0x384a45dc5571175) (w 0x17dc2ba4e138022 0x27ec5e44e29838e 0x16ec2a889bc93f7 0x5e405780f29c57))) (q (q (w 0x5fc0bc83309c5b 0x2c866328b209c5f 0x1a2718c99b0591 0xb9c6d0434b8696) (w 0x1174204848e9c67 0x6aa71ac3c9005a 0x13b419482b1041a 0x29dc2ca81b7075e)) (q (w 0x13b271bc5350d0e 0x14d471b8325075e 0x13b4192865e9c6f 0x10d46c3865e9c73) (w 0x140c49f4e3b9c72 0x38fe28189469c7b 0x36ec720c6a50f59 0x236461888f10aca)))) (q (q (q (w 0x390e4318e3f0a06 0x155c2b28e410e09 0x25bc4bb88ff0b76 0x3014721897d122a) (w 0x1644339864d05c2 0x36e471a84150b16 0xd4c1dc83af005a 0x14d471d8e3706ea)) (q (w 0x2bbc4a94e378032 0x33744a34e4192aa 0x25da721c94d128a 0x39164be898519ba) (w 0x25ec723c551138d 0xc140634e4992e6 0x15aa725c2b1056e 0x7fc4a64e4d90c6))) (q (q (w 0x39343d185031412 0x35c44bb4e4d9c7a 0x39344be89811c9f 0x18442bd81ab035a) (w 0x13b471a83290bc2 0x642518db91c76 0x38d61dc8e37075e 0x38ee72285031c85)) (q (w 0x38ec721c6850cb1 0xebc6dc8e350a1e 0x260a71ace370772 0x1fbc31a8975193a) (w 0x38ee3d189bb1412 0x39163348a990ac9 0x123a726c51b12ad 0x2522728cdb90c22))))))) (q (q (q (q (q (q (w 0x140c4a64e538a06 0x18d450587a89cab 0xd4c7228e549417 0x391659b850f10c6) (w 0x16ec2b28a990f51 0x25f44c2895912ee 0x39663ec89689caf 0x2cdc72286511cad)) (q (w 0x10242c58e510a62 0xebc016845d1b72 0x38dc00c83b90792 0x1cdc4b845319c6a) (w 0x1cde49e897f12f2 0x38d64b583d3126d 0x25fc4b5869f12e5 0x38d42fa8d189c6f))) (q (q (w 0x34664bf896b12e6 0x1ea4722cc531b75 0x254447b896911be 0x1cdc4ad4e5192e2) (w 0x25fc28d89548e6f 0x396e28d89509caf 0x39764c2851b12b1 0x36d272fc3070561)) (q (w 0x39544c24db5860e 0x294431a8e529cc3 0x1f22731c6691016 0x25b44c08d771532) (w 0x14d42764a9992ea 0x19409c83851ccb 0x6400a83c9075e 0x14c62988087010a)))) (q (q (q (w 0x399e4a285571285 0x2ee2734c5570ae9 0x25da5dccaa30f5e 0x218c2b24e6b95de) (w 0x39ae735897c9cdb 0x6b44e34e6d9cda 0x25c456d893c9cdf 0x28246bb4adb92b6)) (q (w 0x39ce0a881389ce3 0xe1273ac3891249 0x4273bc085010e 0x6aa73cc37d06f6) (w 0x39ee00882190506 0x39f60c1817b09d9 0x640164e7b9cf6 0x23ac6dd88d29cff))) (q (q (w 0x26f43d682a10d4a 0x1a946dd4e818aca 0x3a043d688ed11aa 0x2cdc4318e3f0aca) (w 0x25dc2dd8e809d07 0x2cdc741892912fa 0x19640db8595180a 0xd4c73c86751126)) (q (w 0x4e427680110516 0xf7c4c14e81802a 0x28243f786691202 0x143c2b487a31376) (w 0x2a644c14e83966e 0x3a1659b89c71533 0x16c474084a30a85 0x4409c828b09da))))) (q (q (q (q (w 0x39f40328e7b002a 0x641dc83c9075e 0x39ee2988e7f0812 0x39fe14582830b65) (w 0x199c72b85eb1cb5 0x278c4d74e818cd2 0x245c43d81c90f46 0x26144b8897912fe)) (q (w 0x39644b54e879202 0xe246bb89729cb3 0x3a2472c88f69d13 0x39662b487a31412) (w 0x25ba62dcb3f18b5 0x39643d189771ce2 0x16447438b370ad2 0x6ac44981ad1d0a))) (q (q (w 0x864145837706e2 0x13b409a83290022 0x39666dc83531c72 0x391e4bc8e471305) (w 0x25ec47e87d912e9 0x19a44058a510c6a 0x163c0d581ad1c8e 0x391e118850f0b16)) (q (w 0x36e474181ad0355 0x38cc48b4e7186a6 0x852719c97912fe 0x294431b82e11cde) (w 0x39c471986691016 0x2cdc28783531532 0x8c410c86511b72 0x441b8827f06ee)))) (q (q (q (w 0x16ec4be4a998306 0x39b2719c86312ee 0x3a1c334880b0f4e 0x1644328850f166e) (w 0xddc1b88e471532 0x39640c180110432 0xb46dc84170812 0x641a983b9075e)) (q (w 0x42298ce7b0a62 0x297254cc37706f2 0xeb40164a5d8086 0x19c1a843ad8812) (w 0xe244bd435180ca 0x391e28189848813 0x25f272cc8630ca9 0x1fa576c97715da))) (q (q (w 0x452736c4a90956 0x39be05780ef1ce6 0x39ca738ce531301 0x19d432c4e738156) (w 0x25e4577897e9cf7 0x3a162988e6c9d07 0x4c007882f0791 0x3a1e6a4889e905f)) (q (w 0x3a267328013001e 0x3a2e25484ab0101 0xebc745882f1d11 0x3a261d78e7d070a) (w 0x3a2c4178e7b09d9 0x3a241c283af1cfa 0xebc73e85311d0a 0x39ee0e489ae905f)))))) (q (q (q (q (q (w 0x164400d8c0f09ba 0x1fbc31a82050b16 0x21ac3d189bb13c6 0x227c01687910b86) (w 0x3a2c6d68013001e 0xebc73e83b906ea 0x6c71d8aee90d7 0xee425584a90f22)) (q (w 0x1e5271dc86b06a6 0x12a401687c71a4a 0x35ec3ca4d258956 0x3a26255876f0f8e) (w 0xdba746c00f0035 0x349471d436f8b1a 0x3a14417853110d6 0x128c255885290d7))) (q (q (w 0x196433a85310952 0x20bc1d7886b1c72 0x349618282b290d7 0x248c4938da11249) (w 0x255c665896c9c73 0x27dc3f7863b1272 0x3ba71dc7ab1376 0x21c1bf4e85815e)) (q (w 0x3a462ab89929d1f 0x2352749cd490f8d 0x208274ac91d1652 0x12f447940218042) (w 0x17ac49244bd9212 0x185c17a4e979242 0x24846e088ec9d33 0x1e7c55487949b83)))) (q (q (q (w 0x3a6e59f8d768f2b 0x260c4c0840912d9 0x3a76255807c8813 0x3a7e27683290b69) (w 0x2646145899100fd 0x1e54750c58b0c31 0x4c287802d0102 0x26442d88677091a)) (q (w 0xebc73e84ab1d3e 0x20bc435853106a6 0x1e5663282b68a63 0x2cda417c2a11379) (w 0xbec15a486b8b12 0x38161798e049323 0x235274fc28b0cf1 0xad2751c91d01a6))) (q (q (w 0xbec0634ea585f2 0x36ea753c2b70562 0x5fc45f4ea994aa 0x16d422086189d57) (w 0x39fc1178ead8b66 0x3ac628d89529d5f 0x3ace4b585f512e5 0x3acc2f585e512d1)) (q (w 0x2fae5f5890e9d67 0x366a75ac5031289 0xd6c4914eb785f6 0x3aee1ad89289d73) (w 0x3af649483671229 0x3c65a81fb05bd 0x3afe0f582de996b 0x22fa760c367120d))))) (q (q (q (q (w 0xb6416b803b03ca 0x254c75c8a7c9d87 0xb7c75b82d69d8b 0x3b1e1aa89149d6f) (w 0x25644b78a811275 0x3b2e73982b69d93 0x4cc16f81a900f9 0x8cc2d9413382f2)) (q (w 0x3b3e1b089029d9b 0x3ad2768c6870cf5 0x1fa452d8e6b10ce 0x1622769ce710c6a) (w 0x3a120f0c60f03c2 0x77c16b82df05fe 0x38cc7694cb5996a 0xbd2769c3b91d0b))) (q (q (w 0x19c469a85b30502 0x2f746038d230a6e 0x3b560418618980f 0x13740088d7b1c25) (w 0x16d26bdc00f113e 0x13b276bc5b1050a 0x3b6609c8233091a 0x199c72b8cf71d79)) (q (w 0x1f9c3e88a090cca 0x398a67bc6350fde 0x2604726891306ce 0x33de7308cf7124e) (w 0x33dc75b813309d9 0x33de2f084a30c06 0x33dc30c85371c0d 0x8e40d48ed9010a)))) (q (q (q (w 0x19c2d885b51dae 0x12ac1e483af00ca 0x20ca30cc5311da6 0x2434469847b031e) (w 0x240a67bcddb1222 0xa845b84e639d2a 0x3a56004865e96e3 0x224c40f4ebd887a)) (q (w 0xa843ed4ed385ea 0x296c59b8cf71db7 0x3240878d571cc6 0x1e743528e41096e) (w 0x1fc43f98a5b145e 0x165431a87e90fce 0x26f4150891299ef 0x2e944bd85bb1c06))) (q (q (w 0x2df276ec92712ea 0x33dc06382ad1d86 0x3b4c2ca8b371dba 0xee429a86710322) (w 0x19641d684a30a62 0x105c20a865f0666 0x4e4276850f005a 0xebc25583c900ca)) (q (w 0x186432c86850c32 0x16d476c82388273 0xebc25581390b62 0x4e61e4806700ca) (w 0x271c190859f17d5 0x18bc4e342ad8e3e 0x15442dd882e8643 0x167e49389751226)))))))) (q (q (q (q (q (q (q (w 0x296c19082ad0ad5 0x18d46ed87e91c72 0xabc72481150b3e 0x2f040d581ad0556) (w 0x5c40bc86150af6 0x14dc276867f022e 0xccc1d785310772 0x21420b84150cbe)) (q (w 0x390c0418067047a 0xf24016813900fa 0x2aea0b8c6190956 0xd54483423d8296) (w 0xc861aa8910855b 0x271c2b285cd19e9 0x18d465287e8882b 0x105628284148b3f))) (q (q (w 0x229448d89251866 0x20be31a87e914b6 0x241c48888a10829 0x20bc2cf862f0542) (w 0x8431a87e914b6 0x105631a87f114ae 0xc644dc87250e61 0x239448982a106aa)) (q (w 0xc1420a892712ae 0x4cc0fa821505c2 0x13b42ca825d022e 0x14c41dc8537180e) (w 0x197c19983ad0946 0xb40ca84170892 0x6a411085b10792 0x16d42bf84ab00fa)))) (q (q (q (w 0x20c30c83af02e2 0x186432c86850272 0x5c644b8e6c8273 0x250c49f8a811259) (w 0x10560f282de875b 0x105e4828ccb1219 0x18664828a811219 0x24144848499082d)) (q (w 0x20be6f088f6882f 0x92e315824b0c45 0xb7c0fd84150079 0x254459488de938f) (w 0x301e17c82b097d7 0x2492652c51b1239 0x5e42764ccb958a 0x390e726898299ef))) (q (q (w 0x248267bc18119ed 0x140c48d4e4986b6 0x30ec4954e4d9252 0x2be057803a9877) (w 0x248a4e3c4ab138d 0x3922441c8831996 0x22fc16e4ccb8bea 0x332c75c42dd83f6)) (q (w 0x3ad44bb4ccb8cd2 0x3b7e1ad89189dbb 0x2a02770cc6100f1 0x2dec49d4ee38a36) (w 0x2dee4b7895912fa 0x2de25d9c1c91765 0xc240634ee58bd6 0xd44773c2b70562))))) (q (q (q (q (w 0x140c4b74ee980ca 0x3bb6281897c9dd7 0x250a777ce3d12b1 0x1f343124ef19dd6) (w 0x2bb414d85e314b6 0x3bb428188ff12ee 0x3bce59b8e331dd6 0x15a419c89951cb1)) (q (w 0x16d459b8ef31296 0x3ba40d681bd034e 0x164472680670956 0xee41e4802d075e) (w 0xd5448649958272 0x1c9439f87049de7 0x24545d9835505c6 0x3bde56c81389deb))) (q (q (w 0x265477cc58b0059 0x3bde09c8ef7132b 0x25fc4808d07122d 0x23e277dc92b12e2) (w 0x3bf648789690fda 0x25fc48087ed122d 0x4e277fc92b12e2 0x21476c4995932a)) (q (w 0x8e42da84ab1d42 0x261276cced70b62 0x17ac4f74efb9df6 0x25f447f89151e03) (w 0x1f46bd4f0392de 0x215a6bdc07f0102 0x1f644a94857810e 0x3c1672b851b11e6)))) (q (q (q (w 0x285a783ccf701dd 0x389e1dc894d1c4e 0x2cf42ba8c8712a1 0x3acc66f880b154a) (w 0x379c59b8e371c4e 0xad4287885d016a 0x6fc40384ed1dc2 0x28cc67d80c9118e)) (q (w 0x243c3ec8910918f 0x1bbc6e082a111d6 0x3c14441880b167a 0x3bfc2518ed9166e) (w 0x162c463858b0b22 0x14c41dc802d0b22 0xccc32c86431dee 0xd3c0048459069a))) (q (q (w 0x4e64ca81390cbe 0x242222cc3611225 0x2544479895314d6 0x220e13a86bc8fb3) (w 0x3a122b5c1ad0ad5 0x19441dc8e931b72 0x231e09c83af0956 0x265619581a71dcd)) (q (w 0x25bc4be8c6712ed 0x20043e68e5911fe 0x38cc2b289bb14b6 0x36e44ca8333166e) (w 0x231c2c8858b1d26 0xee41e4802d00ca 0x14c41d784ab0ca2 0x42c15841398272)))))) (q (q (q (q (q (w 0x2f7c3ca4531856e 0x8dc19848c798ca 0x25cc6f088f8932b 0x2f7e3de85a294d7) (w 0x2432633ceed128d 0x31a44884cdf86c2 0x25f42f2898498d3 0x20403e8e989b73)) (q (w 0x1a5c4744dc180fe 0x240449e895b122e 0x337c728469792e2 0x16226f0c97112d6) (w 0x28da713c489091a 0xcc251bcac50bca 0xd844874e51826a 0x3a4e75986649d0b))) (q (q (w 0x2a7a193c3270b69 0x25cc7598e99968a 0x25a44bc893512a6 0x3b862dd8a369db3) (w 0x262277bcab1121d 0x2a044a9498985ce 0x2b146344f0592d2 0x166277bc6691dee)) (q (w 0x3c1449a4f0983c2 0x15442f28dc29e0b 0x1992786c5bb1e17 0x36347654ccb9996) (w 0x3b2e2a889769b1b 0x25dc49d8f0b1295 0x3c3e28189069e17 0x25f2788c1ef19f5)))) (q (q (q (w 0x23fa785ce331e16 0xc0c7834f139646 0x4e625481389e2b 0x2eca78bc18b132d) (w 0x245c4958e7b1382 0x27064b8890112f2 0x3a62763cec71251 0x6c3c687910aae)) (q (w 0x4426e8e0b1d66 0x18441f8848f1c26 0x23c40e4890687e3 0x3c666328ee69d33) (w 0x185278dc4991259 0x242984f1d80fe 0x3c861ad8c3a9e3f 0x3c8e49e8d6712fd))) (q (q (w 0x3c964b686a712e9 0xcb419782830475 0x81600782049e4f 0x3ca61b983710021) (w 0x3cae49d85031259 0x34241a181371d4d 0x11644c1434380c6 0x3cb64df89ae88b3)) (q (w 0x337a797ceb30ccd 0x19a43328c690bd6 0x337e0d48d6098d3 0x358466f81e51d59) (w 0x1f3c59e86a699bf 0x15ca23ac46b08ea 0x38c01d45598ab2 0x1a9e19c8bc681c7))))) (q (q (q (q (w 0x24425e3c7c11019 0x23aa756c925133a 0x188a798c9111c46 0x246a799c97318ae) (w 0xbcc4684f3596f2 0x1a8c4b94f3785e2 0x28ac60446a392d6 0x11c46a34f3994b6)) (q (w 0x3cf62908c7a9e77 0x3cfe1e185d10ac9 0x15f2285c50b1a95 0x31cc4cb457d84aa) (w 0x1ac2639c6b10682 0x10f42314d4b8a12 0xdc01a85769e83 0x1744229847a9e87))) (q (q (w 0xcfc0a345d194b6 0x1a219fc7f30d4a 0x11542b24f45845e 0x14846a589969e8f) (w 0x140c4564d4b8a3e 0x3cf628f8f3c9e93 0x3d12285c5d10a15 0x3d16196832b025e)) (q (w 0xd2e7a283490695 0x303a7a2c4690ae5 0x4e42314c0f801e 0x23c048839a9e97) (w 0x3d3e154877c9e9b 0x28246c482751a95 0x1f9c51585d1137e 0x82213ac7e90fde)))) (q (q (q (w 0x140c4c04d4b808e 0x3d4625189569b13 0x16d2590cb2100d1 0x3d565908f53887a) (w 0x23445883d30805 0x93432a4f578126 0x169a7acc5d31622 0x24ba7adc22b085e)) (q (w 0x3af42d84f5d8a36 0x22b41e08cea9d7b 0x296c6ee8ac69ebf 0x31a6eec6350fd2) (w 0x1e242764f61802a 0x3d8e141832c8f13 0x3d527b2c43d18c9 0x26b27b3c1bd034e))) (q (q (w 0x3da65668e259c4a 0x3dae4a383891295 0x5560aa81570565 0x23044be8f590a15) (w 0x199433485eb0bfe 0x296c5008a2b0a9e 0x1f9c13a8a091536 0x212444486350fd2)) (q (w 0x24520abc3891182 0x199c1a983610fca 0x2a0c0df897d0bd6 0x1fbc3f389bf1412) (w 0x3dac0ab897d0c6a 0x55e2ca84091de2 0x266a13ac2370355 0x12ac6e844098056))))))) (q (q (q (q (q (q (w 0x2d6c4b7450b8952 0x55e0ab8e608fcb 0x267a5adc3531b8d 0x3d666928dd1818a) (w 0x197a7b6c3470ca2 0x16bc0d54f599eb2 0x30c0a8884f09da 0xd3c15882b7041a)) (q (w 0x30e25480651d2a 0x28246658b791949 0x19741a386350fce 0x1a145a38eb3168e) (w 0x2d1a106c1570946 0x1a1432e45af8d0a 0x2cf43e88bce994b 0x2de4405880d0f4e))) (q (q (w 0x16ec6528347124e 0x153c0ab85af12ea 0x8344b6897b0bd6 0x164c2ca804b060a) (w 0x16be2d78156979f 0x6d46a3874b0ded 0x188c22789b508d2 0x159c7928b3b0b42)) (q (w 0x1ef43e886a50aca 0x203440887a7167a 0xb946bb880b1012 0x17ac2a7891308b2) (w 0x11a64ba85bb12da 0xbe43a5c4a30a15 0x7d426f85af08d2 0x2f3c472897b0b2a)))) (q (q (q (w 0x1da4481420d841a 0x153c588446996f2 0x1da611089ca8b5f 0x1b024d9c9b30cb9) (w 0x6241af851d01b2 0x1adc0e983db0232 0x1bec3aa89ad0d76 0x65c0da86f10dee)) (q (w 0xef414a82990926 0x18943118b51135e 0x1f444df8e831612 0x1fbc3f88d7114b6) (w 0x23344a686350fd2 0x16ec4c1889510aa 0x2d1c4bf89790bc6 0xfdc2ca81f50d0a))) (q (q (w 0x8344b881570b26 0x2f2413586248233 0x55e4df87d10bde 0x2a64009800f0fb9) (w 0x10f42d8418986f2 0x12c41e08f2a841b 0x1bc629986788d83 0x1fa3aacd3b1c99)) (q (w 0x9a4e5c377182e 0x2f3e470890f031e 0x21ce72688731d69 0x19ea652c37d113d) (w 0x2ddc4964ccb86f6 0x254a792c943127e 0x120c2314bcf979e 0x168c23985a69edf))))) (q (q (q (q (w 0xcac56682210eda 0x114c199814d049a 0x2c042e18b67004a 0x140c4ac44738f92) (w 0x22e47ab88a88f93 0x3dc61538f689eaf 0x18d44918acb121d 0xc6c2dc8ca09ee7)) (q (w 0xce4515871f1a76 0x3dd65d989129943 0x11ca7bbc51d1335 0x11ce52d8a2b0f7a) (w 0x12f447982eb1211 0x3a6460d890685d7 0x140c4a14f799236 0x3dd67ba896c9ef7))) (q (q (w 0x25f27bec0650f11 0x286448a4e4f9c9e 0x1c0c3ba4a199252 0x3dfe30a867e8e07) (w 0x35227c0cedb1221 0x18927c1c00f0022 0x2e42e68b11048e 0x5d40bf81129f0b)) (q (w 0xb740728d569f0f 0x2d5e1508b569aaf 0xf647c4c3d71389 0x3e3651588729f17) (w 0x3e0e70e837d1f05 0x393478788ad0285 0x296c500850318ce 0x18247c187e91de2)))) (q (q (q (w 0xa2c31a87e91f1a 0x46433e867906a6 0x110440b41438d0e 0x1a1c33c8118902f) (w 0x19f41458ca49f07 0x74c3818d46994b 0x55c53985a10576 0x38cc4bb8e6b1432)) (q (w 0x25f426f84650c12 0x153c4df85e11792 0x14747c289968e07 0xf641eb89c5096e) (w 0x2cec0e884a312b2 0x1c0c65289150542 0x17846368bc90ae6 0x1f444df8a2f173e))) (q (q (w 0x1f9c3f98a5b0f7a 0x252c31a87e90fde 0x23244b789290a9e 0x50c4be88511122) (w 0x1a1c2ca81f50232 0x1c0e2ab887e8287 0x381a43fc4db1b65 0x26844914db386fa)) (q (w 0x24844928919123a 0x21404186149f0b 0x13b424386149f1b 0x3ba7c7cd8d02e2) (w 0x316447c4f9185f6 0xef47b84f9392e6 0x3e562a789929ee3 0x114c7a34f979242)))))) (q (q (q (q (q (w 0x213c0db80c29e8f 0x12a42558ebd133e 0x57c38a4f998286 0x57e1ca839704d2) (w 0x128c17c8d570a15 0x744015877c84d3 0x2f242b9815d032a 0x2d7448e875b1206)) (q (w 0x20b449088a51866 0x10f43c4450b8bc2 0x197c74a834f0e2b 0x31ea3adc01116de) (w 0x367c486886913e6 0x2284125835706aa 0xa8418f8f81120e 0xc14010859f0c5e))) (q (q (w 0x884350821505c2 0x16d42488419022e 0x97421e8f4109da 0x4e474a8333069a) (w 0x6dc061899f1c96 0x142c3ad815d00fa 0x1a945a3867304d2 0x1f444df8a2f14ae)) (q (w 0x1f9c3f887f30e3e 0x12ac31a87e90fde 0x164c0a184a90946 0x3e6430586090bc2) (w 0x54c03441438232 0x50c2ca450b84c2 0x167e1be867e8287 0x19fa3adcb371ee5)))) (q (q (q (w 0x2147474c3386f6 0x271428e84b69b3f 0x55c4d789f318f6 0x240c48e85bb077a) (w 0x2494452891b1246 0x9459b886d1242 0x1f9c51787ef137e 0x178c4aa4e8f8c6a)) (q (w 0xb9c4874f7392a2 0x3e6e6b889249f33 0xbe40db81db1b9d 0xec01e8a1e9b9f) (w 0x3a3a6e7cc331b9e 0x3e6c57782e7136a 0x296c49289231206 0x18d43f986a50fd2))) (q (q (w 0x275c0db87689d1f 0x24340b385e3135e 0x1d6c7c087db0542 0x19fc1a98dcf1d1e) (w 0x1fa43de84a9166e 0x12ac31a87ef137e 0x3a2c78e475b8946 0x3e3a747c4ab0952)) (q (w 0x3e34747ce8f036e 0x50c08c84ab0eb6 0x63c47041438b2a 0x254c4dc88e08eb7) (w 0x24445d988fa9e3b 0x3e7624384469f1f 0x3e7e4928b2311d9 0x244c7d0c2a10ddd))))) (q (q (q (q (w 0x34ec1aa871c9f47 0x267a38ec2a10672 0x1e7c75e81b70186 0x50c7c184a90956) (w 0x1be40da4f838b2a 0x3e963dd87ca8df3 0x1da44eb4fa78c4a 0x1bb43d887c10aea)) (q (w 0x6dc48982a10fb6 0x12a4255879f1b9e 0x249c2a785950232 0x3e0c4ba896d0bc6) (w 0x3e8a3b4c14312f6 0x172469d87ff1b66 0x153c493897b1302 0x182c304820512da))) (q (q (w 0x36ce0a187690232 0x1cc447287251371 0x85418c82e1060a 0x106411081a9022e) (w 0x10f47a085b509da 0xccc12e82a106aa 0x392c48981391d2a 0x19cc0618269133e)) (q (w 0x255c3cf8b47036e 0x36cc25484a30956 0x249c08c86090c16 0x50c3b485930b2a) (w 0x3e342558e8e8187 0x30e3b485950186 0x7444e280b9132d 0x15cc2ba8b3b07b2)))) (q (q (q (w 0x26f44df83c3077a 0xa842a786ed0c62 0x46621a87888173 0x50e4a285f51299) (w 0x9a64ad85f512a5 0xb5a20ccec11235 0x3bba2c9cd13037e 0x69401e45f58946)) (q (w 0x2d40d68a948e63 0x1da61e082b30562 0x3daa54aca551765 0x6946bd4db38a06) (w 0x12ac25480791a22 0x2c0a6bdc2fd180a 0x3df440b4b03835a 0xdf473c8dcf8882))) (q (q (w 0x172435385e10cfe 0x12ac4a388f10fba 0x3954747c5030952 0x341c4834ec19b66) (w 0x2eca683c94711e2 0x23ec4888f810e46 0x23ac28280289f07 0x1bbc15082a91142)) (q (w 0x15941de8b3d1e86 0x287479f854f0f4e 0x172469d87ff0f4e 0x153c7608d071f06) (w 0x287672685970186 0x2bac0d680411799 0x1f445218403150e 0x20043d38765167a))))))))) (q (q (q (q (q (q (q (q (w 0x17241e98d3b0ffe 0x2f364a3892d0932 0x3b061838e3d0a06 0x30c50e85911c9a) (w 0x23c42f186a6943b 0x38cc71f8503128a 0x16447604a1d943a 0x287672680c3143a)) (q (w 0x3240df89e91229 0x2cf40658a831686 0x17ac332880b154a 0x153c4be89851cba) (w 0x69407280789d83 0x39e45198cfb1d86 0x18246e74f3f85fa 0x12a43e38f3f010a))) (q (q (w 0x23fc7608ef50956 0x28744be89290186 0x2ddc127807a9b9f 0x296c4f189e10aca) (w 0x146428e87630ec2 0x24ec1e088a716f6 0x25f4464889110a2 0x51203dc9590a9e)) (q (w 0xef40fc8029062e 0x159c5e482a90b46 0x1ef43528aed1612 0x1f5c3d38b3d0dde) (w 0xa6c59187cf0f9a 0x153c464889110a2 0x25f44bb85e31c66 0x1ec2c888ff1b9e)))) (q (q (q (w 0x30c50e89291296 0x287673f838483f3 0x337c4f48cfb02fe 0x337e73a892a96f7) (w 0x2d0a353c6a711e1 0x164a3d7cb230f5e 0x7e22c9ca330192 0xf0449e41f98946)) (q (w 0xec4f44dcf929a 0x2a94771893e9ceb 0x255472b8d189d83 0xd4c74d89ae9a33) (w 0x3a6e4f48a33037e 0x3ab236fc6df0ae5 0x25cc47d891118b6 0x2ee65dc893e98b7))) (q (q (w 0x24b2771cd071235 0x25e25dcc9451772 0x3b5277aceb30bc6 0x17ac4c24ed5810a) (w 0x2f3448d4fa392fa 0x1a9e5e886a6979b 0x1e20fcc1f91de1 0xa24c8c2fd1322)) (q (w 0x14145bd83d70b72 0x140464384b5014a 0x202c3d38aa50dde 0x25542a788871f06) (w 0x23044a388fb1cae 0x24944bf88491112 0x6940628d1097a3 0x267c32b81590566))))) (q (q (q (q (w 0x12a45bd884f0baa 0x26aa0accb470956 0x1bbc64380a50a0a 0x202c0e183d7154a) (w 0x2de428d8b810f6a 0x228443485eb06b6 0x153c48b89071052 0x70c58b87ec8387)) (q (w 0x70e2dc85cd0b96 0x70c4ad8f011211 0x2de42a78c428387 0x1fb648088eb0bd6) (w 0x26ae2f5851b19f1 0x55c39f8dc5171d 0xcdc39387250fa2 0x3bfc5d982e3066a))) (q (q (w 0xa6c42a8895122e 0x26ac4f7890896f7 0x1fb40e18b7b0bd6 0x23b478089028387) (w 0x5640e1c1c31256 0x128c5a3864317a2 0x25525e8c0c303f2 0x27a425180c9190e)) (q (w 0x2a9459e86a3037e 0x25fc7598b791016 0x1a8e0618bd1124a 0x16ec5918cff13bd) (w 0x16ec6ba4c4392f2 0x202c3d389de9aeb 0x146c14d8ee09b8b 0x247449588ed1246)))) (q (q (q (w 0x3bfe64389529dc3 0x23ca780c5bb1645 0x32477f8f01190e 0x1f442ba81bf13d2) (w 0x202c4068aa5167a 0xa27d4cb3716f2 0x11241548505077a 0x243d386ef142e)) (q (w 0x264415887cf016a 0x310c2dd81ad1646 0x2334480894d12f2 0x3b847d48855112a) (w 0xa677a82fd166e 0x30c0fc84a30d46 0x3acc62d46a397a2 0x98c158499192fe))) (q (q (w 0x264425181c29887 0x70e0fc8bd10d46 0x3462351ce7d0f11 0x241a786a3087a) (w 0x255471a87690b26 0x30c0fc8947126e 0x30c18385910a9e 0x2dda2c9c1c30946)) (q (w 0x3d0474a4991968a 0x17545ca8dde968b 0x21c1fa8b450b72 0x27a467d817f070a) (w 0x1e9c59e8575037e 0x153c2f58b791016 0x28cc21e86a2972b 0x1da40648009069e)))))) (q (q (q (q (q (w 0xf041e98499175a 0x153c4ad893d129a 0x246428d88a697a3 0x2e5462dc91d1236) (w 0x30c183859117a2 0x1644254802d03f2 0x164c0e184a30186 0x24f46e1894c972b)) (q (w 0x3d7425b892e97a3 0x2a9459e8f2519aa 0x316c5bc880b0f4e 0x16ec5e88e9b0192) (w 0x346677a8b371db2 0x16442518593172a 0x2a022c9c0c30386 0x3e044aa87871cae))) (q (q (w 0xf047d08416972b 0x3e2c25b44178eca 0x3d7449789051db3 0x15cc2ba8a01082e) (w 0x2a9459e8f571e4a 0x2de440587a70eca 0x246220bc5eb0a9e 0x17ac20b891d1322)) (q (w 0x15cc15f8dd2882f 0x278c352856515b6 0x1d8c3b0876b14b6 0xf4c24c8b85175a) (w 0x253448b8c3b0782 0x153c20b895b127a 0x3acc2dd8cf8857f 0x128c0ac8e5b12d2)))) (q (q (q (w 0x25ac49082fd11ee 0x164c4b880c303f2 0x61c08688de9323 0x2d402080c901f2) (w 0x12c42028c870a9a 0x1dfc3b28aa50f3a 0xf0424c880b101e 0x24cc4a88e5b1d02)) (q (w 0xd6c4c885910946 0x24844b5894312e2 0x3e606182fd0b26 0x16442518b95126d) (w 0x24944b581c30a9e 0x8222c9c0f90186 0xb8c28280470a82 0x35c34686ab0536))) (q (q (w 0x321c59485530aaa 0x1c2455286ef0a02 0x254472d8e811016 0x25c445c88811082) (w 0x23dc15083670946 0x24844a18971121a 0x3e42cb81c307ee 0x10469641c38b26)) (q (w 0x2646643854d016a 0x1e74258840517d6 0x203c3bf8765154a 0xf0424c8a7d1016) (w 0x24cc4a88e5b06ce 0x24844a18971121a 0x164418384a3057e 0x30c07c85930386))))) (q (q (q (q (w 0x264420240f983f2 0x1d94552879d0962 0xe0c35141c38efe 0x121c340867d0cb2) (w 0x19f45c98b471146 0x7e406185938d02 0x43426c40c381f2 0x2dc447340f98c9a)) (q (w 0x3de452a85ce821b 0x253415688f111b2 0xc2c32741f99296 0x54406345cf89a6) (w 0x1cc45db40ab8156 0x264625584a91a22 0x142a5b8c26100d1 0x2ac15982b506a2))) (q (q (w 0x7e628181f886a3 0x192a285c4d50c9d 0x7e25cac6830186 0xb8417e83070612) (w 0xc1c78141f999be 0x3bc40fc898505fa 0x12ac5db41f9972a 0x1ffc3d38a43035a)) (q (w 0x251c19c85c90caa 0x290e281891b1286 0x2ee45e68e8f1dc5 0x246c4a18947127e) (w 0x30c32784d509a6 0x7e6521850303f2 0xc1c2818ee31285 0x1ea0fcc1f905fa)))) (q (q (q (w 0x290e4b784d309aa 0x2e5602483351991 0x40438283971a86 0x1c9452b873f0a02) (w 0x26e406983f70e52 0x2324428895900f6 0xa844b7818f12fa 0x245203dc2e506aa)) (q (w 0x239c251807b1322 0x24a4061864f1486 0x36ea382c1f91296 0x23fc4738355152a) (w 0xbf41838309122a 0x24a44b7897d0e0a 0xb9434441f983f2 0xbf432546898542))) (q (q (w 0x2a567b5894c8e0b 0x326c52aca550d11 0xb9449f890711b2 0x2eb6156890711b2) (w 0x16d264dcd9f0cfd 0x188a664ced70afe 0x2fec1cc4d2d8b72 0x2fa65f4893e97f7)) (q (w 0x7e2747c6e5024d 0x16ec6e145938b26 0xc241838cc49daf 0x117c3c4808507e6) (w 0xe0c2ee89c908c2 0x197413284a90946 0x30c324864b0cb2 0x3e245e449c983f2))))))) (q (q (q (q (q (q (w 0x2642662c8df11a6 0x6ec10d4ee185fa 0x3c9628582be9dc7 0x1a227b5c45b0bb9) (w 0x23a448b82a11756 0xafa7c4c95b1256 0x1746f08f8f0846 0xacc1f98db50c8a)) (q (w 0x1e24055808516c2 0x3dac254845f09da 0x30c32f83830bba 0x3acc5bc880b0e4a) (w 0x164c0fc8b371f12 0x294c48849c99392 0x294e4aa88e31cae 0x24fc46c8689120d))) (q (q (w 0x16ec0ab89969bc3 0x234c487868d0a5e 0x1bbc15082a70552 0x280455283d907ae) (w 0x2cf454680370f4e 0x236c1728ae8951b 0x33645464f8b9212 0x2fac4864a8d8fa2)) (q (w 0x3e2c546ca8d1cb6 0x1a944e4833314a6 0x202c4068811154a 0x3e247598f2116f2) (w 0x1ea24e4c593166e 0x240c491851b17ca 0x3e2e48e892511aa 0x2f9a546caa51519)))) (q (q (q (w 0x25443ec8a83060e 0x202c59e880d151a 0x98c12f8f8116f2 0x272440480671d2a) (w 0x3e247598f8b16f2 0x7e42c98b370186 0x311a12fc4a31dc2 0x27264aa88e31cae)) (q (w 0xee426a804b1a15 0x16ec4de82bf1176 0x25e42ab895b1382 0x24ac48b82a112e2) (w 0x3e044044a8d92fe 0x25cc756855717cf 0xc247924c47924a 0x97c5468eb3188e))) (q (q (w 0x311e06181f90b26 0x2024685cb370fb5 0x24844868b790542 0x30c5468eb3188e) (w 0x2a362c9825f03f2 0x3c8c14d82950991 0x2cf428c851d0f9e 0x2a8c24c87370dbe)) (q (w 0x24f42f1855707a6 0x2254466897912fe 0x2aba264c95b12e2 0x24944aa893706b6) (w 0x24ca623cd190e6f 0x250c4b589691dae 0x13247598b37188e 0x2a34181864f09aa))))) (q (q (q (q (w 0x97c07a85930186 0x37e18480de8993 0x97e061825f0992 0x350c1cb8dbb1729) (w 0x295c39f85010202 0xb9406987290e4a 0x24ac61d89170d12 0x13260c788cd10aa)) (q (w 0x25fc4a6895b1dc2 0x142a546c59311d2 0xfdc546850b8612 0x34dc5bb4a8d8186) (w 0x278c4f0856515b6 0x14743b1876114b6 0x229c1e08b850a32 0x24f4282850107a6))) (q (q (w 0x23344bf854f151a 0x25344b88855112a 0x126a546c59312b6 0x15345de83d70d1a) (w 0x140425a82a70552 0x203c55286ef0f3a 0x153c0c788871016 0x251c4aa88e31cae)) (q (w 0x2494424888912d6 0x1acc128839895b7 0x1df4348829502ae 0x3342a786ef054e) (w 0xf5c662818f0a5e 0x30dc25a800107b2 0x146c64385010a0a 0x2a946698b3d0bd6)))) (q (q (q (w 0x203c3ce880b101a 0x17ac5bc88110d4a 0x24241508cb6972b 0x202c3928de1172a) (w 0x2e562f58b791e42 0x24344058aa517d5 0x3c845ca8e811cb6 0x146c5f28b7497d7)) (q (w 0x247446a89030bd6 0x2b6c7708beb1242 0xfdc54685930c66 0x25aa285c0c30a16) (w 0x3b845f547378e6e 0x2a3428587370c66 0x105c39b4adb8b26 0x1e2404283f4882f))) (q (q (w 0x241a78b45087a 0x12a47ac802d0cae 0x2b6c184841702b2 0x142c39b8b4718b6) (w 0x7e412f8593151a 0x202c0e1880e82b3 0x126474083c10612 0x392472d893315b6)) (q (w 0x564490894312a2 0x164c546850b0e6e 0x146c5eb41598946 0x17dc0e88e688387) (w 0xd8c2ff866c83f3 0x12d428c843284bf 0x15d220bc71b0d92 0xa720e6c5ef039a)))))) (q (q (q (q (q (w 0x142e26081db06f6 0x164e04780910739 0x17de1ac818b1ab5 0x1b2663d8d3f0d7d) (w 0x93c34785490c59 0x15241cd4737848e 0x265c0e689ac951b 0x366a0e6c6b1159a)) (q (w 0x112c6a344c7898e 0x10fe043843e95b7 0x3c82225c44b1e75 0x15b477a4b75861e) (w 0x272e30589ca97cb 0x2dba623c30f1a2d 0x155c7144b6f8022 0x271e25489c698b7))) (q (q (w 0x347a463c067118d 0x183c2654cb7846e 0x4ce0bd81328997 0x3232662c1791cdd) (w 0x14b44d14c8d87b2 0x268e1828d568a5b 0x3bda597c2f1165d 0x2a043f14d178cc2)) (q (w 0x31ce7a68c728fc7 0x38c219dcda70675 0x346616580d901ae 0x16dc73f845b0d71) (w 0x8642c482f50506 0x348c53c86790a76 0x132a35cc6030de2 0x128c4c844cb86f6)))) (q (q (q (w 0x26461788db08de3 0x3a024d1ce031345 0x12ac3cf4d1f8cc2 0xf5c5d04d378952) (w 0x30a652d8c289a7f 0x19326a3c5911b91 0x355e1808d4709b2 0x1f2a6adc5e31289)) (q (w 0x178c2dd8623057a 0x36c600887dc9b37 0x1e1a6e4c8a71209 0x24dc1e08a811852) (w 0x4c008878c9853 0x178c76b4e29801e 0x6040bb89da9c63 0x12c2c88c190a86))) (q (q (w 0x4c6d8417789aa 0x229c7144db1801e 0x337e66f89289c93 0x202454088871279) (w 0x39be38c87db0e36 0x3a063548b09085d 0x341c756c4d51495 0xc145e64ee1975a)) (q (w 0x24fc5d68d071dc2 0x32a66548e6c979b 0x3b8617e8d0786f6 0x14dc29a8db1179a) (w 0x1cfc6dd4bcd82b2 0x3784183872511e2 0xab417b864b11b2 0x3c6c1e98d9a9deb))))) (q (q (q (q (w 0x23c26cdc93f125a 0x241c77a87af0b22 0xdec6be8cfa9deb 0x178c2dd8d9b1dea) (w 0x1a044a38b47128a 0x14dc6d88bcd1296 0x2f360ac850f0a6a 0x24b45f581771d31)) (q (w 0xe44443880b1d82 0x25341ad89470a1e 0x35f40df8cfa9afb 0x25341ad850f0722) (w 0x2f3442b8bbb128e 0x43448a4bcd82b2 0x4362818959130a 0x38f473782a11e1d))) (q (q (w 0x2614557893a9afb 0x2abe5ba8d7d12b2 0x292c26a807b11cd 0x1f8c57385da80f7) (w 0x26fc38d873f13e6 0x1c9c39487251462 0x1f8e14d8bb305c6 0x17b4022818b0bb5)) (q (w 0x1ed4201854d0d12 0x12643b3872b0f32 0x1e2c3c78aa507a6 0x23fc03d8ec91276) (w 0x25f448a82670fc6 0x25644648891113e 0x3b8444f407b8a06 0x14d4287807b0a06)))) (q (q (q (w 0x1a2203dc1590a6e 0x26ba2edcb291672 0x1ec425b8b39938a 0x1f6c69f83d90f0e) (w 0x20c449a82a11176 0x30a44538dc91152 0x22ee183864b0b22 0x23443b982670fc5)) (q (w 0x1f8e2ed889910c2 0x159c15485050a81 0x1f3c3d386ef1612 0x178c3da8b2307ae) (w 0x243c4758d7d8b76 0x3e0c3f188a110d2 0x1f8e5a388bb180a 0x22ee18385910c95))) (q (q (w 0x16ec49787af11e6 0x2d1c4a985e31c62 0x1f8e3f189551212 0x30a44d1837b1c91) (w 0x1a043828d471aae 0xbf460286f09347 0x1a043f189a31853 0x268e28785350a6e)) (q (w 0x382c614837b1c05 0x1a043f189a30d02 0x143c29a853700f6 0x36cc781407b82b2) (w 0x43455781771df6 0x43603d81590a1e 0x1f8e4bf8be718d1 0x5dc5ca84c911d1)))))))) (q (q (q (q (q (q (q (w 0x143c3f182bf07ee 0x5645e6807b021a 0x35d44f7890e8993 0x2dea4d1c9c117ca) (w 0x16e475e49ab9356 0x1fb44d189ab1383 0x2dd442e850f0fc6 0x5645e6807b021a)) (q (w 0x5dc15f44c98992 0x1c945d988f317d6 0x25544848c691016 0x143c08684c912b6) (w 0x4365e6807b02b2 0x3240bbcd791015 0x28cc1ad8a7d057f 0x6fc1c844c992fe))) (q (q (w 0x60474588be8fc7 0x2eec18084c11466 0x60603d815910ae 0x29a43418c270051) (w 0xb4c42380c5020e 0x28cc0f780150352 0x2174264818119f6 0x56403d88571776)) (q (w 0x33ec1ad87e28053 0x434014895b12aa 0x2f3403d88571776 0x24a2014c1590a1e) (w 0x246445d86810a06 0x249448e891b114e 0x178c2dd87ae80f7 0x39343408b471246)))) (q (q (q (w 0x564287807b11da 0x15d203dc9251206 0x12d41ec83d7138a 0x202c5528b3d190e) (w 0x24ac2f583610cda 0x143c481892500f6 0x2474452882d02b2 0x14dc6838b5c80f7)) (q (w 0x43617e81590a6a 0x321c3c589bf1505 0x33ec51981bf0192 0x43442b892b1776) (w 0xa448e807b124a 0x2ea4499402982b2 0x1b144b484d50b76 0x237c4b78681168e))) (q (q (w 0x243415085db0a06 0x1a04775407b92a2 0xdec67d82890cf6 0x14d429b84dd00f6) (w 0x250c49081590a1e 0x3b6c486407b92d6 0x2a9464380c91466 0x2eec443880b1012)) (q (w 0x248403d885712e2 0x564287802912a2 0x243c2ed88e08053 0x1a045a38b3680f7) (w 0x6063408b46821b 0x3baa264c54f0051 0xcd464f410d821a 0x34a43488acd0dd2))))) (q (q (q (q (w 0x243406b87e38aaa 0x141406483a91466 0x1c7c64384b50a02 0x221c4058809154a) (w 0x43442b89711776 0x210445c89511242 0xa426488811286 0xa60ac850f09be)) (q (w 0x6c43be410d9ca6 0x2f242e685ef13be 0x36406b89c5039a 0xf6428084b70a0a) (w 0x2e8438d89bb137e 0xa8438c86ed1a7e 0x12dc38589ae82b3 0x1c64376871b137e))) (q (q (w 0xa647d386a88993 0x14142808acd085e 0xa9c4d686910ee2 0xf5c17c84c90552) (w 0x16ec3da88fd07b2 0x244c4ba85e31afa 0x2314446897b02b2 0x13264a48957109a)) (q (w 0x1c2e15a81b71a6d 0x1fb669b837d0981 0x11043cf8e791d85 0x1fb473984ed0956) (w 0x1bc23cfc4a90e16 0x1fb61be82d901ca 0x1c561a787150011 0x268e4cf80c50de1)))) (q (q (q (w 0x1fb438a865f0566 0x2e6c1df49ab9226 0xfcc25a848b0f1e 0xa6c254889b0796) (w 0x239426d804d11fa 0x30c4d582fb05f2 0x244c26488a71272 0x2314446897b02b2)) (q (w 0x4344c08957109a 0xa44b689271292 0x211c4e343bf89be 0x2e9465482fb0956) (w 0xefc33a85350a6e 0x56448984c9168e 0x2314426895709be 0x26044bd896d111a))) (q (q (w 0xa44a48927021a 0x275c11280b882b3 0x2fea05cc5e30b76 0x24e419982af0096) (w 0x267c2a383c10cbe 0x1c2c05a80c50962 0x239418280b912ea 0x1f047ba868911fa)) (q (w 0x1bb43c1872b0d4a 0xa841aa87190c62 0x2234462884d1226 0x2e628e892712da) (w 0x275c1de82710d91 0x15942b389af0552 0x1e9c59e86ef0f7a 0x151431187cf0f9a)))))) (q (q (q (q (q (w 0x146444688c5109a 0x25b42f189570a3a 0x25ec4a489750b76 0x2432b8f5284e3) (w 0x2d1c15a82b30afa 0x1c544d1865e877f 0x9c43cf83bf0fda 0x143c06180b9124e)) (q (w 0xa44a4895712f6 0x109403283c884e3 0x214241847d0f12 0xefe061889b07e6) (w 0x1a942f08b9b1ba5 0x38ec3b586df0aca 0xf4c1e08ce30086 0x151425483bf1272))) (q (q (w 0x239426d804d11fa 0x9c417082fb05f2 0x56428780c30172 0x26044bd896d12ae) (w 0x2e60148949021a 0xb943448b07004d 0x9f40f9410d831e 0x2e20acc21f0436)) (q (w 0x2e6014896d0a9e 0x88c1cc818b0ef9 0xcd40b2831f0482 0x26b43488acd0dd2) (w 0x14043ed82a9054e 0x252444688c5109a 0x1a9426f83d70e3e 0x12d464385051022)))) (q (q (q (w 0x221c404880b154a 0x390c4b6894906b6 0x2e42a789571306 0xa6014892712da) (w 0x36c205cc2a11859 0x2b320f9c89f0a06 0x97c42586bb16da 0xf643e7880b0a02)) (q (w 0xf1210dc54f0f6a 0x2a7c2b98c6d07ae 0xddc0c4425f8a9e 0x9c64ec8e8a8313) (w 0x16da13ec4410c12 0x182c11a89cb0886 0x110e2548e9c877f 0x3572264c135132a))) (q (q (w 0x13221dfc3bf026e 0xefc44f86c986f2 0xd468946df84fa 0x1892374c0370066) (w 0x2dc7bb470b852a 0x2ca44118bc9077a 0x2a9459e8565004e 0x1c5606987a70dba)) (q (w 0x4023cfc35f197d 0xf4c5c247b58082 0x1ac478b854c8fdb 0x1e6461b821a908f) (w 0x19b41c6862a8437 0x212e0c5854c871b 0x1f3c3cc838d0a99 0xa5479e838d9016))))) (q (q (q (q (w 0xe6a44dc7cf0c56 0x1d2a44fcd950d4a 0x2dfc1ce474b8602 0xde433e48a78c4a) (w 0xf5c2ac49a38a6e 0x12646ca862a8ab3 0xd7414a839a9357 0x197c19988329397)) (q (w 0x16e43cc873f0a96 0x27be684823a9067 0x7ec45f8b991b59 0x152c55a865e953f) (w 0x2abe1ca839b0666 0x16942d081a30ab9 0x1afc34d877515b6 0x28da2aec5190a3a))) (q (q (w 0x4bc7934ab58536 0x252a583cc6500d2 0x2db64a189471772 0x39d25bdc5031229) (w 0x2e5625584a9007a 0x12a47368e9d070d 0x3db45ccc0ab1472 0x2ee61a383070566)) (q (w 0x6f41318eaf0691 0x2e621a4cb951772 0xd2469782b10612 0x3a221a4cb95068e) (w 0x18cc01483490952 0x3b9c7578f66972b 0x36d4197812f133e 0x8dc00a83471b8e)))) (q (q (q (w 0x2ee678189849733 0x28240ff89df12e1 0x19543ff87f90f4e 0x357c5e983331772) (w 0x178442e84ed026a 0x2c842dc845b13b2 0x6dc0dc8d7b1ece 0x2e643418237035a)) (q (w 0x7fe3198029172a 0x250a42ec5031485 0x21743624a43952a 0x2a565218307176e) (w 0x7c414382891361 0x7fc0d58a951af6 0x5411b8b990d06 0x7c63198029172a))) (q (q (w 0x22ec326885d09b1 0x35220ffca43060e 0x12ac0c086df0952 0x1b7e0f886330052) (w 0xefc0088a990991 0x7c413e86df10bb 0xfc20f8c6330052 0x12a473684e91d5a)) (q (w 0x117c3198029026a 0x3c9c328845b0156 0x397c15981bb160e 0x18cc0148347060e) (w 0x18c2be8f1887e3 0x1b7e793832f00ce 0x19424d8ceb30cd9 0x4bc77381bd04c6))))))) (q (q (q (q (w 0xd1c0f883f10dbe 0xfc625586330052 0x23c236fca091e5d 0x251c4a689451aea) (w 0x2e5628d89b0952b 0xcba0ffc68303fd 0x3764250857d055e 0xbf44158815180a)) (q (w 0xabc2818bb8855f 0xfc43418a4303fe 0x396a157c6330052 0xfc675989b11516) (w 0x25c44bf8b5112f1 0x2a944df880b07e2 0x123c1e584b90f16 0x3ca427480c908be))) (q (q (w 0x27a4328845b06a6 0x6945908dc7065e 0xbf415881b9034e 0xa41a381f10c22) (w 0x2e521f8c2af0c66 0x69c6e3835315a6 0x16e41c18ee7035a 0x7c400a8b370ca2)) (q (w 0xabc3198029068e 0x24045f287ae8943 0x16e44b8897f122e 0x36d41f886510942) (w 0x2cdc3198029068e 0x25f2157c2af03e2 0x128628183f19e26 0x146c332880d0fa2)))) (q (q (w 0x7fc7238e331d66 0x7fe0f882af1486 0x32d2157c3471a4d 0x28cc1988e2f1d16) (w 0x1846319802906ea 0x184411d82550685 0x18cc01483751c06 0xe5c3cf86228687)) (q (w 0xa5414c873f0f9e 0xb940c788a70e2a 0x1414464891511ce 0x135454786e90a06) (w 0x178c5118f2b1496 0xccc7758eed1dba 0x2cdc0ff82af1c66 0x1846319802903e2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8053252101),(3,15089733908562725355524),(4,16980213949),(5,1062978720179380399),(6,968378385838825631),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,106663500726384),(14,106663500726277),(16,153941828894725),(19,84628017358724685541613588),(20,1035948325181276280),(21,229254751510547),(22,13423386818),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(45,15089778950057228369924),(46,16711622793),(47,127558851878951),(48,10920747242002669969446),(52,13691617436),(58,14942214005766452543494),(59,210015244574799),(60,8486331036854419488920),(61,70728875746904060782633019),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,106663500726289),(69,118209782268057),(74,1148520721666203814),(75,119860593524939),(76,11437553315291949621286),(77,188022327468102),(83,15532383704339938705427),(85,10403119253),(87,106663500800151),(92,572011035054530615),(94,1243008891927830546),(95,1243039678521843730),(97,1049465171914481850),(99,85772108734610),(101,12618716999275512823830),(109,10256632915856673923090),(110,10256777031044749778965),(111,136904768675993),(112,10256777044239291965458),(113,873798943896707223),(118,968373986047230103),(119,963857191877664914),(120,963870386017198226),(121,963870386419851410),(124,5192913417359302623669843194445960),(127,1540282755445858323),(134,391845606865444884),(140,67103463594874039270883484),(141,1121527164602491046),(142,15121510078609214046209153087049875460),(144,130869688371029469389119510),(146,470966416093421721140699818178605127696390),(153,8080547703229284343963),(156,129758010237125),(161,1144042955662483540),(162,1441185969377509405),(163,1441185969646010397),(170,12349350045),(171,1914091971288031279),(172,574473698252265855907775398024),(175,3568263526443546791099684667418792828747341842),(178,1270064574820999191),(179,120408738381878),(181,115463853326510728799469599),(183,188022595969094),(184,131406337794212),(185,7969822187946138304648),(187,210565000257558),(192,140204713124075),(196,1148531167496462420),(200,10805821596),(201,10805805208),(218,1315075283132653602),(222,94569275629730),(225,1720444883825385559),(230,267897727120140612170597113742653769388235147372969988),(233,10846928735012546469922),(234,10847144907794660253730),(235,6004321182253668927820097734909960),(236,70124486727690471777525896),(240,1148544911861473449),(246,819750800968704162),(247,1035923583082487970),(248,9187537021078324559959),(249,138552290951326),(252,1612347497383387183),(253,113261375971486),(255,9372067512210203263063),(257,572025879401316411),(258,1117005968963780728),(262,1071986469458632909),(268,113262516822174),(269,571695480213794367312541464811427097264132),(281,1058459173606678686),(284,8707921659766498492578),(286,66526158290973),(290,114859537981652103437107245),(293,1657386792661942317),(297,130870204740245898366631972),(299,1053946229137195179),(300,130857655943341),(302,12685025454),(303,7464813197139103896687627454808133),(308,9371999949412451016790),(312,8781708645408595067067),(314,1058448727910678691),(317,128452426897000134244384806),(318,1148547112294277307),(329,13577375657530682105897),(334,8560118008201522495624),(335,11879678120),(342,100061195788347),(343,140204713124027),(350,227055460081734),(351,210566611198039),(361,824250551969702036),(366,7600914343464887763102),(373,6288116494234483464275681574830142),(374,589329584920319404785757773849),(378,1071983718733037726),(379,140754200363161),(400,100063074836539),(403,8707921659766699942043),(413,2256099855298882340245098690817089314804801532508158164998),(415,1697925783156621341),(416,307032101584110996091390001156),(417,5172631013801387013619140376469666),(420,628950013702600826022379610274),(421,9335110967619680190651),(424,1135009373028049048),(437,210015244214303),(438,1720444884227645487),(439,616566079247609626062098907298),(448,139650796044470),(449,15906717853),(452,69827377897575),(454,15495837041198489124944),(456,4685981958111276548134),(463,4686036004055114301500),(465,1459212463790161989),(466,229252805451826),(467,30830375736082308503060484),(469,15385025950923876761667),(470,12618608891992795234388),(471,1663173),(479,1148547112294113455),(482,11953868503918762827842),(483,69520023853911404654559382),(484,13691822274),(493,12027664488512367419458),(494,12027736546106405347394),(495,25233924137),(496,1071986469458370723),(503,963883583378350274),(504,13577938637723626487916),(505,1035945575865442498),(506,14027440328),(508,231454446207012),(516,69288098611137740185799565884786868228),(522,855784546259722390),(523,71286544731608229067593521115293057091),(524,837769594772553791),(543,932356736383549611),(545,14698168479),(549,1486240109874995269),(550,7343049350197241128486661276581930),(555,1712331),(556,1144050657008746559),(564,1720477324451766382),(565,1657386792527847503),(569,8458334314571693918699694425063440),(570,38387564223372725196677199),(572,188023938146383),(573,195720318345284),(578,1058468521871622306),(586,13577312605488443662409),(589,14462751801482010001480),(591,14027440332),(592,13577938637722686947413),(598,1396148323836420118),(605,60450460368278315520409607),(606,6288116494234483464275679225823288),(608,855785096552456355),(611,14966522007),(612,1058466321707524255),(613,9408879931715770310831),(616,8781695141206379839646),(622,1035941175671111782),(645,77077581118445759212314760),(662,1860056472676393039),(663,1540300897387798553),(664,119309629423769),(670,139652943790294),(672,188186834760201105790816354310),(684,1612349146651091011),(686,33067701232617360569971961121351311009860139663364),(693,195724143591492),(700,732940295017623062850151170072),(702,11476992165),(703,102266259726501),(713,175925887434769),(719,1148548761762848927),(727,66527702081572),(743,1121523864993865881),(744,229256563843149),(748,16913375466),(749,423386197688508441),(762,16913227862),(763,544968544220545055),(765,1720444883825049647),(768,2555858464789129534723152861593606),(776,5050889509923921892134210643877973),(777,112161730027669),(780,103371643980144688172294198),(784,210015244476471),(792,28991832114),(798,25233924151),(808,16980476091),(821,1720444884026638395),(823,4685968444563615367218),(836,1396163717200535577),(837,1477228511432826888),(838,14499438098204019703812),(839,1441182670104338464),(840,14647012050793696116740),(841,14794586003383372529668),(842,14942159955973048942596),(843,628943061087708304366296563838),(844,14794631044877875544068),(845,15089787958356128956422),(846,544994935116857380),(847,572015983461122086),(848,102266125508775),(849,8191340768108928778396),(850,3547457),(851,70728359116476656340598843),(852,1630365194897940554),(854,3252489),(855,1825610005947136739028914172723204),(856,14499483139698522718212),(857,14610163604140780027908),(858,14794640053176776130566),(859,14942204997467551956996),(860,1153061708111864023),(861,14351918195407746891782),(862,1582216129875072045039775274549252),(863,14610172612439680614406),(864,1531362425193537556),(865,126034501461787381667807268),(866,140754200232089),(867,1914088669464338473),(868,1148547112294113439),(870,3219733),(871,3252501),(873,3186967),(878,3449113),(879,1860115304400543806),(880,16980082797),(881,3547417),(882,3186971),(883,3219739),(886,28454961202),(887,28253634610),(888,120408872771736),(889,3219749),(890,3252517),(892,1841996439535001634),(893,3186983),(895,3252519),(897,13355951675504417628234),(898,140754200363191),(900,3449129),(901,1657386792662171695),(903,3547433),(904,3186987),(905,3219755),(906,38456988520274400527689957049832967118366405951492),(908,28723396658),(909,3514711),(910,563009331009085466),(911,3416379),(912,3416411),(914,3449143),(917,3547447),(918,130857454854183),(919,3219787),(920,106663836426386),(921,3285317),(922,569483248557709473859642834972),(923,111232981829712046639652901),(924,2089281327771039405301756061679620),(930,25233924121),(931,3285319),(932,3318087),(933,1121516716020801688),(935,981891382267494490),(936,12628761323979081256974991411682344964),(938,1711506409349161068),(940,3252551),(941,128653061865505),(942,873790697559441448),(946,3449161),(947,3481929),(948,846777891592773705),(950,3187019),(951,126458535362662),(953,927837191354384408),(955,544992186069606473),(958,2089303612203088261587729672962052),(959,3449173),(961,3514709),(962,131404995747998),(964,8191340768108593004700),(966,900826588974825544),(968,1053948976305422442),(969,12876169661212082176004),(970,112162736734356),(974,3514721),(978,1585329197550215193),(979,3449189),(980,1720444884228071511),(983,34156213174254881468768297),(985,1896075923175522342),(986,10330793705214771929110),(989,3383659),(990,3416427),(992,3481963),(994,126045163706887432245919748),(995,1135013769598091388),(996,138552827101269),(1000,3481969),(1001,873798394140835894),(1004,70730646913600100204798038),(1005,27985199154),(1006,106663500726356),(1007,963876983758012502),(1008,1603340847884378153),(1009,234974297003670316004045373371446145005264809475751940),(1010,76170812710020874918305886),(1013,101166278271128),(1014,12101573075742046724169),(1018,1441184869328953369),(1019,11806425146921314607145),(1021,1441184869865873447),(1022,1121523314298650777),(1026,3137905),(1027,94569275646117),(1033,188421),(1034,101166345371796),(1035,9298230999068242993356),(1037,945879890288338208386951086135),(1038,27985240114),(1039,1071983717927633042),(1041,188022327468054),(1043,131405465313438),(1045,8486331036854419472534),(1047,792351144575886188716407324704),(1049,126946545621004047962742840),(1051,6937416014008994462409692375793740),(1053,981891382267494525),(1055,100066833662009),(1057,1148548761762881719),(1059,479133192676417739227488091542065741086724),(1061,193520355377183),(1063,9335119983614356635794),(1065,9371950409822120460434),(1067,139652943757487),(1069,8560329686730864517286),(1070,9408897943914652590243),(1071,1720444882952609847),(1073,15704498285),(1075,195720318378052),(1077,1071985367463542883),(1079,1720477324451766366),(1081,1711506412570886269),(1083,70124745022643199228035208),(1085,13135225823437870047300),(1087,614082944691648866063893201048),(1089,4259929638372363518329334689455885696635027460),(1091,210015244501051),(1093,128657491206250),(1095,14966989000),(1097,1071983718196175011),(1099,131403384914083),(1101,69787045924535444564435861086280925188),(1103,4828265156073242749882266752703771250513723396),(1105,1076488969238724799),(1109,1153061708111470767),(1111,1153061708111732943),(1113,855785096552505513),(1115,981897980142665818),(1117,140754200109225),(1119,113261375897751),(1121,1441220604195168281),(1123,104466155413652),(1125,1261038133911404552),(1127,860289795624386711),(1219,12617809977),(1220,100066833408057),(1221,101166412488852),(1222,1044962120431902883),(1223,10920981438528873594905),(1224,544997684701659177),(1225,66527030607922),(1226,1058450378587398298),(1227,14462598659850004201478),(1228,1582191371073917402547305542893572),(1229,2089281327771555914135819929124868),(1230,1720444884026351671),(1231,139104127639708),(1232,4464621031426389368905),(1233,1153061707037761695),(1234,3383607),(1235,6161757490262521077810),(1236,188029843726358),(1237,500914421684320078174888386807470143619076),(1238,14351864145614343290884),(1239,1612350796187099174),(1241,1153060608734486715),(1242,1441185969377484837),(1243,93695551328666912121307177),(1244,93694961032856553415655449),(1245,3481957),(1246,59380205125682),(1247,3481959),(1248,1139541563380818029),(1249,272379151208766884959312298022),(1250,2089303614319446410256819423412228),(1251,8080601750273908785302),(1252,12618716978382644641904),(1253,11806425144722022850592),(1254,1630363545428901930),(1255,1148549312122773662),(1256,563010433741979690),(1257,1630371791967707210),(1258,1121523314097201315),(1259,1630365194897940522),(1260,1071985917487964323),(1261,9187383865151929393302),(1262,1769969080590188548),(1263,195720318345252),(1264,1603335349118509092),(1265,3383655),(1266,1121523314298765478),(1267,12819243180),(1268,136901479940246),(1269,1540287703718486095),(1270,1040449724912836774),(1271,70729171052472615656767642),(1272,3137879),(1273,13209409044480025878607),(1274,22079807544),(1275,3514697),(1276,1720444882482847799),(1277,544996034964029478),(1278,3088681),(1279,3088713),(1280,23891599365),(1281,66527366152197),(1282,3088753),(1283,3088743),(1284,3383679),(1285,572023680713711703),(1286,69827109437495),(1287,4686017992406457630776),(1288,1071983719337238697),(1289,130857387212871),(1290,3416405),(1291,486442641530585108),(1292,15238145614256983212130),(1293,27716763698),(1294,9372008968161947238558),(1295,100616656699542),(1296,25703686200),(1298,210015244476478),(1299,1040432681274597526),(1300,22817710085),(1301,3416445),(1302,3121529),(1303,3383639),(1304,3481897),(1305,136901949841558),(1306,1071984270166646953),(1307,4685981960860928294960),(1308,139100973129882),(1309,227057674731582),(1310,572008835561480217),(1311,227057674674255),(1312,572023679438274616),(1313,139654890045524),(1314,71032472540147332377280711),(1315,130857387474983),(1316,210015244378174),(1317,136903694819497),(1318,21542936632),(1319,3088705),(1320,3449209),(1321,76774685571731202863775804),(1322,1445703313101611033),(1323,3514649),(1324,991237),(1325,3416421),(1326,13171335596735547645977),(1327,616566079173746092972782928038),(1328,572023680512278584),(1329,544987237797265430),(1330,18858582072),(1331,210015244394575),(1332,140754200232119),(1333,96722699402059845588156448),(1334,210562785607712),(1335,127005875314838),(1336,3137657),(1337,195720317820963),(1338,1071984270166909129),(1339,1153061707843354831),(1340,1153061707843297487),(1341,1071984270166646959),(1342,210015244443710),(1343,1148521271623344282),(1344,1540287703718486089),(1345,1612358493171146790),(1346,1044962120432017571),(1347,196819494158374),(1348,180327490854917),(1350,11806344093673095364656),(1352,1540300897656692806),(1353,1720444884227842110),(1354,1144042959487533118),(1355,1144036913717919911),(1356,1148531167496462499),(1357,1720444883556876367),(1358,208915598811195),(1359,9408767321931125080118),(1360,136904768684215),(1361,13208377722364716834889),(1362,3449175),(1363,210562785665094),(1364,69827109306430),(1365,23892639749),(1366,69824827408446),(1367,911220592314170521191958642736),(1368,210015244501047),(1369,210015244443703),(1370,4685981960860928294953),(1371,8560329682881567023240),(1372,279798931323641769676693880836),(1373,66526158290964),(1374,828762948092846230),(1375,1044962120431952035),(1376,70126220762173494508462216),(1377,3121273),(1378,1720444884228071518),(1379,1603340847549161545),(1380,12655038424156780027926),(1381,207264518987831),(1382,14315015698961427202052),(1383,544989434941472823),(1384,9150562459340311437449),(1385,210563725279268),(1386,1612420069446180962),(1387,1148547112294277310),(1388,140204713124076),(1389,1486237360290619461),(1390,17181941947),(1391,614088385079229587626487480489),(1392,1769938845497073698),(1393,10330361346455935025160),(1394,100616455241791),(1395,1441182670775517215),(1396,11806488197316097802265),(1397,1657386792527667248),(1398,13135216816238480867396),(1399,195720653922372),(1400,127558852591727),(1401,38387453335714659312222246),(1402,574469770350273861218443788359),(1403,210015244476475),(1404,12349374525),(1405,3615985224644760625177),(1406,1657386792662171721),(1407,136901815623844),(1408,208915598762044),(1409,12348334101),(1410,14631485603),(1411,8634062626977201094818),(1412,195720251088973),(1413,10773362440047520178213),(1414,229256563925051),(1415,1071983718196240547),(1416,66527702040612),(1417,16322195863432651591688226),(1418,140754200363177),(1419,16980475965),(1420,139652607492221),(1421,1121496923871953046),(1422,25300918322),(1423,66527634612279),(1424,986400481130938538),(1425,1657386792662171689),(1426,1148544913472209071),(1427,963877533245440151),(1428,1540282755446136857),(1429,207265190436932),(1430,7896107292886314451095),(1431,64684910592009829368905769),(1432,572019281995948105),(1433,10920981429183024775176),(1434,207264250781718),(1435,15705358435),(1436,487303126946697211152093293777500405628932),(1437,1612349146650828835),(1438,3449191),(1439,3137895),(1440,3137847),(1441,13208364209366475661353),(1442,9335115480016407363780),(1443,17181941995),(1444,210015244501023),(1445,140754200223897),(1446,860289794953273506),(1447,2285845),(1448,1612350796187099206),(1449,3456780219553411529659257856720847195212922884),(1450,9187446923243293974664),(1451,421970241644703555866608611577192878489604),(1452,25636626463),(1453,139100771663935),(1454,927843789497942074),(1455,563012083210747952),(1456,1121499672852316308),(1457,1612349146650796070),(1458,90717830348898),(1459,195721459228708),(1460,4685914397519326462002),(1461,4058747620860099223625),(1462,9298212981920618840148),(1463,9335119983615162040478),(1464,112162870960284),(1465,572019280922140745),(1466,139650191056955),(1467,1612349146651091017),(1468,210015244632123),(1469,138550679609398),(1470,534854781291855223646099546248),(1471,3023169),(1472,4685968447312394436646),(1473,1544791303614152742),(1474,1477242805889343558),(1475,1153061708111864030),(1476,96718235033275085355417632),(1477,1657393389933281360),(1478,188574767890526),(1479,1657386792527724585),(1480,1657454962584191017),(1481,1148557009912447198),(1483,12617973797),(1484,628950013702600826022379610275),(1485,140203706269759),(1486,1582161660512826952449269436645382),(1487,1148556460089524446),(1488,441404446367858738),(1489,8634076146023695745178),(1490,9408956492909703970936),(1491,1153061706769293471),(1492,486442641530626098),(1493,20871659570),(1494,7896026202251142529083),(1495,11437247068867953836070),(1496,1396148323836420134),(1497,1396172513293557801),(1498,1053944575775555645),(1499,101166076854418),(1502,1585455091161882656),(1503,1720444882482815007),(1504,1040435979809480854),(1505,11585127268431583174682),(1506,1040435979876753577),(1507,3137899),(1508,196819964190758),(1509,8389501012),(1511,693317152056286612000097107988),(1512,76774168810674119253000290),(1513,1058450378654703779),(1514,69827109437531),(1515,1720444883825385566),(1516,1720444883825385563),(1517,140202632265839),(1518,1148547113099706558),(1519,15385080012813586153514),(1520,563016481123041336),(1521,210564866211900),(1522,1144042955796766823),(1524,963853888778592279),(1526,127558851878983),(1527,855787295844130979),(1528,1148539963388158127),(1529,128650444644436),(1530,1058450378654703791),(1531,11437233557518980358191),(1532,3121495),(1534,1785981),(1535,25300844594),(1536,11437481256048577101871),(1537,8744810636617775857818),(1538,1153058409240920217),(1539,103366375317668),(1540,1711563583819587691),(1541,1071983719337287846),(1542,230905965371454),(1543,927837192025522216),(1544,1053937981793312933),(1545,8539483772722273414750446920589334),(1546,76473229060259465408258235),(1547,1071985916682657955),(1548,8560293671679284551816),(1549,11437260581316170539046),(1550,139652608213087),(1551,119861129764959),(1552,1148549311249539162),(1553,119861129502804),(1554,15435849812),(1555,1139541563380416668),(1557,25703497778),(1559,10921224623563372568584),(1560,140203772371028),(1561,1148548761762848943),(1562,1153058407294886041),(1563,23623090193),(1564,1153058409308414153),(1565,1144016572148334655),(1566,12765570287404727853075),(1567,180333329653767),(1568,544997684567154729),(1569,130304745865389),(1570,1657386792527667241),(1571,1720475121737195579),(1572,8560329699376322068646),(1573,11437553315291949621270),(1574,75264155603631956639121576),(1575,12961514543364230834515504117107965956),(1576,11437260581316103315494),(1577,3137857),(1578,12212086874558538317828),(1579,128656283091025),(1580,1657386792661942313),(1581,1612347497383321641),(1582,1441214007192395801),(1583,2679109),(1584,968378385838825625),(1585,11806425148020893351977),(1586,13691756731),(1587,2064496),(1588,14094456513075501588574),(1589,1769961385753706500),(1590,202317723713613),(1591,12101424440460393652249),(1592,8818471513222290849942),(1593,3568288024780407063678496407207455066809221124),(1594,1153058409308299417),(1595,128657222557782),(1596,1603340846676647972),(1597,210473382429295761660389146628),(1598,10920972421984172711972),(1599,136355146301539),(1600,1333096278779002897),(1601,186922681573396),(1602,77380661222659848177696918),(1603,188025011888150),(1604,12212095882857438904326),(1605,1477227411921223688),(1606,69825901289551),(1607,628930063954438724548272832666),(1608,130304745775252),(1609,1540282755445907475),(1610,8781695141206715383966),(1611,118478235595455469220659206),(1612,17613853160288775911932482322849480708),(1613,9408911456362869244086),(1614,1720444884228071486),(1616,126039298403418813279723570),(1617,12101964876264102830088),(1618,633902378433350628878411292796),(1619,2629947),(1621,1071983718196240559),(1622,193520355352608),(1623,130857386434599),(1624,1585329197550215197),(1625,9408884439712907468966),(1627,1071985916615549091),(1628,1121527164602867913),(1629,7969822189045649948808),(1630,2810185),(1631,279798931323641768027426439172),(1632,900812292034797608),(1633,1540282755446284355),(1634,534854781365651207139991150728),(1635,1582191376212774491127563522457604),(1636,1062978718233215141),(1637,1153061708312797359),(1638,70126184012817579273388168),(1639,1441185968840581145),(1640,112162736898212),(1641,22951944199),(1642,1603343596932210761),(1643,1720444884227678255),(1644,202317723713553),(1645,1697919189308506192),(1646,572019282264440900),(1647,1144052856300298298),(1648,8376828300067538385168630506635268),(1650,11806425148020893351983),(1651,1657393389933035568),(1652,1342130966160039973),(1653,180333329285137),(1654,1396185707164540963),(1655,11437233557518980341782),(1656,1927017100693637863179502787624964),(1657,75263528319747960587092117),(1658,188180185631299740482142339076),(1659,120410080534679),(1660,38387564232380473602957353),(1661,136901949841574),(1662,7158066364011812626543),(1663,3023205),(1664,1441211808303480877),(1665,435580206647270394557213524506863172894724),(1666,4464621033075992297528),(1669,229263879749682),(1670,1540282755446251587),(1671,963862687354896441),(1672,7896035226495579521170),(1673,3800470679781103681558),(1674,188022595969046),(1675,1720503712730832990),(1676,421967250557172199599835668075929242042372),(1677,1724175665335251888982071854546948),(1678,1121515067961442473),(1679,1720501515855061054),(1680,75264413961638927364800678),(1681,1153061708111863998),(1682,103365435662484),(1684,1751954682080706564),(1685,2695489),(1686,1657454962584436816),(1687,139100771614868),(1688,963870384338944063),(1689,1720444882751512638),(1690,1148547113099509926),(1692,68727597793340),(1693,208915598770235),(1694,911217564834510596294926811183),(1696,210015244656719),(1697,175926021652509),(1698,1540282755446136863),(1699,1153058407294886057),(1701,732940295017623062850151153688),(1702,66526292525078),(1703,145655974592827369775372087065332959723524),(1704,93696436745360302324047897),(1705,1630372891680661546),(1706,1121523315305283753),(1708,29621892593281207156228121),(1709,1053904442661593172),(1711,1144045709810909342),(1712,8707921675158453280930),(1713,13208364209366475989071),(1714,8781695141206178521257),(1715,1657386792661884976),(1716,1657386792661884969),(1717,1441196415140692016),(1718,1153061708312830135),(1719,279798931434322232469683748868),(1720,66528037658660),(1721,1540300897656692758),(1722,572019282264178729),(1723,1720444883825385534),(1726,153825410362038662572034276430055330676742),(1727,1148536114761744543),(1728,8120975410),(1729,1333096279047479334),(1730,1540287703517159497),(1731,139101912670395),(1732,138555109081173),(1733,65893504672012992762839186),(1734,837759701248860306),(1735,8121049138),(1736,1720444884026613847),(1737,1153061707843092655),(1738,2292105426830165765949484571869188),(1739,139099832082580),(1740,1139540456217493529),(1742,12349374616),(1743,113812272791734),(1744,544997684500004920),(1745,11584825526706525061162),(1746,37783396483962196598063108),(1747,23891640325),(1748,767598993546580010801077567526),(1749,544987785875390520),(1750,927841590474686518),(1751,1071984270166581417),(1752,113261375897684),(1754,136901815509155),(1755,136904701575337),(1756,1144052852139614315),(1757,1441214007326613529),(1758,1053959968133062742),(1759,107212853936277),(1760,9371999958763870371986),(1761,4169459615997574684745),(1762,210563725320228),(1763,139100973129898),(1765,1148544913472151727),(1766,207264250781766),(1767,139651399532613),(1768,1139541013624463509),(1769,96723400130639419113193528),(1770,1053925883809447993),(1771,981897980142665813),(1772,101166076854423),(1773,100065759666233),(1774,9334894740954382245961),(1775,1067465274155147428),(1776,11437945196085938651195),(1777,71939757146614470372851874),(1778,1720444884228071483),(1779,1071985917487956135),(1780,103366442328217),(1781,117269973957713831009583108),(1782,104465886814358),(1783,1441211807900737568),(1784,508958439838654489),(1785,210015244443679),(1786,65289373785574160406356118),(1787,1148549312122437783),(1788,1148519072331587750),(1789,1148544910922014895),(1790,963885232645791938),(1791,92370051023005),(1792,6789158512933156855954),(1793,104465886994601),(1794,544997681479884825),(1795,1148556460089393342),(1796,2292112849937298661624139822972932),(1797,963883581633183830),(1798,127006345191593),(1799,1076489519061254295),(1800,96724986320915936273833992),(1801,1144027566728003710),(1802,1071983719337189542),(1803,12064512921968861904900),(1804,8818588629354134683806),(1805,9408915964910835785879),(1806,1148531167764930743),(1807,855784546259771542),(1808,8560226110537645736072),(1809,11806461204855593074729),(1810,1022656044101540738214270124036),(1811,127008559980710),(1812,927851486079336520),(1813,62129588174898),(1814,117659959255191),(1815,102815747006615),(1816,4169446102449913503817),(1817,16913350765),(1818,1035937872974897223),(1819,9371999958208611074086),(1820,9150639005131887558712),(1822,14362320982),(1823,1024112),(1824,1603410124566347844),(1825,1144050659156230239),(1826,1724940783850954777),(1829,846769649685332114),(1830,16912957498),(1831,1135035757280305188),(1832,986392784549527711),(1834,17046683773),(1835,139652338942047),(1836,208922913775676),(1837,1035945570563047519),(1838,1144052858179518559),(1839,136901815509156),(1840,17047715966),(1841,103371053621283938575827002),(1842,1148538315395907738),(1843,128658296299604),(1844,1612349146919657510),(1845,1603420021513486404),(1846,14698274978),(1848,16913465464),(1851,139651869827258),(1852,1148531167496429731),(1853,13208377722364716572713),(1854,120410080796831),(1855,129758144225455),(1856,60154788164160925385088920266708992066),(1857,1603421121025130564),(1858,1053942376886517823),(1859,76169927568074002436178066),(1861,14698537122),(1862,7600932352364429688944),(1863,14351972229807048187922),(1864,544994385696587826),(1865,1720503715952058462),(1866,16980476108),(1867,1035930177400332346),(1868,819747498071064615),(1869,75262384454951414499467367),(1870,120409543688351),(1871,1153061707239121071),(1872,76775977100566077822804142),(1873,7896044216645155479575),(1874,100616656683156),(1875,846777346266726546),(1876,1400681610680279065),(1877,113262516879511),(1878,136902687924377),(1880,1053959969072562271),(1881,128658296529007),(1882,15704498282),(1883,1004420377399976102),(1884,1053944575909773375),(1885,1135009369202589759),(1886,1139541563448058075),(1887,1040435979809579158),(1890,14094366432287129591914),(1891,1135009372893577279),(1893,138554169589859),(1894,8781713157804248031390),(1895,837769594772381754),(1896,1148556460089524414),(1897,71939609590682877617750162),(1898,139654017630367),(1899,4169459615447818870857),(1900,6936839128509930887525012957429764),(1901,229254751543351),(1902,16913350762),(1903,900822188578897983),(1905,8560118007651766681736),(1906,1720444884228038715),(1907,1121499672315396242),(1908,9298280522169254707346),(1909,138553900974165),(1910,16912351317),(1911,16913186902),(1912,16913317990),(1913,1035927976698961979),(1916,1121524415823651010),(1918,579425458335557319527531774011),(1919,12618626906386405867542),(1920,1657386792662163497),(1922,103371791689222865969561694),(1923,8080637785665917083794),(1924,77078171634958890018848943),(1925,1135035762380628092),(1926,572019282264367177),(1927,12214837302),(1928,75264118629069118711857314),(1930,616560336148859570236603687058),(1933,109958746767441),(1934,6288126397753543026389018359554098),(1935,1139530016427901081),(1939,8633923006041897058458),(1940,927846539149631651),(1941,16913072200),(1942,1914091971220922406),(1943,1720503715952058430),(1944,96720780940684426266247222),(1945,13577857590521580322922),(1946,1720477320760639572),(1947,92369178271801),(1948,229260523446379),(1951,5172631012591575637681939022110866),(1952,8707921669113823994052),(1953,196819494387719),(1954,13208364209366475874383),(1955,23891558477),(1956,1024017),(1957,8707912661914569253066),(1958,175926021652497),(1959,17115575191171628675101793922918252548),(1960,136354139668566),(1962,8707921669112414437546),(1963,1477307135977652241),(1964,1139539910958850201),(1965,270910706263686874688216748756871326630675633920114722),(1966,963880279943667784),(1967,180333329326097),(1968,89620667891861),(1969,846779546028302490),(1970,1058466322579955899),(1972,562162754737965262656929851462095636316164),(1973,130307833028780),(1975,8707800065326613848260),(1976,4605237288308995775802971101691032923321450500),(1977,1035945569489346646),(1980,767579046122919354892242370616),(1981,15436062822),(1982,8191340769758934417566),(1983,77077655112609079869554862),(1984,1878101107688620091),(1986,70730646913609997017358394),(1987,7969853728537095381128),(1990,131407344877727),(1992,7896039730094670012562),(1993,13577857572929394262096),(1994,66527366152242),(1995,8486340009961430908978),(1996,1053942376483864633),(1997,837736058325516324),(1998,1076488967493869762),(1999,13577641400147280494650),(2001,1144052852139614311),(2002,3023211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2443416 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6444ed87691e55 0x19409a8e2d0156 0xacc0dd8b071e4e 0x2cdc1a186111cbe) (w 0x18cc01481ff055e 0x1ed21a1c30703e2 0xa3c10e8be905ca 0x18940c781bf120e)) (q (w 0x1f3446c89af0e96 0x3ce426a86db0f62 0x2db42f185911496 0x250c4a389451296) (w 0xa40ff82af1c66 0x1b6e18381f10c66 0x36d430883750981 0xa418386db0686))) (q (q (w 0x3b721a1c1ff0c66 0x3bac25b878b1e5a 0xa24421850f18ce 0xd0c0f882af03de) (w 0x32417e8095037e 0xa40ff83751466 0x12047a546118c66 0x10d408388430c9e)) (q (w 0x3cfc66880790a6a 0x5400c81a505a6 0xdd404a8a330c22 0x7fc15785d905fa) (w 0xd0c0f886330052 0x178c3d788fe85a7 0x3bac5bd8edd0a06 0x7fc1578e33166e)))) (q (q (q (w 0xd0c0f886330052 0x1d6c53542d385a6 0xabc1698c668c23 0xb4e319802903fe) (w 0x241c3e6837508e5 0x23c42f187af1646 0x22b44a389451296 0x38cc1a182d31286)) (q (w 0xa426f81ff055e 0x7c60f88b370c66 0x7fe217844b13d5 0xb22169cb990691) (w 0xb4c777434396c6 0xb4e0f886330052 0x275c1a982211b8d 0x159c3d187bb0dbe))) (q (q (w 0x155c17e82b1035a 0x2b4a1a4c5bb068e 0xd8472f8d77035a 0x16ec1a489090fb2) (w 0x18cc014834712aa 0x254c2ab826912b6 0x1f240f8895105a6 0x382a134c1f1127e)) (q (w 0x3bba169c85d0886 0xa40f88269055e 0xd4c5c041f18c66 0xabe608857c84d3) (w 0xd2601d803d05b5 0x1922221c9b30cb1 0x2af2239c4cf0b22 0x128c0f846db81ce))))) (q (q (q (q (w 0x244455a88ea83e3 0x16ec48846df921e 0x3c0447b46e9921e 0xdc4459474b92d6) (w 0x23846f888f88f3f 0x25a23dac973126a 0x315c2a6474b8e96 0x4e45a247c98eb6)) (q (w 0x236417289068273 0x16e41dc8b448fb3 0x21762a789df0ad2 0xe42453c59701bd) (w 0x127a20cc4191d32 0x108e211842108ba 0x3b7222ec7b30ffd 0xcba24fc6550b86))) (q (q (w 0x133c68e45c39ec6 0x221445e86bc8f67 0x50c4a148b3908a 0x26c678789148287) (w 0x26ce46f838911c5 0x1fa4edccdf1241 0x27ae25582310952 0x2f8c3344a238662)) (q (w 0x4dc2be8ee69517 0x2a3e196832b025e 0x3194192845b09d9 0x87e12e821e956b) (w 0x25f447f8d7512ed 0x155c2d14abd930a 0x26ce4d988e695a7 0x1612583c3010f3d)))) (q (q (q (w 0x16125b1c3ef007a 0x1602245c5830916 0x2d8a5b6c4870906 0x2d8e2c683ef13aa) (w 0x2e062c288270b01 0x370a5cacb851269 0x24144878b998aa2 0xc045e24bb9920e)) (q (w 0x197c19384ec9777 0xc9e1a585d5087a 0x104632784110439 0x162476981a91ca1) (w 0x185c4f58dc6979b 0xfbc6e08bcd17c7 0x7c419384ab0952 0x6a47288c9497cf))) (q (q (w 0x2f8c5f5c58303ce 0x2f9c2c584a91b82 0xc9e0f884ab064e 0x2f464bc855117a1) (w 0x7ca5f1c5e51289 0x2f9e1f78ed30c0e 0x425fdce191da5 0x2fec01f8c170c0e)) (q (w 0x13242548be70b16 0x2dc2614c4ab03e2 0x4bc275832b08c6 0x185c51189eb02e2) (w 0x7c46e0802d179a 0x30a42ec84ab0952 0xfba5b8c3f5064e 0x185a5b8cb710952)))))) (q (q (q (q (q (w 0x2f362c285810512 0x5c44f582ab0655 0xf8c6e08beb0c2e 0x2dc42c5864b179a) (w 0x12ac34181f11852 0x305c0404171864e 0xc9e25586050952 0x2f0416b84871e29)) (q (w 0x1b7a4f5c1e9161e 0x2a3a36fc9090a36 0x2041a38b719b6a 0x3ac260bc1710956) (w 0x345c72b86230bca 0x1fe424887d11412 0x127c21a84631002 0x27ac547833318ca))) (q (q (w 0x176471981f113aa 0x2dc2400ce611e16 0x37f4241846318ca 0xb460b85d91002) (w 0x12ac19384a90102 0x2af2193c17103e2 0x26c47198361073e 0x11843288e611dde)) (q (w 0x27541998c4d0792 0x12a404089eb17de 0x181424583e50956 0xc9c2c584d10902) (w 0x5c40f88087010a 0x3a845f341718946 0x39b401f881f17f6 0x25ca193c4a903e2)))) (q (q (q (w 0xfc2c2439f972a 0x120625483c9807a 0x200607881930309 0xb6a40fc0651745) (w 0x1f422183870c86 0x39b401d8dc1007a 0xee25584810952 0x197c197812f133d)) (q (w 0x199a01ecc15046e 0xcba221c5a1178e 0xec240c1a9068e 0x185a4f5c1f102e2) (w 0x4d44f54a8f8516 0xf454785830432 0x27ae0b881f10076 0x3b4c2c481350901))) (q (q (w 0x2a3c4f5858b07de 0xec00c84a3007a 0xee0b881f10956 0x2e0410c87850b05) (w 0x12a425583c88903 0x128c03e83268f0b 0xc9e01d84a90956 0xc9c25484ab1b81)) (q (w 0x3d9473e432783e2 0x120409a8237065e 0x318c48049eb83e2 0x28243528611193a) (w 0x195452987f91006 0xcbc7198abd0666 0xfbc0ee81a909aa 0x27ac5478bcd0b06))))) (q (q (q (q (w 0x128c324864b05c2 0x7c424081350d06 0x3ca400c803b06a6 0x3d523fcc171064e) (w 0x15ec0d58261156a 0x2f9c09a832f196e 0xec0b882370946 0x162c1938019002a)) (q (w 0x3b72130c1f10ff2 0x395c7ae87a719aa 0xccc24f8a8b0ffe 0x162409a81a9065e) (w 0x128c1f78a951da6 0x2a3c7198e611e16 0x6400a835304c2 0x162c2c68171064e))) (q (q (w 0xee01d81f10ff2 0x120c58742619d16 0x154477f4327890e 0x202c3d38aa50ace) (w 0x2f444bf449f8cce 0x32f477f449f893e 0x1da449b457b873e 0x15ee2bd85510bca)) (q (w 0x25e41e08551142d 0xf2c54a857b127a 0x2d424f85e1091e 0x1774064811508be) (w 0x16e413182db1a22 0x197c0d686410c86 0xc940c881ab0cba 0xc9c276812f0652)))) (q (q (q (w 0x122c2c6858b00a2 0x2141a9838703d2 0x128c00a803b010e 0x5c413081f1007a) (w 0x45630289d8807b 0x398454a85031e15 0x122c2c6858b022a 0x7c41c381e9064e)) (q (w 0x21c042817106a6 0xee01e82610076 0xf62a885e50885 0x251a08ac4410229) (w 0x7a4647417197c6 0x21c0428e8b09d2 0x98601d81f11c4e 0xca614082850b05))) (q (q (w 0xea221c9ef0661 0x128c25584a910a6 0x162c1f78892893f 0x8c419884810516) (w 0x185c690457b8022 0x60c19889950352 0x13a424f857b0106 0xec0f884a90946)) (q (w 0x12d44aa403b84c2 0xe7e1cf894484c3 0x127e244848d0b01 0x24522bdc4b51211) (w 0x20c22147f986c2 0x214e67f8cd49007 0x276630683e90b01 0x27642408b250025))))))) (q (q (q (q (q (q (w 0x27ae01d81f10792 0x13b409783251dcd 0x19fc24581a516da 0x440f8803b0c1a) (w 0xddc592432593d6 0x294e2a88ed693df 0x6c2f086030f22 0x4c17a8db11c52)) (q (w 0x7c401d89ef1d16 0x2a2e0f8858b0956 0x1624590847d1edd 0x2edc0d281a70372) (w 0x6e60f8803b0c1a 0x6e20aac1550321 0x128c07981550226 0x2e4c32086430bb2))) (q (q (w 0x3be43068a77022a 0x14454580190022 0x12ac192858d0b16 0x3ce01d81f113de) (w 0x7c473680130791 0x6e601d80f30a6a 0x4454c860f17d5 0x10461838410864b)) (q (w 0x6e223ec3090ff9 0x14d40f883250956 0x2e3a0dcc03b01e6 0x16ec66a832599fe) (w 0x126469a87910bb3 0x38a4607801b007e 0x2a5600981fb1b62 0x23c44968df111b1)))) (q (q (q (w 0x14d47368a94956b 0x7c40dc858b0b1a 0x224a54ac03b01e6 0x6400883ef0c1e) (w 0x2af42558a94957b 0x14cc29a81b90b16 0x3ce01d81f101e6 0x14d454f860f14f5)) (q (w 0xaec01d81f113d6 0x190c6c941b981e6 0x2a2c29a8a9f1bf6 0xdd415d81f10372) (w 0x19ea0dcc03b01e6 0x37dc04a85830c86 0x27ae1ba8bc103d2 0x6e253dc2fd1bf5))) (q (q (w 0x7c407989eb0956 0xde440140f38076 0x23fa401c1350373 0x1ffc7998b231812) (w 0x1e043bf89bb0fa2 0x1b067198c670d82 0x1b044a289d11295 0xc245b182b5016a)) (q (w 0xd1467d880108fa 0xccc11081a70352 0x6419683310946 0x1a042f084ab1006) (w 0x4d44d1867f17ba 0x3cc042853706f2 0x2442079c1f10076 0x16da1a2c9251836))))) (q (q (q (q (w 0x380440a46c18c0e 0x2db41d98b808f03 0xc0442d8bc48fff 0x181440b430183c6) (w 0x181e3038dae9007 0x230a40bc53514ed 0x24444aa892514aa 0x86443b48c391c6)) (q (w 0x6a43bcd9f06fe 0xe24f5c00f0026 0x4a01cc00f0026 0x3afa545c5350a6e) (w 0x230c4be4a9586f6 0x2c863068c9a9187 0x2dc63118b231981 0xd5452aca551b75))) (q (q (w 0x256447f892911ce 0xecc2c04b95922a 0x24a452a88e697a3 0x295648a895911fe) (w 0x2f8e29a853705e9 0x2f9e2dd8cdb0c69 0x25da5f5c60f1b5d 0x2ed25fdc97d0d52)) (q (w 0x1ef45fd8e5913a6 0x183c5cf49d39456 0x2e067848b8097f7 0x3daa604cfa50c45) (w 0x27fc2024c1784ca 0x22e46d2896e93ff 0x2cac31a4c299082 0x30b60c58d949657)))) (q (q (q (w 0x18b42a68f470bce 0x12642dd8cb117ce 0x2204499896912d6 0x1fa452d8b371082) (w 0x3d5c3f8879d0fa2 0x313631a87ef0ece 0x137461488ab1219 0x1aea614c96b1242)) (q (w 0x15cc1358acd07a2 0x359c2a789fb18da 0x2c2a125c4990496 0x1b2410243d18dea) (w 0x18941238b0a8d93 0x36ba585c5e3135e 0x246484c578b1e 0xb940134c639d2a))) (q (q (w 0x4344724027831e 0x323e1bd8e1e98cb 0x1052648c60b173d 0xde433f441586f6) (w 0x327e0f18cb29937 0x20c043848117b9 0x24b455189429953 0x288a551c93f128e)) (q (w 0x3c6c4a344e989d2 0x32ce2c78d649447 0x1e4a274c37709d1 0x32c4575850d0532) (w 0xb2453980068a1b 0xb9c150835501ae 0x1e4c75f89068f27 0x32d643a88350192)))))) (q (q (q (q (q (w 0x1e4c65a837b120d 0x14341e28753166a 0x2bbc69d84531a1a 0x1fa45158a5b0b76) (w 0x28bc4d287ef0fa2 0x18d43f8879d0fce 0x24fc48d8875106a 0x1fc43ce8c3709be)) (q (w 0x143628785330c6a 0x2e3c0d980d5197d 0xef465988ed0a82 0x33545778b091232) (w 0x1e4e1338f9b0b76 0xa842a08a9511d5 0x2c243ed83bd0552 0x296c2a88d7115de))) (q (q (w 0x21aa59ac6350fd2 0x32cc59a4cb5837e 0x183c28287931702 0x28a43f787d114b6) (w 0xf2c66987e9142a 0x28bc25b80c9096a 0x153259ac6350fce 0x12641e78aeb185a)) (q (w 0x14dc29a8b349703 0x143c3f8879d186e 0x1436274850d0c6a 0x30b60f5837b1d6d) (w 0x1fa463b8edb1212 0x14cc286891d0c6a 0x291c164450d89d2 0x244419082e70542)))) (q (q (q (w 0x12dc1e580c9152a 0x14344aa8925096a 0x28bc4d2860f0a1e 0x14cc27486350fce) (w 0x291e4498e6c8a1b 0x254c54ac4b50796 0x18d43f38a2f0a1a 0x143630785330a1e)) (q (w 0x1e743e68b810969 0x296c2808505145e 0x213466a87a30f56 0x25244ab88c5111a) (w 0x32de4ba897b0b76 0x32cc06b854111f9 0xef425b85050ace 0x1c6c3d183cb08a6))) (q (q (w 0x1c6450d8ba1137a 0x32ce462888d0542 0x24e46598c2d1225 0x255c307850f196e) (w 0x25ec2dd85511292 0x14cc274892712ea 0xa643a8450d8a1a 0x2c8c3128a73138a)) (q (w 0xf5c2dd85e3135e 0x141458489f31c6a 0x280455184b5096e 0x296c59b8c4d1e0a) (w 0x1fbc4df87d10fd2 0x1e7461b87e7145e 0x1be23a8c6350fe2 0x189453987530532))))) (q (q (q (q (w 0x178c4d7825f1646 0x250c2dd8d7115de 0x1fa452d8945128e 0x18d43f789bf0fa2) (w 0x240c4f98b3884bf 0x7fc38146f99242 0xa9c003890d0eea 0x1be43ed82a90542)) (q (w 0x10820ffccd30f7a 0xbec2ca84db009a 0x7fc1bd82d9191e 0x2bbc1dc83bd09d2) (w 0x2cdc26f8b090b76 0x30dc3f789bf14b6 0x99c3a887f10f3a 0xf2c3f48a151452))) (q (q (w 0x97c25b80c9096a 0x18d43f38a2f0a1e 0x238a210c50d0a66 0xb643be82fb01a2) (w 0x3e0415482a706f6 0x25ac27489250fb6 0x1e7461b8b370842 0x285451482670fe2)) (q (w 0x12dc06484b50fd2 0x1f9c517850f04be 0x2c42210c50d0c6a 0x7343be85cd0362) (w 0x6c61eb80d901ae 0x165426d804d0845 0xdec16c8e0305f6 0x27cc28081b1121e)))) (q (q (q (w 0x10844b989690a0a 0x12dc66983cb0192 0x1d4412f8a29096a 0x285459b82670a6a) (w 0x28bc3f789bf0fd2 0x1fc43ce8c370fce 0x143c28685330c6a 0xf6c14c8e168843)) (q (w 0x16ec1de84930c4a 0x14145a88be718da 0x25547b98e411c62 0x254441c893f12a6) (w 0x26fc3ce8c370842 0x1fbc3f88a5b0fa2 0x143c59b86350fd2 0x2aea210c5330a1a))) (q (q (w 0x1d6405e83dd1a1a 0x12d44cb86bf0d9a 0x35c06c8b2919a6 0x18d43f38a2f096e) (w 0x20bc12687348b2b 0xa6c1008501177a 0x23dc282818f01a2 0xbec0df89af11be)) (q (w 0xb6416f8c8f05c2 0x26fc518826706f6 0x1a943f8879d0fde 0x28bc25b80c90fe6) (w 0xa2366c6350fce 0x1434210853309d2 0x13a62c68bea8843 0x23c45c786ef0f9d)))))))) (q (q (q (q (q (q (q (w 0x1436150849909d2 0x1a046dd88bb11e1 0x2eb4609894b0e7e 0x11f446c8be90fb2) (w 0xab4286892d0b16 0x16ec49f860f120e 0x251448d8a7b0aa2 0x108407981f10a66)) (q (w 0x176624c85d88a1b 0x16ec5d446f991da 0x1be637c89188ea3 0x14143acccbf171d) (w 0x1b1c14d82e315ce 0x21c447786a50f9e 0x18c437786ed1062 0x16ec2a882a10ea2))) (q (q (w 0x335424c83248ea3 0x16ec3a8890511d6 0xb2465784b4864b 0x26623a8c725154a) (w 0x2b9c06b81c1079e 0xb2c1648cc3096a 0x1f5c3928aa50d4a 0x1be20e0c2e30f9e)) (q (w 0x29ec13384e9064a 0x7c43078c56864b 0x9341a046f98842 0x32b42828567105f) (w 0x296c3528799073a 0x1e3c552818f0a06 0x15442dd829b0f0e 0x23b473188d5107e)))) (q (q (q (w 0x1d624ccc82d114a 0x1b1c14d8ae7028a 0x2084430873f0f9e 0x176c3a886ed11a2) (w 0x16ec2a883550542 0x364c3408b7a8ea3 0x183c13387510902 0x1a047774751907e)) (q (w 0x26643a884811b26 0xc942c5847d0df2 0x3cc2868a7b0a1e 0x7c429985350a6e) (w 0x2b6471943258842 0xa840e08aeb0b72 0xa6c53d890f06aa 0x143c49a84e911f2))) (q (q (w 0x221442281f104ce 0x254c0798923117a 0x11f403d41c18a66 0x254c49181c114f6) (w 0x7c4299850f064a 0x2b6203dc42101e6 0xa844de8eed0b72 0x24dc1e08a7b1222)) (q (w 0x244457d88e28383 0x15440e08a7b08fa 0x251c4aa8973124a 0x7c4299850f00f6) (w 0x21ca03dc42101e6 0x2b0c43941c1945a 0x28bc25a8eee864b 0x2eb44a544218fce))))) (q (q (q (q (w 0x3e0449244e99236 0x24fc2878dcc8a1b 0xb9c60d46f98a66 0x32ac0df8907055a) (w 0x1be23a8c60b1a6a 0x1f9c4d287510796 0x1ec1df891b0c6a 0x182c2878a948df3)) (q (w 0x1d4603d87e7145e 0x2b9c3acc335197d 0x388c2dc862d1043 0x103447981390536) (w 0xf2c5c2892f0b1e 0x306c0df8d350b06 0x1d9c3e882e706aa 0x1a943f389a50fde))) (q (q (w 0x14cc43c88390fe6 0x24240f58eb68273 0x1d4448e85050272 0x14cc30583bf04ce) (w 0x19d45a3413980f6 0xd1209cc07b0272 0x6fc190891105ce 0x9841e58d351956)) (q (w 0x26945178139124a 0x182c1df850f0fce 0x18d437c807b0a66 0x6fc62888fc8273) (w 0xd541e58d3503c2 0x26944ab8913096a 0x32fc5c84345945e 0xb8c57383351d7a)))) (q (q (q (w 0x2234426829b0fee 0x163c5c28938881b 0x99c20646f98c0e 0x1d461df89270c16) (w 0x23f40f083cb0df1 0x1cec3b085050ea2 0x143c48983450f96 0x252429983bf124e)) (q (w 0x14cc4bd807b185a 0x2fe432a41398272 0x249c4c084b50672 0xf2c210863512ae) (w 0xa1c73f8d350b72 0x143c09c86871a46 0x4e603d8533077e 0x35c06c877d0579))) (q (q (w 0x269460d82cb039e 0xb9c150863f0fce 0x22b441a8907055a 0x12a40f2884e83c3) (w 0x14cc75e8eb70956 0x78415ec37b0c16 0x14cc49f83bf1236 0xa44a1850f04ce)) (q (w 0x1ec1df85330272 0x156c1518992868b 0xb9c06b80d90efa 0x247448184b5096e) (w 0x33d22adc82d1242 0x277c23d89b508a6 0x153c2b98dd30ea3 0x2ecc60d8505039e)))))) (q (q (q (q (q (w 0x254441c82e706aa 0x296c13084b50af6 0x26943f789bf0fd2 0x30dc2ad87f30d4a) (w 0x1f9c51787f10f3a 0x1ec1df80290c6a 0x986287853304ce 0x165424984771a09)) (q (w 0x3af428085b91702 0x182c133890d05ce 0x28a401b87ef0fa2 0x143c28287e9142a) (w 0x15ee31a87f10f3a 0x59c11984e70b6d 0x15ec1ec83d716ae 0x182c29b85351452))) (q (q (w 0x156c4d287e9142a 0x28bc3f8879d186e 0xefc01486350fce 0x143c299826700f6) (w 0x16e43a8457b806e 0x2ecc60d81cf1d7a 0x242428282e706aa 0x182c2bd89511072)) (q (w 0x1a944d287e914b6 0x1e7461b855b0fe6 0x18d43f38a2f0fe2 0x99c03d83bf0052) (w 0x34622bdc50f0a66 0xf641eb82e70542 0x25544b589110642 0x156c4d2857b1092)))) (q (q (q (w 0x28bc3f8879d186e 0xefc01486350fce 0x143c299826700f6 0x4e41a282bd04c2) (w 0x78448d426180f6 0x2d5c4d842bd927e 0xf5c5148c371c9a 0x1e7401b8eef07b2)) (q (w 0x1fc42108a15134a 0xaf431a87e90fce 0x99c34388ab1852 0x674649815e8643) (w 0x91418d831d1836 0x1c7c4d28a2f0d4a 0x1fa43f387f31456 0xb9c31e82a1067e))) (q (q (w 0x246c4838339055a 0xc82122c93f1296 0xa413085350a6e 0x14cc03d83bf0272) (w 0x6c425b41398a1e 0x12d43f789bf13e6 0x98631a87e7145e 0x34d42db858b1489)) (q (w 0x14cc14382830902 0x7c430585370a6a 0xcfe2c686068643 0xa843fb8ca10e79) (w 0xce43058907055a 0xefc48d86811296 0x348c4a3833f11e2 0x4e40f8807b0642))))) (q (q (q (q (w 0xd1609c81f114f6 0x10860f8860b148d 0xc242bdc6411be9 0x3240c3858308fa) (w 0xb24165839b037e 0x12d43c7872b0d4a 0xa6c52a84210796 0x23fc150835505c6)) (q (w 0x25f44ac8929122a 0x182c1df85330a1e 0xcfc1908d230d02 0xcfe03d813903e2) (w 0xd12210c0331739 0x37ea19fc33f0a06 0x182c0f585830c86 0xcfc0f883211a46))) (q (q (w 0x303a03dc07b0272 0x38a4686858f0a82 0x35c466a8b0915de 0x36b425b80d7192a) (w 0x124c14c833a8273 0x2c245f38b230c4a 0xbc09c85e10b76 0xfc69a87910112)) (q (w 0x2a2c007801103f6 0x1fbc3e887e914b6 0x12dc06c8505134a 0xb9c31c87e7145e) (w 0x382c6d68db10a1e 0x4e629b85350a66 0x6a190c58f083d 0x3c0088ba50272)))) (q (q (q (w 0x4e629b85351516 0x2f8c33886771909 0x4e429b8535117e 0x17bc5e4413980f6) (w 0x153c28081b10677 0x266c31a87ef137e 0x35c1ec83d701b2 0x12dc25a802f0a0a)) (q (w 0x382c28787e7145e 0x18d4044801d0a66 0x14d400780111b62 0x36b400d8a8b0a6e) (w 0x14dc0088a8b001e 0x287c60741b18a6a 0x153c45f81fb1afa 0x2d1c33a82de867f))) (q (q (w 0x382c287833f0f22 0xbc45f81fb0a66 0x44545800f0112 0x6c415d8a9f16ba) (w 0x137429a85371b62 0x2e9409c85350a6e 0x2a2c007801b00f6 0x1ec29a85370022)) (q (w 0x44545800f1d0e 0xbe29b853500f6 0x178463a8a531c51 0xdfc2ed867b0ee6) (w 0x14cc705850f1b5a 0x6c0798b5d1b62 0xfc0f88d350f22 0x14d4007801103f6))))))) (q (q (q (q (q (q (w 0x1a0403d8a8b0a6e 0x7ec45f89e9005e 0xbc29a853700f6 0x2a2c00780111d0e) (w 0xbe29a853700f6 0x23c4356829b1a95 0x6b41fb8c570d7e 0x12d40d583ef0a32)) (q (w 0xb2c06c84a91cda 0x28c44d28a2f1372 0xf2c31f87ef0fce 0x183c13380870b12) (w 0x12cc141828706a6 0xa844a38875115a 0x241c17389ef1236 0xbc4a48b2506f6))) (q (q (w 0x2b3c3c9892280f7 0x1fbc3e887e914b6 0xf2c25b850519a6 0x18e43f38a2f096a) (w 0x34d4435850d05ce 0x28a425a8c370796 0x1fc450a8a2f0f3a 0xb9c31c87e90fce)) (q (w 0x2cd448741398c1e 0x28bc25a83cb1a6a 0x244445086350fce 0x4e604180870272) (w 0x23f20d8c5511741 0x6c44ba86f9081a 0x1f443b386a50a0a 0x99c25a878b0f1e)))) (q (q (q (w 0x249c150860f12f6 0x2c941bd891313de 0x32dc65989388363 0x34d44ba886b0b76) (w 0x25ec48981b10796 0x183c4f78139124e 0xbc592837b050e 0x1ac209cc07b0966)) (q (w 0x3d3447685011c22 0x7547088c6a8363 0x1ab402381b11836 0x1d44cb86bf0e02) (w 0xb9c0698d431e9a 0x26943f78a310066 0x18d43f986a50fce 0x53419a86b08363))) (q (q (w 0x3cc44cb8501067f 0x1a940d889031142 0x18d401988130fe6 0xf2c1fb8c571a9a) (w 0x1fc2c48195157a 0xd4c2b682670106 0x12cc307828706f6 0x173458841b1810e)) (q (w 0x14044ee86b10e6e 0x1a943f787d1124a 0xe521a2c6390fe6 0x3d346ca86b1066a) (w 0xe541208318881b 0x1404566450d866a 0x49c1a282a10a1a 0x1ad44cb86bb0dd6))))) (q (q (q (q (w 0x28a46698d431e9a 0x285438f8a2f0d4a 0x18e43f487e70fe6 0x14ce28c851d05ce) (w 0x6c229acd430819 0x6c628c851d0956 0x1fcc35285010a69 0x1a240d68d4a8a6f)) (q (w 0x1cfc38487250356 0x223442685010a6a 0x315c47e82e30536 0x20c03f8abd07ee) (w 0xdec489828306a6 0x21c259860f050e 0x231435f86ad132e 0x146428e8267111a))) (q (q (w 0x6c4493897b0956 0x27bc254807b0272 0x252203dc02f164a 0x1ec1df813984be) (w 0x30cc305825e8363 0x250c2598267057a 0x6c403d8949005e 0x165622b8e20877f)) (q (w 0x12c33f830510ed 0x3de4022868b125a 0xb9c5d9868916ae 0x30cc4838de1055a) (w 0x1f9c3058767134a 0x20c31a81390fde 0x1ab44a188350966 0x99c43a851d0d7e)))) (q (q (q (w 0x30c1df8519115a 0x1ec0d8891b005e 0x8a47a740459292 0x2d442ac844d0fb6) (w 0x1fa43f787bd137e 0x2d5a0d8c5e30c6a 0x1f9c4df89a50ab2 0xefe173863f0fde)) (q (w 0xddc31ec02f0cfd 0x35c439b81b48d17 0x1fcc35287ef0fa2 0xa146e346b58c6a) (w 0x26aa345c3770d16 0x17842ae4495892a 0xaa44868c330d9a 0x2bbc2dd8d0b0542))) (q (q (w 0x99c45c89691242 0x285451487bd14b6 0x1f9c5178cd30fd2 0x2c240ff46f98c6a) (w 0x1b3476c86e90aca 0x1f9c5178a5b096e 0x2cdc3f48a151452 0x26fc5a883d7135e)) (q (w 0x1fbc3e885e319b2 0x2c2c0e941ff8c6a 0x3e6c2dd8a731322 0x1bdc38087750362) (w 0x7fc28e80750d36 0x99c2f189af19b2 0x285451487d114b6 0x1be44f98cd30fd2)))))) (q (q (q (q (q (w 0x1f9c51784df005e 0x18d43f789bf166e 0x12cc03d868b0052 0xdec63841b1808a) (w 0x984064890f1866 0x20c04384b70a0a 0x1fa450a8a2904ce 0x22f43f38a2f19a6)) (q (w 0x243c1aa853684c3 0x1fa450a8a291f32 0xb5c7c882de8a6f 0x12ac413837b0d9b) (w 0x265c29b87379866 0x248c28082610a3a 0x1be44f981b1117a 0x20c043802f09be))) (q (q (w 0x334c3f789bf04ce 0xa431a87e7145e 0x2cdc25980450d16 0x1cdc7c041b180f6) (w 0xbc59b81b1124a 0x18d43f48083010e 0x12cc03d868b0052 0x28a429a89968363)) (q (w 0x12c182821c84c3 0x18ac49988f7051e 0x124c1e7847718b2 0x35c29984b504c2) (w 0xb2c46f81bf01b2 0xd541508689175e 0x2484486850105ce 0x1f443f48a151172)))) (q (q (q (w 0x1fcc35289a50fde 0x18d43f38a2f19a6 0x12c0ec8158843b 0x6b42a088eb060a) (w 0x1534469849110ba 0x5660c580d101aa 0xee4475849115bd 0x17342b287e10c5a)) (q (w 0x5644cb8d950d62 0x2d5c30c854f0a02 0x156c1e583d707b2 0x30c25b84b50a0a) (w 0x26943f787d114b6 0x285451487f10f3a 0x1f9c5178cd30fd2 0xbc3058c330c6a))) (q (q (w 0x12cc03d80450052 0xef420b415984ce 0x76615187c50efa 0x14041738f970056) (w 0x285451489030a9e 0x2d5c0018532851f 0x21da001c51906aa 0xbc46ed88eb0096)) (q (w 0x19fc1a9826105c2 0xc28087ed120a 0x1a6c35f8775051e 0x20c0ac851d0a32) (w 0x26943f787670fe2 0x285451487f30d4a 0x1f9c5178cd30fd2 0x30cc2cd821d0c6a))))) (q (q (q (q (w 0x30c01481b10c16 0x1ec022868b005e 0x56626f82670966 0x18b417383551ba5) (w 0x24466c88a1114a 0x1fbc3e881590126 0x30cc31a87f30d4a 0xa401781b10c16)) (q (w 0x566259807b0d16 0x2ebc0018ed90969 0x249448882e70542 0x30cc0ac88c112d6) (w 0x28a466981b10c16 0x1f9c50a89a5145e 0xbc26f86350fd2 0x12cc345802904ce))) (q (q (w 0x1b32022c04500f6 0xa84685407b8956 0x3b2c50c4159921a 0x1fa43f38a2b10e6) (w 0x1140178bfa8363 0x92423386ae882f 0x188c2ac85070a12 0x26fc72c87030c4a)) (q (w 0x1fbc51587bd0fa2 0x18d42de85e30fd2 0x250c4568835128e 0x14746a24467928a) (w 0x141e162857688ef 0x14d601783771c0d 0x9345884537808a 0x28a40a68acd04a2)))) (q (q (q (w 0x94631a87e9142a 0xbc26f8c9108cd 0x119e20b80451296 0x7fa2adc2e71b55) (w 0x2bb42f182a90aba 0x25dc4be88c91252 0x28a43de8a5b04ce 0x1f9c5178cd3142a)) (q (w 0x1fa459b87db1c66 0xc544eb41ff8c6a 0x3bb476e8e4d0bc6 0x2cdc3ed81ff1cb2) (w 0x1fa45158ef10f7a 0x153c50c41ff8c6a 0x140c31a87e71de2 0x137c0ff860b1866))) (q (q (w 0x105c0178537008a 0x6c431a41ff88ce 0x105e0b2850c8363 0x11602281ff1ce1) (w 0x2ffa0ffc68b0a69 0xb9c150863918ee 0x2474592837b1212 0x14d676d890888cf)) (q (w 0x254c31a87e90aae 0xdec03d453792a2 0x26fc4d781bf0a6e 0x119c4a886350fde) (w 0xbc4a98955123a 0x1ee0ff80450106 0x1ea233ccd51231 0x20845c7407b8946))))))))) (q (q (q (q (q (q (q (q (w 0x1f4435287f70536 0x163c3f787f311e6 0x24241f7863505ce 0x20e443c8955123a) (w 0x16e42518267010e 0x162461385b3027e 0x32a414382830952 0x30cc0ff8045164a)) (q (w 0x14de017807b0c16 0xf0c4da83d10d65 0x16e409f847b1622 0x21c1198ecd184e) (w 0xb9c45888390106 0x106a1e8c3550a9e 0xebc22b859515a2 0xb241e88e6c8abb))) (q (q (w 0x1fcc52d89a50d4a 0xd5417387e90fce 0x24244a886350542 0x30cc022893f123a) (w 0x14dc0ff807b0c16 0x1142fa84a3005e 0x1ec0228f5080f7 0x25f438e8910808b)) (q (w 0x160c2c58abc80f7 0x183c04180871cda 0x7c4592828703e2 0x116251802f008a) (w 0x38a43c88a530035 0x7fe6d880130022 0x2ee21e8c3c11271 0x4d451c45378dd2)))) (q (q (q (w 0x17d602281ff0b7b 0xee460784910641 0x16ec6d089911a0a 0xe417387910036) (w 0x273c0098011153e 0xc8630685e1040a 0x390230cc0450b7a 0xf045c289ab079e)) (q (w 0x24e2345ccd91512 0x17d2357c97514a6 0x19fc30684ab0bc2 0x186433f45f5805e) (w 0x17d62fa84ab005e 0x2d4182802711b1 0x6b452b8d2f0562 0x241c31a8d710fe2))) (q (q (w 0x252449f8945128e 0x2df40554619868e 0x392c10882130566 0x64609781370322) (w 0x24bc482802711ad 0x296c52b8bcf19aa 0x285a013c7e90fe2 0x25d41e885510b76)) (q (w 0x2aea013c0270c6a 0x25ec49b82118782 0x2d41708305004e 0xcbc1578d2f0562) (w 0x16641a386190322 0x135c2fa8379008a 0xf460ee848a8427 0x16ec30c8c4111e1))))) (q (q (q (q (w 0x25244a28947125a 0xc1405a80268df3 0xf461e88e8a804f 0x17a46a18d8318e5) (w 0xe7c280883111de 0x1cc41e58987170a 0xc3c2458581037e 0x1a9451889d908ca)) (q (w 0x1fbc3b38c3f0fe6 0x194c1e884ab0c6a 0x17d41bc8c9506a6 0x1be41a38213008a) (w 0x151c170889e8e6f 0x14743d685050a02 0x154465b8cd50ed2 0x23144ab89751272))) (q (q (w 0xd4c39b884d111a 0xde41098c9508ca 0x1be41a380450bea 0x24dc2a88ddc8427) (w 0x84c39bc97b12e6 0x9c15842138df2 0x64419782af1a5e 0xd1c26b80450b32)) (q (w 0x16ec4c840278df2 0xf2c1cf8b8511de 0x9c64a83d10b02 0xb9c31a87ef0ece) (w 0x1be42fa8379008a 0x84c35782130a6e 0x9e37c87370df2 0x18340c8c00f03fd)))) (q (q (q (w 0xde402280270bc2 0x125c1a040278bea 0xa6c7118b8f028a 0x1a944da861911e2) (w 0x18dc3f787f30fa2 0x241c17385bb1ae2 0x20d44568945128e 0x84e18786531292)) (q (w 0xabe022858f09a1 0x13ac21a8d87065d 0x14044178d70873f 0x350c04487911c46) (w 0x4c6078989003a 0xd4c1878a99001e 0x1c5c7ad43d186f2 0x141402d86b70eea))) (q (q (w 0x6543168091048e 0x42420e8e8b0922 0x34bc158830d0a62 0x369c0d683b9077a) (w 0x16ec6b88aef1612 0xc3c26f85e90aa2 0x1f443f487bd14b6 0x11941a386350fde)) (q (w 0x32d42b344d787ca 0xd042e689b500c2 0x3e646a18e230a02 0x135c42288bd11f2) (w 0xc3c32983d107ca 0x1fbc51887e914b6 0x84c31a87f30d4a 0x9c157804506a6)))))) (q (q (q (q (q (w 0x31ca030c5f506f2 0x1f5c11f86a51a86 0x285c31686130786 0x123c05a8491093a) (w 0x6941cf832f1a5e 0x194c2c481ed0352 0xd1c1f28465061e 0x15442dd82e30536)) (q (w 0x25d448988fd0bd2 0x184426888d040a 0xabc02283530426 0xbc2fa8379004e) (w 0xde454c89ea80c3 0xd041488394873f 0x26d4588448f98e6 0x11e426bc48f0b8e))) (q (q (w 0x28bc3528b091a86 0x1fa43f387f314b6 0x23ec4c4855107be 0x21244aa897b12e6) (w 0x194c03088c11112 0xabc1a98213061e 0x1862fa8379004e 0x21fc084810b0839)) (q (w 0x12441dc8d2f0562 0x35c45f38aef035a 0x1734247410b868e 0x3e646368d431322) (w 0x42c422888511f2 0x33641e8846507ca 0x1fcc52d87d10d4a 0x194c31a87e90fde)))) (q (q (q (w 0x123a085c353061e 0x2c242b38d43136a 0x1f3c3eb87a70d4a 0x15442dd82e31646) (w 0x25d448988fd08ca 0x213444688c5040a 0xd4c18786530216 0x1141a9821306f2)) (q (w 0x17d41bc8027055e 0x350c26b406180c2 0x1fcc52d86a51612 0x15441ef84650fd2) (w 0x25cc47d839f1312 0x2304444884912f6 0xc3c32982af00c2 0xd4c1bc80270426))) (q (q (w 0xc82030c0450bea 0x9c030860d001e 0x9e2fa8379008a 0xdd430685bd153d) (w 0x11401382bb1086 0x179c5f34027805e 0x42e233892280c3 0xdc0198d4d10f1)) (q (w 0x2f9c6b786248427 0x2c7c48342af8b76 0x1e421cfc91b128a 0xa841738639163a) (w 0x3c009801116ba 0x11e44cb43d19b5a 0x350c15786b10bd2 0x1f9c51787ef0fa2))))) (q (q (q (q (w 0x16ec6d38b091e9a 0x35c44da87e914b6 0xabe31c87f30d4a 0x84c15785351239) (w 0x18e43f4815d0aa2 0x2c841e8867f06a6 0x1692233c045005e 0x1dd40da8adb0332)) (q (w 0xa5435f869b0dea 0x18945918493048e 0x36845f38cd90426 0x1fa43de85bb1ae2) (w 0x178431c87ef0fa2 0xf440ae84df08ce 0xa56022802f1642 0xac4025858f043d))) (q (q (w 0x1fa452d8ac7120a 0x15446b88635035a 0x376c4c482e70dd2 0x87e022829505c2) (w 0xd54600847904c1 0x7143ac42958542 0x211447c8f931c46 0xa72233c355110a)) (q (w 0x119c025858f060a 0x6fc14a868b126a 0x14041648f1d1a86 0x1d9c4d28a2f0d4a) (w 0x1fcc52d8a150fa2 0x18e43f487ef0fce 0x243c7cc83550542 0x221445e89531246)))) (q (q (q (w 0xe7c1e8815d043e 0x9c0178b21008a 0xe9c04d8260843f 0x168c2d082270452) (w 0xd54165829501ae 0x1e0c31886a50e56 0x1bbc3df87190e36 0x2adc3c242298542)) (q (w 0xb8c47e804b0b1e 0x239449c822905c2 0x26ec344850119aa 0x16ec31886ed0e56) (w 0x249c0ae82a10aa2 0x25244ab89751226 0x213444688c5040a 0x2c842b68045043e))) (q (q (w 0x244210fc027005e 0x25ec4928973163e 0x208a10fc027043e 0x8a635d89ad01ae) (w 0xef41a981451ed1 0x140414d86c7035e 0x15446b88da10d9a 0x287c04487910eba)) (q (w 0x445ae8a2919a6 0x7ec00788bf0026 0x28543f78db11c16 0x1a943f38a2f0fd2) (w 0x12d21cfc6390fe6 0x16c28e875f07ba 0xabc66a83bd136a 0x38e47cd85011a86))))))) (q (q (q (q (q (q (w 0x20b4436891d1246 0x28bc3f48a5b1236 0x1fcc3528f4d0fce 0x97410a43a78c72) (w 0x301c17c8dd9020a 0x41653781e31d4a 0xe6c0a285e91571 0x23c414d8991171e)) (q (w 0x35c40d689b5020a 0x20d443a89450b76 0x1fcc35287ef0fa2 0x6dc74543d18c72) (w 0x3dc223cc10508cf 0x36845848993136a 0x296c3f385511ae2 0x1a946a18a291e9a))) (q (q (w 0x18e43f48a150fe6 0x26ac023448f8426 0xac40d6820918fa 0x62c17d86ad0d76) (w 0xcd447086b3159a 0x350c280839b0666 0x211414d8e231c0a 0x11e4109848f11f2)) (q (w 0xd4c7a683a707a2 0x114232860d0cfe 0x87c013802f0ada 0x1a943f78a310fa2) (w 0x3e7a104c6390fe6 0xe9e49185bb1c1a 0x15444eb83171325 0xf4631c87e90f7a)))) (q (q (q (w 0xdc01984b910f1 0x19fc2f083d0891f 0x6340a68a6a87a3 0x3e4c4c885cd197e) (w 0xf444228e0d11f2 0x1a943f787d106ae 0x19fc2f0815d0fe6 0x1f9c517848f06fa)) (q (w 0x89c64443d18c72 0x1aa44eb849315b6 0x1fa43de8da117ce 0x1f9c517848f02ba) (w 0x18e43f986a51e9a 0x14d60728dec89af 0x383447c8e0511c2 0x17841d383d109ae))) (q (q (w 0x8241cf837d0cfe 0x137c31c87ef0fa2 0x87c013802f008a 0x35c40d681048413) (w 0x394468410591e2 0x183416e8e0d05b2 0x22fa16ec2e10cfe 0x118a1cfca6f08f2)) (q (w 0xee44778435093a 0x2bbc66a80090cae 0x1fa40d68a5b0562 0x303c31a88171ae2) (w 0x4161708105073e 0xdf4082839f11f1 0x82417982f105ba 0x41610f8045005e))))) (q (q (q (q (w 0x147425b81610a99 0x1fc43ce87e7145e 0x38341be839e82c3 0x47c06a80a68413) (w 0xef425785410552 0x2c242b285670a0a 0x62c1cd873f0f4e 0xc4c3fa40a78aa2)) (q (w 0x275c29a88e51b76 0x1f343eb87bd0d4a 0xdf433f85e11646 0x103208fc29b0b76) (w 0x1b1c63542dd828a 0x14044cb82dd0e82 0x29e2dd829b014e 0x89c5918fa513ad))) (q (q (w 0x3a2a16ec5bb0bd2 0x1da449c83e5161e 0x221cfc60d1292 0xb841cf834f0232) (w 0x18345cd82dd014e 0x23f408f820508ca 0xbc02285510412 0x249c462888d109a)) (q (w 0x4144ab89751292 0x3a32053c21f004e 0x4161be8e791c3a 0x46600781fb0d99) (w 0x1cbc3588adb0479 0xd5c18b8997139a 0x350c6278cce823f 0x238c0c78bbd023e)))) (q (q (q (w 0x178408c815d0a6a 0x222446081050cfe 0xbc42a889931092 0x1fa43de850112aa) (w 0x1f9c51787ef0d8e 0x1fcc35287f10f3a 0x366405e411987be 0xef44338abb0b72)) (q (w 0x2b3434c89ad0da2 0x183433f83531a86 0x296c36386a50232 0x1fcc28082a9054e) (w 0xf7c4c987e90fde 0x82447d855105e2 0x21244bd892512e6 0x29c4a388c11112))) (q (q (w 0x11426f8027043e 0x7445e44027805e 0x26d40388c72814f 0xc3c6b88b09055e) (w 0x1a943f48d4314b6 0x3652038c6390fe6 0x28a4312862308a2 0x326c26e411999b2)) (q (w 0x1bcc35a411f8c2a 0x7440388c970413 0x3b641738b431676 0x26bc4f98dad19b2) (w 0x47c64d85e316a2 0x194c022802f0c2a 0x1fbc4df87d1166e 0x285451487e7145e)))))) (q (q (q (q (q (w 0x23da08fc6350fd2 0x4dc7258c6b0366 0x34bc51c899702a2 0x1c40d6835306ba) (w 0x22e448684771ae2 0x1f9c51783470ca6 0x18d43f48a151452 0x3b64104899680e3)) (q (w 0x11dc73d8b3b03a2 0x178c66c89af16a2 0x29cc14c8b128413 0x1a740ab8b230c4a) (w 0x178c4d782090dd2 0x1f4452d8b3700e2 0x1f9c51787ef137e 0x18d43f48a151452))) (q (q (w 0x261c3748b6480e3 0x47c232807105ce 0x84c12f8b37068e 0xa646394071804e) (w 0x189208fccad0736 0x382a104c2990b82 0x1bda10fc6151936 0xef458583db0e92)) (q (w 0x39042dd8d7119aa 0x26fc10f846516a2 0x1fa43f78a5b0fa2 0x24fc48489510c6a) (w 0x9c022802f00e2 0x1cc28c81e080e3 0x246c48385e3077e 0x20d445688751286)))) (q (q (q (w 0x1fa40ac892083c3 0x2c2c6b841598c6a 0x7444cb86f30b76 0x26fc4f989af08ee) (w 0x33642ab87e7145e 0x18d43f787d10bc6 0x1a443b88e80843f 0x240c3ed82a9054e)) (q (w 0x155c2ac89f3043e 0x28bc51481590bc6 0x296c50a87bd137e 0x84c3f487ef0fce) (w 0x2ffa0acc1e10c6a 0x254415086350aae 0x1c40ac891d1212 0x762038c02709be))) (q (q (w 0x2cdc3ed802b0a02 0x25a445e8885108a 0x5664cb86bf0e5e 0x22f444284df0bde) (w 0x11dc3f487f112d2 0x251431c87e7145e 0x22f4442815883b3 0x28bc23b87f10fd2)) (q (w 0xd741a141598fce 0x137c0ec815903a2 0x26943f789bf12d2 0x5664a286390fce) (w 0x56404dc3d90135 0x25a431c87e7145e 0x1c44a9890f1f32 0x141c25c4071804e))))) (q (q (q (q (w 0x3a4415282a30efa 0x1fbc4df85571182 0x11dc3f48a151452 0x7e431c87e7145e) (w 0x251c31c87ef137e 0xb9c013807112d6 0x1c44aa80711222 0x812038c07112e6)) (q (w 0x4620acc6151936 0x14140c787150f9e 0x6b4158830511ca 0x16ec3d7856711fa) (w 0x155c462888d109a 0x7664a483470bc6 0x47a0f0c96d08ee 0x14740c5835f0a0a))) (q (q (w 0x213432981d903f2 0x1e641878949111a 0x1e3c55289bf0d4a 0x296c50a81e10f16) (w 0x1194014896d12ae 0x188c2df86b0823f 0x8240fc8cbf132e 0x30445ad41d98bc6)) (q (w 0x2741528e4b1a32 0x15640ec877d027e 0x178c5a881f91676 0x11dc73d88fd068e) (w 0x1c8c3c387b10f9a 0x2314446884d023e 0x255c4b6891312ea 0x1c4014815908ca)))) (q (q (q (w 0x47e0178045004e 0x23f41a384670561 0x56408f82e105c6 0xa44898045005e) (w 0x1c44bd802700e2 0x47e2a2883280e3 0x3a9c0d482550475 0x28e409781370d9a)) (q (w 0x3e34097c3471b8e 0x4de017884306ea 0x5660388027008a 0x76630a859f09b9) (w 0x12d42f4851d0d7d 0x1d5c3ba83dd1d02 0xef434680070d22 0x2bbc66a82a9054e))) (q (q (w 0x220445c88411a16 0x7863de8a5b12d2 0x1a940c58b8902c1 0x1fa450a82610fe6) (w 0x7820fcc7f30d4a 0x18d43f487e7145e 0x11944a1892109be 0x766017804503b2)) (q (w 0x108c1a482fb09b5 0xfc3c889a10f1a 0x39e470e800f0072 0xfe30a867f06fa) (w 0x89c18a8e2303a5 0x1c37e8775089a 0x78615482a70d1a 0x78212fc02704bd)))))))) (q (q (w 0x286c15482a7198e 0xd3c08380c683c3 0x301c7528a1f0836 0x6b47cf83b90922) (w 0x12ac2dd8aef17ce 0x6fc0f08f851f36 0x26bc66c85590796 0x30c2ab85e316a2)) (q (w 0x296c3f38213005e 0x1fbc4df87d10f7a 0x285451487f30d4a 0xaec23286350fd2) (w 0x10789be 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8053252101),(1,231986531183030179556395183432229960860747635980550148),(3,15089733908562725355524),(4,16980213949),(5,1062978720179380399),(6,968378385838825631),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,106663500726384),(14,106663500726277),(16,153941828894725),(19,77078356169955272872911062),(20,1035948325181276280),(21,229254751510547),(22,13423386818),(23,17114587355),(28,927837191622869129),(29,139654688628923),(30,4685981960860928131134),(31,190836309654804322480298890977063325932142369929224279),(34,17114554543),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(45,15089778950057228369924),(46,16711622793),(47,127558851878951),(48,544997684500103247),(52,13691617436),(56,77078356169955272067563702),(58,14942214005766452543494),(59,210015244574799),(60,8486331036854419488920),(61,9297978729861694840858),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,106663500726289),(69,118209782268057),(74,1148520721666203814),(75,119860593524939),(76,11437553315291949621286),(77,188023401275471),(83,1612349146650828847),(85,10403119253),(87,106663500800151),(92,572011035054530615),(94,1243008891927830546),(95,1243039678521843730),(97,1049465171914481850),(99,85772108734610),(101,12618716999275512823830),(109,10256632915856673923090),(110,10256777031044749778965),(111,136904768675993),(112,10256777044239291965458),(113,873798943896707223),(118,968373986047230103),(119,963857191877664914),(120,963870386017198226),(121,16711901371),(124,5192913417359302623669843194445960),(127,1540282755445858323),(130,9408767324130752446576),(131,1563334790136326261151127071150670846652482348692437393493),(133,107603031922750680258486330),(134,391845606865444884),(138,8671010166567828152483),(140,61151384105179070044934180040396210182),(141,1121527164602491046),(142,15121510078609214046209153087049875460),(143,15496404494751470592056),(144,130869688371029469389119510),(146,470966416093421721140699818178605127696390),(151,5132029051858842861378548188692638),(153,8080547703229284343963),(155,5172640917321701296661339838013614),(156,1117021365884084308),(161,1144042963648503892),(162,1441185969377509405),(163,1441185969646010397),(170,12349350046),(171,1914091971288031279),(172,77078356169955272067563707),(175,3568263526443546791099684667418792828747341842),(176,207263780962335),(178,1270064574820999191),(179,120408738381878),(181,115463853326510728799469599),(183,188022595969094),(184,128651384184916),(185,7969822187946138304648),(187,210565000257558),(192,140204713124075),(196,1148531167496462420),(200,8634004077982149492846),(201,10805805208),(216,1135035761441554553),(218,1315075283132653602),(220,9408893422719886155930),(222,94569275629730),(224,1697995613688774781),(225,1720444883825385559),(230,267897727120140612170597113742653769388235147372969988),(233,10846928735012546469922),(234,10847144907794660253730),(235,6004321182253668927820097734909960),(236,42373889019010061562599901783948836951),(240,169916525991725049260848299634047753282899806308642328988105097220),(246,819750800968704162),(247,1035923583082487970),(248,16711991515),(249,138552290951326),(252,34437892472812944981930617305214717929215987154950),(253,113261375971486),(255,70729761406829768645689454),(257,572025879401316411),(258,1117005968963780728),(260,1657386792662163501),(262,1071986469458632909),(264,66526158331924),(265,14362288135),(268,113262516822174),(269,571695480213794367312541464811427097264132),(270,315820255580488543453043664343752728289326),(271,36574175489444981709922310),(276,529536189190533114529885797290169377800196),(281,1058459173606678686),(284,8707921659766498492578),(286,66526158290973),(290,5111697114678800861509286386942036),(293,33618529656716747266721858413762303177946120110084),(296,117270269056084365485252624),(297,130870204740245898366631972),(299,1053946229137195179),(300,130857655943341),(302,12685025454),(303,5172640921553089239265127195926612),(304,31060478066335206389466483338068406338694349455366),(308,7047228253789777281062),(312,8781708645408595067067),(314,1058448727910678691),(317,128452426897000134244384806),(318,1148547112294277307),(327,1445898703814151972544379216967836265174062293268421614947362276507654),(329,13577375657530682105897),(330,2096708347343052037764124892743746393719662835770423640070),(334,8560118008201522495624),(335,11879678120),(342,100061195788347),(350,529894558579914672929795375150),(351,210566611198039),(361,631420452508084087529856680022),(373,6288116494234483464275681574830142),(374,589329584920319404785757773849),(378,1071983718733037726),(379,140754200363161),(384,1121523866067722409),(400,42374172995031968525234304568186355858),(402,1135035761441087609),(403,1040445327000658083),(404,127558852403371),(413,1612350795918204966),(415,14499483149046451929092),(416,307032101584110996091390001156),(418,4382349621698757101155123046704194844685811716),(420,873799495061880978),(421,9335110967619680190651),(424,1135009373028049048),(437,210015244214303),(438,1720444884227645487),(439,616566079247609626062098907298),(448,139650796044470),(449,15906717853),(452,69827377897575),(454,15495837041198489124944),(456,4685981958111276548134),(465,1459212463790161989),(466,229252805451826),(469,15385025950923876761667),(470,12618608891992795234388),(471,1663173),(479,20106804756345199368739488912499589124),(482,11953868503918762827842),(483,69520023853911404654559382),(484,1044962120163410066),(493,12027664488512367419458),(494,12027736546106405347394),(495,25233924137),(496,1071986469458370723),(503,963883583378350274),(504,13577938637723626487916),(505,1035945575865442498),(506,14027440328),(508,231454446207012),(516,69288098611137740185799565884786868228),(518,4382532011717853905141649793682105619584172036),(520,75264192465593805678387366),(522,1148518522038804630),(523,435613607577498147358500571998905897811991),(524,460568706937631955938328690772),(528,193134968324319696343904960528),(529,8560262140983932141704),(543,932356736383549611),(545,8633932013241286017178),(549,1486240109874995269),(555,1712331),(556,1144050657008746559),(558,1715931938080702502),(564,1720477324451766382),(565,1657386792527847503),(569,1153058408234557609),(570,38387564223372725196677199),(571,188022327271455),(573,195720318345284),(574,136904701452441),(576,1044962120968954014),(578,1058468521871622306),(581,127558852665510),(583,22952984583),(586,500914421684391879301629848670728880177156),(589,14462751801482010001480),(591,127558852796623),(592,13577938637722686947413),(598,1396148323836420118),(605,60450460368278315520409607),(606,6288116494234483464275679225823288),(608,855785096552456355),(611,14966522007),(612,1058466321707524255),(613,9408879931715770310831),(616,8781695141206379839646),(622,1035941175671111782),(628,9298122885736667742292),(645,77077581118445759212314760),(646,792376528107145132633334587418),(662,1860056472676393039),(663,1540300897387798553),(664,119309629423769),(665,30907005308797147402414702038528409618),(666,104465886863513),(667,8633977046484686585910),(670,139652943790294),(672,188186834760201105790816354310),(684,1612349146651091011),(685,544987785875390519),(686,74961961069239144241741993),(693,195724143591492),(700,732940295017623062850151170072),(701,5213195832705351937267677743227030),(702,11476992165),(703,102266259726501),(713,175925887434769),(714,1044946727470678152),(719,1148548761762848927),(727,66527702081572),(737,103366643802266),(743,1121523864993865881),(744,229256563843149),(748,508965587469803561),(749,423386197688508441),(763,544968544220545055),(765,1720444883825049647),(768,2555858464789129534723152861593606),(771,1058473471284469929),(776,96722699402085137442635832),(784,210015244476471),(798,140203706245310),(808,16980476091),(821,1720444884026638395),(823,4685968444563615367218),(836,1396163717200535577),(838,14499438098204019703812),(839,1441182670104338464),(840,14647012050793696116740),(841,14794586003383372529668),(842,14942159955973048942596),(843,628943061087708304366296563838),(844,14794631044877875544068),(846,544994935116857380),(847,572015983461122086),(848,102266125508775),(849,8191340768108928778396),(850,3547457),(851,70728359116476656340598843),(852,1630365194897940554),(854,3252489),(856,14499483139698522718212),(857,14610163604140780027908),(860,1153061708111864023),(861,14351918195407746891782),(862,1582216129875072045039775274549252),(863,14610172612439680614406),(864,1058472919582498986),(865,126034501461787381667807268),(866,140754200232089),(867,1914088669464338473),(868,631424382107316163431516979320),(870,7896062248093343793298),(871,3252501),(873,3186967),(877,7932928714643200041113),(878,3449113),(879,70730056473666854090276918),(880,16980082797),(881,3547417),(882,3186971),(883,3219739),(886,28454961202),(887,28253634610),(888,120408872771736),(889,3219749),(893,3186983),(895,3252519),(897,13355951675504417628234),(898,140754200363191),(900,3449129),(901,1657386792662171695),(903,3547433),(904,3186987),(905,3219755),(909,3514711),(910,563009331009085466),(911,3416379),(912,3416411),(914,3449143),(918,130857454854183),(919,3219787),(920,106663836426386),(921,3285317),(922,569483248557709473859642834972),(924,2089281327771039405301756061679620),(930,25233924121),(931,3285319),(933,13577857607018147070054),(935,981891382267494490),(938,1711506409349161068),(941,128653061865505),(942,873790697559441448),(946,3449161),(947,3481929),(948,846777891592773705),(950,3187019),(951,126458535362662),(955,544992186069606473),(958,2089303612203088261587729672962052),(959,3449173),(960,828754701285785746),(962,127558852763810),(964,8191340768108593004700),(970,112162736734356),(974,3514721),(975,842274297670394025),(978,1585329197550215193),(979,3449189),(980,1720444884228071511),(985,1121514518205628585),(986,8633977038790722404446),(989,3383659),(990,3416427),(992,3481963),(995,1135013769598091388),(996,12987561780165693227102),(1000,3481969),(1001,873798394140835894),(1004,100065759363129),(1005,27985199154),(1006,106663500726356),(1007,963876983758012502),(1008,1603340847884378153),(1009,234974297003670316004045373371446145005264809475751940),(1010,76170812710020874918305886),(1013,101166278271128),(1014,12101573075742046724169),(1018,1441184869328953369),(1019,11806425146921314607145),(1020,1135007170179334207),(1021,1441184869865873447),(1022,1121523314298650777),(1023,1044962120767660190),(1024,4503224827778176739569775680880786),(1025,9298217486070337626316),(1026,3137905),(1027,94569275646117),(1033,188421),(1034,101166345371796),(1037,945879890288338208386951086135),(1038,27985240114),(1039,8634076146023695360154),(1043,131405465313438),(1045,8486331036854419472534),(1051,6937416014008994462409692375793740),(1053,981891382267494525),(1055,100066833662009),(1057,1148548761762881719),(1059,479133192676417739227488091542065741086724),(1061,193520355377183),(1065,1661890392088027209),(1067,139652943757487),(1069,8560329686730864517286),(1071,1720444882952609847),(1073,15704498285),(1075,195720318378052),(1079,1720477324451766366),(1085,13135225823437870047300),(1087,614082944691648866063893201048),(1089,4259929638372363518329334689455885696635027460),(1091,210015244501051),(1093,128657491206250),(1095,14966989000),(1097,1071983718196175011),(1099,131403384914083),(1101,69787045924535444564435861086280925188),(1105,1076488969238724799),(1107,9187514494832575053977),(1109,1153061708111470767),(1111,1153061708111732943),(1113,579387977797812130688010534940),(1115,981897980142665818),(1117,140754200109225),(1119,113261375897751),(1121,9298122885736667742320),(1123,104466155413652),(1125,1261038133911404552),(1127,860289795624386711),(1220,100066833408057),(1221,101166412488852),(1222,1044962120431902883),(1223,10920981438528873594905),(1224,544997684701659177),(1225,66527030607922),(1226,1058450378587398298),(1227,14462598659850004201478),(1229,2089281327771555914135819929124868),(1230,1720444884026351671),(1231,139104127639708),(1233,1153061707037761695),(1234,3383607),(1235,6161757490262521077810),(1236,188029843726358),(1237,500914421684320078174888386807470143619076),(1238,14351864145614343290884),(1239,1612350796187099174),(1240,16912924726),(1241,1135033560136146968),(1242,1441185969377484837),(1243,93695551328666912121307177),(1246,59380205125682),(1247,3481959),(1248,1139541563380818029),(1249,272379151208766884959312298022),(1250,2089303614319446410256819423412228),(1251,8080601750273908785302),(1252,12618716978382644641904),(1253,11806425144722022850592),(1255,1148549312122773662),(1256,563010433741979690),(1257,15385719593235207012426),(1258,1121523314097201315),(1259,1630365194897940522),(1261,1144052859253768250),(1262,1769969080590188548),(1263,195720318345252),(1264,1603335349118509092),(1265,3383655),(1266,1121523314298765478),(1267,12819243180),(1268,136901479940246),(1270,1040449724912836774),(1271,1148544913472184495),(1272,3137879),(1273,13209409044480025878607),(1274,22079807544),(1275,3514697),(1276,1720444882482847799),(1277,544996034964029478),(1278,3088681),(1279,1697901044883292168),(1281,66527366152197),(1282,3088753),(1283,3088743),(1284,3383679),(1285,572023680713711703),(1286,69827109437495),(1287,4686017992406457630776),(1288,1071983719337238697),(1289,130857387212871),(1290,3416405),(1293,27716763698),(1294,9372008968161947238558),(1295,100616656699542),(1296,25703686200),(1297,13422461009),(1298,210015244476478),(1299,1040432681274597526),(1300,22817710085),(1301,3416445),(1303,3383639),(1304,3481897),(1305,136901949841558),(1306,1071984270166646953),(1307,4685981960860928294960),(1308,139100973129882),(1309,227057674731582),(1310,572008835561480217),(1311,227057674674255),(1312,572023679438274616),(1313,139654890045524),(1316,210015244378174),(1317,136903694819497),(1318,21542936632),(1319,3088705),(1320,3449209),(1321,508967238213738569),(1323,3514649),(1324,991237),(1325,3416421),(1326,13171335596735547645977),(1327,616566079173746092972782928038),(1328,572023680512278584),(1329,544987237797265430),(1330,18858582072),(1331,210015244394575),(1332,140754200232119),(1334,210562785607712),(1335,127005875314838),(1336,3137657),(1337,195720317820963),(1338,1071984270166909129),(1339,1153061707843354831),(1340,1153061707843297487),(1342,210015244443710),(1343,1148521271623344282),(1344,1540287703718486089),(1345,1612358493171146790),(1346,1044962120432017571),(1347,196819494158374),(1350,11806344093673095364656),(1351,1144045712696787135),(1352,1540300897656692806),(1353,1720444884227842110),(1355,1144036913717919911),(1356,1148531167496462499),(1357,1720444883556876367),(1358,208915598811195),(1359,9408767321931125080118),(1360,136904768684215),(1362,3449175),(1363,210562785665094),(1364,69827109306430),(1365,23892639749),(1366,69824827408446),(1367,911220592314170521191958642736),(1368,210015244501047),(1369,210015244443703),(1370,7379454317791686672468),(1373,66526158290964),(1375,1044962120431952035),(1376,70126220762173494508462216),(1378,1720444884228071518),(1379,1603340847549161545),(1380,12655038424156780027926),(1381,207264518987831),(1382,14315015698961427202052),(1385,13355938164705535516714),(1386,1612420069446180962),(1387,1148547112294277310),(1388,140204713124076),(1389,1486237360290619461),(1390,17181941947),(1392,1769938845497073698),(1393,10330361346455935025160),(1394,100616455241791),(1395,1441182670775517215),(1396,11806488197316097802265),(1397,1657386792527667248),(1399,195720653922372),(1400,127558852591727),(1401,38387453335714659312222246),(1402,574469770350273861218443788359),(1403,210015244476475),(1404,12349374525),(1405,3615985224644760625177),(1406,1657386792662171721),(1407,136901815623844),(1408,208915598762044),(1409,12348334101),(1410,14631485603),(1411,1121499123834806441),(1412,195720251088973),(1414,229256563925051),(1415,1071983718196240547),(1416,66527702040612),(1418,140754200363177),(1419,16980475965),(1420,139652607492221),(1421,1121496923871953046),(1424,9408879931165477650614),(1425,1657386792662171689),(1427,963877533245440151),(1428,1540282755446136857),(1429,66527702081604),(1430,7896107292886314451095),(1431,64684910592009829368905769),(1432,572019281995948105),(1433,10920981429183024775176),(1435,15705358435),(1438,3449191),(1439,3137895),(1440,3137847),(1441,13208364209366475661353),(1442,9335115480016407363780),(1443,17181941995),(1444,210015244501023),(1445,140754200223897),(1446,860289794953273506),(1447,2285845),(1448,1612350796187099206),(1449,3456780219553411529659257856720847195212922884),(1450,9187446923243293974664),(1452,25636626463),(1455,563012083210747952),(1456,1121499672852316308),(1457,616563962926336436769712840850),(1459,195721459228708),(1460,4685914397519326462002),(1461,4058747620860099223625),(1462,127558852665547),(1463,9335119983615162040478),(1464,13577704450542265024620),(1465,572019280922140745),(1466,139650191056955),(1467,1612349146651091017),(1468,210015244632123),(1471,3023169),(1472,33618462743591284841326870570996812620742279610372),(1473,1544791303614152742),(1474,1477242805889343558),(1475,1153061708111864030),(1477,1657393389933281360),(1478,188574767890526),(1479,1657386792527724585),(1481,1148557009912447198),(1482,623986464194189584131318317169),(1483,12617973797),(1484,4169459615998178664521),(1487,1148556460089524446),(1489,8634076146023695745178),(1491,1153061706769293471),(1493,20871659570),(1495,11437247068867953836070),(1496,1396148323836420134),(1498,1053944575775555645),(1499,101166076854418),(1501,1121523313560445097),(1502,1585455091161882656),(1503,1720444882482815007),(1504,1040435979809480854),(1505,11585127268431583174682),(1506,1040435979876753577),(1507,3137899),(1508,196819964190758),(1509,8389501012),(1510,9371999959316109574342),(1512,1071984270166810819),(1513,1058450378654703779),(1514,69827109437531),(1515,1720444883825385566),(1516,1720444883825385563),(1517,140202632265839),(1518,1148547113099706558),(1519,15385080012813586153514),(1520,563016481123041336),(1522,1144042955796766823),(1524,963853888778592279),(1526,127558851878983),(1527,855787295844130979),(1528,1148539963388158127),(1529,128650444644436),(1530,1058450378654703791),(1531,11437233557518980358191),(1534,1785981),(1536,11437481256048577101871),(1537,8744810636617775857818),(1538,1153058409240920217),(1539,103366375317668),(1540,1634868794525319248),(1541,1071983719337287846),(1542,230905965371454),(1546,76473229060259465408258235),(1547,130307833028797),(1548,8560293671679284551816),(1549,11437260581316170539046),(1550,139652608213087),(1551,119861129764959),(1552,1148549311249539162),(1553,119861129502804),(1554,15435849812),(1555,1139541563380416668),(1557,25703497778),(1559,10921224623563372568584),(1560,140203772371028),(1562,1153058407294886041),(1563,23623090193),(1564,1153058409308414153),(1565,1144016572148334655),(1566,12765570287404727853075),(1568,544997684567154729),(1569,130304745865389),(1570,1657386792527667241),(1571,1720475121737195579),(1572,8560329699376322068646),(1573,11437553315291949621270),(1577,3137857),(1578,12212086874558538317828),(1580,1657386792661942313),(1581,1612347497383321641),(1582,1441214007192395801),(1583,2679109),(1584,968378385838825625),(1585,139101912539284),(1586,74959009166785204535615508),(1587,2064496),(1588,14094456513075501588574),(1589,1769961385753706500),(1590,202317723713613),(1591,12101424440460393652249),(1594,1153058409308299417),(1595,128657222557782),(1596,1603340846676647972),(1597,210473382429295761660389146628),(1599,136355146301539),(1600,1333096278779002897),(1601,186922681573396),(1603,188025011888150),(1605,1477227411921223688),(1606,69825901289551),(1612,17613853160288775911932482322849480708),(1613,1148548761762881695),(1614,1720444884228071486),(1615,77077581330128137985908905),(1617,12101964876264102830088),(1618,633902378433350628878411292796),(1619,2629947),(1621,1071983718196240559),(1622,193520355352608),(1624,1585329197550215197),(1628,1121527164602867913),(1629,7969822189045649948808),(1631,279798931323641768027426439172),(1634,534854781365651207139991150728),(1636,1062978718233215141),(1637,1153061708312797359),(1638,70126184012817579273388168),(1639,1441185968840581145),(1642,1603343596932210761),(1643,1720444884227678255),(1644,202317723713553),(1646,572019282264440900),(1648,8376828300067538385168630506635268),(1650,11806425148020893351983),(1651,1657393389933035568),(1652,1342130966160039973),(1653,180333329285137),(1654,1396185707164540963),(1655,11437233557518980341782),(1656,1927017100693637863179502787624964),(1657,75263528319747960587092117),(1658,188180185631299740482142339076),(1659,120410080534679),(1660,38387564232380473602957353),(1661,136901949841574),(1662,7158066364011812626543),(1664,1441211808303480877),(1665,435580206647270394557213524506863172894724),(1671,963862687354896441),(1673,3800470679781103681558),(1674,188022595969046),(1677,1724175665335251888982071854546948),(1679,1720501515855061054),(1681,1153061708111863998),(1682,103365435662484),(1684,1751954682080706564),(1685,2695489),(1686,1657454962584436816),(1687,139100771614868),(1688,963870384338944063),(1689,1720444882751512638),(1690,1148547113099509926),(1692,68727597793340),(1694,911217564834510596294926811183),(1696,210015244656719),(1697,175926021652509),(1699,1153058407294886057),(1701,732940295017623062850151153688),(1703,145655974592827369775372087065332959723524),(1704,93696436745360302324047897),(1705,1630372891680661546),(1706,1121523315305283753),(1708,29621892593281207156228121),(1709,1053904442661593172),(1711,1144045709810909342),(1712,8707921675158453280930),(1713,13208364209366475989071),(1716,1657386792661884969),(1717,1441196415140692016),(1718,1153061708312830135),(1720,66528037658660),(1721,1540300897656692758),(1722,572019282264178729),(1727,1148536114761744543),(1728,8120975410),(1730,1540287703517159497),(1732,138555109081173),(1733,65893504672012992762839186),(1734,837759701248860306),(1735,8121049138),(1736,1720444884026613847),(1737,1153061707843092655),(1738,2292105426830165765949484571869188),(1739,139099832082580),(1742,12349374616),(1743,113812272791734),(1745,11584825526706525061162),(1747,23891640325),(1748,767598993546580010801077567526),(1749,544987785875390520),(1750,927841590474686518),(1752,113261375897684),(1755,136904701575337),(1756,1144052852139614315),(1757,1441214007326613529),(1758,1053959968133062742),(1759,107212853936277),(1761,4169459615997574684745),(1762,210563725320228),(1763,139100973129898),(1765,1148544913472151727),(1767,139651399532613),(1768,1139541013624463509),(1769,96723400130639419113193528),(1770,1053925883809447993),(1771,981897980142665813),(1772,101166076854423),(1773,100065759666233),(1775,1067465274155147428),(1776,11437945196085938651195),(1777,71939757146614470372851874),(1778,1720444884228071483),(1779,1071985917487956135),(1780,103366442328217),(1781,117269973957713831009583108),(1783,1441211807900737568),(1784,508958439838654489),(1785,210015244443679),(1787,1148549312122437783),(1788,1148519072331587750),(1791,92370051023005),(1793,104465886994601),(1794,544997681479884825),(1795,1148556460089393342),(1796,2292112849937298661624139822972932),(1797,963883581633183830),(1798,127006345191593),(1799,1076489519061254295),(1801,1144027566728003710),(1802,1071983719337189542),(1805,9408915964910835785879),(1806,1148531167764930743),(1809,11806461204855593074729),(1810,1022656044101540738214270124036),(1812,927851486079336520),(1813,62129588174898),(1815,102815747006615),(1816,4169446102449913503817),(1817,16913350765),(1819,9371999958208611074086),(1820,9150639005131887558712),(1822,14362320982),(1823,1024112),(1824,1603410124566347844),(1825,1144050659156230239),(1826,1724940783850954777),(1830,16912957498),(1831,1135035757280305188),(1834,17046683773),(1835,139652338942047),(1836,208922913775676),(1837,1035945570563047519),(1838,1144052858179518559),(1839,136901815509156),(1840,17047715966),(1842,1148538315395907738),(1843,128658296299604),(1844,1612349146919657510),(1845,1603420021513486404),(1848,16913465464),(1851,139651869827258),(1852,1148531167496429731),(1853,13208377722364716572713),(1854,120410080796831),(1857,1603421121025130564),(1858,1053942376886517823),(1861,14698537122),(1863,14351972229807048187922),(1865,1720503715952058462),(1866,16980476108),(1867,1035930177400332346),(1869,75262384454951414499467367),(1870,120409543688351),(1871,1153061707239121071),(1873,7896044216645155479575),(1876,1400681610680279065),(1877,113262516879511),(1878,136902687924377),(1881,128658296529007),(1882,15704498282),(1883,1004420377399976102),(1884,1053944575909773375),(1885,1135009369202589759),(1886,1139541563448058075),(1890,14094366432287129591914),(1891,1135009372893577279),(1893,138554169589859),(1895,837769594772381754),(1896,1148556460089524414),(1897,71939609590682877617750162),(1898,139654017630367),(1902,16913350762),(1903,900822188578897983),(1905,8560118007651766681736),(1906,1720444884228038715),(1907,1121499672315396242),(1908,9298280522169254707346),(1909,138553900974165),(1911,16913186902),(1912,16913317990),(1913,1035927976698961979),(1916,1121524415823651010),(1918,579425458335557319527531774011),(1920,1657386792662163497),(1923,8080637785665917083794),(1925,1135035762380628092),(1926,572019282264367177),(1927,12214837302),(1928,75264118629069118711857314),(1933,109958746767441),(1935,1139530016427901081),(1940,927846539149631651),(1943,1720503715952058430),(1944,96720780940684426266247222),(1945,13577857590521580322922),(1946,1720477320760639572),(1947,92369178271801),(1952,8707921669113823994052),(1953,196819494387719),(1954,13208364209366475874383),(1955,23891558477),(1956,1024017),(1958,175926021652497),(1963,1477307135977652241),(1964,1139539910958850201),(1967,180333329326097),(1968,89620667891861),(1977,1035945569489346646),(1980,767579046122919354892242370616),(1981,15436062822),(1982,8191340769758934417566),(1983,77077655112609079869554862),(1987,7969853728537095381128),(1990,131407344877727),(1994,66527366152242),(1996,1053942376483864633),(1998,1076488967493869762),(2001,1144052852139614311),(2002,3023211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2443416 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabe33f8ad50d99 0x23e4025850b1d15 0x7e417082f11baa 0x22f431a84650bde) (w 0x35453989ac83f3 0x58425b8251023e 0x296c528851d0bee 0x140451487e7145e)) (q (w 0x2aba08fc7e9142a 0x1f446a1811f1b2a 0x22f451487f30d4a 0x15643f48a150a02) (w 0x47e31a87ef137e 0x23e414ec04b0539 0x47c17082f11baa 0xd4c0fc8575037e))) (q (q (w 0x1fb42808935055e 0x84c0428b370956 0x18d43f789bf0ece 0x119412f81071246) (w 0x30c0ec8045007e 0x1c4017802702b2 0x18542cf8e0a807f 0x39041de81e0820f)) (q (w 0x155c43c88b11072 0x514681411f92a6 0x41c232811e83b3 0x1ef44df86a5135e) (w 0x1fbc3f387f314b6 0x254448e86350fd2 0xfc49f89531ee6 0x11401784df02b2)))) (q (q (q (w 0xfe03882bb004e 0xbc02281051efd 0x1141ba812e820f 0x1c40138107010a) (w 0x12ac157411f807e 0x21431a87ef137e 0x85a097c02f00e2 0x6dc0ed8c0704ba)) (q (w 0x5820acc2f91d16 0x1f9c517851d106e 0x58462d8c7a82c3 0x1b1c6a1805b0ef2) (w 0x1a943f789bf05e2 0x1fa452d8b090fe6 0x56447d41618c6a 0x2224460846502c2))) (q (q (w 0x251c49280c31092 0x41c08f812f06a6 0x25ac01780450aae 0x25540138071007e) (w 0xa201fc03f12e6 0x1140388027026e 0xc840c84027807e 0x29dc02289a3001e)) (q (w 0x1a1c01786790bc2 0xfe01381b1004e 0x3b74281821f1229 0xfc09c8eeb0426) (w 0x319c0138eef004e 0xdd4703403f804e 0xfc013802f00e3 0x2e7c53b8ca4820f))))) (q (q (q (q (w 0x9c01f802f0d0e 0x47e0138107064a 0x1a94734855903c1 0x1f9c3f987bd137e) (w 0x178c23287e90fde 0x25f45cf86150c6a 0x224442888c90576 0x24a44bb896f0aae)) (q (w 0x9c08f8959020e 0xfc01784df008a 0x41c01381c0807f 0x3c1a4403f807e) (w 0x18d2083c37d1c3a 0x9e0138e71007e 0x1a4411480d719dd 0x24ea01fc6b3159a))) (q (q (w 0xa84491411f94a6 0x454745412f921e 0x2f74301837905ea 0x4de2208270822b) (w 0xbc0228c9b1b62 0x6242648db08273 0x4e602281390c12 0x30540228b6f0cbd)) (q (w 0x9c33f8137005e 0x1dba09bc02f1936 0x56626e8135132a 0x2242a784091791) (w 0x4c008809b08ee 0x28545148dad001e 0x56426481618ab2 0x5660178045022a)))) (q (q (q (w 0x5641bc816109b9 0x1fbc3f389bf145e 0x11408a86350fd2 0x18242f08139005e) (w 0x13b208ac027026e 0xd2c54f843d026a 0x4d615d837515ae 0x4d413e811505a5)) (q (w 0x4560138045005e 0x13240228ad703e5 0x7ca09ac115004e 0x4d41bc8115008a) (w 0x1b2208ac02704fa 0x9c022811504fa 0x15741dd892c822b 0x49c28641358756))) (q (q (w 0x35c349803f0dd6 0x3652093c2a10596 0xef41d58aaf07aa 0x140414a81270aa6) (w 0xb9c50a8d430e3e 0x24844b5890d1de6 0x49e50a8a291172 0x265c35f872f051d)) (q (w 0x12d209bc35506ba 0xefc0e885710006 0x26943f881371836 0x26c3f48a151452) (w 0xb9c31a87e7145e 0x3144cf8ebc8007 0xfbc2078413021e 0x2ebc0df85890b06)))))) (q (q (q (q (q (w 0x18e43f389a51bc2 0x241c48d82a105ce 0x43e1bf8175119e 0xefc4e2856f0269) (w 0x35c15e877d0a32 0xb2c7bc81d1039e 0x1fa43f389a5175e 0x30c1f989430c7e)) (q (w 0x241c17382a1021e 0x20d445688751236 0x109c0ae84a906a6 0x11408a837f1cfa) (w 0x43e01780270c7a 0xd140e286ab0af1 0x35c4768d950a66 0x2e142c7851901a6))) (q (q (w 0xf2c1f784b50972 0x28a43f787671462 0x1f9c517848f1a86 0x24943f986a51e9a) (w 0x18e43f48a150a02 0x374415b413585ce 0x4e625587310cbe 0x34c0acc00911aa)) (q (w 0x4d469a81bf059e 0x1f9c4d2815d09be 0x18aa09ac2e70c72 0x30041cd88fb0a92) (w 0x163c2998bf7038a 0x16241e583ef096a 0x2ebc16581bf01ae 0x1f4426f81350542)))) (q (q (q (w 0x1f9c51789a50fde 0xb9c31c87f30d4a 0x6fc60d8158826b 0x269409a858305da) (w 0x4d617386390fce 0x14646ca85470735 0x20a443483cb096a 0x14043f38a2f1142)) (q (w 0x18d43f986a51a86 0x5860ee816682b3 0x3cc443f83330271 0x5840138d350b32) (w 0x115c25483531a6a 0x4541bf8e7d075e 0x26220c4c027008a 0x6241f781590b1e))) (q (q (w 0x18d43f986a502ba 0x39f421e81351222 0xd4c022837f0952 0x43c01381150c7a) (w 0xccc09c88d282b3 0x36541cd8395031e 0x20a4434815d1a86 0x5844c441399142)) (q (w 0xf2c25a85190272 0x14040ac85830b02 0x1f9c3f98a2f0d4a 0xd4c09a89110c6a) (w 0xdfc73e843d0952 0x43c31e8045022a 0x7241034135804e 0x15742ca88ed0082))))) (q (q (q (q (w 0x1fb42808d951232 0x4e649089250136 0x137c09381950edd 0xc022837f02ba) (w 0xb9c6a18f4d0272 0x109c0ae83530b36 0x1f4410980c31cfa 0x26943f787671462)) (q (w 0x1fcc35287e7145e 0x18d43f48a151452 0x9c017804506fe 0x81a09cc4df022a) (w 0x104130829b038e 0x15742ca898911d6 0x26c3f68501120a 0x228448689111206))) (q (q (w 0x1d9c51786a50272 0x1f9c3f98a151462 0x18d410987e90fde 0xdfc73e815d06a6) (w 0x45401780c3008a 0x12a4087813507e6 0xf641df40418c7a 0x241c4a18c310ae6)) (q (w 0x20d445688751236 0x1fbc4df86030bc2 0xa945a9410f8c6a 0x15645e481371336) (w 0x1fa445289210136 0x26943f789bf0fe2 0x18d43f38a2f08ee 0x10cc2e68c54826b)))) (q (q (q (w 0x25aa08cca290232 0x4640934137843a 0x140409b80730396 0x3d346a1800312d6) (w 0x1f441738355175e 0x1fcc35289a50fde 0xa843f38a2f08ee 0x1fa450a8a29026a)) (q (w 0x63435840038c6a 0xa6c4c8839d0b9a 0x74c0ca816680e7 0x46417880728233) (w 0x1afc35d86ff04a2 0x84c3f986a5132e 0x57448888a11452 0x18d43f48a150a02))) (q (q (w 0x1fbc3e88aae80e7 0x376a08cc7f30d4a 0x23ac08c82e1053a 0x1cc1ab826b038e) (w 0x2f242a78905037e 0x240c6d6809b16ee 0x137c001890d1222 0x26fc06185e10b36)) (q (w 0x18d43f38a2f0fde 0x11408a810f0426 0x9c01780410c06 0x180c1be82f48007) (w 0x9645a6404197ba 0x1fb471440738b6e 0x1cc6d880390b2a 0x137431a87ef0ece))))))) (q (q (q (q (q (q (w 0x41473c837d07e6 0x104061867f0952 0x16d201cc02f008a 0x13b40958133133e) (w 0x10f42d58e9480e7 0x13742548073020b 0x1ce01780450082 0x43e02288bf138d)) (q (w 0x6fc16f810519ed 0x1cc08785e11792 0x1fbc4df81150072 0x1ce01380030c6a) (w 0xe40398673168d 0xe01381150006 0xcd40ec89c10c59 0x23cc3fb829b038a))) (q (q (w 0x16242c183ef0b1e 0x12a41738baf037e 0x20e45ee860306a6 0x255448e82a110f2) (w 0x15c411e824a8073 0xc62039cb850782 0x8842d68117162e 0x1f7c0db81ab09da)) (q (w 0x24bc2ae867f0956 0x6fc25483f300e6 0xb9c1aa8baf097a 0x24fc43c88b11072) (w 0x1c7c48e82a102ba 0x30c4df87670fd2 0x1fcc352803912a2 0x1fbc3e887e7134a)))) (q (q (q (w 0x382c48489550c6a 0xbc0138115008a 0x157473e41058006 0xb9c5d78073125e) (w 0xd4c25482eb07e6 0xe40618951020a 0x1d9c4df89a50d4a 0x1fbc3f387f30fa2)) (q (w 0x21e445888390c6a 0x24fc013802f12aa 0xa840228e0b02ba 0x454001891d1212) (w 0x2cbc17c88f28073 0x136c22b83af0836 0xb7c16b80e519ee 0x2f242b981bf0796))) (q (q (w 0x178408a80c30a9e 0x26fc705837d0cfe 0x1044a886350fde 0xbc4aa80450072) (w 0x3992001c003004e 0x16dc255857f1b1a 0xe62208609010a 0x11401381150006)) (q (w 0xbc3018b9e8007 0x156a039c003004e 0x246c48382ad0672 0x31ea061c94b048a) (w 0x7444cb86e7082e 0x2ebc7a68d430596 0x26c23b82a106aa 0x1a9451489b1091e))))) (q (q (q (q (w 0x285438f89a5145e 0x18e43f487e70fe6 0x26c17389b08137 0x3bbc77880c31c9a) (w 0x29e2f780a68137 0x166c26f80730135 0x1ce0018115004e 0xc703837d03e5)) (q (w 0xe4017804500e6 0xe08a8027008a 0x56c05a80c518c9 0x10f40048ebd133e) (w 0x180c49389571cfa 0x2f74102817b02ea 0x1146c480411226 0xbc00180291292))) (q (q (w 0x45401c8027022a 0xe2518045004e 0x9e4998d6911ed 0x196432e8c171cf9) (w 0x2e4c30189cf0053 0xbc340867d03e2 0x27940ff40398006 0x114039c00f03f6)) (q (w 0x180c2f0868114ee 0xc0f8802f1726 0x302435440398072 0x26e4a289471446) (w 0x180c34080290cf9 0xc0f8802f1726 0x273c03940298072 0xbc33f85e10c1a)))) (q (q (q (w 0xe600181f1008a 0x13b4351814f1989 0x1904321805105b6 0x7a4193848b0236) (w 0x12a425582f50102 0xdfc33981f1005e 0xc07980450072 0x1cc2c584d080e7)) (q (w 0xc0f880450ce6 0x162c24040738072 0x29dc33c85e10322 0xc0f88045005e) (w 0x128c03940398072 0x3e1c5db40398072 0x160439886410c86 0x2d8c1f780510b12))) (q (q (w 0xbc33f84a90956 0xc01c808503e2 0x1c7408f897680e7 0x38cc03d8e330a6e) (w 0x30e1d983ee80f7 0x7a4542864305ad 0x43e353894a820b 0x274c08ac7cd0941)) (q (w 0x1ec08b84ed084e 0x4147268c67021e 0x12ac03e83ef16c6 0x1cc2f086730952) (w 0x21407981f1005e 0xa40018e330072 0x1cc47748ba280e7 0x5ec25484ab0b06)))))) (q (q (q (q (q (w 0xa4079802f0cfe 0x1cc2c58039010a 0x200203dc00303e2 0x2e52082c085103e) (w 0x4142818351060e 0xbc633847d09d2 0xc01c80f303e2 0x1ec33980730052)) (q (w 0x7a467d41058956 0x19cc3c281050233 0x7c4039858b00f6 0x163458a40738006) (w 0x26c5b1811480f7 0x109c25484ab13a6 0x38cc2f080851cfa 0x1cc33e81f10cf2))) (q (q (w 0x3cc0148039005e 0x22ec5ca409b8006 0x31d446184e90a06 0x1cc33e837d0136) (w 0xa407981f1005e 0xe625180030072 0x1ce0798b2103e1 0xdbc02881130fd5)) (q (w 0x16042c686410c86 0xdfc1f781751a6a 0x12a40228073119e 0x180c33c80f317ba) (w 0xc01781f10072 0x11047be880280e7 0x26e5ee804106fa 0x177c03182651dcd)))) (q (q (q (w 0x12ac0d481a50b66 0x160c73e8e9d087a 0xdfc25480730b16 0x2f7430180290136) (w 0x11401781f10072 0xe251800301e6 0x19f2014c72d0591 0xdec020402f86ea)) (q (w 0xb94472403997ba 0x11608789468083 0x612039c5e50d51 0x30ea04dc6710ce6) (w 0xfec2b541058076 0x103402482b908aa 0xccc0a486ad060e 0xe5c35f89971202))) (q (q (w 0x40425c89cb1b76 0x296c52b871b0e7e 0x1c9405a85190a3a 0x4342ed87230e52) (w 0x41401d892b0d12 0x233444a885512fe 0x23a4172818f01a6 0x13bc4b34049922e)) (q (w 0x7c4086c94d020b 0xa441ab8cce821f 0x45627789648227 0x127420f411b97fa) (w 0xc2a1411f87ca 0x281c54341278a7e 0x4544a5412b8c6a 0x4ce258894c822b))))) (q (q (q (q (w 0x2de209acb6d088d 0x2c0c2584137900a 0x296c50a8c790273 0x13bc4a3414f8782) (w 0x56e279897c82b3 0x2c120b0c58d0601 0x1634325416789be 0x64620980508313)) (q (w 0x4520cac4ef1295 0x7dc67a411597fa 0x277c3128a73048e 0x7061d083da8363) (w 0x37aa0e3c5db122d 0x2dd460d41cb8b96 0x7461b0890a839f 0x78647485db1255))) (q (q (w 0xb3a0f9c3c11275 0x3b3a0fbcc1b1d46 0x357a0fccc3b16ea 0x7fe197832b02f6) (w 0x247a109c4ef1215 0x312210bc91b09de 0x146c51e421d8032 0x28f2114c91d043f)) (q (w 0x452122c9851cba 0x774624424b81e6 0x94625484ab0792 0x1e0212ec4a30229) (w 0x3122054c8150152 0x97e254878503d2 0x40a122c2451229 0x91447342619606)))) (q (q (q (w 0x245c001890a848b 0x2332135c51b0a22 0x256a138c8b50006 0x30320f0c91703c2) (w 0x7de48e81f70e4a 0x1f3c6dd86631ad1 0x31bc3b587650d4a 0x55213ec4991be2)) (q (w 0xc245aa8c6102ea 0x126452e8cd482ab 0xa8448a41758782 0x2562147cda91252) (w 0x7cc13e4245848a 0x25f43418c391276 0x252c122898511fe 0x36dc08a81f111ce))) (q (q (w 0x1d3a122c11503e2 0x1f7214ace0b0946 0x44007829d89de 0xc6eb42af8026) (w 0xa7445b42b99c26 0x44009800f0946 0xaf64f487d2853b 0x199440687d11ad1)) (q (w 0xc709851b19fa 0xa7470584ef0e9e 0x4400780130036 0x44009800f0fba) (w 0xb4c5b1875c85a7 0x3c00983f7053a 0x178469642d38022 0x1f1c3408b930cb2)))))))) (q (q (q (q (q (q (q (w 0x36143c587d11076 0x49c7058003116e 0xb4c26e8499053a 0x4400780130036) (w 0xb745988e1285bb 0x4c00d82d309ba 0xa747058011001e 0x15d44e282bc85a7)) (q (w 0x202c55284b70a9e 0x22fc0fd8665191a 0x3c0098089003a 0x382c2ac851b0022) (w 0x19944058b3d053a 0xa747058e130a36 0x2262c583c8803b 0x38a4044801d09b9))) (q (q (w 0x3c008801305a6 0x384c04484dd0bd6 0x4400780130036 0x22da00dc2d31c52) (w 0x6e00d8003055e 0x766b985251719 0x22600d86350409 0x3d02102c99f0cbd)) (q (w 0x145414a429d87ea 0x2b943e942958a36 0x22fc0fd8ab10cd2 0x28240098011001e) (w 0x4400782950fce 0x832044c0890026 0x22415c41fb8baa 0x4400780130fba)))) (q (q (q (w 0x461a6865a801f 0x39c10781910999 0x37c26981550116 0x31241da85848027) (w 0x64660c84228113 0x4ea106cd8b1b8d 0xd1c6e3832f06e6 0x2c1c7ac823a841f)) (q (w 0x83c12a81a70afa 0x31415880f30182 0x83e1a383090566 0x83214ac99f0ca1) (w 0x1f400d420d868e 0xcb200dc08100fe 0xabe09d85c3070e 0x8ea15ccd550af9))) (q (q (w 0x83c1578083052a 0xac40d382550d02 0x31407980c1041a 0x19741a383090566) (w 0x1e94499420f868e 0x111212ac8df12d6 0xe0c1c385b7010e 0x83400c817b00ca)) (q (w 0x6f46e3832f03fe 0x5ee1a382630afa 0xe4428085eb0361 0x847ab89c9075a) (w 0x1b743b28aa50fa2 0x31a4405880d0f4e 0x87c48641ff983a 0x7fc46f820d92a2))))) (q (q (q (q (w 0x12941d88ccd0d2e 0x7b41a985830036 0x170c19685ad046e 0x2ac09f8383065e) (w 0x19140bd82b71dce 0xc1c17e805d0c86 0x1a04107834705c2 0x2b7407986510b72)) (q (w 0x237c106897080bb 0x17ac162801c827f 0x238c1c8854f16d2 0x5ee109821f11ba) (w 0x241c5f485eb0039 0x4340bd8941128e 0x18820bdc13f183a 0x253c484895b1b8a))) (q (q (w 0x129409fc13f02f6 0x4fa0bdc1ad0572 0x190425283b50b02 0xd4c0d680f302f6) (w 0x5ee0ac8960827f 0x7fe60e810f0722 0x8364ae84ef1285 0x33cc0df81e303fe)) (q (w 0xd4c00d813f094a 0xcb42d682370afa 0x31c0558383065e 0x3cc02e82b10566) (w 0x83c1a386510b72 0x80200dcadd0d02 0x1e5a02ec29b05de 0x35d4479413f9476)))) (q (q (q (w 0x19c63141ff92a6 0x6c00a834716c2 0x19f200dc01b015a 0xa566cf867b091a) (w 0x3a157cd5b128d 0x9e433442b986fa 0x14e400742bd8cca 0xd7c16542c58a76)) (q (w 0x1a842db40cf819e 0xdf464f800e85a7 0x2a9c69942dd86f6 0x27c46b942eb8a4a) (w 0x6940f642ed9a66 0x1a44216812483db 0x3182092c2a3054a 0xa8448442f585f6))) (q (q (w 0x1fc0074301923a 0x258203ec07d0102 0x25ea03fc95f1ae2 0xd4c55440818bca) (w 0xc5e254807c862b 0x18146f143198956 0xb4c69a4321810e 0x98c0de42d38c06)) (q (w 0x79c44b858284c7 0x17fc1b48666864b 0xcbe11b832e8687 0x20ac041817f1e21) (w 0x14ec007434585fa 0xd2653c867d1b26 0x421a5c5eb1b21 0x17340d840119886)))))) (q (q (q (q (q (w 0xa2c20885868363 0x5fc0dd838513ce 0x29bc70681e31bb2 0x7841a8c47d0b22) (w 0xda63fe87b30036 0xc1c1b481f10209 0x1ff41a8804886d3 0x6c1b48c1d03e2)) (q (w 0x253418387b312b6 0x7840248c1c86d3 0x1bc20f0c95b0036 0x7860f0836f85fa) (w 0xe1e25384a500f9 0x16cc2db845b0889 0xe9e25284a3073f 0x306a1d5c6051815))) (q (q (w 0x7521d7c2a11756 0x188a1d8c54f0aaa 0x4a1d9c5ed1e8a 0xc0c630808b152e) (w 0x40c04f80be8027 0xedc11c40bf8202 0x16342e742398032 0x4de09b8d688777)) (q (w 0x3e341dfc48d024d 0xf26340867d0cf6 0x2d2c1a98dbb11b1 0x13d442343498692) (w 0x12641a4893f0a22 0x250441a88ad10ea 0x24fa1a4c92d0006 0xaca1e8c3e702de)))) (q (q (q (w 0x3b21eac0c505f6 0x64421184cd010a 0x5de0bb87a881db 0x34c1748ac91651) (w 0x22ac5d3800e8323 0x374c6b443d9915e 0x10260648e9a87f7 0xd6c57b8c53199d)) (q (w 0xd6419a8e08881f 0x3b7c64e441186ae 0x23e2209c937126a 0x105e47d88ed1bca) (w 0x23b220dc525110d 0x107e492891904fa 0x2bea1fcc3f90f9d 0x246c49f89071cce))) (q (q (w 0x19ec0c186788847 0x111e1ad891e8867 0x248c47c819111c1 0x64663b8551121e) (w 0x71e49581c711d1 0x11364a8869f12a5 0x41a228c355075d 0x136453441079cf2)) (q (w 0xf4c5c18a8088af 0x12142448b0e87a7 0x2e1c0c18127052a 0x1b02233cd230c06) (w 0x30e1418cab0186 0x27b2141c42b1a9d 0xfb4587442b83ba 0x182c00744799cf2))))) (q (q (q (q (w 0x8cc1d344858c12 0x96c14f4233870e 0x23a212dc28d0356 0x12fc6aa428d9366) (w 0x1ae214fc38713aa 0xc2c0c4448b8d02 0x3e7404187fe8313 0x1602246c4870c2e)) (q (w 0x2f4409a43eb87d6 0x190c6214135891a 0x4d42ee82650cba 0x9960f8800308b6) (w 0x1f444e4803d1e65 0x11a4405880d154a 0x16240fc85e103c2 0x128c0d286f107de))) (q (q (w 0x10d4063807d056a 0xec74a834f0872 0x162c32f8003084e 0x99432c864303e2) (w 0x27242dd8610807b 0x202c4088aa50d4a 0x178441f81e108d2 0x69437883ef0b12)) (q (w 0x31c03e82b50946 0x3a541a78439086a 0x197c19980030076 0x190c0f8858d0b16) (w 0xf601e82650cb2 0x2724354883f0c21 0x204455287bd0d4a 0x1784234880b1012)))) (q (q (q (w 0xca40f3825b03c2 0xdbc1c08801001e 0x139c0328333084e 0x197c01d84a309d6) (w 0x10d421c807d04ca 0xc0f8803d026a 0x996183898a84b7 0x10e4063807d04b6)) (q (w 0xc01e813500ca 0x47c5e6403d83e2 0x243a08fc4d90816 0x4d64a988e1043e) (w 0x242412dc3af1239 0x2f341e58551155a 0x11fc3c44135826a 0x6ac0df8135010a))) (q (q (w 0xb84155832504ae 0x7e40f0811f0c9e 0x128c026846306de 0x47e0f880030076) (w 0x4d64848c7704b5 0x1340f08af51559 0x4d4001803b03f2 0xc9412b81ab037e)) (q (w 0x192c0fc82e10556 0x117c32b87050c92 0xc01d84a3023e 0x215c3c4411f83e2) (w 0x4d212dc0030106 0x2ab432781bf05c2 0x185c1e584070b06 0x127c3c44325979a))))))) (q (q (q (q (q (q (w 0x78412d8325010a 0x47c016836f03f2 0xc01d84a30032 0x2143c4411f83e2) (w 0xeba192c3f5111e 0x4d40fb851b0322 0xb8415581ab037e 0x16e432b86df01f2)) (q (w 0x95c0f0832508c6 0x64c1b7825b03f2 0x3be42c584a3009a 0xec6cb8069023e) (w 0x3c1c0f880190006 0xf6063803d0946 0x19140d284250439 0xadc230845f0c86))) (q (q (w 0xf432e865f0566 0x7c42518d9700d2 0xf618b80c7009a 0x3e603283831d29) (w 0x31c01e8265062d 0x5d4480403d81f2 0x25e44bf88e9127a 0xf0413e40c7929a)) (q (w 0x47e2878df081f3 0x3b1209acca70731 0x8a44814191993a 0x12ac01e41ab91aa) (w 0x78623e81f0807b 0x245c1508dcf1c55 0x7de4bc897f1256 0x244472b85510171)))) (q (q (q (w 0x3c34482421d92e6 0x2462114c9071222 0x95e48d89251e1a 0x4be09782290542) (w 0x12c425b80ff0fc5 0x2a9438f85050a02 0x202405c83cd0efe 0x146c55683c11016)) (q (w 0x251449a8ec512a6 0x22f44228923121e 0x30ac0c84229910a 0x4bc0fc821d0aa2) (w 0x7dc26f81f90452 0xf40f080030076 0x7e426f822904ae 0xec01e81e103ee))) (q (q (w 0x311449e412f8006 0x128c09741919202 0xc01d8012825f 0xfbc5478ed283ef) (w 0xb6c16b80e51cee 0x12a4255807d03d2 0xc0c0f880030076 0xf40f0812f03ee)) (q (w 0x254c7868954807b 0x63c471412f925e 0x191c320801083c3 0x1a0c58a4011869a) (w 0x7c410ec58d03ef 0x3552114c03d0006 0x9ac48442578616 0x1d4c27a805a84b7))))) (q (q (q (q (w 0x9960c1848080b7 0xc0c0738a27070d 0x9f6277896084d7 0x1922155c9470946) (w 0xc0bd430b8d02 0xca601e827c862f 0x25841d7cb470079 0x251c71f897d09de)) (q (w 0xd3e1a782b2879b 0x12c463380b502e6 0xc246aa80510782 0x5ce4a3847d126e) (w 0x1b4c69480b901b5 0x2f441386cb02ba 0x161464380ff0c0a 0x202c1e58aa50b02))) (q (q (w 0x24941ad8887155a 0x1414633803b007a 0xf040ac84b112c2 0x255407a88891092) (w 0x395c23e893712fe 0x19041558947062e 0x249201dc3cd02e6 0x25fc10780db910e)) (q (w 0x395c01d877b1412 0xf3434182ab062e 0x1354362403b862e 0x576001896081ff) (w 0xee01d81f102f5 0x395a0b9c25905a5 0x576259851102ba 0x5ee007860509a1)))) (q (q (q (w 0xa6c207420f8c0e 0xc5e2928d3085a7 0x239a078c0b101e1 0x1fe44c243cd831e) (w 0x102e01d88e2880f 0x109633288871d2d 0x3b42213c80515f9 0x8ca21acfa30bc2)) (q (w 0x10e673b83850516 0x250c48d82af0089 0x24cc4c7896a808b 0x3ba22dc8f711be) (w 0x5409d40ef802a 0x5600a813c88bf 0x1f200bc0170275 0x2c403e409d813a))) (q (q (w 0x2b6056807c8163 0x1f2059c0b300f9 0x3a403e40c18182 0x4c6098807c81d3) (w 0x308203ec12d00f9 0x180c2d8412d8006 0x4f625182508277 0x5ca128c4a304bd)) (q (w 0x154471841738c06 0x73e15d81ce84bf 0xeca230c21f1631 0x194c3aa43b38a9e) (w 0x16602c81b088c7 0x1f8a0d8cf430399 0x12644be41cd8066 0x1206340867a88ff)))))) (q (q (q (q (q (w 0x76435d81cb171d 0x76614d8ae7028a 0x187457381450d79 0x752246c5cd0b96) (w 0xd8c33341d58e02 0x1744441449d8be6 0xf9c55080ec893f 0x133c525804d0b16)) (q (w 0x17340d98c78809b 0x19421e832481db 0x107a192ce95168a 0x2aec46a89271cbe) (w 0x195c15b80b5018a 0x24641e08325133e 0xb45a380031256 0x246463c81ad0952))) (q (q (w 0x107e0858929123e 0x16e4254802d0649 0x42c494841f0943 0x7c410b410b923e) (w 0x26dc3178b42842f 0x128c1b781aa883f 0x85c23e80031256 0x85e35d81ca8357)) (q (w 0x15345c085f30316 0x146c29684b5071a 0x85a1b7ca2f0932 0x36544d5862d0be6) (w 0x148442542178932 0xdbc251891c871b 0x296c3d3879d0f9a 0x246408587a30f56)))) (q (q (q (w 0xc492892b0356 0x14042828503123e 0x20b4452886d09de 0x5fc077410b9236) (w 0x7a416b89e90357 0x1ae4233436f85fa 0x129618187fc88cf 0x358a253c52b1691)) (q (w 0x5a255ca9b0bfa 0x117a057c0af02f2 0xe1a057c0af02f2 0x2d044fc44af931a) (w 0x86610c8586897b 0xe1a16ac2d50b11 0x72422844c99782 0x2b46ff8dbe88a3))) (q (q (w 0x3aaa266c8151b3a 0x354c4bb44d18516 0x3cc08544d792fa 0x19ec1bb82c489b7) (w 0x30bc2c443778cf2 0xae226ec5e10c3e 0x13a62c482df0c1a 0x13b62f8852914c1)) (q (w 0xd2e1a58b3f1505 0x141e29185270d7d 0x1c12285c58f1581 0x128c5fe450d8d06) (w 0x14761e088668a33 0x25da291cfa312dd 0x149e4b7897d0bc6 0x14a649985e31269))))) (q (q (q (q (w 0x35ca295cbe512e1 0x395c101452d81a6 0x4540018db91c66 0x14ce76e85e50966) (w 0x45429980f31249 0x2552299cedd0bca 0x3b742f285330946 0xc299ce61022a)) (q (w 0xf40864537822a 0x1a0422b45398a6e 0x2e4c3408ccb058a 0x201c07789e888af) (w 0x29a40088079037a 0x10cc22b858b05fa 0x2e4c3408ccb058a 0x2c6a008c5370bc2))) (q (q (w 0xf4c4aa40ef898e 0x254a22bc93712d6 0x4821e9c5e307a6 0x13d45758d9501a2) (w 0x9543cd87a10fa2 0x25744a888df031e 0xf4c42088b91102 0x377c22484570a52)) (q (w 0x16e407781bf0416 0x351c2c68b370cb2 0xb14287803d0022 0x12041ba810b1726) (w 0x10cc665800f08ca 0x462f085370d02 0xabc068c4ef12bd 0xf410680ef8bc6)))) (q (q (q (w 0x6cc1a441218a6e 0x1e74352856709e2 0x1f3c3ea87d70f4e 0x23c45c785510bd2) (w 0x12642778bf3128a 0x4842c685370d02 0x82c277892c8417 0x23d42ec89408417)) (q (w 0x24fa1a4c95f1262 0x82c1a443d389de 0x30d401d81210b1a 0x332c00784650022) (w 0x14dc3408433007a 0xa52008c5e10a72 0x2e4c09386810036 0x14e4090c6810866))) (q (q (w 0x82e00885370bc2 0xb142628893070d 0x178429c8b930416 0x14a449b420b8a6e) (w 0x9542f187c888af 0x27843d5879d04fa 0x250a13ec457166e 0x6b413e82af855e)) (q (w 0x13c2cb8307042a 0xa1c105850f007a 0x12045c982c504fe 0x9f629b85e10a72) (w 0x244222bc5e31df9 0x115e22b88fb08a2 0xccc22b84ef12b9 0x164441f82af0cba))))))))) (q (q (q (q (q (q (q (q (w 0x42c008803d04fa 0x14dc2f0868106ee 0x2d2c1058b370a72 0x82e29c85370d02) (w 0x44240801b1b3d 0x10cc5c9820b024e 0x14e42f085370d02 0xec2f280d08023)) (q (w 0x34629b8011007a 0x5c429b85e50651 0xbbc26e420b8022 0x1d8c20284010796) (w 0x10c1e089730e0e 0x162c49a80d111c2 0x44759858d11f2 0x2ec27b86b284fb))) (q (q (w 0x154c2aa80b70d22 0x28543ed80ed0962 0x23841e0827d14b6 0x22f44af88f9126a) (w 0x82c4b98885108a 0x163429b803d01a2 0x440b88eb30b16 0x53c30d840484fb)) (q (w 0xe5439f873d0eca 0xccc75c82ef0536 0xa8448782fd0ed2 0x14dc021801b0216) (w 0x163447c89730c5e 0x3acc2c589350782 0x4e42b442af8022 0x238209cca5b142a)))) (q (q (q (w 0x9f4068820b055e 0x257a008c01102e2 0x5c2068c9610bca 0x34601e80d109de) (w 0x82e6f989f10a5d 0x9f62f280d11db9 0x25f2157c50302e1 0x34613e82af01a2)) (q (w 0x161c4b5855708a1 0x23ec14381270986 0x42c1bf82951222 0xb8400d8705060e) (w 0x120421986490c96 0x25cc0ad86811726 0xc4b085e10022 0x25720adc0d112fe))) (q (q (w 0xc44584f30bc6 0x9f60ad80d10a56 0x133c3a1879d04a9 0xa5447b81271b76) (w 0x237c00d82fd060e 0x2e4c287864b0866 0x19242f0848106a6 0x9f400885270d02)) (q (w 0xbdc068815b0a56 0x9f429380110d02 0x9f6068815b0a56 0x56c295800301dd) (w 0x862077c27d01a2 0x12042198a790986 0x31c18586811726 0x442f08a75060e))))) (q (q (q (q (w 0x31e18480ef01a2 0x31c08a415b8a66 0x193a063c15b0006 0x442f08581097e) (w 0x2e4a063c0ef018e 0x34429c415b8912 0xb4424485868433 0xdec0c1864b001e)) (q (w 0x60e5c984810d02 0x14da13ec0030229 0x3bc00885e10306 0x48408a40118432) (w 0xc00880c70bc2 0x99424040118432 0xf44c240c79726 0xb7470640ef8006))) (q (q (w 0x60e0018bfc8243 0x3ba10cc2dd1775 0x3be4a681050a06 0xcac1b98371001d) (w 0xbf41b784cc84cb 0x63c1778100852b 0xb76251810c855f 0x25345c7814f0f99)) (q (w 0x261408680f30942 0x3bc18189011caa 0x3be49e897f0932 0x35a40e283cf0919) (w 0x1f340e78b850322 0x2254391873d0ec6 0x240417188cd10aa 0xfec0c8414f927a)))) (q (q (q (w 0x1c9c39287d10e7e 0x1b3c05e809f095a 0x285407681330d66 0x1404282814f14b6) (w 0x259c079810b03f2 0x25fc7308dcf09de 0x2404466885505c6 0x245c07a893d12b6)) (q (w 0x3be4a682dd01de 0x307408782950091 0x256c480897f1be2 0x3bc474893d05ba) (w 0x71c00d898481df 0x256c48b8c1d08c2 0x1244ad413391d2 0x43c077847d0266))) (q (q (w 0x3bc087847d052a 0x12423e804c8093 0x742024c0ef021e 0x10e467d40ef862e) (w 0x1a2426d410f8fd6 0x202c00e872512ca 0x24544ac866701a6 0x2022099c8e7080e)) (q (w 0x3cc0858469161a 0x199a099c0490266 0x64a077c66501de 0x139c2ef818500c6) (w 0x16cc0bd843d09d6 0x3c40d481e71bce 0x178406883190b06 0x143446183810266)))))) (q (q (q (q (q (w 0x3cc2c5847d1872 0x454341804903e2 0x3c63428adc81a3 0x8242d385e715b5) (w 0x14143ba8d1b0486 0x2c4415382a9000e 0x1fa43de85bb0aa2 0xef431a87ef0fa2)) (q (w 0x1862498060800f 0x296c74180071b1d 0x25e44a686350fd2 0x215444a84df168e) (w 0x1a144c1897f119a 0x286a003c0f11256 0x412099c555054e 0x317c1e24007800e))) (q (q (w 0x1c4a6410587ba 0x281431640079cc2 0x3340d8414f8c6a 0x2c007417b89ea) (w 0x7c42c6813c8017 0x3982086c10d0092 0x126024810d06d2 0xfbc24182590641)) (q (w 0xb6a086c387076a 0x23020c8c5891c1e 0x53e0488093029e 0x22b40a785630961) (w 0x320431d87e9142a 0x293c2c9414f816a 0xadc19981b18c6e 0x32040d6814f038f)))) (q (q (q (w 0x53e31b87ef1462 0x100c3b586a50725 0xd4c0bf81910796 0x33ec17e89e90666) (w 0x234047809315fe 0x320c45641e78122 0x3d7c05a8763142a 0x2d7c46442439152)) (q (w 0xf2c2c48b470bc2 0x24404680930806 0xb1c1c942599152 0x1dac37186a50202) (w 0xc24321889904b2 0x2340478243056a 0x79c45088c10122 0xccc2c588a9035a))) (q (q (w 0x6b412182b683cf 0x2341038c8103ce 0x53c462858b0122 0x16242f08cd883cf) (w 0x27dc3e784030796 0x24c0f3870d0e12 0x162c45488c1011a 0x1220f3c14f118a)) (q (w 0xe6c66c8c370cc6 0x2440478b470d02 0x90c67388c88487 0x1c243ce87410f9e) (w 0x6fc103870d1462 0x244046809303ce 0x53e0a788c51182 0x23220f3caff1141))))) (q (q (q (q (w 0x13bc45642439e92 0xf52163c8b504b3 0x3be4192899f0cae 0xb1c25486f1168e) (w 0x162c00d82e31142 0x90e121814f05c2 0x23120a7c2f1029d 0x81a0a7c14f0486)) (q (w 0x28c402fccd900be 0xbc431b87ef0fa2 0x23040a78091011a 0x6b41aa81e68487) (w 0x1c243528c810736 0x16e431687cf0fae 0x24404780930cbe 0x17a0f3c01b114a))) (q (q (w 0x1cfc3a087090fa2 0x17e0a78091011a 0x17c2c9833303cd 0x17e12188c51182) (w 0x228426a8251058d 0xbbc171864f1132 0x90c462805f05c2 0x27f4640405f829e)) (q (w 0x3cc45a414f8c6e 0x28ac54e84f3114a 0x23042e4862d0f9a 0x17c46480910126) (w 0x17c12188c480bf 0x79e081889880bf 0x164a0e3c2f1038d 0xb046c042438666)))) (q (q (q (w 0xac417d88a11e9a 0x81c08188990486 0x1fcc5188a570d4a 0x154431a87ef0fe2) (w 0x22cc048808d011e 0x1b4029806b00be 0x2d402a806f00ae 0x18aa0e3c2f1038e)) (q (w 0x22b4460801110a6 0x24c18487fd1152 0x14c03588b30122 0x154037805700da) (w 0x90e02f81c7118a 0x24404985bb0c51 0x1f3c36e8ae28583 0x226405a808d011e))) (q (q (w 0x4416042438486 0x1b4029806b1166 0x230402a806f00ae 0x231402f82430583) (w 0x1f441604243838e 0xb8419985930e82 0x231412182b5056e 0x189a0e3c05f038e)) (q (w 0x230400885bb07f2 0x71c0d680910126 0x1ac02f88b30aa2 0x1bc02b806d00a6) (w 0xbc40a7405f80aa 0x17c46281c7035a 0x53e5bf839a80bf 0x22820e3c4f304e1))))))) (q (q (q (q (q (q (w 0x13bc45a42438392 0x17c160c8ad03e2 0x2d417d81e6858f 0xccc52b82b70562) (w 0x23c31b81b10fe2 0xb1c46282f1011a 0x23141788c81035a 0x1fbc1ef41b1858e)) (q (w 0x79e16388c51462 0x79c10381b10485 0x1cd4048808d05e2 0x1bc029805700be) (w 0x2314035806d00aa 0x163c651405f858e 0x78c2c48a350796 0x23404985eb1172))) (q (q (w 0x33642f0805f113a 0xb9c45087d10ece 0x96413841b18fde 0x6c646086350362) (w 0x79e0d889f51ead 0x29bc0648a650201 0x2274046808f03ce 0x79e44c81b100be)) (q (w 0x24c1e089ff0c75 0x18e2103c1b1011a 0x6d42b442438362 0x2a1c1ed80050742) (w 0x6fc37989dd0e8e 0x38450f86d50dae 0xaec42c88190966 0x22740648a6f0e6a)))) (q (q (q (w 0x1bc029805700be 0x6d6035806d00aa 0x144412cc51b04e1 0x6d44588c3704e3) (w 0x1e740818101016e 0x1fc452d89bf14ae 0x23c12187e90fde 0x2de44c81b1011a)) (q (w 0x141eb81d3150d 0x1ccc0d68569078a 0x1b2c36882b50df6 0x295c08180bf016a) (w 0x1fbc3f88a5b137e 0x14c31f854f0fd2 0x2340368057011e 0x216a15ac1b100be))) (q (q (w 0xb1e0f18e0d0b1e 0x17c44e82dd85f2 0x40404f81b485ef 0x296c4df8a570206) (w 0x1fa43f787f11162 0xbdc39a863f056a 0x14c02a83f7016e 0x1b40358057011e)) (q (w 0xaec0d8808d00de 0x226402f889d05f2 0x27c5a780e080ab 0x295c0818101017e) (w 0x81c259863b0fe2 0x14c02a88a903ce 0x6c4046806b011e 0x962029c8990576))))) (q (q (q (q (w 0xbd445688b109de 0x1a942a6839b06a6 0x24c3f887f30f3a 0x6c41218091011e) (w 0x1f4034405380a6 0x6c45268f4c80ab 0x19fc2878c3680af 0x1f443ce862b0bc2)) (q (w 0xd843f787f1119a 0x24c02b863706a6 0x14c45081b10122 0xc1c44e40539182) (w 0x15e02988c500be 0x2324035c6811629 0x23142c688cd038e 0x1b602f889d00a6))) (q (q (w 0x24c1388a6d14f9 0x34ac1cd406f811e 0x22641e082e519d6 0x5841dd88a91142) (w 0xd6c03788b10f66 0x15c456801b114a 0x14c4628091011e 0x7dc036805f113a)) (q (w 0x227402988c50b1a 0x15e036866100be 0x15c02982c11189 0x7c01886bc80a7) (w 0x19c350401f80a6 0x16040ad80c680af 0x17e2c6860304fa 0x19e07780f308d1)))) (q (q (q (w 0x4c4094843b00d1 0x812034c237045e 0x1b61bc832d0252 0x39dc1c2828b0185) (w 0xa54054882a80df 0xb0c670407d85fa 0x282451f8669057a 0x14c51784b701ae)) (q (w 0xdc2a78d12811b 0x4aa047c0350066 0x2464468035006e 0x1a0443e84f31121) (w 0x2de443640938006 0x22444df801b101a 0xd41c485eb1506 0x21f2049c093112a))) (q (q (w 0x24c44440b78946 0x30e31a888c8127 0x1b6a049c0930121 0xbf403c40c785fe) (w 0x2ccc44440799696 0xd401882e901c3 0x2445a588610e1e 0x3be049808f10f2)) (q (w 0x6b443a89e110e1 0x21a45348079099e 0x21e42b6886501de 0x296c3dc8093011e) (w 0x1e60488f430f62 0x11cc4388c8b10e9 0x24c018803700f2 0x27dc04788790122)))))) (q (q (q (q (q (w 0x1e62a78f430f6e 0x21d2047c3e7095d 0x12ea048c0b709de 0xdc001887d0a22) (w 0xfdc04888790066 0x146c25d40939112 0x22241fb8033006e 0x24443c8093112a)) (q (w 0x87400d83508127 0x218415788650432 0xc4019847d05fa 0x220404988710b16) (w 0x232a05bc6d900f2 0x2182019c0310066 0x2dc434803308fa 0x24c43880791102))) (q (q (w 0x24424740338db2 0x23a019c033145e 0xdc64540918b1e 0xc407040378062) (w 0x18dc3f78a31006a 0x22341788033111a 0xcc06140318066 0x24401b88708067)) (q (w 0x1f9c3b38a2f091e 0x21d403c88810fde 0xc6019803110ca 0xc6c191814102c9) (w 0xd62c7820e8067 0x192c32684cf0b2d 0xb6c0d582d6806f 0x23dc1c488fa80f3)))) (q (q (q (w 0x2de02987388127 0x1ac2061c0531599 0x14c35940e180a6 0x40e029869881df) (w 0x1d6018805300e9 0x4a602980310d75 0x4ae01880530d7d 0x4c60188053132d)) (q (w 0x1a420a0c0311359 0xc4346415b8062 0x6ae018869482cb 0x27720d8c031197d) (w 0x14c63541b58062 0x79e0298cf0838f 0x15020fbc0530ef9 0xd02103c03100a6))) (q (q (w 0xc4694420f80a6 0xc4029811c8433 0x90e0188e24823b 0x96601880531b29) (w 0x226a10dc0310435 0x732138c0530062 0x14c21041cd80a6 0xc402984948517)) (q (w 0x14c0188b80855f 0xc40298c7a856b 0xb0e018840c8583 0xfe0188053007d) (w 0x346a174c05319e9 0x180217bc03100a6 0x72a181c0530062 0xc420841cb80a6))))) (q (q (q (q (w 0xc5e029833e8617 0x49602980310249 0x127a02cc05300b1 0x762190c0530062) (w 0x85a0ecc0530062 0xa0a10bc03100a6 0x16a141c0530062 0x14c283405b80a6)) (q (w 0x14c0bd43258062 0xc6018808c80a7 0xba2046c1290185 0xf044f08565049e) (w 0x93e0a080c282f7 0xca64f189a5083d 0x6340c58e8f0185 0x14440018962867f))) (q (q (w 0x1c2a1a0c9571c86 0x6fc13443618bde 0x2602134c2db05b2 0x2044ba43699602) (w 0x11bc38140818022 0x202459e87bd0ae6 0x17ac23a86651016 0x371c48f436f8aae)) (q (w 0x4a406a814086e3 0xde6185839c81ab 0x4c215cc37b0571 0xc5c098437f8e5e) (w 0x3c74f867c8713 0x5744aa4393824e 0xf3e30285b682bb 0x10ca1edc42717b1)))) (q (q (q (w 0xf2434083931146 0xf7676a83848727 0xf7e11382250505 0x6860cf81a104f5) (w 0x49e0438083024d 0x335a13dc1b1171d 0x2592149c293100a 0xfe62dc85c90cb2)) (q (w 0x258412f8b4712bd 0x5ea12fc1151282 0x2cf44f08a83032e 0x370c2e682710f4e) (w 0x97c34080490bd6 0x1264282850102f7 0x7d441e85911262 0x25844ae854f1282))) (q (q (w 0x12640bd425f822a 0x25742a781f5107a 0x25844a085010a0a 0x16417b417b822a) (w 0xa9c15487d10272 0xe443378809101a 0x42c2238c1d16f2 0x20f4183801b0f66)) (q (w 0x250449885050a9e 0x4544b080490bd6 0x2de400d810a80b3 0x17ac02c87a31412) (w 0x1ac08a89610092 0x97c4ae811502f6 0x19b45f684b480b3 0x1620bdca09145e)))))))) (q (q (q (q (q (q (w 0x2dcc10b425f82c2 0x5ec3cb87cb071a 0x253c60e825f03a2 0x141402c858d107a) (w 0x25044b084990a02 0x2fb4336417b8092 0x1e5c3b28a09170a 0x258424c854d0f32)) (q (w 0x173c46e818f1282 0x74402c858d02f6 0x53c10b425f8092 0x97c28f852104b2) (w 0x20f448581d105ca 0x25844a085010a0a 0x173c46e818f0092 0x58402c858d02f6))) (q (q (w 0x445cc414f80b2 0x1a0402f83f912be 0x258402c8941029e 0x1634035405f822a) (w 0x253a035c11500b2 0x1634485821f011e 0x24c475688dd00b2 0x584035804900be)) (q (w 0x3914443405980b2 0x16447a810b088e 0x192c34189610036 0x23742c58049183a) (w 0x9a202fc2fd094a 0x6c17e8425057e 0x1ae4ae89610bd6 0x17c035850312c9)))) (q (q (q (w 0x17e60e894f0092 0x17844cf83b70b61 0x205409b80c5015a 0xbf414a8b050216) (w 0x257402c88f50036 0x257c4a789611662 0xf0408d896119ba 0x12460e805f1262)) (q (w 0x134772895c80bf 0x1cec50480f91262 0x16447a835b1b76 0x6c085896111ba) (w 0x17c024801b0026 0x35d44af405f822a 0x1ae4b0805911ea 0x23e5ac8c5315cd))) (q (q (w 0x151409481cb171d 0x282442f849d1526 0xd9c3a0873b0fa2 0x53e171829b011e) (w 0xccc1848de90409 0x53c6dd87f711ba 0x6c085836700d6 0x242c08d89610a0a)) (q (w 0x16447a883d00be 0x17c4098405f8092 0x17e02f894080d7 0x259203ecb0500f9) (w 0x46e02f8bfd15b2 0x259408d85d50011 0x2594340865d17fa 0x237208dc05f17fa))))) (q (q (q (q (w 0x197419987f501fe 0x18943eb86a50692 0x46c4af80110b76 0x2ff44b286810536) (w 0x16447a805f12c2 0x16431a896280b3 0x31b402d83a281ff 0xb6a02dc5e30e06)) (q (w 0x53e17f811b81c6 0x114c1e280d50e99 0x18d43f78b2b02ae 0x124001805881ab) (w 0x7520abc51b0a22 0x54c057417b8356 0x74638981308357 0x16a0eac1a503dd))) (q (q (w 0x26f43e687c10412 0x16e2a787db0dda 0x312a10fc09f0515 0x9f4122425f897a) (w 0x17cc0e28af2848b 0x7c40ca805e838b 0x137c08a405f84fa 0x11dc658801e832b)) (q (w 0x1e740768501080a 0x203c3d38765154a 0x39744fc82931016 0x25644be898508fe) (w 0x128c4ac801f96e6 0x26144a581f31276 0x3cc085827d12fa 0x9a648a819512ca)))) (q (q (q (w 0x17c134825711fd 0x9f410e4245848a 0x97426c405f80be 0x7c4be421d848a) (w 0x256408a80f30216 0x17c47f821d09a6 0x9f44c28915048a 0x7e4a581f31276)) (q (w 0x39455683cb0321 0x7a416b89e906a6 0x128c18c8959052a 0x9f44c28f0b02c2) (w 0x45400f82fd03e2 0x3960ed8274803f 0x12c407d80f70735 0xd8c37781a105ee))) (q (q (w 0x96409882190be6 0x30c3bf820b019a 0x9f402f80d0819b 0x894127401f803e) (w 0x168c153842d0852 0x17e3dd8a1b0b42 0xe7a068c4ef11b1 0x31c1c340f78352)) (q (w 0x68623c838681f7 0x132210ec60317ba 0x9163068e1b0572 0x68612281a10cfd) (w 0xa7a122c4cb0589 0x2ac197424f860e 0x27e04f82ca84af 0x46603781190631)))))) (q (q (q (q (w 0x97668089b50b5d 0x58e1ca81630739 0x241c134c1f10425 0x1e741c6821684e3) (w 0x203c28085050fa2 0x24246238b73101a 0x245c48384991052 0x244407989030946)) (q (w 0x1ff448289150d02 0x84c18489070a06 0x3ce4838269120e 0x245427783af00b1) (w 0x3ce07989070a06 0x33210bc24f04e1 0x9641cc8335062e 0x321c6568505177a))) (q (q (w 0x2044552879d0d4a 0x82c405880d101e 0x240c0fc8917188e 0x241c03d801b0d02) (w 0x85c484825b1052 0x9c47878915031e 0x33648880f311a6 0x3e4487848b122d)) (q (w 0x391443740f982ea 0x3cc469801b03f2 0x244412d80cd11d6 0x5d67878915122e) (w 0x5d40018213120d 0x82e079804d02eb 0x241c28180f91229 0x5d410589051222)))) (w 0x33447580f311a6 0x1532066c90704d2 0xf38362 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8053252101),(1,2089179),(3,17047683198),(4,16980213949),(5,8707921675710759395486),(6,968378385838825631),(7,13825851550),(8,16712024175),(9,9372067503961651208345),(10,981886984288174235),(11,981891931754954907),(13,16980582587),(14,572017631923200022),(15,16913473660),(16,153941828894725),(19,111229661807632082501746790),(20,767594764003532456677125578802),(21,229254751510547),(22,13423386818),(23,1153061707239088311),(24,124826276771591381934391300),(25,777511577262194832877031866391),(26,1058472919515340958),(27,9445854488504772788392),(28,9408897950512796254391),(29,16711360624),(30,139104932937947),(31,31243054231884714816414943071674862451413695561732),(32,1116976278525124663),(34,9298212981918739529812),(35,145140366901257),(36,17047691390),(38,1121523315238314136),(39,13423018121),(40,13423149193),(41,267897727120140614330815743119015908875266169868836868),(42,7527145383217088184475),(43,112712425496743),(44,16711893082),(45,18777576772945729440268892567314513924),(46,10920981420936486223897),(47,68623626614880074489694202843883520004),(48,66528037658703),(51,14094433986281271713902),(52,8670884048183659585691),(53,14462819373070820950046),(54,9408979017502830321823),(55,5152313940969350606445128260706462),(56,9408974521052310233271),(57,1630372891680661578),(58,222656339492894),(59,210015244574799),(60,7896035226495579611288),(61,140754200354985),(62,9187460451086149943448),(63,1053962167693033508),(64,128651384258671),(68,1044962121505898662),(69,118209782268057),(70,23576857594774246886965252),(71,571987942693011487),(72,127008023060649),(73,1035920281795797032),(74,1148520721666203814),(75,119860593524939),(76,11437553315291949621286),(77,77682892826165798889537686),(78,13020446739),(79,93694038668630720082255891),(83,1612350795918270511),(84,828754701285785751),(85,10403119253),(86,13020446869),(87,119857237680279),(88,13020446871),(89,13020446875),(91,255039224581425708654999519236),(92,572011035054530615),(94,1243008891927830546),(95,693329840980671586912967008264),(96,106663500783765),(97,1747438439814627332),(99,968374536541331609),(101,12618716999275512823830),(102,16711598134),(103,11437233557518980210713),(104,10201292824),(106,1349348910087618210960893962957292914153283588),(109,1720477320760655966),(110,10256777031044749778965),(111,136904768675993),(112,1769956437951479812),(113,873798943896707223),(114,8670811988390464225443),(116,968380584794800279),(118,13134590733973237112873),(119,1783467236833591300),(120,139654957301947),(121,7139687983345720544746104342937604),(123,71939757218683060869193891),(125,118209782292633),(127,25234718810),(129,1805985234970443780),(130,252565158334463871949644275778),(131,9408767324130819629230),(133,16711630906),(134,71939757277226557825826978),(135,42208039768059193320582010917843353752),(137,1441184319506030617),(138,2064602),(140,42208039768064030241480695635586244766),(141,7158165463547197538457),(142,225328059175747842285173432324),(143,1004364844209872921),(144,9408884439712504668329),(146,4427168890484478487882929972658343405343326212),(147,14967029935),(148,213860246470686),(149,217708537167902),(150,140203772371034),(151,8634040106776013750357),(152,215509513912350),(153,27716444195),(154,1418667971509092384),(155,4685981961958157934633),(156,1878102206260617284),(157,1148547663124029642),(158,1044962121841442985),(159,194072325898302),(160,1751936541212688388),(161,1144042963648503892),(162,1441185969377509405),(163,1441185969646010397),(167,7158160952250988773529),(170,1121514516997415048),(171,16710885463),(172,917595),(173,1787965338231652356),(174,14362214495),(175,3568263526443546791099684667418792828747341842),(176,136904701305001),(177,1441184869865881631),(178,1769950939722170372),(179,14362632283),(181,115463853326510728799469599),(183,188022595969094),(184,128651384184916),(185,9408897950511454011578),(187,572019282264383510),(189,252559716987521837669936152580),(192,140204713124075),(193,2089085),(196,1153058409308037273),(200,71032915189935411398230174),(201,10805805208),(202,2064475),(208,1148544913472413879),(213,119859452272791),(216,34155142983842989261160452),(218,216060678782980),(220,9408893422719886155930),(222,94569275629730),(224,12027664488512367419461),(225,1720444883825385559),(226,314470924420539200057605742633),(227,216059739471876),(229,1747458785141817348),(230,3501389876062725722850045164994092956263792644),(231,11438125272444625674278),(232,164382223220766),(233,10846928735012546469922),(234,1035923583082487973),(235,6004321182253668927820097734909960),(236,500948815519558237452187338737176583413764),(240,10201464865),(243,235231579674516340720154148868),(246,819750800968704165),(247,1035923583082487970),(248,16711991515),(249,1135017065582338117),(251,255041944849009797557095907332),(252,139650460467263),(253,1139541563380818125),(255,70730056410593918379016254),(257,572025879401316411),(258,139103993036956),(259,2804202359321729925138),(260,1657386792662163501),(262,15436824678),(263,37479504587904174327562244),(264,66526158331924),(268,213861655527428),(269,69787045924535445228581721778738659332),(270,9408897950512796328119),(271,23576045938027306682605589),(276,136904902926505),(281,1071985918360535198),(284,1062978717763453100),(286,66526158290973),(289,124835942883488859645296644),(290,1148544913539522743),(293,16913473723),(295,136904701567145),(296,1044962121841442999),(297,130870204740245898366631972),(298,12987543765767183712350),(299,8670816494188712099989),(300,34155032438489284604035076),(302,11806461199358034903085),(303,4685864840329158909974),(304,84631596027065089589977096),(305,130303403532450),(306,927844889882189994),(309,1121523315238166681),(314,1058448727910678691),(317,7464206541235387640185410277310468),(318,2089212),(321,264946674236686412472698241028),(326,1144052859253489688),(327,93701049016916505224740902),(330,9187518997881305759896),(334,71335294313379346647679172),(341,1761392),(342,100061195788347),(343,7464206541842101205909696946601988),(346,500954132431615663190586426421952435683332),(348,140201558532279),(350,210015244501039),(352,3136297798593279148036),(353,534977052211652088029986547080335158640644),(354,140202699579566),(355,1040442027190706345),(361,4685981951511857799193),(362,8781690619464139595927),(366,127007083389097),(372,22971214066320769101824004),(373,572007186294161470),(374,572007186294095894),(378,118210252169369),(379,25692219515670119061798916),(384,963872587053187123),(385,38085258972482823352860702),(389,4169328986866886074372),(394,105011884269662),(396,1794210),(400,567654465922341199449848743887566182514692),(402,1783477685348655150),(403,1040445327000658083),(404,124825649622811528627937321),(407,1058449279075770522),(413,1612350795918204966),(415,27203635044604887640981508),(416,136353804124255),(417,1720444883556589615),(418,9187514477238241476767),(421,4685981958111075426342),(423,139100570230932),(424,628948804112545278160725794985),(432,1657386792527913007),(436,14020660539472852377660),(437,210015244214303),(438,1720444884227645487),(439,4685981960860928368719),(440,9335034390480813768762),(443,1153061708313059515),(444,6490650872100485434297943366828036),(447,181974409265182),(448,139650796044470),(449,15906717853),(451,1761442),(452,23576857662336488708489220),(457,77078356174458872433131726),(466,229252805451826),(467,1071985918360535210),(469,1058472920455176358),(470,12618608891992795234388),(472,1324112719359836199),(473,13578415989046484197455),(477,1121523315238051993),(479,131406606549150),(483,69520023853911404654559382),(484,77078356174458872433131710),(486,138548666662945),(487,1058472919918264490),(488,103371680878145780866252870),(489,14362042454),(490,103366375219353),(492,1153061708111732919),(493,314470926191660846905205416009),(494,9372022476212050280622),(495,264946674236744958718098243588),(496,1071986469458370723),(501,1071984270166909123),(503,963883583378350274),(504,13577938637723626487916),(505,1035945575865442498),(506,14027440328),(515,1144052856032034879),(516,75262384351360926085865495),(517,16711024664),(519,4685882854727131406361),(521,14094366424590548197448),(522,1148518522038804630),(523,14094366416892758843432),(524,460568706937631955938328690772),(525,1720444882751512635),(529,579425459516230042970581794841),(530,1720501513976012894),(533,1040449724912836771),(538,9298276010319128944743),(543,932356736383549611),(545,8633932013241286017178),(549,1486240109874995269),(550,70730646913569858668642342),(556,1144050657008746559),(557,89468997054568759974215716),(558,1715931938080702502),(559,981874339568910491),(561,208919692550252),(563,1153061708111863994),(564,1720477324451766382),(565,1657386792527847503),(573,195720318345284),(574,136904701452441),(576,1148557009912447166),(578,140203773485214),(589,14462751801482010001480),(590,210015244656687),(595,210015244476447),(597,14094924830806597451855),(598,1396148323836420118),(608,855785096552456355),(611,14966522007),(616,131405465510039),(619,13356577745123197026346),(628,77077544288008006911967382),(630,4686017992405652463672),(645,69822882502625414641688712),(652,1761405),(654,1603340848153141321),(657,1144052859253260399),(662,12618144953603627343897),(664,119309629423769),(666,104465886863513),(670,139652943790294),(701,5213195832705351937267677743227030),(702,11476992165),(703,102266259726501),(727,66527702081572),(749,423386197688508441),(765,1720444883825049647),(784,210015244476471),(808,16980476091),(821,1720444884026638395),(839,1441182670104338464),(846,544994935116857380),(847,572015983461122086),(848,102266125508775),(850,3547457),(854,3252489),(860,1153061708111864023),(865,126034501461787381667807268),(871,3252501),(873,3186967),(878,3449113),(880,16980082797),(882,3186971),(883,3219739),(888,120408872771736),(895,3252519),(898,140754200363191),(900,3449129),(904,3186987),(905,3219755),(911,3416379),(912,3416411),(914,3449143),(919,3219787),(922,569483248557709473859642834972),(930,25233924121),(933,13577857607018147070054),(941,128653061865505),(946,3449161),(947,3481929),(950,3187019),(955,544992186069606473),(959,3449173),(970,112162736734356),(974,3514721),(975,842274297670394025),(979,3449189),(980,1720444884228071511),(985,1121514518205628585),(986,8633977038790722404446),(990,3416427),(1000,3481969),(1004,100065759363129),(1005,27985199154),(1008,1603340847884378153),(1010,76170812710020874918305886),(1018,1441184869328953369),(1019,11806425146921314607145),(1021,1441184869865873447),(1026,3137905),(1027,94569275646117),(1033,188421),(1034,101166345371796),(1037,945879890288338208386951086135),(1038,27985240114),(1043,131405465313438),(1055,100066833662009),(1057,1148548761762881719),(1073,15704498285),(1075,195720318378052),(1079,1720477324451766366),(1085,13135225823437870047300),(1091,210015244501051),(1107,9187514494832575053977),(1123,104466155413652),(1220,100066833408057),(1223,10920981438528873594905),(1225,66527030607922),(1230,1720444884026351671),(1231,139104127639708),(1234,3383607),(1235,6161757490262521077810),(1236,188029843726358),(1240,16912924726),(1243,93695551328666912121307177),(1247,3481959),(1249,272379151208766884959312298022),(1253,11806425144722022850592),(1256,563010433741979690),(1258,1121523314097201315),(1259,1630365194897940522),(1261,1144052859253768250),(1263,195720318345252),(1267,12819243180),(1268,136901479940246),(1271,1148544913472184495),(1273,13209409044480025878607),(1277,544996034964029478),(1281,66527366152197),(1284,3383679),(1285,572023680713711703),(1286,69827109437495),(1287,4686017992406457630776),(1288,1071983719337238697),(1289,130857387212871),(1290,3416405),(1293,27716763698),(1294,9372008968161947238558),(1295,100616656699542),(1296,25703686200),(1297,13422461009),(1298,210015244476478),(1300,22817710085),(1301,3416445),(1303,3383639),(1304,3481897),(1305,136901949841558),(1307,4685981960860928294960),(1308,139100973129882),(1311,227057674674255),(1312,572023679438274616),(1313,139654890045524),(1316,210015244378174),(1317,136903694819497),(1320,3449209),(1321,508967238213738569),(1323,3514649),(1324,991237),(1325,3416421),(1327,616566079173746092972782928038),(1328,572023680512278584),(1329,544987237797265430),(1331,210015244394575),(1332,140754200232119),(1335,127005875314838),(1336,3137657),(1337,195720317820963),(1342,210015244443710),(1343,1148521271623344282),(1347,196819494158374),(1350,11806344093673095364656),(1352,1540300897656692806),(1356,1148531167496462499),(1358,208915598811195),(1362,3449175),(1364,69827109306430),(1365,23892639749),(1368,210015244501047),(1369,210015244443703),(1370,7379454317791686672468),(1373,66526158290964),(1375,1044962120431952035),(1378,1720444884228071518),(1379,1603340847549161545),(1381,207264518987831),(1385,13355938164705535516714),(1389,1486237360290619461),(1392,1769938845497073698),(1396,11806488197316097802265),(1397,1657386792527667248),(1399,195720653922372),(1400,127558852591727),(1403,210015244476475),(1404,12349374525),(1407,136901815623844),(1410,14631485603),(1412,195720251088973),(1415,1071983718196240547),(1416,66527702040612),(1425,1657386792662171689),(1427,963877533245440151),(1428,1540282755446136857),(1430,7896107292886314451095),(1435,15705358435),(1438,3449191),(1441,13208364209366475661353),(1442,9335115480016407363780),(1443,17181941995),(1445,140754200223897),(1448,1612350796187099206),(1452,25636626463),(1459,195721459228708),(1461,4058747620860099223625),(1464,13577704450542265024620),(1468,210015244632123),(1471,3023169),(1474,1477242805889343558),(1475,1153061708111864030),(1477,1657393389933281360),(1479,1657386792527724585),(1481,1148557009912447198),(1483,12617973797),(1487,1148556460089524446),(1496,1396148323836420134),(1498,1053944575775555645),(1502,1585455091161882656),(1503,1720444882482815007),(1504,1040435979809480854),(1505,11585127268431583174682),(1506,1040435979876753577),(1507,3137899),(1508,196819964190758),(1509,8389501012),(1510,9371999959316109574342),(1513,1058450378654703779),(1514,69827109437531),(1515,1720444883825385566),(1517,140202632265839),(1518,1148547113099706558),(1519,15385080012813586153514),(1520,563016481123041336),(1524,963853888778592279),(1527,855787295844130979),(1528,1148539963388158127),(1529,128650444644436),(1530,1058450378654703791),(1534,1785981),(1537,8744810636617775857818),(1538,1153058409240920217),(1539,103366375317668),(1550,139652608213087),(1551,119861129764959),(1553,119861129502804),(1554,15435849812),(1555,1139541563380416668),(1560,140203772371028),(1566,12765570287404727853075),(1568,544997684567154729),(1573,11437553315291949621270),(1580,1657386792661942313),(1582,1441214007192395801),(1584,968378385838825625),(1587,2064496),(1590,202317723713613),(1596,1603340846676647972),(1599,136355146301539),(1603,188025011888150),(1612,17613853160288775911932482322849480708),(1614,1720444884228071486),(1622,193520355352608),(1628,1121527164602867913),(1629,7969822189045649948808),(1636,1062978718233215141),(1639,1441185968840581145),(1642,1603343596932210761),(1646,572019282264440900),(1650,11806425148020893351983),(1652,1342130966160039973),(1654,1396185707164540963),(1660,38387564232380473602957353),(1661,136901949841574),(1664,1441211808303480877),(1671,963862687354896441),(1674,188022595969046),(1679,1720501515855061054),(1681,1153061708111863998),(1682,103365435662484),(1687,139100771614868),(1690,1148547113099509926),(1692,68727597793340),(1694,911217564834510596294926811183),(1696,210015244656719),(1697,175926021652509),(1699,1153058407294886057),(1701,732940295017623062850151153688),(1704,93696436745360302324047897),(1708,29621892593281207156228121),(1712,8707921675158453280930),(1716,1657386792661884969),(1717,1441196415140692016),(1718,1153061708312830135),(1720,66528037658660),(1721,1540300897656692758),(1722,572019282264178729),(1727,1148536114761744543),(1728,8120975410),(1735,8121049138),(1736,1720444884026613847),(1742,12349374616),(1743,113812272791734),(1745,11584825526706525061162),(1747,23891640325),(1749,544987785875390520),(1755,136904701575337),(1757,1441214007326613529),(1758,1053959968133062742),(1759,107212853936277),(1763,139100973129898),(1765,1148544913472151727),(1767,139651399532613),(1768,1139541013624463509),(1770,1053925883809447993),(1773,100065759666233),(1776,11437945196085938651195),(1778,1720444884228071483),(1783,1441211807900737568),(1785,210015244443679),(1787,1148549312122437783),(1788,1148519072331587750),(1793,104465886994601),(1794,544997681479884825),(1798,127006345191593),(1802,1071983719337189542),(1806,1148531167764930743),(1809,11806461204855593074729),(1815,102815747006615),(1817,16913350765),(1819,9371999958208611074086),(1820,9150639005131887558712),(1822,14362320982),(1830,16912957498),(1831,1135035757280305188),(1836,208922913775676),(1837,1035945570563047519),(1838,1144052858179518559),(1843,128658296299604),(1844,1612349146919657510),(1845,1603420021513486404),(1848,16913465464),(1851,139651869827258),(1853,13208377722364716572713),(1858,1053942376886517823),(1865,1720503715952058462),(1866,16980476108),(1876,1400681610680279065),(1878,136902687924377),(1881,128658296529007),(1882,15704498282),(1883,1004420377399976102),(1884,1053944575909773375),(1885,1135009369202589759),(1890,14094366432287129591914),(1891,1135009372893577279),(1893,138554169589859),(1896,1148556460089524414),(1898,139654017630367),(1902,16913350762),(1905,8560118007651766681736),(1913,1035927976698961979),(1920,1657386792662163497),(1927,12214837302),(1933,109958746767441),(1935,1139530016427901081),(1940,927846539149631651),(1943,1720503715952058430),(1946,1720477320760639572),(1947,92369178271801),(1955,23891558477),(1964,1139539910958850201),(1968,89620667891861),(1980,767579046122919354892242370616),(1981,15436062822),(1987,7969853728537095381128),(1994,66527366152242),(1996,1053942376483864633),(2001,1144052852139614311),(2002,3023211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2443416 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e3ed82a900bd 0x16cc76a8487104d 0x8f405e40f98b6a 0xc4ae41758962) (w 0x52c079420b92e2 0x6ac19540f3907a 0x34f406783028297 0x29cc15182c8819f)) (q (w 0x85e3438d228427 0x96e2a784ab0641 0x9a602c863712c5 0x3c21b843f00a9) (w 0x15611a822f00d2 0x994034c1ab0661 0x242c70688f48357 0x1644b182e705e2))) (q (q (w 0x28e40558d2e845f 0x154c0e6423585f6 0x9960a88d2e839b 0x9c60b4816d096d) (w 0x1fbc145c7d11e01 0x5e416c82e10c7e 0x78c0f488f50886 0xdd45ee895f0bc2)) (q (w 0x27bc306800f12c2 0xa4e02c89631086 0x5e453f83470d0d 0x1834007829305be) (w 0x27bc1ba802f1086 0xc2c62e417980b2 0x23d446e8c591c0a 0xae40078e0d0a6a)))) (q (q (q (w 0x20f42f0860d0c1e 0x1fbc3e8805912c6 0x1fa149c7f30d4a 0x23d41998c07035a) (w 0x258c0c78dbb072e 0x26a4587429f80b2 0xb6c06480e3057f 0x237404582fb129e)) (q (w 0xa4c33f8353053e 0x1f9c3f98a2f0d4a 0x1622165c179123e 0x166218bce1d07d2) (w 0x16dc32b857f180e 0x160c1f284830276 0xb2c5c38d35173e 0x19fc1bd83170572))) (q (q (w 0x247c02c82690526 0x2c140a742cb82f2 0x2374073860d062e 0x372c16d810711ea) (w 0xb8417882f3045e 0x258402c89630596 0x6b457c8e2281cf 0x19fc100835305a2)) (q (w 0x1fcc1498a310d4a 0x258414d82690fde 0x5e448f805912c6 0x39c0f188f5037e) (w 0x39c0f188f505e2 0x258a073c05912c6 0x53a083c05905e2 0x19dc2448317161e))))) (q (q (q (q (w 0xbcc11788dd0572 0x258c08388f503c6 0x46a083c0e700b2 0x2e5c100411b862e) (w 0x23d4711829b0666 0xbec08d81bf03c6 0x28c4352829f11ba 0x2c3c13487ef0fe6)) (q (w 0x19d4244846712c2 0xd4c1ba82b90cee 0x1644b1810701ce 0xb640648a628237) (w 0x9144a7850f02f3 0x1644b1810701ce 0x53410742018236 0x174656839d0d1e))) (q (q (w 0x1fcc518879d0d4a 0x9a414d87ef0fe2 0x39c287883d12c2 0x23d40df81070ca6) (w 0xbec46e818f03c6 0xde42a6405d8402 0x1fc43f9879d0d4a 0x2584134829b1c0a)) (q (w 0xbec46e818f00ba 0x20f40f188f50402 0x258c08380e70a1e 0x91475b405d80b2) (w 0x45402e811b01ce 0x39e0be81b880bb 0xeaa083c15308bd 0xc4462e411b934e)))) (q (q (q (w 0x1622100ce050373 0x2a644ae860d07ca 0x23d40de83710fc2 0x34bc692857d100e) (w 0xba2117c91f047e 0x31e46208555049a 0x8b4019423f958e 0x242c1aa84ad1a7a)) (q (w 0x153c2a8895d00ba 0xef4121422d8c5e 0x20f411685650487 0x1f443f4871f14b6) (w 0x18e43f389a50fde 0x1c44372805912c6 0x20f410780c30266 0x140428286390fce))) (q (q (w 0x258432f85b91282 0x258c4b389650666 0x374403f422d80b2 0x8b419a824d045e) (w 0x16e44b0823f1262 0x296c28285010cbe 0x259c41e86390fd2 0xccc02c89631282)) (q (w 0x16ba116cbfd12ca 0x301c4ae81ad0dc2 0xbc448588f500ba 0x2ff44b2822d05ce) (w 0x1644b189670666 0x4e40998242845b 0x247c4b081cb0273 0x16e441e85050ca2)))))) (q (q (q (q (q (w 0x250431a87e90fce 0x153c5fe896505c2 0xb9c485805d12ba 0x8be4b3805912c6) (w 0x8fe0c58271072d 0x4a43fd826f13f5 0xe546808d430186 0x27ec2878bda8487)) (q (w 0xb5c06481bf096e 0x8fc121835305b2 0x258c280883d13e6 0x8fe02e895d00b2) (w 0x62c0c6826f0119 0xe5c1ca8d0108ca 0x6fc1a982b913f6 0x8fc4a7808b05ea))) (q (q (w 0x20f402e82fb12ba 0x62e02c89630a02 0x3bc17b86cf02e9 0x5d62e6896081df) (w 0xa8c0ba850501dd 0x1f6c0c5890b0056 0x3d44b3883d0a02 0x26fc3f48a15045a)) (q (w 0x1a943f38a2f0fde 0x258c4a086350fe6 0x368a015c22f00b2 0x242c2d9891f0442) (w 0x257c08a805d0ca2 0x153c2a8812d12ba 0x1fa438f802b0c5e 0x8b402c89630c6a)))) (q (q (q (w 0xcfa015c9670b72 0x28c120815f1612 0xc7418d8213031a 0xd542568397072a) (w 0x258a051c2e70542 0x25742a780591b02 0x58a077c96700ba 0x141406181310532)) (q (w 0xa9c154813902ca 0xecc2a782fb01de 0x1f444b08361137e 0x11ec1de83c30fde) (w 0x242c4b3805d12ba 0x26943f986a50146 0x1fa452d871f0fce 0x2504116802b0c6a))) (q (q (w 0x3be41e805912c6 0x4c42a582710731 0xaa414c81650c5a 0x4cc3ed850505d2) (w 0xbc447a80fb129e 0xd841e183bd01de 0x153c23d85af0766 0x242c02e895d12c2)) (q (w 0x296c4b3883d0146 0x26fc3e887e90e3e 0x1f9c51789a50fde 0xac31a87f30d4a) (w 0x8b44a0805912c6 0x1742d7895c8147 0xb9c158890b035a 0x3be02c896305c2))))) (q (q (q (q (w 0xf5453f80af05b1 0x1fa09cc2fb06ea 0xac406281ad040a 0x57e02c89630566) (w 0x6c411081b30d85 0x9e41a9818d06e2 0x2e3c711839d02c6 0x258c41e829b1646)) (q (w 0xc1447a896100b2 0x247c1a380ef02be 0x25943e886a50146 0x140c3f487ef0fe6) (w 0x259c116802b0c6a 0xae02c89631282 0x2c8c5c7846d019d 0x1b41aa891e8147))) (q (q (w 0x23d42c780350052 0x4b402e890b0146 0x35c44ae89310c5e 0x16bc63c8b1100fe) (w 0x1fa452d82f312ce 0x1f9c4d287ef0fa2 0x258c01588dd0e8a 0xa64b0894100b2)) (q (w 0xba203fc5611575 0x66c0528505040e 0x15941e183bd0fb6 0xadc05a80fd00fe) (w 0x20f401481ad0d1e 0x1fa452d818f05e6 0x1fcc35287f114ae 0x258c01588dd0e8a)))) (q (q (q (w 0xa6370894100b2 0x15dc07980bb03cd 0xb5c06481bf01fa 0xa6447a82f905b2) (w 0x25742a7896118ba 0xd641aa890b00ba 0x247c224826d06a6 0xd1c004839d072e)) (q (w 0x259c41e80290666 0x1fbc4df818f05e6 0x1a943f8879d14ae 0xac46e87450fe6) (w 0x4544a0805912c6 0x28846d588868053 0x71c4a0402b86b6 0x2de41cd826f0262))) (q (q (w 0x1f9c3f98a090d4a 0x148428f85470c72 0xac19a835b107a 0xd6c520805912c6) (w 0xae02c89630052 0x307202ec1e9070d 0x1f9c5048887070e 0x221c60e80c70cc2)) (q (w 0x237407f87e71412 0xbc4179890b11ea 0x1644b1802b05ce 0x3c2015c0290cc2) (w 0x247c014866100b2 0xb3a014c1150056 0x1b4c09480dd04ee 0x166050809e8057))))))) (q (q (q (q (q (q (w 0x16405e8149028d 0x126a015c02b0d96 0xf1c16d405981c2 0x27e7a380c280ff) (w 0x89c1488135063d 0x1f0c2d340a186ae 0x8940d9829704a6 0x28409880e10b8e)) (q (w 0x28e02489828143 0x92a05ac10b124d 0x1f443a5401b8036 0x38dc226880d0696) (w 0x2ee02480111d26 0x23cc4978d6912a9 0x6a40348bee817b 0x31e52f83f280d3))) (q (q (w 0xe4a067c1d10455 0x37600d83c91b3e 0xa2077c5c90405 0x1cec50481f10c42) (w 0x333c45388de81e3 0x3bcc4b5829b01e2 0x23dc066801b0216 0x333c06f88de81e3)) (q (w 0x47c5c940f38536 0x37c00f85e111be 0x28ac3e88a9d004e 0x165c079873d0e82) (w 0x18cc77980f10146 0x25ac47b801b0216 0x10c13040279266 0x237c22d82ef031e)))) (q (q (q (w 0x23dc028815505fa 0x1c2436e80271266 0x1cd206fc73f0087 0x9540a6820b0a26) (w 0xd641ad8def08aa 0x63c3fa8113171e 0x1e643e782ef1b76 0x37c0aa804311be)) (q (w 0x24cc24c829b004e 0x6c08588f712d6 0xa24240402780a2 0x28c57f801f03aa) (w 0xd6c199833919f6 0x18cc6dd87f506a6 0x10e14d801b0216 0xde17e8681006d))) (q (q (w 0x1fdc1d48335007d 0x350c05c850119da 0x1a9425a840b11a2 0x34c06c8725154a) (w 0x202c408800117d2 0x7e444382a104be 0xc1c18482fd019a 0x6c085863305c2)) (q (w 0xfe02481570966 0x141405c80d70399 0x378451484b70a02 0x55c00d810b019a) (w 0x12cc001804909be 0x202c55287250efe 0x1bc444388090e3e 0x1240ab801b0216))))) (q (q (q (q (w 0xa72069c003007e 0x2dc43028f1f0b72 0x2afc578858103da 0xec23e864f0112) (w 0x37e18c89d5007a 0x3141fa899f1689 0x190465d8111010a 0x3244ea805101be)) (q (w 0x12d425b802d0796 0xf45a383190952 0x12cc069847d007e 0x20343e8880b154a) (w 0x12400d810b110e 0x118a016c1570006 0x28ac016801f0b92 0x42c0ab88871012))) (q (q (w 0x34c01d80490036 0x3bc00f402d8006 0xec024801b0216 0x19047c3853481bf) (w 0x584128811900a2 0xb406f803d168e 0xc01f80d308fa 0xb60ab84b30036)) (q (w 0x8e4664834d15fd 0x314060899f076e 0x584184801b102a 0x3e1c3208bcc807f) (w 0x7ac73b83850796 0x2a944f48a331522 0x364400e880b0192 0x584028803f0022)))) (q (q (q (w 0x6c0168029160a 0x124259847d0612 0x13bc78d40518d02 0xe3c5e140c18a9a) (w 0x209c04c8185022e 0x2242c081bf0c0a 0x2260c3801b0216 0x222069c58d0af5)) (q (w 0xf2c06683810a7a 0x1c7c405872505d6 0x3040c380d31012 0x42c443880f0f3a) (w 0xbb406481570076 0x12cc00d805103f2 0xb401486810092 0x4aa044c30908fa))) (q (q (w 0x68c0ad811d0446 0x13c41508bc30636 0x2245e68465071e 0x34c2c281bf0132) (w 0x1c7c3ce80c1030e 0x406b80d90e4a 0x203c1d483cb0192 0xbac176880b1012)) (q (w 0x3340fc88870172 0x18cc340804900a2 0xa40ab801b0216 0x11f401d8309005a) (w 0x1f2a028cb470003 0x35a42a887cd00be 0x23c4496894517e6 0x42c00884ef106a)))))) (q (q (q (q (q (w 0x63402880898036 0xec23e802d0052 0x28a028c0010312 0x13d457b808908ce) (w 0x14406087971412 0x55c00d810b0c66 0x11f401d802d0052 0x2ad2000c0010312)) (q (w 0x13646db805189de 0x4016802902ae 0x13bc01440898966 0x23c2069c02d0133) (w 0x1a04024835105a6 0x176c06682fd0e0a 0x2242c580d311b2 0xa40ab801b0216))) (q (q (w 0xa40ac8001005a 0x60168115005a 0x140c49f8519003d 0xa2016c001003e) (w 0x42c683d3027a 0x2ba424983888113 0x35442a68cad1396 0x2044392879d0d4a)) (q (w 0x63c558880b101e 0xe2457440d385ca 0x366172818f1396 0x6fc2f083e3018d) (w 0x28240e780671036 0x42c39f873b0e4a 0x19e06680490036 0x214033850101b1)))) (q (q (q (w 0x147c290803d006a 0xc0417280d3183e 0x11f41a888db019a 0x1a04024893f0112) (w 0x42c41c830700f6 0x401689550036 0x24bc674898e806b 0x1b9c389858b0066)) (q (w 0x6fc2f081310b06 0x312c4ce8c9d1492 0x1c9438f8a09039e 0x1cfc39e873b0e12) (w 0x23c3308dbb081e 0xd6c18081c50536 0x6c08580cd05c6 0x3b40e3403392aa))) (q (q (w 0xcd40ec40678f4e 0x19c39f87cf0fee 0x24fc09b85f10262 0xcc46d847d125e) (w 0xc04171808f038a 0x23cc14d8839019a 0x41ad8955006a 0x22019c01b0216)) (q (w 0xfc57f8b0503f6 0x442dc85b30afa 0xa6c05e8aeb0bc2 0x23cc23e892f12aa) (w 0x2c3c2f0813680cf 0x4bc5c283cb007e 0x23cc49789550216 0x1d9423e801b127e))))) (q (q (q (q (w 0xd401980670f9e 0xa201fc001005a 0xbf401f86f107a6 0x1682019c0010066) (w 0x1d0201fc5a307be 0x3341aa8dbb0516 0x255408588db052a 0x444a9803511e6)) (q (w 0xb4340801b08ce 0x18cc01980a30002 0x11f4529892e806b 0x254c4aa893f006a) (w 0x6c23380110002 0x18cc01980a30d02 0x16ec3da4001805a 0x145455a403396e2))) (q (q (w 0x19e024803589de 0x128c014804d0d72 0x1a0403340858002 0x1342518029010a) (w 0x41278001005a 0x3040c780d08113 0x267428a880f0f3a 0x58434080cd0092)) (q (w 0x13400d810b00f6 0x22401e80290002 0x2014019407b805a 0x1241ad85150cda) (w 0xa400d810b0d02 0x13401a4033807a 0x2844a240358002 0x151c41a88f11862)))) (q (q (q (w 0x13bc27a84e309c2 0x19e401485170a26 0x2422480510a1e 0xd4051865d0666) (w 0xf4014807b0066 0x42c319804d0112 0x26000802d0036 0xce496813711e1)) (q (w 0x124251802909de 0x2d2c23e83bb0d02 0xb400d810b0012 0xaac00040098002) (w 0x251a004c009006b 0x6c08584ef0066 0x3dc08640338052 0xfac2c183ed0946))) (q (q (w 0x4465c801b15e2 0x19c014404d8bc2 0x32e42c680350946 0x4004804d0bc2) (w 0x4401a80850d02 0x4004804d0b1a 0x2be418d4035805a 0x33415082210afa)) (q (w 0xd3a028c01b0216 0x1446138067818a 0x145443788090e3e 0x128c0fc80490052) (w 0xc245a5826b0d02 0x44026858d006a 0xb400080090bc2 0x10644a140018036)))))))) (q (q (q (q (q (q (q (w 0xa428a800989de 0x4009803b03e2 0x22016c01b0092 0xec0f88029183a) (w 0x6c000802d0092 0xd1450e8cfa8013 0x19c582899f1ac2 0xb400481f1022a)) (q (w 0x2618480010036 0x202c55284ef0759 0x12428a801b084a 0xa4756801b0026) (w 0x3092016c00103e2 0xb406680b909de 0x240f880290a2a 0x6c08580490002))) (q (q (w 0x240c0827c8013 0xb604d84848013 0x1fc075810f0151 0x45400d87b3006e) (w 0x2400081f105fa 0x1360f8807c806b 0x202c5528d7307a5 0x175404b85b680a3)) (q (w 0x36740dd86a101f2 0x28cc0ef8e7707ba 0x109402880c9143e 0x351c3408049183a) (w 0x2408a8035009a 0x6c00081f10052 0x4fc060403585fa 0x23644a3835b031e)))) (q (q (q (w 0x42c024851509de 0x1360f880290036 0x2402681810229 0xd4028c00103e2) (w 0xa427787d8806b 0x40f88009006a 0x40f8809880cf 0x23c47548f7880f7)) (q (w 0x356449f84cf1496 0x23644a382ad184a 0x144033807b1286 0x2401a80cd0542) (w 0x26000801b0216 0x26fc59b80111685 0x2400089b70e4e 0x6c08580cd0542))) (q (q (w 0x6c0858355107e 0x16ec02d4035819a 0x209447c801111f6 0xa8400483f7006a) (w 0xd600d810b019a 0x1ecc46c8c230845 0x400d8035060e 0x251a01ac4df0012)) (q (w 0x1240a1801d0812 0x251408a8681127e 0x240008d470f66 0x7601a82fd09be) (w 0x16ec5918b7f0085 0x23644788011128e 0x740048001128a 0x40f8401d806a))))) (q (q (q (q (w 0xa4277801c806b 0x7c4106401d806a 0x12200ec001003a 0xd634080338066) (w 0x29a426c80370065 0xf400e8001006a 0xca01ac0090022 0x2401e801d0022)) (q (w 0xa427788f08067 0x35a44b94037807a 0xca44e187cb126a 0x441aa80370392) (w 0x9c00d810b0542 0x33441f803301ba 0x740048001006a 0x400d8044804f))) (q (q (w 0x9c00f85030012 0xce0018028804f 0x63c3ea879d0181 0x23644a385b90c46) (w 0x4427786591446 0x8a408a86810052 0x400e804d0012 0x3e9401f4035804e)) (q (w 0x20d44a385bb055e 0x13bc27a892d128a 0x42c01a85130a2e 0x2cdc008801d0036) (w 0x2411480290002 0x308c5b5401d804e 0xf6a013c92d127e 0x2d2c340804917e6)))) (q (q (q (w 0x24b44a28e67004e 0xa427781151286 0x7401d800103e2 0x33e2013c0090022) (w 0x23c434080490a2a 0x6c085804517e6 0x301400480110076 0xa400e80271d5a)) (q (w 0x7fa008c00103e2 0x2a940648353190e 0x6fc40589e919f6 0x33400980bb1d26) (w 0x1a0402485150172 0xa40088503003e 0xec00d810b03e2 0x3ab46028009166e))) (q (q (w 0x600e8001004e 0x682004c11d09c9 0x40034011848a 0x4e0008216800f) (w 0x16c200dc0011da1 0xcc200ec5b300aa 0x38bc00fc32b020e 0x8ec03180ae804f)) (q (w 0x36fc46340358886 0xdd416c806305f6 0x5c0738070806f 0xdc11d832b02a6) (w 0xc5e084430166 0x25ba01bc00106ea 0x1fbc4df857509e6 0xda201dcb370c6e)))))) (q (q (q (q (q (w 0xec4ba896d08ba 0xccc0be88430bc2 0x6a45f7801f0662 0xa401b81ef166e) (w 0xb8416f81bf0006 0x7e000837505b2 0x7c1ba82f905b1 0x110c01a814a803f)) (q (w 0x25dc7658bde806b 0xde31b8be10fd2 0x44c089d112e9 0xde71980368077) (w 0x2bc03281510f29 0x7c01a8027034e 0xda01ec00306ea 0xbec26388430bc2))) (q (q (w 0xccc17080270442 0x1a404a803d065a 0xc1ba801f006a 0x210c1628eb6806f) (w 0x1a401b803b0bc2 0xc01a80270442 0xf41968333003e 0x49c421401f86ea)) (q (w 0x21c1ba81ab050a 0x8c41c3801f0006 0x21c1ba80030356 0x54c00b4027803e) (w 0xa0419583310166 0x20c01382df082a 0x5e1ba8003003e 0x244a00fc0010d0d)))) (q (q (q (w 0x9e0008ddb0082 0xd6162867517e9 0xa201bc0011ce1 0xf628a803b8946) (w 0x252201fc00112d9 0x44ab40418002 0x11600089388087 0x25ea024c0011301)) (q (w 0x44ba404d8002 0x156000868480a3 0x23f202dc0011099 0x418640638002) (w 0x1a60008e3880cf 0x10d2038c00108b1 0x463f407b8002 0x6000834080fb))) (q (q (w 0x1fe4be87e50091 0x1445eb8bc713ad 0x216759804d007e 0x142c77189e71789) (w 0x12e025858f03c6 0x142044ca0300b5 0x3e64028408f9baa 0x16e52c805a812b)) (q (w 0x12204bc58f0241 0x8c17440998c6a 0x9601282f68047 0x87204dc3a10209) (w 0xc09c40a1848a 0x12672780488007 0x762051c5eb0435 0xc6401440a985c6))))) (q (q (q (q (w 0xa62208028815f 0x52059c4df0889 0xf8400e401589be 0x28e28d80a2803b) (w 0xbd205cc2a10249 0x1f9a05dc08b050e 0x3a5202fc7e900be 0x30609d80bd886e)) (q (w 0xe405980571d6d 0x2841db80c10572 0x4ec0198467003e 0x7a01cc6030b66) (w 0x35b41ba801d1472 0x762dc86030072 0x15e03c80b105b5 0xcc2778bf3128d))) (q (q (w 0x1641fe80be80f3 0x40c2a68bbd0da2 0x171c2e2818f09ea 0x25540ae88e302de) (w 0x1e202cc02112e6 0x16ec026401d803a 0x2f42d840b180a2 0x2f6162867f0572)) (q (w 0x1940c980150059 0x640d485b50166 0xbe40ea81ef046a 0x35fc29a80eb05b2) (w 0x2f430484850ce6 0x23e200ac3d90066 0xb62dd88e11c0a 0x1963ad85bb03c1)))) (q (q (q (w 0x23c17985bb11c5 0x16e400a80788167 0x38cc00f83d880f3 0x1e600e8079017b) (w 0x20c043860b0465 0x21e0f283868107 0x19fc04384c705bd 0x18aa043c0bb06f6)) (q (w 0x1f44352839d0616 0x248c3f787f30536 0xb431b884511f2 0x2fe05880650b76) (w 0xc4c19b82830b51 0x7f41cd839d06b2 0x1ef452b86a50202 0x171c3f487f10fe6))) (q (q (w 0x23ec0c7863f13f6 0x2124471896b124a 0xb8406480bf12e6 0xa146fc82df1b8e) (w 0x2c404385e10512 0x380c05e8083166e 0x1e4133837b0176 0x16203cc01d0066)) (q (w 0x13bc5178a570f3a 0xbcc3a287e70fe2 0x2202cc8e30162 0x39a4492859d0266) (w 0xb6c16c81bf06ea 0x5bc68a83d70192 0xbec39089bf145e 0x1643f487ef0fce))))))) (q (q (q (q (q (q (w 0x25ac2e285c70c6a 0x25cc424895502ba 0x2c403c801d0066 0x13d464c800880b3) (w 0x248c05283d70266 0x17342e587db12d2 0x345439085110b76 0xdd42328a2f02de)) (q (w 0x32440982d90572 0x1fa43f38a2f1a2a 0x18d4004cb370066 0x18fa043c0b105f6) (w 0x14a059c0b10166 0x23840b48bbd07ae 0x172c016806512d2 0x5bc01085bb0b9a))) (q (q (w 0x1e7417082f91a2a 0x244df8a2f14ae 0x2cc3f787e70fe2 0x2c402c8dbd010e) (w 0x7459b80790066 0x8627780328013 0x2016c05d0115 0xbe42be4053807a)) (q (w 0x28e405582b3056e 0x33a02cc3471b8e 0x641c3405d84e6 0x1960a081ca8033) (w 0xa630280290b61 0x10ba035c5f300d5 0x21e2d385a30bf2 0x22e0208c251621)))) (q (q (q (w 0x8540bf827f0709 0x2ce0ed84c105b6 0x197205dc2f11201 0x6dc05940bd80aa) (w 0x5604180148167 0x238a041cde51239 0x1a3c2a5818f0c5a 0x2fe27a8023048e)) (q (w 0x2492060c327079d 0x275a063c97f06b6 0xbfc025405d80ba 0x10540f484e88097) (w 0x5bc68a83cb0192 0xd5c67240cd8066 0x3d840558c02819f 0x11ac0b6805c8157))) (q (q (w 0x1765628c9d0bca 0x3cd2068c2f500b1 0x296c20985e519aa 0x34e3f38a090fd2) (w 0x1ba06cca711e69 0x1be7068a6f02fe 0x1a9427b84fb0585 0x189206ec6370fe6)) (q (w 0x2ec206fc2590396 0xc1405540e785ce 0x3ae1a38d2f0562 0x3a12076cdbd12a9) (w 0x1c2077c35301a2 0x2352038c35301a2 0x3c62348b790096 0x1622079c19f03a5))))) (q (q (q (q (w 0x15444a240f787ce 0x251c505893e81f3 0x2f207ec007128a 0x57406d40bd868e) (w 0x36c3d4808281b7 0x20e53880071d8a 0xea06cc17101b1 0x1f9c50480db944a)) (q (w 0x1c04180c70c6a 0x3fe56d8072818f 0x2b145bc851500d2 0x1274098872f0bca) (w 0x37401d406996b2 0x1a44228eb91246 0x35045ac849d0262 0x34a06ec7e90f7a))) (q (q (w 0x23a069c5e501e2 0x105c069809501f6 0x18d406e82f305e2 0x31c00380d90106) (w 0x2352041ca71017a 0x11a41a982f305ea 0x179464e806916f2 0xd4c06840699a82)) (q (w 0x283433389551222 0x25cc492896b0386 0x3acc3f38a0916f2 0x15d4539805c811f) (w 0x8243d48e5b01da 0x1ef452d8b3714c2 0x1fbc4df87d10fd2 0x3acc3f38a0916f2)))) (q (q (q (w 0x25a428280a280bb 0xe2c312409592a6 0x199c3d4805d01da 0x294475980fd012a) (w 0x1f9c50487ef0fa2 0x23c3f48a5b1556 0x2bba02ec0070106 0x1cbc3de8a5b01fe)) (q (w 0x2d6424e8d410262 0x2563f38a090fd2 0x2f5404a80ef1e5d 0x23c02e87e71412) (w 0x25600380831d66 0x17404a80691245 0x20c7598b79011e 0x28243f487bd000e))) (q (q (w 0x35d202ec6350fce 0x114048806300e2 0x10c040804114a6 0x13400380510f52) (w 0x14c335406980ba 0x1c0408069016a 0x294012405380ba 0x10c0bb85050fb6)) (q (w 0x141401240698082 0x1a400c842b013a 0x219c2b382090332 0x168c0208a53008a) (w 0x1f4478080630f7a 0x202c404880d0f4e 0x2c4026807d00a6 0x1c02e80510102)))))) (q (q (q (q (q (w 0x67414c80688033 0x21451b8cdd1012 0x10c00081c30d3e 0xfc2ab80b1009a) (w 0x1c405a400180a2 0x40408f2f16f2 0x96003805d0032 0x6640e08ae10ead)) (q (w 0x2d445698f010412 0x1ef43e888670ace 0x202440687a7167a 0x425980251016) (w 0x1040268a5306de 0x155c00380810162 0x1740288019007e 0x159a000c055168e))) (q (q (w 0x10200cc5c70d1e 0xcdc1cb402589de 0x153c04f403f831a 0x18e43f48a5b0112) (w 0x48c0bd40418252 0xa8406787f7063a 0x26c1e8841c8087 0x250c24884971446)) (q (w 0x42473d8b8f1882 0x3ac05588f10a62 0x251400080330706 0xac469783b917e6) (w 0x246a022c651068e 0x1840d680451596 0x241c2a88d7115de 0x1f443f48a5b128a)))) (q (q (q (w 0x1f9c51787ef137e 0x401981590c6a 0x116000803309de 0xd1c1ba800300b1) (w 0xad404d40038002 0x4449f816f0a22 0x13c402f85e31286 0x1f4441a803309ea)) (q (w 0x1e743f38a2f0fde 0x1842a886350fe2 0x18d43f48a5b15de 0x244a289471236) (w 0x11400180010042 0x34bc0b381bc8013 0x2ca446c8f59018a 0x4019893f0a22))) (q (q (w 0x19442eb8347040a 0x694132832e808b 0x1361a383ab070e 0x29c12e80a90045) (w 0x84c02689430116 0x19fc007835308ca 0x1b4242803517e2 0x296c1738947106a)) (q (w 0x1fbc4df87d10fd2 0x1fcc35287e7134a 0xcc27884f50c6a 0x241028b470002) (w 0x11432885b9068e 0x2431a87e7145e 0x840004035920e 0xcd408e4035806a))))) (q (q (q (q (w 0x4cc18d8323074a 0x288c496822107fe 0x24fc08d80f7074e 0x6fc69a83cb02de) (w 0x28bc4a180e70c06 0x3e5438f8767134a 0xa843f487ef0fce 0x13c431a82e706aa)) (q (w 0xcc41a89071236 0x4004803309de 0x195c15b4035806a 0x29bc1db8263015a) (w 0xf2c066803902e6 0xcc68a80c902de 0x35415480648073 0x1ddc4f983d70fb6))) (q (q (w 0x345401c8943184a 0x20d449f851102de 0x1fbc4df87e9128e 0x1f9c0198133145e) (w 0x246c00080090c6a 0x2fa01cc0350006 0xf5417088d90402 0x267c3ed81ad0562)) (q (w 0x250c61285af0cae 0xe40508079002a 0x13d44a38b470266 0xd4001891b09e2) (w 0x1f443f387e90066 0x18d43f986a50fde 0xcc27780010012 0x401980250002)))) (q (q (q (w 0x147c2fc8a608003 0x8dc0608f288007 0x2e2a004c0af17a6 0x56098806b14ce) (w 0x30f2012c4a701c2 0xec416482cd0cc6 0x1cbc0da86ff0862 0x154c0b580150256)) (q (w 0x2d9c34e86250c5e 0x296c2e4824d0492 0x1fbc3e887e90e42 0x1f9c504836d134a) (w 0x13f401284fd0c6e 0xdb43f787d109da 0x19540a687e71412 0x172431b87e91456))) (q (q (w 0x961b185fa802b 0xdfa005c0290015 0x9cc238844b02da 0x135c0398ac5193a) (w 0xa600089771cd6 0x174c32a824d0acd 0xe60008928806b 0x2562022c00111fd)) (q (w 0x449d404d8002 0x14e000898480a3 0x25f202ac00112dd 0x44a540598002) (w 0x17e00088e680bb 0x245200fc001003d 0x44bb40618002 0x196000885080c7))))))))) (q (q (q (q (q (q (q (w 0x32a034c001051d 0x475d406b8002 0x1c60008e3280db 0x262039c0011c99) (w 0x463340798002 0x2060008e5c80fb 0x290a041c0011db9 0x47d140858002)) (q (w 0x22e00083f08113 0x3b2a024c0010091 0x44d8408f8002 0x25600081f28123) (w 0xf3204cc001080d 0x403d409b8002 0x276000828c80f7 0x65204fc0010a45))) (q (q (w 0x400940a18002 0x6e000801a8027 0x3b1a00bc001002d 0x401b40a38002) (w 0x29600089da806f 0x642000c00100fd 0x3203fc00f07d2 0xdac12d400d86e6)) (q (w 0x13f404640a78a12 0x14b4488408d89da 0x1ca054c95511c6 0x28243f789bf014e) (w 0x28ac23185d30fce 0x2aac7bd80070fd2 0x1ce31b87e914b6 0x1b401f825d0081)))) (q (q (q (w 0x1a941a1836b00ee 0x18d43f387f31412 0x1cc02a803900a6 0x106277805c807f) (w 0x1b648d851d1231 0xcc0208183007d 0x2dc19d403f807e 0x24fa039c3d703ee)) (q (w 0x13e44a6891b0836 0x29e2e4807c80ef 0x18dc3f48a2b08c6 0x2b600f86b88157) (w 0x21ea058c5c91b4d 0xce403640b59b9e 0x296c5158655176a 0x2a44bf406d90c6))) (q (q (w 0x236253808c8153 0x14c443803d0101 0xe431b87e71412 0x2cc074403d8156) (w 0x29bc07d8e15009e 0x11a059c2f903c6 0x15440eb87db0372 0x4ac18187010d5a)) (q (w 0x1fa41ac835700ea 0x1fcc35287ef1462 0x35ac236829b0c6e 0x164045829b171e) (w 0x1fbc3f987d10d4a 0xfdc04b80450c6e 0x7415d86610ada 0x37dc50984b880eb))))) (q (q (q (q (w 0x3834537837d0192 0x3104022409783c6 0x440268059012e 0x14431b87e7145e) (w 0x18a008c01d00ea 0x18415080ad1b1e 0xe401f803d0022 0xc9425a401d8156)) (q (w 0x56c1e581cb1a7a 0x35c69a83370432 0x28c25681bf0086 0x4cc047855300d2) (w 0x1a9400e804d1326 0x1c7c3e889a5145e 0x1fa43f787e70fe6 0x18415080590c6e))) (q (q (w 0x19401f856d0022 0xf401980ab0072 0x7628188f08023 0x24201cc2f10089) (w 0x18201ec01105ce 0xd4c06d403f85ce 0x1c00882e118c2 0xd6c3f38a091a3e)) (q (w 0x10e05280070c6a 0x18d43f4806f00d9 0x16241da83ee80d3 0x38345378e7709a2) (w 0x10c07d804b03c6 0xbcc04e403d807a 0x10c17082c68087 0x1b6008803d004e)))) (q (q (q (w 0x2cb40d681910091 0x13c059821500d2 0x5fc1c2827f00da 0x38345378e7709a2) (w 0x9c170804303c6 0x24a01ec011007a 0xafa021c03905e2 0xb6c73b84d10192)) (q (w 0x1dc05781e905ae 0x18d43f38a09145e 0xe44c482e11a1e 0x4401e80bb0086) (w 0x2ec79b8043005a 0x46008803d1312 0x4600880a10065 0x39201ec0b11091))) (q (q (w 0xdcc29a4043836e 0x28fc15e821e8093 0x134040806b0422 0x28bc07a82bb0076) (w 0x28245ac805d00a2 0xac108404f80a6 0x18453e8a490cce 0x2845ac804f0132)) (q (w 0x2694504805301ea 0x212015c05d00a2 0x14d41df404f8a06 0xbe1ba802f1ada) (w 0x13e2798033009d 0x3ad41f4804301c5 0x5742f085e50b12 0x3c5048aa90cce)))))) (q (q (q (q (q (w 0xdd41b987e7000e 0x1e7c0f1863506a6 0x447068a6f01f6 0x1c2028c04f05f6) (w 0x9ea005c5b90016 0x29f415e8365067a 0x1f471e814d0a36 0x282401e800b1a72)) (q (w 0x1fbc3f38a5b0fa2 0x1c00e86350fd2 0x144016801f005e 0x13cc008804f0092) (w 0x2efc02d80308017 0x18d43f3851b1412 0x2c787803b1c7a 0x2e2798033000e))) (q (q (w 0x18dc3f38a090119 0x14d4242801a805f 0x383200bc01706ea 0x3cc5e4401b862a) (w 0x12c50d809f00aa 0x72c11e80950abe 0x127409581290dfe 0x26fc5048a3f1be6)) (q (w 0x13403c87ef0fce 0x16403281f50076 0xcc029805d0576 0x158c6a540318016) (w 0x1ab40e5823d0782 0x28fc6f9812b0252 0x282424e803b009a 0xa6c3f787e71462)))) (q (q (q (w 0xc401c80450c6e 0x19407a803300a6 0xc6005805d00b2 0x134292801b0001) (w 0x4400b805301f6 0x13ec0e540018016 0x282424e84a70252 0xe431b84ed0fce)) (q (w 0xc400b80530002 0x164032801100ba 0x65c0e9401b8016 0x27c02a8bc90b5e) (w 0xc600d82bb0016 0x1243cf807f029d 0x7d4021803103c6 0x11a018c2fb0022))) (q (q (w 0xa6c04481d71882 0xc401c80450116 0x37cc09586ad0dfe 0x26fc5048029093a) (w 0x296c3de87d11462 0x1fa43f787e7147e 0x14c01d804d00f2 0xaec02c80f50066)) (q (w 0x15200dc00b0036 0x401c8a0f005a 0xbec02c8c6106a6 0x4400d801700a6) (w 0xd4c0bc40298016 0x14940008aa90072 0x5c0298029009a 0xbec00580110036))))) (q (q (q (q (w 0x1a94508802a8003 0x15433385e10fe6 0xcc0298099141e 0x18dc02c87e71412) (w 0x2040058001007e 0x18401980531562 0xfc31b87e71412 0x14a00bc00b0002)) (q (w 0x5a00dc0610c42 0x83a00bc00b0082 0x441878e23028a 0x2c02c829b00ca) (w 0x153c03d8b428053 0xd4c04c801300aa 0x1c42e585cd0052 0x1fbc4df806100b2))) (q (q (w 0xfc31b87f30d4a 0x2c00b80450002 0x2645468ab08027 0xae030803300a6) (w 0x1f8423d844f0051 0x6c00f83768053 0xa6c01f80110056 0x14a00dc00b00b2)) (q (w 0x1ca00fc0611566 0x2a1c0d7835f054a 0x7244ef8029103a 0x1344df806100ca) (w 0x22c2f0846d0036 0x1643f787d1171e 0x1a9400b80450026 0x296c3f38a090fe6)))) (q (q (q (w 0x401f86370fd2 0x2e450d40298016 0xc0c095850f0aa2 0xd4c1ae835f0cfe) (w 0x35ac01986610bc2 0x6c026801f0052 0x11b4504829b0bc2 0x1f44009808b171e)) (q (w 0x1f9c3f487210fde 0x1fcc352806500c2 0x114000803f0c6e 0x60058059002e) (w 0xd4011819b1435 0x218c27f84fd0ace 0x4e27c8bca8017 0x1db40028199010d))) (q (q (w 0x9347a380c30046 0x20c0038b670aa2 0x7d40a688631b4e 0xba002ca5b0f7a) (w 0xb7405a4017893a 0xeac16a85e10cce 0x341a9800f07da 0x78c5378e0d0f3e)) (q (w 0x1fa452d801105f2 0x13c31a87e71412 0x251c00a8906801b 0xf401d84f9129a) (w 0x7d431a87e914b6 0x360068001004e 0x38341b98b2700ad 0x4400082f914de))))))) (q (q (q (q (w 0x77413a400f83c6 0x4402780af036e 0xcf400b894c802b 0x2a427c8d3909fe) (w 0x28bc50480150026 0x9c52d803d0fce 0x18d43f4800d001e 0x3962006c001009e)) (q (w 0x1fa4515800d000a 0x13e407c40058c6a 0x7d400680050016 0x1fa45158a5b0fce) (w 0xccc00440058c6a 0x13c0538d390013 0x95c159400b8022 0x29c69c8333015e))) (q (q (w 0x4008800b00ce 0x3c02005c4f3000a 0x20c00e807d0bca 0x143f787d1000e) (w 0x160c186350016 0x1e1a98e0d0131 0x27c636850501bd 0x71a005c05900ca)) (q (w 0x2d64098839b0532 0x3172006c49d1a82 0x26400380450012 0x3504094800b001a) (w 0x19404d84ef16b2 0x1a943f787d105e6 0x16424e80110fe6 0x17c3a287e71412)))) (q (q (w 0x14029805d0002 0xc00c82c0800f 0xbcc032809b16b2 0x296c04787f30d4a) (w 0x1c03180250fd2 0x17c3a287e71412 0x14029805d0002 0xdc002805d0042)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h50 h52 h58 h59 h61 h64 h90 h105 h106 h114 h120 h122 h123 h125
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
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2443416 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z973 u52 52),(R (R Z1823 u44 44) u52 52),Z2832⟩,⟨⟨(R u71 Z310 71),Z3967,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),(R u71 Z1994 71),Z3291⟩,⟨⟨(R Z552 u44 44),Z4047,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1410,(R u48 (R u46 Z2340 46) 48),Z3505⟩,⟨⟨(R u71 Z730 71),Z4165,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1582 u96 96),(R (R Z2641 u113 113) u123 123),Z3712⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3903,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1004,Z1849,Z2875⟩,⟨⟨(R u1 Z376 1),Z3985,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1229 57),(R (R Z2062 u112 112) u120 120),Z3335⟩,⟨⟨Z596,Z4084,Z596,Z596⟩,(R Z1453 u61 61),(R u48 Z2392 48),Z3572⟩,⟨(R u1 Z809 1),(R u1 Z1644 1),(R Z2721 u61 61),Z3764⟩⟩,⟨⟨⟨Z141,Z3927,Z141,Z141⟩,(R u6 Z1060 6),Z1892,Z3095⟩,⟨⟨(R u90 Z450 90),(R Z4007 u120 120),(R u90 Z450 90),(R u90 Z450 90)⟩,Z1333,(R u105 Z2200 105),Z3386⟩,⟨⟨(R u6 Z641 6),(R Z4114 u106 106),(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1506 u26 26),(R Z2431 u112 112),Z3617⟩,⟨Z900,(R u50 Z1707 50),Z2757,Z3806⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3943,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1100 70),(R u70 Z1950 70),Z3211⟩,⟨⟨Z500,Z4027,Z500,Z500⟩,Z1375,(R u46 Z2278 46),Z3437⟩,⟨⟨(R u7 Z691 7),(R Z4136 u120 120),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1541 32),(R u50 Z2551 50),Z3652⟩,⟨Z931,Z1774,Z2806,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z977 u52 52),Z1828,Z2846⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3971 u120 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),(R u71 Z2002 71),Z3317⟩,⟨⟨Z567,Z4067,Z567,Z567⟩,(R u90 Z1417 90),(R u48 (R u46 Z2345 46) 48),Z3510⟩,⟨(R u48 Z743 48),(R u32 Z1589 32),(R (R Z2646 u113 113) u123 123),Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3909,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1022,Z1860,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z396 65),Z3991,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1235 57),(R u121 (R u105 Z2107 105) 121),Z3351⟩,⟨⟨Z609,Z4088,Z609,Z609⟩,Z1468,Z2396,Z3578⟩,⟨(R u65 Z830 65),(R u1 Z1656 1),(R Z2726 u61 61),Z3780⟩⟩,⟨⟨⟨Z164,(R Z3931 u120 120),Z164,Z164⟩,(R u6 Z1071 6),Z1905,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z474,Z4011,Z474,Z474⟩,(R Z1344 u59 59),(R u105 Z2211 105),Z3410⟩,⟨⟨(R u6 Z650 6),(R Z4120 u106 106),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1516,(R u48 Z2444 48),Z3623⟩,⟨Z907,(R (R Z1744 u106 106) u114 114),(R u50 Z2764 50),Z3825⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3949,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1113 7),(R u7 Z1965 7),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z516,Z4031,Z516,Z516⟩,Z1383,(R u105 Z2315 105),Z3445⟩,⟨⟨(R u7 Z703 7),Z4153,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1549,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3658⟩,⟨Z939,Z1784,Z2810,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,Z992,Z1834,(R Z2853 u120 120)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3975,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1168 32),Z2011,Z3321⟩,⟨⟨Z577,(R Z4073 u120 120),Z577,Z577⟩,Z1429,(R u48 Z2383 48),Z3517⟩,⟨(R (R Z789 u96 96) u112 112),(R u32 Z1604 32),Z2693,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1041,(R Z1875 u5 5),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3995,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3373⟩,⟨⟨Z618,Z4104,Z618,Z618⟩,(R (R Z1480 u89 89) u125 125),Z2419,Z3593⟩,⟨(R u50 Z852 50),(R u105 (R u65 Z1675 65) 105),(R (R Z2747 u113 113) u125 125),Z3786⟩⟩,⟨⟨⟨Z190,Z3935,Z190,Z190⟩,(R u6 Z1077 6),(R u46 (R u6 Z1920 6) 46),(R Z3103 u123 123)⟩,⟨⟨Z481,Z4015,Z481,Z481⟩,Z1353,Z2258,Z3417⟩,⟨⟨(R u70 Z664 70),Z4126,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1531 u96 96),(R u57 (R u50 Z2493 50) 57),Z3639⟩,⟨Z916,Z1752,(R u50 Z2770 50),Z3829⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3955,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1122 7),(R u7 Z1973 7),Z3245⟩,⟨⟨Z524,(R Z4037 u106 106),Z524,Z524⟩,(R u32 Z1393 32),(R u48 (R u46 Z2331 46) 48),Z3488⟩,⟨⟨(R u71 Z714 71),Z4157,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1571,Z2613,Z3665⟩,⟨Z949,Z1795,Z2814,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3899,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,Z1844,(R Z2857 u120 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3979,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1178 32),(R u48 Z2028 48),Z3327⟩,⟨⟨Z581,Z4078,Z581,Z581⟩,Z1449,(R u48 Z2387 48),Z3528⟩,⟨(R u1 Z798 1),(R (R u32 Z1611 32) u64 64),(R (R Z2699 u114 114) u120 120),Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3919,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1051 u69 69),Z1883,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z428,Z4003,Z428,Z428⟩,(R (R u90 Z1321 90) u122 122),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3380⟩,⟨⟨(R Z627 u69 69),Z4110,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1485 32),Z2425,Z3613⟩,⟨(R u90 Z876 90),Z1693,Z2753,Z3792⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3939,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1093 70),(R u70 Z1938 70),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z493,(R Z4021 u106 106),Z493,Z493⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2271 u106 106) u112 112),Z3432⟩,⟨⟨(R u70 Z676 70),Z4130,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1537 32),(R u57 Z2502 57),Z3645⟩,⟨Z925,Z1763,(R (R Z2800 u114 114) u120 120),Z3833⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3959,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),(R u7 Z1978 7),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z529,Z4043,Z529,Z529⟩,(R u90 Z1403 90),(R u46 Z2335 46),Z3496⟩,⟨⟨(R u71 Z723 71),Z4161,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1576,Z2626,Z3696⟩,⟨Z953,Z1800,Z2820,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z974 u52 52),(R (R Z1824 u44 44) u52 52),Z2843⟩,⟨⟨(R u71 Z311 71),Z3968,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),(R u71 Z1997 71),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R Z553 u44 44),Z4063,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1411,(R u48 (R u46 Z2341 46) 48),Z3506⟩,⟨⟨(R u71 Z732 71),Z4166,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1583 u96 96),(R (R Z2642 u113 113) u123 123),Z3713⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3904,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1006,Z1850,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3986,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1231 57),(R u121 (R u105 Z2102 105) 121),Z3337⟩,⟨⟨Z599,Z4085,Z599,Z599⟩,(R Z1454 u61 61),Z2393,Z3574⟩,⟨(R u1 Z811 1),(R u1 Z1647 1),(R Z2722 u61 61),Z3775⟩⟩,⟨⟨⟨Z161,Z3928,Z161,Z161⟩,(R u6 Z1063 6),Z1895,Z3096⟩,⟨⟨(R u90 Z453 90),(R Z4008 u120 120),(R u90 Z453 90),(R u90 Z453 90)⟩,Z1334,Z2201,Z3388⟩,⟨⟨(R u46 (R u6 Z642 6) 46),(R Z4117 u106 106),(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u90 Z1512 90),(R Z2433 u112 112),Z3618⟩,⟨Z902,(R u50 Z1710 50),(R u50 Z2758 50),Z3809⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3944,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),(R Z1952 u110 110),Z3231⟩,⟨⟨Z503,(R Z4028 u120 120),Z503,Z503⟩,(R u32 Z1380 32),(R u46 Z2280 46),Z3439⟩,⟨⟨(R u7 Z694 7),Z4137,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1543 32),(R u50 Z2560 50),Z3653⟩,⟨Z933,Z1775,Z2807,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,Z981,Z1830,Z2847⟩,⟨⟨Z315,(R Z3972 u120 120),Z315,Z315⟩,(R u71 Z1156 71),(R u71 Z2003 71),Z3318⟩,⟨⟨Z569,Z4068,Z569,Z569⟩,Z1421,(R u46 Z2348 46),Z3512⟩,⟨(R u48 (R u32 Z749 32) 48),(R u32 Z1592 32),Z2681,Z3721⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3910,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1025 u5 5),Z1866,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3992,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u90 Z1306 90),(R u121 (R u105 Z2109 105) 121),Z3352⟩,⟨⟨Z610,Z4089,Z610,Z610⟩,(R (R Z1476 u89 89) u125 125),Z2398,Z3579⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1661 u41 41),Z2729,Z3782⟩⟩,⟨⟨⟨Z187,(R Z3932 u120 120),Z187,Z187⟩,(R u6 Z1073 6),(R u6 Z1912 6),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z477,Z4012,Z477,Z477⟩,(R Z1345 u59 59),Z2214,Z3412⟩,⟨⟨(R u46 (R u6 Z651 6) 46),(R Z4121 u106 106),(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1517,(R u48 (R u46 Z2450 46) 48),Z3629⟩,⟨Z909,Z1746,(R u50 Z2765 50),Z3826⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3950,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1116 7),(R u7 Z1967 7),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z519,Z4033,Z519,Z519⟩,Z1384,(R u105 Z2320 105),Z3446⟩,⟨⟨(R u7 Z704 7),(R Z4154 u120 120),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1550,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3660⟩,⟨Z942,Z1786,Z2811,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3895,(R u65 Z27 65),(R u65 Z27 65)⟩,Z993,Z1835,(R Z2854 u120 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3976,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1170,(R u48 Z2019 48),Z3323⟩,⟨⟨Z578,Z4074,Z578,Z578⟩,Z1430,(R u48 Z2384 48),Z3519⟩,⟨(R (R Z791 u96 96) u112 112),(R u32 Z1608 32),(R (R Z2694 u114 114) u120 120),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3916,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1043,(R Z1876 u5 5),Z3052⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3996,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2170,Z3375⟩,⟨⟨Z619,Z4107,Z619,Z619⟩,Z1481,Z2420,Z3596⟩,⟨(R u50 Z858 50),(R u65 Z1679 65),(R (R Z2748 u113 113) u125 125),Z3787⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3936,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1079,(R u46 (R u6 Z1923 6) 46),Z3158⟩,⟨⟨Z484,Z4017,Z484,Z484⟩,Z1356,Z2259,Z3422⟩,⟨⟨(R u70 Z667 70),Z4127,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1534,(R u57 (R u50 Z2496 50) 57),Z3641⟩,⟨Z919,Z1754,(R u50 Z2771 50),Z3830⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3956,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1124 7),(R u7 Z1974 7),Z3246⟩,⟨⟨Z526,Z4038,Z526,Z526⟩,(R u32 Z1394 32),(R u48 (R u46 Z2332 46) 48),Z3489⟩,⟨⟨(R u71 Z717 71),(R Z4158 u120 120),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1572,(R (R Z2615 u52 52) u59 59),Z3668⟩,⟨Z950,Z1796,Z2815,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1001,Z1846,Z2862⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3980,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1181 32),Z2034,Z3328⟩,⟨⟨Z586,(R Z4079 u106 106),Z586,Z586⟩,(R Z1450 u61 61),(R u48 Z2388 48),Z3531⟩,⟨(R u1 Z800 1),(R (R u32 Z1612 32) u64 64),Z2700,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3920,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1053 u69 69),Z1884,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z434,Z4004,Z434,Z434⟩,Z1322,(R (R Z2195 u44 44) u59 59),Z3382⟩,⟨⟨(R Z628 u69 69),Z4111,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1490,Z2427,Z3614⟩,⟨(R u90 Z882 90),(R u50 Z1696 50),(R u50 Z2754 50),Z3801⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3940,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1095 70),(R u70 Z1941 70),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z495,Z4022,Z495,Z495⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2272 u106 106) u112 112),Z3433⟩,⟨⟨(R Z682 u110 110),Z4131,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u32 Z1538 32),(R u57 Z2503 57),Z3647⟩,⟨Z926,Z1768,(R (R Z2801 u114 114) u120 120),Z3835⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3960,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1132,(R u71 Z1988 71),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z530,(R Z4044 u120 120),Z530,Z530⟩,(R u90 Z1404 90),(R u46 Z2336 46),Z3498⟩,⟨⟨(R u71 Z726 71),(R Z4162 u120 120),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1578,Z2627,Z3707⟩,⟨Z954,Z1803,Z2821,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z975 u52 52),(R (R Z1825 u44 44) u52 52),Z2844⟩,⟨⟨(R u71 Z312 71),Z3969,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R u71 Z1999 71),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨Z555,Z4065,Z555,Z555⟩,(R u90 Z1415 90),(R u48 (R u46 Z2342 46) 48),Z3508⟩,⟨⟨Z735,Z4167,Z735,Z735⟩,(R Z1584 u96 96),(R (R Z2644 u113 113) u123 123),Z3716⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3905,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1013,Z1851,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3987,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1232 57),(R u121 (R u105 Z2104 105) 121),Z3339⟩,⟨⟨(R Z601 u5 5),(R Z4086 u120 120),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1457,Z2394,Z3575⟩,⟨(R u65 Z821 65),(R u1 Z1650 1),(R Z2724 u61 61),Z3776⟩⟩,⟨⟨⟨Z162,Z3929,Z162,Z162⟩,(R u6 Z1067 6),(R Z1900 u69 69),Z3097⟩,⟨⟨(R u90 Z459 90),Z4009,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1336,(R u105 Z2207 105),Z3390⟩,⟨⟨(R u6 Z647 6),(R Z4118 u106 106),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1513 90),(R u48 (R u46 Z2437 46) 48),Z3619⟩,⟨Z903,Z1715,(R u50 Z2759 50),Z3820⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3945,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),Z1958,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z506,Z4029,Z506,Z506⟩,(R u32 Z1381 32),(R (R Z2302 u41 41) u61 61),Z3441⟩,⟨⟨(R u7 Z697 7),Z4138,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1544 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3654⟩,⟨Z935,Z1778,Z2808,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,Z986,Z1831,Z2849⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3973,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,(R u71 Z2004 71),Z3319⟩,⟨⟨Z574,Z4071,Z574,Z574⟩,(R Z1426 u96 96),(R u46 Z2354 46),Z3514⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 Z1595 32),Z2682,Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3911,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1027 u5 5),Z1869,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),(R Z3993 u106 106),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u90 Z1307 90),(R (R u105 Z2112 105) u106 106),Z3353⟩,⟨⟨Z612,(R Z4102 u106 106),Z612,Z612⟩,(R (R Z1477 u89 89) u125 125),Z2399,Z3581⟩,⟨Z845,(R u65 Z1670 65),Z2730,Z3783⟩⟩,⟨⟨⟨Z188,Z3933,Z188,Z188⟩,(R u6 Z1074 6),(R u6 Z1915 6),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z478,Z4013,Z478,Z478⟩,(R Z1346 u59 59),(R Z2221 u123 123),Z3413⟩,⟨⟨(R u46 (R u6 Z653 6) 46),(R Z4122 u106 106),(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u90 Z1525 90),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3632⟩,⟨Z911,Z1748,(R u50 Z2766 50),Z3827⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3951,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1118 7),(R u7 Z1968 7),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z521,Z4034,Z521,Z521⟩,Z1385,(R (R Z2326 u110 110) u125 125),Z3465⟩,⟨⟨(R u7 Z706 7),Z4155,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1552,Z2594,Z3661⟩,⟨Z945,Z1789,Z2812,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3896,(R u65 Z31 65),(R u65 Z31 65)⟩,Z998,Z1839,(R Z2855 u120 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3977,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1172 32),Z2023,Z3325⟩,⟨⟨Z579,Z4075,Z579,Z579⟩,Z1433,(R u48 Z2385 48),Z3522⟩,⟨Z792,(R (R u32 Z1609 32) u64 64),(R (R Z2695 u114 114) u120 120),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3917 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1045,Z1880,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z421,Z3997,Z421,Z421⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3376⟩,⟨⟨Z622,Z4108,Z622,Z622⟩,(R u32 Z1483 32),Z2422,Z3599⟩,⟨(R Z866 u26 26),(R u105 (R u65 Z1681 65) 105),(R (R Z2751 u113 113) u125 125),Z3789⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3937,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1089 70),(R u46 (R u6 Z1925 6) 46),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z487,Z4018,Z487,Z487⟩,Z1365,Z2269,Z3424⟩,⟨⟨(R u70 Z670 70),(R Z4128 u120 120),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1535 32),(R u57 (R u50 Z2497 50) 57),Z3642⟩,⟨Z921,Z1757,Z2787,Z3831⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3957 u106 106),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),(R u7 Z1976 7),Z3247⟩,⟨⟨Z527,Z4039,Z527,Z527⟩,Z1395,(R u48 (R u46 Z2333 46) 48),Z3491⟩,⟨⟨(R u71 Z720 71),Z4159,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1573,(R (R Z2616 u52 52) u59 59),Z3670⟩,⟨Z951,Z1798,Z2817,Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,Z1002,Z1847,Z2863⟩,⟨⟨Z368,Z3981,Z368,Z368⟩,(R (R Z1213 u96 96) u120 120),Z2038,Z3331⟩,⟨⟨Z590,Z4080,Z590,Z590⟩,(R Z1451 u61 61),(R u48 Z2389 48),Z3534⟩,⟨(R u1 Z804 1),(R (R u32 Z1613 32) u64 64),Z2703,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3921,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1054 u69 69),Z1886,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R Z442 u26 26),Z4005,(R Z442 u26 26),(R Z442 u26 26)⟩,Z1325,(R u105 Z2197 105),Z3384⟩,⟨⟨(R Z631 u69 69),Z4112,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1496 32),(R Z2429 u112 112),Z3615⟩,⟨(R Z894 u114 114),(R u50 Z1701 50),Z2755,Z3803⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3941,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1097 70),(R u70 Z1944 70),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z496,Z4023,Z496,Z496⟩,(R Z1373 u123 123),(R Z2274 u112 112),Z3434⟩,⟨⟨Z686,Z4134,Z686,Z686⟩,(R u32 Z1539 32),(R u57 Z2505 57),Z3649⟩,⟨Z928,Z1769,(R (R Z2802 u114 114) u120 120),Z3837⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3961,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),(R u71 Z1991 71),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z550 u44 44),Z4045,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u90 Z1405 90),(R u46 Z2337 46),Z3500⟩,⟨⟨(R u71 Z727 71),(R Z4163 u120 120),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1579,Z2630,Z3708⟩,⟨Z957,Z1806,Z2823,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z976 u52 52),Z1827,Z2845⟩,⟨⟨(R u71 Z313 71),Z3970,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R u71 Z2000 71),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z557,(R Z4066 u106 106),Z557,Z557⟩,(R u90 Z1416 90),(R u48 (R u46 Z2343 46) 48),Z3509⟩,⟨Z739,(R Z1585 u96 96),(R Z2645 u123 123),Z3718⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3906,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1019,Z1852,(R Z2882 u52 52)⟩,⟨⟨(R Z391 u41 41),Z3988,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u57 Z1234 57),(R u121 (R u105 Z2106 105) 121),Z3341⟩,⟨⟨(R Z602 u5 5),Z4087,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1462,Z2395,Z3577⟩,⟨(R u65 Z824 65),(R u1 Z1653 1),(R Z2725 u61 61),Z3778⟩⟩,⟨⟨⟨Z163,Z3930,Z163,Z163⟩,(R u6 Z1069 6),(R Z1901 u69 69),Z3098⟩,⟨⟨(R Z469 u106 106),Z4010,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1339,(R u105 Z2209 105),Z3405⟩,⟨⟨(R u46 (R u6 Z648 6) 46),(R (R Z4119 u106 106) u120 120),(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R u90 Z1514 90),(R u48 (R u46 Z2439 46) 48),Z3620⟩,⟨Z905,(R (R Z1743 u106 106) u114 114),(R u50 Z2760 50),Z3823⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3946,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,(R u7 Z1962 7),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z510,Z4030,Z510,Z510⟩,(R u32 Z1382 32),(R u105 Z2313 105),Z3443⟩,⟨⟨(R u7 Z700 7),Z4139,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1547,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3656⟩,⟨Z937,Z1780,Z2809,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,Z987,Z1833,Z2850⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3974,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1163,Z2005,Z3320⟩,⟨⟨Z575,Z4072,Z575,Z575⟩,Z1428,Z2382,Z3515⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 Z1599 32),Z2683,Z3724⟩⟩,⟨⟨⟨Z88,Z3912,Z88,Z88⟩,Z1039,(R Z1874 u5 5),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z405 65),(R Z3994 u106 106),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u90 Z1312 90),(R u46 Z2135 46),Z3372⟩,⟨⟨Z616,Z4103,Z616,Z616⟩,(R (R Z1479 u89 89) u125 125),Z2401,Z3591⟩,⟨(R u50 Z849 50),(R u65 Z1673 65),Z2736,Z3784⟩⟩,⟨⟨⟨Z189,Z3934,Z189,Z189⟩,(R u6 Z1076 6),(R u6 Z1918 6),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z480,Z4014,Z480,Z480⟩,(R Z1347 u59 59),Z2257,Z3415⟩,⟨⟨(R u70 Z661 70),Z4123,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u90 Z1526 90),(R u57 (R u50 Z2490 50) 57),Z3637⟩,⟨Z913,Z1751,Z2768,Z3828⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3952,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1120 7),(R u7 Z1971 7),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z522,Z4036,Z522,Z522⟩,(R u32 Z1392 32),(R u48 (R u46 Z2330 46) 48),Z3467⟩,⟨⟨Z709,Z4156,Z709,Z709⟩,Z1553,Z2607,Z3663⟩,⟨Z947,Z1794,Z2813,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3897,(R u65 Z32 65),(R u65 Z32 65)⟩,Z999,Z1841,(R Z2856 u120 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3978,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1174 32),(R u48 Z2025 48),Z3326⟩,⟨⟨Z580,Z4076,Z580,Z580⟩,Z1439,(R u48 Z2386 48),Z3524⟩,⟨(R u1 Z795 1),(R (R u32 Z1610 32) u64 64),(R (R Z2696 u114 114) u120 120),Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3918 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1048,Z1881,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z425,Z3998,Z425,Z425⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3378⟩,⟨⟨Z625,(R Z4109 u120 120),Z625,Z625⟩,(R u32 Z1484 32),Z2424,Z3602⟩,⟨(R u90 Z873 90),(R u105 (R u65 Z1684 65) 105),(R (R Z2752 u113 113) u125 125),Z3791⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3938,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1091 70),(R u70 Z1935 70),Z3199⟩,⟨⟨Z490,Z4020,Z490,Z490⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2270 u106 106) u112 112),Z3427⟩,⟨⟨(R u70 Z673 70),Z4129,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1536 32),(R u57 Z2499 57),Z3644⟩,⟨Z924,Z1760,Z2788,Z3832⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3958 u106 106),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),(R u7 Z1977 7),Z3257⟩,⟨⟨Z528,Z4042,Z528,Z528⟩,(R Z1399 u26 26),(R u46 Z2334 46),Z3495⟩,⟨⟨(R u71 Z721 71),Z4160,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1575,(R (R Z2618 u52 52) u59 59),Z3690⟩,⟨Z952,Z1799,Z2819,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3902,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1003,Z1848,Z2869⟩,⟨⟨(R u1 Z370 1),Z3982,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1215 u96 96) u120 120),(R (R Z2061 u112 112) u120 120),Z3333⟩,⟨⟨Z592,Z4081,Z592,Z592⟩,(R Z1452 u61 61),(R u48 Z2390 48),Z3540⟩,⟨(R u1 Z806 1),Z1640,Z2707,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3922,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1057,Z1890,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z446 u26 26),Z4006,(R Z446 u26 26),(R Z446 u26 26)⟩,Z1330,(R u105 Z2198 105),Z3385⟩,⟨⟨Z633,(R Z4113 u106 106),Z633,Z633⟩,(R u32 Z1497 32),(R Z2430 u112 112),Z3616⟩,⟨Z898,(R u50 Z1705 50),Z2756,Z3805⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3942,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1099 70),(R u70 Z1947 70),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z498,Z4026,Z498,Z498⟩,(R (R Z1374 u89 89) u123 123),Z2276,Z3436⟩,⟨⟨(R u7 Z688 7),Z4135,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1540 32),(R u50 Z2547 50),Z3651⟩,⟨Z929,Z1772,(R (R Z2805 u114 114) u120 120),Z3839⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3962,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),(R u71 Z1993 71),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z551 u44 44),Z4046,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1409,(R u46 Z2339 46),Z3501⟩,⟨⟨(R u71 Z729 71),(R Z4164 u120 120),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1581 u96 96),Z2639,Z3710⟩,⟨Z963,(R (R Z1820 u44 44) u52 52),Z2824,Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
