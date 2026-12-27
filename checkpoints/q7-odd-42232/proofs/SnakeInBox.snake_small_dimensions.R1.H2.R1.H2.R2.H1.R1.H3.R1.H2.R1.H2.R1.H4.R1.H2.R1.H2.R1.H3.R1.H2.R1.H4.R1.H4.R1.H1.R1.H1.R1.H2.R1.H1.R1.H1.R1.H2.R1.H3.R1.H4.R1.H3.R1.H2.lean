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
private def s2443416 : Store4 := (node (node (node (node (node (lf 548883) (lf 3288719399) (lf 745501) (lf 3309885)) (node (lf 139273) (lf 16711622809) (lf 15638257865) (lf 3375481)) (node (lf 837756402579759250) (lf 1597507) (lf 16040960233) (lf 12482723847)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 3350935) (lf 138549740404776))) (node (node (lf 565253) (lf 16040583343) (lf 8523604047) (lf 3408201)) (node (lf 10403111059) (lf 1548349) (lf 130857723322570) (lf 3383707)) (node (lf 6375596055) (lf 5704884293) (lf 2039929) (lf 16912449543)) (node (lf 22542605918217) (lf 5302214727) (lf 3211535) (lf 126456320278586))) (node (node (lf 79791760605864921497911300) (lf 12617973908) (lf 663585) (lf 3424599)) (node (lf 47832447000599) (lf 1564735) (lf 15906726061) (lf 12214255621)) (node (lf 270361) (lf 98531217785703672605851654) (lf 8389500989) (lf 14362001425)) (node (lf 58827831877675) (lf 12396576851988690042896) (lf 3490073) (lf 16643981396))) (node (node (lf 253969) (lf 1515577) (lf 61029808365639) (lf 3506535)) (node (lf 10330428900450345598996) (lf 105015911309487) (lf 17114718443) (lf 16643981317)) (node (lf 3020202019) (lf 128106595147973) (lf 140754603065534) (lf 102264782405656)) (node (lf 7315234859) (lf 122610110881991) (lf 3457325) (lf 139653412798566)))) (node (node (node (lf 1335429) (lf 7449468971) (lf 1024085) (lf 3408193)) (node (lf 1187977) (lf 34638710399027) (lf 128108608430249) (lf 3473785)) (node (lf 499741) (lf 6644359235) (lf 17248919785) (lf 688135)) (node (lf 127005338443943) (lf 630853) (lf 3514795) (lf 12214501430))) (node (node (lf 1613957) (lf 11215841098488869093392) (lf 69825364418639) (lf 3195211)) (node (lf 46731190542357) (lf 68723570860077) (lf 130857655943338) (lf 3506559)) (node (lf 10671579287) (lf 112163609419908) (lf 25233924152) (lf 10200743953)) (node (lf 10920724715757726105608) (lf 7449731143) (lf 3326223) (lf 139650460008506))) (node (node (lf 368657) (lf 1499191) (lf 811075) (lf 3318163)) (node (lf 84023517438318590189256710) (lf 8523341883) (lf 16980484269) (lf 13422362629)) (node (lf 2617548835) (lf 127007486173379) (lf 140754468831420) (lf 15435874321)) (node (lf 102815948431523) (lf 1761475) (lf 3178789) (lf 126458199326806))) (node (node (lf 9961593105864873607174) (lf 66524279136297) (lf 13208364209366475784230) (lf 3342701)) (node (lf 119307280507029) (lf 140200551866527) (lf 16040911055) (lf 17046683653)) (node (lf 11611185315) (lf 7969930299079227113608) (lf 141304359002361) (lf 136349643374616)) (node (lf 4094009381) (lf 136903762043033) (lf 3195187) (lf 138555109113976)))) (node (node (node (lf 1597575) (lf 11879702699) (lf 8389304397) (lf 3391811)) (node (lf 1204243) (lf 11584834534455803985946) (lf 136904835670185) (lf 3219847)) (node (lf 846764701413228692) (lf 1614019) (lf 1153052362330144976) (lf 14630469639)) (node (lf 127005875298467) (lf 15906480331) (lf 3227913) (lf 128655075131446))) (node (node (lf 581639) (lf 3959873587) (lf 122610245099679) (lf 3211601)) (node (lf 10537312403) (lf 12685107373) (lf 7315742765) (lf 139269)) (node (lf 14966579351) (lf 47834058006599) (lf 141303956054201) (lf 12214255633)) (node (lf 128104447385737) (lf 13893198023) (lf 3277077) (lf 128656283091016))) (node (node (lf 1286289) (lf 11437260579666835947558) (lf 7181459491) (lf 3375461)) (node (lf 118209782161559) (lf 8523341871) (lf 61030076833839) (lf 14362001413)) (node (lf 3422871587) (lf 8486466154191170060422) (lf 69826438225983) (lf 16643981329)) (node (lf 129204361715875) (lf 5704818709) (lf 3162407) (lf 139652339056726))) (node (node (lf 1302663) (lf 66524279021593) (lf 131407143297191) (lf 3482023)) (node (lf 7969714099905612644488) (lf 1144019321196232862) (lf 140203773485287) (lf 1105937)) (node (lf 30239321546787) (lf 8560262142083443753096) (lf 141304291885304) (lf 102265856147496)) (node (lf 11879686315) (lf 136354006220952) (lf 3408183) (lf 11879686315)))) (node (node (node (lf 1089541) (lf 12819226795) (lf 8523604059) (lf 3260741)) (node (lf 3422740499) (lf 104466222637226) (lf 13355938164705535475786) (lf 3441021)) (node (lf 4228128799) (lf 4899512387) (lf 1153052362061512880) (lf 15704342535)) (node (lf 8486322024707362447494) (lf 1695823) (lf 3260685) (lf 109963645616186))) (node (node (lf 1630343) (lf 3959840787) (lf 140202699579551) (lf 3424597)) (node (lf 30238247673875) (lf 139100906021021) (lf 8389500973) (lf 10200743941)) (node (lf 2214846489) (lf 56630151012419) (lf 140754200232120) (lf 13422362641)) (node (lf 8560118009301034123400) (lf 8781650092566125297862) (lf 3375385) (lf 14362001492))) (node (node (lf 1417373) (lf 104465954168998) (lf 195719646969892) (lf 3539301)) (node (lf 7896026202252887867526) (lf 69823216705567) (lf 69826438291503) (lf 15435874309)) (node (lf 11476983971) (lf 1477224663142154308) (lf 1720444884026638398) (lf 17046683665)) (node (lf 1053937981860438178) (lf 188022797295686) (lf 3457321) (lf 139652607492186))) (node (node (lf 1695903) (lf 101717107875993) (lf 127558852591782) (lf 3473779)) (node (lf 10404368998033204142098) (lf 1441185969646010400) (lf 140203773485231) (lf 11274616839)) (node (lf 56628540153895) (lf 129207314784459) (lf 3219847) (lf 119858042454056)) (node (lf 15906349229) (lf 122610245001371) (lf 3522871) (lf 15906349229))))) (node (node (node (node (lf 548899) (lf 4228259887) (lf 8389353557) (lf 3309887)) (node (lf 270353) (lf 136901614182553) (lf 15638257833) (lf 3408249)) (node (lf 270365) (lf 4765294659) (lf 17248936169) (lf 12483354682)) (node (lf 100616656707747) (lf 5167996997) (lf 3416479) (lf 139649252048936))) (node (node (lf 1122437) (lf 1450033) (lf 8523603999) (lf 3457353)) (node (lf 1237139) (lf 4094124077) (lf 130857723322538) (lf 3408255)) (node (lf 6375858207) (lf 97926090784102505085681668) (lf 3080313) (lf 16912539772)) (node (lf 26940786663433) (lf 6375989323) (lf 3244303) (lf 128655343566906))) (node (node (lf 110512261243017) (lf 12349374612) (lf 193520355377184) (lf 3473751)) (node (lf 47832446984211) (lf 4228341815) (lf 139104127639757) (lf 12214902838)) (node (lf 88521290481808) (lf 127007083520195) (lf 208915598770236) (lf 14362484822)) (node (lf 58827831894059) (lf 14027432137) (lf 3195163) (lf 16912449620))) (node (node (lf 385041) (lf 3825655849) (lf 61029808136231) (lf 3359083)) (node (lf 10330428896601853558792) (lf 105015911309471) (lf 16040943823) (lf 16644087928)) (node (lf 3020234789) (lf 119311039013063) (lf 140754602934462) (lf 10201235480)) (node (lf 3288703013) (lf 122609976533143) (lf 3211569) (lf 136355146301546)))) (node (node (node (lf 1597573) (lf 4228243495) (lf 696349) (lf 3440961)) (node (lf 1319057) (lf 94902964506261946789871642) (lf 16712016073) (lf 3506553)) (node (lf 10537361557) (lf 11880144576919061954627) (lf 15906709713) (lf 1106004)) (node (lf 127005875314855) (lf 893005) (lf 3547567) (lf 117659958689846))) (node (node (lf 73735) (lf 11879702697) (lf 69825364418591) (lf 3244363)) (node (lf 10182728842672787832836) (lf 8389107757) (lf 1941613) (lf 3539327)) (node (lf 12819095707) (lf 1630279) (lf 25233924152) (lf 10201735192)) (node (lf 10920724719606218145800) (lf 7449862223) (lf 3178773) (lf 13422461000))) (node (node (lf 630801) (lf 34638307680295) (lf 811043) (lf 3440993)) (node (lf 84023517546408279781031942) (lf 4228309039) (lf 1135037413930401964) (lf 13422862408)) (node (lf 2885984291) (lf 127008023044291) (lf 17181941948) (lf 15436226662)) (node (lf 129204227498147) (lf 1761427) (lf 3195173) (lf 128657222615126))) (node (node (lf 1302673) (lf 3825541145) (lf 1612345298024710182) (lf 3285391)) (node (lf 101715094446217) (lf 140200551833775) (lf 16040911023) (lf 17046741118)) (node (lf 11611218085) (lf 8560226109437932765320) (lf 17249067261) (lf 138548666662936)) (node (lf 7315234853) (lf 136903761928345) (lf 3227955) (lf 139654620758136)))) (node (node (node (lf 1335443) (lf 11879702695) (lf 8389304349) (lf 3490115)) (node (lf 1543675923) (lf 105016045559963) (lf 1117020816129196200) (lf 3375485)) (node (lf 1302559) (lf 1630403) (lf 1153052362330144944) (lf 14630838362)) (node (lf 127005875364007) (lf 14027432133) (lf 3178765) (lf 136351656640566))) (node (node (lf 1122439) (lf 3691405347) (lf 140202699612367) (lf 3342673)) (node (lf 10537345173) (lf 12685107357) (lf 68726792478797) (lf 1187845)) (node (lf 14966841503) (lf 56630151028807) (lf 136904835801273) (lf 12215001142)) (node (lf 6789194545579406164104) (lf 14966972615) (lf 3162391) (lf 136352864600136))) (node (node (lf 1417361) (lf 11437260579666835947542) (lf 7315431461) (lf 3391845)) (node (lf 118209782145171) (lf 8523341855) (lf 69826438324303) (lf 14362386518)) (node (lf 3422904355) (lf 8486466157489704943750) (lf 210015244632158) (lf 16644186232)) (node (lf 129205167055019) (lf 186922681532436) (lf 3227943) (lf 128657491050586))) (node (node (lf 1433735) (lf 12416639145) (lf 130857454854342) (lf 3359091)) (node (lf 7969822186296669536392) (lf 1144019320927797406) (lf 131407411994831) (lf 1187975)) (node (lf 56627600613411) (lf 1663051) (lf 3162371) (lf 109962437656616)) (node (lf 11611234469) (lf 1794139) (lf 3424567) (lf 11611234469)))) (node (node (node (lf 73733) (lf 16040452267) (lf 6376054863) (lf 3260743)) (node (lf 10134659219) (lf 104466222637210) (lf 13355938164705535475754) (lf 3473789)) (node (lf 6375612447) (lf 5704818755) (lf 1153051262549885104) (lf 15704580202)) (node (lf 8486322024707295297670) (lf 5436465223) (lf 3293453) (lf 12482936890))) (node (node (lf 1122313) (lf 11289668611578869858322) (lf 1144036915261587614) (lf 3473749)) (node (lf 47830433718291) (lf 16980091053) (lf 13429788191944845393964) (lf 10201636888)) (node (lf 2214846489) (lf 56630687883331) (lf 136904768684216) (lf 13422960712)) (node (lf 8560118009301034107016) (lf 1712209) (lf 3408153) (lf 14630469716))) (node (node (lf 1679517) (lf 104465954168982) (lf 1603340847549022244) (lf 3359079)) (node (lf 1253401) (lf 69823216672815) (lf 13503516619794991923246) (lf 15436128358)) (node (lf 93469629776035) (lf 1477220814650114056) (lf 141304358756543) (lf 17046839422)) (node (lf 1053944579064430763) (lf 188022797295638) (lf 3195179) (lf 128658296356966))) (node (node (lf 1695919) (lf 136901614297257) (lf 1071984270166769830) (lf 3506547)) (node (lf 120409073885339) (lf 1441185969645944864) (lf 140203773452495) (lf 11275395112)) (node (lf 56628540137507) (lf 129207314800843) (lf 3227907) (lf 126455112319016)) (node (lf 8707709976289488486564) (lf 122060489179290) (lf 3391803) (lf 8707709976289488486564))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449485359) (lf 8389353549) (lf 3350935)) (node (lf 401425) (lf 1116994424628641944) (lf 136904835915977) (lf 3424633)) (node (lf 4093878293) (lf 5033730115) (lf 17248936145) (lf 13422362631)) (node (lf 127004935774371) (lf 7315497035) (lf 3449251) (lf 102266795671606))) (node (node (lf 1220741) (lf 3288719401) (lf 69825364451407) (lf 3490121)) (node (lf 1220629) (lf 4094124061) (lf 1071986469458493610) (lf 3441023)) (node (lf 12819112095) (lf 109964384813188) (lf 25233924152) (lf 17046683655)) (node (lf 26940786647049) (lf 7449731147) (lf 3260687) (lf 136351925076026))) (node (node (lf 6198790635083801870468) (lf 12617810068) (lf 843875) (lf 3490135)) (node (lf 47832447049751) (lf 4228341807) (lf 139104127639725) (lf 12482723845)) (node (lf 88521156264080) (lf 127007486189767) (lf 141304224653501) (lf 14630469649)) (node (lf 10994520702001000833058) (lf 941365585509941392) (lf 3244315) (lf 17046683732))) (node (node (lf 647185) (lf 3825655833) (lf 1612349146651181126) (lf 3391851)) (node (lf 10330428900450345598984) (lf 140200551866551) (lf 16040943791) (lf 16912449541)) (node (lf 10773096719422698307588) (lf 128107132035269) (lf 1153061708313116862) (lf 119856968712216)) (node (lf 4094042157) (lf 136903762043081) (lf 3244337) (lf 138554169589866)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 1024077) (lf 3522881)) (node (lf 1450129) (lf 11584834534455804051498) (lf 16712016041) (lf 3539321)) (node (lf 12684861595) (lf 13356277955) (lf 17248886993) (lf 14362001415)) (node (lf 100617059360931) (lf 14027432139) (lf 3383707) (lf 119858981978166))) (node (node (lf 188423) (lf 11879686313) (lf 122610245099727) (lf 3342667)) (node (lf 10182981046450943836164) (lf 8389107741) (lf 8389501035) (lf 1089543)) (node (lf 14966579355) (lf 47833655337027) (lf 25233924152) (lf 11274616849)) (node (lf 10920724719606218129416) (lf 14027448523) (lf 3195157) (lf 117661166649416))) (node (node (lf 630829) (lf 34638307680279) (lf 7181492323) (lf 3490145)) (node (lf 100615582834835) (lf 4228309023) (lf 1957999) (lf 688133)) (node (lf 3422855203) (lf 127008023109831) (lf 16980476092) (lf 15704342545)) (node (lf 129205167038635) (lf 1794243) (lf 3227941) (lf 136353804124246))) (node (node (lf 1433745) (lf 8120639529) (lf 131407277777063) (lf 3309935)) (node (lf 119309428007061) (lf 140200551833759) (lf 17114718415) (lf 139271)) (node (lf 774711505958748292) (lf 8560262138234951729288) (lf 17249067257) (lf 139648178307096)) (node (lf 7315365933) (lf 136354006221000) (lf 3277107) (lf 139654889193596)))) (node (node (node (lf 1597603) (lf 12819243183) (lf 1826911) (lf 3195205)) (node (lf 3422724115) (lf 103916399583387) (lf 1925227) (lf 3391869)) (node (lf 2214846491) (lf 1663171) (lf 1071986469257216176) (lf 15435874311)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 3195149) (lf 138550679928886))) (node (node (lf 1237127) (lf 3691405331) (lf 140202699612319) (lf 3375445)) (node (lf 702645114753925252) (lf 16980091067) (lf 68726792478765) (lf 1089553)) (node (lf 8191210140627843104918) (lf 56630687899719) (lf 140754200363224) (lf 12482723857)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 3211543) (lf 138551887888456))) (node (node (lf 1679505) (lf 11437260579666835849238) (lf 195720318304324) (lf 3424613)) (node (lf 118209782210711) (lf 69823216705591) (lf 69826438324271) (lf 14630469637)) (node (lf 11208532131) (lf 1646665) (lf 210015244632126) (lf 16912449553)) (node (lf 129205167022243) (lf 1761367) (lf 3309863) (lf 136354072559706))) (node (node (lf 1695879) (lf 12416639129) (lf 130857454854310) (lf 3391859)) (node (lf 7969822190145161576584) (lf 11806195463340117327904) (lf 131407411994799) (lf 10200743943)) (node (lf 30239724216359) (lf 12175256455500821782594) (lf 3187075) (lf 11274977320)) (node (lf 12684992683) (lf 14967070923) (lf 3473719) (lf 12684992683)))) (node (node (node (lf 172037) (lf 12819226791) (lf 8523604055) (lf 3342663)) (node (lf 10403094675) (lf 103366643761306) (lf 13355929156955920744490) (lf 3539325)) (node (lf 2080595991) (lf 5167980613) (lf 811059) (lf 16643981319)) (node (lf 1384489) (lf 6376005711) (lf 3326221) (lf 117660227125306))) (node (node (lf 40134926082057) (lf 12685090981) (lf 778321) (lf 3359063)) (node (lf 30238650343447) (lf 16980091037) (lf 16980484331) (lf 11274616837)) (node (lf 270367) (lf 56630687948871) (lf 1153058409375531192) (lf 688145)) (node (lf 1400875) (lf 5436465225) (lf 3424537) (lf 15435874388))) (node (node (lf 1679533) (lf 101167352037526) (lf 195720318058532) (lf 3424615)) (node (lf 13745439023113) (lf 69823216672799) (lf 13503584176538449985582) (lf 15704342533)) (node (lf 1351717) (lf 1477224663142154248) (lf 140203773386943) (lf 92369177608216)) (node (lf 3288703019) (lf 188022327394326) (lf 3260715) (lf 136354877866086))) (node (node (lf 927837191354318982) (lf 12416524441) (lf 130857387475110) (lf 3539315)) (node (lf 120409073901723) (lf 1441185969377509408) (lf 140203773452463) (lf 12214255623)) (node (lf 56628540203047) (lf 129207314768067) (lf 3260675) (lf 128654135607336)) (node (lf 1433647) (lf 745557) (lf 3178813) (lf 1433647))))) (node (node (node (node (lf 1204357) (lf 3154468903) (lf 696397) (lf 3375425)) (node (lf 663569) (lf 1531963) (lf 136904835915945) (lf 3449251)) (node (lf 237589) (lf 5033746499) (lf 17248936113) (lf 13422878792)) (node (lf 100617059377319) (lf 663629) (lf 3482023) (lf 109963377180726))) (node (node (lf 1351813) (lf 3288703017) (lf 69825364451359) (lf 3162443)) (node (lf 46730922074131) (lf 8389107771) (lf 129758144315562) (lf 3473791)) (node (lf 14966595743) (lf 112163408068740) (lf 25233924152) (lf 17046757502)) (node (lf 10920724719606218145828) (lf 6375989319) (lf 3293455) (lf 138550948364346))) (node (node (lf 237585) (lf 103366442385556) (lf 876643) (lf 3539287)) (node (lf 84022336846697872777953286) (lf 4228341791) (lf 16980484301) (lf 12483338298)) (node (lf 1335331) (lf 127008023060679) (lf 17181941996) (lf 14630920282)) (node (lf 10994736874783114616866) (lf 1794263) (lf 3277083) (lf 119861129461846))) (node (node (lf 647215) (lf 8120639543) (lf 1612349146651181094) (lf 3178861)) (node (lf 10330428900450345582600) (lf 140200551866543) (lf 17114718439) (lf 16912523388)) (node (lf 11342749859) (lf 8560262142083443769540) (lf 140203706269886) (lf 128653061865496)) (node (lf 7315267629) (lf 119311441666201) (lf 3309873) (lf 139653681234026)))) (node (node (node (lf 1335431) (lf 7449600047) (lf 1024029) (lf 3547567)) (node (lf 1712273) (lf 11584834534455804051482) (lf 15638012073) (lf 3187075)) (node (lf 12684861589) (lf 13624713411) (lf 17248886961) (lf 14362402902)) (node (lf 127005338427555) (lf 13758980293) (lf 3178761) (lf 126456051843126))) (node (node (lf 319495) (lf 797232803100295312) (lf 140202699612375) (lf 3178833)) (node (lf 10268876947) (lf 11658900734477227884572) (lf 7315742797) (lf 1106053)) (node (lf 12819095703) (lf 56629748359235) (lf 141303956185305) (lf 11275477032)) (node (lf 97318121824421) (lf 14966989007) (lf 3227925) (lf 126457259802696))) (node (node (lf 9887797121271134814212) (lf 30239992635415) (lf 6913024067) (lf 3514795)) (node (lf 100615985504407) (lf 8523341879) (lf 69826438324327) (lf 1089620)) (node (lf 2886000675) (lf 7896134315035445444742) (lf 2089087) (lf 15704662122)) (node (lf 102816082649251) (lf 1794195) (lf 3309861) (lf 138552827412566))) (node (node (lf 1695889) (lf 8120639513) (lf 128108608413863) (lf 3342703)) (node (lf 6789122479188201341064) (lf 860289795624386718) (lf 17114718383) (lf 1187847)) (node (lf 1368103) (lf 8560262142083443769480) (lf 17249050873) (lf 100066832859176)) (node (lf 90673421238059478307651620) (lf 119311374549144) (lf 3359031) (lf 90673421238059478307651620)))) (node (node (node (lf 873787397950718084) (lf 11745452199) (lf 6376087639) (lf 3227973)) (node (lf 1812127763) (lf 105015911211163) (lf 61030211084363) (lf 3416479)) (node (lf 2214846487) (lf 1613893) (lf 1153052362329948336) (lf 15436144742)) (node (lf 8486285992611741450374) (lf 1062963875027697860) (lf 3244301) (lf 139650191573046))) (node (node (lf 1368199) (lf 3959840803) (lf 140202699579599) (lf 3391829)) (node (lf 1237015) (lf 139100906021037) (lf 8389501005) (lf 1187973)) (node (lf 1318945) (lf 47834057990211) (lf 140754200363192) (lf 12483436602)) (node (lf 8560118005452542083208) (lf 16040845519) (lf 3277079) (lf 139651399532616))) (node (node (lf 1417349) (lf 101717107859607) (lf 195720318304292) (lf 3457381)) (node (lf 7895918115861830975622) (lf 69823216705583) (lf 69826438291535) (lf 14630821978)) (node (lf 11476967587) (lf 44535120437257) (lf 210015244501054) (lf 16912621692)) (node (lf 837765199746654370) (lf 52232641372183) (lf 3408169) (lf 138553095848026))) (node (node (lf 1433759) (lf 16711622839) (lf 1071984270166769830) (lf 3424627)) (node (lf 1269787) (lf 1441185969646010416) (lf 140203773485263) (lf 10201653272)) (node (lf 56628003282983) (lf 12175328519692063703115) (lf 3195139) (lf 117659019165736)) (node (lf 12684992677) (lf 14967070875) (lf 3506487) (lf 12684992677)))) (node (node (node (lf 303109) (lf 16040452263) (lf 6376054815) (lf 3375433)) (node (lf 1220755) (lf 104466155389082) (lf 13355938164155175485482) (lf 3359103)) (node (lf 4228112407) (lf 5704851525) (lf 24831082546) (lf 16644104312)) (node (lf 26940786663461) (lf 7449747535) (lf 3162383) (lf 119859250413626))) (node (node (lf 79791760533807327459983364) (lf 12617973924) (lf 778273) (lf 3408215)) (node (lf 47830836387863) (lf 1135011022429847708) (lf 15906726093) (lf 11275378728)) (node (lf 270365) (lf 98530627489893313900199942) (lf 2072701) (lf 1187924)) (node (lf 32438747504683) (lf 5436448841) (lf 3473689) (lf 15704342612))) (node (node (lf 918828892453732484) (lf 104465886920854) (lf 1892455) (lf 3457383)) (node (lf 31337759301653) (lf 96114251522628260181950494) (lf 16040943847) (lf 15704563818)) (node (lf 2751766563) (lf 1477224663142137864) (lf 140754603065566) (lf 100065759117336)) (node (lf 3020251173) (lf 14967054551) (lf 3309867) (lf 138553901154406))) (node (node (lf 1187857) (lf 16711622825) (lf 16712016103) (lf 3252619)) (node (lf 120409073868947) (lf 1441184869865881632) (lf 9372022478413690945710) (lf 12214919222)) (node (lf 88858040197222780681601030) (lf 1053955576194228418) (lf 3326211) (lf 136350717116456)) (node (lf 3288719403) (lf 1024091) (lf 3277117) (lf 3288719403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14aa3f7c26d0edd 0x61423c452b84ce 0x1fce18784a08fe3 0x149433986a10d01) (w 0x161434c47f58a3e 0x1fe62d080688fef 0x1a42bb86910b41 0x5ec0be87fb800a)) (q (w 0x1314261805e8ffb 0x1316347862e8987 0x1ffe2c686810a45 0x13142cf48018c7a) (w 0x200e35085ee898b 0x1a3c2c948058d02 0x201e002804f0ae6 0x1652404c5730009))) (q (q (w 0x16842cac04f0af2 0x7e41c8805e9017 0x94a406c4a30952 0x161c32b480f8182) (w 0x197a409c4551023 0x205e2fa88158ce2 0x206606280c30ff9 0x206e32986970d05)) (q (w 0x13b440ec56b0abd 0xba4173807c903f 0x208e0e7829e9043 0x157a412c447093d) (w 0x88403e48278ada 0x1a4c35086629053 0x111c25684988cc7 0x61424384789057)))) (q (q (q (w 0x20be0ea84a8905b 0x12414c3b51051 0x20c62bc85770892 0x1162419c44508ad) (w 0x1a8432d4835863e 0x171c33585dc906f 0x20e613b825c8bbb 0x1a9241dc4e70a31)) (q (w 0x20fe320883d8d0e 0xcf41ec83ab08c9 0x161c344852c9083 0x162431248438c46) (w 0x14b2422c35b0c4b 0x21262c688478d02 0x1a222e9c67f0ba5 0x2136311884b8ce2))) (q (q (w 0x194c427c44508b1 0x7c29486830b06 0x206c29448518042 0x215641b868090a7) (w 0x1a8434f485788ca 0x155442dc68110b3 0x1a5c31b485d8a5a 0x195c338863a90bf)) (q (w 0x19cc28f486187a6 0x972432c58d10c7 0x216c293486784e6 0x10e4277807c90d3) (w 0x212e42585d890d7 0xf4a436c4190aad 0x1a52437c021003a 0x21ce34188718d2e))))) (q (q (q (q (w 0x1af243ac4e70ac1 0x161c2ec48778352 0x21ee13b825a90f3 0x1af419a818b0db1) (w 0xad414d487d86b6 0xf641d4855290ff 0x149c42d85568753 0x170c20c80f89103)) (q (w 0x15e603485a10af2 0x1b322d0c6910b85 0x170e010801d07a6 0x220e2ab83ab0aa9) (w 0x182c2c286850a49 0x1a14343860a910b 0x22262c28684910f 0x222e2f786a10c0d))) (q (q (w 0x1552446c48b0a69 0x193c2e0488f907a 0x149c073868b1123 0x1326264805e9127) (w 0x154a44ac6970ca5 0x1a2c293489790d2 0x226e2e088998b12 0x7c00d849110ed)) (q (w 0xe7e1cf855290ef 0x14e244ec4210886 0xcac232489f84ee 0x228e23f85349143) (w 0x1f2325c5850c95 0x21ac2b148a5843a 0x62c433486b8ac2 0x7400d8892914f)))) (q (q (q (w 0x22a63ff869e9127 0x9bc44948ab8aaa 0x22b61a384729127 0x155a449c1411125) (w 0xb9414d48af883a 0x6a443e86c89163 0x9dc0b7853710ee 0x8400f801b1072)) (q (w 0x21f60c5847490ef 0x1b32459c33507b1 0x111423548b58812 0x1b643648335116f) (w 0x22e60b7818b0922 0x198245dc44508c9 0x1b2445c8335108a 0x62c29b86d90922))) (q (q (w 0x6c13586bd1072 0x1322330c2610042 0x7c42744c9898e 0x218441a46bd8042) (w 0x163432884588d93 0x1942422c5550d3e 0x135c2a9484f90b2 0x163432d88b69173)) (q (w 0x50407348bd908e 0xff41e386d4917f 0x230e13b853a9183 0x230636888c10d99) (w 0x1b62220c44106bd 0xa9c36248c58d7a 0x1ba42b482e50dca 0x21ec16082f9115e)))))) (q (q (q (q (q (w 0x182c2dc858d0d3e 0x7407385bd0b0a 0x1b1636081410036 0x161c2ec862310ed) (w 0x7400d80e70b7e 0x1b0405b86c50282 0x170a2dfc8c10182 0x22bc34f858d0c6a)) (q (w 0x22d437285690dd2 0x16fc330887b0582 0x230406086c1016e 0x1a42c085a88b7f) (w 0x16a6263805e8b03 0x1b821cec39d073d 0x11921cfc5bf1126 0x176622685bf866a))) (q (q (w 0x16a615e82bb0b51 0x195c2aa85870d4d 0x1b0641b86508cc3 0x1902362c6a10c79) (w 0x20fc1ec48778d0e 0x22d620e88af1127 0xb3c2ab48c1866a 0x209a464c41d118f)) (q (w 0x216434948cb89c2 0x14e61408538919b 0xbf2467c2cf0aa9 0x133445548d1840a) (w 0x188e338862291a7 0x148a46ac8a90aad 0x23662c188d78d06 0x97246dc3d30c6e)))) (q (q (q (w 0x206c29148dd8306 0x2386266855291bf 0x11ca471c48108e9 0x132c28d48e5868a) (w 0x239e0298055011e 0x11d2474c4eb0a31 0x6e2475c4eb031e 0x95c12148ed8316)) (q (w 0xe3c193425782aa 0x1a3c31348ef861e 0x169c324866c8c4f 0x1a52336c06909b6) (w 0x15d440448f191b2 0xcac18b836a9013 0x1152479c3d907a6 0xc7c22a486190c2))) (q (q (w 0x1d4a47bc73b11eb 0x164c02748f98a46 0x2342b5883a91f7 0x504070483b811e) (w 0x66c00a835291fb 0x14a43a9827b07ca 0x11a432d858d0d02 0x13340b7832b04c2)) (q (w 0x14640da836b0376 0x1bc03686f3091e 0x117c047808d0112 0x23fe13f81ba8337) (w 0x152a480c14101c9 0x24161778903856a 0x1ffe23387ff0cb5 0x1cec483c31f0e7d))))) (q (q (q (q (w 0x115418b819b1213 0x194c0ae874f088e 0x1ccc11887368337 0x111c28f8273056a) (w 0x5bc3ff490b8cea 0x1d4c2a4890b0366 0x146c3ab84cd091a 0x66c25584ad0a2e)) (q (w 0x111c047808d0112 0x1cfa0cdc15d0e9e 0x242e25687ff91ea 0x133c3ad856b0eae) (w 0x1a042c6865b08ce 0x123c3a9873b0a46 0x6cc0dd816f0a5e 0x194c223808d0112))) (q (q (w 0x194c223890a8367 0x243626788ce9217 0xcac0b784cd08d1 0x123c1b581b50a2a) (w 0x242c22a873b062e 0x15ac3ab84cb095a 0x9cc399890d0eb6 0x234044805500a6)) (q (w 0x196c3298447011e 0x148c340858d0d3e 0x1d3c0d985310ea6 0x126c1c283748367) (w 0x6cc0cd4469893e 0x78c17f419b82ba 0x132c28a41b383d2 0x15402984e71076)))) (q (q (q (w 0xf72485c08f011a 0xcac1ee490f8182 0x7a40f182f69223 0x202e40580689227) (w 0x15da48ac7ff0e75 0xb0412f45778d22 0x24661678254922f 0x146426585450531)) (q (w 0x8c426687370a2a 0xbcc16782510aaa 0x1a042c685ef0d3e 0x1ac02a80530a4e) (w 0x1ccc047808d00da 0x120c485875b04c2 0x6140c581d90376 0x14c24181b502de))) (q (q (w 0x574046808900da 0x24222a2c19b0e96 0x121c47f490987ca 0x66c3a585450ea6) (w 0x66e0ae808d0112 0xad417885690a8d 0x8fa2a2c06d00d6 0x8c428f48ff8542)) (q (w 0x247615a87371237 0x201a48fc56f0a8d 0x1acc03f80a70152 0x8d428f49218dde) (w 0x2d412182770e66 0x15d42b980050122 0xc6c205804f0b26 0x1cec1f5873f0642))))))) (q (q (q (q (q (q (w 0x1fc02886b7120e 0x1d3c22386ef0d66 0x57c0b1867502ba 0x150a483c19b0e5e) (w 0x12ac28d4923895a 0x90a492c08f011a 0x24a61e98927814a 0x12ac256891f0ead)) (q (w 0x24ae3a7844708aa 0x16e62f786a10b71 0x17be23f856f0a6d 0x241e32989071255) (w 0xbfc495c1a501cd 0x16142c4860b0b82 0x50429686850d16 0xc8422a492d84e2))) (q (q (w 0x24b2497c447095e 0x57411f82a1124e 0x24b6150892c9263 0x1cbc48389310ea5) (w 0xc7c49449318336 0x1cac1f3873b0e7e 0x24c631b815d1262 0x11aa48ac3e71229)) (q (w 0x984296493382f2 0x3942d980ca926b 0x164c16381a50aea 0x92402782f905fe) (w 0x29c05487370282 0xa8449682b5050a 0x162430585c1048a 0x24d4342868b0b0a)))) (q (q (q (w 0x98437786b300fe 0x24c439f892f0e56 0x1cbc0ae81630e86 0x194c48387530336) (w 0x12ac2a645898e9e 0x162404f80b48b83 0x1d5a2c4c0510d6e 0x1cfc2c4892d8812)) (q (w 0x218e11888628b13 0x16342a682b50e6e 0x12b449a87570d02 0x9d448a87330956) (w 0x111c3a189310b12 0x241c3a986530e9e 0x91448e87328b13 0x147a48ac0ed04ea))) (q (q (w 0xad400287370472 0x2454494823f0636 0x13c2c985750ae6 0x1fc204840b0eae) (w 0xfc422386ef0d66 0x24bc39f83d502ba 0x194c31b874f0e7e 0x1cbc0af81630cea)) (q (w 0x66e48385890336 0x15ce06082c304a5 0xcb618c832d06b5 0x14b22bac31d08a9) (w 0x133c233458984e2 0x18de46c819a8b27 0x6ea3fbc7f70ca9 0x23660468089091a))))) (q (q (q (q (w 0x29412282b511cd 0x50401e80e711cf 0x57404683e50e76 0x14cc29882610b76) (w 0xa04395827f0e5e 0x66c2c186370ea6 0x11543fb8922920f 0x30447388fc922b)) (q (w 0x57404689070e86 0x14cc29882610b76 0xa0439582770e66 0x18dc3a9819b0b06) (w 0xd6c195847891cf 0x1d2c1f289090e76 0x5bc0d081790e86 0x8c412982510182))) (q (q (w 0x1cac47387370586 0x9dc140872f0e66 0x17c4130853304fe 0x1d4c0cd85830c42) (w 0x57412146218c6e 0xf413580e691cf 0xfa439d872b0282 0x69417a490787ca)) (q (w 0xb040a0826b01ce 0x8fc39982a104b6 0x9ac47e80b70182 0x294483874302ba) (w 0xafa17ac72f11ce 0x8fc255825b0a8a 0x195c48d84550e66 0x18ec2c685870ce6)))) (q (q (q (w 0x1cec18f83d30c6a 0x1cac1f580e90e7e 0x1cdc47380a505ea 0x57446c805300a2) (w 0x102439f4051888e 0x8fc15a80e98eae 0x18dc3a9862100a2 0x66c2c185bb0c12)) (q (w 0x154a028c74f02ba 0x133c232419b883a 0x18322a2c33505eb 0x9bc29445838b16) (w 0x16ee2b585468b17 0xb24306c14105f1 0x18de2b585488c43 0x115a339c2c910d9))) (q (q (w 0x64423c46618cc2 0x239e0c8847c91b3 0x151623f85450e95 0x115a470c8e10a31) (w 0x1d3c22388fd91be 0x4ee09d8442920f 0x20d248dc27f0a6d 0xc7c364491d91be)) (q (w 0x15bc3ab46c9888e 0x157a494c4ad124a 0xf642328415099a 0x1d3c223863d0cb6) (w 0x145a31ec3350ada 0x24a4297847f09fe 0x234037806d0956 0x1cfa297c74f011e)))))) (q (q (q (q (q (w 0x1cec3a780510d92 0x18d432088f28d93 0x1a7c352858d0b0a 0x238231ac08f0112) (w 0x23420487570ade 0x1d6c20e8635011e 0x23b231ac6c90e7e 0x1906046808904f6)) (q (w 0x14643a584cd08c9 0xc5c1b5832b1216 0x161c32d863b07a6 0x115c32886570b1a) (w 0x23c0468089124a 0x1cfc028874f088e 0x3a22c3c6350d92 0x18d42c3863b8ad2))) (q (q (w 0x1d2a2c3c6c90916 0x122c23f873b0c7a 0x1cfa31ac6510b1a 0x18d4245873b106a) (w 0x18d6028874f088e 0x1cec22b86c10a89 0x18d43ad848b0a5e 0x14be028874f088e)) (q (w 0x154c26584cd0a29 0x23402a80530ade 0x13340cd4053811e 0x163434f80530a32) (w 0x107449484570ca2 0x144223808f011a 0x14e3ad874f0a5e 0x1cec1b58311064d)))) (q (q (q (w 0x1334232832b066a 0x15b448585190e96 0x23404480550d6e 0x163432d8053011e) (w 0x14bc49484570ca2 0x14e3a7844700a2 0x23427084bd0a2d 0x227c177452f811e)) (q (w 0x1516036806b056a 0xf6c31ac8990c89 0x195e06083da8c7b 0x902364c2770e65) (w 0x1b143404899814a 0x192e3258684913f 0x19d2342c2a11131 0x17da44cc63f0d2e))) (q (q (w 0x231a470c6450c9e 0x19722c6c58d0d3e 0x23b6352869f8d0e 0x1a942f9c6870be5) (w 0x242e0bc846691e7 0xd1c24283e506dd 0x148a492c08f0112 0x1634340464b8c96)) (q (w 0x1a942a9458d8a46 0x14622c2c65d0b0a 0x2342b7892988fe 0x22a42a94931811e) (w 0x241e0288906926b 0x145a49bc0b710f5 0x198c24d49398ae2 0x24ee1b4873a8cc7))))) (q (q (q (q (w 0x24d2326c64f0c99 0x197c232493d899e 0x215c291493f8ce2 0x250619a83dc90af) (w 0x9422d1c5a300d1 0x94a40cc2531032 0x99432b82cf11c2 0xcd445d49438182)) (q (w 0x251616485549177 0x251e0bc803d0351 0x1d3a4a4c18508e9 0x12ac256851509be) (w 0x19da4a5c08f011a 0x20f628f8553107a 0x133c28b84bd0e9d 0x2536047808d099a))) (q (q (w 0x190a32dc8490cb5 0x139c2af4643902a 0xd624a7c56b1093 0x99c42e4951863e) (w 0x183c2fc485d859e 0x183e49f86a68bf3 0x19522dec6870b79 0x1a1c31c46558d0e)) (q (w 0xcac19a893a8c73 0x97a49dc08f0112 0x984121493f85ca 0x169433585b692a7) (w 0x16a22d2c069018e 0x16a62dd854b0d9e 0x226628f889907b1 0x255623286c108a9)))) (q (q (q (w 0x19e2187c30f06fd 0x1a3c2cf48139026 0x111422387da8b3f 0xfec18a837e92af) (w 0xdfe38f807c862b 0x9dc39789470e65 0x194c34b85d704fe 0x144395873b08b6)) (q (w 0x9841f483e51212 0x14043a585370a6a 0x1d3c223856d09ce 0xf7c2a246538956) (w 0x194c2af85610a96 0x15162b6852f0b76 0x147a329c50b0a8d 0x242618f88139026))) (q (q (w 0x144c28c84c70789 0x22361f2888c928f 0x15824acc437103d 0x22924adc4ef05ce) (w 0xf8423d88a5806e 0x228c23f85610872 0x15142b684e7129e 0x8c448443e192b2)) (q (w 0x1b2c36386c31213 0x16a425582bd0992 0x255c2b685bb0a96 0x1a8635088628b53) (w 0x1f421c88cb0b51 0x15b444683e112b2 0x1f417688210a8a 0x246a2d4c9590a8a)))))))) (q (q (q (q (q (q (q (w 0x19d428f4863891a 0x9442f886758d2e 0x145c25e89570582 0x256444689470ca6) (w 0x854277856d0a8a 0x98c0bc83e10b52 0x132415e854a8be3 0x8c42f886bf1237)) (q (w 0x8544a386530a2e 0x22344ac85a909de 0x246a2f8c56d0a8a 0x194c28b85f10d8e) (w 0x16a42778215128e 0x151444689591042 0x1b0c48d45f18ada 0x251c32985170be2))) (q (q (w 0x16a4277821505d6 0x15b42a2888d12b2 0x17c436d891a8be3 0x251c329851707c2) (w 0x15b42a28959111a 0x12342d4821509de 0x16a42778215128e 0x25642b6888d0a8a)) (q (w 0x25642a2856d10d6 0x158c1ef85348a8b 0xb0c12843df8ada 0x17c613182310b53) (w 0x140431b82b50e06 0x197c33885f507be 0x138438d844d08ce 0x1bec0bc8561099a)))) (q (q (q (w 0x20e437f856d10c6 0x151438b8035006e 0x1cc41c890507c2 0x151401a803700e2) (w 0xe541e243df8ada 0x8fc08780b4872b 0x15b429a43e18486 0x151609982f08a6b)) (q (w 0x155a2fac88f0cb9 0x97a215c2dd0856 0xb5414746378322 0x62c12c46538462) (w 0xa64086880c8cbb 0x1114233480d853e 0x1a24338865f1043 0x21ae21785668cbf))) (q (q (w 0x24d2446c1d50531 0x1314034488f8832 0x24162678552898b 0x159a48dc41d1269) (w 0x1a542a1494789e2 0xfac07a46958d2e 0x56414c49598086 0x257e02180ee92bb)) (q (w 0x14f624883eb0a79 0x94230ac6910c29 0x185a101c2030402 0x15dc00246178cfe) (w 0x25861ff87ba8aef 0x166e02786490b35 0xb744b1c4230aad 0x83c106825092cb))))) (q (q (q (q (w 0x25a61dd844292cf 0xa622cfc59f00d1 0x130402f496b839a 0x4b414d496d897e) (w 0x1a5634a868292df 0x149a332c6970cc9 0xdec1dc46958d2a 0x25ce20c888092e3)) (q (w 0x25d60b3816b03b1 0x9540b7891108f5 0x23be01488ee9223 0x5b2187c38f061d) (w 0xa4194416d804e 0xc9e01483268653 0x6520cbc037032d 0xdc0cc4195806e))) (q (q (w 0x36601a80d88333 0x20a206bc03501ad 0x22c0a2438f8072 0xce0198044828b) (w 0x8ba022c08b0285 0x9405a4143811a 0x8be04783c4816b 0xd42192c0290649)) (q (w 0xe41a743518072 0xd4e01c8352869f 0x14ba1e2c4870c81 0x23c1ca44878ad6) (w 0x2ae00e80aa872b 0xf02020c01b0081 0x6c01f43c1810e 0xc8e0108322807f)))) (q (q (q (w 0xcfa1a0c0310681 0xbc0bf433f8062 0x606017818082ff 0x32a063c02d018d) (w 0x7c0b240cb805a 0x2b600e80ac82cb 0x322114c0850451 0xa0c4ac40c9805a)) (q (w 0xa0e141853c8a5f 0x255229ec02f0ff9 0x15ec0024641888a 0x15f62be80048af7) (w 0x13a002c57f0009 0x165c027457f8b32 0x13e2ce804e8b2f 0x7ba034c5a700d1))) (q (q (w 0x17ac11d41ef8bc2 0x16762f4823a8b33 0xc2a11dc5ed0475 0x184418545a78c26) (w 0x178633c851e8617 0x147a2f4c6770a3d 0x19f428f45eb8cf6 0x7be33881ee8a3f)) (q (w 0x169a2f6c64f0c89 0x1a5c2fd45a78c9e 0xc2e34b830a8bf7 0x16ca2f4c6870bd1) (w 0x1a3c2e845b38d1e 0x16b634885ac8ba3 0x176a2e5c6910b95 0x1a4431445db8d22)))))) (q (q (q (q (q (w 0x1676348859c8c23 0x16ba2c8c67f0b21 0x19fc2e645af8cfe 0x15ee33f857a8b9b) (w 0x18622ccc67f0b31 0x19ac30d46138cd6 0x15f6335857c8c33 0x1a22bfc66b0afd)) (q (w 0x181400240698c92 0x13e302804e800b 0x5a01ac035002d 0xdc00b407580ea) (w 0xe601c8016806f 0x5a038c071002d 0x1bc400b407380e6 0x186e37980168c0b))) (q (q (w 0x5a314c713002d 0x1bec00b46458e06 0x193e38b80168c93 0x5a335c6f7002d) (w 0x1c6c00b46718e0e 0x19e639380168cef 0x5a33dc71f002d 0x1bfc00b467d8e46)) (q (w 0x1a1e38580168cff 0x1f200bc70f002d 0x3c03e400d801a 0x46008807c801f) (w 0x10203ec6af00f9 0xac01f40418056 0x1060408040807f 0xca01fc081007d)))) (q (q (q (w 0x1ad430240338046 0x186e35b861a8c0b 0x18a203ec6b700f9 0x1b1c32246298dae) (w 0x192635f86488c8b 0x19aa327c6db0c9d 0x1b2c338466b8d76 0x19de36f86768ce3)) (q (w 0x19ea33cc6eb0cf1 0x1b9c33e467b8dc6 0x19fe361867e8cfb 0x5a343c6cf0d0d) (w 0x58c41940178da6 0x50413582fe8d1f 0x1a5e242853a8d23 0x90c12081f702d9))) (q (q (w 0xe401b847c83ef 0x1ade02d81008d5f 0x35a36bc1f10945 0x142425046df8262) (w 0x1c421d46e78a06 0x9412146f180ea 0x1dc21d46f3804e 0x1bee16a85568def)) (q (w 0x1e1237fc44708a9 0xa9c4914703918e 0x1c2e25684548e0f 0x1bfc3f3470f92ae) (w 0x1c5e25687e68e27 0xb242ab47138e26 0x164a381c7030e37 0xecc1a94593889a))))) (q (q (q (q (w 0x1c8e4b684a08e3f 0x1c9e0ea896d0945 0x56a3fec18f08f9 0x1e42414c21b043e) (w 0x7544064955895a 0x256615382f6901b 0x25de1d783b306dd 0x1f624bcc23104a1)) (q (w 0x1f1a4bdc7d1082e 0x1f1e4bd8419083a 0xe841a080050c39 0x19d435143418062) (w 0x1a8c38d461d8df6 0x25f6258868e92f7 0x18a20f7c4b103dd 0x1d1c008800d001e))) (q (q (w 0x21c04184428e8f 0x2606161879692ff 0x25ea4c1c38b11f5 0x7040f7497b8cea) (w 0x7060b182a3044e 0x7be16c82d71015 0x20f24c2c3b5069d 0x1aaa41ec44d099e)) (q (w 0x189c47d49878b06 0x262e0bc85929313 0x1fea4c6c0d104b5 0x202a4c7c17702e6) (w 0x1bea4c8c7490e2a 0x19a237dc52510b6 0x2202334c4bb009e 0x2656164899384da)))) (q (q (q (w 0x265e20584070b29 0x15524ccc4df08e5 0x12bc24d499b89aa 0xf41af499d888e) (w 0xda1dfc3bf133f 0xbe24d0c011001a 0x72c25149a3827a 0x269622387ca8397)) (q (w 0x71e07c85dd038d 0x1fe22eec31f08b9 0x8340d349a7932e 0x111c3f149a9840a) (w 0x20404281ac9357 0x26be18f83d2935b 0xf6a4d8c80107b5 0x112c41849b3883a))) (q (q (w 0x26d618f835a9063 0x202a4dbc2391011 0x224c45c49b98642 0x10a41d448938852) (w 0x26ee04b83da8753 0x7400d839f01c5 0x7626787dc8037 0x19ea071c5fb051d)) (q (w 0x25c07c439f801e 0x10244b04097823a 0x476153860c81f3 0x150a1c6c38d045d) (w 0x4724b0c2a90972 0x12e434749bd8592 0x194e04b8652937f 0xaa42a181e10519))))))) (q (q (q (q (q (q (w 0x11241c5880683c3 0x20144bc42a98896 0x1f72402c1790a4a 0x63412c49c182f2) (w 0x27161c384429387 0x187a34bc3eb0d2d 0x183c45c461f8d8a 0x322199c4d70666)) (q (w 0x5e44bc40c98126 0x9ac0a082fc8c1f 0x103c20688fa938f 0x26f613589bc9393) (w 0xf724e5c47f0a75 0x21924e6c031005a 0x1fe24e7c7f91062 0x10942a942098412))) (q (q (w 0x2041af8738884b 0x137c23a49d1810e 0x3c008803493a7 0xe9c09187f893ab) (w 0x5924ecc59513af 0x27624edc59b0b9e 0x9dc12c49d98062 0x277e1c1832293bb)) (q (w 0x81e103814f0389 0x7d614d81f5053d 0xaf615d82bd00bd 0x278619d833d0ff5) (w 0x190e1ee864308d5 0x195a4f1c2a10489 0x30412985f70bda 0xc8418d88068bef)))) (q (q (q (w 0x279e278856093cb 0x20224f4c4bd0941 0x1f24f5c4490896 0x162a03ec4ef09da) (w 0x50417c860b1112 0x27be293867a93db 0x15524f8c1410cd5 0x150a16dc2db12ce)) (q (w 0xa9c2a1496791e2 0x27d608182f893e7 0xb644b149f78212 0x258e432868085b3) (w 0xf6a4fcc4350ac5 0xc141ba49fb818a 0x1a521d2c3a513fb 0x102434349ff895a))) (q (q (w 0x2c00480071403 0x8c420e85f69407 0x17fa2fbc6c705aa 0xd5c1e04a058afe) (w 0x227c1ee435781ce 0x94c0908556940f 0x134c2cf42dd85ba 0x117415484589413)) (q (w 0xaa635a86ad0032 0xf6244fc89f1165 0xbe2198c4290662 0xa7a214c527110e) (w 0x1192505c1d305ce 0x1a944644a0d874e 0x4dc07889f0941f 0x9c12282a105f2))))) (q (q (q (q (w 0x8c0058009000e 0x1b0c12980b7004a 0xa84306866a826f 0x1b8c12182450502) (w 0x28462b788a28dc7 0x240038a030cfa 0x19240bc86db0016 0x1c013824304fe)) (q (w 0x944012800b0012 0x182c44489ef0d86 0x2c0048007026e 0x1a3429286e2826f) (w 0x4dc2f985f90c16 0x2c0048007004e 0x9843794137804a 0x19f209bc1370dc7))) (q (q (w 0x91415a89ef9406 0x9c09b82c30c8a 0x940058009000e 0x30412a41378d86) (w 0xad41224a138cd6 0x285e0128027142b 0x8c450cc64513de 0x2400586c3026e)) (q (w 0xf7c4f74137800e 0x2c00380091437 0x287e1608874943b 0x24462f988771221) (w 0x182c12282a10c19 0x14c450f89111443 0x24140866b0182 0x2874369800b000e)))) (q (q (q (w 0x9c121853309ce 0x1b0c3718137004a 0x9542f98a208a67 0x1b8c140866b0182) (w 0x90c13f864902f2 0x193c3618025004e 0x2c00380090a66 0x14cc50d80168a67)) (q (w 0x14ce00580070012 0x13840ec812d053d 0x15844ad856300fa 0x14cc16082c30c8a) (w 0x15c0058009000e 0x9c12185310d86 0x15e202bc137004a 0x155c05c80a902ea))) (q (q (w 0x25e416e828f1106 0x17ec42c80e501ce 0x182430385bd0be6 0x50401e86210c16) (w 0x1ab41f286cf0d96 0xa8409b86e30d6a 0xa04335827f0c92 0x1b0c11882cf0486)) (q (w 0x280c33e82b50d8e 0x91400380090016 0x1b4a03ec025004e 0x19f415a807d0bee) (w 0x1b0c02b86eb1406 0xa0433582450dc6 0x2401280270486 0x286202bc00b000e)))))) (q (q (q (q (q (w 0x2c00486c30586 0xcd41e0407d800e 0x9401389e2825b 0xf9650b867c85bb) (w 0x1b3c0d1831f0881 0x1a2431182010452 0xbe408185950bc6 0x160c16e82f703ce)) (q (w 0x15c33d85270d1a 0x1f40058009000e 0x1ad41c580190dc6 0xd6c1cd859e8347) (w 0x5940d2822506be 0x8cc2bd831908b2 0x94408b851d046a 0x23ec2e681a304aa))) (q (q (w 0x79c081838b0b2e 0x225435a86ad0032 0x200c34486230d06 0xb7417c82f70d02) (w 0x1b0c293868d0b06 0x15c33d86e300fa 0x68e0058009000e 0x25e4322869507c9)) (q (w 0x149c340880300fa 0x1c02b867b0dc6 0xe6e361800b0012 0x8a4367819f0bb9) (w 0x6408185950bc6 0xbe434188950d6a 0xbdc0d1839b0402 0x149c346858305ba)))) (q (q (q (w 0x2400380570cf6 0x40e371807d0016 0x1afc36d84830369 0x9c0f182271066) (w 0x88c34188950046 0x149c346858305ee 0xe6c0b786e300fa 0x15c33d82dd0346)) (q (w 0xf960058009000e 0x60411485d30bc9 0x11540a4819f088a 0xf94081831d08ba) (w 0x22540d1839b0402 0x160c16e82f70d06 0x15c33d85270d1a 0x1f40058009000e))) (q (q (w 0x123c0da41038dc6 0x14520c0c023004e 0x11dc33e8363097a 0x120433b84df0d2a) (w 0x5e422b86db088e 0x5bc0c08649033e 0x88c34188950736 0x1a342c182dd05ee)) (q (w 0x15c33d81370a4e 0x19c4371807d0d86 0x2c00380090206 0x68e11a8674833f) (w 0x30c35d83e7002d 0x1b8c11a82530172 0x2c0048007026e 0x27c211ac07d0d86))))) (q (q (q (q (w 0x2c004800707ce 0x167c4c14137826e 0x4e432b83dd074e 0x1ad435680190182) (w 0x5c42bd41398d86 0xf4c229831b0352 0x16442d7803f0156 0x1a2443c86ad0032)) (q (w 0x894367813f0272 0x8d409b86d30c92 0xbdc0f381030ce2 0x160c16e82f9033e) (w 0x200c362807d0d1a 0x149c341885f0d02 0x15c33d86c30dc6 0x4e60058009000e))) (q (q (w 0x4fc09c838b0b2d 0x67c0f386b50032 0x160c16e82f905ee 0x15c33d85270d1a) (w 0x1f40058009000e 0x9f450941398dc6 0x123c0c081bb02de 0x19c409b86d30272)) (q (w 0xbdc17c82230206 0x1a34401858305ba 0x8c01385270d02 0x19ec03e86c30dc6) (w 0x2c004800700ae 0x82c10082f680af 0xa84160860c80fb 0x4de17285668207)))) (q (q (q (w 0x4e62b385030ac5 0x46608c811b0aad 0x46e27b84330acd 0x6061bd84e30941) (w 0x202a0cfc56b0ac5 0x133c2aa420185a6 0xc7606a825e846b 0x148c340885910d9)) (q (w 0xf964b185228737 0x1c31483fd0d9d 0x11061e3800b0012 0x11541c2849706ed) (w 0x1fe418d85a70c22 0x2fc05d8177131e 0x641ee88bd08ca 0x1a2c37186b50d5a))) (q (q (w 0x1b144208683112a 0x148c34488150d02 0x240038649088a 0x2ee22086d30016) (w 0x8940d289b90551 0x1ad43568019044e 0x89c0b181a68033 0x1bcc13a8056834b)) (q (w 0x5044b483688553 0x8c154866b07e2 0xcac345864d0052 0x1b4c459867107b2) (w 0x148c34086c50882 0x2c00380090cf6 0x2a405380188047 0xa8407080e50d22))))))))) (q (q (q (q (q (q (q (q (w 0x50405d824507ae 0x107c36782a90cd6 0x940138023082e 0x224434188950dc6) (w 0x210434685830d16 0x1a2440a86810d8a 0x1104369867b0a46 0x240038649088a)) (q (w 0x15c37982770016 0x66379805704e6 0x150a011c48310f9 0x27ba014c4b90556) (w 0x2a60058009000e 0x40c05dc56b0ac1 0x160c00c86db09ce 0x9dc33d852d0d1a))) (q (q (w 0x2400386f300ae 0x9c12286e30016 0xb2437580a9004a 0x14b4346858305f2) (w 0x2400382770cf6 0x1b1c16e86e30016 0x1bcc02b80a9142e 0x9d435d40078282)) (q (w 0x1e02b86f3000e 0x201a004c0c101c1 0x660b1800b82be 0x960bb89a908cd) (w 0x1fe40d381e70b29 0x1a3c0054027931e 0x94013400b9066 0x9622280190016)))) (q (q (q (w 0x75a013c4f108f9 0x434080405783e6 0x40e13789ec8153 0x2192086c63507b1) (w 0x1c26141a7888a 0x17e003805e8553 0xf8216ec0070991 0x1c4b64377800e)) (q (w 0xf5e00386ae870b 0xda01cc0070071 0x1c03a4037800e 0xd6003803480eb) (w 0x1c8a038c00700e1 0x1c37843e1800e 0x1ce00380728883 0x1c9a229c0071019))) (q (q (w 0x1c4d04477800e 0x130e00389d4892f 0xbfa003c0070579 0xf6215ec54d0542) (w 0x4bc06b44c98606 0x1b7a299c25904ba 0x8cc2bd40a38146 0x64401c45798346)) (q (w 0x169e23a84730686 0x16f635c87290b35 0x1776010801f08b9 0x19fa2f1c43f0851) (w 0x1ccc007800d0022 0x15d625b85748bcb 0x17a2fbc5810cdd 0xacc02f41f983f2))))) (q (q (q (q (w 0x43c0fc46078562 0x129a087c243047e 0xad414c41f983aa 0x123413d85368c13) (w 0x182e153878484f7 0x24ec188c311064d 0x110a306c05507b2 0x1b1430646358782)) (q (w 0x183620e85230d02 0xdbc1b8830d064d 0x23c0448055061b 0x19ae240874a8c93) (w 0x224045827501e9 0x1834335864881eb 0x19ae20e89b08c93 0x8ea356c4ab0a29))) (q (q (w 0x694397423b8afa 0x1fe40b7818b0b2a 0x154c160820f04be 0x1bbc03f86b30aae) (w 0x374399835f070e 0x1cac06f80c1017e 0xf4c052810701e2 0x22c044831f0662)) (q (w 0x188c362873f016e 0x19ac42f868910f2 0x107432486830e76 0x1d2c291868110b2) (w 0x14c3a140dd8c1a 0x57447f405387be 0x3c644f852281bf 0x1162198c4ad08ad)))) (q (q (q (w 0xbda1c3c5231036 0xff43a343df83ce 0x90c04d83768c1b 0xb441698a088137) (w 0x19262ab855311f6 0x24822e0c2b50b81 0x1124225841103d2 0x23d44d7854308ba)) (q (w 0x24841e94411863e 0x1552224c4490896 0xea222ec2d109b2 0x24a21d4c6c510b2) (w 0x19ae047808d09ce 0x1d1a357c877141d 0x233c39946b5878e 0x218c2b7892c8d77))) (q (q (w 0x1ad43a146bf8e7e 0x1b0e25e85468d6b 0x99c35dc8690d75 0x1afe39986bf0ea6) (w 0x146428a84bd0ae1 0x231a363c08f011a 0x216435a86cb8832 0x1ccc13385250d02)) (q (w 0x2324035806d00de 0x99c292868110b2 0x5540dc46cf8e66 0x1b4e04680890376) (w 0x1d1c1e783cd0c35 0x1d5c13f86d307fe 0x1d4c24685190ade 0x1bc35f84cd0d9e)))))) (q (q (q (q (q (w 0x23c046806d00d6 0x1b2c46486b48d7f 0x1ccc035806d00de 0x1d4c26689308d6b) (w 0x1ad435288890a4a 0x1ccc35f872f04c6 0x15bc4a646cb81d2 0x1b3c365874a8d9f)) (q (w 0x1a9444485250ea6 0x1afc39782630d6a 0x198235ac0e90e66 0x1443a784ab088e) (w 0x15bc50884df0a36 0x23c046893108fe 0x3a439982cf0a37 0x21dc1ed46618d6a))) (q (q (w 0x17d423346cb8d4a 0x17d6167844502f2 0x1d2c33086bb0ea5 0x1cbc13186b50bea) (w 0x1492330c7330d7e 0x15bc2a546b584da 0x146c3a946bb856a 0x155435288890d6a)) (q (w 0x1afe0aa816c8a37 0x111c49180df08ad 0x146c07440df895a 0xf1445587528a37) (w 0xf16330851b0e5e 0xf1c3a383fd0e7d 0x146e036806b00de 0x19844d980b71071)))) (q (q (q (w 0x1a7c233816f0e86 0x10742ac86a510ee 0x22ac3a9851b0e86 0xf161e2874b088a) (w 0x1b4e3a384190aa5 0x1b4a28dc51b0e85 0x66c369c743078e 0x1b6e036806b00de)) (q (w 0x21dc28d89371365 0x198416086db0d4a 0x246c36943c5878a 0x2164036806b00de) (w 0xf143a985230d02 0x1b1c255890680d7 0x1d4c047808d0a2a 0xf1424083ec878b))) (q (q (w 0xf5403584cd0a9e 0x155a06ec75301ba 0x1b4e21183c585a6 0x3ba36dc275047d) (w 0x22c04480a504ea 0x1a0c42f89af0cc2 0x9d412d408b8a46 0x22e045873e81df)) (q (w 0x3d206ec0dd0a35 0x22c39d451b81a2 0x1984068875307ce 0x22e33080d101ea) (w 0x3d60f381ed05fd 0x199c1f3c6d30b3d 0x15c429f80f50976 0x1fc255838b0a2e))))) (q (q (q (q (w 0x153c377808f011a 0x136426b84cf099a 0x160c340885900d6 0x1cac0a0826f0d1a) (w 0x3743a585230116 0x216436944bb8ea6 0x19863a985230d02 0x504221810706ad)) (q (w 0x1bbc03f8661098a 0x224403584d909ae 0x1cac137868b0c9a 0x225425d84550116) (w 0x11143a985230d06 0x23ea1abc0dd0e96 0x1fc359835707ce 0x1ac26c84d70dde))) (q (q (w 0x20cc0d9868110b2 0x50434188950976 0x160c045872b04de 0x3743a585230d1a) (w 0x41449543578ea6 0xbe42f388fb0452 0x1544034859f05fa 0x1fc35983570846)) (q (w 0x1ac26c84d70dde 0x20cc0d9868b1122 0x50434188950976 0x160c045872b04de) (w 0x3743a585230d1a 0x12ec22a83890ea6 0x148c3418895088a 0x22e3a980dd0e96)))) (q (q (q (w 0x6921abc4070e7d 0x1cec247872f04da 0x23ec1ec8463066a 0x1acc09f813d0b3e) (w 0xf621f3c6ef00fe 0x1604319812d825a 0x22ba231c6ef00fe 0x216423184bb85a6)) (q (w 0x1b141ab83e70886 0x1b1c34488790d02 0x153c26684cf0e9e 0x193403584d709b2) (w 0x3743a585230d16 0x22c3a1841d0ea6 0x1ac36780e88117 0x24c407440dd8116))) (q (q (w 0x133404580dd0e96 0x82c410406b80d6 0x238a045c4d90aaa 0x1ac3ad80dd89ce) (w 0xd1c1ee874286af 0x5bc06e43e78656 0xbe2231c06b0eb6 0x22442c180e10d0a)) (q (w 0x149c0a0868b0d1a 0x9cc05b82590582 0x1cbc137816f10ce 0x1d5c2b5854a81c3) (w 0xbe439b82a1054e 0x2dc12f82c105ca 0x1a34448858301ca 0x5bc0a0852d0d16))))))) (q (q (q (q (q (q (w 0xf4035875b04de 0x386231873b01c2 0x1d4c0b7847f08e9 0x1ac3ad84e701c2) (w 0x1ac273875a81c3 0x112c0a48456898b 0x2f405c87fa8cc3 0x2404377807f0d66)) (q (w 0xd741ad83bd0632 0x1a2434586231122 0x5c40ba803d0a52 0x120c23f872f0ea6) (w 0x131423e84750656 0x994231873b02de 0x19aa05cc0e10e66 0xefc22440bd8ada))) (q (q (w 0x58c39f88f5063e 0x217c43c86230352 0x214c29486830d12 0x12ac3978271007a) (w 0x23428c85170906 0x1d4c27380b9011e 0x386035875b017a 0x103c2bf85b10159)) (q (w 0x102403f86b3081a 0x69407280e70126 0x15ac3ab80b9007a 0x224434488790282) (w 0x1d4c137852d0d16 0x384035875b017a 0x252c208873e80ff 0x21c403f872f0906)))) (q (q (q (w 0x14b4341889510be 0x3842b5875704de 0x1ac3ad80bd0ea6 0x1d0c2c3830c80ff) (w 0x22402a8925090a 0xc9c1b840bd811e 0x11cc456834307e2 0x386047808900aa)) (q (w 0x9fc29b85691259 0x1cfc03f873b090a 0x9520b8c06b0eb6 0x14c42fc85610582) (w 0x5541f383770c8e 0x1ccc0ca80c10026 0x24943a180db00da 0x5d6242847308ea))) (q (q (w 0x169c13b809f03ed 0x27e24284750322 0x27c399826502e9 0xd0c193837102e2) (w 0x23c044805508e6 0x121405c806b0eb6 0x7da04fc07f0e76 0xc9c00a819504ee)) (q (w 0x1b402a847906d6 0x2e6242808f0112 0x5c405c847106ad 0x27c27880bd014a) (w 0x1fc39d806b0eb6 0x36c27380e0813f 0x1fc39d806b0eb6 0x11b41ab40b9813e))))) (q (q (q (q (w 0x15602a8310817b 0x6441e583c90c35 0x4c0aa837681c3 0x1b40708285032a) (w 0x22423e836907e2 0xd5a02ac055011e 0x122405e805508de 0x1fc39d809f0172)) (q (w 0xc4c1a9405581b6 0x1234397406d80de 0x15a4130853704d6 0x14d424588f680df) (w 0x121c48f80530956 0x16ea03fc06b0eb6 0x111447a809f8956 0x1d6c07480550e96))) (q (q (w 0x1d6a05cc73f00d6 0x22fa04fc06b013e 0x1a3c0af81a11242 0x123c195872f08d6) (w 0xc5c18d837106d2 0x27c419845500a2 0x23c04480b90e76 0x2054243874f125e)) (q (w 0x14a434588910d12 0x111403f875304de 0x1d6c07480550e96 0x23e202ac73f00d6) (w 0x1ac3ad80e90ad2 0x1fe02a88110d12 0x140416186c90a6d 0xb042b082b50e6e)))) (q (q (q (w 0xa84037814105f2 0x148c3a985470a96 0x204434486590b06 0x1ac3ad807f00aa) (w 0x12ac3ff405581d2 0x22543a784470a8e 0x1d6c24385230d06 0x146c399406f80d6)) (q (w 0x123c235872f02f2 0xda41b8832b00da 0x115422b831700a2 0x1bc39d85470956) (w 0x1a0c3448895102a 0x1cac04780890a46 0x121c3a7844700aa 0x14622f806b0eb6))) (q (q (w 0x1ad434188950ffd 0x1cbc243874f088e 0x139c28b84ab0906 0x120439d808d011e) (w 0x1d2c035875b1076 0x146074875300a2 0x3a2036ca05055d 0x1ac3ad80510ad6)) (q (w 0x1be15a854c80a3 0x14e203fc15702d9 0x154395848700a6 0x3a4035875b00a2) (w 0x144035875b0c76 0x14e13e824280a3 0x1561ac843d1165 0x972035c4211171)))))) (q (q (q (q (q (w 0x22ba044c0d104ea 0xb9412c408d907e 0x27e20d83d8811f 0x2e63f689b30f9d) (w 0x229205ec00f092d 0x3c1eb40e180a2 0x3a6028800d0022 0x44327415f91ca)) (q (w 0x5c6028800f001a 0x277a02bc15700ad 0xc44eb4175860a 0x6a622682f48343) (w 0x26420fbc3070681 0xc44f042718db2 0x6600f801885eb 0x17a182c51d0af1))) (q (q (w 0x1c3a186c0510216 0x14405e4311892a 0xe3a10fc21f017b 0xe4c1934313825e) (w 0x19f218cc36d06de 0x1440078011001a 0x1ed4141876a8683 0x17e440c42838f02)) (q (w 0x226428f833d0676 0xdb60c3825886af 0x130a1b7c44508a9 0x4021b8c051001a) (w 0x4bc17743bd8142 0xc7c19a8640825f 0xf5e1be834e877f 0x17d21f3c4470e15)))) (q (q (q (w 0x233438d4411899e 0x6140db444993e6 0x251446689f2836f 0x11b60de849a88c7) (w 0xe320f8c1f10285 0xeec288438d875a 0x8c44b143ad8956 0x13b42af446f8a52)) (q (w 0x5e40bd8164890f 0x131607d829c892f 0xef2280c44511e9 0x13f42b343bd8252) (w 0x34e069825e8a37 0x16d2298c21903ad 0x99c40c45398b5a 0x4432245798586))) (q (q (w 0x161e028800f001a 0x129c250821b03ad 0x169e18285968437 0x11d22d6c13312dd) (w 0x14412e84790626 0x17c1bc83fa8627 0x14415c82b70526 0x181e02886068c37)) (q (w 0x18ee2b0821f04bd 0x144219843506fd 0x144008839e86ff 0xcc62238330873f) (w 0x374239834501c1 0xe423d464189ce 0x2f40068011001e 0xd1423d464580a2))))) (q (q (q (q (w 0xaa602882a8868b 0xe3a02fc05100bd 0x144019438f80a2 0xb7602882dc8067) (w 0x421c2c0510709 0x144006401180a2 0x3e028800e801b 0x114a1f0c05107c1)) (q (w 0x14423b445380a2 0x130e02884c288ef 0x43a003c051000d 0x216c4a2405180a2) (w 0xf7e0f683de821f 0x191e2aa88830cd9 0x198a32cc26d0eed 0x198e2238923095a))) (q (q (w 0x199e481850900dd 0xbca335c56b1205 0x744007466d8322 0x11d44c2847883a3) (w 0x1ace26380068d0b 0x164a363c54b0a8e 0x1d7a2c2c4cf0b0a 0x25aa364c26f04ce)) (q (w 0xf3c32742b7856e 0x14240fd464f879a 0x2cc16e450f8a1e 0x1b3e15a806f0482) (w 0x256c2b084ed06e1 0x1b8e50385228dbf 0xdc2375c4d51411 0x57a377c4fb09fa)))) (q (q (q (w 0xdb2378c4750326 0x3c00b436d84e6 0x197200bc011001a 0x11b414c46f384e6) (w 0x1c2e1be821a88db 0x1c3e00680110cf1 0xc7223ec34b08f9 0x11f401a431d85da)) (q (w 0xc7412f80d30dde 0x35606a86ee81a7 0x4218ec4fb0689 0x97a1a2c2eb05da) (w 0x13bc05d447d830e 0x34c1f187fc8177 0x2f2069c19304be 0x15ac3634193886e))) (q (q (w 0x64e21c819287c7 0x219216fc60305bd 0x59c0db46038472 0x1bbe007870e836f) (w 0x5dc387c4d108cd 0x197e32f86b48e47 0x17aa32dc65b1041 0xd6619a83590c4a)) (q (w 0xbca312c4471025 0x181c2624727843a 0x128c25f8385098b 0x17c1bc83e08e57) (w 0xae615c805e8e5f 0xc941c983610771 0xa4c2a643b9864e 0x10243dc473387f6)))))))) (q (q (q (q (q (q (q (w 0x1cee20e87cc8e6f 0x1f1239fc4090f81 0x10743e447438812 0x1fb420e87ce8e8f) (w 0x1d3e13f823e8e97 0x91405a827505e5 0x1d4e03d8079047e 0x1f8a3abc1431271)) (q (w 0x195444485230622 0x1fee1c387ea8eb7 0x1ffe21984ed0771 0x1fea3a9c0130ea5) (w 0x13343a9815d108a 0xb041fd83b90526 0xc9424081f912ae 0x1ffc18b832700b6))) (q (q (w 0x1d5a1dcc01511de 0xee41db807b00de 0x1741c9848f0ffe 0x5419388ef064a) (w 0x1d4e29187dc8773 0xc923fdc7430fd9 0x541dc87ff8916 0x7600e87e28773)) (q (w 0x148c403c81b0e25 0xc42406c7eb0fda 0x1f743f48235109e 0xf9c3f448198fc6) (w 0x10cc1fd483b8fc6 0x16c08082f1107f 0x54009832711de 0xee61dc807b00f2)))) (q (q (q (w 0x21163df85850f79 0x213e3df844d0f79 0x402233c44d08cd 0xbac00748538216) (w 0x4ac1fd485b85da 0x54192486d8266 0x8842ad851690fb 0x4041fd800f042a)) (q (w 0x14943f548998026 0x204442c86890aae 0x1ad43f5489f8ca2 0x216434485570f06) (w 0x105422c86511022 0x20643f5465192ae 0x22ae4ab8387114b 0xfec44c83c70875))) (q (q (w 0x21b402d80130202 0xd9400a832711de 0x1e0a43ec3b910fa 0x255c1c348998d6a) (w 0x57424588aa915b 0x884173815b0ffa 0x3f414b800f01c2 0x7e4160873307f6)) (q (w 0x1fb440388989157 0x19440ae815a900f 0x194624782c103f2 0x194245fc6c90a49) (w 0x3c17381cf01c2 0x22ac240848b0266 0xc5c477832506c2 0xd8643e83b9002a))))) (q (q (q (q (w 0xee617382e9001d 0x26f20e7c1cf02b5 0x17415f4651930e 0xe4c19442bf80b6) (w 0x1c4c3f6432986ca 0xe4e20487ec86cb 0x1c4e1e683cf00e5 0x27ca43ec73f0fd1)) (q (w 0x274429469b8d36 0x22ae2ad854690a7 0xc9a466c3610e25 0x1ade008800d0d6e) (w 0x34471ca010681 0x1d2472c83f0022 0x239247bc3cd079e 0xbc447788f70d6e))) (q (q (w 0xfea472c8ef10da 0x21b447b86b71156 0x233447282f111de 0x1ade477886d06c2) (w 0x1a9444485251075 0xd9644f83650aae 0x1204291881b0621 0xc9433e867b0cee)) (q (w 0x206e18b83cf079a 0x206c24583cd0649 0xf3c220481b86c2 0x156c1b083cd078e) (w 0x23bc40d87330a8e 0x9f412047338d6e 0x1f9426787de9037 0x28605080d69077)))) (q (q (q (w 0x1a0a06bc6510e35 0x280433e40e381c6 0xf3433ec3cf0ca3 0x1e7432b8760913f) (w 0x6e00d86b89157 0x1e543ef898b0f01 0x235433c46b98fca 0xf3c03846798cf6)) (q (w 0xfec14b84a68cf7 0x8843f98072852f 0xc9424586788443 0x15741db8011082a) (w 0xf3c14b82210942 0xd8416088ef10da 0x204a110c6b70e66 0x237c37f42978462))) (q (q (w 0x3c0068677095a 0xd861a0837f0022 0x1dfc3ee860f0f25 0x17cc44485250f4a) (w 0x1fa4402878086ff 0x15763d387950fbe 0x1d82307c2750485 0x2d233bc79d0182)) (q (w 0x19e6122823f04ea 0x1ade21984f712e1 0x262a399c2350e8d 0x5ac0fd46c18d82) (w 0xb9c219801083f7 0x1a6c29187a48fe7 0x12b418888110d12 0x201620487be8d37)))))) (q (q (q (q (q (w 0xb0c2ae469b8d36 0x1fa43c0879504d2 0x10d41b0455d8f4e 0x9d405143618866) (w 0x270c0c6825f0147 0x204c34d855c9027 0x120424783610e26 0xf1c09c83250b76)) (q (w 0x1e8a1b0c221062e 0xb24452469b8592 0x133c4a248138f4a 0x233616487a6914b) (w 0x237e3c889550dfd 0x237c16a83e70f45 0x1e9c16a879487cf 0x133c18887de91cb))) (q (q (w 0x1df247cc5530d36 0x9a646f831104d2 0x1a0444a885911f1 0x9841b285250d06) (w 0x2f412f48139026 0xf9a261c00d0986 0x14944728683112a 0x201c3f5436586ca)) (q (w 0x1c5c14b879687cf 0xa5e4ab87a90fda 0x1574352865504d1 0x9a614b83650e06) (w 0x1e4c3ee86c10621 0x9a43f1877f0fd2 0xb0c0714269852e 0x1fac3cb88990462)))) (q (q (q (w 0xcec1ec40e38f52 0x1dc27f8756852f 0xfec080836580f2 0x1fa4256886089ff) (w 0x211405288db0fc6 0x96c12c816f04ae 0x10544ab84411026 0x13fc20a8269101a)) (q (w 0xbd212bc05d00b6 0x236c08180a7041e 0x1f443b6865b117a 0x1ba43f587e10f8a) (w 0x1a6c45742698eb2 0x1d1c4ca44ff8f96 0x13fc2c9877b0f42 0x1a24340881510b2))) (q (q (w 0x10742c246c18a46 0x1b043f187dd0f9a 0x98413a82690d83 0x9a612f825b02de) (w 0x22b43bf89c10f25 0x664360815b02ba 0x76c0a3826901c6 0xef403b811300e2)) (q (w 0x62071c0f70202 0x102c3628239052e 0xe1c34186810cea 0x1e0c3e287d11132) (w 0x1c943d487eb0fc2 0x28c12c40f78eb2 0x5e43c940a384be 0x22243a985230efe))))) (q (q (q (q (w 0x5bc05187030d4a 0xfec20a80f70d82 0x95c2a682a101c6 0xe04240848f12ae) (w 0xca4477805b00ba 0xf1c1e78327064a 0x38e110831706c2 0x1f3c3ef88b30f69)) (q (w 0x406429824481ef 0x128a0ccc2210271 0xdfc35241db83a2 0x1e6a12bc9450592) (w 0x98412b87a511b6 0x91433c823f014a 0x13343fd805b057e 0x129c10d84e102ae))) (q (q (w 0x174240848f0942 0xf3c193832511de 0x1e1210dc0e3062e 0x23bc3734257859e) (w 0x38e071821b0d86 0x28210dc16b047d 0x61c12c825f04f2 0x22ac3c240a18986)) (q (w 0xa5e118894284d3 0xde41b0c0070a99 0xef6118879286ff 0x1e22083c10711b5) (w 0x22cc3d544c38586 0x97a360c7bd0f72 0x3c471418d831a 0x66621a81988ea7)))) (q (q (q (w 0x1d9e3e586570ecd 0x56a403c41d0f39 0x4a41fd41d183a2 0x1cee39d87ea9027) (w 0x1e82409c1311025 0x10243cd48458592 0x26043d448538f4e 0x2226052824490c3)) (q (w 0x211244cc84d133d 0x1a6e2ab869b099e 0x1fe2455c8050fc9 0xcd402a48ad823e) (w 0x1b1434486230fa2 0x1c6a02ac5230d02 0x22ca399c2c90e66 0x1e643d0879d083a))) (q (q (w 0x216436284ff0e66 0x17c227fc5230d02 0x1dd43c485f182f2 0x8fc14080b48e67) (w 0x10243ef48bd848a 0x23e639b87ce91cb 0x38a47fc8e50f79 0x1ec37b40e38ffe)) (q (w 0x1ffe4d987c88def 0x1d4a480c4e10e5d 0x4e421983f71046 0x73c00743f7913e) (w 0x20641678792839f 0x1efc20887888ea7 0x1e2a40cc7bd0eea 0x1f243bb87cb0822))))))) (q (q (q (q (q (q (w 0x208e045880a8823 0x1d343ed84b90856 0xc4422a88df139a 0x1b141d486b9003e) (w 0x41c44a881510b2 0x1a0c3448681070e 0x1d4c40c84110a46 0x10ae12c841192ae)) (q (w 0x1ae63f186b50ef9 0xa6411e842b07cd 0x8f60b686bf02ae 0xf9e3ad86991245) (w 0x1bc1e7819907ed 0x1f2a0ccc22101c6 0x1d6c1f386a50336 0x1e0432f87de87cf))) (q (q (w 0x56c0b783e70fd2 0x13341db83fb052a 0x7e4406807b0eae 0x84c28b42958542) (w 0x73e00781cf1052 0x73c14a86790821 0x15c418b880d079e 0x8f403781f906ca)) (q (w 0x19440fc805d00b6 0xc5c1e783270702 0x123c0cc83c700de 0xca4192822111de) (w 0x122c192848101c6 0x75414f40e3864a 0x73e167878e8333 0x1e42109c0fd053d)))) (q (q (q (w 0x15b44ad4221859e 0xa564638790847b 0xc961d783b70a2d 0x1f2a194c2670fdd) (w 0x20041b2c7db1166 0xd943d843e78f62 0xfde34d855286cb 0x402208c4471229)) (q (w 0x111c3f240a98152 0x154c26782948203 0x197e20487888857 0x1e1a071c3cd01c5) (w 0x1e643b987af0be2 0x1dd40bc87888cf3 0x1afe16488608d37 0x1d4e3ee81a90fc5))) (q (q (w 0x3a1cfc00d073d 0x121a3adc2e305c2 0x10243d544878866 0x11923f7c7b50ee7) (w 0x33401a444f889e 0x33605b825c806b 0x68418186150645 0x205444b84650aaa)) (q (w 0x149434088590d12 0x127c258820684bb 0x167400083750932 0xc441c4825c8003) (w 0x225426787c30e7a 0x212ec5250d06 0x2332000c6110bb6 0x414382891246))))) (q (q (q (q (w 0xa2633288710cea 0x12b4150846d0e69 0x2143aa82ff128a 0xfcc14487f90106) (w 0x24bc1608665005e 0x5cc0bc8177099e 0x8d409183a7112a 0x1340e2899c8513)) (q (w 0xa2412e40018002 0x133c32d8177112e 0x6a4341868d0b06 0x1a0442c8689102a) (w 0x433a404d8a4a 0x133c0d085db128a 0x19940b9817902ee 0x16f2000c235074e))) (q (q (w 0x1804052827501ce 0xabc39a8a15047e 0xbfc4a2815d0542 0x2040428731135a) (w 0x12402380830096 0x6a4026853f0002 0x205442c88910b06 0x1a2c346817910f2)) (q (w 0x225c34186890d02 0x133c1f985250cb6 0x225443880de8003 0xd541368000809b) (w 0x4244ec400192ae 0x22c11a81e90712 0xcc418889230352 0x2254438881510b2)))) (q (q (q (w 0x97634186890d02 0x17540bf81510ce9 0xe9c168812300d2 0x21640d48235121a) (w 0x1a0c3448681102a 0x54626785250cb6 0x5bc044841d0eed 0x148c34488150b26)) (q (w 0x99c137876f0eba 0x54639686f902a2 0x4241d0898913f9 0x248c415838903d2) (w 0x1a9432a83310622 0x154c351866510e2 0x40a889348513 0x64ab8493099e))) (q (q (w 0x1ba0a8c3a313f9 0x21fc07d82dd85ba 0x269a1d0c2c1108a 0xf1c3a343a38846) (w 0x424454864888db 0xc4449181630712 0x1d2444a88710662 0x264a24fc6d90e2a)) (q (w 0x235c24f87df0742 0x6000877b08da 0x16440d68691007d 0x1a3c0b181e703da) (w 0x108416883a30b46 0x1a3a01fc26d0846 0x155426c89a707be 0x9b42118421007e)))))) (q (q (q (q (w 0x20442c187bf035b 0x1a04346887910b2 0x124c1aa85230d12 0x1f6c36e87190e9a) (w 0x8020f3c0010efa 0x7cc03f42018826 0x1b44d187f883e7 0x103c2ca43a18b2a)) (q (w 0xf0408c84428827 0x13c2ca86330ff2 0x19344df840f081a 0xd54341868b112a) (w 0x22e436e87190e9a 0x1f943ed855309b2 0x1e8a08cc68110b2 0x1b1c284871b00de))) (q (q (w 0x1ae434088590232 0x124c000877d03ce 0xc4017846a8003 0x12dc1c4836e8233) (w 0xab44fa41e7912a 0x17a24fc68d0b06 0xe2c22a4591839a 0xc863e183210717)) (q (w 0x7340b6830d0489 0x181c14c888d0536 0x20820b6c2c1119a 0x1fe2186c17709b2) (w 0x108421184138826 0x111408c86bd0b3b 0x79c3448815061a 0x16f63418895137e)))) (q (q (w 0x16f62de84090e79 0x16f43aa81ad0f85 0x1a0442c887906aa 0x225435e868d0b06) (w 0x205422281190d06 0x10841d141ad8d12 0x46434188950d7a 0x1a2440a830d088a)) (q (w 0x148c0d684928747 0x1dd42048780835b 0x6b623681ad0b7b 0x160c43c803f07bd) (w 0x205408c86bd0d1a 0x225434784450d12 0xfe1aa83a30d06 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,614088990243214758827430764665),(2,15089733908562725355524),(3,16980213949),(4,84628017358724685541613588),(5,484580037162635844347011856612615077806084),(6,113261375897747),(7,113261375938718),(8,113262785314974),(11,963883581633183830),(12,188186834760201105790816354310),(13,153941828894725),(14,9150639029325103300719),(17,130857387352233),(18,2194800032385321308686015562851482927395126465505192361988),(19,1148547113099509926),(20,25502392365),(25,11275534473),(26,873798943896707223),(27,106663836401810),(28,109414427410578),(31,62643946380167838281334221351902584848),(32,145140367032329),(34,10805821592),(38,229260523446379),(39,15089778950057228369924),(40,130305819607204),(41,92919739654292),(42,76774685319512580696907844),(43,102266259726501),(47,13691617436),(52,14942214005766452543494),(53,210015244574799),(54,307032101584110996091390001156),(55,16980476091),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,1441184869865873447),(63,94569476980901),(68,118209782268057),(69,1720571878760570927),(70,188574767702078),(71,1148520721666203814),(75,1270064574820999191),(77,101166076854423),(79,188022327468102),(80,64685132263725575039074459),(81,1004420377399976102),(84,837759701248860306),(85,1243008891927830546),(86,1243039678521843730),(90,85772108734610),(92,12618716999275512823830),(93,140204712640687),(94,113261375971486),(99,10256632915856673923090),(100,10256777031044749778965),(101,10256777044239291965458),(102,101167352037399),(105,631421359645211193615417008303),(106,9408915964910835785879),(107,4686035996356653686809),(108,963870386017198226),(110,140203236335782),(111,1711563583819587691),(112,113262516822174),(113,129758010237125),(116,1071983718733037726),(119,104465886814358),(120,544992186069606473),(122,1441211807900737568),(123,103372455772009519513567326),(124,1785981),(128,138554169589859),(129,66524614721561),(131,66526158290973),(134,544987237797380152),(135,207266465562683),(140,196819494387719),(141,1148547112294277310),(142,11806479191216354689049),(150,846852540440500402265009012812),(151,860289795624386711),(155,1148548761762881719),(156,140203370725566),(157,1585318751249883161),(161,97318457409704),(162,10805805208),(168,12175278980096028401733),(175,8781695141206379839646),(178,1315075283132653602),(182,76170997524262972979904575),(184,1035941175671111782),(186,1459212463790161989),(191,10846928735012546469922),(192,129758144454863),(198,855784546259722390),(201,1148540514955804839),(202,819750800968704162),(203,1035923583082487970),(204,1058450378587398298),(205,210015244632151),(207,140204712902846),(208,14462675234789779685392),(209,229254751510547),(210,1333096279047479334),(211,27716804658),(212,1612358492768493638),(214,5111781308808121976657799004758111),(217,1441182670104338464),(219,8560329682881567023240),(224,1914088669464338473),(227,17614096474918247351157474233877225490),(229,1071986469458256035),(231,1035927978377003071),(232,8670897547437199876254),(237,8781713157804248031390),(240,114859537981652103437107245),(243,229256563843149),(247,21103076649220553042591711637287256068),(248,97318457401512),(249,11476992165),(250,104466155413658),(251,30830375736082308503060484),(252,1062978718233223331),(253,8707709976289488486569),(256,172884213307468836678343997540070666059780),(257,11437233557518980358191),(259,1342104577746755623),(260,118478825850722435089956870),(265,986392784549527711),(269,103366442459305),(271,131405465313438),(272,1053942376886517823),(276,1369121227842879528),(279,114912791199944),(282,1720444883825385534),(285,163425616602532670644250787844),(286,140204444180655),(299,837769594772381754),(302,7647037911382757965479262369742852),(308,103371053621283938575827002),(312,569483248557709473859642834972),(317,140754199961769),(321,77380550735813898563551256),(324,38217881054354254337539384932663689220),(330,14094366414690983952478),(331,4685896380919914618905),(340,139104127639708),(347,1139539911093215405),(348,1139522868595876012),(350,11807055747625968336928),(351,138552223965370),(364,210015244214303),(365,115463853326510728799469615),(366,16980074652),(367,122106156644342787438133278),(378,2089303612203088261587729672962052),(386,126045163706887432245919748),(389,15385025950923876761667),(390,1612358492499599401),(391,128656686538949),(392,1603407919570575428),(393,8560329686730864517286),(394,8634076146023695745178),(396,8560262138234951712904),(398,9408884439712907468966),(400,1603420014131298381),(401,11953868503918762827842),(402,1153051261945897136),(403,13691822274),(404,100066833408057),(406,1477228511432826888),(408,195721459228708),(409,4685936919366223913033),(415,12027664488512367419458),(416,1135020367473262716),(418,1148531167764930743),(423,963883583378350274),(424,1035945575462789314),(425,1035945575865442498),(427,140212620121136935216862573005727053430788),(428,31133455808772301266649138),(432,16980476108),(434,103371791689222865969561694),(438,104465886994601),(439,195720318345284),(440,113261375897751),(443,101166076854418),(447,1139540463869190347),(450,15906726044),(451,66527030706212),(453,195719647043652),(454,14027415752),(455,131404995747998),(457,139654889193557),(458,130306155331784),(461,69827109281854),(462,210015244394575),(463,1117005968963780728),(464,29231415499001094665654242567843471907301810552836),(466,12175351037690066329669),(468,227057674674255),(470,1153052362060701777),(476,1148531167496462499),(478,1116992771199557683),(479,4058770141606545367113),(480,1513254010252525640),(482,210015244501023),(491,71032472540147332377280711),(495,1441211808303480877),(496,130857655943324),(497,2089213),(498,8120975410),(499,70730646913609992655159390),(507,14094366441083222614110),(520,563009334230417468),(521,2535494342073875193623903624806404),(530,1720444884026613839),(532,544969643799281696),(533,14094366414690983927902),(544,9371950409822120460434),(548,572025879401316411),(551,1612349146650951747),(553,1071985916682657955),(558,210015244574767),(561,572025879535648827),(563,1612349146919657510),(564,7343049350197241128486661276581930),(566,1035948319342116959),(567,544989434941472823),(571,1071985916481134748),(574,855784546259771542),(579,140754602909903),(587,10773362440047520178213),(591,1697925783156621341),(605,210015244443679),(609,100061195788347),(610,986400481130922141),(612,1540282755446251587),(639,70730646913609997017407609),(640,1603340847884705865),(647,9482675895965591093412),(653,1148544913472209071),(655,28991832114),(661,25233924151),(663,9187383865151929393302),(664,860289794953273506),(665,7896035226495579521170),(666,140204444549336),(668,2285845),(670,2089281327771555914135819929124868),(674,1144036913717919918),(686,76171477256712379035877500),(697,93694961019345754533543961),(698,1603350193397932105),(699,14499438098204019703812),(700,3456780219553411529659257746040382752955613188),(701,14647012050793696116740),(702,14794586003383372529668),(703,14794631044877875544068),(704,15089787958356128956422),(705,3547457),(706,572015983461122086),(707,927843789497942074),(708,206716306530329),(709,25233924121),(710,69827109306423),(712,1058458075168858268),(713,1612358492768493606),(714,14499483139698522718212),(715,14610163604140780027908),(716,14646976032994008252434),(717,14942204997467551956996),(718,2576175533388375817046445634142212),(719,14351918195407746891782),(720,3219739),(721,14610172612439680614406),(722,1582161660512826952449269436645382),(723,69287550906843327199519129742262452228),(724,11437247068867953836070),(726,122608164495519),(727,3252501),(729,3186967),(732,2547993),(733,17114833132),(734,16912810024),(735,13208364209366475923529),(736,16980074605),(737,2785285),(741,3219749),(742,3252517),(744,3186983),(745,3252519),(748,13208364211565834723401),(749,3219755),(750,23891640325),(752,28454961202),(753,544987785875390520),(754,927841590474686518),(756,28253634610),(757,28723396658),(758,3514711),(759,139104932913336),(760,1396172513293557801),(761,3449143),(762,572017632728244265),(763,13540261456164526620678),(764,3547447),(765,3416379),(769,227055728287763),(770,106663500726289),(771,13691756731),(772,139100973129898),(773,837769594638147638),(774,981897980142665813),(775,100616321048724),(776,3219787),(777,3285317),(779,3252549),(780,3285319),(781,76473229060259465408258235),(782,4685914399166714798130),(783,2810185),(784,11806488197316097802265),(785,3481929),(786,59380809105458),(787,3187019),(788,981891382267494490),(794,106397868761486151220002848),(795,1040435979809480854),(796,3449173),(797,77380661222659848177696918),(798,544987237797265430),(800,9408884439712504733854),(801,3800470679781103681558),(802,8781695141206715383966),(803,7748194937405214223364851924860934),(804,63473212929696977661236224025010683908),(805,2891897),(806,3514721),(807,126458535362662),(808,138551485546642),(809,6369374852115496924540640952549399),(810,3449189),(811,1540282755446136857),(812,963862687354896441),(813,544996034964029478),(814,1040435979876753577),(815,12214837302),(816,195720317820963),(817,563010433741979690),(818,3416427),(819,16980451515),(820,307042076882410848209233641476),(821,17114833083),(822,76775312801574203954585758),(824,900826588974825544),(825,210015244476475),(826,27985199154),(827,7896044216645155479575),(828,93700237423229859704143944),(829,120409543688351),(830,138553163530402),(831,873798394140835894),(834,8560329699376322068646),(835,106663500726356),(842,563016481123041336),(843,1121523314298650777),(845,819747498071064615),(847,3449191),(848,227055728287799),(854,1071984268623085677),(855,188574767702071),(857,16980484285),(858,25233924137),(859,9408897943914786971846),(861,16980582587),(862,23891599365),(863,1144016572147818555),(864,12618608891992795234388),(865,17181941995),(866,3383639),(867,2097405),(868,100065759666233),(869,210562785665046),(871,139100771778713),(873,25636626463),(875,1071986469458288813),(877,103366375276697),(879,9445881488110425194647),(881,66526292525078),(883,141303016661194),(885,117572721930475793989894150),(887,1144027566728003710),(888,8781695141206379913374),(889,127006345191593),(891,139652943757487),(893,4686017981958144327735),(895,195720318378052),(897,1720477324451766366),(899,208915598762043),(901,71335294313373298058428578),(903,13208350698567593484326),(905,14698274978),(907,1144042956669296749),(909,210015244501051),(911,1035950524204638402),(913,13208350698567593484329),(915,1144019320927740062),(917,1071985918628815018),(919,1071985918628692124),(921,11437801073197993066555),(923,14362320982),(925,1144050659156230239),(927,16644022392),(929,17046683773),(931,1035945570563047519),(933,1144052858179518559),(935,136901815509156),(937,108208011494538636239503430),(939,5152356036069506648591118510686376),(941,927846539149631651),(947,103371791617131180762841143),(953,13422796872),(995,139652608213087),(1015,16913072200),(1016,1044962120431902883),(1017,77077249234685017944711326),(1018,66527030607922),(1019,3121509),(1020,14462598659850004201478),(1021,17047715966),(1022,1071983718196175011),(1023,12618608891987896352790),(1025,3383607),(1026,15704498282),(1027,963872583362273338),(1028,14351864145614343290884),(1029,1582216129875072045039775274549252),(1031,93694961032856553415655449),(1032,3481957),(1033,120410080534679),(1034,3481959),(1035,2941239),(1036,8634112154477198827604),(1037,103365435662484),(1038,140204713033950),(1039,140204712902863),(1040,196819964190758),(1041,4259929638372363518329334689455885696635027460),(1042,1630363545428901930),(1043,140204444598494),(1045,1630371791967707210),(1046,1121523314097201315),(1047,1071985917487964323),(1048,1769969080590188548),(1049,195720318345252),(1050,1603335349118509092),(1051,3383655),(1052,136901479940246),(1053,9298212981914779746415),(1054,572015983461122098),(1055,1148538315395907738),(1056,13209409044480025878607),(1057,22079807544),(1058,1035930177400258623),(1059,27649843256),(1060,140754603008222),(1061,3088681),(1062,3088713),(1063,128658296299604),(1064,66527366152197),(1065,16912957498),(1066,3088743),(1067,544996034964373574),(1068,3383679),(1069,1148531167496429731),(1070,69827109437495),(1071,3416405),(1072,1144016572148334655),(1073,17181909161),(1074,27716763698),(1075,100616656699542),(1076,25703686200),(1077,1148548761561784510),(1078,120410080796831),(1079,22817710085),(1080,3416445),(1081,3121529),(1082,140754603008190),(1083,3449175),(1084,3481897),(1085,136901949841558),(1086,16913465464),(1087,139100973129882),(1088,572023679438274616),(1089,210015244378174),(1090,21542936632),(1091,3088705),(1092,12617809941),(1093,2629943),(1095,69827109437531),(1096,3514649),(1097,572013783364001862),(1098,3416421),(1099,572023680512278584),(1100,13909205359683929710617),(1101,18858582072),(1102,1720568580225490976),(1104,1612398075388420194),(1105,140754200355032),(1106,1720444883825385531),(1107,127005875314838),(1108,3137657),(1109,16913350762),(1110,118477608298061224646672390),(1111,210015244443710),(1112,1148521271623344282),(1113,1540287703718486089),(1114,69824827408446),(1115,196819494158374),(1116,1720444883556876367),(1117,1612349146651091017),(1118,1121499672315396242),(1119,206720401080441),(1120,572013783363952702),(1121,136904768684215),(1122,23892639749),(1123,210015244501047),(1124,210015244443703),(1125,140204444573918),(1126,1135009369202589759),(1127,210015244632119),(1128,11806416140821370101792),(1129,131400163336254),(1130,69827109306430),(1132,1044962120432017571),(1133,66526158290964),(1134,828762948092846230),(1136,2810167),(1137,76169927568074002436178066),(1138,138553900974165),(1139,1071983718196240547),(1140,9445777927860393476271),(1141,127558852403363),(1142,3137895),(1144,3121273),(1145,3137847),(1146,1603340847549161545),(1147,14698537122),(1148,16913186902),(1149,14315015698961427202052),(1150,66527702040612),(1151,16913317990),(1152,1148547112293990556),(1154,1720444883825385566),(1156,3984938119418889068599),(1157,13208364209366475661353),(1159,1540278906014588953),(1161,1441185969377484837),(1163,100616455241791),(1164,11437553313642614931478),(1165,69827109437527),(1166,544989436686442532),(1169,208915598762044),(1171,12349374485),(1175,195720251088973),(1177,13208332681418425950249),(1178,69827109437534),(1182,572023680311025758),(1183,1148520721598955670),(1184,1540287703248609302),(1186,210015244632123),(1187,1148547113099706558),(1188,1071984270166532259),(1191,140204712976606),(1192,1477227412391010374),(1193,11007066169),(1194,1053942376752324662),(1195,15705358435),(1196,11806479191216354689072),(1198,855787295844130979),(1199,60755311598650549368701076),(1200,208915598368813),(1202,210015244181535),(1203,68727597793340),(1209,572023679236948024),(1210,1053937981793312933),(1211,8560293671679284551816),(1212,11437260581316170539046),(1213,572011035054530610),(1214,1603340298128564265),(1215,23623090193),(1222,968378385838825625),(1226,572023679438250025),(1227,1769961385753706500),(1228,129208187412678),(1229,1720444883825049647),(1234,128657222557782),(1235,210473382429295761660389146628),(1237,136355146301539),(1238,1333096278779002897),(1239,186922681573396),(1241,188025011888150),(1242,1477227411921223688),(1243,117570471193480834744107012),(1245,1540282755445907475),(1246,11806488233050225582105),(1247,1603350193733214249),(1250,193520355352608),(1251,1441185968840581145),(1252,1747465377849409540),(1253,136904701575352),(1254,22951944199),(1255,8376828300067538385168630506635268),(1256,180333329285137),(1257,129208187412646),(1260,1927017100693637863179502787624964),(1261,188180185631299740482142339076),(1262,136901949841574),(1266,1724175665335251888982071854546948),(1267,1153061708111863998),(1268,139104194748618),(1269,1751954682080706564),(1273,208915598770235),(1274,1441185969646010397),(1275,175926021652509),(1276,1153061707037786271),(1277,1540282755446136863),(1278,12175256455500821782597),(1279,563016481055932472),(1280,106663500726397),(1285,1148547110146531482),(1286,13208364209366475989071),(1288,139104932913368),(1290,139100771614868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2443416,get4 s2443416 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2443416 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc04180850579 0xfe3468583097a 0xfc20e83c70f71 0x1dda01fc26d0a4a) (w 0x11b401f841d078e 0xfe0008493035a 0x5b40d6c1e70401 0x1a0442c88b90aae)) (q (w 0x46434188950d7a 0x1a2440a830d088a 0xa6407d85908403 0xe8e30382bd8536) (w 0x155c10089bf02d9 0x1a0c44a868110b2 0x145c10884a482db 0x12fc1bc83c30eae))) (q (q (w 0x225c0b684cd00ba 0x1762b886b504da 0x22e42ab82d30825 0x1743e1802903ce) (w 0x1af408c830d12fe 0x21c440a88590c9a 0x1a24340868b112a 0x424986b50d06)) (q (w 0xf0202ec445007e 0x103c0f7416d8c5e 0x17602e85bc83df 0x80615e82b70571) (w 0xde415bc3c3072d 0x38c25e83610573 0x124c02e84bd057b 0xb041d1405d8002)))) (q (q (q (w 0x1a043d088590aae 0xe5a186c6b5132a 0x12fc1bc83c301c6 0xfc02e877b061a) (w 0xbf2000c0010926 0x167201fc083010a 0x205442c80290116 0x1a24340887103ce)) (q (w 0x1fdc014405d8d06 0xf1c39d430d937e 0x11b620487e88827 0x4ea252c00110f9) (w 0x165431987f90782 0x23b43a9413b809e 0x1d4437082890aa6 0xa263ee87e3099e))) (q (q (w 0xaf624982bd0949 0x18822c8c06f0949 0x1da42ca826b054a 0x1cec21180890ff2) (w 0x164c39183a702de 0x7042c1892f0ea6 0x1a9c35586550d3e 0x17d44a287930d4a)) (q (w 0x11143a8871d0dc2 0x1f043ee87e3099e 0x2aa2cec7a50efe 0xc6c19c83d30276) (w 0x16c441e82390af6 0x704205857f0b2e 0x1a9c3a8871d0dc2 0x1aa432686a50c72))))) (q (q (q (q (w 0x24bc3e084cf0aa6 0x5dc3d283550f82 0x19543bf858502e6 0x154c352869f0ea6) (w 0x16743f187dd099e 0x424982bd0b22 0x131c003854a8003 0x428484a502e7)) (q (w 0x8b40e681fa8003 0x131402f41778562 0xaf602d872e83f7 0x1f0a0fcc37903f1) (w 0x12963ef87b50a02 0x1c2a0edc4e503b5 0x76c00744c5802a 0x1b3402e41db8302))) (q (q (w 0x10243de87090e7a 0x41c334405d8a46 0x1d543728495080e 0x225425281eb063e) (w 0x111448e85230d06 0x1743e187b50fbe 0x276202ec001091e 0x972280c20b020e)) (q (w 0x1ef43df873d0d9a 0x12c4280425d8812 0x6a411a831f125e 0x1ed43e184a50b26) (w 0x1b943aa87df0fca 0x97444a881510b2 0x148c34186890d02 0x17602e8001091e)))) (q (q (q (w 0x81c25881df08ad 0x11a40a7817f05aa 0x168c2ed86110ba6 0xe9c0d0832f0246) (w 0x164c0d482350416 0x2254332881510b2 0x77e34186890d02 0x104a0bbc4c102ed)) (q (w 0x12e40d6405d80ba 0xb0415e83a2835b 0x21642a98557099a 0x5dc02e85230d02) (w 0x22a438d425d8002 0x42478799057b 0x23d216ac25d00ba 0x155c44a8445035a))) (q (q (w 0x1e6c4b081ee835b 0x4642ab897f035a 0x216432686bd0116 0x225443881e7102a) (w 0x1a0c34486810d16 0x111416a83330a46 0x155a0d6c25d00ba 0x148c3408859108a)) (q (w 0x6b612e805d035a 0x1a0442c88cd0aad 0x17412e81ad0a46 0xcd41ae41ad90fa) (w 0x7be04380810e82 0x9764e482d30b3d 0x150a169c83b1269 0xb5625c88fd03d2)))))) (q (q (q (q (q (w 0x148c341887104ba 0x13643a687190dba 0x154c2ab88b9099e 0x97616989571152) (w 0x103c2ba82d50c91 0x1a0444a887110b2 0x1ebc3ed85230d06 0x9743a487150db2)) (q (w 0x424782d312ae 0x1fa212ec1ad00ba 0x1740d6825d0512 0x10743d6405d87e6) (w 0x151c1bf86e6835b 0xa2602e825d897a 0x6b2169c37f0941 0x101c33441ad878e))) (q (q (w 0x247447a81eb0816 0x1af429f874d0f7e 0x274216ac683112a 0x133c0ef873d063e) (w 0x188c40a811905aa 0xfcc0d685230d12 0xa244ab848f033a 0x1ec20d6c05d0002)) (q (w 0x170447a41df927a 0xb562918683112a 0x77c49e89570f7e 0x42478289035a) (w 0xb543de41ad80ba 0xa244ab81ad0f5e 0x6b6000848f00ba 0xa240d683c709fd)))) (q (q (q (w 0x1bfa0d6c001091e 0x241435286550b82 0xc7c3f187dd0826 0xa240d687b30f82) (w 0x176000848f00ba 0x19d20efc8a50f49 0xcbc0b285c9136e 0x1d4c2c981490962)) (q (w 0x195434f88350dfe 0x1e940ef86a50d46 0x1b844ab819d00ba 0xc7c3f187dd0e3a) (w 0xa240d687b30f82 0x145a000c001091e 0x43fd405d8422 0x7240b4850e8293))) (q (q (w 0x6b6284854c82d3 0x152a0e4c6670291 0x77e0a481ad835a 0x19d411c82371011) (w 0xb1c3fc42898636 0xc2c0a0833905f2 0x19d411c80190156 0x16bc144838707a6)) (q (w 0x102c4cb88fb0b2e 0x1e0c13681c10e46 0x1c943748759091e 0x2054341885f088a) (w 0x148c34685830d12 0xf1c02a42898f8a 0x1f1414487b7063e 0x1f9c3d482a10fd6))))) (q (q (q (q (w 0xe5c1b9838104ba 0x131c07185470a1a 0x1c00087e10392 0x7e2000c1df0292) (w 0x180c4044055897e 0x56e0ea815a8293 0x1e120e4c1a30a79 0x23f20efc945119e)) (q (w 0xfc41b441f9888a 0x44006868684bb 0x1b0a144c2e90772 0x734395430b8ad6) (w 0xae402f800109c2 0x12820e6c0e30926 0xae6270805f06f2 0x415c81770399))) (q (q (w 0xf3c1be865082ef 0x7ec25081d5039b 0x13840bb805b00b2 0x12820bbc0010616) (w 0xc2c27081cb039a 0x9720e5c0011202 0x1584435871f0a1a 0x269a0e6c0010272)) (q (w 0x16fc45981210756 0x23e40f781191282 0x205431188e50fde 0x6c34086c50d12) (w 0x148c34588910d92 0x1ef4399879a8037 0x16438981d68233 0x464204855c8243)))) (q (q (q (w 0x254c29286811006 0x5dc18580b30c1e 0x427084a300fe 0x73208cc1cb00b2) (w 0xcc24980590a62 0x4e442d8284839b 0x4c0ed843506ee 0x38c03f8119039a)) (q (w 0x5dc0e58059098a 0x427084a30302 0x4840b3805280b3 0xc7c3f740538166) (w 0x1f400d411987a6 0xdbc45b844507be 0x1fbc47283d1066a 0x46405282450542))) (q (q (w 0x1a2440a885f112a 0x1a0c47c868d0b06 0x4743b1401b8a46 0xb0400d87c30f36) (w 0xddc09c826104e6 0x4c0b381db086a 0x160c02983c70242 0x16424785230d1a)) (q (w 0x13840bb81cb0946 0xa1200dc0010616 0x1fc02882450166 0xacc07d81fb1162) (w 0x14625f84c1070a 0x1582029c42f0abd 0x19f41be84a90a62 0x4664f9885280b3))))))) (q (q (q (q (q (q (w 0x1fc25483f50abd 0x9d408c855c80ff 0x121c42d4121848e 0x1fc09041778ac2) (w 0x148c34188710166 0xda438f855e80ff 0xa8403f803307e2 0xc9c0bb855d0a86)) (q (w 0x124c0288059002a 0x13041c2850b0956 0x148c3418871097e 0x138400d850900a6) (w 0x19c2028c0010616 0x3400b81711166 0x157c24384150fe6 0x282c0ea82e900a6))) (q (q (w 0x138407d83a303f6 0x6c41234059891e 0x2c41e6865080ff 0x9f403f80f28163) (w 0x4441fc84a880ff 0xf6c05b807f008a 0x157c2988415086a 0x2c402988f90ac2)) (q (w 0x10d407081d0808b 0xd4435b85610abe 0xa84022801502ce 0xfb402c84a50a86) (w 0x142c2558051091e 0x225425f84c1070a 0x1a04362868310e2 0x6c28480530a46)))) (q (q (q (w 0x6e000830b09c2 0x1ca022c4e10abd 0x2012028c2e708a6 0x202a029c8530e0e) (w 0x107c235820d020e 0xcd42df831f0962 0x1b943da84a501ee 0x210449787550e42)) (q (w 0x18d202cc7df0f86 0x165420f813d0c62 0x1c8c0e089f7134e 0xd54247878104da) (w 0x210409c82c100b2 0x1f0c49783c711f2 0x1d543ef87a70fca 0x160c02986e50e42))) (q (q (w 0x21c440a86c50c9a 0x1a04345868d112a 0x255c29186830d12 0x1fe00d80010ad6) (w 0x1e042bd81c10b2d 0x123c11b82390676 0x102c02c886507b2 0x1e9c3f287c30642)) (q (w 0x25fc37287210fbe 0x1b14326805311f2 0x1a2c44a8871102a 0x148c34186890d02) (w 0x15ac03f8415085e 0x1fe00d89570002 0x2c627782ed0681 0x1582079c55f0272))))) (q (q (q (q (w 0x44c1a084ef05d6 0x1c8c0e08487134e 0x123c420855d0f02 0x1f0c1e388f900b2) (w 0x1d543ef87a70fca 0x1b1402986e50e42 0x1a0444a8871102a 0x429186830d12)) (q (w 0x1fe00d807f12ae 0x19c2079c48701e5 0x3400880171176 0x13342778171001e) (w 0x1e7445987988243 0x1acc0d641778f42 0x403f81818b76 0x11ac127886480ff))) (q (q (w 0x173424b846a835b 0x1ef439e8597066a 0x8418f810903d2 0x248c198865f0aea) (w 0x23e402c81b18622 0xf1c45581cb8fde 0x225443888150d8a 0x148c34186890d02)) (q (w 0x4dc2b5801b12ae 0x736000807f0a06 0xda402f83b1072d 0x3b40b483b90166) (w 0x4e4500828501d6 0xf3c1e680df048a 0x248c19882a102ba 0x4dc28480e30a1a)))) (q (q (q (w 0x225424780010a06 0x102c2cb40e390e2 0x69419d87f5060a 0x1e04133817908d6) (w 0x1f0c3e783210f2a 0x1b9439087550fbe 0x140c09b856b01c6 0x21e43418895091e)) (q (w 0x22ac0008689102a 0x255c0e68523078e 0x42b5807f0036 0x6c4050829a81c7) (w 0x248c3f788f90542 0x28402c88f88143 0x22544ab849307ce 0x1a2440a868310e2))) (q (q (w 0x16629186810d8a 0x189c24d83a50939 0x7a414c88fb037a 0x841c482a10212) (w 0xc4449184ad0662 0x165445683a08143 0x9b4391884112fa 0xc843c0840b07b6)) (q (w 0x1c843ef87c30f9e 0x123c45580a10dca 0x19342c1897f00b2 0x21c433288150d8a) (w 0x1a04345868d112a 0x156c29186830d12 0x10542198435085e 0x41f9856b01c6)))))) (q (q (q (q (q (w 0x1fc143801b12ae 0xcd421e895080b3 0x1efc3d887cb06ca 0x4842af40e38fb6) (w 0x205409c82e9090e 0xf1c03f85230d12 0x4e2075c00100b2 0x1b7c31d40ed85ca)) (q (w 0x199c0e5412185ca 0x3ac21984350242 0x21c444a807f12ae 0x1b1407188150d06) (w 0x148c34486230d02 0x6c0008059078e 0x6c33588aa81c7 0x2802075c00100fe))) (q (q (w 0xf3424381390772 0x27dc1d04139879e 0x210426685650582 0x9b4391897d1216) (w 0x1f7c3c083210f2a 0x23e437287210eaa 0x1a2440a8683112a 0x1a342c186810d8a)) (q (w 0xf1c14381390a46 0x255c335800101da 0x402c807f0036 0x3b607580e3091e) (w 0x1fcc1dc83cf1401 0x10d421983f30142 0x2104062880a8273 0xf6c205872312fa)))) (q (q (q (w 0x1f0c3c083210f2a 0x23e437287210fbe 0x10544bf813912fe 0x3b421984350242) (w 0x1934071848f01d6 0x21c433288150d8a 0x1a24340868b112a 0x6c4ab85230d06)) (q (w 0x1fc02c8667078e 0x7bc39c401b8002 0xcec2d340598e92 0x38e277856080ff) (w 0x11200dc01b10f9 0x60400d40458ad6 0x199405040018002 0x2ea00dc89510e2))) (q (q (w 0x25e43c440a185ce 0x1ef205dc79b0d36 0x205c49940eb8812 0x1e52076c3350be2) (w 0x2802090c7a70d42 0x15e209cc00d001e 0xbb409c41698462 0x2c42b14139868a)) (q (w 0x179411881a68163 0xe2a0c0c58702e2 0x4540e341a78712 0x45617b82f903fe) (w 0x1c20d8c2eb0acd 0x17c43be41c7815e 0x24220e5c7db0f22 0x1ef43d7878f095a))))) (q (q (q (q (w 0x1e240768774839b 0x16fc33c41d18f56 0x178428f88150bf2 0x1f6c0e687de83df) (w 0xefa0e6c9570f42 0x8c43ca878712aa 0x255c0f7885303a2 0x73626688f9039a)) (q (w 0x122c0e6813901e5 0x158c24383c7091a 0x42b6855f09de 0x1e04076879481e7) (w 0x1f12076c7a70f6a 0x96209cc7bf099e 0x118a0e6c64302de 0x1efc3e28139095a))) (q (q (w 0x3cc20487c30f36 0x7ee1e388f883df 0x8d4352869f1176 0x1f943da88cd1076) (w 0x3cc24587fb03de 0x1cda079c8ff0002 0x214c3b982c91182 0x424583c703df)) (q (w 0x7be24581ee83ff 0x35a123c155006d 0x23043e740d7883a 0x122c3da88cd078e) (w 0x232c3fd81ff0002 0x3ce47f800101e6 0x7320ffc15d124d 0x1eda0e6c87b016e)))) (q (q (q (w 0x1b1a127c7c5063e 0x26cc3e5425d8ade 0x412e80f2850b 0x1ee406b876281e7) (w 0x35e3e187c50eea 0x26f214bc2970ed5 0x1dd43b180bb1116 0x2ee3e187c50986)) (q (w 0x27604e810b0169 0xd6422a84cd0759 0x1784408831f1176 0x91c1bb40b5888a) (w 0x42e1e783cd0a66 0xbec1e080670451 0x1d8c0ce81410886 0x1b041aa83eb01ae))) (q (q (w 0x193435288770592 0x1c6c35585830d52 0x179c3e288f9083a 0x1cf402786330b36) (w 0x12e429d80678d9a 0x1f1420e82a70892 0x23e4204840f081a 0x168a06bc0f310a6)) (q (w 0xa8c0898291037e 0x171c2cb82f1012e 0x20e42be857b043a 0xcec19e879510f6) (w 0x8dc11c840b016e 0x101c05c83d90462 0x1a8c43b85e90bf6 0x2334222871b0d4a)))))))) (q (q (q (q (q (q (q (w 0x1f0c3f687cf0e96 0x1e9c37287210eaa 0x23fc1e383f301ae 0x112425c806681af) (w 0xa9c20e840f081a 0x2ea033c79b0f72 0xa0442980bb8812 0x44e130827704fe)) (q (w 0x17a411882770f29 0x1d2c222871b0d4a 0x23fc08987a70fda 0x2ea06bc3c701ae) (w 0x98413b827f0502 0x44e41587be8177 0x8a6118811d0ebd 0x8a43c2890b0ee1))) (q (q (w 0x1a7434f858310ca 0x255c02986990d26 0x9dc13f828111fe 0x98416084cd1196) (w 0x158c41380f30a6e 0xa0a123c0d70ada 0x17e405a880f0be2 0x8c42f0851f102a)) (q (w 0x1f0c05887cf0f2a 0x255c12387a70fbe 0x14dc13082c11196 0x121c41380f3078e) (w 0x2c606b856d0ac6 0x2d611882650ae5 0x1e243b1811d1116 0x1e243b182650f72)))) (q (q (q (w 0x11340e540d78986 0x2c208ec5f30bd2 0x107448240b184ba 0x13440be84668397) (w 0xa0e20e82bc848f 0xae616884d90ab1 0xaf6041808505fd 0xb1e163813d0851)) (q (w 0x542178c38313f9 0xa1c35f41518706 0x14627c805085ff 0x1c8a188c4810c81) (w 0x13f40694321889a 0xc9e19e889281a7 0x4ea005c5dd0015 0xfc1d0413b92fe))) (q (q (w 0x34e17580d2865f 0x14d2085c3c70215 0x1a1a199c48b07d6 0x49c2974339801e) (w 0x12444bb843b0262 0x38a093c3eb0086 0x4419c40e38ada 0xe542894339801a)) (q (w 0x1c6c3db43458a32 0x19d42f686a31166 0xb0c1ab43518bd6 0x35c19981d086b3) (w 0x15b4071886305d6 0x10d421983390f72 0x9743e141d18162 0x7bc29d41d183a2))))) (q (q (q (q (w 0x1f0c3e280670176 0x472033c1d104ba 0x160c07182c10452 0x1a64349869d0302) (w 0x8c41ac40bb80a6 0x1b943aa87210f2a 0x8a205dc0bb0f9e 0x1a6434e85e90b06)) (q (w 0x8c41ab411d93e6 0x1b943aa87210f2a 0x144c255811d0f9e 0x158416082ef042a) (w 0x14dc13080bb09c2 0x2ee2b683330916 0x2ec20480ed0f9d 0x3b617580e28177))) (q (q (w 0x3b41b880bd1071 0x10cc20a88630176 0x9742b680b1086a 0x1fb414b87948177) (w 0x197a076c4090f9e 0x47639b83510462 0x1f3c3f688c10f69 0x17c208ec2ff023a)) (q (w 0x1e543c0871b11e6 0x47409384090fda 0x1ab2076c41501da 0x21c40cb89f3035e) (w 0xf6c04d863f02aa 0x2dc245853b07d6 0x1fbc19a81cc8137 0x277413b87370136)))) (q (q (q (w 0x23405c409b90f6 0x26c3e787ed119a 0x4c41b883af076e 0x1054076887b016e) (w 0x2ec12e86f70a8a 0x238405a408d8162 0x234033409b8cae 0x23612e885280cf)) (q (w 0x974472406780ce 0x255a033c0670f7a 0x19a05dc5690d86 0x2ec47240ed888a) (w 0x171415186528177 0x112c4f5857b11f6 0xc2443d878f0186 0xf64203840b016e))) (q (q (w 0x1a8c43b85fb1366 0x1f842a2871b0d4a 0x1f243d080bb0dee 0x1c543de86d90e92) (w 0x10541f9806701da 0x2c639f80678162 0x1fa205dc1730b75 0x2c603380b107c6)) (q (w 0x99405a85b90011 0x4f417a40098282 0xa440ee81bf05f6 0x23ec2e282a3012e) (w 0x8e411b88090af6 0x1d4437084070cea 0xcec2fd87c10e3a 0x102c355858307e6)))))) (q (q (q (q (q (w 0x1a9443b83d91366 0x1f04164871b0d46 0x1f343f5873b0fba 0x1e943ee80b1088a) (w 0x8c430e406780ce 0xd0420483388163 0xfac245853a816b 0xf34417807481db)) (q (w 0xa2208ec37b09c6 0x20bc47b412785ce 0x5ce1bd84f702ab 0x74c028837d0951) (w 0xf3433d405189f2 0x65e07e81990303 0x14602880ff1415 0x110a0d7c2e9032d))) (q (q (w 0x27e419c41bf827a 0x8f42b68487024e 0x10d41748562839b 0x7be2ec87e483a3) (w 0x762114c33b089d 0x17dc26e41d983ea 0xdc449f85e483eb 0xf0c1b54289817a)) (q (w 0xa5e20487948523 0x14400783b9032d 0x1cc03880b485df 0x1caa08ec3cd023a) (w 0x4720e9c4e503a6 0xf3c290806704ba 0xa7402a8606823b 0x1cac271800f01fa)))) (q (q (q (w 0x47402ac1d503a6 0x11a208ec52100ce 0x23ec2cc862702a6 0x102c04c833b0b2e) (w 0x21dc33289b307b2 0x12c425786a50d46 0x20ec1938553107a 0x1fb43a587550fca)) (q (w 0x74e4ab84090dca 0x26419d81530475 0x19944d983d90936 0x72c35286a310ee) (w 0x1c843f2883b107a 0x102437287ed0e96 0x15b411dc1d312ae 0x47412e824904f6))) (q (q (w 0xfcc2908067050e 0x1fa13dc25d11fe 0x1a8c43b83d90816 0x20f425884af0d4a) (w 0x1d5439087e51192 0x102437287ed0e96 0xc14315407f83a6 0xf6424c833b06ea)) (q (w 0x1a8c43b8665080e 0x20ec193883d0d4a 0x1c843f287951192 0x102437287ed0e96) (w 0xfcc03fc95700fe 0x9ec2908067050e 0x97447f825d023a 0x9ee2b6886283a7))))) (q (q (q (q (w 0x185c0ae817508b5 0x44c15085970e9e 0x199445d85430052 0x103c32a869f10e2) (w 0x12b435286a3081a 0x4e43df87c30336 0x1ef4366873d0f8a 0x4744ab827b03a6)) (q (w 0xfcc11d402984ba 0x19c14388ff0492 0x44e12e811d0a42 0xfcc089807f11fd) (w 0x4742908067050e 0x10241a0407f84ba 0x8f42b6848703a2 0x974290806700fe))) (q (q (w 0x9dc02686a280ff 0x7343e288190396 0x1fc3de87bf0f86 0x19c08e825d0052) (w 0x97447c40298a42 0x60400b40298052 0x1b2c482407f85de 0x4764ba81f28227)) (q (w 0xa2068c0d111b9 0x73c2ab4029878e 0x8ac0dc41398856 0x150c25688aa82eb) (w 0x4e642c81388303 0x61e11581870371 0x1b7438c874d1015 0x6e632f87948337)))) (q (q (q (w 0xfea0e6c3cd00e5 0x73e30382930722 0x11e20e9c44d0935 0x11ca115c475076a) (w 0x191210fc479043e 0x11d40c781590426 0xdc01c8478831f 0xa423f83cd006f)) (q (w 0x3b41bb4039879e 0x3640a2813481db 0x2774076828101b3 0x16e02d8314826b) (w 0x56423c834f026a 0x137c07e829f02ae 0x54475818f001e 0xf3c014847f0072))) (q (q (w 0x1e5435783d8826b 0x1e220a2c74b0f9e 0x216420487b91192 0x1fec0a281810d26) (w 0x6444ae82a10656 0x11cc1a4807508a6 0x11fc09a84e90456 0xf1c35d83cf0052)) (q (w 0x3841c78474826b 0xf3c01b4213843e 0x13cc417421f879a 0x15401c423b86f6) (w 0x23ec19b880880ab 0x30c1128227065e 0x102c1ec826305ee 0x1f0c3ca87810172))))))) (q (q (q (q (q (q (w 0x1f3c37287550e42 0x21c42c181810e96 0x1a9435186ab10ee 0xe04113c7fb0aaa) (w 0x56414e82a10c0e 0x11cc4168479099a 0xa4e0a3847f050e 0x4c13f816701d9)) (q (w 0x55c02d88bc81db 0x89a02dc013053a 0xa840a38475099a 0x51c2388514828f) (w 0x73c1c083c30286 0x3b402d86070562 0x3f41e38293069e 0xb0414382130eb6))) (q (q (w 0x23ac00a86bb026a 0x154014847f0072 0x1e4336822a80ab 0x4d401c88eb00aa) (w 0xa7a01cc02908fe 0x110401c405583b2 0x16e1e383cf079a 0x3b61d983b708e5)) (q (w 0x51209ac2cf0f29 0x154c35188710302 0x1f9c33187ec828b 0x133423c832b028a) (w 0x18dc15081bd02b2 0x16b414f8199031e 0x10c407e81330262 0x3b402d88eb001e)))) (q (q (q (w 0x1054014847f0d76 0x1dc02a40398072 0x13ec1a4847280ab 0x3b6173851a80b7) (w 0x13f4039834308e5 0x4ce14086968263 0x3c1a784fd0ff9 0x139c3224145802a)) (q (w 0x11fc2b6823d090e 0x1520a3c0390052 0x74202ac0fd05d2 0xe601c81470ada) (w 0x19720a3c4f50951 0x10d400841578626 0x12b43f4418f8866 0x8644f341cf8fc6))) (q (q (w 0x128a0a3c1470dce 0x38410b89e70a12 0x51c1be834f004e 0x21341af414789e2) (w 0x148c00d868283a3 0x1f3c0f787b483b3 0x5ac0dd41ef8fbe 0x6bc1cf416b845a)) (q (w 0x260048768835f 0x61a0ddc2eb08f9 0x6320c3c2790086 0x25fc00d418d85d6) (w 0x85e24080008037 0x159a0dac0430369 0x62c18e422785d2 0x1ec1098946847b))))) (q (q (q (q (w 0x58447e429380ee 0x10d40a2871282c3 0x1f0a158c42f0866 0xbbe3e087bf13fe) (w 0x14a17dc87300a5 0xf6447c430591e2 0x4c2184c6810d8a 0xac410b88eb079e)) (q (w 0x1e6c06b87c28263 0x213c0ec87c281af 0x1f0410bc73d0f7e 0xb9c1f1813107e6) (w 0x1b1420480f68563 0x105407bc5230d02 0xac41f1842f0262 0xac61f182b108da))) (q (q (w 0x1ee43de80f10f55 0xf8c158806701ee 0x3c620a842f0262 0x58207bc33b1011) (w 0x1fe417a85950962 0x31619e80c3018a 0x5bc0d2813b0ed5 0x97c3c0826104ea)) (q (w 0x3143ca81bb04b6 0x1f7c205833d125e 0x2dc4ab81fd0fca 0x31400d88aa818b) (w 0xf641ed89cd12fe 0x21e4362864d10de 0x1a04345889510be 0x85c4ab86830d12)))) (q (q (q (w 0x10541f9852305ce 0x28407883550262 0x1f3c22681d88037 0x6c3e487410f96) (w 0xb9c098842f07e6 0x6e050887d0142 0xf6411c823701ed 0x12d425988fb0cea)) (q (w 0x21c4362840f13e6 0x1d8a050c6830d02 0x9bc3c48775030e 0x284293852b04da) (w 0x213c3de879b0f86 0x1b3439e87090f7e 0x2fc13a876a8143 0x8dc17582f504b6))) (q (q (w 0x2dc0fe87a70242 0x113433a84090132 0x1f92062c85f10de 0xf6c4bf80c50812) (w 0xc24362864d11fe 0x148c34186810d16 0x420a83e30142 0x10bc00d806701e2)) (q (w 0xf8c47c401b8262 0x23a200dc42f0036 0x228c23d834506c6 0x15b423f821d042a) (w 0x13bc00d802901c6 0x99c4bc401b8866 0x3164f9879a8143 0x1054078c3090a45)))))) (q (q (q (q (q (w 0x2440e640f7885e 0x586185801a8277 0x4520c3c1690371 0xa3c4bc814f1376) (w 0x1b142c181e1051a 0x1a3443885fb1006 0x8c424f86830d02 0xa9c26182670a56)) (q (w 0x1ee43e1879b0f12 0x21bc4bf8186822b 0x1a2c42f88030c9a 0xcec29186830d02) (w 0x23fc0788031067a 0x125408a88f910a6 0x9b4163802481e3 0x1a1c048836d0eea))) (q (q (w 0x103425583cd03b6 0x21e440a840f13e6 0xcf419d889510e2 0x148c07b86830d12) (w 0x1ef43e1879b054e 0x1b3439e87090f72 0x19c07882eb086a 0x1054217801b00a2)) (q (w 0x19a4005409187e6 0x9b40b78407034a 0x12541b6878104be 0x4ec2058409016e) (w 0x6344bf886f05d6 0xc419d83db016e 0x217c43c86c50c9a 0x1a043458309112a)))) (q (q (q (w 0x24447f86830d12 0x19c0b083f301e2 0x10bc00d80510262 0x1440338523082a) (w 0x23e421781310036 0xf5a005c42f02c2 0x84c01384a9090a 0x10cc217821d0432)) (q (w 0x38c01484f9086a 0x1692005c00b0036 0xf8c471401b805a 0x2c007818f001a) (w 0xa2a005c4350866 0x14615182f703ba 0x2054401822902d1 0x99c29686890d02))) (q (q (w 0x2c277881c8123 0x14c080812081c7 0x3de341868110e2 0x1ec14980dd028d) (w 0x37628d821d00ee 0x37407b852310f9 0x2c28d80ed05d6 0x27ea06ec0e307aa)) (q (w 0x7a447e40ed883e 0x21bc08488fb03da 0x486291868310be 0xb9c00584ef0acd) (w 0x4ee13385e28263 0x1e2426182a701e2 0x21c427781b100a6 0x1f0c3cd85230d06))))) (q (q (q (q (w 0x4c41ea80e307e6 0x148a0a3c0dd0016 0x7d404840f781ee 0x1e9c3ca841b083e) (w 0x10243aa86e50e42 0x3dc24a80f111fe 0xfcc0a384ef0362 0xf5407181fd0a9e)) (q (w 0x24606e800b0262 0x21f2028c09700a1 0x7ea048c0e30122 0x512048c09101c6) (w 0x1ec3898475090a 0x87401484fd00ee 0x2c04880290a36 0xc7c46d407b878e))) (q (q (w 0x25e0c2822a8123 0x71424e40dd91ee 0x1b411282f681c7 0x1b8c38640f1865e) (w 0x1c32098c031005a 0x516018802d07ba 0x110a067c0cf01dd 0x1b1420f83db022e)) (q (w 0x3be345864d0d02 0x3ba04fc33d013d 0x1a04362841f025a 0x45c19089a6822f) (w 0x7044fb804f0c66 0x160c344881504da 0x1a0c44a892f0d1a 0x82424e412d8a46)))) (q (q (q (w 0x18b417880ed1056 0xaac2068595009e 0xbbc25684470dfe 0x1c2439e86cd07e6) (w 0x51e1cc87bf0f86 0x1a0444a86650d8a 0x99c295849f0d06 0xb043e18789024e)) (q (w 0x58600584e70ace 0x5a618f83110f69 0x173c11980f102c9 0xabc17b40f18b36) (w 0x1fe42ff80f10406 0x1bfc0f589970afe 0xe644fb8169070e 0xd0413380ed125e))) (q (q (w 0xb043aa81010f2a 0x1a043628803112a 0x217c437868d0b06 0x1ec20485230d06) (w 0x139c2b382e9050e 0x4c445581610016 0x3dc1f188f907c6 0x4240a340f187c6)) (q (w 0xfcc10b82ef024e 0x1a0c332889504ce 0x1e2429586810d8a 0x7bc0da8780828f) (w 0x158c26685071216 0x4740ac80d90ace 0x4c14d829f0566 0xd0402a80fd05d2))))))))) (q (q (q (q (q (q (q (q (w 0x4e4ab807b0016 0xcbc0f184b111f9 0x159c16089f705ee 0x167c090801309da) (w 0x27c076892f048e 0xa1c00587550fca 0x205444a88e512ae 0x21bc34685830d12)) (q (w 0x1b140a2868310be 0x102413385270d02 0xf8c0008147052e 0x3dc1f188f901e2) (w 0x10240f7400187c6 0xcc3448319102a 0x85c13082730a4e 0x564067808f07e2))) (q (q (w 0x3f400a829f06a6 0x139c276828900aa 0xb9426685630a06 0x1ec00583f3026e) (w 0x4e000824907c6 0xf8c00983050f85 0xcb401e80aa802b 0xf4c2cb80190b5e)) (q (w 0xc7c0e08239020e 0x1e0448e8675080e 0x120424187ef0202 0x1a0c344885f0c46) (w 0x1c8437287550a46 0xd2019c7e50f4e 0x1dac3c088a7012e 0x3ba01ac26f04da)))) (q (q (q (w 0x89428a87f90776 0x12ac05589c70446 0x16bc18d86ff07a6 0x265c47d85970292) (w 0x102c06e87810382 0x1fd411c8237080e 0x1c8437287550202 0xe6416087e50f4e)) (q (w 0x217c44a86810d12 0x149c34685830d06 0xbb41a0805b006a 0x1ec00584e70ace) (w 0xf8c00980010066 0xf8c0098305002a 0xcc18287ce8067 0xd9a019c01307c6))) (q (q (w 0x1f7c22681ef1142 0x5bc23340358fca 0xd4187881304be 0x1a2440a80cf07e2) (w 0x13343ef87e501e6 0xbb42b185670a0a 0x401980130682 0xd6005807b07c6)) (q (w 0xd42c580cf0ed5 0x403d834105da 0x1344412400187c6 0x18b43fc82f10386) (w 0xd618d80050aee 0xd40028633022d 0xd634186650636 0xdbc1c384b113b5))))) (q (q (q (q (w 0x1b943aa812d006a 0x8dc11c88950e42 0x102c22686830cea 0xe643f287df080e) (w 0x427685670582 0xcc3e780130f4e 0x2c1f983e3002a 0xf8c17d40018a46)) (q (w 0x21f429180010026 0x8ec47b400187c6 0x251c27882e901d2 0xce41bd81548027) (w 0x56005807b044e 0x13dc09381970671 0x153200ac07b002a 0x159c005861b097a))) (q (q (w 0x193a019c00b0002 0xd60b880fd0332 0x181422281c91041 0x44007809f01da) (w 0x217c43785e5001a 0xd40cb80558452 0xd6005807b0026 0xd4174805502e1)) (q (w 0x1a2434088150d8a 0x1ec00985230d06 0x13dc26680150016 0xfea009c0010066) (w 0x804144837901fa 0x5612482e50236 0x540b9801300fd 0x4e000807b0016)))) (q (q (q (w 0x65c03d811b0169 0x2d200ac0130002 0x54174801300f6 0x6ba009c00102e6) (w 0x403d801302e6 0x400580448027 0x13c417680e8802b 0x2a441f4033928e)) (q (w 0x1e425483cf00ae 0x65201ac37b09ee 0xd3c251802702b2 0x13c424084830a12) (w 0x200c05081b8804f 0x71c4af40458d02 0x22fc1308329030a 0x5bc42980450a4e))) (q (q (w 0x9c4cc8475069e 0xb041e6812f024a 0x251c27880e90abe 0x4c000807b0016) (w 0xa9c09d4027802a 0x4543cd87890986 0x1444d340458f86 0x94c0be87f90b42)) (q (w 0xb0c2d4803f13ee 0x51404f80ed0462 0x1b142c1886f0372 0x1a3442f85fb1006) (w 0x14629386830d02 0x214c02882670371 0x9c47c88ff008a 0x4c000849507e6)))))) (q (q (q (q (q (w 0x13842b34027802a 0x11417680b4808b 0x1ec0008027002a 0x403d80350016) (w 0x2cc00440158026 0xb4c1548111014a 0x1f344368379000e 0x4ac09284f10f4a)) (q (w 0xcc3c98947073e 0x19c3e0807b08da 0x4009800b002a 0x1ec0008013006a) (w 0x21242b68001878e 0x600080290016 0x2626086d70a25 0x1f62005c2650ed1))) (q (q (w 0xb144e3401387fa 0x62c1894015844a 0xff43eb40278cba 0x148c42a88b68067) (w 0xce01987c2806b 0x19d2022c1ff07a5 0x3e4019405188a2 0x15610d805e8067)) (q (w 0x1e3202bc2ff12f1 0xc7c3da405b859e 0x1f5c25687d280bf 0x1ee38b87ec80cf) (w 0x1fe4bc867704a9 0x95a047c9550f29 0x104204bc86105fe 0x1e1c3ca808f063e)))) (q (q (q (w 0x1892050c7890f22 0x1f9c3d4807b0462 0x13340ef40a9849e 0x1a9403f816f08f6) (w 0x8c428f85e90bf2 0x182c3ca407f812e 0x243c30f835a816b 0x1f0c3e7805f007a)) (q (w 0x1ed43b587810f2a 0x17e05a80a0807b 0xf606b84090079 0x9a43b3844700fd) (w 0x107445786a510ee 0xcac4cc805f0152 0x98447c8097007a 0x11fc1f78a111396))) (q (q (w 0x40405887a6807b 0xcac4cc805f00a6 0x1a8c43b887107b2 0x25c20e88af0d4a) (w 0xa042f787fb11f2 0x6e201ec47f007a 0x22bc35288770cae 0x25c47c8393083a)) (q (w 0x10243b5405f81ae 0xf409980d700be 0x231c3c5403d84ba 0xe435d803280bf) (w 0xf601983c7007a 0x42b680bb0065 0x1fc12e803c80ff 0x1dac3a5809a807b))))) (q (q (q (q (w 0x23e406b88530812 0xf413d827f0bde 0x1fc01c803280ff 0x6e401e827f0bde) (w 0xe601e827f0bde 0xf3c01b81850d09 0xe40998033079a 0xf413f85ef08fe)) (q (w 0xdc1e38032806f 0xde01e827f0bde 0x9dc2f7810b0065 0x6443424039806e) (w 0x4cc01ec3cd043e 0x230c019803907d2 0xdc13b85ef08fe 0x6441898258806f))) (q (q (w 0x1e5c000878c8073 0x1d6203fc41d082e 0x18a204dc7450002 0x1a1a00bc017078e) (w 0x44007800d07fa 0x18a401b80288143 0x44007800d0142 0x1bbc000860c8143)) (q (w 0x284291839e8153 0x107420c80168143 0x155c48b867e802f 0x341b880bd118e) (w 0x1a0442c8011001e 0x44007800d002e 0x4434380a90142 0x1522006c00f001a)))) (q (q (q (w 0xff43e2400f8576 0x5e1fe87bc8023 0x155a050c2ed0019 0x32054c553041e) (w 0x3205ac439086e 0x2ee17582ed047a 0x2f62bb830307a5 0x1e2a06bc2751319)) (q (w 0x3206cc79d0462 0x274a06ec4eb09d2 0x1e5a074c18b0906 0x1cc00640ed84ce) (w 0xf34038c07100ea 0xb5c2aa4073879e 0x75414e407589b2 0xa6409582f281df))) (q (q (w 0xa400940f1853a 0x1c2009c7c5006e 0x32079c3cb0792 0x2b207bc4e309ca) (w 0x2b607280e70126 0x62c241827302ad 0x2cc13a82408217 0x446256877c8167)) (q (w 0x45642d834d11cd 0x1e2a08bc34b08e5 0x5043b5407f80fe 0x47609a87ec8237) (w 0x1c2070c2ed01c1 0x2bc03840ff81fe 0x2be26f83e080e3 0x15a01ec3c70079))))))) (q (q (q (q (q (q (w 0x14fc02940578492 0x46629f811880a7 0x208a090c2d10aa9 0x8142cf412583ce) (w 0x108c0df41278756 0x4be21383c4825b 0x4ce45c84d71419 0x4d6014840300cd)) (q (w 0x9b40e780370f7e 0xca088c111095a 0x73c01b81378052 0x4443c0826d0277) (w 0x51e25687be8223 0x66a0aac4ad0f95 0x6020abc4ad0972 0x149c34188710a82))) (q (q (w 0x1fc407941598a7e 0x146119805082c3 0x73a0b4c4ad0fb5 0xffc0334171806e) (w 0x5f603d81738002 0x1ec266891b039d 0x60601b853f09ce 0x223c033c3c700cd)) (q (w 0x73c0c08155099a 0x14fc273807b006e 0x120c0c5847a8303 0x61e47380f2830b) (w 0x5ca0c6c63701e5 0x60401141738a7e 0xdc0ac81ce8303 0x44629f81810222)))) (q (q (q (w 0x23241ff806702a9 0x1a0442c817300f6 0x14fc088808f0a56 0x5a4033c53f02e2) (w 0x11ac106846480f7 0x1b4c2078156811f 0x216422e84b700d6 0x5f403d85230d02)) (q (w 0x19c09a407b8a7e 0x51c29f807b039e 0x167c375842480cf 0x137c251407b825e) (w 0x4d61e380f88223 0x11620a3c31f0dfd 0x11644a885f008a 0x1bca0aac0010065))) (q (q (w 0x407c40bb8176 0xb8c170800c81f3 0x9ac07241578532 0x8dc43241598282) (w 0x22642c441698896 0x26bc240873882e3 0x14a4341885f0e7a 0x221c15e4173814a)) (q (w 0x914150817d8a4a 0x26b40ae81730303 0x5ce292868910f2 0x5cc0c7c47f0ea1) (w 0x1d141fe873c82e7 0x63c1368172832b 0x24108814282e7 0x274a004c4a30a26))))) (q (q (q (q (w 0x1a2443c81ab02de 0xf40ca418f8a4a 0x14ec394873107d6 0xf6130826b04c6) (w 0x656292884b1359 0x9b40408173031d 0x5ce04280370ea2 0x6020c7c0e70e51)) (q (w 0xa8415e418184da 0xfc12583e4832f 0x65c11f82750e62 0x160c0d580e70e52) (w 0x1a2c34688791122 0x20c22385230d12 0x5cc0cd80850102 0x12c031804700c2))) (q (q (w 0x604052804900ca 0xdc3a8418184da 0xf20c0c181032f 0x9743aa403d88fe) (w 0x26b42eb88950662 0x18c02380610336 0xf402480650096 0xf60b9818102ba)) (q (w 0x6040ae826d0329 0x1cc201ec03d0ea2 0xff43a2417382f2 0xf4014c73d0052) (w 0x29413a818e82f3 0xa844488245047e 0x20c292817d0d16 0x5e43a8826d0102)))) (q (q (q (w 0x1d4413689ad02ba 0x1a2435a417d82f2 0x6060bc875110f2 0x6040d5817d02e5) (w 0x9c4042808104da 0x194023804b007a 0x1d4403080630092 0x192c221403d82f2)) (q (w 0x3ca0bcc41d02e7 0x9bc394826101a2 0xf439682670e62 0x5f40bc874082fb) (w 0x5ca0bcc083010e 0x26c0418087082e 0x207c019417382f2 0x22417580e10326))) (q (q (w 0x1ca40b9874101ae 0x5e43ac800104de 0x162044c2670e62 0x39202cc0891086) (w 0x16445380b71136 0xf439680810106 0x14a202cc7290112 0x204043831f03a2)) (q (w 0x22429340e18112 0xc0c0b2845882e7 0x186445b833f0006 0x16dc0b785cb1062) (w 0xf5406588670b6a 0x9c412486ed0d62 0xf439680b7114e 0x12403280470096)))))) (q (q (q (q (q (w 0x26a05bc06100c6 0x25fc20b8165883a 0x39405380b70e82 0x2054448864d01ce) (w 0x1a0c344868b112a 0x224040808302e6 0x5fc45b40a78e52 0x116419180030676)) (q (w 0x90c2e8861302ba 0x2b405285ab0b62 0x225440a889101ce 0x111434186890d16) (w 0x12c04180470a5a 0x22401e808100c6 0x1bcc2448312814b 0xf439682730316))) (q (q (w 0x39404980b682bb 0x225440a889101ce 0x1a0c344868b0e82 0x574138852d014a) (w 0x11c0248355014e 0x18c030804b0106 0x924044808100ca 0x1ca401e872d04e6)) (q (w 0x24c29c80ca807b 0x224407380e5015a 0x3841ea85290d16 0x11c01e873900b2) (w 0x22404080610106 0x59201ec7290492 0x35c39e874107fa 0x160c22182fd0582)))) (q (q (q (w 0x21c345868d0c9a 0x2240b980850106 0x221401f403d807a 0xf439882cf0112) (w 0x10540cf8754807b 0xbf4160897f07fe 0x1a2c346864d0b06 0x1d6404480850106)) (q (w 0xf60b9803d0136 0xa43a8403f832e 0x1f52014c03f007a 0x55c078403d84ba) (w 0x273a01fc07700f2 0xea42ab80a9049a 0x1b141ed80c310b2 0x111432140478052))) (q (q (w 0x126017802d0062 0x1c7401780310069 0x10641e38710806b 0x12409a870c8097) (w 0x1c72024c25d0e42 0x12401a40598a46 0x12613c80d0806b 0x1c52030c34702c1)) (q (w 0x1bd2031c035006e 0xff4388406582b2 0x18203bc7090002 0xc44da40618912) (w 0xb448c40318056 0x1a0440180770e4a 0x3740c3402f805e 0xb84171800d069a))))) (q (q (q (q (w 0x19203cc0350e2a 0x2244016807901ae 0xbc37e802b0d16 0xb2402585568057) (w 0xac380868110b2 0x1c7429280770e4a 0x18c38e826d00c6 0xae031871d0262)) (q (w 0x162016c0dd0de1 0xc4382402f80c6 0x188c362814500c2 0xd438a86890d02) (w 0xbc01586f90e12 0xbe0f98a148057 0x23ea018c3bd0f49 0xa42cb40358052))) (q (q (w 0x13e014804e8097 0x1a202cc0290b35 0x1602031c02b0052 0x167a032c02b0052) (w 0x168a034c0290056 0x1fe203bc02b0052 0x202203cc02b0052 0xac2bd40818056)) (q (w 0x216015857c8107 0x265a002c02b0009 0xa417a40878052 0x26e01481a08113) (w 0x96014802b0049 0x6601580290031 0x1baa036c02900d9 0x191a052c02b0052)))) (q (q (q (w 0x522053c0290056 0xa433440ad8056 0x6e014801a816f 0x30e0158029134d) (w 0x2792065c02913b5 0x2f2068c02b0052 0xac09240bd8056 0xac09340e18052)) (q (w 0xa403d40e78052 0xac02340298056 0x11e03480348057 0xf7203dc0810069) (w 0x43ea40f1835a 0x4963e6873b082e 0x49e3f5865b0fc1 0x1b2098c6090f3d))) (q (q (w 0x28209ac2fd03ca 0x1b1407840a185d6 0x174c0bf40f1906e 0xf4019407780ee) (w 0x103c023403d8a42 0x11e2108423081a 0x51601e85230fa9 0x3d615580f50d29)) (q (w 0x6a0a4c2470111 0x1a40b641578126 0xfcc0194159873a 0x56e0c1815a82bb) (w 0x3ca0b0c04901e5 0x2840c64115822a 0x159a06ac4fb01aa 0x2d206ac0d5022a)))))))) (q (q (q (q (q (q (w 0x7c428b40b581a6 0x24c12940d38946 0x456041862a8127 0x5961ef891303f1) (w 0xb3c43485e3118d 0xecc050416d84ce 0x253c2738875030a 0x5e6192881e82e7)) (q (w 0x111445b808f00ed 0x5f603182de80ef 0x6061e981070155 0x60e330823304a1) (w 0x3820c2c2cd00f1 0xf6a070c4450266 0x21d208fc11f0246 0xf8c01941238ad6))) (q (q (w 0x45608a83748267 0x61e09e811f05f1 0x12c06885af0301 0x4ce09987d88097) (w 0xb2443485e30e35 0x1e404387ba8303 0x160c4a282fd040a 0x149c340868d10b2)) (q (w 0x1b542118421087e 0x1f540c082a30592 0x4cc1648881007a 0x1520c0c03d0faa) (w 0x1f1a003c0070166 0x1a0442c871b01e6 0x1c6c3e380490a9e 0x1d940a2868110b2)))) (q (q (q (w 0x9b4137878d0ef2 0xf43ea818104ce 0x1e7a024c1330a9e 0xcc13a80490d9e) (w 0x324106825480ab 0x24a059c5b300d2 0x4144fa4093812a 0x2cc2d580930156)) (q (w 0x101c09a816c8127 0x160c463840b087e 0x14ac340868d10b2 0x12409986d50f76) (w 0x14fc01e87d504ce 0x1543c6805b0066 0x42415740558266 0xbe407381e50bfa))) (q (q (w 0x149c346858305fa 0xf43ea826f0a7e 0x81402340ab8282 0x1a34155858305fa) (w 0x4cc36a85270bc6 0x50401e87d504de 0x2cc05587d68167 0x1d9402485570aaa)) (q (w 0x2ae09986d300aa 0xba059c09d0481 0x1540598273013a 0x4c415a813300b6) (w 0xb04024879f10fe 0xd2017c8590156 0x1a4023840f138a 0x19342c1889d01ea))))) (q (q (q (q (w 0x1f5c293868b0d1a 0x1b4c05582d1005e 0x9bc09986d510b2 0x1d940a0803d0faa) (w 0x1d94137884700aa 0xbe01e87d500aa 0x5fc0a7800308d1 0x11e0d38034807b)) (q (w 0x1e92009c0130fd5 0xc5c1cb4049811a 0x16e12e813680ab 0x16a046c001005d) (w 0x2d406a4037806e 0x196032866e80b7 0xdc364800b0f25 0xcec04285b68017))) (q (q (w 0x132400c4085818e 0x418580328033 0x1b4c05480688003 0x2ae01b887c8067) (w 0x1064059c3c7005d 0x31e01b87dc816b 0x1f02064c0370ed1 0xdc3e640d5806e)) (q (w 0x3d601b87b281cf 0x1e4a082c0370ae1 0xdc3f14131806e 0x4de01b83f08267) (w 0x26aa0a2c0370dc1 0xdc018414f806e 0x49601b81248063 0x72093c037024d)))) (q (q (q (w 0xfec017401d806e 0x5b64288144806f 0x1a05dc4890175 0x7c065400784ea) (w 0x8601080d0803f 0xba065c56b02f1 0xde4017407380e6 0x5e61be802e81a3)) (q (w 0xba0bfc42d005d 0x3f401741818862 0x3ee07d802e81fb 0x5ca017c0ff005d) (w 0x147407840ff8ad6 0x113403e870e81e3 0x48e091815480fb 0x15ac065800f0285))) (q (q (w 0x48c05082eb01fe 0x232007c4ab02aa 0xf8c09d40a187fa 0x3fe03780488197) (w 0x1c6c091c0b30249 0x188413080448287 0x102c010854d0542 0x4c11b82390192)) (q (w 0x64406683da8043 0x9d4059807301ce 0x21dc2c181230042 0x50c35286a30d56) (w 0xc4009844707fa 0xcec03d4021850e 0x51407388b50816 0x4c16480c70166)))))) (q (q (q (q (w 0x8411b823907fa 0x25ec00940218266 0x6040bf800c80f7 0x84223807a801b) (w 0x12c409d80cb01aa 0x862558133095e 0x8400980b50249 0xc1c0d440218196)) (q (w 0x1844223882508d2 0x9cc0f9407b80f2 0x21fc04e8241048a 0x3fa04ec2b50c12) (w 0x86255813b0042 0xca040c3010101 0x20f2019c8590752 0x4a412f40c9824a))) (q (q (w 0x33626684a08197 0x128207fc34d08e5 0x4ac01b412982f2 0x4a423b802e8277) (w 0x344253402f81f6 0x126c26983748253 0xb2c0c24143893a 0x494133807e82ab)) (q (w 0x153c04b88d500ff 0x5e6136878282e7 0x9b43bb82830ee1 0xb04304809682ff) (w 0xbc07e80f68303 0x3f61058126805f 0x136a06bc0d70139 0x7cc36d406580ca)))) (q (q (q (w 0x27630486f3013a 0x61616080d70441 0x1ea2087c10f0a45 0xb6c053418b88de) (w 0x5f410780fc831b 0xcc01a40fd823e 0x115a019c41d0962 0x21c08fc4b11226)) (q (w 0x1a0c34688950b06 0x1b443dc817d8a4e 0x135403c8551083a 0x19620c7c4210846) (w 0xb720c8c07f0216 0x1554160887f01f6 0x149c0c7868110b2 0x5f20c7c41d0322))) (q (q (w 0x1e4164841d0da2 0x5f6211842109aa 0x5f403f80230cb1 0x201c087841d099a) (w 0x8e20e87b9031e 0x1754103897d0079 0x18c03d85db0c22 0x8d422e89450136)) (q (w 0x199440a885908ce 0x1a0c3448681112a 0x133c291885d10ae 0x1f2c4d280230e8e) (w 0x2cc2118421083a 0x238832 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2089195),(2,1842008533760098308),(3,1139522868193075353),(4,9445804952208749166760),(5,12215058489),(6,122609976328282),(7,140203236188269),(8,17046683739),(9,17046683768),(10,1441184319506030617),(11,15435874395),(12,6936816843473197728969946137067538),(13,23576045938027306682605586),(14,1053968765165699183),(15,2804103279580172009500),(16,15704457325),(17,1139539357109002335),(18,32705069070835729072779648942522450199650622390276),(19,1044962119492493481),(20,14353287334229856444462),(21,124826276771591381934391300),(22,1044962120633344158),(23,1062978717226328154),(24,102266796179507),(25,1022576859866369012605640736772),(26,1747438439814627332),(27,122059347935322),(28,1044962119492493475),(31,1144017671995867295),(32,145140367032329),(34,1878102206260617284),(35,14316276736544978731012),(36,12483231802),(37,56494644202893744343087038635035475972),(38,229260523446379),(39,1842014031989407748),(40,229255355490339),(41,208922914275453),(42,1062963875027697733),(43,11438125272444625674278),(44,1823999633479925764),(45,140203236450487),(46,9445804952206936760491),(47,14094276342698436444246),(48,127008023060649),(50,4095654622004349616158),(51,15704498285),(52,213860246470686),(53,210015244574799),(54,37479504587904174327562244),(55,16980476091),(56,106663500783765),(57,1327194),(58,1720444883556589615),(59,886396200846194710691126198302),(60,215509513912350),(62,108210667253658274253701167),(63,117659958763577),(64,1752007459712679940),(65,1787965338231652356),(66,17115575191170116890565914038259302404),(67,216059739471876),(68,255041944849009797557095907332),(69,1720571878760570927),(70,2089050),(71,1612345298024710191),(72,66526158331924),(73,435612939495198313991628153483903323275285),(75,139650460467263),(78,9335092937277178339511),(79,188023401275471),(80,2089045),(81,1004420377399976102),(82,1751970081485447198),(83,115457101723629448165965854),(84,210015244501039),(85,2064504),(86,124835942883488859645296644),(87,129208120066204),(88,572011035054530615),(89,1761370),(90,14429446239),(91,37480722275684917994291204),(92,12618716999275512823830),(93,1148544912062865577),(94,973123632709242406347768741892),(97,3136297798593279148036),(98,1711470121371664468),(99,15436021862),(100,7895778486678243303474),(101,855784545655709851),(102,129758144315503),(103,104465886863513),(104,129206375243866),(105,77380034168494071563534504),(106,983124),(107,1139528915976937655),(108,963872587053187123),(110,16040911006),(111,1711563583819587691),(112,69293758047160790948467845551450456068),(113,60153611234756722313895573175625154594),(115,14362280022),(116,129208119910569),(117,15436062822),(118,1144014369366941753),(119,1058449279075770522),(120,15237474523479162675251),(121,1761442),(122,13422755912),(123,16040943774),(124,2089085),(125,102814874558554),(126,56829649121334983535603005936317694006),(127,1071984270166909135),(128,138554169589859),(129,66524614721561),(130,17249059068),(131,66526158290973),(133,15503646889),(134,544987237797380152),(136,129758144553130),(137,4685954936513512529942),(138,222852783929093840212819329028),(139,1071984270166909123),(140,208919692550252),(141,138548666662945),(142,1144052856032034879),(143,107606204343848211021496365),(144,210015244632111),(145,8053842010),(146,14362280031),(147,9371981886635362418726),(148,1062978718434410586),(150,193522569969695),(151,210015244476447),(152,12214796342),(153,15704457322),(154,53171635038373114295630696966674153476),(155,14564376728),(156,15238064573652946378846),(157,999910180769751130),(161,60154260318906063223797990903155015722),(162,983045),(163,1603340848153141321),(164,59485123284244520890231058257175265284),(167,15704457315),(168,1486240109874995269),(170,215509514051639),(171,23576045938027306682605589),(172,115457101611025164501631006),(173,8670811988390464225443),(174,2064475),(175,8781695141206379839646),(176,118209782292633),(178,11806461199358034903085),(180,27716444195),(181,1044936280230928520),(182,6912671749),(184,4464472393944639283225),(185,7896044233142460948537),(186,8560118008751278309512),(187,103371644043204984734203962),(188,1144006672785547321),(191,7896044225445879554105),(192,1144053405788225599),(193,107605835413450544845873187),(194,76473192135228524115869759),(195,12619014146130874662943),(197,76773652301844452626333751),(198,63476924660175675225109633277454860318),(209,229254751510547),(211,23891558477),(217,1441182670104338464),(219,8560329682881567023240),(220,16912924726),(224,1914088669464338473),(229,1720444883825385559),(233,13355938164705535516714),(249,11476992165),(251,30830375736082308503060484),(252,66527702081572),(279,114912791199944),(295,139651399532613),(322,12618626906386405867542),(328,8560212598639050653832),(330,14094366414690983952478),(347,1062962225558921412),(348,1720444883556876335),(351,138552223965370),(362,9334894740954382245961),(364,210015244214303),(376,1486237360290619461),(390,68726389317673),(396,8560262138234951712904),(403,69825901289551),(404,100066833408057),(408,195721459228708),(432,16980476108),(439,195720318345284),(450,15906726044),(454,14027415752),(461,69827109281854),(468,227057674674255),(480,1513254010252525640),(497,2089213),(507,14094366441083222614110),(558,210015244574767),(564,7343049350197241128486661276581930),(605,210015244443679),(661,25233924151),(705,3547457),(709,25233924121),(710,69827109306423),(737,2785285),(750,23891640325),(756,28253634610),(760,1396172513293557801),(771,13691756731),(772,139100973129898),(787,3187019),(798,544987237797265430),(806,3514721),(810,3449189),(811,1540282755446136857),(815,12214837302),(818,3416427),(825,210015244476475),(826,27985199154),(842,563016481123041336),(866,3383639),(871,139100771778713),(873,25636626463),(889,127006345191593),(893,4686017981958144327735),(895,195720318378052),(897,1720477324451766366),(909,210015244501051),(915,1144019320927740062),(923,14362320982),(929,17046683773),(933,1144052858179518559),(1018,66527030607922),(1021,17047715966),(1023,12618608891987896352790),(1025,3383607),(1026,15704498282),(1027,963872583362273338),(1034,3481959),(1037,103365435662484),(1049,195720318345252),(1065,16912957498),(1068,3383679),(1070,69827109437495),(1071,3416405),(1079,22817710085),(1080,3416445),(1083,3449175),(1084,3481897),(1089,210015244378174),(1092,12617809941),(1096,3514649),(1098,3416421),(1099,572023680512278584),(1109,16913350762),(1111,210015244443710),(1113,1540287703718486089),(1114,69824827408446),(1120,572013783363952702),(1122,23892639749),(1123,210015244501047),(1124,210015244443703),(1126,1135009369202589759),(1128,11806416140821370101792),(1129,131400163336254),(1130,69827109306430),(1132,1044962120432017571),(1146,1603340847549161545),(1154,1720444883825385566),(1166,544989436686442532),(1175,195720251088973),(1182,572023680311025758),(1186,210015244632123),(1188,1071984270166532259),(1195,15705358435),(1196,11806479191216354689072),(1202,210015244181535),(1203,68727597793340),(1209,572023679236948024),(1214,1603340298128564265),(1229,1720444883825049647),(1241,188025011888150),(1268,139104194748618),(1275,175926021652509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2443416 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xb0401ec2b50139 0x1c6c457879b00c7 0x16343c4868110b2 0x8c05985230f72) (w 0x5040ac844280f7 0x264019801b11ea 0x26cc04dc675080e 0x231c369805f09a6)) (q (w 0x225422385530152 0x21bc34086c510b2 0x1934205868310be 0x1a0442c82950d16) (w 0x115a02fc0b30a46 0xcc01a809d82c6 0xf43b8879d080e 0x294223886f0de6))) (q (q (w 0x155c2a986d30582 0x1a0442c871b112a 0xce341885f0816 0x2a436983a900c9) (w 0xcc3e588590aa6 0x2cc011868108be 0x148c011807b00be 0xe601c80728067)) (q (w 0x17e3df893d0f79 0x19629181390d01 0x22543e4809b0ffd 0x1b4c054840b0d8a) (w 0x154c26989050db2 0x155c16080d710b2 0x1a0442c86830492 0x6a03dc68b0c9a)))) (q (q (q (w 0x56404c84430282 0x61a00dc6d30cea 0x101c00d409b80da 0x1f2c142809f1166) (w 0x193436286830492 0x1ec3ed82b90d16 0x255c02f806507ee 0x1a0442c80230066)) (q (w 0x1ec0c2855681af 0x255c02f806507ee 0x1a0442c80230066 0x1e22019c52301ae) (w 0xb043de879b007a 0x2414463871b0aae 0x17e1fe868110b2 0x8c02f83fd0f7d))) (q (q (w 0x12a011c5230066 0x111c08f806d0206 0x160c4fb8407112a 0xce341885f0d1a) (w 0x17e0a081350205 0x163a032c27d0d9d 0x10419583190102 0x30407283dd0076)) (q (w 0x1943b681370282 0x1a0436286e9033a 0x1edc3e8868b1122 0x2f40f988888077) (w 0x9340aa818107ba 0x1edc240803b0066 0x62c11882b505aa 0x1f4433a80510836))))) (q (q (q (q (w 0x1b1442f86e90a7e 0x1e5c0d182670d02 0x1f143f384470d06 0x12a01dc0b30046) (w 0x58c21e809502e2 0x24740488107029a 0x27dc02f4041863e 0x14fc143803d0582)) (q (w 0x30a02fc68d0b06 0x17c3d481c1002a 0x160c34487c50dd2 0x9d401c405f8d1a) (w 0x1edc240805f0eda 0x217c22386e90082 0x1f14085892f0f06 0x106c20f8683112a))) (q (q (w 0x1a0c22387d10cea 0xec08581790166 0x27201cc0230fce 0x57a01dc4470962) (w 0xb843db80dd0902 0x1f1401e82d505c6 0x68c0288148807b 0x1a2440a868101e2)) (q (w 0x1a2020c6830cea 0x27dc036803500fa 0x205437480fd02ca 0x160c34086c50d12) (w 0x22543f0892f0d1a 0x18ac234405f8d06 0x22404181c309a2 0x25f4043406d8676)))) (q (q (q (w 0x1b4047807700f2 0x199444a8239046e 0x1a0c33a8689102a 0x10434086c5013e) (w 0x1943b6406d888e 0x14fc02f817904de 0x1a0436287e1013e 0x1b402fc7a90f8a)) (q (w 0x1ba43e8841f0082 0x1063e287e1088e 0x225425881b31065 0x1de34685830d06) (w 0x1f9c01c80b30081 0x93401940398046 0xa1c01e879700a2 0x2643e286e90a7e))) (q (q (w 0xce22386830cea 0x2fc00a833700d1 0xec01a804b015a 0x8dc3cb810b0f06) (w 0x26401987a90316 0x1f4433a863d021a 0x217c34084470dd2 0x24bc205868d0b06)) (q (w 0x1a0c44a87c50fce 0x5601c80230166 0x1b1432b80bf00bd 0x26c01240338d02) (w 0x1db4032878312fa 0x1ba429f82870066 0x160c344881510f2 0x2254497840b0d1a)))))) (q (q (q (q (q (w 0x1a04362809f0d06 0x43419d863d0132 0x12a012c7e10f8a 0x5a409e80bf00ee) (w 0x26401287a900da 0x1ba43e886750c7a 0x102c42f8681088e 0x22543e287e1125e)) (q (w 0x1f9c00a80b30d06 0xa4200ac0230072 0x93c195848f0086 0x1f4402283d9062e) (w 0x1db43cb80070166 0x9840bc826f04ce 0x1a0436286830f8a 0x1f9c2238015004b))) (q (q (w 0x115a00ac0390046 0x52019c4b10366 0x148c01187c507fa 0x155c0318048802b) (w 0x8e46381310e36 0x11ea01cc0150245 0x1334304803f0e4e 0x120424e8499037a)) (q (w 0xad40a380f503ee 0x51409880310466 0x3544d9809908be 0x1ca018c32b0026) (w 0x51c07a848111b2 0x19941ec832b0062 0x1a8c32a88770bd2 0x4c06a80230d4a)))) (q (q (q (w 0x53c01c80b301ce 0x8e00a80210266 0x126419d81530229 0x199420383d903a6) (w 0x26435286a310ee 0x32408981cb064e 0x2cc0a280e7024a 0x53c01180c7003a)) (q (w 0x4c06a80210266 0xff406a401d802a 0x3541fe801c8043 0x3441b04015802a) (w 0x12f426f801d93d2 0x1ba018c0150047 0x200c0c64039897a 0x1bec340842310b2))) (q (q (w 0x1e8429182670462 0x2cc06c403d8f1e 0xf4222841d0cea 0x5401c8097092a) (w 0x1a0442c87030062 0x5401c85230d06 0x7c05b81f8807b 0x4fc15282f8807f)) (q (w 0x104203803e8083 0x59402b85f102f6 0x1f8401c80970f52 0x1a3440185830062) (w 0x1e5c133852b0d02 0x14fc01e86e90f8a 0x33a01ec015092a 0x7401b80f70256))))) (q (q (q (q (w 0x201a01fc0d1097a 0x21642ab804b8166 0x111402340518d02 0x149c341889502da) (w 0x133400e404780d2 0x14402fc94500af 0x12f4293868110b2 0x3342ac40518072)) (q (w 0x34401f8859082a 0x1d8429180070d02 0x18e01c84bd0ee2 0x148c340885900bd) (w 0x9bc0318015097a 0x5401e805104da 0x12f402b889680a3 0x3dc065803680bf))) (q (q (w 0x12f41b0801d01a2 0xe4025805e806f 0xf0c02a404b8592 0x3444038177008a) (w 0x1dc43b080070166 0x12c130826d04de 0x148c34186810d8a 0x12f401187a1088a)) (q (w 0x14401c82c90f36 0x3da022c015007a 0xdc00e80d10276 0x49c0b784bd06c2) (w 0xadc127403780ae 0x34405b836f062e 0x125429f83610702 0x1040b286e9097a)))) (q (q (q (w 0x22543f080390f52 0x148c34685830d06 0x105401f80068097 0x5e413780250eda) (w 0x8c3f084450a46 0x1e0228015007a 0x72012c4bd006d 0x5bc051401d897a)) (q (w 0x13342728127001a 0x12c1608025003a 0x5401e8023000e 0x2c40918007808a) (w 0xc406384450262 0x4c00a80390092 0x12f41b0400d800e 0x8dc042401d802a))) (q (q (w 0x17a445a83db0472 0x21dc063814501ce 0x110c0a085570d4a 0x1431983c1025a) (w 0xc9c11c82370676 0x39c2f488b51182 0x193435280c7028a 0x2cc16485570d52)) (q (w 0x1114091801d0702 0x9240098023018e 0x5400680390092 0x1bc3cd4005800e) (w 0x148c34088590ce6 0x1400a83fd097a 0x1401080050022 0x134c44b400587c6))))))) (q (q (q (q (q (q (w 0xe1401740078842 0xac3e7400d81f6 0x21644b286e50e96 0xa2008c0050fda) (w 0x4e09780a50242 0x12041c6805d01a5 0x137c25184a10012 0x266a004c4ab00ce)) (q (w 0x7a422b401585a2 0x38200ec4b90a86 0x143d34021881e 0x9600287808047) (w 0x1f3a014c0050995 0x143da402b800a 0xc600287ec805f 0x1f0a01bc0050fbd))) (q (q (w 0x143b54039800a 0xfe0028794807b 0x1f92022c0050209 0x143724049800a) (w 0x14600280b88097 0x233202ac005057d 0x144294057800a 0x17e002874a80bb)) (q (w 0x402031c0051155 0x140dc4065800a 0x1b6002811c80d3 0x1fea037c0050235) (w 0x140ae4077800a 0x1600280aa80f3 0x154c20384610035 0x14446483d91166)))) (q (q (q (w 0x6e035802b00be 0x38203dc18902e9 0x17602e840f05b2 0x1a0442c8689102a) (w 0x21c408c807d8972 0x231407580770d06 0x2062928683112a 0x15c0208165008d)) (q (w 0x160c03a82d900d6 0x148c340868d10b2 0x20401b80230062 0x11e1fe80388083) (w 0x23402380f90081 0x21c402940418082 0x1c0a035c5270d06 0x256203ac7a9100e))) (q (q (w 0x14c26f85130446 0x160c04b80450082 0x1a0442c80750d1a 0x1a0c43881190956) (w 0x100c06240758a4e 0x120c05980748103 0x1d6020808d01d2 0x23402280090231)) (q (w 0x1d4292868310e2 0x252407940758082 0x1d2041c4df0906 0x2352035c06b07fe) (w 0x2d402f407580be 0x1a0442c80310e36 0x21603580230a4a 0x105c20083890031))))) (q (q (q (q (w 0x1bfc33a84570472 0x3c000804900ca 0xac44a80bb004a 0x1a04362805b011a) (w 0xe200cc5250d06 0x3c000806511ea 0xbc2928683112a 0x1943fa400f8032)) (q (w 0x3c01f82310002 0x1ac0118041010a 0x3e25c805c8003 0x46442f85c300f9) (w 0x1d0c291868310e2 0x3c3a1401981d6 0x216446280170102 0x1a0444a8871102a))) (q (q (w 0x3e29186830d12 0x413781610079 0xc402b80750032 0x3c05940178032) (w 0x660bf8000801f 0x62011c4090ee9 0x400b8179001e 0x661368024801f)) (q (w 0x3e0008017001e 0x5e000826700d1 0x5a012c267007d 0x120c013400f801e) (w 0x641368022802f 0x4130800f002e 0x14c25581108047 0x75c35188710232)))) (q (q (q (w 0x1ec0db816b0e06 0x984030804300fe 0xca424180250016 0x3fc11740278002) (w 0x8b404180288083 0x120c02085190a22 0xa402a881a8053 0x120c08b894900e2)) (q (w 0x4194800b11a6 0x3c0228173004e 0x401180ed012e 0x2e03c808c8003) (w 0x12fc09440018002 0x1cc0ea80ef0c0e 0x56a007c001001a 0x8e000807302ce))) (q (q (w 0x148c341804d00c5 0x7a011c27d0046 0x60c2238331034e 0x197c0318267059e) (w 0x225440182ad0556 0x148c4b386830d02 0x8c03b800f00ce 0x9f400b4023833a)) (q (w 0x1b14326801a802f 0x1a0434582d110b2 0x17c29188d50d06 0xc400b8161006e) (w 0x2cc00840178072 0xfc29386810023 0x8e0118017004a 0x1b44b9402787fe)))))) (q (q (q (q (q (w 0xc40118017004a 0xc340104017804e 0x20543ba87bd0da6 0x231434088590d12) (w 0x862918683112a 0x21c400780df1009 0x9d42918683112a 0xb417180ce8047)) (q (w 0x862048020804b 0x5440c184d501c5 0x177c16788c710ba 0x7402780590c5a) (w 0xa1c2ee86ff034e 0x201422381090002 0x199442c88030cbe 0x1a0c340889510e2))) (q (q (w 0x2434a800f0a4e 0x5c01183290042 0x12040124009808a 0x1dc1ff8008803b) (w 0x2cc22e801a8013 0x400e8037008e 0x1b1442c86830062 0x1494345864d0d02)) (q (w 0x2401c80170032 0xfc1cd8010803b 0x1a04018801d00da 0x2400b80190a4a) (w 0xea405481568023 0xac02f80510122 0x1b1406d82490166 0x21643698039005e)))) (q (q (q (w 0x24c048401d8062 0xfc45788830aaa 0x1e4369801d00da 0x200c42c803101b6) (w 0x160c0088039005e 0x6429286810d1a 0x2600580170012 0x50a005c3ff001d)) (q (w 0x7c31380030296 0x111c0f481a7006a 0x177403180770662 0x1262001c10900ce) (w 0x12ec05283a905e2 0xd431380b30e6e 0x111c37f803b034e 0x199403180770006))) (q (q (w 0x22542ee868110b2 0x259c29186830212 0xd2001c00b00ce 0xaac3e287bf0026) (w 0x42400184050806 0x1a0444a88590bba 0x19c29189670d06 0x6a001c0f90016)) (q (w 0x2054341808b0166 0x21641fe86c50d12 0x162c345864d0d02 0xc401c8009007a) (w 0x2344053400b8006 0x344057400f8aaa 0xb0414d86070566 0x340058037001e))))) (q (q (w 0xc403783fd0da6 0x160c340885904de 0x2401e858b0d1a 0x424a80030072) (w 0x1c01980c28003 0x9bc025806f0da6 0x2254032868d0b06 0x402480150d06)) (w 0xf42c5868110b2 0xc01880390012 0x1400180390142 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2443416 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u7 Z1116 7),(R u48 (R u46 Z2333 46) 48),Z3603⟩,⟨(R u7 (R u6 Z316 6) 7),(R u90 Z1417 90),(R u120 Z2679 120),Z3858⟩,⟨(R Z627 u69 69),Z1640,(R u120 Z2886 120),Z3951⟩,⟨Z921,Z1905,Z3328,Z4046⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u71 Z1156 71),(R u48 Z2390 48),Z3653⟩,⟨(R u65 Z405 65),Z1481,(R (R Z2747 u113 113) u125 125),Z3881⟩,⟨(R u7 Z704 7),(R u50 Z1710 50),Z3052,Z3975⟩,⟨Z954,(R u7 Z1971 7),Z3384,Z4084⟩⟩,⟨⟨Z164,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u48 (R u46 Z2450 46) 48),Z3719⟩,⟨Z484,Z1534,(R u120 Z2783 120),Z3909⟩,⟨(R u48 (R u32 Z758 32) 48),Z1769,(R u46 Z3178 46),Z3995⟩,⟨Z1013,(R Z2034 u56 56),Z3437,(R Z4120 u106 106)⟩⟩,⟨⟨(R u7 Z285 7),Z1375,Z2606,Z3791⟩,⟨(R Z550 u44 44),Z1571,(R u120 Z2834 120),Z3933⟩,⟨(R u50 Z852 50),Z1828,(R (R Z3259 u123 123) u125 125),Z4018⟩,⟨(R u6 Z1067 6),Z2201,Z3531,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1126 7),(R u48 (R u46 Z2341 46) 48),Z3615⟩,⟨(R u71 (R u70 Z342 70) 71),Z1429,Z2683,Z3862⟩,⟨(R u46 (R u6 Z653 6) 46),(R u1 Z1656 1),(R u120 Z2896 120),(R Z3957 u106 106)⟩,⟨Z931,(R u46 (R u6 Z1923 6) 46),Z3337,(R Z4066 u106 106)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1186 u56 56),Z2399,Z3663⟩,⟨Z434,Z1490,(R (R Z2752 u113 113) u125 125),Z3885⟩,⟨(R u71 Z723 71),(R (R Z1745 u106 106) u114 114),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3979⟩,⟨(R Z975 u52 52),(R u7 Z1977 7),Z3390,Z4089⟩⟩,⟨⟨(R u6 Z256 6),Z1322,(R u57 (R u50 Z2496 50) 57),Z3756⟩,⟨Z496,(R u32 Z1538 32),(R u120 Z2794 120),Z3915⟩,⟨(R u1 Z795 1),Z1784,(R (R Z3206 u122 122) u125 125),Z4003⟩,⟨Z1035,(R u121 (R u105 Z2104 105) 121),Z3488,Z4126⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1384,(R Z2617 u52 52),Z3817⟩,⟨Z557,Z1576,(R u120 Z2838 120),Z3937⟩,⟨(R u90 Z876 90),Z1847,Z3291,Z4029⟩,⟨(R u6 Z1074 6),Z2259,Z3555,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u71 Z1139 71),(R u46 Z2346 46),Z3623⟩,⟨Z368,(R Z1452 u61 61),Z2693,Z3868⟩,⟨(R Z682 u110 110),(R u105 (R u65 Z1675 65) 105),(R u120 Z2906 120),Z3961⟩,⟨Z939,(R u70 Z1941 70),Z3353,Z4072⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1229 57),Z2421,Z3690⟩,⟨(R u90 Z453 90),(R u90 Z1512 90),(R u50 Z2760 50),Z3899⟩,⟨(R u71 Z730 71),Z1751,Z3097,Z3985⟩,⟨Z993,(R u71 Z1997 71),Z3417,Z4108⟩⟩,⟨⟨(R u70 Z271 70),(R Z1344 u59 59),(R u57 Z2506 57),Z3775⟩,⟨Z510,(R u32 Z1543 32),Z2819,Z3919⟩,⟨(R u1 Z806 1),Z1796,Z3231,Z4009⟩,⟨Z1043,(R u46 Z2135 46),Z3498,Z4131⟩⟩,⟨⟨(R u71 Z308 71),Z1395,Z2639,Z3830⟩,⟨Z575,(R Z1584 u96 96),Z2843,Z3941⟩,⟨Z900,Z1851,(R (R Z3313 u96 96) u112 112),Z4034⟩,⟨(R u70 Z1086 70),(R (R Z2272 u106 106) u112 112),Z3574,(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1150 71),(R u48 Z2385 48),Z3637⟩,⟨(R u1 Z382 1),(R (R Z1476 u89 89) u125 125),(R Z2721 u61 61),Z3876⟩,⟨(R u7 Z694 7),(R u50 Z1696 50),(R u120 Z2910 120),Z3969⟩,⟨Z949,Z1958,Z3376,Z4078⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1235 57),Z2427,Z3710⟩,⟨Z477,Z1517,(R u50 Z2771 50),Z3903⟩,⟨(R u32 Z745 32),Z1758,(R (R Z3101 u122 122) u123 123),Z3991⟩,⟨Z1002,Z2005,Z3432,(R Z4113 u106 106)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1370 u89 89) u123 123),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3783⟩,⟨Z524,Z1550,Z2824,Z3927⟩,⟨(R u65 Z830 65),(R (R Z1820 u44 44) u52 52),(R (R Z3236 u59 59) u64 64),Z4013⟩,⟨(R Z1053 u69 69),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3512,Z4139⟩⟩,⟨⟨(R u71 Z312 71),Z1409,(R (R Z2644 u113 113) u123 123),Z3839⟩,⟨(R Z602 u5 5),(R (R u32 Z1610 32) u64 64),Z2847,Z3945⟩,⟨Z907,Z1886,Z3320,Z4039⟩,⟨(R u70 Z1103 70),Z2317,Z3579,(R u70 Z1103 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u7 Z1118 7),(R u46 Z2335 46),Z3611⟩,⟨(R u7 (R u6 Z317 6) 7),Z1421,(R u120 Z2680 120),Z3859⟩,⟨(R u46 (R u6 Z648 6) 46),(R u1 Z1644 1),(R u120 Z2890 120),Z3952⟩,⟨Z926,(R u6 Z1912 6),Z3331,Z4047⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1163,(R u48 Z2392 48),Z3656⟩,⟨(R u105 (R u65 Z409 65) 105),(R u32 Z1483 32),(R (R Z2748 u113 113) u125 125),Z3882⟩,⟨(R u7 Z706 7),Z1715,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3976⟩,⟨Z957,(R u7 Z1973 7),Z3385,Z4085⟩⟩,⟨⟨Z187,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3721⟩,⟨Z490,(R u32 Z1535 32),Z2787,Z3910⟩,⟨(R (R Z790 u96 96) u112 112),Z1775,(R (R (R Z3180 u58 58) u61 61) u64 64),Z3996⟩,⟨Z1019,(R u120 Z2049 120),Z3443,(R Z4121 u106 106)⟩⟩,⟨⟨(R u7 Z286 7),(R u32 Z1380 32),Z2613,Z3801⟩,⟨(R Z551 u44 44),Z1572,(R u120 Z2835 120),Z3934⟩,⟨(R u50 Z858 50),Z1830,(R (R Z3260 u123 123) u125 125),(R Z4021 u106 106)⟩,⟨(R u6 Z1069 6),Z2214,Z3546,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1127 7),(R u48 (R u46 Z2342 46) 48),Z3616⟩,⟨(R u71 (R u70 Z343 70) 71),Z1449,(R u120 Z2690 120),Z3863⟩,⟨(R u70 Z664 70),(R Z1661 u41 41),(R u120 Z2897 120),(R Z3958 u106 106)⟩,⟨Z933,(R u46 (R u6 Z1925 6) 46),Z3339,Z4067⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z1196 120),Z2401,Z3665⟩,⟨(R Z442 u26 26),(R u32 Z1496 32),Z2753,Z3886⟩,⟨(R u71 Z726 71),Z1746,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3980⟩,⟨(R Z976 u52 52),(R u7 Z1978 7),Z3412,(R Z4102 u106 106)⟩⟩,⟨⟨(R u6 Z257 6),Z1333,(R u57 (R u50 Z2497 50) 57),Z3760⟩,⟨Z500,(R u32 Z1539 32),(R Z2804 u114 114),Z3916⟩,⟨(R u1 Z798 1),Z1786,(R (R (R Z3207 u110 110) u122 122) u125 125),Z4004⟩,⟨Z1037,(R u121 (R u105 Z2106 105) 121),Z3489,Z4127⟩⟩,⟨⟨(R u71 Z301 71),(R u32 Z1392 32),(R (R Z2618 u52 52) u59 59),Z3823⟩,⟨Z567,Z1578,(R u120 Z2839 120),Z3938⟩,⟨(R u90 Z882 90),Z1848,(R u120 Z3292 120),Z4030⟩,⟨(R u6 Z1076 6),Z2269,Z3557,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1142 71),(R u46 Z2348 46),Z3629⟩,⟨(R u1 Z370 1),Z1457,(R Z2697 u114 114),Z3873⟩,⟨Z686,(R u105 (R u65 Z1681 65) 105),(R u120 Z2907 120),Z3962⟩,⟨Z942,(R u70 Z1944 70),Z3372,Z4074⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1231 57),Z2422,Z3696⟩,⟨(R u90 Z459 90),(R u90 Z1513 90),Z2761,Z3900⟩,⟨(R u71 Z732 71),Z1752,Z3098,Z3986⟩,⟨Z998,(R u71 Z2002 71),Z3422,Z4110⟩⟩,⟨⟨(R u70 Z272 70),(R Z1345 u59 59),(R u50 Z2560 50),Z3776⟩,⟨Z516,(R u32 Z1544 32),Z2820,Z3920⟩,⟨(R u1 Z809 1),Z1798,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4010⟩,⟨Z1045,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3501,Z4135⟩⟩,⟨⟨(R u71 Z309 71),(R u90 Z1403 90),(R (R Z2641 u113 113) u123 123),Z3833⟩,⟨Z577,(R Z1585 u96 96),Z2844,Z3942⟩,⟨Z902,Z1852,Z3317,Z4036⟩,⟨(R u70 Z1089 70),Z2276,Z3575,(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1152 71),(R u48 Z2387 48),Z3647⟩,⟨(R u65 Z396 65),(R (R Z1477 u89 89) u125 125),(R Z2722 u61 61),Z3877⟩,⟨(R u7 Z695 7),(R u50 Z1701 50),(R u120 Z2911 120),Z3970⟩,⟨Z950,(R u7 Z1965 7),Z3378,(R Z4079 u106 106)⟩⟩,⟨⟨Z141,(R Z1237 u26 26),(R Z2433 u112 112),Z3712⟩,⟨Z478,(R u90 Z1525 90),(R Z2777 u56 56),Z3904⟩,⟨(R u48 Z746 48),Z1760,(R (R Z3102 u122 122) u123 123),Z3992⟩,⟨Z1003,Z2011,Z3433,(R Z4114 u106 106)⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1371 u89 89) u123 123),(R (R u50 Z2566 50) u58 58),Z3784⟩,⟨Z527,Z1552,(R Z2829 u56 56),Z3928⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1823 u44 44) u52 52),Z3247,Z4014⟩,⟨(R Z1054 u69 69),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3519,Z4153⟩⟩,⟨⟨(R u71 Z313 71),Z1410,(R Z2645 u123 123),Z3840⟩,⟨Z616,(R (R u32 Z1611 32) u64 64),Z2849,Z3946⟩,⟨Z913,Z1892,Z3321,Z4042⟩,⟨Z1105,(R (R Z2326 u110 110) u125 125),Z3591,Z1105⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1120 7),(R u46 Z2337 46),Z3613⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1426 u96 96),Z2681,Z3860⟩,⟨(R u6 Z650 6),(R u1 Z1647 1),(R u120 Z2893 120),Z3955⟩,⟨Z928,(R u6 Z1915 6),Z3333,Z4063⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u32 Z1168 32),Z2396,Z3658⟩,⟨Z421,(R u32 Z1484 32),(R Z2750 u125 125),Z3883⟩,⟨(R u71 Z720 71),(R (R Z1743 u106 106) u114 114),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3977⟩,⟨Z963,(R u7 Z1974 7),Z3386,Z4087⟩⟩,⟨⟨Z188,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u57 (R u50 Z2490 50) 57),Z3722⟩,⟨Z493,(R u32 Z1536 32),Z2788,Z3911⟩,⟨(R (R Z791 u96 96) u112 112),Z1778,Z3199,Z3997⟩,⟨(R Z1025 u5 5),(R Z2059 u112 112),Z3445,(R Z4122 u106 106)⟩⟩,⟨⟨(R u7 Z287 7),(R u32 Z1381 32),(R (R Z2615 u52 52) u59 59),Z3803⟩,⟨(R Z552 u44 44),Z1573,(R u120 Z2836 120),Z3935⟩,⟨(R Z866 u26 26),Z1837,(R Z3261 u125 125),Z4023⟩,⟨(R u6 Z1071 6),Z2257,Z3547,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1129 7),(R u48 (R u46 Z2343 46) 48),Z3619⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1450 u61 61),(R u120 Z2691 120),Z3864⟩,⟨(R u70 Z667 70),(R u65 Z1670 65),(R u120 Z2902 120),Z3959⟩,⟨Z935,(R u70 Z1935 70),Z3341,Z4068⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z1202 120),Z2419,Z3670⟩,⟨(R Z446 u26 26),(R u32 Z1497 32),(R u50 Z2758 50),Z3897⟩,⟨(R u71 Z727 71),Z1748,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3981⟩,⟨(R Z977 u52 52),(R u71 Z1988 71),Z3413,Z4103⟩⟩,⟨⟨(R u6 Z263 6),Z1334,(R u57 Z2499 57),Z3762⟩,⟨Z503,(R u32 Z1540 32),Z2806,(R Z3917 u106 106)⟩,⟨(R u1 Z800 1),Z1789,(R (R (R Z3209 u110 110) u122 122) u125 125),Z4005⟩,⟨Z1039,(R u121 (R u105 Z2107 105) 121),Z3491,Z4129⟩⟩,⟨⟨(R u71 Z302 71),(R u32 Z1393 32),Z2627,Z3824⟩,⟨Z569,Z1579,(R u120 Z2840 120),Z3939⟩,⟨(R Z894 u114 114),Z1849,(R u120 Z3295 120),Z4031⟩,⟨(R u6 Z1077 6),(R (R Z2270 u106 106) u112 112),Z3559,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1144 71),Z2382,Z3633⟩,⟨(R u1 Z376 1),Z1462,Z2700,Z3874⟩,⟨(R u7 Z688 7),(R u105 (R u65 Z1684 65) 105),(R u120 Z2908 120),Z3967⟩,⟨Z945,(R u70 Z1947 70),Z3373,Z4075⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1232 57),Z2424,Z3707⟩,⟨(R Z469 u106 106),(R u90 Z1514 90),Z2762,Z3901⟩,⟨Z735,Z1754,(R (R Z3099 u122 122) u123 123),Z3987⟩,⟨Z1000,(R u71 Z2003 71),Z3424,Z4111⟩⟩,⟨⟨(R u70 Z273 70),(R Z1347 u59 59),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3778⟩,⟨Z519,Z1547,Z2821,Z3921⟩,⟨(R u65 Z821 65),Z1799,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4011⟩,⟨Z1048,Z2170,Z3505,Z4137⟩⟩,⟨⟨(R u71 Z310 71),(R u90 Z1404 90),(R (R Z2642 u113 113) u123 123),Z3835⟩,⟨Z578,(R u32 Z1608 32),Z2845,Z3943⟩,⟨Z903,(R Z1874 u5 5),Z3318,(R Z4037 u106 106)⟩,⟨(R u70 Z1091 70),(R u105 Z2313 105),Z3577,(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1153 71),(R u48 Z2388 48),Z3651⟩,⟨(R u65 Z399 65),(R (R Z1479 u89 89) u125 125),(R Z2725 u61 61),Z3879⟩,⟨(R u7 Z697 7),(R u50 Z1705 50),(R u57 Z2927 57),Z3973⟩,⟨Z951,(R u7 Z1967 7),Z3380,Z4080⟩⟩,⟨⟨Z161,(R u90 Z1306 90),(R u48 (R u46 Z2437 46) 48),Z3716⟩,⟨Z480,(R u90 Z1526 90),(R u120 Z2781 120),Z3905⟩,⟨(R u48 (R u32 Z749 32) 48),Z1763,(R Z3103 u123 123),(R Z3993 u106 106)⟩,⟨Z1004,(R u48 Z2016 48),Z3434,(R Z4117 u106 106)⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1372 u89 89) u123 123),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3787⟩,⟨Z529,Z1553,(R Z2830 u56 56),Z3929⟩,⟨Z845,(R (R Z1824 u44 44) u52 52),Z3257,Z4015⟩,⟨(R u6 Z1060 6),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3522,Z4155⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u90 Z1415 90),(R (R Z2646 u113 113) u123 123),Z3841⟩,⟨Z622,(R (R u32 Z1612 32) u64 64),Z2850,Z3949⟩,⟨Z916,Z1895,Z3323,Z4043⟩,⟨Z1110,(R u48 (R u46 Z2330 46) 48),Z3598,Z1110⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1122 7),(R u48 (R u46 Z2340 46) 48),Z3614⟩,⟨(R u7 (R u6 Z319 6) 7),Z1428,Z2682,Z3861⟩,⟨(R u46 (R u6 Z651 6) 46),(R u1 Z1653 1),(R u120 Z2894 120),Z3956⟩,⟨Z929,(R u46 (R u6 Z1920 6) 46),Z3335,Z4065⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u32 Z1174 32),Z2398,Z3661⟩,⟨Z425,(R u32 Z1485 32),(R (R Z2751 u113 113) u125 125),Z3884⟩,⟨(R u71 Z721 71),(R (R Z1744 u106 106) u114 114),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3978⟩,⟨(R Z973 u52 52),(R u7 Z1976 7),Z3388,Z4088⟩⟩,⟨⟨(R u6 Z255 6),(R (R u90 Z1321 90) u122 122),(R u57 (R u50 Z2493 50) 57),Z3724⟩,⟨Z495,(R u32 Z1537 32),(R u120 Z2793 120),Z3912⟩,⟨Z792,Z1780,(R (R (R Z3205 u110 110) u122 122) u125 125),Z3998⟩,⟨(R Z1027 u5 5),(R u121 (R u105 Z2102 105) 121),Z3446,Z4123⟩⟩,⟨⟨(R u7 Z297 7),(R u32 Z1382 32),(R (R Z2616 u52 52) u59 59),Z3810⟩,⟨(R Z553 u44 44),Z1575,(R u120 Z2837 120),Z3936⟩,⟨(R u90 Z873 90),Z1846,(R (R Z3263 u123 123) u125 125),Z4027⟩,⟨(R u6 Z1073 6),Z2258,Z3550,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1130 7),(R u48 (R u46 Z2345 46) 48),Z3620⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1451 u61 61),(R u120 Z2692 120),Z3866⟩,⟨(R u70 Z676 70),(R u65 Z1673 65),(R u120 Z2903 120),Z3960⟩,⟨Z937,(R u70 Z1938 70),Z3351,Z4071⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1210 u96 96),Z2420,Z3689⟩,⟨(R u90 Z450 90),(R Z1506 u26 26),(R u50 Z2759 50),Z3898⟩,⟨(R u71 Z729 71),Z1749,Z3095,Z3982⟩,⟨Z978,(R u71 Z1993 71),Z3415,Z4107⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1336,(R u57 Z2502 57),Z3763⟩,⟨Z506,(R u32 Z1541 32),Z2817,(R Z3918 u106 106)⟩,⟨(R u1 Z804 1),Z1794,Z3211,Z4006⟩,⟨Z1041,(R u121 (R u105 Z2109 105) 121),Z3495,Z4130⟩⟩,⟨⟨(R u71 Z303 71),(R u32 Z1394 32),Z2630,Z3825⟩,⟨Z574,(R Z1581 u96 96),(R u120 Z2841 120),Z3940⟩,⟨Z898,Z1850,(R u120 Z3301 120),Z4033⟩,⟨Z1079,(R (R Z2271 u106 106) u112 112),Z3572,Z1079⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1148 71),(R u48 Z2383 48),Z3635⟩,⟨(R u1 Z379 1),Z1468,Z2703,Z3875⟩,⟨(R u7 Z691 7),Z1693,(R u120 Z2909 120),Z3968⟩,⟨Z947,(R Z1952 u110 110),Z3375,Z4076⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1234 57),Z2425,Z3708⟩,⟨Z474,Z1516,(R u50 Z2770 50),Z3902⟩,⟨Z739,Z1757,(R (R Z3100 u122 122) u123 123),Z3988⟩,⟨Z1001,(R u71 Z2004 71),Z3427,Z4112⟩⟩,⟨⟨(R u70 Z275 70),Z1356,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3780⟩,⟨Z522,Z1549,Z2823,Z3922⟩,⟨(R u65 Z824 65),Z1812,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4012⟩,⟨(R Z1051 u69 69),Z2188,Z3509,Z4138⟩⟩,⟨⟨(R u71 Z311 71),(R u90 Z1405 90),(R Z2643 u113 113),Z3837⟩,⟨Z580,(R (R u32 Z1609 32) u64 64),Z2846,Z3944⟩,⟨Z905,(R Z1876 u5 5),Z3319,Z4038⟩,⟨(R u70 Z1100 70),(R u105 Z2315 105),Z3578,(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1155 71),(R u48 Z2389 48),Z3652⟩,⟨(R u105 (R u65 Z403 65) 105),(R (R Z1480 u89 89) u125 125),(R Z2726 u61 61),Z3880⟩,⟨(R u7 Z703 7),(R u50 Z1707 50),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3974⟩,⟨Z952,(R u7 Z1968 7),Z3382,Z4081⟩⟩,⟨⟨Z163,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u48 (R u46 Z2439 46) 48),Z3718⟩,⟨Z481,(R Z1531 u96 96),(R u120 Z2782 120),Z3906⟩,⟨(R u48 (R u32 Z755 32) 48),Z1768,Z3158,(R Z3994 u106 106)⟩,⟨Z1006,(R u48 Z2022 48),Z3436,(R Z4118 u106 106)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z1374 u89 89) u123 123),Z2594,Z3789⟩,⟨Z530,Z1560,(R u120 Z2833 120),Z3930⟩,⟨(R u50 Z849 50),(R (R Z1825 u44 44) u52 52),(R (R Z3258 u123 123) u125 125),Z4017⟩,⟨(R u6 Z1063 6),(R u105 Z2197 105),Z3524,Z4156⟩⟩,⟨⟨Z315,(R u90 Z1416 90),(R u120 Z2678 120),Z3854⟩,⟨Z625,(R (R u32 Z1613 32) u64 64),Z2858,Z3950⟩,⟨Z919,(R Z1901 u69 69),Z3327,Z4045⟩,⟨(R u7 Z1113 7),(R u48 (R u46 Z2332 46) 48),Z3602,(R u7 Z1113 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
