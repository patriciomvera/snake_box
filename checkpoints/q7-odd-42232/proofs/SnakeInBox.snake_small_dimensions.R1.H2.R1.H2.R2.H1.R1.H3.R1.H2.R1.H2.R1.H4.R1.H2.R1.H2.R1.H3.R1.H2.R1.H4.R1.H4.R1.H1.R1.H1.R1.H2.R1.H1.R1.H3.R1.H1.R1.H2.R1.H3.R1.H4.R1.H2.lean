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
private def s2475392 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16912449541) (lf 286725) (lf 286725)) (lf 10920724719606218129416) (lf 1053962173398221003) (lf 140203773485287)) (node (node (lf 1433759) (lf 136349643374616) (lf 1433759) (lf 1433759)) (lf 11879702701) (lf 121510330671253) (lf 141304359002361)) (node (node (lf 3825410071) (lf 138554572243056) (lf 3825410071) (lf 3825410071)) (lf 11511308765289616048152) (lf 14967070927) (lf 3195179)) (node (lf 725166411895472272) (lf 17248526497) (lf 131407546245323) (lf 3457383))) (node (node (node (lf 73733) (lf 14630469639) (lf 73733) (lf 73733)) (lf 129204361732267) (lf 14832771277) (lf 13577312605488510795824)) (node (node (lf 5570207763) (lf 116560312827956) (lf 5570207763) (lf 5570207763)) (lf 3691405331) (lf 189124053729304) (lf 3260675)) (node (lf 50031738724379) (lf 33539064504365) (lf 876643) (lf 3473719)) (node (lf 12013887651) (lf 1613893) (lf 7315742765) (lf 3359091))) (node (node (node (lf 1122313) (lf 11275477032) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 14027448523) (lf 679987)) (node (node (lf 29139004497941) (lf 139650191573046) (lf 29139004497941) (lf 29139004497941)) (lf 33538930286629) (lf 122060489179290) (lf 3293453)) (node (lf 4093878299) (lf 139100906021037) (lf 195719646969892) (lf 3162439)) (node (lf 810740302977712260) (lf 15503843527) (lf 139104396091597) (lf 3441021))) (node (node (node (lf 1679517) (lf 16107315312) (lf 1679517) (lf 1679517)) (lf 3154468903) (lf 16174948559) (lf 141304224653533)) (node (node (lf 7822122132367603810436) (lf 126458467762266) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396146124410372118) (lf 121510733455517) (lf 3277083)) (node (lf 2080595991) (lf 2089143) (lf 132506789404841) (lf 3359067)) (node (lf 127005338443943) (lf 1663051) (lf 69826438324327) (lf 12080685108)))) (node (node (node (node (lf 548899) (lf 139271) (lf 548899) (lf 548899)) (lf 792726454291169416) (lf 6241755211) (lf 140203773485231)) (node (node (lf 139273) (lf 100066832859176) (lf 139273) (lf 139273)) (lf 11879686313) (lf 14295793812) (lf 17249067257)) (node (node (lf 84626873552489231146975240) (lf 139654889193596) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1414163272303001642) (lf 17114587343) (lf 3178801)) (node (lf 3422855203) (lf 5570601027) (lf 129207851638955) (lf 3441003))) (node (node (node (lf 1122437) (lf 15704580202) (lf 1122437) (lf 1122437)) (lf 129205167055019) (lf 15906611405) (lf 141303419363537)) (node (node (lf 5570256915) (lf 131953475846196) (lf 5570256915) (lf 5570256915)) (lf 12550840499) (lf 12765570287955625000986) (lf 3416479)) (node (lf 10404368998033204142098) (lf 68723570860061) (lf 6913024067) (lf 3391803)) (node (lf 2751766563) (lf 11953868503918561476612) (lf 7584194637) (lf 3252619))) (node (node (node (lf 237585) (lf 12215001142) (lf 237585) (lf 237585)) (lf 11611234469) (lf 13893198023) (lf 2039929)) (node (node (lf 83418980732527781374738436) (lf 128655343566906) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464594523139899412) (lf 8389369947) (lf 3244303)) (node (lf 6241361941) (lf 16980091061) (lf 1612349146651181126) (lf 3162443)) (node (lf 56627600613411) (lf 15503843527) (lf 1080994218401956012) (lf 3383707))) (node (node (node (lf 385041) (lf 16912621692) (lf 385041) (lf 385041)) (lf 11745452199) (lf 5704933443) (lf 1153060608667254972)) (node (node (lf 30238650327059) (lf 138553095848026) (lf 30238650327059) (lf 30238650327059)) (lf 100617260679318) (lf 139103053717661) (lf 3211553)) (node (lf 14966595743) (lf 12550856863) (lf 16712081641) (lf 3318163)) (node (lf 6715398561535624495238) (lf 12175256455500821782594) (lf 69826438291535) (lf 14227767301)))) (node (node (node (node (lf 1597573) (lf 11274616839) (lf 1597573) (lf 1597573)) (lf 1044931881915941000) (lf 6241755205) (lf 9372026984762366017710)) (node (node (lf 1187977) (lf 126455112319016) (lf 1187977) (lf 1187977)) (lf 8855234388183685070992) (lf 1818822) (lf 17249050865)) (node (lf 88520954912905) (lf 1414162721943142426) (lf 6376104017) (lf 3375413)) (node (lf 87650737709102135901454371) (lf 5570650179) (lf 1062978719843958954) (lf 3211631))) (node (node (node (lf 73735) (lf 16644104312) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 5436465223) (lf 9445818464107210014928)) (node (node (lf 10403111059) (lf 102266795671606) (lf 10403111059) (lf 10403111059)) (lf 12282388643) (lf 122610379350219) (lf 3383707)) (node (lf 120409073885339) (lf 11658900734477227884572) (lf 15504007363) (lf 3277117)) (node (lf 3557105701) (lf 14295867589) (lf 8389501005) (lf 3449251))) (node (node (node (lf 368669) (lf 14228267092) (lf 368669) (lf 368669)) (lf 12684992677) (lf 16040714439) (lf 2097401)) (node (node (lf 99516339626131) (lf 139650460008506) (lf 99516339626131) (lf 99516339626131)) (lf 99517749035156) (lf 68725718605901) (lf 3424531)) (node (lf 12684861595) (lf 139100905971869) (lf 128108608643271) (lf 3342667)) (node (lf 56628540137507) (lf 15638077637) (lf 62129856929895) (lf 3506559))) (node (node (node (lf 647199) (lf 98966247473176) (lf 647199) (lf 647199)) (lf 16040452263) (lf 12470404363979179180050) (lf 25636626542)) (node (node (lf 100615985504407) (lf 136354877866086) (lf 100615985504407) (lf 100615985504407)) (lf 31339772715033) (lf 1826911) (lf 3195173)) (node (lf 1302679) (lf 17114259631) (lf 1117024664621465768) (lf 3375461)) (node (lf 26940786663461) (lf 129206375243971) (lf 132507192090855) (lf 15435874309)))) (node (node (node (node (lf 1335443) (lf 12214255623) (lf 1335443) (lf 1335443)) (lf 58827831861283) (lf 13758980293) (lf 9372022478413690945710)) (node (node (lf 1204243) (lf 138549740404776) (lf 1204243) (lf 1204243)) (lf 3557187619) (lf 14899789974) (lf 3187075)) (node (lf 87971199107208) (lf 12550824091) (lf 761937) (lf 3522869)) (node (lf 15235063971) (lf 15235326147) (lf 68727060930667) (lf 3408241))) (node (node (node (lf 1122439) (lf 17046757502) (lf 1122439) (lf 1122439)) (lf 4094009387) (lf 6375989323) (lf 9445818464106941382832)) (node (node (lf 1220629) (lf 128655075131446) (lf 1220629) (lf 1220629)) (lf 6863008549520194945170) (lf 122060556427466) (lf 3178765)) (node (lf 837756402579759250) (lf 16980091067) (lf 1053968771877191842) (lf 3195205)) (node (lf 99517145063587) (lf 1468216364241534982) (lf 132507057873101) (lf 3219847))) (node (node (node (lf 1286289) (lf 15436226662) (lf 1286289) (lf 1286289)) (lf 1433647) (lf 7583965263) (lf 208915598770268)) (node (node (lf 117108525703317) (lf 131955623329876) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501828646) (lf 8389369885) (lf 3227927)) (node (lf 14832345237) (lf 1532063) (lf 1071984270166769830) (lf 3227987)) (node (lf 96218610196643) (lf 1044949476048404616) (lf 62129856897103) (lf 10201636888))) (node (node (node (lf 1695889) (lf 119856968712216) (lf 1695889) (lf 1695889)) (lf 62125695672361) (lf 51132995624981) (lf 17249067247)) (node (node (lf 12282159251) (lf 136355146301546) (lf 12282159251) (lf 12282159251)) (lf 66524279119913) (lf 8523604047) (lf 3408169)) (node (lf 2214846489) (lf 2105533) (lf 13355938164705535475786) (lf 3539301)) (node (lf 10920724719606218145828) (lf 129207314800843) (lf 132507192058063) (lf 16107044869))))) (node (node (node (node (node (lf 155655) (lf 16912523388) (lf 155655) (lf 155655)) (lf 92919941079177) (lf 1679437) (lf 131407411994831)) (node (node (lf 1695903) (lf 138548666662936) (lf 1695903) (lf 1695903)) (lf 11879702697) (lf 14765695172) (lf 141304359002353)) (node (node (lf 2214797333) (lf 139654083887216) (lf 2214797333) (lf 2214797333)) (lf 1531963) (lf 17114587355) (lf 3244331)) (node (lf 1335331) (lf 140750106263712) (lf 130307900334251) (lf 3539303))) (node (node (node (lf 172037) (lf 15435874311) (lf 172037) (lf 172037)) (lf 129204227498147) (lf 15906513101) (lf 1657386792661942320)) (node (node (lf 1812127763) (lf 119858847760436) (lf 1812127763) (lf 1812127763)) (lf 3959840803) (lf 1794139) (lf 3293443)) (node (lf 50031738740763) (lf 33539064504349) (lf 811075) (lf 3522871)) (node (lf 8338730055520019054755) (lf 5167947843) (lf 68726792478797) (lf 3391859))) (node (node (node (lf 9739988966106397196292) (lf 12080021521) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315234853) (lf 14027448519) (lf 203416228479026)) (node (node (lf 46732801155093) (lf 116560715481146) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608782372) (lf 1810525) (lf 3326221)) (node (lf 2214830101) (lf 139100906021021) (lf 1603340847549022244) (lf 3211591)) (node (lf 810742502000967812) (lf 1892551) (lf 139104396091565) (lf 3473789))) (node (node (node (lf 1679533) (lf 16643981329) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 16174948557) (lf 140754468831452)) (node (node (lf 7822230220957683957892) (lf 128657491050586) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282388631) (lf 139103053766861) (lf 3375389)) (node (lf 6375596059) (lf 2089135) (lf 16712016103) (lf 3391835)) (node (lf 127005875314855) (lf 58829979623499) (lf 61030076833871) (lf 12214255621)))) (node (node (node (node (lf 9518817198302440767492) (lf 1187975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957412) (lf 7315497035) (lf 140203773452495)) (node (node (lf 270353) (lf 102265856147496) (lf 270353) (lf 270353)) (lf 132503030833321) (lf 120960574849172) (lf 17249067249)) (node (lf 88520954929301) (lf 1414163272303001626) (lf 17114587295) (lf 3211569)) (node (lf 2886000675) (lf 6644342851) (lf 1071986469458690250) (lf 3457387))) (node (node (node (lf 1220741) (lf 16107044871) (lf 1220741) (lf 1220741)) (lf 129205167022243) (lf 8707854109071898132676) (lf 141303419347177)) (node (node (lf 82814444134824463330082835) (lf 136351522422836) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148170915) (lf 12765570287955624935450) (lf 3449251)) (node (lf 120407194837147) (lf 68723570810925) (lf 6913024035) (lf 3440955)) (node (lf 3557072931) (lf 13758931139) (lf 7584194605) (lf 3375481))) (node (node (node (lf 368657) (lf 12482723857) (lf 368657) (lf 368657)) (lf 15906218155) (lf 14966972619) (lf 25233924152)) (node (node (lf 86321931657363) (lf 131953878499386) (lf 86321931657363) (lf 86321931657363)) (lf 99517816152213) (lf 6241869853) (lf 3260687)) (node (lf 6241624093) (lf 16980091053) (lf 1612349146651181094) (lf 3195211)) (node (lf 30239724216359) (lf 15637995717) (lf 1135037413930401964) (lf 3408255))) (node (node (node (lf 647185) (lf 17046683665) (lf 647185) (lf 647185)) (lf 1433771) (lf 5704933395) (lf 139104060407996)) (node (node (lf 10256524826167014998022) (lf 139652607492186) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 31339772813353) (lf 995415378645057692) (lf 3391779)) (node (lf 10671579287) (lf 17114292407) (lf 136905372803241) (lf 3375457)) (node (lf 8486285992611741450374) (lf 12175328513094859710530) (lf 69826438291503) (lf 14228168788)))) (node (node (node (node (lf 1204359) (lf 11275395112) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 7315497029) (lf 8855513644349823500462)) (node (node (lf 1319057) (lf 128654135607336) (lf 1319057) (lf 1319057)) (lf 1466419) (lf 1818774) (lf 17249018097)) (node (lf 720660063086346376) (lf 12685107379) (lf 778321) (lf 3391797)) (node (lf 11208532131) (lf 6644392003) (lf 1071985919098699946) (lf 3285391))) (node (node (node (lf 188423) (lf 16912449543) (lf 188423) (lf 188423)) (lf 1417261) (lf 6376005711) (lf 9445818464107210014896)) (node (node (lf 12013723795) (lf 116560447045686) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 122610379350171) (lf 3178761)) (node (lf 120407194820755) (lf 12685107381) (lf 15504007331) (lf 3350935)) (node (lf 3557138469) (lf 954875284410613892) (lf 8389500973) (lf 3473785))) (node (node (node (lf 630813) (lf 14630469649) (lf 630813) (lf 630813)) (lf 15906218149) (lf 16040845519) (lf 2040040)) (node (node (lf 117108525670547) (lf 119860995244116) (lf 117108525670547) (lf 117108525670547)) (lf 846776247694688404) (lf 68725718605853) (lf 3227925)) (node (lf 14832345243) (lf 9298010295745849426076) (lf 1071984270166999238) (lf 3178833)) (node (lf 56628540203047) (lf 15637979273) (lf 69826572574827) (lf 3539327))) (node (node (node (lf 9961593105864873607174) (lf 100065759117336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1958063) (lf 1744981) (lf 25636626526)) (node (node (lf 10671562903) (lf 138553901154406) (lf 10671562903) (lf 10671562903)) (lf 66524279136297) (lf 6376087631) (lf 3227941)) (node (lf 14966579351) (lf 17114259615) (lf 1925227) (lf 3391845)) (node (lf 31338833174565) (lf 129207314784459) (lf 140203907735787) (lf 15436128358)))) (node (node (node (node (lf 1597587) (lf 12214919222) (lf 1597587) (lf 1597587)) (lf 10994520702001000833058) (lf 14832738507) (lf 1974385)) (node (node (lf 1543675923) (lf 139649252048936) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 991317) (lf 3195139)) (node (lf 87971199090824) (lf 12550758555) (lf 1585318752055590944) (lf 3359031)) (node (lf 11476983971) (lf 13624729795) (lf 62129722712109) (lf 3441009))) (node (node (node (lf 1237127) (lf 10200743953) (lf 1237127) (lf 1237127)) (lf 7315234859) (lf 6375989319) (lf 9445818463007429755056)) (node (node (lf 29138736029715) (lf 131953610063926) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 122060556427418) (lf 3195149)) (node (lf 981871590655615122) (lf 103916399665325) (lf 7315677221) (lf 3227973)) (node (lf 99517413499043) (lf 1630403) (lf 132507057873069) (lf 3375485))) (node (node (node (lf 1417361) (lf 15704342545) (lf 1417361) (lf 1417361)) (lf 3288719403) (lf 7583965261) (lf 208915598770236)) (node (node (lf 117110136316053) (lf 136353669906516) (lf 117110136316053) (lf 117110136316053)) (lf 1396146674501828630) (lf 68725718556701) (lf 3490073)) (node (lf 14832607389) (lf 2089147) (lf 1071983720075411622) (lf 3277139)) (node (lf 100616656707747) (lf 127556637982856) (lf 62129856897071) (lf 11274616837))) (node (node (node (lf 1302663) (lf 126454038577176) (lf 1302663) (lf 1302663)) (lf 11215841098488869093392) (lf 46734814781461) (lf 17249067231)) (node (node (lf 12282224791) (lf 138554169589866) (lf 12282224791) (lf 12282224791)) (lf 66524279119897) (lf 8523603999) (lf 3424553)) (node (lf 10625473221738958618640) (lf 2105521) (lf 13355938164705535475754) (lf 3359079)) (node (lf 10920688686960707141640) (lf 129207314768067) (lf 132507192058031) (lf 16107217008))))) (node (node (node (node (node (lf 548871) (lf 17046683653) (lf 548871) (lf 548871)) (lf 128104447385737) (lf 5436448843) (lf 131407411994799)) (node (node (lf 1695919) (lf 139648178307096) (lf 1695919) (lf 1695919)) (lf 132503030849705) (lf 120960574849172) (lf 17249067261)) (node (node (lf 1677893641) (lf 138555109113976) (lf 1677893641) (lf 1677893641)) (lf 33539064487979) (lf 14967070879) (lf 3260715)) (node (lf 2617548835) (lf 4765294659) (lf 130307900137643) (lf 3359083))) (node (node (node (lf 303109) (lf 15436144742) (lf 303109) (lf 303109)) (lf 129205167038635) (lf 14832738501) (lf 1657386792527724592)) (node (node (lf 5570224147) (lf 126455917625396) (lf 5570224147) (lf 5570224147)) (lf 3959840787) (lf 51133398278171) (lf 3326211)) (node (lf 50031738707987) (lf 68723570860085) (lf 811043) (lf 3211577)) (node (lf 1351717) (lf 5704818755) (lf 68726792478765) (lf 3424627))) (node (node (node (lf 11342651529) (lf 12080783412) (lf 11342651529) (lf 11342651529)) (lf 7315365933) (lf 14966989007) (lf 1859763)) (node (node (lf 46732801187861) (lf 119859250413626) (lf 46732801187861) (lf 46732801187861)) (lf 11363464596172608782356) (lf 6241869909) (lf 3162383)) (node (lf 4093911069) (lf 12685058221) (lf 195720318058532) (lf 3227975)) (node (lf 1368103) (lf 13893165251) (lf 1135039063399416012) (lf 3506557))) (node (node (node (lf 918828892453732484) (lf 16644186232) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468967) (lf 1080978823360118928) (lf 140754468831420)) (node (node (lf 1237015) (lf 131956025983066) (lf 1237015) (lf 1237015)) (lf 100617327796375) (lf 139103053766813) (lf 3490077)) (node (lf 6375596055) (lf 2089119) (lf 136904835915945) (lf 3440987)) (node (lf 127005875298467) (lf 58829979639883) (lf 69826438324303) (lf 12214902838)))) (node (node (node (node (lf 1204357) (lf 10200743943) (lf 1204357) (lf 1204357)) (lf 1044928033423917192) (lf 5436448837) (lf 140203773452463)) (node (node (lf 401425) (lf 116559507521576) (lf 401425) (lf 401425)) (lf 16174686381) (lf 120960574849172) (lf 141304224751857)) (node (lf 84122774184073) (lf 1414163272302936090) (lf 1144036915530023070) (lf 3244337)) (node (lf 3422871587) (lf 5033746499) (lf 1071986469458690218) (lf 3342701))) (node (node (node (lf 1351813) (lf 16107233392) (lf 1351813) (lf 1351813)) (lf 837765199746654370) (lf 1695823) (lf 132507057856689)) (node (node (lf 10134659219) (lf 138550545711156) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 12765561280206010400794) (lf 3482023)) (node (lf 102814874558611) (lf 68723570810909) (lf 7181459523) (lf 3178813)) (node (lf 29140078370853) (lf 14295802051) (lf 68727060930637) (lf 3408249))) (node (node (node (lf 630801) (lf 12483436602) (lf 630801) (lf 630801)) (lf 11879686309) (lf 16040714443) (lf 17181909224)) (node (node (lf 99516071190675) (lf 136351925076026) (lf 99516071190675) (lf 99516071190675)) (lf 103366241173668) (lf 51133398294605) (lf 3293455)) (node (lf 85837127663781805736280084) (lf 16980091037) (lf 1612345298024710182) (lf 3244363)) (node (lf 56628003282983) (lf 15638077639) (lf 1135039063399170220) (lf 3441023))) (node (node (node (lf 253959) (lf 17046839422) (lf 253959) (lf 253959)) (lf 16040452267) (lf 6107586627) (lf 2089087)) (node (node (lf 100615582834835) (lf 128658296356966) (lf 100615582834835) (lf 100615582834835)) (lf 31339772813337) (lf 1135028616763637916) (lf 3457315)) (node (lf 1302683) (lf 17114292399) (lf 16175145129) (lf 3490145)) (node (lf 8486322024707295297670) (lf 129206509478091) (lf 110620845065368920025317422) (lf 14630469637)))) (node (node (node (node (lf 1335431) (lf 12080021511) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 7315628109) (lf 9372026984762365821102)) (node (node (lf 1450129) (lf 131952670539816) (lf 1450129) (lf 1450129)) (lf 3691421747) (lf 1622166) (lf 1157564759124410608)) (node (lf 87971199107220) (lf 12685107355) (lf 778273) (lf 3424565)) (node (lf 11476967587) (lf 13356277955) (lf 1941613) (lf 3309935))) (node (node (node (lf 319495) (lf 16912539772) (lf 319495) (lf 319495)) (lf 3288703019) (lf 7449747535) (lf 8892402629997261095088)) (node (node (lf 12013756563) (lf 119858981978166) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 121510733373595) (lf 3211529)) (node (lf 120409073901723) (lf 12685107373) (lf 15772442819) (lf 3547567)) (node (lf 88253503491431971867082756) (lf 1630279) (lf 110016824881924623630434348) (lf 3506553))) (node (node (node (lf 630829) (lf 14630920282) (lf 630829) (lf 630829)) (lf 15906349229) (lf 8781650092566125297862) (lf 17181909224)) (node (node (lf 117110136283283) (lf 126458065109076) (lf 117110136283283) (lf 117110136283283)) (lf 103366241058964) (lf 8389369941) (lf 3277077)) (node (lf 14832378013) (lf 1532087) (lf 1071984270166999206) (lf 3211601)) (node (lf 88858040197222780681601030) (lf 127557309087940) (lf 62129856929839) (lf 1187973))) (node (node (node (lf 1302673) (lf 102264782405656) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 5704933445) (lf 210015244632158)) (node (node (lf 12282175639) (lf 139653412798566) (lf 12282175639) (lf 12282175639)) (lf 66524279136281) (lf 8523604059) (lf 3211559)) (node (lf 1826975) (lf 1144016572148727966) (lf 59930565173291) (lf 3424613)) (node (lf 31339370061863) (lf 120410416439491) (lf 132507192090831) (lf 15704342533)))) (node (node (node (node (lf 1597603) (lf 14227767303) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 15906480331) (lf 1657386792662171728)) (node (node (lf 1812111379) (lf 100067638165556) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 696345) (lf 3219847)) (node (lf 1269787) (lf 846779546229620890) (lf 1859683) (lf 3408183)) (node (lf 12013854883) (lf 15235342531) (lf 8389501035) (lf 3457393))) (node (node (node (lf 1368199) (lf 10201735192) (lf 1368199) (lf 1368199)) (lf 3288703013) (lf 7449731143) (lf 811091)) (node (node (lf 46731190509587) (lf 136351656640566) (lf 46731190509587) (lf 46731190509587)) (lf 33538661834789) (lf 999920078253801626) (lf 3244301)) (node (lf 1286173) (lf 103916399665309) (lf 195720318304324) (lf 3293509)) (node (lf 99517413531813) (lf 15503777987) (lf 139104127639757) (lf 3391869))) (node (node (node (lf 1679505) (lf 15704662122) (lf 1679505) (lf 1679505)) (lf 3288719399) (lf 12396716465226540220432) (lf 208915598639164)) (node (node (lf 117110136348821) (lf 138552693194836) (lf 117110136348821) (lf 117110136348821)) (lf 11437233557518980268054) (lf 121510733455565) (lf 3195163)) (node (lf 8117414157133615939732) (lf 1499311) (lf 136905372803303) (lf 3424597)) (node (lf 127004935774371) (lf 127557309087880) (lf 69826572574799) (lf 11275378728))) (node (node (node (lf 1433735) (lf 128653061865496) (lf 1433735) (lf 1433735)) (lf 11216124826914795126800) (lf 6241820741) (lf 17114718431)) (node (node (lf 6715326495144419672198) (lf 139653681234026) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279021593) (lf 69825364451407) (lf 3457321)) (node (lf 10805829785) (lf 2105505) (lf 13355938164705535279146) (lf 3408231)) (node (lf 10920724715757726105608) (lf 981897982156300482) (lf 140203907735759) (lf 16643981317))))) (node (node (node (node (node (lf 286739) (lf 17046741118) (lf 286739) (lf 286739)) (lf 128104984289417) (lf 5167996997) (lf 140203773485263)) (node (node (lf 927837191354318982) (lf 98967321215016) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686383) (lf 14765695124) (lf 141304358969585)) (node (node (lf 3825410069) (lf 139654620758136) (lf 3825410069) (lf 3825410069)) (lf 33539064487963) (lf 140202699612367) (lf 3309867)) (node (lf 2885984291) (lf 5033730115) (lf 131407411962059) (lf 3391851))) (node (node (node (lf 565253) (lf 15704342535) (lf 565253) (lf 565253)) (lf 129204361715875) (lf 15906480325) (lf 141303419363565)) (node (node (lf 3422773267) (lf 128654940913716) (lf 3422773267) (lf 3422773267)) (lf 12282405043) (lf 12765570287955625001034) (lf 3350935)) (node (lf 10404224882845128286226) (lf 68723570860077) (lf 7181492323) (lf 3359035)) (node (lf 29139809902627) (lf 5704884293) (lf 8389533805) (lf 3473779))) (node (node (node (lf 6198790635083801870468) (lf 12214255633) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686315) (lf 16040730831) (lf 1851570)) (node (node (lf 83417800140907063963435012) (lf 126456320278586) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363446580124630417428) (lf 6241869901) (lf 3211535)) (node (lf 4093878293) (lf 12685058205) (lf 1892455) (lf 3342663)) (node (lf 30239321546787) (lf 15503777987) (lf 1135039063399415980) (lf 3359103))) (node (node (node (lf 253969) (lf 16912449553) (lf 253969) (lf 253969)) (lf 1450159) (lf 6107603027) (lf 140754468700348)) (node (node (lf 30238247673875) (lf 136354072559706) (lf 30238247673875) (lf 30238247673875)) (lf 12282290327) (lf 139103053717709) (lf 3178785)) (node (lf 1319071) (lf 12550856879) (lf 15638257833) (lf 3490139)) (node (lf 127005875364007) (lf 58829979607107) (lf 69826438324271) (lf 12482723845)))) (node (node (node (node (lf 1335429) (lf 10201653272) (lf 1335429) (lf 1335429)) (lf 1044931881915957384) (lf 6241787981) (lf 9372026984762366017742)) (node (node (lf 663569) (lf 119858042454056) (lf 663569) (lf 663569)) (lf 16174686377) (lf 14966907031) (lf 17249050873)) (node (lf 88520954929289) (lf 11584825526706189451290) (lf 778333) (lf 3309873)) (node (lf 6644129827) (lf 5570617411) (lf 1071986469458493610) (lf 3162479))) (node (node (node (lf 1613957) (lf 16643981319) (lf 1613957) (lf 1613957)) (lf 1053937981860438178) (lf 5436465227) (lf 141303419347153)) (node (node (lf 10403094675) (lf 139650057355316) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 12765570287405265141786) (lf 3547567)) (node (lf 120407060603027) (lf 11658617006051033448476) (lf 15772475619) (lf 3244349)) (node (lf 3020234789) (lf 117111747289283) (lf 68727060930605) (lf 3424633))) (node (node (node (lf 368645) (lf 14227767313) (lf 368645) (lf 368645)) (lf 15906250925) (lf 14966972615) (lf 17181909224)) (node (node (lf 117108257235091) (lf 138550948364346) (lf 117108257235091) (lf 117108257235091)) (lf 103366241173652) (lf 68725718605909) (lf 3326223)) (node (lf 10537361557) (lf 139100905971885) (lf 1612349146650951718) (lf 3293515)) (node (lf 56628540153895) (lf 15637995657) (lf 1957999) (lf 3473791))) (node (node (node (lf 385055) (lf 92369177608216) (lf 385055) (lf 385055)) (lf 1433767) (lf 6107586579) (lf 210015244632158)) (node (node (lf 10268893331) (lf 131956831289446) (lf 10268893331) (lf 10268893331)) (lf 66524279136309) (lf 1135028616360984732) (lf 3522851)) (node (lf 14966579355) (lf 17114292383) (lf 16712016041) (lf 3514795)) (node (lf 1384489) (lf 120410282221763) (lf 110621361578709332567638062) (lf 14630821978)))) (node (node (node (node (lf 1597575) (lf 12080701492) (lf 1597575) (lf 1597575)) (lf 58827831894059) (lf 14027432139) (lf 9372026984762097385646)) (node (node (lf 1712273) (lf 136350717116456) (lf 1712273) (lf 1712273)) (lf 3959857203) (lf 14899789974) (lf 3162371)) (node (lf 84122707067016) (lf 12550824107) (lf 6376005665) (lf 3473717)) (node (lf 12013838499) (lf 13624713411) (lf 7584194667) (lf 3375473))) (node (node (node (lf 581639) (lf 17046683655) (lf 581639) (lf 581639)) (lf 3020251173) (lf 5302214727) (lf 9445818464107209818288)) (node (node (lf 801725406134829203) (lf 126456051843126) (lf 801725406134829203) (lf 801725406134829203)) (lf 12550824083) (lf 122610245001371) (lf 3227913)) (node (lf 120409073868947) (lf 12685107357) (lf 15772442787) (lf 3178821)) (node (lf 95119098552483) (lf 56630151012419) (lf 139104396091627) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 15435874321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8707709976289488486564) (lf 1712209) (lf 2072701)) (node (node (lf 99516339658901) (lf 128657088397396) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 8389369933) (lf 3211543)) (node (lf 12684861589) (lf 1532079) (lf 1044962122311188646) (lf 3162451)) (node (lf 88859811084653856798556166) (lf 114362498449544) (lf 69826572574823) (lf 10200743941))) (node (node (node (lf 1433745) (lf 116558433779736) (lf 1433745) (lf 1433745)) (lf 62125695688745) (lf 5704933397) (lf 210015244632158)) (node (node (lf 10671546515) (lf 131957099724906) (lf 10671546515) (lf 10671546515)) (lf 31339638497305) (lf 6376087583) (lf 3227943)) (node (lf 1318945) (lf 1548465) (lf 61030076801067) (lf 3457381)) (node (lf 31339370061861) (lf 129206509461699) (lf 132507192090799) (lf 15704563818)))) (node (node (node (node (lf 873787397950718084) (lf 14228185172) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318609451) (lf 14027432133) (lf 1657386792662171696)) (node (node (lf 3422724115) (lf 102266661453876) (lf 3422724115) (lf 3422724115)) (lf 3691405347) (lf 991257) (lf 3227907)) (node (lf 50029859676187) (lf 1548349) (lf 843875) (lf 3424567)) (node (lf 15235080355) (lf 1017924579749298371) (lf 7315742797) (lf 3482023))) (node (node (node (lf 1630343) (lf 11274616849) (lf 1630343) (lf 1630343)) (lf 4094042157) (lf 7449862223) (lf 811059)) (node (node (lf 46732801122323) (lf 138550679928886) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834773) (lf 120960977551514) (lf 3260685)) (node (lf 1946378261) (lf 139100906021045) (lf 195720318304292) (lf 3342661)) (node (lf 774711505958748292) (lf 1695943) (lf 139104127639725) (lf 3416479))) (node (node (node (lf 1417373) (lf 16107044881) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 14027448525) (lf 1711436585126035516)) (node (node (lf 6641530511650192507012) (lf 139652204838996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396146674501730326) (lf 139103053766869) (lf 3244315)) (node (lf 6375612447) (lf 1499295) (lf 16175145191) (lf 3178841)) (node (lf 100617059377319) (lf 127557309071496) (lf 69826572574767) (lf 12080021509))) (node (node (node (lf 1695879) (lf 131951596797976) (lf 1695879) (lf 1695879)) (lf 11216124826914660876304) (lf 12544200348022960848916) (lf 140754603065566)) (node (node (lf 1253401) (lf 136355548954736) (lf 1253401) (lf 1253401)) (lf 11511308765289750265880) (lf 69825364451359) (lf 3162411)) (node (lf 10805813401) (lf 12685025441) (lf 13355938164155175485482) (lf 3424615)) (node (lf 10920724719606218145800) (lf 1053955576194228418) (lf 140203907735727) (lf 16644087928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1222485c0db0911 0x78c2ab490d81aa 0x244607a8494921f 0x244e1cc83970b15) (w 0x196448ac6ab0f81 0x24663638072922f 0x1ee4363491b8d3a 0x247600580730d36)) (q (w 0x124248fc1d103a6 0x191448749218786 0x248e28384b8921f 0x16f4032492587f2) (w 0x1edc3a949278b7e 0x1f2438d49298e92 0xb64496c7ab1257 0x24c63db8696925f))) (q (q (w 0x15c34b87b70d71 0x7a49ac00b1267 0x164c49bc5350a6e 0x1a5e34b800a9273) (w 0x1aea49dc5d10a95 0x24fe02b893d8d3a 0x107403249418d8e 0x250e2c6859304aa)) (q (w 0x251615a82b7003d 0x1924a3c343124d 0x6cc499494989c6 0x14bc32349338016) (w 0x25360e782d89297 0x12ea3bbc6ad0eed 0x5d425d494f826e 0x254e3cf878092a3)))) (q (q (q (w 0x1dcc4aac7bf0f59 0x17f4341867e92af 0x256e20e866292b3 0x21a4aec533003d) (w 0x1f243c2495f84e6 0x14842ce85788f0b 0x258e2f8859292c3 0x15ea4b2c5f9010d)) (q (w 0x164a4b3c5210b2e 0x11444af49698456 0x1d243db873692bf 0x25b612d821a92d7) (w 0x1a7434d85230015 0x256e20d895a8d3b 0x15a4b7c34500c9 0x14fa4b8c5ad0b5e))) (q (q (w 0x1f243bd49738a3e 0xb1c2a6871112eb 0x25de14a82eb039e 0x25e614b83250585) (w 0x1252382c7930e09 0xd24332497b8786 0xba24bfc68512fb 0x25543894981854e)) (q (w 0x1d163d4874492ab 0x1f324c1c3c30aad 0x8c16349858f62 0x1a143314987804a) (w 0x1c9e35887269313 0x1ea437b498b8612 0x26363cf87b28def 0x19724c7c51f0a81))))) (q (q (q (q (w 0x140c24c49918992 0x1ebc3d8879a9327 0x265e4ba87aa932b 0x1eac4ccc7c90f8d) (w 0x1c5a4cec6711337 0x1a3c328499f8eee 0x1efc38982c69343 0xd2c03249a38f5a)) (q (w 0x1abe3578718934b 0xe0a38cc5cf0aa9 0x141424c49a7851e 0x26364c686fc9353) (w 0x1df24d5c4f50ce5 0x1efc3de49ad8d52 0x26c62738662935f 0x26ce36e87b90dad))) (q (q (w 0x13024dac3af0905 0x1bf24dbc50107f2 0x254c2a549b98d5a 0x1e5c30f49bb8f66) (w 0x25ca4dec7c70d62 0x1ee436e49bf8b4e 0x1cc09486c70dbb 0x19cc21f86709383)) (q (w 0x27162b786529387 0x1aac4e3c7af0c95 0x272e3d5864a9393 0x19c44e6c7c70d62) (w 0x27464e68672939f 0x120a4e9c6ab0f5d 0x15a432649d58762 0x27664c2867093af)))) (q (q (q (w 0x276e32585d71339 0x19236dc76f0db5 0x1efc3b949dd8b86 0x27864e6866e93bf) (w 0x192a4f1c7bf0e25 0x10d433749a39346 0x27961da8548886b 0x21a4f3c55d0c99)) (q (w 0xf0c2a949e984de 0x147c2eb854a93d7 0x27be28f854c93db 0x175c4f8c51f0a91) (w 0x27d648a871493e7 0x263a4fbc5c113b9 0x15024fcc027004a 0x27ee3e386b10ee2))) (q (q (w 0x1dc24fec9f50cb9 0x1ec437d49ff9332 0x28062f4866e8df7 0x27ba501c3490ccd) (w 0x272e4e586b10ef6 0x1962502c295058d 0x27e43f84a078b4e 0x282e09b84c09413)) (q (w 0x1b3a506c3250615 0xb32353c0730d4e 0x10d2367c2a90666 0x169c32d44358866) (w 0x28464ba8770941f 0x1964509c9990f75 0x1ac43e38676942b 0x28663b885d7142f)))))) (q (q (q (q (q (w 0x249a50dc52f0aa5 0x199c33282cf02b2 0x287e3d6864a943b 0x7142aa4a218d52) (w 0x28962ce87f49447 0x1c4a513c1c50ab5 0x17e42a947139442 0x28a61df84969443)) (q (w 0xb32515c1db05d1 0x7641064a2d8326 0x55421489dc945f 0x1ab43d9864a93bb) (w 0x17ec4b246ad8dfa 0x25961e085528dfb 0x18e2518c349059d 0x28d62fe8a3388c2))) (q (q (w 0x239a4a4c4e51291 0xd2c4a44a3789ea 0x199a51cc6630cca 0x25240328a3b869a) (w 0x28f651c85c30b82 0x7a251fc4250765 0xf1c2a985570bf6 0xf245104a41803a)) (q (w 0x19fc1b2895e9443 0x26961a689a49487 0xe0a522c0b301f9 0x13a44fb4a47863e) (w 0x26c2524c6670cca 0x1a4452489a50b82 0xe5c20c83b29363 0x1d263db87489497)))) (q (q (q (w 0x4941f383e31269 0x86425484a70242 0x1da43ca4a4d842a 0x293e03985ed0d9a) (w 0x14f4528c9170ee9 0x295606182c494a7 0x196252bc3611091 0x1a6434b4a598b3a)) (q (w 0x1a6648d86ba8d2f 0x218248bc9170f5d 0x1ae402b491b8c6a 0x296e2b385528d73) (w 0x295a52ec0c10589 0x102c1f44a5f85de 0xb6a205c57f0af6 0x2504039457f852a))) (q (q (w 0x1a6e3dc869a9283 0x1484530c5970a79 0x29963e6867094c7 0x299e16c89d90e3d) (w 0x14f2534c59d0cb5 0x29ae290859f074e 0x19aa536c1cf0a99 0xe842454a6f8b2a)) (q (w 0x29ce26a865894e3 0x152a53ac4f10971 0xa9c1664a778bc2 0x245648a877494f3) (w 0xb6a53dc1f10c3d 0x17842a44a7d853a 0x1ac43b8853e94ff 0x14e43234a818f8e))))) (q (q (q (q (w 0x2a161ff84c09507 0x14fa543c5210a7d 0x2a263d686a90ee6 0x2a2e2e98a810cdd) (w 0x156a546c1e50aad 0x165c5454a8f83ca 0x174c3374a8b8a42 0x2a4e2e785489523)) (q (w 0xf5a54ac1b1058d 0x2a661d08a97876a 0xe8454dc1b1131d 0x1f54298895c953b) (w 0x6c29c495d9016 0x1e843214a9f8032 0x7442a547a18d62 0x1642774aa18a3e))) (q (q (w 0x3d408c4aa380ba 0x24417d883d154b 0xbbc3254aa78126 0x2aae3d8877e9553) (w 0x1ec438f4aad8f9a 0x1e8a558c7cd155f 0x73c321854b135a 0x2ace0e7854a935b)) (q (w 0x2ad62b788410a3e 0x1dfc24d88650ca6 0x175c33787cd0d56 0xf0c2b183dc956f) (w 0x216455cc0970122 0x126c4324ab7956e 0x14f255bcab71577 0x13c455b4abd8b2a)))) (q (q (q (w 0xf7255bc86d10a2 0x2afe04b809113ca 0x21042cb8a7b1515 0x1dfc55f856f0a96) (w 0x1f3435886ab0f2e 0x175c293866f0f8e 0x191c157822c957f 0x16c00e85350b26)) (q (w 0x1f343374ac180ee 0x1524561c77f0d56 0x2b041d983d7076a 0x175c55f885d0a3e) (w 0x1f5455c88590c2e 0x24403c807700ba 0x21b430d84f1012e 0x2adc42488511576))) (q (q (w 0x17402c84eb0962 0x1a3634689d6956f 0x2adc430849b10ca 0x13aa55bcaa310a2) (w 0x17402c8ab70a06 0x2afe0d88972956f 0x122254fca9f0c8d 0x3541694ac18742)) (q (w 0x2b1e05c8ac0958b 0x1942549c3b51525 0x14dc4b44ac98d02 0x2b2e24f883c92d3) (w 0x2b362e885270a91 0xf5a567c3c30ae1 0x46c2478ad18902 0x25c04980910232))))))) (q (q (q (q (q (q (w 0x2194569cacb156e 0x17428184ed1592 0x137c2864ac980b2 0x2ade55b807900ea) (w 0x281e35487bd140d 0x19744e4c9c90f81 0x2b5e48b864a95ab 0x196456cca130cdd)) (q (w 0x284e509865c95b7 0x20f456ec0db0235 0xbbc17a884515bf 0x162a570c0930122) (w 0x169c4304ae38c2e 0x1ac43e3867295cb 0x1964574c7bb15cf 0x21b44348ae515d7))) (q (q (w 0x1f243cb4ae58d26 0x2192576c61d0f8e 0x13c42618ad315ca 0x1eea55bcac9156e) (w 0x196455a8ac992ea 0x218442c85a70bae 0x29b255ac5691572 0x210442c8a6d8a3e)) (q (w 0x169c430856b0aba 0x1aac3dd877f0cb2 0x1f1e3e387cd0d62 0x245e32585a7122d) (w 0x2adc569865110c9 0x2c49886e6956f 0x1aa43de86588dcf 0x1ac43dd86588d53)))) (q (q (q (w 0xc9432e49318ef6 0x27f64fe82c295a7 0x2b76049809115b9 0x2142572c5a70a79) (w 0x14f2577c4df0936 0x1dec3ba85491532 0x1eec3e086b10d56 0x166404b80910cb2)) (q (w 0x257442c885d0ba2 0x4dc54246ab8a3a 0x17435586b18036 0x1aae55b84c300f2) (w 0x122254cca5910b9 0x166432c4af18172 0x1db63b7876c95e7 0xb6a52bcae114ad))) (q (q (w 0xa7457ac6731562 0x1b26364807295ef 0x8b257cc597150d 0x1e7c3ce4afb928a) (w 0x2bfe1bc82cc95fb 0x2a9e5708aa71091 0x1552580c5d70a91 0x1742764b0383ba)) (q (w 0x2ab43394b0580b2 0x1a3c5824b0793e6 0x19bc4c287a49613 0x147c2eb89858c86) (w 0x2c3607284929617 0x2172584cb090ca1 0x173c2f086370b6e 0x1242587c097012a))))) (q (q (q (q (w 0x2c4e2a48b11876a 0x19bc3e687b10efe 0x2c3e27a8b0f162b 0x2c4a58bca570c95) (w 0x2c5c3d9879f0f02 0x2c24432851f156e 0x2c5e15c86469627 0x21b433f85cf1625)) (q (w 0x2c1442a8ab7161e 0x2c12587c8590a3e 0x266c3374b138d22 0x24845898b0e9337) (w 0x175c58a4b0f956e 0x13d449088590a3e 0x2c5649b86469627 0x173c58cc6850cfd))) (q (q (w 0x1ecc3cf87810a92 0xed452b851f0c96 0x2184589886d0922 0x2c145848865161e) (w 0x216252bcab710aa 0x13ac55b8a571242 0x2bbc52bc05900ba 0x2c2655b8492960b)) (q (w 0x13ba503ca070ef9 0x245c02c805d15c2 0x212458288690986 0x124c07a8aca961f) (w 0x2c3e55b8b0f1627 0x217258dc0b50271 0x175c2e988590a5e 0x13042c4831c963b)))) (q (q (q (w 0x2c7e2d3861c8b13 0x124c41e80f51091 0x2c86325849f15c2 0x2184591c68b0cfd) (w 0x2a12592cab7161e 0x2a62593c01b0162 0x1efc3de8b250be6 0x130c2778b210f5a)) (q (w 0x218455b805900ba 0x295c5778869161e 0xfec0d08afa9533 0x686323858b0b1a) (w 0xb3a577c7350e45 0x35449b4afb81aa 0x217442281a1059e 0x173c2f08293052a))) (q (q (w 0x19c416d8595063e 0x1f3438d86590cba 0x1efc3d887c90f7a 0x192c3d687af0f56) (w 0x17426184ef15c2 0x16c02c87d51016 0x21b44348a5700ee 0x1c6e42c88491532)) (q (w 0x1c6e38d80e51611 0x1c6e38d8ab71241 0x2c1438d8ab71625 0x169c49889f28e37) (w 0x2ae443083b510b2 0x1944349836110da 0x2a6615386469263 0x2b8649b839d1509)))))) (q (q (q (q (q (w 0x2adc26189310921 0x24c6434871b10ca 0x2c7442e85cd0341 0x202c02e85cf0ba6) (w 0x218403b805b0faa 0x19c43e3865290bb 0x1f1e43483b510ba 0x1f1c42ec6930ca1)) (q (w 0x19fa3e3c4911092 0x2c9c26085870d12 0x1f1c43685878c8e 0x2b7407e8a450162) (w 0x202c03c805d0986 0x2adc249893100ea 0x295c551871b10ca 0x124c05885868f8f))) (q (q (w 0x1ac42c481a08b0f 0x21342ca831f0b9e 0x2b4c32c865d0ce2 0x1efc39a87bd0fa6) (w 0x21b416d871d0e46 0x3f417680b10b0e 0x202c03c805d107a 0x1dc03a805b0faa)) (q (w 0x211414a849301ca 0x2b8432341a19092 0x162634989e68b0f 0x186455a86ab1235) (w 0x4e42e5835b10da 0x191c2c3895d126e 0x1e402e81a101de 0x16c02c87d51016)))) (q (q (q (w 0x25c04a807700ea 0x2adc24987c70922 0x219443489311092 0x1762618a570e36) (w 0x25141cd83190981 0x2adc24887d51016 0x19b41ba41a194ae 0x19422c3c07700ea)) (q (w 0x161c43686198d12 0x1c6c432805d0342 0x1c6c43289a11262 0x6863d8877480bb) (w 0x1e622c3c2af0c8d 0x1d72354c61d0d52 0xa5c16146ab8f62 0x1c8e3db878e8e37))) (q (q (w 0x1d76015802f0915 0x1e3e015815713ed 0x1f1e2a48a110a79 0xb0a3eac39707fd) (w 0x1edc362480b933e 0x147c29088ec8d8b 0x24c641880869237 0x202e0d8880b157d)) (q (w 0x24de14b82951161 0x142c4a2c1710925 0xac017848892bb 0x275a4f3ca49133f) (w 0xf44f44a118d0e 0x1e8e3d1864293d3 0xb44166815701c1 0x13a427380649493))))) (q (q (q (q (w 0x2a8e4aa82c294af 0x2a3255ac9d90efd 0x2bb43384a8d8a66 0x5444ad8064956f) (w 0x2b7625d84b904aa 0x1722570c4df0cce 0xc2a576c06100be 0x2c5446b4b05853a)) (q (w 0x2c2640f87eb0b2e 0x2c3e3d8877f0a95 0x14fc2a285230751 0x1d063db87409627) (w 0xbbc58ac3551165 0x171403185c6963b 0x196c4d787988b8b 0x2c8628f854a8b8f))) (q (q (w 0xe7a592c5a711b1 0x127c43b4b2787ee 0x69413a82089653 0x1dcc3cb853f0c3e) (w 0x1df43bd87bf0f92 0x2cae22b83d68ef7 0x2caa596c6cf1141 0x27cc30e83a1076a)) (q (w 0x1dd43bf879d0a7a 0x1f343e787b10f3e 0x1dea595c5d70a3e 0x27cc043801f03b2) (w 0x12441da83bf0776 0x3bc595866f09e2 0x175c28f80f3008a 0x9d40e282088ef7)))) (q (q (q (w 0x14fc30f854b034a 0x1e7c3b9879d0f02 0x147c3d687b30f7e 0x2aa655488a084eb) (w 0x21443f58b090ef5 0x46a3bdc0ef103e 0xeec2484b0982fe 0x2cbe27884909657)) (q (w 0x9ea598c3b50cde 0x115c3d486230e1a 0xe141d483d70e76 0x8240d285410742) (w 0x27cc0e281d3076a 0x1dcc3ce878113da 0x1efc3cf85a90b56 0x7bc3d687b304ea))) (q (q (w 0x19ba13ac5d70a3e 0x1784337470d89e2 0x21a3c0c4f50ee7 0x125424880f3088a) (w 0x11410783dd03c2 0x194a599c5670786 0x11142484b358ace 0x174c50d88d6966f)) (q (w 0x11443b4a1b8b9e 0x2cee26486589673 0x44a59ec0450231 0x6540e14113808a) (w 0x2bc0a780e2967f 0x2d0e19c86649683 0x2d162ca85a711ba 0xb6239cc7b90e71)))))))) (q (q (q (q (q (q (q (w 0x1ea439d4b4784ba 0x15c1d486bd1693 0x15c49e870a9697 0x1da439e493d84f6) (w 0x9ec206870f0752 0x2a39ec61f0c3a 0xe1439e469b8d36 0x2d361c785488e7b)) (q (w 0x18725a7c51d0c8d 0x15ac32a45c78b8e 0x18cc21186388ad7 0x2d4626488d28cab) (w 0x283a5a9c5990cb5 0x271a5aac7bf0f7a 0x9ea4e3c7b105de 0x2d5e32d861f047e))) (q (q (w 0x1b0602b87690d81 0x2d66060832d0589 0x19ca4b8c69912e1 0x99416c4b5b89f6) (w 0xcac26b805696bb 0x2d7e32d8659065a 0x13645b0c32d0cb9 0x2d96125822e96c7)) (q (w 0x25c25b3c3ed0b15 0x1ca4b8cb5b16c6 0x1a645af46c58d8a 0x17742ef897116b6) (w 0x16e42dd80648d33 0x19944ee866692e3 0x16942d1805693bb 0x1b1c3dc86bb16be)))) (q (q (q (w 0x168e5b185e500e6 0x1c522d2c7bf0f0d 0x161425f46c78f62 0x1e1e022811a8e2b) (w 0x1e2a5afc20307b1 0x90439e478b8f3e 0x27cc0e9853d0cb6 0x27b428f85a712e6)) (q (w 0x1dfc3de879d0bae 0x1ec43df879f0eea 0x19c43e687cb0f9e 0x1a3c46c88dd0bae) (w 0x7bc42787e90d26 0xd54459835b11be 0x1dec08c473d91aa 0x9d432582f510ee))) (q (q (w 0x1fa415486cf040a 0x22cc1ad88df109e 0x236c1be837b06aa 0x273a13ac8d50e7a) (w 0x9d43bdc8a105de 0x1cf446d83551166 0x23541ad88df0bae 0xbd459c820e84eb)) (q (w 0x1ebc4f6864b038a 0x22cc13a89d90efe 0x1cf446d837b06aa 0xd6c46f88d90bae) (w 0xfe422a427591aa 0x21dc02283dc8eff 0x15b4230849f077e 0x4dc49c49cf91b6))))) (q (q (q (q (w 0x234c1fc89b70636 0x21c4e782749273 0x207c428835706b2 0xb045a342758e7a) (w 0xcbc5ab8b13052a 0x1ea4398870b0e76 0x1aec35e87930f72 0x187c11f80570d7e)) (q (w 0x169c32c865b0296 0x1cee59a82748d77 0x192c17a8b3310ed 0x19c43e687b10f5e) (w 0x21441e085671436 0x162a39ec8db103e 0x27661fc852f0c06 0xd5c1ac873d010d))) (q (q (w 0xd6c46f881f10a2 0x9d41bd83551166 0x187239ec73b11b2 0x1e7432c86bb081e) (w 0x1e7c3ba871f0f7a 0x1f2c3e787b10f7e 0x159c50d86710f9a 0x7bc42787e90782)) (q (w 0x44c594440f8b4e 0x2d9418e80af0162 0xd6404384610c6a 0x7c40f885106ae) (w 0x191429785330a62 0x207c1ac86fd0fd6 0x21c510856110a2 0xdf41bc837b06ae)))) (q (q (q (w 0x207c1ac873b11b6 0x1cf413a856110a2 0x2cb213ac6510227 0x14fc32581a5163a) (w 0x29943d887750f5e 0x175c089851f168a 0x9d446d835b11be 0x18e235dc8d511b2)) (q (w 0x15aa31cc453088a 0x24e238fc6bb0226 0x207c3f5867309ea 0x1cf60bf83828e77) (w 0xd64043871f139d 0x1aec40f885106ae 0x1c7e2db86648d77 0xd640438303081d))) (q (q (w 0x22cc40f885106ae 0xd6c46f86bb06aa 0x1dd61548a1c881f 0x1f343d887af1552) (w 0x173c2e988d70e76 0x19239dc8510fd6 0x1b3c5768429037a 0xce43ba86650cce)) (q (w 0x237419c873b0ef6 0xd6404387eb081e 0x237c40f885106ae 0x44c1aa88b306b6) (w 0x9d613a88db11b2 0x28ca207c3c90ab5 0x9d414786fd0ac2 0xd6404381130d76)))))) (q (q (q (q (q (w 0x44e40f885106ae 0x164213ac45f07ad 0xfe425c46bb87f2 0x1cee2e98a648dfb) (w 0x1f523bac02f1495 0xac5a0477b8832 0x70601681c08f3b 0x70a0dfc02d037d)) (q (w 0xbc1d941c3805a 0x7ae01e81ea8767 0x7a20f6c03d03d9 0xec07e41e9807a) (w 0x1ebe01f895e81fb 0x25b20c0c0930301 0xe402347bd846a 0xa4604a8290808f))) (q (q (w 0x382071c02b01c5 0xac06f40e18056 0x25e04b84648057 0x28fa06fc03b1489) (w 0x1a3c5a1402f805e 0x1f561248b3e88cb 0x1172063c023018d 0x84021445d811e)) (q (w 0xea601383a88087 0x7521dcc0370771 0xd40eb41d5806a 0x6d601281b483af) (w 0x32213dc08d04f5 0x22c0bd40c98046 0x9fe046827e82f7 0x9f249cc52f12c5)))) (q (q (q (w 0xcc075427d811a 0x257e3488a3c81d7 0x2a7a4b1c03f1485 0x24c4ee40b5816a) (w 0x247e01a891e92db 0x1f1a4e7c0171481 0x1a7c00547c78a3e 0x1a86350800a8d3f)) (q (w 0x2a351c6a30015 0x1afc02b400b8d4a 0x1af635e80568d4b 0x1ca02bc6c300ad) (w 0x1b3403946bf8d96 0x2ae36880aa80e7 0x532361c6e50299 0x1bbc0c8414d8dc6))) (q (q (w 0x1b3637581908d97 0x11c20c8c6ed0321 0x1d5c23846d18eb2 0x11c63ad84708dc7) (w 0x190a372c7a70c85 0x1e7c0c846438f4a 0x1bae3b787668323 0x1b2a361c76f0d85)) (q (w 0x1f243b046cb8e6a 0x1bbe3df87288ddb 0x1b32394c7bf0ec5 0x1efc3d146cd8f7e) (w 0x2ae3d880aa8e6b 0x1bfa321c7b10c85 0x1edc37146ff8f6e 0x1bc63dc86f08dc7))))) (q (q (q (q (w 0x1d2a380c7b90e01 0x1ea435b474b8f72 0x1b4e3d486d28d6f 0x1bca36cc7a90db1) (w 0x1ea434f46f38f52 0x1b463d486d08d3f 0x1a92350c7930d41 0x1e4c35f46a58f26)) (q (w 0x1d3e3b4874e8d7f 0x1ca351c7690d45 0x1ccc00540738ed2 0x15e39980568017) (w 0x7a01dc03b003d 0xe400f407f80fe 0xf601e801e8073 0x7a01fc03f003d))) (q (q (w 0x1f400f407b80f6 0x1cce409801e80fb 0x7a3abc825003d 0x205c00f4759901e) (w 0x1d86414801e8eb7 0x7a3b1c839003d 0x20d400f47679062 0x1dbe40d801e8ed3)) (q (w 0x7a3c9c81f003d 0x4c043401f905a 0x5600a80868027 0x10a00bc017010d) (w 0x11a018c0890062 0xb43ea40438052 0xa60148038805b 0x1d5a01cc7dd0e65)))) (q (q (q (w 0x1f643ac40478fe6 0x1cce3f0875a810f 0x1d8a3abc7f70ec1 0x1ffc3b34759900e) (w 0x1d8640187688eb7 0x1e4a3b1c7e50edd 0x1fec00f47678fd6 0x1da629889ce803f)) (q (w 0x164a3b7c1af12e5 0x194a3c9c58b0496 0x9440df479f8ac6 0x354128c2d1059e) (w 0x109c214848c8f47 0x25e23d2c5cd091b 0x1e4c2e647a78362 0xf42ad47a98b16))) (q (q (w 0x18409c47b1807e 0x1ee64fa865a8f6f 0x1efe19285a70f4e 0x1e8e00c82ad0f45) (w 0x1f261cb83af0f51 0x191a3eac2470b19 0x56424147d9855a 0x13b424147e58912)) (q (w 0x4e425f47f38fca 0x1fee1e9811a8fef 0xb3c16a82ab037d 0x191c0cc82cc9007) (w 0x14c42a9480f8556 0x205e1d683d69027 0x191a40dc3b107ad 0xaac323481f8a6a))))))) (q (q (q (q (q (q (w 0x2302414c537104b 0x20b644d88f514da 0x20c62d3859d11ed 0x14f241ac5210a79) (w 0x273e48d88398b3a 0x4e24eec83511f9 0x17442bc4a1b82de 0x28862ce88fc943b)) (q (w 0x149c53b49dd93ba 0x14c4299803a9467 0x125251ec57112f6 0x154a51fc03f0076) (w 0x1e4c1164a418abe 0x2142258a438b26 0x292e4b8858a948b 0x299611589710b19))) (q (q (w 0x23aa536c1690301 0x167445c4a778992 0x2aa61cb84be953f 0x2c7617a82f310dd) (w 0x2c7444482fd10e5 0x3741a382ce963b 0x116c22c8940965b 0x28fc1ce84949667)) (q (w 0x111422783dc873b 0x142428580169673 0x2d0626488e6967f 0xb625a2c2210b1d) (w 0xbbc4444b47853a 0xbe444e4b57910e 0x192c5abcb5705e6 0x2da60618a9496cb)))) (q (q (q (w 0x1d325b5c51f0e69 0x147c46a4b6d8d3e 0x26b628f89ac96df 0x19cc5b8c7350f95) (w 0x1b6636c86c896e7 0x198c333834d124d 0x1e14526857a96eb 0xa5c39a4b778dda)) (q (w 0x249c4d2866496f3 0x2dd427484e716f7 0x19362b1864c89d3 0x201c43684e911f9) (w 0x2dfe36986bc96fb 0x1b525c0c1251269 0x23e2350c0c90d42 0x2e0e3ff886509d2))) (q (q (w 0x23fa5c2c2f90c95 0x1f2c3374b879362 0x149c2f089849713 0x73c5588b469717) (w 0x1ae2558c67305d6 0x4841f58b8d8e92 0x2e2c2948405085e 0x2e3e32184a70952)) (q (w 0x1a7c38d83230d79 0xa5c4c381c903e2 0x73c5194b91806a 0x2e563a087369727) (w 0x2e5e19081ad0585 0x27ac22981730a19 0x1cd25ccc92112f6 0x2e762968b9b88da))))) (q (q (q (q (w 0x15025cfc0f50925 0x2df405c85211582 0x1eb44ef89e3058e 0x226c0d882f90c96) (w 0x2b1c1634ac1852e 0x2b1e4ef89e30a82 0x2b045bec651120d 0x2b1a560c8af1212)) (q (w 0x1eb42908ba18362 0x2e8e17c82970c96 0x19443ff8865170d 0x2e1e5d181b11516) (w 0x2e9642b88231281 0x239a5d3c92111c1 0x2eae27a8ba98ca2 0x1eaa5c3cba3170e))) (q (q (w 0xbe44e84ae795ce 0x2eb632889049747 0x2e1c47484f51746 0x24445ab4b879582) (w 0x21bc2a4864b076a 0x1f3424f8aab13a6 0x2ebe27a85e10cde 0x25ea5d8cb5713a1)) (q (w 0x127c4378bb381ea 0x14845d788911762 0x194444b4baf89ea 0x2e1c4478baf176b) (w 0x13a44494b879582 0x2e1c44c88410fba 0x2ebe3288b828fbb 0x13a44714bad975a)))) (q (q (q (w 0x13d43f7885511d2 0x16d402b878c8fdf 0x6c428f8ac690ab 0x130c31e84a8976f) (w 0x2e43948487158e 0x24fa5dcc9e3058e 0x2eee2a089190826 0x1f745d687ef1745)) (q (w 0x1a7a3eecac1170e 0x26c445447ef88de 0x1f843d589991522 0x2b0c53f4b87908a) (w 0x25ec1da88a50bc2 0xbf443880f5092a 0x22ac5c3864b16ae 0x13d444385210ca2))) (q (q (w 0x2e1c27488a6970f 0x1f8442288ad1146 0x2c323eecac10fba 0x3d408a47e189e2) (w 0x2c3624d88969583 0x5ea5c3c88d0ca2 0x11ac34b46e78dce 0x10bc1f54bad88d2)) (q (w 0x5ec28d8405177b 0x1a6c00586e90ea2 0x48c1c985210a4a 0x129c090817b824a) (w 0x190c24e83938952 0x239c23384c509ea 0x194446d87fd105e 0x1f2c39487cd052e)))))) (q (q (q (q (q (w 0x19c2202c7d10eda 0x2eac33946e98bae 0x2e8c5c34405880a 0x18f423d8540970f) (w 0xa5c5cb447b858e 0x234a5d5c2f9172f 0x2e1c27a8bbf8936 0x241a202c7dd080a)) (q (w 0x2f063288b878936 0x10163ee840511be 0x154a5e1c5d30ce1 0x126c4554bc58be2) (w 0x10144508bc78ca2 0x137c24344058fba 0x2f260578a1a8fbb 0x55c032895b097e))) (q (q (w 0x9543ae8ae10fba 0x2f2e26f86670cc6 0x19925e6c44b0ef5 0x13945bd4bcf924e) (w 0x235c5bacb7509c6 0x6c44af88d91516 0x235a5bdc7eb10a2 0x2b743314bd1950e)) (q (w 0x98c4e04add8cce 0x2f4e05c84869383 0x2f5e3638bd5858a 0x109c25f8bc90915) (w 0x2b741a689a512b6 0x198c3ae83031082 0x1c6a5e4c4df0cce 0xc7c3e686c70362)))) (q (q (q (w 0x15125ecc4df0cce 0x2a4447f4bdb8362 0x1d744328b8312be 0x1c4c38d4bdd89be) (w 0xc7c5ee8bdf8362 0x2f765e484df0cce 0x13c45708bdf10c9 0xc7c3ae8bd917ba)) (q (w 0x2f2426f86670cc6 0x23fc0d88a8a95c3 0x2e0c56e895f09e2 0x2f2457082f910ca) (w 0x2f42545c4df0eba 0x19942ca85bf0362 0x1eb44a489df0696 0x2dec278864b15ba))) (q (q (w 0x223417c87eb10a2 0x2afc2f58bba8697 0x18723f5c1b10a3e 0x236a56ec5a908b6) (w 0x2f7a1a5ca8b0696 0x137c17c8667063e 0xd2c44d88df120e 0x22645d189048697)) (q (w 0x2b8649088f29517 0x2b825bdc9990ce1 0x2f7c191899d0fd6 0x277c40088671066) (w 0x192c3d689e31756 0x13c444c890505f2 0xc2a4cec4f909f6 0x2a2a5c1c2c5027e))))) (q (q (q (q (w 0x4c01e499d933a 0x26744844a8b802e 0xd2e20286510696 0xa5c19180c50589) (w 0x14dc111858c933b 0x11a429686429747 0x187413b8b328a5b 0x46c41e42778c3e)) (q (w 0xc225d5c0910126 0x2eee377830b1382 0x3aa5e4cb9f1179 0x1b6616d8b5d0db2) (w 0x218c36c8bbb0e39 0x267416280bf105e 0x28c1854bbb852e 0x24ac39382db0db2))) (q (q (w 0x20bc4318bbb0e22 0xe2c39a4bbb852e 0x2f4613189408717 0x2f6612f826503f1) (w 0x30c44086d91791 0x2f76431882f017e 0x3d45f0c2db1179 0x2f8e1e1849501ca)) (q (w 0x11dc39a851f11e2 0x1f2c3638aaf058e 0x277c3f544778f9a 0x2f741e1871d11e2) (w 0x218c41787fd0922 0x147c191832112ee 0xf0c45e88f11776 0x124c24880f5076a)))) (q (q (q (w 0x19c427884fb09f2 0x127444084770ce6 0x11de0d882970946 0x8024bbc52111f1) (w 0x11da5ddc089011a 0x11de3288b0d0936 0x2f760f283c91515 0xeec00a80130eb5)) (q (w 0xd7c24984950a02 0x219444080f506ba 0xbac17c82f7117a 0x194458684770ca2) (w 0xac4159875888ef 0x11de23b8bc097cb 0x19ca1a5c34b080a 0x1c743e582db0fc2))) (q (q (w 0x2f9e0cd822c9783 0x2fa6234846b0d35 0x1a725ebcbd70f99 0x157c4f5469d8a4a) (w 0x229c2e988a897d7 0x22a42eb88a497db 0x2fc629088a697df 0x22b45e38bcb1141)) (q (w 0xc0c202834b108a 0x101636387a68697 0x2f2e5698bc78f82 0x267416280bf0251) (w 0xbac5e44bf3852e 0x220448c86dd17e6 0x126c24e882f10c6 0x1f0436384a3064a))))))))) (q (q (q (q (q (q (q (q (w 0x2c345e4c4d515a6 0x2c3627c84fb09e2 0x8725f9c0c50591 0xbe45ef4bf58aee) (w 0x8ec4c5871097ef 0x2fc164498b972e 0x1440d6812917f3 0xc240c78577043a)) (q (w 0x1b1c32187270616 0x2fee14b87c10f76 0x98c18484050e55 0x1f32395c297064a) (w 0x2df2202c673080a 0x242384b7d85f2 0x1b840944bfd800e 0x2e5c16286a5013a))) (q (q (w 0x2e7c43b4bff852e 0x872601c8b31803 0x13c45cf45758aea 0x301e0d682c8980b) (w 0xb22604c5e111e1 0x302e0d88bd397a6 0x30361928bf711b5 0x262a5bfcb7f0191)) (q (w 0x2ffc185498b852e 0x1f343e586c70dde 0x24fc48c872b0ce2 0x2b4c32d84d71316) (w 0x13e427d8297064a 0x19c405d89c08e57 0x2664162830b0612 0x1f043dd86c70e4e)))) (q (q (q (w 0x13ec14b83250e56 0x27d45ac4c0f89f2 0x26bc5e04b5996c6 0x128c14b872b1823) (w 0x304e40e884f0fd2 0xc2c0b084d717fd 0x26bc37782db15a6 0x1f343e586c7155e)) (q (w 0xa5c1928c130ce6 0x304e42787e90946 0x1eec36387271705 0x30325c1cb630f82) (w 0x143c5694c0d8ca2 0x218a202c405182b 0x1b440028c0f093e 0x32410e85770c86))) (q (q (w 0x1b7c37086d30e0a 0x27413184fb0252 0xc243388673034e 0x1c6c5cb82c50616) (w 0x1b1c3938999130e 0xc9420287c10f76 0x2e0a002c4a3052e 0xc2a202c297064a)) (q (w 0xb6c094871d0dde 0xc01988190dc2 0x101414b872b0d4a 0x196c4c58ad309ae) (w 0x19ca2bbc4fb064a 0x2b4c2618c1517ae 0x30345e38297064a 0x22f460288808da3))))) (q (q (q (q (w 0x1d6a382c6510dbf 0xd74498472b802a 0x322498c5050a02 0x1b4c0d882c9013a) (w 0x19443fe88630d7a 0x2d8c32d84d70476 0x26bc14b832515a6 0x1b1c377830b0612)) (q (w 0x1c1433987cd0f96 0x1b4417582f905ee 0x2f42368c297064a 0x1c6c18486710486) (w 0x1eac4f186ef1332 0x2702382c2970f5a 0xc2c1848671013a 0x1b1c3938999058a))) (q (q (w 0x13e460a87c10f76 0x20fc14b832509f6 0x8724c3c4051022 0x4a4534898b80de) (w 0x1b0435287070dc2 0x8dc0c3809d09ae 0xb14569830b0612 0x1b1c4d786ef0e36)) (q (w 0x261c33987cd0f96 0x20fc14b8325080a 0x301443749878fb6 0xe24e0cb5705f6) (w 0x5c0098bd1802a 0x2e7c282850106ba 0x21045ab82fb10de 0x1b444c38bb51083)))) (q (q (q (w 0x1b4623b84a30696 0x2f524c3c32517bd 0x23d25dac4c3052e 0x120c1d0864d1536) (w 0x1c5c3bb88df0986 0x241c1928ad3176a 0x2f1c46f889b130e 0x11dc368889b0696)) (q (w 0x584051812888ef 0x226c5be847682c3 0x202400544778da2 0x19361f5875100ae) (w 0x19ca368c4c91795 0x1eec4cc849b146e 0x2b4a404c4d515a6 0x28de26484f515d2))) (q (q (w 0x1944368898711cd 0x223a368c4770696 0xd2c3688ae9946e 0x13545a846d188ee) (w 0xbe451b8ba896a3 0x2ba436884770696 0x2f2a368c4770696 0x226c5be889b14ee)) (q (w 0xd2e1a584770da2 0x4c00b80150e65 0x24bc3254477908a 0x248445286d1839e) (w 0x2e7c44e8b57053a 0x19cc438888709e2 0x16cc32d48459156 0x2d925bec327125f)))))) (q (q (q (q (q (w 0x127c4224ba9973e 0x21161a588ab115e 0xd741af850108ed 0x22ac3258b57173e) (w 0x2f1e24f8870976b 0x21143e689d3176a 0x1dba422c34b1156 0x19444224bb58b66)) (q (w 0x2f564d588a2908b 0xd741af844f08ed 0x21c45cf80f5092a 0x192c24f8b5717af) (w 0x2f543e689d3181b 0x22bc42286511156 0x2e7c440434b8696 0x2f5627888458936))) (q (q (w 0x300260bc0b91529 0x300633984f117aa 0x225c60cc49b1119 0xa5c1918a5c9837) (w 0x127424f88da94bb 0x23c2600cc01183b 0x1a4447f85d71242 0x126c60fc9050ce2)) (q (w 0x26c54a4c2189e2 0x278c49586d905b6 0x19c432587ad0f56 0x207446d88b305f2) (w 0x13ec14b8c21109e 0x26e60d8c1d09f2 0x19ca60dc49b1165 0x26e1a58c010136)))) (q (q (q (w 0x234c600c49b11cd 0x2e7c45d4c1d89ea 0x305e60b84869843 0xc7c1ff89270cd5) (w 0x1064162808300ea 0x53c0578139072e 0x121c25d84b90172 0x308e26f875d0906)) (q (w 0x248445a894d11c1 0x24ac6118879173e 0xc0c3d687ab13c6 0xbe432584f1052e) (w 0x27043898c22984b 0xa5c1818c25111e 0x2d1a389c4f509e2 0x23cc0e7864b125a))) (q (q (w 0xbe45cf8921117e 0x26c38988991106 0x13ec3f5409b89e2 0x127c04d471389f2) (w 0x1fae0e788f08137 0xbac61189e31781 0x13d447384f10dbe 0x13c404d8c1e925b)) (q (w 0x2bc015409b8696 0x2e7c40c4c1f829e 0x21ea613c80d184b 0x30ae45b8c29973e) (w 0x30b641d8b9f108d 0x1dea617c1b103f9 0xac425f86470a6e 0x5cc24a4c319436))))) (q (q (q (q (w 0x30d60b784be9867 0xacc15883ad0eb5 0x19ca61bc6470906 0x484254409b8136) (w 0x2f6c18f8a6e9873 0x191a537c2f917be 0x30f61588c3b8a6e 0x30fe3e689d31709)) (q (w 0x12541ca8c31007d 0x1d745cf850101ea 0x121c06780d90906 0x21bc5d8875d89be) (w 0x30c6181849f187e 0xa5c61b851d1741 0x30de44b82f709be 0x23c4620c0e512f5))) (q (q (w 0x30dc45e8ab105b6 0x2abc3e5829705ee 0x26c61888970f9a 0x2a7654e8482986f) (w 0x30dc44083030eb9 0x305a3aec09b1862 0x225c3ae88bd05d6 0x1b1c14b84df1862)) (q (w 0x24123aec09b0f9a 0x274c3ae8899170a 0x21ba3aec09b0f9a 0x30fc04d4c17970a) (w 0xd7c227850c9863 0x2ec45cf80f5092a 0x274c3ae849f182e 0x22625d8c09b0f9a)))) (q (q (q (w 0x28f45474c17970a 0x114c59c88170eb6 0x5cc07c850d088a 0x1ffc4bd83c31242) (w 0x28f40728be0947b 0x10c557829712f6 0x1f3417b886501fe 0x11b45c84a3d912e)) (q (w 0x80428d8b8f08b6 0x2ec082810303fa 0x2a7426181b1058e 0x1a4447f8a3d11e2) (w 0xa5c1a582f7172e 0x1f3436386fb0342 0x1f443b687cb0e52 0x239c43187fd112e))) (q (q (w 0x4162658c388207 0x5ee254817b094d 0x225c1758bb31179 0x1f34557829717c6) (w 0x146a51ec1031102 0x14a409281230dce 0x4142548b8f0a56 0x1f2c39487cd0e6a)) (q (w 0x2442373c7d10eda 0x18f42a48a9d876a 0x2aac47f85d716d6 0x1a4444087cb0f9a) (w 0x2ac445e8905052e 0x24140818a3d11e2 0xd2c3ae8bb1112e 0x308c44741038136))))))) (q (q (q (q (q (q (w 0xa5c1818c311382 0x40c27a84f10d8e 0x274c60b809b0f9a 0x308a3aec09b0f9a) (w 0x2414473892d05ee 0x13c427a875d112e 0x1b1c14b83030206 0x191a081c09b0f9a)) (q (w 0x2e1460c475d8566 0x2da2496c7cd13a6 0x1d6a4e0c7cd0d8e 0x2f8c4404a3d802e) (w 0x1f3455782971382 0x28f25b4c89711b6 0x140415982b106ba 0x71424c82e90a0a))) (q (q (w 0x21942a4854b076a 0x28f647880f50a3e 0x175c45e89c11102 0xa5c5b488f11562) (w 0x1a4447f87cd1556 0x1d6a5b4c89711b6 0xacc1588499078e 0xd745ee4b8581ea)) (q (w 0x2e1424c835f05d2 0x1ffe07a88650ffe 0x22f45f187eb05b1 0x13c44e08881108a) (w 0x2414557829716d2 0xd2c49688db112e 0x1fae04d87cd0206 0x131424e817b0e69)))) (q (q (q (w 0x1fac60e88e708ce 0x1f343638297133a 0x1f443b687cb0e52 0x24b446d882f0ffa) (w 0x1ffa0bdc1030136 0x1fae44088651262 0x119c26283930e69 0x1ca414b87eb11ce)) (q (w 0x1ff43e8876d0f96 0xfaa1c9c8db105e 0x188c3a887eb88b2 0x49402a82790016) (w 0x12a4373852b0a52 0x131439a8b8b094e 0x175c51e88e708ce 0x2aac14b839311e2))) (q (q (w 0x2bf43e587290f9a 0x20bc3fe88970f9e 0x23fc44088db10c6 0xbdc45e869117aa) (w 0x241446d817b05d6 0xd2c081892d112e 0x11cc002409b8136 0x261c04d4005880a)) (q (w 0x196c26b87048207 0xc943d689af15a6 0x270c27d864b080a 0x20443ed883f0ce6) (w 0x40e4e6809b0206 0x26c57482f91081 0x2c32081c10305f2 0x2d045e5417b84c6))))) (q (q (q (q (w 0x19ca002c897000a 0xc2c184867102f6 0x2b4c3dd87271332 0x1446d880909aa) (w 0x19ca002c325052e 0x1417582f70dbe 0x1608188970136 0x1b1c0bdc2971815)) (q (w 0x2b4c26183250f9a 0x225c00287cb135e 0x239a002c1030136 0x98c5e44393946e) (w 0xc244e184f109f6 0xa5c33986710616 0x1eec4cc8727064a 0x236c1c984d515a6))) (q (q (w 0x26c0818897000a 0x26e61a84b8800b 0x40e45f8b9f1105 0x175c1c9c79f11e5) (w 0xa5c1908c068dcf 0xd2c34780048643 0x1ffe2eb8ae08e0b 0x19c43ff86931201)) (q (w 0x23ca3ffc67309e2 0xbdc404c79f176e 0xa5c4044841852e 0x1b9e37389009013) (w 0x1164496c7410771 0x7d41d486230e6e 0x2b744f68541070a 0x1e7c479851f160e)))) (q (q (q (w 0x202437381b108e6 0xe4a0fac901180a 0x22fc17582d9039e 0x1a4c420888303ea) (w 0x6845578aab15fa 0x1ffc3e687cb0f9e 0x1414b834b0e0a 0xe4e221809683eb)) (q (w 0x30c17b82971529 0x1c163a183b88dcf 0x1b9e3e686c70dcd 0x2c1a404c1c513d9) (w 0x23cc55888bf153a 0x1b9e37388830f3e 0xed41e189f311e5 0x13c434989010922))) (q (q (w 0x1ffc3e68aab0dce 0x1a3c46e86931202 0x7d6002834b03ea 0xd2c0fa868f1131) (w 0x130c24341f5800a 0x1ffe1928a0e8dcf 0x5ea420c08f1665 0x1b1c4d78ad30986)) (q (w 0xc9433987cd0f96 0x1324569417b83ea 0x1fe442f8c0e9263 0xbdc5ac84f51056) (w 0xbdc3df4987852e 0x21fa4c3c693130e 0x9416449c19842 0x16bc30f4a0f8046)))))) (q (q (q (q (q (w 0x30442bb4a3d84f2 0x21fc4e08b9f05d6 0x13c414b87f910be 0xc8410e457789ea) (w 0xb22190c007013a 0x14409f821d034e 0x1c1c37083210252 0x177c2e980730d7e)) (q (w 0x266418583090ce2 0x1f043dd86c70e4e 0x30b4613850f15a6 0x13d42788325052e) (w 0x582190c4f909f6 0xc2c04e80eb1366 0x2abc39382c505b6 0x10143e087bb0d8e))) (q (q (w 0x15dc19082eb182a 0x1a4c1928297130e 0xd2c0bd84fb09ea 0x2c920bdc00503ea) (w 0xc86569865b09aa 0xb122bbc49d109d 0xbdc52a498793ea 0x2ffc383898a9367)) (q (w 0x69c26b85990d82 0x196c185830911b2 0x26cc4bc8b9715a6 0x1b1c4d786ef141e) (w 0x2d6419287cd0f96 0x262e17b8577052e 0x28dc3f4881d181d 0xbdc2bb829716b2)))) (q (q (q (w 0x27064fa8ad28aef 0x19cc2bb84d51366 0x28dc19282971316 0x1f2c4d783208aef) (w 0x304a190c3250ce6 0x234c60182eb080a 0x15dc19084f1146e 0x4a40d38bf2880b)) (q (w 0x1b845fd846b17d2 0x1cc35f89190e0e 0xc2c3e086c7141e 0x1eec393830904c6) (w 0xb8461241a7852e 0x98e0198035101a 0x69c61682eb1781 0x2abc4cc867104c6))) (q (q (w 0x2b4c3e087bb135e 0x13ec27c840509aa 0xa5c2bb832109e2 0x300a0d3ca37064a) (w 0x1a4c0d3426389e2 0x7d4002834b02f6 0xc945aa87ca82f7 0x1a644d7871c834f)) (q (w 0xac40eb888905c2 0x191c05980390306 0xf1c07286f70a5e 0x124c36488931122) (w 0x177c2e985d70922 0x270c33884f109f6 0x20fc14b81a70ce6 0x2252059c8110fb6))))) (q (q (q (q (w 0x141a580b30d26 0x1a72002c17b03ea 0x15d2059c1b117f2 0x2ee4475417b831e) (w 0x6c416380b90fba 0x29c4537418f93c6 0x147c47a41a789be 0xc864908ac703eb)) (q (w 0x1016002849f120d 0x49429185250d41 0x69c475818f158e 0x2f7c16383230172) (w 0x201414b84050362 0x277c4848473106e 0xbe432587ad13c6 0x63e00289071136))) (q (q (w 0x63c27881b10641 0xbe414b864b0f5a 0x63e002889b120e 0x69e22d84130c39) (w 0x63c190c49b11bd 0x24243478005120e 0x2fda0c7c0050696 0x1a4c4814405864a)) (q (w 0x226c20289070f7e 0x173c51181fa8aeb 0xc435e8a3d04f2 0x2fc35a869f0ac6) (w 0x237c1d380b3018a 0x148c29280b90912 0xb2447a83a10a3a 0x2bf455f8bdb0a7e)))) (q (q (q (w 0x1f0c0d086fb0d8e 0x6c42d3865b0f82 0x15d417b86931206 0x63c1928405120e) (w 0x201441b886b1136 0x2ce1a58297000a 0x22920c7c673115d 0x63c27889210dd2)) (q (w 0x22a445787ab1332 0x63e059834b0d22 0x192c5ab82fd17ad 0x2cc4558887031e) (w 0x14ac0e4854a831f 0x2cc0c788ac8a57 0x1f3455589f2831f 0x1a3c0c745758ce2))) (q (q (w 0x63e059834b115a 0x22aa2bbc2430cb5 0x1f344e98699981a 0xd7423b46a18ce6) (w 0x124424983bf01f6 0x73c49088a48d6b 0x1ad444e8b57168e 0x221c34c87ab1256)) (q (w 0x22bc35084f11156 0x1e7c45246998166 0x29ec4b946a18bae 0x229435ac9ed0b4e) (w 0x2bf455581a10f3e 0x19cc3e686a10f9e 0x16be2d7865a8d43 0x1a84443498b864e)))))))) (q (q (q (q (q (q (q (w 0x2cc4548699115e 0x175c2ba418f831e 0x12441da83c3114a 0x27d6194865c8d43) (w 0x16b432c4a0f89b2 0x262c50786b909ae 0x63c27886a09447 0x1a4c05988af1152)) (q (w 0x2fca059c34b0d32 0xc20c7c2970646 0x2eea1a5c6c50d66 0x177c33846998362) (w 0x23c04686228d43 0x29563bb86e4947b 0x29be53189ff1521 0x684538c1b115f1))) (q (q (w 0x1eec37684a694f7 0x61c11b821c952b 0x25564aa82c4953b 0x120a558c4670951) (w 0x17c42aa4ae18742 0x5400b803a95d3 0x290e3228a4295f3 0xf6a49dc5271275)) (q (w 0x2cb44b74b07808a 0x2ec14d82c492df 0x2cce0b580fc961b 0x9ea5a0c4c30905) (w 0x52c49e470b8e16 0x187c120841104ba 0x1ad432c865b147a 0x25cc29e89f913da)))) (q (q (q (w 0x68455589af15fa 0x169c3e687cb0f9e 0xee235ac5d70a3e 0x1ad43384b55870a) (w 0xcac49746b58bae 0x2d662978bc4925f 0xea2499c1ab1265 0x18fc1614b69880e)) (q (w 0x684363853f170b 0x148452a8a70971f 0x2e464ef879894ab 0x86a570cae10a79) (w 0x192a5cbc2610316 0x24ac16c4995932a 0x2afc0e78bb18ee2 0x92c18e4bb7852a))) (q (q (w 0x1f040d0853c8497 0x2f1609884be9773 0x2f261a7835100c9 0x2f2e030805f0b95) (w 0x2a1a5eac0db059d 0x112c25f4bd78366 0x2f7e3d087ba97bb 0x2f861d383a51269)) (q (w 0xe4e1ed839307bd 0xb125f1c7c10cb5 0x135456947b98f72 0x2fde06f849497e7) (w 0x7c35a8619100d 0x194c2b18569008e 0x201e008800f001a 0x2fe629185250d2d))))) (q (q (q (q (w 0x3440389a10ec1 0x1d9a403c011001e 0x2a24325499f933e 0x267a5fdc1b11513) (w 0x201e403875b0936 0x201a4cfc2290b19 0x36008800f001a 0x19ba007cb5d0ce1)) (q (w 0x258a008c5dd09f2 0x26ec32548078d0a 0xcba4b1c1cf05e6 0xfa2197c6a50e62) (w 0x1a9439849bb870e 0xcac2d74bff8662 0x300e20886588b5f 0x19ca602c5b117b6))) (q (q (w 0xea20b2c2db02ca 0x302e2a08c078712 0x75a606c5e50d89 0x10ec2a44c0f8dee) (w 0x304e24783d69823 0xb4a60ac4cf0cb9 0x11ac39a4c17867e 0x130c32c4c1d8542)) (q (w 0x308e13781ea9843 0x162a0afc15f0ce5 0x193a612c4b908a6 0x1784338464f8d1e) (w 0x30b635a801e984f 0x25e2618c4ff0ce5 0xa6416349c19382 0x6a449a4c358356)))) (q (q (q (w 0x152a61bc1af126b 0x24d261cc1cd17b2 0x24ca3b7c9730ede 0x75a499c3a7074a) (w 0x14bc2ad49358316 0x28fe0068a3e987f 0xbbc14a8aa30c95 0x6060aa81809547)) (q (w 0x310e1a481550ccd 0x13aa622c2490459 0x1262568c15915a2 0x311e006803b007e) (w 0xffa624c1510271 0x13545a54c4b883a 0x19645b1838909ae 0x2eda626c9af0e6a))) (q (q (w 0x344a34bb785d6 0x249e0068926928f 0x1924a1c00d1285 0x344a44065801a) (w 0x257e006895e9293 0x26c24d2c00d1349 0x344fb49b1801a 0x29260068a4893ef)) (q (w 0x295a4b8c00d12e1 0x344b64a57801a 0xe76006839c92db 0xfa3d8c00d0f61) (w 0x3401e403f801a 0x1fe006807e807b 0x1ea01dc00d0075 0x34525407b801a)))))) (q (q (q (q (q (w 0x1f6006807c9497 0x2a2a532c00d14c9 0x3451c4a8b801a 0x2dd60068b749473) (w 0x2f3a274c00d09d1 0x3457c4bcf801a 0x2f260068bc895f3 0x12ea006c00d12dd)) (q (w 0x255c531496f97ba 0x942a249578c96 0x15842e64545804e 0xe6c2a9855b03d2) (w 0xa9c1548a43083a 0xab429782ab0f62 0xaac1568a3e9487 0x1a44147863a97bb))) (q (q (w 0x4c00b8762989f 0x1552628c849002a 0xd443334c5383c2 0x14cc01e4c55924e) (w 0x2fac2ac881301de 0x1fba62bc3c312f6 0x56c03247ef88da 0x1bac3e84c598852)) (q (w 0x316e29d87348dd7 0x19742d683290d71 0xcf403245ad8cb2 0xaa4166833d8676) (w 0x317e115859098bb 0xba2630c01b01c1 0x2e4c4644c639846 0x15e2632c8b111a2)))) (q (q (q (w 0xd344934c678b2e 0x31ae147863298d3 0x31b62a0863f058d 0xd4a637c0db090d) (w 0x4dc25f435386b6 0x31ce347886898e3 0x2bca63ac3990765 0x1ad46394c7789aa)) (q (w 0x31ce42e88610ca2 0x273a63ccaab0a91 0x294a528c59d14a2 0x1d5422e4c7b8b4e) (w 0x31fe2d8865898fb 0xc72640c59d0a7d 0x1a445014c83826e 0xb440568a48990b))) (q (q (w 0x32261fd84b8990f 0x10ce219843f0c39 0x24fa645c4db0cb9 0x191a268c4d309a2) (w 0x16dc3314c8d8552 0x83c0c981c2991f 0x73c5874c918422 0x324e18f8666961f)) (q (w 0x6fa64ac5ab0d71 0x132452c4c978326 0x326e0d282cc9933 0x1484534853f063e) (w 0x31cc42c4c9d8b3a 0x6c01548599572 0x31ce4ef853c9573 0x2b7a55dc8591575))))) (q (q (q (q (w 0x21440498091093e 0x2aee42c88651576 0x126c3258aa710a1 0x2aec23b885910ca) (w 0x2b7e03c807700ea 0x24408c80e505b5 0x157c5ac42db8126 0xa5416d4c9f8786)) (q (w 0x21445528aa71092 0x219404980910936 0x1d455d847710b2 0x1eac495807900ee) (w 0x17ac338409195be 0x21940488aca85b7 0x127c432409190b2 0x14940c2853e90b3))) (q (q (w 0x2a9e14a82dc830b 0xeca55dc3ad0905 0x1a145014acb803a 0x2b7e32888589407) (w 0x244436868910b1 0x147c570485995be 0x2b862d38bb695bf 0x244436805d1405)) (q (w 0x2eae42c8baa976f 0xb12650c01901c5 0x192c3d689e31926 0x1d423b8849052a) (w 0x324e05c807900ee 0x324c048836110d9 0x11dc52f805d1756 0x1e403b8075176e)))) (q (q (q (w 0x297e432809110da 0x16c02c83530705 0x24443680950126 0x174637885080b3) (w 0x297c02c805b8936 0x1664328859107a 0x176048886d0d16 0x2182049c22b0b19)) (q (w 0x16c41e405d80ba 0x212202dc86510b2 0x196c1b087c1138e 0x244436884d064a) (w 0x17443485a710ca 0x1dc03a805b08ee 0x244436835b00f2 0x1a7c1db854880b7))) (q (q (w 0x1d64f283d680bb 0x21b402c868500b5 0x6540df40598122 0x21b430c805880b7) (w 0x71438c40598122 0x1e60ce81e880ef 0x246120823f03f1 0x280204ac3250cb5)) (q (w 0xbb4162435389f2 0xc943dc40c38186 0x321c00c8c62876f 0xaa38cc2a71492) (w 0x3d417447b98032 0x54545483d854e 0x213602c89e89093 0x4c00b80150f61))))))) (q (q (q (q (q (q (w 0x21464b287b180b2 0x540098017008d 0x110c1ef485980b2 0x2c4599444387b6) (w 0x21960ca8c4490c3 0x5ea434c26917cd 0xe1c5b4417b8476 0x21b63008c3e8477)) (q (w 0x29fa4b2c53718bd 0x114c52249c78a4e 0x27a62908c6693cb 0x1f22522c7f11749) (w 0xbe45fd47c98732 0x211624e88449493 0x24ca002c66d0009 0x9461b4933804a))) (q (q (w 0x29fe33680b294bf 0x183e30780850c21 0x184602c814f00c9 0x273a545c5a117ad) (w 0xaec00249cf8ae6 0x29fe0f78a7e800b 0x2122599cb510cb1 0x2da6138884980b2)) (q (w 0x8425d2c045041d 0x5c43d74bab808a 0xf7420f83b2976f 0x4c3b04bd787b6) (w 0x1d8602c8015002e 0x2f9e28486070cfd 0x13ba5fdc0f30925 0x130425c8153084a)))) (q (q (q (w 0x105c04b4c378eea 0x10842774c458882 0x311426084b902a6 0x3bc071811a98bf) (w 0x321e28f853c98cf 0x324e02c801315f1 0x328e02c8bb70cfd 0x13ba652c0b10271)) (q (w 0x54c09c4ca780be 0x222a654c4c10972 0x2f7c32c4cab8362 0x32b620d83fe97bf) (w 0x32be44f829d1139 0x1b0a41cc5211071 0x2f408283290a2e 0x1a6c3de83e9024a))) (q (q (w 0x2464380874b17d2 0x8dc22c825b1082 0x187430f83a5030e 0x148463d8a6b0a7e) (w 0x1f040d087c50b3a 0x25843dd86ed15fa 0x29643e1878b12ce 0xf844b0423789aa)) (q (w 0x1b0e56c8a588a2f 0x19323a5c2130af5 0x29c093464d827e 0x210635a88a8824f) (w 0xb82535c0b3113d 0x1f2c3384cb1853a 0x32d60b880b69967 0x11da65bc0f700f5))))) (q (q (q (q (w 0x19fa23bc36506c6 0x116430e4cb98bfa 0x32f617a889c9977 0x2e9265fc4750a81) (w 0xefc2484ba58ada 0x330e53788a69983 0x3292662c1310639 0x159c4c14ca582d6)) (q (w 0x11241cd83fc9307 0x3326349856a998f 0x332e02c868f16e9 0x315602c8c550cc5) (w 0x138c2728bc9179d 0x9ac1164ccd80b2 0x162c2c78537045b 0x33465568b20999f))) (q (q (w 0x9c40f446758cea 0x6c45d8854099a7 0x2ec617581cf0a3e 0x329266ac0ad01f9) (w 0x264c25c8cd782a6 0x155266cc44d0982 0x1641748557176e 0x16400b8bd0976f)) (q (w 0x336e26a8a5897a3 0xb52401c0d71005 0xcf266ec25504a6 0x2cfc3ad433d80b2) (w 0x1642858509002a 0x142c284801299bf 0x1caa66fc05919be 0xb4a395c059002e)))) (q (q (q (w 0x14846404ce184a6 0x138426e80649903 0xfc2ac4ce380b2 0x21240098017002a) (w 0xf042ac4ce580b2 0x25cc12282c299cf 0x1a145a14ce98366 0x11a4235891e99d7)) (q (w 0x33b6122832e923f 0x249a4a3c059128d 0x1644a1492780b2 0x19602c80649287) (w 0x10a3d7c0590f5d 0x1644a4404380b2 0x257e02c895e9293 0x26c24d2c0591349))) (q (q (w 0x1644fb49b180b2 0x279e02c89e693ef 0x25c23c7c0590f1d 0x16452b497180b2) (w 0x2cfe02c8b3e94af 0x4a00bc059002d 0x16400a401380b2 0x292e02c8a4a802b)) (q (w 0x28e2532c05914c9 0x1645ba4a3980b2 0x13a602c84e896eb 0x2be25e7c059179d) (w 0x1645e44af980b2 0x3602c800c9793 0x3172403c059100d 0x16462c4c5d80b2)))))) (q (q (q (q (q (w 0x16602c8c6898b3 0x8b2634c0cf090d 0x286c249422d8636 0x270c5274a1b994a) (w 0xf8c4a04a4f8ce2 0xd0c1a0806499df 0xcdc19a80648687 0xc740b6813a99e3)) (q (w 0x89e113801499e7 0x2cea4e4c9c91321 0x13442d64cf58b4e 0x270c27f86c51232) (w 0x1eb44d7898b0ce6 0x13463d589990d42 0x169432183050af5 0x2f22182c7cd0f96))) (q (q (w 0x199c33185ad8b82 0x262e0dc82cc8b83 0x28ca67bc68f09d1 0x2f22561c5e11586) (w 0x33e6332866309ce 0x1922d6c9e70b5a 0x12ec25c813107e6 0xd1c1a2806499f7)) (q (w 0x33f60f182e8868b 0x303267fc0d7059d 0x6fc16a4c0d8bce 0x2cfc24c4d0181ae) (w 0x182c3068c929a07 0x341e2b385589a0b 0x79e2aa81e710a1 0xea428c9af1675)))) (q (q (q (w 0x1262684c5330a62 0x154667287b10aa2 0x103a672c2a719f9 0x79429980150c16) (w 0xf24009803e9a17 0x1bcc35e4d0d878e 0x17e42fd8c929a1f 0x18143018c929a23)) (q (w 0x3456684855a9a27 0xa9c1ae8c9305d1 0x126268bc35f109a 0x5c3ac4d1981f2) (w 0x111440b4d1b8026 0x3e46844d1d9242 0x156a690c97b1a3f 0x3ec6824d23878e))) (q (q (w 0x349e1e3803e9a4b 0x340a305c60b19cd 0x822673c017078a 0x159c3054d038506) (w 0x12243f2802a9a53 0xdc41b980168057 0x34b61928b529a57 0x1ea614c49f1851)) (q (w 0x1ebc24b4d2f8562 0x349633f83731a4a 0x156a2a8caf90aa1 0x1fc2988ce705ce) (w 0x19e46858d0d0aa2 0x34322a8c37106e6 0x6468c837106e6 0x19e42a88d248cf3))))) (q (q (q (q (w 0x2cfc6858a3e8aa3 0x19e62a8850b0c1a 0x342c57c839d0f61 0x1424285867906e2) (w 0xdc4009439d8aa2 0x1544284850b073a 0xacc1588a3e873b 0x19e62af8c568aa3)) (q (w 0x25ec28585091925 0xf0c6834af99242 0x2e060908b8098af 0xb52673c0f31925) (w 0x10941a24d07837a 0x346620d89649a17 0x3496032834519fd 0x34c64b7877b097d))) (q (q (w 0x199260bc2a9182d 0x83a699c34f0b86 0x346a69ac28f0ac2 0x265c3254d1b802a) (w 0x138424349979642 0x331619e8cc49a6f 0x1b4269cc2a9183d 0x1dd425c46d1852a)) (q (w 0x34f6538888c9a77 0x237c46b8a6f11b1 0x242453788fa9a7f 0x140425c4d419202) (w 0x351619c866a9a87 0x95a6a3c5330c8d 0x14845244d498512 0x225447f88a91a97)))) (q (q (q (w 0x12dc2484d4d91ee 0x12de4b78d430892 0x242447d8ac311e5 0x23bc56188f692df) (w 0x2b844604d4f9206 0x354644d88f5115e 0x2ec26a9c1cf0ce9 0x22fc4568bb1852a)) (q (w 0x22ba6aac8f31132 0x241c44d8a211492 0x302447c4d579212 0x309c4ff89ce9813) (w 0x27fe47c88f1120a 0x356647d8c2711e5 0x24126adc59d1491 0x224a41cc8f91072))) (q (q (w 0x15044e788a70362 0x12426afc91b1abb 0xd141664d618796 0x35964d2866a9ac7) (w 0x191a6b3c5270a95 0x23ea0cec55b033a 0xa5c5064d6994c6 0x357e4ef8d5e941b)) (q (w 0x24026b5c8310a79 0x35ae6b58d699ad2 0x35b609c814f090d 0x233a6b7c0b31199) (w 0x53c09c4d718166 0x3740dd80649ae7 0x232a6bac2b11ac6 0x23444638d778d6a)))))))))) (q (q (q (q (w 0x241a6bccd710166 0x26643d986730c96 0x241a6bdc7710eee 0x19cc19049ff93fe) (w 0x15043b889991afb 0x336c47e4d7f89e2 0x19ca6c0c90911be 0x643fb49fb93f6)) (q (w 0xecc3ba809b00c2 0x9ac2c647f7803a 0x25d449d4d8384e6 0x23044ee81cf0ee2) (w 0x242447a88fd1206 0x2ab45c94d859136 0x241c2908d7e9b0f 0xc5425f4d8991fa))) (q (q (w 0xd5c00a43158cd6 0x24026c6c1751b17 0x363e41888fb0b2e 0x19cc3e681a11ad5) (w 0x12e26b5c91b1b0a 0x1fdc25b87751b1a 0xdb41b780148fef 0x646b68d309b1b)) (q (w 0x360a3fbc0810fee 0x22123fbc7f70a6e 0xbbc4ab4d6d893e 0x23f448188c11b23) (w 0x36161ae8d849b27 0x36560ba816d0975 0x12dc6ca87f70029 0x365e0dd82568fef)))) (q (q (q (w 0x1fdc25b8d951b15 0x1fde4ee8908896f 0x23fa6c5c49b11b9 0x20c432d4d998d6a) (w 0x23ec53089009b37 0x21846b9811a94c3 0xdf424a8d9d8162 0xf441e5863706ba)) (q (w 0x2041e9826704e6 0x36861cc86469b3f 0x345624a80b11a29 0x345668a849b13fd) (w 0x22ba6d1c0af1ae5 0x34fa6d2c9071b26 0x9cc1e583a11a2a 0x35aa68ac4f104de))) (q (q (w 0x345469fc5630ade 0xe846cf850306ba 0x1dd425f84b909e2 0x32940a8866a9a2b) (w 0x12fc68a83cb092a 0x1a4431b4d158eea 0x4c3db83b29ad7 0x126c46147b7802e)) (q (w 0x12fa6cfc0b31187 0x350c3db4da78eea 0x350e3ba809b1b4e 0x350a6d3c2a71461) (w 0x192c41c4d159a2a 0x1fdc33987cd13a6 0x8399af6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,92367500042293),(5,15089733908562725355524),(6,959378883501007026),(7,115463853326510728799469615),(8,210015244656719),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,1080970574069645424),(20,106663500726409),(21,959374484850278546),(22,12080996517),(23,121510263562434),(24,17716936713),(28,873790697559441448),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,11275534473),(35,1035934577795940454),(43,15089778950057228369924),(44,139104127639741),(45,94569476980901),(46,65970200665842499589419577171968573444),(50,13691617436),(57,14942214005766452543494),(58,108206535583824275447799906),(59,1044962122310475815),(60,819753550150434983),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,873787398353469464),(72,10920747242002669969446),(73,8781713157805590405283),(74,1711436585125765173),(75,131955422773452),(77,120960977551519),(85,127242468005662085500534803),(89,139650057699387),(90,128658296758419),(97,93090424327065194845323289),(99,10182836931263069331474),(100,10182981046451145187346),(111,819753549076562071),(112,954848893111279762),(113,954862087519248530),(117,1252017190694215698),(126,819742003801809042),(129,1135029160209989656),(130,12765570287405265018909),(137,116560783286356),(147,10404224894390134603803),(166,124522753891449939326877716),(175,210015244001311),(176,1270064574820999191),(178,115463853326510728799469599),(189,1342132618984276011),(192,121506840690840),(194,195720317820963),(199,11363577187812560371741),(200,128451984121095870547787811),(206,1071983720075411619),(208,3449189),(211,1657386792661917765),(218,10773132750418941878306),(223,94569275629730),(224,98967322140834),(225,98967590576290),(234,10846928735012546469922),(235,10847144907794660253730),(243,8781695141208057634974),(244,819750800968704162),(245,1035923583082487970),(246,1035927981531652258),(250,139653412798563),(275,1058459173606678686),(278,94569476931739),(283,2535581008154745324392071835992068),(285,178126521458757),(293,8744603470484557111450),(296,815249400364548244),(305,954815353442451480),(314,932357836096700552),(315,500914421684394344904658361086213282119684),(317,1369121227842879528),(318,1369155862660497452),(319,1369155862660481064),(328,1080961229026328744),(365,210015244574767),(386,948295319537619351837998555195),(394,9335115471770070106299),(400,139652204839033),(407,188185324230183448801647394820),(414,112162871140533),(417,139101912670395),(418,13691756725),(421,23575750718061234219982854),(425,210015244574799),(453,1878046129221296178),(457,1080991467609555080),(462,17114652855),(468,1459212463857246274),(473,116561924366530),(475,37782916625420250870333460),(476,179225630400578),(514,563016477834649641),(517,7343049350197241128486661276581930),(519,1071983720075485350),(537,1657386792527847503),(538,210015244394575),(545,127557241962632),(558,1513271052884099148),(562,139104932954299),(568,14757800629119163580434),(571,140201558442036),(573,881506398395621404264207106084),(582,130306423758996),(603,1062970473036947619),(616,7646782895129759473395760938139652),(628,140754468823253),(651,1630414673927848043),(661,1612349146650714147),(662,1896074272699867186),(674,23891640325),(680,13020618931),(693,140754200436905),(698,572019282465841222),(699,1711436581904424997),(703,1396146674501853206),(707,15168135351),(708,16712081639),(721,517250301749835605489713145393023891324932),(722,3416427),(726,1153060609002741941),(727,1711436585461260333),(736,1153060609002799285),(738,138554573168874),(739,4612194985665668710460),(773,1148545463832141990),(775,1144046262788374758),(776,112161730027669),(780,2089209),(796,9445818460807802511536),(801,231453774987314),(806,144292685089085652270550895188233391587332),(807,16980582632),(810,9445818464106941358256),(826,572017632728563750),(828,132507124949145),(838,16980582641),(843,14351864145614343290884),(844,1333096279584350225),(845,14499438098204019703812),(846,1769969080590188548),(847,14647012050793696116740),(848,210015244656687),(849,14942159955973048942596),(850,14794631044877875544068),(851,15089787958356128956422),(852,4612194985665668808784),(853,3449173),(854,19932323896),(855,3547445),(856,70730351788226115544768659),(858,69827377897575),(859,3252489),(860,14315015698961427202052),(861,8707921672962852905130),(862,14610163604140780027908),(863,14794640053176776130566),(864,14942204997467551956996),(865,4686036005155968368732),(866,14351918195407746891782),(867,3449141),(868,14610172612439680614406),(869,130869835760325128897200163),(870,126034132481866612198375459),(871,12550840484),(872,4464575967389347651625),(873,3252501),(876,421968579602571825396126138426734550319110),(877,3514649),(878,3219739),(879,1116958684661334040),(881,14351972259497553444882),(882,233103042428978),(883,14295400541),(884,210015244656743),(885,3137883),(886,3383643),(887,3416379),(888,3219749),(889,3252517),(891,3252519),(893,3449129),(894,1058467972988494031),(895,3186987),(896,3219755),(898,215509514117186),(901,1765437995051483176),(902,210021687222382),(905,3969705527225974520862308460256260747385946116),(906,8744815157811736830106),(908,69521056871586679282237592),(909,11363464597822077575204),(911,1153060609002922172),(913,3187055),(915,3383611),(916,3416411),(917,9150512897751291936888),(921,873797294629208116),(922,229254751731762),(924,3219781),(925,230905965584491),(926,1153024870512304281),(928,3187015),(930,3252551),(932,3187019),(933,13356212885382383886434),(935,3318091),(939,1053948976305422442),(940,1144020968852832382),(941,1116999371088609400),(942,15168102547),(944,1135020367473262716),(945,873798394140835894),(947,954869784503271508),(948,8892375605648234561704),(950,3514721),(951,484580037162635844347011856612615077806084),(953,1720444883825385566),(954,14228742341),(955,3481957),(957,128656686538949),(959,71939757236704607144108230),(960,1720444883825385563),(962,3383659),(963,92919471218836),(965,3481963),(967,1139543212782231701),(969,1071985919098699949),(974,116560313409685),(975,2040039),(976,227055728476210),(977,117110136438931),(978,9298240007366606422164),(979,11363757331797856657449),(980,76171182144862937689981130),(983,16040648862),(984,8781690634858308944030),(987,64080669385445107446300827),(988,810737553594581141),(990,1342104578082299938),(991,4612194957624632320041),(995,495455339551440964),(996,76171182144862936817508547),(1002,8781713157805590323373),(1004,15168086163),(1006,139102919499924),(1008,778263),(1010,14295793821),(1013,99740549559793661095010370),(1015,14647124667723489001476),(1017,1135026967160651972),(1019,13135225833340722462788),(1021,1049447025811333268),(1023,1711436585461309493),(1025,6936791017816621031577),(1027,140204712902855),(1028,1612380484343308391),(1029,32644797429120939409686569),(1031,12617949347),(1033,1071984270166769859),(1035,959381083128357000),(1037,959381083598143624),(1039,15772180658),(1042,15168086179),(1044,15772065955),(1046,108208232837426736717086790),(1048,131957099831405),(1050,195720318378052),(1052,76776087821563458964979768),(1054,100617462005913),(1056,8855247873140889280564),(1058,136354341511253),(1060,113261375971486),(1062,13825794206),(1064,229256563884123),(1066,2515296122368746694291070814126084),(1068,1035941175671111782),(1070,2040049),(1072,100065961246871),(1074,102266259726501),(1076,102266125508775),(1078,1148547113099509926),(1121,116560715784250),(1157,117111143178393),(1158,117111143178387),(1159,8560329690579088072873),(1160,13289054361),(1161,1071986469458452675),(1162,3121509),(1163,563016481458847800),(1164,14462598659850004201478),(1165,15705358435),(1166,1582191371073917402547305542893572),(1167,2089298664070889265111775794298884),(1168,1892574),(1169,1148538865957069002),(1170,1148547112361484495),(1171,139104127639708),(1172,2761035),(1173,3383607),(1174,213860246675522),(1175,208915598319661),(1176,1711436583984914485),(1177,210470662604424519479910858758),(1178,10847144907794861588519),(1179,102266795630643),(1180,1085496718316355754),(1181,1612350796187099174),(1182,188181697009966716149051817988),(1183,14499483139698522718212),(1184,1582216129875072045039775274549252),(1185,8781708649255677542556),(1186,1818783),(1187,1139541013624758459),(1188,139103053766828),(1189,15772475570),(1190,11437445227251558137897),(1191,999920078253678739),(1192,120960977199258),(1193,3481959),(1194,13909115278344526905364),(1195,544997684500004920),(1196,1148557009375445199),(1197,140754468577483),(1198,2089119),(1199,16980517083),(1200,1630371791967707210),(1201,4464607518428148195369),(1202,1062978718233223331),(1203,1630365194897940522),(1204,1071985917487964323),(1205,2711877),(1206,1153060609002537121),(1207,76776087758510867172016166),(1208,132507057873052),(1209,195720318345252),(1210,3383655),(1211,136355146301539),(1212,11363757331797856657444),(1213,1892502),(1214,140754468831413),(1215,140204713017525),(1216,100617462005910),(1217,127008760996006),(1218,4685968444563615531058),(1219,14056689230934203318292),(1220,140204713017564),(1221,846776247694729379),(1222,3088681),(1223,195719982514212),(1224,208915598630972),(1225,140202431004822),(1226,24764162104),(1227,544996034964029478),(1228,3383679),(1229,207266465562718),(1230,11363577187812761837597),(1231,8781713157805590405295),(1232,2072825),(1233,4464364296557258113044),(1234,16980213949),(1235,1153054008375845024),(1236,120409812099222),(1237,25636626523),(1238,4058747612061388652585),(1239,3416445),(1240,16980517077),(1241,93090424327064095132295193),(1242,120960574922947),(1243,129207314800794),(1244,3481897),(1245,12175256455500821782597),(1246,1724940787072729136),(1247,1603350194404778020),(1248,4612100382032457539620),(1249,25636626511),(1250,2039977),(1251,1612358492768493638),(1252,563016479982190648),(1253,544992184458739750),(1254,25703686200),(1255,1603407919570575428),(1256,69827109306424),(1257,3449209),(1258,14765695181),(1259,17181909233),(1260,1062978720179642575),(1261,572023680713678904),(1262,13135225823437870047300),(1263,3416421),(1264,572023680512278584),(1265,3416373),(1266,8670987650768714547362),(1267,1153060609002741948),(1268,1630365194897940554),(1269,130857454854370),(1270,1612358493171146790),(1271,196819494158374),(1272,196819964190790),(1273,1612358493171146822),(1274,1711436584052023325),(1275,139104396091548),(1276,23891599365),(1277,572011035054604324),(1278,37782326334113491792052260),(1279,76776087821563468092211268),(1280,1720444883556876367),(1281,140204712886453),(1282,11363446581224343371796),(1283,197370726719580),(1284,23892639749),(1285,999919527357014163),(1286,1414199006430928922),(1287,208915598368797),(1288,17114800369),(1289,210564866080828),(1290,210564866211932),(1291,227057674862686),(1292,1607854893543776350),(1293,102265051635858),(1294,109411956125732189210689610),(1295,27918278712),(1296,1144042956669296749),(1297,117279824591127128993562628),(1298,128651249950725),(1299,1071983720075411495),(1300,14899863702),(1301,824256599686406294),(1302,846776247694712995),(1303,8560077473055761522824),(1304,139100369076372),(1305,1612358492768493606),(1306,9445881516150992003248),(1307,572025878260178997),(1308,140754468831451),(1309,140754468700317),(1310,202317723713553),(1311,13020446866),(1312,1085498367583994054),(1313,5111756551216446610158013136617644),(1314,569483248557709473859642834972),(1315,140749300826173),(1316,544994935116832809),(1317,8892402629447102578844),(1318,470968576149796767899684002923542193684484),(1319,7748194939218750706883370458152966),(1320,8634112123137023508548),(1321,563009333626634308),(1322,4169446090902021226537),(1323,139103053717676),(1324,208915598762076),(1325,1071983720075411625),(1326,11363460092572981239833),(1327,188186834760201105790816354310),(1328,107603696185707707914534980),(1329,195720653922372),(1330,72846562340430663319314588),(1331,4685968421471253839910),(1332,208915598762044),(1333,1144016572014460980),(1334,122606352302232),(1335,572019282264440900),(1336,1603343596931948585),(1337,208915598770261),(1338,120960977551455),(1339,1144034160576274525),(1340,103366375415972),(1341,1896077572711030825),(1342,1396148323836420118),(1343,98964569808937),(1344,210563725279268),(1345,1053968769662468258),(1346,70730351788226115544826010),(1347,195720318378020),(1348,544994935116857380),(1349,195720250826797),(1350,1044962120432017571),(1351,8781690634857772146851),(1352,1720444884228071518),(1353,1612420071593664610),(1354,14056842373115293614154),(1355,114362363740231),(1356,15168102581),(1357,1603338096756564009),(1358,1342130966160039973),(1359,1053942376752324662),(1360,1612349146650828835),(1361,544968543952085028),(1362,100616052613256),(1363,11437233557519181594646),(1364,990912327766794394),(1365,3449191),(1366,3137895),(1367,3449143),(1368,12765570287955625025562),(1369,13208364209366475661353),(1370,24093122670),(1371,572019282465882192),(1372,878300893853974677),(1373,14765695171),(1374,195728975347780),(1375,1603340847884443689),(1376,100616052613268),(1377,572015983461122086),(1378,7859159751647963676819),(1379,126038375449184045097173028),(1380,3121511),(1381,116561924366499),(1382,1612350796187099206),(1383,1117024664621211816),(1384,66801195250985285234892936),(1385,1711436584052023349),(1386,563016480049299512),(1387,563016481123303480),(1388,209465488818270),(1389,4686036005156035477596),(1390,202317723713613),(1391,1603402427918024807),(1392,4612194981813821022249),(1393,5152326321881675633144491138433198),(1394,1603350194404737092),(1395,25301082206),(1396,8892389116999288766630),(1397,572025879401316444),(1398,131957302050973),(1399,3547447),(1400,14295793685),(1401,1711436585461702748),(1402,4685896363877215911958),(1403,4685896365526550503446),(1404,17114652846),(1405,959370086871089299),(1406,3481969),(1407,141299392331940),(1408,13208440776058034995270),(1409,8781695141208057520291),(1410,1414163272303042586),(1411,1044943978355826841),(1412,86321931649160),(1413,4685981958111276711986),(1414,11363464596172608577555),(1415,15532653962653879164969),(1416,1818695),(1417,107606351922296704683245572),(1418,116560782590006),(1419,8338766090915047293074),(1420,140204713033950),(1421,837767947586076827),(1422,819747501359702073),(1423,1657393389933281360),(1424,196819964190758),(1425,140203907727582),(1426,1080980467190964308),(1427,8670987641972017627331),(1428,116558434082900),(1429,1818819),(1430,117110136520861),(1431,1622111),(1432,210015244632135),(1433,1711487719396319340),(1434,16711999657),(1435,14027448518),(1436,127558315794568),(1437,208915598770267),(1438,92919471218838),(1439,140202699415726),(1440,14295793757),(1441,140754468831419),(1442,8781713157803979694253),(1443,1396148323836420134),(1444,3252549),(1445,207996898736464508075831853060),(1446,13208364209366475890755),(1447,1458275),(1448,119860995530845),(1449,1711436585461702716),(1450,179225630400581),(1451,819754099503210553),(1452,1085496718383702214),(1453,25636626463),(1454,11437481256048577101871),(1455,70125372275003645008076965),(1456,1711436584051974173),(1457,208915598319645),(1458,1693453527530406009),(1459,8781713157805590569165),(1460,131405465313438),(1461,229255087276082),(1462,12212041833064035303428),(1463,126458065084500),(1464,210563054059570),(1465,572011035054719026),(1466,140754468823259),(1467,37726237701609613682603340368872850858710633857028),(1468,1878054926186668085),(1469,27717001326),(1470,208915598368813),(1471,1703910586891928834940339568640004),(1472,15121510078609214046209153087049875460),(1473,37781145737989174753378333),(1474,11363640238757300838436),(1475,139654620758101),(1476,228706942304350),(1477,4685954936513512489010),(1478,12212086874558538317828),(1479,15532644931812305838116),(1480,3023205),(1481,13208440772759499759657),(1482,2679109),(1483,1342104577746755623),(1484,1144041864204927194),(1485,1878054926790713394),(1486,1878059874593038386),(1487,14899667097),(1488,126038375449184045097173033),(1489,1071986469458256035),(1490,1085464278562291865),(1491,122060421251162),(1492,13872951441514181107833),(1493,1044931881915941017),(1494,14351949740946371952644),(1495,1153060607122931818),(1496,463908148705927209),(1497,15503646873),(1498,1603350193733214249),(1499,8560329705972250853542),(1500,209464213651524),(1501,1333096278779002897),(1502,12175328514744127152194),(1503,119860995498074),(1504,1873567267733037106),(1505,210015244656747),(1506,990912328102273181),(1507,98966248038452),(1508,139101912670389),(1509,138554371817629),(1510,128657827389637),(1511,1153060608599883932),(1512,7600842277073078861864),(1513,93095405637018588191014948),(1514,959370086871089305),(1515,1044951675071643784),(1516,10920972421984172711972),(1517,1603340845535633449),(1518,13020602547),(1519,4612172461069388365874),(1520,1724175665335251888982071854546948),(1521,230905831325756),(1522,1144020970262388862),(1523,140754603040975),(1524,14499523693536048365572),(1525,132507124949218),(1526,8855491096657959706676),(1527,8855473082259450224692),(1528,128654940856372),(1529,1711436583582261301),(1530,90069069184355891866329122),(1531,891812793791266968),(1532,1751954682080706564),(1533,14899470489),(1534,1801489334609272867),(1535,307032101584110996091390001156),(1536,136354072313941),(1537,1711436585125912645),(1538,14021128846211247677481),(1539,1459212464327065669),(1540,9150639029325103300719),(1541,107606351877260708879630372),(1542,117572721930475793989894150),(1543,14647174186978827886626),(1544,13208364209366475989071),(1545,1004417079267483784),(1546,1711436583985127484),(1547,1139513522209980564),(1548,116559507824680),(1549,116560447348790),(1550,1878054926387961875),(1551,98966449619093),(1552,208922041360492),(1553,126455112851618),(1554,71335294344912241560248522),(1555,210015244607591),(1556,1035949972367810662),(1557,1035949966931443736),(1558,72542707243241762295095399),(1559,10920724722354997215240),(1560,210015244476447),(1561,14966898847),(1562,1387139475112747028),(1563,1135029166586626245),(1564,886454532439454422123831173156),(1565,15772041379),(1566,15772082339),(1567,1071985919434211494),(1568,1892375),(1569,1153060604975784093),(1570,16107839691),(1571,122058811130002),(1572,851282594758877330),(1573,1067481768373346498),(1574,69288544848913866048026034659427221508),(1575,9335137998565172445353),(1576,927841590474686518),(1577,8781695141208057569449),(1578,1153060608600146101),(1579,130857387237542),(1580,130306960498860),(1581,1878060973500547109),(1582,112162736873636),(1583,9298239999120672194769),(1584,954870333856481429),(1585,8486326530506013032598),(1586,886441843551791801869598670889),(1587,64079709988103594253148296),(1588,120960574496915),(1589,9445818464107210014889),(1590,107605761446326966176481300),(1591,120960574726297),(1592,990912328102273171),(1593,229255422951492),(1594,124808798503109),(1595,1711436585461702741),(1596,1896075923175522374),(1597,563012082405703748),(1598,1765472632016846924),(1599,208915598639181),(1600,195721459228708),(1601,8080520683831013228691),(1602,139104395952309),(1603,195720318345284),(1604,1058467972988494019),(1605,1711436583582269469),(1606,15168135349),(1607,1153060609002922204),(1608,8560099994902725992584),(1609,113261375897751),(1610,117269973957713831009583108),(1611,94569275646117),(1612,208915598762075),(1613,103366241173541),(1614,14021128877004351840363),(1615,16175161575),(1616,954862087989067925),(1617,1153061707239186583),(1618,102265051635863),(1619,1135028616360984749),(1620,8191340768108593004690),(1621,837761893560393765),(1622,1053963822665654466),(1623,837769598329061427),(1624,1396148323769171990),(1625,27918327918),(1626,801728155182334099),(1627,106663500832919),(1628,1153061708514443471),(1629,1657386792662171727),(1630,6715425557287482589209),(1631,1603335349118591012),(1632,1818831),(1633,70728801847341623550705716),(1634,66196215737755668879589533),(1635,119860459299015),(1636,16712081577),(1637,139104932946139),(1638,9445872505652464279733),(1639,8781713157803979784364),(1640,210563859537958),(1641,1076460377775333538),(1642,819742003801809045),(1643,121508518387863),(1644,77077839544019370745839802),(1645,208915598762069),(1646,130304276013204),(1647,1148554259388022904),(1648,8744603467186022228116),(1649,121510733455532),(1650,1040432131384615062),(1651,113261375856791),(1652,107605761603952953134563373),(1653,140204713017531),(1654,269893900405549592242462785540),(1655,145655974592827369775372087065332959723524),(1656,13691756731),(1657,65893393987040003075834002),(1658,208915598811227),(1659,139104932946133),(1660,1153060608667197621),(1661,8670969634721742938284),(1662,1040432131183288470),(1663,846776247694631065),(1664,56826192017953759826256025),(1665,788222854663798920),(1666,1148549312122437783),(1667,846776247359185044),(1668,127008827957394),(1669,121509256863925),(1670,1040440927007817886),(1671,10810134324956612395012),(1672,1085498917339250839),(1673,1076489519061254295),(1674,584378429300320596236531441850),(1675,13825925301),(1676,8707921670213134147747),(1677,1144027566728003710),(1678,8523355142587185389704),(1679,127008828219543),(1680,15504007351),(1681,1071983720075387046),(1682,918833841732681881),(1683,127006948999314),(1684,1148544912465404070),(1685,140201558565047),(1686,14020088508102268641333),(1687,873798945037607058),(1688,1053963273782206618),(1689,1153060609002479789),(1690,1085494515132055688),(1691,120410818715796),(1692,842271547012087957),(1693,999920078253883589),(1694,107602220121856116385284149),(1695,5152356036371811881477615819407428),(1696,76776087785534663959494724),(1698,139104060407995),(1699,15503605923),(1700,8707709974640019710116),(1701,544994935720812585),(1702,74962256307203669542961260),(1703,76775645036653097337471014),(1704,628943059907026603956937662577),(1705,4685968447312394379305),(1706,76170812957749643903467588),(1707,628949711434247903126825713762),(1708,14094447508078491328636),(1709,4612231012812748922921),(1710,881484038617951225741583335492),(1711,126039150806978469150302276),(1712,15638184133),(1713,112162334195876),(1714,139104060408012),(1715,1612349146919657510),(1716,13135216819544397938756),(1717,9335137999664952508592),(1718,139648178307193),(1719,9372062984418702459000),(1720,9372080998817211940988),(1721,837756402512601234),(1722,7859231810341714550933),(1723,8855274894738653503546),(1724,76776087785532469097693352),(1726,1720514709860327518),(1727,76775017748215475087114276),(1728,14020669548878781644926),(1729,129758144512175),(1730,5152356033651507408369530375749700),(1731,14130777976444977340457),(1732,628948501991869932427249483812),(1733,138552693194873),(1734,140201558499491),(1735,138554573144173),(1736,4464621031424040296501),(1737,628946084140046008304842342453),(1738,14765744287),(1739,71333560148283137287602339),(1740,9150665994297884475495),(1741,1711499815500619836),(1742,56221765947585899101610120),(1743,9371900854832117121145),(1744,13222043826),(1745,102265185853589),(1746,628948502213280384418615115844),(1747,139100503318676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475392,get4 s2475392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f26a1cb8711bd 0x12fc09b83191b42 0x35ee68a8775096e 0x264a6d4c1cf1275) (w 0x26c1e589231926 0x29bc00f4dab8eea 0x346c00b80130eae 0x7e25c84f10a02)) (q (w 0x20e42b682f317a1 0x1404009872b18a2 0x7c1d08d3b09e2 0x1dd404d83a106aa) (w 0x35ec2b4801f9b56 0x161a3abc4b71a2a 0xabc6d085630a72 0xe8469f42af803e))) (q (q (w 0x1d5c69d82af09e2 0x345425b8dab003e 0x4dc51f401f9af6 0x1d5e0e08256855f) (w 0x7a5e8c501002d 0x7e3ba8d15062a 0x5b418acda3090d 0x23ca00fc01f1a62)) (q (w 0x28fa628c8fb0bc2 0x140468ac0170026 0x230417788ae9a77 0x23fc69688aa9a7f) (w 0x34b646688f9120a 0xb426bdccab113d 0xe5c03f4da1854e 0xe6451f4dab8ef6)))) (q (q (q (w 0x34c409b83190c8e 0x232a00fc01f096e 0xb4a6d6c8c90b32 0x29fc44c4daf868a) (w 0x12f665284bc9b63 0x233a5f6cbed115d 0x31944454db19b62 0x341664c65918e)) (q (w 0xab4562400d854e 0x241c69f864a958b 0x121c05684949b67 0x4c2258c709b6b) (w 0x36e65568c269b6f 0x2d161398b45199d 0x1ede3ba87b7097d 0x114c63a8063199d))) (q (q (w 0x2d143db84b913ca 0x23c23dbc7750136 0x366648389051b32 0x244c03e83cb1b69) (w 0x12dc00f87b704e6 0xc5618a84ba9b6b 0x36d425b8d951a75 0x7c3db8d95062a)) (q (w 0x1bf40094315896e 0x9cc489807c8dfb 0x163c18d84be8f6f 0x15a42b186169b6b) (w 0x36ec24d872a9b77 0x114c00b876700fe 0x12e43db8db50cfa 0x12dc3ba809b18e2))))) (q (q (q (q (w 0x311a33ec315003e 0x7c25b8c89129e 0x35444814767862a 0x121c66a849498e3) (w 0xd9c3db83cb18d2 0x365418a801f096e 0x36dc51f401f8cfa 0x1d9c00f84b7075a)) (q (w 0x7e33e8d95062a 0x286a18ac33d05a5 0x196453044b782a6 0x130233ec9df135e) (w 0x1d9e00d84b70a06 0x6c3dbc4b70981 0x286e3ba801f005e 0x363c529c91b14a5))) (q (q (w 0x46c1ae8b1c98d3 0x27fc41c88310ada 0x13bc0ac815514a6 0x9cc27884c30ab6) (w 0x7cc6bf415584de 0x23cc44c8ac31072 0x3504290855f0ada 0x55447d8909120a)) (q (w 0x2864479415589e2 0x246c634890114c2 0x15a42b785631b0a 0x2f4427884c302aa) (w 0xe843b38a1b02ea 0x31d401783cb0eea 0x1d9e00f842507a6 0x34ac3328bc9162d)))) (q (q (q (w 0x7400d867b0a0e 0x6944fd8d888cf7 0x99c13589a504ae 0x9cc137855b1236) (w 0x5d45e8894909e2 0x1d9c26089a10cf6 0xbc63a801b096e 0x10941d087750796)) (q (w 0x1dec26044b7803e 0x19f233dc08302da 0x140c6b0467d9b1e 0x20e604283748ecf) (w 0x2cc4648a51119d 0xb540dd8a3e93f7 0x15b44fd83450f46 0x130c1d0855f075a))) (q (q (w 0x1d9c6718481084a 0x27ee00f84b709be 0x6844cc86730fed 0x350432c87c10f76) (w 0x130c1d089fb1b1e 0x1d9c00f84b709be 0xb3a25bcd6109e2 0x324c24a47f7868a)) (q (w 0x5d42588501168a 0x12dc00f83cb1ac2 0x27ee1538250896f 0x88c00a85370d75) (w 0x286622980168d77 0x358a50dc2ad05a1 0x20c41c4a51854e 0x5640ad82d29073)))))) (q (q (q (q (q (w 0x22a457988a682b7 0x36b432c4a6195a6 0x9cc2ad4a6194c2 0x5d4280884d002e) (w 0x2f4605988d0962f 0x1ede00d83fb0f6d 0xb3416a82ad01c1 0x162c229861698d3)) (q (w 0xc4c12b4c758962 0xfe430b4313862e 0x360c112858d0b22 0xbe017801e99ab) (w 0x124218ac2a90629 0x357c3d64d2b8a06 0x34ac3d7867e9a83 0x5469d47af8a06))) (q (q (w 0x35fe24885011abf 0x5d424b4d8586d2 0xad40e04d8982e2 0x12cc43084968383) (w 0xc545ea8249063a 0x12ce67183350552 0x27fe4ff8d4116c9 0x27fc11286bb0ead)) (q (w 0xcd414684b31aaa 0x157c1ab835906aa 0x12dc21283a10796 0x137c3b38ce30902) (w 0x28fa35dc01f005e 0x191c4ffc2b7056a 0x19ee0ba867a9a83 0x24844bd85011925)))) (q (q (q (w 0xd641ab86bb0ae2 0xd9c6c246bb896e 0x365625884909b0b 0x2b964818ae51211) (w 0x19f452987cb1ab1 0x19f66c7891b1b4a 0x14dc3228c83147d 0x12cc33e822519aa)) (q (w 0xcd41aa84df0986 0xe841e5856719c6 0x1aec2b68481096e 0x7c0178767084a) (w 0x141c2fe8454805f 0xdb61b6836f002e 0x5d42808155002d 0x244c2fa801682ab))) (q (q (w 0xe840ba81551b06 0x7c21283d30732 0xe5c1ca83d106da 0x257c61b84b7005e) (w 0x12420aac02f075a 0x140422a436d962e 0x34ac3078357002e 0xe5c25b867b06da)) (q (w 0x5540178399072a 0x5d450c415587a2 0x360c489831b0982 0xc6e1cc83970b22) (w 0xbe25b802f02aa 0x9ac0aac26704ad 0x70615481c086db 0x363c6c28a531aa9))))) (q (q (q (q (w 0xc540dd8a82872f 0x15bc2b183970552 0xecc24084df19c6 0x12dc26183a10796) (w 0x7c212802f0ad2 0x114c505807e872f 0x36542c782731b76 0x8941ad8cd50a6e)) (q (w 0xf2c1d98ce30ac6 0x10940178569096e 0xc4a00fc397003e 0xd5c6bf402f8382) (w 0x7c18d867b072a 0x178447b401f896e 0x174c476431391de 0x235a189c3130bae))) (q (q (w 0xe5e47c831b8936 0x4e222ac0830ef5 0xa1c31b44b38026 0x183e0d888ac896f) (w 0x220433ec49d11b5 0x1d9e65284948d77 0x1f740b7c16f1b45 0x24dc65749139a62)) (q (w 0x282e5d1807a926f 0x286625c816f097d 0x191c07c85370075 0x1d9c25f4a53892a) (w 0x4cc50580648ecf 0x28642434a0b8256 0x14dc1118590962f 0x14dc113858c995f)))) (q (q (q (w 0x2b60568a3e844f 0xc941874cd5892a 0x3566226877a861f 0x22ea6a3c2ab1a8d) (w 0x6f41664d7f8d6a 0xace1598d2e9b07 0x34be4658ad31151 0x346a6c2c49f1105)) (q (w 0x1d8442c8015185a 0x7d60fa8ae4985b 0x21ca572c0131859 0x1642616c2ef05f6) (w 0x22ea6cac58b04da 0x192a6d2c8b914de 0xa7445e495592aa 0x343e68781b49b5b))) (q (q (w 0x30920aac22102a9 0x364243422187f2 0x2c6058803a984b 0x36de4648005114d) (w 0x36ee46580051151 0x23526dec5990c3d 0x15443234dbf8936 0x12fc04d8b1a9b83)) (q (w 0x371626a89009b87 0x3684323819904a1 0x12f42494dc7854e 0x36541108ae2897b) (w 0x37260418da295c7 0x372e50c8d310ef6 0x2b926e6c199037d 0x1f603e807f00f6))))))) (q (q (q (q (q (q (w 0x373e2c58d950c2d 0x235a6e8c2db1281 0xccc5ea4dd389aa 0x16942bd4dd58552) (w 0x37166e288d89baf 0x22644568d4b11f5 0x183e30788989a97 0x156a6ecc31315b1)) (q (w 0x26f26edc44f08a6 0x1924deca910ba6 0x12e425d84190262 0x17fc34584b69bbb) (w 0x8846ca8016896f 0x114c31b409b8136 0x7a46ed4221888a 0x18de26a8ada8bff))) (q (q (w 0x1926efc49b0225 0x6c44464de18756 0x9b42ad4de39142 0x148447d4de584d2) (w 0x37a626a88b29bcf 0x37ae2808505002d 0x270251cc68f1471 0x22a443f81b105ee)) (q (w 0x270644a89011196 0x23bc45d81cf1a9d 0x33c412b4d4f912a 0x73c4594ded851a) (w 0x2f241664def911a 0x225c54d88aa9be3 0x4d42604a9b91e2 0x271c47c4df3802e)))) (q (q (q (w 0xbcc3684df591e2 0x1d8c023875b0072 0x9ac11740398e66 0x18c6534047863a) (w 0x1cce1fa80168da3 0x9f23b1c3f500fd 0x162a653c6c50e12 0x267a6fbc3f90bea)) (q (w 0x4c395499f8bee 0x2d4e4d78b528e57 0xe7a6fccce30905 0x338c2454dfb8776) (w 0x285650a86709bfb 0xe7c2c584511b9d 0xadc6414dff87f6 0x1d8e3b189229907))) (q (q (w 0x19c2491cce30975 0xad401c4e018626 0x16141fd831d1906 0x21c201cccf1097e) (w 0xc222c2c2f905fa 0x37f2701c325052e 0xbbc4594dfd81ba 0x2aac4e34e059142)) (q (w 0x10ce219843b0f36 0x1f3a076c0ed0075 0x3542454e078f16 0x382e1dd803e9c13) (w 0xc163e5830516a5 0x296426185170971 0x13c428bc5a5135e 0x1eb45ab85e113c2))))) (q (q (q (q (w 0x6c46404b5396ca 0x2d4c44888a51c1b 0x2d4e5b287ad13be 0x2cc64083551af5) (w 0xed45974e0f93be 0x1f2c59889c69c23 0x2d4c2f08e0f0efa 0x2d4e3e58c269663)) (q (w 0x356e4488d5b1149 0x2cc618d891b1662 0x26ea626c2bd1899 0x1cfc3a4805700d6) (w 0x9040a5823b0e6e 0x296453489610822 0x16946ae8c8113f2 0x17845a989df135e))) (q (q (w 0x356c239891b0946 0x127c0184d5b9236 0x1c3c35b827d0402 0x186c5b186c10d7a) (w 0x16c42d987f510b6 0x30e43d689af1492 0x192c3d989531372 0xea235bc1b105f2)) (q (w 0x1adc4494c398e7e 0x2cc46ad88ed114e 0x266461346b79236 0x356e32587ab1663) (w 0x23ec44c88ad05f2 0x120a35bc6b711e6 0x383e3158d5d803e 0x7a35bc95f0d6d)))) (q (q (q (w 0xee2709c345084e 0x385e21d8e15871e 0x32764ef89af1939 0x26bc081850f14b1) (w 0x2d4c17984f105fa 0xe844858d8a8207 0x68464085411106 0x19bc56187cd03e6)) (q (w 0x246c08182fd0bc2 0x271a081cd5b12be 0x226428b877d1622 0x7ce4af84f10bc2) (w 0x52c21b8b8d1375 0x29a44b084110482 0x6843618c81139e 0x1f2c2d289af0f9a))) (q (q (w 0x257c44c450f8cde 0x1f3455589c70a1e 0x1f6c41f81f30cde 0x1adc25185e10206) (w 0x7ce21c89ba8207 0x7cc4b084fb1819 0x52c02b86b90ea2 0x296453482410822)) (q (w 0x26bc2d28c81139e 0x1fc4411885713be 0xbcc17e8c2a9623 0x16b25a9c4f10c96) (w 0x23cc6df84df1c1e 0x128c5a987ad1622 0x2354485887a8b5b 0x274c325847d05fa)))))) (q (q (q (q (q (w 0x29641d086730f9a 0x11f64ef89af139e 0x23ca588c7cb0ce5 0x16b4588847d12be) (w 0x40e35b81031122 0x11f61d385b10a79 0x240e483b90a99 0x16e124805a8b5b)) (q (w 0x2af61d08abd003d 0x21f25c6c4d718fd 0x277c55e890b093e 0x384c5ea4c0d8f5a) (w 0x22e443e82a71216 0x224c32582f305fa 0x1adc081831b181a 0xcb464541039236))) (q (q (w 0x210c17c86988637 0xdc01a854c8d6f 0x16c46018c86981b 0x14f2601c9af13be) (w 0x17ac5904c2b882a 0x126c42741cd839a 0x322e1df8d1698ff 0x21dc0ff8b9f1bdd)) (q (w 0x1c2413e849f0062 0x13e427d86c50d66 0x30344dc84f10936 0x1ecc4a981cd0a3e) (w 0x31fc3d689df176a 0x98a13ec61b1b16 0x98e17982fd0936 0x98c325427d84fa)))) (q (q (q (w 0x19c2131cc1904fa 0x98c6df427d97b2 0x136c4fa426392be 0x1d4e3a9845c8e13) (w 0x21dc5cf85011a2d 0xbe417e88b31142 0x98c24d89d105e6 0x2f2433542639832)) (q (w 0x2f6625a831c93eb 0x163a218c4310a91 0x2f66671822517b2 0xcf619e82a90906) (w 0x38242458a0b1ae5 0xba6adc4bb1912 0x33c46718bd9051a 0x8945d18756805f))) (q (q (w 0xcf40178cfb051a 0x19c219eccf109e2 0x2f6619e87578b9e 0x382a6b9c49f10e9) (w 0x37be2448b2f01aa 0x37ba704c49f1075 0x13c46ad8ce31746 0x1c4a6adc6710b9e)) (q (w 0x1adc44f8bb516c6 0x19c46ad80b31ae2 0x277c4fc89b9135e 0x1ecc4a98c0d0f5a) (w 0x40c1318bd90a3e 0x7c5ec46b7803e 0x12441dd80868e27 0x1e8c2448b1d1aea))))) (q (q (q (q (w 0x1c4c53580879216 0x1adc32582f905fa 0x7c081826309e2 0x2d945cf85848d6f) (w 0x274c32582fd010e 0x98c27886b70f9a 0x26645ec46b7803e 0x1f9411980648e27)) (q (w 0x1c4c4458a0f127e 0x300c4cc82db1232 0x1f6c3d687ab135e 0x13ec27c883f1022) (w 0x21c5d447139132 0x1c4c325849f10de 0x40c13184f10d6e 0x18442434087803e))) (q (q (w 0x21c2dd8ce31246 0x21e081826309e2 0x118c1d884dd0855 0x216235bc5b907e6) (w 0xcf42fa85f7128a 0xcf600f84f10d6e 0x9940068b47116d 0x291413e8671034a)) (q (w 0xbf411986590b62 0x120c43d80650986 0x2cc507890b0fca 0x23cc00f833d118e) (w 0x1eb44d784fb09f2 0x24ac4cc87b31372 0x21c4488b530f56 0x3608182630d6e)))) (q (q (q (w 0x248c3088d610909 0x13c400685bb19c6 0x3608182630d6e 0x35d4043c81f147d) (w 0x2c7424487a3054e 0x7c4858ae70c96 0x1adc0178482867b 0x12161aa889e805f)) (q (w 0x2b9c3258b6505f2 0x1adc006833d0166 0x21ba19ec10304c6 0xba389c90b093e) (w 0x2d92017c66f0b9e 0xbc3e689d306aa 0xcf438980b31116 0x40c131800d003e))) (q (q (w 0xcf624f887a801b 0x338c389c0dd090d 0x4c41aa80388f47 0x227c524888a8073) (w 0x338c2ca851f0072 0x231a3edc7a30166 0x1e8c05987db0072 0x342dd897119c6)) (q (w 0x3608182630d6e 0x3426f85b71ab9 0x37ea006c10304c6 0x365a081c53507f6) (w 0x338c67d42638446 0x2d4e48a8a728fb7 0x1dfa5d4c5b108fa 0x1dfe2fa8461077e)))))))) (q (q (q (q (q (q (q (w 0x2f661ab83590e55 0x163c368822d136d 0xfe42fa89651b6a 0x874186422d97b2) (w 0x2aac393811d0b5a 0x13bc3e087bb0976 0x24fc09e8a0f0652 0x2d4a186c7010ae6)) (q (w 0xc32380cbb50b66 0xc3648c86c90e8a 0xc342f58ab50399 0x3294249430d8a3e) (w 0xc3403083f30982 0x1ff427884f909f6 0x23345d48863105e 0x236c28f8701045a))) (q (q (w 0x344788897120a 0x190c4228dac956b 0x20bc3fe85ad175a 0x345c45e48459556) (w 0x1d1c42285e91566 0x26bc50780570d72 0x19cc3e687cb1556 0x2ea43bf88630ffa)) (q (w 0x11fa422c7010a3e 0x2eb41d2849d018e 0x31e28f85ad0d3e 0x31c2f4852b00b9) (w 0x1af435c87470daa 0x26bc50780570d4a 0x1f343e586ab1556 0x89c3ad80990ce6)))) (q (q (q (w 0x1414280872b0bee 0x218c41787fd0206 0x147c5d484d50576 0x233455a88450e02) (w 0x23c444b88db045a 0x1760068905003e 0x1d6a063c829188d 0x338c06a828d04c6)) (q (w 0xd1408184830912 0x3400f805d0d6e 0x11740af851a80bb 0x8b4466415f9232) (w 0x8b6006805d0166 0x2cc466877f17b1 0xd5445e426389e2 0xea41c48643052a))) (q (q (w 0x2d8c60280570e7e 0x6844d78a9b176a 0x1ff401787cd0f96 0x7c478851f10c6) (w 0x8b41318473120a 0x3402e88971156 0xbe006805d1ade 0x12443be83b51be9)) (q (w 0x23c447c85e10a2e 0x1dba02ec90509e2 0x11f452c83a509b6 0x277c4d78c1d139e) (w 0x167428f8b930efa 0x19bc5568df4845b 0x178443187fd0a1e 0x17602e88f111f2))))) (q (q (q (q (w 0x342518905005e 0x98e26f8482805f 0xba23ec49d1101 0x73448c402f92be) (w 0x1c043e0893f1556 0x13e427d8a731752 0x1ff4278892311b6 0x165428f8863105e)) (q (w 0x57a287c131027a 0x1db43aa81cd1402 0x1f1449f8aab1332 0x2ea438087c10f76) (w 0x1ff446d8a7309aa 0x165428f8863105e 0x225c482850f027a 0x1e8c01c415f91e2))) (q (q (w 0x25c42dc815f19c6 0x34017861b0b76 0x3448284a300ba 0x2ea4380830c8073) (w 0x1ff446d84f909f6 0x241428f8863105e 0x2ca0afc4f1119a 0x233444b815f0f46)) (q (w 0xc361a3838282bf 0x1d5428d8a0108b9 0x1f1449f89990eda 0x13545d487010f76) (w 0x236a287c51f14e6 0xc340bb850f0f46 0x16e409e815f0166 0x1ff430d85bb12e2)))) (q (q (q (w 0x165444b88f110c6 0x2414017862d0c56 0x1740068039119a 0x257c00684a3120a) (w 0xaa46628064801b 0x37dc4cf8df2805f 0x4a01cc53507f6 0x374202ec2b7196a)) (q (w 0xfcc4b2415f96c6 0x14d41fd879282ef 0x6dc1118256856f 0xe7c5498a4a861b) (w 0x89a287c53507f6 0x14dc6fb80150bee 0x16b649786b8844f 0x24ba316c07f07fd))) (q (q (w 0x323aaca8b122a 0xd7469d400d8ada 0x4c427084be8edf 0x16d2287c3fb0a1e) (w 0x120a3bfc5410826 0x6f410447a39226 0x278c23d87348f8b 0x34c4245447b93be)) (q (w 0x198c4fb878f02a2 0x54626f89e7191e 0x2e4c3c7c47b0ef9 0xa5428f81b105d6) (w 0x244e15a831c908b 0x346c3ac82291905 0x25c41134915844e 0xad418e816d0262)))))) (q (q (q (q (q (w 0x253c64487590456 0x4dc65787589247 0x346a1499f896a 0x2a4e6ea8d6c93cf) (w 0x2a6e006890713ce 0xc7255ac00d170d 0x267c3ac81b70382 0x89401c8c831bda)) (q (w 0x355a01cc3350b76 0x137401c81c18ada 0x147c55a88df19c6 0xe654d800d11ea) (w 0x33c43ac85b902ed 0x7044a789231912 0x23d428f8a9b0072 0x337400f4039801a))) (q (q (w 0x221448580db02ef 0x2cc6718907093e 0x31bc6b641c1801a 0x241c05981c18382) (w 0x344f3803911a2 0x26c419040398ada 0x344838039066b 0x140428289148073)) (q (w 0x1ecc00f89530a1e 0x1adc325859519e2 0x22bc6ab82f91492 0x147c48389e71526) (w 0x3444d803911ea 0x2cc0e08d428073 0x34483803911a2 0x70605080c88073)))) (q (q (q (w 0x241a01cc56d0071 0x3601c800d066a 0xe646c86b511b9 0xe219acb2b17b9) (w 0x15fa287cdbf0936 0xb410446b785de 0x1d660ec8d02805b 0x2f5248ac5d71335)) (q (w 0x248e4858c6f1a16 0x143a4cdc6b51b15 0x143e27883351246 0x36124cfc49f10fd) (w 0x267c4f3c33d0d6a 0x242c46c450f8a1e 0x1f340d08abd0936 0x267c477851f0ce6))) (q (q (w 0x248c1d68bdc9527 0x266c6df49239216 0x248c4f3499b9526 0x143e2878a931336) (w 0x300c4cc892f02bd 0x192c3d687ab135e 0x13ec5cf88bb05de 0x1fe442f84f109f2)) (q (w 0x5401f415f9056 0x12541ae80130776 0x3d455281690a02 0x192c17788bb173e) (w 0x2404022815f15ce 0x57e454899f11de 0x266449786a11489 0x1eac26b84d9135e))))) (q (q (q (q (w 0xbbc32589170f5a 0x229445b84f909f6 0x385c39a499b8d6a 0x1b244a9874513e6) (w 0x192c0e987ad0f66 0x13ec1778295132e 0x22fc28f85d709f2 0x20cc43388f3115a)) (q (w 0x266e2788b9f1336 0x1404282835d10b1 0x192c17788b71852 0x216635a88a515ce) (w 0x266c42c891511e5 0x15c46cc850f02be 0xd743b04915801a 0x22fc5cf85010a0a))) (q (q (w 0x22b448a864b05de 0x143c0af899b10b2 0x279c00685711b32 0x36642b8850f02be) (w 0x5dc671415f801a 0x5de63780db1216 0x35b2287ccdd19c5 0x126c46f87619246)) (q (w 0x313432d48599b32 0x34fc16c4915935e 0x68c0e281db1182 0x68e29b822b056a) (w 0x24523edc7930fb5 0x277c0fa89bf0366 0x169c402886b0f5a 0x23d428f8859115e)))) (q (q (q (w 0x57c00689031212 0x14141ae8d1a83eb 0x7d46d98b9f0a02 0x35b40af800d10b2) (w 0x57e0068d9902be 0xf5a0facccd18a9 0x266e1dd8859812e 0x554528830d03d9)) (q (w 0x19840de82890f8a 0x7d41a484e31292 0x249c06b8b0882ab 0xd2402281550cd6) (w 0x13940de8c6882ab 0x7d61a484df1292 0xbe0988715005d 0x34450c83fb147d))) (q (q (w 0x16f449385bf005e 0x2fda017c3490cd6 0x2f7419a83bb0a0a 0x6e40178a311b4e) (w 0xaac01740d183ea 0x3441a482cd05aa 0x342b8815503ea 0x9bc0f6402f82be)) (q (w 0x294416682ab01a3 0x25240de82890f8a 0x28fa0aac34909c6 0xf5c25f83bb016a) (w 0x1942118427083a 0xf5a38ac1bd0372 0x2f7462287750736 0x1c5436782cd1b86))))))) (q (q (q (q (q (q (w 0x19ac576804518de 0x5561a4804502aa 0x120a102c2050e29 0x370c15580e11b56) (w 0x1b3c16682d5055a 0x7d43358aed040a 0x15c41a4802f02aa 0x19f2017c15f001a)) (q (w 0x126c46c415589be 0x175c55e807483eb 0x187422b80758a3e 0x1f3c0d08aab15fa) (w 0x137c0fa42058f9a 0x46c06c81f488af 0x115c335892702fe 0xe043c34457808a))) (q (q (w 0x138c1f986631432 0x115c19c89a500b2 0x2af4598877088af 0x126c46c84df0906) (w 0x57c22b88f70a3e 0x1fa22bc00d0ae2 0x2cdc04b467d826e 0x254c4f98075076a)) (q (w 0x1d63d687b313be 0x2a945cf817d0edd 0x1d4325849b1c0a 0x342b88045005e) (w 0x16fc144830d08ae 0x57c26f84e31292 0x57a03ac00d0ae2 0x304a38ac0750cd6)))) (q (q (q (w 0x25c25f84bb0eea 0x46406c814f136e 0x249c3b7c17f0236 0x11403a87150b7a) (w 0x1d6006857102be 0x7c21583cd0ecd 0xd3402c84e307e6 0x57c03a8339134a)) (q (w 0x165c102867080eb 0x1c562eb88d7079b 0x279e26f87678936 0x1144f384830ecd) (w 0x57c22b8075003e 0x8223b3c00d0ae2 0xa2412989751012 0xec455e85c90ee2))) (q (q (w 0x279c24d87150906 0x1d43b3851f008a 0x342b8815f08ae 0x115e26f8dbe80eb) (w 0x12fc50c8ca5022d 0xce44d2834d07e6 0x115c2418dbe8e2b 0x13943b74767803e)) (q (w 0x1d9c3b7c5bd124e 0xf8453a4767808a 0x16944cc89e91522 0x372a404c7ad0f56) (w 0x22dc243848306aa 0x192c24d82ef11aa 0xc4c47784571012 0x1d4452876711da))))) (q (q (q (q (w 0x342b8815f005e 0xf5c1da857480eb 0x45c3ce89b7012e 0xa24186875b01de) (w 0x137c2718949134a 0x40c47f85d7008a 0x115c38a866a88af 0x57c022802f003e)) (q (w 0x3403a88f10ae2 0x15c40af80450ede 0x2de45c44457801a 0x9a40cd81ec8aeb) (w 0x115c1e688f88e2b 0x1d447888ff0bae 0x1d60068571008a 0xf3644f82fb10e9))) (q (q (w 0x311404b84470b15 0x1d6e24d8b2888af 0x1d40af876789be 0x1dbc241875a8edf) (w 0x267a3b7c075003e 0xee2404c00d00ea 0x116402b83850e8e 0x18740d389f30366)) (q (w 0x27e44b98c87147a 0x1ecc4ef8afd12a6 0x294a4f3c5d70f5a 0xf2c171c49505c6) (w 0x30b43ad8483075a 0x2f1c40489e70c96 0x1d9c2ca8927027a 0x57c01780750ede)))) (q (q (q (w 0x120c60f8d308edf 0x1d9c3b7875b090e 0x1d9e0af802f00ea 0x1d9e3b380750679) (w 0x28623b7c0750d76 0x122c6a28d6507e6 0x7c3b7880989be 0x1c3425d476f82be)) (q (w 0x121c1e98c1f040a 0x127446d85d70906 0x165449384e5040b 0x2204017815f0ede) (w 0x23c400688ff00ea 0x1d3c387470d8ece 0x165c0aa82048edf 0x23fc440870d11f2))) (q (q (w 0xbc03a876711e2 0x24ca03ac15f001a 0x1d46a14155817e 0x8160af801f1012) (w 0x176c590825d0c3d 0x35b2386c95315fa 0x139424d88df184a 0x241c0af8205124e)) (q (w 0xd546c9420580ea 0x121c24183a11b96 0x237c26f802f115e 0x241c0af8205170e) (w 0xea006c00d00ea 0x17c6fe402f81de 0x57e270871280eb 0x26e29a83fb0135)))))) (q (q (q (q (q (w 0x122a102c0af0911 0x140c4a247139b46 0x2a123d7c7af0ecf 0x23ea404c4b3002e) (w 0xbe43d349339ba6 0x3434587ae8f4f 0x279e4b88df68f5f 0x1f023edc3f90fb5)) (q (w 0x1c4c25d49f998f2 0x294620d84c08e27 0x324a529c4290971 0x330424983630ece) (w 0x324c2494a75801a 0x2a4e0dc82d4950b 0x9ea54dcce70925 0x5c408c476f8ede))) (q (q (w 0xfe43d44ab582ce 0x2af61fc87928f53 0x34aa50ec5271439 0x114466c4b09877e) (w 0x20c04086129653 0x2cc60de8a788c27 0x30aa59bc51f1149 0x3dc64944118822)) (q (w 0xfd409c84c096a7 0xffa1fac0830036 0xd943954b89889a 0x3140aa4bd986c6) (w 0x12e466b84c082ab 0x304e17588aa97ef 0x178646b85e111bd 0x2b238ccb9f0e31)))) (q (q (q (w 0x371c3238c630a6a 0x29d2614c829054e 0x73c65845698ad2 0x31366bb88d09857) (w 0x20a4634c0ad04a1 0x12441dd83350926 0x320e645849098f3 0x236444a822d1175)) (q (w 0x240c3fc882b10be 0x2b2466d422d91ee 0x1ad446f88fd105a 0x12441da8c83045a) (w 0x29d42b7856918f2 0x12443448ca2845b 0x322e53a8c838926 0x30ac45f422d845a))) (q (q (w 0x2bbc29f81a50e32 0x27c43be878313be 0x363c24880e5076a 0x233c44c8c790926) (w 0x240464589090bae 0x15bc116851f0ad2 0x36e449d422d94ea 0x19c238cc981038a)) (q (w 0x23dc44a88bb1b0e 0x20a43db807c9857 0x15a424480d50906 0x2b14414807c8f6f) (w 0xeb42e6825504a6 0x15a43db801f0762 0xc4c2e888fc8f6f 0x1f41fa899a958b))))) (q (q (q (q (w 0x10c03a8345101e 0x35424184dd1216 0x1edc2e2801f0912 0x2162116c22d0ad2) (w 0x8b242cc03f00fe 0x8b653a856f1916 0x8b611685691af1 0x24224cdc4290b99)) (q (w 0x240a647c9010bae 0x15bc1164caf9b76 0x8b653a8c8314ea 0x31e653a856f18f1) (w 0x320e5398b7b0f75 0xc4c479859911aa 0x23bc47a8c7911da 0x2ca63cc22d0ad2))) (q (q (w 0x231c63c8a750ade 0x32ca63ccc8b045a 0x1edc47683130a2e 0x23cc2b488f518f2) (w 0x15bc0024517845a 0x231c53a8517114a 0x8b6645822d11ea 0x312a28bc3131855)) (q (w 0x112451c868f16ea 0x124c5fb84910736 0x1302116ca75045a 0x2d42b4c01b1712) (w 0x28e62cb88a68f6f 0x38253ac22d0ca5 0x237a070c0af029e 0x21942c840398072)))) (q (q (q (w 0x3341674b759b2a 0x240c28b88ee9857 0x312e20e85c88a2f 0x316204ec09d0615) (w 0x101c4dd425584aa 0x7ce20381f29377 0x310a532c53714c9 0x14cc5474c4386fa)) (q (w 0xc3e14b830e951f 0x1f12562c5471589 0x138461247c58512 0xede14b83b698b3) (w 0x372a63cc3bf1a39 0xaec53f4c8b8902 0x200e02f880294ff 0x2b920cec5330339))) (q (q (w 0x5ac6ce4ae5802e 0x11e15480469963 0x2162653c08d194d 0x151458940298052) (w 0x17609b805c90b3 0x2b1213bca3d04ed 0xd1c4014ac58c36 0x1e8e26f87a2868f)) (q (w 0x45a401c2a71be1 0x16641824b13808a 0x168e2f385a2860b 0x25ca48ac0251229) (w 0x25a65ac5ab0366 0x31344674cc58846 0x2dce14e8b72999b 0x35fc45f4cd78a3e))))))))) (q (q (q (q (q (q (q (q (w 0x336e368899a99b3 0x1ae401881ad0401 0x118c31d40318d66 0x365463a8c36835b) (w 0x18ee1fd8ae31bfe 0x1a7a01cc03911a9 0x6942a146b38542 0x2b8e1fc84be8a87)) (q (w 0x28aa4c3c9870cb9 0x21842604a2b81ea 0x30de24884930736 0x31d645c85971175) (w 0x357a51cca391151 0x2f5a673c5010a0a 0x12ea67dc3db0732 0x2184656c4c1195a))) (q (q (w 0x260642689809a07 0xf741ed841f012d 0x30dc1df8d029a17 0x30ea61bc4910926) (w 0x167449942b5856a 0x229a499c65d0cb6 0x33451f4c3b8b3a 0x9ae135831c9a07)) (q (w 0xa1614281df041d 0x141428083570025 0x2b41ab805c9a37 0xefc1dd82b5188e) (w 0x31c202ec4910926 0x16542e78d550c6e 0xaa42c983a10072 0xfec08182291b2a)))) (q (q (q (w 0x28fc6f5881f0a6a 0x346c2788355056a 0x21744d089c500ba 0x209c42d894080bb) (w 0x178446a46378fea 0xefc1ab8c928bc3 0x30dc248849301e6 0x25ba3fac05d06aa)) (q (w 0x23cc44c88bf039e 0x25066ec8658904f 0x23043e08ac5161d 0x250432c88f51136) (w 0x2c3e6a7882709aa 0x217401c891b1b1e 0x1744d089c506aa 0x173202ec7f509e2))) (q (q (w 0x370c3fac06100be 0x18ee1fd863b19b6 0x22b2638c35d15c9 0x210645288af1082) (w 0x1914156863b00f9 0x22fc6478d528c77 0x336e47989091132 0x281e4818a071059)) (q (w 0x2aac43d8b0110fd 0x281c33987cd093a 0x147466a80cd076a 0x207c323825100fa) (w 0x336c41484d50c76 0xe44e28c711af2 0x14042788ccb10ba 0x1f602e8a750a0a))))) (q (q (q (q (w 0x363c4e2835d161d 0x246c4d0803915ca 0x1404278807d10ba 0x17602e8a750a0a) (w 0x174281835b14e9 0x230466c88b680bb 0x21ec35a887e80fb 0x30e14a80c28c77)) (q (w 0x15ea503cccd118d 0x18ec4414a758a4e 0x2c0622483d495cb 0x2c3e2aa84510aad) (w 0x31c622684490aa5 0x2da62ab8b690aa5 0x332e00b8015188d 0xf601e803f0aad))) (q (q (w 0x33362bc8e070ce1 0x33662e985970a42 0x1ac266dc2730c29 0x112454746b194a2) (w 0x1ac44a74a51889a 0x16ec2c646b1826e 0x9b42aa494f844a 0x114c2a9455584d2)) (q (w 0x284c3374d1b889e 0x34763cf805c9427 0x164a695c56300b9 0xe6c5b44d3b8c0a) (w 0x18146294d4398e2 0x2e465c8861c98a7 0x242c6a7c01f0ca5 0x143e63780db0a1e)))) (q (q (q (w 0x6c00e82b9103d 0x171e2e885c69aab 0x1f6c26085350cf9 0x141e283860707f2) (w 0x18b233ec1a1137d 0x32a4404873314a2 0xc72399c37106e6 0xaa418a833b0492)) (q (w 0xcee0f08558862b 0x1f6e47c859d1209 0x1d8e63885330ec5 0x1ea0a8c68302a1) (w 0x1ec2341c5310a66 0x338c55e836306ca 0x22623d8c6010a5e 0x1c4a6abc8ad1492))) (q (q (w 0x91c31a471386ca 0x1a1427442478b1e 0x288e3628a229ab7 0x181c1fc89690a0d) (w 0x4ac4b88a0a8a0f 0x322425c84bb07e6 0x25a617588bc8257 0x3382505c3bd073d)) (q (w 0x352a670c9f51792 0x363c5ab8d4d122e 0x8ec4b589ba9a97 0x172458d8ce092d7) (w 0x232a4fac9f515da 0x338648088a9064a 0x22fa6aec5031241 0x23ec48088ad1b22)))))) (q (q (q (q (q (w 0x12e4660877a9abf 0x1e2c4b589609ac3 0x14845798c7b0f86 0x5e00b802895e7) (w 0x159c1448bab0055 0xacc15c81971a96 0x32a434186471416 0x137c67184c30c32)) (q (w 0x120c25a850306b6 0x1ccc15c4029840a 0x138431685310c8e 0x13041ad848309ba) (w 0x6720cbc5030052 0x741ff8b890892 0x159c5af8256833b 0x352c1bd83791a52))) (q (q (w 0xffc33f83610892 0x8c40cb801b0ad2 0x137467184c3033a 0x137c1b1835b0b8a) (w 0x130462286190906 0x124a014c5030052 0xd6c281819797ee 0x11241cd8cac840b)) (q (w 0x311425a83d50567 0x140c014822d040a 0x2bca014c48306b6 0x174450e85c7085e) (w 0x1f0c3c58d5d11e2 0x24144668d2d064a 0xa447c88ff1156 0x120c26184df1b1e)))) (q (q (q (w 0xd6c30c84730946 0xd6c64587dc8053 0x140c6b042058052 0x2ee453042b98052) (w 0x246c1b08d8f1abe 0x81415c84c31aba 0xae601483a106b6 0x165c1028bb91a59)) (q (w 0xae447c88ff0a42 0xd6c30c80290742 0x1fc29c87d88053 0xd94407880907ea) (w 0x1fe33f837906c6 0x4e4102c2b30921 0x1fc30987b71952 0xd6c01480750a06))) (q (q (w 0x1d66ae848309ba 0x12ec25c845513e9 0xb3a09ccc8b09be 0x1dec3b18345055a) (w 0x2c6c3fb42b98972 0x209403d437b8982 0x13041bd81330d06 0x286c10181e88267)) (q (w 0xacc3058dab07ba 0x311425a877b033a 0xeb415c84e10266 0xd8c2e2801f1916) (w 0x7e1b083b10272 0x2d46d58c49101d 0x2d625c84bb02da 0x356430987b71951))))) (q (q (q (q (w 0xec405a84e100fe 0xd6c2818075003e 0x32f4438401f8052 0x24546434029985a) (w 0xf7c086849280eb 0x5a03fc22d0912 0x7c2838d8d06de 0x20c1fc8ca8802f)) (q (w 0x2d404b807e816b 0x7c3d884dd002e 0xac281848306c6 0x33045a98492802f) (w 0x5e2818363002e 0x23ca015cac913dd 0x27e432c407f93e2 0x31a099c5a70a3e))) (q (q (w 0x5c281801f0206 0x5200bc017121a 0x5c1d68c4706c6 0x2d200bc7670a06) (w 0x7c28180170a0e 0x3dc1b18012802f 0x140c00b8cc10926 0x5401f8992802f)) (q (w 0x1a6441f401f9926 0x114142403f9086 0x40e2af87ae818f 0x332a09cc4611601) (w 0x67628183631982 0x1ac409b81390981 0x4dc1b7819c826f 0x140c30c80170206)))) (q (q (q (w 0x4e615984c0826f 0x20220cecb23002d 0x1c4c27084dd128a 0xd8c09b819d0bfa) (w 0x172a09bc503002e 0x118451a8631051a 0x6763458d590ef6 0xa3451a867b0965)) (q (w 0x12e426084e119c6 0xd8c345835b033a 0x40c0a881370762 0x4de2818619002e) (w 0x4ac37e8c89003d 0xd8c28180170be6 0x91a00fc137124a 0x311a095c46107f2))) (q (q (w 0x4ac5d182b70026 0x17cc67184e112e2 0x40c2818363003e 0x4e09b8619002e) (w 0x4c03d80f70925 0x25c45d182b70a06 0x5c09b85f309c2 0xcea009c01f19c6)) (q (w 0x81426040178ace 0x1ee0098d1c803f 0x3de2cd82790c3d 0x8ba095c1d31641) (w 0x14cc12841378492 0x22ec17788a882a3 0x2eac0c981ec833b 0x8b60cd81e8840b))))))) (q (q (q (q (q (q (w 0x264a095c5db0255 0x4e60b8816d0272 0x2a140098bfb0eb5 0x8be584850306c6) (w 0x11f2123c4510921 0x1cac00988db17f6 0xa16117850306c6 0x140c1428b291631)) (q (w 0x4e439542b386b6 0xefc2818363045e 0x333a09cc5030922 0x4bc36884ef14a6) (w 0xfe44db8925016a 0xd6c14280130c0e 0x1ec28182b30272 0x1ee094830a8027))) (q (q (w 0x2d62dd87d50c65 0x98a097c0130641 0x8be4ab81398742 0x34fc17a8c6f1109) (w 0x4c46088fd045e 0x1b3c661422f89be 0x3514213861104a6 0x1f743d183a11a62)) (q (w 0xbbc26f84f104c6 0x98e278822f13a2 0x8bc13181391b49 0x2b9c481413989e2) (w 0x31bc454422f8026 0x192c17a82ef10fe 0x22ec26f84f1045e 0x96c3b741398272)))) (q (q (q (w 0x7dc11e842f1376 0x14fc4f489670c3a 0x26f40d085a515fa 0x27843e687cb0f9e) (w 0x2a4453785210b2e 0x128c1cb81f78ba6 0x4e40fa812f09e2 0x23ec0fb8900825f)) (q (w 0x4c251812f1212 0x25ac537412f89e2 0x2bf42cb861d08b2 0x1f2c2d289e90f9e) (w 0x128c23985d31522 0x4c48388ff09e2 0x61c5b6413991f2 0x14fc22c83a51376))) (q (q (w 0x165c290861d14de 0x1f3c57e87cd0342 0x1f2c2d2896713d2 0x236c60e85d31522) (w 0x20bc3fe84a30272 0x2a443e58521117a 0x4c48388ff09e2 0x27a2097c12f11f2)) (q (w 0x43424b41398ba6 0x126c6d4888c83ef 0x258a117cdbf1556 0x226c47a8527158a) (w 0x8be11787cd1c02 0x98e46683b71155 0x192142cca30921 0xb3c62e80dd04a6))))) (q (q (q (q (w 0x119c47542b38552 0xd1468380648573 0xf741ed817f083e 0x83a19dc0450f0e) (w 0x2140408283109a 0x83c17381ec86f7 0xa0c10742e786f6 0x27aa1dbc1e106f7)) (q (w 0xf7406d844719f6 0x5c464983c10676 0x5c60228567076e 0xeac032828905cd) (w 0xefc5eb42e7815a 0x740dc8a2f002a 0xb9c1dd83da8783 0x36c06b83c1015a))) (q (q (w 0x311a173c171008a 0x6e407783bb091e 0xf0619d82831756 0xcec1e083bf1925) (w 0xb32173c0f305ce 0x6e4155833b8692 0x36009800c8783 0x36621fac5090921)) (q (w 0xfd41ffc0390936 0x358a20fc7591926 0x324c1df83d708be 0x2f7401d81b90eb2) (w 0x23c449d88f88893 0xd8c286445191fe 0x2cac1eb84451926 0x15bc00680450732)))) (q (q (q (w 0xeec079817105ce 0x105c22084008733 0x1e1a1e8c3d1073e 0x115606b844182fe) (w 0x6f43e2836d03d9 0xf5c1d5834500ca 0x741dd839907a2 0xb9c2b7800d008a)) (q (w 0xf4622a80f502e2 0x11240dc83cb083d 0x1142e283d10076 0x248c07980ef0ada) (w 0xf46173856f02e2 0x324c1fac3bf07e9 0xeac13a441f86c6 0x89411580650076))) (q (q (w 0xefc19982a9063a 0xe7a13acc9306ea 0xeac1f883bb0732 0x1f140dc80650076) (w 0x9d4141826f0412 0x4ec07a8045083e 0xb9c2b7800d08aa 0xf4407980ef02e2)) (q (w 0x199421484ea84eb 0xd243428a030733 0xf5c3e28de087a3 0x107e042844503da) (w 0x3cc07a80450a1a 0xf0401d83bb07a2 0x248c22a827501de 0x5c4173856f001a)))))) (q (q (q (q (q (w 0xf0401d83bb0922 0x19aa01dc0ef04ea 0x15b422f8cc50842 0x5c61d583db07ae) (w 0x382a13ac03b092d 0x11408b80cd0782 0x143213ac2750076 0x15bc20f800d07a2)) (q (w 0xa245d588030ace 0xeec0b88065037a 0xd241e08a3f04ea 0x45c06680db08aa) (w 0xec59e817d008a 0x6e43ac801482e3 0x382c01d849484eb 0x11408b80cd04ea))) (q (q (w 0xb9e01d8b3d02fa 0xffa1e0c49b0071 0x15b42b3856f0a12 0x45c06d82e71672) (w 0x5c60b8803b008a 0xb9e0b8803b1451 0x9d424b83bb188d 0x3340be817105ce)) (q (w 0xec0228117167a 0x114102820e8077 0x5c6322839e819b 0xedc69a8ab51091) (w 0xa240e14205808a 0x23720e1c20f041a 0x9d65a888e9098a 0x61411e81f11a1d)))) (q (q (q (w 0x2b7a173c9730c3e 0x78c4c143b78342 0xffe2d48c9487a3 0x19ba20fcd8300c9) (w 0x2422224c909191e 0x2a7c45f44559442 0x12ce6f488be88fb 0x23a225aca771211)) (q (w 0x3232281c90909ea 0x13c449045078a5e 0x15be5c78be28ad3 0x166e429801310d5) (w 0x16ee1f285e30af1 0x25ec5f580f31a21 0x172e66985568b8f 0x176e68d8c3316d1))) (q (q (w 0x178e247817316d1 0x17ce46f84d51211 0x17f62448425090d 0x3452305c6910e3d) (w 0x249c3354015802a 0x17a421d854e8c27 0x9145ff443b9402 0x91616382c3028e)) (q (w 0x521a7c34f0cc9 0x153e1b18be712ba 0x26644d5462d8d12 0x248459c8d0a8c67) (w 0x33ca33dc3c30ac6 0x184233fc2a9067e 0x18462418487084e 0x20621b9c3730029))))) (q (q (q (q (w 0xce0198035154e 0x1a0e28585090029 0x164a344c0f312f5 0x51c5bf46b190d2) (w 0x6ac0038c350586 0x1bf62338bde8da3 0x29f2389c19303d1 0x266449586730fc2)) (q (w 0x1cae06e80648e3f 0x1cce50c8d39097d 0x142c1e180170029 0x14bc52540178a12) (w 0x1d662978ae88a17 0x1e4c4f389271335 0x54c301852f13b2 0x26dc1fc85010972))) (q (q (w 0x1d9e0e789ca8ec7 0x1e8e44e888716ae 0x17ee2fd85f90029 0x16e431a84170a15) (w 0x2422285c5f100c2 0x33743d247af8cb2 0x310c49347b18ac2 0xf2c24547b78f62)) (q (w 0x33742978a570ab6 0x337430281e10f4a 0x5b41ba43cb8ac2 0x295c6d3815d0566) (w 0x356c49380590b7a 0x33741e587b70f62 0x28fc1d6848a8567 0x295c5188a93055a)))) (q (q (q (w 0x290a1baccdd00b2 0x33743fb85cd0be2 0xacc6298375091a 0x107450542b38a5e) (w 0xf2e2c0855286eb 0xf41d683bd1416 0xacc15580d50a5e 0x12360b383828567)) (q (w 0x10022c0c4290905 0x154c63886150026 0x82c0f083bd1416 0x172412985c90512) (w 0xf44d883ad0b02 0xacc15682ab0c8a 0x189c24644018ace 0xef450585531a86))) (q (q (w 0xaac322803d068a 0xacc2e2828f055a 0xf41ba84010ace 0x159c15682ab0c8a) (w 0xab42b3803d075a 0x107a01ec6450556 0x1602159cb2d068a 0xf41598375884e)) (q (w 0x1584147820a807b 0x107e2e988fe8803 0x123645d82f510fd 0x160644282f51181) (w 0x14c42998d031461 0xd6400a45bd8c8a 0x180c30280148b9b 0x107466383ca8c0b)))))))) (q (q (q (q (q (q (q (w 0xf242e643cb8a5e 0x1804358886c8c2b 0x346c5b446278a5e 0x1e9612981be8d63) (w 0x1aea2ffc5ff0029 0xeb41ea46bb8eb6 0x1ec61b180148eb7 0x14a45cd436586ca)) (q (w 0x132454a8b3a8a53 0x8ae11589128f6f 0x288a224c44911e5 0x34c51f47c589f6) (w 0x1f5627a8ada81a7 0xb9e65a85ab05cd 0x26f44b38a4d0f79 0x1c0c3a683eb0b2e))) (q (q (w 0x28f405384370d3e 0x169457e8ab1094e 0x6343e587cf0e52 0x27cc3218c0d0cde) (w 0x2aac23389ed0bae 0x147c1d283a7004e 0x6364878cfc814f 0x37e22d5c4c511d5)) (q (w 0xff23e4c7c9056e 0x1f762c68593083a 0x1642207c603081d 0xc723f0c58d089a) (w 0xe8c49f48038552 0x10c430e43a38d36 0xeec48844318bb2 0x230407a82e917ca)))) (q (q (q (w 0x52404c1c5039e 0x2eda412c5f50bee 0x78c2b08cfd1a3e 0xe0c13382909093) (w 0xa4607082ce84cf 0x12a2426c4f51521 0x2ab455946eb8dd6 0xdce1b8837290db)) (q (w 0x154a1ccc3990ccd 0x174c55b45538b96 0x226c002888a8b97 0x2242333c36106aa) (w 0x199c44348718d6a 0x1674449466796ae 0x1cc27f81f2921b 0x10e410d87070e9e))) (q (q (w 0x2bc0a7867e83e7 0xaa419f8c17063a 0xae615c88de8873 0x1af205bc0b7147d) (w 0x20946b544ff8fde 0x234a1bfc37f02fa 0xf94677474f89ea 0xab46938552921f)) (q (w 0x16ac46f42ad854e 0x14262848cb88aa7 0x522d5cae51109 0xf1c409436f86de) (w 0x14c42998a3e9027 0xe0c0b381809227 0xab2492c24f0303 0x257632282ad8556))))) (q (q (q (q (w 0x15624b1c5010921 0x2bec48945598bf6 0x11bc08249138c8a 0x1a5c02b87bd09ee) (w 0x1cdc39f86ff0d8a 0x3be0778d088e7f 0x1ef603780710bd9 0x35e20bbc17700b9)) (q (w 0xaec4c9c9a106aa 0x28b24cdc79f138a 0x3d441e8c6306f2 0x22a432889c5054e) (w 0x266e3cf86191336 0x36c5b9846711b1 0x26de36782d11196 0xccc40183590275))) (q (q (w 0x119c49188d893b3 0x30ac4ec49e796e6 0xd1c25189b700b6 0x279c62682a90666) (w 0x2684480851f09ea 0x266c45d879f11de 0x186448188a90076 0x73c1758c2e936f)) (q (w 0x73421d8ca693b3 0x1df43e581f902ca 0x7e60e786f90e3a 0x11ec60286d109fd) (w 0x277c4d789e30e6a 0x27f4195832d03f2 0x271444a82eb0362 0x217c41587f90a3e)))) (q (q (q (w 0x22ec30c8903052a 0x3fc3cf88ef1336 0x1a3c48084c9136e 0x5941a544ff8ca2) (w 0xbac4ec81cd0876 0x1df438e86f9039e 0x271444a434b8f96 0x217c415834b0877)) (q (w 0x4c48188ef01fe 0xa543cf84ff11ca 0x1e7c02e850f1152 0x2e821a5c4ff11ca) (w 0x266e14a851f05d6 0x22a4477834b0876 0x23943cf805d0a1e 0x27144c9434b89fe))) (q (q (w 0x174287834b1176 0x1e7c27f88e50026 0x10ee26487d48697 0x184a27fc0db1b41) (w 0x39455347d5863e 0x33e466e8a569327 0x318a4dbc0db1406 0x67e32282e9033e)) (q (w 0x189e29787930c4d 0x137c06a82490cfd 0x28fa33fc15914ae 0x21a3aec75d187a) (w 0x2cfc24840878fb2 0x1f661a5887e8f27 0x3f2224c5030891 0x6409d40fd8032)))))) (q (q (q (q (q (w 0x4ee00d813a8033 0x28fa00dc01b01c5 0x2bc51f40998132 0x33e0678a3e815f) (w 0x28fa065c0cb147d 0x4b451f40e381f2 0x35606a8a3e81f3 0x28aa096c2a719fd)) (q (w 0x149c2dd42b18562 0x189e30086268b77 0x10c24eccbdd18d1 0x186c11744318a3e) (w 0xb9e02a82e6845f 0x2b24f3c1731a25 0xe8a4f5c5310a66 0x1a7429f853d0356))) (q (q (w 0xa6c05f82c68747 0x27ce67a88ca858f 0x2a224facc031ba1 0x19ea4fcc5970a42) (w 0x2684467467b8086 0x1864463885d189a 0x28665ee864693fb 0x3524fec79f13f9)) (q (w 0x14bc3ae4a1b9052 0x27f446188cc8ebb 0x26fc15e865a9187 0x147c4ef89af0e6a) (w 0x1d6405a88689443 0xbbc14a8164816b 0x28ae0d585409447 0x280650085e91821)))) (q (q (q (w 0x2c6058816b0275 0x2c6058816b0031 0x5ae2af84610c61 0x1f6a517c59d10f9) (w 0x220c17e8a3f90ba 0x363a521cd8f1132 0x294e3ed8a4b90ba 0x290c517890d05fa)) (q (w 0x25ba530c0f51487 0x714278845302d6 0x1654530883d1452 0x25be1b08d8f1486) (w 0x29861ae835f0029 0x362a4b7c96f1a2d 0x1f6c4b7837917aa 0x290c6c782a710ba))) (q (q (w 0x11f41798a3e92df 0x25be44c8d8f12de 0x22b451fc2f9147d 0x25be6c7889912de) (w 0x30ea53bc59d11ad 0x25bc6c7890d147e 0x216c4fa88ec947f 0x28a2542c59d0b66)) (q (w 0xddc1664a958442 0x345c07a82a7152a 0x2bfc41e8c230326 0x165441e8c230326) (w 0x11f41538a431b1e 0x243452587db05e6 0x11f45d98a3f12de 0x243452587db05e6))))) (q (q (q (q (w 0x18d21bbc96f1486 0x3bc358490d8bf6 0x3be24a849101e6 0x38a200c1b90801) (w 0x27f24b7c5fb1026 0x21744184a3f8166 0x292e2ce88ec9487 0xacc3fb815909dd)) (q (w 0x25ec07d896e952b 0x25be2af83c3151a 0x28ba54fc1b104f9 0x17ec418849f0cf2) (w 0x1a2451746799062 0x1f6a33cc679093e 0x195c41886790b12 0x2d82344ca4b0cf3))) (q (q (w 0x12dc3414a4b89a6 0xd9225bc8310b2a 0xd9225bc4b7088a 0x20c434584b71972) (w 0x2d8c5ad8a84896f 0x28bc53b89231876 0x19e4512849f0936 0x11543448353135e)) (q (w 0x26646068657096e 0x1eb43d987ab12a6 0x115634486791236 0x2ce40b4c1690029) (w 0x12de5cf8aa5018e 0x11461d82ef08fa 0x29dc2b68a2f1246 0x192c24d8377093e)))) (q (q (q (w 0xdde32b883108aa 0x2c1a22ac045096d 0x45a23ec3bb075a 0x290c3ed44b7819e) (w 0x15221bbc65706ee 0x1d6a132c54d04ca 0x330454d46798776 0xe845a046898d06)) (q (w 0x277c4d7853d0cb2 0x1f6e66488888eb7 0x161a418c53101c5 0x14bc6a04a258a5e) (w 0x290e24e87d8945f 0x278253bc2a7059d 0x322542c5dd09fa 0x97c49e409d813a))) (q (q (w 0x97e30e8625047a 0x15de19585771709 0x524a8c13512a1 0x9ac25d84bf0896) (w 0x34ac156495192a2 0x33d2156c52f0c8e 0x323c4794a9b935e 0x27146148dba955b)) (q (w 0x1d763ae80131206 0xfec6e187331a6d 0x1cce1a5875d103e 0x338450984f1032d) (w 0xfec15b82a70b9e 0x24040098903103e 0x26044e289c0832f 0xb8c249844f0a0a))))))) (q (q (q (q (q (w 0x65c61e834b01c6 0x1ccc26184df19c6 0x174447d419786aa 0x23d2399c8f31202) (w 0x158c18985d10c32 0x1d7430c88fc8ebb 0x240a3aec5630626 0x1d742b183130c32)) (q (w 0x295c12a89248ebb 0x24961b1868284ab 0x174e47285d311c5 0x3523aec75d0ca5) (w 0x24824c0c5310a66 0x3540a849c1802e 0x2b1632285330a62 0x2422564c0d5059d))) (q (q (w 0x23f44d0890318ee 0x2b7e4cd877c95b7 0x130c572cd4f0905 0x171467a8a5911d6) (w 0x2b6c4d0890911be 0x2dda56dc8fd1206 0x17447582b909ee 0x17cc11b86530ac6)) (q (w 0x21ac402883711be 0x2b9e48485210b2e 0x11cc4b5873f0475 0x36f430e845915ce) (w 0x101c36789fd042e 0x6940d481af070e 0x26844848c8113ba 0x226c2cb896713d2)))) (q (q (q (w 0x23f4481875d138a 0x6844358805106e 0x1f0c3c58afd0f82 0x101e56d87bb0dda) (w 0x240c56d8a7b0f81 0x2b6e20388af11fa 0x2b6e56d89c51135 0xda61b483670029)) (q (w 0x16342c8844d07f9 0x5b60b6801887fb 0x1741568589080d 0x21746148ada855b) (w 0x23ac485805c880f 0x1eec6438b3b0742 0x11362d388f50ee2 0x1b3c34d82a513f9))) (q (q (w 0xee40d281a90e86 0xe940d0843d137e 0x31ec3e0854d1642 0x154c59989750f42) (w 0x5dc22688df0572 0x201441b88091246 0x169c32988f50a3e 0x217448189a11212)) (q (w 0x125429b89d882ef 0x15341da8647103e 0x1f02152c2930a3e 0x101c460444d8cfa) (w 0x101e47a889b039e 0x1d6c32c805d0aa5 0x101c152877d135e 0x169c56d88f50a3e))))) (q (q (w 0x268442e89031212 0xed4210881a854b 0x120c3f2854d09da 0x1f041d082b91556) (w 0x12d467a8c7b17be 0x24242d3851f11d6 0x12543e489d88573 0x153459083b50b9e)) (q (w 0x1df22a9c8290a3e 0xae415685530eb6 0x169c56d88f50a3e 0x5dc02189031212) (w 0xa9444d89a110ba 0x2ef 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,92367500042293),(5,15089733908562725355524),(6,136355080093915),(7,115463853326510728799469615),(8,210015244656719),(9,2089179),(10,13825851550),(11,1148548762367156393),(12,981874339568910491),(13,954870335467126933),(15,128657760411802),(20,819754098429468729),(21,209463877877798),(22,6641620594089442721928),(23,106663500783767),(24,528167416438742332364419928394006614114308),(25,1396215943801511943),(28,9372081028507381694548),(29,12148088985),(30,1067480119575486633),(31,1333164457022914577),(33,11275534473),(35,70729097265500169176367258),(43,15089778950057228369924),(44,139104127639741),(45,11476992165),(46,136904634491092),(50,13691617436),(57,14942214005766452543494),(58,69293230127625294488727193038730076176),(59,1044962122310475815),(60,819753550150434983),(61,6369374840931826283952349406003218),(62,9372081028507381448758),(63,13209003790334295916614),(67,1058470169394167970),(72,10920747242002669969446),(73,8781713157805590405283),(74,1711436585125765173),(75,131955422773452),(76,13020446739),(77,1062978719441445059),(78,6369359983837966129967106720202773),(83,8539208914063286591853024137355333),(85,127242468005662085500534803),(86,106663500767381),(87,106663500800149),(88,119857237680279),(89,139650057699387),(90,5192893617573520463570199402463403),(91,7158138430403755819156),(97,11363577188362450542617),(99,8892375579258613211289),(100,10182981046451145187346),(101,873787398689071253),(102,70126183859674299409703065),(103,959373384130699413),(104,126456052375714),(105,959373384130732181),(106,959373385405841557),(111,819753549076562071),(112,116558635663509),(113,106664910143639),(117,1252017190694215698),(118,873798943896707223),(119,127558852591769),(123,13577312605488443400233),(124,873801142919995547),(126,819744752983539863),(129,136355616989403),(130,12765570287405265018909),(137,116560783286356),(147,10404224894390134603803),(149,1612350795918270511),(150,846777347407585433),(151,74962256307227312466083964),(153,4612194985665333264454),(155,1053937981793280162),(156,1630372891680661578),(157,981891931754954907),(166,124522753891449939326877716),(168,8523418178686975017108),(170,25692219556204164505796614),(173,995395035397914781),(175,120410818912413),(176,1270064574820999191),(178,115463853326510728799469599),(180,122609372348577),(181,9445818464107210006735),(182,119857707450523),(183,122608030015637),(184,909835989534924979),(187,76775977060005091323396134),(189,1342132618984276011),(192,1153043013259624600),(194,195720317820963),(198,8560329690579087990934),(199,11363577187812560371741),(200,128451984121095870547787811),(203,75264487766632369961230448),(206,8855256909476933795897),(207,1035952721147265174),(208,3449189),(209,421992342737659166614282111775157041176626),(211,1657386792661917765),(214,9445818463007429730480),(218,10773132750418941878306),(223,94569275629730),(224,10182981076687983411221),(225,8560099991054032584840),(230,1612358492499599401),(234,10846928735012546469922),(235,10847144907794660253730),(243,8781695141208057634974),(244,819750800968704162),(245,1035923583082487970),(246,1035927981531652258),(249,172879228499638258845803380607088704225286),(250,131955623403632),(251,999907979196276873),(252,566250962322759596926608412179355490615302),(258,8892375605648972652697),(272,9445818463006825767088),(275,8892393622247377756318),(277,1058449279075770522),(278,819750801170038951),(279,5152311464786966649650950448177207),(283,2535581008154745324392071835992068),(285,178126521458757),(290,419248481291501684398401637844056799313924),(291,16040837327),(293,8744603470484557111450),(296,815249400364548244),(298,9445872506751975858328),(303,61146779985810572598452726305787084804),(305,614074481177551579073395228692),(306,1612345298024710191),(307,9445813933015496458400),(309,846779546229661850),(314,138553096568925),(315,61146779990770794055744428843531812868),(317,1369121227842879528),(318,115463336817676664395079716),(319,1369155862660481064),(322,140754602934423),(328,7822266263500544499864),(343,986394983572717723),(344,100616656674969),(345,959378882964111529),(346,15772115107),(347,1071985918628880557),(355,11363577186163292930067),(365,210015244574767),(369,129205905408183),(371,61151708623732728287013357033615392772),(386,948299853193923863182257569851),(390,71335294173751263377039523),(391,11585118260682169860122),(393,1080992568865448047),(394,7527113854721228750996),(397,1711436583582212125),(400,139652204839033),(407,188185324230183448801647394820),(410,14899650739),(413,139100369076388),(414,126454038732902),(417,139101912670395),(418,13691756725),(419,99517077889177),(421,136905305038960),(423,1153060608666935469),(425,210015244574799),(434,2089166),(436,13825958071),(438,1062952877897916580),(439,140201558499502),(441,17114448055),(442,15906545869),(443,15704498285),(445,1044931332160143496),(447,626470506366955863571967516825),(453,1878046129221296178),(457,1080991467609555080),(459,136355147055210),(460,9445872496306011209884),(462,17114652855),(465,65305546098163960627262069445190795268),(468,1459212463857246274),(473,116561924366530),(475,1896136403697107047),(476,179225630400578),(480,9372081028507381694585),(485,8744815164409612288203),(486,6862999526923884249145),(488,127008761110697),(506,2089167),(510,71335294344911141041881258),(511,14315182367881767813124),(512,8892371074559071535267),(514,563016477834649641),(515,76775977060005091323396135),(517,7343049350197241128486661276581930),(519,1058472921193373862),(520,195719647174733),(527,9150665994297548857451),(536,13578415989046484197455),(537,38387564223372725196677199),(538,210015244394575),(540,9335034388832285180068),(541,572025879535648859),(544,92919269892244),(545,127557241962632),(548,115461787854225593566183548),(550,1715940185089040420),(552,108208011521562439939194918),(554,1085495065827418265),(555,8855500134100428792012),(558,1513271052884099148),(562,139104932954299),(568,14757800629119163580434),(571,140201558442036),(573,126034132639500296744484900),(574,1044952224625926297),(578,100617394012212),(582,8855256894083771007033),(601,1135023666544484406),(602,1144052858447970397),(603,7859186762798689599624),(606,8191345281055143182492),(616,7646782895129759473395760938139652),(628,140754468823253),(639,959367338091905177),(641,1144052858447954015),(643,129208119943349),(644,140754603090127),(645,8892389116999288594608),(647,1121516718034165913),(651,76775645036653102035697776),(660,1878057675569782834),(661,1612349146650714147),(662,1896074272699867186),(673,1603372184301748292),(674,23891640325),(679,17181958379),(680,13020618931),(682,1044962122311000235),(684,8892375605648435757214),(692,1892447),(693,140754200436905),(695,4612172440176251281444),(698,38387453497865138430500917),(699,114859316620743559686299693),(703,1396146674501853206),(704,9371765728147974070329),(706,810731503931039785),(707,15168135351),(708,16712081639),(717,8456454161),(721,63140905975321729185755990396451733508),(722,3416427),(725,9372081028507381202968),(726,960756323050346804231322861572),(727,1711436585461260333),(733,13355929156956256428111),(734,1139537714552938649),(736,1153060609002799285),(738,138554573168874),(739,132506655146137),(741,572019282331656272),(742,13825958062),(745,8855491117548680634458),(749,1044962122311393478),(752,9371999958215322099796),(753,8560329705974935437463),(761,1144052858045317213),(765,132507192058014),(766,14295867540),(767,571996610686721521227194974366),(770,131407411994782),(773,139104396075196),(775,1135006073419169829),(776,1067474072261460123),(777,1139539913106489500),(778,127006949204142),(780,2089209),(787,9408897950511454011578),(790,17114800363),(793,27717001307),(795,579387977797812130688010534940),(796,9445818460807802511536),(797,8855473066866287550488),(801,231453774987314),(806,144292685089085652270550895188233391587332),(807,16980582632),(810,9445818464106941358256),(819,810740300024061992),(826,572017632728563750),(828,127557644714179),(829,1121528264114110616),(831,76472712510875412037148821),(833,17114587310),(836,17114185881),(838,16980582641),(843,14351864145614343290884),(844,1333096279584350225),(845,14499438098204019703812),(846,1769969080590188548),(847,14647012050793696116740),(848,210015244656687),(849,14942159955973048942596),(850,14794631044877875544068),(851,15089787958356128956422),(852,4612194985665668808784),(853,3449173),(854,19932323896),(855,3547445),(856,8560329705974935371934),(857,119988322814695694584037380),(858,69827377897575),(859,1396182408629755926),(860,14315015698961427202052),(861,16644735128),(862,14610163604140780027908),(863,14794640053176776130566),(864,14942204997467551956996),(865,4686036005155968368732),(866,14351918195407746891782),(867,3449141),(868,14610172612439680614406),(869,130869835760325128897200163),(870,126034132481866612198375459),(871,12550840484),(872,419241834482153723785581903619685368332292),(873,3252501),(876,421968579602571825396126138426734550319110),(877,3514649),(878,3219739),(879,1116958684661334040),(881,14351972259497553444882),(882,233103042428978),(883,14295400541),(884,210015244656743),(885,14130629349410131820570),(886,3383643),(887,3416379),(888,3219749),(889,3252517),(891,3252519),(893,3449129),(894,37782916801080430097506354),(895,3186987),(896,563006583974764585),(898,215509514117186),(900,1711436583582261277),(901,1765437995051483176),(902,1914091971288031279),(905,819750800968704165),(906,126456052408487),(908,55315034644333738278608999),(909,11363464597822077575204),(911,1860056469052260407),(913,3187055),(915,3383611),(916,3416411),(917,959378882964062357),(921,9298240005718479437935),(922,229254751731762),(924,3219781),(925,230905965584491),(926,1153024870512304281),(927,258937625823242484991772593896565196514078413247528964),(928,3187015),(930,3252551),(932,3187019),(933,13356212885382383886434),(935,981901275522916436),(937,1747458233507364940),(938,68726657818669),(939,25637544063),(940,1085496718383702182),(941,1878118150991347810),(942,136905305702511),(944,1144031415488200825),(945,129208120205519),(947,4464575975085996171305),(948,8892375605648234561704),(950,3514721),(951,1490718417781882920),(953,1720444883825385566),(954,14228742341),(955,3481957),(957,128656686538949),(959,7383678546518012194749183076696100),(960,1720444883825385563),(962,3383659),(963,92919471218836),(965,3481963),(967,108504708255088173711245348),(969,140201021694126),(974,116560313409685),(975,2040039),(976,227055728476210),(977,55012766377003427652223028),(978,130303403532450),(979,11363757365882918445097),(980,623994324130717185557332091084),(983,14020669548871533035612),(984,17114448030),(987,4612172458870298001482),(988,810737553594581141),(990,13503521126143666995231),(991,4612194957624632320041),(994,517250301749840553624015223829512690122756),(995,495455339551440964),(1002,1139539913106227261),(1004,136905304703000),(1005,1121528810580656168),(1006,71939757254718455763452074),(1008,1062978719843999914),(1010,14295793821),(1013,99740549559793661095010370),(1015,14647124667723489001476),(1017,1135026967160651972),(1018,138554573168797),(1019,112162334195860),(1021,1049447025811333268),(1023,1711436585461309493),(1025,846779546430947482),(1027,140204712902855),(1029,32644797429120939409686569),(1031,12617949347),(1033,130857454854339),(1035,959381083128357000),(1037,959381083598143624),(1039,15772180658),(1042,132507192090782),(1043,628949710917721055763960397918),(1044,15772065955),(1046,108208232837426736717086790),(1048,1040456320774586519),(1050,195720318378052),(1052,139651869786294),(1054,100617462005913),(1056,9372081028507381432372),(1058,38387342839913744695730217),(1060,1085494516071678121),(1062,1720444884228071515),(1064,229256563884123),(1066,2515296122368746694291070814126084),(1068,13135541006139734458404),(1070,2040049),(1072,100065961246871),(1074,102266259726501),(1076,102266125508775),(1078,14130701413051953242153),(1080,8486258948471169884200),(1121,14228602938),(1157,117111143178393),(1158,72846488539946319787458718),(1159,17780270328602092265278209970992627716),(1160,13289054361),(1161,1040456322788065461),(1162,8458074322377180914065677656301584),(1163,563016481458847800),(1164,14462598659850004201478),(1165,15705358435),(1166,1582191371073917402547305542893572),(1167,2089298664070889265111775794298884),(1168,1892574),(1169,14295670937),(1170,2089183),(1171,139104127639708),(1172,2761035),(1173,3383607),(1174,213860246675522),(1175,208915598319661),(1176,1711436583984914485),(1177,14020660531782445146172),(1178,10847144907794861588519),(1179,102266796671027),(1180,1085496718316355754),(1181,1612350796187099174),(1182,188181697009966716149051817988),(1183,14499483139698522718212),(1184,594281949503504287544094998620),(1185,8781708649255677542556),(1186,1818783),(1187,1139541013624758459),(1188,139103053766828),(1189,15772475570),(1190,11437445227251558137897),(1191,8892402629447102455981),(1192,8117553784117240676506),(1193,3481959),(1194,4464382312605236477972),(1195,544997684500004920),(1196,1148557009375445199),(1197,140754468577483),(1198,1044962119291134120),(1199,16980517083),(1200,1630371791967707210),(1201,14698537158),(1202,1062978718233223331),(1203,1630365194897940522),(1204,9150404781666642337833),(1205,405370151186817093),(1206,1153060609002537121),(1207,16175128759),(1208,132507057873052),(1209,195720318345252),(1210,3383655),(1211,136355146301539),(1212,11363757331797856657444),(1213,1892502),(1214,140754468831413),(1215,140204713017525),(1216,1040456322788008085),(1217,127008760996006),(1218,4685968444563615531058),(1219,37782326334113491792052244),(1220,140204713017564),(1221,846776247694729379),(1222,3088681),(1223,195719982514212),(1224,208915598630972),(1225,11437661400033671946278),(1226,24764162104),(1227,544996034964029478),(1228,3383679),(1229,15385543880822936215593),(1230,11363577187812761837597),(1231,131951596871792),(1232,2072825),(1233,4464364296557258113044),(1234,16980213949),(1235,1153054008375845024),(1236,120409812099222),(1237,25636626523),(1238,4058747612061388652585),(1239,3416445),(1240,16980517077),(1241,93090424327064095132295193),(1242,120960574922947),(1243,9445881522746786488473),(1244,3481897),(1245,1486237360290619461),(1246,4685981960860928294960),(1247,1603350194404778020),(1248,140203706343593),(1249,25636626511),(1250,2039977),(1251,1612358492768493638),(1252,563016479982190648),(1253,544992184458739750),(1254,25703686200),(1255,1603407919570575428),(1256,69827109306424),(1257,3449209),(1258,14765695181),(1259,17181909233),(1261,572023680713678904),(1262,13135225823437870047300),(1263,3416421),(1264,572023680512278584),(1265,3416373),(1266,8670987650768714547362),(1267,1076489519061786775),(1268,1630365194897940554),(1269,127008827957397),(1270,1612358493171146790),(1271,196819494158374),(1272,196819964190790),(1273,14020606462192798883898),(1274,4650225346454320108307589007117693371809841156),(1275,139104396091548),(1276,544997684499906596),(1277,824258248886730900),(1278,16711630906),(1279,13020651699),(1280,14094924830806597451855),(1281,140204712886453),(1282,11363446581224343371796),(1283,9372081028507381481530),(1284,23892639749),(1285,1040455772294119619),(1286,1414199006430928922),(1287,208915598368797),(1288,17114800369),(1289,4686036005155095937084),(1290,572025879535648860),(1291,227057674862686),(1292,15168192693),(1293,1058463023441027221),(1294,13355951675504417628234),(1295,27918278712),(1296,126035128889809657284673589),(1297,115463853326546462927396895),(1298,129208119943351),(1299,1071983720075411495),(1300,14899863702),(1301,1603335347977494563),(1302,846776247694712995),(1303,129208120000699),(1304,139100369076372),(1305,1612358492768493606),(1306,9445881516150992003248),(1307,572025878260178997),(1308,1080992565509857332),(1309,140754468700317),(1310,202317723713553),(1311,1144051207033487528),(1312,1085498367583994054),(1313,136905304703061),(1314,569483248557709473859642834972),(1315,140749300826173),(1316,544994935116832809),(1317,1711436583984865309),(1318,470968576149796767899684002923542193684484),(1319,7748194939218750706883370458152966),(1320,1040445327000658083),(1321,138554169557101),(1322,4169446090902021226537),(1323,139103053717676),(1324,208915598762076),(1325,1071983720075411625),(1326,11363460092572981239833),(1327,188186834760201105790816354310),(1328,1687735),(1329,195720653922372),(1330,8892402629444485013660),(1331,4685968421471253839910),(1332,208915598762044),(1333,1144016572014460980),(1334,122606352302232),(1335,572019282264440900),(1336,1603343596931948585),(1337,208915598770261),(1338,13355938164705535516714),(1339,103366375415956),(1340,103366375415972),(1341,1896077572711030825),(1342,1396148323836420118),(1343,69822948220969),(1344,210563725279268),(1345,1053968769662468258),(1346,4686017992405652463672),(1347,195720318378020),(1348,544994935116857380),(1349,195720250826797),(1350,1044962120432017571),(1351,1071983718196240547),(1352,1720444884228071518),(1353,846776247090700436),(1354,9298154420829597089961),(1355,114362363740231),(1356,15168102581),(1357,229256563925083),(1358,1342130966160039973),(1359,115463336817676664797782057),(1360,1612349146650828835),(1361,544968543952085028),(1362,100616052613256),(1363,11437233557519181594646),(1364,990912327766794394),(1365,3449191),(1366,9372081028507380973679),(1367,3449143),(1368,12765570287955625025562),(1369,13208364209366475661353),(1370,10671562888),(1371,572019282465882192),(1372,878300893853974677),(1373,14765695171),(1374,8781708649257691111597),(1375,1603340847884443689),(1376,100616052613268),(1377,572015983461122086),(1378,1040456322788008104),(1379,126038375449184045097173028),(1380,7859186777094220038306),(1381,116561924366499),(1382,1612350796187099206),(1383,1117024664621211816),(1384,66801195250985285234892936),(1385,1711436584052023349),(1386,563016480049299512),(1387,563016481123303480),(1388,209465488818270),(1389,1144051210657808510),(1390,202317723713613),(1391,13245721568272628228137),(1392,4612194981813821022249),(1393,1058466873409659034),(1394,1121526064353075413),(1397,572025879401316444),(1398,131957302050973),(1399,3547447),(1400,14295793685),(1402,4685896363877215911958),(1403,4685896365526550503446),(1404,17114652846),(1406,3481969),(1409,8781695141208057520291),(1410,1414163272303042586),(1413,4685981958111276711986),(1414,11363464596172608577555),(1415,1044962122311262374),(1416,27918327902),(1417,92919001432212),(1418,116560782590006),(1419,990912328840593594),(1422,819747501359702073),(1423,1657393389933281360),(1426,1080980467190964308),(1427,8670987641972017627331),(1429,1818819),(1430,117110136520861),(1431,1622111),(1432,846777347407716521),(1434,16711999657),(1435,126455917600820),(1436,127558315794568),(1437,208915598770267),(1438,92919471218838),(1441,140754468831419),(1442,1062978718233215151),(1443,1396148323836420134),(1444,3252549),(1445,207996898736464508075831853060),(1446,13208364209366475890755),(1447,1458275),(1450,179225630400581),(1451,819754099503210553),(1452,1085496718383702214),(1453,25636626463),(1454,11437481256048577101871),(1457,208915598319645),(1458,1693453527530406009),(1459,8781713157805590569165),(1461,229255087276082),(1463,126458065084500),(1464,210563054059570),(1465,4685914399168258334775),(1466,8707921672961711882405),(1467,37726237701609613682603340368872850858710633857028),(1468,1878054926186668085),(1469,27717001326),(1470,208915598368813),(1472,15121510078609214046209153087049875460),(1473,37781145737989174753378333),(1475,139654620758101),(1477,4685954936513512489010),(1478,25502392397),(1479,15532644931812305838116),(1480,1607847196761096272),(1481,13208440772759499759657),(1482,2679109),(1483,1342104577746755623),(1484,1144041864204927194),(1486,1878059874593038386),(1487,14899667097),(1490,1085464278562291865),(1491,122060421251162),(1492,68726054101069),(1493,1044931881915941017),(1494,14351949740946371952644),(1495,1153060607122931818),(1496,463908148705927209),(1497,15503646873),(1498,1603350193733214249),(1499,8560329705972250853542),(1501,1333096278779002897),(1502,12175328514744127152194),(1503,119860995498074),(1504,1873567267733037106),(1505,210015244656747),(1506,990912328102273181),(1507,98966248038452),(1508,139101912670389),(1509,138554371817629),(1510,128657827389637),(1511,1153060608599883932),(1512,1144016572014461054),(1513,93095405637018588191014948),(1514,959370086871089305),(1516,140204377227384),(1517,1603340845535633449),(1518,13020602547),(1519,4612172461069388365874),(1520,1724175665335251888982071854546948),(1524,14499523693536048365572),(1525,132507124949218),(1526,9372026982009962094644),(1527,8855473082259450224692),(1528,128654940856372),(1529,1711436583582261301),(1530,90069069184355891866329122),(1532,1751954682080706564),(1533,14899470489),(1534,1801489334609272867),(1536,136354072313941),(1537,229256563843149),(1538,14021128846211247677481),(1539,1459212464327065669),(1540,9150639029325103300719),(1541,107606351877260708879630372),(1543,14647174186978827886626),(1545,9150395774467387613225),(1546,1711436583985127484),(1548,116559507824680),(1549,116560447348790),(1550,1878054926387961875),(1551,98966449619093),(1552,208922041360492),(1553,126455112851618),(1554,120960574529689),(1555,210015244607591),(1556,1058472368551665832),(1560,210015244476447),(1562,1387139475112747028),(1563,1053964373293711512),(1564,1837514832556367938),(1566,15772082339),(1567,1071985919434211494),(1568,1892375),(1570,16107839691),(1573,1080994218401947820),(1575,9335137998565172445353),(1576,9298212981914779746415),(1578,1153060608600146101),(1579,130857387237542),(1580,120410818715801),(1581,1878060973500547109),(1583,9298239999120672194769),(1584,954870333856481429),(1586,886441843551989962457528729658),(1587,64079709988103594253148296),(1589,9445818464107210014889),(1590,107605761446326966176481300),(1591,120960574726297),(1593,229255422951492),(1594,1080992565644075062),(1596,1040448625804075144),(1597,563012082405703748),(1598,1765472632016846924),(1599,14228070417),(1600,195721459228708),(1601,572025879535648853),(1602,139104395952309),(1603,195720318345284),(1607,9372081028500267327591),(1608,8560099994902725992584),(1611,94569275646117),(1612,208915598762075),(1613,103366241173541),(1614,1878100562362212459),(1615,16175161575),(1616,954862087989067925),(1618,102265051635863),(1621,837761893560393765),(1623,9372026955621683495024),(1624,6863008538523467964552),(1625,27918327918),(1626,1603343596663513133),(1627,106663500832919),(1629,1657386792662171727),(1631,1603335349118591012),(1632,1818831),(1636,16712081577),(1638,4685968450062046216266),(1640,210563859537958),(1642,108864671596693),(1643,4685936917166395187255),(1644,69826572542026),(1645,1144046262788374734),(1646,130304276013204),(1647,1148554259388022904),(1649,121510733455532),(1650,1040432131384615062),(1651,14967070894),(1652,107605761603952953134563373),(1653,140204713017531),(1654,269893900405549592242462785540),(1656,13691756731),(1658,208915598811227),(1659,139104932946133),(1662,1040432131183288470),(1664,56826192017953759826256025),(1665,873797844385079445),(1666,1148549312122437783),(1670,1040440927007817886),(1671,1541591888941272553707278082113540),(1675,13825925301),(1676,8707921670213134147747),(1678,16711901396),(1680,15504007351),(1681,1071983720075387046),(1682,918833841732681881),(1687,114856808138313647308800092),(1689,1153060609002479789),(1693,8671010170415783207082),(1694,107602220121856116385284149),(1695,9371765743541136859193),(1696,15168192699),(1698,139104060407995),(1699,15503630499),(1700,8707709974640019710116),(1702,74962256307203669542961260),(1704,628943059907026603956937662577),(1705,4685968447312394379305),(1706,1058453127299514548),(1707,76168968220261088685293666),(1709,140204713009365),(1714,139104060408012),(1715,1612349146919657510),(1716,13135216819544397938756),(1718,139648178307193),(1719,9372062984418702459000),(1720,9372080998817211940988),(1721,102264782921786),(1722,7859231810341714550933),(1724,76776087785532469097693352),(1725,837768498012176421),(1726,1720514709860327518),(1728,14020669548878781644926),(1730,138548666663033),(1732,1622175),(1733,138552693194873),(1735,138554573144173),(1740,9372081032906099441784),(1741,1711499815500619836),(1743,9371900854832117121145),(1746,72544183072829204031111222),(1747,139100503318676),(1750,1116992771199557683),(1751,918833841732616340),(1752,9297996781647626756220),(1753,13873095594086592053374),(1755,8633913994994082898026),(1758,13577366650333441122352),(1759,126458065264742),(1760,15168192695),(1762,1135039061720694877),(1764,113811936993429),(1766,124806113853605),(1767,628946084214071732561583390922),(1770,117110539198617),(1771,15385080012813586153514),(1773,1040455773703495846),(1774,8191345281054807646380),(1775,116560783286393),(1777,954862088324022309),(1778,1040455772025512107),(1779,138554169589859),(1789,124258371535043),(1792,1720507014756221055),(1793,1414199006430928938),(1794,7822239241349198676025),(1795,3137899),(1796,10201538577),(1798,1603350194001715241),(1800,778311),(1802,179225966002247),(1803,179226771349575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475392 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5da152c42107ad 0x33d20bbc79f080e 0x217448142ad889a 0x23ac47a81b1055a) (w 0x268448442b980ba 0x226c0bb88af0572 0xd546a842b98f3e 0x1ddc3e1809513fa)) (q (w 0x226c0d885a7137e 0x2174481879f11ea 0x24220bbc177115e 0x217456d817719ee) (w 0x13d447241778572 0x140c35a88e08573 0x1f3215cc2b909ea 0x23cc2248a6f014e))) (q (q (w 0x250448088fb11d2 0xae413a80391b1e 0x194c2b1805d1342 0x27c326440782ee) (w 0x2b740d7838d086e 0x14ac23f84a9094e 0x1ca457e898f00fe 0x1aac5558643014e)) (q (w 0x1f343e587cf0342 0x2ab422484670a3e 0x226448088e911e6 0x169c575409f9002) (w 0x15cc04f8a43014f 0xe413a82b9080e 0x194c2b1805d1342 0x12742d5409f82ee)))) (q (q (q (w 0x7429b83fc880f 0x228c53f88c487fb 0x1974484444d911e 0x2e541d4447f896a) (w 0x1941dd82a4896b 0x12243f2804301aa 0x5a2152c90b0906 0xefc0228aa506ba)) (q (w 0x5a65cf89111136 0x248c4578db305f2 0x126c24f88df110a 0x1d2281c9070c96) (w 0x23d44df8cb50a3e 0x22bc4ef886b12f6 0x68c0e140758b4e 0x151c4df800d034a))) (q (q (w 0x159c2f141a3920e 0x23d429787631242 0x146412f41a38346 0x19645b18c8109ae) (w 0x2a9c0e281a311fa 0x34fc14a807501ca 0x221402283551182 0x241c4358805093e)) (q (w 0x234459d88eb13be 0x169c4d788af012a 0x197a03ac1ef1212 0x2d2a0d1c32d09b2) (w 0xbe42918577180a 0x1d444d8bdb1492 0x21ac40288af0346 0x277c48485a7120e))))) (q (q (q (q (w 0x2bf43d689e3135e 0x140c3d5892b0f66 0x241a03ac4731206 0x1eba03ac0750ec2) (w 0x1eb44d780750be6 0x240c48485a70a06 0x25ec0b980fc80eb 0xf0c00640fd9242)) (q (w 0xc2a0d1c3d707be 0x158400641c38646 0x97e40f80d4801b 0x140e1d68ab90911) (w 0x4c0bbc9c502ed 0x148e2618ad68a33 0x2b522a9cc231079 0xe241c5457789a6))) (q (q (w 0x17ce4d78bf28717 0x26bc19286e70cb9 0x82a326c5f3109e 0x26c00680cf03b6) (w 0x214c252830a801b 0x217c39a828f001a 0xddc2d3853b0986 0x26bc04a865d0b2a)) (q (w 0x19242f9884f0dde 0xb240d287a7107e 0xbec41d82ef108e 0xa5c32680b9058a) (w 0x12006c9e3064a 0x17ce30c886b1992 0x1ffa326c6b510d5 0x218c2f9885f135e)))) (q (q (q (w 0x9d4569400d801a 0x22522f9c9af0cae 0x15742b287d91366 0x2d605a858c8acb) (w 0x14bc2f886930aba 0x16543ff893311b2 0xc9432b8303012a 0x15762f9805d135e)) (q (w 0x24cc2ca85f10169 0xc9432b8303012a 0x15744d787ff0aca 0xc944f185f300ba) (w 0x371456940b5852e 0x14bc499455d8cae 0x1741928657016a 0x26bc3ff855d0be6))) (q (q (w 0x26bc3ff855d0d26 0x15760378128816b 0x25e45868565953a 0x22ec58282ed1c06) (w 0x1a940cb87070dc2 0x264426c88e50d82 0x29a46cd87d90ff2 0x197420a87ff125e)) (q (w 0x278c4d78325012a 0x65e05a800d0dde 0x15922f9c2ed15ed 0x2dcc2b2ce030152) (w 0x1bc10e8e028cbf 0x1f6c61e80990252 0x47425d84f10cbe 0x1a9438386e10616)))))) (q (q (q (q (q (w 0x6c40d5853b0d82 0x343778297004a 0x15cc20a8b631322 0x1974261809b125e) (w 0x26bc04a8595064a 0x2d44f1829717a6 0xc9432e84c3032e 0x2664d7809506ee)) (q (w 0x27417b856b111d 0xc9414b871b0592 0x26e23986ef13c6 0x26c0d88cc9111d) (w 0x1fb435286930daa 0x2d4006892f0132 0x10545b18991032e 0x26bc04a83250cba))) (q (q (w 0x26e49888e48133 0x11fa05ac0990a31 0x2644d783250cae 0x169c04d4099816a) (w 0x26bc04a80b51422 0x84c18440998132 0x61c187409b8b1e 0x247205ac4a50fde)) (q (w 0x316a094c82f0ffa 0x2543778297016a 0x2d64d783250cba 0x380c506855d02f5) (w 0xa5c23c80bf0e6a 0xc9432e80950dde 0x27426789af0636 0x1b0437086d50e0e)))) (q (q (q (w 0x1bbc14b892f0d4a 0x25420a8023001a 0x26bc192865d0292 0xa5c4f183250592) (w 0x20bc5fc85ac813b 0x1cd404e82fb0176 0x8c38d8099001a 0x19740a48095082a)) (q (w 0xa5c19282c9135e 0x24bc352409993c6 0x25420a800d0daa 0x2764d783250cba) (w 0x28404e81070191 0x8c38d809908f2 0xb244d7865d0292 0x2664f18297064a))) (q (q (w 0x3426980b50d79 0xc9432e8415004a 0x2644d780950486 0x28624f8878813b) (w 0xc036899100f5 0x29a42b2830a8007 0x1a9437086ef052e 0x3401286c10e0e)) (q (w 0x90c192865d082a 0x27404c89af012a 0x1b8429d87350006 0x3437782970d4a) (w 0x105404c8243004a 0x26bc04a83250cba 0x26bc192865d09b2 0x1b61fd89fe8007))))) (q (q (q (q (w 0x1ee46f8177170d 0x7244f7843d0771 0x2f7415940958a56 0x27606a84868133) (w 0x1fe4848c5100fd 0x125205ac6a104f5 0xf1c2ad849113ce 0xeb424440c98a5e)) (q (w 0x252c0648bdc820f 0x22401f81ff038a 0x1ecc4dc81ef011a 0x158c431403f8c96) (w 0x213a01fc03f0293 0x20ec421849b1246 0x5240bdc2fd05f2 0x1ab434c403f807e))) (q (q (w 0x65e43182f90293 0x18c420b89a50c15 0x14bc2f885b70b16 0x90e0e287588393) (w 0x9ee01f86910391 0x26e451e807703fd 0x22432587b315fa 0x217c01f852f011a)) (q (w 0x2a64421407784f6 0x1dc17982f9108e 0x193c43140778a5e 0x2eea03bc03f00ee) (w 0x1d6213dc64b131a 0x2240fd431b807e 0xf2a23cc1b1011a 0x24e42c689710262)))) (q (q (q (w 0x1be4006884b063a 0x14bc18d81c508f2 0x17c4421807710ce 0xc37c431b807e) (w 0x7144ff84791096 0x2d643ac89390736 0xf2e01f807710ce 0x3442583371285)) (q (w 0x90c23c447f8df2 0x14bc1e5831b08fe 0x210c03b8867007e 0x289442542438be2) (w 0x71423c86f9001a 0x1dc433803f0eb2 0x1d642aa819b03d2 0x210c01f852f03de))) (q (q (w 0x2c3c530400d8486 0x7ec17581c5108e 0x2243cd86fb0d32 0x6c401f852f011a) (w 0x217c2d386251086 0x219c046808f001a 0x248c41d400d80ee 0x1de24d849f109e)) (q (w 0xfc006865310c6 0x23c2cb8620801b 0x18dc30d875d011a 0x134034804900ce) (w 0x218a01fc04b00d6 0x90e03b81fb8f3e 0x188418dca7b0f35 0x234047885f0eba))))))) (q (q (q (q (q (q (w 0x1a402480670c6e 0x34025806b009a 0x19c31b859d0b12 0x1ac02680690092) (w 0x3412188430096 0x18dc18d803e8797 0x134034804900ce 0x90c421804b00d6)) (q (w 0x219c346885f001a 0x90c42181970796 0xfe0c9883c801b 0x169c3128a9b0f31) (w 0x19b42cd808d011e 0x2914326885d10be 0x1ac024804d001a 0x217c03380690096))) (q (q (w 0x2dec3cb419790ba 0x1a3442f85d7147a 0x34522819710ce 0x12c0358049009a) (w 0x21aa0cbc06700d2 0x65e0cb82438c32 0x5260cb814910c5 0x2eea18dc2a70675)) (q (w 0x73c42382a71936 0x2914046808903fe 0x1ac024804d001a 0xd2403380690096) (w 0x218c35681491086 0x265451e4149832e 0x212a1e5c5d70677 0x20f41aa8843080a)))) (q (q (q (w 0x7fc0e78847038a 0x219c32587b31372 0x2240cb88630292 0x1340068a45011a) (w 0x1a4025806b0092 0x2e4168447980ce 0xa9c17480e50212 0xd5442584051086)) (q (w 0x1b6c13d81a50116 0x73c42381c50f6a 0x192c3d989b903fe 0x65c431814910ce) (w 0x34522808d0112 0x12c0358049009a 0x11e441d806700d2 0x22603b8842801b))) (q (q (w 0x65c431817b0019 0x1141dd84b6801b 0x213c07a82b11222 0xbbc41d88470936) (w 0x20fc03b884305f6 0x113c5304077801a 0x22e07a8495173e 0x1dc32541099c12)) (q (w 0x5ee03b83ca8293 0xa3c24f8ba51075 0xe0a0cbc00d107e 0x217c147869112da) (w 0x1dc006883f13b6 0xa3c51a836483ff 0x217a13dc6850ada 0x1ecc57e827b0c4a))))) (q (q (q (q (w 0x1a1433285950292 0x23404781ff10d6 0x216a0ffc00d107e 0x16542e785d10136) (w 0x1bbc57e8625147a 0x23c32587ad0f66 0x211c14e8077011a 0x27dc0d6409b8212)) (q (w 0x26c42f856d051e 0x26e006883f12b6 0x1a1442f817b10d5 0xd3404d417b8d22) (w 0x5ec0ff831f134a 0x1eb400180888137 0x22604d88670292 0x21aa04dc28f1749))) (q (q (w 0x188c2eb814986b6 0x217c32587b315fa 0x23c044884b032e 0x19aa044c077011a) (w 0x5ee1128c7f14ae 0x25ea0cbc0770675 0x65c42f85fb196e 0x315c29985310b9e)) (q (w 0x20fc04488571306 0x14dc0684089801a 0x4242a387150b1a 0x6b60cb85cf0112) (w 0x173c297817b0b19 0x7145a3884b0672 0x1dc08488470112 0x216c43381ad10ae)))) (q (q (q (w 0x18942ca85970b4e 0x2bf4046808f032e 0x192c3d5892b0f66 0xd64686408d80ee) (w 0x2d6404481dd03c2 0x23e006883f0ac2 0x23c0bdcb471095 0x714084884700ee)) (q (w 0x192c3d5892b0112 0x23e046885f00ee 0x210c401814f1525 0xb645328295066e) (w 0x211c006883f01a2 0x217c32587ab1256 0x173c0848715011a 0x7140478a45132e))) (q (q (w 0x1ac02480770112 0x12c026806700d2 0x714084884702f6 0x192c3d5892b0112) (w 0x1dc0bd408d80ee 0x2240e28109108e 0x1eac4958149011f 0x12620a4c0770c96)) (q (w 0x19cc07284f10c2a 0x2664084884705be 0x7843d5892b011e 0x18dc0a48a3310ae) (w 0x192c3d98953011a 0x19c034806b0092 0x71403b804b009a 0x1de044800d107e)))))) (q (q (q (q (q (w 0x2684431408983f6 0x1ad4522408d80ee 0x1ac024804d0112 0x12603380690096) (w 0x218c0248cc910bd 0x219c006883f00ee 0x1dc4318243011a 0x239434688e6801b)) (q (w 0x23e42af81c88093 0x1a3428f852111e2 0x15b4635404b8d22 0x2e41bf8ac0809b) (w 0x16dc4d982c91102 0xc7c34884e911b6 0x1a3419c88cd052e 0xb0c4b489a508c6))) (q (q (w 0xa5c18f87a10e22 0x1242338339119a 0x13a446d861b12be 0x6c4025868d0d22) (w 0x225c2b68c4e8093 0x16dc34684630092 0x25f44558665134a 0x1262db868d0d22)) (q (w 0x33945db89eb059d 0x1aca025c2a703c6 0xcc40a4067853e 0x20ac0158cf48067) (w 0x1a0434388211066 0xae01a80370026 0x20dc35a868f1065 0x1a4c415402b8056)))) (q (q (q (w 0xdc4e5402b8056 0xac4178035806a 0x20340458818806f 0x20bc01b82fb05de) (w 0x248c40640378056 0x20bc24d849f103a 0xae01b88150056 0xde045849f1019)) (q (w 0xbcc40a803b1021 0xdc40c803505de 0x203417a803480d3 0x20bc01b881900d2) (w 0x208a015c02b0ca2 0x3ba01ac02b0f3e 0x20ba01bc5670786 0x1a640e80350936))) (q (q (w 0x1ae1af85fb03cd 0xf440c68a8d1061 0x208a03bc3c30ace 0x20ba044c02b006e) (w 0xca046c0350c96 0x127c40689231766 0x208c04687ab1256 0xd441780690056)) (q (w 0x2245d98b568067 0x208c24f880d1246 0xcc01a882f0056 0x28b42ab402b80d2) (w 0x3062019c5330786 0x41a01ac03b1246 0x99a034cbdd01b6 0x29a044c383049e))))) (q (q (q (q (w 0xbcc60d408d899e 0x306a01ac923006a 0x29e1a4808f97aa 0x29c077c0691835) (w 0xc7c077808e814f 0x29c45f803515aa 0x130c63784b2811f 0x2f52047c0a7011e)) (q (w 0x5040b040a780d2 0xe62077c3090622 0x4263488107868e 0x5261a483470c25) (w 0x41e1a48685020d 0xd241338089069d 0xe5c11785168113 0x14340e289e51bb6))) (q (q (w 0x394079892b05ba 0xeec32584950f56 0xaa41558bdd066a 0x58632486450526) (w 0x6fc2b881990ab5 0xf5c0868a2908a6 0x2141df871307aa 0x156c2c88cda82f7)) (q (w 0x16f41e18c9700b6 0x15c41ea418d8076 0xed4700882c832f 0x1eac4a98999032e) (w 0x19246e7864b0f66 0x6346e680350076 0x1084212841b02f6 0xb3406b84eb00c6)))) (q (q (q (w 0x192433581611462 0x41c1a4808f006a 0x2a220c6c03b1246 0x156a0cbc1a51236) (w 0x5ec0cb83c319b6 0x373464b84270846 0x28c416682531a4a 0x41c1a480350c92)) (q (w 0x19840a485951246 0x1432044c03b0112 0xeec24a80f31072 0x2241548bdd066a) (w 0x63401d8923020e 0x248c1be83988113 0x424044834902fe 0x2261a489230076))) (q (q (w 0x249c1ab84b11689 0x195c0978ce70292 0x2cac681410792be 0xcd416689490376) (w 0x94c62541098692 0x42433581490972 0x35c0838335059a 0x257c1a4803b0c92)) (q (w 0x41c27281488213 0x4245188335025e 0x257c32b803b0c92 0xd44e840898112) (w 0x4c044864900ea 0xf0c1e0410789e2 0x124404480131246 0xd5c00a4109820e)))))))) (q (q (q (q (q (q (q (w 0x12420bdc3bf025f 0x5f40bd835719ce 0x125c08582ce831b 0x42c24a4197866a) (w 0xbc55483da835b 0x6ec24a810f194a 0x13bc03281ad05aa 0x7260bf8923068a)) (q (w 0x118c1ee810f0929 0x726081818d0392 0x19542e789e100f5 0x1ee16780130702) (w 0x68c20c84250979 0x1ec2788493021e 0x5fc491803508c6 0x2f743248103031a))) (q (q (w 0xefc00a82870776 0xeec5ee87f702fa 0x1940dd82cc80f7 0x1d5c31a410f868a) (w 0x43c23181a3084e 0x1eac4a98999105a 0x444681864b0f66 0x2f7400a828700f6)) (q (w 0xed41e183bb077e 0x5f408481030392 0x4c01a803b02fe 0x2fd203dc0890c92) (w 0x1cd458283110472 0x1cc05280a30e0e 0x3c0b2843f0db2 0xa74338867314fa)))) (q (q (q (w 0x28e006802b0dde 0x42646387671115 0x59421f80070db1 0xa7433886730146) (w 0x2664495882d0212 0x1eb43d987ab12a6 0x426006802b0c96 0xed41ee810d0929)) (q (w 0x40c00980ff0212 0x12fa087c4630c92 0x1846528419084a 0x6361da81088223) (w 0x43c08a811107aa 0x23c01a803b01fe 0x118c32481030026 0x1254299802e821f))) (q (q (w 0x4462e383c30ed2 0xec3248103021e 0xf542128ddc821f 0xd641ab817b19ce) (w 0x19240818463021e 0xbc08a410f80c6 0xf0c08441a39a06 0x99c1998491076a)) (q (w 0x18c0878695020e 0x23c01a803b01fe 0x1ec04486490026 0x4241ac817a821f) (w 0xec07f83b50786 0x5ee009808f006a 0x339c00a846118bd 0x36020e4c35906ae))))) (q (q (q (q (w 0x1eb44d78c650146 0x24ac4cc87b312a6 0xe0a0f3c64b0f56 0x5411382870c5e) (w 0x111c3d441fb812e 0x3cc4d441ff88c2 0x14dc0ff81fa844f 0xecc1ea81c903ce)) (q (w 0x740c182ab0066 0x23c01a803b01fe 0xd140bd82271246 0x224009807b021e) (w 0x26643398d808067 0x192c3d687ab135e 0x1920c1c013056e 0x13c413981831a02))) (q (q (w 0x248c01a803b0922 0xcc0d18963002a 0xd14044817b044e 0x1242019c07b021e) (w 0x5ec0198103020e 0x24946be40338c92 0x1eac4cc849109e2 0x1ee49180350c96)) (q (w 0xdb41b1862b0d29 0x19414081bb0706 0x46c07980d7002a 0xefc1e781a30232) (w 0x224324807b0776 0x35e0d682d480f7 0x65c06b82530441 0xd5c0c640d7877e)))) (q (q (q (w 0x35c2868015032e 0x3fc2af828d06fa 0xcc04780350076 0x2b3c0cb40d782fa) (w 0x40c27886728207 0x1eac4cc80d700ea 0xd401d86490c96 0xefc3d840d78112)) (q (w 0x35c49284910207 0x1ec0bf817d00ca 0x12445fd810280f7 0x40e56581be81af) (w 0x143206bc92501ad 0x3cc097410782ea 0x41c07f81090926 0xec1da83c3077e))) (q (q (w 0xcc06b808f006a 0x20e2087c4910213 0x2c431a8161063a 0x17c1268cdd0492) (w 0x248c04780350076 0xb5408182d50066 0x1114229810d07aa 0xec079850d1672)) (q (w 0xcc03d80d71246 0x42424a810f0212 0x1a2c28487b080f7 0xec40781be811f) (w 0xb32058c07b00c6 0xeac1eb841702e2 0x4265ee82cc8207 0x1ec24a810d0206)))))) (q (q (q (q (q (w 0x42203dc0b105aa 0x1ee058807b0776 0xc7c13a8ad51b15 0xd4044803300f6) (w 0x14cc65b40339246 0x740f440358a62 0x112c28687dd0102 0x3794116401d8b26)) (q (w 0x175c6a9401d803a 0x23c444b8907117a 0x335c45e407b91fe 0x22648388cd11e2) (w 0x23d2058c56d07a9 0x36b446641038ce6 0x4362df86108213 0x43e015800d1499))) (q (q (w 0x466006802b0b45 0x24fa097c00d0d71 0x3435e4161801a 0x15e006805682e3) (w 0x1a920bdc00d0d81 0x340394183801a 0x3435f40738056 0x34353418d8056)) (q (w 0xac36241978056 0x3436441a3801a 0x3448c41ad8056 0xac34b41c98056) (w 0x7ee015869e83cf 0x2a0ffc02b0d35 0xac351400b8056 0xac00686d88443)))) (q (q (q (w 0x8be0158276844f 0x2eb211cc02b0d39 0xac5f442438056 0xac0068a5e849f) (w 0x9d601587ee84cf 0x9de015800d16ed 0x33b213dc00d123d 0xac11b4281801a)) (q (w 0xac2684237801a 0xac5fc4287801a 0xac0068b808557 0x340158a4e8563) (w 0xb260068914856f 0x552168c00d065d 0xc20aac00d0056 0x3442a4031801a))) (q (q (w 0xc46006893c85bf 0x912197c00d1a1d 0x345f04245801a 0x343e243378056) (w 0x34368433b8056 0xd7e00683fe869f 0x7ca173c00d05cd 0x27d20f9c02b001a)) (q (w 0x7e21b6c00d0056 0xac1d141f98056 0xac487437f801a 0x3439f4383801a) (w 0x3409443978056 0xae0158066801b 0x4ba033c1a3025d 0x1f34339412983ce))))) (q (q (q (q (w 0x225c60988bc8733 0x132c0b843a396ae 0xf0625784ab04ea 0xdbe304860706dd) (w 0xba617481c50ce9 0x23d21e5c41f11f1 0x19621e7c907132e 0xbbc45c43db86ee)) (q (w 0x29021eec8f9114e 0x7a1ffc645077a 0x6e4367401f99ce 0xf2e3ae83ca880b) (w 0x16942a484371439 0x19bc3e687cb1556 0x105e29385d70866 0x37a20fc5370b21))) (q (q (w 0x139c4d240df82e6 0x602211c9890cca 0x27dc3348a57051a 0xa362988a0a8303) (w 0x10ce3308c25124d 0x10fe29786030b25 0x124a223c2a717a9 0x1d140d64285850a)) (q (w 0x85c10a83828897 0x157c2fc85e2842f 0xe0e5f5892112f6 0x253223cc9a51a91) (w 0x1bdc0ea447f85e2 0xd4416744a5835a 0x201c248435182b2 0x373a257c36319be)))) (q (q (q (w 0x19c21cdc39b078a 0x11ec0fc44b199a2 0x12f62ee81c88967 0x23a435a879f11c1) (w 0x2392268c1771342 0x7e2268c4d110ba 0xb0c40589e30b66 0x134e0d8829505d6)) (q (w 0xf7a268c61909a1 0x83a1efc3b108be 0x12da106c20d049a 0xeb410681db01da) (w 0x1141ef80650886 0x3c60788b3c83b7 0x76c00a81df06f5 0xe5c11d41df808a))) (q (q (w 0x287453a8add0c3e 0x112c1dc420d8ba2 0x9360d889a2841f 0x7b438a85f70b19) (w 0x93617c824c83db 0x295c26f822307f9 0x255c481422389ce 0x1414358437b91fa)) (q (w 0x26921efc9210786 0x316458b861307e6 0x36422043fd89be 0x112e6ad80b28883) (w 0x117e06783bb15a1 0x122408b83ad005d 0x139c111845708be 0x184c4ea89a488bf))))))) (q (q (q (q (q (q (w 0x33c0178116896f 0x88c22f8535022f 0x1142208927096e 0x112e18183fd0896) (w 0x2c9a22fc9111aa9 0x2c4c44543c5878a 0x231c2eb89e105f2 0x121c111802f12f6)) (q (w 0x33dc46684e90866 0x23441fe88c509ea 0x88c25b43fd9ab6 0x10cc1fe80d9019e) (w 0xeec22f43fd89d2 0x112c44f88cb07fa 0x41c0fb83d687fb 0x14d41e2848908ae))) (q (q (w 0x4520fbc3ad0776 0x7dc067802f06fa 0x351427384df0446 0x13a42198d5b07fa) (w 0x2f140368950822b 0x1b626f86130262 0x7de1548b2d124d 0x89421c867f1461)) (q (w 0x1b40fb8d4514ae 0xf6a036c3490552 0x31409441f78986 0x64c0f540bf817e) (w 0x88e134822c83d7 0x10c4116c1ff0e09 0x1df43cc89f11542 0x143c4cd88ac84d3)))) (q (q (q (w 0x1df44a987cf0892 0x1944349890113da 0x22fc3cf88f3039e 0xdf644c86191212) (w 0x36c27f803f04a1 0x22c1be403f854e 0xd7400f437d938a 0x1c640af8355194a)) (q (w 0x209c2788c36803f 0x23cc1be88fb003e 0x7e30c89091202 0xaa440f80d504a1) (w 0x1e0c5778b47119e 0x22fc17881cf1566 0x220c00f8c291052 0x23cc28f8aad06fa))) (q (q (w 0x2aca00fc8990c32 0x22fa0afc51f15be 0x35c40af825186aa 0x2ab444c801f115a) (w 0x7e4e2861911e6 0x29dc1e2cd7501c5 0x11141bc88171036 0xd5407d8d790a1a)) (q (w 0x22fc24a84910ca2 0x2aac4f88ab3076a 0x147c55684490f9a 0x10c44c801f11e6) (w 0x7e30c837d138a 0x19ea1fec3a90a81 0x7c59a801f06fa 0x10d40d18752803f))))) (q (q (q (q (w 0x7e42e801e86fb 0x72e2ef81cb14cd 0x27a219cc611505 0x7c30c809f938a) (w 0x19cc0bb401f90ba 0x101e32b84068873 0x13d4203808d0695 0x5dc239805d09a2)) (q (w 0xf6a02ec79f10ba 0x172046c75d15b2 0xfac3db405d8c32 0x1d440e485d109ee) (w 0x2c0ff843104d2 0x1c3415083a5074e 0x31ec0c48aab15fa 0x1f043e189af17be))) (q (q (w 0x135467a85a7055a 0xba005c51f08ce 0x340c0a841898036 0x1d32150c5330a62) (w 0x1a444be434b83f6 0xf8c26684a6880f 0x76c06380148893 0x840128200818f)) (q (w 0x16ec1f3820c8043 0x268403e41db943a 0x1e7c32886930c32 0x112e4c086468403) (w 0x147c4f782650949 0x21e5ee808684cb 0x17ea22bc9af07b5 0x59e4d38c6b02ce)))) (q (q (q (w 0x142c15983ff0131 0x19222fc28f0be2 0x120c24383b101a6 0x12962688c0081a7) (w 0xdc4341895906e5 0x187c0d3831086e3 0x192c16487ac834f 0x239c28f832b0582)) (q (w 0xd5445a42c189a2 0x23141608a8905de 0x147c26888e7064a 0x234c05388788583) (w 0x1344473849b093e 0xb0618f82c11146 0xa7e0c2829f05b1 0x234a188cc0f0359))) (q (q (w 0x5f40784373894a 0x31e2b680c681e3 0x5f622080f103bd 0x1ad4475835d0d11) (w 0x23940be856711c2 0x22d422080f1018e 0xbec447887906e6 0x239c45182f905de)) (q (w 0x28041b640c789a2 0xec05040f18a3e 0x5f606384d111ce 0x22d45df803f10f1) (w 0x5f444782fd05e6 0xfe06384d111ce 0x239a063c9b50139 0x239a0bec4d1093e)))))) (q (q (q (q (q (w 0x5820efc4d10c96 0xd5c2e642f38b62 0x77e01f81de894b 0x5225bc295001d) (w 0x5d6139817508a6 0x10c4386876f1375 0x165c4ab85790c3e 0x254c57e85a514e2)) (q (w 0x1eb44ef8cb50f66 0x274447344cd8c96 0x2aec04e44e989a2 0x34e55d80d2813b) (w 0x169c64382c10cb5 0x13be04588788583 0x21e2284c3490c15 0x142e45a817d1222))) (q (q (w 0x21e45cf844f1a2d 0x5f645a850b02fa 0x134447380330141 0x23a050c17d05ae) (w 0xb3a047c925128a 0xb020bec3330552 0x192c3d689af13be 0xb0626888e7007e)) (q (w 0xb06160808f11c9 0xdb2285cb2b005d 0x2d8c1a9892f16b6 0x1eb43d589af1332) (w 0x1fb416088eb03be 0x22d20efc0a11146 0xb0617782fb09de 0x28445184d111ce)))) (q (q (q (w 0x147c2e884cc89df 0x13344d888e4899b 0x239c0ef88e909de 0xdcc05088a309a2) (w 0x239427789da86e7 0x23a46ad89b111d6 0x238c26888e703be 0x1a142a741df86e6)) (q (w 0x239c0ef8bbe86e7 0x103c53041df89a2 0x3ba207c52f03c6 0x15a447044cd926a) (w 0x77c5d344ef83be 0x228c16089e08a1f 0x13bc26888e70142 0xb06287892511d6))) (q (q (w 0x103c45a82ef13a1 0x28445182c10ba6 0x23ac27784d111ce 0x77c470850f124a) (w 0x5cc4bd42c18c36 0x5ce0ef88e10a1e 0x114c6ed85870039 0x14bc0b9850d0792)) (q (w 0x1eb44ef8a7111c6 0x223c22682f90c96 0x239c05088a30582 0x143c49288eb09a2) (w 0x238200ec1df11c2 0x7447281df193e 0xa3c2b086388583 0x29242ca816a889b))))) (q (q (q (q (w 0x14342fd844d111e 0xb04471852102e6 0x228c00e88e50d22 0x249426888e70142) (w 0x760ef88e10a1e 0x74474803f09d1 0x76278892511d6 0x26bc4cc81190cdd)) (q (w 0x19ba01fc7ad0f56 0x722050c4fb0f7a 0x248201fc03f09f2 0x760ef88e1003a) (w 0xfa208cc29b03f5 0x874077416b8696 0x28c003822681df 0x102a051c9c3053a))) (q (q (w 0x5ce0ea818b0012 0x32ea049c5370125 0x58463e418b8bb2 0x77e56e812e83ab) (w 0x1d2410d89bb0af9 0xa2c12b421d8dfe 0x34e52b80d2844f 0x95e24f80371109)) (q (w 0x4a61f383e30251 0x2332145c177120d 0x6140ed429b93fa 0x160c07c831c830b) (w 0x2d9c03242c18a6a 0x132427a808c87c7 0x21443e5408d82ee 0xc743228abc889b)))) (q (q (q (w 0x1304678822502ea 0x2b8c1fc84dd19c6 0x286c16744d1894a 0x13a6154881f0666) (w 0x2b4249844f19a9 0x5fc3fd87f2889f 0xbb457a44ef8ca6 0x21042d582b9052a)) (q (w 0x17f403284ef10ba 0x89422780b701ca 0x27fc6a0831d0a5e 0x134467b84a509d2) (w 0xd54100835b02ee 0x173c2ca843a816f 0xfdc18b85930b22 0x134400e881f0a6a))) (q (q (w 0x5dc67b801f094a 0xde432842b986b6 0x120a05bc2b9016e 0xad405b42b98832) (w 0x121c2fe84ec816f 0xabc07c80af19ee 0x2dc18c82b5103e 0x10a420d858e815f)) (q (w 0x3e632282c0816f 0x164a123c453048d 0x249c07c83f7062e 0xb064ff82b5128e) (w 0x362418bc50d0921 0xeec0578d1d0582 0x2482160c35b13fe 0x2bc68e8617020e))))))))) (q (q (q (q (q (q (q (q (w 0xb04139836f048e 0x249c07c86470d1a 0x3e623282b5128e 0x53c09d816d1a05) (w 0x16c401835901c2 0xaa419986cf059e 0x17405781131a3a 0x17fa070c0f9003e)) (q (w 0xf1c18b8491010a 0x34741aa862d1a82 0x7c02e80af0226 0x10ea083c52f01f2) (w 0x4ee2e785f1164a 0x18b40bb8d411a46 0x7c02e8d1d003a 0x7a429780af01f2))) (q (q (w 0xd5408981070102 0x3e400f805d11aa 0x16542264081815e 0x4ec04080930ce6) (w 0xd6c0bb874f003a 0x3e400f805d11aa 0x30e2040c0af1a3a 0x14a44c78b8d00ae)) (q (w 0xcac0fc89df135e 0xd6c0bb84d3065a 0x378c14a82eb15c2 0x223404080e11142) (w 0x7c02e87e90226 0x741aa820101f2 0x7a040c0af1a3a 0x76a046c081011a)))) (q (q (q (w 0x130c50a40939542 0x1d74046801d15ca 0x2046c785c5003e 0xe2040c61902ee) (w 0x7c02e808106b6 0x275c02ec9a10f3e 0x4da02ec05d0d26 0x17451f4081832a)) (q (w 0x2be32282a0811b 0x3862bd82170af1 0x124406fc0df0929 0xf0426384aa81f3) (w 0x4de165825e820f 0x2f7419a83bb01bd 0x4e009801c81bf 0xf1c06482e50929))) (q (q (w 0x326297894b1b82 0x23209dc4f90675 0x384421c408d938a 0x2abc4a987cd13de) (w 0x22540e7847f0e42 0x268449185ab138a 0xa7442e879f011a 0x53e02e89fd0402)) (q (w 0x175c0e782f114cd 0x7c4e2814f10e2 0x2344d089230b56 0x80414e885d0f3e) (w 0x53e0bb805d13fa 0xbc45e08b4f0eb5 0x53c47788910b4e 0x27f410080df053a))))) (q (q (q (q (w 0x7c4e2817700ba 0x1e7c4d089230b56 0xf1200fc08d10ba 0xb3c24a881b102e) (w 0xde466083bf088a 0x248c021865114c2 0x23400f82a7138a 0x217404f401f8c32)) (q (w 0xdea00fc619003e 0x3641d089550faa 0xa2c24384830172 0xcc402983a880bb) (w 0x9d40f3872f0e6e 0x2e44aa873508de 0xe8454484890356 0x1eb42cb8521173a))) (q (q (w 0x45432588fd06f6 0x137c52b801d0466 0x2014239829500ba 0x186c44289090606) (w 0x375469f88af0516 0x221414583551182 0x1744d8890280bb 0x484094405d9212)) (q (w 0x1ff446688f9024a 0xe84639408d803e 0x3660d08542813f 0x1aea090c523090d) (w 0x10f42f74129803e 0x53e0e88aa11396 0x129c2568163024d 0x58e00f8570824f)))) (q (q (q (w 0x22020b6c01f11e1 0x7c4554177803e 0x7a600f88da832b 0x1a520fcc01f1209) (w 0x7c47f4201803e 0x91e00f88bc842f 0x1ff212fc01f11f1 0x7c44b4273803e)) (q (w 0xad600f86de8543 0x3662160c01f1add 0x7c6d942cb803e 0xbae00f8bd885cb) (w 0x98a18bc01f1a99 0x7c2284263803e 0xcd600f89768633 0x32044c01f0111))) (q (q (w 0x7c084400d803e 0x1d600f80748213 0x12ba03dc01f00f5 0x7c1e7433b803e) (w 0xde600f83a286df 0x30221d1c01f07b9 0xc3e5401f803e 0x381c4b343bb8ce6)) (q (w 0x85c0b6825f0ee6 0x191442443c18626 0xf3e260801c878b 0xf1c69181750931) (w 0x78c67e86450aa2 0x199c150417581ea 0xf7669f828a83c7 0x6521fbce0503d1)))))) (q (q (q (q (q (w 0xf3414d4419978e 0x10e627389d4879b 0x34ea21ecd8503f1 0x1a144db444d8a5e) (w 0x11462988d22889f 0xc52229cd8b03f1 0x94197431580c6 0x9e0138336865f)) (q (w 0x5b2102c5670409 0x15b422a4337867a 0x8e01180be867b 0x112205fc06308f1) (w 0x355c0fc444988ce 0x11963d1819488ab 0x442035c55f00d5 0x198412a4111806e))) (q (q (w 0xf7e1ef8b9884ab 0x37a22fc56d08bd 0x15141bf406980d2 0xdfe29a839a81bf) (w 0xd3a1cdc2ef096d 0x2404a40018002 0x8601080308013 0xe5a018c04f05cd)) (q (w 0xfcc00e404f846a 0xb9e1fd801c812b 0x721a7c5010039 0x141400e439787f2) (w 0xfe6271801c87e7 0x721f7c3ef0039 0x4d400e43fb89be 0x4c6098801c826b)))) (q (q (q (w 0x7223cc4e50039 0x137400e449989c2 0xabe157801c895b 0x72257c4bb0039) (w 0x12fc00e44b78972 0x662518018803b 0x143225cc4a309d5 0x128c27644bb8946)) (q (w 0x108e34284228947 0x4420a8c64502a1 0xf1c1bf41119766 0x59e2b0816686ff) (w 0x2093c641024d 0x14401840018532 0x14605a827e8063 0x20f2027c25b009d))) (q (q (w 0x7842ac40b584de 0x4462af811083c3 0xbec1e680031105 0xfd423b426f8576) (w 0x8ec0c3804e84ff 0x16ec56e861f07ce 0x1e6c29f857912ce 0x2aac4ef87290b4a)) (q (w 0x11de56687c70efa 0x289a118c26d0461 0x39407982dd1a0a 0x97c2cc821684db) (w 0x3b467e80ae897f 0x2be2998531054e 0x3b612f8597042d 0x6e40de8a570865))))) (q (q (q (q (w 0x19ac53c82cf06a2 0x265c47741bd854e 0x2ac415182b08867 0x129a151c7290e6a) (w 0xa8e39482a307ce 0x7a2260c08f01d9 0xfec24344c79362 0x1dec6e484ae89a3)) (q (w 0x5bc00e44d3979a 0x134c241416f896e 0xfec0b7c4d102de 0x1376084898489a7) (w 0x131e07684c714a5 0x191a26fc4730251 0x42414984df015e 0x138614b81950606))) (q (q (w 0xba614580f505d1 0x11cc00f816d0252 0x2e7c26f44e38516 0x42414984e309e2) (w 0x5da26fc4e10606 0xa9c17484e1893a 0xc2418f866485d3 0x1a4433b87cb0dde)) (q (w 0x11d44c743098432 0x6c40c787170eee 0x267424e82fe831f 0x63c33b87cd0d8e) (w 0x93c1218725025e 0x16842cf85950612 0x5da0c7c2d704e6 0x63c4c2424f85ee)))) (q (q (q (w 0x7c0b682e9032a 0xa2c26380ed09be 0x294c12f85210982 0x6ac0e886ca831f) (w 0x26a174c5210432 0x30c0bb8675038a 0xba4121812f0646 0x9cc0ca88450542)) (q (w 0x26143e985a10b3e 0x14843b987cd0d8e 0x7c0c78407048e 0x131c26f828b02da) (w 0x97c52980ed0982 0x44409440c38b2a 0x26920c7c4730223 0xba6332866307f2))) (q (q (w 0x2ecc27042ff8d22 0xfcc1a780148613 0x131c0c780c287e7 0x13d417f40c381da) (w 0x3b452985950186 0x2e2a061c4c10516 0x2d0a17fc4f508ce 0x3b42ca829b0d22)) (q (w 0x202061ca530186 0x192040c80304d6 0x640dd80ed87f2 0x1bac337401982a6) (w 0x12da260c64109ea 0x142c24944c787c2 0x3b623c80ec8927 0x5da26fc4f1095d))))))) (q (q (q (q (q (q (w 0x47418e42ed85da 0x1ca41518ab10536 0x78a08ec46704e6 0x25a151c2bb05f2) (w 0x10c1eb8421088a 0x120c48583c31242 0x1086098801c85f3 0x91c271c49b07ed)) (q (w 0x91c06b802889cb 0x8b611689ee81af 0x214230890d0199 0x45a274c56d051e) (w 0x91c24d88b308fa 0x17e41024117808a 0x15b41478271019a 0x64c08b42718136))) (q (q (w 0x26c022828f0422 0xde412380290ada 0x1dd462283d6822f 0x13ae08d879d003a) (w 0xde4276c44109c5 0xde2277c2470052 0x14061238029006e 0xec41d58ca1005d)) (q (w 0x6e00d83b28757 0xe8c63a83b70e75 0xeac00d81150902 0x22dc277819d07ba) (w 0x45c06b850100fa 0xde4022811b167a 0x61200dc2470052 0x1ca42d28afd0e1a)))) (q (q (q (w 0x1f2c3e78a6f0342 0x2f0c27a86750f9a 0x120c1d18c7507f6 0xa43f18473022a) (w 0x67406b83dd0bae 0x6221d5c247022e 0x8cc1d541899942 0x6c0c4848314ae)) (q (w 0xde40228b3d0236 0x22dc27782470052 0x45c06b850100fa 0x298c2898b908037) (w 0x4541d18c751b4a 0x1f41d0811b89ca 0x67445b83dd0bae 0x91c0148379006e))) (q (q (w 0x138a0c4c11701ae 0x111424b810b0912 0x1141df818907ae 0x91c01483790036) (w 0x175c08d807c8037 0xdc0ce88b707ba 0x35c123802906f2 0x2a5c23b410b822e)) (q (w 0xe8c63a83fb012e 0x11cc08a84830872 0x147c03e80450fc6 0x67406b83dd0bae) (w 0xde401b88b7022e 0xe8400d82470052 0x6e12384e30216 0x162a04ac095096d))))) (q (q (q (q (w 0xd3439e4097872e 0x32c173801c81af 0x76098822b02ba 0x32e1bc84ed124d) (w 0x25ac11d8219009d 0x126c1c889670c3e 0x1ca42d28afd14c6 0x116422d81a10c86)) (q (w 0x33643e687cb0f9e 0x24dc44f8bc30b96 0x13c10e410b8fbe 0x96c0c384590e6e) (w 0x2b741c3823d0476 0x4e44b3861f0c3a 0x2bf4531853f0936 0x1f3c0d087290b4a))) (q (q (w 0x2f0c027c7cd0f96 0x1f7c2ca810b0606 0x6c177827f115e 0x32c1d18bed17e2) (w 0x6c177827f033a 0x45e01b88408197 0xde4177827f0196 0xdc16540cb8036)) (q (w 0x32c424784ae8237 0x11400e8b3d09d6 0x5b200ec44102fe 0x119c27a8b0b006e) (w 0x11e400e415d852a 0x16422083f702ba 0x46c10b8195124e 0xde400d80cb07ba)))) (q (q (q (w 0x1660d581f2803b 0x57614a87351965 0x4e40d5834b1375 0x277c2d28c870a7e) (w 0xdc0b6841704d2 0x626139846b08d2 0x7144ba89ed02d9 0x84410487710ace)) (q (w 0xe841448253106a 0xfec4ea848300ca 0x1142ca818903d2 0x1c3411a809283e7) (w 0x2aac39485a515fa 0x1f2c3e7816d0782 0x2a444de80370f9a 0x7cc23384f514de))) (q (q (w 0xf2c576833502ba 0xde408d801d0746 0x65413985950036 0x761ee80cb042e) (w 0x128423781e70ebd 0x2c5ef81ab0712 0x5b428f82ad190e 0x68413980ff006e)) (q (w 0x4c2648cf50f82 0x16540ca829503f2 0xde400e801b042e 0x24e00e83730196) (w 0x74049833b0b89 0xbb40ca401d8196 0x842049c01b0052 0x1142b68c9104a6)))))) (q (q (q (q (q (w 0x27dc34880d68197 0xa3c06540d7851e 0xde4049801d0197 0x42c181804e803b) (w 0x28e46b283fb0f02 0x10e459b88a50746 0x1f7c00e8037022a 0xbbc13f88af033a)) (q (w 0x13e04983790036 0x13a026c2710099 0x33c589404f9362 0x11f45d58193005e) (w 0xa3c049856d0136 0x45c271802f86f2 0xbbc13f8093009e 0x13e27183790036))) (q (q (w 0x24a067c3fb0cd5 0x2fba085c379006e 0x138c027810b005e 0x6c177827f115e) (w 0x81404184e8805f 0x14bc3018096809f 0x2d6c25e866e8107 0x177c25e40978d42)) (q (w 0x64e1cb84a4822f 0x198a0cec52f0b16 0xc8c0a641f3803a 0x8c27b80e10a2a) (w 0x86410a810f011a 0x15ec23382730536 0xf72011c3e70186 0x28740118ceb05fe)))) (q (q (q (w 0x190c3d087650f12 0xe8c06185d10a4e 0x6c0ca8295003a 0xfe423384c30806) (w 0xbc0b684e707ee 0xf7427a8b0a8047 0x6c0ca829519d6 0x236017801d042e)) (q (w 0xbc1ee84f50111 0x5b4011808d06e6 0xfe4233802f042e 0xdc0f984e707ee) (w 0x5b2011c3790126 0x119c27a810b1616 0xa5427383f907ee 0xbc10b801b032a))) (q (q (w 0x236011868507ba 0x42e0228c671679 0x19aa016c7150059 0x18421c810b0702) (w 0x8c0498379003a 0x2dc45484023811a 0x65414a83a3066a 0x1e1a030c01b005e)) (q (w 0x23625c817f02b2 0x191429a82af0639 0x42c3f084a48217 0x42c3f08014829b) (w 0xbc030808906ae 0x2fc0db866d134a 0xde423c8065003a 0x1f340d08cbe80c3))))) (q (q (q (q (w 0x175c55a80610cde 0xbc0b6851f042e 0xdc01680bf034a 0x7404980450512) (w 0xde4011847900ca 0x184278849280c3 0xdc01680bf036e 0x23423c80650512)) (q (w 0xde4049801d008a 0x4a030c3f70046 0x1841ee408d811a 0x8c1bc8093011a) (w 0x30c19a853e80c3 0x19cc3e681150342 0x2fc0d283fb09ea 0x108c1ee8a57005e))) (q (q (w 0xde4049801d00c2 0xb42b38baa811b 0x295c144808d0492 0x24c1bc804500c2) (w 0x7401189a50cd6 0xb62338b0a8047 0x19b4049811b06f1 0x8b2030c02f0046)) (q (w 0xe24104846f038a 0x10c40d281ab17be 0xa0c156851f190e 0x2bf401b868902da) (w 0x1f043e181a11556 0xa5413985a719ea 0x11410b801b032a 0x7e4264809306f2)))) (q (q (q (w 0x18414580130046 0xc659401b805e 0x3340ec80d08047 0x13c2b6802f8136) (w 0x6c147801d0126 0x14cc581401b86f2 0x17ac0e984b0803b 0xb9c29a858a80c3)) (q (w 0x23453282ae811b 0x133c37e40938262 0x14dc29a8ac88137 0x262c06a40cd8c8a) (w 0x15b410540d197ba 0x9841c6820e8237 0x28042bc8a7509f6 0x1dcc2938d67138e))) (q (q (w 0x97c145816d003e 0x176c24841598186 0x6de1cb84b682ff 0x12bc08689211c01) (w 0x26ac27883fb0cd6 0x7661d6828c821b 0x12da086c10d0ce5 0x269433984f10572)) (q (w 0x4364d583fb021a 0x192c0f9c08b0035 0xd2408687cd13a6 0x121c0ab866a840b) (w 0x5a105c06514ae 0x5e4908af90c1a 0x30c0b685d108ed 0x83e48d827304be)))))))) (q (q (q (q (q (q (w 0x21f2105c5c90415 0x72210ac87f14c6 0x13d44f0421d89ee 0x8d61f780d4845b) (w 0x92640f8a1b05a5 0xbe44c0856702fd 0x26041c1417f8786 0x5fc0b1839284c3)) (q (w 0x9c6528843e82ff 0x184c115805f01a5 0xd043dc80d28457 0x55e60f822b02ae) (w 0x27fc105824b0cd5 0xec40ab8c1f0686 0x20920abc483075a 0xb0a049c093026a))) (q (q (w 0xb9c0ec420b828e 0x38c0218c7883b3 0x3ec5478a5b0976 0x24841e18bb31a42) (w 0x8ae2e780e392f6 0x5c2125c1ab03b5 0xa5c13a82b10386 0x1bc2ea80e08387)) (q (w 0x38614c811880df 0x129a08cc3c3187d 0xada141c4fd086e 0xcfc332428d801e) (w 0xabe42688a68533 0x2f3a158c0370251 0x315423c83f91792 0x170469980ec8573)))) (q (q (q (w 0x16840d7853e8587 0x178411641af8a42 0xb4e494845c845b 0x27dc0ad81530101) (w 0x170419f82a90532 0x2b418a80468103 0x13cc10e404790c2 0xf0c1368494815b)) (q (w 0x87c36641538a5e 0x7144c9415b83a2 0x1b5c075857e843b 0x27ac24340eb83fe) (w 0x4e427884c6843f 0x2f0c46b426d9522 0x22840898d3c8533 0xa545b542ed91ae))) (q (q (w 0xbbe45d88a911de 0x78a14cc9cd0531 0x55c24342ff8b0a 0x159c29783de82af) (w 0x10e403482b2862b 0x19cc60f84de867f 0x26644d583fb090e 0xcfc00d864b0f56)) (q (w 0xfec0ab816e8683 0x5be1e380f882af 0xd0e2978a2f0c8e 0xce430981930841) (w 0xa24186814c8327 0xfe44938065044a 0x5360c9833908f2 0xc36173837f073d))))) (q (q (q (q (w 0x6dc25781350029 0x4d614c88d8802b 0x2d1c53e829d0999 0xd0409441b78dd2) (w 0xd0631987aa8533 0x200a1a5c3fb0325 0xfe403282250522 0xce4154819308f2)) (q (w 0x1eac4cc810c8523 0x4427a896a869b 0x224c548813912ae 0x1eac4cc87ad0b4a) (w 0xd3432541398c96 0x2f7214cc299163a 0x5be297864702de 0x5214cc2990251))) (q (q (w 0x1b408a401587e6 0xd3614c849b0226 0x821abc0330035 0x1cb4198823f00aa) (w 0x9340d18aa3028e 0x195c14a8a230362 0x1a8449587b31372 0x8632587ab1332)) (q (w 0x45402ac88d1142 0xc0c07f8a850936 0x249c04184a4847f 0x4424d80548107) (w 0xd2c32587ab1332 0xd3418180ff047e 0x42c3f040558532 0x200c25280191356)))) (q (q (q (w 0x1b3c493805b06b2 0x6619c83470292 0x6402a81151835 0xa6432587ab1332) (w 0x6614c8357069a 0x1eac4cc810d1bbd 0xa64019801b0c96 0x29c401088b880ab)) (q (w 0x8fe00d82af150a 0x22e445380110041 0x4e411f83fb04da 0x26642d2830308e6) (w 0x2d943d689df0f56 0x126c17640218036 0x2d943d689df0042 0xa6407f80550066))) (q (q (w 0x4540fa40198032 0xcc00c80218532 0x6ac56340558532 0x24ac2378b5b01d6) (w 0x1eac5ce87351332 0x1fe407f864b0f5a 0x120a075c2950a42 0xc4c219423f87f6)) (q (w 0x8441048567038a 0x17241448253008a 0xfec335823f084e 0x33a022c8f701d6) (w 0x11418b80eb0b2a 0x7d4022c8a911ee 0x22ec19c82990036 0xa64019801900aa)))))) (q (q (q (q (q (w 0x15608a82988033 0x1b7437b81b71185 0x1a840b281c9035a 0x24ac4cc86ef0022) (w 0x7bc32587ad0f56 0x192c49b80550682 0x230a067c0190036 0x15400c80cf0166)) (q (w 0x4d202ac0551836 0x19cc27a84d30936 0x192c3d5899900aa 0xa6401980190036) (w 0x112010c0210033 0x6c45d8299040a 0x640fa80190042 0xd5400cc2990066))) (q (q (w 0x17c28182e28043 0x30f453080d3077e 0x6202ac019008b 0x9740c2405f80ee) (w 0x24ec65a8597137a 0x127c19b887d042a 0x169457e8a090832 0xfcc0d08aab0e52)) (q (w 0x1f343e587cf09e2 0x29841ae810d1982 0x17c02a84730032 0x2cc6bd89f880bf) (w 0x15402f82ff1b6e 0xbec45040218042 0x84094405590ee 0x8404580188043)))) (q (q (q (w 0x1f8413887a48043 0x17e530852f00b6 0x369c21c8d75026d 0x3ae09480cf8636) (w 0xd2406e83fb0c25 0x640758020821b 0x2d40f5883c81d7 0x164425c82e6816b)) (q (w 0x340c0df853500c6 0x106c692413580b6 0x16c09a81bb083e 0x111c49386130076) (w 0x369c1538349025a 0x8407580190636 0x12e2b3804a81d7 0x172429c837518c1))) (q (q (w 0xa9c0de864715da 0x6e41a48b311b4e 0x841a4804b0636 0x5fa025c0eb0032) (w 0xf240948cd5075a 0x369c0df806314c2 0x12c02180210636 0x376c490412d8032)) (q (w 0x4b40f2819914c2 0x4b600c80210636 0x6842a083a10885 0x58c5308e010f9a) (w 0x12c021812d1236 0x8418d81a501d6 0x2ecc05a40438032 0x64021831b0076))))) (q (q (q (q (w 0x64045899f0042 0x64c23c80828033 0x10e00c8d6c8043 0x6402181150641) (w 0x1bc0c5820c8097 0xb145ce832311ea 0x2e41fd88d1006e 0x11cc244848300ba)) (q (w 0x278c14a88050cae 0x2a2c29085a50e52 0x6ac538889b0742 0x23f44ef8597150e) (w 0xdec021832101fe 0x1eb43d98afd0096 0x22bc460801b05ca 0x10a025c0191206))) (q (q (w 0x29240b4405d822a 0x17447e85210b2e 0x12c00c8903115e 0x10e00c83210086) (w 0xd2424f80a71109 0x6419080190086 0x641fa83648033 0x1a1449282848033)) (q (w 0x280c22782548087 0x2664374404b92fe 0xe842ca8c870ee2 0x6410b84830cd6) (w 0xa6a02ec439134a 0x2b7405f81c3044a 0x2b1c57e8aa1034a 0x1f3c2368aab0dde)))) (q (w 0x19bc58587cd0f96 0x198452b84f50466 0x175c28f805d07f6 0x91c14a831502da) (w 0x2ebc08a80450036 0xa2c0ca821704e6 0xac4022c5730032 0xdf)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,229256563482677),(2,92367500042293),(4,1612467893906513955),(5,37783101291038615171162116),(6,36270652577777240387076114),(7,115463853326510728799469615),(8,210015244656719),(9,2089050),(10,1058466871261904986),(11,17114652841),(12,16980508793),(13,12215287865),(14,1071984270166532259),(15,1053968765165699183),(16,1139539913844678746),(17,572025879535247413),(19,3136257265096450080786),(20,819754098429468729),(21,1787965339641208836),(22,38387564200847579428855858),(23,72846340956959590673883289),(24,111234309995293603218694183),(25,100067706085497),(26,127008828022935),(27,15503532185),(28,9372081028507381694548),(29,12148088985),(30,1067480119575486633),(31,7951638009809082923611800402640900),(33,2089213),(34,76776124679023367107805353),(35,4746564224816147030676105101246615),(36,139104396075128),(37,140204712829109),(38,9445818463004073992345),(39,8892393620045871521945),(40,14094681636423095124008),(42,7822230218756781146169),(43,1842014031989407748),(44,21103421447709748394294634281234161701),(45,11476992165),(46,9335133486168176320615),(47,1058472918307373221),(48,69825901027375),(50,13691617436),(51,23576857594774246886965252),(52,117110203654323),(53,132506655146167),(54,1139539912636719285),(55,76776124679023368315764905),(57,222656339492894),(58,139654890127486),(59,15503646889),(60,819753550150434983),(61,76775645018612314307231838),(62,9372081028507381448758),(63,108208232936534519982293062),(64,9445872508951871316149),(67,1058470170266607778),(68,76775275885572453290459218),(69,1499289),(70,1071986469458436186),(71,2089201),(72,10920747242002669969446),(73,8892393622245230207066),(74,1058467972988379226),(75,1765621069173891166),(76,959378883836551337),(77,4612172461069321281586),(78,120960574726306),(79,229261395722338),(80,115465919361877774017806367),(81,69293757928318546660364353312410288152),(83,117110606307481),(85,127242468005662085500534803),(86,215510655131694),(87,1040456320774742169),(88,1085481872694739113),(89,139650057699387),(90,8486326532155280498841),(91,1071985918763180202),(97,15704457325),(99,990909029768667298),(100,15772475575),(101,1085497814405161113),(102,1058470721297547445),(103,1139539912636686517),(104,7859186777094219964565),(105,139102516510882),(106,959373385405841557),(107,1139543212782067865),(108,1896106160080830532),(111,118790096345335697382801426),(112,1787965339506991108),(113,9372017973163655094363),(118,139103053381722),(119,427444172315443676947371616253827040428055),(120,69293758047160790948467845551450456068),(123,13577312605488443400233),(124,108863866429592),(126,127005808156824),(129,1720514711068131422),(130,12765570287405265018909),(131,856682920299884805994901094404),(132,102266796179507),(133,71032767570948473843105882),(134,9335110964319601467482),(135,7017978670445036409790575547867140),(136,16175128788),(137,116560783286356),(138,9335133494414513963161),(139,1765480880501809182),(140,130857656180902),(141,1085464278562291876),(142,38092482935294612961031556987166186615184172875820),(144,7858979576872717615160),(147,856739739850376759401481920540),(148,1736856),(149,1612350795918270511),(151,1747438439814627332),(152,102814874558554),(153,4612194985665333264454),(154,321265604928679555106960530430630682632341),(156,579406717955999775483310309416),(157,940872817863856750815674220548),(164,9335110968167892320409),(166,1139539910891741274),(167,498232870680948510899144528944730409910307),(168,1040456320640417940),(169,767599902048946333321154453554),(170,382843905034723349),(171,76473413581740098758836314),(172,115465772828334772180533368),(173,4650111008089364958651736194094351541703311395),(174,4685968444562810003509),(175,7858808427987819995177),(176,1769956437951479812),(178,115463853326510728799469599),(179,9445818463007362482345),(181,222852783929093840212819329028),(182,15436021862),(183,1058472918240370840),(184,1783467236833591300),(185,4036884102509738602490587085209888001314062375),(186,127005875314841),(187,10201530392),(189,1823999633479925764),(190,12550840468),(192,77380587593322185016705176),(193,1805985234970443780),(196,126474790700636018885877156837197172502850976390504501),(198,220457316237342),(199,16175128661),(200,128451984121095870547787811),(201,1139539913106481242),(202,12080578612),(203,224855362748446),(206,8781713157805925949530),(207,1035952721147265174),(208,3449189),(209,213860246470686),(211,61146779990770794978104158224533127172),(214,217708537167902),(215,195720250761257),(218,10773132750418941878306),(224,10182981076687983411221),(225,52174044739352898860664769151131467780),(228,215509513912350),(229,38387563989156953713926185),(230,1612358492499599401),(234,33852911673072113168908292),(235,10847144907794660253730),(236,1058472920320860250),(237,275403362832066760837184323448685361310642763087495172),(239,117279381815224514161901572),(240,72846340961471986327167134),(241,98967321255976),(243,1751936541212688388),(244,14228062292),(246,596758434229916222437499134114),(249,12080848953),(251,208922914562173),(252,16912449656),(253,1787965338231652356),(255,1769950939722170372),(256,141304291885296),(261,93089354384380972379643925),(263,70730646490223796913078342),(267,16107110512),(270,11437733509854579318837),(271,1040456323258032279),(272,1823994135250616324),(273,100067035119783),(275,72846488341756047795757220),(277,9371986438068644995163),(278,5152311464786966465003364249403448),(279,7464206541842137946257864849063940),(280,1076488966285648034),(282,64382863973879465500647514),(283,37783101322572608655572996),(284,216060678782980),(285,178126521458757),(289,1751946989861617668),(290,51177793126404014208789262432135839748),(291,12214796342),(292,8670929084730360348836),(293,2256104348320290904778213977691630479856817041510335029252),(294,544964695325745172),(295,684613117883621417),(296,138551015473206),(299,1144041310287544441),(303,15704457322),(304,1085494518084968597),(305,56221692002962723429613588),(306,886396200846194710691126198302),(307,2804202359321729925138),(308,8437762202817418392333456498638852),(309,846779546229661850),(310,115465772206768196493860954),(311,126039814691591342772396085),(313,983045),(314,1787979085415464964),(315,562164749229097570219685738814962668101636),(317,255041340828965974745089818628),(318,115463336817676664395079716),(319,17114234932),(320,32946032764349315459284996),(321,104576769284041344838918215),(323,113945944534685603877838852),(325,17046683768),(326,63476924660177488761593151795988152350),(328,76473229015205876277117018),(333,12483231802),(335,13135477955743072051235),(336,11275272232),(337,92367097372725),(338,7859195780444580020386),(341,213861655527428),(342,563012082741239844),(344,15503884457),(345,959378882964111529),(346,65977073451032),(347,115457101750653247637798942),(348,1153060608599826522),(352,1144016572014461048),(353,1153060609002479706),(355,11363577186163292930067),(356,1032479775680808217049032917029),(357,1144052859925217400),(360,22971841336692315527544836),(361,1490753054747246668),(365,210015244574767),(367,307042983687591149205452980228),(371,129206240960602),(372,140754468831322),(373,17114447992),(374,107603031976794430039269460),(375,126039372167908453981749330),(377,14499703851815465615364),(380,8855477604005650538664),(386,948299853193923863182257569851),(388,127005874913365),(390,628946084214071730360546779226),(391,11585118260682169860122),(392,30830486299436118354182174),(394,139653749203113),(396,13208949749344904347686),(397,139100503318692),(400,139652204839033),(407,22971509232241996432949276),(410,15704457315),(413,17114833016),(414,132503433453721),(415,1139527815928389801),(417,1058472918575923352),(418,13691756725),(419,99517077889177),(423,14966972506),(424,1139532213907767453),(425,210015244574799),(431,1747458785141817348),(436,13825958071),(438,69293757475231887523943021999563177988),(439,9371981886635362418726),(440,140204713058487),(442,15906545869),(443,15704498285),(446,115457101750639501997621278),(449,16175128802),(453,229252805451826),(459,129206509461594),(460,28186763358),(461,115463853326546462927396911),(462,17114652855),(468,1459212463857246274),(475,1896136403697107047),(476,179225630400578),(477,572025878461505589),(480,72544183289001987889938474),(482,1085494519024509097),(485,1080992561953177711),(486,837768496938434617),(487,122059347935322),(488,127008761110697),(493,208922913775708),(495,139653547876578),(497,71939794188743397942329500),(505,14966702170),(506,2089167),(509,139103053717594),(510,107606351877260708409786404),(511,1085498367583740083),(512,8892371074559071535267),(514,102816485286051),(515,139104396083381),(517,7343049350197241128486661276581930),(519,129208119910569),(520,195719647174733),(523,4685981960860928368719),(524,12080840756),(536,13578415989046484197455),(538,210015244394575),(540,16980287693),(541,572025879535648859),(542,16912679036),(548,12765628835850292469837),(549,1040448624059105429),(550,1058472919582498986),(552,130857387450534),(553,16913170556),(554,9297969753449839820898),(555,229263878889564),(559,8892389116448324624553),(562,6715425583129092997172),(568,14757800629119163580434),(572,139103053258842),(573,126034132639500296744484900),(575,11437445226701466705945),(578,100617394012212),(582,8855256894083771007033),(588,121510330343514),(593,1135028615823720539),(594,1687739),(598,121510330736730),(601,1416249783722873482257833098845181039866093604),(602,1472723262739357762),(603,122060556288090),(604,995412079572910171),(605,1144036914724323419),(607,1080992561818959981),(608,4685968441264879067162),(616,139102516314202),(617,1139539362880897114),(622,460568705424967415047150878802),(624,10201530453),(639,959367338091905177),(643,129208119943349),(644,139104396075189),(660,1878057675569782834),(661,1612349146650714147),(662,1896074272699867186),(674,23891640325),(679,17181958379),(681,8486326532155280474265),(692,1892447),(695,4612172440176251281444),(698,38387453497865138430500917),(699,4612231004014105788445),(704,9371765728147974070329),(706,810731503931039785),(722,3416427),(725,9372081028507381202968),(727,1711436585461260333),(741,572019282331656272),(761,38386863026392951834222614),(765,132507192058014),(766,14295867540),(770,131407411994782),(775,1135006073419169829),(787,9408897950511454011578),(793,27717001307),(797,8855473066866287550488),(801,231453774987314),(828,127557644714179),(833,17114587310),(848,210015244656687),(852,4612194985665668808784),(855,3547445),(858,69827377897575),(859,1396182408629755926),(865,4686036005155968368732),(867,3449141),(871,12550840484),(873,3252501),(881,14351972259497553444882),(882,233103042428978),(883,14295400541),(884,210015244656743),(886,3383643),(887,3416379),(888,3219749),(889,3252517),(891,3252519),(893,3449129),(896,563006583974764585),(900,1711436583582261277),(901,1765437995051483176),(902,1914091971288031279),(911,1860056469052260407),(913,3187055),(915,3383611),(916,3416411),(917,959378882964062357),(921,9298240005718479437935),(922,229254751731762),(924,3219781),(928,3187015),(930,3252551),(932,3187019),(933,13356212885382383886434),(938,68726657818669),(950,3514721),(953,1720444883825385566),(954,14228742341),(955,3481957),(959,7383678546518012194749183076696100),(960,1720444883825385563),(962,3383659),(965,3481963),(967,108504708255088173711245348),(969,140201021694126),(976,227055728476210),(991,4612194957624632320041),(1013,99740549559793661095010370),(1018,138554573168797),(1023,1711436585461309493),(1033,130857454854339),(1039,15772180658),(1042,132507192090782),(1044,15772065955),(1050,195720318378052),(1054,100617462005913),(1056,9372081028507381432372),(1058,38387342839913744695730217),(1064,229256563884123),(1068,13135541006139734458404),(1072,100065961246871),(1074,102266259726501),(1076,102266125508775),(1078,14130701413051953242153),(1121,14228602938),(1157,117111143178393),(1160,13289054361),(1161,1040456322788065461),(1163,563016481458847800),(1165,15705358435),(1168,1892574),(1169,14295670937),(1171,139104127639708),(1173,3383607),(1174,213860246675522),(1175,208915598319661),(1179,102266796671027),(1180,1085496718316355754),(1185,8781708649255677542556),(1189,15772475570),(1190,11437445227251558137897),(1191,8892402629447102455981),(1193,3481959),(1194,4464382312605236477972),(1198,1044962119291134120),(1200,1630371791967707210),(1202,1062978718233223331),(1203,1630365194897940522),(1207,16175128759),(1208,132507057873052),(1209,195720318345252),(1210,3383655),(1213,1892502),(1216,1040456322788008085),(1219,37782326334113491792052244),(1223,195719982514212),(1224,208915598630972),(1227,544996034964029478),(1228,3383679),(1230,11363577187812761837597),(1231,131951596871792),(1234,16980213949),(1237,25636626523),(1238,4058747612061388652585),(1239,3416445),(1240,16980517077),(1244,3481897),(1246,4685981960860928294960),(1247,1603350194404778020),(1248,140203706343593),(1249,25636626511),(1252,563016479982190648),(1255,1603407919570575428),(1256,69827109306424),(1257,3449209),(1258,14765695181),(1262,13135225823437870047300),(1263,3416421),(1265,3416373),(1268,1630365194897940554),(1269,127008827957397),(1270,1612358493171146790),(1271,196819494158374),(1273,14020606462192798883898),(1275,139104396091548),(1277,824258248886730900),(1280,14094924830806597451855),(1282,11363446581224343371796),(1283,9372081028507381481530),(1284,23892639749),(1287,208915598368797),(1289,4686036005155095937084),(1290,572025879535648860),(1291,227057674862686),(1292,15168192693),(1293,1058463023441027221),(1295,27918278712),(1296,126035128889809657284673589),(1297,115463853326546462927396895),(1298,129208119943351),(1301,1603335347977494563),(1303,129208120000699),(1304,139100369076372),(1305,1612358492768493606),(1307,572025878260178997),(1309,140754468700317),(1314,569483248557709473859642834972),(1315,140749300826173),(1316,544994935116832809),(1317,1711436583984865309),(1322,4169446090902021226537),(1324,208915598762076),(1325,1071983720075411625),(1326,11363460092572981239833),(1328,1687735),(1330,8892402629444485013660),(1331,4685968421471253839910),(1333,1144016572014460980),(1334,122606352302232),(1335,572019282264440900),(1336,1603343596931948585),(1337,208915598770261),(1338,13355938164705535516714),(1340,103366375415972),(1342,1396148323836420118),(1344,210563725279268),(1348,544994935116857380),(1352,1720444884228071518),(1354,9298154420829597089961),(1356,15168102581),(1358,1342130966160039973),(1359,115463336817676664797782057),(1361,544968543952085028),(1365,3449191),(1367,3449143),(1368,12765570287955625025562),(1369,13208364209366475661353),(1370,10671562888),(1371,572019282465882192),(1375,1603340847884443689),(1377,572015983461122086),(1378,1040456322788008104),(1386,563016480049299512),(1387,563016481123303480),(1400,14295793685),(1404,17114652846),(1406,3481969),(1416,27918327902),(1418,116560782590006),(1422,819747501359702073),(1423,1657393389933281360),(1430,117110136520861),(1431,1622111),(1432,846777347407716521),(1437,208915598770267),(1443,1396148323836420134),(1444,3252549),(1446,13208364209366475890755),(1450,179225630400581),(1453,25636626463),(1454,11437481256048577101871),(1457,208915598319645),(1463,126458065084500),(1465,4685914399168258334775),(1466,8707921672961711882405),(1468,1878054926186668085),(1470,208915598368813),(1473,37781145737989174753378333),(1478,25502392397),(1479,15532644931812305838116),(1481,13208440772759499759657),(1483,1342104577746755623),(1487,14899667097),(1492,68726054101069),(1496,463908148705927209),(1497,15503646873),(1498,1603350193733214249),(1502,12175328514744127152194),(1504,1873567267733037106),(1505,210015244656747),(1507,98966248038452),(1509,138554371817629),(1512,1144016572014461054),(1514,959370086871089305),(1517,1603340845535633449),(1518,13020602547),(1534,1801489334609272867),(1537,229256563843149),(1538,14021128846211247677481),(1539,1459212464327065669),(1541,107606351877260708879630372),(1546,1711436583985127484),(1549,116560447348790),(1550,1878054926387961875),(1552,208922041360492),(1555,210015244607591),(1560,210015244476447),(1562,1387139475112747028),(1566,15772082339),(1568,1892375),(1570,16107839691),(1576,9298212981914779746415),(1586,886441843551989962457528729658),(1590,107605761446326966176481300),(1591,120960574726297),(1597,563012082405703748),(1600,195721459228708),(1601,572025879535648853),(1602,139104395952309),(1603,195720318345284),(1607,9372081028500267327591),(1612,208915598762075),(1613,103366241173541),(1614,1878100562362212459),(1615,16175161575),(1621,837761893560393765),(1623,9372026955621683495024),(1626,1603343596663513133),(1632,1818831),(1638,4685968450062046216266),(1644,69826572542026),(1652,107605761603952953134563373),(1658,208915598811227),(1675,13825925301),(1676,8707921670213134147747),(1680,15504007351),(1687,114856808138313647308800092),(1696,15168192699),(1699,15503630499),(1716,13135216819544397938756),(1720,9372080998817211940988),(1721,102264782921786),(1722,7859231810341714550933),(1735,138554573144173),(1741,1711499815500619836),(1743,9371900854832117121145),(1747,139100503318676),(1751,918833841732616340),(1752,9297996781647626756220),(1758,13577366650333441122352),(1759,126458065264742),(1770,117110539198617),(1771,15385080012813586153514),(1777,954862088324022309),(1779,138554169589859),(1789,124258371535043),(1792,1720507014756221055),(1798,1603350194001715241),(1802,179225966002247),(1803,179226771349575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475392 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77a016c4f50059 0x2bf465a899d0486 0x7440d086c70c86 0x1ba453387cd0f9e) (w 0x147c016814d0536 0x5b42eb829504e6 0x1bc00c82170516 0x7a40ca801b048e)) (q (w 0xa6a037c019008a 0x119c2ba808386aa 0x6410b85d709ea 0x11409440bf8a3e) (w 0xd741f98b9e81d7 0x103c0b680bf01d6 0x1bc0ca804503d2 0x57a022c0190516))) (q (q (w 0x4541a1816d0bae 0x91c1508195042e 0x1bec0fe406f8032 0x129c1eb87650082) (w 0x164c1f08c450eea 0x14bc08c81c50446 0x3cc24a40418786 0x13841e180410c0a)) (q (w 0x8427a8467098a 0x6c0ca82a10362 0x114160806f03d2 0x27b2010c0190516) (w 0x5b40e7851f0f1e 0xa5403781e90042 0x85c00d82470582 0x11415081b10516)))) (q (q (q (w 0xb02010c019032a 0x11400c804186aa 0xc7414d40218042 0x269407288610be6) (w 0x10e44bd83c301f2 0x1f2c2d289670426 0xa2c10b84f51522 0x55c00c8177048e)) (q (w 0xa2c1e5825f032a 0x11601b80190042 0x2b0c3a181d103fd 0x13d4237846d0772) (w 0x5b420b8273041e 0x172037c0c304be 0x5b40ae806f07f6 0x65410b8247008a))) (q (q (w 0x8419a828b0796 0x76a022c4730032 0xf045378cb50432 0x1ca42d28afd0e1a) (w 0x1f3c27883f30342 0xa6c66087cd0f96 0xd541ae8a611c02 0x9cc022807702da)) (q (w 0x97c0618195042e 0x11cc00c828b0042 0x5740c484e0808b 0xa54158816d005a) (w 0xcd40618195048e 0xf2c12f804503d2 0x6410b828b0042 0x1760458128805b))))) (q (q (q (q (w 0xcea016c045005a 0x4a2016c02d0032 0x34a022c02d0076 0x10e46d38b311aea) (w 0xb41a48045067e 0x27dc0768a3a805b 0x132022c2e90b86 0x1a4409480d70116)) (q (w 0xb601689b1005a 0x147c01881a70a79 0x11634880448063 0x10600c802d0081) (w 0x17c06780b50251 0x136020802d0636 0x30c19a8a810ce1 0xc6c0d2804d0796))) (q (q (w 0xd8400c828b0082 0x1dc2026c0450083 0x5b400f8abf142e 0x26c418481e880bf) (w 0x30c01682a100be 0x10402684f50092 0x1341b8828a809b 0x14fa026c041032a)) (q (w 0xb46cf405f8a4a 0x1044d88371009a 0x2cb40c0404d86aa 0x1be1a4869117aa) (w 0x101c1a884290971 0x1bc34882c3190a 0x106020804d054e 0x136190849b0459)))) (q (q (q (w 0x26e4048814705bd 0x9343d98aa30826 0x29246f181cf1762 0x2dbc46a82950c96) (w 0x306c3f488a1111a 0x195c02685730936 0x186c020801b005a 0x640888019011e)) (q (w 0x644d88019008a 0x30d4062822e809b 0x13e400686af01ee 0x11ac23487790f32) (w 0x2a0423d8b5b0cde 0xf2c0e58a5514e2 0x6c414a8273042e 0x97c19a80c30542))) (q (q (w 0x63c0b6406f8516 0x6c12f806f108a 0xb41508041048e 0x13414581e9032a) (w 0x86024802080df 0x97a037c04d00de 0x153c233821714aa 0x1bc0098685011e)) (q (w 0x91c14a802d0542 0x1340f481950082 0x13c4490815880df 0x1dc454889750f0a) (w 0x26c410b8a711502 0x1bc061825f066a 0xb415081b10516 0x134010804d032a)))))) (q (q (q (q (q (w 0x202010c04d0676 0x4a2026c5090d22 0x104010806f8066 0x99c0e381908103) (w 0xf9c0928123001a 0x41408784a70952 0x179c2f287650892 0xa6c26e86430dca)) (q (w 0x131423384f50212 0x9cc0108045009a 0xb41508041048e 0x472006c08103d2) (w 0x9e41d385a50e96 0x26f453782a90f96 0x119c27a84dd1522 0x841a48041098a))) (q (q (w 0x85c0f4802d0542 0x2f0a026c081001a 0xaa464d80919502 0x6a40b540bf8692) (w 0x1f2c540852d183a 0x336422c845b0f9a 0x2fc08485cb1786 0x3410b83cb009a)) (q (w 0x91c13980210516 0x7a401682a10082 0x20419a825f0186 0x346409a400d8086) (w 0xd1c36789270972 0xb40be81290292 0x28c2021c021001a 0x11e436781bb026a)))) (q (q (q (w 0x64c148866101da 0xb415480430572 0x8ba021c00d0042 0x45c1af861f04f2) (w 0x49409182390556 0x1ca457e81050952 0x2dcc33987cb0f9e 0x136262846709ea)) (q (w 0x2341e98ab50c09 0x19845ee895d061a 0x14bc0b781490c8e 0x1ba205fc2b9005a) (w 0x2fc0b685d710da 0x85c15082470c7a 0x12419d828b005a 0x34e2eb89ac819f))) (q (q (w 0x33c06980bf02d9 0x10c084829b009a 0x12410b833b0516 0x91c1398021001a) (w 0x7a401682a10082 0x26c400c400d8102 0x26c40064043801a 0x29bc1d082f88093)) (q (w 0x2a0455581f10632 0x85c54889bd0f9a 0x8414584f50092 0x30c01682a1001a) (w 0x10e021825f066a 0x134c04881a50d9d 0x30c12f83350516 0x10c0228019042e))))) (q (q (q (q (w 0x10e010800d0096 0xa841788c4114f9 0x1f34557802d00f6 0xa6c02082470ce6) (w 0x26c400c828b00da 0x84006804b0086 0x1061a480a6805b 0xb427a810d09a1)) (q (w 0x64145804102ee 0x3402580431362 0x2a7c444400d8042 0x25c404940198736) (w 0x3144c340218262 0x91a016c32d09b6 0xa5c14a829b06aa 0x10e2f8819c8083))) (q (q (w 0xd4c1b68a231629 0x24ac4978b631186 0x1eac4d780031332 0x44446a864b0f5a) (w 0x11600688dd0fd2 0x2284022808f11bd 0xf141e840458936 0x12e19e81288093)) (q (w 0x6c24d88a10546 0x32c0274045808a 0x1414d404d8092 0x12ca027c04b06aa) (w 0x1b628f87010362 0xa842b6828f005d 0x5b4027824700da 0x7e430d828b031e)))) (q (q (q (w 0x6540f481290082 0xbe047800d008a 0x652020c18f03d1 0xa2c017801b009e) (w 0xbc00d8361008a 0x1160068452805f 0x289400c8b5b0391 0x440b082ed0226)) (q (w 0x24ac46f892f1186 0x26bc00189b91332 0x1ecc3d5801313be 0x135c26484d90f5a) (w 0x23643f489170c96 0x126c46e88a1005e 0x5d41514019801a 0x228400c801b00aa))) (q (q (w 0x7cc09440198936 0x4c2648917009f 0x126c46e88d90072 0x66006802f0032) (w 0x72408b8435163d 0xcac0d98b8e8073 0x2f6c163802680ab 0xd5413140278362)) (q (w 0x7e42d38195018a 0x17c013406d801a 0x9e36381a10362 0x1b401380770541) (w 0x135432c87c100aa 0xbc10b85a703d2 0x3400c81f9032a 0x9c01b82a080bf))))))) (q (q (q (q (q (q (w 0x135432c87c100aa 0xa5401681770b4e 0x17c00681f9048e 0xbc10b8195093a) (w 0x6a013c01903d2 0x640f480270612 0x4a43418b9e804f 0xa5404d402d86ce)) (q (w 0xb400681f9048e 0x6844df815504c6 0x65463d86590f82 0x133c0b6851f0b4e) (w 0x340fc81e90026 0x9c165804f042e 0x66006802f0032 0x124013c35514d5))) (q (q (w 0x4ec339402d9152 0x1f7c1aa889f0d42 0x26bc4cc800d115a 0xb432587ad0f56) (w 0x26ac457402d915e 0xbe32587ab1332 0x67449b81650519 0x16541bb859d0be2)) (q (w 0x266444e88ad0a8e 0x13e00688a91256 0x9040d7827d056d 0x2cc26b8b5b05a2) (w 0x13c56b865b0296 0x22bc3ef88ad0a8e 0x1eb44d789df005a 0x1eac4cc87b31372)))) (q (q (q (w 0x3401788870c96 0x2d24120885880ab 0x2d6c05981ad05a2 0x1a844ef84d70022) (w 0x1f7c45787ab1332 0x26bc2d3865b0296 0x22b448b864b0f5a 0x642398055001a)) (q (w 0x17e27a89d080ab 0x2d1c007829f03ad 0x58416886f5053a 0x24ac4cc87ad13be) (w 0xa32036c64b0f56 0x904640853f0c7e 0x52c26b8b5b00da 0x24ac02786590cb6))) (q (q (w 0x1eac4ef89af1332 0x22b42a3864b0f5a 0x7bc006889d0fbe 0x15401688af005e) (w 0x90439c8858805f 0x135c5ad806d0072 0x1a843d98afd13be 0x196c0a587ab1332)) (q (w 0x169c32587ad135e 0x1540f7802f122e 0x1f7c457802d113a 0x151c00c8473115a) (w 0x327c481402d801a 0x1eb44ef8e0d11fa 0x34484889b0c96 0x25ea017c02d00be))))) (q (q (q (q (w 0x10f201cc383043e 0x136480800d009a 0x1b9a027c00d005e 0xe0c4bd83db13d6) (w 0xc541bb4055993e 0x1eb44d7802f1676 0x2f2c31a402f809e 0x12ec21284610946)) (q (w 0x27ac24384890bf6 0xf7c490897b006a 0x192a027c00d193e 0xa54128402f805e) (w 0x167c03dc24500db 0x20042ca804311f6 0x192c3d689e3119e 0x12642454081801a))) (q (q (w 0x93402180b912e2 0x2f6c31f8de70742 0x1eb44ef808108aa 0x226430788cf0c96) (w 0x2cc00c802f005a 0x26bc02a4081801a 0x64040864b0f5a 0x6742ca88588103)) (q (w 0x68c27c866f0b9e 0x5c43918b490142 0x2d8c13e88f7025e 0x2664706892f171a) (w 0x1eac4ef89af1372 0x192c0d887ad0f66 0x24043fc8caf112a 0x151c00c84730102)))) (q (q (q (w 0x206006802f005a 0x10e2ca804306ed 0x25ec01a81e107e5 0x15841c189210786) (w 0x270c14f8310806b 0x1340404091968e 0xfc15b404d801a 0x22ec5ad839b007f)) (q (w 0x2d8c465816106aa 0x2664495892f171a 0x1eb43d589af0006 0xd432587f90a8e) (w 0x204017802d009a 0x2d240218858809b 0x24bc5b18c0502e2 0x192c3d689df135e))) (q (q (w 0x11cc44d8bd10362 0x2424017802d0032 0x3402688051206 0x2a42017c04d04ae) (w 0x2f0c47d40438ad2 0x764517404d801a 0x1eac4cc804d0032 0xbc6d8805f0c96)) (q (w 0x26640268315001a 0x206017864b0f56 0x277c09c81b110b1 0x5c45a4864b0f5a) (w 0xf6c2a28b6309ae 0x186c00c84731b1e 0x1eb44d785af13be 0xb401780810c96)))))) (q (q (q (q (q (w 0x28bc6554093801a 0x6423981d910b2 0x1eb44ef89af171a 0xcb40b88b490c96) (w 0x169c5c685450cb6 0x16bc4ef800500be 0x20432587ad135e 0x16049802d005e)) (q (w 0x1443128511012d 0x16bc0bd81610e1e 0x26bc57e89990a8a 0x1ecc3d584d913be) (w 0x245c32584d70f5a 0x3430d8d8f03de 0xbc0408005062a 0x186c03a4005805a))) (q (q (w 0x160178005001a 0x14006808f1201 0x23c1ad88ca805b 0x9fc32587ad0006) (w 0x462016c02d000a 0x16542c6839d0446 0x29c447d86010a5e 0x344ef827f1132)) (q (w 0x25ec10e8118805f 0xe84578824c80a3 0xbc22a8bdb0c7e 0x1413f80191132) (w 0xb432587ad13be 0xdc441402f801a 0x33d4017800d093e 0xb432587ad135e)))) (q (q (q (w 0x2812002c0050026 0x25ca016c2950416 0x33a413a81ab0efe 0x6b43c680e10e6a) (w 0x277c28f8801032e 0xdb2017c00d13c6 0x2df428f8a011862 0xca42bb4037935e)) (q (w 0x1ecc4a987ad006e 0xde32587ab1332 0x16cc32d82410a7d 0xbbc2d38a2080bf) (w 0x263c209807a8103 0x183c22a80b31ae2 0x278c4ef88ad1002 0x23cc325851f0f5a))) (q (q (w 0x233a03dc00d000a 0x147c5bc873500da 0x34479864b0f5a 0x1e040b98a3280db) (w 0x65c3a888fb18a2 0x23cc50081ad0dee 0x11b40174093801a 0xed4488843c805f)) (q (w 0x15cc0178bfd04ca 0x186c23982d70126 0x1eb403681ef0b4a 0x280416d8b5b031a) (w 0x266428f87b312a6 0x34479864b0f56 0x26ac0e880ee812f 0x22fc5a38a7d184e))))) (q (q (q (q (w 0x1cc3708707012e 0x1bbc4678b5b031a 0xb6c28f8a011256 0x1ecc4a987ab1332) (w 0x278c036864119d2 0x23cc32587ad13be 0x2d6c0174097801a 0xb6c28f8a010f02)) (q (w 0x1ecc4a987ab1332 0x102a017c64b0f5a 0x23ec628807f071e 0x70203fc00d1212) (w 0x14c19882c5093e 0x277c4f18ce90b6a 0x63439886d50f5a 0x19040b281970f1a))) (q (q (w 0x254c50082db1256 0x1eac4cc851f0f66 0x29435b40a78c96 0x29c643838908e2) (w 0x1c1c10d807f0ae6 0x65c0398bfd0ea2 0xd5445f8165031a 0x33a404b8303005e)) (q (w 0xb6c03d806d0c82 0x254c4cc892b1402 0x1eac4ef89e30b4a 0x147c32587ad0f66) (w 0x11cc45688f31212 0x3430d80050032 0x1b61aa88b6805f 0xe6c036407b852a)))) (q (q (q (w 0x19cc27c8a4500db 0x1ec39a85210142 0x24bc46381610f22 0x26644958b8d16c6) (w 0x1eb43d589af0006 0x22943f8861b0c96 0x266401f407b800a 0x2d8c0b0864b0f56)) (q (w 0x26bc49787f1171a 0x273c1648c80807f 0x18f401f80a10b3a 0x192c3d5899913be) (w 0x2e345b181610f22 0x1b44d7892f0fe2 0x192c3d589991256 0x229400188c70c36))) (q (q (w 0x23d450f807b000a 0x3c201fc02f000a 0x1ecc4a9806d96b6 0x26bc02f87ab1332) (w 0x147c32587ad13be 0xe5c1e7407b915e 0x9ac25283f300ff 0x197418f86330042)) (q (w 0x283c26c889f07b6 0xbc39a829300f6 0x28243d589af0a3e 0x1432587ad13be) (w 0xfaa04bc8af007e 0x11b4255851b05a6 0x11c2050c4d909ea 0x73c16e838f014a)))))))) (q (q (q (q (q (q (q (w 0x2274320888708ca 0x7bc0da8c0a814f 0x29c378873917fa 0x22740b281c9031a) (w 0x5040a280a106aa 0x136444f8a590cba 0x25c320807b141e 0x22bc6018a0105b6)) (q (w 0x1ca430d801908e6 0x24ac4cc87b312a6 0x28243da876d0f56 0x277c4d7805f000a) (w 0xfc28f864b0f5a 0xfac255407b805e 0x1b204bc46d0992 0x26643d9895316c6))) (q (q (w 0x17c0028a090f56 0x1eb428f89df135e 0x135c56b40a18c96 0xd5446040a78b62) (w 0x7ea05fc2950173 0x74405285ef169a 0x129416c86b7085a 0x186c2b983551182)) (q (w 0x1eac49587b312a6 0x192c3d6873511a2 0x301c4ee40a58a3e 0x2d240018473014a) (w 0x29c0bd879502e2 0x277c4d7805f16c6 0x147c32587ad0e6a 0x2d740e9836e814b)))) (q (q (q (w 0x2fc05280b9018b 0x277c50487ab1256 0x192c3d6800311a2 0xbc01f807b0142) (w 0x1f2017c0050032 0x281c0788a2306aa 0x26bc001892f16c6 0x1eb44ef8a091256)) (q (w 0x1eac4cc87b312a6 0xfe00680750c96 0x210401f8c8f0ce1 0x1432587ab1332) (w 0xfe006802f00ea 0x29141b48a23116d 0x23b400a808504b2 0x4450384c304da))) (q (q (w 0x24bc5b1891719ea 0x23cc47780a70006 0x16944cc892b007e 0x192c3d687ab135e) (w 0x1401780751082 0xbe0478011801a 0x190413a81d105b1 0x5c41b580811176)) (q (w 0x13240538cf51a5e 0x277c02f87ab1256 0x1eb44d78a4b0a3e 0x4413f80130c96) (w 0x192c3d689df1412 0x56a01fc005005e 0x5ec13a87070356 0x1ee14a851f02e2))))) (q (q (q (q (w 0x292406f870b0c49 0x1ec22d85a900fb 0xa54095873508de 0x4c2b98355117e) (w 0x233c4ef8cb50a3e 0xc42a5407b801a 0x363c399870d1492 0x28244a98afd0a3e)) (q (w 0xff2018c00d1202 0x5c40e18b490356 0x1cd44ef8cb50dde 0x1eb414b85290a3e) (w 0x1c3403e40818c96 0x11bc040845b0b52 0xc403d82970e6a 0x2bf428f801308e6))) (q (q (w 0x32d450487b312a6 0x192c3d689df1202 0x1fac0834031801a 0x14c0a1813f0a36) (w 0x2ef428d407b8996 0x25540a08145020e 0x7fc3a680ad00f6 0x14a40d5846f04ea)) (q (w 0xa54095802d0e6a 0x147c2b98355117e 0x1ecc4a9872913c6 0x277c65a87b50eda) (w 0x132c029864b0f5a 0x2a22016c00d0026 0x35a447d870d0496 0x1694394851f1b1e)))) (q (q (q (w 0x32d450487b315fa 0x192c3d689df1202 0x40e1407b801a 0xa5c52e87350a52) (w 0xc4029802d119e 0x282437789e30a3e 0x1eb44ef8901196a 0x11cc009807b0c96)) (q (w 0x4413f8019001a 0x6017803f000a 0x132448b808f11dd 0x44009800111e6) (w 0x261a000c00d000a 0xc9414b84d90182 0xb62d982f28023 0x2ec0d981a101bd))) (q (q (w 0x196c131856f0f82 0xc941398011005a 0x340fc81950536 0xa5c5c1802c8023) (w 0x4fc0e0402f864a 0x2a743218727061e 0x98c2b787c10f76 0x1c1c008802f0cb6)) (q (w 0x6b403981c90da6 0x1f2c50082db16b6 0xa5c00183250efa 0x6540fc82730536) (w 0x1fa008c00d0a3e 0x8601084a5069e 0xafc15e823b18d9 0x1ca44f189df024e)))))) (q (q (q (q (q (w 0xea45158274805f 0x277c01785290e6a 0x13d45888b490a3e 0x19740c186e102e2) (w 0xc0c145827316c6 0x7e42d885b30992 0x18cc3dd402f801a 0x2c42017c28b005e)) (q (w 0x13d4017803190a2 0x11cc2b980110042 0x34145819503f2 0x1f2c5cb8dd68023) (w 0x3332017c7731586 0xbc27884b707c2 0x2d8c261817b0e0e 0x1d5428f8b8d14b2))) (q (q (w 0x164337402f8876 0x14fc4b08a7505b6 0x6843c58999139e 0xbc3e087c30f76) (w 0x97c00f87550046 0x151c28f80110186 0xa2c0ca81f904e6 0x344674011801a)) (q (w 0xbe00688988047 0x23ca01fc00d1211 0x344804053801a 0x1ee00688dc80b3) (w 0x22b203ec00d1105 0x340fc407f801a 0x21600688be8103 0x35a2050c00d0401)))) (q (q (q (w 0x3416540a5801a 0x2ee00688408173 0x16aa05fc00d1bcd 0x3454a40c1801a) (w 0x1d600680748187 0x10f2065c00d0fe9 0x3450340cf801a 0x35e006826e81a7)) (q (w 0x5b2006c00d0945 0x400c8011193e 0x2964261803881bf 0x38600080810032) (w 0x383415089ab0069 0x1f043dd81a11332 0x40ca808101c2 0x440b680df04be))) (q (q (w 0x46000828b0032 0x1c40bc81d50a35 0x37e1dd808080e3 0x24201ac04f0069) (w 0x169c1238b5b0d42 0x1dc14580810d6a 0x1c743e582a10342 0x1ffc00187bf0f82)) (q (w 0x52001c081042e 0x5632c8b3b0986 0x2a040d082c91069 0x1d542d387cd0f96) (w 0xc5412f83350086 0x2e404082170516 0x11341738d408087 0x14bc59d80150452))))) (q (q (q (q (w 0x8bc2e78050802b 0x26641aa824716b6 0x1f0c3dd8aaf15fa 0xa6c13980150f82) (w 0x15bc196832b0006 0x85c2d382a10362 0x8ba001c0810516 0x2a044ef879916b6)) (q (w 0x97c19a83cb14e2 0x15bc195832d0006 0x9cc02182a10362 0x169c05c828b032a) (w 0x40408011042e 0xa2c06f81948007 0x2e345b181608023 0xfd41754015925e))) (q (q (w 0xf8a001c0010006 0x7cc0014043929e 0x2ff470a8264809f 0x1d1400a87c10c86) (w 0x2d6c0d681c9031a 0x1df43e582db06a6 0xb5c1e680d7052e 0x1f5c03e85850036)) (q (w 0x6c1aa851f05f6 0x221443d800308e6 0x64027800305f6 0x26bc507806c802b) (w 0x13c00a8bc68033 0x221451b83cc802b 0x6c1aa82fb00fa 0x106400a8003009e)))) (q (q (q (w 0xefc5304015809e 0x12441ae83f2809f 0xc00d8051809e 0x13d406f808280db) (w 0x654001801b00da 0x6a00ac0150516 0x5600a800306c2 0x6c02482a3004d)) (q (w 0xa8c13f8003002a 0x54001801b0092 0xad40088082804f 0x78c0ca82f705ae) (w 0xc00a801b0092 0x652008c08f004e 0x2013c585049e 0x18ea024c08b0036))) (q (q (w 0x1d4024800105f6 0xd8400880bb0022 0x4401480008023 0xbec00040118092) (w 0x124008807f00fa 0x403b801a8023 0xa8c24240298022 0xa405980010036)) (q (w 0x1600d80048003 0x14008839d0001 0x9c15040018022 0x6c00080771766) (w 0xaec000c0150006 0x81c5238ad48007 0x2c41eb83d50142 0x12ec2228a6d0986))))))) (q (q (q (q (q (q (w 0x1254248848301f6 0x2cb402780510762 0x401d82a70566 0x23f402f8018800b) (w 0x26bc4ef8c9d11da 0x5648d80118002 0x30f440f80d513f5 0x234461388c90037)) (q (w 0x9e00082a7118e 0x6e00082a70035 0x277c50482a7002a 0x2d427f40158002) (w 0x5401340298002 0x1eac4cc87b312a6 0x16002864b0f5a 0x26ac25683f30129))) (q (q (w 0xfc15382b306ba 0x432587ab1332 0x169416b81ef0126 0x2d6c3d989530f5a) (w 0xfc32587ab1332 0xa424f807c802b 0x1eac4cc82db002a 0x14c01f851f0c96)) (q (w 0x2dd408d4005800a 0x20a45ee81ed05ce 0x4066828f0c8e 0x9e27a8398802b) (w 0xf6c18f8971002a 0xdb409e84d915aa 0x266402f8a0116b6 0x274c4ef89af12a6)))) (q (q (q (w 0x192c3d687b30f56 0x231c3f388d10a3e 0x17b4338404981a6 0x1e5427c829d001e) (w 0x640bd8103116e 0x196c20a85a7141e 0x26643d9895315aa 0x26bc5be87ab1256)) (q (w 0x62029c64b0f5a 0x1eac4cc87b312a6 0x192c3d689af16fa 0x13e40078a4480db) (w 0x40c45b80a716b6 0x334323829300da 0x2df4029831f0652 0x24ac4cc87ad135e))) (q (q (w 0x42b9864b0f56 0x192c3d689df1412 0xc7c054830a80a7 0x16541c580150dc6) (w 0x1bcc0da89730a82 0x60c0b8812f17fa 0x29c507805f0f42 0x230403a851f053a)) (q (w 0x7bc239805311ea 0x282437789af0f56 0xc32587ad13be 0x1e8400386e2802b) (w 0xa4c1c5832f025e 0x4429e853f0822 0xca44cc89df08e6 0xc4d7865b064e))))) (q (q (q (q (w 0x26bc1bb891b07b6 0x254c00a89df1412 0x192c3d687b30f56 0x2752003c1ef000a) (w 0x13d40814011895a 0x1e540a74015806e 0x1cd40b8817b04ea 0x186c0538c99018a)) (q (w 0x230403a851f053a 0xc9c194801511ea 0x1ecc4a989af1392 0x28243d5892b1332) (w 0x5632587ad13be 0x1e0028049000e 0x19c45ad849f0145 0x1eb43d589991256))) (q (q (w 0x8c01f80850c96 0x2f745ea8d72806f 0x25c456a808d063e 0xdb42e7813d09b2) (w 0x2ed45ad8353132e 0x23444458c65039e 0x254c06988c71162 0x28243d589990f66)) (q (w 0x432587ad13be 0x26bc5be80188093 0x3c27c80668033 0x29c5078b5b053a) (w 0x2df400c88b70206 0x26643d98953135e 0x277c50487ab1256 0x2532007c64b0f5a)))) (q (q (q (w 0x23d4460889b053a 0x1eac4958049001e 0x9c468400f8c96 0x192c4e9800f002a) (w 0x160028037000e 0x277c504806d1b7d 0x14461864b0f5a 0x3e01681c8800f)) (q (w 0x1e00280070641 0x14003849b00f5 0x1e04e8000800b 0x424f892310e9) (w 0x1f8c14388ba802b 0x10ac11a848a8033 0xde01d8000804f 0x1400083610065))) (q (q (w 0x1a406686468093 0x26441ed831f0002 0x26bc1b080130992 0x4a4002864b0f5a) (w 0x1602480cf0092 0x12600080af00d5 0x1f041d080d91b5d 0x14741bb8489084a)) (q (w 0x98401c805500d2 0x25bc0008383193e 0x1240944039800a 0x4002803900de) (w 0x1265d981288073 0x40198bb30009 0x3ec30280e280a7 0xf4400d405592f6)))))) (q (q (q (q (q (w 0x14c09480050a5e 0x14bc0ec8a188037 0x14c0948001000a 0x27cc38f801880bf) (w 0x1eb44d787ab00ea 0x17c00d80390c96 0xa9c69086468033 0x112c09040398002)) (q (w 0xddc01c800100d2 0x14c0948019000a 0x741de80868033 0x159c297860114b6) (w 0x252c0fb401d8002 0x403480fd013a 0xcc32587ad135e 0x40028019073a))) (q (q (w 0x641ce80330252 0x24e200cc001000a 0x204c17385610446 0x324414808708a2) (w 0x14e00085f10a5e 0x202fc3470001 0xcc067406b9532 0x400c800512de)) (q (w 0x266400d804c80db 0x164325803f0f56 0x46200dc01900da 0x19c45a385cf038a) (w 0x14026801b010a 0x24ac4cc803f0046 0x1b402c864b0f56 0x242c03d401b8032)))) (q (q (q (w 0x29439a83a108ea 0x277c0678153017e 0xd84042829d0002 0x1eb401180050036) (w 0x1b432587ab1256 0x5446140058032 0x118c1d883d4802b 0x15b4027804b0566)) (q (w 0x17200cc001054e 0x173c05b401b8052 0x120c18384c1001a 0x150413a83a10c86) (w 0x2aac0d2805b0012 0xc7c3a0839914f2 0x26445c6812f02e2 0x1eec5da83db141e))) (q (q (w 0x132427a86330ee2 0x22143eb886f0a3e 0x6c0948b2d10f6 0x424f8051054e) (w 0x2004c0150032 0x13d4509401580d2 0x173c26180d1063e 0x19e431a84830912)) (q (w 0x4423183b106ea 0x15b42c080150566 0x14000828f0066 0x2c7200cc00100de) (w 0x2400c801b8066 0x242a004c001000a 0x41598c6f084a 0x8e434811a8033))))) (q (q (q (q (w 0xfe43a82f51161 0x13644d82fd1109 0x13e43d82f5116d 0x401d80290065) (w 0x240678009008a 0xbc17e807c8013 0xee4b78008805f 0x11600081dd0801)) (q (w 0x16604282f500f9 0xa3c2b0803500dd 0x6c000803b0012 0x2600080050076) (w 0x173c21d84ad004d 0x423183b10c6a 0x89c39582d48037 0x155c1ec82310406))) (q (q (w 0xef41ff83ad0c52 0xacc04c891302ce 0x117c1bb801b068a 0x1141478561007a) (w 0x127c060401b8002 0xd601b8009004f 0x17f4159403b80ee 0x159c00a83df1302)) (q (w 0xec01a806f0002 0xfc00240358002 0xf649180008077 0x169c43d822b0875) (w 0x267c028849f0d6a 0x2458e802f009a 0x2601a8005007a 0xcc68b83bf1221)))) (q (q (q (w 0xd6094802f8002 0xfe1b080098012 0x1e4a022c08f0011 0x645ee839506c6) (w 0x6600080091216 0x68c0568123012d 0x1cdc39c85d10e92 0x11bc23683a904d2)) (q (w 0x30c14e84030f42 0x1bb400a88730862 0x2aac1db8afd0e1a 0x1eec4d78025093e) (w 0xab463d87c10f86 0x2400984c919ea 0x169c28f803b08e6 0x4002803f00b2))) (q (q (w 0x11400c804f091a 0x2400b803f000a 0xca00bc0370252 0x298200cc001007e) (w 0xd8458e402587ea 0x1400b80190012 0x261998000800b 0x200bc2a90001)) (q (w 0xc1804019859e 0xee16680008067 0x201fc2a70001 0x374000404581b6) (w 0x13e0018280809b 0x202cc83d0001 0x31bc000405d9216 0x1b66ea800080d3))))))))) (q (q (q (q (q (q (w 0x2001c00305a1 0xacc000406f82a2 0x1de489800080eb 0x203dcbdd0001) (w 0x2b14000407d81aa 0x20e367800080ff 0x2042c5530001 0x351c0004087854a)) (q (w 0x23620280008117 0x2048c5070001 0x286c000409382fa 0x25e0638000812b) (w 0x204cc0d10001 0x924000409d819a 0x28e17c80008143 0x2052c44b0001))) (q (q (w 0x2d40004047808e 0x29e29b810a8003 0x37ea054c0170c8d 0x27404c83af07e2) (w 0x5c00480750126 0xddc056c0050133 0x25c3e18c20815f 0x2b448d853f0eee)) (q (w 0x23403a8083034a 0x20e0578005002e 0x130c3d6809f0905 0x25a04fcad70c96) (w 0x20c01a40ad895a 0x29941ac88248107 0x14243804d000e 0x10944b28086815f)))) (q (q (q (w 0x1400680630836 0x16c409e804e810f 0x2b5c56a8595010e 0x282418180af0986) (w 0x2c7432587ad13be 0x84041802f06aa 0x9a027c035000a 0x29a013c04f005e)) (q (w 0x2405480a100b6 0x2c7404f404f802e 0xddc041802f06aa 0xd400280271236) (w 0x9c1ad8004804f 0x24c0268042804f 0x252c0134035894a 0x1d2021c005002e))) (q (q (w 0x16e00b808d015a 0xf1c1cf841b012d 0x1dc00c807d075e 0x5c004808d00ea) (w 0x121a00cc027000a 0x2c7456b84c3014a 0xbc002801706aa 0x640218377004e)) (q (w 0x33a002c02f0252 0x204002c005005e 0x660028272802f 0x14400a801100e9) (w 0x283c5ad80668023 0x26bc3e68bb5171a 0x1c7455785e913be 0x73c178847f14ce))))) (q (q (q (q (w 0x9e00b801900c2 0xa84013803d02ed 0xa6c145816d0022 0x140288109048e) (w 0x1c245be812e8023 0x27ba017c0170032 0x2aac321827b1c2e 0x65c3a3802f0f82)) (q (w 0x2d6c1a986730346 0x6428f8ba900c2 0x2e34017403d802e 0xdc094402f802e) (w 0xbc2f4892c806f 0x26bc559854d08d2 0x1f343e58aab0c86 0xdc15081cf007a))) (q (q (w 0x91c084801103d2 0x147c145829b00a2 0x16c008c00502da 0x1400f8670805f) (w 0x2e4c55587cd006f 0xbc150804f04be 0xa2c0b68355048e 0xda017c0050022)) (q (w 0x841ed40378042 0x135401b87cb135e 0xa2c008802f03d2 0x8a008c005002e) (w 0x17d41f6858f10ca 0x18c147835d14c2 0x8601f80750b72 0xa2c12f801f0d85)))) (q (q (q (w 0xca00fc005002e 0x7445a382e10202 0xb4097872503ce 0x21445c68a0f16fa) (w 0x1f343e58aaf135e 0x224339846f08da 0x7bc01082470212 0xa2c27a801f02da)) (q (w 0x1414d80110992 0x3a010c0170032 0x26bc3b68a0f00e2 0x16c433987cb0fa2) (w 0x3e00b80190b66 0x3c00b84f50061 0x13d426485e90bd6 0x8e00280170536))) (q (q (w 0x152413a8283001d 0x1ca40b881cd0a56 0x1f343e583291556 0x19bc50985b30b62) (w 0x132428f80230876 0x5c00c829b09ea 0xa40bb400f800a 0xa84145816d001e)) (q (w 0x1094006400f800a 0x5dc02e806900be 0x3c1238109004e 0x5b430d80210542) (w 0x1414d828b0022 0x66c02f8942801b 0x2140cf85f50076 0x16407a8a610002)))))) (q (q (q (q (q (w 0x2240258129007e 0x7c00681e908ce 0x44264828b09ea 0xd2000c005002e) (w 0x24a006c009013a 0x19ba007c971009a 0x3c006402190da 0x26415080210b9e)) (q (w 0x13d428f8355048e 0x2d6c1be400d800a 0x1ca412380610f96 0x50428d8ab106aa) (w 0x30542d98003028a 0x1eec3b58a73171a 0xc0c00681e90c66 0x132427a801f0002))) (q (q (w 0x44145816d0c36 0x600b8019000a 0x1400b8c8303d1 0x604780008007) (w 0x4145806d0035 0xe0a006c005002e 0x34022800100de 0x6c145400d811e)) (q (w 0x3e00280170002 0x3c000807f00d5 0x2f0426184568023 0x5c12380fd000e) (w 0x4240008053000a 0x5dc150824705e2 0x2dca003c005001a 0x4bc0b882750556)))) (q (q (q (w 0x2df450781c701ce 0x26bc16c8a7d171a 0x19cc3e687cb155e 0x5c00c82f109ea) (w 0x441238109000e 0xa6c145800d02ee 0x1e002800f0542 0x11a007c96f0001)) (q (w 0x2a4045897b0a62 0x3c00480118122 0x23c000800d000e 0x600280010082) (w 0x1e0008005042d 0x3600080050171 0x207c04a400f86c2 0x7a41d080150912))) (q (q (w 0x4c264800b18f6 0x1c002851f048e 0x3c0068019002e 0x12d2007c00502da) (w 0x116422d8b55070a 0x2c354813318f6 0x6400b80070992 0x340098361048e)) (q (w 0x97c2e88527097e 0x1400b816d001e 0x5a005c0070002 0x2a006c0070b4e) (w 0x3e005801d062a 0x2c0ec807b1295 0x7602a800a8037 0x2c29780150c8d))))) (q (q (q (q (w 0x19ca00ac01b003a 0x29cc3dd8999165e 0x140f485a70786 0xa2c00380170016) (w 0xea00ac005002a 0x250c129836300f2 0x1634065841d00ca 0xf0c08c86270446)) (q (w 0x3c01286010a5e 0x3e000800b002a 0x3e007835b0029 0x56007800504bd) (w 0x2ada00dc0390015 0x15c3a883e9085e 0x10246cd8b7d0652 0x285466c89af0722))) (q (q (w 0xf2c5e187cb060a 0x5400083350516 0x640068007000a 0x4200ec00f002e) (w 0xa6c004801b00da 0xc0058005003a 0x14006828b0796 0xf2c21d800f0002)) (q (w 0x400b800d0516 0x4c001c00f000a 0x44e080a28013 0x31ea000c0030016) (w 0xcd400083a10992 0x1400380170012 0x462e78001801e 0x1400580490211)))) (q (q (q (w 0x4c1ad80028027 0x440f483350136 0x5c0078005001a 0x183400040118012) (w 0x6001800b15f2 0x1c00484f7046d 0x9dc00a80170032 0xcd43dd84670536)) (q (w 0x7a426783db0022 0x5400c80050002 0x3c00b8009001a 0x47c05e80aa8017) (w 0x1cc0bd822101d2 0x91c38387030056 0xf94181836b0436 0x96c11e800b030e))) (q (q (w 0x32046de896713d2 0xe940d08afd0f16 0x31ec3e087c3081a 0x119c26783db0d52) (w 0x4419a800103d2 0xc00280190012 0x5c0038015001e 0x1a)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h92 h95 h96 h100 h105 h107 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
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
  have u31 := (R u95 Z1534 95)
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475392 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3935,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z977 u52 52),(R Z1902 u69 69),Z2843⟩,⟨⟨(R u71 Z311 71),Z4029,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 Z1191 96),Z2161,Z3291⟩,⟨⟨(R u44 Z537 44),Z4163,(R u44 Z537 44),(R u44 Z537 44)⟩,(R Z1401 u32 32),(R u107 Z2419 107),Z3519⟩,⟨(R Z787 u112 112),(R u96 Z1629 96),Z2729,Z3789⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3961,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1034,(R u70 Z1946 70),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z377 1),Z4052,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1232 57),(R u44 (R (R Z2247 u36 36) u43 43) 44),Z3323⟩,⟨Z590,Z1486,(R u57 (R u50 Z2493 50) 57),Z3577⟩,⟨(R u65 Z835 65),Z1693,(R u50 Z2760 50),Z3833⟩⟩,⟨⟨⟨Z141,Z3982,Z141,Z141⟩,(R u6 Z1074 6),(R u71 Z1988 71),(R u57 Z2928 57)⟩,⟨⟨Z433,Z4076,Z433,Z433⟩,Z1280,(R (R Z2328 u105 105) u125 125),Z3378⟩,⟨(R u6 Z641 6),Z1516,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3642⟩,⟨(R Z895 u114 114),(R u100 Z1778 100),Z2793,Z3876⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4008,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1122 7),(R u100 Z2043 100),Z3198⟩,⟨⟨Z469,Z4134,Z469,Z469⟩,(R (R Z1348 u31 31) u59 59),Z2362,Z3446⟩,⟨(R u7 Z697 7),(R u96 (R u95 Z1567 95) 96),Z2680,Z3733⟩,⟨Z931,Z1852,Z2817,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3939,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z998 u92 92),(R u6 Z1914 6),Z2847⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4033,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u96 Z1200 96),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u96 Z3297 96)⟩,⟨⟨Z548,Z4167,Z548,Z548⟩,(R (R Z1450 u31 31) u61 61),(R u107 Z2425 107),Z3545⟩,⟨(R u1 Z800 1),(R u1 Z1649 1),Z2745,Z3805⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3970,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1045,(R u70 Z1951 70),Z2893⟩,⟨⟨(R u1 Z386 1),Z4059,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1249 121),(R Z2299 u61 61),Z3331⟩,⟨(R Z602 u5 5),Z1491,(R u57 Z2502 57),Z3591⟩,⟨(R u50 Z849 50),(R Z1715 u36 36),(R u50 Z2765 50),Z3854⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3986,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1089 70),(R u71 Z1997 71),Z3052⟩,⟨⟨Z443,Z4085,Z443,Z443⟩,(R Z1294 u58 58),(R u48 Z2332 48),Z3385⟩,⟨(R u6 Z651 6),(R u96 Z1520 96),(R (R Z2615 u52 52) u59 59),Z3661⟩,⟨Z902,(R u107 Z1789 107),(R Z2802 u114 114),Z3881⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4012,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1148 71),(R u57 Z2072 57),(R Z3208 u125 125)⟩,⟨⟨Z486,Z4138,Z486,Z486⟩,(R (R Z1372 u92 92) u123 123),Z2374,Z3470⟩,⟨(R u71 Z721 71),(R u95 Z1572 95),(R u100 Z2690 100),Z3756⟩,⟨Z945,(R Z1874 u5 5),Z2823,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3945,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1003 u92 92),(R u6 Z1923 6),Z2854⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4042,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1212,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u96 Z3305 96)⟩,⟨Z564,(R (R Z1454 u31 31) u61 61),(R u48 Z2437 48),Z3563⟩,⟨Z814,(R u1 Z1658 1),(R Z2751 u125 125),Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3974,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1056 u69 69),(R u7 Z1965 7),Z2906⟩,⟨⟨(R u65 Z405 65),Z4063,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1257 121),Z2304,Z3341⟩,⟨Z616,(R Z1505 u32 32),(R u121 Z2528 121),Z3602⟩,⟨(R u50 Z860 50),(R u100 Z1730 100),(R u50 Z2770 50),Z3861⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3994,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1100 70),(R u71 Z2003 71),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z453,Z4089,Z453,Z453⟩,(R (R Z1319 u92 92) u122 122),Z2337,Z3405⟩,⟨(R u70 Z667 70),Z1526,Z2623,Z3670⟩,⟨Z913,(R u100 Z1837 100),Z2807,Z3885⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4016,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1155 71),(R Z2086 u43 43),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨Z506,Z4155,Z506,Z506⟩,Z1383,Z2382,Z3489⟩,⟨(R u95 (R u71 Z729 71) 95),(R u95 Z1578 95),(R Z2695 u114 114),Z3775⟩,⟨Z952,Z1884,Z2833,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3949,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R u70 Z1938 70),Z2858⟩,⟨⟨Z368,Z4046,Z368,Z368⟩,(R u57 Z1225 57),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3318⟩,⟨(R (R Z578 u92 92) u108 108),(R u95 Z1466 95),(R u48 (R u44 Z2446 44) 48),Z3570⟩,⟨(R u65 Z828 65),(R u65 Z1676 65),Z2755,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3978,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1065 6),(R u7 Z1973 7),Z2910⟩,⟨⟨Z421,Z4072,Z421,Z421⟩,Z1263,(R (R Z2323 u105 105) u125 125),Z3372⟩,⟨(R Z627 u69 69),(R u96 Z1511 96),(R Z2537 u114 114),Z3633⟩,⟨Z873,(R (R Z1768 u36 36) u43 43),Z2782,Z3868⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4004,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1110,(R u48 Z2019 48),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z460,Z4119,Z460,Z460⟩,(R (R Z1344 u31 31) u59 59),(R u48 Z2345 48),Z3425⟩,⟨(R u70 Z677 70),(R u96 (R u95 Z1563 95) 96),(R Z2645 u123 123),Z3701⟩,⟨Z925,(R u100 Z1848 100),Z2812,Z3904⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4023,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1176,Z2124,(R u95 Z3246 95)⟩,⟨⟨(R u107 Z516 107),Z4159,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1390,(R u48 Z2390 48),Z3509⟩,⟨(R u48 Z746 48),(R u96 (R u95 Z1617 95) 96),(R Z2721 u61 61),Z3783⟩,⟨(R Z973 u52 52),Z1892,Z2838,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3936,(R u1 Z9 1),(R u1 Z9 1)⟩,Z980,Z1905,Z2844⟩,⟨⟨(R u71 Z312 71),Z4030,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1194 96),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3292⟩,⟨⟨(R u44 Z540 44),Z4164,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1428,(R u107 Z2420 107),Z3521⟩,⟨Z792,(R u96 (R Z1639 u92 92) 96),Z2733,Z3792⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3967,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1037,(R u70 Z1947 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4054,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1234 57),Z2276,Z3325⟩,⟨Z596,Z1487,(R u57 (R u50 Z2496 50) 57),Z3579⟩,⟨Z840,(R u50 Z1699 50),Z2761,Z3835⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3983,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u6 Z1076 6),(R u71 Z1991 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z437,Z4079,Z437,Z437⟩,(R Z1291 u58 58),Z2329,Z3380⟩,⟨(R u6 Z644 6),Z1517,(R (R u50 Z2566 50) u58 58),Z3644⟩,⟨(R Z896 u114 114),(R u107 (R u100 Z1780 100) 107),Z2794,Z3877⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4009,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),(R u100 Z2049 100),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z472,Z4135,Z472,Z472⟩,(R u95 Z1360 95),Z2363,Z3451⟩,⟨(R u7 Z701 7),(R u96 (R u95 Z1569 95) 96),(R u100 Z2681 100),Z3735⟩,⟨Z933,Z1860,Z2818,Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3942,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z999 u92 92),(R u6 Z1915 6),Z2849⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4034,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1202,(R (R Z2168 u105 105) u122 122),(R u96 Z3299 96)⟩,⟨Z554,(R (R Z1451 u31 31) u61 61),(R u107 Z2427 107),Z3546⟩,⟨(R u1 Z804 1),(R u1 Z1650 1),(R Z2747 u125 125),Z3806⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3971,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1048,Z1952,Z2896⟩,⟨⟨Z391,Z4060,Z391,Z391⟩,(R u121 Z1251 121),(R Z2300 u61 61),Z3333⟩,⟨Z610,Z1499,(R u57 Z2503 57),Z3593⟩,⟨(R u50 Z854 50),(R u100 Z1720 100),(R u50 Z2766 50),Z3858⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3987,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),(R u71 Z1999 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z448,Z4086,Z448,Z448⟩,Z1303,(R u48 Z2333 48),Z3386⟩,⟨(R u6 Z653 6),(R u96 Z1522 96),(R (R Z2616 u52 52) u59 59),Z3663⟩,⟨Z903,(R u100 Z1828 100),(R Z2804 u114 114),Z3882⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4013,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u95 (R u71 Z1150 71) 95),(R u57 Z2074 57),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z496 u43 43),Z4139,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1377,(R Z2377 u112 112),Z3479⟩,⟨(R u71 Z723 71),(R u95 Z1573 95),Z2691,Z3758⟩,⟨Z947,(R Z1875 u5 5),Z2824,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1004,(R u6 Z1924 6),Z2855⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4043,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1216,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u96 Z3308 96)⟩,⟨(R Z574 u92 92),(R u95 Z1455 95),(R u48 (R u44 Z2440 44) 48),Z3564⟩,⟨(R u65 Z821 65),(R u1 Z1659 1),(R Z2752 u125 125),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3975,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1057,(R u7 Z1967 7),Z2907⟩,⟨⟨(R u65 Z408 65),Z4066,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1258 121),Z2306,Z3351⟩,⟨Z619,(R u96 Z1508 96),(R u121 Z2529 121),Z3613⟩,⟨(R u50 Z863 50),(R Z1744 u114 114),(R u50 Z2771 50),Z3862⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3997,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1102 70),(R u71 Z2004 71),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z454,Z4114,Z454,Z454⟩,(R Z1320 u122 122),Z2339,Z3415⟩,⟨(R u70 Z668 70),Z1532,(R Z2641 u123 123),Z3689⟩,⟨Z916,(R u100 Z1841 100),Z2808,Z3886⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4017,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u95 (R u71 Z1156 71) 95),Z2117,(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R u107 Z507 107),Z4156,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1384,(R u48 Z2384 48),Z3491⟩,⟨(R u71 Z730 71),(R u95 Z1579 95),Z2700,Z3776⟩,⟨Z953,Z1886,Z2834,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1025 u5 5),(R u70 Z1940 70),Z2859⟩,⟨⟨(R u1 Z370 1),Z4047,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1226 57),(R u48 (R u44 Z2235 44) 48),Z3319⟩,⟨(R (R Z579 u92 92) u108 108),(R u95 Z1468 95),(R (R u48 Z2459 48) u64 64),Z3572⟩,⟨(R u65 Z830 65),(R u65 Z1679 65),Z2757,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3979,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1067 6),(R u7 Z1976 7),Z2911⟩,⟨⟨Z424,Z4073,Z424,Z424⟩,Z1269,(R (R Z2325 u105 105) u125 125),Z3373⟩,⟨(R Z628 u69 69),Z1512,(R u50 Z2548 50),Z3635⟩,⟨Z876,(R u107 (R u100 Z1774 100) 107),Z2783,Z3873⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4005,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1113 7),(R u48 Z2025 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z463,Z4120,Z463,Z463⟩,(R (R Z1345 u31 31) u59 59),Z2348,Z3437⟩,⟨(R u70 Z679 70),(R u96 (R u95 Z1564 95) 96),(R Z2646 u123 123),Z3703⟩,⟨Z926,(R (R u100 Z1849 100) u108 108),Z2813,Z3905⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4026,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1184 u32 32),Z2126,(R u95 Z3247 95)⟩,⟨⟨(R u107 Z519 107),Z4160,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1391,(R u48 Z2392 48),Z3510⟩,⟨(R Z760 u32 32),(R u96 (R u95 Z1622 95) 96),(R Z2722 u61 61),Z3784⟩,⟨(R Z974 u52 52),Z1895,Z2839,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3937,(R u1 Z11 1),(R u1 Z11 1)⟩,Z993,(R u6 Z1909 6),Z2845⟩,⟨⟨(R u71 Z313 71),Z4031,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1196,(R (R Z2165 u105 105) u108 108),(R u96 Z3294 96)⟩,⟨⟨(R u44 Z542 44),Z4165,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1433,(R u107 Z2421 107),Z3522⟩,⟨(R u1 Z795 1),(R u1 Z1644 1),Z2736,Z3801⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3968,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1039,(R u70 Z1949 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z383 1),Z4057,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1235 57),Z2283,Z3327⟩,⟨Z599,Z1488,(R u57 (R u50 Z2497 50) 57),Z3582⟩,⟨Z845,(R u50 Z1701 50),Z2762,Z3837⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3984,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1077 6),(R u71 Z1993 71),(R u121 Z2943 121)⟩,⟨⟨Z440,Z4081,Z440,Z440⟩,(R Z1292 u58 58),(R u48 Z2330 48),Z3382⟩,⟨(R u6 Z647 6),(R u96 Z1518 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3645⟩,⟨Z898,(R u107 Z1783 107),(R Z2800 u114 114),Z3878⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4010,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1129 7),(R Z2061 u112 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z474,Z4136,Z474,Z474⟩,Z1362,Z2365,Z3456⟩,⟨(R u7 Z704 7),(R u96 (R u95 Z1570 95) 96),Z2682,Z3737⟩,⟨Z939,Z1866,Z2820,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1001 u92 92),(R u6 Z1918 6),Z2850⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4037,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1204 96),(R (R Z2169 u108 108) u122 122),Z3301⟩,⟨Z555,(R (R Z1452 u31 31) u61 61),(R Z2432 u112 112),Z3547⟩,⟨(R u1 Z806 1),(R u1 Z1653 1),(R Z2748 u125 125),Z3817⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3972,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1051 u69 69),Z1958,Z2898⟩,⟨⟨(R u65 Z396 65),Z4061,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1252 121),(R Z2301 u61 61),Z3335⟩,⟨Z612,Z1500,(R u57 Z2505 57),Z3598⟩,⟨Z856,(R u100 Z1721 100),Z2767,Z3859⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3988,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1095 70),(R u71 Z2000 71),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z450,Z4087,Z450,Z450⟩,(R (R Z1317 u92 92) u122 122),Z2334,Z3388⟩,⟨Z656,(R u96 Z1523 96),(R (R Z2618 u52 52) u59 59),Z3665⟩,⟨Z905,(R u100 Z1831 100),(R Z2805 u114 114),Z3883⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4014,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1152 71),(R u57 Z2081 57),Z3211⟩,⟨⟨Z503,Z4153,Z503,Z503⟩,Z1378,(R Z2379 u112 112),Z3483⟩,⟨(R u95 (R u71 Z726 71) 95),(R u95 Z1575 95),(R u100 Z2692 100),Z3762⟩,⟨Z950,Z1881,Z2829,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1013,(R u6 Z1925 6),Z2856⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4044,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1220 57),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R Z3311 u112 112)⟩,⟨(R (R Z576 u92 92) u108 108),(R u95 Z1457 95),(R u48 (R u44 Z2442 44) 48),Z3566⟩,⟨(R u65 Z824 65),(R u65 Z1670 65),Z2753,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3976,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1060 6),(R u7 Z1968 7),Z2908⟩,⟨⟨(R u65 Z411 65),Z4068,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1260 121),Z2311,Z3352⟩,⟨Z622,(R u96 Z1509 96),(R u121 Z2531 121),Z3620⟩,⟨Z866,Z1746,Z2777,Z3863⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3998,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1103 70),Z2005,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z457,Z4117,Z457,Z457⟩,(R (R Z1321 u92 92) u122 122),(R u48 Z2341 48),Z3417⟩,⟨(R u70 Z674 70),(R u96 (R u95 Z1561 95) 96),(R Z2642 u123 123),Z3690⟩,⟨Z919,(R (R u100 Z1846 100) u108 108),Z2810,Z3902⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4018,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,(R u44 Z2119 44),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨(R u107 Z510 107),Z4157,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1385,(R u48 Z2385 48),Z3500⟩,⟨(R u95 (R u71 Z732 71) 95),(R u95 Z1586 95),Z2707,Z3778⟩,⟨Z956,Z1889,Z2835,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3957,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1027 u5 5),(R u70 Z1941 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z373 1),Z4048,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1229 57),(R u48 (R u44 Z2236 44) 48),Z3320⟩,⟨Z580,(R Z1479 u125 125),Z2488,Z3574⟩,⟨(R u65 Z832 65),(R u65 Z1682 65),(R u50 Z2758 50),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3980,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1069 6),(R u7 Z1977 7),(R u57 Z2926 57)⟩,⟨⟨Z428,Z4074,Z428,Z428⟩,Z1274,(R Z2326 u125 125),Z3375⟩,⟨Z633,Z1513,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3639⟩,⟨Z882,(R u100 Z1775 100),Z2787,Z3874⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4006,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1116 7),(R Z2034 u36 36),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z466,Z4121,Z466,Z466⟩,(R Z1346 u59 59),Z2360,Z3443⟩,⟨Z682,(R u96 (R u95 Z1565 95) 96),Z2678,Z3710⟩,⟨Z928,(R (R u100 Z1850 100) u108 108),Z2814,Z3906⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4027,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1187 u32 32),(R u44 Z2128 44),(R u95 Z3257 95)⟩,⟨⟨Z521,Z4161,Z521,Z521⟩,Z1395,Z2396,Z3512⟩,⟨(R u96 Z771 96),(R u96 (R u95 Z1623 95) 96),(R Z2724 u61 61),Z3786⟩,⟨(R Z975 u52 52),(R Z1900 u69 69),Z2840,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3938,(R u1 Z15 1),(R u1 Z15 1)⟩,Z996,(R u6 Z1912 6),Z2846⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4032,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u96 Z1198 96),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3295⟩,⟨⟨(R u44 Z543 44),Z4166,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1434,Z2422,Z3524⟩,⟨(R u1 Z798 1),(R u1 Z1647 1),Z2738,Z3803⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3969,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1043,(R u70 Z1950 70),Z2887⟩,⟨⟨(R u1 Z385 1),Z4058,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1246 121),(R Z2297 u61 61),Z3328⟩,⟨(R Z601 u5 5),Z1490,(R u57 Z2499 57),Z3589⟩,⟨Z847,(R u50 Z1710 50),(R u50 Z2764 50),Z3839⟩⟩,⟨⟨⟨Z188,Z3985,Z188,Z188⟩,(R u70 Z1086 70),(R u71 Z1994 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z442,Z4084,Z442,Z442⟩,(R Z1293 u58 58),(R u48 Z2331 48),Z3384⟩,⟨(R u6 Z650 6),(R u96 Z1519 96),Z2594,Z3651⟩,⟨Z900,(R u107 Z1786 107),(R Z2801 u114 114),Z3880⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4011,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u95 (R u71 Z1144 71) 95),(R u57 Z2070 57),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z477,Z4137,Z477,Z477⟩,(R u95 Z1365 95),Z2372,Z3469⟩,⟨(R u95 (R u71 Z720 71) 95),(R u95 Z1571 95),(R u100 Z2683 100),Z3739⟩,⟨Z942,Z1869,Z2821,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3944,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1002 u92 92),(R u6 Z1920 6),Z2853⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4039,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1207 96),(R u107 Z2214 107),(R u96 Z3303 96)⟩,⟨Z558,(R Z1453 u61 61),(R u48 (R u44 Z2436 44) 48),Z3550⟩,⟨(R u1 Z811 1),(R u1 Z1655 1),(R Z2750 u125 125),Z3818⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3973,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1053 u69 69),(R u7 Z1962 7),Z2899⟩,⟨⟨(R u65 Z399 65),Z4062,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1255 121),(R Z2302 u61 61),Z3339⟩,⟨Z613,(R Z1502 u32 32),(R u121 Z2525 121),Z3601⟩,⟨(R u50 Z858 50),Z1724,Z2768,Z3860⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3993,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1099 70),(R u71 Z2002 71),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z451,Z4088,Z451,Z451⟩,(R (R Z1318 u92 92) u122 122),Z2335,Z3390⟩,⟨(R u70 Z664 70),Z1525,(R (R Z2619 u52 52) u59 59),Z3668⟩,⟨Z907,(R u100 Z1835 100),Z2806,Z3884⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4015,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u95 (R u71 Z1153 71) 95),(R u57 Z2083 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u107 Z504 107),Z4154,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1379,(R Z2381 u112 112),Z3486⟩,⟨(R u71 Z727 71),(R u95 Z1576 95),(R u100 Z2693 100),Z3763⟩,⟨Z951,Z1883,Z2830,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3948,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1019,(R u70 Z1935 70),Z2857⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4045,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1223 57),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3317⟩,⟨(R (R Z577 u92 92) u108 108),(R u95 Z1465 95),(R u48 Z2444 48),Z3568⟩,⟨(R u65 Z826 65),(R u65 Z1673 65),(R u50 Z2754 50),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3977,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1063 6),(R u7 Z1971 7),Z2909⟩,⟨⟨(R Z417 u105 105),Z4071,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u121 Z1261 121),Z2317,Z3353⟩,⟨Z625,(R u96 Z1510 96),(R u121 Z2532 121),Z3632⟩,⟨Z872,Z1758,Z2781,Z3866⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4003,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1105,Z2011,Z3158⟩,⟨⟨Z459,Z4118,Z459,Z459⟩,Z1322,(R u48 Z2343 48),Z3424⟩,⟨(R u70 Z676 70),(R u96 (R u95 Z1562 95) 96),(R Z2644 u123 123),Z3697⟩,⟨Z921,(R (R u100 Z1847 100) u108 108),Z2811,Z3903⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4021,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1170,(R u44 Z2121 44),(R (R (R Z3237 u31 31) u59 59) u61 61)⟩,⟨⟨(R u107 Z513 107),Z4158,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1389,(R u48 Z2386 48),Z3501⟩,⟨Z739,(R u96 (R u95 Z1615 95) 96),Z2713,Z3780⟩,⟨Z962,Z1890,Z2836,Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3958,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1028 u5 5),(R u70 Z1944 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z376 1),Z4049,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1231 57),(R u48 (R u44 Z2242 44) 48),Z3321⟩,⟨Z584,Z1481,(R u57 (R u50 Z2490 50) 57),Z3575⟩,⟨(R u65 Z834 65),(R Z1687 u105 105),(R u50 Z2759 50),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3981,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1071 6),(R u7 Z1978 7),(R u57 Z2927 57)⟩,⟨⟨Z431,Z4075,Z431,Z431⟩,Z1275,(R (R Z2327 u105 105) u125 125),Z3376⟩,⟨(R u6 Z638 6),Z1514,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3641⟩,⟨(R Z894 u114 114),(R u107 (R u100 Z1777 100) 107),Z2788,Z3875⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4007,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),(R u100 Z2038 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z468,Z4122,Z468,Z468⟩,(R (R Z1347 u31 31) u59 59),Z2361,Z3445⟩,⟨(R u7 Z695 7),(R u96 (R u95 Z1566 95) 96),(R u100 Z2679 100),Z3725⟩,⟨Z929,(R (R u100 Z1851 100) u108 108),Z2815,Z3907⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4028,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1189 u32 32),(R Z2142 u58 58),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z527,Z4162,Z527,Z527⟩,(R Z1400 u32 32),Z2398,Z3517⟩,⟨(R u96 Z777 96),(R u96 Z1627 96),(R Z2726 u61 61),Z3787⟩,⟨(R Z976 u52 52),(R Z1901 u69 69),Z2841,Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
